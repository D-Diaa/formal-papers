module

public import PaperLib.Analysis.Calculus.AdjointSensitivity.FirstOrder
public import PaperLib.Optimization.Control.IntegralQuadratic.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# LPV Storage Dissipation Inequalities, $\mathcal{L}_2$ Gain, and Energy-to-Peak Gain

Parameter-dependent quadratic Lyapunov storage functions $V(\chi, s) = \chi^T P(s) \chi$ for
Linear Parameter Varying (LPV) systems, exact matrix directional differential operator
$\partial P(s, \dot{s}) = \sum_{k} \frac{\partial P(s)}{\partial s_k} \dot{s}_k$, trajectory chain
rule for $\frac{d}{dt} V(\chi(t), s(t))$, three-block Integral Quadratic Constraint (IQC)
dissipation Linear Matrix Inequalities (LMIs) for $\mathcal{L}_2 \to \mathcal{L}_2$ gain, and
Schur-complement energy-to-peak ($\mathcal{L}_2 \to \mathcal{L}_\infty$) gain theorems.

## Main declarations

- **LPV matrix differential & storage chain rule**: `PaperLib.Dynamics.lpvMatrixDiff`,
  `PaperLib.Dynamics.lpvMatrixDiff_isSymm`, `PaperLib.Dynamics.hasDerivAt_lpvStorage`.
- **Three-block IQC dissipation LMI ($\mathcal{L}_2$-gain)**:
  `PaperLib.Dynamics.l2DissipationMatrix`, `PaperLib.Dynamics.dotProduct_l2DissipationMatrix`,
  `PaperLib.Dynamics.truncatedVecL2EnergySq_le_of_storage_dissipation`,
  `PaperLib.Dynamics.vecL2Norm_le_of_storage_dissipation`,
  `PaperLib.Dynamics.vecL2Norm_lt_of_strict_storage_dissipation`.
- **Schur-complement output bound & energy-to-peak ($\mathcal{L}_2 \to \mathcal{L}_\infty$) gain**:
  `PaperLib.Dynamics.l2ToLInfDissipationMatrix`,
  `PaperLib.Dynamics.dotProduct_l2ToLInfDissipationMatrix`,
  `PaperLib.Dynamics.schurOutputMatrix`,
  `PaperLib.Dynamics.vecNormSq_mulVec_le_of_schurOutputMatrix_posSemidef`,
  `PaperLib.Dynamics.vecNormSq_mulVec_lt_of_schurOutputMatrix_posDef`,
  `PaperLib.Dynamics.vecLInfNorm_lt_of_strict_storage_dissipation`.

## References

- S. Boyd, L. El Ghaoui, E. Feron, and V. Balakrishnan, *Linear Matrix Inequalities in System and
  Control Theory*, SIAM, 1994, doi:10.1137/1.9781611970777.
- G.-R. Duan and H.-H. Yu, *LMIs in Control Systems*, CRC Press, 2013, doi:10.1201/b15060.
- L. Lessard, B. Recht, and A. Packard, *Analysis and design of optimization algorithms via
  integral quadratic constraints*, SIAM J. Optim. 26(1), 57–95, 2016, doi:10.1137/15m1009597.
- M. Fazlyab, A. Ribeiro, M. Morari, and V. M. Preciado, *Analysis of optimization algorithms via
  integral quadratic constraints: nonstrongly convex problems*, SIAM J. Optim. 28(3), 2654–2689,
  2018, doi:10.1137/17m1136845.
-/

public section

namespace PaperLib.Dynamics

open Matrix MeasureTheory Set

/-! ### 1. LPV symmetric matrix differential operator and quadratic storage chain rule -/

section LPVDifferential

variable {n_s n_x : Type*}

/-- Directional parameter derivative operator
$\partial P(s, \dot{s}) = \sum_{k} \frac{\partial P(s)}{\partial s_k} \dot{s}_k$
for a parameter-dependent matrix $P : (n_s \to \mathbb{R}) \to M_{n_x}(\mathbb{R})$. -/
noncomputable def lpvMatrixDiff [Fintype n_s] [DecidableEq n_s]
    (P : (n_s → ℝ) → Matrix n_x n_x ℝ) (s ds : n_s → ℝ) : Matrix n_x n_x ℝ :=
  Matrix.of fun i j ↦ ∑ k : n_s, AdjointSensitivity.coordGrad (fun s' ↦ P s' i j) s k * ds k

theorem lpvMatrixDiff_def [Fintype n_s] [DecidableEq n_s]
    (P : (n_s → ℝ) → Matrix n_x n_x ℝ) (s ds : n_s → ℝ) :
    lpvMatrixDiff P s ds =
      Matrix.of fun i j ↦ ∑ k : n_s, AdjointSensitivity.coordGrad (fun s' ↦ P s' i j) s k * ds k :=
  by rfl

@[simp, grind =]
theorem lpvMatrixDiff_apply [Fintype n_s] [DecidableEq n_s]
    (P : (n_s → ℝ) → Matrix n_x n_x ℝ) (s ds : n_s → ℝ) (i j : n_x) :
    lpvMatrixDiff P s ds i j =
      ∑ k : n_s, AdjointSensitivity.coordGrad (fun s' ↦ P s' i j) s k * ds k := by rfl

/-- If $P(s')$ is symmetric for every parameter value $s'$, then $\partial P(s, \dot{s})$ is
symmetric for all $(s, \dot{s})$. -/
theorem lpvMatrixDiff_isSymm [Fintype n_s] [DecidableEq n_s]
    {P : (n_s → ℝ) → Matrix n_x n_x ℝ} (hP : ∀ s', (P s').IsSymm) (s ds : n_s → ℝ) :
    (lpvMatrixDiff P s ds).IsSymm := by
  ext i j
  rw [transpose_apply, lpvMatrixDiff_apply, lpvMatrixDiff_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have heq : (fun s' ↦ P s' j i) = fun s' ↦ P s' i j := funext fun s' ↦ (hP s').apply i j
  rw [heq]

/-- **Parameter-dependent storage chain rule**: along differentiable trajectories
`s : ℝ → n_s → ℝ` and `χ : ℝ → n_x → ℝ`, the scalar storage
$V(t) = \chi(t)^T P(s(t)) \chi(t)$ has derivative
$\dot{V}(t) = \dot{\chi}(t)^T P(s(t)) \chi(t) + \chi(t)^T P(s(t)) \dot{\chi}(t) +
\chi(t)^T \, \partial P(s(t), \dot{s}(t)) \, \chi(t)$. -/
theorem hasDerivAt_lpvStorage [Fintype n_s] [DecidableEq n_s] [Fintype n_x]
    {P : (n_s → ℝ) → Matrix n_x n_x ℝ}
    {s ds : ℝ → n_s → ℝ} {χ dχ : ℝ → n_x → ℝ} {t : ℝ}
    (hP_diff : ∀ i j, DifferentiableAt ℝ (fun s' ↦ P s' i j) (s t))
    (hs_deriv : ∀ k, HasDerivAt (fun τ ↦ s τ k) (ds t k) t)
    (hχ_deriv : ∀ i, HasDerivAt (fun τ ↦ χ τ i) (dχ t i) t) :
    HasDerivAt (fun τ ↦ dotProduct (χ τ) (P (s τ) *ᵥ χ τ))
      (dotProduct (dχ t) (P (s t) *ᵥ χ t) + dotProduct (χ t) (P (s t) *ᵥ dχ t) +
        dotProduct (χ t) (lpvMatrixDiff P (s t) (ds t) *ᵥ χ t)) t := by
  have hsum_fn : (fun τ ↦ dotProduct (χ τ) (P (s τ) *ᵥ χ τ)) =
      fun τ ↦ ∑ i : n_x, ∑ j : n_x, χ τ i * (P (s τ) i j * χ τ j) := by
    ext τ
    simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [hsum_fn]
  have hs_vec : HasDerivAt s (ds t) t := by
    simpa using (hasFDerivAt_pi.mpr fun k ↦ (hs_deriv k).hasFDerivAt).hasDerivAt
  have hP_deriv : ∀ i j,
      HasDerivAt (fun τ ↦ P (s τ) i j) (lpvMatrixDiff P (s t) (ds t) i j) t := by
    intro i j
    have hcomp := HasFDerivAt.comp_hasDerivAt t (hP_diff i j).hasFDerivAt hs_vec
    have hdot : (fderiv ℝ (fun s' ↦ P s' i j) (s t)) (ds t) =
        lpvMatrixDiff P (s t) (ds t) i j := by
      rw [AdjointSensitivity.fderiv_eq_dotProduct_coordGrad]
      simp [dotProduct, lpvMatrixDiff_apply]
    rwa [hdot] at hcomp
  have hterm : HasDerivAt
      (fun τ ↦ ∑ i : n_x, ∑ j : n_x, χ τ i * (P (s τ) i j * χ τ j))
      (∑ i : n_x, ∑ j : n_x,
        (dχ t i * (P (s t) i j * χ t j) +
          χ t i * (lpvMatrixDiff P (s t) (ds t) i j * χ t j + P (s t) i j * dχ t j))) t :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      (hχ_deriv i).mul ((hP_deriv i j).mul (hχ_deriv j))
  convert hterm using 1
  have h1 : dotProduct (dχ t) (P (s t) *ᵥ χ t) =
      ∑ i : n_x, ∑ j : n_x, dχ t i * (P (s t) i j * χ t j) := by
    simp [dotProduct, mulVec, Finset.mul_sum]
  have h2 : dotProduct (χ t) (P (s t) *ᵥ dχ t) =
      ∑ i : n_x, ∑ j : n_x, χ t i * (P (s t) i j * dχ t j) := by
    simp [dotProduct, mulVec, Finset.mul_sum]
  have h3 : dotProduct (χ t) (lpvMatrixDiff P (s t) (ds t) *ᵥ χ t) =
      ∑ i : n_x, ∑ j : n_x, χ t i * (lpvMatrixDiff P (s t) (ds t) i j * χ t j) := by
    simp [dotProduct, mulVec, Finset.mul_sum]
  rw [h1, h2, h3]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end LPVDifferential

/-! ### 2. Block-matrix quadratic form identities and IQC dissipation inequalities -/

section DissipationMatrices

variable {n_x n_q n_η n_r n_z : Type*}
  [Fintype n_x] [Fintype n_q] [Fintype n_η] [Fintype n_r] [Fintype n_z]
  [DecidableEq n_η]

/-- Vertical block concatenation `[M₁; M₂]` of two real matrices with equal column index. -/
abbrev blockCol {a b c : Type*} (M₁ : Matrix a c ℝ) (M₂ : Matrix b c ℝ) :
    Matrix (a ⊕ b) c ℝ :=
  Matrix.of (Sum.elim M₁ M₂)

/-- Horizontal block concatenation `[M₁ M₂]` of two real matrices with equal row index. -/
abbrev blockRow {a b c : Type*} (M₁ : Matrix a b ℝ) (M₂ : Matrix a c ℝ) :
    Matrix a (b ⊕ c) ℝ :=
  Matrix.of fun i ↦ Sum.elim (M₁ i) (M₂ i)

private lemma dotProduct_sumElim {a₁ a₂ : Type*} [Fintype a₁] [Fintype a₂]
    (x₁ y₁ : a₁ → ℝ) (x₂ y₂ : a₂ → ℝ) :
    dotProduct (Sum.elim x₁ x₂) (Sum.elim y₁ y₂) = dotProduct x₁ y₁ + dotProduct x₂ y₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma blockCol_mulVec {a b c : Type*} [Fintype c]
    (M₁ : Matrix a c ℝ) (M₂ : Matrix b c ℝ) (x : c → ℝ) :
    blockCol M₁ M₂ *ᵥ x = Sum.elim (M₁ *ᵥ x) (M₂ *ᵥ x) := by
  ext i
  rcases i with i | i <;> rfl

private lemma blockRow_mulVec {a b c : Type*} [Fintype b] [Fintype c]
    (M₁ : Matrix a b ℝ) (M₂ : Matrix a c ℝ) (x₁ : b → ℝ) (x₂ : c → ℝ) :
    blockRow M₁ M₂ *ᵥ Sum.elim x₁ x₂ = M₁ *ᵥ x₁ + M₂ *ᵥ x₂ := by
  ext i
  simp [blockRow, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Symmetric block matrix of the three-term $\mathcal{L}_2$-gain IQC dissipation inequality:
$$\mathcal{L}(P, \partial P, \gamma, \lambda) =
\begin{bmatrix}
\mathcal{A}^T P + P \mathcal{A} + \partial P & P \mathcal{B}_1 & P \mathcal{B}_2 \\
\mathcal{B}_1^T P & 0 & 0 \\
\mathcal{B}_2^T P & 0 & -I
\end{bmatrix}
+ \frac{1}{\gamma^2}
\begin{bmatrix} \mathcal{C}_2^T \\ \mathcal{D}_{21}^T \\ \mathcal{D}_{22}^T \end{bmatrix}
\begin{bmatrix} \mathcal{C}_2 & \mathcal{D}_{21} & \mathcal{D}_{22} \end{bmatrix}
+ \lambda
\begin{bmatrix} \mathcal{C}_1^T \\ \mathcal{D}_{11}^T \\ \mathcal{D}_{12}^T \end{bmatrix}
M
\begin{bmatrix} \mathcal{C}_1 & \mathcal{D}_{11} & \mathcal{D}_{12} \end{bmatrix}.$$ -/
noncomputable def l2DissipationMatrix
    (A : Matrix n_x n_x ℝ) (B₁ : Matrix n_x n_q ℝ) (B₂ : Matrix n_x n_η ℝ)
    (C₁ : Matrix n_r n_x ℝ) (D₁₁ : Matrix n_r n_q ℝ) (D₁₂ : Matrix n_r n_η ℝ)
    (C₂ : Matrix n_z n_x ℝ) (D₂₁ : Matrix n_z n_q ℝ) (D₂₂ : Matrix n_z n_η ℝ)
    (P dP : Matrix n_x n_x ℝ) (M : Matrix n_r n_r ℝ) (γ lam : ℝ) :
    Matrix ((n_x ⊕ n_q) ⊕ n_η) ((n_x ⊕ n_q) ⊕ n_η) ℝ :=
  let topLeft : Matrix (n_x ⊕ n_q) (n_x ⊕ n_q) ℝ :=
    Matrix.fromBlocks (Aᵀ * P + P * A + dP) (P * B₁) (B₁ᵀ * P) 0
  let topRight : Matrix (n_x ⊕ n_q) n_η ℝ :=
    blockCol (P * B₂) 0
  let botLeft : Matrix n_η (n_x ⊕ n_q) ℝ :=
    blockRow (B₂ᵀ * P) 0
  let lyapBlk : Matrix ((n_x ⊕ n_q) ⊕ n_η) ((n_x ⊕ n_q) ⊕ n_η) ℝ :=
    Matrix.fromBlocks topLeft topRight botLeft (-1)
  let c2Row : Matrix n_z ((n_x ⊕ n_q) ⊕ n_η) ℝ :=
    blockRow (blockRow C₂ D₂₁) D₂₂
  let c1Row : Matrix n_r ((n_x ⊕ n_q) ⊕ n_η) ℝ :=
    blockRow (blockRow C₁ D₁₁) D₁₂
  lyapBlk + (1 / γ ^ 2) • (c2Rowᵀ * c2Row) + lam • (c1Rowᵀ * M * c1Row)

omit [Fintype n_q] [Fintype n_η] in
theorem l2DissipationMatrix_def
    (A : Matrix n_x n_x ℝ) (B₁ : Matrix n_x n_q ℝ) (B₂ : Matrix n_x n_η ℝ)
    (C₁ : Matrix n_r n_x ℝ) (D₁₁ : Matrix n_r n_q ℝ) (D₁₂ : Matrix n_r n_η ℝ)
    (C₂ : Matrix n_z n_x ℝ) (D₂₁ : Matrix n_z n_q ℝ) (D₂₂ : Matrix n_z n_η ℝ)
    (P dP : Matrix n_x n_x ℝ) (M : Matrix n_r n_r ℝ) (γ lam : ℝ) :
    l2DissipationMatrix A B₁ B₂ C₁ D₁₁ D₁₂ C₂ D₂₁ D₂₂ P dP M γ lam =
      Matrix.fromBlocks
        (Matrix.fromBlocks (Aᵀ * P + P * A + dP) (P * B₁) (B₁ᵀ * P) 0)
        (blockCol (P * B₂) 0) (blockRow (B₂ᵀ * P) 0) (-1) +
      (1 / γ ^ 2) •
        ((blockRow (blockRow C₂ D₂₁) D₂₂)ᵀ * blockRow (blockRow C₂ D₂₁) D₂₂) +
      lam •
        ((blockRow (blockRow C₁ D₁₁) D₁₂)ᵀ * M * blockRow (blockRow C₁ D₁₁) D₁₂) :=
  by rfl

/-- Two-term energy-to-peak IQC dissipation matrix obtained by omitting the performance-output
term from `l2DissipationMatrix`. -/
noncomputable def l2ToLInfDissipationMatrix
    (A : Matrix n_x n_x ℝ) (B₁ : Matrix n_x n_q ℝ) (B₂ : Matrix n_x n_η ℝ)
    (C₁ : Matrix n_r n_x ℝ) (D₁₁ : Matrix n_r n_q ℝ) (D₁₂ : Matrix n_r n_η ℝ)
    (P dP : Matrix n_x n_x ℝ) (M : Matrix n_r n_r ℝ) (lam : ℝ) :
    Matrix ((n_x ⊕ n_q) ⊕ n_η) ((n_x ⊕ n_q) ⊕ n_η) ℝ :=
  let topLeft : Matrix (n_x ⊕ n_q) (n_x ⊕ n_q) ℝ :=
    Matrix.fromBlocks (Aᵀ * P + P * A + dP) (P * B₁) (B₁ᵀ * P) 0
  let topRight : Matrix (n_x ⊕ n_q) n_η ℝ :=
    blockCol (P * B₂) 0
  let botLeft : Matrix n_η (n_x ⊕ n_q) ℝ :=
    blockRow (B₂ᵀ * P) 0
  let lyapBlk : Matrix ((n_x ⊕ n_q) ⊕ n_η) ((n_x ⊕ n_q) ⊕ n_η) ℝ :=
    Matrix.fromBlocks topLeft topRight botLeft (-1)
  let c1Row : Matrix n_r ((n_x ⊕ n_q) ⊕ n_η) ℝ :=
    blockRow (blockRow C₁ D₁₁) D₁₂
  lyapBlk + lam • (c1Rowᵀ * M * c1Row)

omit [Fintype n_q] [Fintype n_η] in
theorem l2ToLInfDissipationMatrix_def
    (A : Matrix n_x n_x ℝ) (B₁ : Matrix n_x n_q ℝ) (B₂ : Matrix n_x n_η ℝ)
    (C₁ : Matrix n_r n_x ℝ) (D₁₁ : Matrix n_r n_q ℝ) (D₁₂ : Matrix n_r n_η ℝ)
    (P dP : Matrix n_x n_x ℝ) (M : Matrix n_r n_r ℝ) (lam : ℝ) :
    l2ToLInfDissipationMatrix A B₁ B₂ C₁ D₁₁ D₁₂ P dP M lam =
      Matrix.fromBlocks
        (Matrix.fromBlocks (Aᵀ * P + P * A + dP) (P * B₁) (B₁ᵀ * P) 0)
        (blockCol (P * B₂) 0) (blockRow (B₂ᵀ * P) 0) (-1) +
      lam •
        ((blockRow (blockRow C₁ D₁₁) D₁₂)ᵀ * M * blockRow (blockRow C₁ D₁₁) D₁₂) :=
  by rfl

omit [Fintype n_q] [Fintype n_η] in
private lemma lyapBlock_isSymm
    (A : Matrix n_x n_x ℝ) (B₁ : Matrix n_x n_q ℝ) (B₂ : Matrix n_x n_η ℝ)
    {P dP : Matrix n_x n_x ℝ} (hP : P.IsSymm) (hdP : dP.IsSymm) :
    (Matrix.fromBlocks
      (Matrix.fromBlocks (Aᵀ * P + P * A + dP) (P * B₁) (B₁ᵀ * P) 0)
      (blockCol (P * B₂) 0) (blockRow (B₂ᵀ * P) 0) (-1)).IsSymm := by
  have htop :
      (Matrix.fromBlocks (Aᵀ * P + P * A + dP) (P * B₁) (B₁ᵀ * P)
        (0 : Matrix n_q n_q ℝ))ᵀ =
      Matrix.fromBlocks (Aᵀ * P + P * A + dP) (P * B₁) (B₁ᵀ * P) 0 := by
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_add, Matrix.transpose_add,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_transpose, hP.eq, hdP.eq,
      Matrix.transpose_zero, add_comm (P * A) (Aᵀ * P)]
  have hcol : (blockCol (P * B₂) (0 : Matrix n_q n_η ℝ))ᵀ = blockRow (B₂ᵀ * P) 0 := by
    ext j (i | i)
    · change (P * B₂) i j = (B₂ᵀ * P) j i
      simp [Matrix.mul_apply, hP.apply, mul_comm]
    · rfl
  have hrow : (blockRow (B₂ᵀ * P) (0 : Matrix n_η n_q ℝ))ᵀ = blockCol (P * B₂) 0 := by
    rw [← hcol, Matrix.transpose_transpose]
  rw [IsSymm, Matrix.fromBlocks_transpose, htop, hcol, hrow, Matrix.transpose_neg,
    Matrix.isSymm_one.eq]

omit [Fintype n_q] [Fintype n_η] in
/-- Symmetry of the 3-block $\mathcal{L}_2$-gain dissipation matrix when `P`, `dP`, and `M` are
symmetric. -/
theorem l2DissipationMatrix_isSymm
    (A : Matrix n_x n_x ℝ) (B₁ : Matrix n_x n_q ℝ) (B₂ : Matrix n_x n_η ℝ)
    (C₁ : Matrix n_r n_x ℝ) (D₁₁ : Matrix n_r n_q ℝ) (D₁₂ : Matrix n_r n_η ℝ)
    (C₂ : Matrix n_z n_x ℝ) (D₂₁ : Matrix n_z n_q ℝ) (D₂₂ : Matrix n_z n_η ℝ)
    {P dP : Matrix n_x n_x ℝ} (hP : P.IsSymm) (hdP : dP.IsSymm)
    {M : Matrix n_r n_r ℝ} (hM : M.IsSymm) (γ lam : ℝ) :
    (l2DissipationMatrix A B₁ B₂ C₁ D₁₁ D₁₂ C₂ D₂₁ D₂₂ P dP M γ lam).IsSymm := by
  rw [l2DissipationMatrix_def, IsSymm, Matrix.transpose_add, Matrix.transpose_add,
    Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose,
    (lyapBlock_isSymm A B₁ B₂ hP hdP).eq, hM.eq, Matrix.mul_assoc]

omit [Fintype n_q] [Fintype n_η] in
/-- Symmetry of the 2-block energy-to-peak dissipation matrix when `P`, `dP`, and `M` are
symmetric. -/
theorem l2ToLInfDissipationMatrix_isSymm
    (A : Matrix n_x n_x ℝ) (B₁ : Matrix n_x n_q ℝ) (B₂ : Matrix n_x n_η ℝ)
    (C₁ : Matrix n_r n_x ℝ) (D₁₁ : Matrix n_r n_q ℝ) (D₁₂ : Matrix n_r n_η ℝ)
    {P dP : Matrix n_x n_x ℝ} (hP : P.IsSymm) (hdP : dP.IsSymm)
    {M : Matrix n_r n_r ℝ} (hM : M.IsSymm) (lam : ℝ) :
    (l2ToLInfDissipationMatrix A B₁ B₂ C₁ D₁₁ D₁₂ P dP M lam).IsSymm := by
  rw [l2ToLInfDissipationMatrix_def, IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    (lyapBlock_isSymm A B₁ B₂ hP hdP).eq, hM.eq, Matrix.mul_assoc]

private lemma dotProduct_transpose_mul_self {a b : Type*} [Fintype a] [Fintype b]
    (K : Matrix a b ℝ) (v : b → ℝ) :
    dotProduct v ((Kᵀ * K) *ᵥ v) = vecNormSq (K *ᵥ v) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, vecNormSq_dotProduct_self]

private lemma dotProduct_transpose_mul_mul {a b : Type*} [Fintype a] [Fintype b]
    (K : Matrix a b ℝ) (M : Matrix a a ℝ) (v : b → ℝ) :
    dotProduct v ((Kᵀ * M * K) *ᵥ v) = dotProduct (K *ᵥ v) (M *ᵥ (K *ᵥ v)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec]

private lemma blockRow_blockRow_mulVec {a b c d : Type*} [Fintype b] [Fintype c] [Fintype d]
    (M₁ : Matrix a b ℝ) (M₂ : Matrix a c ℝ) (M₃ : Matrix a d ℝ)
    (x : b → ℝ) (y : c → ℝ) (z : d → ℝ) :
    blockRow (blockRow M₁ M₂) M₃ *ᵥ Sum.elim (Sum.elim x y) z =
      M₁ *ᵥ x + M₂ *ᵥ y + M₃ *ᵥ z := by
  rw [blockRow_mulVec, blockRow_mulVec]

private lemma dotProduct_lyapBlock
    (A : Matrix n_x n_x ℝ) (B₁ : Matrix n_x n_q ℝ) (B₂ : Matrix n_x n_η ℝ)
    {P dP : Matrix n_x n_x ℝ} (hP : P.IsSymm)
    (χ : n_x → ℝ) (q : n_q → ℝ) (η : n_η → ℝ) :
    let topLeft : Matrix (n_x ⊕ n_q) (n_x ⊕ n_q) ℝ :=
      Matrix.fromBlocks (Aᵀ * P + P * A + dP) (P * B₁) (B₁ᵀ * P) 0
    let topRight : Matrix (n_x ⊕ n_q) n_η ℝ := blockCol (P * B₂) 0
    let botLeft : Matrix n_η (n_x ⊕ n_q) ℝ := blockRow (B₂ᵀ * P) 0
    let lyapBlk := Matrix.fromBlocks topLeft topRight botLeft (-1)
    let v := Sum.elim (Sum.elim χ q) η
    let dχ := A *ᵥ χ + B₁ *ᵥ q + B₂ *ᵥ η
    dotProduct v (lyapBlk *ᵥ v) =
      (dotProduct dχ (P *ᵥ χ) + dotProduct χ (P *ᵥ dχ) + dotProduct χ (dP *ᵥ χ)) -
        vecNormSq η := by
  intro topLeft topRight botLeft lyapBlk v dχ
  have h1 : dotProduct χ ((Aᵀ * P) *ᵥ χ) = dotProduct (A *ᵥ χ) (P *ᵥ χ) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have h2 : dotProduct χ ((P * B₁) *ᵥ q) = dotProduct (B₁ *ᵥ q) (P *ᵥ χ) := by
    rw [← mulVec_mulVec, dotProduct_comm χ (P *ᵥ (B₁ *ᵥ q)), dotProduct_mulVec,
      ← mulVec_transpose, hP.eq]
  have h3 : dotProduct χ ((P * B₂) *ᵥ η) = dotProduct (B₂ *ᵥ η) (P *ᵥ χ) := by
    rw [← mulVec_mulVec, dotProduct_comm χ (P *ᵥ (B₂ *ᵥ η)), dotProduct_mulVec,
      ← mulVec_transpose, hP.eq]
  have h4 : dotProduct q ((B₁ᵀ * P) *ᵥ χ) = dotProduct χ (P *ᵥ (B₁ *ᵥ q)) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← h2, ← mulVec_mulVec]
  have h5 : dotProduct η ((B₂ᵀ * P) *ᵥ χ) = dotProduct χ (P *ᵥ (B₂ *ᵥ η)) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← h3, ← mulVec_mulVec]
  have h6 : dotProduct χ ((P * A) *ᵥ χ) = dotProduct χ (P *ᵥ (A *ᵥ χ)) := by
    rw [← mulVec_mulVec]
  simp only [v, lyapBlk, topLeft, topRight, botLeft, fromBlocks_mulVec, blockCol_mulVec,
    Function.comp_def, Sum.elim_inl, Sum.elim_inr, blockRow_mulVec, dotProduct_sumElim,
    Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg, Matrix.add_mulVec, dotProduct_add,
    Matrix.zero_mulVec, dotProduct_zero, add_zero]
  rw [h1, h2, h3, h4, h5, h6]
  have hdχ1 : dotProduct dχ (P *ᵥ χ) =
      dotProduct (A *ᵥ χ) (P *ᵥ χ) + dotProduct (B₁ *ᵥ q) (P *ᵥ χ) +
        dotProduct (B₂ *ᵥ η) (P *ᵥ χ) := by
    simp only [dχ, add_dotProduct]
  have hdχ2 : dotProduct χ (P *ᵥ dχ) =
      dotProduct χ (P *ᵥ (A *ᵥ χ)) + dotProduct χ (P *ᵥ (B₁ *ᵥ q)) +
        dotProduct χ (P *ᵥ (B₂ *ᵥ η)) := by
    simp only [dχ, Matrix.mulVec_add, dotProduct_add]
  have hη : vecNormSq η = dotProduct η η := vecNormSq_dotProduct_self η
  rw [hdχ1, hdχ2, hη]
  ring

/-- **Exact quadratic form identity for the 3-block $\mathcal{L}_2$-gain IQC dissipation LMI**:
for symmetric $P$ and any trajectory point $(\chi, q, \eta)$ with
$\dot{\chi} = \mathcal{A}\chi + \mathcal{B}_1 q + \mathcal{B}_2 \eta$,
$r = \mathcal{C}_1\chi + \mathcal{D}_{11} q + \mathcal{D}_{12} \eta$, and
$z = \mathcal{C}_2\chi + \mathcal{D}_{21} q + \mathcal{D}_{22} \eta$,
$$v^T \mathcal{L}(P, \partial P, \gamma, \lambda) v =
\bigl(\dot{\chi}^T P \chi + \chi^T P \dot{\chi} + \chi^T \partial P\,\chi\bigr)
- \|\eta\|_2^2 + \frac{1}{\gamma^2} \|z\|_2^2 + \lambda \, r^T M r.$$ -/
theorem dotProduct_l2DissipationMatrix
    (A : Matrix n_x n_x ℝ) (B₁ : Matrix n_x n_q ℝ) (B₂ : Matrix n_x n_η ℝ)
    (C₁ : Matrix n_r n_x ℝ) (D₁₁ : Matrix n_r n_q ℝ) (D₁₂ : Matrix n_r n_η ℝ)
    (C₂ : Matrix n_z n_x ℝ) (D₂₁ : Matrix n_z n_q ℝ) (D₂₂ : Matrix n_z n_η ℝ)
    {P : Matrix n_x n_x ℝ} (hP : P.IsSymm) (dP : Matrix n_x n_x ℝ)
    (M : Matrix n_r n_r ℝ) (γ lam : ℝ)
    (χ : n_x → ℝ) (q : n_q → ℝ) (η : n_η → ℝ) :
    let v := Sum.elim (Sum.elim χ q) η
    let dχ := A *ᵥ χ + B₁ *ᵥ q + B₂ *ᵥ η
    let r := C₁ *ᵥ χ + D₁₁ *ᵥ q + D₁₂ *ᵥ η
    let z := C₂ *ᵥ χ + D₂₁ *ᵥ q + D₂₂ *ᵥ η
    dotProduct v (l2DissipationMatrix A B₁ B₂ C₁ D₁₁ D₁₂ C₂ D₂₁ D₂₂ P dP M γ lam *ᵥ v) =
      (dotProduct dχ (P *ᵥ χ) + dotProduct χ (P *ᵥ dχ) + dotProduct χ (dP *ᵥ χ)) -
        vecNormSq η + (1 / γ ^ 2) * vecNormSq z + lam * dotProduct r (M *ᵥ r) := by
  intro v dχ r z
  have hlyap := dotProduct_lyapBlock A B₁ B₂ hP (dP := dP) χ q η
  let c2Row : Matrix n_z ((n_x ⊕ n_q) ⊕ n_η) ℝ := blockRow (blockRow C₂ D₂₁) D₂₂
  let c1Row : Matrix n_r ((n_x ⊕ n_q) ⊕ n_η) ℝ := blockRow (blockRow C₁ D₁₁) D₁₂
  have hc2 : dotProduct v ((c2Rowᵀ * c2Row) *ᵥ v) = vecNormSq z := by
    rw [dotProduct_transpose_mul_self]
    simp [c2Row, v, z, blockRow_blockRow_mulVec]
  have hc1 : dotProduct v ((c1Rowᵀ * M * c1Row) *ᵥ v) = dotProduct r (M *ᵥ r) := by
    rw [dotProduct_transpose_mul_mul]
    simp [c1Row, v, r, blockRow_blockRow_mulVec]
  simp only [l2DissipationMatrix, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul]
  change _ + (1 / γ ^ 2) * dotProduct v ((c2Rowᵀ * c2Row) *ᵥ v) +
    lam * dotProduct v ((c1Rowᵀ * M * c1Row) *ᵥ v) = _
  rw [hlyap, hc2, hc1]

/-- Exact quadratic form identity for `l2ToLInfDissipationMatrix`. -/
theorem dotProduct_l2ToLInfDissipationMatrix
    (A : Matrix n_x n_x ℝ) (B₁ : Matrix n_x n_q ℝ) (B₂ : Matrix n_x n_η ℝ)
    (C₁ : Matrix n_r n_x ℝ) (D₁₁ : Matrix n_r n_q ℝ) (D₁₂ : Matrix n_r n_η ℝ)
    {P : Matrix n_x n_x ℝ} (hP : P.IsSymm) (dP : Matrix n_x n_x ℝ)
    (M : Matrix n_r n_r ℝ) (lam : ℝ)
    (χ : n_x → ℝ) (q : n_q → ℝ) (η : n_η → ℝ) :
    let v := Sum.elim (Sum.elim χ q) η
    let dχ := A *ᵥ χ + B₁ *ᵥ q + B₂ *ᵥ η
    let r := C₁ *ᵥ χ + D₁₁ *ᵥ q + D₁₂ *ᵥ η
    dotProduct v (l2ToLInfDissipationMatrix A B₁ B₂ C₁ D₁₁ D₁₂ P dP M lam *ᵥ v) =
      (dotProduct dχ (P *ᵥ χ) + dotProduct χ (P *ᵥ dχ) + dotProduct χ (dP *ᵥ χ)) -
        vecNormSq η + lam * dotProduct r (M *ᵥ r) := by
  intro v dχ r
  have hlyap := dotProduct_lyapBlock A B₁ B₂ hP (dP := dP) χ q η
  let c1Row : Matrix n_r ((n_x ⊕ n_q) ⊕ n_η) ℝ := blockRow (blockRow C₁ D₁₁) D₁₂
  have hc1 : dotProduct v ((c1Rowᵀ * M * c1Row) *ᵥ v) = dotProduct r (M *ᵥ r) := by
    rw [dotProduct_transpose_mul_mul]
    simp [c1Row, v, r, blockRow_blockRow_mulVec]
  simp only [l2ToLInfDissipationMatrix, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul]
  change _ + lam * dotProduct v ((c1Rowᵀ * M * c1Row) *ᵥ v) = _
  rw [hlyap, hc1]

end DissipationMatrices

/-! ### 3. Finite- and infinite-horizon $\mathcal{L}_2$-gain theorem -/

section L2GainTheorem

variable {n_x : Type*} [Fintype n_x]

/-- **Integral dissipation bound**: along any trajectory on `[0, T]` starting at `χ 0 = 0`, if
`P T` is positive semidefinite, `γ > 0`, `λ ≥ 0`,
$\dot{V}(t) \le (1 - \varepsilon)\|\eta(t)\|_2^2 - \frac{1}{\gamma^2}\|z(t)\|_2^2 - \lambda w(t)$,
and $\int_0^T w(\tau)\,d\tau \ge 0$, then
$\int_0^T \|z(\tau)\|_2^2\,d\tau \le
(1 - \varepsilon)\gamma^2 \int_0^T \|\eta(\tau)\|_2^2\,d\tau$. -/
theorem truncatedVecL2EnergySq_le_of_storage_dissipation
    {n_z n_η : Type*} [Fintype n_z] [Fintype n_η]
    {P : ℝ → Matrix n_x n_x ℝ} {χ : ℝ → n_x → ℝ} {V' w : ℝ → ℝ}
    {z : ℝ → n_z → ℝ} {η : ℝ → n_η → ℝ}
    {γ lam eps T : ℝ}
    (hT : 0 ≤ T) (hγ : 0 < γ) (hlam : 0 ≤ lam)
    (hχ0 : χ 0 = 0)
    (hPT : (P T).PosSemidef)
    (hderiv : ∀ t ∈ Set.uIcc 0 T,
      HasDerivAt (fun τ ↦ dotProduct (χ τ) (P τ *ᵥ χ τ)) (V' t) t)
    (hV'_int : IntervalIntegrable V' volume 0 T)
    (hz_int : IntervalIntegrable (fun τ ↦ vecNormSq (z τ)) volume 0 T)
    (hη_int : IntervalIntegrable (fun τ ↦ vecNormSq (η τ)) volume 0 T)
    (hw_int : IntervalIntegrable w volume 0 T)
    (hdiss : ∀ τ, 0 ≤ τ → τ ≤ T →
      V' τ ≤ (1 - eps) * vecNormSq (η τ) - (1 / γ ^ 2) * vecNormSq (z τ) - lam * w τ)
    (hw_nonneg : 0 ≤ ∫ τ in (0 : ℝ)..T, w τ) :
    truncatedVecL2EnergySq z T ≤ (1 - eps) * γ ^ 2 * truncatedVecL2EnergySq η T := by
  have hftc : (∫ τ in (0 : ℝ)..T, V' τ) =
      dotProduct (χ T) (P T *ᵥ χ T) - dotProduct (χ 0) (P 0 *ᵥ χ 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hV'_int
  have hV0 : dotProduct (χ 0) (P 0 *ᵥ χ 0) = 0 := by simp [hχ0]
  have hVT : 0 ≤ dotProduct (χ T) (P T *ᵥ χ T) := by
    simpa only [star_trivial] using hPT.dotProduct_mulVec_nonneg (χ T)
  have hrhs_int : IntervalIntegrable
      (fun τ ↦ (1 - eps) * vecNormSq (η τ) - (1 / γ ^ 2) * vecNormSq (z τ) - lam * w τ)
      volume 0 T :=
    ((hη_int.const_mul (1 - eps)).sub (hz_int.const_mul (1 / γ ^ 2))).sub (hw_int.const_mul lam)
  have hint_le : (∫ τ in (0 : ℝ)..T, V' τ) ≤
      ∫ τ in (0 : ℝ)..T,
        ((1 - eps) * vecNormSq (η τ) - (1 / γ ^ 2) * vecNormSq (z τ) - lam * w τ) := by
    refine intervalIntegral.integral_mono_on hT hV'_int hrhs_int fun τ hτ ↦ ?_
    exact hdiss τ hτ.1 hτ.2
  have hsplit1 :
      (∫ τ in (0 : ℝ)..T,
        ((1 - eps) * vecNormSq (η τ) - (1 / γ ^ 2) * vecNormSq (z τ) - lam * w τ)) =
        (∫ τ in (0 : ℝ)..T,
          ((1 - eps) * vecNormSq (η τ) - (1 / γ ^ 2) * vecNormSq (z τ))) -
          ∫ τ in (0 : ℝ)..T, lam * w τ :=
    intervalIntegral.integral_sub
      ((hη_int.const_mul (1 - eps)).sub (hz_int.const_mul (1 / γ ^ 2)))
      (hw_int.const_mul lam)
  have hsplit2 :
      (∫ τ in (0 : ℝ)..T,
        ((1 - eps) * vecNormSq (η τ) - (1 / γ ^ 2) * vecNormSq (z τ))) =
        (∫ τ in (0 : ℝ)..T, (1 - eps) * vecNormSq (η τ)) -
          ∫ τ in (0 : ℝ)..T, (1 / γ ^ 2) * vecNormSq (z τ) :=
    intervalIntegral.integral_sub (hη_int.const_mul (1 - eps)) (hz_int.const_mul (1 / γ ^ 2))
  simp only [intervalIntegral.integral_const_mul] at hsplit1 hsplit2
  have hlamw : 0 ≤ lam * ∫ τ in (0 : ℝ)..T, w τ := mul_nonneg hlam hw_nonneg
  have hmain : (1 / γ ^ 2) * truncatedVecL2EnergySq z T ≤
      (1 - eps) * truncatedVecL2EnergySq η T := by
    simp only [truncatedVecL2EnergySq_def]
    linarith
  have hγ2 : 0 < γ ^ 2 := sq_pos_of_pos hγ
  have hmul := mul_le_mul_of_nonneg_left hmain hγ2.le
  calc truncatedVecL2EnergySq z T
      = γ ^ 2 * ((1 / γ ^ 2) * truncatedVecL2EnergySq z T) := by
          field_simp [hγ2.ne']
    _ ≤ γ ^ 2 * ((1 - eps) * truncatedVecL2EnergySq η T) := hmul
    _ = (1 - eps) * γ ^ 2 * truncatedVecL2EnergySq η T := by ring

/-- **Infinite-horizon $\mathcal{L}_2$-gain theorem**: under the hypotheses of
`truncatedVecL2EnergySq_le_of_storage_dissipation` for all `T ≥ 0` with `0 ≤ 1 - eps`,
if `z` and `η` belong to $\mathcal{L}_2$, then
`vecL2Norm z ≤ Real.sqrt (1 - eps) * γ * vecL2Norm η` (in particular `vecL2Norm z ≤ γ * vecL2Norm η`
when `eps = 0`). -/
theorem vecL2Norm_le_of_storage_dissipation
    {n_z n_η : Type*} [Fintype n_z] [Fintype n_η]
    {γ eps : ℝ} (hγ : 0 < γ) (heps1 : eps ≤ 1)
    {z : ℝ → n_z → ℝ} {η : ℝ → n_η → ℝ}
    (hz : IsVecL2Signal z) (hη : IsVecL2Signal η)
    (hbound : ∀ T : ℝ, 0 ≤ T →
      truncatedVecL2EnergySq z T ≤ (1 - eps) * γ ^ 2 * truncatedVecL2EnergySq η T) :
    vecL2Norm z ≤ Real.sqrt (1 - eps) * γ * vecL2Norm η := by
  have h1eps : 0 ≤ 1 - eps := sub_nonneg.mpr heps1
  have hle := vecL2Norm_le_of_truncated_le (mul_nonneg h1eps (sq_nonneg γ)) hz hη hbound
  rwa [Real.sqrt_mul h1eps, Real.sqrt_sq hγ.le] at hle

/-- **Strict $\mathcal{L}_2$-gain theorem**: when a strict margin `0 < eps` holds and
`0 < vecL2Norm η`, `vecL2Norm z < γ * vecL2Norm η`. -/
theorem vecL2Norm_lt_of_strict_storage_dissipation
    {n_z n_η : Type*} [Fintype n_z] [Fintype n_η]
    {γ eps : ℝ} (hγ : 0 < γ) (heps0 : 0 < eps)
    {z : ℝ → n_z → ℝ} {η : ℝ → n_η → ℝ}
    (hz : IsVecL2Signal z) (hη : IsVecL2Signal η) (hη_pos : 0 < vecL2Norm η)
    (hbound : ∀ T : ℝ, 0 ≤ T →
      truncatedVecL2EnergySq z T ≤ (1 - eps) * γ ^ 2 * truncatedVecL2EnergySq η T) :
    vecL2Norm z < γ * vecL2Norm η := by
  by_cases heps1 : 1 ≤ eps
  · have hbound0 :
        ∀ T : ℝ, 0 ≤ T → truncatedVecL2EnergySq z T ≤ 0 * truncatedVecL2EnergySq η T := by
      intro T hT
      have hb := hbound T hT
      have hnonpos : (1 - eps) * γ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr heps1) (sq_nonneg γ)
      have hηnn := truncatedVecL2EnergySq_nonneg η hT
      simp only [zero_mul]
      nlinarith
    have hle0 := vecL2Norm_le_of_truncated_le le_rfl hz hη hbound0
    simp only [Real.sqrt_zero, zero_mul] at hle0
    exact lt_of_le_of_lt hle0 (mul_pos hγ hη_pos)
  · push Not at heps1
    have hle := vecL2Norm_le_of_storage_dissipation hγ heps1.le hz hη hbound
    have hsqrt_lt : Real.sqrt (1 - eps) < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]
      linarith
    have hcoeff : Real.sqrt (1 - eps) * γ < γ := by
      simpa using mul_lt_mul_of_pos_right hsqrt_lt hγ
    exact hle.trans_lt (mul_lt_mul_of_pos_right hcoeff hη_pos)

end L2GainTheorem

/-! ### 4. Schur-complement output bound and energy-to-peak gain -/

section EnergyToPeak

/-- Schur-complement block matrix $\begin{bmatrix} P & C_2^T \\ C_2 & \sigma^2 I \end{bmatrix}$
on `n_x ⊕ n_z`. -/
def schurOutputMatrix {n_x n_z : Type*} [DecidableEq n_z]
    (P : Matrix n_x n_x ℝ) (C₂ : Matrix n_z n_x ℝ) (σ : ℝ) :
    Matrix (n_x ⊕ n_z) (n_x ⊕ n_z) ℝ :=
  Matrix.fromBlocks P C₂ᵀ C₂ (σ ^ 2 • (1 : Matrix n_z n_z ℝ))

theorem schurOutputMatrix_def {n_x n_z : Type*} [DecidableEq n_z]
    (P : Matrix n_x n_x ℝ) (C₂ : Matrix n_z n_x ℝ) (σ : ℝ) :
    schurOutputMatrix P C₂ σ = Matrix.fromBlocks P C₂ᵀ C₂ (σ ^ 2 • (1 : Matrix n_z n_z ℝ)) :=
  by rfl

/-- Symmetry of `schurOutputMatrix P C₂ σ` when `P` is symmetric. -/
theorem schurOutputMatrix_isSymm {n_x n_z : Type*} [DecidableEq n_z]
    {P : Matrix n_x n_x ℝ} (hP : P.IsSymm) (C₂ : Matrix n_z n_x ℝ) (σ : ℝ) :
    (schurOutputMatrix P C₂ σ).IsSymm := by
  rw [schurOutputMatrix_def, IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_transpose,
    Matrix.transpose_smul, Matrix.isSymm_one.eq, hP.eq]

/-- Exact quadratic form of `schurOutputMatrix P C₂ σ` on `(χ, u) : n_x ⊕ n_z → ℝ`:
$$\begin{bmatrix} \chi \\ u \end{bmatrix}^T
\begin{bmatrix} P & C_2^T \\ C_2 & \sigma^2 I \end{bmatrix}
\begin{bmatrix} \chi \\ u \end{bmatrix} =
\chi^T P \chi + 2 \, u^T (C_2 \chi) + \sigma^2 \|u\|_2^2.$$ -/
theorem dotProduct_schurOutputMatrix {n_x n_z : Type*} [Fintype n_x] [Fintype n_z] [DecidableEq n_z]
    (P : Matrix n_x n_x ℝ) (C₂ : Matrix n_z n_x ℝ) (σ : ℝ)
    (χ : n_x → ℝ) (u : n_z → ℝ) :
    dotProduct (Sum.elim χ u) (schurOutputMatrix P C₂ σ *ᵥ Sum.elim χ u) =
      dotProduct χ (P *ᵥ χ) + 2 * dotProduct u (C₂ *ᵥ χ) + σ ^ 2 * vecNormSq u := by
  simp only [schurOutputMatrix, fromBlocks_mulVec, dotProduct_sumElim,
    Matrix.smul_mulVec, Matrix.one_mulVec]
  have hcross : dotProduct χ (C₂ᵀ *ᵥ u) = dotProduct u (C₂ *ᵥ χ) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  change dotProduct χ (P *ᵥ χ + C₂ᵀ *ᵥ u) + dotProduct u (C₂ *ᵥ χ + σ ^ 2 • u) = _
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hcross, vecNormSq_dotProduct_self]
  ring

/-- **Schur-complement output energy bound**: if
$\begin{bmatrix} P & C_2^T \\ C_2 & \sigma^2 I \end{bmatrix} \succeq 0$ and $\sigma > 0$, then
$\|C_2 \chi\|_2^2 \le \sigma^2 \, \chi^T P \chi$ for every state $\chi$. -/
theorem vecNormSq_mulVec_le_of_schurOutputMatrix_posSemidef
    {n_x n_z : Type*} [Fintype n_x] [Fintype n_z] [DecidableEq n_z]
    {P : Matrix n_x n_x ℝ} {C₂ : Matrix n_z n_x ℝ} {σ : ℝ}
    (hσ : 0 < σ) (hschur : (schurOutputMatrix P C₂ σ).PosSemidef) (χ : n_x → ℝ) :
    vecNormSq (C₂ *ᵥ χ) ≤ σ ^ 2 * dotProduct χ (P *ᵥ χ) := by
  let y : n_z → ℝ := C₂ *ᵥ χ
  let u : n_z → ℝ := (-(1 / σ ^ 2)) • y
  have hnonneg : 0 ≤ dotProduct (Sum.elim χ u) (schurOutputMatrix P C₂ σ *ᵥ Sum.elim χ u) := by
    simpa only [star_trivial] using hschur.dotProduct_mulVec_nonneg (Sum.elim χ u)
  rw [dotProduct_schurOutputMatrix] at hnonneg
  have hu_dot : dotProduct u y = -(1 / σ ^ 2) * vecNormSq y := by
    simp only [u, y, smul_dotProduct, smul_eq_mul, vecNormSq_dotProduct_self]
  have hu_norm : vecNormSq u = (1 / σ ^ 2) ^ 2 * vecNormSq y := by
    rw [vecNormSq_smul, neg_sq]
  have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  have hid : dotProduct χ (P *ᵥ χ) + 2 * dotProduct u y + σ ^ 2 * vecNormSq u =
      dotProduct χ (P *ᵥ χ) - (1 / σ ^ 2) * vecNormSq y := by
    rw [hu_dot, hu_norm]
    field_simp [hσ2]
    ring
  have h1 : (1 / σ ^ 2) * vecNormSq y ≤ dotProduct χ (P *ᵥ χ) := by
    change dotProduct χ (P *ᵥ χ) + 2 * dotProduct u y + σ ^ 2 * vecNormSq u ≥ 0 at hnonneg
    linarith [hid, hnonneg]
  have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg σ)
  calc vecNormSq y = σ ^ 2 * ((1 / σ ^ 2) * vecNormSq y) := by field_simp [hσ2]
    _ ≤ σ ^ 2 * dotProduct χ (P *ᵥ χ) := hmul

/-- **Strict Schur-complement output energy bound**: if `schurOutputMatrix P C₂ σ` is strictly
positive definite, `σ > 0`, and `χ ≠ 0`, then
`vecNormSq (C₂ *ᵥ χ) < σ ^ 2 * dotProduct χ (P *ᵥ χ)`. -/
theorem vecNormSq_mulVec_lt_of_schurOutputMatrix_posDef
    {n_x n_z : Type*} [Fintype n_x] [Fintype n_z] [DecidableEq n_z]
    {P : Matrix n_x n_x ℝ} {C₂ : Matrix n_z n_x ℝ} {σ : ℝ}
    (hσ : 0 < σ) (hschur : (schurOutputMatrix P C₂ σ).PosDef)
    {χ : n_x → ℝ} (hχ : χ ≠ 0) :
    vecNormSq (C₂ *ᵥ χ) < σ ^ 2 * dotProduct χ (P *ᵥ χ) := by
  let y : n_z → ℝ := C₂ *ᵥ χ
  let u : n_z → ℝ := (-(1 / σ ^ 2)) • y
  have hne : Sum.elim χ u ≠ 0 := fun h ↦ hχ <| by
    ext i
    exact congr_fun h (Sum.inl i)
  have hpos : 0 < dotProduct (Sum.elim χ u) (schurOutputMatrix P C₂ σ *ᵥ Sum.elim χ u) := by
    simpa only [star_trivial] using hschur.dotProduct_mulVec_pos hne
  rw [dotProduct_schurOutputMatrix] at hpos
  have hu_dot : dotProduct u y = -(1 / σ ^ 2) * vecNormSq y := by
    simp only [u, y, smul_dotProduct, smul_eq_mul, vecNormSq_dotProduct_self]
  have hu_norm : vecNormSq u = (1 / σ ^ 2) ^ 2 * vecNormSq y := by
    rw [vecNormSq_smul, neg_sq]
  have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  have hid : dotProduct χ (P *ᵥ χ) + 2 * dotProduct u y + σ ^ 2 * vecNormSq u =
      dotProduct χ (P *ᵥ χ) - (1 / σ ^ 2) * vecNormSq y := by
    rw [hu_dot, hu_norm]
    field_simp [hσ2]
    ring
  have h1 : (1 / σ ^ 2) * vecNormSq y < dotProduct χ (P *ᵥ χ) := by
    change 0 < dotProduct χ (P *ᵥ χ) + 2 * dotProduct u y + σ ^ 2 * vecNormSq u at hpos
    linarith [hid, hpos]
  have hmul := mul_lt_mul_of_pos_left h1 (sq_pos_of_pos hσ)
  calc vecNormSq y = σ ^ 2 * ((1 / σ ^ 2) * vecNormSq y) := by field_simp [hσ2]
    _ < σ ^ 2 * dotProduct χ (P *ᵥ χ) := hmul

/-- **Energy-to-peak ($\mathcal{L}_2 \to \mathcal{L}_\infty$) gain theorem**: when
$z(t) = C_2(t)\chi(t)$ (zero output feedthrough), $\chi(0) = 0$,
$\dot{V}(t) \le (1 - \varepsilon)\|\eta(t)\|_2^2 - \lambda w(t)$ with $\lambda \ge 0$,
$\int_0^T w(\tau)\,d\tau \ge 0$, and `schurOutputMatrix (P T) (C₂ T) σ` is positive semidefinite
for all `T ≥ 0` with `σ > 0`, we have
`vecLInfNorm z < σ * vecL2Norm η` whenever `0 < eps` and `0 < vecL2Norm η`. -/
theorem vecLInfNorm_lt_of_strict_storage_dissipation
    {n_x n_z n_η : Type*} [Fintype n_x] [Fintype n_z] [Fintype n_η] [DecidableEq n_z]
    {P : ℝ → Matrix n_x n_x ℝ} {C₂ : ℝ → Matrix n_z n_x ℝ}
    {χ : ℝ → n_x → ℝ} {V' w : ℝ → ℝ}
    {z : ℝ → n_z → ℝ} {η : ℝ → n_η → ℝ}
    {σ lam eps : ℝ}
    (hσ : 0 < σ) (hlam : 0 ≤ lam) (heps0 : 0 < eps)
    (hχ0 : χ 0 = 0)
    (hz_eq : ∀ t, 0 ≤ t → z t = C₂ t *ᵥ χ t)
    (hschur : ∀ T, 0 ≤ T → (schurOutputMatrix (P T) (C₂ T) σ).PosSemidef)
    (hderiv : ∀ T, 0 ≤ T → ∀ t ∈ Set.uIcc 0 T,
      HasDerivAt (fun τ ↦ dotProduct (χ τ) (P τ *ᵥ χ τ)) (V' t) t)
    (hV'_int : ∀ T, 0 ≤ T → IntervalIntegrable V' volume 0 T)
    (hη_int : ∀ T, 0 ≤ T → IntervalIntegrable (fun τ ↦ vecNormSq (η τ)) volume 0 T)
    (hw_int : ∀ T, 0 ≤ T → IntervalIntegrable w volume 0 T)
    (hdiss : ∀ τ, 0 ≤ τ → V' τ ≤ (1 - eps) * vecNormSq (η τ) - lam * w τ)
    (hw_nonneg : ∀ T, 0 ≤ T → 0 ≤ ∫ τ in (0 : ℝ)..T, w τ)
    (hη : IsVecL2Signal η) (hη_pos : 0 < vecL2Norm η) :
    vecLInfNorm z < σ * vecL2Norm η := by
  have hVT_bound : ∀ T : ℝ, 0 ≤ T →
      dotProduct (χ T) (P T *ᵥ χ T) ≤ (1 - eps) * truncatedVecL2EnergySq η T := by
    intro T hT
    have hftc : (∫ τ in (0 : ℝ)..T, V' τ) =
        dotProduct (χ T) (P T *ᵥ χ T) - dotProduct (χ 0) (P 0 *ᵥ χ 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (hderiv T hT) (hV'_int T hT)
    have hV0 : dotProduct (χ 0) (P 0 *ᵥ χ 0) = 0 := by simp [hχ0]
    have hrhs_int : IntervalIntegrable (fun τ ↦ (1 - eps) * vecNormSq (η τ) - lam * w τ)
        volume 0 T :=
      ((hη_int T hT).const_mul (1 - eps)).sub ((hw_int T hT).const_mul lam)
    have hint_le : (∫ τ in (0 : ℝ)..T, V' τ) ≤
        ∫ τ in (0 : ℝ)..T, ((1 - eps) * vecNormSq (η τ) - lam * w τ) :=
      intervalIntegral.integral_mono_on hT (hV'_int T hT) hrhs_int fun τ hτ ↦ hdiss τ hτ.1
    rw [intervalIntegral.integral_sub ((hη_int T hT).const_mul (1 - eps))
      ((hw_int T hT).const_mul lam), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hint_le
    have hlamw : 0 ≤ lam * ∫ τ in (0 : ℝ)..T, w τ := mul_nonneg hlam (hw_nonneg T hT)
    simp only [truncatedVecL2EnergySq_def]
    linarith
  by_cases heps1 : 1 ≤ eps
  · have hz0 : ∀ T : ℝ, 0 ≤ T → vecNormSq (z T) ≤ 0 ^ 2 := by
      intro T hT
      have hschur_le : vecNormSq (z T) ≤ σ ^ 2 * dotProduct (χ T) (P T *ᵥ χ T) := by
        rw [hz_eq T hT]
        exact vecNormSq_mulVec_le_of_schurOutputMatrix_posSemidef hσ (hschur T hT) (χ T)
      have h1 : (1 - eps) * truncatedVecL2EnergySq η T ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr heps1) (truncatedVecL2EnergySq_nonneg η hT)
      have hVT_nonpos : dotProduct (χ T) (P T *ᵥ χ T) ≤ 0 := (hVT_bound T hT).trans h1
      have hmul : σ ^ 2 * dotProduct (χ T) (P T *ᵥ χ T) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg σ) hVT_nonpos
      linarith
    exact lt_of_le_of_lt (vecLInfNorm_le_of_forall_normSq_le le_rfl hz0) (mul_pos hσ hη_pos)
  · push Not at heps1
    have h1eps_pos : 0 < 1 - eps := sub_pos.mpr heps1
    have hpt : ∀ T : ℝ, 0 ≤ T →
        vecNormSq (z T) ≤ (1 - eps) * σ ^ 2 * (vecL2EnergySq η).toReal := by
      intro T hT
      have hschur_le : vecNormSq (z T) ≤ σ ^ 2 * dotProduct (χ T) (P T *ᵥ χ T) := by
        rw [hz_eq T hT]
        exact vecNormSq_mulVec_le_of_schurOutputMatrix_posSemidef hσ (hschur T hT) (χ T)
      have htrunc_le : truncatedVecL2EnergySq η T ≤ (vecL2EnergySq η).toReal := by
        have hof := ofReal_truncatedVecL2EnergySq_le_vecL2EnergySq hT (hη_int T hT)
        have htr := ENNReal.toReal_mono ((isVecL2Signal_iff η).mp hη).2.ne hof
        rwa [ENNReal.toReal_ofReal (truncatedVecL2EnergySq_nonneg η hT)] at htr
      have hVT_global : dotProduct (χ T) (P T *ᵥ χ T) ≤ (1 - eps) * (vecL2EnergySq η).toReal :=
        (hVT_bound T hT).trans (mul_le_mul_of_nonneg_left htrunc_le h1eps_pos.le)
      calc vecNormSq (z T) ≤ σ ^ 2 * dotProduct (χ T) (P T *ᵥ χ T) := hschur_le
        _ ≤ σ ^ 2 * ((1 - eps) * (vecL2EnergySq η).toReal) :=
            mul_le_mul_of_nonneg_left hVT_global (sq_nonneg σ)
        _ = (1 - eps) * σ ^ 2 * (vecL2EnergySq η).toReal := by ring
    have hr_lt : (1 - eps) * σ ^ 2 * (vecL2EnergySq η).toReal < (σ * vecL2Norm η) ^ 2 := by
      have hη_sq : vecL2Norm η ^ 2 = (vecL2EnergySq η).toReal := sq_vecL2Norm η
      have hη_e_pos : 0 < (vecL2EnergySq η).toReal := by
        rw [← hη_sq]
        exact sq_pos_of_pos hη_pos
      have hcoeff_pos : 0 < σ ^ 2 * (vecL2EnergySq η).toReal :=
        mul_pos (sq_pos_of_pos hσ) hη_e_pos
      have hid_rhs : (σ * vecL2Norm η) ^ 2 = σ ^ 2 * (vecL2EnergySq η).toReal := by
        rw [mul_pow, hη_sq]
      rw [hid_rhs]
      nlinarith
    exact vecLInfNorm_lt_of_forall_normSq_le (mul_pos hσ hη_pos) hr_lt hpt

end EnergyToPeak

end PaperLib.Dynamics
