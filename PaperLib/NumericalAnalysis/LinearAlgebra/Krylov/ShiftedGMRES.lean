module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.FlexibleGMRES
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Multipreconditioned GMRES for Shifted Linear Systems (MPGMRES-Sh)

Algebraic and Euclidean theory of Bakhos, Saibaba, Szyld, Bitan, and Kitanidis's (2017)
Multipreconditioned GMRES method for shifted linear systems (`MPGMRES-Sh`) solving families of
shifted real linear systems $(A_1 + \sigma A_2) x(\sigma) = d$ across arbitrary shifts
$\sigma \in \mathbb{R}$ from a single shift-independent search basis $Z$:

1. **Shifted matrix pencils, row zero-padding, and shifted Hessenberg compression
   (`Matrix.shiftedPencil`, `Matrix.padBottomZeroRows`, `Matrix.shiftedMPHessenberg`)**: affine
   pencil $A_1 + \sigma A_2$ and shift-splitting identities for right preconditioners, bottom-row
   zero-padding $\tilde{E} = \bigl[\begin{smallmatrix} E \\ 0 \end{smallmatrix}\bigr]$ satisfying
   $V_{[r]} E = V \tilde{E}$, and shifted multipreconditioned Hessenberg matrix
   $\bar{H}(\sigma; T) = \tilde{E} + \bar{H}(\sigma I - T)$ with rectangular upper Hessenberg
   preservation under diagonal $T$.
2. **Selective and complete MPGMRES-Sh block constructors (`Matrix.selectiveShiftDiag`,
   `Matrix.selectiveOnesSelector`, `Matrix.selectivePrecondStep`, `Matrix.completeShiftDiag`,
   `Matrix.completeOnesSelector`, `Matrix.completePrecondStep`)**: concrete $m$-step selective
   MPGMRES-Sh shift-diagonal, all-ones block selector, and preconditioned search-direction basis
   satisfying $A_1 Z + A_2 Z T_m = V_{[m]} E_m$, together with single-step complete MPGMRES-Sh
   Kronecker blocks $T^{(k)} \cong \mathrm{diag}(\tau) \otimes I_{n_p^{k-1}}$ and
   $E^{(k)} \cong \mathbf{1}_{n_p}^{\mathsf{T}} \otimes I_{n_p^{k-1}}$ satisfying
   $A_1 Z^{(k)} + A_2 Z^{(k)} T^{(k)} = V^{(k)} E^{(k)}$.
3. **Shifted multipreconditioned Arnoldi decomposition and Euclidean residual isometry
   (`Matrix.IsShiftedMPArnoldi`)**: shift-independent Arnoldi relation
   $(A_1 + \sigma A_2) Z = V \bar{H}(\sigma; T)$ valid simultaneously for all
   $\sigma \in \mathbb{R}$,
   Galerkin compression $V^{\mathsf{T}} (A_1 + \sigma A_2) Z = \bar{H}(\sigma; T)$, bridge to
   `Matrix.IsFlexibleArnoldi`, and exact Euclidean residual reduction
   $\|d - (A_1 + \sigma A_2) Z y\|_2 = \|\|d\|_2 e_0 - \bar{H}(\sigma; T) y\|_2$.
4. **MPGMRES-Sh minimum-norm least-squares iterate and exact $1$-step convergence at preconditioner
   shifts (`Matrix.shiftedMpgmresCoeff`, `Matrix.shiftedMpgmresApprox`)**: minimum-norm
   pseudoinverse coefficients $y(\sigma) = \bar{H}(\sigma; T)^+ (\|d\|_2 e_0)$, global residual
   minimization over $\mathrm{range}(Z)$ and residual bound $\le \|d\|_2$ for all
   $\sigma \in \mathbb{R}$, exact $1$-step zero residual at every preconditioner shift
   $\sigma = \tau_j$ in selective MPGMRES-Sh, and concrete `Fin 2` separation witnesses with two
   distinct preconditioner shifts $\tau_0 \ne \tau_1$.

## Main declarations

* `Matrix.shiftedPencil`, `Matrix.shiftedPencil_sub_shiftedPencil`,
  `Matrix.shiftedPencil_mul_of_mul_eq_one`, `Matrix.padBottomZeroRows`,
  `Matrix.firstCols_mul_eq_mul_padBottomZeroRows`, `Matrix.shiftedMPHessenberg`,
  `Matrix.shiftedMPHessenberg_sub_shiftedMPHessenberg`,
  `Matrix.isRectUpperHessenberg_shiftedMPHessenberg_diagonal`.
* `Matrix.selectiveShiftDiag`, `Matrix.selectiveOnesSelector`, `Matrix.selectivePrecondStep`,
  `Matrix.mul_selectivePrecondStep_add_mul_selectiveShiftDiag`,
  `Matrix.mul_selectivePrecondStep_add_mul_selectiveShiftDiag_firstCols`,
  `Matrix.completeShiftDiag`, `Matrix.completeShiftDiag_eq_submatrix_kronecker`,
  `Matrix.completeOnesSelector`, `Matrix.completeOnesSelector_eq_submatrix_kronecker`,
  `Matrix.completePrecondStep`, `Matrix.mul_completePrecondStep_add_mul_completeShiftDiag`.
* `Matrix.IsShiftedMPArnoldi`, `Matrix.IsShiftedMPArnoldi.of_selectivePrecondStep`,
  `Matrix.IsShiftedMPArnoldi.shifted_arnoldi_eq`,
  `Matrix.IsShiftedMPArnoldi.transpose_mul_shifted_mul`,
  `Matrix.IsShiftedMPArnoldi.isFlexibleArnoldi_shiftedPencil`,
  `Matrix.IsShiftedMPArnoldi.sub_toEuclideanLin_eq`,
  `Matrix.IsShiftedMPArnoldi.norm_sub_toEuclideanLin_eq`,
  `Matrix.IsShiftedMPArnoldi.forall_norm_sub_le_iff_isLeastSquaresSol`.
* `Matrix.shiftedMpgmresCoeff`, `Matrix.shiftedMpgmresCoeff_eq_fgmresCoeff`,
  `Matrix.shiftedMpgmresApprox`, `Matrix.shiftedMpgmresApprox_eq_fgmresUpdate`,
  `Matrix.IsShiftedMPArnoldi.norm_sub_shiftedMpgmresApprox_le`,
  `Matrix.IsShiftedMPArnoldi.isLeast_norm_sub_shiftedMpgmresApprox`,
  `Matrix.IsShiftedMPArnoldi.norm_sub_shiftedMpgmresApprox_le_norm`,
  `Matrix.IsShiftedMPArnoldi.sub_shiftedMpgmresApprox_eq_zero_iff`,
  `Matrix.selectivePrecondStep_exact_coord_at_shift`,
  `Matrix.exists_mulVec_selectivePrecondStep_eq_at_shift`,
  `Matrix.IsShiftedMPArnoldi.sub_shiftedMpgmresApprox_eq_zero_at_precond_shift`,
  `Matrix.exists_isShiftedMPArnoldi_and_not_fin_two`.
-/

public section

namespace Matrix

open scoped Matrix Kronecker

/-! ### 1. Shifted pencils, row zero-padding, and shifted Hessenberg compression -/

section ShiftedPencil

/-- The affine shifted matrix pencil $A_1 + \sigma A_2 \in M_{n \times n}(\mathbb{R})$ at shift
parameter $\sigma \in \mathbb{R}$. -/
def shiftedPencil {n : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A₁ + σ • A₂

/-- Definitional expansion of `Matrix.shiftedPencil`. -/
theorem shiftedPencil_def {n : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) :
    shiftedPencil A₁ A₂ σ = A₁ + σ • A₂ := by rfl

@[simp, grind =] theorem shiftedPencil_apply {n : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ)
    (i j : Fin n) : shiftedPencil A₁ A₂ σ i j = A₁ i j + σ * A₂ i j := by rfl

/-- At shift $\sigma = 0$, `shiftedPencil A₁ A₂ 0` equals $A_1$. -/
@[simp, grind =] theorem shiftedPencil_zero {n : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ) :
    shiftedPencil A₁ A₂ 0 = A₁ := by simp [shiftedPencil_def]

/-- The difference of a shifted pencil at two shifts $\sigma_1, \sigma_2$ equals
$(\sigma_1 - \sigma_2) A_2$. -/
theorem shiftedPencil_sub_shiftedPencil {n : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ)
    (σ₁ σ₂ : ℝ) : shiftedPencil A₁ A₂ σ₁ - shiftedPencil A₁ A₂ σ₂ = (σ₁ - σ₂) • A₂ := by
  ext i j; simp [shiftedPencil_apply]; ring

/-- Shift-recentering identity: $A_1 + \sigma A_2 = (A_1 + \tau A_2) + (\sigma - \tau) A_2$. -/
theorem shiftedPencil_eq_add_sub_smul {n : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ) (σ τ : ℝ) :
    shiftedPencil A₁ A₂ σ = shiftedPencil A₁ A₂ τ + (σ - τ) • A₂ := by
  ext i j; simp [shiftedPencil_apply]; ring

/-- Right-preconditioned shift-splitting identity: if $(A_1 + \tau A_2) P^{-1} = I_n$, then
$(A_1 + \sigma A_2) P^{-1} = I_n + (\sigma - \tau) A_2 P^{-1}$ for every shift $\sigma$. -/
theorem shiftedPencil_mul_of_mul_eq_one {n : ℕ} {A₁ A₂ PInv : Matrix (Fin n) (Fin n) ℝ} {τ : ℝ}
    (hP : (A₁ + τ • A₂) * PInv = 1) (σ : ℝ) :
    shiftedPencil A₁ A₂ σ * PInv = 1 + (σ - τ) • (A₂ * PInv) := by
  rw [shiftedPencil_eq_add_sub_smul A₁ A₂ σ τ, Matrix.add_mul, shiftedPencil_def, hP,
    Matrix.smul_mul]

end ShiftedPencil

section PadAndShiftedHessenberg

/-- Bottom-row zero-padding $\tilde{E} = \bigl[\begin{smallmatrix} E \\ 0 \end{smallmatrix}\bigr]
\in M_{(r+1) \times q}(\mathbb{R})$, placing `E` in the top `r` rows (`Fin.castSucc`) and `0` in
the bottom row (`Fin.last r`). -/
def padBottomZeroRows {r q : ℕ} (E : Matrix (Fin r) (Fin q) ℝ) : Matrix (Fin (r + 1)) (Fin q) ℝ :=
  Matrix.of fun i j ↦ Fin.lastCases 0 (fun i' ↦ E i' j) i

/-- Definitional expansion of `Matrix.padBottomZeroRows`. -/
theorem padBottomZeroRows_def {r q : ℕ} (E : Matrix (Fin r) (Fin q) ℝ) :
    padBottomZeroRows E = Matrix.of fun i j ↦ Fin.lastCases 0 (fun i' ↦ E i' j) i := by rfl

@[simp, grind =] theorem padBottomZeroRows_apply_castSucc {r q : ℕ} (E : Matrix (Fin r) (Fin q) ℝ)
    (i : Fin r) (j : Fin q) : padBottomZeroRows E i.castSucc j = E i j := by
  simp [padBottomZeroRows_def]

@[simp, grind =] theorem padBottomZeroRows_apply_last {r q : ℕ} (E : Matrix (Fin r) (Fin q) ℝ)
    (j : Fin q) : padBottomZeroRows E (Fin.last r) j = 0 := by
  simp [padBottomZeroRows_def]

@[simp, grind =] theorem padBottomZeroRows_zero {r q : ℕ} :
    padBottomZeroRows (0 : Matrix (Fin r) (Fin q) ℝ) = 0 := by
  ext i j; cases i using Fin.lastCases <;> simp

/-- For square $E \in M_{q \times q}(\mathbb{R})$, the leading square block of
`padBottomZeroRows E` recovers `E`. -/
@[simp, grind =] theorem topSquare_padBottomZeroRows {q : ℕ} (E : Matrix (Fin q) (Fin q) ℝ) :
    (padBottomZeroRows E).topSquare = E := by
  ext i j; simp

/-- Multiplying the leading `r` columns `V.firstCols` of $V \in M_{n \times (r+1)}(\mathbb{R})$ by
$E \in M_{r \times q}(\mathbb{R})$ equals $V \cdot \mathrm{padBottomZeroRows}(E)$. -/
theorem firstCols_mul_eq_mul_padBottomZeroRows {n r q : ℕ} (V : Matrix (Fin n) (Fin (r + 1)) ℝ)
    (E : Matrix (Fin r) (Fin q) ℝ) :
    V.firstCols * E = V * padBottomZeroRows E := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp

/-- The shifted multipreconditioned Hessenberg matrix
$\bar{H}(\sigma; T) = \mathrm{padBottomZeroRows}(E) + \bar{H}(\sigma I_q - T) \in
M_{(r+1) \times q}(\mathbb{R})$. -/
def shiftedMPHessenberg {r q : ℕ} (E : Matrix (Fin r) (Fin q) ℝ) (T : Matrix (Fin q) (Fin q) ℝ)
    (HBar : Matrix (Fin (r + 1)) (Fin q) ℝ) (σ : ℝ) : Matrix (Fin (r + 1)) (Fin q) ℝ :=
  padBottomZeroRows E + HBar * (σ • 1 - T)

/-- Definitional expansion of `Matrix.shiftedMPHessenberg`. -/
theorem shiftedMPHessenberg_def {r q : ℕ} (E : Matrix (Fin r) (Fin q) ℝ)
    (T : Matrix (Fin q) (Fin q) ℝ) (HBar : Matrix (Fin (r + 1)) (Fin q) ℝ) (σ : ℝ) :
    shiftedMPHessenberg E T HBar σ = padBottomZeroRows E + HBar * (σ • 1 - T) := by rfl

@[simp, grind =] theorem shiftedMPHessenberg_apply {r q : ℕ} (E : Matrix (Fin r) (Fin q) ℝ)
    (T : Matrix (Fin q) (Fin q) ℝ) (HBar : Matrix (Fin (r + 1)) (Fin q) ℝ) (σ : ℝ)
    (i : Fin (r + 1)) (j : Fin q) :
    shiftedMPHessenberg E T HBar σ i j =
      padBottomZeroRows E i j + (HBar * (σ • (1 : Matrix (Fin q) (Fin q) ℝ) - T)) i j := by rfl

/-- At shift $\sigma = 0$, `shiftedMPHessenberg E T HBar 0` equals
`padBottomZeroRows E - HBar * T`. -/
theorem shiftedMPHessenberg_zero {r q : ℕ} (E : Matrix (Fin r) (Fin q) ℝ)
    (T : Matrix (Fin q) (Fin q) ℝ) (HBar : Matrix (Fin (r + 1)) (Fin q) ℝ) :
    shiftedMPHessenberg E T HBar 0 = padBottomZeroRows E - HBar * T := by
  rw [shiftedMPHessenberg_def, zero_smul, zero_sub, Matrix.mul_neg, sub_eq_add_neg]

/-- For a scalar shift matrix $T = \tau I_q$ evaluated at $\sigma = \tau$,
`shiftedMPHessenberg E (τ • 1) HBar τ` collapses to `padBottomZeroRows E`. -/
@[simp, grind =] theorem shiftedMPHessenberg_smul_one {r q : ℕ} (E : Matrix (Fin r) (Fin q) ℝ)
    (HBar : Matrix (Fin (r + 1)) (Fin q) ℝ) (τ : ℝ) :
    shiftedMPHessenberg E (τ • 1) HBar τ = padBottomZeroRows E := by
  rw [shiftedMPHessenberg_def, sub_self, Matrix.mul_zero, add_zero]

/-- Affine shift difference for `shiftedMPHessenberg`:
$\bar{H}(\sigma_1; T) - \bar{H}(\sigma_2; T) = (\sigma_1 - \sigma_2) \bar{H}$. -/
theorem shiftedMPHessenberg_sub_shiftedMPHessenberg {r q : ℕ} (E : Matrix (Fin r) (Fin q) ℝ)
    (T : Matrix (Fin q) (Fin q) ℝ) (HBar : Matrix (Fin (r + 1)) (Fin q) ℝ) (σ₁ σ₂ : ℝ) :
    shiftedMPHessenberg E T HBar σ₁ - shiftedMPHessenberg E T HBar σ₂ = (σ₁ - σ₂) • HBar := by
  let I_q : Matrix (Fin q) (Fin q) ℝ := 1
  have hdiff : (σ₁ • I_q - T) - (σ₂ • I_q - T) = (σ₁ - σ₂) • I_q := by
    rw [sub_sub_sub_cancel_right, sub_smul]
  calc shiftedMPHessenberg E T HBar σ₁ - shiftedMPHessenberg E T HBar σ₂
      = HBar * ((σ₁ • I_q - T) - (σ₂ • I_q - T)) := by
          rw [shiftedMPHessenberg_def, shiftedMPHessenberg_def, add_sub_add_left_eq_sub,
            ← Matrix.mul_sub]
    _ = HBar * ((σ₁ - σ₂) • I_q) := by rw [hdiff]
    _ = (σ₁ - σ₂) • HBar := by rw [Matrix.mul_smul, Matrix.mul_one]

/-- When $E \in M_{q \times q}(\mathbb{R})$ is upper Hessenberg, $T = \mathrm{diag}(t)$ is
diagonal, and $\bar{H} \in M_{(q+1) \times q}(\mathbb{R})$ is rectangular upper Hessenberg, the
shifted matrix `shiftedMPHessenberg E (diagonal t) HBar σ` is rectangular upper Hessenberg for
every shift $\sigma \in \mathbb{R}$. -/
theorem isRectUpperHessenberg_shiftedMPHessenberg_diagonal {q : ℕ}
    {E : Matrix (Fin q) (Fin q) ℝ} {HBar : Matrix (Fin (q + 1)) (Fin q) ℝ}
    (hE : E.IsUpperHessenberg) (hH : HBar.IsRectUpperHessenberg) (t : Fin q → ℝ) (σ : ℝ) :
    (shiftedMPHessenberg E (diagonal t) HBar σ).IsRectUpperHessenberg := by
  rw [isRectUpperHessenberg_iff]
  intro i j hij
  have hdiag : σ • (1 : Matrix (Fin q) (Fin q) ℝ) - diagonal t = diagonal fun l ↦ σ - t l := by
    ext r c; by_cases hrc : r = c <;> simp [hrc]
  rw [shiftedMPHessenberg_apply, hdiag, mul_diagonal]
  have hHij : HBar i j = 0 := isRectUpperHessenberg_iff.mp hH i j hij
  have hEij : padBottomZeroRows E i j = 0 := by
    cases i using Fin.lastCases with
    | last => simp
    | cast i' =>
      rw [padBottomZeroRows_apply_castSucc]
      exact isUpperHessenberg_fin_iff.mp hE i' j (by simpa using hij)
  rw [hEij, hHij, zero_mul, add_zero]

end PadAndShiftedHessenberg

/-! ### 2. Selective and complete MPGMRES-Sh block constructors -/

section SelectiveBlocks

/-- The $m$-step selective MPGMRES-Sh shift-diagonal matrix
$T_m = \mathrm{diag}(\tau_0, \dots, \tau_{n_p - 1}, \dots, \tau_0, \dots, \tau_{n_p - 1}) \in
M_{(m n_p) \times (m n_p)}(\mathbb{R})$ indexed via `finProdFinEquiv`. -/
def selectiveShiftDiag {np : ℕ} (m : ℕ) (τ : Fin np → ℝ) :
    Matrix (Fin (m * np)) (Fin (m * np)) ℝ :=
  diagonal fun c ↦ τ (finProdFinEquiv.symm c).2

/-- Definitional expansion of `Matrix.selectiveShiftDiag`. -/
theorem selectiveShiftDiag_def {np : ℕ} (m : ℕ) (τ : Fin np → ℝ) :
    selectiveShiftDiag m τ = diagonal fun c ↦ τ (finProdFinEquiv.symm c).2 := by rfl

@[simp, grind =] theorem selectiveShiftDiag_apply_eq {np : ℕ} (m : ℕ) (τ : Fin np → ℝ)
    (c : Fin (m * np)) :
    selectiveShiftDiag m τ c c = τ (finProdFinEquiv.symm c).2 := by
  simp [selectiveShiftDiag_def]

theorem selectiveShiftDiag_apply_ne {np : ℕ} (m : ℕ) (τ : Fin np → ℝ) {r c : Fin (m * np)}
    (hrc : r ≠ c) : selectiveShiftDiag m τ r c = 0 := by
  simp [selectiveShiftDiag_def, hrc]

/-- The $m$-step selective MPGMRES-Sh all-ones block selector
$E_m = \mathrm{blkdiag}(\mathbf{1}_{n_p}^{\mathsf{T}}, \dots, \mathbf{1}_{n_p}^{\mathsf{T}}) \in
M_{m \times (m n_p)}(\mathbb{R})$ with entry $1$ when `(finProdFinEquiv.symm c).1 = i` and $0$
otherwise. -/
def selectiveOnesSelector (m np : ℕ) : Matrix (Fin m) (Fin (m * np)) ℝ :=
  Matrix.of fun i c ↦ if (finProdFinEquiv.symm c).1 = i then 1 else 0

/-- Definitional expansion of `Matrix.selectiveOnesSelector`. -/
theorem selectiveOnesSelector_def (m np : ℕ) :
    selectiveOnesSelector m np =
      Matrix.of fun i c ↦ if (finProdFinEquiv.symm c).1 = i then 1 else 0 := by rfl

@[simp, grind =] theorem selectiveOnesSelector_apply (m np : ℕ) (i : Fin m) (c : Fin (m * np)) :
    selectiveOnesSelector m np i c = if (finProdFinEquiv.symm c).1 = i then 1 else 0 := by rfl

/-- Right-multiplying $W \in M_{n \times m}(\mathbb{R})$ by `selectiveOnesSelector m np` replicates
each column `k` of `W` across all `np` preconditioner slots `(k, j)`. -/
@[simp, grind =] theorem mul_selectiveOnesSelector_apply {n m np : ℕ}
    (W : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (c : Fin (m * np)) :
    (W * selectiveOnesSelector m np) i c = W i (finProdFinEquiv.symm c).1 := by
  simp [Matrix.mul_apply, selectiveOnesSelector_apply]

/-- The $m$-step selective MPGMRES-Sh preconditioned search-direction matrix
$Z_m \in M_{n \times (m n_p)}(\mathbb{R})$ whose column `finProdFinEquiv (k, j)` is
$P_j^{-1} w_k$. -/
def selectivePrecondStep {n m np : ℕ} (PInv : Fin np → Matrix (Fin n) (Fin n) ℝ)
    (w : Fin m → Fin n → ℝ) : Matrix (Fin n) (Fin (m * np)) ℝ :=
  Matrix.of fun i c ↦ (PInv (finProdFinEquiv.symm c).2 *ᵥ w (finProdFinEquiv.symm c).1) i

/-- Definitional expansion of `Matrix.selectivePrecondStep`. -/
theorem selectivePrecondStep_def {n m np : ℕ} (PInv : Fin np → Matrix (Fin n) (Fin n) ℝ)
    (w : Fin m → Fin n → ℝ) :
    selectivePrecondStep PInv w =
      Matrix.of fun i c ↦ (PInv (finProdFinEquiv.symm c).2 *ᵥ w (finProdFinEquiv.symm c).1) i := by
  rfl

@[simp, grind =] theorem selectivePrecondStep_apply {n m np : ℕ}
    (PInv : Fin np → Matrix (Fin n) (Fin n) ℝ) (w : Fin m → Fin n → ℝ)
    (i : Fin n) (c : Fin (m * np)) :
    selectivePrecondStep PInv w i c =
      (PInv (finProdFinEquiv.symm c).2 *ᵥ w (finProdFinEquiv.symm c).1) i := by rfl

/-- Action of `selectivePrecondStep PInv w` on a scaled standard basis vector at index
`finProdFinEquiv (k, j)`. -/
theorem selectivePrecondStep_mulVec_single {n m np : ℕ}
    (PInv : Fin np → Matrix (Fin n) (Fin n) ℝ) (w : Fin m → Fin n → ℝ)
    (k : Fin m) (j : Fin np) (α : ℝ) :
    selectivePrecondStep PInv w *ᵥ Pi.single (finProdFinEquiv (k, j)) α =
      α • (PInv j *ᵥ w k) := by
  ext i
  simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, selectivePrecondStep_apply, Equiv.symm_apply_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- **Selective MPGMRES-Sh preconditioned pencil identity (general $W$)**: if
$(A_1 + \tau_j A_2) P_j^{-1} = I_n$ for all $j$ and $w_k$ is the $k$-th column of
$W \in M_{n \times m}(\mathbb{R})$, then for $Z = \mathrm{selectivePrecondStep}(P^{-1}, w)$,
$A_1 Z + A_2 Z T_m = W E_m$. -/
theorem mul_selectivePrecondStep_add_mul_selectiveShiftDiag {n m np : ℕ}
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℝ} {τ : Fin np → ℝ}
    {PInv : Fin np → Matrix (Fin n) (Fin n) ℝ} {w : Fin m → Fin n → ℝ}
    {W : Matrix (Fin n) (Fin m) ℝ}
    (hP : ∀ j : Fin np, (A₁ + τ j • A₂) * PInv j = 1)
    (hw : ∀ k : Fin m, w k = fun i ↦ W i k) :
    A₁ * selectivePrecondStep PInv w +
      A₂ * selectivePrecondStep PInv w * selectiveShiftDiag m τ =
      W * selectiveOnesSelector m np := by
  let Z := selectivePrecondStep PInv w
  have hcol : ∀ (i : Fin n) (c : Fin (m * np)) (M : Matrix (Fin n) (Fin n) ℝ),
      (M * Z) i c = ((M * PInv (finProdFinEquiv.symm c).2) *ᵥ w (finProdFinEquiv.symm c).1) i := by
    intro i c M
    have hmul := mulVec_mulVec (w (finProdFinEquiv.symm c).1) M (PInv (finProdFinEquiv.symm c).2)
    simpa [Z, Matrix.mul_apply, mulVec, dotProduct] using congr_fun hmul i
  ext i c
  set k := (finProdFinEquiv.symm c).1
  set j := (finProdFinEquiv.symm c).2
  rw [Matrix.add_apply, selectiveShiftDiag_def, mul_diagonal, mul_selectiveOnesSelector_apply,
    hcol i c A₁, hcol i c A₂]
  have hsum : ((A₁ * PInv j) *ᵥ w k) i + ((A₂ * PInv j) *ᵥ w k) i * τ j =
      (((A₁ + τ j • A₂) * PInv j) *ᵥ w k) i := by
    rw [Matrix.add_mul, Matrix.smul_mul, add_mulVec, smul_mulVec]
    simp [mul_comm]
  rw [hsum, hP j, one_mulVec, hw k]

/-- **Selective MPGMRES-Sh preconditioned pencil identity for `V.firstCols`**: when
$(A_1 + \tau_j A_2) P_j^{-1} = I_n$ for all $j$ and $w_k$ is the $k$-th column of `V.firstCols`,
$A_1 Z + A_2 Z T_m = V_{[m]} E_m$. -/
theorem mul_selectivePrecondStep_add_mul_selectiveShiftDiag_firstCols {n m np : ℕ}
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℝ} {τ : Fin np → ℝ}
    {PInv : Fin np → Matrix (Fin n) (Fin n) ℝ} {w : Fin m → Fin n → ℝ}
    {V : Matrix (Fin n) (Fin (m + 1)) ℝ}
    (hP : ∀ j : Fin np, (A₁ + τ j • A₂) * PInv j = 1)
    (hw : ∀ k : Fin m, w k = fun i ↦ V.firstCols i k) :
    A₁ * selectivePrecondStep PInv w +
      A₂ * selectivePrecondStep PInv w * selectiveShiftDiag m τ =
      V.firstCols * selectiveOnesSelector m np :=
  mul_selectivePrecondStep_add_mul_selectiveShiftDiag hP hw

end SelectiveBlocks

section CompleteKroneckerBlocks

/-- Complete MPGMRES-Sh single-step shift-diagonal block
$T^{(k)} = \mathrm{blkdiag}(\tau_0 I_s, \dots, \tau_{n_p - 1} I_s) \in
M_{(n_p s) \times (n_p s)}(\mathbb{R})$ (with $s = n_p^{k-1}$ at step $k$). -/
def completeShiftDiag {np : ℕ} (s : ℕ) (τ : Fin np → ℝ) :
    Matrix (Fin (np * s)) (Fin (np * s)) ℝ :=
  diagonal fun c ↦ τ (finProdFinEquiv.symm c).1

/-- Definitional expansion of `Matrix.completeShiftDiag`. -/
theorem completeShiftDiag_def {np : ℕ} (s : ℕ) (τ : Fin np → ℝ) :
    completeShiftDiag s τ = diagonal fun c ↦ τ (finProdFinEquiv.symm c).1 := by rfl

@[simp, grind =] theorem completeShiftDiag_apply_eq {np : ℕ} (s : ℕ) (τ : Fin np → ℝ)
    (c : Fin (np * s)) :
    completeShiftDiag s τ c c = τ (finProdFinEquiv.symm c).1 := by
  simp [completeShiftDiag_def]

theorem completeShiftDiag_apply_ne {np : ℕ} (s : ℕ) (τ : Fin np → ℝ) {r c : Fin (np * s)}
    (hrc : r ≠ c) : completeShiftDiag s τ r c = 0 := by
  simp [completeShiftDiag_def, hrc]

/-- Exact Kronecker factorization of `completeShiftDiag s τ`: up to `finProdFinEquiv` reindexing,
$T^{(k)} = \mathrm{diag}(\tau) \otimes I_s$. -/
theorem completeShiftDiag_eq_submatrix_kronecker {np : ℕ} (s : ℕ) (τ : Fin np → ℝ) :
    completeShiftDiag s τ =
      ((diagonal τ) ⊗ₖ (1 : Matrix (Fin s) (Fin s) ℝ)).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm := by
  ext r c
  rw [submatrix_apply, kroneckerMap_apply]
  by_cases hrc : r = c
  · subst hrc; simp
  · have hpair : finProdFinEquiv.symm r ≠ finProdFinEquiv.symm c := fun h ↦
      hrc (finProdFinEquiv.symm.injective h)
    rw [completeShiftDiag_apply_ne s τ hrc]
    by_cases h1 : (finProdFinEquiv.symm r).1 = (finProdFinEquiv.symm c).1
    · have h2 : (finProdFinEquiv.symm r).2 ≠ (finProdFinEquiv.symm c).2 := fun h2 ↦
        hpair (Prod.ext h1 h2)
      rw [Matrix.one_apply_ne h2, mul_zero]
    · rw [diagonal_apply_ne _ h1, zero_mul]

/-- Complete MPGMRES-Sh single-step selector block
$E^{(k)} = [I_s, \dots, I_s] \in M_{s \times (n_p s)}(\mathbb{R})$ (with $s = n_p^{k-1}$ at
step $k$). -/
def completeOnesSelector (np s : ℕ) : Matrix (Fin s) (Fin (np * s)) ℝ :=
  Matrix.of fun l c ↦ if (finProdFinEquiv.symm c).2 = l then 1 else 0

/-- Definitional expansion of `Matrix.completeOnesSelector`. -/
theorem completeOnesSelector_def (np s : ℕ) :
    completeOnesSelector np s =
      Matrix.of fun l c ↦ if (finProdFinEquiv.symm c).2 = l then 1 else 0 := by rfl

@[simp, grind =] theorem completeOnesSelector_apply (np s : ℕ) (l : Fin s) (c : Fin (np * s)) :
    completeOnesSelector np s l c = if (finProdFinEquiv.symm c).2 = l then 1 else 0 := by rfl

/-- Exact Kronecker factorization of `completeOnesSelector np s`: up to `finProdFinEquiv`
reindexing, $E^{(k)} = \mathbf{1}_{n_p}^{\mathsf{T}} \otimes I_s$. -/
theorem completeOnesSelector_eq_submatrix_kronecker (np s : ℕ) :
    completeOnesSelector np s =
      ((Matrix.of fun (_ : Fin 1) (_ : Fin np) ↦ (1 : ℝ)) ⊗ₖ
        (1 : Matrix (Fin s) (Fin s) ℝ)).submatrix (fun l ↦ (0, l)) finProdFinEquiv.symm := by
  ext l c
  simp [submatrix_apply, kroneckerMap_apply, Matrix.one_apply, eq_comm]

@[simp, grind =] theorem mul_completeOnesSelector_apply {n np s : ℕ}
    (Vk : Matrix (Fin n) (Fin s) ℝ) (i : Fin n) (c : Fin (np * s)) :
    (Vk * completeOnesSelector np s) i c = Vk i (finProdFinEquiv.symm c).2 := by
  simp [Matrix.mul_apply, completeOnesSelector_apply]

/-- Complete MPGMRES-Sh single-step preconditioned block
$Z^{(k)} = [P_0^{-1} V^{(k)}, \dots, P_{n_p - 1}^{-1} V^{(k)}] \in
M_{n \times (n_p s)}(\mathbb{R})$. -/
def completePrecondStep {n np s : ℕ} (PInv : Fin np → Matrix (Fin n) (Fin n) ℝ)
    (Vk : Matrix (Fin n) (Fin s) ℝ) : Matrix (Fin n) (Fin (np * s)) ℝ :=
  Matrix.of fun i c ↦ (PInv (finProdFinEquiv.symm c).1 * Vk) i (finProdFinEquiv.symm c).2

/-- Definitional expansion of `Matrix.completePrecondStep`. -/
theorem completePrecondStep_def {n np s : ℕ} (PInv : Fin np → Matrix (Fin n) (Fin n) ℝ)
    (Vk : Matrix (Fin n) (Fin s) ℝ) :
    completePrecondStep PInv Vk =
      Matrix.of fun i c ↦ (PInv (finProdFinEquiv.symm c).1 * Vk) i (finProdFinEquiv.symm c).2 := by
  rfl

@[simp, grind =] theorem completePrecondStep_apply {n np s : ℕ}
    (PInv : Fin np → Matrix (Fin n) (Fin n) ℝ) (Vk : Matrix (Fin n) (Fin s) ℝ)
    (i : Fin n) (c : Fin (np * s)) :
    completePrecondStep PInv Vk i c =
      (PInv (finProdFinEquiv.symm c).1 * Vk) i (finProdFinEquiv.symm c).2 := by rfl

/-- **Complete MPGMRES-Sh single-step Kronecker assembly (from block solves)**: if
$(A_1 + \tau_j A_2)(P_j^{-1} V^{(k)}) = V^{(k)}$ for every $j$, then
$A_1 Z^{(k)} + A_2 Z^{(k)} T^{(k)} = V^{(k)} E^{(k)}$. -/
theorem mul_completePrecondStep_add_mul_completeShiftDiag_of_block {n np s : ℕ}
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℝ} {τ : Fin np → ℝ}
    {PInv : Fin np → Matrix (Fin n) (Fin n) ℝ} {Vk : Matrix (Fin n) (Fin s) ℝ}
    (hblk : ∀ j : Fin np, (A₁ + τ j • A₂) * (PInv j * Vk) = Vk) :
    A₁ * completePrecondStep PInv Vk +
      A₂ * completePrecondStep PInv Vk * completeShiftDiag s τ =
      Vk * completeOnesSelector np s := by
  let Zk := completePrecondStep PInv Vk
  have hcol : ∀ (i : Fin n) (c : Fin (np * s)) (M : Matrix (Fin n) (Fin n) ℝ),
      (M * Zk) i c =
        (M * (PInv (finProdFinEquiv.symm c).1 * Vk)) i (finProdFinEquiv.symm c).2 := by
    intro i c M
    simp [Zk, Matrix.mul_apply]
  ext i c
  set j := (finProdFinEquiv.symm c).1
  set l := (finProdFinEquiv.symm c).2
  rw [Matrix.add_apply, completeShiftDiag_def, mul_diagonal, mul_completeOnesSelector_apply,
    hcol i c A₁, hcol i c A₂]
  have hsum : (A₁ * (PInv j * Vk)) i l + (A₂ * (PInv j * Vk)) i l * τ j =
      ((A₁ + τ j • A₂) * (PInv j * Vk)) i l := by
    rw [Matrix.add_mul, Matrix.smul_mul]
    simp [mul_comm]
  rw [hsum, hblk j]

/-- **Complete MPGMRES-Sh $k$-th iteration Kronecker identity** ($s = n_p^{k-1}$): if
$(A_1 + \tau_j A_2) P_j^{-1} = I_n$ for every $j$, then for any
$V^{(k)} \in M_{n \times n_p^{k-1}}(\mathbb{R})$,
$A_1 Z^{(k)} + A_2 Z^{(k)} T^{(k)} = V^{(k)} E^{(k)}$. -/
theorem mul_completePrecondStep_add_mul_completeShiftDiag {n np : ℕ} (k : ℕ)
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℝ} {τ : Fin np → ℝ}
    {PInv : Fin np → Matrix (Fin n) (Fin n) ℝ}
    (hP : ∀ j : Fin np, (A₁ + τ j • A₂) * PInv j = 1)
    (Vk : Matrix (Fin n) (Fin (np ^ (k - 1))) ℝ) :
    A₁ * completePrecondStep PInv Vk +
      A₂ * completePrecondStep PInv Vk * completeShiftDiag (np ^ (k - 1)) τ =
      Vk * completeOnesSelector np (np ^ (k - 1)) :=
  mul_completePrecondStep_add_mul_completeShiftDiag_of_block fun j ↦ by
    rw [← Matrix.mul_assoc, hP j, Matrix.one_mul]

end CompleteKroneckerBlocks

/-! ### 3. Shifted multipreconditioned Arnoldi decomposition and residual isometry -/

section ShiftedMPArnoldi

/-- **Shifted multipreconditioned Arnoldi decomposition** for the pencil $(A_1, A_2)$ and
right-hand side $d \in \mathbb{R}^n$:
1. $V^{\mathsf{T}} V = I_{r+1}$ (orthonormal basis columns),
2. $\|d\|_2 V e_0 = d$ (aligned first basis column),
3. $A_2 Z = V \bar{H}$ ($A_2$-search compression), and
4. $A_1 Z + A_2 Z T = V_{[r]} E$ (preconditioner shift coupling). -/
def IsShiftedMPArnoldi {n r q : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (V : Matrix (Fin n) (Fin (r + 1)) ℝ)
    (Z : Matrix (Fin n) (Fin q) ℝ) (E : Matrix (Fin r) (Fin q) ℝ)
    (T : Matrix (Fin q) (Fin q) ℝ) (HBar : Matrix (Fin (r + 1)) (Fin q) ℝ) : Prop :=
  Vᵀ * V = 1 ∧
    (‖d‖ : ℝ) • V.toEuclideanLin (EuclideanSpace.single ⟨0, Nat.succ_pos r⟩ 1) = d ∧
    A₂ * Z = V * HBar ∧
    A₁ * Z + A₂ * Z * T = V.firstCols * E

/-- Definitional expansion of `Matrix.IsShiftedMPArnoldi`. -/
theorem isShiftedMPArnoldi_def {n r q : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (V : Matrix (Fin n) (Fin (r + 1)) ℝ)
    (Z : Matrix (Fin n) (Fin q) ℝ) (E : Matrix (Fin r) (Fin q) ℝ)
    (T : Matrix (Fin q) (Fin q) ℝ) (HBar : Matrix (Fin (r + 1)) (Fin q) ℝ) :
    IsShiftedMPArnoldi A₁ A₂ d V Z E T HBar ↔
      Vᵀ * V = 1 ∧
        (‖d‖ : ℝ) • V.toEuclideanLin (EuclideanSpace.single ⟨0, Nat.succ_pos r⟩ 1) = d ∧
        A₂ * Z = V * HBar ∧
        A₁ * Z + A₂ * Z * T = V.firstCols * E := by rfl

section ShiftedMPArnoldiTheorems
variable {n r q : ℕ} {A₁ A₂ : Matrix (Fin n) (Fin n) ℝ} {d : EuclideanSpace ℝ (Fin n)}
  {V : Matrix (Fin n) (Fin (r + 1)) ℝ} {Z : Matrix (Fin n) (Fin q) ℝ}
  {E : Matrix (Fin r) (Fin q) ℝ} {T : Matrix (Fin q) (Fin q) ℝ}
  {HBar : Matrix (Fin (r + 1)) (Fin q) ℝ}

@[simp, grind =] theorem isShiftedMPArnoldi_iff :
    IsShiftedMPArnoldi A₁ A₂ d V Z E T HBar ↔
      Vᵀ * V = 1 ∧
        (‖d‖ : ℝ) • V.toEuclideanLin (EuclideanSpace.single ⟨0, Nat.succ_pos r⟩ 1) = d ∧
        A₂ * Z = V * HBar ∧
        A₁ * Z + A₂ * Z * T = V.firstCols * E := by rfl

/-- In any `IsShiftedMPArnoldi` decomposition, `V` has unitary (orthonormal) columns. -/
theorem IsShiftedMPArnoldi.isUnitaryCols
    (h : IsShiftedMPArnoldi A₁ A₂ d V Z E T HBar) : V.IsUnitaryCols := by
  rw [isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial]
  exact h.1

/-- **Main Shifted Multipreconditioned Arnoldi Identity**: under
`IsShiftedMPArnoldi A₁ A₂ d V Z E T HBar`, the single pair `(Z, V)` satisfies
$(A_1 + \sigma A_2) Z = V \bar{H}(\sigma; T)$ simultaneously for **every** shift
$\sigma \in \mathbb{R}$. -/
theorem IsShiftedMPArnoldi.shifted_arnoldi_eq
    (h : IsShiftedMPArnoldi A₁ A₂ d V Z E T HBar) (σ : ℝ) :
    (A₁ + σ • A₂) * Z = V * shiftedMPHessenberg E T HBar σ := by
  rcases h with ⟨-, -, hA₂, hA₁⟩
  let I_q : Matrix (Fin q) (Fin q) ℝ := 1
  have hA₁_eq : A₁ * Z = V * padBottomZeroRows E - V * HBar * T := by
    rw [← firstCols_mul_eq_mul_padBottomZeroRows, ← hA₂]
    exact eq_sub_of_add_eq hA₁
  have hσ : σ • (A₂ * Z) = V * (HBar * (σ • I_q)) := by
    rw [hA₂, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_smul]
  calc (A₁ + σ • A₂) * Z
      = A₁ * Z + σ • (A₂ * Z) := by rw [Matrix.add_mul, Matrix.smul_mul]
    _ = (V * padBottomZeroRows E - V * HBar * T) + V * (HBar * (σ • I_q)) := by
          rw [hA₁_eq, hσ]
    _ = V * padBottomZeroRows E + (V * (HBar * (σ • I_q)) - V * (HBar * T)) := by
          rw [Matrix.mul_assoc V HBar T]; abel
    _ = V * shiftedMPHessenberg E T HBar σ := by
          rw [← Matrix.mul_sub, ← Matrix.mul_sub, ← Matrix.mul_add, shiftedMPHessenberg_def]

/-- Pencil-form restatement of `IsShiftedMPArnoldi.shifted_arnoldi_eq`. -/
theorem IsShiftedMPArnoldi.shiftedPencil_mul_eq
    (h : IsShiftedMPArnoldi A₁ A₂ d V Z E T HBar) (σ : ℝ) :
    shiftedPencil A₁ A₂ σ * Z = V * shiftedMPHessenberg E T HBar σ :=
  h.shifted_arnoldi_eq σ

/-- Shifted Galerkin compression: $V^{\mathsf{T}} ((A_1 + \sigma A_2) Z) = \bar{H}(\sigma; T)$
for every shift $\sigma \in \mathbb{R}$. -/
theorem IsShiftedMPArnoldi.transpose_mul_shifted_mul
    (h : IsShiftedMPArnoldi A₁ A₂ d V Z E T HBar) (σ : ℝ) :
    Vᵀ * ((A₁ + σ • A₂) * Z) = shiftedMPHessenberg E T HBar σ := by
  rw [h.shifted_arnoldi_eq σ, ← Matrix.mul_assoc, h.1, Matrix.one_mul]

/-- **Exact Euclidean residual factorization for MPGMRES-Sh**: for every shift
$\sigma \in \mathbb{R}$ and coefficient vector $y \in \ell^2(q, \mathbb{R})$,
$d - (A_1 + \sigma A_2) Z y = V (\|d\|_2 e_0 - \bar{H}(\sigma; T) y)$. -/
theorem IsShiftedMPArnoldi.sub_toEuclideanLin_eq
    (h : IsShiftedMPArnoldi A₁ A₂ d V Z E T HBar) (σ : ℝ) (y : EuclideanSpace ℝ (Fin q)) :
    d - (A₁ + σ • A₂).toEuclideanLin (Z.toEuclideanLin y) =
      V.toEuclideanLin
        ((‖d‖ : ℝ) • EuclideanSpace.single ⟨0, Nat.succ_pos r⟩ 1 -
          (shiftedMPHessenberg E T HBar σ).toEuclideanLin y) := by
  have hcomp : (A₁ + σ • A₂).toEuclideanLin (Z.toEuclideanLin y) =
      V.toEuclideanLin ((shiftedMPHessenberg E T HBar σ).toEuclideanLin y) := by
    have hmul : ((A₁ + σ • A₂) * Z).toEuclideanLin y =
        (V * shiftedMPHessenberg E T HBar σ).toEuclideanLin y := by
      rw [h.shifted_arnoldi_eq σ]
    simpa only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply] using hmul
  rw [map_sub, map_smul, h.2.1, hcomp]

/-- **Exact Euclidean residual norm reduction for MPGMRES-Sh**: for every shift
$\sigma \in \mathbb{R}$ and $y \in \ell^2(q, \mathbb{R})$,
$\|d - (A_1 + \sigma A_2) Z y\|_2 = \|\|d\|_2 e_0 - \bar{H}(\sigma; T) y\|_2$. -/
theorem IsShiftedMPArnoldi.norm_sub_toEuclideanLin_eq
    (h : IsShiftedMPArnoldi A₁ A₂ d V Z E T HBar) (σ : ℝ) (y : EuclideanSpace ℝ (Fin q)) :
    ‖d - (A₁ + σ • A₂).toEuclideanLin (Z.toEuclideanLin y)‖ =
      ‖(‖d‖ : ℝ) • EuclideanSpace.single ⟨0, Nat.succ_pos r⟩ 1 -
        (shiftedMPHessenberg E T HBar σ).toEuclideanLin y‖ := by
  rw [h.sub_toEuclideanLin_eq σ y, h.isUnitaryCols.norm_toEuclideanLin]

/-- **Shifted Hessenberg least-squares equivalence**: minimizing
$\|d - (A_1 + \sigma A_2) Z y\|_2$ over $y \in \ell^2(q, \mathbb{R})$ is equivalent to
`(shiftedMPHessenberg E T HBar σ).IsLeastSquaresSol (‖d‖ • EuclideanSpace.single 0 1) y`. -/
theorem IsShiftedMPArnoldi.forall_norm_sub_le_iff_isLeastSquaresSol
    (h : IsShiftedMPArnoldi A₁ A₂ d V Z E T HBar) (σ : ℝ) (y : EuclideanSpace ℝ (Fin q)) :
    (∀ y' : EuclideanSpace ℝ (Fin q),
      ‖d - (A₁ + σ • A₂).toEuclideanLin (Z.toEuclideanLin y)‖ ≤
        ‖d - (A₁ + σ • A₂).toEuclideanLin (Z.toEuclideanLin y')‖) ↔
      (shiftedMPHessenberg E T HBar σ).IsLeastSquaresSol
        ((‖d‖ : ℝ) • EuclideanSpace.single ⟨0, Nat.succ_pos r⟩ 1) y := by
  simp only [h.norm_sub_toEuclideanLin_eq σ, isLeastSquaresSol_iff, norm_sub_rev]

end ShiftedMPArnoldiTheorems

/-- Constructor for `IsShiftedMPArnoldi` from selective MPGMRES-Sh preconditioned steps. -/
theorem IsShiftedMPArnoldi.of_selectivePrecondStep {n m np : ℕ}
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℝ} {d : EuclideanSpace ℝ (Fin n)}
    {V : Matrix (Fin n) (Fin (m + 1)) ℝ} {τ : Fin np → ℝ}
    {PInv : Fin np → Matrix (Fin n) (Fin n) ℝ} {w : Fin m → Fin n → ℝ}
    {HBar : Matrix (Fin (m + 1)) (Fin (m * np)) ℝ}
    (hV : Vᵀ * V = 1)
    (hd : (‖d‖ : ℝ) • V.toEuclideanLin (EuclideanSpace.single ⟨0, Nat.succ_pos m⟩ 1) = d)
    (hA₂ : A₂ * selectivePrecondStep PInv w = V * HBar)
    (hP : ∀ j : Fin np, (A₁ + τ j • A₂) * PInv j = 1)
    (hw : ∀ k : Fin m, w k = fun i ↦ V.firstCols i k) :
    IsShiftedMPArnoldi A₁ A₂ d V (selectivePrecondStep PInv w) (selectiveOnesSelector m np)
      (selectiveShiftDiag m τ) HBar :=
  ⟨hV, hd, hA₂, mul_selectivePrecondStep_add_mul_selectiveShiftDiag_firstCols hP hw⟩

/-- Bridge to `Matrix.IsFlexibleArnoldi`: when $r = q$ and `shiftedMPHessenberg E T HBar σ` is
rectangular upper Hessenberg, `IsShiftedMPArnoldi` induces a flexible Arnoldi decomposition of
`shiftedPencil A₁ A₂ σ` at shift $\sigma$. -/
theorem IsShiftedMPArnoldi.isFlexibleArnoldi_shiftedPencil {n q : ℕ}
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℝ} {d : EuclideanSpace ℝ (Fin n)}
    {V : Matrix (Fin n) (Fin (q + 1)) ℝ} {Z : Matrix (Fin n) (Fin q) ℝ}
    {E T : Matrix (Fin q) (Fin q) ℝ} {HBar : Matrix (Fin (q + 1)) (Fin q) ℝ}
    (h : IsShiftedMPArnoldi A₁ A₂ d V Z E T HBar) {σ : ℝ}
    (hH : (shiftedMPHessenberg E T HBar σ).IsRectUpperHessenberg) :
    (shiftedPencil A₁ A₂ σ).IsFlexibleArnoldi Z V (shiftedMPHessenberg E T HBar σ) :=
  isFlexibleArnoldi_iff.mpr ⟨h.isUnitaryCols, hH, h.shiftedPencil_mul_eq σ⟩

end ShiftedMPArnoldi

/-! ### 4. MPGMRES-Sh least-squares optimality, 1-step exactness, and `Fin 2` witnesses -/

section ShiftedMPGMRESOptimality

/-- The canonical minimum-norm MPGMRES-Sh coefficient vector
$y(\sigma) = \bar{H}(\sigma; T)^+ (\|d\|_2 e_0) \in \ell^2(q, \mathbb{R})$ at shift
$\sigma \in \mathbb{R}$. -/
noncomputable def shiftedMpgmresCoeff {n r q : ℕ} (E : Matrix (Fin r) (Fin q) ℝ)
    (T : Matrix (Fin q) (Fin q) ℝ) (HBar : Matrix (Fin (r + 1)) (Fin q) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (σ : ℝ) : EuclideanSpace ℝ (Fin q) :=
  (shiftedMPHessenberg E T HBar σ).pinv.toEuclideanLin
    ((‖d‖ : ℝ) • EuclideanSpace.single ⟨0, Nat.succ_pos r⟩ 1)

/-- Definitional expansion of `Matrix.shiftedMpgmresCoeff`. -/
theorem shiftedMpgmresCoeff_def {n r q : ℕ} (E : Matrix (Fin r) (Fin q) ℝ)
    (T : Matrix (Fin q) (Fin q) ℝ) (HBar : Matrix (Fin (r + 1)) (Fin q) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    shiftedMpgmresCoeff E T HBar d σ =
      (shiftedMPHessenberg E T HBar σ).pinv.toEuclideanLin
        ((‖d‖ : ℝ) • EuclideanSpace.single ⟨0, Nat.succ_pos r⟩ 1) := by rfl

private lemma pinv_rclike_eq_pinv {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    (open scoped ComplexOrder in
      @Matrix.pinv ℝ m n _ RCLike.toPartialOrder _ RCLike.toStarOrderedRing _ _ M) = M.pinv := by
  open scoped ComplexOrder in
  exact (@isMoorePenroseInverse_pinv ℝ m n _ RCLike.toPartialOrder _
    RCLike.toStarOrderedRing _ _ M).eq (isMoorePenroseInverse_pinv M)

/-- When $r = q$, `shiftedMpgmresCoeff E T HBar d σ` coincides with
`Matrix.fgmresCoeff (shiftedMPHessenberg E T HBar σ) ‖d‖`. -/
theorem shiftedMpgmresCoeff_eq_fgmresCoeff {n q : ℕ} (E : Matrix (Fin q) (Fin q) ℝ)
    (T : Matrix (Fin q) (Fin q) ℝ) (HBar : Matrix (Fin (q + 1)) (Fin q) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    shiftedMpgmresCoeff E T HBar d σ = fgmresCoeff (shiftedMPHessenberg E T HBar σ) ‖d‖ := by
  rw [shiftedMpgmresCoeff_def, fgmresCoeff_def, pinv_rclike_eq_pinv]
  rfl

@[simp, grind =] theorem shiftedMpgmresCoeff_zero_rhs {n r q : ℕ} (E : Matrix (Fin r) (Fin q) ℝ)
    (T : Matrix (Fin q) (Fin q) ℝ) (HBar : Matrix (Fin (r + 1)) (Fin q) ℝ) (σ : ℝ) :
    shiftedMpgmresCoeff E T HBar (0 : EuclideanSpace ℝ (Fin n)) σ = 0 := by
  simp [shiftedMpgmresCoeff_def]

/-- `shiftedMpgmresCoeff E T HBar d σ` solves the projected least-squares problem for
`shiftedMPHessenberg E T HBar σ` and `‖d‖ • e₀`. -/
theorem isLeastSquaresSol_shiftedMpgmresCoeff {n r q : ℕ} (E : Matrix (Fin r) (Fin q) ℝ)
    (T : Matrix (Fin q) (Fin q) ℝ) (HBar : Matrix (Fin (r + 1)) (Fin q) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    (shiftedMPHessenberg E T HBar σ).IsLeastSquaresSol
      ((‖d‖ : ℝ) • EuclideanSpace.single ⟨0, Nat.succ_pos r⟩ 1)
      (shiftedMpgmresCoeff E T HBar d σ) := by
  have h := isLeastSquaresSol_pinv (𝕜 := ℝ) (shiftedMPHessenberg E T HBar σ)
    ((‖d‖ : ℝ) • EuclideanSpace.single ⟨0, Nat.succ_pos r⟩ 1)
  rwa [pinv_rclike_eq_pinv, ← shiftedMpgmresCoeff_def] at h

/-- Among all least-squares minimizers of the shifted Hessenberg problem at $\sigma$,
`shiftedMpgmresCoeff E T HBar d σ` has minimal Euclidean norm. -/
theorem norm_shiftedMpgmresCoeff_le {n r q : ℕ} {E : Matrix (Fin r) (Fin q) ℝ}
    {T : Matrix (Fin q) (Fin q) ℝ} {HBar : Matrix (Fin (r + 1)) (Fin q) ℝ}
    {d : EuclideanSpace ℝ (Fin n)} {σ : ℝ} {y : EuclideanSpace ℝ (Fin q)}
    (hy : (shiftedMPHessenberg E T HBar σ).IsLeastSquaresSol
      ((‖d‖ : ℝ) • EuclideanSpace.single ⟨0, Nat.succ_pos r⟩ 1) y) :
    ‖shiftedMpgmresCoeff E T HBar d σ‖ ≤ ‖y‖ := by
  have h := norm_pinv_toEuclideanLin_le hy
  rwa [pinv_rclike_eq_pinv, ← shiftedMpgmresCoeff_def] at h

/-- The MPGMRES-Sh approximate solution $x_m(\sigma) = Z y(\sigma) \in \ell^2(n, \mathbb{R})$ at
shift $\sigma \in \mathbb{R}$. -/
noncomputable def shiftedMpgmresApprox {n r q : ℕ} (Z : Matrix (Fin n) (Fin q) ℝ)
    (E : Matrix (Fin r) (Fin q) ℝ) (T : Matrix (Fin q) (Fin q) ℝ)
    (HBar : Matrix (Fin (r + 1)) (Fin q) ℝ) (d : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  Z.toEuclideanLin (shiftedMpgmresCoeff E T HBar d σ)

/-- Definitional expansion of `Matrix.shiftedMpgmresApprox`. -/
theorem shiftedMpgmresApprox_def {n r q : ℕ} (Z : Matrix (Fin n) (Fin q) ℝ)
    (E : Matrix (Fin r) (Fin q) ℝ) (T : Matrix (Fin q) (Fin q) ℝ)
    (HBar : Matrix (Fin (r + 1)) (Fin q) ℝ) (d : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    shiftedMpgmresApprox Z E T HBar d σ =
      Z.toEuclideanLin (shiftedMpgmresCoeff E T HBar d σ) := by rfl

/-- When $r = q$, `shiftedMpgmresApprox Z E T HBar d σ` coincides with
`Matrix.fgmresUpdate 0 Z (shiftedMPHessenberg E T HBar σ) ‖d‖`. -/
theorem shiftedMpgmresApprox_eq_fgmresUpdate {n q : ℕ} (Z : Matrix (Fin n) (Fin q) ℝ)
    (E : Matrix (Fin q) (Fin q) ℝ) (T : Matrix (Fin q) (Fin q) ℝ)
    (HBar : Matrix (Fin (q + 1)) (Fin q) ℝ) (d : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    shiftedMpgmresApprox Z E T HBar d σ =
      fgmresUpdate 0 Z (shiftedMPHessenberg E T HBar σ) ‖d‖ := by
  rw [shiftedMpgmresApprox_def, fgmresUpdate_def, shiftedMpgmresCoeff_eq_fgmresCoeff, zero_add]

@[simp, grind =] theorem shiftedMpgmresApprox_zero_rhs {n r q : ℕ} (Z : Matrix (Fin n) (Fin q) ℝ)
    (E : Matrix (Fin r) (Fin q) ℝ) (T : Matrix (Fin q) (Fin q) ℝ)
    (HBar : Matrix (Fin (r + 1)) (Fin q) ℝ) (σ : ℝ) :
    shiftedMpgmresApprox Z E T HBar (0 : EuclideanSpace ℝ (Fin n)) σ = 0 := by
  simp [shiftedMpgmresApprox_def]

@[simp, grind =] theorem shiftedMpgmresApprox_zero_basis {n r q : ℕ}
    (E : Matrix (Fin r) (Fin q) ℝ) (T : Matrix (Fin q) (Fin q) ℝ)
    (HBar : Matrix (Fin (r + 1)) (Fin q) ℝ) (d : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    shiftedMpgmresApprox (0 : Matrix (Fin n) (Fin q) ℝ) E T HBar d σ = 0 := by
  simp [shiftedMpgmresApprox_def]

section OptimalityTheorems
variable {n r q : ℕ} {A₁ A₂ : Matrix (Fin n) (Fin n) ℝ} {d : EuclideanSpace ℝ (Fin n)}
  {V : Matrix (Fin n) (Fin (r + 1)) ℝ} {Z : Matrix (Fin n) (Fin q) ℝ}
  {E : Matrix (Fin r) (Fin q) ℝ} {T : Matrix (Fin q) (Fin q) ℝ}
  {HBar : Matrix (Fin (r + 1)) (Fin q) ℝ}

/-- **Global MPGMRES-Sh residual minimization over `Z`**: for every shift $\sigma \in \mathbb{R}$
and every $y \in \ell^2(q, \mathbb{R})$, `shiftedMpgmresApprox Z E T HBar d σ` achieves residual
norm at most $\|d - (A_1 + \sigma A_2) Z y\|_2$. -/
theorem IsShiftedMPArnoldi.norm_sub_shiftedMpgmresApprox_le
    (h : IsShiftedMPArnoldi A₁ A₂ d V Z E T HBar) (σ : ℝ) (y : EuclideanSpace ℝ (Fin q)) :
    ‖d - (A₁ + σ • A₂).toEuclideanLin (shiftedMpgmresApprox Z E T HBar d σ)‖ ≤
      ‖d - (A₁ + σ • A₂).toEuclideanLin (Z.toEuclideanLin y)‖ := by
  rw [shiftedMpgmresApprox_def]
  exact (h.forall_norm_sub_le_iff_isLeastSquaresSol σ (shiftedMpgmresCoeff E T HBar d σ)).mpr
    (isLeastSquaresSol_shiftedMpgmresCoeff E T HBar d σ) y

/-- **`IsLeast` optimality of `Matrix.shiftedMpgmresApprox`**: at every shift
$\sigma \in \mathbb{R}$, `shiftedMpgmresApprox Z E T HBar d σ` attains the global minimum Euclidean
residual norm over $\mathrm{range}(Z)$. -/
theorem IsShiftedMPArnoldi.isLeast_norm_sub_shiftedMpgmresApprox
    (h : IsShiftedMPArnoldi A₁ A₂ d V Z E T HBar) (σ : ℝ) :
    IsLeast
      (Set.range fun y : EuclideanSpace ℝ (Fin q) ↦
        ‖d - (A₁ + σ • A₂).toEuclideanLin (Z.toEuclideanLin y)‖)
      ‖d - (A₁ + σ • A₂).toEuclideanLin (shiftedMpgmresApprox Z E T HBar d σ)‖ :=
  ⟨⟨shiftedMpgmresCoeff E T HBar d σ, rfl⟩,
    by rintro _ ⟨y, rfl⟩; exact h.norm_sub_shiftedMpgmresApprox_le σ y⟩

/-- **Unconditional residual bound**: for every shift $\sigma \in \mathbb{R}$,
$\|d - (A_1 + \sigma A_2) x_m(\sigma)\|_2 \le \|d\|_2$. -/
theorem IsShiftedMPArnoldi.norm_sub_shiftedMpgmresApprox_le_norm
    (h : IsShiftedMPArnoldi A₁ A₂ d V Z E T HBar) (σ : ℝ) :
    ‖d - (A₁ + σ • A₂).toEuclideanLin (shiftedMpgmresApprox Z E T HBar d σ)‖ ≤ ‖d‖ := by
  simpa using h.norm_sub_shiftedMpgmresApprox_le σ 0

/-- **Necessary and sufficient exactness criterion for MPGMRES-Sh**: at shift $\sigma$,
`shiftedMpgmresApprox Z E T HBar d σ` achieves exact zero residual if and only if $d$ lies in the
image of $(A_1 + \sigma A_2) Z$. -/
theorem IsShiftedMPArnoldi.sub_shiftedMpgmresApprox_eq_zero_iff
    (h : IsShiftedMPArnoldi A₁ A₂ d V Z E T HBar) (σ : ℝ) :
    d - (A₁ + σ • A₂).toEuclideanLin (shiftedMpgmresApprox Z E T HBar d σ) = 0 ↔
      ∃ y : EuclideanSpace ℝ (Fin q),
        (A₁ + σ • A₂).toEuclideanLin (Z.toEuclideanLin y) = d := by
  constructor
  · intro hzero
    exact ⟨shiftedMpgmresCoeff E T HBar d σ, (sub_eq_zero.mp hzero).symm⟩
  · rintro ⟨y, hy⟩
    have hle := h.norm_sub_shiftedMpgmresApprox_le σ y
    rw [hy, sub_self, norm_zero] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

end OptimalityTheorems

/-- **Explicit basis coordinate at preconditioner shift $\sigma = \tau_j$**: in selective
MPGMRES-Sh with $0 < m$, $w_0 = V_{\bullet, 0}$, $\|d\|_2 V e_0 = d$, and
$(A_1 + \tau_j A_2) P_j^{-1} = I_n$, placing $\|d\|_2$ at coordinate `finProdFinEquiv (⟨0, hm⟩, j)`
solves $(A_1 + \tau_j A_2)(Z y) = d$ exactly. -/
theorem selectivePrecondStep_exact_coord_at_shift {n r m np : ℕ} (hm : 0 < m)
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℝ} {d : EuclideanSpace ℝ (Fin n)}
    {V : Matrix (Fin n) (Fin (r + 1)) ℝ} {τ : Fin np → ℝ}
    {PInv : Fin np → Matrix (Fin n) (Fin n) ℝ} {w : Fin m → Fin n → ℝ}
    (hd : (‖d‖ : ℝ) • V.toEuclideanLin (EuclideanSpace.single ⟨0, Nat.succ_pos r⟩ 1) = d)
    (hw0 : w ⟨0, hm⟩ = fun i ↦ V i ⟨0, Nat.succ_pos r⟩)
    {j : Fin np} (hPj : (A₁ + τ j • A₂) * PInv j = 1) :
    (A₁ + τ j • A₂) *ᵥ
      (selectivePrecondStep PInv w *ᵥ Pi.single (finProdFinEquiv (⟨0, hm⟩, j)) ‖d‖) =
      d.ofLp := by
  rw [selectivePrecondStep_mulVec_single, mulVec_smul, mulVec_mulVec, hPj, one_mulVec, hw0]
  have hd' := congr_arg (WithLp.ofLp (p := 2)) hd
  ext i
  have hdi := congr_fun hd' i
  simpa [toLpLin_apply, mulVec, dotProduct, EuclideanSpace.single] using hdi

/-- **Existential 1-step exactness at preconditioner shift $\sigma = \tau_j$**: under $0 < m$,
$w_0 = V_{\bullet, 0}$, $\|d\|_2 V e_0 = d$, and $(A_1 + \tau_j A_2) P_j^{-1} = I_n$, there exists
$y \in \mathbb{R}^{m n_p}$ such that $(A_1 + \tau_j A_2)(Z y) = d$. -/
theorem exists_mulVec_selectivePrecondStep_eq_at_shift {n r m np : ℕ} (hm : 0 < m)
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℝ} {d : EuclideanSpace ℝ (Fin n)}
    {V : Matrix (Fin n) (Fin (r + 1)) ℝ} {τ : Fin np → ℝ}
    {PInv : Fin np → Matrix (Fin n) (Fin n) ℝ} {w : Fin m → Fin n → ℝ}
    (hd : (‖d‖ : ℝ) • V.toEuclideanLin (EuclideanSpace.single ⟨0, Nat.succ_pos r⟩ 1) = d)
    (hw0 : w ⟨0, hm⟩ = fun i ↦ V i ⟨0, Nat.succ_pos r⟩)
    {j : Fin np} (hPj : (A₁ + τ j • A₂) * PInv j = 1) :
    ∃ y : Fin (m * np) → ℝ,
      (A₁ + τ j • A₂) *ᵥ (selectivePrecondStep PInv w *ᵥ y) = d.ofLp :=
  ⟨Pi.single (finProdFinEquiv (⟨0, hm⟩, j)) ‖d‖,
    selectivePrecondStep_exact_coord_at_shift hm hd hw0 hPj⟩

/-- **Exact 1-step zero residual of `shiftedMpgmresApprox` at every preconditioner shift
$\sigma = \tau_j$**: in any `IsShiftedMPArnoldi` decomposition over `selectivePrecondStep PInv w`
with $0 < m$, $w_0 = V_{\bullet, 0}$, and $(A_1 + \tau_j A_2) P_j^{-1} = I_n$, the MPGMRES-Sh
iterate achieves exact zero residual at $\sigma = \tau_j$. -/
theorem IsShiftedMPArnoldi.sub_shiftedMpgmresApprox_eq_zero_at_precond_shift
    {n r m np : ℕ} (hm : 0 < m)
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℝ} {d : EuclideanSpace ℝ (Fin n)}
    {V : Matrix (Fin n) (Fin (r + 1)) ℝ} {τ : Fin np → ℝ}
    {PInv : Fin np → Matrix (Fin n) (Fin n) ℝ} {w : Fin m → Fin n → ℝ}
    {E : Matrix (Fin r) (Fin (m * np)) ℝ} {T : Matrix (Fin (m * np)) (Fin (m * np)) ℝ}
    {HBar : Matrix (Fin (r + 1)) (Fin (m * np)) ℝ}
    (h : IsShiftedMPArnoldi A₁ A₂ d V (selectivePrecondStep PInv w) E T HBar)
    (hw0 : w ⟨0, hm⟩ = fun i ↦ V i ⟨0, Nat.succ_pos r⟩)
    {j : Fin np} (hPj : (A₁ + τ j • A₂) * PInv j = 1) :
    d - (A₁ + τ j • A₂).toEuclideanLin
      (shiftedMpgmresApprox (selectivePrecondStep PInv w) E T HBar d (τ j)) = 0 := by
  refine (h.sub_shiftedMpgmresApprox_eq_zero_iff (τ j)).mpr ?_
  refine ⟨EuclideanSpace.single (finProdFinEquiv (⟨0, hm⟩, j)) ‖d‖, ?_⟩
  apply WithLp.ofLp_injective 2
  exact selectivePrecondStep_exact_coord_at_shift hm h.2.1 hw0 hPj

/-- Concrete `Fin 2` positive and negative separation witnesses for `Matrix.IsShiftedMPArnoldi`
with $n_p = 2$ distinct preconditioner shifts $\tau_0 \ne \tau_1$, distinct preconditioner inverses
$P_0^{-1} \ne P_1^{-1}$, nonzero right-hand side $d \ne 0$, and exact zero MPGMRES-Sh residual at
both $\tau_0$ and $\tau_1$. -/
theorem exists_isShiftedMPArnoldi_and_not_fin_two :
    (∃ (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) (τ : Fin 2 → ℝ)
      (PInv : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (d : EuclideanSpace ℝ (Fin 2))
      (V : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 1 → Fin 2 → ℝ)
      (HBar : Matrix (Fin 2) (Fin (1 * 2)) ℝ),
      τ 0 ≠ τ 1 ∧ PInv 0 ≠ PInv 1 ∧ d ≠ 0 ∧
        (∀ j : Fin 2, (A₁ + τ j • A₂) * PInv j = 1) ∧
        IsShiftedMPArnoldi A₁ A₂ d V (selectivePrecondStep PInv w)
          (selectiveOnesSelector 1 2) (selectiveShiftDiag 1 τ) HBar ∧
        ∀ j : Fin 2,
          d - (A₁ + τ j • A₂).toEuclideanLin
            (shiftedMpgmresApprox (selectivePrecondStep PInv w)
              (selectiveOnesSelector 1 2) (selectiveShiftDiag 1 τ) HBar d (τ j)) = 0) ∧
      ∃ (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) (d : EuclideanSpace ℝ (Fin 2))
        (V Z : Matrix (Fin 2) (Fin 2) ℝ) (E : Matrix (Fin 1) (Fin 2) ℝ)
        (T HBar : Matrix (Fin 2) (Fin 2) ℝ),
        ¬ IsShiftedMPArnoldi A₁ A₂ d V Z E T HBar := by
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let A₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  let τ : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 2
  let PInv : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun j ↦
    Matrix.of fun r c ↦ if r = c then 1 else if r = 1 ∧ c = 0 then -(τ j) else 0
  let d : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let V : Matrix (Fin 2) (Fin 2) ℝ := 1
  let w : Fin 1 → Fin 2 → ℝ := fun k i ↦ V.firstCols i k
  let HBar : Matrix (Fin 2) (Fin (1 * 2)) ℝ := A₂ * selectivePrecondStep PInv w
  have hτ : τ 0 ≠ τ 1 := by norm_num [τ]
  have hPne : PInv 0 ≠ PInv 1 := fun heq ↦ by
    have h10 := congr_fun (congr_fun heq 1) 0
    norm_num [PInv, τ] at h10
  have hd_ne : d ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_arg (WithLp.ofLp (p := 2)) h0) 0
    simp [d] at h00
  have hP : ∀ j : Fin 2, (A₁ + τ j • A₂) * PInv j = 1 := by
    intro j; ext r c
    fin_cases j <;> fin_cases r <;> fin_cases c <;>
      simp [A₁, A₂, PInv, τ, Matrix.mul_apply, Fin.sum_univ_two]
  have hd_norm : ‖d‖ = 1 := by simp [d, PiLp.norm_single]
  have hd_align : (‖d‖ : ℝ) • V.toEuclideanLin (EuclideanSpace.single ⟨0, Nat.succ_pos 1⟩ 1) = d :=
    by rw [hd_norm, one_smul]; simp [V, d]
  have hArn : IsShiftedMPArnoldi A₁ A₂ d V (selectivePrecondStep PInv w)
      (selectiveOnesSelector 1 2) (selectiveShiftDiag 1 τ) HBar :=
    IsShiftedMPArnoldi.of_selectivePrecondStep
      (by simp [V]) hd_align (by simp [V, HBar]) hP (fun _ ↦ rfl)
  have hw0 : w ⟨0, Nat.one_pos⟩ = fun i ↦ V i ⟨0, Nat.succ_pos 1⟩ := by
    ext i; simp [w]
  refine ⟨⟨A₁, A₂, τ, PInv, d, V, w, HBar, hτ, hPne, hd_ne, hP, hArn, fun j ↦
    hArn.sub_shiftedMpgmresApprox_eq_zero_at_precond_shift Nat.one_pos hw0 (hP j)⟩,
    ⟨1, 0, d, 1, 1, 0, 0, 0, fun hbad ↦ ?_⟩⟩
  have h00 := congr_fun (congr_fun hbad.2.2.2 0) 0
  simp at h00

end ShiftedMPGMRESOptimality

end Matrix
