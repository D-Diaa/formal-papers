module

public import PaperLib.Probability.StatisticalMechanics.PottsSpinGlass.Model
public import Mathlib.Analysis.Matrix.Order

/-!
# Matrix Order-Parameter Paths and Color Symmetry for Potts Spin Glasses

This module formalizes the space $\Pi_d$ of positive-semidefinite matrix order-parameter paths
associated with a prescribed color-proportion vector $d \in \mathbb{R}^\kappa$, canonical
replica-symmetric trial paths, Frobenius-norm and entrywise monotonicity estimates along Loewner-
monotone paths, and color-permutation symmetry of matrices and paths:

1. **Matrix order-parameter paths $\Pi_d$**: left-continuous on $[0, 1)$, Loewner-nondecreasing
   paths $\pi : \mathbb{R} \to S^\kappa_+$ with $\pi(0) = 0$ and $\pi(1) = \mathrm{diag}(d)$,
   diagonal and Cauchy–Schwarz entry bounds, and Schur-product Frobenius-norm increment bounds
   $\|\pi(v) - \pi(u)\|_F^2 \le \|\pi(v)\|_F^2 - \|\pi(u)\|_F^2$.
2. **Canonical replica-symmetric paths and color symmetry**: the zero-step path
   `pottsZeroStepPath d` (constant $0$ on $(-\infty, 1)$ with a jump to $\mathrm{diag}(d)$ at $1$,
   demonstrating failure of left-continuity at the right endpoint when $d \ne 0$) and the
   continuous linear path `pottsLinearPath d`, together with `IsColorSymmetricMatrix`,
   `IsColorSymmetricPath`, equivalence with permutation conjugation `M.submatrix σ σ = M`,
   positive uniform-proportion witnesses, and an explicit non-symmetric diagonal counterexample.

## Main declarations

* `PaperLib.ProbabilityTheory.posSemidef_apply_sq_le_diag_mul`,
  `PaperLib.ProbabilityTheory.posSemidef_sum_sq_sub_le`,
  `PaperLib.ProbabilityTheory.posSemidef_sum_sq_le_of_sub_posSemidef`:
  entrywise Cauchy–Schwarz inequality and Frobenius-norm monotonicity for Loewner-ordered
  positive-semidefinite real matrices.
* `PaperLib.ProbabilityTheory.IsPottsMatrixPath`,
  `PaperLib.ProbabilityTheory.pottsMatrixPathSpace`: admissibility predicate and set $\Pi_d$ of
  Potts matrix order-parameter paths.
* `PaperLib.ProbabilityTheory.pottsZeroStepPath`,
  `PaperLib.ProbabilityTheory.isPottsMatrixPath_pottsZeroStepPath`,
  `PaperLib.ProbabilityTheory.pottsMatrixPathSpace_nonempty`,
  `PaperLib.ProbabilityTheory.not_continuousWithinAt_pottsZeroStepPath_one`: canonical zero-step
  trial path, nonemptiness of $\Pi_d$ for $d \ge 0$, and endpoint jump witness at $u = 1$.
* `PaperLib.ProbabilityTheory.pottsLinearPath`,
  `PaperLib.ProbabilityTheory.continuous_pottsLinearPath`,
  `PaperLib.ProbabilityTheory.isPottsMatrixPath_pottsLinearPath`: continuous linear diagonal
  path in $\Pi_d$.
* `PaperLib.ProbabilityTheory.IsColorSymmetricMatrix`,
  `PaperLib.ProbabilityTheory.IsColorSymmetricPath`,
  `PaperLib.ProbabilityTheory.isColorSymmetricMatrix_iff_submatrix_perm`: constant-diagonal /
  constant-off-diagonal color symmetry and its characterization via `Equiv.Perm (Fin κ)`
  conjugation.
* `PaperLib.ProbabilityTheory.isColorSymmetricPath_pottsZeroStepPath_uniform`,
  `PaperLib.ProbabilityTheory.isColorSymmetricPath_pottsLinearPath_uniform`,
  `PaperLib.ProbabilityTheory.not_isColorSymmetricMatrix_diagonal_one_zero`: color-symmetric
  uniform paths and separating negative witness.
-/

public section

open Finset Matrix Set
open scoped MatrixOrder Topology

namespace PaperLib.ProbabilityTheory

/-! ### Positive-semidefinite entrywise and Frobenius-norm inequalities -/

section PosSemidefBounds

/-- Entrywise Cauchy–Schwarz inequality for positive-semidefinite real matrices:
$(M_{ij})^2 \le M_{ii} M_{jj}$ for all $i, j$. -/
theorem posSemidef_apply_sq_le_diag_mul {κ : ℕ} {M : Matrix (Fin κ) (Fin κ) ℝ}
    (hM : M.PosSemidef) (i j : Fin κ) :
    (M i j) ^ 2 ≤ M i i * M j j := by
  have hsymm : M j i = M i j := by
    have h := congr_fun (congr_fun (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian) i) j
    simpa [Matrix.transpose_apply] using h
  have hquad (a b : ℝ) : 0 ≤ a ^ 2 * M i i + 2 * a * b * M i j + b ^ 2 * M j j := by
    let x : Fin κ → ℝ := a • Pi.single i 1 + b • Pi.single j 1
    have hnn := hM.dotProduct_mulVec_nonneg x
    have hexp : star x ⬝ᵥ (M *ᵥ x) = a ^ 2 * M i i + 2 * a * b * M i j + b ^ 2 * M j j := by
      simp only [x, star_trivial, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_single_one,
        add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, single_dotProduct,
        Matrix.col_apply, smul_eq_mul, one_mul, hsymm]
      ring
    rwa [hexp] at hnn
  rcases eq_or_lt_of_le (hM.diag_nonneg (i := i)) with hii | hii
  · by_cases hij : M i j = 0
    · rw [hij, ← hii]
      norm_num
    · exfalso
      have hbad := hquad (-(M j j + 1) / (2 * M i j)) 1
      rw [← hii] at hbad
      have hsimpl : (-(M j j + 1) / (2 * M i j)) ^ 2 * 0 +
          2 * (-(M j j + 1) / (2 * M i j)) * 1 * M i j + 1 ^ 2 * M j j = -1 := by
        field_simp [hij]
        ring
      linarith
  · have h := hquad (-M i j) (M i i)
    nlinarith

private lemma sum_mul_sub_nonneg_of_posSemidef {κ : ℕ} {A B : Matrix (Fin κ) (Fin κ) ℝ}
    (hA : A.PosSemidef) (hBA : (B - A).PosSemidef) :
    0 ≤ ∑ i : Fin κ, ∑ j : Fin κ, A i j * (B i j - A i j) := by
  have hH : (A ⊙ (B - A)).PosSemidef := hA.hadamard hBA
  have hnn := hH.dotProduct_mulVec_nonneg (fun _ : Fin κ ↦ (1 : ℝ))
  simpa [dotProduct, Matrix.mulVec, Matrix.hadamard_apply] using hnn

/-- **Schur–Frobenius increment bound**: if `A` and `B - A` are positive semidefinite, then
$\|B - A\|_F^2 \le \|B\|_F^2 - \|A\|_F^2$. -/
theorem posSemidef_sum_sq_sub_le {κ : ℕ} {A B : Matrix (Fin κ) (Fin κ) ℝ}
    (hA : A.PosSemidef) (hBA : (B - A).PosSemidef) :
    ∑ i : Fin κ, ∑ j : Fin κ, ((B - A) i j) ^ 2 ≤
      (∑ i : Fin κ, ∑ j : Fin κ, (B i j) ^ 2) - ∑ i : Fin κ, ∑ j : Fin κ, (A i j) ^ 2 := by
  have hinner := sum_mul_sub_nonneg_of_posSemidef hA hBA
  have hid : (∑ i : Fin κ, ∑ j : Fin κ, (B i j) ^ 2) -
      (∑ i : Fin κ, ∑ j : Fin κ, (A i j) ^ 2) -
        (∑ i : Fin κ, ∑ j : Fin κ, ((B - A) i j) ^ 2) =
          2 * ∑ i : Fin κ, ∑ j : Fin κ, A i j * (B i j - A i j) := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Matrix.sub_apply]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- **Frobenius-norm monotonicity under Loewner order**: if `A` and `B - A` are positive
semidefinite, then $\sum_{i, j} A_{ij}^2 \le \sum_{i, j} B_{ij}^2$. -/
theorem posSemidef_sum_sq_le_of_sub_posSemidef {κ : ℕ} {A B : Matrix (Fin κ) (Fin κ) ℝ}
    (hA : A.PosSemidef) (hBA : (B - A).PosSemidef) :
    ∑ i : Fin κ, ∑ j : Fin κ, (A i j) ^ 2 ≤ ∑ i : Fin κ, ∑ j : Fin κ, (B i j) ^ 2 := by
  have hsub := posSemidef_sum_sq_sub_le hA hBA
  have hnn : 0 ≤ ∑ i : Fin κ, ∑ j : Fin κ, ((B - A) i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

end PosSemidefBounds

/-! ### Matrix order-parameter path space $\Pi_d$ -/

section MatrixPathSpace

/-- Admissibility predicate for a Potts matrix order-parameter path
$\pi : \mathbb{R} \to \mathrm{Matrix}(\mathrm{Fin}\,\kappa, \mathrm{Fin}\,\kappa, \mathbb{R})$
associated with color-proportion vector $d$: positive semidefiniteness on $[0, 1]$, left-continuity
on $[0, 1)$, Loewner monotonicity $\pi(v) - \pi(u) \in S^\kappa_+$ for $0 \le u \le v \le 1$,
$\pi(0) = 0$, and $\pi(1) = \mathrm{diag}(d)$. -/
def IsPottsMatrixPath {κ : ℕ} (d : Fin κ → ℝ) (π : ℝ → Matrix (Fin κ) (Fin κ) ℝ) : Prop :=
  (∀ u ∈ Set.Icc (0 : ℝ) 1, (π u).PosSemidef) ∧
    (∀ u ∈ Set.Ico (0 : ℝ) 1, ContinuousWithinAt π (Set.Icc 0 u) u) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, u ≤ v → (π v - π u).PosSemidef) ∧
    π 0 = 0 ∧ π 1 = Matrix.diagonal d

/-- Definitional expansion of `IsPottsMatrixPath`. -/
theorem isPottsMatrixPath_def {κ : ℕ} (d : Fin κ → ℝ) (π : ℝ → Matrix (Fin κ) (Fin κ) ℝ) :
    IsPottsMatrixPath d π =
      ((∀ u ∈ Set.Icc (0 : ℝ) 1, (π u).PosSemidef) ∧
        (∀ u ∈ Set.Ico (0 : ℝ) 1, ContinuousWithinAt π (Set.Icc 0 u) u) ∧
        (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, u ≤ v → (π v - π u).PosSemidef) ∧
        π 0 = 0 ∧ π 1 = Matrix.diagonal d) := by rfl

/-- Unfolding characterization of `IsPottsMatrixPath`. -/
@[grind =] theorem isPottsMatrixPath_iff {κ : ℕ} {d : Fin κ → ℝ}
    {π : ℝ → Matrix (Fin κ) (Fin κ) ℝ} :
    IsPottsMatrixPath d π ↔
      (∀ u ∈ Set.Icc (0 : ℝ) 1, (π u).PosSemidef) ∧
        (∀ u ∈ Set.Ico (0 : ℝ) 1, ContinuousWithinAt π (Set.Icc 0 u) u) ∧
        (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, u ≤ v → (π v - π u).PosSemidef) ∧
        π 0 = 0 ∧ π 1 = Matrix.diagonal d := by rfl

/-- The set $\Pi_d$ of admissible Potts matrix order-parameter paths for $d : \mathrm{Fin}\,\kappa
\to \mathbb{R}$. -/
def pottsMatrixPathSpace {κ : ℕ} (d : Fin κ → ℝ) : Set (ℝ → Matrix (Fin κ) (Fin κ) ℝ) :=
  {π | IsPottsMatrixPath d π}

/-- Definitional expansion of `pottsMatrixPathSpace`. -/
theorem pottsMatrixPathSpace_def {κ : ℕ} (d : Fin κ → ℝ) :
    pottsMatrixPathSpace d = {π | IsPottsMatrixPath d π} := by rfl

/-- Membership characterization for `pottsMatrixPathSpace d`. -/
@[simp, grind =] theorem mem_pottsMatrixPathSpace_iff {κ : ℕ} {d : Fin κ → ℝ}
    {π : ℝ → Matrix (Fin κ) (Fin κ) ℝ} :
    π ∈ pottsMatrixPathSpace d ↔ IsPottsMatrixPath d π := by rfl

/-- Every matrix value `π u` of an admissible path is positive semidefinite for `u ∈ [0, 1]`. -/
theorem IsPottsMatrixPath.posSemidef {κ : ℕ} {d : Fin κ → ℝ}
    {π : ℝ → Matrix (Fin κ) (Fin κ) ℝ} (hπ : IsPottsMatrixPath d π)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : (π u).PosSemidef :=
  hπ.1 u hu

/-- Left-continuity of an admissible path `π` at every point `u ∈ [0, 1)`. -/
theorem IsPottsMatrixPath.leftContinuous {κ : ℕ} {d : Fin κ → ℝ}
    {π : ℝ → Matrix (Fin κ) (Fin κ) ℝ} (hπ : IsPottsMatrixPath d π)
    {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) : ContinuousWithinAt π (Set.Icc 0 u) u :=
  hπ.2.1 u hu

/-- Positive semidefiniteness of increments `π v - π u` for `0 ≤ u ≤ v ≤ 1`. -/
theorem IsPottsMatrixPath.sub_posSemidef {κ : ℕ} {d : Fin κ → ℝ}
    {π : ℝ → Matrix (Fin κ) (Fin κ) ℝ} (hπ : IsPottsMatrixPath d π)
    {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) (huv : u ≤ v) :
    (π v - π u).PosSemidef :=
  hπ.2.2.1 u hu v hv huv

/-- Left-endpoint boundary value `π 0 = 0`. -/
theorem IsPottsMatrixPath.zero_eq {κ : ℕ} {d : Fin κ → ℝ}
    {π : ℝ → Matrix (Fin κ) (Fin κ) ℝ} (hπ : IsPottsMatrixPath d π) : π 0 = 0 :=
  hπ.2.2.2.1

/-- Right-endpoint boundary value `π 1 = Matrix.diagonal d`. -/
theorem IsPottsMatrixPath.one_eq {κ : ℕ} {d : Fin κ → ℝ}
    {π : ℝ → Matrix (Fin κ) (Fin κ) ℝ} (hπ : IsPottsMatrixPath d π) : π 1 = Matrix.diagonal d :=
  hπ.2.2.2.2

/-- Symmetry `(π u).IsSymm` of every matrix along an admissible path on `[0, 1]`. -/
theorem IsPottsMatrixPath.isSymm {κ : ℕ} {d : Fin κ → ℝ}
    {π : ℝ → Matrix (Fin κ) (Fin κ) ℝ} (hπ : IsPottsMatrixPath d π)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : (π u).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (hπ.posSemidef hu).isHermitian

/-- For every `u ∈ [0, 1]`, the remaining increment `Matrix.diagonal d - π u` is positive
semidefinite. -/
theorem IsPottsMatrixPath.diagonal_sub_posSemidef {κ : ℕ} {d : Fin κ → ℝ}
    {π : ℝ → Matrix (Fin κ) (Fin κ) ℝ} (hπ : IsPottsMatrixPath d π)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : (Matrix.diagonal d - π u).PosSemidef :=
  hπ.one_eq ▸ hπ.sub_posSemidef hu ⟨zero_le_one, le_rfl⟩ hu.2

/-- Nonnegativity of diagonal entries `0 ≤ π u k k` along an admissible path for `u ∈ [0, 1]`. -/
theorem IsPottsMatrixPath.nonneg_diag {κ : ℕ} {d : Fin κ → ℝ}
    {π : ℝ → Matrix (Fin κ) (Fin κ) ℝ} (hπ : IsPottsMatrixPath d π)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (k : Fin κ) : 0 ≤ π u k k :=
  (hπ.posSemidef hu).diag_nonneg

/-- Upper bound `π u k k ≤ d k` on diagonal entries along an admissible path for `u ∈ [0, 1]`. -/
theorem IsPottsMatrixPath.diag_le {κ : ℕ} {d : Fin κ → ℝ}
    {π : ℝ → Matrix (Fin κ) (Fin κ) ℝ} (hπ : IsPottsMatrixPath d π)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (k : Fin κ) : π u k k ≤ d k := by
  have h := (hπ.diagonal_sub_posSemidef hu).diag_nonneg (i := k)
  simpa [Matrix.sub_apply, Matrix.diagonal_apply_eq] using h

/-- Existence of an admissible path in $\Pi_d$ implies `0 ≤ d k` for every `k : Fin κ`. -/
theorem IsPottsMatrixPath.endpoint_nonneg {κ : ℕ} {d : Fin κ → ℝ}
    {π : ℝ → Matrix (Fin κ) (Fin κ) ℝ} (hπ : IsPottsMatrixPath d π) (k : Fin κ) :
    0 ≤ d k :=
  (Matrix.posSemidef_diagonal_iff.mp (hπ.one_eq ▸ hπ.posSemidef ⟨zero_le_one, le_rfl⟩)) k

/-- Entrywise Cauchy–Schwarz bound `(π u i j) ^ 2 ≤ π u i i * π u j j` along `π ∈ Π_d`. -/
theorem IsPottsMatrixPath.apply_sq_le_diag_mul {κ : ℕ} {d : Fin κ → ℝ}
    {π : ℝ → Matrix (Fin κ) (Fin κ) ℝ} (hπ : IsPottsMatrixPath d π)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (i j : Fin κ) :
    (π u i j) ^ 2 ≤ π u i i * π u j j :=
  posSemidef_apply_sq_le_diag_mul (hπ.posSemidef hu) i j

/-- Frobenius-norm increment bound along an admissible path: for `0 ≤ u ≤ v ≤ 1`,
$\sum_{i, j} (\pi(v)_{ij} - \pi(u)_{ij})^2 \le \sum_{i, j} \pi(v)_{ij}^2 -
\sum_{i, j} \pi(u)_{ij}^2$. -/
theorem IsPottsMatrixPath.sum_sq_sub_le {κ : ℕ} {d : Fin κ → ℝ}
    {π : ℝ → Matrix (Fin κ) (Fin κ) ℝ} (hπ : IsPottsMatrixPath d π)
    {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) (huv : u ≤ v) :
    ∑ i : Fin κ, ∑ j : Fin κ, ((π v - π u) i j) ^ 2 ≤
      (∑ i : Fin κ, ∑ j : Fin κ, (π v i j) ^ 2) - ∑ i : Fin κ, ∑ j : Fin κ, (π u i j) ^ 2 :=
  posSemidef_sum_sq_sub_le (hπ.posSemidef hu) (hπ.sub_posSemidef hu hv huv)

/-- Monotonicity of the squared Frobenius norm $u \mapsto \sum_{i, j} \pi(u)_{ij}^2$ on `[0, 1]`
along any admissible path `π ∈ Π_d`. -/
theorem IsPottsMatrixPath.sum_sq_mono {κ : ℕ} {d : Fin κ → ℝ}
    {π : ℝ → Matrix (Fin κ) (Fin κ) ℝ} (hπ : IsPottsMatrixPath d π)
    {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) (huv : u ≤ v) :
    ∑ i : Fin κ, ∑ j : Fin κ, (π u i j) ^ 2 ≤ ∑ i : Fin κ, ∑ j : Fin κ, (π v i j) ^ 2 :=
  posSemidef_sum_sq_le_of_sub_posSemidef (hπ.posSemidef hu) (hπ.sub_posSemidef hu hv huv)

/-- Uniform Frobenius-norm bound $\sum_{i, j} \pi(u)_{ij}^2 \le \sum_k d_k^2$ for every
`u ∈ [0, 1]` along `π ∈ Π_d`. -/
theorem IsPottsMatrixPath.sum_sq_le_sum_sq_diag {κ : ℕ} {d : Fin κ → ℝ}
    {π : ℝ → Matrix (Fin κ) (Fin κ) ℝ} (hπ : IsPottsMatrixPath d π)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i : Fin κ, ∑ j : Fin κ, (π u i j) ^ 2 ≤ ∑ k : Fin κ, (d k) ^ 2 := by
  refine (hπ.sum_sq_mono hu ⟨zero_le_one, le_rfl⟩ hu.2).trans_eq ?_
  rw [hπ.one_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [Matrix.diagonal_apply_ne _ hji.symm, zero_pow
    two_ne_zero]) (by simp), Matrix.diagonal_apply_eq]

end MatrixPathSpace

/-! ### Canonical replica-symmetric paths and color symmetry -/

section ReplicaSymmetricAndColorSymmetry

/-- The canonical zero-step replica-symmetric matrix path equal to `0` on `(-∞, 1)` and jumping to
`Matrix.diagonal d` on `[1, +∞)`. -/
noncomputable def pottsZeroStepPath {κ : ℕ} (d : Fin κ → ℝ) (u : ℝ) :
    Matrix (Fin κ) (Fin κ) ℝ :=
  if u < 1 then 0 else Matrix.diagonal d

/-- Definitional expansion of `pottsZeroStepPath`. -/
theorem pottsZeroStepPath_def {κ : ℕ} (d : Fin κ → ℝ) (u : ℝ) :
    pottsZeroStepPath d u = if u < 1 then 0 else Matrix.diagonal d := by rfl

/-- For `u < 1`, `pottsZeroStepPath d u` vanishes. -/
@[simp, grind =] theorem pottsZeroStepPath_of_lt_one {κ : ℕ} (d : Fin κ → ℝ) {u : ℝ}
    (hu : u < 1) : pottsZeroStepPath d u = 0 := by simp [pottsZeroStepPath_def, hu]

/-- For `1 ≤ u`, `pottsZeroStepPath d u` equals `Matrix.diagonal d`. -/
@[simp, grind =] theorem pottsZeroStepPath_of_ge_one {κ : ℕ} (d : Fin κ → ℝ) {u : ℝ}
    (hu : 1 ≤ u) : pottsZeroStepPath d u = Matrix.diagonal d := by simp [pottsZeroStepPath_def, hu]

/-- Left-endpoint evaluation `pottsZeroStepPath d 0 = 0`. -/
@[simp high, grind =] theorem pottsZeroStepPath_zero {κ : ℕ} (d : Fin κ → ℝ) :
    pottsZeroStepPath d 0 = 0 := pottsZeroStepPath_of_lt_one d zero_lt_one

/-- Right-endpoint evaluation `pottsZeroStepPath d 1 = Matrix.diagonal d`. -/
@[simp high, grind =] theorem pottsZeroStepPath_one {κ : ℕ} (d : Fin κ → ℝ) :
    pottsZeroStepPath d 1 = Matrix.diagonal d := pottsZeroStepPath_of_ge_one d le_rfl

/-- Whenever `∀ k, 0 ≤ d k`, `pottsZeroStepPath d` is an admissible path in $\Pi_d$. -/
theorem isPottsMatrixPath_pottsZeroStepPath {κ : ℕ} {d : Fin κ → ℝ} (hd : ∀ k, 0 ≤ d k) :
    IsPottsMatrixPath d (pottsZeroStepPath d) := by
  refine ⟨fun u _ ↦ ?_, fun u hu ↦ ?_, fun u _ v _ huv ↦ ?_,
    pottsZeroStepPath_zero d, pottsZeroStepPath_one d⟩
  · by_cases h : u < 1
    · rw [pottsZeroStepPath_of_lt_one d h]
      exact Matrix.PosSemidef.zero
    · rw [pottsZeroStepPath_of_ge_one d (le_of_not_gt h)]
      exact Matrix.posSemidef_diagonal_iff.mpr hd
  · exact continuousWithinAt_const.congr
      (fun x hx ↦ pottsZeroStepPath_of_lt_one d (lt_of_le_of_lt hx.2 hu.2))
      (pottsZeroStepPath_of_lt_one d hu.2)
  · by_cases hv1 : v < 1
    · rw [pottsZeroStepPath_of_lt_one d hv1,
        pottsZeroStepPath_of_lt_one d (lt_of_le_of_lt huv hv1), sub_self]
      exact Matrix.PosSemidef.zero
    · rw [pottsZeroStepPath_of_ge_one d (le_of_not_gt hv1)]
      by_cases hu1 : u < 1
      · rw [pottsZeroStepPath_of_lt_one d hu1, sub_zero]
        exact Matrix.posSemidef_diagonal_iff.mpr hd
      · rw [pottsZeroStepPath_of_ge_one d (le_of_not_gt hu1), sub_self]
        exact Matrix.PosSemidef.zero

/-- Nonemptiness of `pottsMatrixPathSpace d` whenever `∀ k, 0 ≤ d k`. -/
theorem pottsMatrixPathSpace_nonempty {κ : ℕ} {d : Fin κ → ℝ} (hd : ∀ k, 0 ≤ d k) :
    (pottsMatrixPathSpace d).Nonempty :=
  ⟨pottsZeroStepPath d, isPottsMatrixPath_pottsZeroStepPath hd⟩

/-- **Endpoint jump witness**: whenever `d ≠ 0`, `pottsZeroStepPath d` is NOT left-continuous at
the right endpoint `u = 1` within `Set.Icc 0 1` (justifying restriction of left-continuity in
`IsPottsMatrixPath` to `Set.Ico 0 1`). -/
theorem not_continuousWithinAt_pottsZeroStepPath_one {κ : ℕ} {d : Fin κ → ℝ} (hd : d ≠ 0) :
    ¬ ContinuousWithinAt (pottsZeroStepPath d) (Set.Icc 0 1) 1 := by
  obtain ⟨k, hdk⟩ := Function.ne_iff.mp hd
  intro hc
  have hcont_eval : Continuous (fun M : Matrix (Fin κ) (Fin κ) ℝ ↦ M k k) := by fun_prop
  have hcoord : ContinuousWithinAt (fun u : ℝ ↦ pottsZeroStepPath d u k k) (Set.Icc 0 1) 1 :=
    hcont_eval.continuousAt.comp_continuousWithinAt hc
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hcoord |d k| (abs_pos.mpr hdk)
  let u : ℝ := max 0 (1 - δ / 2)
  have hu0 : 0 ≤ u := le_max_left _ _
  have hu1 : u < 1 := max_lt zero_lt_one (by linarith)
  have hdist_u : dist u 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu1)]
    have hle : 1 - δ / 2 ≤ u := le_max_right _ _
    linarith
  have hval := hball ⟨hu0, hu1.le⟩ hdist_u
  rw [pottsZeroStepPath_of_lt_one d hu1, pottsZeroStepPath_one d, Matrix.zero_apply,
    Matrix.diagonal_apply_eq, Real.dist_eq, zero_sub, abs_neg] at hval
  exact lt_irrefl _ hval

/-- The continuous linear diagonal path $u \mapsto u \cdot \mathrm{diag}(d)$. -/
noncomputable def pottsLinearPath {κ : ℕ} (d : Fin κ → ℝ) (u : ℝ) :
    Matrix (Fin κ) (Fin κ) ℝ :=
  u • Matrix.diagonal d

/-- Definitional expansion of `pottsLinearPath`. -/
theorem pottsLinearPath_def {κ : ℕ} (d : Fin κ → ℝ) (u : ℝ) :
    pottsLinearPath d u = u • Matrix.diagonal d := by rfl

/-- Evaluation of `pottsLinearPath` at `u = 0`. -/
@[simp, grind =] theorem pottsLinearPath_zero {κ : ℕ} (d : Fin κ → ℝ) :
    pottsLinearPath d 0 = 0 := by
  simp [pottsLinearPath_def]

/-- Evaluation of `pottsLinearPath` at `u = 1`. -/
@[simp, grind =] theorem pottsLinearPath_one {κ : ℕ} (d : Fin κ → ℝ) :
    pottsLinearPath d 1 = Matrix.diagonal d := by
  simp [pottsLinearPath_def]

/-- Global continuity of `pottsLinearPath d : ℝ → Matrix (Fin κ) (Fin κ) ℝ`. -/
theorem continuous_pottsLinearPath {κ : ℕ} (d : Fin κ → ℝ) :
    Continuous (pottsLinearPath d) := by
  rw [show pottsLinearPath d = fun u : ℝ ↦ u • Matrix.diagonal d from rfl]
  exact continuous_id.smul continuous_const

/-- Whenever `∀ k, 0 ≤ d k`, `pottsLinearPath d` is an admissible path in $\Pi_d$. -/
theorem isPottsMatrixPath_pottsLinearPath {κ : ℕ} {d : Fin κ → ℝ} (hd : ∀ k, 0 ≤ d k) :
    IsPottsMatrixPath d (pottsLinearPath d) := by
  have hdiag : (Matrix.diagonal d).PosSemidef := Matrix.posSemidef_diagonal_iff.mpr hd
  refine ⟨fun u hu ↦ hdiag.smul hu.1,
    fun u _ ↦ (continuous_pottsLinearPath d).continuousAt.continuousWithinAt,
    fun u _ v _ huv ↦ ?_, pottsLinearPath_zero d, pottsLinearPath_one d⟩
  rw [pottsLinearPath_def, pottsLinearPath_def, ← sub_smul]
  exact hdiag.smul (sub_nonneg.mpr huv)

/-- Color-permutation symmetry of a $\kappa \times \kappa$ matrix $M$: all diagonal entries of $M$
coincide and all off-diagonal entries of $M$ coincide. -/
def IsColorSymmetricMatrix {κ : ℕ} (M : Matrix (Fin κ) (Fin κ) ℝ) : Prop :=
  (∀ k l : Fin κ, M k k = M l l) ∧
    (∀ k₁ l₁ k₂ l₂ : Fin κ, k₁ ≠ l₁ → k₂ ≠ l₂ → M k₁ l₁ = M k₂ l₂)

/-- Definitional expansion of `IsColorSymmetricMatrix`. -/
theorem isColorSymmetricMatrix_def {κ : ℕ} (M : Matrix (Fin κ) (Fin κ) ℝ) :
    IsColorSymmetricMatrix M =
      ((∀ k l : Fin κ, M k k = M l l) ∧
        (∀ k₁ l₁ k₂ l₂ : Fin κ, k₁ ≠ l₁ → k₂ ≠ l₂ → M k₁ l₁ = M k₂ l₂)) := by rfl

/-- Unfolding characterization of `IsColorSymmetricMatrix`. -/
@[grind =] theorem isColorSymmetricMatrix_iff {κ : ℕ} {M : Matrix (Fin κ) (Fin κ) ℝ} :
    IsColorSymmetricMatrix M ↔
      (∀ k l : Fin κ, M k k = M l l) ∧
        (∀ k₁ l₁ k₂ l₂ : Fin κ, k₁ ≠ l₁ → k₂ ≠ l₂ → M k₁ l₁ = M k₂ l₂) := by rfl

/-- Color-permutation symmetry of a matrix path $\pi$ on `[0, 1]`. -/
def IsColorSymmetricPath {κ : ℕ} (π : ℝ → Matrix (Fin κ) (Fin κ) ℝ) : Prop :=
  ∀ u ∈ Set.Icc (0 : ℝ) 1, IsColorSymmetricMatrix (π u)

/-- Definitional expansion of `IsColorSymmetricPath`. -/
theorem isColorSymmetricPath_def {κ : ℕ} (π : ℝ → Matrix (Fin κ) (Fin κ) ℝ) :
    IsColorSymmetricPath π = (∀ u ∈ Set.Icc (0 : ℝ) 1, IsColorSymmetricMatrix (π u)) := by rfl

/-- Unfolding characterization of `IsColorSymmetricPath`. -/
@[grind =] theorem isColorSymmetricPath_iff {κ : ℕ}
    {π : ℝ → Matrix (Fin κ) (Fin κ) ℝ} :
    IsColorSymmetricPath π ↔ ∀ u ∈ Set.Icc (0 : ℝ) 1, IsColorSymmetricMatrix (π u) := by rfl

/-- **Permutation-invariance characterization of `IsColorSymmetricMatrix`**: a matrix
`M : Matrix (Fin κ) (Fin κ) ℝ` has constant diagonal and constant off-diagonal entries if and only
if `M.submatrix σ σ = M` for every color permutation `σ : Equiv.Perm (Fin κ)`. -/
theorem isColorSymmetricMatrix_iff_submatrix_perm {κ : ℕ} {M : Matrix (Fin κ) (Fin κ) ℝ} :
    IsColorSymmetricMatrix M ↔ ∀ σ : Equiv.Perm (Fin κ), M.submatrix σ σ = M := by
  constructor
  · intro h σ
    ext i j
    simp only [Matrix.submatrix_apply]
    by_cases hij : i = j
    · subst hij
      exact h.1 (σ i) i
    · exact h.2 (σ i) (σ j) i j (σ.injective.ne hij) hij
  · intro h
    have happ (σ : Equiv.Perm (Fin κ)) (i j : Fin κ) : M (σ i) (σ j) = M i j := by
      simpa [Matrix.submatrix_apply] using congr_fun (congr_fun (h σ) i) j
    refine ⟨fun k l ↦ ?_, fun k₁ l₁ k₂ l₂ hk₁ hk₂ ↦ ?_⟩
    · have hswap := happ (Equiv.swap k l) k k
      simpa [Equiv.swap_apply_left] using hswap.symm
    · let σ₁ : Equiv.Perm (Fin κ) := Equiv.swap k₁ k₂
      have hstep1 : M k₁ l₁ = M k₂ (σ₁ l₁) := by
        have hs := happ σ₁ k₂ (σ₁ l₁)
        simpa [σ₁, Equiv.swap_apply_right, Equiv.swap_apply_self] using hs
      have hne : k₂ ≠ σ₁ l₁ := by
        intro heq
        apply hk₁
        have h1 : σ₁ k₂ = σ₁ (σ₁ l₁) := congrArg σ₁ heq
        simpa [σ₁, Equiv.swap_apply_right, Equiv.swap_apply_self] using h1
      let σ₂ : Equiv.Perm (Fin κ) := Equiv.swap (σ₁ l₁) l₂
      have hstep2 : M k₂ (σ₁ l₁) = M k₂ l₂ := by
        have hs := happ σ₂ k₂ l₂
        rwa [Equiv.swap_apply_of_ne_of_ne hne hk₂, Equiv.swap_apply_right] at hs
      exact hstep1.trans hstep2

private lemma isColorSymmetricMatrix_zero (κ : ℕ) :
    IsColorSymmetricMatrix (0 : Matrix (Fin κ) (Fin κ) ℝ) :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl⟩

private lemma isColorSymmetricMatrix_diagonal_const (κ : ℕ) (c : ℝ) :
    IsColorSymmetricMatrix (Matrix.diagonal fun _ : Fin κ ↦ c) := by
  refine ⟨fun k l ↦ by simp, fun k₁ l₁ k₂ l₂ hk₁ hk₂ ↦ ?_⟩
  simp [Matrix.diagonal_apply_ne _ hk₁, Matrix.diagonal_apply_ne _ hk₂]

/-- Color symmetry of the uniform-proportion zero-step path
`pottsZeroStepPath (uniformColorProp κ)`. -/
theorem isColorSymmetricPath_pottsZeroStepPath_uniform (κ : ℕ) :
    IsColorSymmetricPath (pottsZeroStepPath (uniformColorProp κ)) := by
  intro u _
  by_cases hu : u < 1
  · rw [pottsZeroStepPath_of_lt_one _ hu]
    exact isColorSymmetricMatrix_zero κ
  · rw [pottsZeroStepPath_of_ge_one _ (le_of_not_gt hu), uniformColorProp_def]
    exact isColorSymmetricMatrix_diagonal_const κ (κ : ℝ)⁻¹

/-- Color symmetry of the uniform-proportion linear path
`pottsLinearPath (uniformColorProp κ)`. -/
theorem isColorSymmetricPath_pottsLinearPath_uniform (κ : ℕ) :
    IsColorSymmetricPath (pottsLinearPath (uniformColorProp κ)) := by
  intro u _
  rw [pottsLinearPath_def, uniformColorProp_def, ← Matrix.diagonal_smul]
  exact isColorSymmetricMatrix_diagonal_const κ (u * (κ : ℝ)⁻¹)

/-- Negative color-symmetry witness: `Matrix.diagonal ![1, 0]` is not color-symmetric. -/
theorem not_isColorSymmetricMatrix_diagonal_one_zero :
    ¬ IsColorSymmetricMatrix (Matrix.diagonal (![1, 0] : Fin 2 → ℝ)) := by
  intro h
  have h01 := h.1 0 1
  simp at h01

end ReplicaSymmetricAndColorSymmetry

end PaperLib.ProbabilityTheory
