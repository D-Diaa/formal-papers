module
public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.HarmonicPenalty
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Chain

/-!
# Harmonic-Weighted Graph Laplacians and Quasi-Monotone Discrete Poincaré Inequalities

General theory of harmonic-weighted discrete Poincaré inequalities on vertex
patches of discontinuous Galerkin (DG) and virtual element (VEM) meshes with high-contrast
diffusion coefficients: weighted variance and rank-one cycle/path Laplacians, generalized spectral
gap characterization $\lambda_2(L_\rho, D_\rho)$, contrast-independent bounds ($C_{\mathrm{opt}} \le
m^2$) under quasi-monotonicity, and exact sharpness theorems for checkerboard 4-cycles and
5-element closing-edge vs open-path patches.

## Main declarations
* `weightedMean`, `weightedVariance`, `harmonicCycleEnergy`, `harmonicPathEnergy`, `edgeLaplacian`,
  `cycleLaplacian`, `pathLaplacian`, `diagWeight`, `weightedVariance_add_sq`,
  `weightedMean_minimizes`, `weightedMean_orth`, `dotProduct_cycleLaplacian`,
  `dotProduct_pathLaplacian`, `cycleLaplacian_mulVec_one`, `posSemidef_cycleLaplacian`,
  `weightedVariance_eq_dotProduct_diagWeight`.
* `harmonicCycleEnergy_eq_zero_iff`, `normalizedCycleLaplacian`, `cycleSpectralGap`,
  `cycleSpectralGap_pos`, `cycleSpectralGap_mul_weightedVariance_le`,
  `exists_generalized_eigenvector_cycleSpectralGap`, `weightedVariance_le_inv_cycleSpectralGap_mul`.
* `IsCycleAdj`, `IsPathAdj`, `IsQuasiMonotoneCycle`, `IsBoundaryQuasiMonotonePath`,
  `weightedVariance_le_sq_of_isQuasiMonotoneCycle`,
  `inv_sq_le_cycleSpectralGap_of_isQuasiMonotoneCycle`,
  `weightedSqSum_le_sq_of_isBoundaryQuasiMonotonePath`, `isBoundaryQuasiMonotonePath_fin2_witness`.
* `checkerboard4Weight`, `not_isQuasiMonotoneCycle_checkerboard4`, `checkerboard4_eigenpairs`,
  `weightedVariance_checkerboard4_le`, `weightedVariance_checkerboard4_attained`, `patch5Weight`,
  `patch5CycleConst`, `patch5PathConst`, `isQuasiMonotoneCycle_patch5`, `patch5CycleConst_le_one`,
  `weightedVariance_patch5_cycle_le`, `exists_weightedVariance_patch5_cycle_eq`,
  `weightedVariance_patch5_path_le`, `exists_weightedVariance_patch5_path_eq`,
  `patch5PathConst_ge_linear`.
-/

@[expose] public section
open scoped Matrix
namespace NumericalAnalysis.DiscontinuousGalerkin
section WeightedLaplacian
/-- Weighted arithmetic mean `(∑ j, ρ j * α j) / (∑ j, ρ j)` on `Fin m`. -/
noncomputable def weightedMean {m : ℕ} (ρ α : Fin m → ℝ) : ℝ := (∑ j, ρ j * α j) / (∑ j, ρ j)

theorem weightedMean_def {m : ℕ} (ρ α : Fin m → ℝ) :
    weightedMean ρ α = (∑ j, ρ j * α j) / (∑ j, ρ j) := rfl

/-- Weighted variance `∑ j, ρ j * (α j - weightedMean ρ α)^2` on `Fin m`. -/
noncomputable def weightedVariance {m : ℕ} (ρ α : Fin m → ℝ) : ℝ :=
  ∑ j, ρ j * (α j - weightedMean ρ α) ^ 2

theorem weightedVariance_def {m : ℕ} (ρ α : Fin m → ℝ) :
    weightedVariance ρ α = ∑ j, ρ j * (α j - weightedMean ρ α) ^ 2 := rfl

/-- Nonnegativity of `weightedVariance` for nonnegative weights. -/
theorem weightedVariance_nonneg {m : ℕ} {ρ : Fin m → ℝ} (hρ : ∀ j, 0 ≤ ρ j) (α : Fin m → ℝ) :
    0 ≤ weightedVariance ρ α := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hρ j) (sq_nonneg _)

/-- Orthogonality of fluctuations `α - weightedMean ρ α` against `ρ` when `∑ j, ρ j ≠ 0`. -/
theorem weightedMean_orth {m : ℕ} {ρ : Fin m → ℝ} (hsum : ∑ j, ρ j ≠ 0) (α : Fin m → ℝ) :
    ∑ j, ρ j * (α j - weightedMean ρ α) = 0 := by
  rw [show ∑ j, ρ j * (α j - weightedMean ρ α) = (∑ j, ρ j * α j) - (∑ j, ρ j) * weightedMean ρ α
    by simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul],
    weightedMean, mul_div_cancel₀ _ hsum, sub_self]

/-- Exact bias-variance decomposition for `weightedVariance`. -/
theorem weightedVariance_add_sq {m : ℕ} {ρ : Fin m → ℝ} (hsum : ∑ j, ρ j ≠ 0) (α : Fin m → ℝ)
    (t : ℝ) : ∑ j, ρ j * (α j - t) ^ 2 =
      weightedVariance ρ α + (∑ j, ρ j) * (weightedMean ρ α - t) ^ 2 := by
  set μ : ℝ := weightedMean ρ α; have horth : ∑ j, ρ j * (α j - μ) = 0 := weightedMean_orth hsum α
  simp_rw [show ∀ j : Fin m, ρ j * (α j - t) ^ 2 = ρ j * (α j - μ) ^ 2 +
    2 * (μ - t) * (ρ j * (α j - μ)) + ρ j * (μ - t) ^ 2 from fun _ ↦ by ring,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, horth]; rw [weightedVariance]; ring

/-- Variational optimality of `weightedMean` for nonnegative weights. -/
theorem weightedMean_minimizes {m : ℕ} {ρ : Fin m → ℝ} (hρ : ∀ j, 0 ≤ ρ j) (α : Fin m → ℝ)
    (t : ℝ) : weightedVariance ρ α ≤ ∑ j, ρ j * (α j - t) ^ 2 := by
  have hsum_nn : 0 ≤ ∑ j, ρ j := Finset.sum_nonneg fun j _ ↦ hρ j; by_cases hsum : ∑ j, ρ j = 0
  · simp [weightedVariance, fun j ↦ le_antisymm
      ((Finset.single_le_sum (fun k _ ↦ hρ k) (Finset.mem_univ j)).trans_eq hsum) (hρ j)]
  · rw [weightedVariance_add_sq hsum α t]
    linarith [mul_nonneg hsum_nn (sq_nonneg (weightedMean ρ α - t))]

/-- Harmonic-weighted cycle Dirichlet energy on `Fin m`. -/
noncomputable def harmonicCycleEnergy {m : ℕ} [NeZero m] (ρ α : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, harmonicMean (ρ j) (ρ (j + 1)) * (α (j + 1) - α j) ^ 2

theorem harmonicCycleEnergy_def {m : ℕ} [NeZero m] (ρ α : Fin m → ℝ) : harmonicCycleEnergy ρ α =
    ∑ j : Fin m, harmonicMean (ρ j) (ρ (j + 1)) * (α (j + 1) - α j) ^ 2 := rfl

/-- Harmonic-weighted open-path Dirichlet energy omitting the closing edge `(m - 1, 0)`. -/
noncomputable def harmonicPathEnergy {m : ℕ} [NeZero m] (ρ α : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, if j.val + 1 < m then harmonicMean (ρ j) (ρ (j + 1)) * (α (j + 1) - α j) ^ 2 else 0

theorem harmonicPathEnergy_def {m : ℕ} [NeZero m] (ρ α : Fin m → ℝ) : harmonicPathEnergy ρ α = ∑ j,
    if j.val + 1 < m then harmonicMean (ρ j) (ρ (j + 1)) * (α (j + 1) - α j) ^ 2 else 0 := rfl

/-- The open-path energy is bounded above by the closed-cycle energy for nonnegative weights. -/
theorem harmonicPathEnergy_le_cycle {m : ℕ} [NeZero m] {ρ : Fin m → ℝ}
    (hρ : ∀ j, 0 ≤ ρ j) (α : Fin m → ℝ) : harmonicPathEnergy ρ α ≤ harmonicCycleEnergy ρ α :=
  Finset.sum_le_sum fun j _ ↦ by split_ifs <;>
    [exact le_rfl; exact mul_nonneg (harmonicMean_nonneg (hρ j) (hρ (j + 1))) (sq_nonneg _)]

/-- Diagonal vertex-weight matrix `D_ρ = diag(ρ)`. -/
def diagWeight {m : ℕ} (ρ : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal ρ

theorem diagWeight_def {m : ℕ} (ρ : Fin m → ℝ) : diagWeight ρ = Matrix.diagonal ρ := rfl

@[simp, grind =] theorem diagWeight_apply {m : ℕ} (ρ : Fin m → ℝ) (i j : Fin m) :
    diagWeight ρ i j = if i = j then ρ i else 0 := Matrix.diagonal_apply ρ i j

/-- Rank-one elementary edge Laplacian matrix `w * (e_p - e_q) (e_p - e_q)ᵀ`. -/
def edgeLaplacian {m : ℕ} (w : ℝ) (p q : Fin m) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i k ↦ w * ((if i = p then 1 else 0) - (if i = q then 1 else 0)) *
    ((if k = p then 1 else 0) - (if k = q then 1 else 0))

theorem edgeLaplacian_def {m : ℕ} (w : ℝ) (p q : Fin m) : edgeLaplacian w p q =
    Matrix.of fun i k ↦ w * ((if i = p then 1 else 0) - (if i = q then 1 else 0)) *
      ((if k = p then 1 else 0) - (if k = q then 1 else 0)) := rfl

@[simp, grind =] theorem edgeLaplacian_apply {m : ℕ} (w : ℝ) (p q i k : Fin m) :
    edgeLaplacian w p q i k = w * ((if i = p then 1 else 0) - (if i = q then 1 else 0)) *
      ((if k = p then 1 else 0) - (if k = q then 1 else 0)) := rfl

private lemma mulVec_edgeLaplacian {m : ℕ} (w : ℝ) (p q : Fin m) (α : Fin m → ℝ) (i : Fin m) :
    (edgeLaplacian w p q *ᵥ α) i =
      w * ((if i = p then 1 else 0) - (if i = q then 1 else 0)) * (α p - α q) := by
  simp only [Matrix.mulVec, dotProduct, edgeLaplacian_apply]
  simp_rw [mul_assoc (w * _), ← Finset.mul_sum]; congr 1; simp [sub_mul]

private lemma dotProduct_edgeLaplacian {m : ℕ} (w : ℝ) (p q : Fin m) (α : Fin m → ℝ) :
    dotProduct α (edgeLaplacian w p q *ᵥ α) = w * (α q - α p) ^ 2 := by
  rw [dotProduct]; simp_rw [mulVec_edgeLaplacian]
  rw [show ∑ i : Fin m, α i * (w * ((if i = p then 1 else 0) - (if i = q then 1 else 0)) *
      (α p - α q)) = w * (α p - α q) * ∑ i : Fin m, α i * ((if i = p then 1 else 0) -
        (if i = q then 1 else 0)) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    show ∑ i : Fin m, α i * ((if i = p then 1 else 0) - (if i = q then 1 else 0)) = α p - α q by
      simp [mul_sub]]; ring

/-- Harmonic-weighted cycle graph Laplacian `L_ρ` on `Fin m`. -/
noncomputable def cycleLaplacian {m : ℕ} [NeZero m] (ρ : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  ∑ j : Fin m, edgeLaplacian (harmonicMean (ρ j) (ρ (j + 1))) j (j + 1)

theorem cycleLaplacian_def {m : ℕ} [NeZero m] (ρ : Fin m → ℝ) :
    cycleLaplacian ρ = ∑ j : Fin m, edgeLaplacian (harmonicMean (ρ j) (ρ (j + 1))) j (j + 1) := rfl

/-- Action of `cycleLaplacian ρ` on a vector `α : Fin m → ℝ`. -/
theorem cycleLaplacian_mulVec_apply {m : ℕ} [NeZero m] (ρ α : Fin m → ℝ) (i : Fin m) :
    (cycleLaplacian ρ *ᵥ α) i = ∑ j : Fin m, harmonicMean (ρ j) (ρ (j + 1)) *
      ((if i = j then 1 else 0) - (if i = j + 1 then 1 else 0)) * (α j - α (j + 1)) := by
  rw [show (cycleLaplacian ρ *ᵥ α) i = ∑ j : Fin m,
      (edgeLaplacian (harmonicMean (ρ j) (ρ (j + 1))) j (j + 1) *ᵥ α) i by
    simp only [cycleLaplacian, Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ mulVec_edgeLaplacian _ j (j + 1) α i

/-- Harmonic-weighted open-path graph Laplacian on `Fin m`, summing over `j.val + 1 < m`. -/
noncomputable def pathLaplacian {m : ℕ} [NeZero m] (ρ : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  ∑ j, if j.val + 1 < m then edgeLaplacian (harmonicMean (ρ j) (ρ (j + 1))) j (j + 1) else 0

theorem pathLaplacian_def {m : ℕ} [NeZero m] (ρ : Fin m → ℝ) : pathLaplacian ρ = ∑ j : Fin m,
    if j.val + 1 < m then edgeLaplacian (harmonicMean (ρ j) (ρ (j + 1))) j (j + 1) else 0 := rfl

/-- Symmetry of `cycleLaplacian ρ`. -/
theorem isSymm_cycleLaplacian {m : ℕ} [NeZero m] (ρ : Fin m → ℝ) : (cycleLaplacian ρ).IsSymm := by
  ext i k; simp only [cycleLaplacian, Matrix.transpose_apply, Matrix.sum_apply, edgeLaplacian_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Symmetry of `pathLaplacian ρ`. -/
theorem isSymm_pathLaplacian {m : ℕ} [NeZero m] (ρ : Fin m → ℝ) : (pathLaplacian ρ).IsSymm := by
  ext i k; simp only [pathLaplacian, Matrix.transpose_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> [(simp only [edgeLaplacian_apply]; ring); simp]

/-- Quadratic form identity `α ⬝ᵥ (cycleLaplacian ρ *ᵥ α) = harmonicCycleEnergy ρ α`. -/
theorem dotProduct_cycleLaplacian {m : ℕ} [NeZero m] (ρ α : Fin m → ℝ) :
    dotProduct α (cycleLaplacian ρ *ᵥ α) = harmonicCycleEnergy ρ α := by
  rw [show cycleLaplacian ρ *ᵥ α =
      ∑ j : Fin m, edgeLaplacian (harmonicMean (ρ j) (ρ (j + 1))) j (j + 1) *ᵥ α by
    ext i; simp only [cycleLaplacian, Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply,
      Finset.sum_mul]; exact Finset.sum_comm, dotProduct_sum, harmonicCycleEnergy]
  exact Finset.sum_congr rfl fun j _ ↦ dotProduct_edgeLaplacian _ j (j + 1) α

/-- Quadratic form identity `α ⬝ᵥ (pathLaplacian ρ *ᵥ α) = harmonicPathEnergy ρ α`. -/
theorem dotProduct_pathLaplacian {m : ℕ} [NeZero m] (ρ α : Fin m → ℝ) :
    dotProduct α (pathLaplacian ρ *ᵥ α) = harmonicPathEnergy ρ α := by
  rw [show pathLaplacian ρ *ᵥ α = ∑ j : Fin m, (if j.val + 1 < m then
      edgeLaplacian (harmonicMean (ρ j) (ρ (j + 1))) j (j + 1) else 0) *ᵥ α by
    ext i; simp only [pathLaplacian, Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply,
      Finset.sum_mul]; exact Finset.sum_comm, dotProduct_sum, harmonicPathEnergy]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> [exact dotProduct_edgeLaplacian _ j (j + 1) α; simp]

/-- Constant vectors lie in the kernel of `cycleLaplacian ρ`. -/
@[simp, grind =] theorem cycleLaplacian_mulVec_one {m : ℕ} [NeZero m] (ρ : Fin m → ℝ) :
    cycleLaplacian ρ *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by ext i; rw [cycleLaplacian_mulVec_apply]; simp

/-- Positive semidefiniteness of `cycleLaplacian ρ` for nonnegative weights. -/
theorem posSemidef_cycleLaplacian {m : ℕ} [NeZero m] {ρ : Fin m → ℝ} (hρ : ∀ j, 0 ≤ ρ j) :
    (cycleLaplacian ρ).PosSemidef := Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_cycleLaplacian ρ), fun α ↦ by
    rw [star_trivial, dotProduct_cycleLaplacian]; exact Finset.sum_nonneg fun j _ ↦
      mul_nonneg (harmonicMean_nonneg (hρ j) (hρ (j + 1))) (sq_nonneg _)⟩

/-- Matrix quadratic-form representation of `weightedVariance` via `diagWeight ρ`. -/
theorem weightedVariance_eq_dotProduct_diagWeight {m : ℕ} (ρ α : Fin m → ℝ) :
    let γ : Fin m → ℝ := fun j ↦ α j - weightedMean ρ α
    weightedVariance ρ α = dotProduct γ (diagWeight ρ *ᵥ γ) := by
  intro γ; simp only [weightedVariance, diagWeight, Matrix.mulVec_diagonal, dotProduct, γ]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
end WeightedLaplacian

section SpectralGap
/-- On a positive-weight cycle, `harmonicCycleEnergy ρ γ = 0` if and only if `γ` is constant. -/
theorem harmonicCycleEnergy_eq_zero_iff {m : ℕ} [NeZero m] {ρ : Fin m → ℝ}
    (hρ : ∀ j, 0 < ρ j) (γ : Fin m → ℝ) : harmonicCycleEnergy ρ γ = 0 ↔ ∀ j k, γ j = γ k := by
  refine ⟨fun h0 ↦ ?_, fun hconst ↦ Finset.sum_eq_zero fun j _ ↦ by
    rw [hconst (j + 1) j, sub_self]; ring⟩
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    mul_nonneg (harmonicMean_pos (hρ j) (hρ (j + 1))).le (sq_nonneg _)).mp h0
  have hstep : ∀ j : Fin m, γ (j + 1) = γ j := fun j ↦ by
    linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp (hterm j (Finset.mem_univ j))).resolve_left
      (harmonicMean_pos (hρ j) (hρ (j + 1))).ne')]
  have hnat : ∀ n : ℕ, ∀ (hn : n < m), γ ⟨n, hn⟩ = γ 0 := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn; have hn' : n < m := Nat.lt_of_succ_lt hn
      have hsucc : (⟨n, hn'⟩ : Fin m) + 1 = ⟨n + 1, hn⟩ := by
        ext; rw [Fin.val_add]; change (n + 1 % m) % m = n + 1
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt (NeZero.pos m)) with _ | hm2 <;>
          [omega; rw [Nat.mod_eq_of_lt hm2, Nat.mod_eq_of_lt hn]]
      rw [← hsucc, hstep ⟨n, hn'⟩, ih hn']
  exact fun j k ↦ (hnat j.val j.isLt).trans (hnat k.val k.isLt).symm

/-- Normalized symmetric cycle Laplacian `D_ρ^{-1/2} L_ρ D_ρ^{-1/2}`. -/
noncomputable def normalizedCycleLaplacian {m : ℕ} [NeZero m] (ρ : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (Matrix.diagonal fun j ↦ (Real.sqrt (ρ j))⁻¹) * cycleLaplacian ρ *
    Matrix.diagonal fun j ↦ (Real.sqrt (ρ j))⁻¹

theorem normalizedCycleLaplacian_def {m : ℕ} [NeZero m] (ρ : Fin m → ℝ) :
    normalizedCycleLaplacian ρ = (Matrix.diagonal fun j ↦ (Real.sqrt (ρ j))⁻¹) * cycleLaplacian ρ *
      Matrix.diagonal fun j ↦ (Real.sqrt (ρ j))⁻¹ := rfl

/-- Symmetry of `normalizedCycleLaplacian ρ`. -/
theorem isSymm_normalizedCycleLaplacian {m : ℕ} [NeZero m] (ρ : Fin m → ℝ) :
    (normalizedCycleLaplacian ρ).IsSymm := by dsimp only [normalizedCycleLaplacian]; rw [
  Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
  (isSymm_cycleLaplacian ρ).eq, Matrix.mul_assoc]

private lemma dotProduct_normalizedCycleLaplacian {m : ℕ} [NeZero m] (ρ w : Fin m → ℝ) :
    dotProduct w (normalizedCycleLaplacian ρ *ᵥ w) =
      harmonicCycleEnergy ρ (fun j ↦ (Real.sqrt (ρ j))⁻¹ * w j) := by
  let s : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun j ↦ (Real.sqrt (ρ j))⁻¹
  have hs : s.IsSymm := Matrix.diagonal_transpose _
  rw [show normalizedCycleLaplacian ρ *ᵥ w = s *ᵥ (cycleLaplacian ρ *ᵥ (s *ᵥ w)) by
    change (s * cycleLaplacian ρ * s) *ᵥ w = _; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec],
    hs.dotProduct_mulVec_comm, dotProduct_comm, dotProduct_cycleLaplacian]
  congr 1; ext j; simp [s, Matrix.mulVec_diagonal]

private lemma posSemidef_normalizedCycleLaplacian {m : ℕ} [NeZero m] {ρ : Fin m → ℝ}
    (hρ : ∀ j, 0 ≤ ρ j) : (normalizedCycleLaplacian ρ).PosSemidef :=
  Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_normalizedCycleLaplacian ρ), fun w ↦ by
      rw [star_trivial, dotProduct_normalizedCycleLaplacian]; exact Finset.sum_nonneg fun j _ ↦
        mul_nonneg (harmonicMean_nonneg (hρ j) (hρ (j + 1))) (sq_nonneg _)⟩

/-- Generalized algebraic connectivity `λ₂(L_ρ, D_ρ)` of a weighted `m`-cycle. -/
noncomputable def cycleSpectralGap {m : ℕ} [NeZero m] (ρ : Fin m → ℝ) : ℝ := sInf {μ ∈ Set.range
  (Matrix.isHermitian_iff_isSymm.mpr (isSymm_normalizedCycleLaplacian ρ)).eigenvalues | 0 < μ}

theorem cycleSpectralGap_def {m : ℕ} [NeZero m] (ρ : Fin m → ℝ) : cycleSpectralGap ρ = sInf
    {μ ∈ Set.range (Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_normalizedCycleLaplacian ρ)).eigenvalues | 0 < μ} := rfl

private lemma cycleSpectralGap_mem {m : ℕ} [NeZero m] (hm : 2 ≤ m) {ρ : Fin m → ℝ}
    (hρ : ∀ j, 0 < ρ j) : cycleSpectralGap ρ ∈ {μ ∈ Set.range
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_normalizedCycleLaplacian ρ)).eigenvalues |
      0 < μ} := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr (isSymm_normalizedCycleLaplacian ρ)
  have hpsd := posSemidef_normalizedCycleLaplacian (fun j ↦ (hρ j).le)
  have hfin : {μ ∈ Set.range hH.eigenvalues | 0 < μ}.Finite :=
    (Set.finite_range hH.eigenvalues).subset fun _ hx ↦ hx.1
  have hex : ∃ i : Fin m, 0 < hH.eigenvalues i := by
    by_contra! hall; have hA0 : normalizedCycleLaplacian ρ = 0 := hH.eigenvalues_eq_zero_iff.mp
      (funext fun i ↦ le_antisymm (hall i) (hpsd.eigenvalues_nonneg i))
    let j0 : Fin m := ⟨0, by omega⟩; let j1 : Fin m := ⟨1, by omega⟩
    let γ : Fin m → ℝ := fun j ↦ if j = j0 then 1 else 0
    let w : Fin m → ℝ := fun j ↦ Real.sqrt (ρ j) * γ j
    have hw : dotProduct w (normalizedCycleLaplacian ρ *ᵥ w) = 0 := by simp [hA0]
    rw [dotProduct_normalizedCycleLaplacian, show (fun j ↦ (Real.sqrt (ρ j))⁻¹ * w j) = γ from
      funext fun j ↦ by simp [w, inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (hρ j)).ne']] at hw
    have hconst := (harmonicCycleEnergy_eq_zero_iff hρ γ).mp hw j0 j1
    have hne : j0 ≠ j1 := fun h ↦ by simpa [j0, j1] using congr_arg Fin.val h
    simp [γ, hne.symm] at hconst
  obtain ⟨i, hi⟩ := hex; rw [cycleSpectralGap_def]
  exact Set.Nonempty.csInf_mem ⟨hH.eigenvalues i, ⟨i, rfl⟩, hi⟩ hfin

/-- Strict positivity `0 < cycleSpectralGap ρ` for `m ≥ 2` and positive weights. -/
theorem cycleSpectralGap_pos {m : ℕ} [NeZero m] (hm : 2 ≤ m) {ρ : Fin m → ℝ}
    (hρ : ∀ j, 0 < ρ j) : 0 < cycleSpectralGap ρ := (cycleSpectralGap_mem hm hρ).2

/-- Existence of a `D_ρ`-orthogonal generalized eigenvector attaining `cycleSpectralGap ρ`. -/
theorem exists_generalized_eigenvector_cycleSpectralGap {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {ρ : Fin m → ℝ} (hρ : ∀ j, 0 < ρ j) : ∃ v : Fin m → ℝ, v ≠ 0 ∧ ∑ j, ρ j * v j = 0 ∧
      cycleLaplacian ρ *ᵥ v = cycleSpectralGap ρ • (diagWeight ρ *ᵥ v) ∧
      0 < weightedVariance ρ v ∧
      cycleSpectralGap ρ * weightedVariance ρ v = harmonicCycleEnergy ρ v := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr (isSymm_normalizedCycleLaplacian ρ)
  obtain ⟨⟨k, hk⟩, hpos⟩ := cycleSpectralGap_mem hm hρ
  let w : Fin m → ℝ := ⇑(hH.eigenvectorBasis k)
  have hw_eig : normalizedCycleLaplacian ρ *ᵥ w = cycleSpectralGap ρ • w :=
    hk ▸ hH.mulVec_eigenvectorBasis k
  have hw_norm : ∑ j, w j ^ 2 = 1 := by rw [← EuclideanSpace.real_norm_sq_eq
    (hH.eigenvectorBasis k), hH.eigenvectorBasis.orthonormal.1 k, one_pow]
  let v : Fin m → ℝ := fun j ↦ (Real.sqrt (ρ j))⁻¹ * w j
  have hs_pos : ∀ j, 0 < Real.sqrt (ρ j) := fun j ↦ Real.sqrt_pos.mpr (hρ j)
  have hw_eq : ∀ j, w j = Real.sqrt (ρ j) * v j := fun j ↦ by
    simp [v, mul_inv_cancel_left₀ (hs_pos j).ne']
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have hw0 : ∀ j, w j = 0 := fun j ↦ by simp [hw_eq j, hv0]
    simp [hw0] at hw_norm
  have hLv : cycleLaplacian ρ *ᵥ v = cycleSpectralGap ρ • (diagWeight ρ *ᵥ v) := by
    let s : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun l ↦ (Real.sqrt (ρ l))⁻¹
    have hmv : normalizedCycleLaplacian ρ *ᵥ w = s *ᵥ (cycleLaplacian ρ *ᵥ v) := by
      change (s * cycleLaplacian ρ * s) *ᵥ w = s *ᵥ (cycleLaplacian ρ *ᵥ v)
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        show s *ᵥ w = v by ext l; simp [s, v, Matrix.mulVec_diagonal]]
    rw [hmv] at hw_eig; ext j
    have hmul := congr_arg (fun x ↦ Real.sqrt (ρ j) * x) (congr_fun hw_eig j)
    simp only [s, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, diagWeight] at hmul ⊢
    rw [mul_inv_cancel_left₀ (hs_pos j).ne', hw_eq j] at hmul
    calc (cycleLaplacian ρ *ᵥ v) j =
          cycleSpectralGap ρ * ((Real.sqrt (ρ j) * Real.sqrt (ρ j)) * v j) := by linarith
      _ = cycleSpectralGap ρ * (ρ j * v j) := by rw [Real.mul_self_sqrt (hρ j).le]
  have horth : ∑ j, ρ j * v j = 0 := by
    have h1L : dotProduct (fun _ ↦ (1 : ℝ)) (cycleLaplacian ρ *ᵥ v) = 0 := by
      rw [(isSymm_cycleLaplacian ρ).dotProduct_mulVec_comm, cycleLaplacian_mulVec_one,
        dotProduct_zero]
    rw [hLv, dotProduct_smul, smul_eq_mul, show dotProduct (fun _ ↦ (1 : ℝ)) (diagWeight ρ *ᵥ v) =
      ∑ j, ρ j * v j by simp [dotProduct, diagWeight, Matrix.mulVec_diagonal]] at h1L
    exact (mul_eq_zero.mp h1L).resolve_left hpos.ne'
  have hmean0 : weightedMean ρ v = 0 := by simp [weightedMean, horth]
  have hvar_eq : weightedVariance ρ v = 1 := by
    simp only [weightedVariance, hmean0, sub_zero]; simp_rw [show ∀ j, ρ j * v j ^ 2 = w j ^ 2 from
      fun j ↦ by rw [← Real.sq_sqrt (hρ j).le, ← mul_pow, ← hw_eq j], hw_norm]
  refine ⟨v, hv_ne, horth, hLv, by linarith, ?_⟩
  rw [← dotProduct_cycleLaplacian, hLv, dotProduct_smul, smul_eq_mul]; congr 1
  simp only [weightedVariance, hmean0, sub_zero, diagWeight, Matrix.mulVec_diagonal, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Generalized Poincaré–Rayleigh lower bound on the `m`-cycle. -/
theorem cycleSpectralGap_mul_weightedVariance_le {m : ℕ} [NeZero m]
    {ρ : Fin m → ℝ} (hρ : ∀ j, 0 < ρ j) (α : Fin m → ℝ) :
    cycleSpectralGap ρ * weightedVariance ρ α ≤ harmonicCycleEnergy ρ α := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr (isSymm_normalizedCycleLaplacian ρ)
  let b := hH.eigenvectorBasis; have hpsd := posSemidef_normalizedCycleLaplacian (fun j ↦ (hρ j).le)
  have hsum_pos : 0 < ∑ j, ρ j := Finset.sum_pos (fun j _ ↦ hρ j) Finset.univ_nonempty
  let γ : Fin m → ℝ := fun j ↦ α j - weightedMean ρ α
  have hγ_orth : ∑ j, ρ j * γ j = 0 := weightedMean_orth hsum_pos.ne' α
  let w : Fin m → ℝ := fun j ↦ Real.sqrt (ρ j) * γ j
  let x : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 w
  have hs_pos : ∀ j, 0 < Real.sqrt (ρ j) := fun j ↦ Real.sqrt_pos.mpr (hρ j)
  have hvar_w : weightedVariance ρ α = ∑ i, (b.repr x i) ^ 2 := by
    rw [show weightedVariance ρ α = ∑ j, w j ^ 2 by
      simp only [weightedVariance, w, γ, mul_pow, Real.sq_sqrt (hρ _).le],
      ← EuclideanSpace.real_norm_sq_eq x, ← b.repr.norm_map x, EuclideanSpace.real_norm_sq_eq _]
  have hrepr : ∀ i, b.repr (WithLp.toLp 2 (normalizedCycleLaplacian ρ *ᵥ w)) i =
      hH.eigenvalues i * b.repr x i := fun i ↦ by
    rw [b.repr_apply_apply, b.repr_apply_apply]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, x]
    rw [dotProduct_comm, ← (isSymm_normalizedCycleLaplacian ρ).dotProduct_mulVec_comm,
      hH.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul]
  have henergy_w : harmonicCycleEnergy ρ α = ∑ i, hH.eigenvalues i * (b.repr x i) ^ 2 := by
    calc harmonicCycleEnergy ρ α = dotProduct w (normalizedCycleLaplacian ρ *ᵥ w) := by
          rw [dotProduct_normalizedCycleLaplacian, show (fun j ↦ (Real.sqrt (ρ j))⁻¹ * w j) = γ
            from funext fun j ↦ by simp [w, inv_mul_cancel_left₀ (hs_pos j).ne'],
            harmonicCycleEnergy, harmonicCycleEnergy]
          exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [γ]; ring
      _ = inner ℝ x (WithLp.toLp 2 (normalizedCycleLaplacian ρ *ᵥ w)) := by
          rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
      _ = inner ℝ (b.repr x) (b.repr (WithLp.toLp 2 (normalizedCycleLaplacian ρ *ᵥ w))) :=
          (b.repr.inner_map_map _ _).symm
      _ = ∑ i, hH.eigenvalues i * (b.repr x i) ^ 2 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
          simp only [dotProduct, hrepr]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hvar_w, henergy_w, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases eq_or_lt_of_le (hpsd.eigenvalues_nonneg i) with h0 | hpos
  · have hker : b.repr x i = 0 := by
      let u : Fin m → ℝ := ⇑(b i)
      have hu_dot : dotProduct u (normalizedCycleLaplacian ρ *ᵥ u) = 0 := by
        simp [show normalizedCycleLaplacian ρ *ᵥ u = 0 by
          simpa [u, ← h0] using hH.mulVec_eigenvectorBasis i]
      rw [dotProduct_normalizedCycleLaplacian] at hu_dot
      have hconst := (harmonicCycleEnergy_eq_zero_iff hρ _).mp hu_dot
      let c : ℝ := (Real.sqrt (ρ 0))⁻¹ * u 0
      have hu_eq : ∀ j, u j = c * Real.sqrt (ρ j) := fun j ↦ by
        have hmul := congr_arg (fun z ↦ Real.sqrt (ρ j) * z) (hconst j 0)
        change Real.sqrt (ρ j) * ((Real.sqrt (ρ j))⁻¹ * u j) = Real.sqrt (ρ j) * c at hmul
        rw [mul_inv_cancel_left₀ (hs_pos j).ne'] at hmul; linarith
      rw [b.repr_apply_apply]; simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, x,
        dotProduct]
      have hterm : ∀ j, w j * (b i).ofLp j = c * (ρ j * γ j) := fun j ↦ by
        change w j * u j = c * (ρ j * γ j); rw [hu_eq j]
        calc w j * (c * Real.sqrt (ρ j)) =
              c * ((Real.sqrt (ρ j) * Real.sqrt (ρ j)) * γ j) := by ring
          _ = c * (ρ j * γ j) := by rw [Real.mul_self_sqrt (hρ j).le]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum, hγ_orth, mul_zero]
    rw [hker]; norm_num
  · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hfin : {μ ∈ Set.range hH.eigenvalues | 0 < μ}.Finite :=
      (Set.finite_range hH.eigenvalues).subset fun _ hx ↦ hx.1
    rw [cycleSpectralGap_def]; exact csInf_le hfin.bddBelow ⟨⟨i, rfl⟩, hpos⟩

/-- Optimal weighted Poincaré inequality on the `m`-cycle (`m ≥ 2`). -/
theorem weightedVariance_le_inv_cycleSpectralGap_mul {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {ρ : Fin m → ℝ} (hρ : ∀ j, 0 < ρ j) (α : Fin m → ℝ) :
    weightedVariance ρ α ≤ (cycleSpectralGap ρ)⁻¹ * harmonicCycleEnergy ρ α := by
  have hpos := cycleSpectralGap_pos hm hρ; exact (inv_mul_cancel_left₀ hpos.ne' _).symm.trans_le
    (mul_le_mul_of_nonneg_left (cycleSpectralGap_mul_weightedVariance_le hρ α)
      (inv_pos.mpr hpos).le)

end SpectralGap
section QuasiMonotone
/-- Undirected cycle adjacency on `Fin m`: `q = p + 1` or `p = q + 1`. -/
def IsCycleAdj {m : ℕ} [NeZero m] (p q : Fin m) : Prop := q = p + 1 ∨ p = q + 1

@[simp, grind =] theorem isCycleAdj_iff {m : ℕ} [NeZero m] (p q : Fin m) :
    IsCycleAdj p q ↔ q = p + 1 ∨ p = q + 1 := Iff.rfl

/-- Symmetry of `IsCycleAdj`. -/
theorem IsCycleAdj.symm {m : ℕ} [NeZero m] {p q : Fin m} (h : IsCycleAdj p q) :
    IsCycleAdj q p := Or.symm h

/-- Undirected open-path adjacency on `Fin m` (excluding the closing wrap-around edge). -/
def IsPathAdj {m : ℕ} [NeZero m] (p q : Fin m) : Prop :=
  (p.val + 1 < m ∧ q = p + 1) ∨ (q.val + 1 < m ∧ p = q + 1)

@[simp, grind =] theorem isPathAdj_iff {m : ℕ} [NeZero m] (p q : Fin m) :
    IsPathAdj p q ↔ (p.val + 1 < m ∧ q = p + 1) ∨ (q.val + 1 < m ∧ p = q + 1) := Iff.rfl

/-- Symmetry of `IsPathAdj`. -/
theorem IsPathAdj.symm {m : ℕ} [NeZero m] {p q : Fin m} (h : IsPathAdj p q) :
    IsPathAdj q p := Or.symm h

/-- Quasi-monotonicity of weights `ρ` on the `m`-cycle via duplicate-free nondecreasing walks. -/
def IsQuasiMonotoneCycle {m : ℕ} [NeZero m] (ρ : Fin m → ℝ) : Prop :=
  ∃ j_max : Fin m, ∀ j : Fin m, ∃ l : List (Fin m),
    l.Nodup ∧ l.head? = some j ∧ l.getLast? = some j_max ∧
      l.IsChain (fun p q ↦ IsCycleAdj p q ∧ ρ p ≤ ρ q)

theorem isQuasiMonotoneCycle_iff {m : ℕ} [NeZero m] (ρ : Fin m → ℝ) :
    IsQuasiMonotoneCycle ρ ↔ ∃ j_max : Fin m, ∀ j : Fin m, ∃ l : List (Fin m),
      l.Nodup ∧ l.head? = some j ∧ l.getLast? = some j_max ∧
        l.IsChain (fun p q ↦ IsCycleAdj p q ∧ ρ p ≤ ρ q) := Iff.rfl

/-- Boundary-anchored quasi-monotonicity on an open `m`-path with boundary vertex set `B`. -/
def IsBoundaryQuasiMonotonePath {m : ℕ} [NeZero m] (B : Finset (Fin m)) (ρ : Fin m → ℝ) : Prop :=
  ∀ j : Fin m, ∃ j_b ∈ B, ∃ l : List (Fin m),
    l.Nodup ∧ l.head? = some j ∧ l.getLast? = some j_b ∧
      l.IsChain (fun p q ↦ IsPathAdj p q ∧ ρ p ≤ ρ q)

theorem isBoundaryQuasiMonotonePath_iff {m : ℕ} [NeZero m] (B : Finset (Fin m)) (ρ : Fin m → ℝ) :
    IsBoundaryQuasiMonotonePath B ρ ↔ ∀ j : Fin m, ∃ j_b ∈ B, ∃ l : List (Fin m),
      l.Nodup ∧ l.head? = some j ∧ l.getLast? = some j_b ∧
        l.IsChain (fun p q ↦ IsPathAdj p q ∧ ρ p ≤ ρ q) := Iff.rfl

private lemma nodup_length_le_card {m : ℕ} {l : List (Fin m)} (hnd : l.Nodup) : l.length ≤ m := by
  simpa [l.toFinset_card_of_nodup hnd] using Finset.card_le_univ l.toFinset

private lemma chain_endpoint_le {V : Type*} {Adj : V → V → Prop} {ρ : V → ℝ} :
    ∀ (l : List V) {u v : V}, l.head? = some u → l.getLast? = some v →
      l.IsChain (fun p q ↦ Adj p q ∧ ρ p ≤ ρ q) → ρ u ≤ ρ v
  | [], _, _, hh, _, _ => by simp at hh
  | [x], _, _, hh, hl, _ => by
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hh hl
    subst hh; subst hl; exact le_rfl
  | x :: y :: ys, _, _, hh, hl, hc => by
    simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
    rw [List.isChain_cons_cons] at hc; exact hc.1.2.trans
      (chain_endpoint_le (y :: ys) rfl (by simpa [List.getLast?_cons_cons] using hl) hc.2)

private def walkStepSum {V : Type*} (stepVal : V → V → ℝ) : List V → ℝ
  | [] => 0 | [_] => 0 | x :: y :: ys => stepVal x y + walkStepSum stepVal (y :: ys)

private lemma walk_energy_bound {m : ℕ} [NeZero m] (ρ α : Fin m → ℝ) (hρ : ∀ j, 0 ≤ ρ j)
    (valid : Fin m → Prop) [DecidablePred valid] {l : List (Fin m)} {u v : Fin m} (hnd : l.Nodup)
    (hhead : l.head? = some u) (hlast : l.getLast? = some v)
    (hchain : l.IsChain
      (fun p q ↦ ((valid p ∧ q = p + 1) ∨ (valid q ∧ p = q + 1)) ∧ ρ p ≤ ρ q)) :
    ρ u * (α u - α v) ^ 2 ≤ ((l.length - 1 : ℕ) : ℝ) * ∑ i : Fin m,
      if valid i then harmonicMean (ρ i) (ρ (i + 1)) * (α (i + 1) - α i) ^ 2 else 0 := by
  let Adj : Fin m → Fin m → Prop := fun p q ↦ (valid p ∧ q = p + 1) ∨ (valid q ∧ p = q + 1)
  let edgeTerm : Fin m → ℝ := fun i ↦
    if valid i then harmonicMean (ρ i) (ρ (i + 1)) * (α (i + 1) - α i) ^ 2 else 0
  let idx : Fin m → Fin m → Fin m := fun p q ↦ if valid p ∧ q = p + 1 then p else q
  have hterm : ∀ i, 0 ≤ edgeTerm i := fun i ↦ by
    dsimp only [edgeTerm]; split_ifs
    · exact mul_nonneg (harmonicMean_nonneg (hρ i) (hρ (i + 1))) (sq_nonneg _)
    · exact le_rfl
  have hidx_mem : ∀ x y, Adj x y →
      (idx x y = x ∧ idx x y + 1 = y) ∨ (idx x y = y ∧ idx x y + 1 = x) := fun x y hadj ↦ by
    dsimp only [idx]; split_ifs with h <;>
      [exact Or.inl ⟨rfl, h.2.symm⟩; exact Or.inr ⟨rfl, (hadj.resolve_left h).2.symm⟩]
  have hadj_le : ∀ p q, Adj p q → min (ρ p) (ρ q) * (α q - α p) ^ 2 ≤ edgeTerm (idx p q) :=
    fun p q hadj ↦ by
      dsimp only [idx, edgeTerm]; split_ifs with h hp hq
      · rw [h.2]; exact mul_le_mul_of_nonneg_right (min_le_harmonicMean (hρ p) (hρ (p + 1)))
          (sq_nonneg _)
      · exact False.elim (hp h.1)
      · rw [(hadj.resolve_left h).2, min_comm,
          show (α q - α (q + 1)) ^ 2 = (α (q + 1) - α q) ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right (min_le_harmonicMean (hρ q) (hρ (q + 1))) (sq_nonneg _)
      · exact False.elim (hq (hadj.resolve_left h).1)
  have htel : ∀ (w : List (Fin m)) {a b : Fin m}, w.head? = some a → w.getLast? = some b →
      w.IsChain (fun p q ↦ Adj p q ∧ ρ p ≤ ρ q) → ρ a * (α a - α b) ^ 2 ≤
        ((w.length - 1 : ℕ) : ℝ) * walkStepSum (fun p q ↦ edgeTerm (idx p q)) w := by
    intro w; induction w with
    | nil => simp
    | cons x xs ih =>
      intro a b hh hl hc; simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
      rcases xs with _ | ⟨y, ys⟩
      · simp only [List.getLast?_singleton, Option.some.injEq] at hl; subst hl; simp [walkStepSum]
      · rw [List.isChain_cons_cons] at hc; rcases hc with ⟨⟨hadj, hρ_xy⟩, hc_t⟩
        have hl_t : (y :: ys).getLast? = some b := by simpa [List.getLast?_cons_cons] using hl
        have ht := ih rfl hl_t hc_t; set k : ℕ := ys.length
        rw [show ((y :: ys).length - 1 : ℕ) = k by simp [k]] at ht
        rw [show ((x :: y :: ys).length - 1 : ℕ) = k + 1 by simp [k]]; dsimp only [walkStepSum]
        have hstep1 : ρ x * (α y - α x) ^ 2 ≤ edgeTerm (idx x y) :=
          min_eq_left hρ_xy ▸ hadj_le x y hadj
        rcases Nat.eq_zero_or_pos k with hk0 | hkpos
        · have hys : ys = [] := List.length_eq_zero_iff.mp hk0; subst hys
          simp only [List.getLast?_singleton, Option.some.injEq] at hl_t; subst hl_t
          change ρ x * (α x - α y) ^ 2 ≤ ((0 + 1 : ℕ) : ℝ) * (edgeTerm (idx x y) + 0)
          simp only [Nat.reduceAdd, Nat.cast_one, one_mul, add_zero]
          linarith [show (α x - α y) ^ 2 = (α y - α x) ^ 2 by ring]
        · have hcs : (k : ℝ) * (α x - α b) ^ 2 ≤
              ((k + 1 : ℕ) : ℝ) * ((k : ℝ) * (α y - α x) ^ 2 + (α y - α b) ^ 2) := by
            push_cast; linarith [sq_nonneg ((k : ℝ) * (α y - α x) + (α y - α b)), show
              ((k : ℝ) + 1) * ((k : ℝ) * (α y - α x) ^ 2 + (α y - α b) ^ 2) -
                (k : ℝ) * (α x - α b) ^ 2 = ((k : ℝ) * (α y - α x) + (α y - α b)) ^ 2 by ring]
          have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hkpos
          have htail_x := (mul_le_mul_of_nonneg_right hρ_xy (sq_nonneg _)).trans ht
          refine le_of_mul_le_mul_left (a := (k : ℝ)) ?_ hk_pos
          calc (k : ℝ) * (ρ x * (α x - α b) ^ 2) = ρ x * ((k : ℝ) * (α x - α b) ^ 2) := by ring
            _ ≤ ρ x * (((k + 1 : ℕ) : ℝ) * ((k : ℝ) * (α y - α x) ^ 2 + (α y - α b) ^ 2)) :=
                mul_le_mul_of_nonneg_left hcs (hρ x)
            _ = ((k + 1 : ℕ) : ℝ) *
                  ((k : ℝ) * (ρ x * (α y - α x) ^ 2) + ρ x * (α y - α b) ^ 2) := by ring
            _ ≤ ((k + 1 : ℕ) : ℝ) * ((k : ℝ) * edgeTerm (idx x y) +
                  (k : ℝ) * walkStepSum (fun p q ↦ edgeTerm (idx p q)) (y :: ys)) :=
                mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hstep1 hk_pos.le)
                  htail_x) (Nat.cast_nonneg _)
            _ = (k : ℝ) * (((k + 1 : ℕ) : ℝ) * (edgeTerm (idx x y) +
                  walkStepSum (fun p q ↦ edgeTerm (idx p q)) (y :: ys))) := by ring
  have hsub : ∀ (w : List (Fin m)), w.Nodup → w.IsChain Adj →
      walkStepSum (fun x y ↦ edgeTerm (idx x y)) w ≤
        ∑ i : Fin m, if i ∈ w ∧ i + 1 ∈ w then edgeTerm i else 0 := by
    intro w; induction w with
    | nil =>
      intro _ _; exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact hterm i; exact le_rfl]
    | cons x xs ih =>
      intro hnd' hc'; rcases xs with _ | ⟨y, ys⟩
      · exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact hterm i; exact le_rfl]
      · rw [List.nodup_cons] at hnd'; rcases hnd' with ⟨hx_not_mem, hnd_tail⟩
        rw [List.isChain_cons_cons] at hc'; rcases hc' with ⟨hadj, hc_tail⟩
        dsimp only [walkStepSum]; let e : Fin m := idx x y
        have he_in : e ∈ x :: y :: ys ∧ e + 1 ∈ x :: y :: ys := by
          rcases hidx_mem x y hadj with ⟨he1, he2⟩ | ⟨he1, he2⟩
          · exact ⟨he1 ▸ List.mem_cons_self, he2 ▸ List.mem_cons_of_mem x List.mem_cons_self⟩
          · exact ⟨he1 ▸ List.mem_cons_of_mem x List.mem_cons_self, he2 ▸ List.mem_cons_self⟩
        have he_not : ¬ (e ∈ y :: ys ∧ e + 1 ∈ y :: ys) := by
          rcases hidx_mem x y hadj with ⟨he1, _⟩ | ⟨_, he2⟩ <;>
            [exact fun h ↦ hx_not_mem (he1 ▸ h.1); exact fun h ↦ hx_not_mem (he2 ▸ h.2)]
        refine (add_le_add_right (ih hnd_tail hc_tail) _).trans ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e),
          ite_eq_right_iff.mpr fun h ↦ False.elim (he_not h), zero_add,
          ← Finset.add_sum_erase _ (fun i ↦ if i ∈ x :: y :: ys ∧ i + 1 ∈ x :: y :: ys then
            edgeTerm i else 0) (Finset.mem_univ e),
          ite_eq_left_iff.mpr fun h ↦ False.elim (h he_in)]
        refine add_le_add_right (Finset.sum_le_sum fun i _ ↦ ?_) _
        split_ifs with h1 h2 <;> [exact le_rfl; exact False.elim (h2 ⟨List.mem_cons_of_mem x h1.1,
          List.mem_cons_of_mem x h1.2⟩); exact hterm i; exact le_rfl]
  have hsum := (hsub l hnd (hchain.imp fun _ _ h ↦ h.1)).trans
    (Finset.sum_le_sum fun i _ ↦ by split_ifs <;> [exact le_rfl; exact hterm i])
  exact (htel l hhead hlast hchain).trans (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))

/-- Contrast-independent weighted Poincaré inequality on a quasi-monotone `m`-cycle. -/
theorem weightedVariance_le_sq_of_isQuasiMonotoneCycle {m : ℕ} [NeZero m] {ρ : Fin m → ℝ}
    (hρ : ∀ j, 0 ≤ ρ j) (hqm : IsQuasiMonotoneCycle ρ) (α : Fin m → ℝ) :
    weightedVariance ρ α ≤ (m : ℝ) ^ 2 * harmonicCycleEnergy ρ α := by
  obtain ⟨j_max, hpaths⟩ := hqm
  have henergy_nn : 0 ≤ harmonicCycleEnergy ρ α := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (harmonicMean_nonneg (hρ i) (hρ (i + 1))) (sq_nonneg _)
  have hterm_le : ∀ j : Fin m,
      ρ j * (α j - α j_max) ^ 2 ≤ ((m - 1 : ℕ) : ℝ) * harmonicCycleEnergy ρ α := fun j ↦ by
    obtain ⟨l, hnd, hhead, hlast, hchain⟩ := hpaths j
    have hwb := walk_energy_bound ρ α hρ (fun _ ↦ True) hnd hhead hlast
      (hchain.imp fun p q h ↦ ⟨by simpa [IsCycleAdj] using h.1, h.2⟩)
    simp only [↓reduceIte] at hwb; exact hwb.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.sub_le_sub_right (nodup_length_le_card hnd) 1)) henergy_nn)
  have h1 : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
  calc weightedVariance ρ α ≤ ∑ j : Fin m, ρ j * (α j - α j_max) ^ 2 :=
        weightedMean_minimizes hρ α (α j_max)
    _ ≤ ∑ _j : Fin m, ((m - 1 : ℕ) : ℝ) * harmonicCycleEnergy ρ α :=
        Finset.sum_le_sum fun j _ ↦ hterm_le j
    _ = (m : ℝ) * (((m - 1 : ℕ) : ℝ) * harmonicCycleEnergy ρ α) := by simp
    _ ≤ (m : ℝ) * ((m : ℝ) * harmonicCycleEnergy ρ α) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 henergy_nn) (Nat.cast_nonneg m)
    _ = (m : ℝ) ^ 2 * harmonicCycleEnergy ρ α := by ring

/-- Contrast-independent lower bound `((m : ℝ)^2)⁻¹ ≤ cycleSpectralGap ρ` for quasi-monotone `ρ`. -/
theorem inv_sq_le_cycleSpectralGap_of_isQuasiMonotoneCycle {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {ρ : Fin m → ℝ} (hρ : ∀ j, 0 < ρ j) (hqm : IsQuasiMonotoneCycle ρ) :
    ((m : ℝ) ^ 2)⁻¹ ≤ cycleSpectralGap ρ := by
  obtain ⟨v, _, _, _, hvar_pos, henergy_eq⟩ := exists_generalized_eigenvector_cycleSpectralGap hm hρ
  have hqm_bound := weightedVariance_le_sq_of_isQuasiMonotoneCycle (fun j ↦ (hρ j).le) hqm v
  rw [← henergy_eq] at hqm_bound
  rw [inv_le_iff_one_le_mul₀ (by positivity : (0 : ℝ) < (m : ℝ) ^ 2)]
  exact le_of_mul_le_mul_right (a := weightedVariance ρ v) (by linarith) hvar_pos

/-- Contrast-independent boundary-anchored weighted Poincaré inequality on an open `m`-path. -/
theorem weightedSqSum_le_sq_of_isBoundaryQuasiMonotonePath {m : ℕ} [NeZero m]
    {B : Finset (Fin m)} {ρ : Fin m → ℝ}
    (hρ : ∀ j, 0 ≤ ρ j) (hqm : IsBoundaryQuasiMonotonePath B ρ) (α : Fin m → ℝ) :
    ∑ j : Fin m, ρ j * α j ^ 2 ≤
      (m : ℝ) ^ 2 * (harmonicPathEnergy ρ α + ∑ j ∈ B, ρ j * α j ^ 2) := by
  set E_tot : ℝ := harmonicPathEnergy ρ α + ∑ j ∈ B, ρ j * α j ^ 2
  have hpath_nn : 0 ≤ harmonicPathEnergy ρ α := Finset.sum_nonneg fun i _ ↦ by
    split_ifs <;> [exact mul_nonneg (harmonicMean_nonneg (hρ i) (hρ (i + 1))) (sq_nonneg _);
      exact le_rfl]
  have hE_nn : 0 ≤ E_tot :=
    add_nonneg hpath_nn (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hρ i) (sq_nonneg _))
  have hterm : ∀ j : Fin m, ρ j * α j ^ 2 ≤ (m : ℝ) * E_tot := fun j ↦ by
    obtain ⟨j_b, hjb_mem, l, hnd, hhead, hlast, hchain⟩ := hqm j
    have hρ_jb : ρ j ≤ ρ j_b := chain_endpoint_le l hhead hlast hchain
    have hwalk_le : ρ j * (α j - α j_b) ^ 2 ≤ ((l.length - 1 : ℕ) : ℝ) * harmonicPathEnergy ρ α :=
      walk_energy_bound ρ α hρ (fun i ↦ i.val + 1 < m) hnd hhead hlast hchain
    have hbdry : ρ j * α j_b ^ 2 ≤ ∑ i ∈ B, ρ i * α i ^ 2 :=
      (mul_le_mul_of_nonneg_right hρ_jb (sq_nonneg _)).trans
        (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hρ i) (sq_nonneg _)) hjb_mem)
    set k : ℕ := l.length - 1; have hk_le : k + 1 ≤ m := by
      have hpos_len : 1 ≤ l.length := by cases l <;> [simp at hhead; simp]
      have hlen_m := nodup_length_le_card hnd; omega
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · have hj_eq : j = j_b := by
        cases l with
        | nil => simp at hhead
        | cons x xs =>
          have hxs : xs = [] := List.length_eq_zero_iff.mp (by simpa [k] using hk0); subst hxs
          simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hhead hlast
          exact hhead.symm.trans hlast
      subst hj_eq; have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast NeZero.one_le
      exact (show ρ j * α j ^ 2 ≤ 1 * E_tot by linarith).trans
        (mul_le_mul_of_nonneg_right hm1 hE_nn)
    · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hkpos
      have hcs : (k : ℝ) * α j ^ 2 ≤
          ((k + 1 : ℕ) : ℝ) * ((α j - α j_b) ^ 2 + (k : ℝ) * α j_b ^ 2) := by
        push_cast; linarith [sq_nonneg ((α j - α j_b) - (k : ℝ) * α j_b), show
          ((k : ℝ) + 1) * ((α j - α j_b) ^ 2 + (k : ℝ) * α j_b ^ 2) -
            (k : ℝ) * α j ^ 2 = ((α j - α j_b) - (k : ℝ) * α j_b) ^ 2 by ring]
      refine (le_of_mul_le_mul_left (a := (k : ℝ)) ?_ hk_pos).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_le) hE_nn)
      calc (k : ℝ) * (ρ j * α j ^ 2) = ρ j * ((k : ℝ) * α j ^ 2) := by ring
        _ ≤ ρ j * (((k + 1 : ℕ) : ℝ) * ((α j - α j_b) ^ 2 + (k : ℝ) * α j_b ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs (hρ j)
        _ = ((k + 1 : ℕ) : ℝ) *
              (ρ j * (α j - α j_b) ^ 2 + (k : ℝ) * (ρ j * α j_b ^ 2)) := by ring
        _ ≤ ((k + 1 : ℕ) : ℝ) *
              ((k : ℝ) * harmonicPathEnergy ρ α + (k : ℝ) * ∑ i ∈ B, ρ i * α i ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add hwalk_le (mul_le_mul_of_nonneg_left hbdry
              hk_pos.le)) (Nat.cast_nonneg _)
        _ = (k : ℝ) * (((k + 1 : ℕ) : ℝ) * E_tot) := by simp only [E_tot]; ring
  calc ∑ j : Fin m, ρ j * α j ^ 2 ≤ ∑ _j : Fin m, (m : ℝ) * E_tot :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (m : ℝ) ^ 2 * E_tot := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Positive and negative witnesses for `IsBoundaryQuasiMonotonePath` on `Fin 2`. -/
theorem isBoundaryQuasiMonotonePath_fin2_witness :
    IsBoundaryQuasiMonotonePath ({1} : Finset (Fin 2)) ![1, 2] ∧
      ¬ IsBoundaryQuasiMonotonePath ({1} : Finset (Fin 2)) ![2, 1] := by
  refine ⟨fun j ↦ ⟨1, Finset.mem_singleton_self 1, ?_⟩, fun h ↦ ?_⟩
  · fin_cases j
    · exact ⟨[0, 1], by decide, rfl, rfl, List.isChain_cons_cons.mpr
        ⟨⟨Or.inl ⟨by decide, rfl⟩, by norm_num⟩, List.isChain_singleton _⟩⟩
    · exact ⟨[1], by decide, rfl, rfl, List.isChain_singleton _⟩
  · obtain ⟨jb, hjb, l, _, hhead, hlast, hchain⟩ := h 0; rw [Finset.mem_singleton] at hjb; subst hjb
    linarith [show (![2, 1] : Fin 2 → ℝ) 0 ≤ (![2, 1] : Fin 2 → ℝ) 1 from
      chain_endpoint_le l hhead hlast hchain, show (![2, 1] : Fin 2 → ℝ) 0 = 2 from rfl,
      show (![2, 1] : Fin 2 → ℝ) 1 = 1 from rfl]
end QuasiMonotone
section Sharpness
/-- Checkerboard diffusion profile `![M, 1, M, 1]` on the 4-cycle `Fin 4`. -/
def checkerboard4Weight (M : ℝ) : Fin 4 → ℝ := ![M, 1, M, 1]

theorem checkerboard4Weight_def (M : ℝ) : checkerboard4Weight M = ![M, 1, M, 1] := rfl

private lemma checkerboard4_vals (M : ℝ) :
    checkerboard4Weight M 0 = M ∧ checkerboard4Weight M 1 = 1 ∧
      checkerboard4Weight M 2 = M ∧ checkerboard4Weight M 3 = 1 := ⟨rfl, rfl, rfl, rfl⟩

/-- For `M > 1`, the checkerboard 4-cycle `![M, 1, M, 1]` fails quasi-monotonicity. -/
theorem not_isQuasiMonotoneCycle_checkerboard4 {M : ℝ} (hM : 1 < M) :
    ¬ IsQuasiMonotoneCycle (checkerboard4Weight M) := by
  rintro ⟨j_max, hpaths⟩; let j_opp : Fin 4 := if j_max = 0 then 2 else 0
  have hopp_val : checkerboard4Weight M j_opp = M := by dsimp only [j_opp]; split_ifs <;> rfl
  obtain ⟨l, _, hhead, hlast, hchain⟩ := hpaths j_opp
  have hmax_ge : M ≤ checkerboard4Weight M j_max := by
    have h := chain_endpoint_le l hhead hlast hchain; rwa [hopp_val] at h
  have hjmax_02 : j_max = 0 ∨ j_max = 2 := by
    fin_cases j_max <;> [exact Or.inl rfl; (change M ≤ 1 at hmax_ge; linarith);
      exact Or.inr rfl; (change M ≤ 1 at hmax_ge; linarith)]
  have hne : j_opp ≠ j_max := by rcases hjmax_02 with rfl | rfl <;> decide
  rcases l with _ | ⟨x, _ | ⟨y, ys⟩⟩
  · simp at hhead
  · simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hhead hlast
    exact hne (hhead.symm.trans hlast)
  · simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    rw [List.isChain_cons_cons] at hchain; rcases hchain with ⟨⟨hadj, hle⟩, _⟩; rw [hopp_val] at hle
    have hy1 : checkerboard4Weight M y = 1 := by
      rcases hjmax_02 with rfl | rfl <;>
        [change IsCycleAdj 2 y at hadj; change IsCycleAdj 0 y at hadj] <;>
        (fin_cases y <;> [simp [IsCycleAdj] at hadj; rfl; simp [IsCycleAdj] at hadj; rfl])
    linarith

/-- Explicit generalized eigenpairs `(0, ![1, 1, 1, 1])`, `(4 / (M + 1), ![1, 0, -1, 0])`,
`(4 M / (M + 1), ![0, 1, 0, -1])`, and `(4, ![1, -M, 1, -M])` on the checkerboard 4-cycle. -/
theorem checkerboard4_eigenpairs {M : ℝ} (hM : M + 1 ≠ 0) : let ρ := checkerboard4Weight M
    cycleLaplacian ρ *ᵥ ![1, 1, 1, 1] = (0 : ℝ) • (diagWeight ρ *ᵥ ![1, 1, 1, 1]) ∧
    cycleLaplacian ρ *ᵥ ![1, 0, -1, 0] = (4 / (M + 1)) • (diagWeight ρ *ᵥ ![1, 0, -1, 0]) ∧
    cycleLaplacian ρ *ᵥ ![0, 1, 0, -1] = (4 * M / (M + 1)) • (diagWeight ρ *ᵥ ![0, 1, 0, -1]) ∧
    cycleLaplacian ρ *ᵥ ![1, -M, 1, -M] = (4 : ℝ) • (diagWeight ρ *ᵥ ![1, -M, 1, -M]) := by
  dsimp only; obtain ⟨h0, h1, h2, h3⟩ := checkerboard4_vals M
  have hm1 : harmonicMean M 1 = 2 * M / (M + 1) := by rw [harmonicMean_def]; ring
  have hm2 : harmonicMean 1 M = 2 * M / (M + 1) := by rw [harmonicMean_def]; ring
  have heig : ∀ (lam v0 v1 v2 v3 : ℝ),
      (2 * M / (M + 1)) * (2 * v0 - v1 - v3) = lam * (M * v0) →
      (2 * M / (M + 1)) * (2 * v1 - v0 - v2) = lam * v1 →
      (2 * M / (M + 1)) * (2 * v2 - v1 - v3) = lam * (M * v2) →
      (2 * M / (M + 1)) * (2 * v3 - v0 - v2) = lam * v3 →
      cycleLaplacian (checkerboard4Weight M) *ᵥ ![v0, v1, v2, v3] =
        lam • (diagWeight (checkerboard4Weight M) *ᵥ ![v0, v1, v2, v3]) := by
    intro lam v0 v1 v2 v3 e0 e1 e2 e3; let v : Fin 4 → ℝ := ![v0, v1, v2, v3]
    have hv0 : v 0 = v0 := rfl; have hv1 : v 1 = v1 := rfl
    have hv2 : v 2 = v2 := rfl; have hv3 : v 3 = v3 := rfl
    have hexp : ∀ i : Fin 4, (cycleLaplacian (checkerboard4Weight M) *ᵥ v) i =
        (2 * M / (M + 1)) * ((if i = 0 then 1 else 0) - (if i = 1 then 1 else 0)) * (v0 - v1) +
        (2 * M / (M + 1)) * ((if i = 1 then 1 else 0) - (if i = 2 then 1 else 0)) * (v1 - v2) +
        (2 * M / (M + 1)) * ((if i = 2 then 1 else 0) - (if i = 3 then 1 else 0)) * (v2 - v3) +
        (2 * M / (M + 1)) * ((if i = 3 then 1 else 0) - (if i = 0 then 1 else 0)) * (v3 - v0) :=
      fun i ↦ by rw [cycleLaplacian_mulVec_apply, Fin.sum_univ_four]; simp only [Fin.isValue,
        Fin.reduceAdd, h0, h1, h2, h3, hm1, hm2, hv0, hv1, hv2, hv3]
    ext i; simp only [Pi.smul_apply, smul_eq_mul, diagWeight, Matrix.mulVec_diagonal]; fin_cases i
    · change (cycleLaplacian _ *ᵥ v) 0 = lam * (checkerboard4Weight M 0 * v 0)
      rw [hexp 0, h0, hv0]; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; linarith [e0]
    · change (cycleLaplacian _ *ᵥ v) 1 = lam * (checkerboard4Weight M 1 * v 1)
      rw [hexp 1, h1, hv1]; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; linarith [e1]
    · change (cycleLaplacian _ *ᵥ v) 2 = lam * (checkerboard4Weight M 2 * v 2)
      rw [hexp 2, h2, hv2]; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; linarith [e2]
    · change (cycleLaplacian _ *ᵥ v) 3 = lam * (checkerboard4Weight M 3 * v 3)
      rw [hexp 3, h3, hv3]; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; linarith [e3]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine heig _ _ _ _ _ ?_ ?_ ?_ ?_ <;> (field_simp [hM]; ring)

private lemma checkerboard4_energy_eq (M : ℝ) (α : Fin 4 → ℝ) :
    harmonicCycleEnergy (checkerboard4Weight M) α = (2 * M / (M + 1)) *
      ((α 1 - α 0) ^ 2 + (α 2 - α 1) ^ 2 + (α 3 - α 2) ^ 2 + (α 0 - α 3) ^ 2) := by
  obtain ⟨h0, h1, h2, h3⟩ := checkerboard4_vals M
  rw [harmonicCycleEnergy, Fin.sum_univ_four]; simp only [Fin.isValue, Fin.reduceAdd, h0, h1, h2,
    h3, show harmonicMean M 1 = 2 * M / (M + 1) by rw [harmonicMean_def]; ring,
    show harmonicMean 1 M = 2 * M / (M + 1) by rw [harmonicMean_def]; ring]; ring

/-- Sharp weighted Poincaré inequality on the checkerboard 4-cycle (`M ≥ 1`). -/
theorem weightedVariance_checkerboard4_le {M : ℝ} (hM : 1 ≤ M) (α : Fin 4 → ℝ) :
    weightedVariance (checkerboard4Weight M) α ≤
      ((M + 1) / 4) * harmonicCycleEnergy (checkerboard4Weight M) α := by
  obtain ⟨h0, h1, h2, h3⟩ := checkerboard4_vals M; have hM1 : 0 < M + 1 := by linarith
  have hvar : weightedVariance (checkerboard4Weight M) α = M / 2 * (α 0 - α 2) ^ 2 +
      1 / 2 * (α 1 - α 3) ^ 2 + M / (2 * (M + 1)) * (α 0 + α 2 - α 1 - α 3) ^ 2 := by
    rw [weightedVariance, Fin.sum_univ_four, h0, h1, h2, h3, weightedMean, Fin.sum_univ_four,
      Fin.sum_univ_four, h0, h1, h2, h3]; field_simp [hM1.ne']; ring
  rw [hvar, checkerboard4_energy_eq]; have hdiff : ((M + 1) / 4) * ((2 * M / (M + 1)) *
        ((α 1 - α 0) ^ 2 + (α 2 - α 1) ^ 2 + (α 3 - α 2) ^ 2 + (α 0 - α 3) ^ 2)) -
      (M / 2 * (α 0 - α 2) ^ 2 + 1 / 2 * (α 1 - α 3) ^ 2 +
        M / (2 * (M + 1)) * (α 0 + α 2 - α 1 - α 3) ^ 2) = ((M - 1) / 2) * (α 1 - α 3) ^ 2 +
        (M ^ 2 / (2 * (M + 1))) * (α 0 + α 2 - α 1 - α 3) ^ 2 := by field_simp [hM1.ne']; ring
  linarith [mul_nonneg (by linarith : 0 ≤ (M - 1) / 2) (sq_nonneg (α 1 - α 3)),
    (by positivity : 0 ≤ (M ^ 2 / (2 * (M + 1))) * (α 0 + α 2 - α 1 - α 3) ^ 2)]

/-- Exact attainment of `(M + 1) / 4` on the checkerboard 4-cycle at `α = ![1, 0, -1, 0]`. -/
theorem weightedVariance_checkerboard4_attained {M : ℝ} (hM : 0 < M) :
    let ρ := checkerboard4Weight M; let α : Fin 4 → ℝ := ![1, 0, -1, 0]
    0 < weightedVariance ρ α ∧ weightedVariance ρ α = ((M + 1) / 4) * harmonicCycleEnergy ρ α := by
  dsimp only; obtain ⟨h0, h1, h2, h3⟩ := checkerboard4_vals M; let α : Fin 4 → ℝ := ![1, 0, -1, 0]
  have hv0 : α 0 = 1 := rfl; have hv1 : α 1 = 0 := rfl
  have hv2 : α 2 = -1 := rfl; have hv3 : α 3 = 0 := rfl; have hM1 : M + 1 ≠ 0 := by linarith
  have hvar : weightedVariance (checkerboard4Weight M) α = 2 * M := by
    rw [weightedVariance, Fin.sum_univ_four, show weightedMean (checkerboard4Weight M) α = 0 by
      rw [weightedMean, Fin.sum_univ_four, h0, h1, h2, h3, hv0, hv1, hv2, hv3]; ring,
      h0, h1, h2, h3, hv0, hv1, hv2, hv3]; ring
  change 0 < weightedVariance (checkerboard4Weight M) α ∧ weightedVariance (checkerboard4Weight M) α
    = ((M + 1) / 4) * harmonicCycleEnergy (checkerboard4Weight M) α
  rw [hvar, checkerboard4_energy_eq, hv0, hv1, hv2, hv3]
  exact ⟨by linarith, by field_simp [hM1]; ring⟩

/-- Five-element patch diffusion profile `![M, 1, 1, 1, M]` on `Fin 5`. -/
def patch5Weight (M : ℝ) : Fin 5 → ℝ := ![M, 1, 1, 1, M]

theorem patch5Weight_def (M : ℝ) : patch5Weight M = ![M, 1, 1, 1, M] := rfl

private lemma patch5_vals (M : ℝ) :
    patch5Weight M 0 = M ∧ patch5Weight M 1 = 1 ∧ patch5Weight M 2 = 1 ∧
      patch5Weight M 3 = 1 ∧ patch5Weight M 4 = M := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Exact optimal Poincaré constant `2 / (5 - √((9 M + 1) / (M + 1)))` on the closed 5-cycle. -/
noncomputable def patch5CycleConst (M : ℝ) : ℝ := 2 / (5 - Real.sqrt ((9 * M + 1) / (M + 1)))

theorem patch5CycleConst_def (M : ℝ) :
    patch5CycleConst M = 2 / (5 - Real.sqrt ((9 * M + 1) / (M + 1))) := rfl

/-- Exact optimal Poincaré constant `(M + 1) * (3 + √(9 - 8 / (M + 1))) / 4` on the open 5-path. -/
noncomputable def patch5PathConst (M : ℝ) : ℝ := (M + 1) * (3 + Real.sqrt (9 - 8 / (M + 1))) / 4

theorem patch5PathConst_def (M : ℝ) :
    patch5PathConst M = (M + 1) * (3 + Real.sqrt (9 - 8 / (M + 1))) / 4 := rfl

/-- For `M ≥ 1`, `patch5Weight M = ![M, 1, 1, 1, M]` is quasi-monotone on the 5-cycle. -/
theorem isQuasiMonotoneCycle_patch5 {M : ℝ} (hM : 1 ≤ M) :
    IsQuasiMonotoneCycle (patch5Weight M) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := patch5_vals M; refine ⟨0, fun j ↦ ?_⟩; fin_cases j
  · exact ⟨[0], by decide, rfl, rfl, List.isChain_singleton _⟩
  · exact ⟨[1, 0], by decide, rfl, rfl, List.isChain_cons_cons.mpr ⟨⟨Or.inr rfl, by linarith⟩,
      List.isChain_singleton _⟩⟩
  · exact ⟨[2, 1, 0], by decide, rfl, rfl, List.isChain_cons_cons.mpr ⟨⟨Or.inr rfl, by linarith⟩,
      List.isChain_cons_cons.mpr ⟨⟨Or.inr rfl, by linarith⟩, List.isChain_singleton _⟩⟩⟩
  · exact ⟨[3, 4, 0], by decide, rfl, rfl, List.isChain_cons_cons.mpr ⟨⟨Or.inl rfl, by linarith⟩,
      List.isChain_cons_cons.mpr ⟨⟨Or.inl rfl, by linarith⟩, List.isChain_singleton _⟩⟩⟩
  · exact ⟨[4, 0], by decide, rfl, rfl, List.isChain_cons_cons.mpr ⟨⟨Or.inl rfl, by linarith⟩,
      List.isChain_singleton _⟩⟩

private lemma patch5_sqrt_info {M : ℝ} (hM : 1 ≤ M) : let S := Real.sqrt ((9 * M + 1) / (M + 1))
    2 < S ∧ S < 3 ∧ (M + 1) * S ^ 2 = 9 * M + 1 := by
  intro S; have hM1 : 0 < M + 1 := by linarith
  refine ⟨(Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)).symm ▸
      Real.sqrt_lt_sqrt (by norm_num) (by rw [lt_div_iff₀ hM1]; linarith),
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)).symm ▸
      Real.sqrt_lt_sqrt (by positivity) (by rw [div_lt_iff₀ hM1]; linarith), ?_⟩
  dsimp only [S]; rw [Real.sq_sqrt (by positivity)]; field_simp [hM1.ne']

/-- Contrast-uniform upper bound `patch5CycleConst M ≤ 1` (and strict positivity) for `M ≥ 1`. -/
theorem patch5CycleConst_le_one {M : ℝ} (hM : 1 ≤ M) :
    0 < patch5CycleConst M ∧ patch5CycleConst M ≤ 1 := by
  obtain ⟨_, hlt3, _⟩ := patch5_sqrt_info hM; rw [patch5CycleConst]
  exact ⟨div_pos (by norm_num) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩

/-- Linear contrast growth `(3 / 2) * M ≤ patch5PathConst M` for `M ≥ 1` on the open 5-path. -/
theorem patch5PathConst_ge_linear {M : ℝ} (hM : 1 ≤ M) : (3 / 2 : ℝ) * M ≤ patch5PathConst M := by
  have hM1 : 0 < M + 1 := by linarith
  obtain ⟨hS_gt2, _, hS_sq⟩ := patch5_sqrt_info hM; set S : ℝ := Real.sqrt ((9 * M + 1) / (M + 1))
  have hprod_sq : ((M + 1) * S) ^ 2 = (M + 1) * (9 * M + 1) := by linear_combination (M + 1) * hS_sq
  have hmul_S : 3 * M - 3 ≤ (M + 1) * S := by
    nlinarith [mul_nonneg hM1.le (by linarith : 0 ≤ S), sq_nonneg ((M + 1) * S - (3 * M - 3))]
  rw [patch5PathConst, show 9 - 8 / (M + 1) = (9 * M + 1) / (M + 1) by field_simp [hM1.ne']; ring]
  change (3 / 2 : ℝ) * M ≤ (M + 1) * (3 + S) / 4; linarith

private lemma patch5_energies_eval {M : ℝ} (hM : 0 < M) (v : Fin 5 → ℝ) :
    harmonicPathEnergy (patch5Weight M) v = (2 * M / (M + 1)) * ((v 1 - v 0) ^ 2 + (v 4 - v 3) ^ 2)
      + (v 2 - v 1) ^ 2 + (v 3 - v 2) ^ 2 ∧ harmonicCycleEnergy (patch5Weight M) v =
      harmonicPathEnergy (patch5Weight M) v + M * (v 0 - v 4) ^ 2 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := patch5_vals M
  have hpath : harmonicPathEnergy (patch5Weight M) v = (2 * M / (M + 1)) *
      ((v 1 - v 0) ^ 2 + (v 4 - v 3) ^ 2) + (v 2 - v 1) ^ 2 + (v 3 - v 2) ^ 2 := by
    rw [harmonicPathEnergy, Fin.sum_univ_five]; simp only [Fin.isValue, Fin.coe_ofNat_eq_mod,
      Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte, Fin.reduceAdd, h0, h1, h2, h3, h4,
      show harmonicMean M 1 = 2 * M / (M + 1) by rw [harmonicMean_def]; ring,
      show harmonicMean 1 M = 2 * M / (M + 1) by rw [harmonicMean_def]; ring,
      harmonicMean_self one_ne_zero]; ring
  refine ⟨hpath, ?_⟩; rw [harmonicCycleEnergy, Fin.sum_univ_five, hpath]
  simp only [Fin.isValue, Fin.reduceAdd, h0, h1, h2, h3, h4,
    show harmonicMean M 1 = 2 * M / (M + 1) by rw [harmonicMean_def]; ring,
    show harmonicMean 1 M = 2 * M / (M + 1) by rw [harmonicMean_def]; ring,
    harmonicMean_self one_ne_zero, harmonicMean_self hM.ne']; ring

private lemma patch5_even_odd_decomp {M : ℝ} (hM : 1 ≤ M) (α : Fin 5 → ℝ) :
    let γ : Fin 5 → ℝ := fun j ↦ α j - weightedMean (patch5Weight M) α
    let a_e : ℝ := (γ 0 + γ 4) / 2; let b_e : ℝ := (γ 1 + γ 3) / 2
    let c_e : ℝ := -2 * M * a_e - 2 * b_e
    let a_o : ℝ := (γ 0 - γ 4) / 2; let b_o : ℝ := (γ 1 - γ 3) / 2
    weightedVariance (patch5Weight M) α =
      (2 * M * a_e ^ 2 + 2 * b_e ^ 2 + c_e ^ 2) + (2 * M * a_o ^ 2 + 2 * b_o ^ 2) ∧
    harmonicPathEnergy (patch5Weight M) α =
      (4 * M / (M + 1) * (b_e - a_e) ^ 2 + 2 * (c_e - b_e) ^ 2) +
      (4 * M / (M + 1) * (b_o - a_o) ^ 2 + 2 * b_o ^ 2) ∧
    harmonicCycleEnergy (patch5Weight M) α =
      harmonicPathEnergy (patch5Weight M) α + 4 * M * a_o ^ 2 := by
  intro γ a_e b_e c_e a_o b_o; obtain ⟨h0, h1, h2, h3, h4⟩ := patch5_vals M
  have hM_pos : 0 < M := by linarith
  have hM1 : M + 1 ≠ 0 := by linarith
  have hsum : ∑ j : Fin 5, patch5Weight M j = 2 * M + 3 := by
    rw [Fin.sum_univ_five, h0, h1, h2, h3, h4]; ring
  have horth : M * γ 0 + γ 1 + γ 2 + γ 3 + M * γ 4 = 0 := by
    have h := weightedMean_orth (ρ := patch5Weight M) (by linarith) α
    rw [Fin.sum_univ_five, h0, h1, h2, h3, h4] at h
    change M * γ 0 + 1 * γ 1 + 1 * γ 2 + 1 * γ 3 + M * γ 4 = 0 at h; linarith
  have hγ2 : γ 2 = c_e := by dsimp only [c_e, a_e, b_e]; linarith
  obtain ⟨hp_γ, hc_γ⟩ := patch5_energies_eval hM_pos γ
  obtain ⟨hp_α, hc_α⟩ := patch5_energies_eval hM_pos α
  have hsp : harmonicPathEnergy (patch5Weight M) α = harmonicPathEnergy (patch5Weight M) γ := by
    rw [hp_α, hp_γ]; dsimp only [γ]; ring
  have hsc : harmonicCycleEnergy (patch5Weight M) α = harmonicCycleEnergy (patch5Weight M) γ := by
    rw [hc_α, hc_γ, hsp]; dsimp only [γ]; ring
  refine ⟨by change (∑ j : Fin 5, patch5Weight M j * γ j ^ 2) = _; rw [Fin.sum_univ_five, h0, h1,
    h2, h3, h4, hγ2]; dsimp only [a_e, b_e, c_e, a_o, b_o]; ring,
    by rw [hsp, hp_γ, hγ2]; dsimp only [a_e, b_e, c_e, a_o, b_o]; field_simp [hM1]; ring,
    by rw [hsc, hc_γ, ← hsp]; dsimp only [a_o]; ring⟩

private lemma patch5_quad_identities {M : ℝ} (hM : 1 ≤ M) (a b : ℝ) :
    let S := Real.sqrt ((9 * M + 1) / (M + 1))
    let D1 := 7 * M + 3 + 3 * (M + 1) * S; let B1 := 2 * M * (M - 1 + (M + 1) * S)
    let Dp1 := 3 * M - 1 + (M + 1) * S; let Do1 := M - 3 + (M + 1) * S; let c := -2 * M * a - 2 * b
    D1 * (M + 1) * ((4 * M / (M + 1) * (b - a) ^ 2 + 2 * (c - b) ^ 2) -
      ((5 - S) / 2) * (2 * M * a ^ 2 + 2 * b ^ 2 + c ^ 2)) = (B1 * a + D1 * b) ^ 2 ∧
    Dp1 * (M + 1) * ((4 * M / (M + 1) * (b - a) ^ 2 + 2 * b ^ 2) -
      ((3 - S) / 2) * (2 * M * a ^ 2 + 2 * b ^ 2)) = (-4 * M * a + Dp1 * b) ^ 2 ∧
    Do1 * (M + 1) * ((4 * M / (M + 1) * (b - a) ^ 2 + 2 * b ^ 2 + 4 * M * a ^ 2) -
      ((5 - S) / 2) * (2 * M * a ^ 2 + 2 * b ^ 2)) =
      (-4 * M * a + Do1 * b) ^ 2 + 8 * M * (M + 1) * (M - 1) * a ^ 2 := by
  dsimp only; have hM1 : M + 1 ≠ 0 := by linarith
  obtain ⟨_, _, hS_sq⟩ := patch5_sqrt_info hM; set S : ℝ := Real.sqrt ((9 * M + 1) / (M + 1))
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [hM1] <;> [linear_combination M * (M + 1) * (2 * M + 3) *
    a ^ 2 * hS_sq; linear_combination M * (M + 1) * a ^ 2 * hS_sq;
    linear_combination M * (M + 1) * a ^ 2 * hS_sq]

private lemma patch5_sector_bounds {M : ℝ} (hM : 1 ≤ M) (a b : ℝ) :
    ((5 - Real.sqrt ((9 * M + 1) / (M + 1))) / 2) *
      (2 * M * a ^ 2 + 2 * b ^ 2 + (-2 * M * a - 2 * b) ^ 2) ≤
      4 * M / (M + 1) * (b - a) ^ 2 + 2 * (-2 * M * a - 2 * b - b) ^ 2 ∧
    ((5 - Real.sqrt ((9 * M + 1) / (M + 1))) / 2) * (2 * M * a ^ 2 + 2 * b ^ 2) ≤
      4 * M / (M + 1) * (b - a) ^ 2 + 2 * b ^ 2 + 4 * M * a ^ 2 ∧
    ((3 - Real.sqrt ((9 * M + 1) / (M + 1))) / 2) * (2 * M * a ^ 2 + 2 * b ^ 2) ≤
      4 * M / (M + 1) * (b - a) ^ 2 + 2 * b ^ 2 := by
  obtain ⟨hS_gt2, _, _⟩ := patch5_sqrt_info hM; have hM1 : 0 < M + 1 := by linarith
  have hq := patch5_quad_identities hM a b; dsimp only at hq; rcases hq with ⟨hq1, hq2, hq3⟩
  set S : ℝ := Real.sqrt ((9 * M + 1) / (M + 1))
  have h8 : 0 ≤ 8 * M * (M + 1) * (M - 1) := mul_nonneg (by positivity) (by linarith)
  exact ⟨by linarith [nonneg_of_mul_nonneg_right (hq1 ▸ sq_nonneg _) (mul_pos (by nlinarith) hM1)],
    by linarith [nonneg_of_mul_nonneg_right (hq3 ▸ add_nonneg (sq_nonneg _)
      (mul_nonneg h8 (sq_nonneg a))) (mul_pos (by nlinarith) hM1)],
    by linarith [nonneg_of_mul_nonneg_right (hq2 ▸ sq_nonneg _) (mul_pos (by nlinarith) hM1)]⟩

private lemma patch5PathConst_inv_eq {M : ℝ} (hM : 1 ≤ M) :
    patch5PathConst M = ((3 - Real.sqrt ((9 * M + 1) / (M + 1))) / 2)⁻¹ := by
  have hM1 : 0 < M + 1 := by linarith
  obtain ⟨_, _, hS_sq⟩ := patch5_sqrt_info hM; set S : ℝ := Real.sqrt ((9 * M + 1) / (M + 1))
  refine eq_inv_of_mul_eq_one_left ?_
  rw [patch5PathConst, show 9 - 8 / (M + 1) = (9 * M + 1) / (M + 1) by field_simp [hM1.ne']; ring]
  change ((M + 1) * (3 + S) / 4) * ((3 - S) / 2) = 1; linear_combination -hS_sq / 8

/-- Exact weighted Poincaré inequality on the closed 5-cycle (`M ≥ 1`). -/
theorem weightedVariance_patch5_cycle_le {M : ℝ} (hM : 1 ≤ M) (α : Fin 5 → ℝ) :
    weightedVariance (patch5Weight M) α ≤
      patch5CycleConst M * harmonicCycleEnergy (patch5Weight M) α := by
  obtain ⟨_, hS_lt3, _⟩ := patch5_sqrt_info hM
  set S : ℝ := Real.sqrt ((9 * M + 1) / (M + 1)); set lam_cyc : ℝ := (5 - S) / 2
  have hlam_pos : 0 < lam_cyc := by dsimp only [lam_cyc]; linarith
  have hdecomp := patch5_even_odd_decomp hM α; dsimp only at hdecomp
  rcases hdecomp with ⟨hvar, hpath, hcyc⟩
  let γ : Fin 5 → ℝ := fun j ↦ α j - weightedMean (patch5Weight M) α
  obtain ⟨heven, _, _⟩ := patch5_sector_bounds hM ((γ 0 + γ 4) / 2) ((γ 1 + γ 3) / 2)
  obtain ⟨_, hodd, _⟩ := patch5_sector_bounds hM ((γ 0 - γ 4) / 2) ((γ 1 - γ 3) / 2)
  dsimp only [γ] at heven hodd
  have hcomb : lam_cyc * weightedVariance (patch5Weight M) α ≤
      harmonicCycleEnergy (patch5Weight M) α := by
    rw [hvar, hcyc, hpath]; dsimp only [lam_cyc, S]; linarith
  rw [show patch5CycleConst M = lam_cyc⁻¹ by
    rw [patch5CycleConst]; dsimp only [lam_cyc, S]; field_simp [hlam_pos.ne']]
  exact (inv_mul_cancel_left₀ hlam_pos.ne' _).symm.trans_le
    (mul_le_mul_of_nonneg_left hcomb (inv_pos.mpr hlam_pos).le)

/-- Exact attainment of `patch5CycleConst M` on the closed 5-cycle (`M ≥ 1`). -/
theorem exists_weightedVariance_patch5_cycle_eq {M : ℝ} (hM : 1 ≤ M) :
    ∃ α : Fin 5 → ℝ, 0 < weightedVariance (patch5Weight M) α ∧
      weightedVariance (patch5Weight M) α =
        patch5CycleConst M * harmonicCycleEnergy (patch5Weight M) α := by
  obtain ⟨hS_gt2, hS_lt3, _⟩ := patch5_sqrt_info hM
  obtain ⟨h0, h1, h2, h3, h4⟩ := patch5_vals M; have hM1 : 0 < M + 1 := by linarith
  set S : ℝ := Real.sqrt ((9 * M + 1) / (M + 1)); set lam_cyc : ℝ := (5 - S) / 2
  have hlam_pos : 0 < lam_cyc := by dsimp only [lam_cyc]; linarith
  let a : ℝ := 7 * M + 3 + 3 * (M + 1) * S; let b : ℝ := -(2 * M * (M - 1 + (M + 1) * S))
  let c : ℝ := -2 * M * a - 2 * b; let α : Fin 5 → ℝ := ![a, b, c, b, a]
  have ha_pos : 0 < a := by dsimp only [a]; nlinarith
  have hμ : weightedMean (patch5Weight M) α = 0 := by
    rw [weightedMean, Fin.sum_univ_five, h0, h1, h2, h3, h4]
    change (M * a + 1 * b + 1 * c + 1 * b + M * a) / _ = 0
    rw [show M * a + 1 * b + 1 * c + 1 * b + M * a = 0 by dsimp only [c]; ring, zero_div]
  have hvar : weightedVariance (patch5Weight M) α = 2 * M * a ^ 2 + 2 * b ^ 2 + c ^ 2 := by
    rw [weightedVariance, Fin.sum_univ_five, hμ, h0, h1, h2, h3, h4]
    change M * (a - 0) ^ 2 + 1 * (b - 0) ^ 2 + 1 * (c - 0) ^ 2 + 1 * (b - 0) ^ 2 + M * (a - 0) ^ 2
      = _; ring
  obtain ⟨hp, hc⟩ := patch5_energies_eval (by linarith : 0 < M) α
  have hcyc : harmonicCycleEnergy (patch5Weight M) α =
      4 * M / (M + 1) * (b - a) ^ 2 + 2 * (c - b) ^ 2 := by
    rw [hc, hp]; change (2 * M / (M + 1)) * ((b - a) ^ 2 + (a - b) ^ 2) + (c - b) ^ 2 +
      (b - c) ^ 2 + M * (a - a) ^ 2 = _; ring
  have hq := (patch5_quad_identities hM a b).1
  change (7 * M + 3 + 3 * (M + 1) * S) * (M + 1) * ((4 * M / (M + 1) * (b - a) ^ 2 +
    2 * (c - b) ^ 2) - lam_cyc * (2 * M * a ^ 2 + 2 * b ^ 2 + c ^ 2)) = _ at hq
  rw [show (2 * M * (M - 1 + (M + 1) * S) * a + (7 * M + 3 + 3 * (M + 1) * S) * b) ^ 2 = 0 by
    dsimp only [a, b]; ring] at hq
  refine ⟨α, ?_, ?_⟩
  · rw [hvar]
    linarith [mul_pos (by linarith : 0 < 2 * M) (sq_pos_of_pos ha_pos), sq_nonneg b, sq_nonneg c]
  · rw [hvar, hcyc, show 4 * M / (M + 1) * (b - a) ^ 2 + 2 * (c - b) ^ 2 =
        lam_cyc * (2 * M * a ^ 2 + 2 * b ^ 2 + c ^ 2) by
      linarith [(mul_eq_zero.mp hq).resolve_left (mul_pos ha_pos hM1).ne'],
      show patch5CycleConst M = lam_cyc⁻¹ by
        rw [patch5CycleConst]; dsimp only [lam_cyc, S]; field_simp [hlam_pos.ne'],
      inv_mul_cancel_left₀ hlam_pos.ne']

/-- Exact weighted Poincaré inequality on the open 5-path (`M ≥ 1`), omitting edge `(4, 0)`. -/
theorem weightedVariance_patch5_path_le {M : ℝ} (hM : 1 ≤ M) (α : Fin 5 → ℝ) :
    weightedVariance (patch5Weight M) α ≤
      patch5PathConst M * harmonicPathEnergy (patch5Weight M) α := by
  obtain ⟨_, hS_lt3, _⟩ := patch5_sqrt_info hM; set S : ℝ := Real.sqrt ((9 * M + 1) / (M + 1))
  set lam_path : ℝ := (3 - S) / 2; set lam_cyc : ℝ := (5 - S) / 2
  have hlam_pos : 0 < lam_path := by dsimp only [lam_path]; linarith
  have hlam_le : lam_path ≤ lam_cyc := by dsimp only [lam_path, lam_cyc]; linarith
  have hdecomp := patch5_even_odd_decomp hM α; dsimp only at hdecomp
  rcases hdecomp with ⟨hvar, hpath, _⟩
  let γ : Fin 5 → ℝ := fun j ↦ α j - weightedMean (patch5Weight M) α
  let a_e : ℝ := (γ 0 + γ 4) / 2; let b_e : ℝ := (γ 1 + γ 3) / 2
  have hVe_nn : 0 ≤ 2 * M * a_e ^ 2 + 2 * b_e ^ 2 + (-2 * M * a_e - 2 * b_e) ^ 2 := by positivity
  have heven := (mul_le_mul_of_nonneg_right hlam_le hVe_nn).trans
    (patch5_sector_bounds hM a_e b_e).1
  have hodd := (patch5_sector_bounds hM ((γ 0 - γ 4) / 2) ((γ 1 - γ 3) / 2)).2.2
  dsimp only [a_e, b_e, γ, lam_path, S] at heven hodd
  have hcomb : lam_path * weightedVariance (patch5Weight M) α ≤
      harmonicPathEnergy (patch5Weight M) α := by
    rw [hvar, hpath]; dsimp only [lam_path, S]; linarith
  rw [patch5PathConst_inv_eq hM]; exact (inv_mul_cancel_left₀ hlam_pos.ne' _).symm.trans_le
    (mul_le_mul_of_nonneg_left hcomb (inv_pos.mpr hlam_pos).le)

/-- Exact attainment of `patch5PathConst M` on the open 5-path (`M ≥ 1`) by `![a, b, 0, -b, -a]`. -/
theorem exists_weightedVariance_patch5_path_eq {M : ℝ} (hM : 1 ≤ M) :
    ∃ α : Fin 5 → ℝ, 0 < weightedVariance (patch5Weight M) α ∧
      weightedVariance (patch5Weight M) α =
        patch5PathConst M * harmonicPathEnergy (patch5Weight M) α := by
  obtain ⟨hS_gt2, hS_lt3, _⟩ := patch5_sqrt_info hM
  obtain ⟨h0, h1, h2, h3, h4⟩ := patch5_vals M; have hM1 : 0 < M + 1 := by linarith
  set S : ℝ := Real.sqrt ((9 * M + 1) / (M + 1)); set lam_path : ℝ := (3 - S) / 2
  have hlam_pos : 0 < lam_path := by dsimp only [lam_path]; linarith
  let a : ℝ := 3 * M - 1 + (M + 1) * S; let b : ℝ := 4 * M; let α : Fin 5 → ℝ := ![a, b, 0, -b, -a]
  have ha_pos : 0 < a := by dsimp only [a]; nlinarith
  have hμ : weightedMean (patch5Weight M) α = 0 := by
    rw [weightedMean, Fin.sum_univ_five, h0, h1, h2, h3, h4]
    change (M * a + 1 * b + 1 * 0 + 1 * (-b) + M * (-a)) / _ = 0
    rw [show M * a + 1 * b + 1 * 0 + 1 * (-b) + M * (-a) = 0 by ring, zero_div]
  have hvar : weightedVariance (patch5Weight M) α = 2 * M * a ^ 2 + 2 * b ^ 2 := by
    rw [weightedVariance, Fin.sum_univ_five, hμ, h0, h1, h2, h3, h4]; change M * (a - 0) ^ 2 +
      1 * (b - 0) ^ 2 + 1 * (0 - 0) ^ 2 + 1 * (-b - 0) ^ 2 + M * (-a - 0) ^ 2 = _; ring
  obtain ⟨hp, _⟩ := patch5_energies_eval (by linarith : 0 < M) α
  have hpath : harmonicPathEnergy (patch5Weight M) α =
      4 * M / (M + 1) * (b - a) ^ 2 + 2 * b ^ 2 := by
    rw [hp]; change (2 * M / (M + 1)) * ((b - a) ^ 2 + (-a - -b) ^ 2) + (0 - b) ^ 2 +
      (-b - 0) ^ 2 = _; ring
  have hq := (patch5_quad_identities hM a b).2.1
  change (3 * M - 1 + (M + 1) * S) * (M + 1) * ((4 * M / (M + 1) * (b - a) ^ 2 + 2 * b ^ 2) -
    lam_path * (2 * M * a ^ 2 + 2 * b ^ 2)) = _ at hq
  rw [show (-4 * M * a + (3 * M - 1 + (M + 1) * S) * b) ^ 2 = 0 by dsimp only [a, b]; ring] at hq
  refine ⟨α, ?_, ?_⟩
  · rw [hvar]; linarith [mul_pos (by linarith : 0 < 2 * M) (sq_pos_of_pos ha_pos), sq_nonneg b]
  · rw [hvar, hpath, show 4 * M / (M + 1) * (b - a) ^ 2 + 2 * b ^ 2 =
        lam_path * (2 * M * a ^ 2 + 2 * b ^ 2) by
      linarith [(mul_eq_zero.mp hq).resolve_left (mul_pos ha_pos hM1).ne'],
      patch5PathConst_inv_eq hM, inv_mul_cancel_left₀ hlam_pos.ne']
end Sharpness
end NumericalAnalysis.DiscontinuousGalerkin
