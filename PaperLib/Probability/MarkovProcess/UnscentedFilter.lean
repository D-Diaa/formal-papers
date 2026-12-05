module

public import PaperLib.Probability.Filtering.KalmanRecursion
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.Matrix.LDL

import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Unscented Transform, Sigma-Point Quadrature, and the Unscented Kalman Filter

Direct lower-triangular Cholesky factorization and left matrix square roots, symmetric
Julier–Uhlmann sigma-point ensembles and exact second-order moment matching, single-step unscented
Kalman filter operators, the exact Joseph-type centered residual decomposition proving positive
semidefiniteness and positive definiteness of the posterior covariance without linearization,
single-pass and two-stage redrawn affine reductions to the linear Kalman filter, and a coupled
two-state nonlinear benchmark on `Fin 2`.

## Main declarations

- `Matrix.choleskyFactor`, `Matrix.isLowerTriangular_choleskyFactor`,
  `Matrix.choleskyFactor_diag_pos`, `Matrix.choleskyFactor_mul_transpose`,
  `Matrix.eq_choleskyFactor_iff`, `Matrix.det_choleskyFactor_pos`, `Matrix.isUnit_choleskyFactor`:
  direct lower-triangular positive-diagonal Cholesky factor of $S \succ 0$ from the unipotent
  $L D L^\top$ decomposition, triangular uniqueness, determinant positivity, and invertibility.
- `Matrix.IsLeftSqrt`, `Matrix.IsLeftSqrt.isSymm`, `Matrix.IsLeftSqrt.posSemidef`,
  `Matrix.isLeftSqrt_smul`, `Matrix.isLeftSqrt_choleskyFactor`, `Matrix.isLeftSqrt_cfcSqrt`:
  left matrix square roots $X X^\top = P$, scalar scaling, and Cholesky / `CFC.sqrt` existence.
- `ProbabilityTheory.SigmaPointIdx`, `ProbabilityTheory.sigmaPointIdxEquivOptionSum`,
  `ProbabilityTheory.finSigmaPointIdxEquiv`, `ProbabilityTheory.ukfWeight`,
  `ProbabilityTheory.ukfSigmaPoint`, `ProbabilityTheory.weightedVecMean`,
  `ProbabilityTheory.weightedSampleCov`, `ProbabilityTheory.weightedVecMean_ukfSigmaPoint`,
  `ProbabilityTheory.weightedSampleCov_ukfSigmaPoint`,
  `ProbabilityTheory.weightedSampleCov_ukfSigmaPoint_of_isLeftSqrt`: symmetric $2|\iota| + 1$
  Julier–Uhlmann sigma points, weights, affine equivariance, and exact moment matching.
- `ProbabilityTheory.ukfForecastPts`, `ProbabilityTheory.ukfObsPts`,
  `ProbabilityTheory.ukfPredCov`, `ProbabilityTheory.ukfCrossCov`,
  `ProbabilityTheory.ukfInnovCov`, `ProbabilityTheory.ukfGain`,
  `ProbabilityTheory.ukfAnalysisState`, `ProbabilityTheory.ukfAnalysisCov`,
  `ProbabilityTheory.ukfAnalysisCov_eq_sub_quad`,
  `ProbabilityTheory.ukfAnalysisCov_eq_joseph_residual`,
  `ProbabilityTheory.posSemidef_ukfAnalysisCov`, `ProbabilityTheory.posDef_ukfAnalysisCov`:
  unscented Kalman filter step, quadratic reduction, exact Joseph residual decomposition, and
  posterior positivity.
- `ProbabilityTheory.ukfCrossCov_affine`, `ProbabilityTheory.ukfInnovCov_affine`,
  `ProbabilityTheory.ukfGain_affine`, `ProbabilityTheory.ukfAnalysisCov_affine`,
  `ProbabilityTheory.ukfCrossCov_redrawn_affine`, `ProbabilityTheory.ukfInnovCov_redrawn_affine`,
  `ProbabilityTheory.ukfGain_redrawn_affine`, `ProbabilityTheory.ukfAnalysisCov_redrawn_affine`,
  `ProbabilityTheory.exists_nonlinear_ukf_benchmark_fin_two`: single-pass and two-stage redrawn
  affine Kalman bridges and coupled nonlinear `Fin 2` benchmark.
-/

@[expose] public section

open scoped Matrix MatrixOrder

/-! ### Part A. Direct Cholesky factor and left matrix square roots -/

namespace Matrix

section CholeskyFactor
variable {ι : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
/-- The unique lower-triangular positive-diagonal Cholesky factor $L$ of a symmetric
positive-definite matrix $S \in \mathbb{R}^{\iota \times \iota}$ satisfying $L L^\top = S$,
constructed by absorbing $\mathrm{diag}(\sqrt{d_i})$ into `LDL.lower hS`. -/
noncomputable def choleskyFactor {S : Matrix ι ι ℝ} (hS : S.PosDef) : Matrix ι ι ℝ :=
  LDL.lower hS * Matrix.diagonal fun i ↦ Real.sqrt (LDL.diagEntries hS i)

/-- Definitional unfolding of `choleskyFactor hS`. -/
theorem choleskyFactor_def {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    choleskyFactor hS =
      LDL.lower hS * Matrix.diagonal fun i ↦ Real.sqrt (LDL.diagEntries hS i) := rfl

/-- The direct Cholesky factor `choleskyFactor hS` is lower triangular. -/
theorem isLowerTriangular_choleskyFactor {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (choleskyFactor hS).IsLowerTriangular :=
  (LDL.isLowerTriangular_lower hS).mul (blockTriangular_diagonal _)

/-- Every diagonal entry of `choleskyFactor hS` is strictly positive. -/
theorem choleskyFactor_diag_pos {S : Matrix ι ι ℝ} (hS : S.PosDef) (i : ι) :
    0 < choleskyFactor hS i i := by
  rw [choleskyFactor, Matrix.mul_diagonal]
  simpa [LDL.lower_apply_diag hS i] using Real.sqrt_pos.mpr (LDL.diagEntries_pos hS i)

/-- Direct Cholesky reconstruction identity `choleskyFactor hS * (choleskyFactor hS)ᵀ = S`. -/
@[simp, grind =] theorem choleskyFactor_mul_transpose {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    choleskyFactor hS * (choleskyFactor hS)ᵀ = S := by
  have hdsq : Matrix.diagonal (fun i ↦ Real.sqrt (LDL.diagEntries hS i)) *
      Matrix.diagonal (fun i ↦ Real.sqrt (LDL.diagEntries hS i)) = LDL.diag hS := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [LDL.diag, Real.mul_self_sqrt (LDL.diagEntries_pos hS i).le]
    · simp [LDL.diag, hij]
  calc choleskyFactor hS * (choleskyFactor hS)ᵀ
    _ = LDL.lower hS *
        (Matrix.diagonal (fun i ↦ Real.sqrt (LDL.diagEntries hS i)) *
          Matrix.diagonal (fun i ↦ Real.sqrt (LDL.diagEntries hS i))) * (LDL.lower hS)ᵀ := by
      simp only [choleskyFactor, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
    _ = S := by
      rw [hdsq]; simpa [conjTranspose_eq_transpose_of_trivial] using LDL.lower_conj_diag hS

/-- Global uniqueness of the direct Cholesky factor: `L = choleskyFactor hS` holds if and only if
`L` is lower triangular with strictly positive diagonal entries and satisfies `L * Lᵀ = S`. -/
theorem eq_choleskyFactor_iff {S L : Matrix ι ι ℝ} (hS : S.PosDef) :
    L = choleskyFactor hS ↔ L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ L * Lᵀ = S := by
  refine ⟨?_, fun ⟨hLtri, hLpos, hLL⟩ ↦ hLtri.eq_of_mul_transpose_self_eq
    (isLowerTriangular_choleskyFactor hS) hLpos (choleskyFactor_diag_pos hS)
    (hLL.trans (choleskyFactor_mul_transpose hS).symm)⟩
  rintro rfl
  exact ⟨isLowerTriangular_choleskyFactor hS, choleskyFactor_diag_pos hS,
    choleskyFactor_mul_transpose hS⟩

/-- The determinant of `choleskyFactor hS` is strictly positive. -/
theorem det_choleskyFactor_pos {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    0 < (choleskyFactor hS).det := by
  rw [det_of_isLowerTriangular (choleskyFactor hS) (isLowerTriangular_choleskyFactor hS)]
  exact Finset.prod_pos fun i _ ↦ choleskyFactor_diag_pos hS i

/-- The direct Cholesky factor `choleskyFactor hS` is an invertible matrix unit. -/
theorem isUnit_choleskyFactor {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    IsUnit (choleskyFactor hS) :=
  (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (det_choleskyFactor_pos hS).ne')
end CholeskyFactor

section LeftSqrt
variable {ι : Type*} [Fintype ι]
/-- Predicate asserting that `X` is a left matrix square root of `P`, i.e., `X * Xᵀ = P`. -/
def IsLeftSqrt (X P : Matrix ι ι ℝ) : Prop := X * Xᵀ = P

/-- Definitional unfolding of `IsLeftSqrt X P`. -/
theorem isLeftSqrt_def (X P : Matrix ι ι ℝ) : X.IsLeftSqrt P ↔ X * Xᵀ = P := Iff.rfl

@[simp, grind =] theorem isLeftSqrt_iff {X P : Matrix ι ι ℝ} :
    X.IsLeftSqrt P ↔ X * Xᵀ = P := Iff.rfl

/-- Any matrix `P` admitting a left square root `X` (`X * Xᵀ = P`) is symmetric. -/
theorem IsLeftSqrt.isSymm {X P : Matrix ι ι ℝ} (h : X.IsLeftSqrt P) : P.IsSymm := by
  rw [← isLeftSqrt_iff.mp h, IsSymm, transpose_mul, transpose_transpose]

/-- Any matrix `P` admitting a left square root `X` (`X * Xᵀ = P`) is positive semidefinite. -/
theorem IsLeftSqrt.posSemidef {X P : Matrix ι ι ℝ} (h : X.IsLeftSqrt P) : P.PosSemidef := by
  rw [← isLeftSqrt_iff.mp h]
  simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose X

/-- Nonnegative scalar scaling of left matrix square roots: if `0 ≤ c` and `X.IsLeftSqrt P`, then
`(Real.sqrt c • X).IsLeftSqrt (c • P)`. -/
theorem isLeftSqrt_smul {X P : Matrix ι ι ℝ} {c : ℝ} (hc : 0 ≤ c) (h : X.IsLeftSqrt P) :
    (Real.sqrt c • X).IsLeftSqrt (c • P) := by
  rw [isLeftSqrt_iff, transpose_smul, smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hc,
    isLeftSqrt_iff.mp h]

/-- For a symmetric positive-definite matrix `S` on a finite linear order, `choleskyFactor hS` is a
left matrix square root of `S`. -/
theorem isLeftSqrt_choleskyFactor [LinearOrder ι] [LocallyFiniteOrderBot ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : (choleskyFactor hS).IsLeftSqrt S :=
  choleskyFactor_mul_transpose hS

/-- For any symmetric positive-semidefinite matrix `P` over a finite index type `ι`, its continuous
functional calculus square root `CFC.sqrt P` is a left matrix square root of `P`. -/
theorem isLeftSqrt_cfcSqrt {P : Matrix ι ι ℝ} (hP : P.PosSemidef) :
    (let _ := Classical.decEq ι; CFC.sqrt P).IsLeftSqrt P := by
  let _ : DecidableEq ι := Classical.decEq ι
  have hpsd : (CFC.sqrt P).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)
  have hsymm : (CFC.sqrt P)ᵀ = CFC.sqrt P := hpsd.isHermitian
  rw [isLeftSqrt_iff, hsymm]
  exact CFC.sqrt_mul_sqrt_self P (nonneg_iff_posSemidef.mpr hP)
end LeftSqrt
end Matrix

/-! ### Part B. Julier–Uhlmann sigma points, symmetric weights, and the unscented transform -/

namespace ProbabilityTheory
/-- Index type for the `2 * |ι| + 1` symmetric Julier–Uhlmann sigma points associated with a state
coordinate type `ι`: one central node `center` together with positive and negative directional
nodes `pos j` and `neg j` for each `j : ι`. -/
inductive SigmaPointIdx (ι : Type*)
  | center | pos (j : ι) | neg (j : ι)
  deriving DecidableEq

/-- Canonical equivalence between `SigmaPointIdx ι` and `Option (ι ⊕ ι)`. -/
def sigmaPointIdxEquivOptionSum (ι : Type*) : SigmaPointIdx ι ≃ Option (ι ⊕ ι) where
  toFun | .center => none | .pos j => some (.inl j) | .neg j => some (.inr j)
  invFun | none => .center | some (.inl j) => .pos j | some (.inr j) => .neg j
  left_inv s := by cases s <;> rfl
  right_inv o := by rcases o with _ | (_ | _) <;> rfl

@[simp, grind =] theorem sigmaPointIdxEquivOptionSum_center (ι : Type*) :
    sigmaPointIdxEquivOptionSum ι .center = none := rfl

@[simp, grind =] theorem sigmaPointIdxEquivOptionSum_pos {ι : Type*} (j : ι) :
    sigmaPointIdxEquivOptionSum ι (.pos j) = some (.inl j) := rfl

@[simp, grind =] theorem sigmaPointIdxEquivOptionSum_neg {ι : Type*} (j : ι) :
    sigmaPointIdxEquivOptionSum ι (.neg j) = some (.inr j) := rfl

@[simp, grind =] theorem sigmaPointIdxEquivOptionSum_symm_none (ι : Type*) :
    (sigmaPointIdxEquivOptionSum ι).symm none = .center := rfl

@[simp, grind =] theorem sigmaPointIdxEquivOptionSum_symm_some_inl {ι : Type*} (j : ι) :
    (sigmaPointIdxEquivOptionSum ι).symm (some (.inl j)) = .pos j := rfl

@[simp, grind =] theorem sigmaPointIdxEquivOptionSum_symm_some_inr {ι : Type*} (j : ι) :
    (sigmaPointIdxEquivOptionSum ι).symm (some (.inr j)) = .neg j := rfl

/-- Finite enumeration of `SigmaPointIdx ι` induced by `sigmaPointIdxEquivOptionSum`. -/
instance instFintypeSigmaPointIdx {ι : Type*} [Fintype ι] : Fintype (SigmaPointIdx ι) :=
  Fintype.ofEquiv (Option (ι ⊕ ι)) (sigmaPointIdxEquivOptionSum ι).symm

/-- A finite state space of dimension `|ι|` generates `2 * |ι| + 1` sigma-point indices. -/
@[simp, grind =] theorem card_sigmaPointIdx (ι : Type*) [Fintype ι] :
    Fintype.card (SigmaPointIdx ι) = 2 * Fintype.card ι + 1 := by
  rw [Fintype.card_congr (sigmaPointIdxEquivOptionSum ι), Fintype.card_option, Fintype.card_sum]
  omega

/-- Decomposition of a finite sum over `SigmaPointIdx ι` into the central node and the positive and
negative coordinate branches. -/
theorem sum_sigmaPointIdx {ι M : Type*} [Fintype ι] [AddCommMonoid M]
    (f : SigmaPointIdx ι → M) :
    ∑ s : SigmaPointIdx ι, f s =
      f .center + (∑ j : ι, f (.pos j)) + ∑ j : ι, f (.neg j) := by
  rw [← (sigmaPointIdxEquivOptionSum ι).symm.sum_comp f, Fintype.sum_option, Fintype.sum_sum_type,
    add_assoc]; rfl

/-- Canonical bijection between `Fin (2 * n + 1)` and `SigmaPointIdx (Fin n)` sending `0` to
`center`, `j + 1` to `pos j`, and `j + 1 + n` to `neg j`. -/
def finSigmaPointIdxEquiv (n : ℕ) : Fin (2 * n + 1) ≃ SigmaPointIdx (Fin n) where
  toFun k :=
    if h0 : k.1 = 0 then .center
    else if hle : k.1 ≤ n then .pos ⟨k.1 - 1, by omega⟩
    else .neg ⟨k.1 - 1 - n, by omega⟩
  invFun s := match s with
    | .center => 0
    | .pos j => ⟨j.1 + 1, by omega⟩
    | .neg j => ⟨j.1 + 1 + n, by omega⟩
  left_inv k := by ext; dsimp only; split_ifs with h0 hle <;> simp <;> omega
  right_inv s := by
    cases s with
    | center => simp
    | pos j => have hle : j.1 + 1 ≤ n := (by omega); simp [hle]
    | neg j => have hle : ¬ j.1 + 1 + n ≤ n := (by omega); simp [hle]

@[simp, grind =] theorem finSigmaPointIdxEquiv_zero (n : ℕ) :
    finSigmaPointIdxEquiv n 0 = .center := rfl

@[simp, grind =] theorem finSigmaPointIdxEquiv_symm_center (n : ℕ) :
    (finSigmaPointIdxEquiv n).symm .center = 0 := rfl

@[simp, grind =] theorem finSigmaPointIdxEquiv_symm_pos {n : ℕ} (j : Fin n) :
    (finSigmaPointIdxEquiv n).symm (.pos j) = ⟨j.1 + 1, by omega⟩ := rfl

@[simp, grind =] theorem finSigmaPointIdxEquiv_symm_neg {n : ℕ} (j : Fin n) :
    (finSigmaPointIdxEquiv n).symm (.neg j) = ⟨j.1 + 1 + n, by omega⟩ := rfl

@[simp, grind =] theorem finSigmaPointIdxEquiv_pos {n : ℕ} (j : Fin n) :
    finSigmaPointIdxEquiv n ⟨j.1 + 1, by omega⟩ = .pos j :=
  (finSigmaPointIdxEquiv n).apply_symm_apply (.pos j)

@[simp, grind =] theorem finSigmaPointIdxEquiv_neg {n : ℕ} (j : Fin n) :
    finSigmaPointIdxEquiv n ⟨j.1 + 1 + n, by omega⟩ = .neg j :=
  (finSigmaPointIdxEquiv n).apply_symm_apply (.neg j)

/-- Symmetric Julier–Uhlmann quadrature weights on `SigmaPointIdx ι` with scaling parameter `κ`:
`κ / (|ι| + κ)` at `center` and `1 / (2 * (|ι| + κ))` along each positive and negative branch. -/
noncomputable def ukfWeight (ι : Type*) [Fintype ι] (κ : ℝ) : SigmaPointIdx ι → ℝ
  | .center => κ / ((Fintype.card ι : ℝ) + κ)
  | .pos _ => 1 / (2 * ((Fintype.card ι : ℝ) + κ))
  | .neg _ => 1 / (2 * ((Fintype.card ι : ℝ) + κ))

/-- Definitional unfolding of `ukfWeight ι κ s`. -/
theorem ukfWeight_def (ι : Type*) [Fintype ι] (κ : ℝ) (s : SigmaPointIdx ι) :
    ukfWeight ι κ s = match s with
      | .center => κ / ((Fintype.card ι : ℝ) + κ)
      | .pos _ => 1 / (2 * ((Fintype.card ι : ℝ) + κ))
      | .neg _ => 1 / (2 * ((Fintype.card ι : ℝ) + κ)) := rfl

@[simp, grind =] theorem ukfWeight_center (ι : Type*) [Fintype ι] (κ : ℝ) :
    ukfWeight ι κ .center = κ / ((Fintype.card ι : ℝ) + κ) := rfl

@[simp, grind =] theorem ukfWeight_pos {ι : Type*} [Fintype ι] (κ : ℝ) (j : ι) :
    ukfWeight ι κ (.pos j) = 1 / (2 * ((Fintype.card ι : ℝ) + κ)) := rfl

@[simp, grind =] theorem ukfWeight_neg {ι : Type*} [Fintype ι] (κ : ℝ) (j : ι) :
    ukfWeight ι κ (.neg j) = 1 / (2 * ((Fintype.card ι : ℝ) + κ)) := rfl

/-- Whenever `(|ι| : ℝ) + κ ≠ 0`, the Julier–Uhlmann weights sum to `1`. -/
theorem sum_ukfWeight_eq_one {ι : Type*} [Fintype ι] {κ : ℝ}
    (hκ : (Fintype.card ι : ℝ) + κ ≠ 0) : ∑ s : SigmaPointIdx ι, ukfWeight ι κ s = 1 := by
  rw [sum_sigmaPointIdx]
  simp only [ukfWeight_center, ukfWeight_pos, ukfWeight_neg, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp; ring

/-- When `0 ≤ κ` and `0 < (|ι| : ℝ) + κ`, every Julier–Uhlmann weight is nonnegative. -/
theorem ukfWeight_nonneg {ι : Type*} [Fintype ι] {κ : ℝ} (hκ₀ : 0 ≤ κ)
    (hκ : 0 < (Fintype.card ι : ℝ) + κ) (s : SigmaPointIdx ι) : 0 ≤ ukfWeight ι κ s := by
  cases s <;> simp only [ukfWeight_center, ukfWeight_pos, ukfWeight_neg] <;> positivity

/-- Specialization of `ukfWeight` at `κ = 0`: the central weight vanishes and each directional
branch carries weight `1 / (2 * |ι|)`. -/
theorem ukfWeight_zero (ι : Type*) [Fintype ι] (s : SigmaPointIdx ι) :
    ukfWeight ι 0 s = match s with
      | .center => 0
      | .pos _ => 1 / (2 * (Fintype.card ι : ℝ))
      | .neg _ => 1 / (2 * (Fintype.card ι : ℝ)) := by cases s <;> simp

/-- Julier–Uhlmann sigma-point ensemble around reference state `xa` perturbed by the columns of the
spread matrix `Xa`: `xa` at `center`, `xa + Xa_{:, j}` at `pos j`, and `xa - Xa_{:, j}` at `neg j`.
-/
def ukfSigmaPoint {ι : Type*} (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) : SigmaPointIdx ι → (ι → ℝ)
  | .center => xa
  | .pos j => xa + fun i ↦ Xa i j
  | .neg j => xa - fun i ↦ Xa i j

/-- Definitional unfolding of `ukfSigmaPoint xa Xa s`. -/
theorem ukfSigmaPoint_def {ι : Type*} (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) (s : SigmaPointIdx ι) :
    ukfSigmaPoint xa Xa s = match s with
      | .center => xa
      | .pos j => xa + fun i ↦ Xa i j
      | .neg j => xa - fun i ↦ Xa i j := rfl

@[simp, grind =] theorem ukfSigmaPoint_center {ι : Type*} (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) :
    ukfSigmaPoint xa Xa .center = xa := rfl

@[simp, grind =] theorem ukfSigmaPoint_pos {ι : Type*} (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) (j : ι) :
    ukfSigmaPoint xa Xa (.pos j) = xa + fun i ↦ Xa i j := rfl

@[simp, grind =] theorem ukfSigmaPoint_neg {ι : Type*} (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) (j : ι) :
    ukfSigmaPoint xa Xa (.neg j) = xa - fun i ↦ Xa i j := rfl

section WeightedMoments
variable {σ α β γ δ : Type*} [Fintype σ]
/-- Weighted vector mean `∑ s, w s • u s` of an indexed vector ensemble `u : σ → (α → ℝ)`. -/
def weightedVecMean (w : σ → ℝ) (u : σ → (α → ℝ)) : α → ℝ := ∑ s, w s • u s

/-- Definitional unfolding of `weightedVecMean w u`. -/
theorem weightedVecMean_def (w : σ → ℝ) (u : σ → (α → ℝ)) :
    weightedVecMean w u = ∑ s, w s • u s := rfl

@[simp, grind =] theorem weightedVecMean_apply (w : σ → ℝ) (u : σ → (α → ℝ)) (i : α) :
    weightedVecMean w u i = ∑ s, w s * u s i := by simp [weightedVecMean]

/-- Weighted sample cross-covariance matrix
`∑ s, w s • vecMulVec (u s - weightedVecMean w u) (v s - weightedVecMean w v)`. -/
def weightedSampleCov (w : σ → ℝ) (u : σ → (α → ℝ)) (v : σ → (β → ℝ)) : Matrix α β ℝ :=
  ∑ s, w s • Matrix.vecMulVec (u s - weightedVecMean w u) (v s - weightedVecMean w v)

/-- Definitional unfolding of `weightedSampleCov w u v`. -/
theorem weightedSampleCov_def (w : σ → ℝ) (u : σ → (α → ℝ)) (v : σ → (β → ℝ)) :
    weightedSampleCov w u v =
      ∑ s, w s • Matrix.vecMulVec (u s - weightedVecMean w u) (v s - weightedVecMean w v) := rfl

@[simp, grind =] theorem weightedSampleCov_apply (w : σ → ℝ) (u : σ → (α → ℝ)) (v : σ → (β → ℝ))
    (i : α) (j : β) : weightedSampleCov w u v i j =
      ∑ s, w s * ((u s i - weightedVecMean w u i) * (v s j - weightedVecMean w v j)) := by
  simp [weightedSampleCov, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Transposing `weightedSampleCov w u v` swaps the two vector ensembles `u` and `v`. -/
theorem transpose_weightedSampleCov (w : σ → ℝ) (u : σ → (α → ℝ)) (v : σ → (β → ℝ)) :
    (weightedSampleCov w u v)ᵀ = weightedSampleCov w v u := by
  ext i j; simp only [Matrix.transpose_apply, weightedSampleCov_apply]
  exact Finset.sum_congr rfl fun s _ ↦ by ring

/-- The weighted self-covariance matrix `weightedSampleCov w u u` is always symmetric. -/
theorem isSymm_weightedSampleCov_self (w : σ → ℝ) (u : σ → (α → ℝ)) :
    (weightedSampleCov w u u).IsSymm := transpose_weightedSampleCov w u u

private lemma posSemidef_sum_smul_vecMulVec_self [Finite α] {w : σ → ℝ}
    (hw : ∀ s, 0 ≤ w s) (d : σ → (α → ℝ)) :
    (∑ s, w s • Matrix.vecMulVec (d s) (d s)).PosSemidef := by
  refine Finset.sum_induction _ (fun M : Matrix α α ℝ ↦ M.PosSemidef)
    (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.PosSemidef.zero fun s _ ↦ ?_
  have hcol : Matrix.vecMulVec (d s) (d s) =
      Matrix.replicateCol Unit (d s) * (Matrix.replicateCol Unit (d s))ᴴ := by
    ext i j; simp [Matrix.vecMulVec_apply, Matrix.mul_apply]
  exact (hcol ▸ Matrix.posSemidef_self_mul_conjTranspose _).smul (hw s)

/-- When all weights `w s` are nonnegative, `weightedSampleCov w u u` is positive semidefinite. -/
theorem posSemidef_weightedSampleCov_self [Finite α] {w : σ → ℝ} (hw : ∀ s, 0 ≤ w s)
    (u : σ → (α → ℝ)) : (weightedSampleCov w u u).PosSemidef :=
  posSemidef_sum_smul_vecMulVec_self hw fun s ↦ u s - weightedVecMean w u

private lemma vecMulVec_mulVec_left [Fintype α] (A : Matrix γ α ℝ) (x : α → ℝ) (y : β → ℝ) :
    Matrix.vecMulVec (A *ᵥ x) y = A * Matrix.vecMulVec x y := by
  ext i j; simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma vecMulVec_mulVec_right [Fintype β] (B : Matrix δ β ℝ) (x : α → ℝ) (y : β → ℝ) :
    Matrix.vecMulVec x (B *ᵥ y) = Matrix.vecMulVec x y * Bᵀ := by
  ext i j; simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Affine equivariance of `weightedVecMean` when the weights sum to `1`. -/
theorem weightedVecMean_affine [Fintype α] {w : σ → ℝ} (hw : ∑ s, w s = 1)
    (A : Matrix γ α ℝ) (a : γ → ℝ) (u : σ → (α → ℝ)) :
    weightedVecMean w (fun s ↦ A *ᵥ u s + a) = A *ᵥ weightedVecMean w u + a := by
  rw [weightedVecMean_def]
  simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hw, one_smul,
    ← Matrix.mulVec_smul, ← Matrix.mulVec_sum, ← weightedVecMean_def]

/-- Bilinear affine equivariance of `weightedSampleCov` when the weights sum to `1`. -/
theorem weightedSampleCov_mulVec_add [Fintype α] [Fintype β] {w : σ → ℝ}
    (hw : ∑ s, w s = 1) (A : Matrix γ α ℝ) (a : γ → ℝ) (B : Matrix δ β ℝ) (b : δ → ℝ)
    (u : σ → (α → ℝ)) (v : σ → (β → ℝ)) :
    weightedSampleCov w (fun s ↦ A *ᵥ u s + a) (fun s ↦ B *ᵥ v s + b) =
      A * weightedSampleCov w u v * Bᵀ := by
  rw [weightedSampleCov_def]; simp only [weightedVecMean_affine hw]
  have hterm (s : σ) : w s • Matrix.vecMulVec
      (A *ᵥ u s + a - (A *ᵥ weightedVecMean w u + a))
      (B *ᵥ v s + b - (B *ᵥ weightedVecMean w v + b)) =
      (A * (w s • Matrix.vecMulVec (u s - weightedVecMean w u) (v s - weightedVecMean w v))) *
        Bᵀ := by
    rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, ← Matrix.mulVec_sub,
      ← Matrix.mulVec_sub, vecMulVec_mulVec_left, vecMulVec_mulVec_right, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc]
  simp_rw [hterm]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← weightedSampleCov_def]
end WeightedMoments

section MomentMatching
variable {ι : Type*} [Fintype ι]
/-- Exact unscented mean matching: whenever `(|ι| : ℝ) + κ ≠ 0`, the weighted mean of
`ukfSigmaPoint xa Xa` under `ukfWeight ι κ` equals `xa`. -/
theorem weightedVecMean_ukfSigmaPoint {κ : ℝ} (hκ : (Fintype.card ι : ℝ) + κ ≠ 0)
    (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) :
    weightedVecMean (ukfWeight ι κ) (ukfSigmaPoint xa Xa) = xa := by
  ext i; rw [weightedVecMean_apply, sum_sigmaPointIdx]
  simp only [ukfWeight_center, ukfWeight_pos, ukfWeight_neg, ukfSigmaPoint_center,
    ukfSigmaPoint_pos, ukfSigmaPoint_neg, Pi.add_apply, Pi.sub_apply]
  rw [add_assoc, ← Finset.sum_add_distrib]
  have hpair (j : ι) :
      1 / (2 * ((Fintype.card ι : ℝ) + κ)) * (xa i + Xa i j) +
        1 / (2 * ((Fintype.card ι : ℝ) + κ)) * (xa i - Xa i j) =
      1 / ((Fintype.card ι : ℝ) + κ) * xa i := by field_simp; ring
  simp_rw [hpair]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp; ring

/-- Exact unscented covariance formula: whenever `(|ι| : ℝ) + κ ≠ 0`, the weighted sample
covariance of `ukfSigmaPoint xa Xa` under `ukfWeight ι κ` equals `((|ι| : ℝ) + κ)⁻¹ • (Xa * Xaᵀ)`.
-/
theorem weightedSampleCov_ukfSigmaPoint {κ : ℝ} (hκ : (Fintype.card ι : ℝ) + κ ≠ 0)
    (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) :
    weightedSampleCov (ukfWeight ι κ) (ukfSigmaPoint xa Xa) (ukfSigmaPoint xa Xa) =
      ((Fintype.card ι : ℝ) + κ)⁻¹ • (Xa * Xaᵀ) := by
  ext i k; rw [weightedSampleCov_apply, weightedVecMean_ukfSigmaPoint hκ, sum_sigmaPointIdx]
  simp only [ukfWeight_center, ukfWeight_pos, ukfWeight_neg, ukfSigmaPoint_center,
    ukfSigmaPoint_pos, ukfSigmaPoint_neg, Pi.add_apply, Pi.sub_apply, sub_self, mul_zero,
    zero_add, add_sub_cancel_left, sub_sub_cancel_left, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, smul_eq_mul]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; field_simp; ring

/-- Exact second-order moment matching: if `(|ι| : ℝ) + κ ≠ 0` and `Xa` is a left matrix square
root of `((|ι| : ℝ) + κ) • Pa`, then the sample covariance of `ukfSigmaPoint xa Xa` equals `Pa`. -/
theorem weightedSampleCov_ukfSigmaPoint_of_isLeftSqrt {κ : ℝ}
    (hκ : (Fintype.card ι : ℝ) + κ ≠ 0) (xa : ι → ℝ) {Xa Pa : Matrix ι ι ℝ}
    (hXa : Xa.IsLeftSqrt (((Fintype.card ι : ℝ) + κ) • Pa)) :
    weightedSampleCov (ukfWeight ι κ) (ukfSigmaPoint xa Xa) (ukfSigmaPoint xa Xa) = Pa := by
  rw [weightedSampleCov_ukfSigmaPoint hκ, Matrix.isLeftSqrt_iff.mp hXa, inv_smul_smul₀ hκ]
end MomentMatching

/-! ### Part C. Unscented Kalman filter step, Joseph residual decomposition, and Kalman bridges -/

section UKFOperators
/-- Propagated forecast sigma-point ensemble `s ↦ M (ukfSigmaPoint xa Xa s)` under a state
transition map `M : (ι → ℝ) → (ι → ℝ)`. -/
def ukfForecastPts {ι : Type*} (M : (ι → ℝ) → (ι → ℝ)) (xa : ι → ℝ) (Xa : Matrix ι ι ℝ) :
    SigmaPointIdx ι → (ι → ℝ) := fun s ↦ M (ukfSigmaPoint xa Xa s)

/-- Definitional unfolding of `ukfForecastPts M xa Xa`. -/
theorem ukfForecastPts_def {ι : Type*} (M : (ι → ℝ) → (ι → ℝ)) (xa : ι → ℝ)
    (Xa : Matrix ι ι ℝ) : ukfForecastPts M xa Xa = fun s ↦ M (ukfSigmaPoint xa Xa s) := rfl

@[simp, grind =] theorem ukfForecastPts_apply {ι : Type*} (M : (ι → ℝ) → (ι → ℝ)) (xa : ι → ℝ)
    (Xa : Matrix ι ι ℝ) (s : SigmaPointIdx ι) :
    ukfForecastPts M xa Xa s = M (ukfSigmaPoint xa Xa s) := rfl

/-- Propagated observation sigma-point ensemble `s ↦ h (xb s)` under an observation map
`h : (ι → ℝ) → (μ → ℝ)`. -/
def ukfObsPts {σ ι μ : Type*} (h : (ι → ℝ) → (μ → ℝ)) (xb : σ → (ι → ℝ)) : σ → (μ → ℝ) :=
  fun s ↦ h (xb s)

/-- Definitional unfolding of `ukfObsPts h xb`. -/
theorem ukfObsPts_def {σ ι μ : Type*} (h : (ι → ℝ) → (μ → ℝ)) (xb : σ → (ι → ℝ)) :
    ukfObsPts h xb = fun s ↦ h (xb s) := rfl

@[simp, grind =] theorem ukfObsPts_apply {σ ι μ : Type*} (h : (ι → ℝ) → (μ → ℝ))
    (xb : σ → (ι → ℝ)) (s : σ) : ukfObsPts h xb s = h (xb s) := rfl

section RawCovariances
variable {σ ι μ : Type*} [Fintype σ]
/-- Unscented predicted state covariance `P_{xx} = weightedSampleCov w xb xb + Q`. -/
def ukfPredCov (w : σ → ℝ) (xb : σ → (ι → ℝ)) (Q : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  weightedSampleCov w xb xb + Q

/-- Definitional unfolding of `ukfPredCov w xb Q`. -/
theorem ukfPredCov_def (w : σ → ℝ) (xb : σ → (ι → ℝ)) (Q : Matrix ι ι ℝ) :
    ukfPredCov w xb Q = weightedSampleCov w xb xb + Q := rfl

@[simp, grind =] theorem ukfPredCov_apply (w : σ → ℝ) (xb : σ → (ι → ℝ)) (Q : Matrix ι ι ℝ)
    (i j : ι) : ukfPredCov w xb Q i j = weightedSampleCov w xb xb i j + Q i j := rfl

/-- Unscented state–observation cross-covariance `P_{xy} = weightedSampleCov w xb yb`. -/
def ukfCrossCov (w : σ → ℝ) (xb : σ → (ι → ℝ)) (yb : σ → (μ → ℝ)) : Matrix ι μ ℝ :=
  weightedSampleCov w xb yb

/-- Definitional unfolding of `ukfCrossCov w xb yb`. -/
theorem ukfCrossCov_def (w : σ → ℝ) (xb : σ → (ι → ℝ)) (yb : σ → (μ → ℝ)) :
    ukfCrossCov w xb yb = weightedSampleCov w xb yb := rfl

@[simp, grind =] theorem ukfCrossCov_apply (w : σ → ℝ) (xb : σ → (ι → ℝ)) (yb : σ → (μ → ℝ))
    (i : ι) (j : μ) : ukfCrossCov w xb yb i j = weightedSampleCov w xb yb i j := rfl

/-- Unscented innovation covariance `P_{yy} = weightedSampleCov w yb yb + R`. -/
def ukfInnovCov (w : σ → ℝ) (yb : σ → (μ → ℝ)) (R : Matrix μ μ ℝ) : Matrix μ μ ℝ :=
  weightedSampleCov w yb yb + R

/-- Definitional unfolding of `ukfInnovCov w yb R`. -/
theorem ukfInnovCov_def (w : σ → ℝ) (yb : σ → (μ → ℝ)) (R : Matrix μ μ ℝ) :
    ukfInnovCov w yb R = weightedSampleCov w yb yb + R := rfl

@[simp, grind =] theorem ukfInnovCov_apply (w : σ → ℝ) (yb : σ → (μ → ℝ)) (R : Matrix μ μ ℝ)
    (i j : μ) : ukfInnovCov w yb R i j = weightedSampleCov w yb yb i j + R i j := rfl

/-- When `Q` is symmetric, `ukfPredCov w xb Q` is symmetric. -/
theorem isSymm_ukfPredCov (w : σ → ℝ) (xb : σ → (ι → ℝ)) {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) :
    (ukfPredCov w xb Q).IsSymm := (isSymm_weightedSampleCov_self w xb).add hQ

/-- When `R` is symmetric, `ukfInnovCov w yb R` is symmetric. -/
theorem isSymm_ukfInnovCov (w : σ → ℝ) (yb : σ → (μ → ℝ)) {R : Matrix μ μ ℝ} (hR : R.IsSymm) :
    (ukfInnovCov w yb R).IsSymm := (isSymm_weightedSampleCov_self w yb).add hR

/-- When all weights `w s` are nonnegative and `R` is positive definite, `ukfInnovCov w yb R` is
positive definite. -/
theorem posDef_ukfInnovCov [Finite μ] {w : σ → ℝ} (hw : ∀ s, 0 ≤ w s) (yb : σ → (μ → ℝ))
    {R : Matrix μ μ ℝ} (hR : R.PosDef) : (ukfInnovCov w yb R).PosDef :=
  hR.posSemidef_add (posSemidef_weightedSampleCov_self hw yb)

section ResidualExpansion
variable [Fintype μ]
private lemma vecMulVec_sub_mulVec_self (dx : ι → ℝ) (dy : μ → ℝ) (L : Matrix ι μ ℝ) :
    Matrix.vecMulVec (dx - L *ᵥ dy) (dx - L *ᵥ dy) =
      Matrix.vecMulVec dx dx - Matrix.vecMulVec dx dy * Lᵀ -
        L * Matrix.vecMulVec dy dx + (L * Matrix.vecMulVec dy dy) * Lᵀ := by
  have hsub : Matrix.vecMulVec (dx - L *ᵥ dy) (dx - L *ᵥ dy) =
      Matrix.vecMulVec dx dx - Matrix.vecMulVec dx (L *ᵥ dy) -
        Matrix.vecMulVec (L *ᵥ dy) dx + Matrix.vecMulVec (L *ᵥ dy) (L *ᵥ dy) := by
    ext i j
    simp only [Matrix.vecMulVec_apply, Pi.sub_apply, Matrix.sub_apply, Matrix.add_apply]; ring
  rw [hsub, vecMulVec_mulVec_right, vecMulVec_mulVec_left, vecMulVec_mulVec_left,
    vecMulVec_mulVec_right, ← Matrix.mul_assoc]

private lemma sum_smul_vecMulVec_ukf_residual (w : σ → ℝ) (xb : σ → (ι → ℝ))
    (yb : σ → (μ → ℝ)) (L : Matrix ι μ ℝ) :
    (∑ s, w s • Matrix.vecMulVec
      ((xb s - weightedVecMean w xb) - L *ᵥ (yb s - weightedVecMean w yb))
      ((xb s - weightedVecMean w xb) - L *ᵥ (yb s - weightedVecMean w yb))) =
      weightedSampleCov w xb xb - ukfCrossCov w xb yb * Lᵀ -
        L * (ukfCrossCov w xb yb)ᵀ + L * weightedSampleCov w yb yb * Lᵀ := by
  have hterm (s : σ) : w s • Matrix.vecMulVec
      ((xb s - weightedVecMean w xb) - L *ᵥ (yb s - weightedVecMean w yb))
      ((xb s - weightedVecMean w xb) - L *ᵥ (yb s - weightedVecMean w yb)) =
      w s • Matrix.vecMulVec (xb s - weightedVecMean w xb) (xb s - weightedVecMean w xb) -
        (w s • Matrix.vecMulVec (xb s - weightedVecMean w xb) (yb s - weightedVecMean w yb)) * Lᵀ -
        L * (w s • Matrix.vecMulVec (yb s - weightedVecMean w yb) (xb s - weightedVecMean w xb)) +
        (L * (w s • Matrix.vecMulVec (yb s - weightedVecMean w yb)
          (yb s - weightedVecMean w yb))) * Lᵀ := by
    rw [vecMulVec_sub_mulVec_self, smul_add, smul_sub, smul_sub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Matrix.sum_mul, ← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.mul_sum,
    ← weightedSampleCov_def, ← weightedSampleCov_def, ← weightedSampleCov_def,
    ← weightedSampleCov_def, ← transpose_weightedSampleCov w xb yb, ← ukfCrossCov_def w xb yb]
end ResidualExpansion
end RawCovariances

section GainAndAnalysis
variable {σ ι μ : Type*} [Fintype σ] [Fintype μ] [DecidableEq μ]
/-- Unscented Kalman filter gain `K = ukfCrossCov w xb yb * (ukfInnovCov w yb R)⁻¹`. -/
noncomputable def ukfGain (w : σ → ℝ) (xb : σ → (ι → ℝ)) (yb : σ → (μ → ℝ))
    (R : Matrix μ μ ℝ) : Matrix ι μ ℝ := ukfCrossCov w xb yb * (ukfInnovCov w yb R)⁻¹

/-- Definitional unfolding of `ukfGain w xb yb R`. -/
theorem ukfGain_def (w : σ → ℝ) (xb : σ → (ι → ℝ)) (yb : σ → (μ → ℝ)) (R : Matrix μ μ ℝ) :
    ukfGain w xb yb R = ukfCrossCov w xb yb * (ukfInnovCov w yb R)⁻¹ := rfl

@[simp, grind =] theorem ukfGain_apply (w : σ → ℝ) (xb : σ → (ι → ℝ)) (yb : σ → (μ → ℝ))
    (R : Matrix μ μ ℝ) (i : ι) (j : μ) :
    ukfGain w xb yb R i j = (ukfCrossCov w xb yb * (ukfInnovCov w yb R)⁻¹) i j := rfl

/-- Unscented Kalman analysis state update
`x⁺ = weightedVecMean w xb + ukfGain w xb yb R *ᵥ (yobs - weightedVecMean w yb)`. -/
noncomputable def ukfAnalysisState (w : σ → ℝ) (xb : σ → (ι → ℝ)) (yb : σ → (μ → ℝ))
    (R : Matrix μ μ ℝ) (yobs : μ → ℝ) : ι → ℝ :=
  weightedVecMean w xb + ukfGain w xb yb R *ᵥ (yobs - weightedVecMean w yb)

/-- Definitional unfolding of `ukfAnalysisState w xb yb R yobs`. -/
theorem ukfAnalysisState_def (w : σ → ℝ) (xb : σ → (ι → ℝ)) (yb : σ → (μ → ℝ))
    (R : Matrix μ μ ℝ) (yobs : μ → ℝ) : ukfAnalysisState w xb yb R yobs =
      weightedVecMean w xb + ukfGain w xb yb R *ᵥ (yobs - weightedVecMean w yb) := rfl

@[simp, grind =] theorem ukfAnalysisState_apply (w : σ → ℝ) (xb : σ → (ι → ℝ))
    (yb : σ → (μ → ℝ)) (R : Matrix μ μ ℝ) (yobs : μ → ℝ) (i : ι) :
    ukfAnalysisState w xb yb R yobs i =
      weightedVecMean w xb i + (ukfGain w xb yb R *ᵥ (yobs - weightedVecMean w yb)) i := rfl

/-- Unscented Kalman analysis covariance
`P⁺ = ukfPredCov w xb Q - ukfGain w xb yb R * (ukfCrossCov w xb yb)ᵀ`. -/
noncomputable def ukfAnalysisCov (w : σ → ℝ) (xb : σ → (ι → ℝ)) (yb : σ → (μ → ℝ))
    (Q : Matrix ι ι ℝ) (R : Matrix μ μ ℝ) : Matrix ι ι ℝ :=
  ukfPredCov w xb Q - ukfGain w xb yb R * (ukfCrossCov w xb yb)ᵀ

/-- Definitional unfolding of `ukfAnalysisCov w xb yb Q R`. -/
theorem ukfAnalysisCov_def (w : σ → ℝ) (xb : σ → (ι → ℝ)) (yb : σ → (μ → ℝ))
    (Q : Matrix ι ι ℝ) (R : Matrix μ μ ℝ) : ukfAnalysisCov w xb yb Q R =
      ukfPredCov w xb Q - ukfGain w xb yb R * (ukfCrossCov w xb yb)ᵀ := rfl

@[simp, grind =] theorem ukfAnalysisCov_apply (w : σ → ℝ) (xb : σ → (ι → ℝ))
    (yb : σ → (μ → ℝ)) (Q : Matrix ι ι ℝ) (R : Matrix μ μ ℝ) (i j : ι) :
    ukfAnalysisCov w xb yb Q R i j =
      ukfPredCov w xb Q i j - (ukfGain w xb yb R * (ukfCrossCov w xb yb)ᵀ) i j := rfl

/-- When all weights `w s` are nonnegative and `R` is positive definite, `ukfInnovCov w yb R` is an
invertible matrix unit. -/
theorem isUnit_ukfInnovCov {w : σ → ℝ} (hw : ∀ s, 0 ≤ w s) (yb : σ → (μ → ℝ))
    {R : Matrix μ μ ℝ} (hR : R.PosDef) : IsUnit (ukfInnovCov w yb R) :=
  (posDef_ukfInnovCov hw yb hR).isUnit

/-- Whenever `ukfInnovCov w yb R` is invertible, `ukfGain * ukfInnovCov = ukfCrossCov`. -/
theorem ukfGain_mul_ukfInnovCov (w : σ → ℝ) (xb : σ → (ι → ℝ)) (yb : σ → (μ → ℝ))
    {R : Matrix μ μ ℝ} (hS : IsUnit (ukfInnovCov w yb R)) :
    ukfGain w xb yb R * ukfInnovCov w yb R = ukfCrossCov w xb yb := by
  have hdet := (ukfInnovCov w yb R).isUnit_iff_isUnit_det.mp hS
  rw [ukfGain_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

/-- Whenever `R` is symmetric and `ukfInnovCov w yb R` is invertible,
`ukfInnovCov * ukfGainᵀ = ukfCrossCovᵀ`. -/
theorem ukfInnovCov_mul_transpose_ukfGain (w : σ → ℝ) (xb : σ → (ι → ℝ)) (yb : σ → (μ → ℝ))
    {R : Matrix μ μ ℝ} (hR : R.IsSymm) (hS : IsUnit (ukfInnovCov w yb R)) :
    ukfInnovCov w yb R * (ukfGain w xb yb R)ᵀ = (ukfCrossCov w xb yb)ᵀ := by
  have hS_symm := isSymm_ukfInnovCov w yb hR
  simpa only [Matrix.transpose_mul, hS_symm.eq] using
    congr_arg Matrix.transpose (ukfGain_mul_ukfInnovCov w xb yb hS)

/-- Symmetric Julier–Uhlmann quadratic subtraction form
`ukfAnalysisCov = ukfPredCov - ukfGain * ukfInnovCov * ukfGainᵀ` under symmetry of `R` and
invertibility of `ukfInnovCov w yb R`. -/
theorem ukfAnalysisCov_eq_sub_quad (w : σ → ℝ) (xb : σ → (ι → ℝ)) (yb : σ → (μ → ℝ))
    (Q : Matrix ι ι ℝ) {R : Matrix μ μ ℝ} (hR : R.IsSymm) (hS : IsUnit (ukfInnovCov w yb R)) :
    ukfAnalysisCov w xb yb Q R =
      ukfPredCov w xb Q - ukfGain w xb yb R * ukfInnovCov w yb R * (ukfGain w xb yb R)ᵀ := by
  rw [ukfAnalysisCov_def, ← ukfInnovCov_mul_transpose_ukfGain w xb yb hR hS, Matrix.mul_assoc]

/-- Whenever `Q` and `R` are symmetric, `ukfAnalysisCov w xb yb Q R` is symmetric. -/
theorem isSymm_ukfAnalysisCov (w : σ → ℝ) (xb : σ → (ι → ℝ)) (yb : σ → (μ → ℝ))
    {Q : Matrix ι ι ℝ} {R : Matrix μ μ ℝ} (hQ : Q.IsSymm) (hR : R.IsSymm) :
    (ukfAnalysisCov w xb yb Q R).IsSymm := by
  have hPxx := isSymm_ukfPredCov w xb hQ
  have hPyy_inv : ((ukfInnovCov w yb R)⁻¹).IsSymm := (isSymm_ukfInnovCov w yb hR).inv
  rw [ukfAnalysisCov_def, ukfGain_def, Matrix.IsSymm, Matrix.transpose_sub, hPxx.eq]; congr 1
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hPyy_inv.eq, Matrix.mul_assoc]

/-- Exact Joseph-type centered residual decomposition of `ukfAnalysisCov` under symmetry of `R`
and invertibility of `ukfInnovCov w yb R`. -/
theorem ukfAnalysisCov_eq_joseph_residual_of_isUnit (w : σ → ℝ) (xb : σ → (ι → ℝ))
    (yb : σ → (μ → ℝ)) (Q : Matrix ι ι ℝ) {R : Matrix μ μ ℝ} (hR : R.IsSymm)
    (hS : IsUnit (ukfInnovCov w yb R)) :
    ukfAnalysisCov w xb yb Q R =
      (∑ s, w s • Matrix.vecMulVec
        ((xb s - weightedVecMean w xb) - ukfGain w xb yb R *ᵥ (yb s - weightedVecMean w yb))
        ((xb s - weightedVecMean w xb) - ukfGain w xb yb R *ᵥ (yb s - weightedVecMean w yb))) +
        Q + ukfGain w xb yb R * R * (ukfGain w xb yb R)ᵀ := by
  set K := ukfGain w xb yb R
  have hKST : K * ukfInnovCov w yb R * Kᵀ = ukfCrossCov w xb yb * Kᵀ := by
    rw [ukfGain_mul_ukfInnovCov w xb yb hS]
  have hKcov : K * weightedSampleCov w yb yb * Kᵀ + K * R * Kᵀ =
      K * ukfInnovCov w yb R * Kᵀ := by rw [ukfInnovCov_def, Matrix.mul_add, Matrix.add_mul]
  rw [sum_smul_vecMulVec_ukf_residual, ukfAnalysisCov_eq_sub_quad w xb yb Q hR hS,
    ukfPredCov_def, ← ukfInnovCov_mul_transpose_ukfGain w xb yb hR hS, ← Matrix.mul_assoc]
  calc weightedSampleCov w xb xb + Q - K * ukfInnovCov w yb R * Kᵀ
    _ = weightedSampleCov w xb xb - K * ukfInnovCov w yb R * Kᵀ -
          K * ukfInnovCov w yb R * Kᵀ + (K * weightedSampleCov w yb yb * Kᵀ + K * R * Kᵀ) + Q := by
      rw [hKcov]; abel
    _ = weightedSampleCov w xb xb - ukfCrossCov w xb yb * Kᵀ - K * ukfInnovCov w yb R * Kᵀ +
          K * weightedSampleCov w yb yb * Kᵀ + Q + K * R * Kᵀ := by rw [hKST]; abel

/-- Exact Joseph-type centered residual decomposition of `ukfAnalysisCov` when all weights `w s`
are nonnegative and `R` is symmetric positive definite:
`P⁺ = ∑ s, w s • r_s r_sᵀ + Q + K R Kᵀ`, where `r_s = (xb s - x̄) - K *ᵥ (yb s - ȳ)`. -/
theorem ukfAnalysisCov_eq_joseph_residual {w : σ → ℝ} (hw : ∀ s, 0 ≤ w s) (xb : σ → (ι → ℝ))
    (yb : σ → (μ → ℝ)) (Q : Matrix ι ι ℝ) {R : Matrix μ μ ℝ} (hR : R.PosDef) :
    ukfAnalysisCov w xb yb Q R =
      (∑ s, w s • Matrix.vecMulVec
        ((xb s - weightedVecMean w xb) - ukfGain w xb yb R *ᵥ (yb s - weightedVecMean w yb))
        ((xb s - weightedVecMean w xb) - ukfGain w xb yb R *ᵥ (yb s - weightedVecMean w yb))) +
        Q + ukfGain w xb yb R * R * (ukfGain w xb yb R)ᵀ :=
  ukfAnalysisCov_eq_joseph_residual_of_isUnit w xb yb Q hR.isHermitian.isSymm
    (isUnit_ukfInnovCov hw yb hR)

/-- When all weights `w s` are nonnegative, `Q` is positive semidefinite, and `R` is positive
definite, the unscented analysis covariance `ukfAnalysisCov w xb yb Q R` is positive semidefinite.
-/
theorem posSemidef_ukfAnalysisCov [Finite ι] {w : σ → ℝ} (hw : ∀ s, 0 ≤ w s)
    (xb : σ → (ι → ℝ)) (yb : σ → (μ → ℝ)) {Q : Matrix ι ι ℝ} {R : Matrix μ μ ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) : (ukfAnalysisCov w xb yb Q R).PosSemidef := by
  rw [ukfAnalysisCov_eq_joseph_residual hw xb yb Q hR]
  have hres := posSemidef_sum_smul_vecMulVec_self hw fun s ↦
    (xb s - weightedVecMean w xb) - ukfGain w xb yb R *ᵥ (yb s - weightedVecMean w yb)
  have hKRK : (ukfGain w xb yb R * R * (ukfGain w xb yb R)ᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hR.posSemidef.mul_mul_conjTranspose_same (ukfGain w xb yb R)
  exact (hres.add hQ).add hKRK

/-- When all weights `w s` are nonnegative and both `Q` and `R` are positive definite, the
unscented analysis covariance `ukfAnalysisCov w xb yb Q R` is strictly positive definite. -/
theorem posDef_ukfAnalysisCov [Finite ι] {w : σ → ℝ} (hw : ∀ s, 0 ≤ w s)
    (xb : σ → (ι → ℝ)) (yb : σ → (μ → ℝ)) {Q : Matrix ι ι ℝ} {R : Matrix μ μ ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) : (ukfAnalysisCov w xb yb Q R).PosDef := by
  rw [ukfAnalysisCov_eq_joseph_residual hw xb yb Q hR]
  set Sres := ∑ s, w s • Matrix.vecMulVec
    ((xb s - weightedVecMean w xb) - ukfGain w xb yb R *ᵥ (yb s - weightedVecMean w yb))
    ((xb s - weightedVecMean w xb) - ukfGain w xb yb R *ᵥ (yb s - weightedVecMean w yb))
  have hres : Sres.PosSemidef := posSemidef_sum_smul_vecMulVec_self hw _
  have hKRK : (ukfGain w xb yb R * R * (ukfGain w xb yb R)ᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hR.posSemidef.mul_mul_conjTranspose_same (ukfGain w xb yb R)
  have hrearr : Sres + Q + ukfGain w xb yb R * R * (ukfGain w xb yb R)ᵀ =
      Q + (Sres + ukfGain w xb yb R * R * (ukfGain w xb yb R)ᵀ) := by abel
  rw [hrearr]; exact hQ.add_posSemidef (hres.add hKRK)
end GainAndAnalysis
end UKFOperators

/-! ### Affine/linear Kalman filter bridges -/

section AffineKalmanBridges
variable {ι μ : Type*} [Fintype ι]
private lemma isSymm_of_isLeftSqrt_smul {κ : ℝ} (hκ : (Fintype.card ι : ℝ) + κ ≠ 0)
    {X P : Matrix ι ι ℝ} (hX : X.IsLeftSqrt (((Fintype.card ι : ℝ) + κ) • P)) : P.IsSymm := by
  rw [← inv_smul_smul₀ hκ P]; exact hX.isSymm.smul _

private lemma weightedSampleCov_right_affine {σ : Type*} [Fintype σ] {w : σ → ℝ}
    (hw : ∑ s, w s = 1) (C : Matrix μ ι ℝ) (c : μ → ℝ) (u : σ → (ι → ℝ)) :
    weightedSampleCov w u (fun s ↦ C *ᵥ u s + c) = weightedSampleCov w u u * Cᵀ := by
  classical
  have hid : u = fun s ↦ (1 : Matrix ι ι ℝ) *ᵥ u s + 0 := by ext s i; simp
  conv_lhs => arg 2; rw [hid]
  rw [weightedSampleCov_mulVec_add hw (1 : Matrix ι ι ℝ) 0 C c u u, Matrix.one_mul]
section ForecastOnly
variable {κ : ℝ} (hκ : (Fintype.card ι : ℝ) + κ ≠ 0) (F : Matrix ι ι ℝ) (d xa : ι → ℝ)
include hκ
/-- Single-pass affine UKF forecast mean: `weightedVecMean w (ukfForecastPts M xa Xa) = F *ᵥ xa + d`
for `M(x) = F *ᵥ x + d` when `(|ι| : ℝ) + κ ≠ 0`. -/
theorem weightedVecMean_ukfForecastPts_affine (Xa : Matrix ι ι ℝ) :
    weightedVecMean (ukfWeight ι κ) (ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa) = F *ᵥ xa + d := by
  rw [ukfForecastPts_def, weightedVecMean_affine (sum_ukfWeight_eq_one hκ),
    weightedVecMean_ukfSigmaPoint hκ]

/-- Single-pass affine UKF predicted covariance: `ukfPredCov = F * Pa * Fᵀ + Q`. -/
theorem ukfPredCov_affine {Xa Pa : Matrix ι ι ℝ}
    (hXa : Xa.IsLeftSqrt (((Fintype.card ι : ℝ) + κ) • Pa)) (Q : Matrix ι ι ℝ) :
    ukfPredCov (ukfWeight ι κ) (ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa) Q =
      F * Pa * Fᵀ + Q := by
  rw [ukfPredCov_def, ukfForecastPts_def, weightedSampleCov_mulVec_add (sum_ukfWeight_eq_one hκ),
    weightedSampleCov_ukfSigmaPoint_of_isLeftSqrt hκ xa hXa]

/-- Two-stage redrawn affine UKF forecast mean equals `F *ᵥ xa + d`. -/
theorem weightedVecMean_ukfRedrawn_affine (Xa Xpred : Matrix ι ι ℝ) :
    weightedVecMean (ukfWeight ι κ)
        (ukfSigmaPoint
          (weightedVecMean (ukfWeight ι κ) (ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa)) Xpred) =
      F *ᵥ xa + d := by
  rw [weightedVecMean_ukfSigmaPoint hκ, weightedVecMean_ukfForecastPts_affine hκ]
end ForecastOnly
section ObsBridges
variable {κ : ℝ} (hκ : (Fintype.card ι : ℝ) + κ ≠ 0) (F : Matrix ι ι ℝ) (d : ι → ℝ)
  (C : Matrix μ ι ℝ) (c : μ → ℝ) (xa : ι → ℝ)
include hκ
/-- Single-pass affine UKF observation mean equals `C *ᵥ (F *ᵥ xa + d) + c`. -/
theorem weightedVecMean_ukfObsPts_affine (Xa : Matrix ι ι ℝ) :
    weightedVecMean (ukfWeight ι κ)
        (ukfObsPts (fun x ↦ C *ᵥ x + c) (ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa)) =
      C *ᵥ (F *ᵥ xa + d) + c := by
  rw [ukfObsPts_def, weightedVecMean_affine (sum_ukfWeight_eq_one hκ),
    weightedVecMean_ukfForecastPts_affine hκ]

/-- Two-stage redrawn affine UKF observation mean equals `C *ᵥ (F *ᵥ xa + d) + c`. -/
theorem weightedVecMean_ukfObsPts_redrawn_affine (Xa Xpred : Matrix ι ι ℝ) :
    weightedVecMean (ukfWeight ι κ)
        (ukfObsPts (fun x ↦ C *ᵥ x + c)
          (ukfSigmaPoint
            (weightedVecMean (ukfWeight ι κ) (ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa)) Xpred)) =
      C *ᵥ (F *ᵥ xa + d) + c := by
  rw [ukfObsPts_def, weightedVecMean_affine (sum_ukfWeight_eq_one hκ),
    weightedVecMean_ukfRedrawn_affine hκ]

section SinglePassCov
variable {Xa Pa : Matrix ι ι ℝ} (hXa : Xa.IsLeftSqrt (((Fintype.card ι : ℝ) + κ) • Pa))
include hXa
/-- Single-pass affine UKF cross-covariance: `ukfCrossCov = (F * Pa * Fᵀ) * Cᵀ`. -/
theorem ukfCrossCov_affine :
    ukfCrossCov (ukfWeight ι κ) (ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa)
        (ukfObsPts (fun x ↦ C *ᵥ x + c) (ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa)) =
      (F * Pa * Fᵀ) * Cᵀ := by
  rw [ukfCrossCov_def, ukfObsPts_def, weightedSampleCov_right_affine (sum_ukfWeight_eq_one hκ),
    ukfForecastPts_def, weightedSampleCov_mulVec_add (sum_ukfWeight_eq_one hκ),
    weightedSampleCov_ukfSigmaPoint_of_isLeftSqrt hκ xa hXa]

/-- Single-pass affine UKF innovation covariance equals `kalmanInnovCov C R (F * Pa * Fᵀ)`. -/
theorem ukfInnovCov_affine (R : Matrix μ μ ℝ) :
    ukfInnovCov (ukfWeight ι κ)
        (ukfObsPts (fun x ↦ C *ᵥ x + c) (ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa)) R =
      kalmanInnovCov C R (F * Pa * Fᵀ) := by
  rw [ukfInnovCov_def, ukfObsPts_def, weightedSampleCov_mulVec_add (sum_ukfWeight_eq_one hκ),
    ukfForecastPts_def, weightedSampleCov_mulVec_add (sum_ukfWeight_eq_one hκ),
    weightedSampleCov_ukfSigmaPoint_of_isLeftSqrt hκ xa hXa, kalmanInnovCov_def]
end SinglePassCov

section RedrawnCov
variable {Xa Pa Q Xpred : Matrix ι ι ℝ} (hXa : Xa.IsLeftSqrt (((Fintype.card ι : ℝ) + κ) • Pa))
  (hXpred : Xpred.IsLeftSqrt (((Fintype.card ι : ℝ) + κ) •
    ukfPredCov (ukfWeight ι κ) (ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa) Q))
include hXa hXpred
/-- Two-stage redrawn affine UKF cross-covariance equals `(F * Pa * Fᵀ + Q) * Cᵀ`. -/
theorem ukfCrossCov_redrawn_affine :
    let w := ukfWeight ι κ; let xb := ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa
    let xbPred := ukfSigmaPoint (weightedVecMean w xb) Xpred
    ukfCrossCov w xbPred (ukfObsPts (fun x ↦ C *ᵥ x + c) xbPred) = (F * Pa * Fᵀ + Q) * Cᵀ := by
  dsimp only
  rw [ukfCrossCov_def, ukfObsPts_def, weightedSampleCov_right_affine (sum_ukfWeight_eq_one hκ),
    weightedSampleCov_ukfSigmaPoint_of_isLeftSqrt hκ _ hXpred, ukfPredCov_affine hκ F d xa hXa Q]

/-- Two-stage redrawn affine UKF innovation covariance equals
`kalmanInnovCov C R (F * Pa * Fᵀ + Q)`. -/
theorem ukfInnovCov_redrawn_affine (R : Matrix μ μ ℝ) :
    let w := ukfWeight ι κ; let xb := ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa
    let xbPred := ukfSigmaPoint (weightedVecMean w xb) Xpred
    ukfInnovCov w (ukfObsPts (fun x ↦ C *ᵥ x + c) xbPred) R =
      kalmanInnovCov C R (F * Pa * Fᵀ + Q) := by
  dsimp only
  rw [ukfInnovCov_def, ukfObsPts_def, weightedSampleCov_mulVec_add (sum_ukfWeight_eq_one hκ),
    weightedSampleCov_ukfSigmaPoint_of_isLeftSqrt hκ _ hXpred,
    ukfPredCov_affine hκ F d xa hXa Q, kalmanInnovCov_def]
end RedrawnCov
end ObsBridges

section GainAndUpdateBridges
variable [Fintype μ] [DecidableEq μ] {κ : ℝ} (hκ : (Fintype.card ι : ℝ) + κ ≠ 0)
  (F : Matrix ι ι ℝ) (d : ι → ℝ) (C : Matrix μ ι ℝ) (c : μ → ℝ) (xa : ι → ℝ)
include hκ

section SinglePassUpdate
variable {Xa Pa : Matrix ι ι ℝ} (hXa : Xa.IsLeftSqrt (((Fintype.card ι : ℝ) + κ) • Pa))
include hXa
/-- Single-pass affine UKF gain equals `kalmanFilterGain C R (F * Pa * Fᵀ)`. -/
theorem ukfGain_affine (R : Matrix μ μ ℝ) :
    ukfGain (ukfWeight ι κ) (ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa)
        (ukfObsPts (fun x ↦ C *ᵥ x + c) (ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa)) R =
      kalmanFilterGain C R (F * Pa * Fᵀ) := by
  rw [ukfGain_def, ukfCrossCov_affine hκ F d C c xa hXa,
    ukfInnovCov_affine hκ F d C c xa hXa R, kalmanFilterGain_eq_mul_inv_kalmanInnovCov]

/-- Single-pass affine UKF analysis state reduces to the linear Kalman measurement update for prior
covariance `F * Pa * Fᵀ`. -/
theorem ukfAnalysisState_affine (R : Matrix μ μ ℝ) (yobs : μ → ℝ) :
    ukfAnalysisState (ukfWeight ι κ) (ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa)
        (ukfObsPts (fun x ↦ C *ᵥ x + c) (ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa)) R yobs =
      (F *ᵥ xa + d) +
        kalmanFilterGain C R (F * Pa * Fᵀ) *ᵥ (yobs - (C *ᵥ (F *ᵥ xa + d) + c)) := by
  rw [ukfAnalysisState_def, weightedVecMean_ukfForecastPts_affine hκ,
    weightedVecMean_ukfObsPts_affine hκ, ukfGain_affine hκ F d C c xa hXa R]
end SinglePassUpdate

section RedrawnUpdate
variable {Xa Pa Q Xpred : Matrix ι ι ℝ} (hXa : Xa.IsLeftSqrt (((Fintype.card ι : ℝ) + κ) • Pa))
  (hXpred : Xpred.IsLeftSqrt (((Fintype.card ι : ℝ) + κ) •
    ukfPredCov (ukfWeight ι κ) (ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa) Q))
include hXa hXpred
/-- Two-stage redrawn affine UKF gain equals `kalmanFilterGain C R (F * Pa * Fᵀ + Q)`. -/
theorem ukfGain_redrawn_affine (R : Matrix μ μ ℝ) :
    let w := ukfWeight ι κ; let xb := ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa
    let xbPred := ukfSigmaPoint (weightedVecMean w xb) Xpred
    ukfGain w xbPred (ukfObsPts (fun x ↦ C *ᵥ x + c) xbPred) R =
      kalmanFilterGain C R (F * Pa * Fᵀ + Q) := by
  dsimp only
  rw [ukfGain_def, ukfCrossCov_redrawn_affine hκ F d C c xa hXa hXpred,
    ukfInnovCov_redrawn_affine hκ F d C c xa hXa hXpred R,
    kalmanFilterGain_eq_mul_inv_kalmanInnovCov]

/-- Two-stage redrawn affine UKF analysis state recovers the exact two-stage linear Kalman state
update for predicted covariance `F * Pa * Fᵀ + Q`. -/
theorem ukfAnalysisState_redrawn_affine (R : Matrix μ μ ℝ) (yobs : μ → ℝ) :
    let w := ukfWeight ι κ; let xb := ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa
    let xbPred := ukfSigmaPoint (weightedVecMean w xb) Xpred
    ukfAnalysisState w xbPred (ukfObsPts (fun x ↦ C *ᵥ x + c) xbPred) R yobs =
      (F *ᵥ xa + d) +
        kalmanFilterGain C R (F * Pa * Fᵀ + Q) *ᵥ (yobs - (C *ᵥ (F *ᵥ xa + d) + c)) := by
  dsimp only
  rw [ukfAnalysisState_def, weightedVecMean_ukfRedrawn_affine hκ,
    weightedVecMean_ukfObsPts_redrawn_affine hκ, ukfGain_redrawn_affine hκ F d C c xa hXa hXpred R]
end RedrawnUpdate
end GainAndUpdateBridges

section AnalysisCovBridges
variable [DecidableEq ι] [Fintype μ] [DecidableEq μ] {κ : ℝ} (hκ : (Fintype.card ι : ℝ) + κ ≠ 0)
  (F : Matrix ι ι ℝ) (d : ι → ℝ) (C : Matrix μ ι ℝ) (c : μ → ℝ) (xa : ι → ℝ)
include hκ
/-- Single-pass affine UKF analysis covariance equals `kalmanMeasUpdateCov C R (F * Pa * Fᵀ) + Q`.
-/
theorem ukfAnalysisCov_affine {Xa Pa : Matrix ι ι ℝ}
    (hXa : Xa.IsLeftSqrt (((Fintype.card ι : ℝ) + κ) • Pa)) (Q : Matrix ι ι ℝ)
    (R : Matrix μ μ ℝ) :
    ukfAnalysisCov (ukfWeight ι κ) (ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa)
        (ukfObsPts (fun x ↦ C *ᵥ x + c) (ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa)) Q R =
      kalmanMeasUpdateCov C R (F * Pa * Fᵀ) + Q := by
  have hPa_symm : Pa.IsSymm := isSymm_of_isLeftSqrt_smul hκ hXa
  have hFPF_symm : (F * Pa * Fᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hPa_symm.eq, Matrix.mul_assoc]
  rw [ukfAnalysisCov_def, ukfPredCov_affine hκ F d xa hXa Q,
    ukfGain_affine hκ F d C c xa hXa R, ukfCrossCov_affine hκ F d C c xa hXa,
    Matrix.transpose_mul, Matrix.transpose_transpose, hFPF_symm.eq, ← Matrix.mul_assoc,
    kalmanMeasUpdateCov_eq_sub]; abel

/-- Two-stage redrawn affine UKF analysis covariance recovers the exact two-stage linear Kalman
measurement-updated covariance `kalmanMeasUpdateCov C R (F * Pa * Fᵀ + Q)`. -/
theorem ukfAnalysisCov_redrawn_affine {Xa Pa Q Xpred : Matrix ι ι ℝ}
    (hXa : Xa.IsLeftSqrt (((Fintype.card ι : ℝ) + κ) • Pa))
    (hXpred : Xpred.IsLeftSqrt (((Fintype.card ι : ℝ) + κ) •
      ukfPredCov (ukfWeight ι κ) (ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa) Q))
    (R : Matrix μ μ ℝ) :
    let w := ukfWeight ι κ; let xb := ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa
    let xbPred := ukfSigmaPoint (weightedVecMean w xb) Xpred
    ukfAnalysisCov w xbPred (ukfObsPts (fun x ↦ C *ᵥ x + c) xbPred) 0 R =
      kalmanMeasUpdateCov C R (F * Pa * Fᵀ + Q) := by
  dsimp only
  have hPpred_eq : ukfPredCov (ukfWeight ι κ) (ukfForecastPts (fun x ↦ F *ᵥ x + d) xa Xa) Q =
      F * Pa * Fᵀ + Q := ukfPredCov_affine hκ F d xa hXa Q
  have hPpred_symm : (F * Pa * Fᵀ + Q).IsSymm := by
    rw [← hPpred_eq]; exact isSymm_of_isLeftSqrt_smul hκ hXpred
  rw [ukfAnalysisCov_def, ukfPredCov_def, add_zero,
    weightedSampleCov_ukfSigmaPoint_of_isLeftSqrt hκ _ hXpred, hPpred_eq,
    ukfGain_redrawn_affine hκ F d C c xa hXa hXpred R,
    ukfCrossCov_redrawn_affine hκ F d C c xa hXa hXpred,
    Matrix.transpose_mul, Matrix.transpose_transpose, hPpred_symm.eq,
    ← Matrix.mul_assoc, kalmanMeasUpdateCov_eq_sub]
end AnalysisCovBridges
end AffineKalmanBridges

/-! ### Coupled two-state nonlinear UKF benchmark on `Fin 2` -/

/-- Non-degenerate coupled two-state nonlinear UKF benchmark on `Fin 2`: there exist a prior state
`xa`, a non-diagonal positive-definite prior covariance `Pa` (`Pa 0 1 ≠ 0`), positive-definite
process and observation noise covariances `Q` and `R`, a positive scaling parameter `κ > 0`, and
genuinely nonlinear dynamics and observation maps `M, h : (Fin 2 → ℝ) → (Fin 2 → ℝ)` such that the
scaled Cholesky spread `Xa = √(2 + κ) • choleskyFactor hPa` matches `xa` and `Pa` exactly, the
unscented forecast mean strictly differs from the plug-in EKF point forecast `M xa`, and both the
innovation covariance and analysis covariance are strictly positive definite. -/
theorem exists_nonlinear_ukf_benchmark_fin_two :
    ∃ (xa : Fin 2 → ℝ) (Pa : Matrix (Fin 2) (Fin 2) ℝ) (hPa : Pa.PosDef)
      (Q R : Matrix (Fin 2) (Fin 2) ℝ) (κ : ℝ) (M h : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
      0 < κ ∧ Pa 0 1 ≠ 0 ∧ Q.PosDef ∧ R.PosDef ∧
      (let c := (Fintype.card (Fin 2) : ℝ) + κ; let Xa := Real.sqrt c • Matrix.choleskyFactor hPa
       let w := ukfWeight (Fin 2) κ; let xb := ukfForecastPts M xa Xa; let yb := ukfObsPts h xb
       Xa.IsLeftSqrt (c • Pa) ∧ weightedVecMean w (ukfSigmaPoint xa Xa) = xa ∧
       weightedSampleCov w (ukfSigmaPoint xa Xa) (ukfSigmaPoint xa Xa) = Pa ∧
       weightedVecMean w xb ≠ M xa ∧ (ukfInnovCov w yb R).PosDef ∧
       (ukfAnalysisCov w xb yb Q R).PosDef) := by
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 1]]
  let Pa : Matrix (Fin 2) (Fin 2) ℝ := L * Lᵀ
  have hL_tri : L.IsLowerTriangular := by
    intro i j hij; change i < j at hij; fin_cases i <;> fin_cases j <;> simp [L] at hij ⊢
  have hL_pos : ∀ i : Fin 2, 0 < L i i := by intro i; fin_cases i <;> norm_num [L]
  have hL_det : L.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hL_pos i).ne'
  have hL_inj : Function.Injective L.vecMul :=
    Matrix.vecMul_injective_of_isUnit (L.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hL_det))
  have hPa : Pa.PosDef := by
    simpa [Pa, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.mul_conjTranspose_self L hL_inj
  have hChol : Matrix.choleskyFactor hPa = L :=
    ((Matrix.eq_choleskyFactor_iff hPa).mpr ⟨hL_tri, hL_pos, rfl⟩).symm
  have hPa01 : Pa 0 1 ≠ 0 := by
    rw [show Pa 0 1 = ∑ k : Fin 2, L 0 k * L 1 k from Matrix.mul_apply]
    norm_num [L, Fin.sum_univ_two]
  let xa : Fin 2 → ℝ := ![1, 0]
  let M : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![x 0 + x 1 ^ 2, x 0 * x 1 + x 1]
  let h : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![x 0 ^ 2, x 1]
  refine ⟨xa, Pa, hPa, 1, 1, 2, M, h, by norm_num, hPa01, Matrix.PosDef.one, Matrix.PosDef.one, ?_⟩
  dsimp only
  have hc_pos : 0 < (Fintype.card (Fin 2) : ℝ) + 2 := by simp
  have hXa : (Real.sqrt ((Fintype.card (Fin 2) : ℝ) + 2) • Matrix.choleskyFactor hPa).IsLeftSqrt
      (((Fintype.card (Fin 2) : ℝ) + 2) • Pa) :=
    Matrix.isLeftSqrt_smul hc_pos.le (Matrix.isLeftSqrt_choleskyFactor hPa)
  have hw_nonneg : ∀ s, 0 ≤ ukfWeight (Fin 2) 2 s := ukfWeight_nonneg (by norm_num) hc_pos
  refine ⟨hXa, weightedVecMean_ukfSigmaPoint hc_pos.ne' _ _,
    weightedSampleCov_ukfSigmaPoint_of_isLeftSqrt hc_pos.ne' _ hXa, ?_,
    posDef_ukfInnovCov hw_nonneg _ Matrix.PosDef.one,
    posDef_ukfAnalysisCov hw_nonneg _ _ Matrix.PosDef.one Matrix.PosDef.one⟩
  intro heq; have heq0 := congr_fun heq 0
  have hsqrt : Real.sqrt ((Fintype.card (Fin 2) : ℝ) + 2) = 2 := by
    rw [show (Fintype.card (Fin 2) : ℝ) + 2 = 2 ^ 2 by norm_num [Fintype.card_fin],
      Real.sqrt_sq (by norm_num)]
  rw [weightedVecMean_apply, sum_sigmaPointIdx, hsqrt, hChol] at heq0
  norm_num [Fin.sum_univ_two, xa, L, M] at heq0
end ProbabilityTheory
