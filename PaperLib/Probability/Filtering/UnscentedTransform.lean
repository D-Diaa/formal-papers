module

public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Scaled Unscented Transform and Sigma-Point Moment Propagation

Julier and Uhlmann's scaled unscented transform (UT) propagates a mean vector `m : ι → ℝ` and
square-root covariance factor `L : Matrix ι ι ℝ` (`L * Lᵀ = P`) through an arbitrary map
`f : (ι → ℝ) → (κ → ℝ)` via `(2 * Fintype.card ι + 1)` symmetric sigma points indexed by
`UTIdx ι = Option (ι ⊕ ι)`. This module develops:

1. **Scaled unscented parameters and weights**: composite shift `utLambda`, radial spread
   `utSpread`, central weights `utMeanWeight0` and `utCovWeight0`, off-center weight
   `utSideWeight`, positivity criteria, and the `α = 1 / 1000, κ = 3 - M` specialization.
2. **Sigma-point indexing, points, and column matrices**: `UTIdx`, explicit `Fin (2 * M + 1)`
   bijection `utIdxFinEquiv`, indexed weights `utMeanWeight` and `utCovWeight`, sigma points
   `utSigmaPoint` and `utSigmaPointFin`, and directional matrices `utPosMatrix` and `utNegMatrix`
   with outer-product decompositions `utPosMatrix_eq_sum_vecMulVec` and
   `utNegMatrix_eq_sum_vecMulVec`.
3. **Propagated moments, affine exactness, and Gaussian bridges**: `utMean` and `utCov`, three-part
   and `Fin (2 * M + 1)` sum decompositions, weight-sum identities, exactness on `id` and all
   affine maps `x ↦ B *ᵥ x + d`, symmetry and positive semidefiniteness under `0 ≤ utCovWeight0`
   and `0 ≤ card + lam`, and bridges to `TauCeti.cholesky`, `CFC.sqrt`, and affine pushforwards of
   `ProbabilityTheory.multivariateGaussian` (`TauCeti.covMatrix`).
4. **Block-diagonal square-root localization and sharpness witnesses**: transpose-product and
   `PosSemidef`/`PosDef` characterizations for `Matrix.blockDiagonal'`, single-block sigma-point
   localization (`utSigmaPoint_blockDiagonal'_inl_ne`, `utSigmaPoint_blockDiagonal'_inr_ne`), a
   nonlinear positive-definite `Fin 2` witness, and a sharpness counterexample when
   `utCovWeight0 < 0`.

## Main declarations

- `ProbabilityTheory.utLambda`, `ProbabilityTheory.utSpread`, `ProbabilityTheory.utMeanWeight0`,
  `ProbabilityTheory.utCovWeight0`, `ProbabilityTheory.utSideWeight`: scaled UT parameters and
  scalar weights.
- `ProbabilityTheory.UTIdx`, `ProbabilityTheory.utIdxFinEquiv`,
  `ProbabilityTheory.utMeanWeight`, `ProbabilityTheory.utCovWeight`,
  `ProbabilityTheory.utSigmaPoint`, `ProbabilityTheory.utSigmaPointFin`,
  `ProbabilityTheory.utPosMatrix`, `ProbabilityTheory.utNegMatrix`: sigma-point index set,
  `Fin (2 * M + 1)` equivalence, weights, sigma points, and positive/negative column matrices.
- `ProbabilityTheory.utMean`, `ProbabilityTheory.utCov`,
  `ProbabilityTheory.utMean_eq_three_parts`, `ProbabilityTheory.utCov_eq_three_parts`,
  `ProbabilityTheory.utMean_id`, `ProbabilityTheory.utCov_id`,
  `ProbabilityTheory.utMean_affine`, `ProbabilityTheory.utCov_affine`,
  `ProbabilityTheory.isSymm_utCov`, `ProbabilityTheory.posSemidef_utCov`: propagated unscented
  moments, exactness on affine maps, symmetry, and positive semidefiniteness.
- `ProbabilityTheory.toLp_utMean_affine_eq_integral_map_multivariateGaussian`,
  `ProbabilityTheory.utCov_cfcSqrt_affine_eq_covMatrix_map_multivariateGaussian`,
  `ProbabilityTheory.utCov_cholesky_affine_eq_covMatrix_map_multivariateGaussian`: bridges to
  `CFC.sqrt`, `TauCeti.cholesky`, Bochner expectation, and `TauCeti.covMatrix` of affine
  Gaussian pushforwards.
- `ProbabilityTheory.utBlockDiagonal_mul_transpose`,
  `ProbabilityTheory.posSemidef_utBlockDiagonal_iff`,
  `ProbabilityTheory.posDef_utBlockDiagonal_iff`,
  `ProbabilityTheory.utSigmaPoint_blockDiagonal'_inl_ne`,
  `ProbabilityTheory.utSigmaPoint_blockDiagonal'_inr_ne`,
  `ProbabilityTheory.exists_not_posSemidef_utCov_of_neg_weight0`,
  `ProbabilityTheory.exists_posDef_utCov_fin_two`: block-diagonal square-root localization and
  nontrivial positive/negative witnesses.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped Matrix MatrixOrder

namespace ProbabilityTheory

/-! ### 1. Scaled unscented parameters and scalar weights -/

section Parameters

/-- Scaled unscented composite shift parameter `λ = α² (M + κ) - M`. -/
def utLambda (M : ℕ) (α κ : ℝ) : ℝ := α ^ 2 * ((M : ℝ) + κ) - (M : ℝ)

lemma utLambda_def (M : ℕ) (α κ : ℝ) : utLambda M α κ = α ^ 2 * ((M : ℝ) + κ) - (M : ℝ) := rfl

/-- Scaled unscented radial spread `M + λ(M, α, κ)`. -/
def utSpread (M : ℕ) (α κ : ℝ) : ℝ := (M : ℝ) + utLambda M α κ

lemma utSpread_def (M : ℕ) (α κ : ℝ) : utSpread M α κ = (M : ℝ) + utLambda M α κ := rfl

/-- The radial spread `utSpread M α κ` simplifies to `α² (M + κ)`. -/
@[simp, grind =]
theorem utSpread_eq_mul (M : ℕ) (α κ : ℝ) : utSpread M α κ = α ^ 2 * ((M : ℝ) + κ) := by
  rw [utSpread_def, utLambda_def]; ring

/-- Adding `M` to `utLambda M α κ` yields `α² (M + κ)`. -/
theorem add_utLambda_eq_mul (M : ℕ) (α κ : ℝ) :
    (M : ℝ) + utLambda M α κ = α ^ 2 * ((M : ℝ) + κ) :=
  utSpread_eq_mul M α κ

/-- For `α ≠ 0` and `0 < M + κ`, the unscented spread `utSpread M α κ` is strictly positive. -/
theorem utSpread_pos {M : ℕ} {α κ : ℝ} (hα : α ≠ 0) (hMκ : 0 < (M : ℝ) + κ) :
    0 < utSpread M α κ := by
  rw [utSpread_eq_mul]; exact mul_pos (sq_pos_of_ne_zero hα) hMκ

/-- For `0 ≤ M + κ`, the unscented spread `utSpread M α κ` is nonnegative. -/
theorem utSpread_nonneg {M : ℕ} {α κ : ℝ} (hMκ : 0 ≤ (M : ℝ) + κ) : 0 ≤ utSpread M α κ := by
  rw [utSpread_eq_mul]; exact mul_nonneg (sq_nonneg α) hMκ

/-- At the standard scaled-UT specialization `α = 1 / 1000` and `κ = 3 - M`, the spread equals
`3 / 1000000` independently of the state dimension `M`. -/
theorem utSpread_default_eq (M : ℕ) : utSpread M (1 / 1000) (3 - (M : ℝ)) = 3 / 1000000 := by
  rw [utSpread_eq_mul]; ring

/-- Positivity of `utSpread M (1 / 1000) (3 - M)` for every dimension `M : ℕ`. -/
theorem utSpread_default_pos (M : ℕ) : 0 < utSpread M (1 / 1000) (3 - (M : ℝ)) := by
  rw [utSpread_default_eq]; norm_num

/-- Central mean quadrature weight `w₀⁽ᵐ⁾ = λ / (M + λ)`. -/
noncomputable def utMeanWeight0 (M : ℕ) (lam : ℝ) : ℝ := lam / ((M : ℝ) + lam)

lemma utMeanWeight0_def (M : ℕ) (lam : ℝ) : utMeanWeight0 M lam = lam / ((M : ℝ) + lam) := rfl

@[simp, grind =]
theorem utMeanWeight0_zero (M : ℕ) : utMeanWeight0 M 0 = 0 := by simp [utMeanWeight0_def]

/-- Central covariance quadrature weight `w₀⁽ᶜ⁾ = w₀⁽ᵐ⁾ + (1 - α² + β)`. -/
noncomputable def utCovWeight0 (M : ℕ) (lam α β : ℝ) : ℝ := utMeanWeight0 M lam + (1 - α ^ 2 + β)

lemma utCovWeight0_def (M : ℕ) (lam α β : ℝ) :
    utCovWeight0 M lam α β = utMeanWeight0 M lam + (1 - α ^ 2 + β) := rfl

/-- Off-center symmetric quadrature weight `wₛ = 1 / (2 (M + λ))`. -/
noncomputable def utSideWeight (M : ℕ) (lam : ℝ) : ℝ := 1 / (2 * ((M : ℝ) + lam))

lemma utSideWeight_def (M : ℕ) (lam : ℝ) : utSideWeight M lam = 1 / (2 * ((M : ℝ) + lam)) := rfl

/-- Strict positivity of `utSideWeight M lam` when `0 < M + lam`. -/
theorem utSideWeight_pos {M : ℕ} {lam : ℝ} (h : 0 < (M : ℝ) + lam) : 0 < utSideWeight M lam := by
  rw [utSideWeight_def]; positivity

/-- Nonnegativity of `utSideWeight M lam` when `0 ≤ M + lam` (including `0` at `M + lam = 0`). -/
theorem utSideWeight_nonneg {M : ℕ} {lam : ℝ} (h : 0 ≤ (M : ℝ) + lam) :
    0 ≤ utSideWeight M lam := by
  rw [utSideWeight_def]; positivity

end Parameters

/-! ### 2. Sigma-point indexing, points, and directional sigma-point matrices -/

section SigmaPoints

/-- Sigma-point index type `Option (ι ⊕ ι)`: `none` is the central node, `some (Sum.inl i)` is the
positive `+i` node, and `some (Sum.inr i)` is the negative `-i` node. -/
abbrev UTIdx (ι : Type*) : Type _ := Option (ι ⊕ ι)

/-- Cardinality of `UTIdx ι` is `2 * Fintype.card ι + 1`. -/
theorem card_utIdx (ι : Type*) [Fintype ι] :
    Fintype.card (UTIdx ι) = 2 * Fintype.card ι + 1 := by
  simp [UTIdx, two_mul]

/-- Canonical equivalence `UTIdx (Fin M) ≃ Fin (2 * M + 1)` sending `none ↦ 0`,
`some (Sum.inl i) ↦ i + 1`, and `some (Sum.inr i) ↦ M + i + 1`. -/
def utIdxFinEquiv (M : ℕ) : UTIdx (Fin M) ≃ Fin (2 * M + 1) where
  toFun
    | none => ⟨0, by omega⟩
    | some (Sum.inl i) => ⟨i.1 + 1, by omega⟩
    | some (Sum.inr i) => ⟨M + i.1 + 1, by omega⟩
  invFun k :=
    if hk0 : k.1 = 0 then none
    else if hk1 : k.1 ≤ M then some (Sum.inl ⟨k.1 - 1, by omega⟩)
    else some (Sum.inr ⟨k.1 - 1 - M, by omega⟩)
  left_inv s := by
    rcases s with _ | (i | i)
    · simp
    · have hi : i.1 + 1 ≤ M := by omega
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, hi, ↓reduceDIte,
        Nat.add_sub_cancel, Fin.eta]
    · have h0 : M + i.1 + 1 ≠ 0 := by omega
      have hM : ¬ M + i.1 + 1 ≤ M := by omega
      simp only [h0, hM, ↓reduceDIte]
      exact congrArg (some ∘ Sum.inr) (Fin.ext (by dsimp; omega))
  right_inv k := by
    by_cases hk0 : k.1 = 0
    · simp only [hk0, ↓reduceDIte]
      exact Fin.ext hk0.symm
    · by_cases hk1 : k.1 ≤ M
      · simp only [hk0, hk1, ↓reduceDIte]
        exact Fin.ext (by dsimp; omega)
      · simp only [hk0, hk1, ↓reduceDIte]
        exact Fin.ext (by dsimp; omega)

@[simp, grind =]
theorem utIdxFinEquiv_none (M : ℕ) : utIdxFinEquiv M none = 0 := rfl

@[simp, grind =]
theorem utIdxFinEquiv_inl {M : ℕ} (i : Fin M) :
    utIdxFinEquiv M (some (Sum.inl i)) = ⟨i.1 + 1, by omega⟩ := rfl

@[simp, grind =]
theorem utIdxFinEquiv_inr {M : ℕ} (i : Fin M) :
    utIdxFinEquiv M (some (Sum.inr i)) = ⟨M + i.1 + 1, by omega⟩ := rfl

@[simp, grind =]
theorem utIdxFinEquiv_symm_zero (M : ℕ) : (utIdxFinEquiv M).symm 0 = none :=
  (utIdxFinEquiv M).symm_apply_apply none

@[simp, grind =]
theorem utIdxFinEquiv_symm_inl {M : ℕ} (i : Fin M) :
    (utIdxFinEquiv M).symm ⟨i.1 + 1, by omega⟩ = some (Sum.inl i) :=
  (utIdxFinEquiv M).symm_apply_apply (some (Sum.inl i))

@[simp, grind =]
theorem utIdxFinEquiv_symm_inr {M : ℕ} (i : Fin M) :
    (utIdxFinEquiv M).symm ⟨M + i.1 + 1, by omega⟩ = some (Sum.inr i) :=
  (utIdxFinEquiv M).symm_apply_apply (some (Sum.inr i))

/-- Three-part decomposition of a finite sum over `UTIdx ι` into central, `+i`, and `-i` terms. -/
theorem sum_utIdx {ι E : Type*} [Fintype ι] [AddCommMonoid E] (g : UTIdx ι → E) :
    ∑ s : UTIdx ι, g s =
      g none + (∑ i : ι, g (some (Sum.inl i))) + ∑ i : ι, g (some (Sum.inr i)) := by
  rw [Fintype.sum_option, Fintype.sum_sum_type, add_assoc]

/-- Indexed unscented mean quadrature weights on `UTIdx ι`. -/
noncomputable def utMeanWeight (ι : Type*) [Fintype ι] (lam : ℝ) : UTIdx ι → ℝ
  | none => utMeanWeight0 (Fintype.card ι) lam
  | some (Sum.inl _) => utSideWeight (Fintype.card ι) lam
  | some (Sum.inr _) => utSideWeight (Fintype.card ι) lam

lemma utMeanWeight_def (ι : Type*) [Fintype ι] (lam : ℝ) (s : UTIdx ι) :
    utMeanWeight ι lam s =
      match s with
      | none => utMeanWeight0 (Fintype.card ι) lam
      | some (Sum.inl _) => utSideWeight (Fintype.card ι) lam
      | some (Sum.inr _) => utSideWeight (Fintype.card ι) lam := rfl

@[simp, grind =]
theorem utMeanWeight_none (ι : Type*) [Fintype ι] (lam : ℝ) :
    utMeanWeight ι lam none = utMeanWeight0 (Fintype.card ι) lam := rfl

@[simp, grind =]
theorem utMeanWeight_inl (ι : Type*) [Fintype ι] (lam : ℝ) (i : ι) :
    utMeanWeight ι lam (some (Sum.inl i)) = utSideWeight (Fintype.card ι) lam := rfl

@[simp, grind =]
theorem utMeanWeight_inr (ι : Type*) [Fintype ι] (lam : ℝ) (i : ι) :
    utMeanWeight ι lam (some (Sum.inr i)) = utSideWeight (Fintype.card ι) lam := rfl

/-- Indexed unscented covariance quadrature weights on `UTIdx ι`. -/
noncomputable def utCovWeight (ι : Type*) [Fintype ι] (lam α β : ℝ) : UTIdx ι → ℝ
  | none => utCovWeight0 (Fintype.card ι) lam α β
  | some (Sum.inl _) => utSideWeight (Fintype.card ι) lam
  | some (Sum.inr _) => utSideWeight (Fintype.card ι) lam

lemma utCovWeight_def (ι : Type*) [Fintype ι] (lam α β : ℝ) (s : UTIdx ι) :
    utCovWeight ι lam α β s =
      match s with
      | none => utCovWeight0 (Fintype.card ι) lam α β
      | some (Sum.inl _) => utSideWeight (Fintype.card ι) lam
      | some (Sum.inr _) => utSideWeight (Fintype.card ι) lam := rfl

@[simp, grind =]
theorem utCovWeight_none (ι : Type*) [Fintype ι] (lam α β : ℝ) :
    utCovWeight ι lam α β none = utCovWeight0 (Fintype.card ι) lam α β := rfl

@[simp, grind =]
theorem utCovWeight_inl (ι : Type*) [Fintype ι] (lam α β : ℝ) (i : ι) :
    utCovWeight ι lam α β (some (Sum.inl i)) = utSideWeight (Fintype.card ι) lam := rfl

@[simp, grind =]
theorem utCovWeight_inr (ι : Type*) [Fintype ι] (lam α β : ℝ) (i : ι) :
    utCovWeight ι lam α β (some (Sum.inr i)) = utSideWeight (Fintype.card ι) lam := rfl

/-- Unscented sigma points `χₛ(m, L, λ) : ι → ℝ` associated to mean `m`, square-root factor `L`,
and composite parameter `lam`. -/
noncomputable def utSigmaPoint {ι : Type*} [Fintype ι] (m : ι → ℝ) (L : Matrix ι ι ℝ)
    (lam : ℝ) : UTIdx ι → (ι → ℝ)
  | none => m
  | some (Sum.inl i) => m + Real.sqrt ((Fintype.card ι : ℝ) + lam) • (fun j ↦ L j i)
  | some (Sum.inr i) => m - Real.sqrt ((Fintype.card ι : ℝ) + lam) • (fun j ↦ L j i)

lemma utSigmaPoint_def {ι : Type*} [Fintype ι] (m : ι → ℝ) (L : Matrix ι ι ℝ)
    (lam : ℝ) (s : UTIdx ι) :
    utSigmaPoint m L lam s =
      match s with
      | none => m
      | some (Sum.inl i) => m + Real.sqrt ((Fintype.card ι : ℝ) + lam) • (fun j ↦ L j i)
      | some (Sum.inr i) => m - Real.sqrt ((Fintype.card ι : ℝ) + lam) • (fun j ↦ L j i) := rfl

@[simp, grind =]
theorem utSigmaPoint_none {ι : Type*} [Fintype ι] (m : ι → ℝ) (L : Matrix ι ι ℝ) (lam : ℝ) :
    utSigmaPoint m L lam none = m := rfl

@[simp, grind =]
theorem utSigmaPoint_inl {ι : Type*} [Fintype ι] (m : ι → ℝ) (L : Matrix ι ι ℝ) (lam : ℝ)
    (i : ι) :
    utSigmaPoint m L lam (some (Sum.inl i)) =
      m + Real.sqrt ((Fintype.card ι : ℝ) + lam) • (fun j ↦ L j i) := rfl

@[simp, grind =]
theorem utSigmaPoint_inr {ι : Type*} [Fintype ι] (m : ι → ℝ) (L : Matrix ι ι ℝ) (lam : ℝ)
    (i : ι) :
    utSigmaPoint m L lam (some (Sum.inr i)) =
      m - Real.sqrt ((Fintype.card ι : ℝ) + lam) • (fun j ↦ L j i) := rfl

/-- `Fin (2 * M + 1)`-indexed sigma points `x⁽⁰⁾ = m`, `x⁽ⁱ⁺¹⁾ = m + √(M + λ) L_{:, i}`, and
`x⁽ᴹ⁺ⁱ⁺¹⁾ = m - √(M + λ) L_{:, i}` obtained via `utIdxFinEquiv M`. -/
noncomputable def utSigmaPointFin {M : ℕ} (m : Fin M → ℝ) (L : Matrix (Fin M) (Fin M) ℝ)
    (lam : ℝ) (k : Fin (2 * M + 1)) : Fin M → ℝ :=
  utSigmaPoint m L lam ((utIdxFinEquiv M).symm k)

lemma utSigmaPointFin_def {M : ℕ} (m : Fin M → ℝ) (L : Matrix (Fin M) (Fin M) ℝ)
    (lam : ℝ) (k : Fin (2 * M + 1)) :
    utSigmaPointFin m L lam k = utSigmaPoint m L lam ((utIdxFinEquiv M).symm k) := rfl

@[simp, grind =]
theorem utSigmaPointFin_zero {M : ℕ} (m : Fin M → ℝ) (L : Matrix (Fin M) (Fin M) ℝ) (lam : ℝ) :
    utSigmaPointFin m L lam 0 = m := by simp [utSigmaPointFin_def]

@[simp, grind =]
theorem utSigmaPointFin_inl {M : ℕ} (m : Fin M → ℝ) (L : Matrix (Fin M) (Fin M) ℝ) (lam : ℝ)
    (i : Fin M) :
    utSigmaPointFin m L lam ⟨i.1 + 1, by omega⟩ =
      m + Real.sqrt ((M : ℝ) + lam) • (fun j ↦ L j i) := by simp [utSigmaPointFin_def]

@[simp, grind =]
theorem utSigmaPointFin_inr {M : ℕ} (m : Fin M → ℝ) (L : Matrix (Fin M) (Fin M) ℝ) (lam : ℝ)
    (i : Fin M) :
    utSigmaPointFin m L lam ⟨M + i.1 + 1, by omega⟩ =
      m - Real.sqrt ((M : ℝ) + lam) • (fun j ↦ L j i) := by simp [utSigmaPointFin_def]

theorem utSigmaPointFin_utIdxFinEquiv {M : ℕ} (m : Fin M → ℝ) (L : Matrix (Fin M) (Fin M) ℝ)
    (lam : ℝ) (s : UTIdx (Fin M)) :
    utSigmaPointFin m L lam (utIdxFinEquiv M s) = utSigmaPoint m L lam s := by
  simp [utSigmaPointFin_def]

/-- Positive off-center sigma-point matrix `A₊` whose `i`-th column is `utSigmaPoint ... (+i)`. -/
noncomputable def utPosMatrix {ι : Type*} [Fintype ι] (m : ι → ℝ) (L : Matrix ι ι ℝ)
    (lam : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun j i ↦ utSigmaPoint m L lam (some (Sum.inl i)) j

lemma utPosMatrix_def {ι : Type*} [Fintype ι] (m : ι → ℝ) (L : Matrix ι ι ℝ) (lam : ℝ) :
    utPosMatrix m L lam = Matrix.of fun j i ↦ utSigmaPoint m L lam (some (Sum.inl i)) j := rfl

@[simp, grind =]
theorem utPosMatrix_apply {ι : Type*} [Fintype ι] (m : ι → ℝ) (L : Matrix ι ι ℝ) (lam : ℝ)
    (j i : ι) :
    utPosMatrix m L lam j i = m j + Real.sqrt ((Fintype.card ι : ℝ) + lam) * L j i := rfl

/-- Column `i` of `utPosMatrix m L lam` is the `+i` sigma point. -/
@[simp]
theorem col_utPosMatrix {ι : Type*} [Fintype ι] (m : ι → ℝ) (L : Matrix ι ι ℝ) (lam : ℝ)
    (i : ι) :
    (utPosMatrix m L lam).col i = utSigmaPoint m L lam (some (Sum.inl i)) := rfl

/-- Negative off-center sigma-point matrix `A₋` whose `i`-th column is `utSigmaPoint ... (-i)`. -/
noncomputable def utNegMatrix {ι : Type*} [Fintype ι] (m : ι → ℝ) (L : Matrix ι ι ℝ)
    (lam : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun j i ↦ utSigmaPoint m L lam (some (Sum.inr i)) j

lemma utNegMatrix_def {ι : Type*} [Fintype ι] (m : ι → ℝ) (L : Matrix ι ι ℝ) (lam : ℝ) :
    utNegMatrix m L lam = Matrix.of fun j i ↦ utSigmaPoint m L lam (some (Sum.inr i)) j := rfl

@[simp, grind =]
theorem utNegMatrix_apply {ι : Type*} [Fintype ι] (m : ι → ℝ) (L : Matrix ι ι ℝ) (lam : ℝ)
    (j i : ι) :
    utNegMatrix m L lam j i = m j - Real.sqrt ((Fintype.card ι : ℝ) + lam) * L j i := rfl

/-- Column `i` of `utNegMatrix m L lam` is the `-i` sigma point. -/
@[simp]
theorem col_utNegMatrix {ι : Type*} [Fintype ι] (m : ι → ℝ) (L : Matrix ι ι ℝ) (lam : ℝ)
    (i : ι) :
    (utNegMatrix m L lam).col i = utSigmaPoint m L lam (some (Sum.inr i)) := rfl

/-- Outer-product sum decomposition `A₊ = ∑ i, x⁽⁺ⁱ⁾ eᵢᵀ` of `utPosMatrix`. -/
theorem utPosMatrix_eq_sum_vecMulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℝ)
    (L : Matrix ι ι ℝ) (lam : ℝ) :
    utPosMatrix m L lam =
      ∑ i : ι, Matrix.vecMulVec (utSigmaPoint m L lam (some (Sum.inl i))) (Pi.single i 1) := by
  ext j k; rw [Matrix.sum_apply, Finset.sum_eq_single k]
  · simp [Matrix.vecMulVec_apply]
  · intro i _ hik; simp [Matrix.vecMulVec_apply, Pi.single_eq_of_ne' hik]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Outer-product sum decomposition `A₋ = ∑ i, x⁽⁻ⁱ⁾ eᵢᵀ` of `utNegMatrix`. -/
theorem utNegMatrix_eq_sum_vecMulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℝ)
    (L : Matrix ι ι ℝ) (lam : ℝ) :
    utNegMatrix m L lam =
      ∑ i : ι, Matrix.vecMulVec (utSigmaPoint m L lam (some (Sum.inr i))) (Pi.single i 1) := by
  ext j k; rw [Matrix.sum_apply, Finset.sum_eq_single k]
  · simp [Matrix.vecMulVec_apply]
  · intro i _ hik; simp [Matrix.vecMulVec_apply, Pi.single_eq_of_ne' hik]
  · intro hk; exact absurd (Finset.mem_univ k) hk

end SigmaPoints

/-! ### 3. Propagated unscented mean, covariance, and weight-sum identities -/

section PropagatedMoments

variable {ι κ : Type*} [Fintype ι]

/-- Propagated unscented mean `∑ s : UTIdx ι, wₛ⁽ᵐ⁾ • f(χₛ)` under `f : (ι → ℝ) → (κ → ℝ)`. -/
noncomputable def utMean (m : ι → ℝ) (L : Matrix ι ι ℝ) (lam : ℝ)
    (f : (ι → ℝ) → (κ → ℝ)) : κ → ℝ :=
  ∑ s : UTIdx ι, utMeanWeight ι lam s • f (utSigmaPoint m L lam s)

lemma utMean_def (m : ι → ℝ) (L : Matrix ι ι ℝ) (lam : ℝ) (f : (ι → ℝ) → (κ → ℝ)) :
    utMean m L lam f = ∑ s : UTIdx ι, utMeanWeight ι lam s • f (utSigmaPoint m L lam s) := rfl

@[simp, grind =]
theorem utMean_apply (m : ι → ℝ) (L : Matrix ι ι ℝ) (lam : ℝ) (f : (ι → ℝ) → (κ → ℝ)) (r : κ) :
    utMean m L lam f r = ∑ s : UTIdx ι, utMeanWeight ι lam s * f (utSigmaPoint m L lam s) r := by
  simp [utMean_def]

/-- Propagated unscented covariance matrix
`∑ s : UTIdx ι, wₛ⁽ᶜ⁾ • (f(χₛ) - μ_UT)(f(χₛ) - μ_UT)ᵀ`. -/
noncomputable def utCov (m : ι → ℝ) (L : Matrix ι ι ℝ) (lam α β : ℝ)
    (f : (ι → ℝ) → (κ → ℝ)) : Matrix κ κ ℝ :=
  ∑ s : UTIdx ι,
    utCovWeight ι lam α β s •
      Matrix.vecMulVec (f (utSigmaPoint m L lam s) - utMean m L lam f)
        (f (utSigmaPoint m L lam s) - utMean m L lam f)

lemma utCov_def (m : ι → ℝ) (L : Matrix ι ι ℝ) (lam α β : ℝ) (f : (ι → ℝ) → (κ → ℝ)) :
    utCov m L lam α β f =
      ∑ s : UTIdx ι,
        utCovWeight ι lam α β s •
          Matrix.vecMulVec (f (utSigmaPoint m L lam s) - utMean m L lam f)
            (f (utSigmaPoint m L lam s) - utMean m L lam f) := rfl

@[simp, grind =]
theorem utCov_apply (m : ι → ℝ) (L : Matrix ι ι ℝ) (lam α β : ℝ) (f : (ι → ℝ) → (κ → ℝ))
    (r₁ r₂ : κ) :
    utCov m L lam α β f r₁ r₂ =
      ∑ s : UTIdx ι,
        utCovWeight ι lam α β s *
          ((f (utSigmaPoint m L lam s) r₁ - utMean m L lam f r₁) *
            (f (utSigmaPoint m L lam s) r₂ - utMean m L lam f r₂)) := by
  simp only [utCov_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
    Pi.sub_apply]

/-- Three-part decomposition of `utMean` into central, positive-side, and negative-side terms. -/
theorem utMean_eq_three_parts (m : ι → ℝ) (L : Matrix ι ι ℝ) (lam : ℝ)
    (f : (ι → ℝ) → (κ → ℝ)) :
    utMean m L lam f =
      utMeanWeight0 (Fintype.card ι) lam • f m +
        utSideWeight (Fintype.card ι) lam •
          ∑ i : ι, f (utSigmaPoint m L lam (some (Sum.inl i))) +
        utSideWeight (Fintype.card ι) lam •
          ∑ i : ι, f (utSigmaPoint m L lam (some (Sum.inr i))) := by
  rw [utMean_def, sum_utIdx, utMeanWeight_none, utSigmaPoint_none, Finset.smul_sum,
    Finset.smul_sum]
  simp only [utMeanWeight_inl, utMeanWeight_inr]

/-- Three-part decomposition of `utCov` into central, positive-side, and negative-side terms. -/
theorem utCov_eq_three_parts (m : ι → ℝ) (L : Matrix ι ι ℝ) (lam α β : ℝ)
    (f : (ι → ℝ) → (κ → ℝ)) :
    utCov m L lam α β f =
      utCovWeight0 (Fintype.card ι) lam α β •
          Matrix.vecMulVec (f m - utMean m L lam f) (f m - utMean m L lam f) +
        utSideWeight (Fintype.card ι) lam •
          ∑ i : ι, Matrix.vecMulVec
            (f (utSigmaPoint m L lam (some (Sum.inl i))) - utMean m L lam f)
            (f (utSigmaPoint m L lam (some (Sum.inl i))) - utMean m L lam f) +
        utSideWeight (Fintype.card ι) lam •
          ∑ i : ι, Matrix.vecMulVec
            (f (utSigmaPoint m L lam (some (Sum.inr i))) - utMean m L lam f)
            (f (utSigmaPoint m L lam (some (Sum.inr i))) - utMean m L lam f) := by
  rw [utCov_def, sum_utIdx, utCovWeight_none, utSigmaPoint_none]
  simp_rw [utCovWeight_inl, utCovWeight_inr, ← Finset.smul_sum]

/-- Reindexing `utMean` on `Fin M` as a sum over `Fin (2 * M + 1)` via `utIdxFinEquiv M`. -/
theorem utMean_fin_eq_sum {M : ℕ} (m : Fin M → ℝ) (L : Matrix (Fin M) (Fin M) ℝ) (lam : ℝ)
    (f : (Fin M → ℝ) → (κ → ℝ)) :
    utMean m L lam f =
      ∑ k : Fin (2 * M + 1),
        utMeanWeight (Fin M) lam ((utIdxFinEquiv M).symm k) •
          f (utSigmaPointFin m L lam k) := by
  rw [utMean_def, ← (utIdxFinEquiv M).symm.sum_comp]; rfl

/-- Reindexing `utCov` on `Fin M` as a sum over `Fin (2 * M + 1)` via `utIdxFinEquiv M`. -/
theorem utCov_fin_eq_sum {M : ℕ} (m : Fin M → ℝ) (L : Matrix (Fin M) (Fin M) ℝ) (lam α β : ℝ)
    (f : (Fin M → ℝ) → (κ → ℝ)) :
    utCov m L lam α β f =
      ∑ k : Fin (2 * M + 1),
        utCovWeight (Fin M) lam α β ((utIdxFinEquiv M).symm k) •
          Matrix.vecMulVec (f (utSigmaPointFin m L lam k) - utMean m L lam f)
            (f (utSigmaPointFin m L lam k) - utMean m L lam f) := by
  rw [utCov_def, ← (utIdxFinEquiv M).symm.sum_comp]; rfl

/-- Whenever `(Fintype.card ι : ℝ) + lam ≠ 0`, the unscented mean weights sum to `1`. -/
theorem sum_utMeanWeight_eq_one {lam : ℝ} (h : (Fintype.card ι : ℝ) + lam ≠ 0) :
    ∑ s : UTIdx ι, utMeanWeight ι lam s = 1 := by
  rw [sum_utIdx]
  simp only [utMeanWeight_none, utMeanWeight_inl, utMeanWeight_inr, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, utMeanWeight0_def, utSideWeight_def]
  field_simp [h]; ring

/-- Whenever `(Fintype.card ι : ℝ) + lam ≠ 0`, the unscented covariance weights sum to
`2 - α ^ 2 + β`. -/
theorem sum_utCovWeight_eq {lam α β : ℝ} (h : (Fintype.card ι : ℝ) + lam ≠ 0) :
    ∑ s : UTIdx ι, utCovWeight ι lam α β s = 2 - α ^ 2 + β := by
  have hdiff :
      ∑ s : UTIdx ι, utCovWeight ι lam α β s =
        (∑ s : UTIdx ι, utMeanWeight ι lam s) + (1 - α ^ 2 + β) := by
    rw [sum_utIdx, sum_utIdx]; simp [utCovWeight0_def]; ring
  rw [hdiff, sum_utMeanWeight_eq_one h]; ring

end PropagatedMoments

/-! ### 4. Identity/affine exactness, Gaussian/Cholesky bridges, and PSD properties -/

section ExactnessAndPSD

variable {ι κ ν : Type*} [Fintype ι]

/-- Propagated unscented mean of a constant function equals that constant when `card + lam ≠ 0`. -/
theorem utMean_const (m : ι → ℝ) (L : Matrix ι ι ℝ) {lam : ℝ}
    (h : (Fintype.card ι : ℝ) + lam ≠ 0) (c : κ → ℝ) :
    utMean m L lam (fun _ ↦ c) = c := by
  ext r; simp [← Finset.sum_mul, sum_utMeanWeight_eq_one h]

/-- Sample unscented mean of the identity map recovers `m` whenever `card + lam ≠ 0`. -/
@[simp]
theorem utMean_id (m : ι → ℝ) (L : Matrix ι ι ℝ) {lam : ℝ}
    (h : (Fintype.card ι : ℝ) + lam ≠ 0) :
    utMean m L lam id = m := by
  ext j; rw [utMean_apply, sum_utIdx]; simp only [id_eq]
  have hpair :
      (∑ i : ι, utMeanWeight ι lam (some (Sum.inl i)) *
          utSigmaPoint m L lam (some (Sum.inl i)) j) +
        (∑ i : ι, utMeanWeight ι lam (some (Sum.inr i)) *
          utSigmaPoint m L lam (some (Sum.inr i)) j) =
      2 * (Fintype.card ι : ℝ) * utSideWeight (Fintype.card ι) lam * m j := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ i : ι,
        utMeanWeight ι lam (some (Sum.inl i)) * utSigmaPoint m L lam (some (Sum.inl i)) j +
          utMeanWeight ι lam (some (Sum.inr i)) * utSigmaPoint m L lam (some (Sum.inr i)) j =
        2 * utSideWeight (Fintype.card ι) lam * m j := fun i ↦ by
      simp only [utMeanWeight_inl, utMeanWeight_inr, utSigmaPoint_inl, utSigmaPoint_inr,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp_rw [hterm]; simp [nsmul_eq_mul]; ring
  rw [add_assoc, hpair]
  simp only [utMeanWeight_none, utSigmaPoint_none, utMeanWeight0_def, utSideWeight_def]
  field_simp [h]; ring

/-- Sample unscented covariance of the identity map recovers `P = L * Lᵀ` whenever `0 < card + lam`,
independently of `α` and `β`. -/
theorem utCov_id (m : ι → ℝ) {L P : Matrix ι ι ℝ} {lam : ℝ} (α β : ℝ)
    (hlam : 0 < (Fintype.card ι : ℝ) + lam) (hL : L * Lᵀ = P) :
    utCov m L lam α β id = P := by
  have hne : (Fintype.card ι : ℝ) + lam ≠ 0 := hlam.ne'
  ext j₁ j₂; rw [utCov_apply, utMean_id m L hne, sum_utIdx]
  have hsq : Real.sqrt ((Fintype.card ι : ℝ) + lam) ^ 2 = (Fintype.card ι : ℝ) + lam :=
    Real.sq_sqrt hlam.le
  have hside : ∀ i : ι,
      utCovWeight ι lam α β (some (Sum.inl i)) *
          ((id (utSigmaPoint m L lam (some (Sum.inl i))) j₁ - m j₁) *
            (id (utSigmaPoint m L lam (some (Sum.inl i))) j₂ - m j₂)) +
        utCovWeight ι lam α β (some (Sum.inr i)) *
          ((id (utSigmaPoint m L lam (some (Sum.inr i))) j₁ - m j₁) *
            (id (utSigmaPoint m L lam (some (Sum.inr i))) j₂ - m j₂)) =
      2 * utSideWeight (Fintype.card ι) lam *
        Real.sqrt ((Fintype.card ι : ℝ) + lam) ^ 2 * (L j₁ i * L j₂ i) := fun i ↦ by
    simp only [utCovWeight_inl, utCovWeight_inr, utSigmaPoint_inl, utSigmaPoint_inr, id_eq,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hc :
      2 * utSideWeight (Fintype.card ι) lam * Real.sqrt ((Fintype.card ι : ℝ) + lam) ^ 2 = 1 := by
    rw [hsq, utSideWeight_def]; field_simp [hne]
  have hzero :
      utCovWeight ι lam α β none *
        ((id (utSigmaPoint m L lam none) j₁ - m j₁) *
          (id (utSigmaPoint m L lam none) j₂ - m j₂)) = 0 := by simp
  rw [hzero, zero_add, ← Finset.sum_add_distrib]
  simp_rw [hside, hc, one_mul]; rw [← hL, Matrix.mul_apply]; rfl

/-- Post-composition equivariance of `utMean` under an affine map `y ↦ B *ᵥ y + d`. -/
theorem utMean_comp_affine [Fintype κ] (m : ι → ℝ) (L : Matrix ι ι ℝ) {lam : ℝ}
    (h : (Fintype.card ι : ℝ) + lam ≠ 0) (f : (ι → ℝ) → (κ → ℝ)) (B : Matrix ν κ ℝ)
    (d : ν → ℝ) :
    utMean m L lam (fun x ↦ B *ᵥ f x + d) = B *ᵥ utMean m L lam f + d := by
  ext r; rw [utMean_apply]; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hd : ∑ s : UTIdx ι, utMeanWeight ι lam s * d r = d r := by
    rw [← Finset.sum_mul, sum_utMeanWeight_eq_one h, one_mul]
  rw [hd]; congr 1
  simp only [Matrix.mulVec, dotProduct, utMean_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

/-- Post-composition congruence of `utCov` under an affine map `y ↦ B *ᵥ y + d`. -/
theorem utCov_comp_affine [Fintype κ] (m : ι → ℝ) (L : Matrix ι ι ℝ) {lam : ℝ} (α β : ℝ)
    (h : (Fintype.card ι : ℝ) + lam ≠ 0) (f : (ι → ℝ) → (κ → ℝ)) (B : Matrix ν κ ℝ)
    (d : ν → ℝ) :
    utCov m L lam α β (fun x ↦ B *ᵥ f x + d) = B * utCov m L lam α β f * Bᵀ := by
  have hmean := utMean_comp_affine m L h f B d
  rw [Matrix.mul_assoc]; ext r₁ r₂; rw [utCov_def, hmean]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
    add_sub_add_right_eq_sub, ← Matrix.mulVec_sub, Matrix.mul_apply, Matrix.transpose_apply]
  have hexp (s : UTIdx ι) :
      utCovWeight ι lam α β s *
        ((B *ᵥ (f (utSigmaPoint m L lam s) - utMean m L lam f)) r₁ *
          (B *ᵥ (f (utSigmaPoint m L lam s) - utMean m L lam f)) r₂) =
      ∑ k₁ : κ, B r₁ k₁ * ∑ k₂ : κ,
        utCovWeight ι lam α β s *
          ((f (utSigmaPoint m L lam s) k₁ - utMean m L lam f k₁) *
            (f (utSigmaPoint m L lam s) k₂ - utMean m L lam f k₂)) * B r₂ k₂ := by
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]; rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ ↦ by ring
  simp_rw [hexp]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
  rw [utCov_apply, Finset.sum_mul]

/-- **Affine mean exactness**: for any `B : Matrix κ ι ℝ` and `d : κ → ℝ`, the unscented mean of
`x ↦ B *ᵥ x + d` equals `B *ᵥ m + d` whenever `card + lam ≠ 0`. -/
theorem utMean_affine (m : ι → ℝ) (L : Matrix ι ι ℝ) {lam : ℝ}
    (h : (Fintype.card ι : ℝ) + lam ≠ 0) (B : Matrix κ ι ℝ) (d : κ → ℝ) :
    utMean m L lam (fun x ↦ B *ᵥ x + d) = B *ᵥ m + d := by
  simpa [utMean_id m L h] using utMean_comp_affine m L h id B d

/-- **Affine covariance exactness**: for any `B : Matrix κ ι ℝ` and `d : κ → ℝ`, if
`0 < card + lam` and `L * Lᵀ = P`, the unscented covariance of `x ↦ B *ᵥ x + d` equals
`B * P * Bᵀ` independently of `α` and `β`. -/
theorem utCov_affine (m : ι → ℝ) {L P : Matrix ι ι ℝ} {lam : ℝ} (α β : ℝ)
    (hlam : 0 < (Fintype.card ι : ℝ) + lam) (hL : L * Lᵀ = P) (B : Matrix κ ι ℝ)
    (d : κ → ℝ) :
    utCov m L lam α β (fun x ↦ B *ᵥ x + d) = B * P * Bᵀ := by
  have hcomp := utCov_comp_affine m L α β hlam.ne' id B d
  simpa only [id_eq, utCov_id m α β hlam hL] using hcomp

/-- Affine covariance exactness on `Fin M` using the continuous-functional-calculus matrix square
root `CFC.sqrt P` of a positive-semidefinite covariance `P`. -/
theorem utCov_cfcSqrt_affine {M : ℕ} (m : Fin M → ℝ) {P : Matrix (Fin M) (Fin M) ℝ}
    (hP : P.PosSemidef) {lam : ℝ} (α β : ℝ) (hlam : 0 < (M : ℝ) + lam)
    (B : Matrix κ (Fin M) ℝ) (d : κ → ℝ) :
    utCov m (CFC.sqrt P) lam α β (fun x ↦ B *ᵥ x + d) = B * P * Bᵀ :=
  utCov_affine m α β (by simpa using hlam) hP.sqrt_mul_transpose_sqrt B d

/-- Affine covariance exactness on `Fin M` using the lower-triangular Cholesky factor
`(TauCeti.cholesky A).1` of `A : TauCeti.PosDefMatrix M`. -/
theorem utCov_cholesky_affine {M : ℕ} (m : Fin M → ℝ) (A : TauCeti.PosDefMatrix M) {lam : ℝ}
    (α β : ℝ) (hlam : 0 < (M : ℝ) + lam) (B : Matrix κ (Fin M) ℝ) (d : κ → ℝ) :
    utCov m (TauCeti.cholesky A).1 lam α β (fun x ↦ B *ᵥ x + d) =
      B * (A.1 : Matrix (Fin M) (Fin M) ℝ) * Bᵀ :=
  utCov_affine m α β (by simpa using hlam) (TauCeti.cholesky_mul_transpose A) B d

/-- The unscented mean of `x ↦ B *ᵥ x + d` matches the Bochner expectation of the pushforward
multivariate Gaussian `(multivariateGaussian m' P).map (fun x ↦ B.toEuclideanLin x + d')`. -/
theorem toLp_utMean_affine_eq_integral_map_multivariateGaussian [DecidableEq ι] [Fintype κ]
    (m' : EuclideanSpace ℝ ι) {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    (L : Matrix ι ι ℝ) {lam : ℝ} (hlam : (Fintype.card ι : ℝ) + lam ≠ 0) (B : Matrix κ ι ℝ)
    (d' : EuclideanSpace ℝ κ) :
    WithLp.toLp 2 (utMean m'.ofLp L lam (fun x ↦ B *ᵥ x + d'.ofLp)) =
      ∫ y, y ∂(multivariateGaussian m' P).map (fun x ↦ B.toEuclideanLin x + d') := by
  classical
  rw [utMean_affine m'.ofLp L hlam B d'.ofLp,
    TauCeti.Probability.map_affine_multivariateGaussian m' hP B d',
    integral_id_multivariateGaussian]
  ext r; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- Using `CFC.sqrt P` for `hP : P.PosSemidef`, the unscented covariance of an affine map matches
`TauCeti.covMatrix` of the pushforward multivariate Gaussian measure. -/
theorem utCov_cfcSqrt_affine_eq_covMatrix_map_multivariateGaussian [DecidableEq ι] [Finite κ]
    (m' : EuclideanSpace ℝ ι) {P : Matrix ι ι ℝ} (hP : P.PosSemidef) {lam : ℝ}
    (α β : ℝ) (hlam : 0 < (Fintype.card ι : ℝ) + lam) (B : Matrix κ ι ℝ)
    (d' : EuclideanSpace ℝ κ) :
    utCov m'.ofLp (CFC.sqrt P) lam α β (fun x ↦ B *ᵥ x + d'.ofLp) =
      TauCeti.covMatrix ((multivariateGaussian m' P).map (fun x ↦ B.toEuclideanLin x + d')) := by
  cases nonempty_fintype κ
  classical
  have hBP : (B * P * Bᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hP.mul_mul_conjTranspose_same B
  rw [utCov_affine m'.ofLp α β hlam hP.sqrt_mul_transpose_sqrt B d'.ofLp,
    TauCeti.Probability.map_affine_multivariateGaussian m' hP B d',
    TauCeti.Probability.covMatrix_multivariateGaussian _ hBP]

/-- Using the Cholesky factor `(TauCeti.cholesky ⟨⟨P, _⟩, hP⟩).1` of `hP : P.PosDef` on `Fin M`,
the unscented covariance of an affine map matches `TauCeti.covMatrix` of the pushforward
multivariate Gaussian measure. -/
theorem utCov_cholesky_affine_eq_covMatrix_map_multivariateGaussian {M : ℕ} [Finite κ]
    (m' : EuclideanSpace ℝ (Fin M)) {P : Matrix (Fin M) (Fin M) ℝ} (hP : P.PosDef)
    {lam : ℝ} (α β : ℝ) (hlam : 0 < (M : ℝ) + lam) (B : Matrix κ (Fin M) ℝ)
    (d' : EuclideanSpace ℝ κ) :
    let A : TauCeti.PosDefMatrix M := ⟨⟨P, Matrix.isHermitian_iff_isSelfAdjoint.1 hP.1⟩, hP⟩
    utCov m'.ofLp (TauCeti.cholesky A).1 lam α β (fun x ↦ B *ᵥ x + d'.ofLp) =
      TauCeti.covMatrix ((multivariateGaussian m' P).map (fun x ↦ B.toEuclideanLin x + d')) := by
  cases nonempty_fintype κ
  classical
  intro A
  have hBP : (B * P * Bᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hP.posSemidef.mul_mul_conjTranspose_same B
  rw [utCov_cholesky_affine m'.ofLp A α β hlam B d'.ofLp,
    TauCeti.Probability.map_affine_multivariateGaussian m' hP.posSemidef B d',
    TauCeti.Probability.covMatrix_multivariateGaussian _ hBP]

/-- For every vector `u : κ → ℝ`, the rank-one outer product `vecMulVec u u` is symmetric and
positive semidefinite. -/
private lemma posSemidef_vecMulVec_self_real (u : κ → ℝ) :
    (Matrix.vecMulVec u u).PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.isHermitian_iff_isSymm]
    ext r₁ r₂; simp [Matrix.vecMulVec_apply, mul_comm]
  · have hsq :
        (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * Matrix.vecMulVec u u i j * xj) =
          (x.sum fun i xi ↦ xi * u i) * (x.sum fun j xj ↦ xj * u j) := by
      rw [Finsupp.sum_mul]
      refine Finsupp.sum_congr fun i _ ↦ ?_
      rw [Finsupp.mul_sum]
      refine Finsupp.sum_congr fun j _ ↦ ?_
      simp [Matrix.vecMulVec_apply]; ring
    rw [hsq]
    exact mul_self_nonneg _

/-- The propagated unscented covariance matrix `utCov m L lam α β f` is always symmetric,
even when some quadrature weights are negative. -/
theorem isSymm_utCov (m : ι → ℝ) (L : Matrix ι ι ℝ) (lam α β : ℝ) (f : (ι → ℝ) → (κ → ℝ)) :
    (utCov m L lam α β f).IsSymm := by
  ext r₁ r₂
  simp only [Matrix.transpose_apply, utCov_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- When `0 ≤ utCovWeight0 (Fintype.card ι) lam α β` and `0 ≤ (Fintype.card ι : ℝ) + lam`, the
propagated unscented covariance matrix `utCov m L lam α β f` is positive semidefinite for every
map `f : (ι → ℝ) → (κ → ℝ)`. -/
theorem posSemidef_utCov (m : ι → ℝ) (L : Matrix ι ι ℝ) {lam α β : ℝ}
    (hw0 : 0 ≤ utCovWeight0 (Fintype.card ι) lam α β)
    (hlam : 0 ≤ (Fintype.card ι : ℝ) + lam) (f : (ι → ℝ) → (κ → ℝ)) :
    (utCov m L lam α β f).PosSemidef := by
  rw [utCov_def]
  refine Matrix.posSemidef_sum Finset.univ fun s _ ↦ ?_
  refine (posSemidef_vecMulVec_self_real _).smul ?_
  rcases s with _ | (i | i)
  · simpa using hw0
  · simpa using utSideWeight_nonneg hlam
  · simpa using utSideWeight_nonneg hlam

end ExactnessAndPSD

/-! ### 5. Block-diagonal square-root factorization, positivity, and sigma-point localization -/

section BlockLocalizationAndWitnesses

/-- Product of `Matrix.blockDiagonal' L` with its transpose is block-diagonal with blocks
`L k * (L k)ᵀ`. -/
theorem utBlockDiagonal_mul_transpose {τ : Type*} [Fintype τ] [DecidableEq τ]
    {β : τ → Type*} [∀ k, Fintype (β k)] (L : (k : τ) → Matrix (β k) (β k) ℝ) :
    Matrix.blockDiagonal' L * (Matrix.blockDiagonal' L)ᵀ =
      Matrix.blockDiagonal' (fun k ↦ L k * (L k)ᵀ) := by
  rw [Matrix.blockDiagonal'_transpose, ← Matrix.blockDiagonal'_mul]

/-- Orthogonal block decomposition of the quadratic form of `Matrix.blockDiagonal' P`. -/
private lemma dotProduct_blockDiagonal'_mulVec {τ : Type*} [Fintype τ] [DecidableEq τ]
    {β : τ → Type*} [∀ k, Fintype (β k)] (P : (k : τ) → Matrix (β k) (β k) ℝ)
    (x : ((k : τ) × β k) → ℝ) :
    star x ⬝ᵥ (Matrix.blockDiagonal' P *ᵥ x) =
      ∑ k : τ, star (fun i ↦ x ⟨k, i⟩) ⬝ᵥ (P k *ᵥ fun i ↦ x ⟨k, i⟩) := by
  simp only [dotProduct, mulVec, Fintype.sum_sigma, Pi.star_apply, RCLike.star_def, conj_trivial]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [Finset.sum_eq_single k]
  · simp [Matrix.blockDiagonal'_apply_eq]
  · intro k' _ hk'
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne P i j hk'.symm, zero_mul]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- A Sigma-indexed block-diagonal real matrix `Matrix.blockDiagonal' P` is positive semidefinite
if and only if every diagonal block `P k` is positive semidefinite. -/
theorem posSemidef_utBlockDiagonal_iff {τ : Type*} [Finite τ] [DecidableEq τ]
    {β : τ → Type*} [∀ k, Finite (β k)] {P : (k : τ) → Matrix (β k) (β k) ℝ} :
    (Matrix.blockDiagonal' P).PosSemidef ↔ ∀ k, (P k).PosSemidef := by
  cases nonempty_fintype τ
  have _ := fun k ↦ Fintype.ofFinite (β k)
  refine ⟨fun h k ↦ ?_, fun h ↦ ?_⟩
  · have hsub : (Matrix.blockDiagonal' P).submatrix (Sigma.mk k) (Sigma.mk k) = P k := by
      ext i j; simp [Matrix.blockDiagonal'_apply_eq]
    rw [← hsub]
    exact h.submatrix (Sigma.mk k)
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_blockDiagonal'_iff.mpr fun k ↦ (h k).isHermitian) fun x ↦ ?_
    rw [dotProduct_blockDiagonal'_mulVec]
    exact Finset.sum_nonneg fun k _ ↦ (h k).dotProduct_mulVec_nonneg _

/-- A Sigma-indexed block-diagonal real matrix `Matrix.blockDiagonal' P` is positive definite
if and only if every diagonal block `P k` is positive definite. -/
theorem posDef_utBlockDiagonal_iff {τ : Type*} [Finite τ] [DecidableEq τ]
    {β : τ → Type*} [∀ k, Finite (β k)] {P : (k : τ) → Matrix (β k) (β k) ℝ} :
    (Matrix.blockDiagonal' P).PosDef ↔ ∀ k, (P k).PosDef := by
  cases nonempty_fintype τ
  have _ := fun k ↦ Fintype.ofFinite (β k)
  refine ⟨fun h k ↦ ?_, fun h ↦ ?_⟩
  · have hsub : (Matrix.blockDiagonal' P).submatrix (Sigma.mk k) (Sigma.mk k) = P k := by
      ext i j; simp [Matrix.blockDiagonal'_apply_eq]
    rw [← hsub]
    exact h.submatrix sigma_mk_injective
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_blockDiagonal'_iff.mpr fun k ↦ (h k).isHermitian, fun x hx ↦ ?_⟩
    rw [dotProduct_blockDiagonal'_mulVec]
    have hex : ∃ k₀ : τ, (fun i ↦ x ⟨k₀, i⟩) ≠ 0 := by
      by_contra hzero
      push Not at hzero
      apply hx
      ext ⟨k, i⟩
      exact congr_fun (hzero k) i
    obtain ⟨k₀, hk₀⟩ := hex
    exact Finset.sum_pos'
      (fun k _ ↦ (h k).posSemidef.dotProduct_mulVec_nonneg _)
      ⟨k₀, Finset.mem_univ k₀, (h k₀).dotProduct_mulVec_pos hk₀⟩

/-- **Single-block sigma-point localization (`+` node)**: for a block-diagonal factor
`Matrix.blockDiagonal' L`, the positive sigma point indexed by `⟨k, i⟩` leaves every coordinate in
any block `k' ≠ k` unchanged at its mean value `m ⟨k', j'⟩`. -/
theorem utSigmaPoint_blockDiagonal'_inl_ne {τ : Type*} [Fintype τ] [DecidableEq τ]
    {β : τ → Type*} [∀ k, Fintype (β k)] (m : ((k : τ) × β k) → ℝ)
    (L : (k : τ) → Matrix (β k) (β k) ℝ) (lam : ℝ) {k k' : τ} (hne : k' ≠ k) (i : β k)
    (j' : β k') :
    utSigmaPoint m (Matrix.blockDiagonal' L) lam (some (Sum.inl ⟨k, i⟩)) ⟨k', j'⟩ =
      m ⟨k', j'⟩ := by
  simp [Matrix.blockDiagonal'_apply_ne L j' i hne]

/-- **Single-block sigma-point localization (`-` node)**: for a block-diagonal factor
`Matrix.blockDiagonal' L`, the negative sigma point indexed by `⟨k, i⟩` leaves every coordinate in
any block `k' ≠ k` unchanged at its mean value `m ⟨k', j'⟩`. -/
theorem utSigmaPoint_blockDiagonal'_inr_ne {τ : Type*} [Fintype τ] [DecidableEq τ]
    {β : τ → Type*} [∀ k, Fintype (β k)] (m : ((k : τ) × β k) → ℝ)
    (L : (k : τ) → Matrix (β k) (β k) ℝ) (lam : ℝ) {k k' : τ} (hne : k' ≠ k) (i : β k)
    (j' : β k') :
    utSigmaPoint m (Matrix.blockDiagonal' L) lam (some (Sum.inr ⟨k, i⟩)) ⟨k', j'⟩ =
      m ⟨k', j'⟩ := by
  simp [Matrix.blockDiagonal'_apply_ne L j' i hne]

/-- Same-block evaluation of `utSigmaPoint` at `+⟨k, i⟩` for `Matrix.blockDiagonal' L`. -/
@[simp]
theorem utSigmaPoint_blockDiagonal'_inl_eq {τ : Type*} [Fintype τ] [DecidableEq τ]
    {β : τ → Type*} [∀ k, Fintype (β k)] (m : ((k : τ) × β k) → ℝ)
    (L : (k : τ) → Matrix (β k) (β k) ℝ) (lam : ℝ) (k : τ) (i j : β k) :
    utSigmaPoint m (Matrix.blockDiagonal' L) lam (some (Sum.inl ⟨k, i⟩)) ⟨k, j⟩ =
      m ⟨k, j⟩ + Real.sqrt ((Fintype.card ((l : τ) × β l) : ℝ) + lam) * L k j i := by
  simp [Matrix.blockDiagonal'_apply_eq]

/-- Same-block evaluation of `utSigmaPoint` at `-⟨k, i⟩` for `Matrix.blockDiagonal' L`. -/
@[simp]
theorem utSigmaPoint_blockDiagonal'_inr_eq {τ : Type*} [Fintype τ] [DecidableEq τ]
    {β : τ → Type*} [∀ k, Fintype (β k)] (m : ((k : τ) × β k) → ℝ)
    (L : (k : τ) → Matrix (β k) (β k) ℝ) (lam : ℝ) (k : τ) (i j : β k) :
    utSigmaPoint m (Matrix.blockDiagonal' L) lam (some (Sum.inr ⟨k, i⟩)) ⟨k, j⟩ =
      m ⟨k, j⟩ - Real.sqrt ((Fintype.card ((l : τ) × β l) : ℝ) + lam) * L k j i := by
  simp [Matrix.blockDiagonal'_apply_eq]

/-- Mean of `x ↦ fun r ↦ (x r) ^ 2` on `Fin 2 → ℝ` at `m = 0`, `L = 1` for `0 < 2 + lam` is the
constant vector `1`. -/
private lemma utMean_sq_fin_two {lam : ℝ} (hlam : 0 < (2 : ℝ) + lam) :
    utMean (0 : Fin 2 → ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) lam (fun x r ↦ (x r) ^ 2) =
      fun _ ↦ 1 := by
  have hsq : Real.sqrt ((2 : ℝ) + lam) ^ 2 = (2 : ℝ) + lam := Real.sq_sqrt hlam.le
  have h01 : ((0 : Fin 2) = 1) = False := by decide
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  ext r
  rw [utMean_apply, sum_utIdx, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases r <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fintype.card_fin, Nat.cast_ofNat, utMeanWeight_none,
        utMeanWeight_inl, utMeanWeight_inr, utSigmaPoint_none, utSigmaPoint_inl, utSigmaPoint_inr,
        Pi.zero_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zero_add, zero_sub,
        Matrix.one_apply, h01, h10, ↓reduceIte, mul_one, mul_zero, neg_sq,
        zero_pow (Nat.succ_ne_zero 1), utSideWeight_def, hsq]
      field_simp [hlam.ne']
      ring

/-- Closed-form entry formula for `utCov` of `x ↦ fun r ↦ (x r) ^ 2` on `Fin 2 → ℝ` at `m = 0`
and `L = 1` whenever `0 < 2 + lam`. -/
private lemma utCov_sq_fin_two_apply {lam : ℝ} (α β : ℝ) (hlam : 0 < (2 : ℝ) + lam)
    (i j : Fin 2) :
    utCov (0 : Fin 2 → ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) lam α β (fun x r ↦ (x r) ^ 2) i j =
      utCovWeight0 2 lam α β +
        if i = j then (((2 : ℝ) + lam - 1) ^ 2 + 1) / ((2 : ℝ) + lam)
        else -2 * ((2 : ℝ) + lam - 1) / ((2 : ℝ) + lam) := by
  have hsq : Real.sqrt ((2 : ℝ) + lam) ^ 2 = (2 : ℝ) + lam := Real.sq_sqrt hlam.le
  have hmean : ∀ r : Fin 2,
      utMean (0 : Fin 2 → ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) lam (fun x s ↦ (x s) ^ 2) r = 1 :=
    fun r ↦ congr_fun (utMean_sq_fin_two hlam) r
  have h01 : ((0 : Fin 2) = 1) = False := by decide
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  rw [utCov_apply, hmean i, hmean j, sum_utIdx, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fintype.card_fin, Nat.cast_ofNat, utCovWeight_none,
        utCovWeight_inl, utCovWeight_inr, utSigmaPoint_none, utSigmaPoint_inl, utSigmaPoint_inr,
        Pi.zero_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zero_add, zero_sub,
        Matrix.one_apply, h01, h10, ↓reduceIte, mul_one, mul_zero, neg_sq,
        zero_pow (Nat.succ_ne_zero 1), utSideWeight_def, hsq]
      field_simp [hlam.ne']
      ring

/-- **Sharpness of `0 ≤ utCovWeight0`**: on the nontrivial state space `Fin 2 → ℝ` with `m = 0`,
`L = 1` (`L * Lᵀ = 1 ≻ 0`), and coordinatewise quadratic map `f x r = (x r) ^ 2`, there exist
scaled UT parameters `(lam, α, β)` (`α = 1 / 2`, `κ = -1`, `β = 0`, `lam = utLambda 2 α κ = -7 / 4`)
satisfying `0 < (Fintype.card (Fin 2) : ℝ) + lam` and `utCovWeight0 2 lam α β < 0` for which
`utCov m L lam α β f` fails to be positive semidefinite. -/
theorem exists_not_posSemidef_utCov_of_neg_weight0 :
    ∃ (m : Fin 2 → ℝ) (L : Matrix (Fin 2) (Fin 2) ℝ) (lam α β : ℝ)
      (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
      (L * Lᵀ).PosDef ∧
        0 < (Fintype.card (Fin 2) : ℝ) + lam ∧
        utCovWeight0 (Fintype.card (Fin 2)) lam α β < 0 ∧
        ¬ (utCov m L lam α β f).PosSemidef := by
  refine ⟨0, 1, utLambda 2 (1 / 2) (-1), 1 / 2, 0, fun x r ↦ (x r) ^ 2, ?_, ?_, ?_, ?_⟩
  · simpa using (Matrix.PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef)
  · simp only [Fintype.card_fin, utLambda_def]; norm_num
  · simp only [Fintype.card_fin, utCovWeight0_def, utMeanWeight0_def, utLambda_def]; norm_num
  · intro hpsd
    have hlam : 0 < (2 : ℝ) + utLambda 2 (1 / 2) (-1) := by rw [utLambda_def]; norm_num
    have hmat :
        utCov (0 : Fin 2 → ℝ) 1 (utLambda 2 (1 / 2) (-1)) (1 / 2) 0 (fun x r ↦ (x r) ^ 2) =
          Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else -1 / 4 := by
      ext i j
      rw [utCov_sq_fin_two_apply _ _ hlam, Matrix.of_apply]
      split_ifs <;> · simp only [utCovWeight0_def, utMeanWeight0_def, utLambda_def]; norm_num
    have hquad := hpsd.dotProduct_mulVec_nonneg (fun _ : Fin 2 ↦ (1 : ℝ))
    have h01 : ((0 : Fin 2) = 1) = False := by decide
    have h10 : ((1 : Fin 2) = 0) = False := by decide
    rw [hmat] at hquad
    simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def,
      conj_trivial, Matrix.of_apply, h01, h10, ↓reduceIte] at hquad
    norm_num at hquad

/-- **Nontrivial positive-definite nonlinear witness on `Fin 2 → ℝ`**: under valid scaled UT
parameters (`α = 1`, `κ = 2`, `β = 2`, `lam = utLambda 2 1 2 = 2`, `utCovWeight0 = 5 / 2 > 0`),
propagating `m = 0` and `L = 1` through the nonlinear quadratic map `f x r = (x r) ^ 2` produces
a strictly positive-definite covariance matrix `[[5, 1], [1, 5]]`. -/
theorem exists_posDef_utCov_fin_two :
    ∃ (m : Fin 2 → ℝ) (L : Matrix (Fin 2) (Fin 2) ℝ) (lam α β : ℝ)
      (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
      0 < (Fintype.card (Fin 2) : ℝ) + lam ∧
        0 ≤ utCovWeight0 (Fintype.card (Fin 2)) lam α β ∧
        (utCov m L lam α β f).PosDef := by
  refine ⟨0, 1, utLambda 2 1 2, 1, 2, fun x r ↦ (x r) ^ 2, ?_, ?_, ?_⟩
  · simp only [Fintype.card_fin, utLambda_def]; norm_num
  · simp only [Fintype.card_fin, utCovWeight0_def, utMeanWeight0_def, utLambda_def]; norm_num
  · have hlam : 0 < (2 : ℝ) + utLambda 2 1 2 := by rw [utLambda_def]; norm_num
    have hmat :
        utCov (0 : Fin 2 → ℝ) 1 (utLambda 2 1 2) 1 2 (fun x r ↦ (x r) ^ 2) =
          Matrix.of fun i j : Fin 2 ↦ if i = j then (5 : ℝ) else 1 := by
      ext i j
      rw [utCov_sq_fin_two_apply _ _ hlam, Matrix.of_apply]
      split_ifs <;> · simp only [utCovWeight0_def, utMeanWeight0_def, utLambda_def]; norm_num
    rw [hmat, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [Matrix.isHermitian_iff_isSymm]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    · have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h0
        push Not at h0
        apply hx
        ext i; fin_cases i; exacts [h0.1, h0.2]
      have h01 : ((0 : Fin 2) = 1) = False := by decide
      have h10 : ((1 : Fin 2) = 0) = False := by decide
      simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def,
        conj_trivial, Matrix.of_apply, h01, h10, ↓reduceIte]
      have hsq :
          x 0 * (5 * x 0 + 1 * x 1) + x 1 * (1 * x 0 + 5 * x 1) =
            4 * x 0 ^ 2 + 4 * x 1 ^ 2 + (x 0 + x 1) ^ 2 := by ring
      rw [hsq]
      rcases hne with h0 | h1
      · linarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
      · linarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0), sq_nonneg (x 0 + x 1)]

end BlockLocalizationAndWitnesses

end ProbabilityTheory
