module

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.TotalLeastSquares.Basic

import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Singular Value Characterization and Solution of Total Least Squares

Closed-form singular value theory for finite-dimensional real total least-squares (TLS) problems
$A x \approx b$ over `Matrix (Fin m) (Fin n) ℝ` and `EuclideanSpace ℝ (Fin n)` (Golub and
Van Loan 1980; Markovsky and Van Huffel 2007), proved under standard Lean axioms:

1. **Augmented data matrix and right-singular-vector extraction**:
   `PaperLib.Matrix.tlsAugmentedMatrix`, `PaperLib.Matrix.FullSVD.tlsUpperRightVec`,
   `PaperLib.Matrix.FullSVD.tlsBottomRightScalar`, `PaperLib.Matrix.FullSVD.tlsLastSingularValue`,
   `PaperLib.Matrix.FullSVD.tlsSolution`, `PaperLib.Matrix.FullSVD.tlsEuclideanSolution`, and
   `PaperLib.Matrix.tlsSvdSolution`.
2. **Universal Rayleigh lower bound and attainment (`V_{n+1, n+1} ≠ 0`)**: universal lower bounds
   `FullSVD.tlsLastSingularValue D ^ 2 ≤ ‖A x - b‖₂² / (‖x‖₂² + 1)` and global `IsLeast`
   attainment at `FullSVD.tlsEuclideanSolution D` whenever `FullSVD.tlsBottomRightScalar D ≠ 0`.
3. **Golub–Van Loan strict singular-value gap, uniqueness, and perturbation bounds**: nonvanishing
   of `FullSVD.tlsBottomRightScalar D`, strict singular separation when `n < m`, global uniqueness
   and full-SVD invariance, exact noiseless recovery, and errors-in-variables forward-error bounds.
4. **Recovery and non-attainment witnesses**: an injective `3 × 2` recovery witness and the
   `2 × 1` Golub–Van Loan sharpness witness where `V_{2,2} = 0` and the TLS infimum is unattained.

## Main definitions

- `PaperLib.Matrix.tlsAugmentedMatrix`, `PaperLib.Matrix.FullSVD.tlsUpperRightVec`,
  `PaperLib.Matrix.FullSVD.tlsBottomRightScalar`, `PaperLib.Matrix.FullSVD.tlsLastSingularValue`,
  `PaperLib.Matrix.FullSVD.tlsSolution`, `PaperLib.Matrix.FullSVD.tlsEuclideanSolution`,
  `PaperLib.Matrix.tlsSvdSolution`.

## Main results

- `PaperLib.Matrix.FullSVD.IsFullSVD.tlsLastSingularValue_sq_mul_sum_sq_le`,
  `PaperLib.Matrix.FullSVD.IsFullSVD.sum_sq_mulVec_last_col_V`,
  `PaperLib.Matrix.FullSVD.IsFullSVD.tlsLastSingularValue_sq_le_tls_ratio`,
  `PaperLib.Matrix.FullSVD.IsFullSVD.tlsLastSingularValue_sq_le_sInf_tls`,
  `PaperLib.Matrix.FullSVD.IsFullSVD.tls_ratio_tlsEuclideanSolution`,
  `PaperLib.Matrix.FullSVD.IsFullSVD.isLeast_tls_of_tlsBottomRightScalar_ne_zero`.
- `PaperLib.Matrix.FullSVD.IsFullSVD.tlsBottomRightScalar_ne_zero_of_gap`,
  `PaperLib.Matrix.FullSVD.IsFullSVD.lt_singularValue_of_gap`,
  `PaperLib.Matrix.FullSVD.IsFullSVD.eq_tlsEuclideanSolution_of_tls_ratio_le_of_gap`,
  `PaperLib.Matrix.FullSVD.IsFullSVD.tlsSolution_unique_of_gap`,
  `PaperLib.Matrix.FullSVD.IsFullSVD.tlsSolution_eq_tlsSvdSolution_of_gap`,
  `PaperLib.Matrix.FullSVD.IsFullSVD.tlsSolution_eq_of_mulVec_eq`,
  `PaperLib.Matrix.tlsSvdSolution_eq_of_mulVec_eq`,
  `PaperLib.Matrix.FullSVD.IsFullSVD.tlsLastSingularValue_sq_le_of_perturbed_eq`,
  `PaperLib.Matrix.FullSVD.IsFullSVD.norm_tlsEuclideanSolution_sub_le_of_perturbed_eq`.
- `PaperLib.Matrix.exists_tlsSvdSolution_recovery_fin_three_by_two`,
  `PaperLib.Matrix.exists_tlsBottomRightScalar_eq_zero_fin_two_by_one`.

## Source correspondence

- Companion exposition
  (`\label{sec:tls-svd-solution}`):
  - `\label{def:tls-svd-augmented}`: `PaperLib.Matrix.tlsAugmentedMatrix`,
    `PaperLib.Matrix.FullSVD.tlsUpperRightVec`, `PaperLib.Matrix.FullSVD.tlsBottomRightScalar`,
    `PaperLib.Matrix.FullSVD.tlsLastSingularValue`, `PaperLib.Matrix.FullSVD.tlsSolution`,
    `PaperLib.Matrix.FullSVD.tlsEuclideanSolution`, `PaperLib.Matrix.tlsSvdSolution`.
  - `\label{thm:tls-svd-rayleigh}`:
    `PaperLib.Matrix.FullSVD.IsFullSVD.tlsLastSingularValue_sq_mul_sum_sq_le`,
    `PaperLib.Matrix.FullSVD.IsFullSVD.sum_sq_mulVec_last_col_V`,
    `PaperLib.Matrix.FullSVD.IsFullSVD.tlsLastSingularValue_sq_le_tls_ratio`,
    `PaperLib.Matrix.FullSVD.IsFullSVD.tlsLastSingularValue_sq_le_sInf_tls`,
    `PaperLib.Matrix.FullSVD.IsFullSVD.tls_ratio_tlsEuclideanSolution`,
    `PaperLib.Matrix.FullSVD.IsFullSVD.isLeast_tls_of_tlsBottomRightScalar_ne_zero`.
  - `\label{thm:tls-svd-gap}`:
    `PaperLib.Matrix.FullSVD.IsFullSVD.tlsBottomRightScalar_ne_zero_of_gap`,
    `PaperLib.Matrix.FullSVD.IsFullSVD.lt_singularValue_of_gap`,
    `PaperLib.Matrix.FullSVD.IsFullSVD.eq_tlsEuclideanSolution_of_tls_ratio_le_of_gap`,
    `PaperLib.Matrix.FullSVD.IsFullSVD.tlsSolution_unique_of_gap`,
    `PaperLib.Matrix.FullSVD.IsFullSVD.tlsSolution_eq_tlsSvdSolution_of_gap`,
    `PaperLib.Matrix.FullSVD.IsFullSVD.tlsSolution_eq_of_mulVec_eq`,
    `PaperLib.Matrix.tlsSvdSolution_eq_of_mulVec_eq`.
  - `\label{thm:tls-svd-perturbation}`:
    `PaperLib.Matrix.FullSVD.IsFullSVD.tlsLastSingularValue_sq_le_of_perturbed_eq`,
    `PaperLib.Matrix.FullSVD.IsFullSVD.norm_tlsEuclideanSolution_sub_le_of_perturbed_eq`.
  - `\label{prop:tls-svd-witnesses}`:
    `PaperLib.Matrix.exists_tlsSvdSolution_recovery_fin_three_by_two`,
    `PaperLib.Matrix.exists_tlsBottomRightScalar_eq_zero_fin_two_by_one`.

## References

- G. H. Golub and C. F. Van Loan, "An Analysis of the Total Least Squares Problem",
  *SIAM J. Numer. Anal.* 17(6) (1980), 883–893 (`doi:10.1137/0717073`).
- I. Markovsky and S. Van Huffel, "Overview of total least-squares methods", *Signal Processing*
  87(10) (2007), 2283–2302 (`doi:10.1016/j.sigpro.2007.04.004`).
- G. H. Golub, P. C. Hansen, and D. P. O'Leary, "Tikhonov Regularization and Total Least Squares",
  *SIAM J. Matrix Anal. Appl.* (1999) (`doi:10.1137/s0895479897326432`).
- S. Van Huffel and J. Vandewalle, *The Total Least Squares Problem: Computational Aspects and
  Analysis*, Frontiers in Applied Mathematics 9, SIAM, 1991 (`doi:10.1137/1.9781611971002`).
- G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  2013 (`doi:10.56021/9781421407944`).
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

section AugmentedAndExtraction

variable {m n : ℕ}

/-- Augmented data matrix `[A | b] : Matrix (Fin m) (Fin (n + 1)) ℝ` via `Fin.snoc`. -/
@[expose]
def tlsAugmentedMatrix (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Matrix (Fin m) (Fin (n + 1)) ℝ :=
  Matrix.of fun i ↦ Fin.snoc (A i) (b i)

/-- Definitional expansion of `PaperLib.Matrix.tlsAugmentedMatrix`. -/
theorem tlsAugmentedMatrix_def (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    tlsAugmentedMatrix A b = Matrix.of fun i ↦ Fin.snoc (A i) (b i) := rfl

@[simp, grind =]
theorem tlsAugmentedMatrix_apply_castSucc (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (i : Fin m) (j : Fin n) : tlsAugmentedMatrix A b i (Fin.castSucc j) = A i j := by
  simp [tlsAugmentedMatrix_def]

@[simp, grind =]
theorem tlsAugmentedMatrix_apply_last (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (i : Fin m) :
    tlsAugmentedMatrix A b i (Fin.last n) = b i := by simp [tlsAugmentedMatrix_def]

@[simp, grind =]
theorem tlsAugmentedMatrix_zero :
    tlsAugmentedMatrix (0 : Matrix (Fin m) (Fin n) ℝ) (0 : Fin m → ℝ) = 0 := by
  ext i j; exact Fin.lastCases (by simp) (fun _ ↦ by simp) j

/-- Matrix-vector action of `[A | b]` on `Fin.snoc x α` equals `A *ᵥ x + α • b`. -/
theorem tlsAugmentedMatrix_mulVec_snoc (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) (α : ℝ) : tlsAugmentedMatrix A b *ᵥ Fin.snoc x α = A *ᵥ x + α • b := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, tlsAugmentedMatrix_apply_castSucc,
    Fin.snoc_castSucc, tlsAugmentedMatrix_apply_last, Fin.snoc_last, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- Matrix-vector action of `[A | b]` on `Fin.snoc x (-1)` equals `A *ᵥ x - b`. -/
theorem tlsAugmentedMatrix_mulVec_snoc_neg_one (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) : tlsAugmentedMatrix A b *ᵥ Fin.snoc x (-1) = A *ᵥ x - b := by
  rw [tlsAugmentedMatrix_mulVec_snoc, neg_one_smul, sub_eq_add_neg]

/-- Upper `n`-vector `v_{1:n, n+1}` of the trailing right singular vector of `D`. -/
@[expose]
def FullSVD.tlsUpperRightVec (D : FullSVD m (n + 1)) : Fin n → ℝ :=
  fun j ↦ D.V (Fin.castSucc j) (Fin.last n)

/-- Definitional expansion of `PaperLib.Matrix.FullSVD.tlsUpperRightVec`. -/
theorem FullSVD.tlsUpperRightVec_def (D : FullSVD m (n + 1)) :
    FullSVD.tlsUpperRightVec D = fun j ↦ D.V (Fin.castSucc j) (Fin.last n) := rfl

@[simp, grind =]
theorem FullSVD.tlsUpperRightVec_apply (D : FullSVD m (n + 1)) (j : Fin n) :
    FullSVD.tlsUpperRightVec D j = D.V (Fin.castSucc j) (Fin.last n) := rfl

/-- Bottom-right scalar entry `V_{n+1, n+1}` of `D : FullSVD m (n + 1)`. -/
@[expose]
def FullSVD.tlsBottomRightScalar (D : FullSVD m (n + 1)) : ℝ :=
  D.V (Fin.last n) (Fin.last n)

/-- Definitional expansion of `PaperLib.Matrix.FullSVD.tlsBottomRightScalar`. -/
theorem FullSVD.tlsBottomRightScalar_def (D : FullSVD m (n + 1)) :
    FullSVD.tlsBottomRightScalar D = D.V (Fin.last n) (Fin.last n) := rfl

/-- Appending `FullSVD.tlsBottomRightScalar D` to `FullSVD.tlsUpperRightVec D` gives the last
column of `D.V`. -/
@[simp, grind =]
theorem FullSVD.snoc_tlsUpperRightVec_tlsBottomRightScalar (D : FullSVD m (n + 1)) :
    Fin.snoc (FullSVD.tlsUpperRightVec D) (FullSVD.tlsBottomRightScalar D) =
      fun j ↦ D.V j (Fin.last n) := by
  ext j; exact Fin.lastCases (by simp [FullSVD.tlsBottomRightScalar_def]) (fun _ ↦ by simp) j

/-- Trailing `(n + 1)`-st singular value `σ_{n+1}` of `D` when `n < m`, or `0` when `m ≤ n`. -/
@[expose]
def FullSVD.tlsLastSingularValue (D : FullSVD m (n + 1)) : ℝ :=
  if hm : n < m then D.s ⟨n, Nat.lt_min.2 ⟨hm, Nat.lt_succ_self n⟩⟩ else 0

/-- Definitional expansion of `PaperLib.Matrix.FullSVD.tlsLastSingularValue`. -/
theorem FullSVD.tlsLastSingularValue_def (D : FullSVD m (n + 1)) :
    FullSVD.tlsLastSingularValue D =
      if hm : n < m then D.s ⟨n, Nat.lt_min.2 ⟨hm, Nat.lt_succ_self n⟩⟩ else 0 := rfl

/-- When `n < m`, `FullSVD.tlsLastSingularValue D` equals `D.s ⟨n, ...⟩`. -/
theorem FullSVD.tlsLastSingularValue_of_lt (D : FullSVD m (n + 1)) (hm : n < m) :
    FullSVD.tlsLastSingularValue D = D.s ⟨n, Nat.lt_min.2 ⟨hm, Nat.lt_succ_self n⟩⟩ := by
  simp [FullSVD.tlsLastSingularValue_def, hm]

/-- When `m ≤ n`, `FullSVD.tlsLastSingularValue D` vanishes. -/
theorem FullSVD.tlsLastSingularValue_of_le (D : FullSVD m (n + 1)) (hm : m ≤ n) :
    FullSVD.tlsLastSingularValue D = 0 := by
  simp [FullSVD.tlsLastSingularValue_def, not_lt.mpr hm]

/-- For any valid full SVD `D`, `FullSVD.tlsLastSingularValue D` is nonnegative. -/
theorem FullSVD.IsFullSVD.tlsLastSingularValue_nonneg {D : FullSVD m (n + 1)}
    {C : Matrix (Fin m) (Fin (n + 1)) ℝ} (hD : D.IsFullSVD C) :
    0 ≤ FullSVD.tlsLastSingularValue D := by
  rw [FullSVD.tlsLastSingularValue_def]; split_ifs with hm; exacts [hD.2.2.1 _, le_rfl]

/-- `FullSVD.tlsLastSingularValue D` is invariant across all full SVDs of the same matrix `C`. -/
theorem FullSVD.IsFullSVD.tlsLastSingularValue_unique {D₁ D₂ : FullSVD m (n + 1)}
    {C : Matrix (Fin m) (Fin (n + 1)) ℝ} (hD₁ : D₁.IsFullSVD C) (hD₂ : D₂.IsFullSVD C) :
    FullSVD.tlsLastSingularValue D₁ = FullSVD.tlsLastSingularValue D₂ := by
  by_cases hm : n < m
  · rw [FullSVD.tlsLastSingularValue_of_lt D₁ hm, FullSVD.tlsLastSingularValue_of_lt D₂ hm,
      hD₁.singularValues_eq, hD₂.singularValues_eq]
  · rw [FullSVD.tlsLastSingularValue_of_le D₁ (not_lt.mp hm),
      FullSVD.tlsLastSingularValue_of_le D₂ (not_lt.mp hm)]

/-- Closed-form right-singular-vector TLS estimator `-v_{1:n, n+1} * v_{n+1, n+1}⁻¹`. -/
@[expose]
noncomputable def FullSVD.tlsSolution (D : FullSVD m (n + 1)) : Fin n → ℝ :=
  fun j ↦ -FullSVD.tlsUpperRightVec D j * (FullSVD.tlsBottomRightScalar D)⁻¹

/-- Definitional expansion of `PaperLib.Matrix.FullSVD.tlsSolution`. -/
theorem FullSVD.tlsSolution_def (D : FullSVD m (n + 1)) :
    FullSVD.tlsSolution D =
      fun j ↦ -FullSVD.tlsUpperRightVec D j * (FullSVD.tlsBottomRightScalar D)⁻¹ := rfl

@[simp, grind =]
theorem FullSVD.tlsSolution_apply (D : FullSVD m (n + 1)) (j : Fin n) :
    FullSVD.tlsSolution D j =
      -FullSVD.tlsUpperRightVec D j * (FullSVD.tlsBottomRightScalar D)⁻¹ := rfl

/-- When `FullSVD.tlsBottomRightScalar D ≠ 0`, `Fin.snoc (FullSVD.tlsSolution D) (-1)` equals
`-(FullSVD.tlsBottomRightScalar D)⁻¹` times the last column of `D.V`. -/
theorem FullSVD.snoc_tlsSolution_neg_one {D : FullSVD m (n + 1)}
    (hv : FullSVD.tlsBottomRightScalar D ≠ 0) :
    Fin.snoc (FullSVD.tlsSolution D) (-1) =
      -(FullSVD.tlsBottomRightScalar D)⁻¹ • (fun j ↦ D.V j (Fin.last n)) := by
  ext j; refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · simp only [Fin.snoc_last, Pi.smul_apply, smul_eq_mul, neg_mul,
      ← FullSVD.tlsBottomRightScalar_def, inv_mul_cancel₀ hv]
  · simp only [Fin.snoc_castSucc, FullSVD.tlsSolution_apply, FullSVD.tlsUpperRightVec_apply,
      Pi.smul_apply, smul_eq_mul]; ring

/-- Euclidean-space packaging
`WithLp.toLp 2 (FullSVD.tlsSolution D) : EuclideanSpace ℝ (Fin n)`. -/
@[expose]
noncomputable def FullSVD.tlsEuclideanSolution (D : FullSVD m (n + 1)) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (FullSVD.tlsSolution D)

/-- Definitional expansion of `PaperLib.Matrix.FullSVD.tlsEuclideanSolution`. -/
theorem FullSVD.tlsEuclideanSolution_def (D : FullSVD m (n + 1)) :
    FullSVD.tlsEuclideanSolution D = WithLp.toLp 2 (FullSVD.tlsSolution D) := rfl

@[simp, grind =]
theorem FullSVD.ofLp_tlsEuclideanSolution (D : FullSVD m (n + 1)) :
    (FullSVD.tlsEuclideanSolution D).ofLp = FullSVD.tlsSolution D := rfl

/-- Canonical singular-value TLS solution from `canonicalFullSVD (tlsAugmentedMatrix A b)`. -/
@[expose]
noncomputable def tlsSvdSolution (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) : Fin n → ℝ :=
  FullSVD.tlsSolution (canonicalFullSVD (tlsAugmentedMatrix A b))

/-- Definitional expansion of `PaperLib.Matrix.tlsSvdSolution`. -/
theorem tlsSvdSolution_def (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    tlsSvdSolution A b = FullSVD.tlsSolution (canonicalFullSVD (tlsAugmentedMatrix A b)) := rfl

end AugmentedAndExtraction

section RayleighAndAttainment

open scoped _root_.Matrix.Norms.Frobenius

private lemma sum_sq_mulVec_of_transpose_mul_self_eq_one {p r : ℕ}
    {Q : Matrix (Fin p) (Fin r) ℝ} (hQ : Qᵀ * Q = 1) (z : Fin r → ℝ) :
    ∑ i : Fin p, (Q *ᵥ z) i ^ 2 = ∑ k : Fin r, z k ^ 2 := by
  have hdot : dotProduct (Q *ᵥ z) (Q *ᵥ z) = dotProduct z z := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, hQ,
      Matrix.vecMul_one]
  simpa only [dotProduct, sq] using hdot

private lemma FullSVD.IsFullSVD.sum_sq_mulVec_eq {m q : ℕ} {D : FullSVD m q}
    {C : Matrix (Fin m) (Fin q) ℝ} (hD : D.IsFullSVD C) (w : Fin q → ℝ) :
    ∑ i : Fin m, (C *ᵥ w) i ^ 2 =
      ∑ k : Fin (min m q), D.s k ^ 2 * (D.Vᵀ *ᵥ w) (Fin.castLE (min_le_right m q) k) ^ 2 := by
  have hthin := hD.toOrderedThinSVD.1
  have hU : D.toThin.Uᵀ * D.toThin.U = 1 := Matrix.isOrthonormalCols_iff.mp hthin.1
  rw [hthin.2.2.2, CompactSVD.eval_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    sum_sq_mulVec_of_transpose_mul_self_eq_one hU, ← Matrix.mulVec_mulVec]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [FullSVD.toThin_s, Matrix.mulVec_diagonal]
  exact mul_pow (D.s k) ((D.Vᵀ *ᵥ w) (Fin.castLE (min_le_right m q) k)) 2

private lemma FullSVD.IsFullSVD.sum_sq_transpose_V_mulVec {m q : ℕ} {D : FullSVD m q}
    {C : Matrix (Fin m) (Fin q) ℝ} (hD : D.IsFullSVD C) (w : Fin q → ℝ) :
    ∑ j : Fin q, (D.Vᵀ *ᵥ w) j ^ 2 = ∑ j : Fin q, w j ^ 2 := by
  have hVt : (D.Vᵀ)ᵀ * D.Vᵀ = 1 := by
    simpa only [Matrix.transpose_transpose] using
      (Matrix.mem_orthogonalGroup_iff (Fin q) ℝ).mp hD.2.1
  exact sum_sq_mulVec_of_transpose_mul_self_eq_one hVt w

private lemma FullSVD.IsFullSVD.transpose_V_mulVec_col_V {m q : ℕ} {D : FullSVD m q}
    {C : Matrix (Fin m) (Fin q) ℝ} (hD : D.IsFullSVD C) (k : Fin q) :
    D.Vᵀ *ᵥ (fun j ↦ D.V j k) = Pi.single k 1 := by
  have hV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin q) ℝ).mp hD.2.1
  ext l
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.mulVec,
    dotProduct, Pi.single_apply, eq_comm] using congrFun (congrFun hV l) k

variable {m n : ℕ}

/-- **Universal singular-value Rayleigh lower bound**: for any full SVD `D` of `C` and any `w`,
`FullSVD.tlsLastSingularValue D ^ 2 * ∑ j, w j ^ 2 ≤ ∑ i, (C *ᵥ w) i ^ 2`. -/
theorem FullSVD.IsFullSVD.tlsLastSingularValue_sq_mul_sum_sq_le {D : FullSVD m (n + 1)}
    {C : Matrix (Fin m) (Fin (n + 1)) ℝ} (hD : D.IsFullSVD C) (w : Fin (n + 1) → ℝ) :
    FullSVD.tlsLastSingularValue D ^ 2 * (∑ j : Fin (n + 1), w j ^ 2) ≤
      ∑ i : Fin m, (C *ᵥ w) i ^ 2 := by
  by_cases hm : n < m
  · have hmin : min m (n + 1) = n + 1 := min_eq_right (Nat.succ_le_of_lt hm)
    let kLast : Fin (min m (n + 1)) := ⟨n, Nat.lt_min.2 ⟨hm, Nat.lt_succ_self n⟩⟩
    have hreindex : ∑ j : Fin (n + 1), (D.Vᵀ *ᵥ w) j ^ 2 =
        ∑ k : Fin (min m (n + 1)), (D.Vᵀ *ᵥ w) (Fin.castLE (min_le_right m (n + 1)) k) ^ 2 :=
      Fintype.sum_equiv (finCongr hmin.symm) _ _ fun _ ↦ rfl
    rw [FullSVD.IsFullSVD.sum_sq_mulVec_eq hD w,
      ← FullSVD.IsFullSVD.sum_sq_transpose_V_mulVec hD w, FullSVD.tlsLastSingularValue_of_lt D hm,
      hreindex, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk_le : k ≤ kLast := Nat.lt_succ_iff.mp (lt_of_lt_of_le k.2 (min_le_right m (n + 1)))
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hD.2.2.1 kLast) (hD.2.2.2.1 hk_le) 2) (sq_nonneg _)
  · rw [FullSVD.tlsLastSingularValue_of_le D (not_lt.mp hm), zero_pow (by decide), zero_mul]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- **Trailing right-singular-vector norm and action**: the last column `v` of `D.V` satisfies
`∑ j, v j ^ 2 = 1` and `∑ i, (C *ᵥ v) i ^ 2 = FullSVD.tlsLastSingularValue D ^ 2`. -/
theorem FullSVD.IsFullSVD.sum_sq_mulVec_last_col_V {D : FullSVD m (n + 1)}
    {C : Matrix (Fin m) (Fin (n + 1)) ℝ} (hD : D.IsFullSVD C) :
    (∑ j : Fin (n + 1), D.V j (Fin.last n) ^ 2 = 1) ∧
      (∑ i : Fin m, (C *ᵥ fun j ↦ D.V j (Fin.last n)) i ^ 2 =
        FullSVD.tlsLastSingularValue D ^ 2) := by
  let v : Fin (n + 1) → ℝ := fun j ↦ D.V j (Fin.last n)
  have hc : D.Vᵀ *ᵥ v = Pi.single (Fin.last n) 1 :=
    FullSVD.IsFullSVD.transpose_V_mulVec_col_V hD (Fin.last n)
  have hv_norm : ∑ j : Fin (n + 1), v j ^ 2 = 1 := by
    rw [← FullSVD.IsFullSVD.sum_sq_transpose_V_mulVec hD v, hc, Finset.sum_eq_single (Fin.last n)]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨hv_norm, ?_⟩
  rw [FullSVD.IsFullSVD.sum_sq_mulVec_eq hD v, hc]
  by_cases hm : n < m
  · let kLast : Fin (min m (n + 1)) := ⟨n, Nat.lt_min.2 ⟨hm, Nat.lt_succ_self n⟩⟩
    rw [FullSVD.tlsLastSingularValue_of_lt D hm, Finset.sum_eq_single kLast]
    · have hcast : Fin.castLE (min_le_right m (n + 1)) kLast = Fin.last n := Fin.ext rfl
      simp [hcast, kLast]
    · intro k _ hk
      have hne : Fin.castLE (min_le_right m (n + 1)) k ≠ Fin.last n := fun h ↦
        hk (Fin.ext (congrArg (Fin.val : Fin (n + 1) → ℕ) h))
      simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hle : m ≤ n := not_lt.mp hm
    rw [FullSVD.tlsLastSingularValue_of_le D hle, zero_pow (by decide)]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk_lt : k.1 < n := lt_of_lt_of_le (lt_of_lt_of_le k.2 (min_le_left m (n + 1))) hle
    have hne : Fin.castLE (min_le_right m (n + 1)) k ≠ Fin.last n := fun h ↦
      hk_lt.ne (congrArg (Fin.val : Fin (n + 1) → ℕ) h)
    simp [Pi.single_eq_of_ne hne]

private lemma sum_sq_snoc_neg_one_eq_norm_sq_add_one (x : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin (n + 1), (Fin.snoc x.ofLp (-1) : Fin (n + 1) → ℝ) j ^ 2 = ‖x‖ ^ 2 + 1 := by
  rw [Fin.sum_univ_castSucc, EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]

private lemma sum_sq_tlsAugmentedMatrix_mulVec_snoc_neg_one (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin m, (tlsAugmentedMatrix A b.ofLp *ᵥ Fin.snoc x.ofLp (-1)) i ^ 2 =
      ‖A.toEuclideanLin x - b‖ ^ 2 := by
  rw [tlsAugmentedMatrix_mulVec_snoc_neg_one, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [toLpLin_apply, Real.norm_eq_abs, sq_abs]

/-- **TLS Rayleigh lower bound**: for any full SVD `D` of `[A | b]` and every `x`,
`FullSVD.tlsLastSingularValue D ^ 2 ≤ ‖A x - b‖₂² / (‖x‖₂² + 1)`. -/
theorem FullSVD.IsFullSVD.tlsLastSingularValue_sq_le_tls_ratio {D : FullSVD m (n + 1)}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hD : D.IsFullSVD (tlsAugmentedMatrix A b.ofLp)) (x : EuclideanSpace ℝ (Fin n)) :
    FullSVD.tlsLastSingularValue D ^ 2 ≤ ‖A.toEuclideanLin x - b‖ ^ 2 / (‖x‖ ^ 2 + 1) := by
  rw [le_div_iff₀ (by positivity), ← sum_sq_snoc_neg_one_eq_norm_sq_add_one x,
    ← sum_sq_tlsAugmentedMatrix_mulVec_snoc_neg_one A b x]
  exact FullSVD.IsFullSVD.tlsLastSingularValue_sq_mul_sum_sq_le hD (Fin.snoc x.ofLp (-1))

/-- **Global TLS infimum lower bound**: `FullSVD.tlsLastSingularValue D ^ 2` bounds below the
global TLS backward-error infimum `{‖E‖_F² + ‖r‖₂² | ∃ x, (A + E) x = b + r}`. -/
theorem FullSVD.IsFullSVD.tlsLastSingularValue_sq_le_sInf_tls {D : FullSVD m (n + 1)}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hD : D.IsFullSVD (tlsAugmentedMatrix A b.ofLp)) :
    FullSVD.tlsLastSingularValue D ^ 2 ≤
      sInf {v : ℝ | ∃ (E : Matrix (Fin m) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin m))
          (x : EuclideanSpace ℝ (Fin n)),
        (A + E).toEuclideanLin x = b + r ∧ v = ‖E‖ ^ 2 + ‖r‖ ^ 2} := by
  rw [sInf_tls_eq_sInf_range A b]
  refine le_csInf ⟨_, 0, rfl⟩ fun _ ⟨x, hx⟩ ↦ ?_
  exact hx ▸ FullSVD.IsFullSVD.tlsLastSingularValue_sq_le_tls_ratio hD x

/-- **Exact Rayleigh attainment when `V_{n+1, n+1} ≠ 0`**: if
`FullSVD.tlsBottomRightScalar D ≠ 0`, then `FullSVD.tlsEuclideanSolution D` achieves the TLS
Rayleigh quotient `FullSVD.tlsLastSingularValue D ^ 2`. -/
theorem FullSVD.IsFullSVD.tls_ratio_tlsEuclideanSolution {D : FullSVD m (n + 1)}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hD : D.IsFullSVD (tlsAugmentedMatrix A b.ofLp))
    (hv : FullSVD.tlsBottomRightScalar D ≠ 0) :
    ‖A.toEuclideanLin (FullSVD.tlsEuclideanSolution D) - b‖ ^ 2 /
        (‖FullSVD.tlsEuclideanSolution D‖ ^ 2 + 1) =
      FullSVD.tlsLastSingularValue D ^ 2 := by
  obtain ⟨hv_norm, hv_act⟩ := FullSVD.IsFullSVD.sum_sq_mulVec_last_col_V hD
  rw [← sum_sq_tlsAugmentedMatrix_mulVec_snoc_neg_one A b (FullSVD.tlsEuclideanSolution D),
    ← sum_sq_snoc_neg_one_eq_norm_sq_add_one (FullSVD.tlsEuclideanSolution D),
    FullSVD.ofLp_tlsEuclideanSolution, FullSVD.snoc_tlsSolution_neg_one hv, Matrix.mulVec_smul]
  have hpull_num : ∑ i : Fin m, (-(FullSVD.tlsBottomRightScalar D)⁻¹ *
      (tlsAugmentedMatrix A b.ofLp *ᵥ fun j ↦ D.V j (Fin.last n)) i) ^ 2 =
        ((FullSVD.tlsBottomRightScalar D)⁻¹) ^ 2 * FullSVD.tlsLastSingularValue D ^ 2 := by
    rw [← hv_act, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpull_den : ∑ j : Fin (n + 1),
      (-(FullSVD.tlsBottomRightScalar D)⁻¹ * D.V j (Fin.last n)) ^ 2 =
        ((FullSVD.tlsBottomRightScalar D)⁻¹) ^ 2 := by
    rw [← mul_one (((FullSVD.tlsBottomRightScalar D)⁻¹) ^ 2), ← hv_norm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simpa only [Pi.smul_apply, smul_eq_mul, hpull_num, hpull_den] using
    mul_div_cancel_left₀ (FullSVD.tlsLastSingularValue D ^ 2) (pow_ne_zero 2 (inv_ne_zero hv))

/-- **Global TLS attainment via right singular vector (`V_{n+1, n+1} ≠ 0`)**: whenever
`FullSVD.tlsBottomRightScalar D ≠ 0`, `FullSVD.tlsLastSingularValue D ^ 2` is the `IsLeast` value
of the global TLS feasible set, attained by
`(tlsPerturbationMatrix A b xhat, tlsPerturbationVec A b xhat)` at
`xhat = FullSVD.tlsEuclideanSolution D`. -/
theorem FullSVD.IsFullSVD.isLeast_tls_of_tlsBottomRightScalar_ne_zero {D : FullSVD m (n + 1)}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hD : D.IsFullSVD (tlsAugmentedMatrix A b.ofLp))
    (hv : FullSVD.tlsBottomRightScalar D ≠ 0) :
    IsLeast
        {v : ℝ | ∃ (E : Matrix (Fin m) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin m))
            (x : EuclideanSpace ℝ (Fin n)),
          (A + E).toEuclideanLin x = b + r ∧ v = ‖E‖ ^ 2 + ‖r‖ ^ 2}
        (FullSVD.tlsLastSingularValue D ^ 2) ∧
      (A + tlsPerturbationMatrix A b (FullSVD.tlsEuclideanSolution D)).toEuclideanLin
          (FullSVD.tlsEuclideanSolution D) =
        b + tlsPerturbationVec A b (FullSVD.tlsEuclideanSolution D) ∧
      ‖tlsPerturbationMatrix A b (FullSVD.tlsEuclideanSolution D)‖ ^ 2 +
          ‖tlsPerturbationVec A b (FullSVD.tlsEuclideanSolution D)‖ ^ 2 =
        FullSVD.tlsLastSingularValue D ^ 2 := by
  let xhat := FullSVD.tlsEuclideanSolution D
  have hfeas := toEuclideanLin_add_tlsPerturbation A b xhat
  have hnorm : ‖tlsPerturbationMatrix A b xhat‖ ^ 2 + ‖tlsPerturbationVec A b xhat‖ ^ 2 =
      FullSVD.tlsLastSingularValue D ^ 2 := by
    rw [frobenius_norm_sq_add_tlsPerturbation A b xhat,
      FullSVD.IsFullSVD.tls_ratio_tlsEuclideanSolution hD hv]
  refine ⟨⟨⟨tlsPerturbationMatrix A b xhat, tlsPerturbationVec A b xhat, xhat, hfeas,
    hnorm.symm⟩, ?_⟩, hfeas, hnorm⟩
  rintro v ⟨E, r, x, hsol, rfl⟩
  exact (FullSVD.IsFullSVD.tlsLastSingularValue_sq_le_tls_ratio hD x).trans
    ((isLeast_tls_fixed A b x).2 ⟨E, r, hsol, rfl⟩)

private lemma false_of_snoc_zero_of_gap {D : FullSVD m (n + 1)} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hD : D.IsFullSVD (tlsAugmentedMatrix A b.ofLp))
    (hgap : ∀ z : EuclideanSpace ℝ (Fin n), z ≠ 0 →
      FullSVD.tlsLastSingularValue D * ‖z‖ < ‖A.toEuclideanLin z‖)
    {w : Fin (n + 1) → ℝ} {z : EuclideanSpace ℝ (Fin n)} (hw : w = Fin.snoc z.ofLp 0)
    (hw_pos : 0 < ∑ j : Fin (n + 1), w j ^ 2)
    (hCw : ∑ i : Fin m, (tlsAugmentedMatrix A b.ofLp *ᵥ w) i ^ 2 =
      FullSVD.tlsLastSingularValue D ^ 2 * ∑ j : Fin (n + 1), w j ^ 2) : False := by
  have hz_sq : ‖z‖ ^ 2 = ∑ j : Fin (n + 1), w j ^ 2 := by
    rw [hw, Fin.sum_univ_castSucc, EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [← hz_sq, h0] at hw_pos; simp at hw_pos
  have hAz_sq : ‖A.toEuclideanLin z‖ ^ 2 = FullSVD.tlsLastSingularValue D ^ 2 * ‖z‖ ^ 2 := by
    rw [hz_sq, ← hCw, hw, tlsAugmentedMatrix_mulVec_snoc, zero_smul, add_zero,
      EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [toLpLin_apply, Real.norm_eq_abs, sq_abs]
  have hsq_lt : (FullSVD.tlsLastSingularValue D * ‖z‖) ^ 2 < ‖A.toEuclideanLin z‖ ^ 2 :=
    pow_lt_pow_left₀ (hgap z hz_ne)
      (mul_nonneg (FullSVD.IsFullSVD.tlsLastSingularValue_nonneg hD) (norm_nonneg z))
      (by decide)
  linarith [hAz_sq, show (FullSVD.tlsLastSingularValue D * ‖z‖) ^ 2 =
    FullSVD.tlsLastSingularValue D ^ 2 * ‖z‖ ^ 2 by ring]

/-- **Golub–Van Loan nonvanishing theorem**: if every nonzero `z : EuclideanSpace ℝ (Fin n)`
satisfies `FullSVD.tlsLastSingularValue D * ‖z‖ < ‖A z‖`, then
`FullSVD.tlsBottomRightScalar D ≠ 0`. -/
theorem FullSVD.IsFullSVD.tlsBottomRightScalar_ne_zero_of_gap {D : FullSVD m (n + 1)}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hD : D.IsFullSVD (tlsAugmentedMatrix A b.ofLp))
    (hgap : ∀ z : EuclideanSpace ℝ (Fin n), z ≠ 0 →
      FullSVD.tlsLastSingularValue D * ‖z‖ < ‖A.toEuclideanLin z‖) :
    FullSVD.tlsBottomRightScalar D ≠ 0 := by
  intro hv0
  obtain ⟨hv_norm, hv_act⟩ := FullSVD.IsFullSVD.sum_sq_mulVec_last_col_V hD
  let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (FullSVD.tlsUpperRightVec D)
  have hv_snoc : (fun j ↦ D.V j (Fin.last n)) = Fin.snoc z.ofLp 0 := by
    rw [← FullSVD.snoc_tlsUpperRightVec_tlsBottomRightScalar D, hv0]
  exact false_of_snoc_zero_of_gap hD hgap hv_snoc (by linarith) (by rw [hv_act, hv_norm, mul_one])

/-- **Strict singular-value separation of `[A | b]` under the gap hypothesis**: when `n < m`,
every leading singular value `D.s k` with `k.1 < n` strictly exceeds
`FullSVD.tlsLastSingularValue D`. -/
theorem FullSVD.IsFullSVD.lt_singularValue_of_gap {D : FullSVD m (n + 1)}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hD : D.IsFullSVD (tlsAugmentedMatrix A b.ofLp))
    (hgap : ∀ z : EuclideanSpace ℝ (Fin n), z ≠ 0 →
      FullSVD.tlsLastSingularValue D * ‖z‖ < ‖A.toEuclideanLin z‖)
    (hm : n < m) {k : Fin (min m (n + 1))} (hk : k.1 < n) :
    FullSVD.tlsLastSingularValue D < D.s k := by
  let kLast : Fin (min m (n + 1)) := ⟨n, Nat.lt_min.2 ⟨hm, Nat.lt_succ_self n⟩⟩
  have hs_ge : FullSVD.tlsLastSingularValue D ≤ D.s k := by
    rw [FullSVD.tlsLastSingularValue_of_lt D hm]; exact hD.2.2.2.1 (le_of_lt hk)
  refine lt_of_le_of_ne hs_ge fun h_eq ↦ ?_
  have hv_ne : FullSVD.tlsBottomRightScalar D ≠ 0 :=
    FullSVD.IsFullSVD.tlsBottomRightScalar_ne_zero_of_gap hD hgap
  let k' : Fin (n + 1) := ⟨k.1, Nat.lt_succ_of_lt hk⟩
  have hk'_ne : k' ≠ Fin.last n := fun h ↦ hk.ne (congrArg (Fin.val : Fin (n + 1) → ℕ) h)
  let α : ℝ := D.V (Fin.last n) (Fin.last n)
  let β : ℝ := D.V (Fin.last n) k'
  let w : Fin (n + 1) → ℝ := α • (fun j ↦ D.V j k') - β • (fun j ↦ D.V j (Fin.last n))
  have hw_last : w (Fin.last n) = 0 := by
    simp only [w, α, β, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ w (Fin.castSucc j))
  have hw_snoc : w = Fin.snoc z.ofLp 0 := by
    ext j; exact Fin.lastCases (by simp [hw_last]) (fun _ ↦ by simp [z]) j
  have hc : D.Vᵀ *ᵥ w = α • Pi.single k' 1 - β • Pi.single (Fin.last n) 1 := by
    dsimp only [w]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
      FullSVD.IsFullSVD.transpose_V_mulVec_col_V hD k',
      FullSVD.IsFullSVD.transpose_V_mulVec_col_V hD (Fin.last n)]
  have hw_sq : ∑ j : Fin (n + 1), w j ^ 2 = α ^ 2 + β ^ 2 := by
    rw [← FullSVD.IsFullSVD.sum_sq_transpose_V_mulVec hD w, hc,
      Fintype.sum_eq_add k' (Fin.last n) hk'_ne]
    · simp [hk'_ne, hk'_ne.symm]
    · rintro l ⟨hl1, hl2⟩; simp [Pi.single_eq_of_ne hl1, Pi.single_eq_of_ne hl2]
  have hk_ne_last : k ≠ kLast := fun h ↦ hk.ne (congrArg (Fin.val : Fin (min m (n + 1)) → ℕ) h)
  have hCw_sq : ∑ i : Fin m, (tlsAugmentedMatrix A b.ofLp *ᵥ w) i ^ 2 =
      FullSVD.tlsLastSingularValue D ^ 2 * ∑ j : Fin (n + 1), w j ^ 2 := by
    rw [hw_sq, FullSVD.IsFullSVD.sum_sq_mulVec_eq hD w, hc, Fintype.sum_eq_add k kLast hk_ne_last]
    · have hck : Fin.castLE (min_le_right m (n + 1)) k = k' := Fin.ext rfl
      have hcl : Fin.castLE (min_le_right m (n + 1)) kLast = Fin.last n := Fin.ext rfl
      rw [hck, hcl, ← h_eq, ← FullSVD.tlsLastSingularValue_of_lt D hm]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
        Pi.single_eq_of_ne hk'_ne, Pi.single_eq_of_ne hk'_ne.symm]; ring
    · rintro l ⟨hl1, hl2⟩
      have hc1 : Fin.castLE (min_le_right m (n + 1)) l ≠ k' := fun h ↦
        hl1 (Fin.ext (congrArg (Fin.val : Fin (n + 1) → ℕ) h))
      have hc2 : Fin.castLE (min_le_right m (n + 1)) l ≠ Fin.last n := fun h ↦
        hl2 (Fin.ext (congrArg (Fin.val : Fin (n + 1) → ℕ) h))
      simp [Pi.single_eq_of_ne hc1, Pi.single_eq_of_ne hc2]
  have hα_pos : 0 < α ^ 2 := sq_pos_of_ne_zero hv_ne
  exact false_of_snoc_zero_of_gap hD hgap hw_snoc (by rw [hw_sq]; positivity) hCw_sq

/-- **Golub–Van Loan global uniqueness theorem**: under the strict singular-value gap hypothesis,
`FullSVD.tlsEuclideanSolution D` is the unique vector whose TLS Rayleigh quotient does not exceed
`FullSVD.tlsLastSingularValue D ^ 2`. -/
theorem FullSVD.IsFullSVD.eq_tlsEuclideanSolution_of_tls_ratio_le_of_gap {D : FullSVD m (n + 1)}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hD : D.IsFullSVD (tlsAugmentedMatrix A b.ofLp))
    (hgap : ∀ z : EuclideanSpace ℝ (Fin n), z ≠ 0 →
      FullSVD.tlsLastSingularValue D * ‖z‖ < ‖A.toEuclideanLin z‖)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖A.toEuclideanLin x - b‖ ^ 2 / (‖x‖ ^ 2 + 1) ≤ FullSVD.tlsLastSingularValue D ^ 2 ↔
      x = FullSVD.tlsEuclideanSolution D := by
  have hv : FullSVD.tlsBottomRightScalar D ≠ 0 :=
    FullSVD.IsFullSVD.tlsBottomRightScalar_ne_zero_of_gap hD hgap
  refine ⟨fun hle ↦ ?_,
    fun hx ↦ by rw [hx, FullSVD.IsFullSVD.tls_ratio_tlsEuclideanSolution hD hv]⟩
  by_cases hm : n < m
  · have hmin : min m (n + 1) = n + 1 := min_eq_right (Nat.succ_le_of_lt hm)
    let w : Fin (n + 1) → ℝ := Fin.snoc x.ofLp (-1)
    let c : Fin (n + 1) → ℝ := D.Vᵀ *ᵥ w
    have hw_le : ∑ i : Fin m, (tlsAugmentedMatrix A b.ofLp *ᵥ w) i ^ 2 ≤
        FullSVD.tlsLastSingularValue D ^ 2 * ∑ j : Fin (n + 1), w j ^ 2 := by
      rw [sum_sq_tlsAugmentedMatrix_mulVec_snoc_neg_one, sum_sq_snoc_neg_one_eq_norm_sq_add_one]
      exact (div_le_iff₀ (by positivity)).mp hle
    have hreindex : ∑ j : Fin (n + 1), w j ^ 2 =
        ∑ k : Fin (min m (n + 1)), c (Fin.castLE (min_le_right m (n + 1)) k) ^ 2 := by
      rw [← FullSVD.IsFullSVD.sum_sq_transpose_V_mulVec hD w]
      exact Fintype.sum_equiv (finCongr hmin.symm) _ _ fun _ ↦ rfl
    rw [FullSVD.IsFullSVD.sum_sq_mulVec_eq hD w, hreindex, Finset.mul_sum] at hw_le
    have hdiff_le : ∑ k : Fin (min m (n + 1)),
        (D.s k ^ 2 - FullSVD.tlsLastSingularValue D ^ 2) *
          c (Fin.castLE (min_le_right m (n + 1)) k) ^ 2 ≤ 0 := by
      simpa only [sub_mul, Finset.sum_sub_distrib, sub_nonpos] using hw_le
    let kLast : Fin (min m (n + 1)) := ⟨n, Nat.lt_min.2 ⟨hm, Nat.lt_succ_self n⟩⟩
    have hterm_nn : ∀ k ∈ (Finset.univ : Finset (Fin (min m (n + 1)))),
        0 ≤ (D.s k ^ 2 - FullSVD.tlsLastSingularValue D ^ 2) *
          c (Fin.castLE (min_le_right m (n + 1)) k) ^ 2 := by
      intro k _
      have hk_le : k ≤ kLast := Nat.lt_succ_iff.mp (lt_of_lt_of_le k.2 (min_le_right m (n + 1)))
      have hs_le : FullSVD.tlsLastSingularValue D ≤ D.s k := by
        rw [FullSVD.tlsLastSingularValue_of_lt D hm]; exact hD.2.2.2.1 hk_le
      exact mul_nonneg (sub_nonneg.mpr
        (pow_le_pow_left₀ (FullSVD.IsFullSVD.tlsLastSingularValue_nonneg hD) hs_le 2))
        (sq_nonneg _)
    have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp
      (le_antisymm hdiff_le (Finset.sum_nonneg hterm_nn))
    let γ : ℝ := c (Fin.last n)
    have hc_single : c = γ • Pi.single (Fin.last n) 1 := by
      ext j; by_cases hj : j = Fin.last n
      · subst hj; simp [γ]
      · have hj_lt : j.1 < n :=
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2) (fun h ↦ hj (Fin.ext h))
        let k : Fin (min m (n + 1)) := ⟨j.1, Nat.lt_min.2 ⟨lt_trans hj_lt hm, j.2⟩⟩
        have hsq_pos : 0 < D.s k ^ 2 - FullSVD.tlsLastSingularValue D ^ 2 :=
          sub_pos.mpr (pow_lt_pow_left₀
            (FullSVD.IsFullSVD.lt_singularValue_of_gap hD hgap hm hj_lt)
            (FullSVD.IsFullSVD.tlsLastSingularValue_nonneg hD) (by decide))
        have hz := hall_zero k (Finset.mem_univ k)
        rw [show Fin.castLE (min_le_right m (n + 1)) k = j from Fin.ext rfl] at hz
        have hcj : c j = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left hsq_pos.ne')
        simp [hcj, Pi.single_eq_of_ne hj]
    have hVVt : D.V * D.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin (n + 1)) ℝ).mp hD.2.1
    have hw_col : w = γ • (fun j ↦ D.V j (Fin.last n)) := by
      calc w = (D.V * D.Vᵀ) *ᵥ w := by rw [hVVt, Matrix.one_mulVec]
        _ = D.V *ᵥ (γ • Pi.single (Fin.last n) 1) := by
          rw [← Matrix.mulVec_mulVec]; exact congrArg (D.V *ᵥ ·) hc_single
        _ = γ • (fun j ↦ D.V j (Fin.last n)) := by
          rw [Matrix.mulVec_smul, Matrix.mulVec_single]; ext j; simp
    have hγ : γ = -(FullSVD.tlsBottomRightScalar D)⁻¹ := by
      have hl : -1 = γ * FullSVD.tlsBottomRightScalar D := by
        simpa only [w, Fin.snoc_last, Pi.smul_apply, smul_eq_mul,
          FullSVD.tlsBottomRightScalar_def] using congrFun hw_col (Fin.last n)
      exact mul_right_cancel₀ hv (by rw [← hl, neg_mul, inv_mul_cancel₀ hv])
    apply WithLp.ofLp_injective 2; ext j
    have hj := congrFun hw_col (Fin.castSucc j)
    simp only [w, Fin.snoc_castSucc, hγ, Pi.smul_apply, smul_eq_mul,
      FullSVD.ofLp_tlsEuclideanSolution, FullSVD.tlsSolution_apply,
      FullSVD.tlsUpperRightVec_apply] at hj ⊢
    linarith
  · have hs0 : FullSVD.tlsLastSingularValue D = 0 :=
      FullSVD.tlsLastSingularValue_of_le D (not_lt.mp hm)
    have hden1 : 0 < ‖x‖ ^ 2 + 1 := by positivity
    have hx_sub : A.toEuclideanLin x - b = 0 := by
      rw [hs0, zero_pow (by decide), div_le_iff₀ hden1, zero_mul] at hle
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
    have hxhat_sub : A.toEuclideanLin (FullSVD.tlsEuclideanSolution D) - b = 0 := by
      have hrat := FullSVD.IsFullSVD.tls_ratio_tlsEuclideanSolution hD hv
      have hden2 : 0 < ‖FullSVD.tlsEuclideanSolution D‖ ^ 2 + 1 := by positivity
      rw [hs0, zero_pow (by decide), div_eq_zero_iff] at hrat
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hrat.resolve_right hden2.ne'))
    have hker : A.toEuclideanLin (x - FullSVD.tlsEuclideanSolution D) = 0 := by
      rw [map_sub, sub_eq_zero.mp hx_sub, sub_eq_zero.mp hxhat_sub, sub_self]
    by_contra hne
    have hlt := hgap (x - FullSVD.tlsEuclideanSolution D) (sub_ne_zero.mpr hne)
    rw [hs0, zero_mul, hker, norm_zero] at hlt
    exact lt_irrefl 0 hlt

/-- **Invariance of `PaperLib.Matrix.FullSVD.tlsSolution` across full SVDs**: under the strict
singular-value gap hypothesis, any two full SVDs `D₁` and `D₂` of `[A | b]` produce the identical
TLS estimator. -/
theorem FullSVD.IsFullSVD.tlsSolution_unique_of_gap {D₁ D₂ : FullSVD m (n + 1)}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hD₁ : D₁.IsFullSVD (tlsAugmentedMatrix A b.ofLp))
    (hD₂ : D₂.IsFullSVD (tlsAugmentedMatrix A b.ofLp))
    (hgap : ∀ z : EuclideanSpace ℝ (Fin n), z ≠ 0 →
      FullSVD.tlsLastSingularValue D₁ * ‖z‖ < ‖A.toEuclideanLin z‖) :
    FullSVD.tlsSolution D₁ = FullSVD.tlsSolution D₂ := by
  have hs_eq := FullSVD.IsFullSVD.tlsLastSingularValue_unique hD₁ hD₂
  have hv₂ := FullSVD.IsFullSVD.tlsBottomRightScalar_ne_zero_of_gap hD₂
    (by simpa only [← hs_eq] using hgap)
  have hrat₂ : ‖A.toEuclideanLin (FullSVD.tlsEuclideanSolution D₂) - b‖ ^ 2 /
      (‖FullSVD.tlsEuclideanSolution D₂‖ ^ 2 + 1) ≤ FullSVD.tlsLastSingularValue D₁ ^ 2 := by
    rw [FullSVD.IsFullSVD.tls_ratio_tlsEuclideanSolution hD₂ hv₂, hs_eq]
  exact (congrArg WithLp.ofLp
    ((FullSVD.IsFullSVD.eq_tlsEuclideanSolution_of_tls_ratio_le_of_gap hD₁ hgap
      (FullSVD.tlsEuclideanSolution D₂)).mp hrat₂)).symm

/-- Under the strict singular-value gap hypothesis, every full SVD `D` of `[A | b]` agrees with
`PaperLib.Matrix.tlsSvdSolution A b.ofLp`. -/
theorem FullSVD.IsFullSVD.tlsSolution_eq_tlsSvdSolution_of_gap {D : FullSVD m (n + 1)}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hD : D.IsFullSVD (tlsAugmentedMatrix A b.ofLp))
    (hgap : ∀ z : EuclideanSpace ℝ (Fin n), z ≠ 0 →
      FullSVD.tlsLastSingularValue D * ‖z‖ < ‖A.toEuclideanLin z‖) :
    FullSVD.tlsSolution D = tlsSvdSolution A b.ofLp :=
  FullSVD.IsFullSVD.tlsSolution_unique_of_gap hD (isFullSVD_canonicalFullSVD _) hgap

/-- **Noiseless exact recovery**: if `A.mulVec` is injective and `b = A *ᵥ x₀`, then for every
full SVD `D` of `tlsAugmentedMatrix A b`, `FullSVD.tlsLastSingularValue D = 0`,
`FullSVD.tlsBottomRightScalar D ≠ 0`, and `FullSVD.tlsSolution D = x₀`. -/
theorem FullSVD.IsFullSVD.tlsSolution_eq_of_mulVec_eq {D : FullSVD m (n + 1)}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x₀ : Fin n → ℝ}
    (hD : D.IsFullSVD (tlsAugmentedMatrix A b)) (hinj : Function.Injective A.mulVec)
    (hb : b = A *ᵥ x₀) :
    FullSVD.tlsLastSingularValue D = 0 ∧ FullSVD.tlsBottomRightScalar D ≠ 0 ∧
      FullSVD.tlsSolution D = x₀ := by
  let bE : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 b
  let x₀E : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x₀
  have hD' : D.IsFullSVD (tlsAugmentedMatrix A bE.ofLp) := hD
  have hAx₀ : A.toEuclideanLin x₀E = bE :=
    WithLp.ofLp_injective 2 (by simpa only [toLpLin_apply] using hb.symm)
  have hs0 : FullSVD.tlsLastSingularValue D = 0 := by
    have hle := FullSVD.IsFullSVD.tlsLastSingularValue_sq_le_tls_ratio hD' x₀E
    rw [hAx₀, sub_self, norm_zero, zero_pow (by decide), zero_div] at hle
    exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
  have hgap : ∀ z : EuclideanSpace ℝ (Fin n), z ≠ 0 →
      FullSVD.tlsLastSingularValue D * ‖z‖ < ‖A.toEuclideanLin z‖ := by
    intro z hz; rw [hs0, zero_mul, norm_pos_iff]; intro hAz
    have h0 : A *ᵥ z.ofLp = A *ᵥ 0 := by
      rw [Matrix.mulVec_zero]
      simpa only [toLpLin_apply, WithLp.ofLp_zero] using congrArg WithLp.ofLp hAz
    exact hz (WithLp.ofLp_injective 2 (hinj h0))
  have hv := FullSVD.IsFullSVD.tlsBottomRightScalar_ne_zero_of_gap hD' hgap
  have hrat : ‖A.toEuclideanLin x₀E - bE‖ ^ 2 / (‖x₀E‖ ^ 2 + 1) ≤
      FullSVD.tlsLastSingularValue D ^ 2 := by
    rw [hAx₀, sub_self, norm_zero, zero_pow (by decide), zero_div]; exact sq_nonneg _
  exact ⟨hs0, hv, (congrArg WithLp.ofLp
    ((FullSVD.IsFullSVD.eq_tlsEuclideanSolution_of_tls_ratio_le_of_gap hD' hgap x₀E).mp
      hrat)).symm⟩

/-- Canonical `PaperLib.Matrix.tlsSvdSolution` recovery for noiseless injective systems
`b = A *ᵥ x₀`. -/
theorem tlsSvdSolution_eq_of_mulVec_eq {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x₀ : Fin n → ℝ} (hinj : Function.Injective A.mulVec) (hb : b = A *ᵥ x₀) :
    tlsSvdSolution A b = x₀ :=
  (FullSVD.IsFullSVD.tlsSolution_eq_of_mulVec_eq
    (isFullSVD_canonicalFullSVD (tlsAugmentedMatrix A b)) hinj hb).2.2

/-- **Errors-in-variables singular-value bound**: if `(A + E) x₀ = b + r`, then
`FullSVD.tlsLastSingularValue D ^ 2 ≤ ‖E‖_F² + ‖r‖₂²`. -/
theorem FullSVD.IsFullSVD.tlsLastSingularValue_sq_le_of_perturbed_eq {D : FullSVD m (n + 1)}
    {A E : Matrix (Fin m) (Fin n) ℝ} {b r : EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hD : D.IsFullSVD (tlsAugmentedMatrix A b.ofLp))
    (hsol : (A + E).toEuclideanLin x₀ = b + r) :
    FullSVD.tlsLastSingularValue D ^ 2 ≤ ‖E‖ ^ 2 + ‖r‖ ^ 2 :=
  (FullSVD.IsFullSVD.tlsLastSingularValue_sq_le_tls_ratio hD x₀).trans
    ((isLeast_tls_fixed A b x₀).2 ⟨E, r, hsol, rfl⟩)

/-- **Quantitative errors-in-variables perturbation bound**: if `(A + E) x₀ = b + r`,
`FullSVD.tlsBottomRightScalar D ≠ 0`, and `σ * ‖z‖ ≤ ‖A z‖` for all `z`, then
`σ * ‖FullSVD.tlsEuclideanSolution D - x₀‖` is bounded by
`√(‖E‖_F² + ‖r‖₂²) * (√(‖x₀‖₂² + 1) + √(‖FullSVD.tlsEuclideanSolution D‖₂² + 1))`. -/
theorem FullSVD.IsFullSVD.norm_tlsEuclideanSolution_sub_le_of_perturbed_eq
    {D : FullSVD m (n + 1)} {A E : Matrix (Fin m) (Fin n) ℝ} {b r : EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    (hD : D.IsFullSVD (tlsAugmentedMatrix A b.ofLp))
    (hv : FullSVD.tlsBottomRightScalar D ≠ 0)
    (hsol : (A + E).toEuclideanLin x₀ = b + r)
    (hσ : ∀ z : EuclideanSpace ℝ (Fin n), σ * ‖z‖ ≤ ‖A.toEuclideanLin z‖) :
    σ * ‖FullSVD.tlsEuclideanSolution D - x₀‖ ≤
      Real.sqrt (‖E‖ ^ 2 + ‖r‖ ^ 2) *
        (Real.sqrt (‖x₀‖ ^ 2 + 1) + Real.sqrt (‖FullSVD.tlsEuclideanSolution D‖ ^ 2 + 1)) := by
  let xhat := FullSVD.tlsEuclideanSolution D
  have hs_le := FullSVD.IsFullSVD.tlsLastSingularValue_sq_le_of_perturbed_eq hD hsol
  have hE_nn : 0 ≤ ‖E‖ ^ 2 + ‖r‖ ^ 2 := by positivity
  have hxhat_sq : ‖A.toEuclideanLin xhat - b‖ ^ 2 ≤ (‖E‖ ^ 2 + ‖r‖ ^ 2) * (‖xhat‖ ^ 2 + 1) := by
    have hden : 0 < ‖xhat‖ ^ 2 + 1 := by positivity
    rw [(div_eq_iff hden.ne').mp (FullSVD.IsFullSVD.tls_ratio_tlsEuclideanSolution hD hv)]
    exact mul_le_mul_of_nonneg_right hs_le hden.le
  have hxhat_le : ‖A.toEuclideanLin xhat - b‖ ≤
      Real.sqrt (‖E‖ ^ 2 + ‖r‖ ^ 2) * Real.sqrt (‖xhat‖ ^ 2 + 1) := by
    rw [← Real.sqrt_mul hE_nn]; exact Real.le_sqrt_of_sq_le hxhat_sq
  have hx₀_le : ‖A.toEuclideanLin x₀ - b‖ ≤
      Real.sqrt (‖E‖ ^ 2 + ‖r‖ ^ 2) * Real.sqrt (‖x₀‖ ^ 2 + 1) := by
    rw [← Real.sqrt_mul hE_nn]
    exact Real.le_sqrt_of_sq_le (sq_norm_sub_le_frobenius_sq_add_norm_sq A b hsol)
  have htri : ‖A.toEuclideanLin (xhat - x₀)‖ ≤
      ‖A.toEuclideanLin xhat - b‖ + ‖A.toEuclideanLin x₀ - b‖ := by
    rw [show A.toEuclideanLin (xhat - x₀) =
      (A.toEuclideanLin xhat - b) - (A.toEuclideanLin x₀ - b) by rw [map_sub]; abel]
    exact norm_sub_le _ _
  calc σ * ‖xhat - x₀‖
      ≤ ‖A.toEuclideanLin (xhat - x₀)‖ := hσ (xhat - x₀)
    _ ≤ ‖A.toEuclideanLin xhat - b‖ + ‖A.toEuclideanLin x₀ - b‖ := htri
    _ ≤ Real.sqrt (‖E‖ ^ 2 + ‖r‖ ^ 2) * Real.sqrt (‖xhat‖ ^ 2 + 1) +
          Real.sqrt (‖E‖ ^ 2 + ‖r‖ ^ 2) * Real.sqrt (‖x₀‖ ^ 2 + 1) := add_le_add hxhat_le hx₀_le
    _ = Real.sqrt (‖E‖ ^ 2 + ‖r‖ ^ 2) *
          (Real.sqrt (‖x₀‖ ^ 2 + 1) + Real.sqrt (‖xhat‖ ^ 2 + 1)) := by ring

end RayleighAndAttainment

section Witnesses

open scoped _root_.Matrix.Norms.Frobenius

/-- Explicit `3 × 2` overdetermined multi-column recovery witness: for
`A = Matrix.of ![![1, 0], ![0, 1], ![1, 1]]` and `x₀ = ![2, -3]`, `A.mulVec` is injective,
`A *ᵥ x₀ = ![2, -3, -1]`, and `PaperLib.Matrix.tlsSvdSolution A ![2, -3, -1]` recovers `x₀`
exactly. -/
theorem exists_tlsSvdSolution_recovery_fin_three_by_two :
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![1, 1]]
    let x₀ : Fin 2 → ℝ := ![2, -3]
    let b : Fin 3 → ℝ := ![2, -3, -1]
    Function.Injective A.mulVec ∧ x₀ ≠ 0 ∧ b = A *ᵥ x₀ ∧ tlsSvdSolution A b = x₀ := by
  intro A x₀ b
  have hinj : Function.Injective A.mulVec := by
    intro u v huv
    have h0 := congrFun huv 0; have h1 := congrFun huv 1
    simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero, zero_add] at h0 h1
    ext j; fin_cases j; exacts [h0, h1]
  have hx₀_ne : x₀ ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num [x₀] at h0
  have hb : b = A *ᵥ x₀ := by
    ext i; fin_cases i <;> norm_num [A, x₀, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ⟨hinj, hx₀_ne, hb, tlsSvdSolution_eq_of_mulVec_eq hinj hb⟩

/-- Classical `2 × 1` Golub–Van Loan sharpness witness (`A = Matrix.of ![![1], ![0]]`,
`b = ![0, 2]`): `[A | b]` admits an explicit full SVD `D` with `FullSVD.tlsLastSingularValue D = 1`
equal to `‖A e₁‖` (violating the strict singular-value gap), `FullSVD.tlsBottomRightScalar D = 0`,
and `FullSVD.tlsLastSingularValue D ^ 2 < ‖A x - b‖₂² / (‖x‖₂² + 1)` for every `x`. -/
theorem exists_tlsBottomRightScalar_eq_zero_fin_two_by_one :
    let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![0]]
    let b : Fin 2 → ℝ := ![(0 : ℝ), 2]
    let bE : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 b
    ∃ D : FullSVD 2 2,
      D.IsFullSVD (tlsAugmentedMatrix A b) ∧
      FullSVD.tlsLastSingularValue D = 1 ∧
      ‖A.toEuclideanLin (WithLp.toLp 2 ![1])‖ = FullSVD.tlsLastSingularValue D *
        ‖(WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1))‖ ∧
      FullSVD.tlsBottomRightScalar D = 0 ∧
      ∀ x : EuclideanSpace ℝ (Fin 1),
        FullSVD.tlsLastSingularValue D ^ 2 < ‖A.toEuclideanLin x - bE‖ ^ 2 / (‖x‖ ^ 2 + 1) := by
  intro A b bE
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
  let s : Fin (min 2 2) → ℝ := ![(2 : ℝ), 1]
  let D : FullSVD 2 2 := ⟨J, s, J⟩
  have hJ_orth : J ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ]
    ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]
  have hs_nonneg : ∀ i : Fin (min 2 2), 0 ≤ s i := by
    intro i; change 0 ≤ (![(2 : ℝ), 1] : Fin 2 → ℝ) i; fin_cases i <;> norm_num
  have hs_anti : Antitone s := by
    intro i j hij
    change (![(2 : ℝ), 1] : Fin 2 → ℝ) j ≤ (![(2 : ℝ), 1] : Fin 2 → ℝ) i
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have heval : tlsAugmentedMatrix A b = D.eval := by
    ext i j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · rw [tlsAugmentedMatrix_apply_last, FullSVD.eval_def, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> simp [b, D, J, s]
    · fin_cases k
      rw [tlsAugmentedMatrix_apply_castSucc, FullSVD.eval_def, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> simp [A, D, J, s]
  have hD : D.IsFullSVD (tlsAugmentedMatrix A b) := ⟨hJ_orth, hJ_orth, hs_nonneg, hs_anti, heval⟩
  have hlast : FullSVD.tlsLastSingularValue D = 1 := by
    rw [FullSVD.tlsLastSingularValue_of_lt D (by decide)]; rfl
  have hgap_fail : ‖A.toEuclideanLin (WithLp.toLp 2 ![1])‖ =
      FullSVD.tlsLastSingularValue D * ‖(WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1))‖ := by
    have he1 : ‖(WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1))‖ = 1 :=
      (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simp)
    have hAe1 : ‖A.toEuclideanLin (WithLp.toLp 2 ![1])‖ = 1 :=
      (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
        (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [A, toLpLin_apply])
    rw [hAe1, hlast, he1, mul_one]
  refine ⟨D, hD, hlast, hgap_fail, rfl, fun x ↦ ?_⟩
  rw [hlast, one_pow, lt_div_iff₀ (by positivity), one_mul]
  have hx_sq : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hnum_sq : ‖A.toEuclideanLin x - bE‖ ^ 2 = x.ofLp 0 ^ 2 + 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [A, bE, b, PiLp.sub_apply, toLpLin_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_unique, Fin.default_eq_zero, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul, zero_mul, Real.norm_eq_abs, sq_abs]
    ring
  linarith

end Witnesses

end PaperLib.Matrix
