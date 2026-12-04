module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Nat.Dist
public import PaperLib.Statistics.TimeSeries.BeveridgeNelson
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm
import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
import PaperLib.Probability.SpikedSampleCovariance.OperatorNormBounds
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Sample Autocovariance Matrices, Orthogonal Loading Reduction, and Causal Toeplitz Convolutions

This module develops deterministic matrix-algebraic and probabilistic tools for multivariate
time-series analysis, factor models, and causal linear processes:

1. **Lag-window and sample autocovariance matrices** (`Matrix.lagWindowMatrix`,
   `Matrix.scaledLagWindowMatrix`, `Matrix.sampleAutocovMatrix`,
   `Matrix.symmSampleAutocovMatrix`): exact factorization of the lag-`τ` sample autocovariance
   matrix into scaled lag-window matrices, positive semidefiniteness of the symmetrized sample
   autocovariance matrix, orthogonal transformation laws, and spectral invariance of sorted
   eigenvalues under orthogonal coordinate changes.
2. **Canonical orthogonal loading reduction** (`Matrix.canonicalLoadingMatrix`,
   `Matrix.exists_orthogonal_canonical_loading`): reduction of a column-orthogonal factor loading
   matrix `L ∈ ℝ^{(K + p) × K}` satisfying `Lᵀ L = diag(σ₁², …, σ_K²)` with `σᵢ > 0` to its
   canonical top-diagonal form via an orthogonal matrix `Q ∈ O(K + p)`.
3. **Block decomposition of split sample autocovariance matrices**
   (`Matrix.sampleAutocovMatrix_sumElim`): exact `2 × 2` block representation for concatenated
   multivariate series `Sum.elim (X t) (E t)`.
4. **Truncated causal convolution matrices** (`Matrix.truncatedCausalConvMatrix`): action on
   innovation vectors, exact banded Toeplitz formula for the Gram matrix `Φᵀ Φ`, and uniform
   Euclidean operator-norm bounds by the squared `ℓ¹` norm of the filter.
5. **Linear-process lag-`τ` autocovariance** (`ProbabilityTheory.linearProcessAutocov`):
   summability, zero-lag identity, `ℓ¹`-norm bounds, and exact lag-`τ` second-moment formula
   for causal linear processes driven by weak white noise.
6. **Non-degenerate finite-dimensional witnesses**: explicit `Fin 2` and `Fin 3` witnesses for
   orthogonal loading reduction, sample autocovariance factorization, and the Toeplitz Gram
   operator-norm bound.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Matrix.lagWindowMatrix`, `Matrix.scaledLagWindowMatrix`, `Matrix.sampleAutocovMatrix`,
  `Matrix.symmSampleAutocovMatrix`
- `Matrix.sampleAutocovMatrix_eq_mul_transpose`, `Matrix.posSemidef_symmSampleAutocovMatrix`,
  `Matrix.isHermitian_symmSampleAutocovMatrix`
- `Matrix.sampleAutocovMatrix_orthogonal`, `Matrix.symmSampleAutocovMatrix_orthogonal`,
  `Matrix.eigenvalues₀_symmSampleAutocovMatrix_orthogonal`
- `Matrix.canonicalLoadingMatrix`, `Matrix.exists_orthogonal_canonical_loading`
- `Matrix.sampleAutocovMatrix_sumElim`
- `Matrix.truncatedCausalConvMatrix`, `Matrix.truncatedCausalConvMatrix_vecMul`,
  `Matrix.truncatedCausalConvMatrix_gram_isSymm`, `Matrix.truncatedCausalConvMatrix_gram_apply`,
  `Matrix.l2_opNorm_truncatedCausalConvMatrix_le`,
  `Matrix.l2_opNorm_truncatedCausalConvMatrix_gram_le`,
  `Matrix.l2_opNorm_truncatedCausalConvMatrix_gram_le_tsum_sq`
- `ProbabilityTheory.linearProcessAutocov`, `ProbabilityTheory.summable_mul_shift_of_summable_abs`,
  `ProbabilityTheory.summable_sq_of_summable_abs_filter`,
  `ProbabilityTheory.linearProcessAutocov_zero`,
  `ProbabilityTheory.abs_linearProcessAutocov_le_linearProcessAutocov_zero`,
  `ProbabilityTheory.abs_linearProcessAutocov_le_tsum_sq`,
  `ProbabilityTheory.IsWhiteNoise.integral_causalLinearProcess_mul_shift`,
  `ProbabilityTheory.integral_causalLinearProcess_mul_shift`

## Formalization notes

None.
-/

public section

open scoped BigOperators Matrix.Norms.L2Operator

namespace Matrix

/-! ### Section 1: Lag-window and sample autocovariance matrices -/

/-- Lag-window data matrix whose column `t : Fin (T - τ)` is the observation vector
`Y (t + offset)`. -/
def lagWindowMatrix {d : Type*} (Y : ℕ → d → ℝ) (T τ offset : ℕ) :
    Matrix d (Fin (T - τ)) ℝ :=
  Matrix.of fun i t ↦ Y (t.1 + offset) i

/-- Unfolding identity for `Matrix.lagWindowMatrix`. -/
theorem lagWindowMatrix_def {d : Type*} (Y : ℕ → d → ℝ) (T τ offset : ℕ) :
    lagWindowMatrix Y T τ offset = Matrix.of fun i t ↦ Y (t.1 + offset) i := by rfl

/-- Entrywise evaluation of `Matrix.lagWindowMatrix`. -/
@[simp]
theorem lagWindowMatrix_apply {d : Type*} (Y : ℕ → d → ℝ) (T τ offset : ℕ)
    (i : d) (t : Fin (T - τ)) :
    lagWindowMatrix Y T τ offset i t = Y (t.1 + offset) i := by rfl

/-- Scaled lag-window data matrix `T⁻¹/² • lagWindowMatrix Y T τ offset`. -/
noncomputable def scaledLagWindowMatrix {d : Type*} (Y : ℕ → d → ℝ) (T τ offset : ℕ) :
    Matrix d (Fin (T - τ)) ℝ :=
  (Real.sqrt (T : ℝ))⁻¹ • lagWindowMatrix Y T τ offset

/-- Unfolding identity for `Matrix.scaledLagWindowMatrix`. -/
theorem scaledLagWindowMatrix_def {d : Type*} (Y : ℕ → d → ℝ) (T τ offset : ℕ) :
    scaledLagWindowMatrix Y T τ offset =
      (Real.sqrt (T : ℝ))⁻¹ • lagWindowMatrix Y T τ offset := by rfl

/-- Entrywise evaluation of `Matrix.scaledLagWindowMatrix`. -/
@[simp]
theorem scaledLagWindowMatrix_apply {d : Type*} (Y : ℕ → d → ℝ) (T τ offset : ℕ)
    (i : d) (t : Fin (T - τ)) :
    scaledLagWindowMatrix Y T τ offset i t = (Real.sqrt (T : ℝ))⁻¹ * Y (t.1 + offset) i := by rfl

/-- Multivariate lag-`τ` sample autocovariance matrix
`T⁻¹ ∑_{t=0}^{T - τ - 1} Y_{t + τ} Y_tᵀ`. -/
noncomputable def sampleAutocovMatrix {d : Type*} (Y : ℕ → d → ℝ) (T τ : ℕ) : Matrix d d ℝ :=
  (T : ℝ)⁻¹ • ∑ t : Fin (T - τ), vecMulVec (Y (t.1 + τ)) (Y t.1)

/-- Unfolding identity for `Matrix.sampleAutocovMatrix`. -/
theorem sampleAutocovMatrix_def {d : Type*} (Y : ℕ → d → ℝ) (T τ : ℕ) :
    sampleAutocovMatrix Y T τ =
      (T : ℝ)⁻¹ • ∑ t : Fin (T - τ), vecMulVec (Y (t.1 + τ)) (Y t.1) := by rfl

/-- Entrywise evaluation of `Matrix.sampleAutocovMatrix`. -/
@[simp]
theorem sampleAutocovMatrix_apply {d : Type*} (Y : ℕ → d → ℝ) (T τ : ℕ) (i j : d) :
    sampleAutocovMatrix Y T τ i j =
      (T : ℝ)⁻¹ * ∑ t : Fin (T - τ), Y (t.1 + τ) i * Y t.1 j := by
  simp [sampleAutocovMatrix_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Symmetrized lag-`τ` sample autocovariance matrix `Σ̂_τ Σ̂_τᵀ`. -/
noncomputable def symmSampleAutocovMatrix {d : Type*} [Fintype d] (Y : ℕ → d → ℝ) (T τ : ℕ) :
    Matrix d d ℝ :=
  sampleAutocovMatrix Y T τ * (sampleAutocovMatrix Y T τ)ᵀ

/-- Unfolding identity for `Matrix.symmSampleAutocovMatrix`. -/
theorem symmSampleAutocovMatrix_def {d : Type*} [Fintype d] (Y : ℕ → d → ℝ) (T τ : ℕ) :
    symmSampleAutocovMatrix Y T τ =
      sampleAutocovMatrix Y T τ * (sampleAutocovMatrix Y T τ)ᵀ := by rfl

/-- Entrywise evaluation of `Matrix.symmSampleAutocovMatrix`. -/
@[simp]
theorem symmSampleAutocovMatrix_apply {d : Type*} [Fintype d]
    (Y : ℕ → d → ℝ) (T τ : ℕ) (i j : d) :
    symmSampleAutocovMatrix Y T τ i j =
      ∑ k : d, sampleAutocovMatrix Y T τ i k * sampleAutocovMatrix Y T τ j k := by
  simp [symmSampleAutocovMatrix_def, Matrix.mul_apply]

/-- Exact factorization of the lag-`τ` sample autocovariance matrix as the product of the
lagged and unlagged scaled lag-window matrices. Holds for every `T : ℕ` including `T = 0`. -/
theorem sampleAutocovMatrix_eq_mul_transpose {d : Type*} (Y : ℕ → d → ℝ) (T τ : ℕ) :
    sampleAutocovMatrix Y T τ =
      scaledLagWindowMatrix Y T τ τ * (scaledLagWindowMatrix Y T τ 0)ᵀ := by
  ext i j
  rw [sampleAutocovMatrix_apply, Matrix.mul_apply]
  have hsq : (Real.sqrt (T : ℝ))⁻¹ * (Real.sqrt (T : ℝ))⁻¹ = (T : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg T)]
  rw [← hsq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [Matrix.transpose_apply, scaledLagWindowMatrix_apply, add_zero]
  ring

/-- The symmetrized lag-`τ` sample autocovariance matrix is positive semidefinite. -/
theorem posSemidef_symmSampleAutocovMatrix {d : Type*} [Fintype d]
    (Y : ℕ → d → ℝ) (T τ : ℕ) :
    (symmSampleAutocovMatrix Y T τ).PosSemidef := by
  rw [symmSampleAutocovMatrix_def]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (sampleAutocovMatrix Y T τ)

/-- The symmetrized lag-`τ` sample autocovariance matrix is Hermitian (symmetric over `ℝ`). -/
theorem isHermitian_symmSampleAutocovMatrix {d : Type*} [Fintype d]
    (Y : ℕ → d → ℝ) (T τ : ℕ) :
    (symmSampleAutocovMatrix Y T τ).IsHermitian :=
  (posSemidef_symmSampleAutocovMatrix Y T τ).isHermitian

/-- Linear transformation law for `lagWindowMatrix` under left multiplication by `Qᵀ`. -/
theorem lagWindowMatrix_mulVec {d d' : Type*} [Fintype d] (Q : Matrix d d' ℝ)
    (Y : ℕ → d → ℝ) (T τ offset : ℕ) :
    lagWindowMatrix (fun t ↦ Qᵀ *ᵥ Y t) T τ offset =
      Qᵀ * lagWindowMatrix Y T τ offset := by
  ext i t
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Linear transformation law for `scaledLagWindowMatrix` under left multiplication by `Qᵀ`. -/
theorem scaledLagWindowMatrix_mulVec {d d' : Type*} [Fintype d] (Q : Matrix d d' ℝ)
    (Y : ℕ → d → ℝ) (T τ offset : ℕ) :
    scaledLagWindowMatrix (fun t ↦ Qᵀ *ᵥ Y t) T τ offset =
      Qᵀ * scaledLagWindowMatrix Y T τ offset := by
  rw [scaledLagWindowMatrix_def, scaledLagWindowMatrix_def, lagWindowMatrix_mulVec,
    Matrix.mul_smul]

/-- Congruence transformation of `sampleAutocovMatrix` under `Y t ↦ Qᵀ *ᵥ Y t`. -/
theorem sampleAutocovMatrix_orthogonal {d : Type*} [Fintype d] (Q : Matrix d d ℝ)
    (Y : ℕ → d → ℝ) (T τ : ℕ) :
    sampleAutocovMatrix (fun t ↦ Qᵀ *ᵥ Y t) T τ =
      Qᵀ * sampleAutocovMatrix Y T τ * Q := by
  rw [sampleAutocovMatrix_eq_mul_transpose, sampleAutocovMatrix_eq_mul_transpose,
    scaledLagWindowMatrix_mulVec, scaledLagWindowMatrix_mulVec,
    Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]

/-- Orthogonal congruence transformation of `symmSampleAutocovMatrix` when `Q * Qᵀ = 1`. -/
theorem symmSampleAutocovMatrix_orthogonal {d : Type*} [Fintype d] [DecidableEq d]
    {Q : Matrix d d ℝ} (hQQ : Q * Qᵀ = 1) (Y : ℕ → d → ℝ) (T τ : ℕ) :
    symmSampleAutocovMatrix (fun t ↦ Qᵀ *ᵥ Y t) T τ =
      Qᵀ * symmSampleAutocovMatrix Y T τ * Q := by
  rw [symmSampleAutocovMatrix_def, symmSampleAutocovMatrix_def,
    sampleAutocovMatrix_orthogonal, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  calc
    Qᵀ * sampleAutocovMatrix Y T τ * Q *
        (Qᵀ * ((sampleAutocovMatrix Y T τ)ᵀ * Q))
      = Qᵀ * sampleAutocovMatrix Y T τ * (Q * Qᵀ) *
          (sampleAutocovMatrix Y T τ)ᵀ * Q := by
            simp only [Matrix.mul_assoc]
    _ = Qᵀ * sampleAutocovMatrix Y T τ * 1 *
          (sampleAutocovMatrix Y T τ)ᵀ * Q := by rw [hQQ]
    _ = Qᵀ * (sampleAutocovMatrix Y T τ * (sampleAutocovMatrix Y T τ)ᵀ) * Q := by
          simp only [Matrix.mul_one, Matrix.mul_assoc]

/-- Sorted eigenvalues of the symmetrized lag-`τ` sample autocovariance matrix are invariant
under orthogonal coordinate changes `Y t ↦ Qᵀ *ᵥ Y t`. -/
theorem eigenvalues₀_symmSampleAutocovMatrix_orthogonal {d : Type*} [Fintype d] [DecidableEq d]
    {Q : Matrix d d ℝ} (hQtQ : Qᵀ * Q = 1) (hQQ : Q * Qᵀ = 1)
    (Y : ℕ → d → ℝ) (T τ : ℕ) :
    (isHermitian_symmSampleAutocovMatrix (fun t ↦ Qᵀ *ᵥ Y t) T τ).eigenvalues₀ =
      (isHermitian_symmSampleAutocovMatrix Y T τ).eigenvalues₀ := by
  have hM : symmSampleAutocovMatrix (fun t ↦ Qᵀ *ᵥ Y t) T τ =
      Qᵀ * symmSampleAutocovMatrix Y T τ * Q :=
    symmSampleAutocovMatrix_orthogonal hQQ Y T τ
  have hchar : (symmSampleAutocovMatrix (fun t ↦ Qᵀ *ᵥ Y t) T τ).charpoly =
      (symmSampleAutocovMatrix Y T τ).charpoly := by
    let u : (Matrix d d ℝ)ˣ := ⟨Qᵀ, Q, hQtQ, hQQ⟩
    have hu : (u : Matrix d d ℝ) * symmSampleAutocovMatrix Y T τ * (↑(u⁻¹) : Matrix d d ℝ) =
        symmSampleAutocovMatrix (fun t ↦ Qᵀ *ᵥ Y t) T τ := hM.symm
    have hinv : (↑(u⁻¹) : Matrix d d ℝ) * (u : Matrix d d ℝ) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [← hu, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  have heig :=
    (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff
      (hA := isHermitian_symmSampleAutocovMatrix (fun t ↦ Qᵀ *ᵥ Y t) T τ)
      (hB := isHermitian_symmSampleAutocovMatrix Y T τ)).mpr hchar
  ext i
  rw [← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq,
    ← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq, heig]

/-! ### Section 2: Canonical orthogonal loading reduction -/

/-- Canonical `(K + p) × K` loading matrix whose top `K × K` block is `diagonal σ` and whose
bottom `p × K` block is zero. -/
def canonicalLoadingMatrix {K : ℕ} (p : ℕ) (σ : Fin K → ℝ) :
    Matrix (Fin (K + p)) (Fin K) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then σ j else 0

/-- Unfolding identity for `Matrix.canonicalLoadingMatrix`. -/
theorem canonicalLoadingMatrix_def {K : ℕ} (p : ℕ) (σ : Fin K → ℝ) :
    canonicalLoadingMatrix p σ = Matrix.of fun i j ↦ if i.1 = j.1 then σ j else 0 := by rfl

/-- Entrywise evaluation of `Matrix.canonicalLoadingMatrix`. -/
@[simp]
theorem canonicalLoadingMatrix_apply {K : ℕ} (p : ℕ) (σ : Fin K → ℝ)
    (i : Fin (K + p)) (j : Fin K) :
    canonicalLoadingMatrix p σ i j = if i.1 = j.1 then σ j else 0 := by rfl

/-- The top `K × K` block of `canonicalLoadingMatrix p σ` equals `diagonal σ`. -/
theorem canonicalLoadingMatrix_castAdd {K : ℕ} (p : ℕ) (σ : Fin K → ℝ) (i j : Fin K) :
    canonicalLoadingMatrix p σ (Fin.castAdd p i) j = diagonal σ i j := by
  simp only [canonicalLoadingMatrix_apply, Fin.val_castAdd, diagonal_apply]
  by_cases h : i = j
  · subst h; simp
  · have hval : i.1 ≠ j.1 := fun hv ↦ h (Fin.ext hv)
    simp [h, hval]

/-- The bottom `p × K` block of `canonicalLoadingMatrix p σ` is zero. -/
theorem canonicalLoadingMatrix_natAdd {K : ℕ} (p : ℕ) (σ : Fin K → ℝ)
    (i : Fin p) (j : Fin K) :
    canonicalLoadingMatrix p σ (Fin.natAdd K i) j = 0 := by
  simp only [canonicalLoadingMatrix_apply, Fin.val_natAdd]
  have hne : K + i.1 ≠ j.1 := by omega
  simp [hne]

/-- **Canonical orthogonal loading reduction**: any `(K + p) × K` loading matrix `L` with
orthogonal columns of strictly positive norms `σ : Fin K → ℝ` (i.e. `Lᵀ L = diag(σ²)`) can be
rotated by an orthogonal matrix `Q ∈ O(K + p)` into `canonicalLoadingMatrix p σ`. -/
theorem exists_orthogonal_canonical_loading {K p : ℕ}
    (L : Matrix (Fin (K + p)) (Fin K) ℝ) (σ : Fin K → ℝ)
    (hσ : ∀ i, 0 < σ i) (hL : Lᵀ * L = diagonal (fun i ↦ (σ i) ^ 2)) :
    ∃ Q : Matrix (Fin (K + p)) (Fin (K + p)) ℝ,
      Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ Qᵀ * L = canonicalLoadingMatrix p σ := by
  let Dinv : Matrix (Fin K) (Fin K) ℝ := diagonal (fun i ↦ (σ i)⁻¹)
  let Lbar : Matrix (Fin (K + p)) (Fin K) ℝ := L * Dinv
  have hLbar : Lbar.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    calc
      Lbarᵀ * Lbar = Dinvᵀ * (Lᵀ * L) * Dinv := by
        simp only [Lbar, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = diagonal (fun i ↦ (σ i)⁻¹) * diagonal (fun i ↦ (σ i) ^ 2) *
            diagonal (fun i ↦ (σ i)⁻¹) := by
        rw [hL, Matrix.diagonal_transpose]
      _ = diagonal (fun i ↦ (σ i)⁻¹ * (σ i) ^ 2 * (σ i)⁻¹) := by
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      _ = 1 := by
        rw [← Matrix.diagonal_one]
        congr 1
        ext i
        have hne : σ i ≠ 0 := ne_of_gt (hσ i)
        field_simp [hne]
  obtain ⟨Uperp, hUp, hUtUp, hsum_compl⟩ := Matrix.exists_isOrthonormalCols_compl hLbar
  have hLbar_orth : Lbarᵀ * Lbar = 1 := Matrix.isOrthonormalCols_iff.mp hLbar
  have hUp_orth : Uperpᵀ * Uperp = 1 := Matrix.isOrthonormalCols_iff.mp hUp
  let Q : Matrix (Fin (K + p)) (Fin (K + p)) ℝ :=
    Matrix.of fun i j ↦
      if hj : j.1 < K then Lbar i ⟨j.1, hj⟩ else Uperp i ⟨j.1 - K, by omega⟩
  have hQtQ : Qᵀ * Q = 1 := by
    ext a b
    rw [Matrix.mul_apply]
    by_cases ha : a.1 < K
    · by_cases hb : b.1 < K
      · have hsum : (∑ i : Fin (K + p), Qᵀ a i * Q i b) =
            (Lbarᵀ * Lbar) ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Q, ha, hb]
        rw [hsum, hLbar_orth, Matrix.one_apply, Matrix.one_apply]
        by_cases hab : a = b
        · subst hab; simp
        · have hne : (⟨a.1, ha⟩ : Fin K) ≠ ⟨b.1, hb⟩ := by
            intro heq
            have hv : a.1 = b.1 := congrArg (fun x : Fin K ↦ x.1) heq
            exact hab (Fin.ext hv)
          simp [hab, hne]
      · have hsum : (∑ i : Fin (K + p), Qᵀ a i * Q i b) =
            (Lbarᵀ * Uperp) ⟨a.1, ha⟩ ⟨b.1 - K, by omega⟩ := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Q, ha, hb]
        rw [hsum, hUtUp, Matrix.zero_apply, Matrix.one_apply]
        have hab : a ≠ b := fun h ↦ hb (h ▸ ha)
        simp [hab]
    · by_cases hb : b.1 < K
      · have hsum : (∑ i : Fin (K + p), Qᵀ a i * Q i b) =
            (Lbarᵀ * Uperp) ⟨b.1, hb⟩ ⟨a.1 - K, by omega⟩ := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Q, ha, hb, mul_comm]
        rw [hsum, hUtUp, Matrix.zero_apply, Matrix.one_apply]
        have hab : a ≠ b := fun h ↦ ha (h.symm ▸ hb)
        simp [hab]
      · have hsum : (∑ i : Fin (K + p), Qᵀ a i * Q i b) =
            (Uperpᵀ * Uperp) ⟨a.1 - K, by omega⟩ ⟨b.1 - K, by omega⟩ := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Q, ha, hb]
        rw [hsum, hUp_orth, Matrix.one_apply, Matrix.one_apply]
        by_cases hab : a = b
        · subst hab; simp
        · have hne : (⟨a.1 - K, by omega⟩ : Fin (K + p - K)) ≠ ⟨b.1 - K, by omega⟩ := by
            intro heq
            have hv : a.1 - K = b.1 - K := congrArg (fun x : Fin (K + p - K) ↦ x.1) heq
            exact hab (Fin.ext (by omega))
          simp [hab, hne]
  have hQQ : Q * Qᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_add]
    have hpart1 :
        (∑ a : Fin K, Q i (Fin.castAdd p a) * Qᵀ (Fin.castAdd p a) j) = (Lbar * Lbarᵀ) i j := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [Q, a.2]
    have hpart2 :
        (∑ b : Fin p, Q i (Fin.natAdd K b) * Qᵀ (Fin.natAdd K b) j) = (Uperp * Uperpᵀ) i j := by
      rw [Matrix.mul_apply]
      refine Finset.sum_nbij' (fun b : Fin p ↦ ⟨b.1, by omega⟩)
        (fun c : Fin (K + p - K) ↦ ⟨c.1, by omega⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ Fin.ext rfl) fun b _ ↦ ?_
      have hge : ¬ (K + b.1 < K) := by omega
      simp [Q, hge]
    rw [hpart1, hpart2, ← Matrix.add_apply, hsum_compl]
  have hL_eq : L = Lbar * diagonal σ := by
    calc
      L = L * 1 := (Matrix.mul_one L).symm
      _ = L * (Dinv * diagonal σ) := by
        congr 1
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1
        ext i
        exact (inv_mul_cancel₀ (ne_of_gt (hσ i))).symm
      _ = Lbar * diagonal σ := (Matrix.mul_assoc L Dinv (diagonal σ)).symm
  have hQtL : Qᵀ * L = canonicalLoadingMatrix p σ := by
    ext a b
    rw [hL_eq, ← Matrix.mul_assoc, Matrix.mul_diagonal, canonicalLoadingMatrix_apply]
    by_cases ha : a.1 < K
    · have hsum : (Qᵀ * Lbar) a b = (Lbarᵀ * Lbar) ⟨a.1, ha⟩ b := by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Q, ha]
      rw [hsum, hLbar_orth, Matrix.one_apply]
      by_cases hab : a.1 = b.1
      · have hfin : (⟨a.1, ha⟩ : Fin K) = b := Fin.ext hab
        rw [hfin]
        simp [hab]
      · have hfin : (⟨a.1, ha⟩ : Fin K) ≠ b := fun h ↦
          hab (congrArg (fun x : Fin K ↦ x.1) h)
        simp [hab, hfin]
    · have hsum : (Qᵀ * Lbar) a b = (Lbarᵀ * Uperp) b ⟨a.1 - K, by omega⟩ := by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Q, ha, mul_comm]
      have hne : a.1 ≠ b.1 := by omega
      rw [hsum, hUtUp, Matrix.zero_apply, zero_mul]
      simp [hne]
  exact ⟨Q, hQtQ, hQQ, hQtL⟩

/-! ### Section 3: Block decomposition of sample autocovariance matrices -/

/-- Exact `2 × 2` block decomposition of the lag-`τ` sample autocovariance matrix for a
concatenated multivariate series `Sum.elim (X t) (E t)` on `d₁ ⊕ d₂`. -/
theorem sampleAutocovMatrix_sumElim {d₁ d₂ : Type*}
    (X : ℕ → d₁ → ℝ) (E : ℕ → d₂ → ℝ) (T τ : ℕ) :
    sampleAutocovMatrix (fun t ↦ Sum.elim (X t) (E t)) T τ =
      Matrix.fromBlocks
        (scaledLagWindowMatrix X T τ τ * (scaledLagWindowMatrix X T τ 0)ᵀ)
        (scaledLagWindowMatrix X T τ τ * (scaledLagWindowMatrix E T τ 0)ᵀ)
        (scaledLagWindowMatrix E T τ τ * (scaledLagWindowMatrix X T τ 0)ᵀ)
        (scaledLagWindowMatrix E T τ τ * (scaledLagWindowMatrix E T τ 0)ᵀ) := by
  have hsq : (Real.sqrt (T : ℝ))⁻¹ * (Real.sqrt (T : ℝ))⁻¹ = (T : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg T)]
  ext i j
  cases i <;> cases j <;>
    · simp only [sampleAutocovMatrix_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Sum.elim_inl, Sum.elim_inr, Matrix.mul_apply, Matrix.transpose_apply,
        scaledLagWindowMatrix_apply, add_zero]
      rw [← hsq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      ring

/-- Top-left block of `sampleAutocovMatrix` for a split series `Sum.elim (X t) (E t)`. -/
theorem sampleAutocovMatrix_sumElim_inl_inl {d₁ d₂ : Type*}
    (X : ℕ → d₁ → ℝ) (E : ℕ → d₂ → ℝ) (T τ : ℕ) (i j : d₁) :
    sampleAutocovMatrix (fun t ↦ Sum.elim (X t) (E t)) T τ (Sum.inl i) (Sum.inl j) =
      (scaledLagWindowMatrix X T τ τ * (scaledLagWindowMatrix X T τ 0)ᵀ) i j := by
  rw [sampleAutocovMatrix_sumElim, Matrix.fromBlocks_apply₁₁]

/-- Top-right cross-block of `sampleAutocovMatrix` for a split series `Sum.elim (X t) (E t)`. -/
theorem sampleAutocovMatrix_sumElim_inl_inr {d₁ d₂ : Type*}
    (X : ℕ → d₁ → ℝ) (E : ℕ → d₂ → ℝ) (T τ : ℕ) (i : d₁) (j : d₂) :
    sampleAutocovMatrix (fun t ↦ Sum.elim (X t) (E t)) T τ (Sum.inl i) (Sum.inr j) =
      (scaledLagWindowMatrix X T τ τ * (scaledLagWindowMatrix E T τ 0)ᵀ) i j := by
  rw [sampleAutocovMatrix_sumElim, Matrix.fromBlocks_apply₁₂]

/-- Bottom-left cross-block of `sampleAutocovMatrix` for a split series `Sum.elim (X t) (E t)`. -/
theorem sampleAutocovMatrix_sumElim_inr_inl {d₁ d₂ : Type*}
    (X : ℕ → d₁ → ℝ) (E : ℕ → d₂ → ℝ) (T τ : ℕ) (i : d₂) (j : d₁) :
    sampleAutocovMatrix (fun t ↦ Sum.elim (X t) (E t)) T τ (Sum.inr i) (Sum.inl j) =
      (scaledLagWindowMatrix E T τ τ * (scaledLagWindowMatrix X T τ 0)ᵀ) i j := by
  rw [sampleAutocovMatrix_sumElim, Matrix.fromBlocks_apply₂₁]

/-- Bottom-right block of `sampleAutocovMatrix` for a split series `Sum.elim (X t) (E t)`. -/
theorem sampleAutocovMatrix_sumElim_inr_inr {d₁ d₂ : Type*}
    (X : ℕ → d₁ → ℝ) (E : ℕ → d₂ → ℝ) (T τ : ℕ) (i j : d₂) :
    sampleAutocovMatrix (fun t ↦ Sum.elim (X t) (E t)) T τ (Sum.inr i) (Sum.inr j) =
      (scaledLagWindowMatrix E T τ τ * (scaledLagWindowMatrix E T τ 0)ᵀ) i j := by
  rw [sampleAutocovMatrix_sumElim, Matrix.fromBlocks_apply₂₂]

/-! ### Section 4: Truncated causal convolution matrices -/

/-- `(T + L) × T` truncated causal convolution matrix for a filter `φ : ℕ → ℝ`. Column `c`
contains `φ L, φ (L - 1), …, φ 0` in rows `c, c + 1, …, c + L` and zero elsewhere. -/
def truncatedCausalConvMatrix (φ : ℕ → ℝ) (T L : ℕ) :
    Matrix (Fin (T + L)) (Fin T) ℝ :=
  Matrix.of fun r c ↦ if c.1 ≤ r.1 ∧ r.1 - c.1 ≤ L then φ (L - (r.1 - c.1)) else 0

/-- Unfolding identity for `Matrix.truncatedCausalConvMatrix`. -/
theorem truncatedCausalConvMatrix_def (φ : ℕ → ℝ) (T L : ℕ) :
    truncatedCausalConvMatrix φ T L =
      Matrix.of fun r c ↦ if c.1 ≤ r.1 ∧ r.1 - c.1 ≤ L then φ (L - (r.1 - c.1)) else 0 := by rfl

/-- Entrywise evaluation of `Matrix.truncatedCausalConvMatrix`. -/
@[simp]
theorem truncatedCausalConvMatrix_apply (φ : ℕ → ℝ) (T L : ℕ)
    (r : Fin (T + L)) (c : Fin T) :
    truncatedCausalConvMatrix φ T L r c =
      if c.1 ≤ r.1 ∧ r.1 - c.1 ≤ L then φ (L - (r.1 - c.1)) else 0 := by rfl

private lemma sum_filter_window_eq_sum_range {T L : ℕ} (a b : ℕ) (hb : b + L < T + L)
    (hab : b ≤ a) (hle : a ≤ b + L) (g : Fin (T + L) → ℝ) :
    (∑ r ∈ Finset.univ.filter (fun r : Fin (T + L) ↦ a ≤ r.1 ∧ r.1 ≤ b + L), g r) =
      ∑ l ∈ Finset.range (L + 1 - (a - b)), g ⟨b + L - l, by omega⟩ := by
  refine Finset.sum_nbij' (fun r ↦ L - (r.1 - b)) (fun l ↦ ⟨b + L - l, by omega⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    simp only [Finset.mem_range]
    omega
  · intro l hl
    simp only [Finset.mem_range] at hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact Fin.ext (by dsimp only; omega)
  · intro l hl
    simp only [Finset.mem_range] at hl
    dsimp only
    omega
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    have hr_eq : (⟨b + L - (L - (r.1 - b)), by omega⟩ : Fin (T + L)) = r :=
      Fin.ext (by dsimp only; omega)
    rw [hr_eq]

/-- Left multiplication of `truncatedCausalConvMatrix φ T L` by an innovation vector
`z : Fin (T + L) → ℝ` yields the order-`L` causal linear filter
`(z ᵥ* Φ) c = ∑_{l=0}^L φ l * z (c + L - l)`. -/
theorem truncatedCausalConvMatrix_vecMul (φ : ℕ → ℝ) (T L : ℕ)
    (z : Fin (T + L) → ℝ) (c : Fin T) :
    (z ᵥ* truncatedCausalConvMatrix φ T L) c =
      ∑ l ∈ Finset.range (L + 1), φ l * z ⟨c.1 + L - l, by omega⟩ := by
  rw [Matrix.vecMul, dotProduct]
  have hfilt :
      (∑ r : Fin (T + L), z r * truncatedCausalConvMatrix φ T L r c) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin (T + L) ↦ c.1 ≤ r.1 ∧ r.1 ≤ c.1 + L),
          z r * φ (L - (r.1 - c.1)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hiff : (c.1 ≤ r.1 ∧ r.1 - c.1 ≤ L) ↔ (c.1 ≤ r.1 ∧ r.1 ≤ c.1 + L) := by omega
    simp only [truncatedCausalConvMatrix_apply, hiff]
    split_ifs <;> ring
  rw [hfilt, sum_filter_window_eq_sum_range c.1 c.1 (by omega) le_rfl (by omega)]
  simp only [Nat.sub_self, Nat.sub_zero]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  simp only [Finset.mem_range] at hl
  have hidx : L - (c.1 + L - l - c.1) = l := by omega
  rw [hidx, mul_comm]

/-- The Gram matrix `Φᵀ Φ` of a truncated causal convolution matrix is symmetric. -/
theorem truncatedCausalConvMatrix_gram_isSymm (φ : ℕ → ℝ) (T L : ℕ) :
    ((truncatedCausalConvMatrix φ T L)ᵀ * truncatedCausalConvMatrix φ T L).IsSymm := by
  ext i j
  simp [Matrix.mul_apply, mul_comm]

private lemma truncatedCausalConvMatrix_gram_apply_of_le (φ : ℕ → ℝ) (T L : ℕ)
    {s t : Fin T} (hst : s.1 ≤ t.1) :
    ((truncatedCausalConvMatrix φ T L)ᵀ * truncatedCausalConvMatrix φ T L) s t =
      if t.1 - s.1 ≤ L then
        ∑ l ∈ Finset.range (L + 1 - (t.1 - s.1)), φ (l + (t.1 - s.1)) * φ l
      else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with hle
  · have hfilt :
        (∑ r : Fin (T + L),
          (truncatedCausalConvMatrix φ T L)ᵀ s r * truncatedCausalConvMatrix φ T L r t) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin (T + L) ↦ t.1 ≤ r.1 ∧ r.1 ≤ s.1 + L),
          φ (L - (r.1 - s.1)) * φ (L - (r.1 - t.1)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [Matrix.transpose_apply, truncatedCausalConvMatrix_apply]
      by_cases hr : t.1 ≤ r.1 ∧ r.1 ≤ s.1 + L
      · have hs : s.1 ≤ r.1 ∧ r.1 - s.1 ≤ L := by omega
        have ht : t.1 ≤ r.1 ∧ r.1 - t.1 ≤ L := by omega
        simp [hr, hs, ht]
      · have hnot : ¬ (s.1 ≤ r.1 ∧ r.1 - s.1 ≤ L ∧ t.1 ≤ r.1 ∧ r.1 - t.1 ≤ L) := by omega
        split_ifs <;> simp_all
    rw [hfilt, sum_filter_window_eq_sum_range t.1 s.1 (by omega) hst (by omega)]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    simp only [Finset.mem_range] at hl
    have hidx1 : L - (s.1 + L - l - s.1) = l := by omega
    have hidx2 : L - (s.1 + L - l - t.1) = l + (t.1 - s.1) := by omega
    dsimp only
    rw [hidx1, hidx2, mul_comm]
  · refine Finset.sum_eq_zero fun r _ ↦ ?_
    simp only [Matrix.transpose_apply, truncatedCausalConvMatrix_apply]
    split_ifs with hs ht
    · omega
    · simp
    · simp
    · simp

/-- Exact banded Toeplitz formula for the Gram matrix `Φᵀ Φ` of a truncated causal convolution
matrix: entry `(s, t)` vanishes whenever `Nat.dist s t > L` and otherwise equals
`∑_{l = 0}^{L - Nat.dist s t} φ (l + Nat.dist s t) * φ l`. -/
theorem truncatedCausalConvMatrix_gram_apply (φ : ℕ → ℝ) (T L : ℕ) (s t : Fin T) :
    ((truncatedCausalConvMatrix φ T L)ᵀ * truncatedCausalConvMatrix φ T L) s t =
      if Nat.dist s.1 t.1 ≤ L then
        ∑ l ∈ Finset.range (L + 1 - Nat.dist s.1 t.1), φ (l + Nat.dist s.1 t.1) * φ l
      else 0 := by
  rcases le_total s.1 t.1 with hst | hts
  · rw [Nat.dist_eq_sub_of_le hst]
    exact truncatedCausalConvMatrix_gram_apply_of_le φ T L hst
  · have hsymm :
        ((truncatedCausalConvMatrix φ T L)ᵀ * truncatedCausalConvMatrix φ T L) s t =
          ((truncatedCausalConvMatrix φ T L)ᵀ * truncatedCausalConvMatrix φ T L) t s := by
      have h := congrFun (congrFun (truncatedCausalConvMatrix_gram_isSymm φ T L).eq s) t
      simpa [Matrix.transpose_apply] using h.symm
    rw [hsymm, Nat.dist_eq_sub_of_le_right hts]
    exact truncatedCausalConvMatrix_gram_apply_of_le φ T L hts

private lemma sum_abs_truncatedCausalConvMatrix_col (φ : ℕ → ℝ) (T L : ℕ) (c : Fin T) :
    ∑ r : Fin (T + L), |truncatedCausalConvMatrix φ T L r c| =
      ∑ l ∈ Finset.range (L + 1), |φ l| := by
  have hfilt :
      (∑ r : Fin (T + L), |truncatedCausalConvMatrix φ T L r c|) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin (T + L) ↦ c.1 ≤ r.1 ∧ r.1 ≤ c.1 + L),
          |φ (L - (r.1 - c.1))| := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hiff : (c.1 ≤ r.1 ∧ r.1 - c.1 ≤ L) ↔ (c.1 ≤ r.1 ∧ r.1 ≤ c.1 + L) := by omega
    simp only [truncatedCausalConvMatrix_apply, hiff]
    split_ifs <;> simp
  rw [hfilt, sum_filter_window_eq_sum_range c.1 c.1 (by omega) le_rfl (by omega)]
  simp only [Nat.sub_self, Nat.sub_zero]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  simp only [Finset.mem_range] at hl
  have hidx : L - (c.1 + L - l - c.1) = l := by omega
  rw [hidx]

private lemma sum_abs_truncatedCausalConvMatrix_row_le (φ : ℕ → ℝ) (T L : ℕ) (r : Fin (T + L)) :
    ∑ c : Fin T, |truncatedCausalConvMatrix φ T L r c| ≤
      ∑ l ∈ Finset.range (L + 1), |φ l| := by
  have hfilt :
      (∑ c : Fin T, |truncatedCausalConvMatrix φ T L r c|) =
        ∑ c ∈ Finset.univ.filter (fun c : Fin T ↦ c.1 ≤ r.1 ∧ r.1 - c.1 ≤ L),
          |φ (L - (r.1 - c.1))| := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [truncatedCausalConvMatrix_apply]
    split_ifs <;> simp
  rw [hfilt]
  set S : Finset (Fin T) :=
    Finset.univ.filter (fun c : Fin T ↦ c.1 ≤ r.1 ∧ r.1 - c.1 ≤ L)
  let f : Fin T → ℕ := fun c ↦ L - (r.1 - c.1)
  have hinj : ∀ c₁ ∈ S, ∀ c₂ ∈ S, f c₁ = f c₂ → c₁ = c₂ := by
    intro c₁ hc₁ c₂ hc₂ hfeq
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
    exact Fin.ext (by dsimp only [f] at hfeq; omega)
  have hsub : S.image f ⊆ Finset.range (L + 1) := by
    intro l hl
    rcases Finset.mem_image.mp hl with ⟨c, hc, rfl⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    simp only [Finset.mem_range, f]
    omega
  calc
    ∑ c ∈ S, |φ (f c)| = ∑ l ∈ S.image f, |φ l| :=
      (Finset.sum_image (f := fun l ↦ |φ l|) hinj).symm
    _ ≤ ∑ l ∈ Finset.range (L + 1), |φ l| :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _

/-- Euclidean operator-norm bound `‖Φ‖ ≤ ∑_{l=0}^L |φ l|` for a truncated causal convolution
matrix `Φ = truncatedCausalConvMatrix φ T L`. -/
theorem l2_opNorm_truncatedCausalConvMatrix_le (φ : ℕ → ℝ) (T L : ℕ) :
    ‖truncatedCausalConvMatrix φ T L‖ ≤ ∑ l ∈ Finset.range (L + 1), |φ l| := by
  refine Matrix.l2_opNorm_le_of_row_col_sum _
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (fun r ↦ sum_abs_truncatedCausalConvMatrix_row_le φ T L r)
    (fun c ↦ (sum_abs_truncatedCausalConvMatrix_col φ T L c).le)

/-- Euclidean operator-norm bound `‖Φᵀ Φ‖ ≤ (∑_{l=0}^L |φ l|)²` for the Gram matrix of a
truncated causal convolution matrix. -/
theorem l2_opNorm_truncatedCausalConvMatrix_gram_le (φ : ℕ → ℝ) (T L : ℕ) :
    ‖(truncatedCausalConvMatrix φ T L)ᵀ * truncatedCausalConvMatrix φ T L‖ ≤
      (∑ l ∈ Finset.range (L + 1), |φ l|) ^ 2 := by
  have hrow : ∀ s : Fin T,
      ∑ t : Fin T,
          |((truncatedCausalConvMatrix φ T L)ᵀ * truncatedCausalConvMatrix φ T L) s t| ≤
        (∑ l ∈ Finset.range (L + 1), |φ l|) ^ 2 := by
    intro s
    calc
      ∑ t : Fin T,
          |((truncatedCausalConvMatrix φ T L)ᵀ * truncatedCausalConvMatrix φ T L) s t|
        = ∑ t : Fin T,
            |∑ r : Fin (T + L),
              truncatedCausalConvMatrix φ T L r s * truncatedCausalConvMatrix φ T L r t| := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          simp [Matrix.mul_apply]
      _ ≤ ∑ t : Fin T, ∑ r : Fin (T + L),
            |truncatedCausalConvMatrix φ T L r s| * |truncatedCausalConvMatrix φ T L r t| := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          simpa only [abs_mul] using
            Finset.abs_sum_le_sum_abs
              (fun r : Fin (T + L) ↦
                truncatedCausalConvMatrix φ T L r s * truncatedCausalConvMatrix φ T L r t)
              Finset.univ
      _ = ∑ r : Fin (T + L),
            |truncatedCausalConvMatrix φ T L r s| *
              ∑ t : Fin T, |truncatedCausalConvMatrix φ T L r t| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum ..).symm
      _ ≤ ∑ r : Fin (T + L),
            |truncatedCausalConvMatrix φ T L r s| * ∑ l ∈ Finset.range (L + 1), |φ l| := by
          refine Finset.sum_le_sum fun r _ ↦
            mul_le_mul_of_nonneg_left
              (sum_abs_truncatedCausalConvMatrix_row_le φ T L r) (abs_nonneg _)
      _ = (∑ r : Fin (T + L), |truncatedCausalConvMatrix φ T L r s|) *
            ∑ l ∈ Finset.range (L + 1), |φ l| := (Finset.sum_mul ..).symm
      _ = (∑ l ∈ Finset.range (L + 1), |φ l|) ^ 2 := by
          rw [sum_abs_truncatedCausalConvMatrix_col, sq]
  refine Matrix.l2_opNorm_le_of_row_col_sum _ (sq_nonneg _) hrow fun t ↦ ?_
  have hsymm : ∀ s : Fin T,
      ((truncatedCausalConvMatrix φ T L)ᵀ * truncatedCausalConvMatrix φ T L) s t =
        ((truncatedCausalConvMatrix φ T L)ᵀ * truncatedCausalConvMatrix φ T L) t s := by
    intro s
    have h := congrFun (congrFun (truncatedCausalConvMatrix_gram_isSymm φ T L).eq s) t
    simpa [Matrix.transpose_apply] using h.symm
  simp_rw [hsymm]
  exact hrow t

/-- Uniform Euclidean operator-norm bound `‖Φᵀ Φ‖ ≤ (∑' l, |φ l|)²` valid for all sample sizes
`T` and truncation orders `L` whenever `φ` is absolutely summable. -/
theorem l2_opNorm_truncatedCausalConvMatrix_gram_le_tsum_sq {φ : ℕ → ℝ}
    (hφ : Summable (fun l ↦ |φ l|)) (T L : ℕ) :
    ‖(truncatedCausalConvMatrix φ T L)ᵀ * truncatedCausalConvMatrix φ T L‖ ≤
      (∑' l : ℕ, |φ l|) ^ 2 := by
  have hle : ∑ l ∈ Finset.range (L + 1), |φ l| ≤ ∑' l : ℕ, |φ l| :=
    hφ.sum_le_tsum (Finset.range (L + 1)) (fun _ _ ↦ abs_nonneg _)
  have hnonneg : 0 ≤ ∑ l ∈ Finset.range (L + 1), |φ l| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  exact (l2_opNorm_truncatedCausalConvMatrix_gram_le φ T L).trans
    (pow_le_pow_left₀ hnonneg hle 2)

end Matrix

namespace ProbabilityTheory

open MeasureTheory Filter

/-! ### Section 5: Linear-process lag-`τ` autocovariance -/

/-- Theoretical lag-`τ` autocovariance `∑_{l=0}^∞ φ_l φ_{l+τ}` of a unit-variance causal linear
process with filter `φ : ℕ → ℝ`. -/
noncomputable def linearProcessAutocov (φ : ℕ → ℝ) (τ : ℕ) : ℝ :=
  ∑' l : ℕ, φ l * φ (l + τ)

/-- Unfolding identity for `ProbabilityTheory.linearProcessAutocov`. -/
theorem linearProcessAutocov_def (φ : ℕ → ℝ) :
    linearProcessAutocov φ = fun τ ↦ ∑' l : ℕ, φ l * φ (l + τ) := by rfl

/-- Evaluation of `ProbabilityTheory.linearProcessAutocov` at lag `τ`. -/
@[simp]
theorem linearProcessAutocov_apply (φ : ℕ → ℝ) (τ : ℕ) :
    linearProcessAutocov φ τ = ∑' l : ℕ, φ l * φ (l + τ) := by rfl

/-- Absolute summability of `φ` implies summability of the shifted product
`l ↦ φ l * φ (l + τ)` for every lag `τ`. -/
theorem summable_mul_shift_of_summable_abs {φ : ℕ → ℝ}
    (hφ : Summable (fun l ↦ |φ l|)) (τ : ℕ) :
    Summable (fun l ↦ φ l * φ (l + τ)) := by
  have habs : Summable (fun l ↦ |φ l * φ (l + τ)|) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun l ↦ ?_)
      (hφ.mul_right (∑' k : ℕ, |φ k|))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (hφ.le_tsum (l + τ) (fun _ _ ↦ abs_nonneg _)) (abs_nonneg _)
  exact habs.of_abs

/-- Absolute summability of `φ` implies square-summability `∑' l, (φ l)² < ∞`. -/
theorem summable_sq_of_summable_abs_filter {φ : ℕ → ℝ}
    (hφ : Summable (fun l ↦ |φ l|)) :
    Summable (fun l ↦ (φ l) ^ 2) := by
  simpa only [add_zero, sq] using summable_mul_shift_of_summable_abs hφ 0

/-- At lag `0`, `linearProcessAutocov φ 0` equals the sum of squared filter coefficients. -/
theorem linearProcessAutocov_zero (φ : ℕ → ℝ) :
    linearProcessAutocov φ 0 = ∑' l : ℕ, (φ l) ^ 2 := by
  simp [linearProcessAutocov_apply, sq]

/-- Cauchy-type domination: `|linearProcessAutocov φ τ| ≤ linearProcessAutocov φ 0` for any
absolutely summable filter `φ`. -/
theorem abs_linearProcessAutocov_le_linearProcessAutocov_zero {φ : ℕ → ℝ}
    (hφ : Summable (fun l ↦ |φ l|)) (τ : ℕ) :
    |linearProcessAutocov φ τ| ≤ linearProcessAutocov φ 0 := by
  have h2 : Summable (fun l ↦ (φ l) ^ 2) := summable_sq_of_summable_abs_filter hφ
  have h2shift : Summable (fun l ↦ (φ (l + τ)) ^ 2) :=
    (summable_nat_add_iff τ).mpr h2
  have habs : Summable (fun l ↦ |φ l * φ (l + τ)|) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun l ↦ ?_)
      (hφ.mul_right (∑' k : ℕ, |φ k|))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (hφ.le_tsum (l + τ) (fun _ _ ↦ abs_nonneg _)) (abs_nonneg _)
  have hdom : Summable (fun l : ℕ ↦ ((φ l) ^ 2 + (φ (l + τ)) ^ 2) / 2) :=
    (h2.add h2shift).div_const 2
  have hle_half : ∀ l : ℕ, |φ l * φ (l + τ)| ≤ ((φ l) ^ 2 + (φ (l + τ)) ^ 2) / 2 := by
    intro l
    rw [abs_mul]
    have hsq : 0 ≤ (|φ l| - |φ (l + τ)|) ^ 2 := sq_nonneg _
    nlinarith [sq_abs (φ l), sq_abs (φ (l + τ))]
  have hshift_le : ∑' l : ℕ, (φ (l + τ)) ^ 2 ≤ ∑' l : ℕ, (φ l) ^ 2 := by
    have hsplit := h2.sum_add_tsum_nat_add τ
    have hnonneg : 0 ≤ ∑ i ∈ Finset.range τ, (φ i) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have habs_norm : Summable (fun l ↦ ‖φ l * φ (l + τ)‖) := by
    simpa only [Real.norm_eq_abs] using habs
  have htsum_le : ∑' l : ℕ, |φ l * φ (l + τ)| ≤
      ∑' l : ℕ, ((φ l) ^ 2 + (φ (l + τ)) ^ 2) / 2 :=
    Summable.tsum_le_tsum hle_half habs hdom
  calc
    |linearProcessAutocov φ τ|
      = |∑' l : ℕ, φ l * φ (l + τ)| := by rw [linearProcessAutocov_apply]
    _ ≤ ∑' l : ℕ, |φ l * φ (l + τ)| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm habs_norm
    _ ≤ ∑' l : ℕ, ((φ l) ^ 2 + (φ (l + τ)) ^ 2) / 2 := htsum_le
    _ = ((∑' l : ℕ, (φ l) ^ 2) + ∑' l : ℕ, (φ (l + τ)) ^ 2) / 2 := by
        rw [tsum_div_const, h2.tsum_add h2shift]
    _ ≤ ∑' l : ℕ, (φ l) ^ 2 := by linarith
    _ = linearProcessAutocov φ 0 := (linearProcessAutocov_zero φ).symm

/-- `ℓ¹`-norm bound `|linearProcessAutocov φ τ| ≤ (∑' l, |φ l|)²`. -/
theorem abs_linearProcessAutocov_le_tsum_sq {φ : ℕ → ℝ}
    (hφ : Summable (fun l ↦ |φ l|)) (τ : ℕ) :
    |linearProcessAutocov φ τ| ≤ (∑' l : ℕ, |φ l|) ^ 2 := by
  have h2 : Summable (fun l ↦ (φ l) ^ 2) := summable_sq_of_summable_abs_filter hφ
  have hzero_le : linearProcessAutocov φ 0 ≤ (∑' l : ℕ, |φ l|) ^ 2 := by
    rw [linearProcessAutocov_zero, sq, ← tsum_mul_right]
    refine h2.tsum_le_tsum (fun l ↦ ?_) (hφ.mul_right (∑' k : ℕ, |φ k|))
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left
      (hφ.le_tsum l (fun _ _ ↦ abs_nonneg _)) (abs_nonneg _)
  exact (abs_linearProcessAutocov_le_linearProcessAutocov_zero hφ τ).trans hzero_le

private lemma causalLinearProcess_shiftFilter {Ω : Type*} (φ : ℕ → ℝ) (z : ℤ → Ω → ℝ)
    (t : ℤ) (τ : ℕ) (ω : Ω) :
    causalLinearProcess (fun j ↦ if τ ≤ j then φ (j - τ) else 0) z (t + (τ : ℤ)) ω =
      causalLinearProcess φ z t ω := by
  simp only [causalLinearProcess_apply]
  refine tsum_eq_tsum_of_ne_zero_bij (fun k ↦ (k : ℕ) + τ) ?_ ?_ ?_
  · intro a b hab
    dsimp only at hab
    exact Subtype.ext (by omega)
  · intro j hj
    simp only [Function.mem_support, ne_eq] at hj
    have hτ : τ ≤ j := by
      by_contra hlt
      simp [hlt] at hj
    refine ⟨⟨j - τ, ?_⟩, by dsimp only; omega⟩
    simp only [Function.mem_support, ne_eq]
    have hsub : (t + (τ : ℤ)) - (j : ℤ) = t - ((j - τ : ℕ) : ℤ) := by omega
    simpa [hτ, hsub] using hj
  · intro k
    have hle : τ ≤ (k : ℕ) + τ := Nat.le_add_left τ k
    simp [hle]

/-- Exact lag-`τ` second-moment identity for a causal linear process driven by weak white noise
of variance `σSq`: `∫ ω, X_t(ω) X_{t+τ}(ω) dμ = σSq * linearProcessAutocov φ τ`. -/
theorem IsWhiteNoise.integral_causalLinearProcess_mul_shift {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hz : IsWhiteNoise z σSq μ) {φ : ℕ → ℝ} (hφ : Summable (fun l ↦ |φ l|))
    (t : ℤ) (τ : ℕ) :
    ∫ ω, causalLinearProcess φ z t ω * causalLinearProcess φ z (t + (τ : ℤ)) ω ∂μ =
      σSq * linearProcessAutocov φ τ := by
  let ψ : ℕ → ℝ := fun j ↦ if τ ≤ j then φ (j - τ) else 0
  have hψ : Summable (fun j ↦ |ψ j|) := by
    rw [← summable_nat_add_iff τ]
    simpa [ψ] using hφ
  have hφψ : Summable (fun j ↦ |φ j + ψ j|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun j ↦ abs_add_le (φ j) (ψ j))
      (hφ.add hψ)
  have hshift : ∀ ω : Ω,
      causalLinearProcess ψ z (t + (τ : ℤ)) ω = causalLinearProcess φ z t ω :=
    causalLinearProcess_shiftFilter φ z t τ
  have hae_add : ∀ᵐ ω ∂μ,
      causalLinearProcess (fun j ↦ φ j + ψ j) z (t + (τ : ℤ)) ω =
        causalLinearProcess φ z (t + (τ : ℤ)) ω + causalLinearProcess φ z t ω := by
    filter_upwards [hz.ae_summable_mul_lag hφ (t + (τ : ℤ)),
      hz.ae_summable_mul_lag hψ (t + (τ : ℤ))] with ω h1 h2
    rw [← hshift ω, causalLinearProcess_apply, causalLinearProcess_apply,
      causalLinearProcess_apply, ← h1.tsum_add h2]
    congr 1
    ext j
    ring
  have hmem_t : MemLp (causalLinearProcess φ z t) 2 μ := hz.memLp_causalLinearProcess hφ t
  have hmem_tτ : MemLp (causalLinearProcess φ z (t + (τ : ℤ))) 2 μ :=
    hz.memLp_causalLinearProcess hφ (t + (τ : ℤ))
  have hint_sq_sum :
      ∫ ω, (causalLinearProcess φ z (t + (τ : ℤ)) ω + causalLinearProcess φ z t ω) ^ 2 ∂μ =
        σSq * ∑' j : ℕ, (φ j + ψ j) ^ 2 := by
    rw [← hz.integral_causalLinearProcess_sq_eq hφψ (t + (τ : ℤ))]
    refine integral_congr_ae ?_
    filter_upwards [hae_add] with ω hω
    rw [hω]
  have hpol :
      ∫ ω, (causalLinearProcess φ z (t + (τ : ℤ)) ω + causalLinearProcess φ z t ω) ^ 2 ∂μ =
        (∫ ω, (causalLinearProcess φ z (t + (τ : ℤ)) ω) ^ 2 ∂μ) +
        2 * (∫ ω, causalLinearProcess φ z t ω * causalLinearProcess φ z (t + (τ : ℤ)) ω ∂μ) +
        (∫ ω, (causalLinearProcess φ z t ω) ^ 2 ∂μ) := by
    have hmul : Integrable (fun ω ↦ causalLinearProcess φ z t ω *
        causalLinearProcess φ z (t + (τ : ℤ)) ω) μ := hmem_t.integrable_mul hmem_tτ
    have h2mul : Integrable (fun ω ↦ 2 * (causalLinearProcess φ z t ω *
        causalLinearProcess φ z (t + (τ : ℤ)) ω)) μ := hmul.const_mul 2
    have h12 : Integrable (fun ω ↦ (causalLinearProcess φ z (t + (τ : ℤ)) ω) ^ 2 +
        2 * (causalLinearProcess φ z t ω * causalLinearProcess φ z (t + (τ : ℤ)) ω)) μ :=
      hmem_tτ.integrable_sq.add h2mul
    have hpt : (fun ω ↦ (causalLinearProcess φ z (t + (τ : ℤ)) ω +
        causalLinearProcess φ z t ω) ^ 2) =
        fun ω ↦ ((causalLinearProcess φ z (t + (τ : ℤ)) ω) ^ 2 +
          2 * (causalLinearProcess φ z t ω * causalLinearProcess φ z (t + (τ : ℤ)) ω)) +
          (causalLinearProcess φ z t ω) ^ 2 := by
      ext ω; ring
    rw [hpt, integral_add h12 hmem_t.integrable_sq,
      integral_add hmem_tτ.integrable_sq h2mul, integral_const_mul]
  have hφ2 : Summable (fun j : ℕ ↦ (φ j) ^ 2) := summable_sq_of_summable_abs_filter hφ
  have hψ2 : Summable (fun j : ℕ ↦ (ψ j) ^ 2) := summable_sq_of_summable_abs_filter hψ
  have hφψ_mul : Summable (fun j : ℕ ↦ φ j * ψ j) := by
    have habs : Summable (fun j ↦ |φ j * ψ j|) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun j ↦ ?_)
        (hφ.mul_right (∑' k : ℕ, |ψ k|))
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (hψ.le_tsum j (fun _ _ ↦ abs_nonneg _)) (abs_nonneg _)
    exact habs.of_abs
  have htsum_expand :
      ∑' j : ℕ, (φ j + ψ j) ^ 2 =
        (∑' j : ℕ, (φ j) ^ 2) + 2 * (∑' j : ℕ, φ j * ψ j) + (∑' j : ℕ, (ψ j) ^ 2) := by
    have hpt : (fun j : ℕ ↦ (φ j + ψ j) ^ 2) =
        fun j ↦ ((φ j) ^ 2 + 2 * (φ j * ψ j)) + (ψ j) ^ 2 := by
      ext j; ring
    rw [hpt, (hφ2.add (hφψ_mul.mul_left 2)).tsum_add hψ2,
      hφ2.tsum_add (hφψ_mul.mul_left 2), tsum_mul_left]
  have htsum_ψ2 : ∑' j : ℕ, (ψ j) ^ 2 = ∑' l : ℕ, (φ l) ^ 2 := by
    rw [← hψ2.sum_add_tsum_nat_add τ]
    have hzero : ∑ i ∈ Finset.range τ, (ψ i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hlt : ¬ τ ≤ i := by
          simp only [Finset.mem_range] at hi; omega
        simp [ψ, hlt]
    rw [hzero, zero_add]
    congr 1
    ext l
    simp [ψ]
  have htsum_cross : ∑' j : ℕ, φ j * ψ j = linearProcessAutocov φ τ := by
    rw [← hφψ_mul.sum_add_tsum_nat_add τ]
    have hzero : ∑ i ∈ Finset.range τ, φ i * ψ i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hlt : ¬ τ ≤ i := by
          simp only [Finset.mem_range] at hi; omega
        simp [ψ, hlt]
    rw [hzero, zero_add, linearProcessAutocov_apply]
    congr 1
    ext l
    simp [ψ, mul_comm]
  rw [hz.integral_causalLinearProcess_sq_eq hφ (t + (τ : ℤ)),
    hz.integral_causalLinearProcess_sq_eq hφ t] at hpol
  rw [hint_sq_sum, htsum_expand, htsum_ψ2, htsum_cross] at hpol
  linarith

/-- Unit-variance specialization of `IsWhiteNoise.integral_causalLinearProcess_mul_shift`:
for unit-variance weak white noise `z` and an absolutely summable filter `φ`,
`∫ ω, causalLinearProcess φ z t ω * causalLinearProcess φ z (t + τ) ω ∂μ` equals
`linearProcessAutocov φ τ`. -/
theorem integral_causalLinearProcess_mul_shift {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {z : ℤ → Ω → ℝ}
    (hz : IsWhiteNoise z 1 μ) {φ : ℕ → ℝ} (hφ : Summable (fun l ↦ |φ l|))
    (t : ℤ) (τ : ℕ) :
    ∫ ω, causalLinearProcess φ z t ω * causalLinearProcess φ z (t + (τ : ℤ)) ω ∂μ =
      linearProcessAutocov φ τ := by
  simpa only [one_mul] using hz.integral_causalLinearProcess_mul_shift hφ t τ

end ProbabilityTheory

namespace Matrix

/-! ### Section 6: Non-degenerate finite-dimensional witnesses -/

/-- Non-degenerate `Fin 3` witness (`K = 2, p = 1`) for `exists_orthogonal_canonical_loading`
with column norms `σ = (5, 10)`. -/
theorem exists_orthogonal_canonical_loading_fin3_witness :
    let L : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if j.1 = 0 then (if i.1 = 0 then 3 else if i.1 = 1 then 4 else 0)
        else (if i.1 = 0 then -8 else if i.1 = 1 then 6 else 0)
    let σ : Fin 2 → ℝ := fun i ↦ if i.1 = 0 then 5 else 10
    ∃ Q : Matrix (Fin 3) (Fin 3) ℝ,
      Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ Qᵀ * L = canonicalLoadingMatrix 1 σ := by
  intro L σ
  refine exists_orthogonal_canonical_loading (K := 2) (p := 1) L σ ?_ ?_
  · intro i
    fin_cases i <;> norm_num [σ]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L, σ, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- Non-degenerate `Fin 2` witness for `sampleAutocovMatrix_eq_mul_transpose` at `T = 3, τ = 1`
with an explicit nonzero off-diagonal entry. -/
theorem sampleAutocovMatrix_fin2_witness :
    let Y : ℕ → Fin 2 → ℝ := fun t i ↦
      if i.1 = 0 then (t : ℝ) + 1 else 2 * (t : ℝ) + 1
    sampleAutocovMatrix Y 3 1 =
      scaledLagWindowMatrix Y 3 1 1 * (scaledLagWindowMatrix Y 3 1 0)ᵀ ∧
      sampleAutocovMatrix Y 3 1 0 1 = 11 / 3 := by
  intro Y
  refine ⟨sampleAutocovMatrix_eq_mul_transpose Y 3 1, ?_⟩
  simp [Y, sampleAutocovMatrix_apply, Fin.sum_univ_two]
  norm_num

/-- Non-degenerate `Fin 3` witness for `truncatedCausalConvMatrix_gram_apply` and
`l2_opNorm_truncatedCausalConvMatrix_gram_le` on the MA(1) filter `φ = (1, 1/2, 0, …)`. -/
theorem truncatedCausalConvMatrix_fin3_witness :
    let φ : ℕ → ℝ := fun l ↦ if l = 0 then 1 else if l = 1 then (1 / 2 : ℝ) else 0
    let Φ := truncatedCausalConvMatrix φ 3 1
    (Φᵀ * Φ) 0 0 = 5 / 4 ∧
      (Φᵀ * Φ) 0 1 = 1 / 2 ∧
      (Φᵀ * Φ) 0 2 = 0 ∧
      ‖Φᵀ * Φ‖ ≤ (3 / 2 : ℝ) ^ 2 := by
  intro φ Φ
  have hsum : ∑ l ∈ Finset.range 2, |φ l| = (3 / 2 : ℝ) := by
    simp [φ, Finset.sum_range_succ]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [truncatedCausalConvMatrix_gram_apply]
    simp [φ, Nat.dist, Finset.sum_range_succ]
    norm_num
  · rw [truncatedCausalConvMatrix_gram_apply]
    simp [φ, Nat.dist]
  · rw [truncatedCausalConvMatrix_gram_apply]
    simp [Nat.dist]
  · rw [← hsum]
    exact l2_opNorm_truncatedCausalConvMatrix_gram_le φ 3 1

end Matrix
