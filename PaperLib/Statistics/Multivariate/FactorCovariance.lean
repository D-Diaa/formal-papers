module

public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import PaperLib.LinearAlgebra.Matrix.MatrixSpectral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Factor Covariance Matrices, Minimum Right Singular Values, and Gaussian Divergence Bounds

Algebraic, spectral, and information-theoretic foundations for structured factor covariance models
`Λ * Λᵀ + Δ` and subspace-augmented factor covariances `Λ * (1 + A * Aᵀ) * Λᵀ + Δ` over `ℝ`.

## Main declarations

* **Factor and subspace factor covariances (`namespace Matrix`)**:
  `Matrix.factorCovariance`, `Matrix.factorCovariance_isHermitian`,
  `Matrix.factorCovariance_posDef`, `Matrix.subspaceFactorCovariance`,
  `Matrix.subspaceFactorCovariance_eq_add`, `Matrix.subspaceFactorCovariance_isHermitian`,
  `Matrix.subspaceFactorCovariance_posDef`, and Woodbury inverse and determinant formulas
  `Matrix.factorCovariance_woodbury_inv`, `Matrix.factorCovariance_woodbury_det`,
  `Matrix.subspaceFactorCovariance_woodbury_inv`, `Matrix.subspaceFactorCovariance_woodbury_det`.
* **Minimum right singular value and multiplicative inequalities (`namespace Matrix`)**:
  `Matrix.minRightSingularValue`, its variational characterization
  (`Matrix.minRightSingularValue_mul_norm_le`,
  `Matrix.exists_norm_toEuclideanLin_eq_minRightSingularValue`,
  `Matrix.le_minRightSingularValue_iff`), positive-definite and diagonal specializations
  (`Matrix.minRightSingularValue_posDef_eq_inf_eigenvalues`,
  `Matrix.minRightSingularValue_pos_of_posDef`, `Matrix.minRightSingularValue_posDef_inv_eq`,
  `Matrix.minRightSingularValue_diagonal_pos`, `Matrix.minRightSingularValue_add_posSemidef_ge`),
  the seven multiplicative singular-value and Frobenius inequalities
  (`Matrix.minRightSingularValue_mul_frobNorm_le`,
  `Matrix.frobNorm_mul_le_maxSingularValue_mul_frobNorm`,
  `Matrix.frobNorm_mul_le_frobNorm_mul_maxSingularValue`,
  `Matrix.minRightSingularValue_mul_maxSingularValue_le`, `Matrix.maxSingularValue_mul_le_mul`,
  `Matrix.minRightSingularValue_mul_minRightSingularValue_le`,
  `Matrix.minRightSingularValue_mul_le_maxSingularValue_mul`), and the symmetric outer-product
  Frobenius perturbation bound `Matrix.frobNorm_mul_transpose_sub_le`.
* **Centered multivariate Gaussian divergence bounds (`namespace InformationTheory`)**:
  `InformationTheory.gaussianKLFormula`, `InformationTheory.gaussianKLFormula_self`,
  `InformationTheory.gaussianKLFormula_nonneg`,
  `InformationTheory.two_mul_gaussianKLFormula_le_frobNorm_sq`,
  `InformationTheory.gaussianKLVarFormula`, `InformationTheory.gaussianKLVarFormula_self`,
  `InformationTheory.gaussianKLVarFormula_nonneg`,
  `InformationTheory.gaussianKLVarFormula_le_frobNorm_sq`, and the concrete `2 × 2` witness
  `InformationTheory.factorCovariance_gaussianKL_fin_two_witness`.
-/

public section

open scoped InnerProductSpace Matrix

/-! ### Section 1: Factor Covariance and Subspace Factor Covariance -/

namespace Matrix

open PaperLib.Matrix

section FactorCovariance

variable {d q r : Type*}

/-- The factor covariance matrix `Λ * Λᵀ + Δ` associated with loading matrix `Λ` and
idiosyncratic covariance matrix `Δ`. -/
def factorCovariance [Fintype q] (Λ : Matrix d q ℝ) (Δ : Matrix d d ℝ) : Matrix d d ℝ :=
  Λ * Λᵀ + Δ

/-- Definitional formula for `Matrix.factorCovariance`. -/
theorem factorCovariance_def [Fintype q] (Λ : Matrix d q ℝ) (Δ : Matrix d d ℝ) :
    factorCovariance Λ Δ = Λ * Λᵀ + Δ := by rfl

/-- Entrywise formula for `Matrix.factorCovariance`. -/
@[simp]
theorem factorCovariance_apply [Fintype q] (Λ : Matrix d q ℝ) (Δ : Matrix d d ℝ) (i j : d) :
    factorCovariance Λ Δ i j = (Λ * Λᵀ) i j + Δ i j := by rfl

/-- A zero loading matrix reduces `Matrix.factorCovariance` to `Δ`. -/
@[simp]
theorem factorCovariance_zero_left [Fintype q] (Δ : Matrix d d ℝ) :
    factorCovariance (0 : Matrix d q ℝ) Δ = Δ := by
  rw [factorCovariance_def, Matrix.zero_mul, zero_add]

/-- If `Δ` is symmetric (`IsHermitian`), then `factorCovariance Λ Δ` is symmetric. -/
theorem factorCovariance_isHermitian [Fintype q] (Λ : Matrix d q ℝ) {Δ : Matrix d d ℝ}
    (hΔ : Δ.IsHermitian) : (factorCovariance Λ Δ).IsHermitian := by
  rw [factorCovariance_def]
  have h1 : (Λ * Λᵀ).IsHermitian := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using isHermitian_mul_conjTranspose_self Λ
  exact h1.add hΔ

/-- If `Δ` is positive definite, then `factorCovariance Λ Δ` is positive definite. -/
theorem factorCovariance_posDef [Fintype q] (Λ : Matrix d q ℝ) {Δ : Matrix d d ℝ}
    (hΔ : Δ.PosDef) : (factorCovariance Λ Δ).PosDef := by
  rw [factorCovariance_def, add_comm]
  have hpsd : (Λ * Λᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose Λ
  exact hΔ.add_posSemidef hpsd

/-- The subspace-augmented factor covariance matrix `Λ * (1 + A * Aᵀ) * Λᵀ + Δ`. -/
def subspaceFactorCovariance [Fintype q] [Fintype r] [DecidableEq q]
    (Λ : Matrix d q ℝ) (A : Matrix q r ℝ) (Δ : Matrix d d ℝ) : Matrix d d ℝ :=
  Λ * (1 + A * Aᵀ) * Λᵀ + Δ

/-- Definitional formula for `Matrix.subspaceFactorCovariance`. -/
theorem subspaceFactorCovariance_def [Fintype q] [Fintype r] [DecidableEq q]
    (Λ : Matrix d q ℝ) (A : Matrix q r ℝ) (Δ : Matrix d d ℝ) :
    subspaceFactorCovariance Λ A Δ = Λ * (1 + A * Aᵀ) * Λᵀ + Δ := by rfl

/-- Entrywise formula for `Matrix.subspaceFactorCovariance`. -/
@[simp]
theorem subspaceFactorCovariance_apply [Fintype q] [Fintype r] [DecidableEq q]
    (Λ : Matrix d q ℝ) (A : Matrix q r ℝ) (Δ : Matrix d d ℝ) (i j : d) :
    subspaceFactorCovariance Λ A Δ i j =
      (Λ * ((1 : Matrix q q ℝ) + A * Aᵀ) * Λᵀ) i j + Δ i j := by rfl

/-- Setting `A = 0` reduces `Matrix.subspaceFactorCovariance` to `Matrix.factorCovariance`. -/
@[simp]
theorem subspaceFactorCovariance_zero_right [Fintype q] [Fintype r] [DecidableEq q]
    (Λ : Matrix d q ℝ) (Δ : Matrix d d ℝ) :
    subspaceFactorCovariance Λ (0 : Matrix q r ℝ) Δ = factorCovariance Λ Δ := by
  rw [subspaceFactorCovariance_def, factorCovariance_def, Matrix.zero_mul, add_zero, Matrix.mul_one]

/-- Additive decomposition
`subspaceFactorCovariance Λ A Δ = factorCovariance Λ Δ + (Λ * A) * (Λ * A)ᵀ`. -/
theorem subspaceFactorCovariance_eq_add [Fintype q] [Fintype r] [DecidableEq q]
    (Λ : Matrix d q ℝ) (A : Matrix q r ℝ) (Δ : Matrix d d ℝ) :
    subspaceFactorCovariance Λ A Δ = factorCovariance Λ Δ + (Λ * A) * (Λ * A)ᵀ := by
  rw [subspaceFactorCovariance_def, factorCovariance_def, Matrix.mul_add, Matrix.mul_one,
    Matrix.add_mul, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]
  abel

/-- If `Δ` is symmetric, then `subspaceFactorCovariance Λ A Δ` is symmetric. -/
theorem subspaceFactorCovariance_isHermitian [Fintype q] [Fintype r] [DecidableEq q]
    (Λ : Matrix d q ℝ) (A : Matrix q r ℝ) {Δ : Matrix d d ℝ} (hΔ : Δ.IsHermitian) :
    (subspaceFactorCovariance Λ A Δ).IsHermitian := by
  rw [subspaceFactorCovariance_eq_add]
  have h2 : ((Λ * A) * (Λ * A)ᵀ).IsHermitian := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      isHermitian_mul_conjTranspose_self (Λ * A)
  exact (factorCovariance_isHermitian Λ hΔ).add h2

/-- If `Δ` is positive definite, then `subspaceFactorCovariance Λ A Δ` is positive definite. -/
theorem subspaceFactorCovariance_posDef [Fintype q] [Fintype r] [DecidableEq q]
    (Λ : Matrix d q ℝ) (A : Matrix q r ℝ) {Δ : Matrix d d ℝ} (hΔ : Δ.PosDef) :
    (subspaceFactorCovariance Λ A Δ).PosDef := by
  rw [subspaceFactorCovariance_eq_add]
  have hpsd : ((Λ * A) * (Λ * A)ᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_self_mul_conjTranspose (Λ * A)
  exact (factorCovariance_posDef Λ hΔ).add_posSemidef hpsd

/-- **Woodbury inversion identity** for general real factor covariance `Δ + Λ * C * Λᵀ` with
`Δ.PosDef` and `C.PosDef`. -/
theorem factorCovariance_woodbury_inv [Fintype d] [Fintype q] [DecidableEq d] [DecidableEq q]
    {Δ : Matrix d d ℝ} {C : Matrix q q ℝ} (hΔ : Δ.PosDef) (hC : C.PosDef) (Λ : Matrix d q ℝ) :
    (Δ + Λ * C * Λᵀ)⁻¹ = Δ⁻¹ - Δ⁻¹ * Λ * (C⁻¹ + Λᵀ * Δ⁻¹ * Λ)⁻¹ * Λᵀ * Δ⁻¹ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hΔ.woodbury_inv_eq_sub' hC Λ

/-- **Matrix determinant lemma** for general real factor covariance `Δ + Λ * C * Λᵀ` with
`Δ.PosDef` and `C.PosDef`. -/
theorem factorCovariance_woodbury_det [Fintype d] [Fintype q] [DecidableEq d] [DecidableEq q]
    {Δ : Matrix d d ℝ} {C : Matrix q q ℝ} (hΔ : Δ.PosDef) (hC : C.PosDef) (Λ : Matrix d q ℝ) :
    (Δ + Λ * C * Λᵀ).det = Δ.det * C.det * (C⁻¹ + Λᵀ * Δ⁻¹ * Λ).det :=
  Matrix.det_add_mul_mul_eq_mul_det Λ Λᵀ hΔ.isUnit hC.isUnit

/-- Woodbury inversion identity specialized to `subspaceFactorCovariance Λ A Δ`. -/
theorem subspaceFactorCovariance_woodbury_inv [Fintype d] [Fintype q] [Fintype r]
    [DecidableEq d] [DecidableEq q]
    (Λ : Matrix d q ℝ) (A : Matrix q r ℝ) {Δ : Matrix d d ℝ} (hΔ : Δ.PosDef) :
    (subspaceFactorCovariance Λ A Δ)⁻¹ =
      Δ⁻¹ - Δ⁻¹ * Λ * ((1 + A * Aᵀ)⁻¹ + Λᵀ * Δ⁻¹ * Λ)⁻¹ * Λᵀ * Δ⁻¹ := by
  have hC : (1 + A * Aᵀ).PosDef :=
    PosDef.one.add_posSemidef (by
      simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose A)
  rw [subspaceFactorCovariance_def, add_comm]
  exact factorCovariance_woodbury_inv hΔ hC Λ

/-- Matrix determinant lemma specialized to `subspaceFactorCovariance Λ A Δ`. -/
theorem subspaceFactorCovariance_woodbury_det [Fintype d] [Fintype q] [Fintype r]
    [DecidableEq d] [DecidableEq q]
    (Λ : Matrix d q ℝ) (A : Matrix q r ℝ) {Δ : Matrix d d ℝ} (hΔ : Δ.PosDef) :
    (subspaceFactorCovariance Λ A Δ).det =
      Δ.det * (1 + A * Aᵀ).det * ((1 + A * Aᵀ)⁻¹ + Λᵀ * Δ⁻¹ * Λ).det := by
  have hC : (1 + A * Aᵀ).PosDef :=
    PosDef.one.add_posSemidef (by
      simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose A)
  rw [subspaceFactorCovariance_def, add_comm]
  exact factorCovariance_woodbury_det hΔ hC Λ

end FactorCovariance

/-! ### Section 2: Minimum Right Singular Value and Multiplicative Inequalities -/

section MinRightSingularValue

variable {m n k : Type*}

private lemma inf'_eigenvalues_eq_eigenvalues₀_last [Fintype n] [DecidableEq n] [Nonempty n]
    {B : Matrix n n ℝ} (hB : B.IsHermitian) :
    Finset.univ.inf' Finset.univ_nonempty hB.eigenvalues =
      hB.eigenvalues₀ ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  apply le_antisymm
  · let last : Fin (Fintype.card n) :=
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let i₀ : n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) last
    calc Finset.univ.inf' Finset.univ_nonempty hB.eigenvalues
        ≤ hB.eigenvalues i₀ := Finset.inf'_le _ (Finset.mem_univ i₀)
      _ = hB.eigenvalues₀ last := by simp [IsHermitian.eigenvalues, i₀]
  · rw [Finset.le_inf'_iff]
    intro i _
    exact hB.eigenvalues₀_antitone (by
      rw [Fin.le_def]
      have hlt := ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm i).isLt
      dsimp; omega)

private lemma toEuclideanLin_ofLp [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) : (A.toEuclideanLin x).ofLp = A *ᵥ x.ofLp := by
  rfl

private lemma toEuclideanLin_eigenvectorBasis [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : B.IsHermitian) (i : n) :
    B.toEuclideanLin (hB.eigenvectorBasis i) = hB.eigenvalues i • hB.eigenvectorBasis i := by
  ext j
  simpa [toEuclideanLin_ofLp] using congr_fun (hB.mulVec_eigenvectorBasis i) j

private lemma norm_toEuclideanLin_sq_eq_inner_gram [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ‖A.toEuclideanLin x‖ ^ 2 = ⟪x, (Aᵀ * A).toEuclideanLin x⟫_ℝ := by
  classical
  rw [← real_inner_self_eq_norm_sq]
  simpa only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
    conjTranspose_eq_transpose_of_trivial] using Matrix.inner_toEuclideanLin_toEuclideanLin A 1 x

private lemma toEuclideanLin_mul_eq_comp [Fintype k] [Fintype n]
    [DecidableEq k] [DecidableEq n] (A : Matrix m k ℝ) (B : Matrix k n ℝ)
    (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  simp [Matrix.mulVec_mulVec]

/-- The smallest right singular value `σ_min(A) = √(λ_min(Aᵀ * A))` of a real matrix
`A : Matrix m n ℝ` (defined as `0` when the column index type `n` is empty). -/
noncomputable def minRightSingularValue [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : ℝ :=
  if h : (Finset.univ : Finset n).Nonempty then
    Real.sqrt (Finset.univ.inf' h
      (Matrix.posSemidef_transpose_mul_self A).isHermitian.eigenvalues)
  else 0

/-- Definitional formula for `Matrix.minRightSingularValue`. -/
theorem minRightSingularValue_def [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) :
    minRightSingularValue A =
      if h : (Finset.univ : Finset n).Nonempty then
        Real.sqrt (Finset.univ.inf' h
          (Matrix.posSemidef_transpose_mul_self A).isHermitian.eigenvalues)
      else 0 := by rfl

/-- On a nonempty column index type, `Matrix.minRightSingularValue` equals the square root of the
minimum eigenvalue of `Aᵀ * A`. -/
theorem minRightSingularValue_eq_sqrt_inf' [Fintype m] [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix m n ℝ) :
    minRightSingularValue A =
      Real.sqrt (Finset.univ.inf' Finset.univ_nonempty
        (Matrix.posSemidef_transpose_mul_self A).isHermitian.eigenvalues) := by
  rw [minRightSingularValue_def]
  split_ifs with h
  · rfl
  · exact absurd Finset.univ_nonempty h

/-- On an empty column index type, `Matrix.minRightSingularValue` vanishes. -/
@[simp]
theorem minRightSingularValue_of_isEmpty [Fintype m] [Fintype n] [DecidableEq n] [IsEmpty n]
    (A : Matrix m n ℝ) : minRightSingularValue A = 0 := by
  rw [minRightSingularValue_def]
  split_ifs with h
  · obtain ⟨i, _⟩ := h
    exact (IsEmpty.false i).elim
  · rfl

/-- `Matrix.minRightSingularValue` is always nonnegative. -/
theorem minRightSingularValue_nonneg [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) :
    0 ≤ minRightSingularValue A := by
  rw [minRightSingularValue_def]
  split_ifs
  · exact Real.sqrt_nonneg _
  · exact le_rfl

/-- Lower Euclidean norm bound `minRightSingularValue A * ‖x‖ ≤ ‖A.toEuclideanLin x‖`. -/
theorem minRightSingularValue_mul_norm_le [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    minRightSingularValue A * ‖x‖ ≤ ‖A.toEuclideanLin x‖ := by
  rcases isEmpty_or_nonempty n with _ | _
  · rw [minRightSingularValue_of_isEmpty, zero_mul]
    exact norm_nonneg _
  · rw [minRightSingularValue_eq_sqrt_inf',
      inf'_eigenvalues_eq_eigenvalues₀_last (posSemidef_transpose_mul_self A).isHermitian]
    exact sqrt_eigenvalues₀_last_mul_norm_le_norm_toEuclideanLin
      (posSemidef_transpose_mul_self A) x

/-- Sharpness of `Matrix.minRightSingularValue`: for nonempty `n`, there exists a unit vector `x`
achieving `‖A.toEuclideanLin x‖ = minRightSingularValue A`. -/
theorem exists_norm_toEuclideanLin_eq_minRightSingularValue [Fintype m] [Fintype n] [DecidableEq n]
    [Nonempty n] (A : Matrix m n ℝ) :
    ∃ x : EuclideanSpace ℝ n, ‖x‖ = 1 ∧ ‖A.toEuclideanLin x‖ = minRightSingularValue A := by
  set hG := posSemidef_transpose_mul_self A
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hG.isHermitian.eigenvalues
  let x : EuclideanSpace ℝ n := hG.isHermitian.eigenvectorBasis i₀
  have hx_norm : ‖x‖ = 1 := hG.isHermitian.eigenvectorBasis.orthonormal.1 i₀
  have hval_nonneg : 0 ≤ hG.isHermitian.eigenvalues i₀ := hG.eigenvalues_nonneg i₀
  have hAx_sq : ‖A.toEuclideanLin x‖ ^ 2 = hG.isHermitian.eigenvalues i₀ := by
    rw [norm_toEuclideanLin_sq_eq_inner_gram, toEuclideanLin_eigenvectorBasis hG.isHermitian i₀,
      inner_smul_right, real_inner_self_eq_norm_sq, hx_norm, one_pow, mul_one]
  refine ⟨x, hx_norm, ?_⟩
  rw [minRightSingularValue_eq_sqrt_inf', hi₀]
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    (by rw [hAx_sq, Real.sq_sqrt hval_nonneg])

/-- Variational characterization: for nonempty `n`, `c ≤ minRightSingularValue A` if and only if
`c * ‖x‖ ≤ ‖A.toEuclideanLin x‖` for all `x`. -/
theorem le_minRightSingularValue_iff [Fintype m] [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix m n ℝ) {c : ℝ} :
    c ≤ minRightSingularValue A ↔ ∀ x : EuclideanSpace ℝ n, c * ‖x‖ ≤ ‖A.toEuclideanLin x‖ := by
  refine ⟨fun h x ↦ (mul_le_mul_of_nonneg_right h (norm_nonneg x)).trans
      (minRightSingularValue_mul_norm_le A x), fun h ↦ ?_⟩
  obtain ⟨x, hx, hAx⟩ := exists_norm_toEuclideanLin_eq_minRightSingularValue A
  simpa [hx, hAx] using h x

/-- For a positive-definite real matrix `H` on nonempty `n`, `minRightSingularValue H` equals
its smallest eigenvalue. -/
theorem minRightSingularValue_posDef_eq_inf_eigenvalues [Fintype n] [DecidableEq n] [Nonempty n]
    {H : Matrix n n ℝ} (hH : H.PosDef) :
    minRightSingularValue H = Finset.univ.inf' Finset.univ_nonempty hH.isHermitian.eigenvalues := by
  set lmin := Finset.univ.inf' Finset.univ_nonempty hH.isHermitian.eigenvalues
  have hl_pos : 0 < lmin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hH.eigenvalues_pos i
  apply le_antisymm
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hH.isHermitian.eigenvalues
    let x : EuclideanSpace ℝ n := hH.isHermitian.eigenvectorBasis i₀
    have hx_norm : ‖x‖ = 1 := hH.isHermitian.eigenvectorBasis.orthonormal.1 i₀
    have hle := minRightSingularValue_mul_norm_le H x
    rw [hx_norm, mul_one, toEuclideanLin_eigenvectorBasis hH.isHermitian i₀, norm_smul, hx_norm,
      mul_one, Real.norm_eq_abs, ← hi₀, abs_of_pos hl_pos] at hle
    exact hle
  · rw [le_minRightSingularValue_iff H]
    intro x
    rw [show lmin = hH.isHermitian.eigenvalues₀
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ from
      inf'_eigenvalues_eq_eigenvalues₀_last hH.isHermitian]
    exact hH.posSemidef.eigenvalues₀_last_mul_norm_le_norm_toEuclideanLin x

/-- Every positive-definite real matrix on a nonempty finite index type has strictly positive
minimum right singular value. -/
theorem minRightSingularValue_pos_of_posDef [Fintype n] [DecidableEq n] [Nonempty n]
    {H : Matrix n n ℝ} (hH : H.PosDef) : 0 < minRightSingularValue H := by
  rw [minRightSingularValue_posDef_eq_inf_eigenvalues hH, Finset.lt_inf'_iff]
  exact fun i _ ↦ hH.eigenvalues_pos i

/-- For a positive-definite real matrix `H` on nonempty `n`,
`(minRightSingularValue H)⁻¹ = maxSingularValue H⁻¹`. -/
theorem minRightSingularValue_posDef_inv_eq [Fintype n] [DecidableEq n] [Nonempty n]
    {H : Matrix n n ℝ} (hH : H.PosDef) :
    (minRightSingularValue H)⁻¹ = maxSingularValue H⁻¹ := by
  have hpos : 0 < minRightSingularValue H := minRightSingularValue_pos_of_posDef hH
  have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit
  have hmulL : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H hdet
  have hmulR : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hdet
  apply le_antisymm
  · obtain ⟨x, hx, hHx⟩ := exists_norm_toEuclideanLin_eq_minRightSingularValue H
    have hback : H⁻¹.toEuclideanLin (H.toEuclideanLin x) = x := by
      rw [← toEuclideanLin_mul_eq_comp, hmulL]; simp
    have h1 : 1 ≤ maxSingularValue H⁻¹ * minRightSingularValue H := by
      calc (1 : ℝ) = ‖x‖ := hx.symm
        _ = ‖H⁻¹.toEuclideanLin (H.toEuclideanLin x)‖ := by rw [hback]
        _ ≤ maxSingularValue H⁻¹ * ‖H.toEuclideanLin x‖ :=
            norm_toEuclideanLin_le_maxSingularValue H⁻¹ _
        _ = maxSingularValue H⁻¹ * minRightSingularValue H := by rw [hHx]
    rw [inv_le_iff_one_le_mul₀' hpos]
    linarith
  · rw [maxSingularValue_eq_opNorm]
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hpos.le) fun y ↦ ?_
    have hback : H.toEuclideanLin (H⁻¹.toEuclideanLin y) = y := by
      rw [← toEuclideanLin_mul_eq_comp, hmulR]; simp
    have hle : minRightSingularValue H * ‖H⁻¹.toEuclideanLin y‖ ≤ ‖y‖ := by
      simpa [hback] using minRightSingularValue_mul_norm_le H (H⁻¹.toEuclideanLin y)
    rw [inv_mul_eq_div, le_div_iff₀' hpos]
    exact hle

/-- For a diagonal matrix with strictly positive entries `d` on nonempty `n`,
`minRightSingularValue (diagonal d)` equals `Finset.univ.inf' Finset.univ_nonempty d`. -/
theorem minRightSingularValue_diagonal_pos [Fintype n] [DecidableEq n] [Nonempty n]
    {d : n → ℝ} (hd : ∀ i, 0 < d i) :
    minRightSingularValue (diagonal d) = Finset.univ.inf' Finset.univ_nonempty d := by
  set c := Finset.univ.inf' Finset.univ_nonempty d
  have hc_pos : 0 < c := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hd i
  apply le_antisymm
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty d
    let x : EuclideanSpace ℝ n := EuclideanSpace.single i₀ 1
    have hx : ‖x‖ = 1 := by simp [x]
    have hDx : (diagonal d).toEuclideanLin x = d i₀ • x := by
      ext j
      change (diagonal d *ᵥ x.ofLp) j = d i₀ * x j
      rw [Matrix.mulVec_diagonal]
      by_cases h : j = i₀
      · subst h; simp [x]
      · simp [x, h]
    have hle := minRightSingularValue_mul_norm_le (diagonal d) x
    rw [hx, mul_one, hDx, norm_smul, hx, mul_one, Real.norm_eq_abs, ← hi₀, abs_of_pos hc_pos] at hle
    exact hle
  · rw [le_minRightSingularValue_iff (diagonal d)]
    intro x
    have hsq : (c * ‖x‖) ^ 2 ≤ ‖(diagonal d).toEuclideanLin x‖ ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hci : c ≤ d i := Finset.inf'_le d (Finset.mem_univ i)
      have hmul : c ^ 2 ≤ (d i) ^ 2 := pow_le_pow_left₀ hc_pos.le hci 2
      have hcoord : ((diagonal d).toEuclideanLin x).ofLp i = d i * x.ofLp i := by
        change (diagonal d *ᵥ x.ofLp) i = d i * x.ofLp i
        exact Matrix.mulVec_diagonal d x.ofLp i
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hcoord]
      nlinarith [sq_nonneg (x.ofLp i)]
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

/-- Adding a positive-semidefinite matrix `B` to a positive-definite matrix `Δ` cannot decrease
the minimum right singular value. -/
theorem minRightSingularValue_add_posSemidef_ge [Fintype n] [DecidableEq n]
    {Δ B : Matrix n n ℝ} (hΔ : Δ.PosDef) (hB : B.PosSemidef) :
    minRightSingularValue Δ ≤ minRightSingularValue (B + Δ) := by
  rcases isEmpty_or_nonempty n with _ | _
  · simp
  · have hBΔ : (B + Δ).PosDef := by rw [add_comm]; exact hΔ.add_posSemidef hB
    rw [minRightSingularValue_posDef_eq_inf_eigenvalues hΔ,
      minRightSingularValue_posDef_eq_inf_eigenvalues hBΔ]
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty hBΔ.isHermitian.eigenvalues
    let x : EuclideanSpace ℝ n := hBΔ.isHermitian.eigenvectorBasis i₀
    have hx_norm : ‖x‖ = 1 := hBΔ.isHermitian.eigenvectorBasis.orthonormal.1 i₀
    have hΔ_le : Finset.univ.inf' Finset.univ_nonempty hΔ.isHermitian.eigenvalues ≤
        ⟪x, Δ.toEuclideanLin x⟫_ℝ := by
      rw [inf'_eigenvalues_eq_eigenvalues₀_last hΔ.isHermitian]
      simpa [hx_norm] using hΔ.isHermitian.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin x
    have hB_nonneg : 0 ≤ ⟪x, B.toEuclideanLin x⟫_ℝ := by
      have hquad : 0 ≤ star x.ofLp ⬝ᵥ B *ᵥ x.ofLp := hB.dotProduct_mulVec_nonneg x.ofLp
      have hinner : ⟪x, B.toEuclideanLin x⟫_ℝ = star x.ofLp ⬝ᵥ B *ᵥ x.ofLp := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        rfl
      rwa [hinner]
    have hsum : ⟪x, (B + Δ).toEuclideanLin x⟫_ℝ =
        ⟪x, B.toEuclideanLin x⟫_ℝ + ⟪x, Δ.toEuclideanLin x⟫_ℝ := by
      rw [map_add, LinearMap.add_apply, inner_add_right]
    have hval : ⟪x, (B + Δ).toEuclideanLin x⟫_ℝ = hBΔ.isHermitian.eigenvalues i₀ := by
      rw [toEuclideanLin_eigenvectorBasis hBΔ.isHermitian i₀, inner_smul_right,
        real_inner_self_eq_norm_sq, hx_norm, one_pow, mul_one]
    linarith

/-! #### Multiplicative Singular-Value and Frobenius Inequalities -/

private def colVec (B : Matrix k n ℝ) (j : n) : EuclideanSpace ℝ k :=
  WithLp.toLp 2 (fun i ↦ B i j)

private lemma frobNorm_sq_eq_sum_col_norm_sq [Fintype k] [Fintype n] (B : Matrix k n ℝ) :
    frobNorm B ^ 2 = ∑ j : n, ‖colVec B j‖ ^ 2 := by
  rw [frobNorm_sq_eq_sum_sq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  simp [colVec, Real.norm_eq_abs]

private lemma colVec_mul [Fintype k] [DecidableEq k]
    (A : Matrix m k ℝ) (B : Matrix k n ℝ) (j : n) :
    colVec (A * B) j = A.toEuclideanLin (colVec B j) := by
  ext i
  change (A * B) i j = (A *ᵥ (colVec B j).ofLp) i
  simp [colVec, Matrix.mul_apply, Matrix.mulVec, dotProduct]

open scoped Matrix.Norms.Frobenius in
private lemma frobNorm_add_le [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  simpa only [frobNorm_eq_frobenius_norm] using norm_add_le A B

/-- **Multiplicative lower Frobenius bound**:
`minRightSingularValue A * frobNorm B ≤ frobNorm (A * B)`. -/
theorem minRightSingularValue_mul_frobNorm_le [Fintype m] [Fintype k] [Fintype n]
    [DecidableEq k] (A : Matrix m k ℝ) (B : Matrix k n ℝ) :
    minRightSingularValue A * frobNorm B ≤ frobNorm (A * B) := by
  have hsq : (minRightSingularValue A * frobNorm B) ^ 2 ≤ frobNorm (A * B) ^ 2 := by
    rw [mul_pow, frobNorm_sq_eq_sum_col_norm_sq B, frobNorm_sq_eq_sum_col_norm_sq (A * B),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [colVec_mul, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (minRightSingularValue_nonneg A) (norm_nonneg _))
      (minRightSingularValue_mul_norm_le A (colVec B j)) 2
  exact le_of_pow_le_pow_left₀ two_ne_zero (frobNorm_nonneg _) hsq

/-- **Left spectral–Frobenius submultiplicativity**:
`frobNorm (A * B) ≤ maxSingularValue A * frobNorm B`. -/
theorem frobNorm_mul_le_maxSingularValue_mul_frobNorm [Fintype m] [Fintype k] [Fintype n]
    [DecidableEq k] (A : Matrix m k ℝ) (B : Matrix k n ℝ) :
    frobNorm (A * B) ≤ maxSingularValue A * frobNorm B := by
  have hsq : frobNorm (A * B) ^ 2 ≤ (maxSingularValue A * frobNorm B) ^ 2 := by
    rw [mul_pow, frobNorm_sq_eq_sum_col_norm_sq B, frobNorm_sq_eq_sum_col_norm_sq (A * B),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [colVec_mul, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_toEuclideanLin_le_maxSingularValue A (colVec B j)) 2
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (maxSingularValue_nonneg A) (frobNorm_nonneg B)) hsq

/-- **Right spectral–Frobenius submultiplicativity**:
`frobNorm (A * B) ≤ frobNorm A * maxSingularValue B`. -/
theorem frobNorm_mul_le_frobNorm_mul_maxSingularValue [Fintype m] [Fintype k] [Fintype n]
    [DecidableEq n] (A : Matrix m k ℝ) (B : Matrix k n ℝ) :
    frobNorm (A * B) ≤ frobNorm A * maxSingularValue B := by
  classical
  have h := frobNorm_mul_le_maxSingularValue_mul_frobNorm Bᵀ Aᵀ
  rw [← Matrix.transpose_mul, frobNorm_transpose, frobNorm_transpose, maxSingularValue_transpose,
    mul_comm] at h
  exact h

/-- **Mixed lower–upper spectral bound**:
`minRightSingularValue A * maxSingularValue B ≤ maxSingularValue (A * B)`. -/
theorem minRightSingularValue_mul_maxSingularValue_le [Fintype m] [Fintype k] [Fintype n]
    [DecidableEq k] [DecidableEq n] (A : Matrix m k ℝ) (B : Matrix k n ℝ) :
    minRightSingularValue A * maxSingularValue B ≤ maxSingularValue (A * B) := by
  rcases eq_or_lt_of_le (minRightSingularValue_nonneg A) with h0 | hpos
  · rw [← h0, zero_mul]; exact maxSingularValue_nonneg _
  · have hle : maxSingularValue B ≤ maxSingularValue (A * B) / minRightSingularValue A := by
      rw [maxSingularValue_eq_opNorm]
      refine ContinuousLinearMap.opNorm_le_bound _
        (div_nonneg (maxSingularValue_nonneg _) hpos.le) fun x ↦ ?_
      have h1 : minRightSingularValue A * ‖B.toEuclideanLin x‖ ≤ maxSingularValue (A * B) * ‖x‖ :=
        (minRightSingularValue_mul_norm_le A (B.toEuclideanLin x)).trans <| by
          rw [← toEuclideanLin_mul_eq_comp]
          exact norm_toEuclideanLin_le_maxSingularValue (A * B) x
      rw [div_mul_eq_mul_div, le_div_iff₀' hpos]
      exact h1
    exact (le_div_iff₀' hpos).mp hle

/-- **Spectral submultiplicativity**:
`maxSingularValue (A * B) ≤ maxSingularValue A * maxSingularValue B`. -/
theorem maxSingularValue_mul_le_mul [Fintype m] [Fintype k] [Fintype n]
    [DecidableEq k] [DecidableEq n] (A : Matrix m k ℝ) (B : Matrix k n ℝ) :
    maxSingularValue (A * B) ≤ maxSingularValue A * maxSingularValue B := by
  rw [maxSingularValue_eq_opNorm]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (maxSingularValue_nonneg A) (maxSingularValue_nonneg B)) fun x ↦ ?_
  change ‖(A * B).toEuclideanLin x‖ ≤ _
  rw [toEuclideanLin_mul_eq_comp, mul_assoc]
  exact (norm_toEuclideanLin_le_maxSingularValue A (B.toEuclideanLin x)).trans
    (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_maxSingularValue B x)
      (maxSingularValue_nonneg A))

/-- **Minimum singular value supermultiplicativity**:
`minRightSingularValue A * minRightSingularValue B ≤ minRightSingularValue (A * B)`. -/
theorem minRightSingularValue_mul_minRightSingularValue_le [Fintype m] [Fintype k] [Fintype n]
    [DecidableEq k] [DecidableEq n] (A : Matrix m k ℝ) (B : Matrix k n ℝ) :
    minRightSingularValue A * minRightSingularValue B ≤ minRightSingularValue (A * B) := by
  rcases isEmpty_or_nonempty n with _ | _
  · simp
  · rw [le_minRightSingularValue_iff (A * B)]
    intro x
    rw [toEuclideanLin_mul_eq_comp, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (minRightSingularValue_mul_norm_le B x)
      (minRightSingularValue_nonneg A)).trans
      (minRightSingularValue_mul_norm_le A (B.toEuclideanLin x))

/-- **Upper bound on minimum singular value of a product**:
`minRightSingularValue (A * B) ≤ maxSingularValue A * minRightSingularValue B`. -/
theorem minRightSingularValue_mul_le_maxSingularValue_mul [Fintype m] [Fintype k] [Fintype n]
    [DecidableEq k] [DecidableEq n] (A : Matrix m k ℝ) (B : Matrix k n ℝ) :
    minRightSingularValue (A * B) ≤ maxSingularValue A * minRightSingularValue B := by
  rcases isEmpty_or_nonempty n with _ | _
  · simp
  · obtain ⟨x, hx, hBx⟩ := exists_norm_toEuclideanLin_eq_minRightSingularValue B
    calc minRightSingularValue (A * B)
        = minRightSingularValue (A * B) * ‖x‖ := by rw [hx, mul_one]
      _ ≤ ‖(A * B).toEuclideanLin x‖ := minRightSingularValue_mul_norm_le (A * B) x
      _ = ‖A.toEuclideanLin (B.toEuclideanLin x)‖ := by rw [toEuclideanLin_mul_eq_comp]
      _ ≤ maxSingularValue A * ‖B.toEuclideanLin x‖ :=
          norm_toEuclideanLin_le_maxSingularValue A _
      _ = maxSingularValue A * minRightSingularValue B := by rw [hBx]

/-- **Symmetric outer-product Frobenius perturbation bound**:
`frobNorm (U * Uᵀ - V * Vᵀ) ≤ frobNorm (U - V) * (maxSingularValue U + maxSingularValue V)`. -/
theorem frobNorm_mul_transpose_sub_le [Fintype m] [Fintype k] [DecidableEq k]
    (U V : Matrix m k ℝ) :
    frobNorm (U * Uᵀ - V * Vᵀ) ≤ frobNorm (U - V) * (maxSingularValue U + maxSingularValue V) := by
  classical
  have hid : U * Uᵀ - V * Vᵀ = (U - V) * Uᵀ + V * (U - V)ᵀ := by
    rw [Matrix.sub_mul, Matrix.transpose_sub, Matrix.mul_sub]; abel
  have h1 : frobNorm ((U - V) * Uᵀ) ≤ frobNorm (U - V) * maxSingularValue U := by
    simpa only [maxSingularValue_transpose] using
      frobNorm_mul_le_frobNorm_mul_maxSingularValue (U - V) Uᵀ
  have h2 : frobNorm (V * (U - V)ᵀ) ≤ maxSingularValue V * frobNorm (U - V) := by
    simpa only [frobNorm_transpose] using
      frobNorm_mul_le_maxSingularValue_mul_frobNorm V (U - V)ᵀ
  rw [hid]
  linarith [frobNorm_add_le ((U - V) * Uᵀ) (V * (U - V)ᵀ)]

end MinRightSingularValue

end Matrix

/-! ### Section 3: Centered Multivariate Gaussian KL and KL-Variation Bounds -/

namespace InformationTheory

open Matrix PaperLib.Matrix

section GaussianKL

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The Kullback–Leibler divergence formula between two centered multivariate Gaussian
distributions with covariance matrices `S₀` and `S₁`:
`(1 / 2) * (tr(S₁⁻¹ * S₀ - I) - log det(S₁⁻¹ * S₀))`. -/
noncomputable def gaussianKLFormula (S₀ S₁ : Matrix d d ℝ) : ℝ :=
  (1 / 2) * ((S₁⁻¹ * S₀ - 1).trace - Real.log (S₁⁻¹ * S₀).det)

/-- Definitional formula for `InformationTheory.gaussianKLFormula`. -/
theorem gaussianKLFormula_def (S₀ S₁ : Matrix d d ℝ) :
    gaussianKLFormula S₀ S₁ = (1 / 2) * ((S₁⁻¹ * S₀ - 1).trace - Real.log (S₁⁻¹ * S₀).det) := by
  rfl

/-- The second-order Kullback–Leibler variation formula for two centered multivariate Gaussian
distributions with covariance matrices `S₀` and `S₁`:
`(1 / 2) * tr((S₁⁻¹ * (S₀ - S₁))²)`. -/
noncomputable def gaussianKLVarFormula (S₀ S₁ : Matrix d d ℝ) : ℝ :=
  (1 / 2) * ((S₁⁻¹ * (S₀ - S₁)) * (S₁⁻¹ * (S₀ - S₁))).trace

/-- Definitional formula for `InformationTheory.gaussianKLVarFormula`. -/
theorem gaussianKLVarFormula_def (S₀ S₁ : Matrix d d ℝ) :
    gaussianKLVarFormula S₀ S₁ =
      (1 / 2) * ((S₁⁻¹ * (S₀ - S₁)) * (S₁⁻¹ * (S₀ - S₁))).trace := by rfl

private noncomputable def specOp {S : Matrix d d ℝ} (hS : S.PosDef) (f : d → ℝ) : Matrix d d ℝ :=
  (hS.isHermitian.eigenvectorUnitary : Matrix d d ℝ) * diagonal f *
    (hS.isHermitian.eigenvectorUnitary : Matrix d d ℝ)ᵀ

private noncomputable def posDefSqrt {S : Matrix d d ℝ} (hS : S.PosDef) : Matrix d d ℝ :=
  specOp hS (fun i ↦ Real.sqrt (hS.isHermitian.eigenvalues i))

private noncomputable def posDefInvSqrt {S : Matrix d d ℝ} (hS : S.PosDef) : Matrix d d ℝ :=
  specOp hS (fun i ↦ (Real.sqrt (hS.isHermitian.eigenvalues i))⁻¹)

private lemma specOp_transpose {S : Matrix d d ℝ} (hS : S.PosDef) (f : d → ℝ) :
    (specOp hS f)ᵀ = specOp hS f := by
  simp only [specOp, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
    Matrix.mul_assoc]

private lemma unitary_mul_transpose {S : Matrix d d ℝ} (hS : S.PosDef) :
    (hS.isHermitian.eigenvectorUnitary : Matrix d d ℝ) *
      (hS.isHermitian.eigenvectorUnitary : Matrix d d ℝ)ᵀ = 1 := by
  have h := Unitary.coe_mul_star_self hS.isHermitian.eigenvectorUnitary
  simpa only [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    using h

private lemma unitary_transpose_mul {S : Matrix d d ℝ} (hS : S.PosDef) :
    (hS.isHermitian.eigenvectorUnitary : Matrix d d ℝ)ᵀ *
      (hS.isHermitian.eigenvectorUnitary : Matrix d d ℝ) = 1 := by
  have h := Unitary.coe_star_mul_self hS.isHermitian.eigenvectorUnitary
  simpa only [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    using h

private lemma specOp_mul {S : Matrix d d ℝ} (hS : S.PosDef) (f g : d → ℝ) :
    specOp hS f * specOp hS g = specOp hS (fun i ↦ f i * g i) := by
  set U : Matrix d d ℝ := (hS.isHermitian.eigenvectorUnitary : Matrix d d ℝ)
  calc specOp hS f * specOp hS g
      = U * diagonal f * (Uᵀ * U) * diagonal g * Uᵀ := by simp only [specOp, U, Matrix.mul_assoc]
    _ = U * (diagonal f * diagonal g) * Uᵀ := by
          rw [unitary_transpose_mul hS, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = specOp hS (fun i ↦ f i * g i) := by rw [Matrix.diagonal_mul_diagonal]; rfl

private lemma specOp_one {S : Matrix d d ℝ} (hS : S.PosDef) : specOp hS (fun _ ↦ 1) = 1 := by
  simp only [specOp, Matrix.diagonal_one, Matrix.mul_one, unitary_mul_transpose hS]

private lemma specOp_eigenvalues {S : Matrix d d ℝ} (hS : S.PosDef) :
    specOp hS hS.isHermitian.eigenvalues = S := by
  have hspec := hS.isHermitian.spectral_theorem
  simpa only [specOp, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
    hspec.symm

private lemma specOp_trace {S : Matrix d d ℝ} (hS : S.PosDef) (f : d → ℝ) :
    (specOp hS f).trace = ∑ i, f i := by
  set U : Matrix d d ℝ := (hS.isHermitian.eigenvectorUnitary : Matrix d d ℝ)
  calc (specOp hS f).trace
      = (Uᵀ * (U * diagonal f)).trace := Matrix.trace_mul_comm (U * diagonal f) Uᵀ
    _ = ((Uᵀ * U) * diagonal f).trace := by rw [Matrix.mul_assoc]
    _ = (diagonal f).trace := by rw [unitary_transpose_mul hS, Matrix.one_mul]
    _ = ∑ i, f i := Matrix.trace_diagonal f

private lemma inv_eq_specOp {S : Matrix d d ℝ} (hS : S.PosDef) :
    S⁻¹ = specOp hS (fun i ↦ (hS.isHermitian.eigenvalues i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  calc S * specOp hS (fun i ↦ (hS.isHermitian.eigenvalues i)⁻¹)
      = specOp hS hS.isHermitian.eigenvalues *
          specOp hS (fun i ↦ (hS.isHermitian.eigenvalues i)⁻¹) := by rw [specOp_eigenvalues hS]
    _ = specOp hS (fun _ ↦ 1) := by
          rw [specOp_mul]; congr 1; ext i; exact mul_inv_cancel₀ (hS.eigenvalues_pos i).ne'
    _ = 1 := specOp_one hS

private lemma posDefSqrt_mul_self {S : Matrix d d ℝ} (hS : S.PosDef) :
    posDefSqrt hS * posDefSqrt hS = S := by
  calc posDefSqrt hS * posDefSqrt hS
      = specOp hS (fun i ↦ Real.sqrt (hS.isHermitian.eigenvalues i) *
          Real.sqrt (hS.isHermitian.eigenvalues i)) := specOp_mul hS _ _
    _ = specOp hS hS.isHermitian.eigenvalues := by
          congr 1; ext i; exact Real.mul_self_sqrt (hS.eigenvalues_pos i).le
    _ = S := specOp_eigenvalues hS

private lemma posDefInvSqrt_mul_self {S : Matrix d d ℝ} (hS : S.PosDef) :
    posDefInvSqrt hS * posDefInvSqrt hS = S⁻¹ := by
  rw [posDefInvSqrt, specOp_mul, inv_eq_specOp hS]
  congr 1; ext i; rw [← mul_inv, Real.mul_self_sqrt (hS.eigenvalues_pos i).le]

private lemma posDefInvSqrt_mul_sqrt {S : Matrix d d ℝ} (hS : S.PosDef) :
    posDefInvSqrt hS * posDefSqrt hS = 1 := by
  rw [posDefInvSqrt, posDefSqrt, specOp_mul]
  have hfun : (fun i ↦ (Real.sqrt (hS.isHermitian.eigenvalues i))⁻¹ *
      Real.sqrt (hS.isHermitian.eigenvalues i)) = fun _ ↦ 1 := by
    ext i; exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hS.eigenvalues_pos i)).ne'
  rw [hfun, specOp_one]

private lemma posDefSqrt_mul_invSqrt {S : Matrix d d ℝ} (hS : S.PosDef) :
    posDefSqrt hS * posDefInvSqrt hS = 1 := by
  rw [posDefSqrt, posDefInvSqrt, specOp_mul]
  have hfun : (fun i ↦ Real.sqrt (hS.isHermitian.eigenvalues i) *
      (Real.sqrt (hS.isHermitian.eigenvalues i))⁻¹) = fun _ ↦ 1 := by
    ext i; exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hS.eigenvalues_pos i)).ne'
  rw [hfun, specOp_one]

private lemma trace_transpose_mul_self_eq_frobNorm_sq {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : (Mᵀ * M).trace = frobNorm M ^ 2 := by
  rw [frobNorm_sq_eq_sum_sq, Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

private lemma maxSingularValue_transpose_mul_self (X : Matrix d d ℝ) :
    maxSingularValue (Xᵀ * X) = maxSingularValue X ^ 2 := by
  apply le_antisymm
  · calc maxSingularValue (Xᵀ * X)
        ≤ maxSingularValue Xᵀ * maxSingularValue X := maxSingularValue_mul_le_mul Xᵀ X
      _ = maxSingularValue X ^ 2 := by rw [maxSingularValue_transpose, sq]
  · have hle : maxSingularValue X ≤ Real.sqrt (maxSingularValue (Xᵀ * X)) := by
      rw [maxSingularValue_eq_opNorm]
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
      change ‖X.toEuclideanLin x‖ ≤ _
      have hsq : ‖X.toEuclideanLin x‖ ^ 2 ≤
          (Real.sqrt (maxSingularValue (Xᵀ * X)) * ‖x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (maxSingularValue_nonneg _), ← real_inner_self_eq_norm_sq]
        have hgram : ⟪X.toEuclideanLin x, X.toEuclideanLin x⟫_ℝ =
            ⟪x, (Xᵀ * X).toEuclideanLin x⟫_ℝ := by
          simpa only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
            conjTranspose_eq_transpose_of_trivial] using
            Matrix.inner_toEuclideanLin_toEuclideanLin X 1 x
        rw [hgram]
        simpa [sq, mul_assoc] using inner_toEuclideanLin_le_maxSingularValue (Xᵀ * X) x x
      exact le_of_pow_le_pow_left₀ two_ne_zero
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hsq
    calc maxSingularValue X ^ 2
        ≤ Real.sqrt (maxSingularValue (Xᵀ * X)) ^ 2 :=
          pow_le_pow_left₀ (maxSingularValue_nonneg X) hle 2
      _ = maxSingularValue (Xᵀ * X) := Real.sq_sqrt (maxSingularValue_nonneg _)

private lemma maxSingularValue_posDefInvSqrt_sq [Nonempty d] {S : Matrix d d ℝ} (hS : S.PosDef) :
    maxSingularValue (posDefInvSqrt hS) ^ 2 = (minRightSingularValue S)⁻¹ := by
  have hXX : (posDefInvSqrt hS)ᵀ * posDefInvSqrt hS = S⁻¹ := by
    rw [posDefInvSqrt, specOp_transpose]; exact posDefInvSqrt_mul_self hS
  rw [← maxSingularValue_transpose_mul_self, hXX, minRightSingularValue_posDef_inv_eq hS]

private lemma posDef_congruence_posDef {S₀ S₁ : Matrix d d ℝ} (h₀ : S₀.PosDef) (h₁ : S₁.PosDef) :
    (posDefInvSqrt h₁ * S₀ * posDefInvSqrt h₁).PosDef := by
  have hEq : posDefInvSqrt h₁ * S₀ * posDefInvSqrt h₁ =
      (posDefInvSqrt h₁)ᴴ * S₀ * posDefInvSqrt h₁ := by
    simp only [posDefInvSqrt, conjTranspose_eq_transpose_of_trivial, specOp_transpose]
  have hinj : Function.Injective (posDefInvSqrt h₁).mulVec := fun x y hxy ↦ by
    have h := congr_arg (posDefSqrt h₁).mulVec hxy
    simpa only [Matrix.mulVec_mulVec, posDefSqrt_mul_invSqrt h₁, Matrix.one_mulVec] using h
  rw [hEq]
  exact h₀.conjTranspose_mul_mul_same hinj

private lemma two_mul_gaussianKLFormula_eq_sum_eigenvalues {S₀ S₁ : Matrix d d ℝ}
    (h₀ : S₀.PosDef) (h₁ : S₁.PosDef) :
    let hH := posDef_congruence_posDef h₀ h₁
    2 * gaussianKLFormula S₀ S₁ =
      ∑ i, (hH.isHermitian.eigenvalues i - 1 - Real.log (hH.isHermitian.eigenvalues i)) := by
  intro hH
  set H := posDefInvSqrt h₁ * S₀ * posDefInvSqrt h₁
  have htr : (S₁⁻¹ * S₀ - 1).trace = ∑ i, (hH.isHermitian.eigenvalues i - 1) := by
    have htrH : (S₁⁻¹ * S₀).trace = H.trace := by
      calc (S₁⁻¹ * S₀).trace
          = (posDefInvSqrt h₁ * (posDefInvSqrt h₁ * S₀)).trace := by
              rw [← Matrix.mul_assoc, posDefInvSqrt_mul_self h₁]
        _ = H.trace := Matrix.trace_mul_comm (posDefInvSqrt h₁) (posDefInvSqrt h₁ * S₀)
    rw [Matrix.trace_sub, htrH, hH.isHermitian.trace_eq_sum_eigenvalues, Matrix.trace_one,
      Finset.sum_sub_distrib]
    simp
  have hlog : Real.log (S₁⁻¹ * S₀).det = ∑ i, Real.log (hH.isHermitian.eigenvalues i) := by
    have hdetH : (S₁⁻¹ * S₀).det = H.det := by
      calc (S₁⁻¹ * S₀).det
          = (posDefInvSqrt h₁ * posDefInvSqrt h₁).det * S₀.det := by
              rw [posDefInvSqrt_mul_self h₁, Matrix.det_mul]
        _ = H.det := by simp only [H, Matrix.det_mul]; ring
    rw [hdetH, hH.isHermitian.det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    exact Real.log_prod fun i _ ↦ (hH.eigenvalues_pos i).ne'
  rw [gaussianKLFormula_def, htr, hlog, ← Finset.sum_sub_distrib]
  ring

private lemma gaussianKLVarFormula_eq_half_frobNorm_sq {S₀ S₁ : Matrix d d ℝ}
    (h₀ : S₀.PosDef) (h₁ : S₁.PosDef) :
    gaussianKLVarFormula S₀ S₁ =
      (1 / 2) * frobNorm (posDefInvSqrt h₁ * (S₀ - S₁) * posDefInvSqrt h₁) ^ 2 := by
  set D := posDefInvSqrt h₁ * (S₀ - S₁) * posDefInvSqrt h₁
  have hD_t : Dᵀ = D := by
    have hsub_t : (S₀ - S₁)ᵀ = S₀ - S₁ := by
      rw [Matrix.transpose_sub,
        show S₀ᵀ = S₀ from by simpa [conjTranspose_eq_transpose_of_trivial] using h₀.isHermitian.eq,
        show S₁ᵀ = S₁ from by simpa [conjTranspose_eq_transpose_of_trivial] using h₁.isHermitian.eq]
    simp only [D, posDefInvSqrt, Matrix.transpose_mul, specOp_transpose, hsub_t, Matrix.mul_assoc]
  rw [gaussianKLVarFormula_def]
  congr 1
  calc ((S₁⁻¹ * (S₀ - S₁)) * (S₁⁻¹ * (S₀ - S₁))).trace
      = (posDefInvSqrt h₁ * (posDefInvSqrt h₁ * (S₀ - S₁) *
            (posDefInvSqrt h₁ * posDefInvSqrt h₁) * (S₀ - S₁))).trace := by
          rw [← posDefInvSqrt_mul_self h₁]; simp only [Matrix.mul_assoc]
    _ = ((posDefInvSqrt h₁ * (S₀ - S₁) *
            (posDefInvSqrt h₁ * posDefInvSqrt h₁) * (S₀ - S₁)) * posDefInvSqrt h₁).trace :=
          Matrix.trace_mul_comm (posDefInvSqrt h₁) _
    _ = (Dᵀ * D).trace := by rw [hD_t]; simp only [D, Matrix.mul_assoc]
    _ = frobNorm D ^ 2 := trace_transpose_mul_self_eq_frobNorm_sq D

/-- The centered Gaussian KL divergence between identical positive-definite covariance matrices
vanishes. -/
theorem gaussianKLFormula_self {S₀ : Matrix d d ℝ} (h₀ : S₀.PosDef) :
    gaussianKLFormula S₀ S₀ = 0 := by
  have hdet : IsUnit S₀.det := (Matrix.isUnit_iff_isUnit_det S₀).mp h₀.isUnit
  rw [gaussianKLFormula_def, Matrix.nonsing_inv_mul S₀ hdet, sub_self, Matrix.trace_zero,
    Matrix.det_one, Real.log_one, sub_zero, mul_zero]

/-- **Gibbs' inequality for centered multivariate Gaussians**: `gaussianKLFormula S₀ S₁ ≥ 0`
for any positive-definite covariance matrices `S₀` and `S₁`. -/
theorem gaussianKLFormula_nonneg {S₀ S₁ : Matrix d d ℝ} (h₀ : S₀.PosDef) (h₁ : S₁.PosDef) :
    0 ≤ gaussianKLFormula S₀ S₁ := by
  have h2 := two_mul_gaussianKLFormula_eq_sum_eigenvalues h₀ h₁
  dsimp only at h2
  have hnonneg : 0 ≤ 2 * gaussianKLFormula S₀ S₁ := by
    rw [h2]
    exact Finset.sum_nonneg fun i _ ↦ by
      linarith [Real.log_le_sub_one_of_pos ((posDef_congruence_posDef h₀ h₁).eigenvalues_pos i)]
  linarith

/-- **Quadratic Frobenius upper bound on centered Gaussian KL divergence**:
`2 * gaussianKLFormula S₀ S₁ ≤
  frobNorm (S₁ - S₀) ^ 2 / (minRightSingularValue S₀ * minRightSingularValue S₁)`. -/
theorem two_mul_gaussianKLFormula_le_frobNorm_sq [Nonempty d] {S₀ S₁ : Matrix d d ℝ}
    (h₀ : S₀.PosDef) (h₁ : S₁.PosDef) :
    2 * gaussianKLFormula S₀ S₁ ≤
      frobNorm (S₁ - S₀) ^ 2 / (minRightSingularValue S₀ * minRightSingularValue S₁) := by
  set H := posDefInvSqrt h₁ * S₀ * posDefInvSqrt h₁
  have hH : H.PosDef := posDef_congruence_posDef h₀ h₁
  have hKL_le : 2 * gaussianKLFormula S₀ S₁ ≤
      ∑ i, (hH.isHermitian.eigenvalues i - 1) ^ 2 / hH.isHermitian.eigenvalues i := by
    rw [two_mul_gaussianKLFormula_eq_sum_eigenvalues h₀ h₁]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hpos : 0 < hH.isHermitian.eigenvalues i := hH.eigenvalues_pos i
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hinv
    have halg : hH.isHermitian.eigenvalues i - 2 + (hH.isHermitian.eigenvalues i)⁻¹ =
        (hH.isHermitian.eigenvalues i - 1) ^ 2 / hH.isHermitian.eigenvalues i := by
      field_simp [hpos.ne']; ring
    linarith
  have hsum_eq_trace :
      ∑ i, (hH.isHermitian.eigenvalues i - 1) ^ 2 / hH.isHermitian.eigenvalues i =
        ((H - 1) * H⁻¹ * (H - 1)).trace := by
    have hdetH : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit
    have hinv_tr : H⁻¹.trace = ∑ i, (hH.isHermitian.eigenvalues i)⁻¹ := by
      rw [inv_eq_specOp hH, specOp_trace]
    have hprod : (H - 1) * H⁻¹ * (H - 1) = H - (2 : ℝ) • (1 : Matrix d d ℝ) + H⁻¹ := by
      calc (H - 1) * H⁻¹ * (H - 1)
          = (1 - H⁻¹) * (H - 1) := by
              rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_nonsing_inv H hdetH]
        _ = H - 1 - H⁻¹ * H + H⁻¹ := by
              simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
              abel
        _ = H - (2 : ℝ) • (1 : Matrix d d ℝ) + H⁻¹ := by
              rw [Matrix.nonsing_inv_mul H hdetH, two_smul]; abel
    rw [hprod, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
      hH.isHermitian.trace_eq_sum_eigenvalues, hinv_tr]
    simp only [RCLike.ofReal_real_eq_id, id_eq, smul_eq_mul]
    rw [show (2 : ℝ) * (Fintype.card d : ℝ) = ∑ _i : d, (2 : ℝ) by simp [mul_comm]]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hne : hH.isHermitian.eigenvalues i ≠ 0 := (hH.eigenvalues_pos i).ne'
    field_simp [hne]; ring
  set M : Matrix d d ℝ := posDefInvSqrt h₀ * (S₀ - S₁) * posDefInvSqrt h₁
  have htrace_eq_frob : ((H - 1) * H⁻¹ * (H - 1)).trace = frobNorm M ^ 2 := by
    have hH_inv : H⁻¹ = posDefSqrt h₁ * S₀⁻¹ * posDefSqrt h₁ := by
      apply Matrix.inv_eq_right_inv
      have hdet₀ : IsUnit S₀.det := (Matrix.isUnit_iff_isUnit_det S₀).mp h₀.isUnit
      calc H * (posDefSqrt h₁ * S₀⁻¹ * posDefSqrt h₁)
          = posDefInvSqrt h₁ * S₀ * (posDefInvSqrt h₁ * posDefSqrt h₁) * S₀⁻¹ * posDefSqrt h₁ := by
              simp only [H, Matrix.mul_assoc]
        _ = posDefInvSqrt h₁ * (S₀ * S₀⁻¹) * posDefSqrt h₁ := by
              rw [posDefInvSqrt_mul_sqrt h₁, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by
              rw [Matrix.mul_nonsing_inv S₀ hdet₀, Matrix.mul_one, posDefInvSqrt_mul_sqrt h₁]
    have hH_sub : H - 1 = posDefInvSqrt h₁ * (S₀ - S₁) * posDefInvSqrt h₁ := by
      have h1 : posDefInvSqrt h₁ * S₁ * posDefInvSqrt h₁ = 1 := by
        calc posDefInvSqrt h₁ * S₁ * posDefInvSqrt h₁
            = posDefInvSqrt h₁ * (posDefSqrt h₁ * posDefSqrt h₁) * posDefInvSqrt h₁ := by
                congr 2; exact (posDefSqrt_mul_self h₁).symm
          _ = (posDefInvSqrt h₁ * posDefSqrt h₁) * (posDefSqrt h₁ * posDefInvSqrt h₁) := by
                simp only [Matrix.mul_assoc]
          _ = 1 := by rw [posDefInvSqrt_mul_sqrt h₁, posDefSqrt_mul_invSqrt h₁, Matrix.mul_one]
      rw [Matrix.mul_sub, Matrix.sub_mul, h1]
    have hsub_t : (S₀ - S₁)ᵀ = S₀ - S₁ := by
      rw [Matrix.transpose_sub,
        show S₀ᵀ = S₀ from by simpa [conjTranspose_eq_transpose_of_trivial] using h₀.isHermitian.eq,
        show S₁ᵀ = S₁ from by simpa [conjTranspose_eq_transpose_of_trivial] using h₁.isHermitian.eq]
    have hMtM : Mᵀ * M = (H - 1) * H⁻¹ * (H - 1) := by
      calc Mᵀ * M
          = posDefInvSqrt h₁ * (S₀ - S₁) * (posDefInvSqrt h₀ * posDefInvSqrt h₀) *
              (S₀ - S₁) * posDefInvSqrt h₁ := by
              simp only [M, posDefInvSqrt, Matrix.transpose_mul, specOp_transpose, hsub_t,
                Matrix.mul_assoc]
        _ = posDefInvSqrt h₁ * (S₀ - S₁) * S₀⁻¹ * (S₀ - S₁) * posDefInvSqrt h₁ := by
              rw [posDefInvSqrt_mul_self h₀]
        _ = posDefInvSqrt h₁ * (S₀ - S₁) * (posDefInvSqrt h₁ * posDefSqrt h₁) * S₀⁻¹ *
              (posDefSqrt h₁ * posDefInvSqrt h₁) * (S₀ - S₁) * posDefInvSqrt h₁ := by
              simp only [posDefInvSqrt_mul_sqrt h₁, posDefSqrt_mul_invSqrt h₁, Matrix.mul_one]
        _ = (H - 1) * H⁻¹ * (H - 1) := by rw [hH_sub, hH_inv]; simp only [Matrix.mul_assoc]
    rw [← hMtM, trace_transpose_mul_self_eq_frobNorm_sq]
  have hfrob_le : frobNorm M ≤
      maxSingularValue (posDefInvSqrt h₀) * frobNorm (S₁ - S₀) *
        maxSingularValue (posDefInvSqrt h₁) := by
    have hfrob_neg : frobNorm (S₀ - S₁) = frobNorm (S₁ - S₀) := by
      have hneg : S₀ - S₁ = (-1 : ℝ) • (S₁ - S₀) := by ext i j; simp
      rw [hneg, frobNorm_smul]; norm_num
    calc frobNorm M
        = frobNorm (posDefInvSqrt h₀ * ((S₀ - S₁) * posDefInvSqrt h₁)) := by
            simp only [M, Matrix.mul_assoc]
      _ ≤ maxSingularValue (posDefInvSqrt h₀) * frobNorm ((S₀ - S₁) * posDefInvSqrt h₁) :=
          frobNorm_mul_le_maxSingularValue_mul_frobNorm _ _
      _ ≤ maxSingularValue (posDefInvSqrt h₀) *
            (frobNorm (S₀ - S₁) * maxSingularValue (posDefInvSqrt h₁)) :=
          mul_le_mul_of_nonneg_left
            (frobNorm_mul_le_frobNorm_mul_maxSingularValue _ _)
            (maxSingularValue_nonneg _)
      _ = maxSingularValue (posDefInvSqrt h₀) * frobNorm (S₁ - S₀) *
            maxSingularValue (posDefInvSqrt h₁) := by rw [hfrob_neg, mul_assoc]
  have hfrob_sq_le : frobNorm M ^ 2 ≤
      frobNorm (S₁ - S₀) ^ 2 / (minRightSingularValue S₀ * minRightSingularValue S₁) := by
    calc frobNorm M ^ 2
        ≤ (maxSingularValue (posDefInvSqrt h₀) * frobNorm (S₁ - S₀) *
            maxSingularValue (posDefInvSqrt h₁)) ^ 2 :=
          pow_le_pow_left₀ (frobNorm_nonneg M) hfrob_le 2
      _ = maxSingularValue (posDefInvSqrt h₀) ^ 2 * maxSingularValue (posDefInvSqrt h₁) ^ 2 *
            frobNorm (S₁ - S₀) ^ 2 := by ring
      _ = (minRightSingularValue S₀)⁻¹ * (minRightSingularValue S₁)⁻¹ * frobNorm (S₁ - S₀) ^ 2 := by
          rw [maxSingularValue_posDefInvSqrt_sq h₀, maxSingularValue_posDefInvSqrt_sq h₁]
      _ = frobNorm (S₁ - S₀) ^ 2 / (minRightSingularValue S₀ * minRightSingularValue S₁) := by
          rw [div_eq_mul_inv, mul_inv, mul_comm]
  exact hKL_le.trans (by rw [hsum_eq_trace, htrace_eq_frob]; exact hfrob_sq_le)

/-- The centered Gaussian KL-variation formula vanishes when `S₀ = S₁`. -/
@[simp]
theorem gaussianKLVarFormula_self (S₀ : Matrix d d ℝ) : gaussianKLVarFormula S₀ S₀ = 0 := by
  simp [gaussianKLVarFormula_def]

/-- Nonnegativity of `InformationTheory.gaussianKLVarFormula` for positive-definite covariance
matrices `S₀` and `S₁`. -/
theorem gaussianKLVarFormula_nonneg {S₀ S₁ : Matrix d d ℝ} (h₀ : S₀.PosDef) (h₁ : S₁.PosDef) :
    0 ≤ gaussianKLVarFormula S₀ S₁ := by
  rw [gaussianKLVarFormula_eq_half_frobNorm_sq h₀ h₁]
  positivity

/-- **Quadratic Frobenius upper bound on centered Gaussian KL variation**:
`gaussianKLVarFormula S₀ S₁ ≤ frobNorm (S₀ - S₁) ^ 2 / (2 * minRightSingularValue S₁ ^ 2)`. -/
theorem gaussianKLVarFormula_le_frobNorm_sq [Nonempty d] {S₀ S₁ : Matrix d d ℝ}
    (h₀ : S₀.PosDef) (h₁ : S₁.PosDef) :
    gaussianKLVarFormula S₀ S₁ ≤ frobNorm (S₀ - S₁) ^ 2 / (2 * minRightSingularValue S₁ ^ 2) := by
  rw [gaussianKLVarFormula_eq_half_frobNorm_sq h₀ h₁]
  set D := posDefInvSqrt h₁ * (S₀ - S₁) * posDefInvSqrt h₁
  have hD_le : frobNorm D ≤ maxSingularValue (posDefInvSqrt h₁) ^ 2 * frobNorm (S₀ - S₁) := by
    calc frobNorm D
        = frobNorm (posDefInvSqrt h₁ * ((S₀ - S₁) * posDefInvSqrt h₁)) := by
            simp only [D, Matrix.mul_assoc]
      _ ≤ maxSingularValue (posDefInvSqrt h₁) * frobNorm ((S₀ - S₁) * posDefInvSqrt h₁) :=
          frobNorm_mul_le_maxSingularValue_mul_frobNorm _ _
      _ ≤ maxSingularValue (posDefInvSqrt h₁) *
            (frobNorm (S₀ - S₁) * maxSingularValue (posDefInvSqrt h₁)) :=
          mul_le_mul_of_nonneg_left
            (frobNorm_mul_le_frobNorm_mul_maxSingularValue _ _)
            (maxSingularValue_nonneg _)
      _ = maxSingularValue (posDefInvSqrt h₁) ^ 2 * frobNorm (S₀ - S₁) := by ring
  have hsq := pow_le_pow_left₀ (frobNorm_nonneg D) hD_le 2
  have hinv_sq : (maxSingularValue (posDefInvSqrt h₁) ^ 2) ^ 2 =
      (minRightSingularValue S₁ ^ 2)⁻¹ := by
    rw [maxSingularValue_posDefInvSqrt_sq h₁, inv_pow]
  calc (1 / 2) * frobNorm D ^ 2
      ≤ (1 / 2) * ((maxSingularValue (posDefInvSqrt h₁) ^ 2) ^ 2 * frobNorm (S₀ - S₁) ^ 2) := by
        nlinarith [hsq]
    _ = frobNorm (S₀ - S₁) ^ 2 / (2 * minRightSingularValue S₁ ^ 2) := by
        rw [hinv_sq]; ring

/-- Concrete `2 × 2` non-vacuity witness instantiating factor covariance, subspace factor
covariance, minimum right singular values, and both Gaussian divergence bounds on genuinely
non-diagonal positive-definite matrices. -/
theorem factorCovariance_gaussianKL_fin_two_witness :
    let Λ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let Δ₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i ↦ if i = 0 then 1 else 2
    let Δ₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i ↦ if i = 0 then 2 else 3
    let S₀ := Matrix.factorCovariance Λ Δ₀
    let S₁ := Matrix.subspaceFactorCovariance Λ A Δ₁
    S₀.PosDef ∧ S₁.PosDef ∧
      0 < Matrix.minRightSingularValue S₀ ∧ 0 < Matrix.minRightSingularValue S₁ ∧
      0 ≤ gaussianKLFormula S₀ S₁ ∧
      2 * gaussianKLFormula S₀ S₁ ≤
        PaperLib.Matrix.frobNorm (S₁ - S₀) ^ 2 /
          (Matrix.minRightSingularValue S₀ * Matrix.minRightSingularValue S₁) ∧
      0 ≤ gaussianKLVarFormula S₀ S₁ ∧
      gaussianKLVarFormula S₀ S₁ ≤
        PaperLib.Matrix.frobNorm (S₀ - S₁) ^ 2 / (2 * Matrix.minRightSingularValue S₁ ^ 2) := by
  intro Λ A Δ₀ Δ₁ S₀ S₁
  have hΔ₀ : Δ₀.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hΔ₁ : Δ₁.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hS₀ : S₀.PosDef := Matrix.factorCovariance_posDef Λ hΔ₀
  have hS₁ : S₁.PosDef := Matrix.subspaceFactorCovariance_posDef Λ A hΔ₁
  exact ⟨hS₀, hS₁,
    Matrix.minRightSingularValue_pos_of_posDef hS₀,
    Matrix.minRightSingularValue_pos_of_posDef hS₁,
    gaussianKLFormula_nonneg hS₀ hS₁,
    two_mul_gaussianKLFormula_le_frobNorm_sq hS₀ hS₁,
    gaussianKLVarFormula_nonneg hS₀ hS₁,
    gaussianKLVarFormula_le_frobNorm_sq hS₀ hS₁⟩

end GaussianKL

end InformationTheory
