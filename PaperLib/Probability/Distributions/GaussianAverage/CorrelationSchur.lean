module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Statistics.Whitening.Basic

/-!
# Correlation Matrices, Diagonal Rayleigh Bounds, and Rank-One Schur Inequality

Variance–correlation decompositions `S = diagonal (σVec S) * covCorrMatrix S * diagonal (σVec S)`
for positive-definite covariance matrices, diagonal Rayleigh eigenvalue bounds
`minEigenvalue ≤ Φ i i ≤ maxEigenvalue` (with `λ_min ≤ 1 ≤ λ_max` on correlation matrices),
`Matrix.l2CondNumber = λ_max / λ_min`, the rank-one projection / Schur-complement correlation
inequality `ProbabilityTheory.one_sub_sq_div_le_inv_cond_mul`, and a scaled `2 × 2` witness.

## Main declarations

- `ProbabilityTheory.σSq`, `ProbabilityTheory.σVec`, `ProbabilityTheory.covCorrMatrix`: marginal
  variances, marginal standard deviations, and correlation matrices.
- `ProbabilityTheory.posDef_covCorrMatrix`, `ProbabilityTheory.covCorrMatrix_diag`,
  `ProbabilityTheory.abs_covCorrMatrix_apply_le_one`,
  `ProbabilityTheory.eq_diagonal_mul_covCorrMatrix_mul_diagonal`,
  `ProbabilityTheory.covCorrMatrix_mul_σVec_eq_rowSum`,
  `ProbabilityTheory.σVec_dotProduct_covCorrMatrix_mulVec`: structural and congruence properties of
  correlation matrices for positive-definite `S`.
- `ProbabilityTheory.minEigenvalue_le_diag_of_isHermitian`,
  `ProbabilityTheory.diag_le_maxEigenvalue_of_isHermitian`,
  `ProbabilityTheory.minEigenvalue_le_one_of_diag_eq_one`,
  `ProbabilityTheory.one_le_maxEigenvalue_of_diag_eq_one`,
  `ProbabilityTheory.l2CondNumber_eq_maxEigenvalue_div_minEigenvalue`,
  `ProbabilityTheory.inv_l2CondNumber_eq_minEigenvalue_div_maxEigenvalue`: diagonal Rayleigh bounds
  and spectral condition number formulas.
- `ProbabilityTheory.dotProduct_sub_single_mulVec_eq`,
  `ProbabilityTheory.sum_sq_sub_sq_le_dotProduct_sub_single`,
  `ProbabilityTheory.one_sub_sq_div_le_inv_cond_mul`,
  `ProbabilityTheory.one_sub_sq_div_le_inv_cond_mul_of_two_le`: rank-one Schur-complement
  correlation inequality.
- `ProbabilityTheory.covCorrMatrix_scaled_twoByTwo_witness`: non-isotropic `2 × 2` witness.
-/

@[expose] public section

namespace ProbabilityTheory

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder

section PrivateHelpers

private lemma single_dotProduct_single {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    (Pi.single i (1 : ℝ) : ι → ℝ) ⬝ᵥ Pi.single i (1 : ℝ) = 1 := by
  rw [dotProduct, Finset.sum_eq_single i] <;> simp +contextual

private lemma single_dotProduct_mulVec_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : Matrix ι ι ℝ) (i : ι) :
    (Pi.single i (1 : ℝ) : ι → ℝ) ⬝ᵥ Φ *ᵥ Pi.single i (1 : ℝ) = Φ i i := by
  rw [dotProduct, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, one_mul, mulVec, dotProduct, Finset.sum_eq_single i] <;>
      simp +contextual
  · intro b _ hbi; simp [hbi]
  · simp

end PrivateHelpers

/-! ### 1. Marginal Standard Deviations and Correlation Matrices -/

section CorrelationDefs
variable {ι : Type*}

/-- Marginal variance `S i i` of coordinate `i` under covariance matrix `S`. -/
def σSq (S : Matrix ι ι ℝ) (i : ι) : ℝ := S i i

/-- Definitional formula for `ProbabilityTheory.σSq`. -/
theorem σSq_def (S : Matrix ι ι ℝ) (i : ι) : σSq S i = S i i := rfl

/-- Evaluation of `ProbabilityTheory.σSq`. -/
@[simp, grind =] theorem σSq_apply (S : Matrix ι ι ℝ) (i : ι) : σSq S i = S i i := rfl

/-- Marginal standard deviation `√(S i i)` of coordinate `i` under covariance matrix `S`. -/
noncomputable def σVec (S : Matrix ι ι ℝ) (i : ι) : ℝ := Real.sqrt (S i i)

/-- Definitional formula for `ProbabilityTheory.σVec`. -/
theorem σVec_def (S : Matrix ι ι ℝ) (i : ι) : σVec S i = Real.sqrt (S i i) := rfl

/-- Evaluation of `ProbabilityTheory.σVec`. -/
@[simp, grind =] theorem σVec_apply (S : Matrix ι ι ℝ) (i : ι) :
    σVec S i = Real.sqrt (S i i) := rfl

/-- Marginal standard deviations are always nonnegative. -/
theorem σVec_nonneg (S : Matrix ι ι ℝ) (i : ι) : 0 ≤ σVec S i := Real.sqrt_nonneg _

/-- Correlation matrix `Matrix.of fun i j ↦ S i j / (σVec S i * σVec S j)` associated with `S`. -/
noncomputable def covCorrMatrix (S : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ S i j / (σVec S i * σVec S j)

/-- Definitional formula for `ProbabilityTheory.covCorrMatrix`. -/
theorem covCorrMatrix_def (S : Matrix ι ι ℝ) :
    covCorrMatrix S = Matrix.of fun i j ↦ S i j / (σVec S i * σVec S j) := rfl

/-- Entrywise evaluation of `ProbabilityTheory.covCorrMatrix`. -/
@[simp, grind =] theorem covCorrMatrix_apply (S : Matrix ι ι ℝ) (i j : ι) :
    covCorrMatrix S i j = S i j / (σVec S i * σVec S j) := rfl

/-- Every diagonal entry of a positive-definite real matrix is strictly positive. -/
theorem σSq_pos_of_posDef {S : Matrix ι ι ℝ} (hS : S.PosDef) (i : ι) : 0 < σSq S i := hS.diag_pos

/-- Every marginal standard deviation of a positive-definite matrix is strictly positive. -/
theorem σVec_pos_of_posDef {S : Matrix ι ι ℝ} (hS : S.PosDef) (i : ι) : 0 < σVec S i :=
  Real.sqrt_pos.mpr (σSq_pos_of_posDef hS i)

/-- Squaring `σVec S i` recovers `S i i` when `S` is positive definite. -/
theorem σVec_sq_of_posDef {S : Matrix ι ι ℝ} (hS : S.PosDef) (i : ι) : σVec S i ^ 2 = S i i :=
  Real.sq_sqrt (σSq_pos_of_posDef hS i).le

/-- Product identity `σVec S i * σVec S i = S i i` for positive-definite `S`. -/
theorem σVec_mul_self_of_posDef {S : Matrix ι ι ℝ} (hS : S.PosDef) (i : ι) :
    σVec S i * σVec S i = S i i := Real.mul_self_sqrt (σSq_pos_of_posDef hS i).le

/-- Every diagonal entry of `covCorrMatrix S` equals `1` when `S` is positive definite. -/
theorem covCorrMatrix_diag {S : Matrix ι ι ℝ} (hS : S.PosDef) (i : ι) :
    covCorrMatrix S i i = 1 := by
  rw [covCorrMatrix_apply, σVec_mul_self_of_posDef hS i, div_self hS.diag_pos.ne']

/-- Entrywise identification between `ProbabilityTheory.covCorrMatrix` and `Matrix.covToCorr`. -/
theorem covCorrMatrix_eq_covToCorr [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) :
    covCorrMatrix S = Matrix.covToCorr S := by
  ext i j
  simp_rw [covCorrMatrix_apply, Matrix.covToCorr_apply, σVec_apply, div_eq_mul_inv, mul_inv]
  ring

/-- The correlation matrix of a positive-definite covariance matrix is positive definite. -/
theorem posDef_covCorrMatrix [Finite ι] {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (covCorrMatrix S).PosDef := by
  classical
  let _ := Fintype.ofFinite ι
  rw [covCorrMatrix_eq_covToCorr]; exact hS.posDef_covToCorr

/-- Every entry of `covCorrMatrix S` has absolute value at most `1` for positive-definite `S`. -/
theorem abs_covCorrMatrix_apply_le_one [Finite ι] {S : Matrix ι ι ℝ} (hS : S.PosDef) (i j : ι) :
    |covCorrMatrix S i j| ≤ 1 := by
  classical
  let _ := Fintype.ofFinite ι
  rw [covCorrMatrix_eq_covToCorr]; exact hS.abs_covToCorr_apply_le_one i j

/-- Variance–correlation decomposition `S = diagonal (σVec S) * covCorrMatrix S * diagonal (σVec S)`
for any positive-definite covariance matrix `S`. -/
theorem eq_diagonal_mul_covCorrMatrix_mul_diagonal [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    S = Matrix.diagonal (σVec S) * covCorrMatrix S * Matrix.diagonal (σVec S) := by
  have hdiag : Matrix.diagonal (σVec S) = Matrix.varDiagSqrt S := by
    ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.varDiagSqrt_apply_same, σVec_apply]
    · simp only [Matrix.diagonal_apply_ne _ hij, Matrix.varDiagSqrt_apply_of_ne _ hij]
  rw [hdiag, covCorrMatrix_eq_covToCorr, hS.varDiagSqrt_mul_covToCorr_mul_varDiagSqrt]

/-- Row-sum relation `σVec S i * ∑ j, covCorrMatrix S i j * σVec S j = ∑ j, S i j`. -/
theorem covCorrMatrix_mul_σVec_eq_rowSum [Fintype ι] {S : Matrix ι ι ℝ} (hS : S.PosDef) (i : ι) :
    σVec S i * ∑ j, covCorrMatrix S i j * σVec S j = ∑ j, S i j := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hi : σVec S i ≠ 0 := (σVec_pos_of_posDef hS i).ne'
  have hj : σVec S j ≠ 0 := (σVec_pos_of_posDef hS j).ne'
  rw [covCorrMatrix_apply]; field_simp [hi, hj]

/-- Quadratic-form relation `σVec S ⬝ᵥ (covCorrMatrix S) *ᵥ (σVec S) = ∑ i, ∑ j, S i j`. -/
theorem σVec_dotProduct_covCorrMatrix_mulVec [Fintype ι] {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    σVec S ⬝ᵥ (covCorrMatrix S).mulVec (σVec S) = ∑ i, ∑ j, S i j := by
  simp only [dotProduct, mulVec]
  exact Finset.sum_congr rfl fun i _ ↦ covCorrMatrix_mul_σVec_eq_rowSum hS i

end CorrelationDefs

/-! ### 2. Diagonal Rayleigh Bounds, Condition Numbers, and Rank-1 Correlation Inequality -/

section RayleighAndCondition
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Every diagonal entry of a real symmetric matrix dominates the smallest eigenvalue. -/
theorem minEigenvalue_le_diag_of_isHermitian {Φ : Matrix ι ι ℝ} (hΦ : Φ.IsHermitian) (i : ι) :
    hΦ.minEigenvalue ≤ Φ i i := by
  have h := hΦ.minEigenvalue_mul_dotProduct_le (Pi.single i (1 : ℝ))
  rwa [single_dotProduct_single i, mul_one, single_dotProduct_mulVec_single Φ i] at h

/-- Every diagonal entry of a real symmetric matrix is bounded above by the largest eigenvalue. -/
theorem diag_le_maxEigenvalue_of_isHermitian {Φ : Matrix ι ι ℝ} (hΦ : Φ.IsHermitian) (i : ι) :
    Φ i i ≤ hΦ.maxEigenvalue := by
  have h := hΦ.dotProduct_le_maxEigenvalue_mul (Pi.single i (1 : ℝ))
  rwa [single_dotProduct_single i, mul_one, single_dotProduct_mulVec_single Φ i] at h

/-- For a real symmetric matrix with unit diagonal (`∀ i, Φ i i = 1`) on nonempty `ι`,
`λ_min(Φ) ≤ 1`. -/
theorem minEigenvalue_le_one_of_diag_eq_one {Φ : Matrix ι ι ℝ} (hΦ : Φ.IsHermitian)
    (hdiag : ∀ i, Φ i i = 1) : hΦ.minEigenvalue ≤ 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  simpa only [hdiag i₀] using minEigenvalue_le_diag_of_isHermitian hΦ i₀

/-- For a real symmetric matrix with unit diagonal (`∀ i, Φ i i = 1`) on nonempty `ι`,
`1 ≤ λ_max(Φ)`. -/
theorem one_le_maxEigenvalue_of_diag_eq_one {Φ : Matrix ι ι ℝ} (hΦ : Φ.IsHermitian)
    (hdiag : ∀ i, Φ i i = 1) : 1 ≤ hΦ.maxEigenvalue := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  simpa only [hdiag i₀] using diag_le_maxEigenvalue_of_isHermitian hΦ i₀

/-- On nonempty `ι`, `Φ.l2CondNumber = λ_max(Φ) / λ_min(Φ)` for positive-definite `Φ`. -/
theorem l2CondNumber_eq_maxEigenvalue_div_minEigenvalue {Φ : Matrix ι ι ℝ} (hΦ : Φ.PosDef) :
    Φ.l2CondNumber = hΦ.isHermitian.maxEigenvalue / hΦ.isHermitian.minEigenvalue := by
  rw [Matrix.l2CondNumber_def, hΦ.l2_opNorm_mul_l2_opNorm_inv]

/-- Inverse condition number `(Φ.l2CondNumber)⁻¹ = λ_min(Φ) / λ_max(Φ)` for positive-definite
`Φ`. -/
theorem inv_l2CondNumber_eq_minEigenvalue_div_maxEigenvalue {Φ : Matrix ι ι ℝ} (hΦ : Φ.PosDef) :
    Φ.l2CondNumber⁻¹ = hΦ.isHermitian.minEigenvalue / hΦ.isHermitian.maxEigenvalue := by
  rw [l2CondNumber_eq_maxEigenvalue_div_minEigenvalue hΦ, inv_div]

/-- Positive-definite matrices on nonempty `ι` have strictly positive `ℓ₂` condition number. -/
theorem l2CondNumber_pos_of_posDef {Φ : Matrix ι ι ℝ} (hΦ : Φ.PosDef) : 0 < Φ.l2CondNumber := by
  have hmin : 0 < hΦ.isHermitian.minEigenvalue := hΦ.minEigenvalue_pos
  have hmax : 0 < hΦ.isHermitian.maxEigenvalue :=
    hmin.trans_le hΦ.isHermitian.minEigenvalue_le_maxEigenvalue
  rw [l2CondNumber_eq_maxEigenvalue_div_minEigenvalue hΦ]; exact div_pos hmax hmin

/-- Positive-definite matrices on nonempty `ι` satisfy `1 ≤ Φ.l2CondNumber`. -/
theorem one_le_l2CondNumber_of_posDef {Φ : Matrix ι ι ℝ} (hΦ : Φ.PosDef) : 1 ≤ Φ.l2CondNumber :=
  Matrix.one_le_l2CondNumber hΦ.isUnit

end RayleighAndCondition

section RankOneSchurBound
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Rank-one projection identity: for symmetric `Φ` with `Φ i i = 1`, setting
`γ j = if j = i then σ i - (Φ *ᵥ σ) i else σ j` gives
`γ ⬝ᵥ Φ *ᵥ γ = σ ⬝ᵥ Φ *ᵥ σ - ((Φ *ᵥ σ) i) ^ 2`. -/
theorem dotProduct_sub_single_mulVec_eq {Φ : Matrix ι ι ℝ} (hΦ : Φ.IsHermitian) (i : ι)
    (hdiag : Φ i i = 1) (σ : ι → ℝ) :
    let γ : ι → ℝ := fun j ↦ if j = i then σ i - (Φ *ᵥ σ) i else σ j
    γ ⬝ᵥ Φ *ᵥ γ = σ ⬝ᵥ Φ *ᵥ σ - (Φ *ᵥ σ) i ^ 2 := by
  dsimp only; set s : ℝ := (Φ *ᵥ σ) i; set e : ι → ℝ := Pi.single i (1 : ℝ)
  have hγ : (fun j ↦ if j = i then σ i - s else σ j) = σ - s • e := by
    ext j; by_cases hji : j = i <;> simp [e, hji]
  have he_mul_σ : e ⬝ᵥ Φ *ᵥ σ = s := by
    rw [dotProduct, Finset.sum_eq_single i] <;> simp +contextual [e, s]
  have hσ_mul_e : σ ⬝ᵥ Φ *ᵥ e = s := by
    have hsym : Φᵀ = Φ := hΦ.eq
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, dotProduct_comm]; exact he_mul_σ
  have he_mul_e : e ⬝ᵥ Φ *ᵥ e = 1 := by
    simpa only [e, hdiag] using single_dotProduct_mulVec_single Φ i
  rw [hγ, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct, sub_dotProduct,
    smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, hσ_mul_e, he_mul_σ,
    he_mul_e]
  ring

/-- Dropping the `i`-th coordinate squared norm gives
`(∑ j, σ j ^ 2) - σ i ^ 2 ≤ γ ⬝ᵥ γ` for `γ j = if j = i then σ i - s i else σ j`. -/
theorem sum_sq_sub_sq_le_dotProduct_sub_single (s σ : ι → ℝ) (i : ι) :
    (∑ j, σ j ^ 2) - σ i ^ 2 ≤
      (fun j ↦ if j = i then σ i - s i else σ j) ⬝ᵥ
        (fun j ↦ if j = i then σ i - s i else σ j) := by
  set γ : ι → ℝ := fun j ↦ if j = i then σ i - s i else σ j
  have hsplit_σ : ∑ j, σ j ^ 2 = σ i ^ 2 + ∑ j ∈ Finset.univ.erase i, σ j ^ 2 :=
    (Finset.add_sum_erase Finset.univ (fun j ↦ σ j ^ 2) (Finset.mem_univ i)).symm
  have hsplit_γ : γ ⬝ᵥ γ = γ i ^ 2 + ∑ j ∈ Finset.univ.erase i, γ j ^ 2 := by
    rw [dotProduct, ← Finset.add_sum_erase Finset.univ (fun j ↦ γ j * γ j) (Finset.mem_univ i)]
    simp only [sq]
  have hrest : ∑ j ∈ Finset.univ.erase i, γ j ^ 2 = ∑ j ∈ Finset.univ.erase i, σ j ^ 2 :=
    Finset.sum_congr rfl fun j hj ↦ by simp [γ, (Finset.mem_erase.mp hj).1]
  rw [hsplit_σ, hsplit_γ, hrest]; linarith [sq_nonneg (γ i)]

/-- **Rank-1 projection / Schur-complement correlation inequality**: for nontrivial `ι`, a
positive-definite correlation matrix `Φ` (`Φ j j = 1`), and positive `σ : ι → ℝ`, setting
`v k = (1 / n) * ∑ j, Φ k j * σ j` and `vTot = (1 / n ^ 2) * (σ ⬝ᵥ Φ *ᵥ σ)` gives `0 < vTot`,
`0 < 1 - v i ^ 2 / vTot`, and
`(Φ.l2CondNumber)⁻¹ * (1 - σ i ^ 2 / ∑ j, σ j ^ 2) ≤ 1 - v i ^ 2 / vTot`. -/
theorem one_sub_sq_div_le_inv_cond_mul [Nontrivial ι] {Φ : Matrix ι ι ℝ} (hΦ : Φ.PosDef)
    (hdiag : ∀ j, Φ j j = 1) {σ : ι → ℝ} (hσ : ∀ j, 0 < σ j) (i : ι) :
    let v : ι → ℝ := fun k ↦ ((1 : ℝ) / Fintype.card ι) * ∑ j, Φ k j * σ j
    let vTot : ℝ := ((1 : ℝ) / (Fintype.card ι : ℝ) ^ 2) * (σ ⬝ᵥ Φ *ᵥ σ)
    0 < vTot ∧ 0 < 1 - v i ^ 2 / vTot ∧
      Φ.l2CondNumber⁻¹ * (1 - σ i ^ 2 / ∑ j, σ j ^ 2) ≤ 1 - v i ^ 2 / vTot := by
  dsimp only; set n : ℝ := (Fintype.card ι : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  set v : ι → ℝ := fun k ↦ ((1 : ℝ) / n) * ∑ j, Φ k j * σ j
  set vTot : ℝ := ((1 : ℝ) / n ^ 2) * (σ ⬝ᵥ Φ *ᵥ σ)
  set γ : ι → ℝ := fun j ↦ if j = i then σ i - (Φ *ᵥ σ) i else σ j
  have hσ_ne : σ ≠ 0 := fun h0 ↦ (hσ i).ne' (congrFun h0 i)
  have hσ_quad_pos : 0 < σ ⬝ᵥ Φ *ᵥ σ := by
    simpa only [star_trivial] using hΦ.dotProduct_mulVec_pos hσ_ne
  have hvTot_pos : 0 < vTot := mul_pos (one_div_pos.mpr (sq_pos_of_pos hn_pos)) hσ_quad_pos
  have hγ_quad : γ ⬝ᵥ Φ *ᵥ γ = σ ⬝ᵥ Φ *ᵥ σ - (Φ *ᵥ σ) i ^ 2 :=
    dotProduct_sub_single_mulVec_eq hΦ.isHermitian i (hdiag i) σ
  have hsub_eq : vTot - v i ^ 2 = ((1 : ℝ) / n ^ 2) * (γ ⬝ᵥ Φ *ᵥ γ) := by
    have hvi : v i = (1 / n) * (Φ *ᵥ σ) i := rfl; rw [hvi, mul_pow, hγ_quad]; dsimp only [vTot]
    ring
  obtain ⟨j₀, hj₀_ne⟩ := exists_ne i
  have hγ_ne : γ ≠ 0 := fun h0 ↦ by
    have hval := congrFun h0 j₀; simp only [γ, hj₀_ne, ↓reduceIte, Pi.zero_apply] at hval
    exact (hσ j₀).ne' hval
  have hγ_quad_pos : 0 < γ ⬝ᵥ Φ *ᵥ γ := by
    simpa only [star_trivial] using hΦ.dotProduct_mulVec_pos hγ_ne
  have hsub_pos : 0 < vTot - v i ^ 2 := by
    rw [hsub_eq]; exact mul_pos (one_div_pos.mpr (sq_pos_of_pos hn_pos)) hγ_quad_pos
  have hratio_pos : 0 < 1 - v i ^ 2 / vTot := by
    rw [one_sub_div hvTot_pos.ne']; exact div_pos hsub_pos hvTot_pos
  have hratio_eq : 1 - v i ^ 2 / vTot = (γ ⬝ᵥ Φ *ᵥ γ) / (σ ⬝ᵥ Φ *ᵥ σ) := by
    rw [one_sub_div hvTot_pos.ne', hsub_eq]; dsimp only [vTot]; field_simp [hn_pos.ne']
  have hmin_pos : 0 < hΦ.isHermitian.minEigenvalue := hΦ.minEigenvalue_pos
  have hmax_pos : 0 < hΦ.isHermitian.maxEigenvalue :=
    hmin_pos.trans_le hΦ.isHermitian.minEigenvalue_le_maxEigenvalue
  have hnorm_σ_eq : σ ⬝ᵥ σ = ∑ j, σ j ^ 2 := by simp only [dotProduct, sq]
  have hnorm_σ_pos : 0 < ∑ j, σ j ^ 2 :=
    Finset.sum_pos (fun j _ ↦ sq_pos_of_pos (hσ j)) Finset.univ_nonempty
  have hlow_γ : hΦ.isHermitian.minEigenvalue * ((∑ j, σ j ^ 2) - σ i ^ 2) ≤ γ ⬝ᵥ Φ *ᵥ γ :=
    (mul_le_mul_of_nonneg_left (sum_sq_sub_sq_le_dotProduct_sub_single (Φ *ᵥ σ) σ i)
      hmin_pos.le).trans (hΦ.isHermitian.minEigenvalue_mul_dotProduct_le γ)
  have hup_σ : σ ⬝ᵥ Φ *ᵥ σ ≤ hΦ.isHermitian.maxEigenvalue * (∑ j, σ j ^ 2) := by
    simpa only [hnorm_σ_eq] using hΦ.isHermitian.dotProduct_le_maxEigenvalue_mul σ
  refine ⟨hvTot_pos, hratio_pos, ?_⟩
  rw [inv_l2CondNumber_eq_minEigenvalue_div_maxEigenvalue hΦ, hratio_eq,
    one_sub_div hnorm_σ_pos.ne']
  calc
    (hΦ.isHermitian.minEigenvalue / hΦ.isHermitian.maxEigenvalue) *
        (((∑ j, σ j ^ 2) - σ i ^ 2) / ∑ j, σ j ^ 2) =
        (hΦ.isHermitian.minEigenvalue * ((∑ j, σ j ^ 2) - σ i ^ 2)) /
          (hΦ.isHermitian.maxEigenvalue * ∑ j, σ j ^ 2) := by ring
    _ ≤ (γ ⬝ᵥ Φ *ᵥ γ) / (hΦ.isHermitian.maxEigenvalue * ∑ j, σ j ^ 2) :=
        div_le_div_of_nonneg_right hlow_γ (mul_pos hmax_pos hnorm_σ_pos).le
    _ ≤ (γ ⬝ᵥ Φ *ᵥ γ) / (σ ⬝ᵥ Φ *ᵥ σ) :=
        div_le_div_of_nonneg_left hγ_quad_pos.le hσ_quad_pos hup_σ

/-- Cardinality `2 ≤ Fintype.card ι` form of `ProbabilityTheory.one_sub_sq_div_le_inv_cond_mul`. -/
theorem one_sub_sq_div_le_inv_cond_mul_of_two_le (hn : 2 ≤ Fintype.card ι) {Φ : Matrix ι ι ℝ}
    (hΦ : Φ.PosDef) (hdiag : ∀ j, Φ j j = 1) {σ : ι → ℝ} (hσ : ∀ j, 0 < σ j) (i : ι) :
    let v : ι → ℝ := fun k ↦ ((1 : ℝ) / Fintype.card ι) * ∑ j, Φ k j * σ j
    let vTot : ℝ := ((1 : ℝ) / (Fintype.card ι : ℝ) ^ 2) * (σ ⬝ᵥ Φ *ᵥ σ)
    0 < vTot ∧ 0 < 1 - v i ^ 2 / vTot ∧
      Φ.l2CondNumber⁻¹ * (1 - σ i ^ 2 / ∑ j, σ j ^ 2) ≤ 1 - v i ^ 2 / vTot := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact one_sub_sq_div_le_inv_cond_mul hΦ hdiag hσ i

end RankOneSchurBound

/-! ### 3. Scaled `2 × 2` Non-Vacuity Witness -/

section Witnesses

/-- Scaled non-isotropic `2 × 2` witness confirming that `covCorrMatrix` removes heterogeneous
marginal standard deviations `σVec = ![1, 2]` while preserving positive definiteness and the
underlying correlation matrix. -/
theorem covCorrMatrix_scaled_twoByTwo_witness :
    let Φ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else 1 / 2
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let S : Matrix (Fin 2) (Fin 2) ℝ := D * Φ * D
    S.PosDef ∧ Φ.l2CondNumber = 3 ∧ σVec S 0 = 1 ∧ σVec S 1 = 2 ∧
      covCorrMatrix S = Φ ∧ S ≠ Φ := by
  dsimp only
  set Φ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else 1 / 2
  set D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  set S : Matrix (Fin 2) (Fin 2) ℝ := D * Φ * D
  have hsym : Φ.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]
    intro i j; fin_cases i <;> fin_cases j <;> simp [Φ]
  have htr : Φ.trace = 2 := by rw [Matrix.trace, Fin.sum_univ_two]; simp [Φ]; norm_num
  have hdet : Φ.det = 3 / 4 := by rw [Matrix.det_fin_two]; simp [Φ]; norm_num
  have hΦ : Φ.PosDef :=
    hsym.posDef_fin_two_iff_trace_pos_and_det_pos.mpr (by rw [htr, hdet]; constructor <;> norm_num)
  have hcond : Φ.l2CondNumber = 3 := by
    rw [l2CondNumber_eq_maxEigenvalue_div_minEigenvalue hΦ,
      hΦ.isHermitian.maxEigenvalue_fin_two, hΦ.isHermitian.minEigenvalue_fin_two]
    simp only [RCLike.re_to_real, htr, hdet]
    rw [show Real.sqrt (2 ^ 2 - 4 * (3 / 4 : ℝ)) = 1 by norm_num]; norm_num
  have hD_unit : IsUnit D :=
    (Matrix.PosDef.diagonal (n := Fin 2) fun i ↦ by fin_cases i <;> norm_num).isUnit
  have hD_star : star D = D := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.isSymm_diagonal ![1, 2]).eq
  have hS : S.PosDef := by
    have h := (Matrix.IsUnit.posDef_star_right_conjugate_iff (x := Φ) hD_unit).mpr hΦ
    rwa [hD_star] at h
  have hσ0 : σVec S 0 = 1 := by simp [σVec_apply, S, D, Φ, Matrix.mul_apply]
  have hσ1 : σVec S 1 = 2 := by
    rw [σVec_apply]
    have h11 : S 1 1 = 4 := by simp [S, D, Φ, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    rw [h11, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcorr : covCorrMatrix S = Φ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [covCorrMatrix_apply, σVec_apply, S, D, Φ, Matrix.mul_apply, Fin.sum_univ_two]
  have hne : S ≠ Φ := fun hEq ↦ by
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hEq
    simp [S, D, Φ, Matrix.mul_apply, Fin.sum_univ_two] at h11; norm_num at h11
  exact ⟨hS, hcond, hσ0, hσ1, hcorr, hne⟩

end Witnesses

end ProbabilityTheory
