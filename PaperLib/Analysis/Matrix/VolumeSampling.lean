module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import PaperLib.Analysis.Matrix.CompactSVD
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.ExteriorPower.Plucker
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Matrix Volume Sampling and Spectral Selection Guarantees

Volume sampling selects an $r$-element row subset $S \subseteq \{0, \dots, n - 1\}$ of a tall
real matrix $A \in \mathbb{R}^{n \times r}$ with probability proportional to
$\det(A_S)^2$, normalized by the Cauchy--Binet Gram determinant $\det(A^{\mathsf{T}} A)$.
This module develops the exact discrete probability law `Matrix.volumeSamplingPMF`, the expected
inverse Frobenius-norm bound of Avron--Boutsidis (2013), single-draw Markov guarantees, independent
maximum-singular-value amplification (`Matrix.volumeSamplingAmplifiedPMF`) attaining probability
$1 - \delta$ for any $\delta > 0$, deterministic existence with the sharper factor
$\sqrt{r(n - r + 1)}$, and concrete $\mathrm{Fin}\,2$ and $\mathrm{Fin}\,3$ witnesses.

## Main declarations

- `Matrix.rowSetSubmatrix`, `Matrix.volumeSamplingWeight`,
  `Matrix.det_transpose_mul_self_eq_sum_volumeSamplingWeight`: ordered $r \times r$ row submatrix
  $A_S$, squared determinant weight $\det(A_S)^2$, and Cauchy--Binet Gram determinant identity
  $\det(A^{\mathsf{T}} A) = \sum_{|S| = r} \det(A_S)^2$.
- `Matrix.le_of_singularValue_min_pos`,
  `Matrix.posDef_transpose_mul_self_of_singularValue_min_pos`,
  `Matrix.trace_inv_transpose_mul_self_eq_sum_inv_sq_singularValue`,
  `Matrix.sum_trace_adjugate_rowSetSubmatrix`: positive definiteness and inverse trace of
  $A^{\mathsf{T}} A$ from $\sigma_{r-1}(A) > 0$, plus the combinatorial adjugate-trace identity
  $\sum_{|S| = r} \mathrm{tr}\!\bigl(\mathrm{adj}(A_S^{\mathsf{T}} A_S)\bigr) =
  (n - r + 1)\,\mathrm{tr}\!\bigl(\mathrm{adj}(A^{\mathsf{T}} A)\bigr)$.
- `Matrix.volumeSamplingPMF`, `Matrix.mem_support_volumeSamplingPMF_iff`,
  `Matrix.sum_volumeSamplingPMF_mul_frobenius_norm_sq_inv_le`,
  `Matrix.sum_volumeSamplingPMF_mul_inv_sq_singularValue_le`: exact volume-sampling `PMF` on
  `{S : Finset (Fin n) // S.card = r}` and the Avron--Boutsidis expected inverse-norm inequality
  $\mathbb{E}[\|A_S^{-1}\|_{\mathrm{F}}^2] \le (n - r + 1)\,\mathrm{tr}((A^{\mathsf{T}} A)^{-1})
  \le r(n - r + 1) / \sigma_{r-1}(A)^2$.
- `Matrix.exists_rowSetSubmatrix_singularValue_ge`,
  `Matrix.volumeSamplingPMF_measureReal_singularValue_ge_half`,
  `Matrix.volumeSamplingTuplePMF`, `Matrix.volumeSamplingAmplifiedPMF`,
  `Matrix.volumeSamplingAmplifiedPMF_measureReal_singularValue_ge`,
  `Matrix.exists_pmf_rowSetSubmatrix_singularValue_ge`: deterministic existence
  $\sigma_{r-1}(A_S) \ge \sigma_{r-1}(A) / \sqrt{r(n - r + 1)}$, single-draw probability
  $\ge 1/2$ at threshold $\sigma_{r-1}(A) / \sqrt{2r(n - r + 1)}$, and $m$-trial independent
  amplification to probability $\ge 1 - \delta$.
- `Matrix.volumeSampling_ones_fin_two_witness`,
  `Matrix.volumeSampling_rankDeficient_fin_three_witness`,
  `Matrix.volumeSampling_fullSupport_fin_three_witness`: exact equality, zero-probability singular
  submatrix, and full-support $\mathrm{Fin}\,2$ and $\mathrm{Fin}\,3$ witnesses.
-/

@[expose] public section

namespace Matrix

open scoped BigOperators ENNReal Matrix Matrix.Norms.Frobenius

/-! ### 1. Row-Submatrix Extraction and Cauchy–Binet Spectral Identities -/

section SubmatrixAndSpectral

/-- Ordered `r × r` row submatrix `A_S` obtained by restricting `A : Matrix (Fin n) (Fin r) R`
to the rows in `S : {S : Finset (Fin n) // S.card = r}` in ascending order. -/
def rowSetSubmatrix {R : Type*} {n r : ℕ} (A : Matrix (Fin n) (Fin r) R)
    (S : {S : Finset (Fin n) // S.card = r}) : Matrix (Fin r) (Fin r) R :=
  A.submatrix (S.1.orderEmbOfFin S.2) id

/-- Definitional expansion of `Matrix.rowSetSubmatrix`. -/
theorem rowSetSubmatrix_def {R : Type*} {n r : ℕ} (A : Matrix (Fin n) (Fin r) R)
    (S : {S : Finset (Fin n) // S.card = r}) :
    A.rowSetSubmatrix S = A.submatrix (S.1.orderEmbOfFin S.2) id :=
  rfl

/-- Entrywise evaluation of `Matrix.rowSetSubmatrix`. -/
@[simp, grind =]
theorem rowSetSubmatrix_apply {R : Type*} {n r : ℕ} (A : Matrix (Fin n) (Fin r) R)
    (S : {S : Finset (Fin n) // S.card = r}) (i j : Fin r) :
    A.rowSetSubmatrix S i j = A (S.1.orderEmbOfFin S.2 i) j :=
  rfl

/-- Unnormalized volume-sampling weight `det(A_S)^2` of an `r`-element row subset `S`. -/
def volumeSamplingWeight {n r : ℕ} (A : Matrix (Fin n) (Fin r) ℝ)
    (S : {S : Finset (Fin n) // S.card = r}) : ℝ :=
  (A.rowSetSubmatrix S).det ^ 2

/-- Definitional expansion of `Matrix.volumeSamplingWeight`. -/
theorem volumeSamplingWeight_def {n r : ℕ} (A : Matrix (Fin n) (Fin r) ℝ)
    (S : {S : Finset (Fin n) // S.card = r}) :
    A.volumeSamplingWeight S = (A.rowSetSubmatrix S).det ^ 2 :=
  rfl

/-- Every volume-sampling weight `det(A_S)^2` is nonnegative. -/
theorem volumeSamplingWeight_nonneg {n r : ℕ} (A : Matrix (Fin n) (Fin r) ℝ)
    (S : {S : Finset (Fin n) // S.card = r}) :
    0 ≤ A.volumeSamplingWeight S :=
  sq_nonneg _

/-- **Cauchy–Binet Gram determinant identity**: `(Aᵀ * A).det` equals the sum of `det(A_S)^2`
over all `r`-element row subsets `S` of `Fin n`. -/
theorem det_transpose_mul_self_eq_sum_volumeSamplingWeight {n r : ℕ}
    (A : Matrix (Fin n) (Fin r) ℝ) :
    (Aᵀ * A).det = ∑ S : {S : Finset (Fin n) // S.card = r}, A.volumeSamplingWeight S := by
  classical
  have hmul : Aᵀ * A = Matrix.of Aᵀ.row * (Matrix.of Aᵀ.row)ᵀ := by
    ext i j
    simp [Matrix.mul_apply]
  rw [hmul, TauCeti.det_mul_transpose_eq_sum_plucker_mul Aᵀ.row Aᵀ.row]
  let e : Set.powersetCard (Fin n) r ≃ {S : Finset (Fin n) // S.card = r} := Equiv.refl _
  refine Fintype.sum_equiv e _ _ fun S ↦ ?_
  rw [volumeSamplingWeight, rowSetSubmatrix, sq, TauCeti.plucker_apply]
  have hdet :
      (Matrix.of fun i j ↦ Aᵀ.row i ((Set.powersetCard.ofFinEmbEquiv.symm S) j)).det =
        (A.submatrix (S.1.orderEmbOfFin S.2) id).det := by
    rw [← Matrix.det_transpose]
    refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
    simp [Set.powersetCard.ofFinEmbEquiv_symm_apply]
  rw [hdet]
  rfl

/-- Strict positivity of the smallest singular value `A.singularValue (r - 1)` for `1 ≤ r`
forces `r ≤ n` and full column rank `A.rank = r`. -/
theorem le_of_singularValue_min_pos {n r : ℕ} (hr : 1 ≤ r)
    {A : Matrix (Fin n) (Fin r) ℝ} (hA : 0 < A.singularValue (r - 1)) :
    r ≤ n := by
  have hrank : r - 1 < A.rank := (Matrix.singularValue_pos_iff A (r - 1)).mp hA
  have hle : A.rank ≤ n := by simpa only [Fintype.card_fin] using A.rank_le_card_height
  omega

/-- For `1 ≤ r` and `0 < A.singularValue (r - 1)`, the Gram matrix `Aᵀ * A` is symmetric
positive definite. -/
theorem posDef_transpose_mul_self_of_singularValue_min_pos {n r : ℕ} (hr : 1 ≤ r)
    {A : Matrix (Fin n) (Fin r) ℝ} (hA : 0 < A.singularValue (r - 1)) :
    (Aᵀ * A).PosDef := by
  have hsymm : (Aᵀ * A).IsHermitian := by
    ext i j
    simp [Matrix.mul_apply, mul_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  let v : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 x
  have hv_ne : v ≠ 0 := fun hv ↦ hx (congrArg WithLp.ofLp hv)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hmin := Matrix.singularValue_min_mul_norm_le_norm_apply hr A v
  have hpos : 0 < ‖A.toEuclideanLin v‖ := lt_of_lt_of_le (mul_pos hA hv_pos) hmin
  have hdot : star x ⬝ᵥ (Aᵀ * A) *ᵥ x = ‖A.toEuclideanLin v‖ ^ 2 := by
    have h1 : star x ⬝ᵥ (Aᵀ * A) *ᵥ x = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, star_trivial]
    rw [h1, EuclideanSpace.norm_sq_eq]
    simp [v, dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply, sq]
  rw [hdot]
  exact sq_pos_of_pos hpos

/-- For `1 ≤ r` and `0 < A.singularValue (r - 1)`, the Gram determinant `(Aᵀ * A).det` is
strictly positive. -/
theorem det_transpose_mul_self_pos_of_singularValue_min_pos {n r : ℕ} (hr : 1 ≤ r)
    {A : Matrix (Fin n) (Fin r) ℝ} (hA : 0 < A.singularValue (r - 1)) :
    0 < (Aᵀ * A).det :=
  (posDef_transpose_mul_self_of_singularValue_min_pos hr hA).det_pos

/-- Exact spectral formula for the trace of `(Aᵀ * A)⁻¹`: when `1 ≤ r` and
`0 < A.singularValue (r - 1)`, `(Aᵀ * A)⁻¹.trace = ∑ k : Fin r, (A.singularValue k ^ 2)⁻¹`. -/
theorem trace_inv_transpose_mul_self_eq_sum_inv_sq_singularValue {n r : ℕ} (hr : 1 ≤ r)
    {A : Matrix (Fin n) (Fin r) ℝ} (hA : 0 < A.singularValue (r - 1)) :
    (Aᵀ * A)⁻¹.trace = ∑ k : Fin r, (A.singularValue k ^ 2)⁻¹ := by
  have hrn : r ≤ n := le_of_singularValue_min_pos hr hA
  let D := A.canonicalThinSVD
  have hD : D.IsOrderedThinSVD A := Matrix.isOrderedThinSVD_canonicalThinSVD A
  have hmin : min n r = r := min_eq_right hrn
  let D' := D.castRank hmin
  have hD' : D'.IsCompactSVD A := hD.1.castRank hmin
  have hs (k : Fin r) : D'.s k = A.singularValue k := by
    simpa [D', Matrix.CompactSVD.castRank_s, Matrix.singularValue_def] using
      hD.singularValues_eq (Fin.cast hmin.symm k)
  have hs_pos (k : Fin r) : 0 < D'.s k :=
    (hs k).symm ▸ lt_of_lt_of_le hA (A.singularValue_antitone (Nat.le_pred_of_lt k.isLt))
  have hV_ortho : D'.Vᵀ * D'.V = 1 := Matrix.isOrthonormalCols_iff.mp hD'.2.1
  have hV_ortho' : D'.V * D'.Vᵀ = 1 := mul_eq_one_comm.mp hV_ortho
  have hATA : Aᵀ * A = D'.V * Matrix.diagonal (fun k ↦ D'.s k ^ 2) * D'.Vᵀ := by
    have hU : D'.Uᵀ * D'.U = 1 := Matrix.isOrthonormalCols_iff.mp hD'.1
    rw [hD'.2.2.2, Matrix.CompactSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose]
    have h1 : D'.V * (Matrix.diagonal D'.s * D'.Uᵀ) * (D'.U * Matrix.diagonal D'.s * D'.Vᵀ) =
        D'.V * Matrix.diagonal D'.s * (D'.Uᵀ * D'.U) * Matrix.diagonal D'.s * D'.Vᵀ := by
      simp only [Matrix.mul_assoc]
    rw [h1, hU, Matrix.mul_one]
    have h2 : D'.V * Matrix.diagonal D'.s * Matrix.diagonal D'.s * D'.Vᵀ =
        D'.V * (Matrix.diagonal D'.s * Matrix.diagonal D'.s) * D'.Vᵀ := by
      simp only [Matrix.mul_assoc]
    rw [h2, Matrix.diagonal_mul_diagonal]
    congr 3; funext k; exact (sq (D'.s k)).symm
  let Binv : Matrix (Fin r) (Fin r) ℝ := D'.V * Matrix.diagonal (fun k ↦ (D'.s k ^ 2)⁻¹) * D'.Vᵀ
  have hmul : Binv * (Aᵀ * A) = 1 := by
    rw [hATA]
    have h1 : (D'.V * Matrix.diagonal (fun k ↦ (D'.s k ^ 2)⁻¹) * D'.Vᵀ) *
        (D'.V * Matrix.diagonal (fun k ↦ D'.s k ^ 2) * D'.Vᵀ) =
        D'.V * Matrix.diagonal (fun k ↦ (D'.s k ^ 2)⁻¹) * (D'.Vᵀ * D'.V) *
          Matrix.diagonal (fun k ↦ D'.s k ^ 2) * D'.Vᵀ := by simp only [Matrix.mul_assoc]
    rw [h1, hV_ortho, Matrix.mul_one]
    have h2 : D'.V * Matrix.diagonal (fun k ↦ (D'.s k ^ 2)⁻¹) *
        Matrix.diagonal (fun k ↦ D'.s k ^ 2) * D'.Vᵀ =
        D'.V * (Matrix.diagonal (fun k ↦ (D'.s k ^ 2)⁻¹) *
          Matrix.diagonal (fun k ↦ D'.s k ^ 2)) * D'.Vᵀ := by simp only [Matrix.mul_assoc]
    rw [h2, Matrix.diagonal_mul_diagonal]
    have hdiag1 : (fun k : Fin r ↦ (D'.s k ^ 2)⁻¹ * D'.s k ^ 2) = fun _ ↦ 1 := by
      funext k; exact inv_mul_cancel₀ (pow_ne_zero 2 (hs_pos k).ne')
    rw [hdiag1, Matrix.diagonal_one, Matrix.mul_one, hV_ortho']
  rw [Matrix.inv_eq_left_inv hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV_ortho,
    Matrix.one_mul, Matrix.trace_diagonal]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hs k]

/-- Upper bound `(Aᵀ * A)⁻¹.trace ≤ r / A.singularValue (r - 1) ^ 2` when `1 ≤ r` and
`0 < A.singularValue (r - 1)`. -/
theorem trace_inv_transpose_mul_self_le_card_div_sq_singularValue {n r : ℕ} (hr : 1 ≤ r)
    {A : Matrix (Fin n) (Fin r) ℝ} (hA : 0 < A.singularValue (r - 1)) :
    (Aᵀ * A)⁻¹.trace ≤ (r : ℝ) / A.singularValue (r - 1) ^ 2 := by
  rw [trace_inv_transpose_mul_self_eq_sum_inv_sq_singularValue hr hA]
  refine (Finset.sum_le_sum fun k _ ↦ inv_anti₀ (sq_pos_of_pos hA) (pow_le_pow_left₀ hA.le
    (A.singularValue_antitone (Nat.le_pred_of_lt k.isLt)) 2)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv]

/-- Any nonsingular square real matrix `M : Matrix (Fin r) (Fin r) ℝ` with `1 ≤ r` has strictly
positive smallest singular value `0 < M.singularValue (r - 1)`. -/
theorem singularValue_min_pos_of_det_ne_zero {r : ℕ} (hr : 1 ≤ r)
    {M : Matrix (Fin r) (Fin r) ℝ} (hM : M.det ≠ 0) :
    0 < M.singularValue (r - 1) := by
  let D := M.canonicalThinSVD
  have hD : D.IsOrderedThinSVD M := Matrix.isOrderedThinSVD_canonicalThinSVD M
  have hmin : min r r = r := min_self r
  let D' := D.castRank hmin
  have hD' : D'.IsCompactSVD M := hD.1.castRank hmin
  have hU : D'.U.det ^ 2 = 1 := by
    have hu : (D'.Uᵀ * D'.U).det = 1 := by
      rw [Matrix.isOrthonormalCols_iff.mp hD'.1, Matrix.det_one]
    rwa [Matrix.det_mul, Matrix.det_transpose, ← sq] at hu
  have hV : D'.Vᵀ.det ^ 2 = 1 := by
    have hv : (D'.Vᵀ * D'.V).det = 1 := by
      rw [Matrix.isOrthonormalCols_iff.mp hD'.2.1, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq] at hv; rwa [Matrix.det_transpose]
  have habs_U : |D'.U.det| = 1 := by rcases sq_eq_one_iff.mp hU with h1 | h1 <;> simp [h1]
  have habs_V : |D'.Vᵀ.det| = 1 := by rcases sq_eq_one_iff.mp hV with h1 | h1 <;> simp [h1]
  have hprod : ∏ i : Fin r, D'.s i = |M.det| := by
    have hdet : M.det = D'.U.det * (Matrix.diagonal D'.s).det * D'.Vᵀ.det := by
      rw [← Matrix.det_mul, ← Matrix.det_mul, ← Matrix.CompactSVD.eval_def, ← hD'.2.2.2]
    rw [hdet, abs_mul, abs_mul, habs_U, habs_V, one_mul, mul_one, Matrix.det_diagonal]
    exact (abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ hD'.2.2.1 i)).symm
  have hprod_pos : 0 < ∏ i : Fin r, D'.s i := hprod.symm ▸ abs_pos.mpr hM
  have hs_pos : ∀ i : Fin r, 0 < D'.s i := fun i ↦ by
    by_contra hle
    have hp0 : ∏ j : Fin r, D'.s j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (le_antisymm (not_lt.mp hle) (hD'.2.2.1 i))
    linarith
  have hlast := hs_pos ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩
  simpa [D', Matrix.CompactSVD.castRank_s, Matrix.singularValue_def] using
    (hD.singularValues_eq (Fin.cast hmin.symm ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩)) ▸ hlast

/-- For an invertible square matrix `M` with `1 ≤ r`, the reciprocal smallest singular value
is bounded above by `M⁻¹.spectralNorm`. -/
theorem inv_singularValue_min_le_spectralNorm_inv {r : ℕ} (hr : 1 ≤ r)
    {M : Matrix (Fin r) (Fin r) ℝ} (hM : M.det ≠ 0) :
    (M.singularValue (r - 1))⁻¹ ≤ M⁻¹.spectralNorm := by
  have hs_pos : 0 < M.singularValue (r - 1) := singularValue_min_pos_of_det_ne_zero hr hM
  let D := M.canonicalThinSVD
  have hD : D.IsOrderedThinSVD M := Matrix.isOrderedThinSVD_canonicalThinSVD M
  have hmin : min r r = r := min_self r
  let D' := D.castRank hmin
  have hD' : D'.IsCompactSVD M := hD.1.castRank hmin
  let k0 : Fin r := ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩
  have hk0_eq : D'.s k0 = M.singularValue (r - 1) := by
    simpa [D', k0, Matrix.CompactSVD.castRank_s, Matrix.singularValue_def] using
      hD.singularValues_eq (Fin.cast hmin.symm k0)
  let u : Fin r → ℝ := fun i ↦ D'.U i k0
  let v : Fin r → ℝ := fun j ↦ D'.V j k0
  have hMinv_u : M⁻¹ *ᵥ u = (M.singularValue (r - 1))⁻¹ • v := by
    have h1 := congrArg (M⁻¹ *ᵥ ·) (hD'.mulVec_col_V k0)
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM),
      Matrix.one_mulVec, Matrix.mulVec_smul] at h1
    have h2 := congrArg ((D'.s k0)⁻¹ • ·) h1
    rw [smul_smul, inv_mul_cancel₀ (hk0_eq ▸ hs_pos.ne'), one_smul] at h2
    exact (hk0_eq ▸ h2).symm
  have hu_norm : ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin r))‖ = 1 := by
    rw [← Real.sqrt_one, EuclideanSpace.norm_eq]; congr 1
    simpa [u, dotProduct, Real.norm_eq_abs, sq_abs, sq] using hD'.dotProduct_col_U k0 k0
  have hv_norm : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin r))‖ = 1 := by
    rw [← Real.sqrt_one, EuclideanSpace.norm_eq]; congr 1
    simpa [v, dotProduct, Real.norm_eq_abs, sq_abs, sq] using hD'.dotProduct_col_V k0 k0
  have hle := Matrix.norm_toEuclideanLin_le_spectralNorm M⁻¹ (WithLp.toLp 2 u)
  have hlin : M⁻¹.toEuclideanLin (WithLp.toLp 2 u) =
      (M.singularValue (r - 1))⁻¹ • WithLp.toLp 2 v := WithLp.ofLp_injective 2 hMinv_u
  rw [hlin, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), hv_norm, hu_norm,
    mul_one, mul_one] at hle
  exact hle

/-- Squared reciprocal smallest singular value is bounded above by the squared Frobenius norm
of `M⁻¹` whenever `1 ≤ r` and `M.det ≠ 0`. -/
theorem inv_sq_singularValue_min_le_frobenius_norm_sq_inv {r : ℕ} (hr : 1 ≤ r)
    {M : Matrix (Fin r) (Fin r) ℝ} (hM : M.det ≠ 0) :
    (M.singularValue (r - 1))⁻¹ ^ 2 ≤ ‖M⁻¹‖ ^ 2 := by
  have hs_pos : 0 < M.singularValue (r - 1) := singularValue_min_pos_of_det_ne_zero hr hM
  have hle := (inv_singularValue_min_le_spectralNorm_inv hr hM).trans
    (Matrix.spectralNorm_le_frobenius_norm M⁻¹)
  exact pow_le_pow_left₀ (inv_nonneg.mpr hs_pos.le) hle 2

private lemma frobenius_norm_sq_eq_trace_transpose_mul {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖M‖ ^ 2 = (Mᵀ * M).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

/-- For an invertible square real matrix `M`, `‖M⁻¹‖_F ^ 2 = (Mᵀ * M)⁻¹.trace`. -/
theorem frobenius_norm_sq_inv_eq_trace_inv_transpose_mul_self {r : ℕ}
    {M : Matrix (Fin r) (Fin r) ℝ} :
    ‖M⁻¹‖ ^ 2 = (Mᵀ * M)⁻¹.trace := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul, Matrix.transpose_nonsing_inv,
    Matrix.trace_mul_comm Mᵀ⁻¹ M⁻¹, ← Matrix.mul_inv_rev Mᵀ M]

private lemma mem_coe_powersetCard_iff {I : Type*} [LinearOrder I] {k : ℕ}
    (s : Set.powersetCard I k) (x : I) :
    x ∈ (s : Finset I) ↔ x ∈ Set.range (Set.powersetCard.ofFinEmbEquiv.symm s) :=
  (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s x).symm

private lemma bijective_ofFinEmbEquiv_succAbove (k : ℕ) :
    Function.Bijective (fun a : Fin (k + 1) ↦
      Set.powersetCard.ofFinEmbEquiv (Fin.succAboveOrderEmb a)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab ↦ ?_, ?_⟩
  · have h1 := congrArg Set.powersetCard.ofFinEmbEquiv.symm hab
    simp only [Equiv.symm_apply_apply] at h1
    have hrange : Set.range (Fin.succAbove a) = Set.range (Fin.succAbove b) :=
      congrArg (fun f : Fin k ↪o Fin (k + 1) ↦ Set.range f) h1
    by_contra hne
    have ha : a ∈ Set.range (Fin.succAbove b) := Fin.exists_succAbove_eq hne
    rw [← hrange] at ha
    obtain ⟨j, hj⟩ := ha
    exact Fin.succAbove_ne a j hj
  · rw [Fintype.card_fin, Nat.card_eq_fintype_card.symm, Set.powersetCard.card,
      Nat.card_eq_fintype_card, Fintype.card_fin, Nat.choose_succ_self_right]

private lemma trace_adjugate_transpose_mul_self_eq_sum {m k : ℕ}
    (B : Matrix (Fin m) (Fin (k + 1)) ℝ) :
    (Bᵀ * B).adjugate.trace =
      ∑ j : Fin (k + 1), ∑ s : Set.powersetCard (Fin m) k,
        (B.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) j.succAbove).det ^ 2 := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.adjugate_fin_succ_eq_det_submatrix]
  have hpow : (-1 : ℝ) ^ ((j : ℕ) + (j : ℕ)) = 1 := by
    rw [← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [hpow, one_mul]
  have hsub : (Bᵀ * B).submatrix j.succAbove j.succAbove =
      (B.submatrix id j.succAbove)ᵀ * (B.submatrix id j.succAbove) := by
    ext u v; simp [Matrix.mul_apply]
  have hmul : (B.submatrix id j.succAbove)ᵀ * (B.submatrix id j.succAbove) =
      Matrix.of (B.submatrix id j.succAbove)ᵀ.row *
        (Matrix.of (B.submatrix id j.succAbove)ᵀ.row)ᵀ := by
    ext u v; simp [Matrix.mul_apply]
  rw [hsub, hmul, TauCeti.det_mul_transpose_eq_sum_plucker_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [sq, TauCeti.plucker_apply]
  have hdet :
      (Matrix.of fun i j_1 ↦
        (B.submatrix id j.succAbove)ᵀ.row i
          ((Set.powersetCard.ofFinEmbEquiv.symm s) j_1)).det =
        (B.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) j.succAbove).det := by
    rw [← Matrix.det_transpose]
    refine congrArg Matrix.det (Matrix.ext fun u v ↦ ?_)
    simp
  rw [hdet]

private lemma trace_adjugate_transpose_mul_self_nonneg {m r : ℕ}
    (B : Matrix (Fin m) (Fin r) ℝ) :
    0 ≤ (Bᵀ * B).adjugate.trace := by
  rcases r with _ | k
  · simp [Matrix.trace]
  · rw [trace_adjugate_transpose_mul_self_eq_sum]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma card_fiber_succAbove_proj {n k : ℕ} (T : Set.powersetCard (Fin n) k) :
    (Finset.univ.filter (fun p : Set.powersetCard (Fin n) (k + 1) × Fin (k + 1) ↦
      Set.powersetCard.ofFinEmbEquiv
        ((Fin.succAboveOrderEmb p.2).trans (Set.powersetCard.ofFinEmbEquiv.symm p.1)) = T)).card =
      n - k := by
  classical
  let proj : Set.powersetCard (Fin n) (k + 1) × Fin (k + 1) → Set.powersetCard (Fin n) k :=
    fun p ↦ Set.powersetCard.ofFinEmbEquiv
      ((Fin.succAboveOrderEmb p.2).trans (Set.powersetCard.ofFinEmbEquiv.symm p.1))
  have hproj_eq (p : Set.powersetCard (Fin n) (k + 1) × Fin (k + 1)) :
      ((Fin.succAboveOrderEmb p.2).trans (Set.powersetCard.ofFinEmbEquiv.symm p.1) :
          Fin k → Fin n) = Set.powersetCard.ofFinEmbEquiv.symm (proj p) := by
    simp only [proj, Equiv.symm_apply_apply, RelEmbedding.coe_trans]
  have hcard_sdiff : (Finset.univ \ (T : Finset (Fin n))).card = n - k := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Set.powersetCard.card_eq]
  rw [← hcard_sdiff]
  refine Finset.card_bij (fun p _ ↦ Set.powersetCard.ofFinEmbEquiv.symm p.1 p.2) ?_ ?_ ?_
  · intro p hp
    have hpT : proj p = T := (Finset.mem_filter.mp hp).2
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, fun hmem ↦ ?_⟩
    change (Set.powersetCard.ofFinEmbEquiv.symm p.1) p.2 ∈ (T : Finset (Fin n)) at hmem
    rw [mem_coe_powersetCard_iff, ← hpT, ← hproj_eq p] at hmem
    obtain ⟨i, hi⟩ := hmem
    simp only [RelEmbedding.coe_trans, Function.comp_apply, Fin.coe_succAboveOrderEmb] at hi
    exact Fin.succAbove_ne p.2 i ((Set.powersetCard.ofFinEmbEquiv.symm p.1).injective hi)
  · intro p hp q hq heq
    have hrange (r0 : Set.powersetCard (Fin n) (k + 1) × Fin (k + 1)) (hr0 : proj r0 = T) :
        (r0.1 : Finset (Fin n)) =
          insert (Set.powersetCard.ofFinEmbEquiv.symm r0.1 r0.2) (T : Finset (Fin n)) := by
      ext z
      rw [Finset.mem_insert, mem_coe_powersetCard_iff, mem_coe_powersetCard_iff, ← hr0,
        ← hproj_eq r0]
      simp only [Set.mem_range, RelEmbedding.coe_trans, Function.comp_apply,
        Fin.coe_succAboveOrderEmb]
      constructor
      · rintro ⟨a, ha⟩
        rcases eq_or_ne a r0.2 with rfl | hne
        · exact Or.inl ha.symm
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne
          exact Or.inr ⟨i, ha⟩
      · rintro (rfl | ⟨i, hi⟩)
        · exact ⟨r0.2, rfl⟩
        · exact ⟨r0.2.succAbove i, hi⟩
    have hpq1 : p.1 = q.1 := SetCoe.ext
      ((hrange p (Finset.mem_filter.mp hp).2).trans
        (by rw [heq, ← hrange q (Finset.mem_filter.mp hq).2]))
    have hpq2 : p.2 = q.2 := by
      have hpq1' := congrArg Set.powersetCard.ofFinEmbEquiv.symm hpq1
      exact (Set.powersetCard.ofFinEmbEquiv.symm q.1).injective
        (by rw [← heq]; exact congrArg (fun f ↦ f p.2) hpq1'.symm)
    exact Prod.ext hpq1 hpq2
  · intro x hx
    rw [Finset.mem_sdiff] at hx
    let Sfin : Finset (Fin n) := insert x (T : Finset (Fin n))
    have hScard : Sfin.card = k + 1 := by
      rw [Finset.card_insert_of_notMem hx.2, Set.powersetCard.card_eq]
    let S : Set.powersetCard (Fin n) (k + 1) := ⟨Sfin, by simpa [Set.powersetCard] using hScard⟩
    obtain ⟨a, ha⟩ : x ∈ Set.range (Set.powersetCard.ofFinEmbEquiv.symm S) := by
      rw [Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]; exact Finset.mem_insert_self x _
    refine ⟨(S, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ha⟩
    apply SetCoe.ext; ext z
    rw [mem_coe_powersetCard_iff, mem_coe_powersetCard_iff]
    simp only [Equiv.symm_apply_apply, Set.mem_range, RelEmbedding.coe_trans,
      Function.comp_apply, Fin.coe_succAboveOrderEmb]
    constructor
    · rintro ⟨i, hi⟩
      have hzS : z ∈ Sfin := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S z).mp
        ⟨a.succAbove i, hi⟩
      have hzx : z ≠ x := fun hzx ↦ Fin.succAbove_ne a i
        ((Set.powersetCard.ofFinEmbEquiv.symm S).injective (hi.trans (hzx ▸ ha).symm))
      rcases Finset.mem_insert.mp hzS with rfl | hzT
      · exact absurd rfl hzx
      · exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T z).mpr hzT
    · intro hzT
      have hzT' : z ∈ (T : Finset (Fin n)) :=
        (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T z).mp hzT
      have hzx : z ≠ x := fun hzx ↦ hx.2 (hzx ▸ hzT')
      obtain ⟨b, hb⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S z).mpr
        (Finset.mem_insert_of_mem hzT')
      have hba : b ≠ a := fun hba ↦ hzx (by rw [← hb, hba, ha])
      obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hba
      exact ⟨i, hi.symm ▸ hb⟩

private lemma sum_trace_adjugate_submatrix_aux {n k : ℕ} (A : Matrix (Fin n) (Fin (k + 1)) ℝ) :
    (∑ S : Set.powersetCard (Fin n) (k + 1),
      ((A.submatrix (Set.powersetCard.ofFinEmbEquiv.symm S) id)ᵀ *
        (A.submatrix (Set.powersetCard.ofFinEmbEquiv.symm S) id)).adjugate.trace) =
      ((n - k : ℕ) : ℝ) * (Aᵀ * A).adjugate.trace := by
  classical
  simp_rw [trace_adjugate_transpose_mul_self_eq_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let e := Equiv.ofBijective _ (bijective_ofFinEmbEquiv_succAbove k)
  have hinner (S : Set.powersetCard (Fin n) (k + 1)) :
      (∑ s : Set.powersetCard (Fin (k + 1)) k,
        ((A.submatrix (Set.powersetCard.ofFinEmbEquiv.symm S) id).submatrix
          (Set.powersetCard.ofFinEmbEquiv.symm s) j.succAbove).det ^ 2) =
        ∑ a : Fin (k + 1),
          (A.submatrix (Fin.succAboveOrderEmb a |>.trans
            (Set.powersetCard.ofFinEmbEquiv.symm S)) j.succAbove).det ^ 2 := by
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have he : Set.powersetCard.ofFinEmbEquiv.symm (e a) = Fin.succAboveOrderEmb a := by
      change Set.powersetCard.ofFinEmbEquiv.symm
        (Set.powersetCard.ofFinEmbEquiv (Fin.succAboveOrderEmb a)) = _
      exact Equiv.symm_apply_apply _ _
    rw [he]
    rfl
  simp_rw [hinner]
  let proj : Set.powersetCard (Fin n) (k + 1) × Fin (k + 1) → Set.powersetCard (Fin n) k :=
    fun p ↦ Set.powersetCard.ofFinEmbEquiv
      ((Fin.succAboveOrderEmb p.2).trans (Set.powersetCard.ofFinEmbEquiv.symm p.1))
  rw [← Fintype.sum_prod_type']
  rw [← Finset.sum_fiberwise
    (Finset.univ : Finset (Set.powersetCard (Fin n) (k + 1) × Fin (k + 1))) proj
    (fun p ↦ (A.submatrix ((Fin.succAboveOrderEmb p.2).trans
      (Set.powersetCard.ofFinEmbEquiv.symm p.1)) j.succAbove).det ^ 2)]
  have hfiber (T : Set.powersetCard (Fin n) k) :
      (∑ p ∈ Finset.univ.filter (fun p ↦ proj p = T),
        (A.submatrix ((Fin.succAboveOrderEmb p.2).trans
          (Set.powersetCard.ofFinEmbEquiv.symm p.1)) j.succAbove).det ^ 2) =
        ((n - k : ℕ) : ℝ) *
          (A.submatrix (Set.powersetCard.ofFinEmbEquiv.symm T) j.succAbove).det ^ 2 := by
    have hconst : ∀ p ∈ Finset.univ.filter (fun p ↦ proj p = T),
        (A.submatrix ((Fin.succAboveOrderEmb p.2).trans
          (Set.powersetCard.ofFinEmbEquiv.symm p.1)) j.succAbove).det ^ 2 =
          (A.submatrix (Set.powersetCard.ofFinEmbEquiv.symm T) j.succAbove).det ^ 2 := by
      intro p hp
      have hpT : proj p = T := (Finset.mem_filter.mp hp).2
      have hfn : ((Fin.succAboveOrderEmb p.2).trans
          (Set.powersetCard.ofFinEmbEquiv.symm p.1) : Fin k → Fin n) =
          Set.powersetCard.ofFinEmbEquiv.symm T := by
        simp only [← hpT, proj, Equiv.symm_apply_apply, RelEmbedding.coe_trans]
      rw [hfn]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_fiber_succAbove_proj]
  simp_rw [hfiber]
  rw [← Finset.mul_sum]

/-- **Combinatorial adjugate-trace identity for volume sampling**: for
`A : Matrix (Fin n) (Fin (k + 1)) ℝ`, the sum of `((A_S)ᵀ * A_S).adjugate.trace` over all
`(k + 1)`-element row subsets `S` equals `(n - k) * (Aᵀ * A).adjugate.trace`. -/
theorem sum_trace_adjugate_rowSetSubmatrix {n k : ℕ} (A : Matrix (Fin n) (Fin (k + 1)) ℝ) :
    (∑ S : {S : Finset (Fin n) // S.card = k + 1},
      ((A.rowSetSubmatrix S)ᵀ * A.rowSetSubmatrix S).adjugate.trace) =
      ((n - k : ℕ) : ℝ) * (Aᵀ * A).adjugate.trace := by
  classical
  let e : Set.powersetCard (Fin n) (k + 1) ≃ {S : Finset (Fin n) // S.card = k + 1} :=
    Equiv.refl _
  have heq :
      (∑ S : {S : Finset (Fin n) // S.card = k + 1},
        ((A.rowSetSubmatrix S)ᵀ * A.rowSetSubmatrix S).adjugate.trace) =
        ∑ S : Set.powersetCard (Fin n) (k + 1),
          ((A.submatrix (Set.powersetCard.ofFinEmbEquiv.symm S) id)ᵀ *
            (A.submatrix (Set.powersetCard.ofFinEmbEquiv.symm S) id)).adjugate.trace := by
    refine (Fintype.sum_equiv e _ _ fun S ↦ ?_).symm
    simp only [e, rowSetSubmatrix, Set.powersetCard.ofFinEmbEquiv_symm_apply]
    rfl
  rw [heq, sum_trace_adjugate_submatrix_aux]

end SubmatrixAndSpectral

/-! ### 2. Volume Sampling PMF and Expected Inverse Frobenius Norm -/

section VolumeSamplingPMF

/-- **Volume sampling probability mass function** on `r`-element row subsets of
`A : Matrix (Fin n) (Fin r) ℝ`, assigning mass `det(A_S)^2 / det(Aᵀ * A)` to each `S`. -/
noncomputable def volumeSamplingPMF {n r : ℕ} (A : Matrix (Fin n) (Fin r) ℝ)
    (hdet : 0 < (Aᵀ * A).det) : PMF {S : Finset (Fin n) // S.card = r} :=
  PMF.ofFintype (fun S ↦ ENNReal.ofReal (A.volumeSamplingWeight S / (Aᵀ * A).det)) <| by
    have hnonneg : ∀ S : {S : Finset (Fin n) // S.card = r},
        0 ≤ A.volumeSamplingWeight S / (Aᵀ * A).det :=
      fun S ↦ div_nonneg (A.volumeSamplingWeight_nonneg S) hdet.le
    rw [← ENNReal.ofReal_sum_of_nonneg (fun S _ ↦ hnonneg S), ← Finset.sum_div,
      ← det_transpose_mul_self_eq_sum_volumeSamplingWeight A, div_self hdet.ne', ENNReal.ofReal_one]

/-- Definitional unfolding of `Matrix.volumeSamplingPMF`. -/
theorem volumeSamplingPMF_def {n r : ℕ} (A : Matrix (Fin n) (Fin r) ℝ)
    (hdet : 0 < (Aᵀ * A).det) :
    A.volumeSamplingPMF hdet =
      PMF.ofFintype (fun S ↦ ENNReal.ofReal (A.volumeSamplingWeight S / (Aᵀ * A).det)) (by
        have hnonneg : ∀ S : {S : Finset (Fin n) // S.card = r},
            0 ≤ A.volumeSamplingWeight S / (Aᵀ * A).det :=
          fun S ↦ div_nonneg (A.volumeSamplingWeight_nonneg S) hdet.le
        rw [← ENNReal.ofReal_sum_of_nonneg (fun S _ ↦ hnonneg S), ← Finset.sum_div,
          ← det_transpose_mul_self_eq_sum_volumeSamplingWeight A, div_self hdet.ne',
          ENNReal.ofReal_one]) :=
  rfl

/-- Pointwise `ℝ≥0∞` evaluation of `Matrix.volumeSamplingPMF`. -/
@[simp, grind =]
theorem volumeSamplingPMF_apply {n r : ℕ} (A : Matrix (Fin n) (Fin r) ℝ)
    (hdet : 0 < (Aᵀ * A).det) (S : {S : Finset (Fin n) // S.card = r}) :
    A.volumeSamplingPMF hdet S = ENNReal.ofReal (A.volumeSamplingWeight S / (Aᵀ * A).det) :=
  rfl

/-- Real-valued probability mass of `S` under `Matrix.volumeSamplingPMF`. -/
@[grind =]
theorem toReal_volumeSamplingPMF_apply {n r : ℕ} (A : Matrix (Fin n) (Fin r) ℝ)
    (hdet : 0 < (Aᵀ * A).det) (S : {S : Finset (Fin n) // S.card = r}) :
    (A.volumeSamplingPMF hdet S).toReal = (A.rowSetSubmatrix S).det ^ 2 / (Aᵀ * A).det := by
  rw [volumeSamplingPMF_apply, ENNReal.toReal_ofReal
    (div_nonneg (A.volumeSamplingWeight_nonneg S) hdet.le), volumeSamplingWeight_def]

/-- Support characterization for `Matrix.volumeSamplingPMF`: a row subset `S` has positive
sampling probability if and only if the `r × r` submatrix `A.rowSetSubmatrix S` is invertible. -/
theorem mem_support_volumeSamplingPMF_iff {n r : ℕ} (A : Matrix (Fin n) (Fin r) ℝ)
    (hdet : 0 < (Aᵀ * A).det) (S : {S : Finset (Fin n) // S.card = r}) :
    S ∈ (A.volumeSamplingPMF hdet).support ↔ (A.rowSetSubmatrix S).det ≠ 0 := by
  rw [PMF.mem_support_iff, volumeSamplingPMF_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  rw [div_pos_iff_of_pos_right hdet, volumeSamplingWeight_def, sq_pos_iff]

/-- Every subset in the support of `Matrix.volumeSamplingPMF` yields an invertible submatrix. -/
theorem rowSetSubmatrix_det_ne_zero_of_mem_support {n r : ℕ} {A : Matrix (Fin n) (Fin r) ℝ}
    {hdet : 0 < (Aᵀ * A).det} {S : {S : Finset (Fin n) // S.card = r}}
    (hS : S ∈ (A.volumeSamplingPMF hdet).support) :
    (A.rowSetSubmatrix S).det ≠ 0 :=
  (mem_support_volumeSamplingPMF_iff A hdet S).mp hS

/-- Every subset in the support of `Matrix.volumeSamplingPMF` for `1 ≤ r` has strictly positive
smallest singular value `0 < (A.rowSetSubmatrix S).singularValue (r - 1)`. -/
theorem singularValue_rowSetSubmatrix_pos_of_mem_support {n r : ℕ} (hr : 1 ≤ r)
    {A : Matrix (Fin n) (Fin r) ℝ} {hdet : 0 < (Aᵀ * A).det}
    {S : {S : Finset (Fin n) // S.card = r}}
    (hS : S ∈ (A.volumeSamplingPMF hdet).support) :
    0 < (A.rowSetSubmatrix S).singularValue (r - 1) :=
  singularValue_min_pos_of_det_ne_zero hr (rowSetSubmatrix_det_ne_zero_of_mem_support hS)

private lemma det_transpose_mul_self_rowSetSubmatrix {n r : ℕ} (A : Matrix (Fin n) (Fin r) ℝ)
    (S : {S : Finset (Fin n) // S.card = r}) :
    ((A.rowSetSubmatrix S)ᵀ * A.rowSetSubmatrix S).det = (A.rowSetSubmatrix S).det ^ 2 := by
  rw [Matrix.det_mul, Matrix.det_transpose, sq]

private lemma inv_eq_inv_det_smul_adjugate {r : ℕ} {B : Matrix (Fin r) (Fin r) ℝ}
    (_hB : B.det ≠ 0) :
    B⁻¹ = (B.det)⁻¹ • B.adjugate := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv]

/-- **Avron--Boutsidis expected inverse Frobenius norm bound**: for `1 ≤ r ≤ n` and
`0 < (Aᵀ * A).det`, the expected squared Frobenius norm of `(A_S)⁻¹` under `volumeSamplingPMF`
is bounded above by `(n - r + 1) * (Aᵀ * A)⁻¹.trace`. -/
theorem sum_volumeSamplingPMF_mul_frobenius_norm_sq_inv_le {n r : ℕ} (hr : 1 ≤ r)
    (hrn : r ≤ n) (A : Matrix (Fin n) (Fin r) ℝ) (hdet : 0 < (Aᵀ * A).det) :
    (∑ S : {S : Finset (Fin n) // S.card = r},
      if (A.rowSetSubmatrix S).det ≠ 0 then
        (A.volumeSamplingPMF hdet S).toReal * ‖(A.rowSetSubmatrix S)⁻¹‖ ^ 2
      else 0) ≤
      ((n : ℝ) - (r : ℝ) + 1) * (Aᵀ * A)⁻¹.trace := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hr) with ⟨k, rfl⟩
  have hk : k ≤ n := Nat.le_of_succ_le hrn
  have hcast : ((n : ℝ) - ((k + 1 : ℕ) : ℝ) + 1) = ((n - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk]
    push_cast
    ring
  rw [hcast]
  have hterm : ∀ S : {S : Finset (Fin n) // S.card = k + 1},
      (if (A.rowSetSubmatrix S).det ≠ 0 then
        (A.volumeSamplingPMF hdet S).toReal * ‖(A.rowSetSubmatrix S)⁻¹‖ ^ 2
      else 0) ≤
        ((A.rowSetSubmatrix S)ᵀ * A.rowSetSubmatrix S).adjugate.trace / (Aᵀ * A).det := by
    intro S
    by_cases hS : (A.rowSetSubmatrix S).det ≠ 0
    · rw [ite_eq_left hS, toReal_volumeSamplingPMF_apply,
        frobenius_norm_sq_inv_eq_trace_inv_transpose_mul_self]
      have hGS_det : ((A.rowSetSubmatrix S)ᵀ * A.rowSetSubmatrix S).det ≠ 0 := by
        rw [det_transpose_mul_self_rowSetSubmatrix]
        exact pow_ne_zero 2 hS
      rw [inv_eq_inv_det_smul_adjugate hGS_det, Matrix.trace_smul, smul_eq_mul,
        det_transpose_mul_self_rowSetSubmatrix]
      have hsq_ne : (A.rowSetSubmatrix S).det ^ 2 ≠ 0 := pow_ne_zero 2 hS
      rw [div_mul_eq_mul_div, mul_inv_cancel_left₀ hsq_ne]
    · push Not at hS
      rw [ite_eq_right (not_not.mpr hS)]
      exact div_nonneg (trace_adjugate_transpose_mul_self_nonneg _) hdet.le
  calc
    (∑ S : {S : Finset (Fin n) // S.card = k + 1},
        if (A.rowSetSubmatrix S).det ≠ 0 then
          (A.volumeSamplingPMF hdet S).toReal * ‖(A.rowSetSubmatrix S)⁻¹‖ ^ 2
        else 0)
        ≤ ∑ S : {S : Finset (Fin n) // S.card = k + 1},
            ((A.rowSetSubmatrix S)ᵀ * A.rowSetSubmatrix S).adjugate.trace / (Aᵀ * A).det :=
          Finset.sum_le_sum fun S _ ↦ hterm S
    _ = (∑ S : {S : Finset (Fin n) // S.card = k + 1},
            ((A.rowSetSubmatrix S)ᵀ * A.rowSetSubmatrix S).adjugate.trace) / (Aᵀ * A).det := by
          rw [← Finset.sum_div]
    _ = (((n - k : ℕ) : ℝ) * (Aᵀ * A).adjugate.trace) / (Aᵀ * A).det := by
          rw [sum_trace_adjugate_rowSetSubmatrix]
    _ = ((n - k : ℕ) : ℝ) * (Aᵀ * A)⁻¹.trace := by
          rw [inv_eq_inv_det_smul_adjugate hdet.ne', Matrix.trace_smul, smul_eq_mul,
            mul_div_assoc, div_eq_inv_mul]

/-- **Avron--Boutsidis spectral expected inverse Frobenius norm bound**: when `1 ≤ r` and
`0 < A.singularValue (r - 1)`,
`E[‖(A_S)⁻¹‖_F ^ 2] ≤ r * (n - r + 1) / A.singularValue (r - 1) ^ 2`. -/
theorem sum_volumeSamplingPMF_mul_frobenius_norm_sq_inv_le_singularValue {n r : ℕ} (hr : 1 ≤ r)
    {A : Matrix (Fin n) (Fin r) ℝ} (hA : 0 < A.singularValue (r - 1)) :
    let hdet := det_transpose_mul_self_pos_of_singularValue_min_pos hr hA
    (∑ S : {S : Finset (Fin n) // S.card = r},
      if (A.rowSetSubmatrix S).det ≠ 0 then
        (A.volumeSamplingPMF hdet S).toReal * ‖(A.rowSetSubmatrix S)⁻¹‖ ^ 2
      else 0) ≤
      (r : ℝ) * ((n : ℝ) - (r : ℝ) + 1) / A.singularValue (r - 1) ^ 2 := by
  intro hdet
  have hrn : r ≤ n := le_of_singularValue_min_pos hr hA
  have hnr_nonneg : 0 ≤ (n : ℝ) - (r : ℝ) + 1 := by
    have : (r : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hrn
    linarith
  have h1 := sum_volumeSamplingPMF_mul_frobenius_norm_sq_inv_le hr hrn A hdet
  have h2 := trace_inv_transpose_mul_self_le_card_div_sq_singularValue hr hA
  calc
    (∑ S : {S : Finset (Fin n) // S.card = r},
        if (A.rowSetSubmatrix S).det ≠ 0 then
          (A.volumeSamplingPMF hdet S).toReal * ‖(A.rowSetSubmatrix S)⁻¹‖ ^ 2
        else 0)
        ≤ ((n : ℝ) - (r : ℝ) + 1) * (Aᵀ * A)⁻¹.trace := h1
    _ ≤ ((n : ℝ) - (r : ℝ) + 1) * ((r : ℝ) / A.singularValue (r - 1) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 hnr_nonneg
    _ = (r : ℝ) * ((n : ℝ) - (r : ℝ) + 1) / A.singularValue (r - 1) ^ 2 := by ring

/-- **Expected squared reciprocal smallest singular value bound** under volume sampling:
`E[(σ_{r-1}(A_S))⁻¹ ^ 2] ≤ r * (n - r + 1) / A.singularValue (r - 1) ^ 2`. -/
theorem sum_volumeSamplingPMF_mul_inv_sq_singularValue_le {n r : ℕ} (hr : 1 ≤ r)
    {A : Matrix (Fin n) (Fin r) ℝ} (hA : 0 < A.singularValue (r - 1)) :
    let hdet := det_transpose_mul_self_pos_of_singularValue_min_pos hr hA
    (∑ S : {S : Finset (Fin n) // S.card = r},
      if (A.rowSetSubmatrix S).det ≠ 0 then
        (A.volumeSamplingPMF hdet S).toReal * ((A.rowSetSubmatrix S).singularValue (r - 1))⁻¹ ^ 2
      else 0) ≤
      (r : ℝ) * ((n : ℝ) - (r : ℝ) + 1) / A.singularValue (r - 1) ^ 2 := by
  intro hdet
  refine (Finset.sum_le_sum fun S _ ↦ ?_).trans
    (sum_volumeSamplingPMF_mul_frobenius_norm_sq_inv_le_singularValue hr hA)
  by_cases hS : (A.rowSetSubmatrix S).det ≠ 0
  · rw [ite_eq_left hS, ite_eq_left hS]
    exact mul_le_mul_of_nonneg_left
      (inv_sq_singularValue_min_le_frobenius_norm_sq_inv hr hS) ENNReal.toReal_nonneg
  · push Not at hS
    rw [ite_eq_right (not_not.mpr hS), ite_eq_right (not_not.mpr hS)]

end VolumeSamplingPMF

/-! ### 3. Deterministic Existence, Markov Guarantee, and Independent Amplification -/

section SelectionAndAmplification

private lemma pmf_measureReal_eq_sum {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : PMF α) (E : Set α) [DecidablePred (· ∈ E)] :
    μ.toMeasure.real E = ∑ a : α, if a ∈ E then (μ a).toReal else 0 := by
  have hset : E = ↑(Finset.univ.filter (· ∈ E)) := by ext x; simp
  rw [MeasureTheory.Measure.real_def]
  conv_lhs => rw [hset]
  rw [PMF.toMeasure_apply_finset, ENNReal.toReal_sum (fun a _ ↦ μ.apply_ne_top a),
    Finset.sum_filter]

private lemma pmf_measureReal_compl {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : PMF α) [Finite α] (E : Set α) :
    μ.toMeasure.real Eᶜ = 1 - μ.toMeasure.real E := by
  rw [MeasureTheory.measureReal_compl (Set.Finite.measurableSet (Set.toFinite E)),
    MeasureTheory.probReal_univ]

private lemma sum_toReal_pmf_eq_one {α : Type*} [Fintype α] (μ : PMF α) :
    ∑ a : α, (μ a).toReal = 1 :=
  μ.sum_toReal_eq_one

/-- **Deterministic existence of a well-conditioned `r × r` submatrix**: for `1 ≤ r` and
`A : Matrix (Fin n) (Fin r) ℝ` with `0 < A.singularValue (r - 1)`, there exists an `r`-element
row subset `S` such that `(A.rowSetSubmatrix S).det ≠ 0` and
`A.singularValue (r - 1) / Real.sqrt ((r : ℝ) * ((n : ℝ) - (r : ℝ) + 1)) ≤
  (A.rowSetSubmatrix S).singularValue (r - 1)`. -/
theorem exists_rowSetSubmatrix_singularValue_ge {n r : ℕ} (hr : 1 ≤ r)
    {A : Matrix (Fin n) (Fin r) ℝ} (hA : 0 < A.singularValue (r - 1)) :
    ∃ S : {S : Finset (Fin n) // S.card = r},
      (A.rowSetSubmatrix S).det ≠ 0 ∧
      A.singularValue (r - 1) / Real.sqrt ((r : ℝ) * ((n : ℝ) - (r : ℝ) + 1)) ≤
        (A.rowSetSubmatrix S).singularValue (r - 1) := by
  have hdet := det_transpose_mul_self_pos_of_singularValue_min_pos hr hA
  let μ := A.volumeSamplingPMF hdet
  have hnr_pos : 0 < (r : ℝ) * ((n : ℝ) - (r : ℝ) + 1) := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
    have hrn' : (r : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_of_singularValue_min_pos hr hA)
    nlinarith
  set B : ℝ := (r : ℝ) * ((n : ℝ) - (r : ℝ) + 1) / A.singularValue (r - 1) ^ 2
  have hex : ∃ S : {S : Finset (Fin n) // S.card = r},
      S ∈ μ.support ∧ ((A.rowSetSubmatrix S).singularValue (r - 1))⁻¹ ^ 2 ≤ B := by
    by_contra hnone; push Not at hnone
    have hsupp_ne : ∃ S₀, S₀ ∈ μ.support := by
      by_contra hempty; push Not at hempty
      have h0 : ∑ S : {S : Finset (Fin n) // S.card = r}, (μ S).toReal = 0 :=
        Finset.sum_eq_zero fun S _ ↦ by
          simp [not_ne_iff.mp ((μ.mem_support_iff S).not.mp (hempty S))]
      linarith [sum_toReal_pmf_eq_one μ]
    obtain ⟨S₀, hS₀⟩ := hsupp_ne
    have hS₀_pos : 0 < (μ S₀).toReal :=
      ENNReal.toReal_pos ((μ.apply_pos_iff S₀).mpr hS₀).ne' (μ.apply_ne_top S₀)
    have hle_sum :
        (∑ S : {S : Finset (Fin n) // S.card = r}, (μ S).toReal * B) <
          ∑ S : {S : Finset (Fin n) // S.card = r},
            if (A.rowSetSubmatrix S).det ≠ 0 then
              (μ S).toReal * ((A.rowSetSubmatrix S).singularValue (r - 1))⁻¹ ^ 2
            else 0 := by
      refine Finset.sum_lt_sum (fun S _ ↦ ?_) ⟨S₀, Finset.mem_univ S₀, ?_⟩
      · by_cases hS : S ∈ μ.support
        · rw [ite_eq_left (rowSetSubmatrix_det_ne_zero_of_mem_support hS)]
          exact mul_le_mul_of_nonneg_left (hnone S hS).le ENNReal.toReal_nonneg
        · simp [not_ne_iff.mp ((μ.mem_support_iff S).not.mp hS)]
      · rw [ite_eq_left (rowSetSubmatrix_det_ne_zero_of_mem_support hS₀)]
        exact mul_lt_mul_of_pos_left (hnone S₀ hS₀) hS₀_pos
    rw [← Finset.sum_mul, sum_toReal_pmf_eq_one μ, one_mul] at hle_sum
    linarith [sum_volumeSamplingPMF_mul_inv_sq_singularValue_le hr hA]
  obtain ⟨S, hS_supp, hS_le⟩ := hex
  have hSdet : (A.rowSetSubmatrix S).det ≠ 0 := rowSetSubmatrix_det_ne_zero_of_mem_support hS_supp
  have hSpos : 0 < (A.rowSetSubmatrix S).singularValue (r - 1) :=
    singularValue_min_pos_of_det_ne_zero hr hSdet
  refine ⟨S, hSdet, (sq_le_sq₀ (div_nonneg hA.le (Real.sqrt_nonneg _)) hSpos.le).mp ?_⟩
  rw [div_pow, Real.sq_sqrt hnr_pos.le]
  have hinv1 := inv_anti₀ (inv_pos.mpr (sq_pos_of_pos hSpos)) (by simpa only [inv_pow] using hS_le)
  simpa only [inv_inv, B, inv_div] using hinv1

/-- **Single-draw Markov guarantee for volume sampling** with arbitrary threshold parameter
`0 < c`: under `A.volumeSamplingPMF hdet`, the probability that
`A.singularValue (r - 1) / Real.sqrt (c * r * (n - r + 1)) ≤
  (A.rowSetSubmatrix S).singularValue (r - 1)` is at least `1 - 1 / c`. -/
theorem volumeSamplingPMF_measureReal_singularValue_ge_of_pos {n r : ℕ} (hr : 1 ≤ r)
    {A : Matrix (Fin n) (Fin r) ℝ} (hA : 0 < A.singularValue (r - 1)) {c : ℝ} (hc : 0 < c) :
    let hdet := det_transpose_mul_self_pos_of_singularValue_min_pos hr hA
    let thresh := A.singularValue (r - 1) / Real.sqrt (c * (r : ℝ) * ((n : ℝ) - (r : ℝ) + 1))
    1 - 1 / c ≤
      (A.volumeSamplingPMF hdet).toMeasure.real
        {S | thresh ≤ (A.rowSetSubmatrix S).singularValue (r - 1)} := by
  classical
  intro hdet thresh
  let μ := A.volumeSamplingPMF hdet
  have hrn : r ≤ n := le_of_singularValue_min_pos hr hA
  have hnr1_pos : 0 < (n : ℝ) - (r : ℝ) + 1 := by
    have : (r : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hrn; linarith
  have hcnr_pos : 0 < c * (r : ℝ) * ((n : ℝ) - (r : ℝ) + 1) := by positivity
  set T : ℝ := c * (r : ℝ) * ((n : ℝ) - (r : ℝ) + 1) / A.singularValue (r - 1) ^ 2
  have hT_pos : 0 < T := div_pos hcnr_pos (sq_pos_of_pos hA)
  let G : Set {S : Finset (Fin n) // S.card = r} :=
    {S | thresh ≤ (A.rowSetSubmatrix S).singularValue (r - 1)}
  have hfail_le : μ.toMeasure.real Gᶜ ≤ 1 / c := by
    rw [pmf_measureReal_eq_sum]
    have hmul_le :
        (∑ S : {S : Finset (Fin n) // S.card = r}, if S ∈ Gᶜ then (μ S).toReal else 0) * T ≤
          ∑ S : {S : Finset (Fin n) // S.card = r},
            if (A.rowSetSubmatrix S).det ≠ 0 then
              (μ S).toReal * ((A.rowSetSubmatrix S).singularValue (r - 1))⁻¹ ^ 2
            else 0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun S _ ↦ ?_
      by_cases hSc : S ∈ Gᶜ
      · by_cases hSsupp : S ∈ μ.support
        · have hSdet : (A.rowSetSubmatrix S).det ≠ 0 :=
            rowSetSubmatrix_det_ne_zero_of_mem_support hSsupp
          have hSpos : 0 < (A.rowSetSubmatrix S).singularValue (r - 1) :=
            singularValue_min_pos_of_det_ne_zero hr hSdet
          have hlt : (A.rowSetSubmatrix S).singularValue (r - 1) < thresh := by
            simpa only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] using hSc
          have hthresh_sq : (A.rowSetSubmatrix S).singularValue (r - 1) ^ 2 ≤ T⁻¹ := by
            refine (pow_le_pow_left₀ hSpos.le hlt.le 2).trans_eq ?_
            dsimp only [thresh, T]; rw [div_pow, Real.sq_sqrt hcnr_pos.le, inv_div]
          have hT_le : T ≤ ((A.rowSetSubmatrix S).singularValue (r - 1))⁻¹ ^ 2 := by
            simpa only [inv_inv, inv_pow] using inv_anti₀ (sq_pos_of_pos hSpos) hthresh_sq
          rw [ite_eq_left hSc, ite_eq_left hSdet]
          exact mul_le_mul_of_nonneg_left hT_le ENNReal.toReal_nonneg
        · simp [not_ne_iff.mp ((μ.mem_support_iff S).not.mp hSsupp)]
      · rw [ite_eq_right hSc, zero_mul]
        split_ifs with hSdet
        · exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
        · exact le_rfl
    have hE := sum_volumeSamplingPMF_mul_inv_sq_singularValue_le hr hA
    change (∑ S : {S : Finset (Fin n) // S.card = r},
      if (A.rowSetSubmatrix S).det ≠ 0 then
        (μ S).toReal * ((A.rowSetSubmatrix S).singularValue (r - 1))⁻¹ ^ 2
      else 0) ≤ _ at hE
    have hprod_le : (∑ S : {S : Finset (Fin n) // S.card = r},
        if S ∈ Gᶜ then (μ S).toReal else 0) ≤
        ((r : ℝ) * ((n : ℝ) - (r : ℝ) + 1) / A.singularValue (r - 1) ^ 2) / T :=
      (le_div_iff₀ hT_pos).mpr (hmul_le.trans hE)
    have hdiv_eq : ((r : ℝ) * ((n : ℝ) - (r : ℝ) + 1) / A.singularValue (r - 1) ^ 2) / T =
        1 / c := by
      dsimp only [T]
      have hA_ne : A.singularValue (r - 1) ≠ 0 := hA.ne'
      have hr_ne : (r : ℝ) ≠ 0 := by positivity
      field_simp [hA_ne, hr_ne, hnr1_pos.ne', hc.ne']
    exact hprod_le.trans_eq hdiv_eq
  rw [pmf_measureReal_compl] at hfail_le; linarith

/-- **Single-draw Markov half-probability guarantee for volume sampling**: for `1 ≤ r` and
`0 < A.singularValue (r - 1)`, a single draw `S` from `A.volumeSamplingPMF` satisfies
`A.singularValue (r - 1) / Real.sqrt (2 * r * (n - r + 1)) ≤
  (A.rowSetSubmatrix S).singularValue (r - 1)` with probability at least `1 / 2`. -/
theorem volumeSamplingPMF_measureReal_singularValue_ge_half {n r : ℕ} (hr : 1 ≤ r)
    {A : Matrix (Fin n) (Fin r) ℝ} (hA : 0 < A.singularValue (r - 1)) :
    let hdet := det_transpose_mul_self_pos_of_singularValue_min_pos hr hA
    let thresh := A.singularValue (r - 1) / Real.sqrt (2 * (r : ℝ) * ((n : ℝ) - (r : ℝ) + 1))
    (1 / 2 : ℝ) ≤
      (A.volumeSamplingPMF hdet).toMeasure.real
        {S | thresh ≤ (A.rowSetSubmatrix S).singularValue (r - 1)} := by
  have h := volumeSamplingPMF_measureReal_singularValue_ge_of_pos hr hA (c := 2) (by norm_num)
  simpa only [one_div, show (1 : ℝ) - 2⁻¹ = 1 / 2 by norm_num] using h

/-- Independent `m`-fold product `PMF` over `Fin m → α` constructed recursively from `μ : PMF α`. -/
noncomputable def volumeSamplingTuplePMF {α : Type*} : (m : ℕ) → PMF α → PMF (Fin m → α)
  | 0, _ => PMF.pure Fin.elim0
  | m + 1, μ => μ.bind fun hd ↦ (volumeSamplingTuplePMF m μ).map (Fin.cons hd)

/-- Pointwise probability mass of `Matrix.volumeSamplingTuplePMF`. -/
@[simp, grind =]
theorem volumeSamplingTuplePMF_apply {α : Type*} (m : ℕ) (μ : PMF α) (f : Fin m → α) :
    volumeSamplingTuplePMF m μ f = ∏ i : Fin m, μ (f i) := by
  induction m with
  | zero =>
    have hf : f = Fin.elim0 := Subsingleton.elim f Fin.elim0
    subst hf; simp [volumeSamplingTuplePMF]
  | succ m ih =>
    classical
    rw [volumeSamplingTuplePMF, PMF.bind_apply]
    have hsplit : ∀ hd : α, ((volumeSamplingTuplePMF m μ).map (Fin.cons hd)) f =
        if hd = f 0 then volumeSamplingTuplePMF m μ (Fin.tail f) else 0 := fun hd ↦ by
      rw [PMF.map_apply]
      by_cases hhd : hd = f 0
      · subst hhd; simp only [↓reduceIte]; rw [tsum_eq_single (Fin.tail f)]
        · split_ifs with heq
          · rfl
          · exact absurd (Fin.cons_self_tail f).symm heq
        · intro tl htl; split_ifs with heq
          · exfalso; apply htl
            simpa only [Fin.tail_cons] using (congrArg Fin.tail heq).symm
          · rfl
      · simp only [hhd, ↓reduceIte]
        refine tsum_eq_zero_iff.mpr fun tl ↦ ?_; split_ifs with heq
        · exfalso; apply hhd
          simpa only [Fin.cons_zero] using (congrArg (fun g : Fin (m + 1) → α ↦ g 0) heq).symm
        · rfl
    simp_rw [hsplit]; rw [tsum_eq_single (f 0)]
    · simp only [↓reduceIte]; rw [ih (Fin.tail f), Fin.prod_univ_succ]; rfl
    · intro hd hhd; simp [hhd]

private lemma sum_toReal_volumeSamplingTuplePMF_forall {α : Type*} [Fintype α] (m : ℕ)
    (μ : PMF α) (P : α → Prop) [DecidablePred P] :
    (∑ f : Fin m → α, if ∀ i : Fin m, P (f i) then
      (volumeSamplingTuplePMF m μ f).toReal else 0) =
      (∑ a : α, if P a then (μ a).toReal else 0) ^ m := by
  have hterm : ∀ f : Fin m → α,
      (if ∀ i : Fin m, P (f i) then (volumeSamplingTuplePMF m μ f).toReal else 0) =
        ∏ i : Fin m, if P (f i) then (μ (f i)).toReal else 0 := fun f ↦ by
    rw [volumeSamplingTuplePMF_apply, ENNReal.toReal_prod]
    by_cases hf : ∀ i : Fin m, P (f i)
    · rw [ite_eq_left hf]
      exact (Finset.prod_congr rfl fun i _ ↦ ite_eq_left (hf i)).symm
    · rw [ite_eq_right hf]; push Not at hf; obtain ⟨i₀, hi₀⟩ := hf
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)).symm
  simp_rw [hterm, ← Fintype.prod_sum (fun (_ : Fin m) (a : α) ↦ if P a then (μ a).toReal else 0),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Best-of-`m` row subset selector: given `m` subsets
`f : Fin m → {S : Finset (Fin n) // S.card = r}` with `1 ≤ m`, chooses an index `i` maximizing
`(A.rowSetSubmatrix (f i)).singularValue (r - 1)`. -/
noncomputable def argmaxRowSetSubmatrix {n r m : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin n) (Fin r) ℝ)
    (f : Fin m → {S : Finset (Fin n) // S.card = r}) :
    {S : Finset (Fin n) // S.card = r} :=
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  f (Classical.choose (Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Fin m)))
    Finset.univ_nonempty (fun i ↦ (A.rowSetSubmatrix (f i)).singularValue (r - 1))))

private lemma singularValue_le_argmaxRowSetSubmatrix {n r m : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin n) (Fin r) ℝ) (f : Fin m → {S : Finset (Fin n) // S.card = r})
    (i : Fin m) :
    (A.rowSetSubmatrix (f i)).singularValue (r - 1) ≤
      (A.rowSetSubmatrix (argmaxRowSetSubmatrix hm A f)).singularValue (r - 1) := by
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hspec := Classical.choose_spec
    (Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Fin m)))
      Finset.univ_nonempty (fun j ↦ (A.rowSetSubmatrix (f j)).singularValue (r - 1)))
  change (A.rowSetSubmatrix (f i)).singularValue (r - 1) ≤
    (A.rowSetSubmatrix (f (Classical.choose _))).singularValue (r - 1)
  rw [← hspec.2]
  exact Finset.le_sup' (fun j ↦ (A.rowSetSubmatrix (f j)).singularValue (r - 1))
    (Finset.mem_univ i)

/-- **Amplified volume sampling distribution**: draw `m ≥ 1` independent subsets from
`A.volumeSamplingPMF hdet` and output the one maximizing
`(A.rowSetSubmatrix S).singularValue (r - 1)`. -/
noncomputable def volumeSamplingAmplifiedPMF {n r m : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin n) (Fin r) ℝ) (hdet : 0 < (Aᵀ * A).det) :
    PMF {S : Finset (Fin n) // S.card = r} :=
  (volumeSamplingTuplePMF m (A.volumeSamplingPMF hdet)).map (argmaxRowSetSubmatrix hm A)

/-- Every subset in the support of `Matrix.volumeSamplingAmplifiedPMF` gives an invertible
square submatrix `A.rowSetSubmatrix S`. -/
theorem mem_support_volumeSamplingAmplifiedPMF_det_ne_zero {n r m : ℕ} (hm : 1 ≤ m)
    {A : Matrix (Fin n) (Fin r) ℝ} {hdet : 0 < (Aᵀ * A).det}
    {S : {S : Finset (Fin n) // S.card = r}}
    (hS : S ∈ (volumeSamplingAmplifiedPMF hm A hdet).support) :
    (A.rowSetSubmatrix S).det ≠ 0 := by
  rw [volumeSamplingAmplifiedPMF, PMF.support_map] at hS
  obtain ⟨f, hf, rfl⟩ := hS
  have hf_supp : ∀ i : Fin m, f i ∈ (A.volumeSamplingPMF hdet).support := fun i ↦ by
    rw [PMF.mem_support_iff] at hf ⊢; rw [volumeSamplingTuplePMF_apply] at hf
    exact fun h0 ↦ hf (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  change (A.rowSetSubmatrix (f (Classical.choose _))).det ≠ 0
  exact rowSetSubmatrix_det_ne_zero_of_mem_support (hf_supp _)

/-- **Amplified volume sampling probability bound**: over `m ≥ 1` independent trials, the best
subset satisfies `A.singularValue (r - 1) / Real.sqrt (2 * r * (n - r + 1)) ≤
  (A.rowSetSubmatrix S).singularValue (r - 1)` with probability at least `1 - (1 / 2) ^ m`. -/
theorem volumeSamplingAmplifiedPMF_measureReal_singularValue_ge {n r m : ℕ} (hr : 1 ≤ r)
    (hm : 1 ≤ m) {A : Matrix (Fin n) (Fin r) ℝ} (hA : 0 < A.singularValue (r - 1)) :
    let hdet := det_transpose_mul_self_pos_of_singularValue_min_pos hr hA
    let thresh := A.singularValue (r - 1) / Real.sqrt (2 * (r : ℝ) * ((n : ℝ) - (r : ℝ) + 1))
    1 - (1 / 2 : ℝ) ^ m ≤
      (volumeSamplingAmplifiedPMF hm A hdet).toMeasure.real
        {S | thresh ≤ (A.rowSetSubmatrix S).singularValue (r - 1)} := by
  classical
  intro hdet thresh
  let μ := A.volumeSamplingPMF hdet
  let ν := volumeSamplingAmplifiedPMF hm A hdet
  let G : Set {S : Finset (Fin n) // S.card = r} :=
    {S | thresh ≤ (A.rowSetSubmatrix S).singularValue (r - 1)}
  have hsingle_compl : (∑ S : {S : Finset (Fin n) // S.card = r},
      if S ∈ Gᶜ then (μ S).toReal else 0) ≤ (1 / 2 : ℝ) := by
    have hhalf := volumeSamplingPMF_measureReal_singularValue_ge_half hr hA
    rw [← pmf_measureReal_eq_sum]
    linarith [pmf_measureReal_compl μ G]
  have hsingle_nonneg : 0 ≤ ∑ S : {S : Finset (Fin n) // S.card = r},
      if S ∈ Gᶜ then (μ S).toReal else 0 :=
    Finset.sum_nonneg fun S _ ↦ by split_ifs <;> positivity
  have hfail_le : ν.toMeasure.real Gᶜ ≤ (1 / 2 : ℝ) ^ m := by
    rw [pmf_measureReal_eq_sum]
    have hmap_sum :
        (∑ S : {S : Finset (Fin n) // S.card = r}, if S ∈ Gᶜ then (ν S).toReal else 0) =
          ∑ f : Fin m → {S : Finset (Fin n) // S.card = r},
            if argmaxRowSetSubmatrix hm A f ∈ Gᶜ then
              (volumeSamplingTuplePMF m μ f).toReal else 0 := by
      have hν_apply (S : {S : Finset (Fin n) // S.card = r}) :
          (ν S).toReal = ∑ f : Fin m → {S : Finset (Fin n) // S.card = r},
            if S = argmaxRowSetSubmatrix hm A f then
              (volumeSamplingTuplePMF m μ f).toReal else 0 := by
        dsimp only [ν, μ, volumeSamplingAmplifiedPMF]
        rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun f _ ↦ by
          split_ifs
          · exact (volumeSamplingTuplePMF m (A.volumeSamplingPMF hdet)).apply_ne_top f
          · exact ENNReal.zero_ne_top)]
        refine Finset.sum_congr rfl fun f _ ↦ by split_ifs <;> simp
      simp_rw [hν_apply]
      have hite : ∀ S : {S : Finset (Fin n) // S.card = r},
          (if S ∈ Gᶜ then
            ∑ f : Fin m → {S : Finset (Fin n) // S.card = r},
              if S = argmaxRowSetSubmatrix hm A f then
                (volumeSamplingTuplePMF m μ f).toReal else 0
          else 0) =
            ∑ f : Fin m → {S : Finset (Fin n) // S.card = r},
              if S = argmaxRowSetSubmatrix hm A f ∧ S ∈ Gᶜ then
                (volumeSamplingTuplePMF m μ f).toReal else 0 := fun S ↦ by
        by_cases hS : S ∈ Gᶜ <;> simp [hS]
      simp_rw [hite]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [Finset.sum_eq_single (argmaxRowSetSubmatrix hm A f)]
      · by_cases hfg : argmaxRowSetSubmatrix hm A f ∈ Gᶜ <;> simp [hfg]
      · intro S _ hne; simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hmap_sum]
    have hle_forall :
        (∑ f : Fin m → {S : Finset (Fin n) // S.card = r},
          if argmaxRowSetSubmatrix hm A f ∈ Gᶜ then
            (volumeSamplingTuplePMF m μ f).toReal else 0) ≤
          ∑ f : Fin m → {S : Finset (Fin n) // S.card = r},
            if ∀ i : Fin m, f i ∈ Gᶜ then (volumeSamplingTuplePMF m μ f).toReal else 0 := by
      refine Finset.sum_le_sum fun f _ ↦ ?_
      by_cases hf : argmaxRowSetSubmatrix hm A f ∈ Gᶜ
      · have hforall : ∀ i : Fin m, f i ∈ Gᶜ := fun i ↦ by
          have hlt : (A.rowSetSubmatrix (argmaxRowSetSubmatrix hm A f)).singularValue (r - 1) <
              thresh := by
            simpa only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] using hf
          have hle := singularValue_le_argmaxRowSetSubmatrix hm A f i
          simpa only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] using hle.trans_lt hlt
        simp [hf, hforall]
      · simp only [hf, ↓reduceIte]; split_ifs
        · exact ENNReal.toReal_nonneg
        · exact le_rfl
    calc
      (∑ f : Fin m → {S : Finset (Fin n) // S.card = r},
          if argmaxRowSetSubmatrix hm A f ∈ Gᶜ then
            (volumeSamplingTuplePMF m μ f).toReal else 0)
          ≤ ∑ f : Fin m → {S : Finset (Fin n) // S.card = r},
              if ∀ i : Fin m, f i ∈ Gᶜ then
                (volumeSamplingTuplePMF m μ f).toReal else 0 := hle_forall
      _ = (∑ S : {S : Finset (Fin n) // S.card = r},
              if S ∈ Gᶜ then (μ S).toReal else 0) ^ m :=
            sum_toReal_volumeSamplingTuplePMF_forall m μ (· ∈ Gᶜ)
      _ ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ hsingle_nonneg hsingle_compl m
  rw [pmf_measureReal_compl] at hfail_le
  linarith

/-- For any confidence failure bound `0 < δ`, there exists a number of trials `m ≥ 1` such that
`volumeSamplingAmplifiedPMF` attains probability at least `1 - δ`. -/
theorem exists_volumeSamplingAmplifiedPMF_measureReal_ge {n r : ℕ} (hr : 1 ≤ r)
    {A : Matrix (Fin n) (Fin r) ℝ} (hA : 0 < A.singularValue (r - 1)) {δ : ℝ} (hδ : 0 < δ) :
    let hdet := det_transpose_mul_self_pos_of_singularValue_min_pos hr hA
    let thresh := A.singularValue (r - 1) / Real.sqrt (2 * (r : ℝ) * ((n : ℝ) - (r : ℝ) + 1))
    ∃ (m : ℕ) (hm : 1 ≤ m),
      1 - δ ≤
        (volumeSamplingAmplifiedPMF hm A hdet).toMeasure.real
          {S | thresh ≤ (A.rowSetSubmatrix S).singularValue (r - 1)} := by
  intro hdet thresh
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨k + 1, Nat.succ_le_succ (Nat.zero_le k), ?_⟩
  have hk' : (1 / 2 : ℝ) ^ (k + 1) ≤ δ :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)).trans hk.le
  have h1 : (1 : ℝ) - δ ≤ 1 - (1 / 2 : ℝ) ^ (k + 1) := by linarith
  exact h1.trans (volumeSamplingAmplifiedPMF_measureReal_singularValue_ge hr
    (Nat.succ_le_succ (Nat.zero_le k)) hA)

/-- **Avron--Boutsidis / Guruswami--Sinop volume sampling selection theorem**: for `1 ≤ r`,
`A : Matrix (Fin n) (Fin r) ℝ` with `0 < A.singularValue (r - 1)`, and any failure tolerance
`0 < δ`, there exists a probability distribution `μ : PMF {S : Finset (Fin n) // S.card = r}`
supported strictly on nonsingular `r × r` submatrices that achieves
`A.singularValue (r - 1) / Real.sqrt (2 * r * (n - r + 1)) ≤
  (A.rowSetSubmatrix S).singularValue (r - 1)` with probability at least `1 - δ`. -/
theorem exists_pmf_rowSetSubmatrix_singularValue_ge {n r : ℕ} (hr : 1 ≤ r)
    {A : Matrix (Fin n) (Fin r) ℝ} (hA : 0 < A.singularValue (r - 1)) {δ : ℝ} (hδ : 0 < δ) :
    let thresh := A.singularValue (r - 1) / Real.sqrt (2 * (r : ℝ) * ((n : ℝ) - (r : ℝ) + 1))
    ∃ μ : PMF {S : Finset (Fin n) // S.card = r},
      (∀ S ∈ μ.support, (A.rowSetSubmatrix S).det ≠ 0) ∧
      1 - δ ≤ μ.toMeasure.real {S | thresh ≤ (A.rowSetSubmatrix S).singularValue (r - 1)} := by
  intro thresh
  obtain ⟨m, hm, hprob⟩ := exists_volumeSamplingAmplifiedPMF_measureReal_ge hr hA hδ
  refine ⟨volumeSamplingAmplifiedPMF hm A
      (det_transpose_mul_self_pos_of_singularValue_min_pos hr hA),
    fun S hS ↦ mem_support_volumeSamplingAmplifiedPMF_det_ne_zero hm hS, hprob⟩

end SelectionAndAmplification

/-! ### 4. Concrete `Fin 2` and `Fin 3` Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma singularValue_zero_fin_one_row (c : ℝ) :
    (!![c] : Matrix (Fin 1) (Fin 1) ℝ).singularValue 0 = |c| := by
  let U : Matrix (Fin 1) (Fin (min 1 1)) ℝ := Matrix.of fun _ _ ↦ if 0 ≤ c then 1 else -1
  let V : Matrix (Fin 1) (Fin (min 1 1)) ℝ := Matrix.of fun _ _ ↦ 1
  let D : Matrix.CompactSVD 1 1 (min 1 1) := ⟨U, fun _ ↦ |c|, V⟩
  have hU : U.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i; fin_cases j; by_cases hc : 0 ≤ c <;> simp [U, Matrix.mul_apply, hc]
  have hV : V.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i; fin_cases j; simp [V, Matrix.mul_apply]
  have heval : !![c] = D.eval := by
    ext i j; fin_cases i; fin_cases j; by_cases hc : 0 ≤ c
    · simp [D, U, V, Matrix.CompactSVD.eval_apply, hc, abs_of_nonneg hc]
    · simp [D, U, V, Matrix.CompactSVD.eval_apply, hc, abs_of_neg (not_le.mp hc)]
  have hD : D.IsOrderedThinSVD !![c] :=
    ⟨⟨hU, hV, fun _ ↦ abs_nonneg c, heval⟩, fun _ _ _ ↦ le_rfl⟩
  simpa [D, Matrix.singularValue_def] using (hD.singularValues_eq ⟨0, by decide⟩).symm

private lemma singularValue_fin_two_one_ones :
    (!![(1 : ℝ); 1] : Matrix (Fin 2) (Fin 1) ℝ).singularValue 0 = Real.sqrt 2 := by
  let U : Matrix (Fin 2) (Fin (min 2 1)) ℝ := !![(Real.sqrt 2)⁻¹; (Real.sqrt 2)⁻¹]
  let V : Matrix (Fin 1) (Fin (min 2 1)) ℝ := Matrix.of fun _ _ ↦ 1
  let D : Matrix.CompactSVD 2 1 (min 2 1) := ⟨U, fun _ ↦ Real.sqrt 2, V⟩
  have hU : U.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply,
      ↓reduceIte]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hne]; nlinarith [h2]
  have hV : V.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j; simp [V, Matrix.mul_apply]
  have heval : !![(1 : ℝ); 1] = D.eval := by
    ext i j; fin_cases i <;> fin_cases j <;>
    · simp only [D, U, V, Matrix.CompactSVD.eval_apply, Matrix.of_apply, mul_one,
        Finset.sum_fin_eq_sum_range]
      simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
  have hD : D.IsOrderedThinSVD !![(1 : ℝ); 1] :=
    ⟨⟨hU, hV, fun _ ↦ Real.sqrt_nonneg 2, heval⟩, fun _ _ _ ↦ le_rfl⟩
  simpa [D, Matrix.singularValue_def] using (hD.singularValues_eq ⟨0, by decide⟩).symm

/-- **Exact-equality witness on `Fin 2 × Fin 1`**: for `A = !![1; 1]`, `(Aᵀ * A).det = 2 > 0`,
`A.singularValue 0 = √2`, both `1`-element row subsets `{0}` and `{1}` receive sampling mass
`1 / 2`, both submatrices achieve `σ₀(A_S) = 1 = A.singularValue 0 / √(1 * (2 - 1 + 1))`, and
`E[‖A_S⁻¹‖_F ^ 2] = 1 = 1 * (2 - 1 + 1) / A.singularValue 0 ^ 2`. -/
theorem volumeSampling_ones_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
    ∃ hdet : 0 < (Aᵀ * A).det,
      A.singularValue 0 = Real.sqrt 2 ∧
      (∀ S : {S : Finset (Fin 2) // S.card = 1},
        (A.volumeSamplingPMF hdet S).toReal = 1 / 2 ∧
        (A.rowSetSubmatrix S).singularValue 0 =
          A.singularValue 0 / Real.sqrt ((1 : ℝ) * ((2 : ℝ) - 1 + 1))) ∧
      (∑ S : {S : Finset (Fin 2) // S.card = 1},
        if (A.rowSetSubmatrix S).det ≠ 0 then
          (A.volumeSamplingPMF hdet S).toReal * ‖(A.rowSetSubmatrix S)⁻¹‖ ^ 2
        else 0) = (1 : ℝ) * ((2 : ℝ) - 1 + 1) / A.singularValue 0 ^ 2 := by
  intro A
  have hATA : Aᵀ * A = !![(2 : ℝ)] := by
    ext i j; fin_cases i; fin_cases j; simp [A, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hdet_eq : (Aᵀ * A).det = 2 := by rw [hATA, Matrix.det_fin_one]; rfl
  have hdet : 0 < (Aᵀ * A).det := by rw [hdet_eq]; norm_num
  have hsv : A.singularValue 0 = Real.sqrt 2 := singularValue_fin_two_one_ones
  have hsub_eq : ∀ S : {S : Finset (Fin 2) // S.card = 1},
      A.rowSetSubmatrix S = !![(1 : ℝ)] := fun S ↦ by
    ext i j; fin_cases i; fin_cases j
    obtain ⟨idx, hidx⟩ : ∃ idx : Fin 2, S.1.orderEmbOfFin S.2 0 = idx := ⟨_, rfl⟩
    fin_cases idx <;> simp [rowSetSubmatrix, A, hidx]
  refine ⟨hdet, hsv, fun S ↦ ?_, ?_⟩
  · have hrow := hsub_eq S
    have hp : (A.volumeSamplingPMF hdet S).toReal = 1 / 2 := by
      rw [toReal_volumeSamplingPMF_apply, hrow, Matrix.det_fin_one, hdet_eq]; norm_num
    have hsvS : (A.rowSetSubmatrix S).singularValue 0 =
        A.singularValue 0 / Real.sqrt ((1 : ℝ) * ((2 : ℝ) - 1 + 1)) := by
      rw [hrow, singularValue_zero_fin_one_row, hsv]
      simp only [abs_one, one_mul, show (2 : ℝ) - 1 + 1 = 2 by norm_num]
      exact (div_self (Real.sqrt_ne_zero'.mpr (by norm_num))).symm
    exact ⟨hp, hsvS⟩
  · have hterm : ∀ S : {S : Finset (Fin 2) // S.card = 1},
        (if (A.rowSetSubmatrix S).det ≠ 0 then
          (A.volumeSamplingPMF hdet S).toReal * ‖(A.rowSetSubmatrix S)⁻¹‖ ^ 2
        else 0) = 1 / 2 := fun S ↦ by
      have hrow := hsub_eq S
      have hdetS : (A.rowSetSubmatrix S).det ≠ 0 := by rw [hrow, Matrix.det_fin_one]; norm_num
      have hinvS : (A.rowSetSubmatrix S)⁻¹ = !![(1 : ℝ)] := by
        rw [hrow]; apply Matrix.inv_eq_left_inv
        ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
      have hnormS : ‖(A.rowSetSubmatrix S)⁻¹‖ ^ 2 = 1 := by
        rw [hinvS, frobenius_norm_sq_eq_trace_transpose_mul]; simp [Matrix.trace, Matrix.mul_apply]
      rw [ite_eq_left hdetS, hnormS, mul_one, toReal_volumeSamplingPMF_apply, hrow,
        Matrix.det_fin_one, hdet_eq]; norm_num
    simp_rw [hterm, Finset.sum_const, Finset.card_univ]
    have hcard : Fintype.card {S : Finset (Fin 2) // S.card = 1} = 2 := by
      rw [← Nat.card_eq_fintype_card]; change Nat.card (Set.powersetCard (Fin 2) 1) = 2
      rw [Set.powersetCard.card, Nat.card_eq_fintype_card, Fintype.card_fin]; norm_num
    rw [hcard, hsv, Real.sq_sqrt (by norm_num)]; norm_num

private lemma fin_three_pair_mem_cases (S : {S : Finset (Fin 3) // S.card = 2}) :
    S = ⟨{0, 1}, by decide⟩ ∨ S = ⟨{0, 2}, by decide⟩ ∨ S = ⟨{1, 2}, by decide⟩ := by
  obtain ⟨s, hs⟩ := S
  have h012 : ∀ a ∈ s, a = 0 ∨ a = 1 ∨ a = 2 := fun a _ ↦ by fin_cases a <;> simp
  by_cases h0 : (0 : Fin 3) ∈ s
  · by_cases h1 : (1 : Fin 3) ∈ s
    · left; refine Subtype.ext (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_)
        (by rw [hs]; decide)).symm
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact h0
      · rw [Finset.mem_singleton.mp hx']; exact h1
    · right; left
      have h2 : (2 : Fin 3) ∈ s := by
        by_contra h2
        have hsub : s ⊆ {0} := fun x hx ↦ by
          rcases h012 x hx with rfl | rfl | rfl
          · exact Finset.mem_singleton_self 0
          · exact absurd hx h1
          · exact absurd hx h2
        have hle := Finset.card_le_card hsub; rw [hs, Finset.card_singleton] at hle; omega
      refine Subtype.ext (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_)
        (by rw [hs]; decide)).symm
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact h0
      · rw [Finset.mem_singleton.mp hx']; exact h2
  · right; right
    have hsub : s ⊆ {1, 2} := fun x hx ↦ by
      rcases h012 x hx with rfl | rfl | rfl
      · exact absurd hx h0
      · exact Finset.mem_insert_self 1 _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self 2)
    exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [hs]; decide))

private lemma rowSetSubmatrix_pair_fin_three (A : Matrix (Fin 3) (Fin 2) ℝ) {a b : Fin 3}
    (hab : a < b) (hs : ({a, b} : Finset (Fin 3)).card = 2) :
    A.rowSetSubmatrix ⟨{a, b}, hs⟩ = Matrix.of ![A a, A b] := by
  have hmem0 := Finset.orderEmbOfFin_mem ({a, b} : Finset (Fin 3)) hs 0
  have hmem1 := Finset.orderEmbOfFin_mem ({a, b} : Finset (Fin 3)) hs 1
  have hlt : ({a, b} : Finset (Fin 3)).orderEmbOfFin hs 0 <
      ({a, b} : Finset (Fin 3)).orderEmbOfFin hs 1 :=
    (({a, b} : Finset (Fin 3)).orderEmbOfFin hs).strictMono (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem0 hmem1
  have h01 : ({a, b} : Finset (Fin 3)).orderEmbOfFin hs 0 = a ∧
      ({a, b} : Finset (Fin 3)).orderEmbOfFin hs 1 = b := by
    rcases hmem0 with h0 | h0 <;> rcases hmem1 with h1 | h1 <;> rw [h0, h1] at hlt ⊢
    · exact absurd rfl hlt.ne
    · exact ⟨rfl, rfl⟩
    · exact absurd hab (not_lt_of_gt hlt)
    · exact absurd rfl hlt.ne
  ext i j; fin_cases i <;>
    simp [rowSetSubmatrix, show (⟨0, by decide⟩ : Fin 2) = 0 from rfl,
      show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, h01.1, h01.2]

private lemma frob_norm_sq_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖M‖ ^ 2 = M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2 := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_two]; ring

/-- **Rank-deficient submatrix witness on `Fin 3 × Fin 2`**: for `A = !![1, 0; 0, 1; 0, 0]`,
`(Aᵀ * A).det = 1 > 0`, `A.singularValue 1 = 1 > 0`, the singular subsets `{0, 2}` and `{1, 2}`
lie outside `(A.volumeSamplingPMF hdet).support` with probability `0`, `{0, 1}` receives
probability `1`, and the expected squared inverse Frobenius norm is strictly less than the upper
bound `(3 - 2 + 1) * (Aᵀ * A)⁻¹.trace` (`2 < 4`). -/
theorem volumeSampling_rankDeficient_fin_three_witness :
    let A : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]
    let S01 : {S : Finset (Fin 3) // S.card = 2} := ⟨{0, 1}, by decide⟩
    let S02 : {S : Finset (Fin 3) // S.card = 2} := ⟨{0, 2}, by decide⟩
    let S12 : {S : Finset (Fin 3) // S.card = 2} := ⟨{1, 2}, by decide⟩
    ∃ hdet : 0 < (Aᵀ * A).det,
      A.singularValue 1 = 1 ∧
      S01 ∈ (A.volumeSamplingPMF hdet).support ∧
      S02 ∉ (A.volumeSamplingPMF hdet).support ∧
      S12 ∉ (A.volumeSamplingPMF hdet).support ∧
      (A.volumeSamplingPMF hdet S01).toReal = 1 ∧
      (∑ S : {S : Finset (Fin 3) // S.card = 2},
        if (A.rowSetSubmatrix S).det ≠ 0 then
          (A.volumeSamplingPMF hdet S).toReal * ‖(A.rowSetSubmatrix S)⁻¹‖ ^ 2
        else 0) = 2 ∧
      ((3 : ℝ) - 2 + 1) * (Aᵀ * A)⁻¹.trace = 4 := by
  intro A S01 S02 S12
  have hATA : Aᵀ * A = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_three]
  have hdet : 0 < (Aᵀ * A).det := by rw [hATA, Matrix.det_one]; norm_num
  have hU : A.IsOrthonormalCols := (Matrix.isOrthonormalCols_iff).mpr hATA
  let D : Matrix.CompactSVD 3 2 (min 3 2) := ⟨A, fun _ ↦ 1, (1 : Matrix (Fin 2) (Fin 2) ℝ)⟩
  have hV : D.V.IsOrthonormalCols := Matrix.isOrthonormalCols_one
  have heval : A = D.eval := by
    rw [Matrix.CompactSVD.eval_def]
    change A = A * Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ
    rw [Matrix.diagonal_one, Matrix.transpose_one, Matrix.mul_one, Matrix.mul_one]
  have hD : D.IsOrderedThinSVD A :=
    ⟨⟨hU, hV, fun _ ↦ zero_le_one, heval⟩, fun _ _ _ ↦ le_rfl⟩
  have hsv1 : A.singularValue 1 = 1 := by
    simpa [D, Matrix.singularValue_def] using (hD.singularValues_eq ⟨1, by decide⟩).symm
  have hS01_mat : A.rowSetSubmatrix S01 = 1 := by
    rw [show S01 = ⟨{0, 1}, S01.2⟩ from rfl, rowSetSubmatrix_pair_fin_three A (by decide) S01.2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hS02_det : (A.rowSetSubmatrix S02).det = 0 := by
    rw [show S02 = ⟨{0, 2}, S02.2⟩ from rfl, rowSetSubmatrix_pair_fin_three A (by decide) S02.2,
      Matrix.det_fin_two]; simp [A]
  have hS12_det : (A.rowSetSubmatrix S12).det = 0 := by
    rw [show S12 = ⟨{1, 2}, S12.2⟩ from rfl, rowSetSubmatrix_pair_fin_three A (by decide) S12.2,
      Matrix.det_fin_two]; simp [A]
  have hp01 : (A.volumeSamplingPMF hdet S01).toReal = 1 := by
    rw [toReal_volumeSamplingPMF_apply, hS01_mat, Matrix.det_one, hATA, Matrix.det_one]; norm_num
  have hsupp01 : S01 ∈ (A.volumeSamplingPMF hdet).support := by
    rw [mem_support_volumeSamplingPMF_iff, hS01_mat, Matrix.det_one]; exact one_ne_zero
  have hnotsupp02 : S02 ∉ (A.volumeSamplingPMF hdet).support := by
    rw [mem_support_volumeSamplingPMF_iff, not_not]; exact hS02_det
  have hnotsupp12 : S12 ∉ (A.volumeSamplingPMF hdet).support := by
    rw [mem_support_volumeSamplingPMF_iff, not_not]; exact hS12_det
  have hsum_exp :
      (∑ S : {S : Finset (Fin 3) // S.card = 2},
        if (A.rowSetSubmatrix S).det ≠ 0 then
          (A.volumeSamplingPMF hdet S).toReal * ‖(A.rowSetSubmatrix S)⁻¹‖ ^ 2
        else 0) = 2 := by
    rw [Finset.sum_eq_single S01]
    · have hdet1 : (A.rowSetSubmatrix S01).det ≠ 0 := by
        rw [hS01_mat, Matrix.det_one]; exact one_ne_zero
      rw [ite_eq_left hdet1, hp01, one_mul, hS01_mat, inv_one, frob_norm_sq_fin_two]; norm_num
    · intro S _ hne
      rcases fin_three_pair_mem_cases S with rfl | rfl | rfl
      · exact absurd rfl hne
      · rw [ite_eq_right (not_not.mpr hS02_det)]
      · rw [ite_eq_right (not_not.mpr hS12_det)]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have htr_eq : ((3 : ℝ) - 2 + 1) * (Aᵀ * A)⁻¹.trace = 4 := by
    rw [hATA, inv_one, Matrix.trace_one, Fintype.card_fin]; norm_num
  exact ⟨hdet, hsv1, hsupp01, hnotsupp02, hnotsupp12, hp01, hsum_exp, htr_eq⟩

/-- **Full-support exact-expectation witness on `Fin 3 × Fin 2`**: for
`A = !![1, 0; 0, 1; 1, 1]`, `(Aᵀ * A).det = 3 > 0`, every `2`-element row subset has sampling
probability `1 / 3`, and `E[‖A_S⁻¹‖_F ^ 2] = 8 / 3 = (3 - 2 + 1) * (Aᵀ * A)⁻¹.trace`. -/
theorem volumeSampling_fullSupport_fin_three_witness :
    let A : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 1, 1]
    ∃ hdet : 0 < (Aᵀ * A).det,
      (Aᵀ * A).det = 3 ∧
      (∀ S : {S : Finset (Fin 3) // S.card = 2}, (A.volumeSamplingPMF hdet S).toReal = 1 / 3) ∧
      (∑ S : {S : Finset (Fin 3) // S.card = 2},
        if (A.rowSetSubmatrix S).det ≠ 0 then
          (A.volumeSamplingPMF hdet S).toReal * ‖(A.rowSetSubmatrix S)⁻¹‖ ^ 2
        else 0) = 8 / 3 ∧
      ((3 : ℝ) - 2 + 1) * (Aᵀ * A)⁻¹.trace = 8 / 3 := by
  intro A
  have hATA : Aᵀ * A = !![(2 : ℝ), 1; 1, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_three] <;>
      norm_num
  have hdet_eq : (Aᵀ * A).det = 3 := by rw [hATA, Matrix.det_fin_two]; norm_num
  have hdet : 0 < (Aᵀ * A).det := by rw [hdet_eq]; norm_num
  let S01 : {S : Finset (Fin 3) // S.card = 2} := ⟨{0, 1}, by decide⟩
  let S02 : {S : Finset (Fin 3) // S.card = 2} := ⟨{0, 2}, by decide⟩
  let S12 : {S : Finset (Fin 3) // S.card = 2} := ⟨{1, 2}, by decide⟩
  have hS01_mat : A.rowSetSubmatrix S01 = !![(1 : ℝ), 0; 0, 1] := by
    rw [show S01 = ⟨{0, 1}, S01.2⟩ from rfl, rowSetSubmatrix_pair_fin_three A (by decide) S01.2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hS02_mat : A.rowSetSubmatrix S02 = !![(1 : ℝ), 0; 1, 1] := by
    rw [show S02 = ⟨{0, 2}, S02.2⟩ from rfl, rowSetSubmatrix_pair_fin_three A (by decide) S02.2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hS12_mat : A.rowSetSubmatrix S12 = !![(0 : ℝ), 1; 1, 1] := by
    rw [show S12 = ⟨{1, 2}, S12.2⟩ from rfl, rowSetSubmatrix_pair_fin_three A (by decide) S12.2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hp_all : ∀ S : {S : Finset (Fin 3) // S.card = 2},
      (A.volumeSamplingPMF hdet S).toReal = 1 / 3 := fun S ↦ by
    rw [toReal_volumeSamplingPMF_apply, hdet_eq]
    rcases fin_three_pair_mem_cases S with rfl | rfl | rfl
    · rw [hS01_mat, Matrix.det_fin_two]; norm_num
    · rw [hS02_mat, Matrix.det_fin_two]; norm_num
    · rw [hS12_mat, Matrix.det_fin_two]; norm_num
  have hdet01 : (A.rowSetSubmatrix S01).det ≠ 0 := by rw [hS01_mat, Matrix.det_fin_two]; norm_num
  have hdet02 : (A.rowSetSubmatrix S02).det ≠ 0 := by rw [hS02_mat, Matrix.det_fin_two]; norm_num
  have hdet12 : (A.rowSetSubmatrix S12).det ≠ 0 := by rw [hS12_mat, Matrix.det_fin_two]; norm_num
  have hinv01 : (A.rowSetSubmatrix S01)⁻¹ = !![(1 : ℝ), 0; 0, 1] := by
    rw [hS01_mat]; apply Matrix.inv_eq_left_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hinv02 : (A.rowSetSubmatrix S02)⁻¹ = !![(1 : ℝ), 0; -1, 1] := by
    rw [hS02_mat]; apply Matrix.inv_eq_left_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hinv12 : (A.rowSetSubmatrix S12)⁻¹ = !![(-1 : ℝ), 1; 1, 0] := by
    rw [hS12_mat]; apply Matrix.inv_eq_left_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hnorm01 : ‖(A.rowSetSubmatrix S01)⁻¹‖ ^ 2 = 2 := by
    rw [hinv01, frob_norm_sq_fin_two]; norm_num
  have hnorm02 : ‖(A.rowSetSubmatrix S02)⁻¹‖ ^ 2 = 3 := by
    rw [hinv02, frob_norm_sq_fin_two]; norm_num
  have hnorm12 : ‖(A.rowSetSubmatrix S12)⁻¹‖ ^ 2 = 3 := by
    rw [hinv12, frob_norm_sq_fin_two]; norm_num
  have hsum_exp :
      (∑ S : {S : Finset (Fin 3) // S.card = 2},
        if (A.rowSetSubmatrix S).det ≠ 0 then
          (A.volumeSamplingPMF hdet S).toReal * ‖(A.rowSetSubmatrix S)⁻¹‖ ^ 2
        else 0) = 8 / 3 := by
    have hsplit : (Finset.univ : Finset {S : Finset (Fin 3) // S.card = 2}) = {S01, S02, S12} := by
      ext S; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact fin_three_pair_mem_cases S
    have hne01_02 : S01 ≠ S02 := by intro h; have := congrArg Subtype.val h; revert this; decide
    have hne01_12 : S01 ≠ S12 := by intro h; have := congrArg Subtype.val h; revert this; decide
    have hne02_12 : S02 ≠ S12 := by intro h; have := congrArg Subtype.val h; revert this; decide
    rw [hsplit, Finset.sum_insert (by simp [hne01_02, hne01_12]),
      Finset.sum_insert (by simp [hne02_12]), Finset.sum_singleton,
      ite_eq_left hdet01, ite_eq_left hdet02, ite_eq_left hdet12,
      hp_all S01, hp_all S02, hp_all S12, hnorm01, hnorm02, hnorm12]; norm_num
  have hATA_inv : (Aᵀ * A)⁻¹ = !![(2 / 3 : ℝ), -(1 / 3); -(1 / 3), 2 / 3] := by
    rw [hATA]; apply Matrix.inv_eq_left_inv
    ext i j; fin_cases i <;> fin_cases j <;>
    · simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have htr_eq : ((3 : ℝ) - 2 + 1) * (Aᵀ * A)⁻¹.trace = 8 / 3 := by
    rw [hATA_inv, Matrix.trace]; simp [Fin.sum_univ_two]; norm_num
  exact ⟨hdet, hdet_eq, hp_all, hsum_exp, htr_eq⟩

end Witnesses

end Matrix
