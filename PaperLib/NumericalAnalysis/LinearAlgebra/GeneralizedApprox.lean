/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.LinearAlgebra.SubspaceEmbedding
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Matrix.CompactSVD
import PaperLib.NumericalAnalysis.LinearAlgebra.NumericalRank
import PaperLib.NumericalAnalysis.LinearAlgebra.SketchedLeastSquares
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Generalized Matrix Approximation, Exact-Rank SVD Factorizations, and Composed Sketching

This module develops deterministic optimality, Hermitian symmetrization, exact-rank SVD
factorizations, and composed sketching foundations for the generalized matrix approximation problem
$\min_X \|A - M X N\|_{\mathrm{F}}$ inside `namespace PaperLib.Matrix`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Full-rank product pseudoinverses and sketch-projector reduction**: rank-equality reverse-order
   law `PaperLib.Matrix.pinv_mul_of_rank_eq_card` (complementing `Matrix.pinv_mul_of_full_rank`
   from `PaperLib.NumericalAnalysis.LinearAlgebra.NumericalRank`) and left/right sketch-projector
   reduction identities `PaperLib.Matrix.mul_pinv_mul_eq_of_mulVec_injective_vecMul_injective`
   and `PaperLib.Matrix.mul_pinv_mul_right_eq_of_mulVec_injective_vecMul_injective`.
2. **Real exact-rank positive thin SVD and orthonormal factorizations**:
   `PaperLib.Matrix.exists_exactRank_pos_svd`,
   `PaperLib.Matrix.exists_orthonormal_mul_fullRowRank`,
   `PaperLib.Matrix.exists_fullColRank_mul_orthonormal`, and
   `PaperLib.Matrix.frobenius_norm_sq_eq_card_of_orthonormalCols`, handling rank-zero matrices
   uniformly via `Fin 0`.
3. **Subspace embedding and AMM composition**: `PaperLib.Matrix.IsSubspaceEmbedding.comp`,
   `PaperLib.Matrix.IsSubspaceEmbedding.comp_same_eps`,
   `PaperLib.Matrix.IsSubspaceEmbedding.comp_half_of_le_one_fifth`,
   `PaperLib.Matrix.frobenius_norm_comp_sketch_amm_sub_le`,
   `PaperLib.Matrix.frobenius_norm_comp_sketch_amm_le_three_mul`, and
   `PaperLib.Matrix.frobenius_norm_comp_sketch_amm_le_five_mul`.
4. **Generalized matrix approximation `min_X ‖A - M * X * N‖_F`**:
   `PaperLib.Matrix.generalizedApproxOpt`, `PaperLib.Matrix.generalizedApproxSketched`, exact
   Frobenius Pythagorean decomposition `PaperLib.Matrix.frobenius_norm_sub_mul_mul_sq_eq_opt`,
   global optimality `PaperLib.Matrix.frobenius_norm_sub_opt_le`, uniqueness
   `PaperLib.Matrix.frobenius_norm_sub_mul_mul_eq_opt_iff`, and Hermitian symmetrization
   `PaperLib.Matrix.isHermitian_generalizedApproxOpt` and
   `PaperLib.Matrix.frobenius_norm_sub_symm_mul_conjTranspose_le`.
5. **Non-vacuity and sharpness `Fin 2` witnesses**: nontrivial exact GMA and strict Hermitian
   symmetrization witnesses.

## Main definitions

- `PaperLib.Matrix.generalizedApproxOpt`: exact Frobenius minimizer `M.pinv * A * N.pinv` for
  `min_X ‖A - M * X * N‖_F`.
- `PaperLib.Matrix.generalizedApproxSketched`: sketched solution
  `(S_M * M).pinv * (S_M * A * S_Nᴴ) * (N * S_Nᴴ).pinv`.

## Main results

- `PaperLib.Matrix.pinv_mul_of_rank_eq_card`, `PaperLib.Matrix.pinv_mul_of_injective`,
  `PaperLib.Matrix.mul_pinv_mul_eq_of_mulVec_injective_vecMul_injective`,
  `PaperLib.Matrix.mul_pinv_mul_right_eq_of_mulVec_injective_vecMul_injective`.
- `PaperLib.Matrix.exists_exactRank_pos_svd`,
  `PaperLib.Matrix.exists_orthonormal_mul_fullRowRank`,
  `PaperLib.Matrix.exists_fullColRank_mul_orthonormal`,
  `PaperLib.Matrix.frobenius_norm_sq_and_opNorm_le_of_conjTranspose_mul_self`,
  `PaperLib.Matrix.frobenius_norm_sq_eq_card_of_orthonormalCols`.
- `PaperLib.Matrix.IsSubspaceEmbedding.comp`,
  `PaperLib.Matrix.IsSubspaceEmbedding.comp_same_eps`,
  `PaperLib.Matrix.IsSubspaceEmbedding.comp_half_of_le_one_fifth`,
  `PaperLib.Matrix.frobenius_norm_comp_sketch_amm_sub_le`,
  `PaperLib.Matrix.frobenius_norm_comp_sketch_amm_le_three_mul`,
  `PaperLib.Matrix.frobenius_norm_comp_sketch_amm_le_five_mul`.
- `PaperLib.Matrix.frobenius_norm_sub_mul_mul_sq_eq_opt`,
  `PaperLib.Matrix.frobenius_norm_sub_opt_le`,
  `PaperLib.Matrix.frobenius_norm_sub_mul_mul_eq_opt_iff`,
  `PaperLib.Matrix.isHermitian_generalizedApproxOpt`,
  `PaperLib.Matrix.frobenius_norm_sub_mul_conjTranspose_sq_eq`,
  `PaperLib.Matrix.frobenius_norm_sub_symm_mul_conjTranspose_le`.
- `PaperLib.Matrix.exists_generalizedApproxOpt_strict_fin_two`,
  `PaperLib.Matrix.exists_symm_mul_conjTranspose_strict_lt_fin_two`.

## References

* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  Baltimore, MD, 2013, `doi:10.56021/9781421407944`.
* Å. Björck, *Numerical Methods for Least Squares Problems*, Society for Industrial and Applied
  Mathematics (SIAM), Philadelphia, PA, 1996, `doi:10.1137/1.9781611971484`.
* D. P. Woodruff, *Sketching as a Tool for Numerical Linear Algebra*, Foundations and Trends in
  Theoretical Computer Science **10** (2014), no. 1–2, 1–157, `doi:10.1561/0400000060`.
* P.-G. Martinsson and J. A. Tropp, *Randomized numerical linear algebra: Foundations and
  algorithms*, Acta Numerica **29** (2020), 403–572, `doi:10.1017/s0962492920000021`.
-/

public section

open Matrix
open scoped Matrix ComplexOrder InnerProductSpace

namespace PaperLib.Matrix

/-! ### 1. Full-rank product pseudoinverses and sketch-projector reduction -/

section FullRankPinv

variable {K m n k c r s_c s_r : Type*} [Field K] [PartialOrder K] [StarRing K] [StarOrderedRing K]

/-- **Full-rank product reverse-order law (rank form).** Over a star-ordered field `K`, if
`L : Matrix m k K` has full column rank `L.rank = Fintype.card k` and `R₀ : Matrix k n K` has
full row rank `R₀.rank = Fintype.card k`, then `(L * R₀).pinv = R₀.pinv * L.pinv`. -/
theorem pinv_mul_of_rank_eq_card [Fintype m] [Fintype n] [Fintype k]
    {L : Matrix m k K} {R₀ : Matrix k n K}
    (hL : L.rank = Fintype.card k) (hR₀ : R₀.rank = Fintype.card k) :
    (L * R₀).pinv = R₀.pinv * L.pinv :=
  pinv_mul_of_full_rank (L.rank_eq_card_iff_mulVec_injective.mp hL)
    (R₀.rank_eq_card_iff_vecMul_injective.mp hR₀)

/-- **Full-rank product reverse-order law (injectivity form).** Over a star-ordered field `K`, if
`L.mulVec` and `R₀.vecMul` are injective, then `(L * R₀).pinv = R₀.pinv * L.pinv`. -/
theorem pinv_mul_of_injective [Fintype m] [Fintype n] [Fintype k]
    {L : Matrix m k K} {R₀ : Matrix k n K}
    (hL : Function.Injective L.mulVec) (hR₀ : Function.Injective R₀.vecMul) :
    (L * R₀).pinv = R₀.pinv * L.pinv :=
  pinv_mul_of_full_rank hL hR₀

/-- **Left sketch-projector reduction.** If `M = L * R₀` with `L.mulVec` and `R₀.vecMul` injective
and `(S_M * L).mulVec` injective, then `M * (S_M * M).pinv * S_M = L * (S_M * L).pinv * S_M`. -/
theorem mul_pinv_mul_eq_of_mulVec_injective_vecMul_injective
    [Fintype m] [Fintype c] [Fintype k] [Fintype s_c]
    {M : Matrix m c K} {L : Matrix m k K} {R₀ : Matrix k c K} (S_M : Matrix s_c m K)
    (hM : M = L * R₀) (hL : Function.Injective L.mulVec) (hR₀ : Function.Injective R₀.vecMul)
    (hSL : Function.Injective (S_M * L).mulVec) :
    M * (S_M * M).pinv * S_M = L * (S_M * L).pinv * S_M := by
  classical
  have hLL : L.pinv * L = 1 := pinv_mul_self_eq_one_of_mulVec_injective hL
  have hRR : R₀ * R₀.pinv = 1 := self_mul_pinv_eq_one_of_vecMul_injective hR₀
  have hSM : S_M * M = (S_M * L) * R₀ := by rw [hM, Matrix.mul_assoc]
  rw [hSM, pinv_mul_of_injective hSL hR₀, hM]
  calc (L * R₀) * (R₀.pinv * (S_M * L).pinv) * S_M
      = L * (L.pinv * L) * (R₀ * R₀.pinv) * (S_M * L).pinv * S_M := by
          rw [hLL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = L * (S_M * L).pinv * S_M := by rw [hLL, hRR, Matrix.mul_one, Matrix.mul_one]

/-- **Right sketch-projector reduction.** If `N = L₀ * R` with `L₀.mulVec` and `R.vecMul` injective
and `(R * S_Nᴴ).vecMul` injective, then
`S_Nᴴ * (N * S_Nᴴ).pinv * N = S_Nᴴ * (R * S_Nᴴ).pinv * R`. -/
theorem mul_pinv_mul_right_eq_of_mulVec_injective_vecMul_injective
    [Fintype r] [Fintype n] [Fintype k] [Fintype s_r]
    {N : Matrix r n K} {L₀ : Matrix r k K} {R : Matrix k n K} (S_N : Matrix s_r n K)
    (hN : N = L₀ * R) (hL₀ : Function.Injective L₀.mulVec) (hR : Function.Injective R.vecMul)
    (hRS : Function.Injective (R * S_Nᴴ).vecMul) :
    S_Nᴴ * (N * S_Nᴴ).pinv * N = S_Nᴴ * (R * S_Nᴴ).pinv * R := by
  classical
  have hLL : L₀.pinv * L₀ = 1 := pinv_mul_self_eq_one_of_mulVec_injective hL₀
  have hRR : R * R.pinv = 1 := self_mul_pinv_eq_one_of_vecMul_injective hR
  have hNS : N * S_Nᴴ = L₀ * (R * S_Nᴴ) := by rw [hN, Matrix.mul_assoc]
  rw [hNS, pinv_mul_of_injective hL₀ hRS, hN]
  calc S_Nᴴ * ((R * S_Nᴴ).pinv * L₀.pinv) * (L₀ * R)
      = S_Nᴴ * (R * S_Nᴴ).pinv * (L₀.pinv * L₀) * (R * R.pinv) * R := by
          rw [hRR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = S_Nᴴ * (R * S_Nᴴ).pinv * R := by rw [hLL, hRR, Matrix.mul_one, Matrix.mul_one]

end FullRankPinv

/-! ### 2. Real exact-rank positive thin SVD and orthonormal factorizations -/

section ExactRankSVD

private lemma submatrix_castLE_transpose_mul_self {p q r : ℕ} (hr : r ≤ q)
    {Q : Matrix (Fin p) (Fin q) ℝ} (hQ : Q.IsOrthonormalCols) :
    (Q.submatrix id (Fin.castLE hr))ᵀ * (Q.submatrix id (Fin.castLE hr)) = 1 := by
  have hQgram : Qᵀ * Q = 1 := isOrthonormalCols_iff.mp hQ
  ext a b
  have hab : (Qᵀ * Q) (Fin.castLE hr a) (Fin.castLE hr b) =
      (1 : Matrix (Fin q) (Fin q) ℝ) (Fin.castLE hr a) (Fin.castLE hr b) :=
    congrFun (congrFun hQgram _) _
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply] at hab ⊢
  simpa only [(Fin.castLE_injective hr).eq_iff] using hab

/-- **Exact-rank strictly positive thin SVD.** Every real matrix `M : Matrix (Fin m) (Fin c) ℝ`
admits a compact SVD `M = U * diagonal s * Vᵀ` of exact inner dimension `M.rank` with
`Uᵀ * U = 1`, `Vᵀ * V = 1`, and strictly positive singular values `∀ i, 0 < s i` (handling
`M.rank = 0` cleanly via `Fin 0`). -/
theorem exists_exactRank_pos_svd {m c : ℕ} (M : Matrix (Fin m) (Fin c) ℝ) :
    ∃ (U : Matrix (Fin m) (Fin M.rank) ℝ) (s : Fin M.rank → ℝ)
      (V : Matrix (Fin c) (Fin M.rank) ℝ),
      Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ i, 0 < s i) ∧ M = U * Matrix.diagonal s * Vᵀ := by
  obtain ⟨D, hD⟩ := exists_orderedThinSVD M
  have hr : M.rank ≤ min m c :=
    le_min (by simpa only [Fintype.card_fin] using M.rank_le_card_height)
      (by simpa only [Fintype.card_fin] using M.rank_le_card_width)
  let U : Matrix (Fin m) (Fin M.rank) ℝ := D.U.submatrix id (Fin.castLE hr)
  let s : Fin M.rank → ℝ := fun k ↦ D.s (Fin.castLE hr k)
  let V : Matrix (Fin c) (Fin M.rank) ℝ := D.V.submatrix id (Fin.castLE hr)
  refine ⟨U, s, V, submatrix_castLE_transpose_mul_self hr hD.1.1,
    submatrix_castLE_transpose_mul_self hr hD.1.2.1,
    fun k ↦ (hD.singularValues_pos_iff_lt_rank (Fin.castLE hr k)).mpr k.isLt, ?_⟩
  ext i j
  have hMeval : M i j = D.eval i j := congrFun (congrFun hD.1.2.2.2 i) j
  rw [hMeval, CompactSVD.eval_apply, Matrix.mul_apply]
  have hdiag (k : Fin M.rank) : (U * Matrix.diagonal s) i k * Vᵀ k j =
      D.U i (Fin.castLE hr k) * s k * D.V j (Fin.castLE hr k) := by
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]; rfl
  simp_rw [hdiag]
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun l : Fin (min m c) ↦ (l : ℕ) < M.rank)
    (Finset.subset_univ _)]
  · symm
    exact Finset.sum_bij (fun k _ ↦ Fin.castLE hr k)
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.castLE_injective hr h)
      (fun l hl ↦ ⟨⟨l.1, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  · intro l _ hl
    have hnpos : ¬ 0 < D.s l := by
      rw [hD.singularValues_pos_iff_lt_rank l]
      simpa using hl
    simp [show D.s l = 0 by linarith [hD.1.2.2.1 l]]

private lemma range_toEuclideanLin_eq_of_range_mulVecLin_eq {p q r : ℕ}
    {A : Matrix (Fin p) (Fin q) ℝ} {B : Matrix (Fin p) (Fin r) ℝ}
    (h : LinearMap.range B.mulVecLin = LinearMap.range A.mulVecLin) :
    LinearMap.range B.toEuclideanLin = LinearMap.range A.toEuclideanLin := by
  have hcomp (k : ℕ) (C : Matrix (Fin p) (Fin k) ℝ) :
      LinearMap.range C.toEuclideanLin =
        Submodule.map (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm.toLinearMap
          (LinearMap.range C.mulVecLin) := by
    have hdef : C.toEuclideanLin = (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm.toLinearMap ∘ₗ
        C.mulVecLin ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).toLinearMap := rfl
    rw [hdef, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  rw [hcomp r B, hcomp q A, h]

/-- **Exact-rank orthonormal-left / full-row-rank-right factorization.** Every real matrix
`M : Matrix (Fin m) (Fin c) ℝ` factors as `M = U * B` where `U : Matrix (Fin m) (Fin M.rank) ℝ`
satisfies `Uᵀ * U = 1`, `B : Matrix (Fin M.rank) (Fin c) ℝ` has injective `B.vecMul` and
`B.rank = M.rank`, and `LinearMap.range U.toEuclideanLin = LinearMap.range M.toEuclideanLin`. -/
theorem exists_orthonormal_mul_fullRowRank {m c : ℕ} (M : Matrix (Fin m) (Fin c) ℝ) :
    ∃ (U : Matrix (Fin m) (Fin M.rank) ℝ) (B : Matrix (Fin M.rank) (Fin c) ℝ),
      Uᵀ * U = 1 ∧ Function.Injective B.vecMul ∧ B.rank = M.rank ∧ M = U * B ∧
      LinearMap.range U.toEuclideanLin = LinearMap.range M.toEuclideanLin := by
  obtain ⟨U, s, V, hU, hV, hs, hM⟩ := exists_exactRank_pos_svd M
  let B : Matrix (Fin M.rank) (Fin c) ℝ := Matrix.diagonal s * Vᵀ
  have hMB : M = U * B := by simpa [B, Matrix.mul_assoc] using hM
  have hB_inj : Function.Injective B.vecMul := fun x y hxy ↦ by
    have hmul : (x ᵥ* B) ᵥ* V = (y ᵥ* B) ᵥ* V := congrArg (· ᵥ* V) hxy
    simp only [B, Matrix.vecMul_vecMul, Matrix.mul_assoc, hV, Matrix.mul_one] at hmul
    ext i
    exact mul_right_cancel₀ (hs i).ne'
      (by simpa only [Matrix.vecMul_diagonal] using congrFun hmul i)
  exact ⟨U, B, hU, hB_inj,
    (B.rank_eq_card_iff_vecMul_injective.mpr hB_inj).trans (Fintype.card_fin M.rank), hMB,
    range_toEuclideanLin_eq_of_range_mulVecLin_eq
      (range_left_factor_eq (Fintype.card_fin M.rank).symm hMB)⟩

/-- **Exact-rank full-column-rank-left / orthonormal-right factorization.** Every real matrix
`N : Matrix (Fin r) (Fin n) ℝ` factors as `N = C * Vᵀ` where `V : Matrix (Fin n) (Fin N.rank) ℝ`
satisfies `Vᵀ * V = 1`, `C : Matrix (Fin r) (Fin N.rank) ℝ` has injective `C.mulVec` and
`C.rank = N.rank`, and `LinearMap.range V.toEuclideanLin = LinearMap.range Nᵀ.toEuclideanLin`. -/
theorem exists_fullColRank_mul_orthonormal {r n : ℕ} (N : Matrix (Fin r) (Fin n) ℝ) :
    ∃ (C : Matrix (Fin r) (Fin N.rank) ℝ) (V : Matrix (Fin n) (Fin N.rank) ℝ),
      Vᵀ * V = 1 ∧ Function.Injective C.mulVec ∧ C.rank = N.rank ∧ N = C * Vᵀ ∧
      LinearMap.range V.toEuclideanLin = LinearMap.range Nᵀ.toEuclideanLin := by
  have h := exists_orthonormal_mul_fullRowRank Nᵀ
  rw [Matrix.rank_transpose] at h
  obtain ⟨V, B, hV, hB_inj, hB_rank, hNt, hrange⟩ := h
  refine ⟨Bᵀ, V, hV, fun x y hxy ↦ hB_inj (by simpa only [Matrix.mulVec_transpose] using hxy),
    by rwa [Matrix.rank_transpose], ?_, hrange⟩
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using
    congrArg Matrix.transpose hNt

open scoped Matrix.Norms.Frobenius in
/-- **Frobenius and spectral norms of orthonormal-column matrices.** If `U : Matrix m ρ 𝕜` over
`[RCLike 𝕜]` satisfies `Uᴴ * U = 1`, then `‖U‖ ^ 2 = Fintype.card ρ` in `Matrix.Norms.Frobenius`
and `‖U.toEuclideanLin.toContinuousLinearMap‖ ≤ 1`. -/
theorem frobenius_norm_sq_and_opNorm_le_of_conjTranspose_mul_self
    {m ρ 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype ρ] [DecidableEq ρ]
    {U : Matrix m ρ 𝕜} (hU : Uᴴ * U = 1) :
    ‖U‖ ^ 2 = Fintype.card ρ ∧ ‖U.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
  refine ⟨?_, ?_⟩
  · have hre := congrArg RCLike.re <|
      calc ((‖U‖ ^ 2 : ℝ) : 𝕜)
          = (Uᴴ * U).trace := by
              rw [RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K,
                frobenius_inner_eq_trace_conjTranspose_mul]
        _ = (1 : Matrix ρ ρ 𝕜).trace := by rw [hU]
        _ = (Fintype.card ρ : 𝕜) := by simp
    simpa only [RCLike.ofReal_re, RCLike.natCast_re] using hre
  · classical
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, LinearMap.coe_toContinuousLinearMap']
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hinner := U.inner_toEuclideanLin_toEuclideanLin 1 x
    simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one, hU] at hinner
    have hre := congrArg RCLike.re hinner
    simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re] at hre
    exact hre.le

open scoped Matrix.Norms.Frobenius in
/-- Real finite-dimensional specialization of
`PaperLib.Matrix.frobenius_norm_sq_and_opNorm_le_of_conjTranspose_mul_self`: if
`U : Matrix (Fin m) (Fin ρ) ℝ` satisfies `Uᵀ * U = 1`, then `‖U‖ ^ 2 = ρ` and
`‖U.toEuclideanLin.toContinuousLinearMap‖ ≤ 1`. -/
theorem frobenius_norm_sq_eq_card_of_orthonormalCols {m ρ : ℕ}
    {U : Matrix (Fin m) (Fin ρ) ℝ} (hU : Uᵀ * U = 1) :
    ‖U‖ ^ 2 = (ρ : ℝ) ∧ ‖U.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
  have h := frobenius_norm_sq_and_opNorm_le_of_conjTranspose_mul_self (𝕜 := ℝ)
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using hU)
  rwa [Fintype.card_fin] at h

end ExactRankSVD

/-! ### 3. Subspace embedding composition and AMM composition -/

section Composition

variable {t s m 𝕜 : Type*} [RCLike 𝕜] [Fintype t] [Fintype s] [Fintype m] [DecidableEq m]
  [DecidableEq s]

/-- **Two-stage subspace embedding distortion bounds.** If `Θ` is an `ε₁`-subspace embedding for
`Y` and `G` is an `ε₂`-subspace embedding for `Y.map Θ.toEuclideanLin`, then for all `y ∈ Y`,
`(1 - ε₂) * (1 - ε₁) * ‖y‖ ^ 2 ≤ ‖(G * Θ).toEuclideanLin y‖ ^ 2 ≤ (1 + ε₂) * (1 + ε₁) * ‖y‖ ^ 2`.
-/
theorem IsSubspaceEmbedding.comp {Θ : Matrix s m 𝕜} {G : Matrix t s 𝕜}
    {Y : Submodule 𝕜 (EuclideanSpace 𝕜 m)} {ε₁ ε₂ : ℝ}
    (hΘ : Θ.IsSubspaceEmbedding Y ε₁)
    (hG : G.IsSubspaceEmbedding (Y.map Θ.toEuclideanLin) ε₂)
    {y : EuclideanSpace 𝕜 m} (hy : y ∈ Y) :
    (1 - ε₂) * (1 - ε₁) * ‖y‖ ^ 2 ≤ ‖(G * Θ).toEuclideanLin y‖ ^ 2 ∧
      ‖(G * Θ).toEuclideanLin y‖ ^ 2 ≤ (1 + ε₂) * (1 + ε₁) * ‖y‖ ^ 2 := by
  have hcomp : (G * Θ).toEuclideanLin y = G.toEuclideanLin (Θ.toEuclideanLin y) :=
    WithLp.ofLp_injective 2 (by simp [Matrix.mulVec_mulVec])
  have hmap : Θ.toEuclideanLin y ∈ Y.map Θ.toEuclideanLin := Submodule.mem_map_of_mem hy
  rw [hcomp]
  refine ⟨?_, ?_⟩
  · calc (1 - ε₂) * (1 - ε₁) * ‖y‖ ^ 2
        = (1 - ε₂) * ((1 - ε₁) * ‖y‖ ^ 2) := by ring
      _ ≤ (1 - ε₂) * ‖Θ.toEuclideanLin y‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (hΘ.le_norm_sq hy) hG.one_sub_pos.le
      _ ≤ ‖G.toEuclideanLin (Θ.toEuclideanLin y)‖ ^ 2 := hG.le_norm_sq hmap
  · calc ‖G.toEuclideanLin (Θ.toEuclideanLin y)‖ ^ 2
        ≤ (1 + ε₂) * ‖Θ.toEuclideanLin y‖ ^ 2 := hG.norm_sq_le hmap
      _ ≤ (1 + ε₂) * ((1 + ε₁) * ‖y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hΘ.norm_sq_le hy) (by linarith [hG.nonneg])
      _ = (1 + ε₂) * (1 + ε₁) * ‖y‖ ^ 2 := by ring

/-- Same-distortion specialization of `PaperLib.Matrix.IsSubspaceEmbedding.comp`: when
`ε₁ = ε₂ = ε`, `(1 - ε) ^ 2 * ‖y‖ ^ 2 ≤ ‖(G * Θ).toEuclideanLin y‖ ^ 2 ≤ (1 + ε) ^ 2 * ‖y‖ ^ 2`
for `y ∈ Y`. -/
theorem IsSubspaceEmbedding.comp_same_eps {Θ : Matrix s m 𝕜} {G : Matrix t s 𝕜}
    {Y : Submodule 𝕜 (EuclideanSpace 𝕜 m)} {ε : ℝ}
    (hΘ : Θ.IsSubspaceEmbedding Y ε)
    (hG : G.IsSubspaceEmbedding (Y.map Θ.toEuclideanLin) ε)
    {y : EuclideanSpace 𝕜 m} (hy : y ∈ Y) :
    (1 - ε) ^ 2 * ‖y‖ ^ 2 ≤ ‖(G * Θ).toEuclideanLin y‖ ^ 2 ∧
      ‖(G * Θ).toEuclideanLin y‖ ^ 2 ≤ (1 + ε) ^ 2 * ‖y‖ ^ 2 := by
  simpa only [← sq] using IsSubspaceEmbedding.comp hΘ hG hy

/-- **Constant-distortion composition**: if `ε₁ ≤ 1 / 5` and `ε₂ ≤ 1 / 5`, then `G * Θ` is a
`(1 / 2)`-subspace embedding of `Y`. -/
theorem IsSubspaceEmbedding.comp_half_of_le_one_fifth {Θ : Matrix s m 𝕜} {G : Matrix t s 𝕜}
    {Y : Submodule 𝕜 (EuclideanSpace 𝕜 m)} {ε₁ ε₂ : ℝ}
    (hΘ : Θ.IsSubspaceEmbedding Y ε₁)
    (hG : G.IsSubspaceEmbedding (Y.map Θ.toEuclideanLin) ε₂)
    (hε₁ : ε₁ ≤ 1 / 5) (hε₂ : ε₂ ≤ 1 / 5) :
    (G * Θ).IsSubspaceEmbedding Y (1 / 2) := by
  refine ⟨by norm_num, by norm_num, fun y hy ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := IsSubspaceEmbedding.comp hΘ hG hy
  have h1 : (1 - (1 / 2 : ℝ)) ≤ (1 - ε₂) * (1 - ε₁) := by nlinarith [hΘ.nonneg, hG.nonneg]
  have h2 : (1 + ε₂) * (1 + ε₁) ≤ (1 + (1 / 2 : ℝ)) := by nlinarith [hΘ.nonneg, hG.nonneg]
  exact ⟨(mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖y‖)).trans hlo,
    hhi.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖y‖))⟩

end Composition

section AMMComposition

variable {t s m p q 𝕜 : Type*} [RCLike 𝕜] [Fintype t] [Fintype s] [Fintype m] [Fintype p]
  [Fintype q]

open scoped Matrix.Norms.Frobenius in
/-- **Composed approximate matrix multiplication (AMM) Frobenius bound.** Given AMM bounds for `G`
on `(Θ * A, Θ * B)` and for `Θ` on `(A, B)`, together with Frobenius dilation bounds
`‖Θ * A‖ ≤ α * ‖A‖` and `‖Θ * B‖ ≤ β * ‖B‖`, the composite sketch `G * Θ` satisfies
`‖Aᴴ * (G * Θ)ᴴ * (G * Θ) * B - Aᴴ * B‖ ≤ (ε₁ * α * β + ε₂) * ‖A‖ * ‖B‖`. -/
theorem frobenius_norm_comp_sketch_amm_sub_le
    (G : Matrix t s 𝕜) (Θ : Matrix s m 𝕜) (A : Matrix m p 𝕜) (B : Matrix m q 𝕜)
    {ε₁ ε₂ α β : ℝ} (hε₁ : 0 ≤ ε₁)
    (hG : ‖Aᴴ * Θᴴ * Gᴴ * G * Θ * B - Aᴴ * Θᴴ * Θ * B‖ ≤ ε₁ * ‖Θ * A‖ * ‖Θ * B‖)
    (hΘ : ‖Aᴴ * Θᴴ * Θ * B - Aᴴ * B‖ ≤ ε₂ * ‖A‖ * ‖B‖)
    (hα : ‖Θ * A‖ ≤ α * ‖A‖) (hβ : ‖Θ * B‖ ≤ β * ‖B‖) :
    ‖Aᴴ * (G * Θ)ᴴ * (G * Θ) * B - Aᴴ * B‖ ≤ (ε₁ * α * β + ε₂) * ‖A‖ * ‖B‖ := by
  have hsplit : Aᴴ * (G * Θ)ᴴ * (G * Θ) * B - Aᴴ * B =
      (Aᴴ * Θᴴ * Gᴴ * G * Θ * B - Aᴴ * Θᴴ * Θ * B) + (Aᴴ * Θᴴ * Θ * B - Aᴴ * B) := by
    rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]; abel
  have hprod : ‖Θ * A‖ * ‖Θ * B‖ ≤ (α * ‖A‖) * (β * ‖B‖) :=
    mul_le_mul hα hβ (norm_nonneg _) ((norm_nonneg _).trans hα)
  rw [hsplit]
  calc ‖(Aᴴ * Θᴴ * Gᴴ * G * Θ * B - Aᴴ * Θᴴ * Θ * B) + (Aᴴ * Θᴴ * Θ * B - Aᴴ * B)‖
      ≤ ‖Aᴴ * Θᴴ * Gᴴ * G * Θ * B - Aᴴ * Θᴴ * Θ * B‖ + ‖Aᴴ * Θᴴ * Θ * B - Aᴴ * B‖ :=
          norm_add_le _ _
    _ ≤ ε₁ * (‖Θ * A‖ * ‖Θ * B‖) + ε₂ * ‖A‖ * ‖B‖ := by
          simpa only [mul_assoc] using add_le_add hG hΘ
    _ ≤ ε₁ * ((α * ‖A‖) * (β * ‖B‖)) + ε₂ * ‖A‖ * ‖B‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hprod hε₁) le_rfl
    _ = (ε₁ * α * β + ε₂) * ‖A‖ * ‖B‖ := by ring

open scoped Matrix.Norms.Frobenius in
/-- Specialization of `PaperLib.Matrix.frobenius_norm_comp_sketch_amm_sub_le` with `α = β = √2`
and `ε₁ = ε₂ = ε`, giving `‖Aᴴ * (G * Θ)ᴴ * (G * Θ) * B - Aᴴ * B‖ ≤ 3 * ε * ‖A‖ * ‖B‖`. -/
theorem frobenius_norm_comp_sketch_amm_le_three_mul
    (G : Matrix t s 𝕜) (Θ : Matrix s m 𝕜) (A : Matrix m p 𝕜) (B : Matrix m q 𝕜)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hG : ‖Aᴴ * Θᴴ * Gᴴ * G * Θ * B - Aᴴ * Θᴴ * Θ * B‖ ≤ ε * ‖Θ * A‖ * ‖Θ * B‖)
    (hΘ : ‖Aᴴ * Θᴴ * Θ * B - Aᴴ * B‖ ≤ ε * ‖A‖ * ‖B‖)
    (hA : ‖Θ * A‖ ≤ Real.sqrt 2 * ‖A‖) (hB : ‖Θ * B‖ ≤ Real.sqrt 2 * ‖B‖) :
    ‖Aᴴ * (G * Θ)ᴴ * (G * Θ) * B - Aᴴ * B‖ ≤ (3 * ε) * ‖A‖ * ‖B‖ := by
  have h := frobenius_norm_comp_sketch_amm_sub_le G Θ A B hε hG hΘ hA hB
  have hcoeff : ε * Real.sqrt 2 * Real.sqrt 2 + ε = 3 * ε := by
    rw [mul_assoc, Real.mul_self_sqrt (by norm_num)]; ring
  rwa [hcoeff] at h

open scoped Matrix.Norms.Frobenius in
/-- Specialization of `PaperLib.Matrix.frobenius_norm_comp_sketch_amm_sub_le` under squared
Frobenius dilation bounds `‖Θ * A‖ ^ 2 ≤ 2 * ‖A‖ ^ 2` and `‖Θ * B‖ ^ 2 ≤ 2 * ‖B‖ ^ 2`, giving
`‖Aᴴ * (G * Θ)ᴴ * (G * Θ) * B - Aᴴ * B‖ ≤ (5 * ε) * ‖A‖ * ‖B‖`. -/
theorem frobenius_norm_comp_sketch_amm_le_five_mul
    (G : Matrix t s 𝕜) (Θ : Matrix s m 𝕜) (A : Matrix m p 𝕜) (B : Matrix m q 𝕜)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hG : ‖Aᴴ * Θᴴ * Gᴴ * G * Θ * B - Aᴴ * Θᴴ * Θ * B‖ ≤ ε * ‖Θ * A‖ * ‖Θ * B‖)
    (hΘ : ‖Aᴴ * Θᴴ * Θ * B - Aᴴ * B‖ ≤ ε * ‖A‖ * ‖B‖)
    (hA : ‖Θ * A‖ ^ 2 ≤ 2 * ‖A‖ ^ 2) (hB : ‖Θ * B‖ ^ 2 ≤ 2 * ‖B‖ ^ 2) :
    ‖Aᴴ * (G * Θ)ᴴ * (G * Θ) * B - Aᴴ * B‖ ≤ (5 * ε) * ‖A‖ * ‖B‖ := by
  have hA' : ‖Θ * A‖ ≤ Real.sqrt 2 * ‖A‖ :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
      (by rwa [mul_pow, Real.sq_sqrt (by norm_num)])
  have hB' : ‖Θ * B‖ ≤ Real.sqrt 2 * ‖B‖ :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
      (by rwa [mul_pow, Real.sq_sqrt (by norm_num)])
  refine (frobenius_norm_comp_sketch_amm_le_three_mul G Θ A B hε hG hΘ hA' hB').trans ?_
  have hAB : 0 ≤ ‖A‖ * ‖B‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith

end AMMComposition

/-! ### 4. Generalized matrix approximation `min_X ‖A - M * X * N‖_F` -/

section GeneralizedApproxDefs

variable {𝕜 m n c r s_c s_r : Type*} [Field 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] [StarOrderedRing 𝕜]
  [Fintype m] [Fintype n] [Fintype c] [Fintype r] [Fintype s_c] [Fintype s_r]

/-- Exact Frobenius minimizer `M.pinv * A * N.pinv` for the generalized matrix approximation
problem `min_X ‖A - M * X * N‖_F`. -/
@[expose] noncomputable def generalizedApproxOpt (M : Matrix m c 𝕜) (A : Matrix m n 𝕜)
    (N : Matrix r n 𝕜) : Matrix c r 𝕜 :=
  M.pinv * A * N.pinv

/-- Definitional expansion of `PaperLib.Matrix.generalizedApproxOpt`. -/
theorem generalizedApproxOpt_def (M : Matrix m c 𝕜) (A : Matrix m n 𝕜) (N : Matrix r n 𝕜) :
    generalizedApproxOpt M A N = M.pinv * A * N.pinv := rfl

/-- `PaperLib.Matrix.generalizedApproxOpt` vanishes when the left factor `M` is `0`. -/
@[simp, grind =]
theorem generalizedApproxOpt_zero_left (A : Matrix m n 𝕜) (N : Matrix r n 𝕜) :
    generalizedApproxOpt (0 : Matrix m c 𝕜) A N = 0 := by simp [generalizedApproxOpt_def]

/-- `PaperLib.Matrix.generalizedApproxOpt` vanishes when the target matrix `A` is `0`. -/
@[simp, grind =]
theorem generalizedApproxOpt_zero_mid (M : Matrix m c 𝕜) (N : Matrix r n 𝕜) :
    generalizedApproxOpt M (0 : Matrix m n 𝕜) N = 0 := by simp [generalizedApproxOpt_def]

/-- `PaperLib.Matrix.generalizedApproxOpt` vanishes when the right factor `N` is `0`. -/
@[simp, grind =]
theorem generalizedApproxOpt_zero_right (M : Matrix m c 𝕜) (A : Matrix m n 𝕜) :
    generalizedApproxOpt M A (0 : Matrix r n 𝕜) = 0 := by simp [generalizedApproxOpt_def]

/-- Sketched solution `(S_M * M).pinv * (S_M * A * S_Nᴴ) * (N * S_Nᴴ).pinv` for the sketched
generalized matrix approximation problem `min_X ‖S_M * (A - M * X * N) * S_Nᴴ‖_F`. -/
@[expose] noncomputable def generalizedApproxSketched (S_M : Matrix s_c m 𝕜) (S_N : Matrix s_r n 𝕜)
    (M : Matrix m c 𝕜) (A : Matrix m n 𝕜) (N : Matrix r n 𝕜) : Matrix c r 𝕜 :=
  (S_M * M).pinv * (S_M * A * S_Nᴴ) * (N * S_Nᴴ).pinv

/-- Definitional expansion of `PaperLib.Matrix.generalizedApproxSketched`. -/
theorem generalizedApproxSketched_def (S_M : Matrix s_c m 𝕜) (S_N : Matrix s_r n 𝕜)
    (M : Matrix m c 𝕜) (A : Matrix m n 𝕜) (N : Matrix r n 𝕜) :
    generalizedApproxSketched S_M S_N M A N =
      (S_M * M).pinv * (S_M * A * S_Nᴴ) * (N * S_Nᴴ).pinv := rfl

/-- `PaperLib.Matrix.generalizedApproxSketched` vanishes when the left sketch `S_M` is `0`. -/
@[simp, grind =]
theorem generalizedApproxSketched_zero_SM (S_N : Matrix s_r n 𝕜)
    (M : Matrix m c 𝕜) (A : Matrix m n 𝕜) (N : Matrix r n 𝕜) :
    generalizedApproxSketched (0 : Matrix s_c m 𝕜) S_N M A N = 0 := by
  simp [generalizedApproxSketched_def]

/-- `PaperLib.Matrix.generalizedApproxSketched` vanishes when the right sketch `S_N` is `0`. -/
@[simp, grind =]
theorem generalizedApproxSketched_zero_SN (S_M : Matrix s_c m 𝕜)
    (M : Matrix m c 𝕜) (A : Matrix m n 𝕜) (N : Matrix r n 𝕜) :
    generalizedApproxSketched S_M (0 : Matrix s_r n 𝕜) M A N = 0 := by
  simp [generalizedApproxSketched_def]

/-- `PaperLib.Matrix.generalizedApproxSketched` vanishes when `M = 0`. -/
@[simp, grind =]
theorem generalizedApproxSketched_zero_M (S_M : Matrix s_c m 𝕜) (S_N : Matrix s_r n 𝕜)
    (A : Matrix m n 𝕜) (N : Matrix r n 𝕜) :
    generalizedApproxSketched S_M S_N (0 : Matrix m c 𝕜) A N = 0 := by
  simp [generalizedApproxSketched_def]

/-- `PaperLib.Matrix.generalizedApproxSketched` vanishes when `A = 0`. -/
@[simp, grind =]
theorem generalizedApproxSketched_zero_A (S_M : Matrix s_c m 𝕜) (S_N : Matrix s_r n 𝕜)
    (M : Matrix m c 𝕜) (N : Matrix r n 𝕜) :
    generalizedApproxSketched S_M S_N M (0 : Matrix m n 𝕜) N = 0 := by
  simp [generalizedApproxSketched_def]

/-- `PaperLib.Matrix.generalizedApproxSketched` vanishes when `N = 0`. -/
@[simp, grind =]
theorem generalizedApproxSketched_zero_N (S_M : Matrix s_c m 𝕜) (S_N : Matrix s_r n 𝕜)
    (M : Matrix m c 𝕜) (A : Matrix m n 𝕜) :
    generalizedApproxSketched S_M S_N M A (0 : Matrix r n 𝕜) = 0 := by
  simp [generalizedApproxSketched_def]

end GeneralizedApproxDefs

section GeneralizedApproxOpt

variable {𝕜 m n c r : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype c] [Fintype r]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_inner_sub_generalizedApproxOpt_mul
    (M : Matrix m c 𝕜) (A : Matrix m n 𝕜) (N : Matrix r n 𝕜) (D : Matrix c r 𝕜) :
    ⟪A - M * generalizedApproxOpt M A N * N, M * D * N⟫_𝕜 = 0 := by
  let P_M : Matrix m m 𝕜 := M * M.pinv
  let P_N : Matrix n n 𝕜 := N.pinv * N
  have hPM_H : P_Mᴴ = P_M := (isHermitian_mul_pinv M).eq
  have hPN_H : P_Nᴴ = P_N := (isHermitian_pinv_mul N).eq
  have hPM_id : P_M * P_M = P_M := by
    calc P_M * P_M = (M * M.pinv * M) * M.pinv := by simp only [P_M, Matrix.mul_assoc]
      _ = P_M := by rw [mul_pinv_mul_self M]
  have hPN_id : P_N * P_N = P_N := by
    calc P_N * P_N = (N.pinv * N * N.pinv) * N := by simp only [P_N, Matrix.mul_assoc]
      _ = P_N := by rw [pinv_mul_self_mul_pinv N]
  have hPM_M : P_M * M = M := mul_pinv_mul_self M
  have hN_PN : N * P_N = N := (Matrix.mul_assoc N N.pinv N).symm.trans (mul_pinv_mul_self N)
  have hopt : M * generalizedApproxOpt M A N * N = P_M * A * P_N := by
    rw [generalizedApproxOpt_def]; simp only [P_M, P_N, Matrix.mul_assoc]
  have hMDN : M * D * N = P_M * (M * D * N) * P_N := by
    calc M * D * N = (P_M * M) * D * (N * P_N) := by rw [hPM_M, hN_PN]
      _ = P_M * (M * D * N) * P_N := by simp only [Matrix.mul_assoc]
  have hkill : P_N * (A - P_M * A * P_N)ᴴ * P_M = 0 := by
    rw [conjTranspose_sub, conjTranspose_mul (P_M * A) P_N, conjTranspose_mul P_M A, hPM_H, hPN_H]
    calc P_N * (Aᴴ - P_N * (Aᴴ * P_M)) * P_M
        = P_N * Aᴴ * P_M - (P_N * P_N) * Aᴴ * (P_M * P_M) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hPN_id, hPM_id, sub_self]
  rw [frobenius_inner_eq_trace_conjTranspose_mul, hopt]
  calc ((A - P_M * A * P_N)ᴴ * (M * D * N)).trace
      = ((A - P_M * A * P_N)ᴴ * (P_M * (M * D * N) * P_N)).trace := by rw [← hMDN]
    _ = (((A - P_M * A * P_N)ᴴ * P_M * (M * D * N)) * P_N).trace := by simp only [Matrix.mul_assoc]
    _ = ((P_N * (A - P_M * A * P_N)ᴴ * P_M) * (M * D * N)).trace := by
          rw [trace_mul_comm _ P_N]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hkill, Matrix.zero_mul, trace_zero]

open scoped Matrix.Norms.Frobenius in
/-- **Pythagorean Frobenius decomposition for generalized matrix approximation.** For any
`M : Matrix m c 𝕜`, `A : Matrix m n 𝕜`, `N : Matrix r n 𝕜`, and `X : Matrix c r 𝕜`,
`‖A - M * X * N‖ ^ 2 = ‖A - M * generalizedApproxOpt M A N * N‖ ^ 2 +`
`‖M * (X - generalizedApproxOpt M A N) * N‖ ^ 2`. -/
theorem frobenius_norm_sub_mul_mul_sq_eq_opt
    (M : Matrix m c 𝕜) (A : Matrix m n 𝕜) (N : Matrix r n 𝕜) (X : Matrix c r 𝕜) :
    ‖A - M * X * N‖ ^ 2 =
      ‖A - M * generalizedApproxOpt M A N * N‖ ^ 2 +
        ‖M * (X - generalizedApproxOpt M A N) * N‖ ^ 2 := by
  let X₀ : Matrix c r 𝕜 := generalizedApproxOpt M A N
  have hsplit : A - M * X * N = (A - M * X₀ * N) + -(M * (X - X₀) * N) := by
    rw [Matrix.mul_sub, Matrix.sub_mul]; abel
  have horth : ⟪A - M * X₀ * N, -(M * (X - X₀) * N)⟫_𝕜 = 0 := by
    rw [inner_neg_right, frobenius_inner_sub_generalizedApproxOpt_mul, neg_zero]
  rw [hsplit, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) _ _ horth,
    norm_neg, ← sq, ← sq]

open scoped Matrix.Norms.Frobenius in
/-- **Global Frobenius optimality of `PaperLib.Matrix.generalizedApproxOpt`.** For every
`X : Matrix c r 𝕜`, `‖A - M * generalizedApproxOpt M A N * N‖ ≤ ‖A - M * X * N‖`. -/
theorem frobenius_norm_sub_opt_le
    (M : Matrix m c 𝕜) (A : Matrix m n 𝕜) (N : Matrix r n 𝕜) (X : Matrix c r 𝕜) :
    ‖A - M * generalizedApproxOpt M A N * N‖ ≤ ‖A - M * X * N‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [frobenius_norm_sub_mul_mul_sq_eq_opt M A N X]
    exact le_add_of_nonneg_right (sq_nonneg _)

open scoped Matrix.Norms.Frobenius in
/-- **Uniqueness of the optimal approximation matrix `M * X * N`.** Equality
`‖A - M * X * N‖ = ‖A - M * generalizedApproxOpt M A N * N‖` holds if and only if
`M * X * N = M * generalizedApproxOpt M A N * N`. -/
theorem frobenius_norm_sub_mul_mul_eq_opt_iff
    (M : Matrix m c 𝕜) (A : Matrix m n 𝕜) (N : Matrix r n 𝕜) (X : Matrix c r 𝕜) :
    ‖A - M * X * N‖ = ‖A - M * generalizedApproxOpt M A N * N‖ ↔
      M * X * N = M * generalizedApproxOpt M A N * N := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hsq := frobenius_norm_sub_mul_mul_sq_eq_opt M A N X
  rw [heq] at hsq
  have hzero : M * (X - generalizedApproxOpt M A N) * N = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  exact sub_eq_zero.mp (by simpa only [Matrix.mul_sub, Matrix.sub_mul] using hzero)

end GeneralizedApproxOpt

section HermitianSymmetrization

/-- Over any star-ordered field `K`, if `A : Matrix m m K` is Hermitian, then the optimal
symmetric generalized approximation solution `generalizedApproxOpt M A Mᴴ` is Hermitian. -/
theorem isHermitian_generalizedApproxOpt {K m c : Type*} [Field K] [PartialOrder K] [StarRing K]
    [StarOrderedRing K] [Fintype m] [Fintype c] {M : Matrix m c K} {A : Matrix m m K}
    (hA : A.IsHermitian) : (generalizedApproxOpt M A Mᴴ).IsHermitian := by
  rw [IsHermitian, generalizedApproxOpt_def, conjTranspose_mul, conjTranspose_mul,
    ← pinv_conjTranspose, conjTranspose_conjTranspose, hA.eq, pinv_conjTranspose, Matrix.mul_assoc]

variable {𝕜 m c : Type*} [RCLike 𝕜] [Fintype m] [Fintype c]

open scoped Matrix.Norms.Frobenius in
/-- **Pythagorean Hermitian–skew-Hermitian splitting for symmetric generalized approximation.** If
`A : Matrix m m 𝕜` is Hermitian, then for every `M : Matrix m c 𝕜` and `X : Matrix c c 𝕜`,
`‖A - M * X * Mᴴ‖ ^ 2 = ‖A - M * ((1 / 2 : 𝕜) • (X + Xᴴ)) * Mᴴ‖ ^ 2 +`
`‖M * ((1 / 2 : 𝕜) • (X - Xᴴ)) * Mᴴ‖ ^ 2`. -/
theorem frobenius_norm_sub_mul_conjTranspose_sq_eq {A : Matrix m m 𝕜} (hA : A.IsHermitian)
    (M : Matrix m c 𝕜) (X : Matrix c c 𝕜) :
    ‖A - M * X * Mᴴ‖ ^ 2 =
      ‖A - M * ((1 / 2 : 𝕜) • (X + Xᴴ)) * Mᴴ‖ ^ 2 +
        ‖M * ((1 / 2 : 𝕜) • (X - Xᴴ)) * Mᴴ‖ ^ 2 := by
  have hhalf : (1 / 2 : 𝕜) • (M * X * Mᴴ + (M * X * Mᴴ)ᴴ) =
      M * ((1 / 2 : 𝕜) • (X + Xᴴ)) * Mᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have hskew : (1 / 2 : 𝕜) • (M * X * Mᴴ - (M * X * Mᴴ)ᴴ) =
      M * ((1 / 2 : 𝕜) • (X - Xᴴ)) * Mᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  simpa only [hhalf, hskew] using hA.frobenius_norm_sq_sub_eq_symm_add_skew (M * X * Mᴴ)

open scoped Matrix.Norms.Frobenius in
/-- **Symmetric generalized approximation Frobenius optimality.** If `A : Matrix m m 𝕜` is
Hermitian, then symmetrizing `X` never increases the approximation error:
`‖A - M * ((1 / 2 : 𝕜) • (X + Xᴴ)) * Mᴴ‖ ≤ ‖A - M * X * Mᴴ‖`. -/
theorem frobenius_norm_sub_symm_mul_conjTranspose_le {A : Matrix m m 𝕜} (hA : A.IsHermitian)
    (M : Matrix m c 𝕜) (X : Matrix c c 𝕜) :
    ‖A - M * ((1 / 2 : 𝕜) • (X + Xᴴ)) * Mᴴ‖ ≤ ‖A - M * X * Mᴴ‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [frobenius_norm_sub_mul_conjTranspose_sq_eq hA M X]
    linarith [sq_nonneg ‖M * ((1 / 2 : 𝕜) • (X - Xᴴ)) * Mᴴ‖]

end HermitianSymmetrization

/-! ### 5. Non-vacuity and sharpness `Fin 2` witnesses -/

section Witnesses

open scoped Matrix.Norms.Frobenius

/-- **Positive nontrivial GMA witness on `Fin 2`:** taking `M = N = diag(1, 0)` and
`A = [[1, 1], [1, 1]]`, the exact optimal matrix `X^* = generalizedApproxOpt M A N = diag(1, 0)`
is nonzero, leaves nonzero optimal residual `A - M * X^* * N ≠ 0`, and strictly improves over
`X = 0`: `‖A - M * X^* * N‖ < ‖A - M * 0 * N‖`. -/
theorem exists_generalizedApproxOpt_strict_fin_two :
    ∃ (M A N X : Matrix (Fin 2) (Fin 2) ℝ),
      generalizedApproxOpt M A N ≠ 0 ∧
      A - M * generalizedApproxOpt M A N * N ≠ 0 ∧
      ‖A - M * generalizedApproxOpt M A N * N‖ < ‖A - M * X * N‖ := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 1]]
  have hXopt : generalizedApproxOpt P A P = P := by
    rw [generalizedApproxOpt_def, pinv_fin_two_proj]
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, A, Matrix.mul_apply, Fin.sum_univ_two]
  have hXne : generalizedApproxOpt P A P ≠ 0 := by
    rw [hXopt]; intro h
    simpa [P] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
  have hres : A - P * generalizedApproxOpt P A P * P = Matrix.of ![![0, 1], ![1, 1]] := by
    rw [hXopt]
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, A]
  have hres_ne : A - P * generalizedApproxOpt P A P * P ≠ 0 := by
    rw [hres]; intro h
    simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h
  have hlt : ‖A - P * generalizedApproxOpt P A P * P‖ < ‖A - P * 0 * P‖ := by
    refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [frobenius_norm_sub_mul_mul_sq_eq_opt P A P 0, zero_sub, Matrix.mul_neg, Matrix.neg_mul,
      norm_neg, lt_add_iff_pos_right]
    refine sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ ?_)
    have hP0 : P * generalizedApproxOpt P A P * P = P := by
      rw [hXopt]; ext i j; fin_cases i <;> fin_cases j <;> simp [P]
    rw [hP0] at h0
    simpa [P] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
  exact ⟨P, A, P, 0, hXne, hres_ne, hlt⟩

/-- **Strict Hermitian symmetrization witness on `Fin 2`:** for `A = 1`, `M = 1`, and upper shear
`X = [[1, 1], [0, 1]]`, `A.IsHermitian` and
`‖A - M * ((1 / 2 : ℝ) • (X + Xᴴ)) * Mᴴ‖ < ‖A - M * X * Mᴴ‖`. -/
theorem exists_symm_mul_conjTranspose_strict_lt_fin_two :
    ∃ (A M X : Matrix (Fin 2) (Fin 2) ℝ),
      A.IsHermitian ∧
      ‖A - M * ((1 / 2 : ℝ) • (X + Xᴴ)) * Mᴴ‖ < ‖A - M * X * Mᴴ‖ := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  refine ⟨1, 1, X, isHermitian_one, ?_⟩
  refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sub_mul_conjTranspose_sq_eq isHermitian_one 1 X, lt_add_iff_pos_right]
  refine sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ ?_)
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h0
  simp only [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.conjTranspose_apply, star_trivial, smul_eq_mul,
    Matrix.zero_apply] at h01
  norm_num [X] at h01

end Witnesses

end PaperLib.Matrix
