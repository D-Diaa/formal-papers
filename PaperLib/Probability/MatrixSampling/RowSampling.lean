module

public import PaperLib.NumericalAnalysis.LinearAlgebra.ColumnSamplingSVD
public import PaperLib.Probability.MatrixSampling.OperatorSampling

/-!
# Stable Rank, Top Right-Singular Projections, and Length-Squared Row-Sampling SVD

For a real matrix `A : Matrix m n ℝ` under `Matrix.Norms.L2Operator`, this module develops:

1. **Frobenius-to-Spectral Stable Rank (`Matrix.stableRank`)**:
   `A.stableRank = (∑ i, ∑ j, A i j ^ 2) / ‖A‖_2 ^ 2`, its equivalence with the squared Frobenius
   to squared spectral norm ratio and with the Gram intrinsic dimension `(Aᵀ * A).intrinsicDim`,
   scaling invariance, the universal bounds `1 ≤ A.stableRank ≤ A.rank` for `A ≠ 0`, and continuity
   at every nonzero matrix (perturbation stability).
2. **Canonical Top-`k` Right-Singular Projection (`Matrix.topRightSingularProj`)**:
   Orthogonal projection `P_k(M) ∈ M_n(ℝ)` onto the span of the ordered right singular vectors of
   `M` with index `< k` and `σ_i(M) > 0`, establishing symmetry, idempotence, exact agreement
   `M * P_k(M) = M.truncatedSVD k`, kernel containment `ker M ≤ ker P_k(M)`, rank bound
   `(A * P_k(M)).rank ≤ k`, and the deterministic Weyl–Eckart–Young Gram-perturbation bound
   `‖A - A * P_k(M)‖_2 ^ 2 ≤ σ_k(A) ^ 2 + 2 ‖Aᵀ * A - (c • M)ᵀ * (c • M)‖_2`.
3. **Length-Squared Row-Sampling Low-Rank Approximation**:
   Drawing `d ≥ 2^32 (r / (ε^4 δ)) log(r / (ε^4 δ))` rows independently with replacement with
   probabilities `A.rowLengthSqProb i = ‖A_{i, •}‖_2 ^ 2 / ‖A‖_F ^ 2` and normalizing each selected
   row to unit Euclidean length produces `Ã = A.sampledNormalizedRows (fun t ↦ idx t ω)` such that,
   with probability at least `1 - 2 exp(-(1 / 4) / δ)`, simultaneously for all `k ≥ 1`,
   `(A * P_k(Ã)).rank ≤ k`, `ker Ã ≤ ker P_k(Ã)`, and `‖A - A * P_k(Ã)‖_2 ≤ σ_k(A) + ε ‖A‖_2`.

## Main declarations

* `Matrix.stableRank`, `Matrix.stableRank_eq_frobenius_div_l2_sq`,
  `Matrix.stableRank_eq_intrinsicDim_gram`, `Matrix.one_le_stableRank_of_ne_zero`,
  `Matrix.stableRank_le_rank`, `Matrix.continuousAt_stableRank`
* `Matrix.topRightSingularProj`, `Matrix.mul_topRightSingularProj_eq_truncatedSVD`,
  `Matrix.ker_le_ker_topRightSingularProj`, `Matrix.rank_mul_topRightSingularProj_le`,
  `Matrix.l2OpNorm_sub_mul_topRightSingularProj_sq_le_smul`,
  `Matrix.l2OpNorm_sub_mul_topRightSingularProj_sq_le`
* `Matrix.rowLengthSqProb`, `Matrix.unitNormalizedRow`, `Matrix.sampledNormalizedRows`,
  `Matrix.probReal_rowSample_lowRank_approx`
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace Matrix

/-! ### 1. Frobenius-to-Spectral Stable Rank -/

section StableRank

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The **stable rank** (or **numerical rank**) `‖A‖_F^2 / ‖A‖_2^2` of a real matrix
`A : Matrix m n ℝ` (equal to `0` when `A = 0`). -/
noncomputable def stableRank (A : Matrix m n ℝ) : ℝ :=
  (∑ i : m, ∑ j : n, A i j ^ 2) / ‖A‖ ^ 2

/-- Unfolding identity for `Matrix.stableRank`. -/
theorem stableRank_def (A : Matrix m n ℝ) :
    A.stableRank = (∑ i : m, ∑ j : n, A i j ^ 2) / ‖A‖ ^ 2 := by rfl

/-- Equivalence of `A.stableRank` with the ratio of squared Frobenius norm to squared spectral
operator norm. -/
theorem stableRank_eq_frobenius_div_l2_sq (A : Matrix m n ℝ) :
    A.stableRank =
      (open scoped Matrix.Norms.Frobenius in ‖A‖ ^ 2) /
        (open scoped Matrix.Norms.L2Operator in ‖A‖ ^ 2) := by
  rw [stableRank_def]
  congr 1
  open scoped Matrix.Norms.Frobenius in
  have hf : ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
    rw [frobenius_norm_def, ← Real.rpow_natCast,
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    norm_num [Real.norm_eq_abs, sq_abs]
  exact hf.symm

/-- `A.stableRank` equals the intrinsic dimension `(Aᵀ * A).intrinsicDim` of the Gram matrix
`Aᵀ * A`. -/
theorem stableRank_eq_intrinsicDim_gram (A : Matrix m n ℝ) :
    A.stableRank = (Aᵀ * A).intrinsicDim := by
  rw [stableRank_def, intrinsicDim_def]
  have htr : (Aᵀ * A).trace = ∑ i : m, ∑ j : n, A i j ^ 2 := by
    simp only [trace, diag, Matrix.mul_apply, transpose_apply, ← sq]
    exact Finset.sum_comm
  have hnrm : ‖Aᵀ * A‖ = ‖A‖ ^ 2 := by
    simpa only [conjTranspose_eq_transpose_of_trivial, sq] using
      l2_opNorm_conjTranspose_mul_self A
  rw [htr, hnrm]

/-- The stable rank of the zero matrix is `0`. -/
@[simp]
theorem stableRank_zero : (0 : Matrix m n ℝ).stableRank = 0 := by
  rw [stableRank_def]; simp

/-- Stable rank is nonnegative. -/
theorem stableRank_nonneg (A : Matrix m n ℝ) : 0 ≤ A.stableRank := by
  rw [stableRank_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (sq_nonneg _)

/-- Nonzero scalar multiplication preserves `Matrix.stableRank`. -/
theorem stableRank_smul_of_ne_zero (A : Matrix m n ℝ) {c : ℝ} (hc : c ≠ 0) :
    (c • A).stableRank = A.stableRank := by
  rw [stableRank_def, stableRank_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hnum : (∑ i : m, ∑ j : n, (c • A) i j ^ 2) = c ^ 2 * ∑ i : m, ∑ j : n, A i j ^ 2 := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [hnum, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- Every nonzero matrix `A` has `1 ≤ A.stableRank`. -/
theorem one_le_stableRank_of_ne_zero {A : Matrix m n ℝ} (hA : A ≠ 0) :
    1 ≤ A.stableRank := by
  rw [stableRank_eq_intrinsicDim_gram]
  have hpsd : (Aᵀ * A).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self A
  have hne : Aᵀ * A ≠ 0 := by
    intro h0
    have hnrm : ‖Aᵀ * A‖ = ‖A‖ ^ 2 := by
      simpa only [conjTranspose_eq_transpose_of_trivial, sq] using
        l2_opNorm_conjTranspose_mul_self A
    rw [h0, norm_zero] at hnrm
    exact hA (norm_eq_zero.mp (sq_eq_zero_iff.mp hnrm.symm))
  exact hpsd.one_le_intrinsicDim_of_ne_zero hne

/-- The stable rank never exceeds the algebraic rank: `A.stableRank ≤ A.rank`. -/
theorem stableRank_le_rank (A : Matrix m n ℝ) : A.stableRank ≤ A.rank := by
  classical
  rcases eq_or_ne A 0 with rfl | hA
  · simp
  · have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
    have hfrob_eq : ∑ i : m, ∑ j : n, A i j ^ 2 =
        ∑ j : Fin (min (Fintype.card n) (Fintype.card m)),
          ((toEuclideanLin A).singularValues j) ^ 2 := by
      have hsvd := A.frobenius_norm_sub_truncatedSVD_sq 0
      rw [A.truncatedSVD_zero, sub_zero] at hsvd
      have hf : (open scoped Matrix.Norms.Frobenius in ‖A‖ ^ 2) =
          ∑ i : m, ∑ j : n, A i j ^ 2 := by
        open scoped Matrix.Norms.Frobenius in
        rw [frobenius_norm_def, ← Real.rpow_natCast,
          ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
        norm_num [Real.norm_eq_abs, sq_abs]
      rw [← hf, hsvd]
      simp
    have hσ0 : (toEuclideanLin A).singularValues 0 = ‖A‖ := by
      have h := A.l2_opNorm_sub_truncatedSVD 0
      rw [A.truncatedSVD_zero, sub_zero] at h
      exact h.symm
    let S : Finset (Fin (min (Fintype.card n) (Fintype.card m))) :=
      Finset.univ.filter fun j ↦ (j : ℕ) < A.rank
    have hsum_le : ∑ j : Fin (min (Fintype.card n) (Fintype.card m)),
          ((toEuclideanLin A).singularValues j) ^ 2 ≤ (A.rank : ℝ) * ‖A‖ ^ 2 := by
      have hsub : ∑ j : Fin (min (Fintype.card n) (Fintype.card m)),
            ((toEuclideanLin A).singularValues j) ^ 2 =
          ∑ j ∈ S, ((toEuclideanLin A).singularValues j) ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ ?_
        have hge : Module.finrank ℝ (LinearMap.range A.toEuclideanLin) ≤ (j : ℕ) := by
          rw [← A.rank_eq_finrank_range_toEuclideanLin]
          simpa [S] using hjS
        rw [(toEuclideanLin A).singularValues_eq_zero_iff_le_finrank_range.mpr hge,
          zero_pow two_ne_zero]
      rw [hsub]
      calc ∑ j ∈ S, ((toEuclideanLin A).singularValues j) ^ 2
          ≤ ∑ _j ∈ S, ‖A‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
              have hle : (toEuclideanLin A).singularValues j ≤ ‖A‖ :=
                hσ0 ▸ (toEuclideanLin A).singularValues_antitone (Nat.zero_le j)
              exact pow_le_pow_left₀ ((toEuclideanLin A).singularValues_nonneg j) hle 2
        _ = (S.card : ℝ) * ‖A‖ ^ 2 := by simp
        _ ≤ (A.rank : ℝ) * ‖A‖ ^ 2 := by
            have hc : S.card ≤ A.rank := by
              dsimp only [S]
              rw [Fin.card_filter_val_lt]
              exact min_le_right _ _
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (sq_nonneg _)
    rw [stableRank_def, hfrob_eq, div_le_iff₀ (sq_pos_of_pos hA_pos)]
    exact hsum_le

/-- Perturbation stability of `Matrix.stableRank`: unlike algebraic rank, `stableRank` is
continuous at every nonzero matrix `A ≠ 0`. -/
theorem continuousAt_stableRank {A : Matrix m n ℝ} (hA : A ≠ 0) :
    ContinuousAt (Matrix.stableRank : Matrix m n ℝ → ℝ) A := by
  have heq : (Matrix.stableRank : Matrix m n ℝ → ℝ) =
      fun B ↦ (∑ i : m, ∑ j : n, B i j ^ 2) / ‖B‖ ^ 2 := by
    ext B; exact B.stableRank_def
  rw [heq]
  have hnum : Continuous (fun B : Matrix m n ℝ ↦ ∑ i : m, ∑ j : n, B i j ^ 2) := by fun_prop
  have hden : Continuous (fun B : Matrix m n ℝ ↦ ‖B‖ ^ 2) := continuous_norm.pow 2
  have hne : ‖A‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hA)
  exact hnum.continuousAt.div hden.continuousAt hne

end StableRank

/-! ### 2. Canonical Top-`k` Right-Singular Projection and Weyl–Eckart–Young Perturbation -/

section TopRightSingularProj

/-- Canonical orthogonal projection `P_k(M) ∈ Matrix n n ℝ` onto the span of the ordered right
singular vectors of `M : Matrix d n ℝ` with index `< k` and strictly positive singular value
`0 < σ_i(M)`. -/
noncomputable def topRightSingularProj {d n : Type*} [Fintype d] [Fintype n] [DecidableEq n]
    (M : Matrix d n ℝ) (k : ℕ) : Matrix n n ℝ :=
  let v := M.toEuclideanLin.rightSingularBasis
  let V := v.spanIndices {i | (i : ℕ) < k ∧ 0 < M.toEuclideanLin.singularValues i}
  Matrix.toEuclideanLin.symm (V.starProjection : _ →ₗ[ℝ] _)

/-- Unfolding identity for `Matrix.topRightSingularProj`. -/
theorem topRightSingularProj_def {d n : Type*} [Fintype d] [Fintype n] [DecidableEq n]
    (M : Matrix d n ℝ) (k : ℕ) :
    M.topRightSingularProj k =
      let v := M.toEuclideanLin.rightSingularBasis
      let V := v.spanIndices {i | (i : ℕ) < k ∧ 0 < M.toEuclideanLin.singularValues i}
      Matrix.toEuclideanLin.symm (V.starProjection : _ →ₗ[ℝ] _) := by rfl

/-- `M.topRightSingularProj k` is symmetric (`(P_k)ᵀ = P_k`). -/
theorem topRightSingularProj_transpose {d n : Type*} [Fintype d] [Fintype n] [DecidableEq n]
    (M : Matrix d n ℝ) (k : ℕ) :
    (M.topRightSingularProj k)ᵀ = M.topRightSingularProj k := by
  let v := M.toEuclideanLin.rightSingularBasis
  let V := v.spanIndices {i | (i : ℕ) < k ∧ 0 < M.toEuclideanLin.singularValues i}
  refine toEuclideanLin.injective ?_
  have hP : toEuclideanLin (M.topRightSingularProj k) = V.starProjection.toLinearMap := by
    rw [topRightSingularProj_def, toEuclideanLin.apply_symm_apply]
  have hPt : toEuclideanLin (M.topRightSingularProj k)ᵀ =
      LinearMap.adjoint (toEuclideanLin (M.topRightSingularProj k)) := by
    rw [← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint]
  rw [hPt, hP]
  exact (Submodule.starProjection_isSymmetric V).adjoint_eq

/-- `M.topRightSingularProj k` is idempotent (`P_k * P_k = P_k`). -/
theorem topRightSingularProj_mul_self {d n : Type*} [Fintype d] [Fintype n] [DecidableEq n]
    (M : Matrix d n ℝ) (k : ℕ) :
    M.topRightSingularProj k * M.topRightSingularProj k = M.topRightSingularProj k := by
  let v := M.toEuclideanLin.rightSingularBasis
  let V := v.spanIndices {i | (i : ℕ) < k ∧ 0 < M.toEuclideanLin.singularValues i}
  refine toEuclideanLin.injective ?_
  have hP : toEuclideanLin (M.topRightSingularProj k) = V.starProjection.toLinearMap := by
    rw [topRightSingularProj_def, toEuclideanLin.apply_symm_apply]
  have hmul : toEuclideanLin (M.topRightSingularProj k * M.topRightSingularProj k) =
      toEuclideanLin (M.topRightSingularProj k) ∘ₗ toEuclideanLin (M.topRightSingularProj k) := by
    rw [toEuclideanLin, toLpLin_mul_same]
  rw [hmul, hP]
  refine LinearMap.ext fun x ↦ ?_
  exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem V x)

/-- Right-multiplying `M` by `M.topRightSingularProj k` recovers `M.truncatedSVD k` identically. -/
theorem mul_topRightSingularProj_eq_truncatedSVD {d n : Type*} [Fintype d]
    [Fintype n] [DecidableEq n] (M : Matrix d n ℝ) (k : ℕ) :
    M * M.topRightSingularProj k = M.truncatedSVD k := by
  let L := M.toEuclideanLin
  let v := L.rightSingularBasis
  let S_pos := {i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)) |
    (i : ℕ) < k ∧ 0 < L.singularValues i}
  let S_all := {i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)) | (i : ℕ) < k}
  let V_pos := v.spanIndices S_pos
  let V_all := v.spanIndices S_all
  refine toEuclideanLin.injective ?_
  have hlhs : toEuclideanLin (M * M.topRightSingularProj k) =
      L ∘ₗ V_pos.starProjection.toLinearMap := by
    rw [toEuclideanLin, toLpLin_mul_same, ← toEuclideanLin, topRightSingularProj_def,
      toEuclideanLin.apply_symm_apply]
  have hrhs : toEuclideanLin (M.truncatedSVD k) =
      L ∘ₗ V_all.starProjection.toLinearMap := by
    rw [truncatedSVD_def, toEuclideanLin.apply_symm_apply]
  rw [hlhs, hrhs]
  refine v.toBasis.ext fun i ↦ ?_
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, OrthonormalBasis.coe_toBasis]
  by_cases hik : (i : ℕ) < k
  · have hall : V_all.starProjection (v i) = v i :=
      Submodule.starProjection_eq_self_iff.mpr (v.mem_spanIndices_of_mem hik)
    rw [hall]
    by_cases hpos : 0 < L.singularValues i
    · have hmem : i ∈ S_pos := ⟨hik, hpos⟩
      rw [Submodule.starProjection_eq_self_iff.mpr (v.mem_spanIndices_of_mem hmem)]
    · have hzero : L.singularValues i = 0 :=
        le_antisymm (not_lt.mp hpos) (L.singularValues_nonneg i)
      have hLv : L (v i) = 0 := L.apply_rightSingularBasis_eq_zero_iff.mpr hzero
      have horth : v i ∈ V_posᗮ :=
        v.orthogonal_spanIndices S_pos ▸ v.mem_spanIndices_of_mem fun h ↦ hpos h.2
      rw [(Submodule.starProjection_apply_eq_zero_iff V_pos).mpr horth, map_zero, hLv]
  · have horth_pos : v i ∈ V_posᗮ :=
      v.orthogonal_spanIndices S_pos ▸ v.mem_spanIndices_of_mem fun h ↦ hik h.1
    have horth_all : v i ∈ V_allᗮ :=
      v.orthogonal_spanIndices S_all ▸ v.mem_spanIndices_of_mem hik
    rw [(Submodule.starProjection_apply_eq_zero_iff V_pos).mpr horth_pos,
      (Submodule.starProjection_apply_eq_zero_iff V_all).mpr horth_all]

/-- Kernel containment (`range P_k(M) ⊆ rowSpace M`): `ker M ≤ ker (M.topRightSingularProj k)`. -/
theorem ker_le_ker_topRightSingularProj {d n : Type*} [Fintype d] [Fintype n] [DecidableEq n]
    (M : Matrix d n ℝ) (k : ℕ) :
    LinearMap.ker M.toEuclideanLin ≤ LinearMap.ker (M.topRightSingularProj k).toEuclideanLin := by
  let L := M.toEuclideanLin
  let v := L.rightSingularBasis
  let S_pos := {i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)) |
    (i : ℕ) < k ∧ 0 < L.singularValues i}
  let V_pos := v.spanIndices S_pos
  have hP : (M.topRightSingularProj k).toEuclideanLin = V_pos.starProjection.toLinearMap := by
    rw [topRightSingularProj_def, toEuclideanLin.apply_symm_apply]
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  rw [hP, ContinuousLinearMap.coe_coe, Submodule.starProjection_apply_eq_zero_iff]
  dsimp only [V_pos]
  rw [Submodule.mem_orthogonal]
  intro y hy
  rw [OrthonormalBasis.spanIndices_eq_span] at hy
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨i, ⟨_, hσ_pos⟩, rfl⟩
    have heig := L.adjoint_comp_self_rightSingularBasis i
    have hin : ⟪(LinearMap.adjoint L ∘ₗ L) (v i), x⟫_ℝ = 0 := by
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, hx, inner_zero_right]
    rw [heig, RCLike.ofReal_real_eq_id, id_eq, inner_smul_left, starRingEnd_apply,
      star_trivial] at hin
    exact (mul_eq_zero.mp hin).resolve_left (pow_ne_zero 2 hσ_pos.ne')
  · exact inner_zero_left x
  · intro y₁ y₂ _ _ h1 h2; rw [inner_add_left, h1, h2, add_zero]
  · intro c y₁ _ h1; rw [inner_smul_left, h1, mul_zero]

/-- Right-multiplying any matrix `A` by `M.topRightSingularProj k` yields rank at most `k`. -/
theorem rank_mul_topRightSingularProj_le {m d n : Type*} [Fintype d] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (M : Matrix d n ℝ) (k : ℕ) :
    (A * M.topRightSingularProj k).rank ≤ k := by
  refine (A.rank_mul_le_right (M.topRightSingularProj k)).trans ?_
  let v := M.toEuclideanLin.rightSingularBasis
  let S_pos := {i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)) |
    (i : ℕ) < k ∧ 0 < M.toEuclideanLin.singularValues i}
  let S_all := {i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)) | (i : ℕ) < k}
  let V_pos := v.spanIndices S_pos
  let P_lin := V_pos.starProjection.toLinearMap
  have hP : (M.topRightSingularProj k).toEuclideanLin = P_lin := by
    rw [topRightSingularProj_def, toEuclideanLin.apply_symm_apply]
  rw [(M.topRightSingularProj k).rank_eq_finrank_range_toEuclideanLin, hP]
  have hsub : LinearMap.range P_lin ≤ V_pos := by
    rintro _ ⟨x, rfl⟩; exact Submodule.starProjection_apply_mem V_pos x
  have hS_sub : S_pos ⊆ S_all := fun _ h ↦ h.1
  calc Module.finrank ℝ (LinearMap.range P_lin)
      ≤ Module.finrank ℝ V_pos := Submodule.finrank_mono hsub
    _ = S_pos.ncard := v.finrank_spanIndices_set S_pos
    _ ≤ S_all.ncard := Set.ncard_le_ncard hS_sub (Set.toFinite S_all)
    _ ≤ k := by
        dsimp only [S_all]
        rw [← Finset.coe_filter_univ, Set.ncard_coe_finset, Fin.card_filter_val_lt]
        exact min_le_right _ _

private lemma sq_singularValues_le_add_l2OpNorm_transpose_mul_self
    {m d n : Type*} [Fintype m] [Fintype d] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (B : Matrix d n ℝ) (k : ℕ) :
    ((toEuclideanLin B).singularValues k) ^ 2 ≤
      ((toEuclideanLin A).singularValues k) ^ 2 + ‖Aᵀ * A - Bᵀ * B‖ := by
  classical
  have h := sq_singularValues_le_add_l2OpNorm_gram_sub Aᵀ Bᵀ k
  have hA : (toEuclideanLin Aᵀ).singularValues = (toEuclideanLin A).singularValues := by
    rw [← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.singularValues_adjoint]
  have hB : (toEuclideanLin Bᵀ).singularValues = (toEuclideanLin B).singularValues := by
    rw [← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.singularValues_adjoint]
  rwa [hA, hB, transpose_transpose, transpose_transpose] at h

private lemma l2OpNorm_sub_mul_proj_sq_le_of_symm_idempotent
    {m d n : Type*} [Fintype m] [Fintype d] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (B : Matrix d n ℝ) {P : Matrix n n ℝ}
    (hPt : Pᵀ = P) (hPP : P * P = P) (k : ℕ)
    (hBP : ‖B - B * P‖ = (toEuclideanLin B).singularValues k) :
    ‖A - A * P‖ ^ 2 ≤
      ((toEuclideanLin A).singularValues k) ^ 2 + 2 * ‖Aᵀ * A - Bᵀ * B‖ := by
  let Q : Matrix n n ℝ := 1 - P
  have hQt : Qᵀ = Q := by simp [Q, hPt]
  have hQQ : Q * Q = Q := by
    simp only [Q, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hPP]; abel
  have hQ_norm : ‖Q‖ ≤ 1 := by
    have hsq : ‖Q‖ * ‖Q‖ = ‖Q‖ := by
      rw [← l2_opNorm_conjTranspose_mul_self Q, conjTranspose_eq_transpose_of_trivial, hQt, hQQ]
    nlinarith [norm_nonneg Q]
  have hAQ : ‖A - A * P‖ ^ 2 = ‖Q * (Aᵀ * A) * Q‖ := by
    have heq : A - A * P = A * Q := by simp [Q, Matrix.mul_sub]
    rw [heq, sq, ← l2_opNorm_conjTranspose_mul_self (A * Q), conjTranspose_eq_transpose_of_trivial,
      transpose_mul, hQt]
    simp only [Matrix.mul_assoc]
  have hBQ : ‖B - B * P‖ ^ 2 = ‖Q * (Bᵀ * B) * Q‖ := by
    have heq : B - B * P = B * Q := by simp [Q, Matrix.mul_sub]
    rw [heq, sq, ← l2_opNorm_conjTranspose_mul_self (B * Q), conjTranspose_eq_transpose_of_trivial,
      transpose_mul, hQt]
    simp only [Matrix.mul_assoc]
  have hsub_norm : ‖Q * (Aᵀ * A - Bᵀ * B) * Q‖ ≤ ‖Aᵀ * A - Bᵀ * B‖ := by
    have h1 := (l2_opNorm_mul (Q * (Aᵀ * A - Bᵀ * B)) Q).trans
      (mul_le_mul_of_nonneg_right (l2_opNorm_mul Q _) (norm_nonneg Q))
    nlinarith [mul_le_mul (mul_le_mul_of_nonneg_right hQ_norm (norm_nonneg (Aᵀ * A - Bᵀ * B)))
      hQ_norm (norm_nonneg Q) (by positivity)]
  have hdecomp : Q * (Aᵀ * A) * Q = Q * (Bᵀ * B) * Q + Q * (Aᵀ * A - Bᵀ * B) * Q := by
    rw [← Matrix.add_mul, ← Matrix.mul_add, add_sub_cancel]
  have htransfer : ‖A - A * P‖ ^ 2 ≤ ((toEuclideanLin B).singularValues k) ^ 2 +
      ‖Aᵀ * A - Bᵀ * B‖ := by
    rw [hAQ, hdecomp]
    have htri := (norm_add_le (Q * (Bᵀ * B) * Q) (Q * (Aᵀ * A - Bᵀ * B) * Q)).trans
      (add_le_add le_rfl hsub_norm)
    rwa [← hBQ, hBP] at htri
  have hweyl := sq_singularValues_le_add_l2OpNorm_transpose_mul_self A B k
  linarith

/-- **Deterministic Weyl–Eckart–Young Gram-perturbation bound with positive rescaling.** For every
`A : Matrix m n ℝ`, `M : Matrix d n ℝ`, `0 ≤ c`, and `k : ℕ`, setting `B := c • M`,
`‖A - A * M.topRightSingularProj k‖_2 ^ 2 ≤ σ_k(A) ^ 2 + 2 * ‖Aᵀ * A - Bᵀ * B‖_2`. -/
theorem l2OpNorm_sub_mul_topRightSingularProj_sq_le_smul
    {m d n : Type*} [Fintype m] [Fintype d] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (M : Matrix d n ℝ) {c : ℝ} (hc : 0 ≤ c) (k : ℕ) :
    ‖A - A * M.topRightSingularProj k‖ ^ 2 ≤
      ((toEuclideanLin A).singularValues k) ^ 2 + 2 * ‖Aᵀ * A - (c • M)ᵀ * (c • M)‖ := by
  refine l2OpNorm_sub_mul_proj_sq_le_of_symm_idempotent A (c • M)
    (M.topRightSingularProj_transpose k) (M.topRightSingularProj_mul_self k) k ?_
  have h1 : c • M - (c • M) * M.topRightSingularProj k = c • (M - M.truncatedSVD k) := by
    rw [Matrix.smul_mul, ← smul_sub, M.mul_topRightSingularProj_eq_truncatedSVD k]
  have h2 : (toEuclideanLin (c • M)).singularValues k =
      c * (toEuclideanLin M).singularValues k := by
    rw [map_smul, LinearMap.singularValues_smul, Finsupp.smul_apply, smul_eq_mul,
      Real.norm_of_nonneg hc]
  rw [h1, norm_smul, Real.norm_of_nonneg hc, M.l2_opNorm_sub_truncatedSVD k, h2]

/-- **Deterministic Drineas–Kannan perturbation inequality.** Unscaled `c = 1` form of
`Matrix.l2OpNorm_sub_mul_topRightSingularProj_sq_le_smul`:
`‖A - A * M.topRightSingularProj k‖_2 ^ 2 ≤ σ_k(A) ^ 2 + 2 * ‖Aᵀ * A - Mᵀ * M‖_2`. -/
theorem l2OpNorm_sub_mul_topRightSingularProj_sq_le
    {m d n : Type*} [Fintype m] [Fintype d] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (M : Matrix d n ℝ) (k : ℕ) :
    ‖A - A * M.topRightSingularProj k‖ ^ 2 ≤
      ((toEuclideanLin A).singularValues k) ^ 2 + 2 * ‖Aᵀ * A - Mᵀ * M‖ := by
  simpa only [one_smul] using
    l2OpNorm_sub_mul_topRightSingularProj_sq_le_smul A M (c := 1) zero_le_one k

end TopRightSingularProj

/-! ### 3. Length-Squared Row-Sampling Distribution and Low-Rank Approximation -/

section RowSamplingSVD

/-- Length-squared row-sampling probability `‖A_{i, •}‖_2 ^ 2 / ‖A‖_F ^ 2` of row `i` of `A`. -/
noncomputable def rowLengthSqProb {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (i : m) : ℝ :=
  (∑ j : n, A i j ^ 2) / (∑ i' : m, ∑ j : n, A i' j ^ 2)

/-- Unfolding identity for `Matrix.rowLengthSqProb`. -/
theorem rowLengthSqProb_def {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (i : m) :
    A.rowLengthSqProb i = (∑ j : n, A i j ^ 2) / (∑ i' : m, ∑ j : n, A i' j ^ 2) := by rfl

/-- `A.rowLengthSqProb i` is nonnegative. -/
theorem rowLengthSqProb_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (i : m) : 0 ≤ A.rowLengthSqProb i := by
  rw [rowLengthSqProb_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For a nonzero matrix `A ≠ 0`, `∑ i, A.rowLengthSqProb i = 1`. -/
theorem sum_rowLengthSqProb_eq_one {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} (hA : A ≠ 0) : ∑ i : m, A.rowLengthSqProb i = 1 := by
  simp_rw [rowLengthSqProb_def]
  rw [← Finset.sum_div]
  refine div_self ?_
  intro h0
  apply hA
  refine Matrix.ext fun i j ↦ ?_
  have hi0 : ∑ j' : n, A i j' ^ 2 = 0 :=
    le_antisymm
      ((Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i)).trans_eq h0)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hj0 : A i j ^ 2 = 0 :=
    le_antisymm
      ((Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans_eq hi0)
      (sq_nonneg _)
  exact sq_eq_zero_iff.mp hj0

/-- Unit-normalized `i`-th row `A_{i, •} / ‖A_{i, •}‖_2` (equal to `0` when row `i` vanishes). -/
noncomputable def unitNormalizedRow {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (i : m) (j : n) : ℝ :=
  A i j / Real.sqrt (∑ j' : n, A i j' ^ 2)

/-- Unfolding identity for `Matrix.unitNormalizedRow`. -/
theorem unitNormalizedRow_def {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (i : m) (j : n) :
    A.unitNormalizedRow i j = A i j / Real.sqrt (∑ j' : n, A i j' ^ 2) := by rfl

/-- Sampled `d × n` matrix `Ã` whose `t`-th row is the unit-normalized row `idx t` of `A`. -/
noncomputable def sampledNormalizedRows {m n : Type*} [Fintype n] {d : ℕ}
    (A : Matrix m n ℝ) (idx : Fin d → m) : Matrix (Fin d) n ℝ :=
  Matrix.of fun t j ↦ A.unitNormalizedRow (idx t) j

/-- Unfolding identity for `Matrix.sampledNormalizedRows`. -/
theorem sampledNormalizedRows_def {m n : Type*} [Fintype n] {d : ℕ}
    (A : Matrix m n ℝ) (idx : Fin d → m) :
    A.sampledNormalizedRows idx = Matrix.of fun t j ↦ A.unitNormalizedRow (idx t) j := by rfl

/-- Every nonzero row of `A` produces a unit Euclidean vector under `A.unitNormalizedRow`. -/
theorem norm_unitNormalizedRow_eq_one {m n : Type*} [Fintype n] (A : Matrix m n ℝ) {i : m}
    (hi : 0 < ∑ j : n, A i j ^ 2) :
    ‖WithLp.toLp 2 (A.unitNormalizedRow i)‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 (A.unitNormalizedRow i)‖ ^ 2 = 1 := by
    rw [show ‖WithLp.toLp 2 (A.unitNormalizedRow i)‖ ^ 2 =
        ∑ j : n, (A.unitNormalizedRow i j) ^ 2 by
      simpa [Real.norm_eq_abs, sq_abs] using
        PiLp.norm_sq_eq_of_L2 (fun _ : n ↦ ℝ) (WithLp.toLp 2 (A.unitNormalizedRow i))]
    simp_rw [unitNormalizedRow_def, div_pow]
    rw [← Finset.sum_div, Real.sq_sqrt hi.le]
    exact div_self hi.ne'
  nlinarith [norm_nonneg (WithLp.toLp 2 (A.unitNormalizedRow i))]

/-- Regardless of whether row `i` is zero or nonzero, `‖WithLp.toLp 2 (A.unitNormalizedRow i)‖ ≤ 1`.
-/
theorem norm_unitNormalizedRow_le_one {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (i : m) :
    ‖WithLp.toLp 2 (A.unitNormalizedRow i)‖ ≤ 1 := by
  have hsum_nn : 0 ≤ ∑ j : n, A i j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases hsum_nn.eq_or_lt with h0 | hpos
  · have hz : A.unitNormalizedRow i = 0 := by
      ext j
      rw [unitNormalizedRow_def, ← h0, Real.sqrt_zero]
      simp
    rw [hz]; simp
  · exact (norm_unitNormalizedRow_eq_one A hpos).le

private lemma exp_bounds_svd :
    1 < 2 * Real.exp (-1 / 2) ∧ Real.exp 1 < 4 ∧ 1 / 2 < Real.log 2 ∧ Real.log 2 < 1 := by
  have h_m4 : (3 / 4 : ℝ) ≤ Real.exp (-1 / 4) := by linarith [Real.add_one_le_exp (-1 / 4 : ℝ)]
  have h_half : (9 / 16 : ℝ) ≤ Real.exp (-1 / 2) := by
    have hsq : (3 / 4 : ℝ) ^ 2 ≤ Real.exp (-1 / 4) ^ 2 := pow_le_pow_left₀ (by norm_num) h_m4 2
    rw [← Real.exp_nat_mul] at hsq
    exact (by norm_num : (9 / 16 : ℝ) = (3 / 4) ^ 2).trans_le
      (hsq.trans_eq (by congr 1; ring))
  have h_m1 : (81 / 256 : ℝ) ≤ Real.exp (-1) := by
    have hsq : (9 / 16 : ℝ) ^ 2 ≤ Real.exp (-1 / 2) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) h_half 2
    rw [← Real.exp_nat_mul] at hsq
    exact (by norm_num : (81 / 256 : ℝ) = (9 / 16) ^ 2).trans_le
      (hsq.trans_eq (by congr 1; ring))
  have hexp1_lt4 : Real.exp 1 < 4 := by
    rw [Real.exp_neg] at h_m1
    have hpos := Real.exp_pos 1
    have hinv := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 81 / 256) hpos).mp h_m1
    linarith
  have hexp_half_lt2 : Real.exp (1 / 2) < 2 := by
    have hneg : (-1 / 2 : ℝ) = -(1 / 2) := by ring
    rw [hneg, Real.exp_neg] at h_half
    have hpos := Real.exp_pos (1 / 2)
    have hinv := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 9 / 16) hpos).mp h_half
    linarith
  have hlog2_gt : 1 / 2 < Real.log 2 := by
    have h := Real.log_lt_log (Real.exp_pos (1 / 2)) hexp_half_lt2
    rwa [Real.log_exp] at h
  have hexp1_gt2 : 2 < Real.exp 1 := by
    have h_p2 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have hsq : (3 / 2 : ℝ) ^ 2 ≤ Real.exp (1 / 2) ^ 2 := pow_le_pow_left₀ (by norm_num) h_p2 2
    rw [← Real.exp_nat_mul] at hsq
    linarith [hsq.trans_eq (show Real.exp ((2 : ℕ) * (1 / 2 : ℝ)) = Real.exp 1 by congr 1; ring)]
  have hlog2_lt1 : Real.log 2 < 1 := by
    have h := Real.log_lt_log zero_lt_two hexp1_gt2
    rwa [Real.log_exp] at h
  exact ⟨by linarith, hexp1_lt4, hlog2_gt, hlog2_lt1⟩

private lemma sample_complexity_log_div_le {X : ℝ} (hX : 2 < X) {d : ℕ}
    (hd : (4294967296 : ℝ) * X * Real.log X ≤ (d : ℝ)) :
    2 ≤ d ∧ (67108864 : ℝ) * X * Real.log (d : ℝ) ≤ (d : ℝ) := by
  obtain ⟨_, _, hlog2_gt, hlog2_lt1⟩ := exp_bounds_svd
  have hX_pos : 0 < X := by linarith
  have hlogX_gt : Real.log 2 < Real.log X := Real.log_lt_log zero_lt_two hX
  have hd_gt : (4294967296 : ℝ) < d := by
    have h1 : 1 < X * Real.log X := by nlinarith
    nlinarith
  have hd_ge2 : 2 ≤ d := by
    by_contra hlt
    have hd_le1 : (d : ℝ) ≤ 1 := by exact_mod_cast (show d ≤ 1 by omega)
    linarith
  refine ⟨hd_ge2, ?_⟩
  set B : ℝ := 67108864 * X
  have hB_pos : 0 < B := by positivity
  have hu_pos : (0 : ℝ) < d := by positivity
  have hlog_half (z : ℝ) (hz : 0 < z) : Real.log z ≤ z / 2 := by
    have hsplit : Real.log z = Real.log 2 + Real.log (z / 2) := by
      rw [← Real.log_mul two_ne_zero (div_pos hz zero_lt_two).ne']
      congr 1; ring
    have hsub := Real.log_le_sub_one_of_pos (div_pos hz zero_lt_two)
    linarith
  have hlogB : Real.log B ≤ 27 * Real.log X := by
    have hB_eq : B = (2 : ℝ) ^ (26 : ℕ) * X := by dsimp only [B]; ring
    rw [hB_eq, Real.log_mul (by positivity) hX_pos.ne', Real.log_pow]
    push_cast
    linarith
  have hu_div_B : 64 * Real.log X ≤ (d : ℝ) / B := by
    rw [le_div_iff₀ hB_pos]
    dsimp only [B]
    linarith
  have hlog_d : Real.log (d : ℝ) ≤ (d : ℝ) / B := by
    have hsplit : Real.log (d : ℝ) = Real.log B + Real.log ((d : ℝ) / B) := by
      rw [← Real.log_mul hB_pos.ne' (div_pos hu_pos hB_pos).ne', mul_div_cancel₀ _ hB_pos.ne']
    have h2 := hlog_half ((d : ℝ) / B) (div_pos hu_pos hB_pos)
    linarith
  have hmul := (le_div_iff₀ hB_pos).mp hlog_d
  linarith

private lemma integral_fintype_eval {m E : Type*} [Fintype m] [MeasurableSpace m]
    [MeasurableSingletonClass m] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → m} (hf : Measurable f) (g : m → E) :
    ∫ ω, g (f ω) ∂μ = ∑ i : m, μ.real {ω | f ω = i} • g i := by
  classical
  let ind1 (i : m) : Ω → ℝ := Set.indicator {ω' | f ω' = i} (fun _ ↦ (1 : ℝ))
  let ind (i : m) (ω : Ω) : E := ind1 i ω • g i
  have hpt (ω : Ω) : g (f ω) = ∑ i : m, ind i ω := by
    symm
    rw [Finset.sum_eq_single (f ω)]
    · simp [ind, ind1]
    · intro i _ hne; simp [ind, ind1, Ne.symm hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hms (i : m) : MeasurableSet {ω | f ω = i} := hf (measurableSet_singleton i)
  have hind1_int (i : m) : Integrable (ind1 i) μ :=
    (integrable_const (1 : ℝ)).indicator (hms i)
  have hind_int (i : m) : Integrable (ind i) μ := (hind1_int i).smul_const (g i)
  simp_rw [hpt]
  have hsum : ∫ ω, (∑ i : m, ind i ω) ∂μ = ∑ i : m, ∫ ω, ind i ω ∂μ := by
    induction (Finset.univ : Finset m) using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have hs_int : Integrable (fun ω ↦ ∑ i ∈ s, ind i ω) μ := by
        clear ih ha
        induction s using Finset.induction with
        | empty => simp
        | @insert b t hb iht => simp_rw [Finset.sum_insert hb]; exact (hind_int b).add iht
      rw [integral_add (hind_int a) hs_int, ih]
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [ind]
  rw [integral_smul_const, show ∫ ω, ind1 i ω ∂μ = μ.real {ω | f ω = i} from
    integral_indicator_one (hms i)]

private lemma rowSample_expect_vecMulVec_eq {m n Ω : Type*} [Fintype m]
    [MeasurableSpace m] [MeasurableSingletonClass m] [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Matrix m n ℝ} (hA : A ≠ 0) {f : Ω → m} (hf : Measurable f)
    (hprob : ∀ i, μ.real {ω | f ω = i} = A.rowLengthSqProb i) :
    let u : m → EuclideanSpace ℝ n :=
      fun i ↦ Real.sqrt A.stableRank • WithLp.toLp 2 (A.unitNormalizedRow i)
    ∫ ω, vecMulVec (u (f ω)).ofLp (u (f ω)).ofLp ∂μ = (1 / ‖A‖ ^ 2) • (Aᵀ * A) := by
  intro u
  have hr_pos : 0 < A.stableRank := zero_lt_one.trans_le (A.one_le_stableRank_of_ne_zero hA)
  have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  let g : m → Matrix n n ℝ := fun i ↦ vecMulVec (u i).ofLp (u i).ofLp
  change ∫ ω, g (f ω) ∂μ = _
  rw [integral_fintype_eval hf g]
  simp_rw [hprob]
  refine Matrix.ext fun j₁ j₂ ↦ ?_
  simp only [Matrix.sum_apply, Matrix.smul_apply, g, vecMulVec_apply, smul_eq_mul,
    Matrix.mul_apply, transpose_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set F2 : ℝ := ∑ i' : m, ∑ j : n, A i' j ^ 2
  have hF2_eq : A.stableRank * ‖A‖ ^ 2 = F2 := by
    rw [stableRank_def, div_mul_cancel₀ _ (pow_ne_zero 2 hA_pos.ne')]
  have hF2_pos : 0 < F2 := by rw [← hF2_eq]; positivity
  set si2 : ℝ := ∑ j : n, A i j ^ 2
  have hsi2_nn : 0 ≤ si2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hu_entry (j : n) : (u i).ofLp j = Real.sqrt A.stableRank * A.unitNormalizedRow i j := rfl
  rw [hu_entry j₁, hu_entry j₂, rowLengthSqProb_def]
  change (si2 / F2) * ((Real.sqrt A.stableRank * A.unitNormalizedRow i j₁) *
    (Real.sqrt A.stableRank * A.unitNormalizedRow i j₂)) = 1 / ‖A‖ ^ 2 * (A i j₁ * A i j₂)
  rcases hsi2_nn.eq_or_lt with hsi0 | hsi_pos
  · have hij1 : A i j₁ = 0 := sq_eq_zero_iff.mp (le_antisymm
      ((Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₁)).trans_eq hsi0.symm)
      (sq_nonneg _))
    rw [← hsi0, hij1]; ring
  · have hrow (j : n) : A.unitNormalizedRow i j = A i j / Real.sqrt si2 :=
      A.unitNormalizedRow_def i j
    rw [hrow j₁, hrow j₂]
    have hr_sq : Real.sqrt A.stableRank * Real.sqrt A.stableRank = F2 / ‖A‖ ^ 2 := by
      rw [← sq, Real.sq_sqrt hr_pos.le, stableRank_def]
    calc (si2 / F2) * ((Real.sqrt A.stableRank * (A i j₁ / Real.sqrt si2)) *
          (Real.sqrt A.stableRank * (A i j₂ / Real.sqrt si2)))
        = (si2 / F2) * (Real.sqrt A.stableRank * Real.sqrt A.stableRank) *
            ((A i j₁ * A i j₂) / (Real.sqrt si2 * Real.sqrt si2)) := by ring
      _ = (si2 / F2) * (F2 / ‖A‖ ^ 2) * ((A i j₁ * A i j₂) / si2) := by
            rw [hr_sq, ← sq (Real.sqrt si2), Real.sq_sqrt hsi_pos.le]
      _ = 1 / ‖A‖ ^ 2 * (A i j₁ * A i j₂) := by
            field_simp [hF2_pos.ne', hsi_pos.ne', hA_pos.ne']

private lemma rowSample_exp_tail_le {r ε δ : ℝ} (hr_pos : 0 < r) (hε0 : 0 < ε) (hδ0 : 0 < δ)
    {d : ℕ} (hd2 : 2 ≤ d)
    (hlogd_le : (67108864 : ℝ) * (r / (ε ^ 4 * δ)) * Real.log (d : ℝ) ≤ (d : ℝ)) :
    let t₀ : ℝ := ε ^ 2 / 2
    let a_op : ℝ := 2048 * Real.sqrt r * Real.sqrt (Real.log (d : ℝ) / (d : ℝ))
    2 * Real.exp (-t₀ ^ 2 / (2 * Real.exp 1 * a_op ^ 2)) ≤
      2 * Real.exp (-(1 / 4 : ℝ) / δ) := by
  intro t₀ a_op
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hlogd_nn : 0 ≤ Real.log (d : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ d by omega))
  have ha_pos : 0 < a_op := by
    dsimp only [a_op]
    have h1lt : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
    have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos h1lt
    positivity
  have ha_sq : a_op ^ 2 ≤ ε ^ 4 * δ / 16 := by
    have hsq_eq : a_op ^ 2 = (4194304 : ℝ) * r * (Real.log (d : ℝ) / (d : ℝ)) := by
      dsimp only [a_op]
      rw [mul_pow, mul_pow, Real.sq_sqrt hr_pos.le, Real.sq_sqrt (div_nonneg hlogd_nn hd_pos.le)]
      ring
    rw [hsq_eq, le_div_iff₀ (by norm_num)]
    have h1 : (4194304 : ℝ) * r * (Real.log (d : ℝ) / (d : ℝ)) * 16 =
        ((67108864 : ℝ) * (r / (ε ^ 4 * δ)) * Real.log (d : ℝ) / (d : ℝ)) * (ε ^ 4 * δ) := by
      field_simp [hd_pos.ne', hε0.ne', hδ0.ne']; ring
    rw [h1]
    have hdiv1 : (67108864 : ℝ) * (r / (ε ^ 4 * δ)) * Real.log (d : ℝ) / (d : ℝ) ≤ 1 :=
      (div_le_one hd_pos).mpr hlogd_le
    nlinarith [show 0 < ε ^ 4 * δ by positivity]
  obtain ⟨_, hexp1_lt4, _, _⟩ := exp_bounds_svd
  have hden_le : 2 * Real.exp 1 * a_op ^ 2 ≤ ε ^ 4 * δ / 2 := by
    have h2e : 2 * Real.exp 1 ≤ 8 := by linarith
    nlinarith [sq_nonneg a_op]
  have hden_pos : 0 < 2 * Real.exp 1 * a_op ^ 2 := by positivity
  have hfrac_ge : (1 / 4 : ℝ) / δ ≤ t₀ ^ 2 / (2 * Real.exp 1 * a_op ^ 2) := by
    have hhalf : (1 / 2 : ℝ) / δ ≤ (ε ^ 4 / 4) / (ε ^ 4 * δ / 2) := by
      field_simp [hε0.ne', hδ0.ne']; norm_num
    have hmono : (ε ^ 4 / 4) / (ε ^ 4 * δ / 2) ≤ t₀ ^ 2 / (2 * Real.exp 1 * a_op ^ 2) := by
      have ht_sq : t₀ ^ 2 = ε ^ 4 / 4 := by dsimp only [t₀]; ring
      rw [ht_sq]
      exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    have hq : (1 / 4 : ℝ) / δ ≤ (1 / 2 : ℝ) / δ :=
      div_le_div_of_nonneg_right (by norm_num) hδ0.le
    exact hq.trans (hhalf.trans hmono)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact hfrac_ge

/-- **Length-squared row-sampling low-rank approximation.** For any nonzero matrix
`A : Matrix m n ℝ`, `ε ∈ (0, 1)`, `0 < δ`, and `d ≥ 2^32 (r / (ε^4 δ)) log(r / (ε^4 δ))` with
`r = A.stableRank`, if `idx : Fin d → Ω → m` are independent row indices drawn according to
`A.rowLengthSqProb`, then with probability at least `1 - 2 exp(-(1 / 4) / δ)`, simultaneously for
all `k ≥ 1`, `Ã = A.sampledNormalizedRows (fun t ↦ idx t ω)` satisfies
`(A * Ã.topRightSingularProj k).rank ≤ k`, `ker Ã ≤ ker (Ã.topRightSingularProj k)`, and
`‖A - A * Ã.topRightSingularProj k‖_2 ≤ σ_k(A) + ε ‖A‖_2`. -/
theorem probReal_rowSample_lowRank_approx {m n Ω : Type*} [Fintype m]
    [MeasurableSpace m] [MeasurableSingletonClass m] [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Matrix m n ℝ} (hA : A ≠ 0)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    {d : ℕ} (hd : (4294967296 : ℝ) * (A.stableRank / (ε ^ 4 * δ)) *
      Real.log (A.stableRank / (ε ^ 4 * δ)) ≤ (d : ℝ))
    {idx : Fin d → Ω → m} (hidx_ind : iIndepFun idx μ)
    (hidx_meas : ∀ t, Measurable (idx t))
    (hidx_prob : ∀ t i, μ.real {ω | idx t ω = i} = A.rowLengthSqProb i) :
    1 - 2 * Real.exp (-(1 / 4 : ℝ) / δ) ≤
      μ.real {ω | ∀ k : ℕ, 1 ≤ k →
        let Atilde := A.sampledNormalizedRows (fun t ↦ idx t ω)
        let Pk := Atilde.topRightSingularProj k
        (A * Pk).rank ≤ k ∧
        LinearMap.ker Atilde.toEuclideanLin ≤ LinearMap.ker Pk.toEuclideanLin ∧
        ‖A - A * Pk‖ ≤ (toEuclideanLin A).singularValues k + ε * ‖A‖} := by
  rcases le_or_gt (1 / 2 : ℝ) δ with hδ_big | hδ_small
  · obtain ⟨hexp_gt1, _, _, _⟩ := exp_bounds_svd
    have hexp_mono : Real.exp (-1 / 2) ≤ Real.exp (-(1 / 4 : ℝ) / δ) := by
      refine Real.exp_le_exp.mpr ?_
      rw [neg_div, neg_div, neg_le_neg_iff]
      calc (1 / 4 : ℝ) / δ ≤ (1 / 4) / (1 / 2) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hδ_big
        _ = 1 / 2 := by norm_num
    have hneg : 1 - 2 * Real.exp (-(1 / 4 : ℝ) / δ) < 0 := by linarith
    exact hneg.le.trans MeasureTheory.measureReal_nonneg
  · classical
    set r : ℝ := A.stableRank
    have hr1 : 1 ≤ r := A.one_le_stableRank_of_ne_zero hA
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
    have hX_gt2 : 2 < r / (ε ^ 4 * δ) := by
      rw [lt_div_iff₀ (by positivity)]
      have hprod : ε ^ 4 * δ < 1 * (1 / 2) :=
        mul_lt_mul'' (pow_lt_one₀ hε0.le hε1 (by omega)) hδ_small (by positivity) (by positivity)
      linarith
    obtain ⟨hd2, hlogd_le⟩ := sample_complexity_log_div_le hX_gt2 hd
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    let u : m → EuclideanSpace ℝ n :=
      fun i ↦ Real.sqrt r • WithLp.toLp 2 (A.unitNormalizedRow i)
    have hu_meas : Measurable u := fun s _ ↦ by
      rw [show u ⁻¹' s = ⋃ i ∈ (Finset.univ.filter fun i : m ↦ u i ∈ s), {i} by ext x; simp]
      exact Finset.measurableSet_biUnion _ fun i _ ↦ measurableSet_singleton i
    let Y : Fin d → Ω → EuclideanSpace ℝ n := fun t ω ↦ u (idx t ω)
    have hY_ind : iIndepFun Y μ := hidx_ind.comp (fun _ ↦ u) (fun _ ↦ hu_meas)
    have hY_meas (t : Fin d) : Measurable (Y t) := hu_meas.comp (hidx_meas t)
    have hY_bdd (t : Fin d) : ∀ᵐ ω ∂μ, ‖Y t ω‖ ≤ Real.sqrt r :=
      Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [Y, u]; rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg r)]
        exact mul_le_of_le_one_right (Real.sqrt_nonneg r) (A.norm_unitNormalizedRow_le_one _)
    let E : Matrix n n ℝ := (1 / ‖A‖ ^ 2) • (Aᵀ * A)
    have hE_norm : ‖E‖ ≤ 1 := by
      dsimp only [E]
      rw [norm_smul, Real.norm_of_nonneg (by positivity),
        show ‖Aᵀ * A‖ = ‖A‖ ^ 2 by
          simpa only [conjTranspose_eq_transpose_of_trivial, sq] using
            l2_opNorm_conjTranspose_mul_self A,
        one_div_mul_cancel (pow_ne_zero 2 hA_pos.ne')]
    have hE_eq (t : Fin d) : ∫ ω, vecMulVec (Y t ω).ofLp (Y t ω).ofLp ∂μ = E :=
      rowSample_expect_vecMulVec_eq hA (hidx_meas t) (hidx_prob t)
    set t₀ : ℝ := ε ^ 2 / 2
    have ht₀_lt1 : t₀ < 1 := by
      dsimp only [t₀]; linarith [pow_lt_one₀ hε0.le hε1 two_ne_zero]
    have htail := operator_sampling_probReal_gt_le hd2 (Real.sqrt_pos.mpr hr_pos)
      hY_ind hY_meas hY_bdd hE_eq hE_norm (by positivity) ht₀_lt1
    have hexp_le := rowSample_exp_tail_le hr_pos hε0 hδ0 hd2 hlogd_le
    let Z : Ω → ℝ := fun ω ↦
      ‖(1 / (d : ℝ)) • ∑ t : Fin d, vecMulVec (Y t ω).ofLp (Y t ω).ofLp - E‖
    have hZ_meas : Measurable Z := by
      have hg : Continuous (fun v : EuclideanSpace ℝ n ↦ vecMulVec v.ofLp v.ofLp) := by
        apply continuous_matrix; intro r' c'
        exact ((continuous_apply r').comp (PiLp.continuous_ofLp 2 (fun _ : n ↦ ℝ))).mul
          ((continuous_apply c').comp (PiLp.continuous_ofLp 2 (fun _ : n ↦ ℝ)))
      let instA : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
      have hc : Continuous (fun M : Matrix n n ℝ ↦ ‖(1 / (d : ℝ)) • M - E‖) := by fun_prop
      exact hc.measurable.comp (Finset.measurable_sum _ fun t _ ↦ hg.measurable.comp (hY_meas t))
    let G : Set Ω := {ω | Z ω ≤ t₀}
    have hG_meas : MeasurableSet G := measurableSet_le hZ_meas measurable_const
    have hprob_G : 1 - 2 * Real.exp (-(1 / 4 : ℝ) / δ) ≤ μ.real G := by
      have hc := probReal_compl_eq_one_sub (μ := μ) hG_meas
      rw [show Gᶜ = {ω | t₀ < Z ω} by ext ω; simp [G]] at hc
      linarith [htail.trans hexp_le]
    refine hprob_G.trans (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun ω hω k _ ↦ ?_))
    let Atilde := A.sampledNormalizedRows (fun t ↦ idx t ω)
    let Pk := Atilde.topRightSingularProj k
    refine ⟨A.rank_mul_topRightSingularProj_le Atilde k,
      Atilde.ker_le_ker_topRightSingularProj k, ?_⟩
    set c_scale : ℝ := ‖A‖ * Real.sqrt r / Real.sqrt (d : ℝ)
    have hc_nn : 0 ≤ c_scale := by positivity
    let B : Matrix (Fin d) n ℝ := c_scale • Atilde
    have hgram_B : Bᵀ * B = ‖A‖ ^ 2 • ((1 / (d : ℝ)) •
        ∑ t : Fin d, vecMulVec (Y t ω).ofLp (Y t ω).ofLp) := by
      refine Matrix.ext fun j₁ j₂ ↦ ?_
      simp only [B, transpose_smul, Matrix.smul_apply, Matrix.mul_apply,
        transpose_apply, Atilde, sampledNormalizedRows_def, of_apply, Matrix.sum_apply,
        vecMulVec_apply, smul_eq_mul]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hc2 : c_scale * c_scale = ‖A‖ ^ 2 * (1 / (d : ℝ)) * (Real.sqrt r * Real.sqrt r) := by
        dsimp only [c_scale]
        rw [div_mul_div_comm, ← sq (Real.sqrt (d : ℝ)), Real.sq_sqrt hd_pos.le]; ring
      have hYt (j : n) : (Y t ω).ofLp j = Real.sqrt r * A.unitNormalizedRow (idx t ω) j := rfl
      rw [hYt j₁, hYt j₂]
      linear_combination (A.unitNormalizedRow (idx t ω) j₁ *
        A.unitNormalizedRow (idx t ω) j₂) * hc2
    have herr : ‖Aᵀ * A - Bᵀ * B‖ ≤ t₀ * ‖A‖ ^ 2 := by
      have hdiff : Aᵀ * A - Bᵀ * B = -(‖A‖ ^ 2 •
          ((1 / (d : ℝ)) • ∑ t : Fin d, vecMulVec (Y t ω).ofLp (Y t ω).ofLp - E)) := by
        rw [hgram_B, smul_sub]
        have hE_cancel : ‖A‖ ^ 2 • E = Aᵀ * A := by
          dsimp only [E]; rw [smul_smul, mul_one_div_cancel (pow_ne_zero 2 hA_pos.ne'), one_smul]
        rw [hE_cancel, neg_sub]
      rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (sq_nonneg ‖A‖), mul_comm]
      exact mul_le_mul_of_nonneg_right hω (sq_nonneg ‖A‖)
    have hdk := l2OpNorm_sub_mul_topRightSingularProj_sq_le_smul A Atilde (c := c_scale) hc_nn k
    have hsq_le : ‖A - A * Pk‖ ^ 2 ≤ ((toEuclideanLin A).singularValues k + ε * ‖A‖) ^ 2 := by
      have h2t : 2 * (t₀ * ‖A‖ ^ 2) = (ε * ‖A‖) ^ 2 := by dsimp only [t₀]; ring
      have hcross : 0 ≤ 2 * (toEuclideanLin A).singularValues k * (ε * ‖A‖) := by
        have := (toEuclideanLin A).singularValues_nonneg k; positivity
      nlinarith [mul_le_mul_of_nonneg_left herr zero_le_two]
    have hrhs_nn : 0 ≤ (toEuclideanLin A).singularValues k + ε * ‖A‖ :=
      add_nonneg ((toEuclideanLin A).singularValues_nonneg k) (by positivity)
    nlinarith [norm_nonneg (A - A * Pk)]

/-- Concrete non-vacuity witness on nontrivial `Matrix (Fin 2) (Fin 2) ℝ` verifying
`stableRank = 2`, exact length-squared row-sampling realization, and
`probReal_rowSample_lowRank_approx`. -/
theorem exists_rowSample_lowRank_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (d : ℕ) (μ : Measure (Fin d → Fin 2))
      (idx : Fin d → (Fin d → Fin 2) → Fin 2),
      Nontrivial (Matrix (Fin 2) (Fin 2) ℝ) ∧
      IsProbabilityMeasure μ ∧
      A ≠ 0 ∧
      A.stableRank = 2 ∧
      iIndepFun idx μ ∧
      (∀ t i, μ.real {ω | idx t ω = i} = A.rowLengthSqProb i) ∧
      1 - 2 * Real.exp (-(1 / 4 : ℝ) / (1 / 16 : ℝ)) ≤
        μ.real {ω | ∀ k : ℕ, 1 ≤ k →
          let Atilde := A.sampledNormalizedRows (fun t ↦ idx t ω)
          let Pk := Atilde.topRightSingularProj k
          (A * Pk).rank ≤ k ∧
          LinearMap.ker Atilde.toEuclideanLin ≤ LinearMap.ker Pk.toEuclideanLin ∧
          ‖A - A * Pk‖ ≤ (toEuclideanLin A).singularValues k + (1 / 2 : ℝ) * ‖A‖} := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hA_ne : A ≠ 0 := by
    intro h0
    have : (1 : ℝ) = 0 := by simpa [A] using congr_fun (congr_fun h0 0) 0
    norm_num at this
  have hA_norm : ‖A‖ = 1 := by
    apply le_antisymm l2_opNorm_one_le
    have h1 := (PosDef.one (n := Fin 2) (R := ℝ)).posSemidef.lambdaMax_eq_norm
    rw [lambdaMax_one] at h1
    linarith
  have hsr : A.stableRank = 2 := by
    rw [A.stableRank_def, hA_norm, one_pow, div_one, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    norm_num [A]
  have hprob_half (i : Fin 2) : A.rowLengthSqProb i = 1 / 2 := by
    rw [A.rowLengthSqProb_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> norm_num [A]
  set X : ℝ := A.stableRank / ((1 / 2 : ℝ) ^ 4 * (1 / 16 : ℝ))
  let d : ℕ := ⌈(4294967296 : ℝ) * X * Real.log X⌉₊ + 1
  have hd_ge : (4294967296 : ℝ) * X * Real.log X ≤ (d : ℝ) := by
    dsimp only [d]
    push_cast
    linarith [Nat.le_ceil ((4294967296 : ℝ) * X * Real.log X)]
  let ν0 : Measure (Fin 2) :=
    ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac 0 +
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac 1
  have hν0_prob : IsProbabilityMeasure ν0 := by
    refine ⟨?_⟩
    simp only [ν0, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  let μ : Measure (Fin d → Fin 2) := Measure.pi fun _ ↦ ν0
  let idx : Fin d → (Fin d → Fin 2) → Fin 2 := fun t ω ↦ ω t
  have hidx_ind : iIndepFun idx μ := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hidx_meas (t : Fin d) : Measurable (idx t) := measurable_pi_apply t
  have hidx_prob (t : Fin d) (i : Fin 2) : μ.real {ω | idx t ω = i} = A.rowLengthSqProb i := by
    rw [hprob_half i]
    have hmp := measurePreserving_eval (fun _ : Fin d ↦ ν0) t
    let S : Set (Fin 2) := {i}
    have hpre : {ω : Fin d → Fin 2 | idx t ω = i} = (Function.eval t) ⁻¹' S := rfl
    have hms := MeasurableSet.nullMeasurableSet (μ := ν0) (measurableSet_singleton i)
    rw [hpre, Measure.real_def]
    dsimp only [μ, S]
    rw [hmp.measure_preimage hms]
    simp only [ν0, add_apply, smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton i), Set.indicator_apply,
      Set.mem_singleton_iff, Pi.one_apply, smul_eq_mul]
    fin_cases i <;> simp
  have hmain := probReal_rowSample_lowRank_approx hA_ne (ε := 1 / 2) (δ := 1 / 16)
    (by norm_num) (by norm_num) (by norm_num) hd_ge hidx_ind hidx_meas hidx_prob
  exact ⟨A, d, μ, idx, inferInstance, inferInstance, hA_ne, hsr, hidx_ind, hidx_prob, hmain⟩

end RowSamplingSVD

end Matrix

end
