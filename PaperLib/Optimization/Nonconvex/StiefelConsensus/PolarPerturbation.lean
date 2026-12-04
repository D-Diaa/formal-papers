module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Analysis.Matrix.StiefelTangent
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Topology.Order.LocalExtr

import PaperLib.Analysis.Matrix.StiefelCanonicalGrad

/-!
# Polar Retraction Nonexpansiveness, Li's Polar Perturbation Bound, and Extrinsic Smoothness

This module develops global nonexpansiveness of the polar retraction toward arbitrary Stiefel
matrices, R.-C. Li's Frobenius perturbation bound for the polar factor under uniform singular-value
lower bounds, and extrinsic first-order optimality and Lipschitz-smoothness inequalities for the
Euclidean Stiefel tangent projection `Matrix.stiefelTangentProj` inside `namespace Matrix`.

## Main declarations

* Global polar retraction nonexpansiveness:
  `Matrix.norm_stiefelPolarFactor_add_sub_sq_add_le`,
  `Matrix.norm_stiefelPolarFactor_add_sub_stiefel_le`.
* R.-C. Li's polar factor perturbation bound:
  `Matrix.norm_stiefelPolarFactor_sub_le`.
* Extrinsic Stiefel optimality and smoothness inequalities:
  `Matrix.stiefelTangentProj_sub_eq`,
  `Matrix.stiefelTangentProj_eq_zero_of_isLocalMinOn`,
  `Matrix.abs_inner_stiefelTangentProj_sub_inner_le`,
  `Matrix.abs_sub_add_inner_stiefelTangentProj_le`,
  `Matrix.norm_stiefelTangentProj_grad_sub_le`,
  `Matrix.norm_sub_stiefelTangentProj_le_of_mem`,
  `Matrix.spectralNorm_stiefelTangentProj_le`,
  `Matrix.spectralNorm_stiefelTangentProj_le_two_mul`.
* Concrete witnesses:
  `Matrix.stiefelPolar_nonexpansive_witness_fin2_fin1`,
  `Matrix.stiefelPolarFactor_sub_sharp_witness_fin2_fin2`,
  `Matrix.stiefelPolarFactor_sub_sharp_witness_fin2_fin1`,
  `Matrix.extrinsic_grad_opt_witness_fin2_fin1`.
-/

@[expose] public section

open scoped Matrix.Norms.Frobenius RealInnerProductSpace

namespace Matrix

open WithLp

/-! ### Private Frobenius and thin-SVD helpers -/

section PrivateHelpers

private lemma real_frobenius_inner_eq_trace {d r : Type*} [Fintype d] [Fintype r]
    (A B : Matrix d r ℝ) : ⟪A, B⟫ = (Aᵀ * B).trace := by
  simpa [conjTranspose_eq_transpose_of_trivial] using
    frobenius_inner_eq_trace_conjTranspose_mul A B

private lemma frobenius_norm_sq_eq_sum_sq {d r : Type*} [Fintype d] [Fintype r]
    (A : Matrix d r ℝ) : ‖A‖ ^ 2 = ∑ i : d, ∑ j : r, (A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sq _).symm

private lemma frobenius_norm_sq_diagonal {k : Type*} [Fintype k] [DecidableEq k] (σ : k → ℝ) :
    ‖Matrix.diagonal σ‖ ^ 2 = ∑ j : k, (σ j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, real_frobenius_inner_eq_trace, diagonal_transpose,
    diagonal_mul_diagonal, trace_diagonal]
  exact Finset.sum_congr rfl fun j _ ↦ (sq (σ j)).symm

private lemma toEuclideanLin_mul {l m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private lemma inner_toEuclideanLin_left {l m : Type*} [Fintype l] [DecidableEq l] [Fintype m]
    [DecidableEq m] (A : Matrix l m ℝ) (x : EuclideanSpace ℝ m) (y : EuclideanSpace ℝ l) :
    ⟪A.toEuclideanLin x, y⟫ = ⟪x, Aᵀ.toEuclideanLin y⟫ := by
  have hconj : Aᵀ = Aᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private lemma isOrthonormalCols_transpose_of_mul_transpose_eq_one {r k : Type*} [Fintype k]
    [DecidableEq r] {V : Matrix r k ℝ} (hVVt : V * Vᵀ = 1) : Vᵀ.IsOrthonormalCols := by
  rw [isOrthonormalCols_iff, transpose_transpose, hVVt]

private lemma mul_transpose_mem_stiefelMatrixSet {d r k : Type*} [Fintype d] [Fintype k]
    [DecidableEq r] [DecidableEq k] {U : Matrix d k ℝ} {V : Matrix r k ℝ}
    (hU : U.IsOrthonormalCols) (hVVt : V * Vᵀ = 1) : U * Vᵀ ∈ stiefelMatrixSet d r := by
  rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff, transpose_mul, transpose_transpose,
    Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, isOrthonormalCols_iff.mp hU, Matrix.one_mul, hVVt]

private lemma norm_toLp_col_eq_one {d k : Type*} [Fintype d] [DecidableEq k] {U : Matrix d k ℝ}
    (hU : U.IsOrthonormalCols) (j : k) : ‖(toLp 2 (U.col j) : EuclideanSpace ℝ d)‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, one_pow]
  simpa [Matrix.mul_apply, sq] using congr_fun (congr_fun (isOrthonormalCols_iff.mp hU) j) j

private lemma trace_transpose_mul_of_thinSVD {d r k : Type*} [Fintype d] [Fintype r] [Fintype k]
    [DecidableEq k] {A B : Matrix d r ℝ} {U : Matrix d k ℝ} {V : Matrix r k ℝ} {σ : k → ℝ}
    (hA : A = U * Matrix.diagonal σ * Vᵀ) :
    Matrix.trace (Bᵀ * A) =
      ∑ j : k, σ j * ⟪(toLp 2 (B *ᵥ V.col j) : EuclideanSpace ℝ d),
        (toLp 2 (U.col j) : EuclideanSpace ℝ d)⟫ := by
  rw [hA, ← Matrix.mul_assoc Bᵀ, ← Matrix.mul_assoc Bᵀ,
    Matrix.trace_mul_comm (Bᵀ * U * diagonal σ) Vᵀ]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  calc ∑ l : r, V l j * ∑ x : k, (∑ i : d, B i l * U i x) * diagonal σ x j
      = ∑ l : r, V l j * ((∑ i : d, B i l * U i j) * σ j) :=
        Finset.sum_congr rfl fun l _ ↦ congrArg (V l j * ·) (by
          simpa [Matrix.mul_apply] using
            show ((Bᵀ * U) * diagonal σ) l j = (∑ i : d, B i l * U i j) * σ j by
              rw [Matrix.mul_diagonal]; simp [Matrix.mul_apply])
    _ = ∑ i : d, σ j * (U.col j i * (B *ᵥ V.col j) i) := by
        simp_rw [Matrix.mulVec, dotProduct, Matrix.col_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma spectralNorm_transpose_mul_le_of_mem {d r : Type*} [Fintype d] [Fintype r]
    [DecidableEq r] {X : Matrix d r ℝ} (hX : X ∈ stiefelMatrixSet d r)
    (G : Matrix d r ℝ) : spectralNorm (Xᵀ * G) ≤ spectralNorm G := by
  classical
  calc spectralNorm (Xᵀ * G) ≤ spectralNorm Xᵀ * spectralNorm G := spectralNorm_mul_le Xᵀ G
    _ = spectralNorm X * spectralNorm G := by rw [spectralNorm_transpose]
    _ ≤ 1 * spectralNorm G := mul_le_mul_of_nonneg_right
        (mem_stiefelMatrixSet_iff.mp hX).spectralNorm_le_one (spectralNorm_nonneg G)
    _ = spectralNorm G := one_mul _

end PrivateHelpers

/-! ### 1. Global polar retraction nonexpansiveness toward any Stiefel matrix -/

section PolarNonexpansiveness

/-- **Global polar retraction nonexpansiveness (squared Pythagorean refinement)**: for any
`Z, Y ∈ stiefelMatrixSet d r` and tangent vector `D ∈ stiefelTangentSubspace Z`,
`‖stiefelPolarFactor (Z + D) - Y‖ ^ 2 + ‖stiefelPolarFactor (Z + D) - (Z + D)‖ ^ 2 ≤`
`‖Z + D - Y‖ ^ 2`. -/
theorem norm_stiefelPolarFactor_add_sub_sq_add_le {d r : Type*} [Fintype d] [Fintype r]
    [DecidableEq r] {Z Y D : Matrix d r ℝ} (hZ : Z ∈ stiefelMatrixSet d r)
    (hY : Y ∈ stiefelMatrixSet d r) (hD : D ∈ stiefelTangentSubspace Z) :
    ‖stiefelPolarFactor (Z + D) - Y‖ ^ 2 + ‖stiefelPolarFactor (Z + D) - (Z + D)‖ ^ 2 ≤
      ‖Z + D - Y‖ ^ 2 := by
  obtain ⟨U, V, hU, hV, hVVt, hSVD, _⟩ :=
    exists_thinSVD_of_card_le (mem_stiefelMatrixSet_iff.mp hZ).card_le (Z + D)
  let σ : Fin (Fintype.card r) → ℝ := fun k ↦ (Z + D).toEuclideanLin.singularValues k
  have hσ1 : ∀ k, 1 ≤ σ k := one_le_singularValue_add_of_mem_stiefelTangentSubspace hZ hD
  have hUV_eq : stiefelPolarFactor (Z + D) = U * Vᵀ := by
    have hmem := mul_transpose_mem_metricProjSet_stiefelMatrixSet hU hV hVVt
      (fun k ↦ by linarith [hσ1 k]) hSVD
    rw [metricProjSet_stiefelMatrixSet_add_eq_singleton hZ hD, Set.mem_singleton_iff] at hmem
    exact hmem.symm
  have hUV_mem : U * Vᵀ ∈ stiefelMatrixSet d r := mul_transpose_mem_stiefelMatrixSet hU hVVt
  have hUV_svd : U * Vᵀ = U * Matrix.diagonal (fun _ ↦ (1 : ℝ)) * Vᵀ := by
    rw [diagonal_one, Matrix.mul_one]
  let c : Fin (Fintype.card r) → ℝ := fun k ↦
    ⟪(toLp 2 (Y *ᵥ V.col k) : EuclideanSpace ℝ d), (toLp 2 (U.col k) : EuclideanSpace ℝ d)⟫
  have hc_le : ∀ k, c k ≤ 1 := fun k ↦ (real_inner_le_norm _ _).trans_eq <| by
    have hlin : (toLp 2 (Y *ᵥ V.col k) : EuclideanSpace ℝ d) =
        Y.toEuclideanLin (toLp 2 (V.col k)) := rfl
    rw [hlin, (mem_stiefelMatrixSet_iff.mp hY).norm_toEuclideanLin, norm_toLp_col_eq_one hV k,
      norm_toLp_col_eq_one hU k, mul_one]
  have hnorm_ZD : ‖Z + D‖ ^ 2 = ∑ k : Fin (Fintype.card r), (σ k) ^ 2 := by
    rw [hSVD, Matrix.mul_assoc, hU.frobenius_norm_mul_left_eq,
      hV.frobenius_norm_mul_transpose_right, frobenius_norm_sq_diagonal]
  have hnorm_UV : ‖U * Vᵀ‖ ^ 2 = ∑ _k : Fin (Fintype.card r), (1 : ℝ) := by
    rw [frobenius_norm_sq_of_mem_unitColNormSet
      (stiefelMatrixSet_subset_unitColNormSet d r hUV_mem)]
    simp
  have hdiff_sq : ‖stiefelPolarFactor (Z + D) - (Z + D)‖ ^ 2 =
      ∑ k : Fin (Fintype.card r), (σ k - 1) ^ 2 := by
    have hdiag : (1 : Matrix (Fin (Fintype.card r)) _ ℝ) - Matrix.diagonal σ =
        Matrix.diagonal (fun k ↦ 1 - σ k) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    have hdiff_eq : stiefelPolarFactor (Z + D) - (Z + D) =
        U * (Matrix.diagonal (fun k ↦ 1 - σ k) * Vᵀ) := by
      calc stiefelPolarFactor (Z + D) - (Z + D)
          = U * ((1 : Matrix _ _ ℝ) * Vᵀ) - U * (Matrix.diagonal σ * Vᵀ) := by
              rw [hUV_eq, hSVD, Matrix.one_mul, Matrix.mul_assoc]
        _ = U * ((1 - Matrix.diagonal σ) * Vᵀ) := by rw [← Matrix.mul_sub, ← Matrix.sub_mul]
        _ = U * (Matrix.diagonal (fun k ↦ 1 - σ k) * Vᵀ) := by rw [hdiag]
    rw [hdiff_eq, hU.frobenius_norm_mul_left_eq, hV.frobenius_norm_mul_transpose_right,
      frobenius_norm_sq_diagonal]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hgap : ‖Z + D - Y‖ ^ 2 - ‖stiefelPolarFactor (Z + D) - Y‖ ^ 2 =
      ∑ k : Fin (Fintype.card r), ((σ k - 1) ^ 2 + 2 * (σ k - 1) * (1 - c k)) := by
    rw [frobenius_dist_sq_eq_of_stiefelMatrixSet (Z + D) hY, hnorm_ZD,
      trace_transpose_mul_of_thinSVD hSVD, hUV_eq,
      frobenius_dist_sq_eq_of_stiefelMatrixSet (U * Vᵀ) hY, hnorm_UV,
      trace_transpose_mul_of_thinSVD hUV_svd]
    simp only [one_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hle : ‖stiefelPolarFactor (Z + D) - (Z + D)‖ ^ 2 ≤
      ‖Z + D - Y‖ ^ 2 - ‖stiefelPolarFactor (Z + D) - Y‖ ^ 2 := by
    rw [hdiff_sq, hgap]
    exact Finset.sum_le_sum fun k _ ↦ by
      nlinarith [mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr (hσ1 k)))
        (sub_nonneg.mpr (hc_le k))]
  linarith

/-- **Global polar retraction nonexpansiveness**: for any `Z, Y ∈ stiefelMatrixSet d r` and
tangent vector `D ∈ stiefelTangentSubspace Z`,
`‖stiefelPolarFactor (Z + D) - Y‖ ≤ ‖Z + D - Y‖`. -/
theorem norm_stiefelPolarFactor_add_sub_stiefel_le {d r : Type*} [Fintype d] [Fintype r]
    [DecidableEq r] {Z Y D : Matrix d r ℝ} (hZ : Z ∈ stiefelMatrixSet d r)
    (hY : Y ∈ stiefelMatrixSet d r) (hD : D ∈ stiefelTangentSubspace Z) :
    ‖stiefelPolarFactor (Z + D) - Y‖ ≤ ‖Z + D - Y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  linarith [norm_stiefelPolarFactor_add_sub_sq_add_le hZ hY hD,
    sq_nonneg ‖stiefelPolarFactor (Z + D) - (Z + D)‖]

end PolarNonexpansiveness

/-! ### 2. R.-C. Li's unitary polar factor perturbation bound -/

section PolarPerturbation

private lemma rank_eq_card_of_pos_singularValues {d r : Type*} [Fintype d] [Fintype r]
    [DecidableEq r] {A : Matrix d r ℝ}
    (hpos : ∀ k : Fin (Fintype.card r), 0 < A.toEuclideanLin.singularValues k) :
    A.rank = Fintype.card r := by
  refine le_antisymm A.rank_le_card_width ?_
  by_contra hlt
  have h0 := hpos ⟨A.rank, lt_of_not_ge hlt⟩
  rw [LinearMap.singularValues_pos_iff_lt_finrank_range,
    ← A.rank_eq_finrank_range_toEuclideanLin] at h0
  exact (lt_irrefl A.rank) h0

private lemma polar_factorization_of_singularValues_ge {d r : Type*} [Fintype d] [Fintype r]
    [DecidableEq r] (hcard : Fintype.card r ≤ Fintype.card d) {A : Matrix d r ℝ} {c : ℝ}
    (hc : 0 < c) (hσ : ∀ k : Fin (Fintype.card r), c ≤ A.toEuclideanLin.singularValues k) :
    ∃ (V : Matrix r (Fin (Fintype.card r)) ℝ) (σ : Fin (Fintype.card r) → ℝ),
      V.IsOrthonormalCols ∧ V * Vᵀ = 1 ∧ (∀ k, c ≤ σ k) ∧
        stiefelPolarFactor A ∈ stiefelMatrixSet d r ∧
        A = stiefelPolarFactor A * (V * Matrix.diagonal σ * Vᵀ) := by
  obtain ⟨U, V, hU, hV, hVVt, hSVD, _⟩ := exists_thinSVD_of_card_le hcard A
  let σ : Fin (Fintype.card r) → ℝ := fun k ↦ A.toEuclideanLin.singularValues k
  have hrank : A.rank = Fintype.card r :=
    rank_eq_card_of_pos_singularValues fun k ↦ lt_of_lt_of_le hc (hσ k)
  have hPF : stiefelPolarFactor A = U * Vᵀ := by
    have hmem := mul_transpose_mem_metricProjSet_stiefelMatrixSet hU hV hVVt
      (fun k ↦ (lt_of_lt_of_le hc (hσ k)).le) hSVD
    rw [metricProjSet_stiefelMatrixSet_eq_singleton_polarFactor hrank,
      Set.mem_singleton_iff, ← stiefelPolarFactor_def] at hmem
    exact hmem.symm
  have hA_eq : A = stiefelPolarFactor A * (V * Matrix.diagonal σ * Vᵀ) := by
    rw [hPF, hSVD]
    calc U * Matrix.diagonal σ * Vᵀ
        = U * ((Vᵀ * V) * Matrix.diagonal σ) * Vᵀ := by
          rw [isOrthonormalCols_iff.mp hV, Matrix.one_mul]
      _ = (U * Vᵀ) * (V * Matrix.diagonal σ * Vᵀ) := by simp only [Matrix.mul_assoc]
  exact ⟨V, σ, hV, hVVt, hσ, hPF ▸ mul_transpose_mem_stiefelMatrixSet hU hVVt, hA_eq⟩

private lemma mul_le_norm_mul_symm_svd {d r k : Type*} [Fintype d] [Fintype r] [Fintype k]
    [DecidableEq r] [DecidableEq k] {M : Matrix d r ℝ} {V : Matrix r k ℝ} {σ : k → ℝ} {c : ℝ}
    (hV : V.IsOrthonormalCols) (hVVt : V * Vᵀ = 1) (hc : 0 ≤ c) (hσ : ∀ j, c ≤ σ j) :
    c * ‖M‖ ≤ ‖M * (V * Matrix.diagonal σ * Vᵀ)‖ := by
  have hVT : Vᵀ.IsOrthonormalCols := isOrthonormalCols_transpose_of_mul_transpose_eq_one hVVt
  have hMV : ‖M * V‖ = ‖M‖ := by
    simpa only [transpose_transpose] using hVT.frobenius_norm_mul_transpose_right M
  rw [show M * (V * Matrix.diagonal σ * Vᵀ) = ((M * V) * Matrix.diagonal σ) * Vᵀ by
      simp only [Matrix.mul_assoc], hV.frobenius_norm_mul_transpose_right, ← hMV]
  refine (sq_le_sq₀ (mul_nonneg hc (norm_nonneg _)) (norm_nonneg _)).mp ?_
  rw [mul_pow, frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [mul_diagonal]
  have hsq : c ^ 2 ≤ (σ j) ^ 2 := by nlinarith [hσ j]
  nlinarith [sq_nonneg ((M * V) i j)]

private lemma add_le_norm_sylvester_svd {r k : Type*} [Fintype r] [Fintype k] [DecidableEq r]
    [DecidableEq k] {V_A V_B : Matrix r k ℝ} {σ_A σ_B : k → ℝ} {α β : ℝ}
    (hVA : V_A.IsOrthonormalCols) (hVAt : V_A * V_Aᵀ = 1) (hVB : V_B.IsOrthonormalCols)
    (hVBt : V_B * V_Bᵀ = 1) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hσA : ∀ i, α ≤ σ_A i)
    (hσB : ∀ j, β ≤ σ_B j) (X : Matrix r r ℝ) :
    (α + β) * ‖X‖ ≤
      ‖(V_A * Matrix.diagonal σ_A * V_Aᵀ) * X + X * (V_B * Matrix.diagonal σ_B * V_Bᵀ)‖ := by
  have hVAT : V_Aᵀ.IsOrthonormalCols := isOrthonormalCols_transpose_of_mul_transpose_eq_one hVAt
  have hVBT : V_Bᵀ.IsOrthonormalCols := isOrthonormalCols_transpose_of_mul_transpose_eq_one hVBt
  let S := (V_A * Matrix.diagonal σ_A * V_Aᵀ) * X + X * (V_B * Matrix.diagonal σ_B * V_Bᵀ)
  let X' : Matrix k k ℝ := V_Aᵀ * X * V_B
  have hconj_norm : ∀ M : Matrix r r ℝ, ‖V_Aᵀ * M * V_B‖ = ‖M‖ := fun M ↦ by
    have hright : ‖(V_Aᵀ * M) * V_B‖ = ‖V_Aᵀ * M‖ := by
      simpa only [transpose_transpose] using hVBT.frobenius_norm_mul_transpose_right (V_Aᵀ * M)
    rw [show V_Aᵀ * M * V_B = (V_Aᵀ * M) * V_B from rfl, hright, hVAT.frobenius_norm_mul_left_eq]
  have hsyl : V_Aᵀ * S * V_B = Matrix.diagonal σ_A * X' + X' * Matrix.diagonal σ_B := by
    dsimp only [S]
    rw [Matrix.mul_add, Matrix.add_mul]
    have h1 : V_Aᵀ * ((V_A * Matrix.diagonal σ_A * V_Aᵀ) * X) * V_B =
        Matrix.diagonal σ_A * X' := by
      calc V_Aᵀ * ((V_A * Matrix.diagonal σ_A * V_Aᵀ) * X) * V_B
          = ((V_Aᵀ * V_A) * Matrix.diagonal σ_A) * (V_Aᵀ * X * V_B) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal σ_A * X' := by rw [isOrthonormalCols_iff.mp hVA, Matrix.one_mul]
    have h2 : V_Aᵀ * (X * (V_B * Matrix.diagonal σ_B * V_Bᵀ)) * V_B =
        X' * Matrix.diagonal σ_B := by
      calc V_Aᵀ * (X * (V_B * Matrix.diagonal σ_B * V_Bᵀ)) * V_B
          = (V_Aᵀ * X * V_B) * (Matrix.diagonal σ_B * (V_Bᵀ * V_B)) := by
            simp only [Matrix.mul_assoc]
        _ = X' * Matrix.diagonal σ_B := by rw [isOrthonormalCols_iff.mp hVB, Matrix.mul_one]
    rw [h1, h2]
  rw [← hconj_norm X, ← hconj_norm S, hsyl]
  refine (sq_le_sq₀ (mul_nonneg (add_nonneg hα hβ) (norm_nonneg _)) (norm_nonneg _)).mp ?_
  rw [mul_pow, frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Matrix.add_apply, diagonal_mul, mul_diagonal]
  have hsq : (α + β) ^ 2 ≤ (σ_A i + σ_B j) ^ 2 := by nlinarith [hσA i, hσB j]
  have hid : (σ_A i * X' i j + X' i j * σ_B j) ^ 2 = (σ_A i + σ_B j) ^ 2 * (X' i j) ^ 2 := by
    ring
  rw [hid]
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- **R.-C. Li's unitary polar factor perturbation bound**: if `Fintype.card r ≤ Fintype.card d`
and every singular value of `A` (respectively `B`) is at least `α > 0` (respectively `β > 0`),
then `‖stiefelPolarFactor A - stiefelPolarFactor B‖ ≤ (2 / (α + β)) * ‖A - B‖`. -/
theorem norm_stiefelPolarFactor_sub_le {d r : Type*} [Fintype d] [Fintype r] [DecidableEq r]
    {A B : Matrix d r ℝ} {α β : ℝ} (hcard : Fintype.card r ≤ Fintype.card d)
    (hα : 0 < α) (hβ : 0 < β)
    (hσA : ∀ k : Fin (Fintype.card r), α ≤ A.toEuclideanLin.singularValues k)
    (hσB : ∀ k : Fin (Fintype.card r), β ≤ B.toEuclideanLin.singularValues k) :
    ‖stiefelPolarFactor A - stiefelPolarFactor B‖ ≤ (2 / (α + β)) * ‖A - B‖ := by
  classical
  obtain ⟨V_A, σ_A, hVA, hVAt, hσA', hQA_mem, hA_eq⟩ :=
    polar_factorization_of_singularValues_ge hcard hα hσA
  obtain ⟨V_B, σ_B, hVB, hVBt, hσB', hQB_mem, hB_eq⟩ :=
    polar_factorization_of_singularValues_ge hcard hβ hσB
  set Q_A : Matrix d r ℝ := stiefelPolarFactor A
  set Q_B : Matrix d r ℝ := stiefelPolarFactor B
  set H_A : Matrix r r ℝ := V_A * Matrix.diagonal σ_A * V_Aᵀ
  set H_B : Matrix r r ℝ := V_B * Matrix.diagonal σ_B * V_Bᵀ
  have hQAtQA : Q_Aᵀ * Q_A = 1 := isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hQA_mem)
  have hQBtQB : Q_Bᵀ * Q_B = 1 := isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hQB_mem)
  have hHA_symm : H_Aᵀ = H_A := by simp [H_A, transpose_mul, Matrix.mul_assoc]
  have hHB_symm : H_Bᵀ = H_B := by simp [H_B, transpose_mul, Matrix.mul_assoc]
  set R : Matrix r r ℝ := Q_Aᵀ * Q_B
  have hcompl_A : ((1 : Matrix d d ℝ) - Q_A * Q_Aᵀ) * Q_A = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hQAtQA, Matrix.mul_one, sub_self]
  have hcompl_B : ((1 : Matrix d d ℝ) - Q_B * Q_Bᵀ) * Q_B = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hQBtQB, Matrix.mul_one, sub_self]
  have hs_eq : ‖((1 : Matrix d d ℝ) - Q_A * Q_Aᵀ) * Q_B‖ =
      ‖((1 : Matrix d d ℝ) - Q_B * Q_Bᵀ) * Q_A‖ := by
    have h1 := norm_sq_eq_norm_complProj_mul_sq_add_norm_transpose_mul_sq hQA_mem Q_B
    have h2 := norm_sq_eq_norm_complProj_mul_sq_add_norm_transpose_mul_sq hQB_mem Q_A
    have hnormQ : ‖Q_B‖ ^ 2 = ‖Q_A‖ ^ 2 := by
      rw [frobenius_norm_sq_of_mem_stiefelMatrixSet hQB_mem,
        frobenius_norm_sq_of_mem_stiefelMatrixSet hQA_mem]
    have hnormR : ‖Q_Bᵀ * Q_A‖ = ‖Q_Aᵀ * Q_B‖ := by
      rw [← Matrix.frobenius_norm_transpose (Q_Bᵀ * Q_A), transpose_mul, transpose_transpose]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [hnormR] at h2; linarith
  set s : ℝ := ‖((1 : Matrix d d ℝ) - Q_A * Q_Aᵀ) * Q_B‖
  have hQ_sq : ‖Q_A - Q_B‖ ^ 2 = ‖1 - R‖ ^ 2 + s ^ 2 := by
    have hpyth := norm_sq_eq_norm_complProj_mul_sq_add_norm_transpose_mul_sq hQA_mem (Q_A - Q_B)
    rw [Matrix.mul_sub, hcompl_A, zero_sub, norm_neg, Matrix.mul_sub, hQAtQA] at hpyth
    linarith
  set u₁ : ℝ := ‖H_A - R * H_B‖
  set v₁ : ℝ := ‖((1 : Matrix d d ℝ) - Q_A * Q_Aᵀ) * Q_B * H_B‖
  set u₂ : ℝ := ‖H_A * R - H_B‖
  set v₂ : ℝ := ‖((1 : Matrix d d ℝ) - Q_B * Q_Bᵀ) * Q_A * H_A‖
  have hAB_1 : ‖A - B‖ ^ 2 = u₁ ^ 2 + v₁ ^ 2 := by
    have hpyth := norm_sq_eq_norm_complProj_mul_sq_add_norm_transpose_mul_sq hQA_mem (A - B)
    have hc : ((1 : Matrix d d ℝ) - Q_A * Q_Aᵀ) * (A - B) =
        -(((1 : Matrix d d ℝ) - Q_A * Q_Aᵀ) * Q_B * H_B) := by
      rw [hA_eq, hB_eq, Matrix.mul_sub, ← Matrix.mul_assoc _ Q_A H_A, hcompl_A, Matrix.zero_mul,
        zero_sub, ← Matrix.mul_assoc]
    have ht : Q_Aᵀ * (A - B) = H_A - R * H_B := by
      rw [hA_eq, hB_eq, Matrix.mul_sub, ← Matrix.mul_assoc Q_Aᵀ Q_A H_A, hQAtQA, Matrix.one_mul,
        ← Matrix.mul_assoc Q_Aᵀ Q_B H_B]
    rw [hc, norm_neg, ht] at hpyth; linarith
  have hAB_2 : ‖A - B‖ ^ 2 = u₂ ^ 2 + v₂ ^ 2 := by
    have hpyth := norm_sq_eq_norm_complProj_mul_sq_add_norm_transpose_mul_sq hQB_mem (A - B)
    have hc : ((1 : Matrix d d ℝ) - Q_B * Q_Bᵀ) * (A - B) =
        ((1 : Matrix d d ℝ) - Q_B * Q_Bᵀ) * Q_A * H_A := by
      rw [hA_eq, hB_eq, Matrix.mul_sub, ← Matrix.mul_assoc _ Q_B H_B, hcompl_B, Matrix.zero_mul,
        sub_zero, ← Matrix.mul_assoc]
    have ht : ‖Q_Bᵀ * (A - B)‖ = u₂ := by
      have hqb : Q_Bᵀ * (A - B) = (H_A * R - H_B)ᵀ := by
        rw [hA_eq, hB_eq, Matrix.mul_sub, ← Matrix.mul_assoc Q_Bᵀ Q_B H_B, hQBtQB, Matrix.one_mul,
          ← Matrix.mul_assoc Q_Bᵀ Q_A H_A, transpose_sub, transpose_mul, hHA_symm, hHB_symm,
          transpose_mul, transpose_transpose]
      rw [hqb, Matrix.frobenius_norm_transpose]
    rw [hc, ht] at hpyth; linarith
  have hv₁ : β * s ≤ v₁ := by simpa [s, v₁, H_B] using mul_le_norm_mul_symm_svd hVB hVBt hβ.le hσB'
  have hv₂ : α * s ≤ v₂ := by
    simpa [s, v₂, H_A, hs_eq] using mul_le_norm_mul_symm_svd hVA hVAt hα.le hσA'
  have hu : (α + β) * ‖1 - R‖ ≤ u₁ + u₂ := by
    have hsyl : H_A * (1 - R) + (1 - R) * H_B = (H_A - R * H_B) - (H_A * R - H_B) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]; abel
    have h1 := add_le_norm_sylvester_svd hVA hVAt hVB hVBt hα.le hβ.le hσA' hσB' (1 - R)
    rw [show V_A * Matrix.diagonal σ_A * V_Aᵀ = H_A from rfl,
      show V_B * Matrix.diagonal σ_B * V_Bᵀ = H_B from rfl, hsyl] at h1
    exact h1.trans (norm_sub_le _ _)
  have h1 : ((α + β) * ‖1 - R‖) ^ 2 ≤ (u₁ + u₂) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by linarith) (norm_nonneg _)) hu 2
  have h2 : ((α + β) * s) ^ 2 ≤ (v₁ + v₂) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by linarith) (norm_nonneg _)) (by linarith) 2
  have hsq : ((α + β) * ‖Q_A - Q_B‖) ^ 2 ≤ (2 * ‖A - B‖) ^ 2 := by
    calc ((α + β) * ‖Q_A - Q_B‖) ^ 2 = (α + β) ^ 2 * ‖Q_A - Q_B‖ ^ 2 := by rw [mul_pow]
      _ = ((α + β) * ‖1 - R‖) ^ 2 + ((α + β) * s) ^ 2 := by rw [hQ_sq]; ring
      _ ≤ (u₁ + u₂) ^ 2 + (v₁ + v₂) ^ 2 := add_le_add h1 h2
      _ ≤ 2 * (u₁ ^ 2 + v₁ ^ 2) + 2 * (u₂ ^ 2 + v₂ ^ 2) := by
          nlinarith [sq_nonneg (u₁ - u₂), sq_nonneg (v₁ - v₂)]
      _ = (2 * ‖A - B‖) ^ 2 := by rw [← hAB_1, ← hAB_2]; ring
  have hmul : (α + β) * ‖Q_A - Q_B‖ ≤ 2 * ‖A - B‖ :=
    (sq_le_sq₀ (mul_nonneg (by linarith) (norm_nonneg _))
      (mul_nonneg zero_le_two (norm_nonneg _))).mp hsq
  rw [div_mul_eq_mul_div, le_div_iff₀' (add_pos hα hβ)]
  exact hmul

end PolarPerturbation

/-! ### 3. Extrinsic Stiefel optimality and smoothness inequalities -/

section ExtrinsicSmoothness

/-- **Extrinsic Stiefel secant tangent-projection identity**: for `X, Y ∈ stiefelMatrixSet d r`,
`stiefelTangentProj X (Y - X) = (Y - X) + (1 / 2 : ℝ) • (X * ((X - Y)ᵀ * (X - Y)))`. -/
theorem stiefelTangentProj_sub_eq {d r : Type*} [Fintype d] [Fintype r] [DecidableEq d]
    [DecidableEq r] {X Y : Matrix d r ℝ} (hX : X ∈ stiefelMatrixSet d r)
    (hY : Y ∈ stiefelMatrixSet d r) :
    stiefelTangentProj X (Y - X) = (Y - X) + (1 / 2 : ℝ) • (X * ((X - Y)ᵀ * (X - Y))) := by
  have hXtX : Xᵀ * X = 1 := isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hX)
  have hYtY : Yᵀ * Y = 1 := isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hY)
  have hsym : Xᵀ * (Y - X) + (Y - X)ᵀ * X = -((X - Y)ᵀ * (X - Y)) := by
    simp only [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, hXtX, hYtY]; abel
  rw [stiefelTangentProj_eq_sub_symm, hsym, smul_neg, Matrix.mul_neg, sub_neg_eq_add,
    Matrix.mul_smul]

/-- **First-order extrinsic optimality on the Stiefel manifold**: if `X ∈ stiefelMatrixSet d r`
is a local minimum of `h` on `stiefelMatrixSet d r` and `HasFDerivAt h (innerSL ℝ g) X` (with the
Frobenius inner-product normed space structure on `Matrix d r ℝ`), then
`stiefelTangentProj X g = 0`. -/
theorem stiefelTangentProj_eq_zero_of_isLocalMinOn {d r : Type*} [Fintype d] [Fintype r]
    [DecidableEq d] [DecidableEq r] {h : Matrix d r ℝ → ℝ} {X g : Matrix d r ℝ}
    (hX : X ∈ stiefelMatrixSet d r) (hmin : IsLocalMinOn h (stiefelMatrixSet d r) X)
    (hderiv : @HasFDerivAt ℝ _ (Matrix d r ℝ) _
      frobeniusInnerProductSpace.toNormedSpace.toModule _ ℝ _ _ _ h (innerSL ℝ g) X) :
    stiefelTangentProj X g = 0 := by
  set D : Matrix d r ℝ := stiefelTangentProj X g
  have hD_mem : D ∈ stiefelTangentSubspace X := stiefelTangentProj_mem_stiefelTangentSubspace hX g
  have hD_smul : ∀ t : ℝ, (-t) • D ∈ stiefelTangentSubspace X := fun t ↦ by
    rw [mem_stiefelTangentSubspace_iff, transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      ← smul_add, mem_stiefelTangentSubspace_iff.mp hD_mem, smul_zero]
  let γ : ℝ → Matrix d r ℝ := fun t ↦ stiefelPolarFactor (X + (-t) • D)
  have hγ_mem : ∀ t : ℝ, γ t ∈ stiefelMatrixSet d r := fun t ↦
    stiefelPolarFactor_add_mem_stiefelMatrixSet hX (hD_smul t)
  have hγ_first : ∀ t : ℝ, ‖γ t - X‖ ≤ |t| * ‖D‖ := fun t ↦
    (norm_stiefelPolarFactor_add_sub_le hX (hD_smul t)).trans_eq
      (by rw [norm_smul, Real.norm_eq_abs, abs_neg])
  have hγ_second : ∀ t : ℝ, ‖γ t - (X + (-t) • D)‖ ≤ (1 / 2 : ℝ) * ‖D‖ ^ 2 * t ^ 2 := fun t ↦ by
    have hq := norm_stiefelPolarFactor_add_sub_add_le hX (hD_smul t)
    rw [norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs] at hq
    linarith
  have hγ_tend : Filter.Tendsto γ (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin X (stiefelMatrixSet d r)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_iff_norm_sub_tendsto_zero.mpr ?_, Filter.Eventually.of_forall hγ_mem⟩
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hγ_first ?_
    have hcont : Continuous (fun t : ℝ ↦ |t| * ‖D‖) := by fun_prop
    simpa using (hcont.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto
  have hmin_ev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), h X ≤ h (γ t) := hγ_tend hmin
  have hgg : ⟪g, D⟫ = ‖D‖ ^ 2 := by
    have horth : ⟪D, g - D⟫ = 0 :=
      inner_eq_zero_of_mem_stiefelTangentSubspace_of_mem_stiefelNormalSubspace hD_mem
        (sub_stiefelTangentProj_mem_stiefelNormalSubspace X g)
    have hsplit : ⟪D, g⟫ = ⟪D, g - D⟫ + ⟪D, D⟫ := by rw [← inner_add_right, sub_add_cancel]
    rw [real_inner_comm, ← real_inner_self_eq_norm_sq D]; linarith
  have hle_eps : ∀ ε > 0, ‖D‖ ^ 2 ≤ ε * ‖D‖ := fun ε hε ↦ by
    have hlo := (Asymptotics.isLittleO_iff.mp
      (@HasFDerivAt.isLittleO ℝ _ (Matrix d r ℝ) _
        frobeniusInnerProductSpace.toNormedSpace ℝ _ _ _ _ _ hderiv)) hε
    have hlo_ev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        ‖h (γ t) - h X - ⟪g, γ t - X⟫‖ ≤ ε * ‖γ t - X‖ :=
      (tendsto_nhdsWithin_iff.mp hγ_tend).1 hlo
    have hdiv_ev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        ‖D‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖g‖ * ‖D‖ ^ 2 * t + ε * ‖D‖ := by
      filter_upwards [self_mem_nhdsWithin, hmin_ev, hlo_ev] with t (ht : 0 < t) hmin_t hlo_t
      have herr : |h (γ t) - h X - ⟪g, γ t - X⟫| ≤ ε * (t * ‖D‖) := by
        calc |h (γ t) - h X - ⟪g, γ t - X⟫| ≤ ε * ‖γ t - X‖ := by simpa using hlo_t
          _ ≤ ε * (|t| * ‖D‖) := mul_le_mul_of_nonneg_left (hγ_first t) hε.le
          _ = ε * (t * ‖D‖) := by rw [abs_of_pos ht]
      have hrem : |⟪g, γ t - (X + (-t) • D)⟫| ≤ ‖g‖ * ((1 / 2 : ℝ) * ‖D‖ ^ 2 * t ^ 2) :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hγ_second t) (norm_nonneg _))
      have hlin : ⟪g, γ t - X⟫ = -t * ‖D‖ ^ 2 + ⟪g, γ t - (X + (-t) • D)⟫ := by
        have hvec : γ t - X = (-t) • D + (γ t - (X + (-t) • D)) := by abel
        rw [hvec, inner_add_right, real_inner_comm, frobenius_inner_smul_left,
          RCLike.conj_to_real, real_inner_comm, hgg]
      have hmul : t * ‖D‖ ^ 2 ≤ t * ((1 / 2 : ℝ) * ‖g‖ * ‖D‖ ^ 2 * t + ε * ‖D‖) := by
        have ha1 := (abs_le.mp herr).2
        have ha2 := (abs_le.mp hrem).2
        nlinarith
      exact le_of_mul_le_mul_left hmul ht
    have hlim : Filter.Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * ‖g‖ * ‖D‖ ^ 2 * t + ε * ‖D‖)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (ε * ‖D‖)) := by
      have hcont : Continuous (fun t : ℝ ↦ (1 / 2 : ℝ) * ‖g‖ * ‖D‖ ^ 2 * t + ε * ‖D‖) := by
        fun_prop
      simpa using (hcont.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto
    exact ge_of_tendsto hlim hdiv_ev
  by_contra hD0
  have hpos : 0 < ‖D‖ := norm_pos_iff.mpr hD0
  nlinarith [hle_eps (‖D‖ / 2) (half_pos hpos)]

private lemma inner_stiefelTangentProj_eq {d r : Type*} [Fintype d] [Fintype r] [DecidableEq d]
    [DecidableEq r] {X : Matrix d r ℝ} (hX : X ∈ stiefelMatrixSet d r) (G V : Matrix d r ℝ) :
    ⟪stiefelTangentProj X G, V⟫ = ⟪G, stiefelTangentProj X V⟫ := by
  have h1 : ⟪stiefelTangentProj X G, V - stiefelTangentProj X V⟫ = 0 :=
    inner_eq_zero_of_mem_stiefelTangentSubspace_of_mem_stiefelNormalSubspace
      (stiefelTangentProj_mem_stiefelTangentSubspace hX G)
      (sub_stiefelTangentProj_mem_stiefelNormalSubspace X V)
  have h2 : ⟪stiefelTangentProj X V, G - stiefelTangentProj X G⟫ = 0 :=
    inner_eq_zero_of_mem_stiefelTangentSubspace_of_mem_stiefelNormalSubspace
      (stiefelTangentProj_mem_stiefelTangentSubspace hX V)
      (sub_stiefelTangentProj_mem_stiefelNormalSubspace X G)
  rw [inner_sub_right] at h1 h2
  have hc1 := real_inner_comm (stiefelTangentProj X V) G
  have hc2 := real_inner_comm (stiefelTangentProj X V) (stiefelTangentProj X G)
  linarith

/-- **Tangent-projection inner-product discrepancy bound**: for `X, Y ∈ stiefelMatrixSet d r`
and any `G : Matrix d r ℝ`,
`|⟪stiefelTangentProj X G, Y - X⟫ - ⟪G, Y - X⟫| ≤ (1 / 2 : ℝ) * spectralNorm G * ‖Y - X‖ ^ 2`. -/
theorem abs_inner_stiefelTangentProj_sub_inner_le {d r : Type*} [Fintype d] [Fintype r]
    [DecidableEq d] [DecidableEq r] {X Y : Matrix d r ℝ} (hX : X ∈ stiefelMatrixSet d r)
    (hY : Y ∈ stiefelMatrixSet d r) (G : Matrix d r ℝ) :
    |⟪stiefelTangentProj X G, Y - X⟫ - ⟪G, Y - X⟫| ≤
      (1 / 2 : ℝ) * spectralNorm G * ‖Y - X‖ ^ 2 := by
  set Δ : Matrix d r ℝ := X - Y
  have hdiff : ⟪stiefelTangentProj X G, Y - X⟫ - ⟪G, Y - X⟫ =
      (1 / 2 : ℝ) * ⟪Δ, Δ * (Gᵀ * X)⟫ := by
    rw [inner_stiefelTangentProj_eq hX, stiefelTangentProj_sub_eq hX hY, inner_add_right,
      add_sub_cancel_left, real_frobenius_inner_eq_trace, Matrix.mul_smul, trace_smul, smul_eq_mul]
    congr 1
    rw [real_frobenius_inner_eq_trace, ← Matrix.mul_assoc]
    change ((Gᵀ * X) * (Δᵀ * Δ)).trace = (Δᵀ * (Δ * (Gᵀ * X))).trace
    rw [trace_mul_comm (Gᵀ * X) (Δᵀ * Δ), Matrix.mul_assoc]
  have hspec : spectralNorm (Gᵀ * X) ≤ spectralNorm G := by
    rw [← spectralNorm_transpose (Gᵀ * X), transpose_mul, transpose_transpose]
    exact spectralNorm_transpose_mul_le_of_mem hX G
  have hinner : |⟪Δ, Δ * (Gᵀ * X)⟫| ≤ spectralNorm G * ‖Y - X‖ ^ 2 := by
    calc |⟪Δ, Δ * (Gᵀ * X)⟫| ≤ ‖Δ‖ * ‖Δ * (Gᵀ * X)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖Δ‖ * (‖Δ‖ * spectralNorm (Gᵀ * X)) :=
          mul_le_mul_of_nonneg_left (frobenius_norm_mul_le_mul_spectralNorm Δ (Gᵀ * X))
            (norm_nonneg Δ)
      _ ≤ ‖Δ‖ * (‖Δ‖ * spectralNorm G) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hspec (norm_nonneg Δ))
            (norm_nonneg Δ)
      _ = spectralNorm G * ‖Y - X‖ ^ 2 := by rw [norm_sub_rev X Y]; ring
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left hinner (by positivity)).trans_eq (by ring)

/-- **Extrinsic Stiefel Riemannian descent-lemma sandwich**: if `f` has `L`-Lipschitz gradient
`grad` and `∀ Z ∈ stiefelMatrixSet d r, spectralNorm (grad Z) ≤ L_n`, then for all
`X, Y ∈ stiefelMatrixSet d r`,
`|f Y - (f X + ⟪stiefelTangentProj X (grad X), Y - X⟫)| ≤ ((L + L_n) / 2) * ‖Y - X‖ ^ 2`. -/
theorem abs_sub_add_inner_stiefelTangentProj_le {d r : Type*} [Fintype d] [Fintype r]
    [DecidableEq d] [DecidableEq r] {L L_n : ℝ} {f : Matrix d r ℝ → ℝ}
    {grad : Matrix d r ℝ → Matrix d r ℝ} (hf : TauCeti.HasLipschitzGrad L f grad)
    (hgrad : ∀ Z ∈ stiefelMatrixSet d r, spectralNorm (grad Z) ≤ L_n)
    {X Y : Matrix d r ℝ} (hX : X ∈ stiefelMatrixSet d r) (hY : Y ∈ stiefelMatrixSet d r) :
    |f Y - (f X + ⟪stiefelTangentProj X (grad X), Y - X⟫)| ≤
      ((L + L_n) / 2) * ‖Y - X‖ ^ 2 := by
  have h1 := hf.abs_sub_sub_inner_le X Y
  have h2 : |⟪stiefelTangentProj X (grad X), Y - X⟫ - ⟪grad X, Y - X⟫| ≤
      (1 / 2 : ℝ) * L_n * ‖Y - X‖ ^ 2 :=
    (abs_inner_stiefelTangentProj_sub_inner_le hX hY (grad X)).trans <|
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hgrad X hX) (by positivity))
        (sq_nonneg _)
  rw [show f Y - (f X + ⟪stiefelTangentProj X (grad X), Y - X⟫) =
      (f Y - f X - ⟪grad X, Y - X⟫) -
        (⟪stiefelTangentProj X (grad X), Y - X⟫ - ⟪grad X, Y - X⟫) by ring]
  exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- **Extrinsic Stiefel Riemannian gradient Lipschitz continuity**: if `f` has `L`-Lipschitz
gradient `grad` and `∀ Z ∈ stiefelMatrixSet d r, spectralNorm (grad Z) ≤ L_n`, then for all
`X, Y ∈ stiefelMatrixSet d r`,
`‖stiefelTangentProj X (grad X) - stiefelTangentProj Y (grad Y)‖ ≤ (L + 2 * L_n) * ‖Y - X‖`. -/
theorem norm_stiefelTangentProj_grad_sub_le {d r : Type*} [Fintype d] [Fintype r]
    [DecidableEq d] [DecidableEq r] {L L_n : ℝ} {f : Matrix d r ℝ → ℝ}
    {grad : Matrix d r ℝ → Matrix d r ℝ} (hf : TauCeti.HasLipschitzGrad L f grad)
    (hgrad : ∀ Z ∈ stiefelMatrixSet d r, spectralNorm (grad Z) ≤ L_n)
    {X Y : Matrix d r ℝ} (hX : X ∈ stiefelMatrixSet d r) (hY : Y ∈ stiefelMatrixSet d r) :
    ‖stiefelTangentProj X (grad X) - stiefelTangentProj Y (grad Y)‖ ≤
      (L + 2 * L_n) * ‖Y - X‖ := by
  set G : Matrix d r ℝ := grad Y
  set Δ : Matrix d r ℝ := Y - X
  have hterm1 : ‖stiefelTangentProj X (grad X - G)‖ ≤ L * ‖Δ‖ := by
    rw [← starProjection_stiefelTangentSubspace_apply hX (grad X - G)]
    calc ‖(stiefelTangentSubspace X).starProjection (grad X - G)‖
        ≤ ‖grad X - G‖ := (stiefelTangentSubspace X).norm_starProjection_apply_le _
      _ ≤ L * ‖X - Y‖ := hf.lipschitz X Y
      _ = L * ‖Δ‖ := by rw [norm_sub_rev]
  have hid : stiefelTangentProj X G - stiefelTangentProj Y G =
      (1 / 2 : ℝ) • (Y * (Δᵀ * G + Gᵀ * Δ) + Δ * (Xᵀ * G + Gᵀ * X)) := by
    rw [stiefelTangentProj_eq_sub_symm, stiefelTangentProj_eq_sub_symm]
    have hmat : Y * (Yᵀ * G + Gᵀ * Y) - X * (Xᵀ * G + Gᵀ * X) =
        Y * (Δᵀ * G + Gᵀ * Δ) + Δ * (Xᵀ * G + Gᵀ * X) := by
      simp only [Δ, transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add]; abel
    rw [Matrix.mul_smul, Matrix.mul_smul, sub_sub_sub_cancel_left, ← smul_sub, hmat]
  have hspecX : spectralNorm (Xᵀ * G) ≤ spectralNorm G := spectralNorm_transpose_mul_le_of_mem hX G
  have hspecGX : spectralNorm (Gᵀ * X) ≤ spectralNorm G := by
    rw [← spectralNorm_transpose (Gᵀ * X), transpose_mul, transpose_transpose]; exact hspecX
  have ht1 : ‖Y * (Δᵀ * G)‖ ≤ spectralNorm G * ‖Δ‖ := by
    rw [(mem_stiefelMatrixSet_iff.mp hY).frobenius_norm_mul_left_eq]
    exact (frobenius_norm_mul_le_mul_spectralNorm Δᵀ G).trans_eq
      (by rw [Matrix.frobenius_norm_transpose, mul_comm])
  have ht2 : ‖Y * (Gᵀ * Δ)‖ ≤ spectralNorm G * ‖Δ‖ := by
    rw [(mem_stiefelMatrixSet_iff.mp hY).frobenius_norm_mul_left_eq]
    exact (frobenius_norm_mul_le_spectralNorm_mul Gᵀ Δ).trans_eq (by rw [spectralNorm_transpose])
  have ht3 : ‖Δ * (Xᵀ * G)‖ ≤ spectralNorm G * ‖Δ‖ :=
    (frobenius_norm_mul_le_mul_spectralNorm Δ _).trans
      (mul_le_mul_of_nonneg_left hspecX (norm_nonneg Δ)) |>.trans_eq (mul_comm _ _)
  have ht4 : ‖Δ * (Gᵀ * X)‖ ≤ spectralNorm G * ‖Δ‖ :=
    (frobenius_norm_mul_le_mul_spectralNorm Δ _).trans
      (mul_le_mul_of_nonneg_left hspecGX (norm_nonneg Δ)) |>.trans_eq (mul_comm _ _)
  have hterm2 : ‖stiefelTangentProj X G - stiefelTangentProj Y G‖ ≤ 2 * L_n * ‖Δ‖ := by
    rw [hid, norm_smul, Real.norm_of_nonneg (by positivity), Matrix.mul_add, Matrix.mul_add]
    have hsum : ‖Y * (Δᵀ * G) + Y * (Gᵀ * Δ) + (Δ * (Xᵀ * G) + Δ * (Gᵀ * X))‖ ≤
        4 * L_n * ‖Δ‖ := by
      have hG : spectralNorm G ≤ L_n := hgrad Y hY
      have h4 : ‖Y * (Δᵀ * G)‖ + ‖Y * (Gᵀ * Δ)‖ + (‖Δ * (Xᵀ * G)‖ + ‖Δ * (Gᵀ * X)‖) ≤
          4 * L_n * ‖Δ‖ := by nlinarith [norm_nonneg Δ]
      exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))).trans h4
    nlinarith
  have hsplit : stiefelTangentProj X (grad X) - stiefelTangentProj Y G =
      stiefelTangentProj X (grad X - G) + (stiefelTangentProj X G - stiefelTangentProj Y G) := by
    rw [stiefelTangentProj_sub_right]; abel
  rw [hsplit]
  exact (norm_add_le _ _).trans (by linarith)

/-- **Tangent-space transport deviation bound**: for `X ∈ stiefelMatrixSet d r`, any
`Y : Matrix d r ℝ`, and `U ∈ stiefelTangentSubspace Y`,
`‖U - stiefelTangentProj X U‖ ≤ spectralNorm U * ‖X - Y‖`. -/
theorem norm_sub_stiefelTangentProj_le_of_mem {d r : Type*} [Fintype d] [Fintype r]
    [DecidableEq d] [DecidableEq r] {X Y U : Matrix d r ℝ} (hX : X ∈ stiefelMatrixSet d r)
    (hU : U ∈ stiefelTangentSubspace Y) :
    ‖U - stiefelTangentProj X U‖ ≤ spectralNorm U * ‖X - Y‖ := by
  have hU_tan : Uᵀ * Y + Yᵀ * U = 0 := mem_stiefelTangentSubspace_iff.mp hU
  have hsym : Xᵀ * U + Uᵀ * X = (X - Y)ᵀ * U + Uᵀ * (X - Y) := by
    rw [transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
    calc Xᵀ * U + Uᵀ * X = (Xᵀ * U + Uᵀ * X) - (Uᵀ * Y + Yᵀ * U) := by rw [hU_tan, sub_zero]
      _ = (Xᵀ * U - Yᵀ * U) + (Uᵀ * X - Uᵀ * Y) := by abel
  have hdiff : U - stiefelTangentProj X U =
      (1 / 2 : ℝ) • (X * ((X - Y)ᵀ * U + Uᵀ * (X - Y))) := by
    rw [stiefelTangentProj_eq_sub_symm, sub_sub_cancel, hsym, Matrix.mul_smul]
  have h1 : ‖(X - Y)ᵀ * U‖ ≤ spectralNorm U * ‖X - Y‖ :=
    (frobenius_norm_mul_le_mul_spectralNorm _ _).trans_eq
      (by rw [Matrix.frobenius_norm_transpose, mul_comm])
  have h2 : ‖Uᵀ * (X - Y)‖ ≤ spectralNorm U * ‖X - Y‖ :=
    (frobenius_norm_mul_le_spectralNorm_mul _ _).trans_eq (by rw [spectralNorm_transpose])
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity),
    (mem_stiefelMatrixSet_iff.mp hX).frobenius_norm_mul_left_eq]
  have htri : ‖(X - Y)ᵀ * U + Uᵀ * (X - Y)‖ ≤ 2 * (spectralNorm U * ‖X - Y‖) :=
    (norm_add_le _ _).trans (by linarith)
  nlinarith

/-- **Sharp spectral-norm bound for the Stiefel tangent projection**: for
`Y ∈ stiefelMatrixSet d r` and `G : Matrix d r ℝ`,
`spectralNorm (stiefelTangentProj Y G) ≤ (2 / Real.sqrt 3) * spectralNorm G`. -/
theorem spectralNorm_stiefelTangentProj_le {d r : Type*} [Fintype d] [Fintype r] [DecidableEq d]
    [DecidableEq r] {Y : Matrix d r ℝ} (hY : Y ∈ stiefelMatrixSet d r) (G : Matrix d r ℝ) :
    spectralNorm (stiefelTangentProj Y G) ≤ (2 / Real.sqrt 3) * spectralNorm G := by
  have hY_orth : Y.IsOrthonormalCols := mem_stiefelMatrixSet_iff.mp hY
  have hYtY : Yᵀ * Y = 1 := isOrthonormalCols_iff.mp hY_orth
  have hcoeff_nn : 0 ≤ (2 / Real.sqrt 3 : ℝ) * spectralNorm G :=
    mul_nonneg (by positivity) (spectralNorm_nonneg G)
  rw [spectralNorm_le_iff hcoeff_nn]
  intro v
  have hcompl_Y : ((1 : Matrix d d ℝ) - Y * Yᵀ)ᵀ * Y = 0 := by
    rw [transpose_sub, transpose_one, transpose_mul, transpose_transpose, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_assoc, hYtY, Matrix.mul_one, sub_self]
  let u : EuclideanSpace ℝ d := G.toEuclideanLin v
  let u₁ : EuclideanSpace ℝ d := ((1 : Matrix d d ℝ) - Y * Yᵀ).toEuclideanLin u
  let u₂ : EuclideanSpace ℝ r := Yᵀ.toEuclideanLin u
  let w₂ : EuclideanSpace ℝ r := Gᵀ.toEuclideanLin (Y.toEuclideanLin v)
  let w : EuclideanSpace ℝ r := (1 / 2 : ℝ) • (u₂ - w₂)
  have hhorth : ∀ z : EuclideanSpace ℝ r, ⟪u₁, Y.toEuclideanLin z⟫ = 0 := fun z ↦ by
    dsimp only [u₁]
    rw [inner_toEuclideanLin_left, ← toEuclideanLin_mul, hcompl_Y, map_zero,
      LinearMap.zero_apply, inner_zero_right]
  have hproj_v : (stiefelTangentProj Y G).toEuclideanLin v = u₁ + Y.toEuclideanLin w := by
    have hp1 : (((1 : Matrix d d ℝ) - Y * Yᵀ) * G).toEuclideanLin v = u₁ := by
      rw [toEuclideanLin_mul]
    have hp2 : ((1 / 2 : ℝ) • (Y * (Yᵀ * G - Gᵀ * Y))).toEuclideanLin v = Y.toEuclideanLin w := by
      rw [map_smul, LinearMap.smul_apply, toEuclideanLin_mul, map_sub, LinearMap.sub_apply,
        toEuclideanLin_mul, toEuclideanLin_mul, ← map_smul]
    rw [stiefelTangentProj_def, map_add, LinearMap.add_apply, hp1, hp2]
  have hproj_sq : ‖(stiefelTangentProj Y G).toEuclideanLin v‖ ^ 2 = ‖u₁‖ ^ 2 + ‖w‖ ^ 2 := by
    rw [hproj_v, norm_add_sq_real, hhorth w, mul_zero, add_zero, hY_orth.norm_toEuclideanLin]
  have hu_split : u = u₁ + Y.toEuclideanLin u₂ := by
    dsimp only [u₁, u₂]
    rw [← toEuclideanLin_mul Y Yᵀ u, ← LinearMap.add_apply, ← map_add, sub_add_cancel]
    ext i; exact (congrFun (Matrix.one_mulVec u.ofLp) i).symm
  have hu_sq : ‖u‖ ^ 2 = ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 := by
    conv_lhs => rw [hu_split]
    rw [norm_add_sq_real, hhorth u₂, mul_zero, add_zero, hY_orth.norm_toEuclideanLin]
  set s : ℝ := spectralNorm G * ‖v‖
  have hc_le : ‖w₂‖ ≤ s := by
    calc ‖w₂‖ ≤ spectralNorm Gᵀ * ‖Y.toEuclideanLin v‖ := norm_toEuclideanLin_le_spectralNorm Gᵀ _
      _ = spectralNorm G * ‖v‖ := by rw [spectralNorm_transpose, hY_orth.norm_toEuclideanLin]
  have hw_sq : ‖w‖ ^ 2 ≤ (1 / 4 : ℝ) * (‖u₂‖ + ‖w₂‖) ^ 2 := by
    have hw_le : ‖w‖ ≤ (1 / 2 : ℝ) * (‖u₂‖ + ‖w₂‖) := by
      rw [show w = (1 / 2 : ℝ) • (u₂ - w₂) from rfl, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (norm_sub_le u₂ w₂) (by positivity)
    calc ‖w‖ ^ 2 ≤ ((1 / 2 : ℝ) * (‖u₂‖ + ‖w₂‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw_le 2
      _ = (1 / 4 : ℝ) * (‖u₂‖ + ‖w₂‖) ^ 2 := by ring
  have hus_sq : ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 ≤ s ^ 2 := by
    rw [← hu_sq]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le_spectralNorm G v) 2
  have hcs_sq : ‖w₂‖ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc_le 2
  have hquad : 3 * (‖u₁‖ ^ 2 + ‖w‖ ^ 2) ≤ 4 * s ^ 2 := by
    have hpos1 : 0 ≤ ‖u₂‖ * (s - ‖w₂‖) := mul_nonneg (norm_nonneg _) (sub_nonneg.mpr hc_le)
    have hstep : 3 * (‖u₁‖ ^ 2 + (1 / 4 : ℝ) * (‖u₂‖ + ‖w₂‖) ^ 2) ≤ 4 * s ^ 2 := by
      nlinarith [sq_nonneg (3 * ‖u₂‖ - s)]
    linarith
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hcoeff_nn (norm_nonneg v))).mp ?_
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [hproj_sq]
  calc ‖u₁‖ ^ 2 + ‖w‖ ^ 2 ≤ (4 / 3 : ℝ) * s ^ 2 := by linarith
    _ = ((2 / Real.sqrt 3) ^ 2) * (spectralNorm G ^ 2 * ‖v‖ ^ 2) := by
        rw [div_pow, h3]; ring
    _ = ((2 / Real.sqrt 3) * spectralNorm G * ‖v‖) ^ 2 := by ring

/-- **Spectral-norm factor-2 bound for the Stiefel tangent projection**: for
`Y ∈ stiefelMatrixSet d r` and `G : Matrix d r ℝ`,
`spectralNorm (stiefelTangentProj Y G) ≤ 2 * spectralNorm G`. -/
theorem spectralNorm_stiefelTangentProj_le_two_mul {d r : Type*} [Fintype d] [Fintype r]
    [DecidableEq d] [DecidableEq r] {Y : Matrix d r ℝ} (hY : Y ∈ stiefelMatrixSet d r)
    (G : Matrix d r ℝ) :
    spectralNorm (stiefelTangentProj Y G) ≤ 2 * spectralNorm G := by
  have hsqrt3 : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  exact (spectralNorm_stiefelTangentProj_le hY G).trans
    (mul_le_mul_of_nonneg_right (div_le_self zero_le_two hsqrt3) (spectralNorm_nonneg G))

end ExtrinsicSmoothness

/-! ### 4. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

private lemma singularValue_smul_of_mem_stiefel {d r : Type*} [Fintype d] [Fintype r]
    [DecidableEq r] {Q : Matrix d r ℝ} (hQ : Q ∈ stiefelMatrixSet d r) (c : ℝ)
    (k : Fin (Fintype.card r)) :
    (c • Q).toEuclideanLin.singularValues k = |c| := by
  let T := (c • Q).toEuclideanLin
  have hnorm : ∀ x : EuclideanSpace ℝ r, ‖T x‖ = |c| * ‖x‖ := fun x ↦ by
    have hTx : T x = c • Q.toEuclideanLin x := by
      ext i; change ((c • Q) *ᵥ x.ofLp) i = c * (Q *ᵥ x.ofLp) i; rw [Matrix.smul_mulVec]; rfl
    rw [hTx, norm_smul, Real.norm_eq_abs, (mem_stiefelMatrixSet_iff.mp hQ).norm_toEuclideanLin]
  let ik : Fin (Module.finrank ℝ (EuclideanSpace ℝ r)) := ⟨k.1, by simp [finrank_euclideanSpace]⟩
  have hv := T.norm_apply_rightSingularBasis ik
  rw [hnorm, T.rightSingularBasis.norm_eq_one ik, mul_one] at hv
  exact hv.symm

private lemma stiefelPolarFactor_smul_of_mem_stiefel {d r : Type*} [Fintype d] [Fintype r]
    [DecidableEq r] {Q : Matrix d r ℝ} (hQ : Q ∈ stiefelMatrixSet d r) {c : ℝ} (hc : 0 < c) :
    stiefelPolarFactor (c • Q) = Q := by
  have hrank : (c • Q).rank = Fintype.card r := rank_eq_card_of_pos_singularValues fun k ↦ by
    rw [singularValue_smul_of_mem_stiefel hQ c k, abs_of_pos hc]; exact hc
  have hSVD : c • Q = Q * Matrix.diagonal (fun _ : r ↦ c) * (1 : Matrix r r ℝ)ᵀ := by
    rw [transpose_one, Matrix.mul_one]; ext i j; simp [mul_diagonal, mul_comm]
  have hmem := mul_transpose_mem_metricProjSet_stiefelMatrixSet (mem_stiefelMatrixSet_iff.mp hQ)
    isOrthonormalCols_one (by simp) (fun _ ↦ hc.le) hSVD
  rw [transpose_one, Matrix.mul_one, metricProjSet_stiefelMatrixSet_eq_singleton_polarFactor hrank,
    Set.mem_singleton_iff, ← stiefelPolarFactor_def] at hmem
  exact hmem.symm

private lemma sharp_polar_sub_of_mem_stiefel {d r : Type*} [Fintype d] [Fintype r] [DecidableEq r]
    {Q : Matrix d r ℝ} (hQ : Q ∈ stiefelMatrixSet d r) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (∀ k : Fin (Fintype.card r), (α • Q).toEuclideanLin.singularValues k = α) ∧
      (∀ k : Fin (Fintype.card r), ((-β) • Q).toEuclideanLin.singularValues k = β) ∧
      stiefelPolarFactor (α • Q) = Q ∧ stiefelPolarFactor ((-β) • Q) = -Q ∧
      ‖stiefelPolarFactor (α • Q) - stiefelPolarFactor ((-β) • Q)‖ =
        (2 / (α + β)) * ‖α • Q - (-β) • Q‖ := by
  have hmQ : -Q ∈ stiefelMatrixSet d r := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff, transpose_neg, Matrix.neg_mul,
      Matrix.mul_neg, neg_neg]
    exact isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hQ)
  have hPF1 := stiefelPolarFactor_smul_of_mem_stiefel hQ hα
  have hPF2 : stiefelPolarFactor ((-β) • Q) = -Q := by
    rw [show (-β) • Q = β • (-Q) from by simp [smul_neg, neg_smul]]
    exact stiefelPolarFactor_smul_of_mem_stiefel hmQ hβ
  have hnorm1 : ‖stiefelPolarFactor (α • Q) - stiefelPolarFactor ((-β) • Q)‖ = 2 * ‖Q‖ := by
    rw [hPF1, hPF2, sub_neg_eq_add, ← two_smul ℝ Q, norm_smul, Real.norm_of_nonneg zero_le_two]
  have hnorm2 : ‖α • Q - (-β) • Q‖ = (α + β) * ‖Q‖ := by
    rw [neg_smul, sub_neg_eq_add, ← add_smul, norm_smul, Real.norm_of_nonneg (add_pos hα hβ).le]
  refine ⟨fun k ↦ (singularValue_smul_of_mem_stiefel hQ α k).trans (abs_of_pos hα),
    fun k ↦ (singularValue_smul_of_mem_stiefel hQ (-β) k).trans (by rw [abs_neg, abs_of_pos hβ]),
    hPF1, hPF2, ?_⟩
  rw [hnorm1, hnorm2]; field_simp [(add_pos hα hβ).ne']

private lemma mem_stiefel_basis_fin2_fin1 (a : Fin 2) :
    (Matrix.of fun i (_ : Fin 1) ↦ if i = a then (1 : ℝ) else 0) ∈
      stiefelMatrixSet (Fin 2) (Fin 1) := by
  rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
  ext i j; fin_cases i; fin_cases j; fin_cases a <;> simp [Matrix.mul_apply]

/-- Concrete witness for global polar retraction nonexpansiveness on `Matrix (Fin 2) (Fin 1) ℝ`:
at `Z = (1, 0)ᵀ`, `D = (0, 1)ᵀ`, and `Y = (0, 1)ᵀ`, we have `D ≠ 0`,
`stiefelPolarFactor (Z + D) = (Real.sqrt 2)⁻¹ • (Z + D)`, `stiefelPolarFactor (Z + D) ≠ Z + D`,
`stiefelPolarFactor (Z + D) ≠ Y`, and strict Pythagorean nonexpansiveness
`‖stiefelPolarFactor (Z + D) - Y‖ ^ 2 + ‖stiefelPolarFactor (Z + D) - (Z + D)‖ ^ 2 <`
`‖Z + D - Y‖ ^ 2`. -/
theorem stiefelPolar_nonexpansive_witness_fin2_fin1 :
    let Z : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let D : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
    let Y : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
    Z ∈ stiefelMatrixSet (Fin 2) (Fin 1) ∧ Y ∈ stiefelMatrixSet (Fin 2) (Fin 1) ∧
      D ∈ stiefelTangentSubspace Z ∧ D ≠ 0 ∧
      stiefelPolarFactor (Z + D) = (Real.sqrt 2)⁻¹ • (Z + D) ∧
      stiefelPolarFactor (Z + D) ≠ Z + D ∧ stiefelPolarFactor (Z + D) ≠ Y ∧
      ‖stiefelPolarFactor (Z + D) - Y‖ ^ 2 + ‖stiefelPolarFactor (Z + D) - (Z + D)‖ ^ 2 <
        ‖Z + D - Y‖ ^ 2 := by
  intro Z D Y
  have hZ : Z ∈ stiefelMatrixSet (Fin 2) (Fin 1) := mem_stiefel_basis_fin2_fin1 0
  have hY : Y ∈ stiefelMatrixSet (Fin 2) (Fin 1) := mem_stiefel_basis_fin2_fin1 1
  have hD_tan : D ∈ stiefelTangentSubspace Z := by
    rw [mem_stiefelTangentSubspace_iff]
    ext i j; fin_cases i; fin_cases j; simp [Z, D, Matrix.mul_apply, Function.swap]
  have hD_ne : D ≠ 0 := fun h0 ↦ by have h1 := congr_fun (congr_fun h0 1) 0; simp [D] at h1
  have hpos2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne2 : Real.sqrt 2 ≠ 0 := hpos2.ne'
  let Q : Matrix (Fin 2) (Fin 1) ℝ := (Real.sqrt 2)⁻¹ • (Z + D)
  have hQ_mem : Q ∈ stiefelMatrixSet (Fin 2) (Fin 1) := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
    ext i j; fin_cases i; fin_cases j
    change ∑ k : Fin 2, Q k 0 * Q k 0 = 1
    rw [Fin.sum_univ_two]
    have h0 : Q 0 0 = (Real.sqrt 2)⁻¹ := by simp [Q, Z, D]
    have h1 : Q 1 0 = (Real.sqrt 2)⁻¹ := by simp [Q, Z, D]
    rw [h0, h1]; field_simp [hne2]; linarith
  have hPF : stiefelPolarFactor (Z + D) = Q := by
    rw [show Z + D = Real.sqrt 2 • Q by
        rw [show Q = (Real.sqrt 2)⁻¹ • (Z + D) from rfl, smul_smul, mul_inv_cancel₀ hne2, one_smul],
      stiefelPolarFactor_smul_of_mem_stiefel hQ_mem hpos2]
  have hPF_ne_ZD : stiefelPolarFactor (Z + D) ≠ Z + D := fun heq ↦ by
    have h00 := congr_fun (congr_fun heq 0) 0; rw [hPF] at h00; simp [Q, Z, D] at h00
  have hPF_ne_Y : stiefelPolarFactor (Z + D) ≠ Y := fun heq ↦ by
    have h00 := congr_fun (congr_fun heq 0) 0; rw [hPF] at h00; simp [Q, Z, D, Y] at h00
  have hn1 : ‖stiefelPolarFactor (Z + D) - Y‖ ^ 2 = 2 - Real.sqrt 2 := by
    rw [hPF, frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
    have h0 : (Q - Y) 0 0 = (Real.sqrt 2)⁻¹ := by simp [Q, Z, D, Y]
    have h1 : (Q - Y) 1 0 = (Real.sqrt 2)⁻¹ - 1 := by simp [Q, Z, D, Y]
    rw [h0, h1]; field_simp [hne2]; nlinarith [hsq2]
  have hn2 : ‖stiefelPolarFactor (Z + D) - (Z + D)‖ ^ 2 = 3 - 2 * Real.sqrt 2 := by
    rw [hPF, frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
    have h0 : (Q - (Z + D)) 0 0 = (Real.sqrt 2)⁻¹ - 1 := by simp [Q, Z, D]
    have h1 : (Q - (Z + D)) 1 0 = (Real.sqrt 2)⁻¹ - 1 := by simp [Q, Z, D]
    rw [h0, h1]; field_simp [hne2]; nlinarith [hsq2]
  have hn3 : ‖Z + D - Y‖ ^ 2 = 1 := by
    rw [frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
    simp [Z, D, Y]
  have hlt_sqrt : (4 : ℝ) < 3 * Real.sqrt 2 := by nlinarith
  exact ⟨hZ, hY, hD_tan, hD_ne, hPF, hPF_ne_ZD, hPF_ne_Y, by linarith⟩

/-- Sharpness witness for `Matrix.norm_stiefelPolarFactor_sub_le` on `Matrix (Fin 2) (Fin 2) ℝ`:
for any `α > 0` and `β > 0`, `A = α • 1` and `B = (-β) • 1` have singular values identically `α`
and `β`, polar factors `1` and `-1`, and attain exact equality
`‖stiefelPolarFactor A - stiefelPolarFactor B‖ = (2 / (α + β)) * ‖A - B‖`. -/
theorem stiefelPolarFactor_sub_sharp_witness_fin2_fin2 {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := α • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let B : Matrix (Fin 2) (Fin 2) ℝ := (-β) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (∀ k : Fin 2, A.toEuclideanLin.singularValues k = α) ∧
      (∀ k : Fin 2, B.toEuclideanLin.singularValues k = β) ∧
      stiefelPolarFactor A = 1 ∧ stiefelPolarFactor B = -1 ∧
      ‖stiefelPolarFactor A - stiefelPolarFactor B‖ = (2 / (α + β)) * ‖A - B‖ :=
  sharp_polar_sub_of_mem_stiefel (Q := (1 : Matrix (Fin 2) (Fin 2) ℝ)) isOrthonormalCols_one hα hβ

/-- Rectangular sharpness witness for `Matrix.norm_stiefelPolarFactor_sub_le` on
`Matrix (Fin 2) (Fin 1) ℝ`: for `e₀ = (1, 0)ᵀ` and any `α > 0`, `β > 0`, `A = α • e₀` and
`B = (-β) • e₀` satisfy `A.toEuclideanLin.singularValues 0 = α`,
`B.toEuclideanLin.singularValues 0 = β`, `stiefelPolarFactor A = e₀`,
`stiefelPolarFactor B = -e₀`, and
`‖stiefelPolarFactor A - stiefelPolarFactor B‖ = (2 / (α + β)) * ‖A - B‖`. -/
theorem stiefelPolarFactor_sub_sharp_witness_fin2_fin1 {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    let e₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let A : Matrix (Fin 2) (Fin 1) ℝ := α • e₀
    let B : Matrix (Fin 2) (Fin 1) ℝ := (-β) • e₀
    A.toEuclideanLin.singularValues 0 = α ∧ B.toEuclideanLin.singularValues 0 = β ∧
      stiefelPolarFactor A = e₀ ∧ stiefelPolarFactor B = -e₀ ∧
      ‖stiefelPolarFactor A - stiefelPolarFactor B‖ = (2 / (α + β)) * ‖A - B‖ := by
  intro e₀ A B
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    sharp_polar_sub_of_mem_stiefel (mem_stiefel_basis_fin2_fin1 0) hα hβ
  exact ⟨by simpa only [Fin.val_zero] using h1 0,
    by simpa only [Fin.val_zero] using h2 0, h3, h4, h5⟩

private lemma hasLipschitzGrad_half_norm_sq_sub_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a : E) :
    TauCeti.HasLipschitzGrad 1 (fun x : E ↦ ‖x‖ ^ 2 / 2 - ⟪a, x⟫) (fun x : E ↦ x - a) := by
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have h1 := (TauCeti.hasLipschitzGrad_half_norm_sq (E := E)).hasFDerivAt x
    have h2 := (innerSL ℝ a).hasFDerivAt (x := x)
    refine (h1.sub h2).congr_fderiv ?_
    ext v
    simp
  · simp [sub_sub_sub_cancel_right]

/-- Concrete witness for extrinsic Stiefel optimality and smoothness on `Matrix (Fin 2) (Fin 1) ℝ`:
for `Z₀ = (1, 0)ᵀ`, `Y₀ = (0, 1)ᵀ`, `f X = ‖X‖ ^ 2 / 2 - ⟪(2 : ℝ) • Z₀, X⟫`, and
`grad X = X - (2 : ℝ) • Z₀`, `f` has `1`-Lipschitz gradient `grad`, `Z₀` is a local minimum on
`stiefelMatrixSet (Fin 2) (Fin 1)` with `stiefelTangentProj Z₀ (grad Z₀) = 0`, while `Y₀` has
nonzero tangent gradient `stiefelTangentProj Y₀ (grad Y₀) = -(2 : ℝ) • Z₀ ≠ 0` and therefore fails
`IsLocalMinOn f (stiefelMatrixSet (Fin 2) (Fin 1)) Y₀`. -/
theorem extrinsic_grad_opt_witness_fin2_fin1 :
    let Z₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let Y₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
    let f : Matrix (Fin 2) (Fin 1) ℝ → ℝ := fun X ↦ ‖X‖ ^ 2 / 2 - ⟪(2 : ℝ) • Z₀, X⟫
    let grad : Matrix (Fin 2) (Fin 1) ℝ → Matrix (Fin 2) (Fin 1) ℝ :=
      fun X ↦ X - (2 : ℝ) • Z₀
    Z₀ ∈ stiefelMatrixSet (Fin 2) (Fin 1) ∧ Y₀ ∈ stiefelMatrixSet (Fin 2) (Fin 1) ∧
      TauCeti.HasLipschitzGrad 1 f grad ∧ IsLocalMinOn f (stiefelMatrixSet (Fin 2) (Fin 1)) Z₀ ∧
      stiefelTangentProj Z₀ (grad Z₀) = 0 ∧
      stiefelTangentProj Y₀ (grad Y₀) = -(2 : ℝ) • Z₀ ∧
      stiefelTangentProj Y₀ (grad Y₀) ≠ 0 ∧
      ¬ IsLocalMinOn f (stiefelMatrixSet (Fin 2) (Fin 1)) Y₀ := by
  intro Z₀ Y₀ f grad
  have hZ₀ : Z₀ ∈ stiefelMatrixSet (Fin 2) (Fin 1) := mem_stiefel_basis_fin2_fin1 0
  have hY₀ : Y₀ ∈ stiefelMatrixSet (Fin 2) (Fin 1) := mem_stiefel_basis_fin2_fin1 1
  have hsmooth : TauCeti.HasLipschitzGrad 1 f grad :=
    hasLipschitzGrad_half_norm_sq_sub_inner ((2 : ℝ) • Z₀)
  have hZ₀_norm : ‖Z₀‖ = 1 := by
    have hsq := frobenius_norm_sq_of_mem_stiefelMatrixSet hZ₀
    simp only [Fintype.card_fin, Nat.cast_one] at hsq
    nlinarith [norm_nonneg Z₀]
  have hZ₀_min : IsLocalMinOn f (stiefelMatrixSet (Fin 2) (Fin 1)) Z₀ := by
    refine Filter.eventually_of_mem (U := stiefelMatrixSet (Fin 2) (Fin 1)) self_mem_nhdsWithin
      fun X hX ↦ ?_
    have hX_norm_sq : ‖X‖ ^ 2 = 1 := by simpa using frobenius_norm_sq_of_mem_stiefelMatrixSet hX
    have hX_norm : ‖X‖ = 1 := by nlinarith [norm_nonneg X]
    have hcs : ⟪Z₀, X⟫ ≤ 1 :=
      (real_inner_le_norm Z₀ X).trans_eq (by rw [hZ₀_norm, hX_norm, mul_one])
    have hfZ : f Z₀ = 1 / 2 - 2 := by
      dsimp only [f]
      rw [frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hZ₀_norm]
      norm_num
    have hfX : f X = 1 / 2 - 2 * ⟪Z₀, X⟫ := by
      dsimp only [f]; rw [hX_norm_sq, frobenius_inner_smul_left, RCLike.conj_to_real]
    linarith
  have hproj_Z₀ : stiefelTangentProj Z₀ (grad Z₀) = 0 :=
    stiefelTangentProj_eq_zero_of_isLocalMinOn hZ₀ hZ₀_min (hsmooth.hasFDerivAt Z₀)
  have hproj_Y₀ : stiefelTangentProj Y₀ (grad Y₀) = -(2 : ℝ) • Z₀ := by
    rw [show grad Y₀ = Y₀ - (2 : ℝ) • Z₀ from rfl, stiefelTangentProj_sub_right,
      stiefelTangentProj_smul_right]
    have hY₀_norm : Y₀ ∈ stiefelNormalSubspace Y₀ := by
      simpa only [Matrix.mul_one] using mul_mem_stiefelNormalSubspace_of_isSymm Y₀ isSymm_one
    have hZ₀_tan : Z₀ ∈ stiefelTangentSubspace Y₀ := by
      rw [mem_stiefelTangentSubspace_iff]
      ext i j; fin_cases i; fin_cases j; simp [Z₀, Y₀, Matrix.mul_apply, Function.swap]
    rw [(stiefelTangentProj_eq_zero_iff_mem_stiefelNormalSubspace hY₀ Y₀).mpr hY₀_norm,
      stiefelTangentProj_eq_self_of_mem hZ₀_tan, zero_sub, neg_smul]
  have hproj_Y₀_ne : stiefelTangentProj Y₀ (grad Y₀) ≠ 0 := fun h0 ↦ by
    rw [hproj_Y₀] at h0
    have h00 := congr_fun (congr_fun h0 0) 0
    simp [Z₀] at h00
  have hY₀_not_min : ¬ IsLocalMinOn f (stiefelMatrixSet (Fin 2) (Fin 1)) Y₀ := fun hmin ↦
    hproj_Y₀_ne (stiefelTangentProj_eq_zero_of_isLocalMinOn hY₀ hmin (hsmooth.hasFDerivAt Y₀))
  exact ⟨hZ₀, hY₀, hsmooth, hZ₀_min, hproj_Z₀, hproj_Y₀, hproj_Y₀_ne, hY₀_not_min⟩

end Witnesses

end Matrix
