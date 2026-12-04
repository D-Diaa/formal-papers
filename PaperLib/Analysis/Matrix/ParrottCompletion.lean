module

public import PaperLib.Analysis.Matrix.OperatorInterpolation

import PaperLib.Analysis.InnerProductSpace.DouglasFactorization
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Parrott Contractive Block Completion and Simultaneous Operator Interpolation

This module proves Parrott's $2 \times 2$ contractive block matrix completion theorem over `ℝ` in
the Euclidean `ℓ₂` operator norm (`Matrix.exists_fromBlocks_norm_le_iff`), deduces the simultaneous
primal–transpose bounded-norm linear operator interpolation theorem of Bousselmi, Hendrickx, and
Glineur (`Matrix.exists_norm_le_and_mul_eq_and_transpose_mul_eq_iff`), and specializes it to
symmetric operators spectrally bounded on a compact Loewner interval `[μ, L]`
(`Matrix.exists_isSymm_and_posSemidef_sub_and_mul_eq_iff`), together with explicit nontriviality and
hypothesis-sharpness witnesses.

## Main declarations

* `Matrix.exists_fromBlocks_norm_le_iff`: Parrott's contractive $2 \times 2$ block completion
  criterion for `0 ≤ L`: `∃ M₂₂, ‖fromBlocks M₁₁ M₁₂ M₂₁ M₂₂‖ ≤ L` holds if and only if
  `‖fromBlocks M₁₁ M₁₂ 0 0‖ ≤ L` and `‖fromBlocks M₁₁ 0 M₂₁ 0‖ ≤ L`.
* `Matrix.exists_norm_le_and_mul_eq_and_transpose_mul_eq_iff`: for `0 ≤ L`, there exists
  `M : Matrix m n ℝ` satisfying `‖M‖ ≤ L`, `M * X = Y`, and `Mᵀ * U = V` if and only if
  `Xᵀ * V = Yᵀ * U`, `(L ^ 2 • (Xᵀ * X) - Yᵀ * Y).PosSemidef`, and
  `(L ^ 2 • (Uᵀ * U) - Vᵀ * V).PosSemidef`.
* `Matrix.exists_isSymm_and_posSemidef_sub_and_mul_eq_iff`: for `μ ≤ L`, there exists a symmetric
  matrix `Q : Matrix d d ℝ` with `(Q - μ • 1).PosSemidef`, `(L • 1 - Q).PosSemidef`, and `Q * X = P`
  if and only if `Xᵀ * P = Pᵀ * X` and `((P - μ • X)ᵀ * (L • X - P)).PosSemidef`.
* `Matrix.exists_fromBlocks_norm_le_and_gt_zero_block`,
  `Matrix.posSemidef_and_not_exists_mul_eq_of_transpose_mul_ne`,
  `Matrix.posSemidef_and_not_exists_norm_le_of_neg`: explicit witness showing that `M₂₂ = 0` fails
  contractive completion on `(3/5, 4/5)` while `M₂₂ = -3/5` succeeds, and sharpness witnesses on
  `Fin 2` for `Xᵀ * V = Yᵀ * U` and `0 ≤ L`.
-/

public section

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder

namespace Matrix

/-! ### Private Euclidean `ℓ₂` norm, PSD square-root, and block helpers -/

section Helpers

private lemma euclidean_norm_sq_eq_dotProduct {n : Type*} [Fintype n]
    (u : EuclideanSpace ℝ n) : ‖u‖ ^ 2 = u.ofLp ⬝ᵥ u.ofLp := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq, Real.norm_eq_abs]

private lemma dotProduct_self_nonneg {n : Type*} [Fintype n] (x : n → ℝ) : 0 ≤ x ⬝ᵥ x := by
  rw [← euclidean_norm_sq_eq_dotProduct (WithLp.toLp 2 x)]
  exact sq_nonneg _

private lemma eq_zero_of_dotProduct_self_le_zero {n : Type*} [Fintype n] {x : n → ℝ}
    (hx : x ⬝ᵥ x ≤ 0) : x = 0 := by
  have hsq : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ n)‖ ^ 2 ≤ 0 := by
    rwa [euclidean_norm_sq_eq_dotProduct]
  have h0 : (WithLp.toLp 2 x : EuclideanSpace ℝ n) = 0 := by
    rw [← norm_eq_zero]
    nlinarith [norm_nonneg (WithLp.toLp 2 x : EuclideanSpace ℝ n)]
  exact congrArg WithLp.ofLp h0

private lemma l2_opNorm_le_iff_forall_dotProduct_mulVec_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {L : ℝ} (hL : 0 ≤ L) (A : Matrix m n ℝ) :
    ‖A‖ ≤ L ↔ ∀ x : n → ℝ, (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ L ^ 2 * (x ⬝ᵥ x) := by
  let T : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A
  have hT_norm : ‖A‖ = ‖T‖ := l2_opNorm_def A
  have hT_apply (x : n → ℝ) : (T (WithLp.toLp 2 x)).ofLp = A *ᵥ x := rfl
  rw [hT_norm, ContinuousLinearMap.opNorm_le_iff hL]
  constructor
  · intro h x
    have hx := h (WithLp.toLp 2 x)
    have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))).mpr hx
    rw [mul_pow, euclidean_norm_sq_eq_dotProduct, euclidean_norm_sq_eq_dotProduct, hT_apply] at hsq
    exact hsq
  · intro h u
    have hsq := h u.ofLp
    rw [← hT_apply u.ofLp, ← euclidean_norm_sq_eq_dotProduct (T u),
      ← euclidean_norm_sq_eq_dotProduct u, ← mul_pow] at hsq
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))).mp hsq

private lemma dotProduct_sum_elim {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    (u₁ v₁ : m₁ → ℝ) (u₂ v₂ : m₂ → ℝ) :
    Sum.elim u₁ u₂ ⬝ᵥ Sum.elim v₁ v₂ = u₁ ⬝ᵥ v₁ + u₂ ⬝ᵥ v₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma fromBlocks_norm_le_iff {m₁ m₂ n₁ n₂ : Type*} [Fintype m₁] [Fintype m₂]
    [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂] {L : ℝ} (hL : 0 ≤ L)
    (M₁₁ : Matrix m₁ n₁ ℝ) (M₁₂ : Matrix m₁ n₂ ℝ)
    (M₂₁ : Matrix m₂ n₁ ℝ) (M₂₂ : Matrix m₂ n₂ ℝ) :
    ‖Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂‖ ≤ L ↔
      ∀ (x₁ : n₁ → ℝ) (x₂ : n₂ → ℝ),
        (M₁₁ *ᵥ x₁ + M₁₂ *ᵥ x₂) ⬝ᵥ (M₁₁ *ᵥ x₁ + M₁₂ *ᵥ x₂) +
          (M₂₁ *ᵥ x₁ + M₂₂ *ᵥ x₂) ⬝ᵥ (M₂₁ *ᵥ x₁ + M₂₂ *ᵥ x₂) ≤
            L ^ 2 * (x₁ ⬝ᵥ x₁ + x₂ ⬝ᵥ x₂) := by
  rw [l2_opNorm_le_iff_forall_dotProduct_mulVec_le hL]
  constructor
  · intro h x₁ x₂
    have hx := h (Sum.elim x₁ x₂)
    rwa [fromBlocks_mulVec, dotProduct_sum_elim, dotProduct_sum_elim] at hx
  · intro h x
    have hx : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by
      ext (i | j) <;> rfl
    rw [hx, fromBlocks_mulVec, dotProduct_sum_elim, dotProduct_sum_elim]
    exact h (x ∘ Sum.inl) (x ∘ Sum.inr)

private lemma l2_opNorm_transpose {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (A : Matrix m n ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose A

private lemma posSemidef_real_iff_dotProduct {n : Type*} [Fintype n] {A : Matrix n n ℝ} :
    A.PosSemidef ↔ A.IsSymm ∧ ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (A *ᵥ x) := by
  rw [posSemidef_iff_dotProduct_mulVec, isHermitian_iff_isSymm]
  simp only [star_trivial]

private lemma cfc_sqrt_isSymm_and_sq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    (cfc Real.sqrt A).IsSymm ∧ cfc Real.sqrt A * cfc Real.sqrt A = A := by
  have hAsa : IsSelfAdjoint A := hA.isHermitian.isSelfAdjoint
  have hsqrt_sa : IsSelfAdjoint (cfc Real.sqrt A) := cfc_predicate Real.sqrt A
  have hsymm : (cfc Real.sqrt A).IsSymm :=
    isHermitian_iff_isSymm.mp (isHermitian_iff_isSelfAdjoint.mpr hsqrt_sa)
  have hmul : cfc Real.sqrt A * cfc Real.sqrt A = cfc (fun t : ℝ ↦ √t * √t) A :=
    (_root_.cfc_mul Real.sqrt Real.sqrt A
      (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)).symm
  have hcongr : cfc (fun t : ℝ ↦ √t * √t) A = cfc (fun x : ℝ ↦ x) A :=
    cfc_congr fun t ht ↦ Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hA.nonneg ht)
  rw [hmul, hcongr, cfc_id' ℝ A hAsa]
  exact ⟨hsymm, rfl⟩

private lemma dotProduct_mul_transpose_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (z : m → ℝ) :
    z ⬝ᵥ ((M * Mᵀ) *ᵥ z) = (Mᵀ *ᵥ z) ⬝ᵥ (Mᵀ *ᵥ z) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]

private lemma dotProduct_transpose_mul_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Mᵀ * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private lemma exists_contraction_unit_block {m₁ m₂ n₁ n₂ : Type*} [Fintype m₁] [Fintype m₂]
    [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (M₁₁ : Matrix m₁ n₁ ℝ) (M₁₂ : Matrix m₁ n₂ ℝ) (M₂₁ : Matrix m₂ n₁ ℝ)
    (hrow : ‖Matrix.fromBlocks M₁₁ M₁₂ (0 : Matrix m₂ n₁ ℝ) (0 : Matrix m₂ n₂ ℝ)‖ ≤ 1)
    (hcol : ‖Matrix.fromBlocks M₁₁ (0 : Matrix m₁ n₂ ℝ) M₂₁ (0 : Matrix m₂ n₂ ℝ)‖ ≤ 1) :
    ∃ M₂₂ : Matrix m₂ n₂ ℝ, ‖Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂‖ ≤ 1 := by
  classical
  have hrowT : ‖Matrix.fromBlocks M₁₁ᵀ (0 : Matrix n₁ m₂ ℝ) M₁₂ᵀ (0 : Matrix n₂ m₂ ℝ)‖ ≤ 1 := by
    have htr : (Matrix.fromBlocks M₁₁ M₁₂ (0 : Matrix m₂ n₁ ℝ) (0 : Matrix m₂ n₂ ℝ))ᵀ =
        Matrix.fromBlocks M₁₁ᵀ 0 M₁₂ᵀ 0 := by simp [fromBlocks_transpose]
    rw [← htr, l2_opNorm_transpose]; exact hrow
  have hrow_vec (z : m₁ → ℝ) :
      (M₁₁ᵀ *ᵥ z) ⬝ᵥ (M₁₁ᵀ *ᵥ z) + (M₁₂ᵀ *ᵥ z) ⬝ᵥ (M₁₂ᵀ *ᵥ z) ≤ z ⬝ᵥ z := by
    simpa using (fromBlocks_norm_le_iff zero_le_one M₁₁ᵀ (0 : Matrix n₁ m₂ ℝ)
      M₁₂ᵀ (0 : Matrix n₂ m₂ ℝ)).mp hrowT z 0
  have hcol_vec (x₁ : n₁ → ℝ) :
      (M₁₁ *ᵥ x₁) ⬝ᵥ (M₁₁ *ᵥ x₁) + (M₂₁ *ᵥ x₁) ⬝ᵥ (M₂₁ *ᵥ x₁) ≤ x₁ ⬝ᵥ x₁ := by
    simpa using (fromBlocks_norm_le_iff zero_le_one M₁₁ (0 : Matrix m₁ n₂ ℝ)
      M₂₁ (0 : Matrix m₂ n₂ ℝ)).mp hcol x₁ 0
  let A : Matrix m₁ m₁ ℝ := 1 - M₁₁ * M₁₁ᵀ
  let B : Matrix n₁ n₁ ℝ := 1 - M₁₁ᵀ * M₁₁
  have hA_quad (z : m₁ → ℝ) : z ⬝ᵥ (A *ᵥ z) = z ⬝ᵥ z - (M₁₁ᵀ *ᵥ z) ⬝ᵥ (M₁₁ᵀ *ᵥ z) := by
    dsimp only [A]; rw [sub_mulVec, one_mulVec, dotProduct_sub, dotProduct_mul_transpose_mulVec]
  have hB_quad (x₁ : n₁ → ℝ) : x₁ ⬝ᵥ (B *ᵥ x₁) = x₁ ⬝ᵥ x₁ - (M₁₁ *ᵥ x₁) ⬝ᵥ (M₁₁ *ᵥ x₁) := by
    dsimp only [B]; rw [sub_mulVec, one_mulVec, dotProduct_sub, dotProduct_transpose_mul_mulVec]
  have hA_psd : A.PosSemidef := posSemidef_real_iff_dotProduct.mpr
    ⟨by simp [A, IsSymm, transpose_sub, transpose_mul],
      fun z ↦ by rw [hA_quad]; linarith [hrow_vec z, dotProduct_self_nonneg (M₁₂ᵀ *ᵥ z)]⟩
  have hB_psd : B.PosSemidef := posSemidef_real_iff_dotProduct.mpr
    ⟨by simp [B, IsSymm, transpose_sub, transpose_mul],
      fun x₁ ↦ by rw [hB_quad]; linarith [hcol_vec x₁, dotProduct_self_nonneg (M₂₁ *ᵥ x₁)]⟩
  let Dstar : Matrix m₁ m₁ ℝ := cfc Real.sqrt A
  let D : Matrix n₁ n₁ ℝ := cfc Real.sqrt B
  obtain ⟨hDstar_symm, hDstar_sq⟩ := cfc_sqrt_isSymm_and_sq hA_psd
  obtain ⟨hD_symm, hD_sq⟩ := cfc_sqrt_isSymm_and_sq hB_psd
  have hDstar_eq : Dstarᵀ = Dstar := hDstar_symm.eq
  have hD_eq : Dᵀ = D := hD_symm.eq
  have hDstar_sq' : Dstar * Dstar = A := hDstar_sq
  have hD_sq' : D * D = B := hD_sq
  have hM₁₂_psd : ((1 : ℝ) ^ 2 • (Dstarᵀ * Dstar) - (M₁₂ᵀ)ᵀ * M₁₂ᵀ).PosSemidef := by
    rw [one_pow, one_smul, hDstar_eq, hDstar_sq', transpose_transpose]
    refine posSemidef_real_iff_dotProduct.mpr ⟨?_, fun z ↦ ?_⟩
    · exact hA_psd.isHermitian.isSymm.sub (by simp [IsSymm, transpose_mul])
    · rw [sub_mulVec, dotProduct_sub, hA_quad, dotProduct_mul_transpose_mulVec]
      linarith [hrow_vec z]
  obtain ⟨K₂t, hK₂t_norm, hK₂t_eq⟩ := (isNormBoundedInterpolable_iff _ _ _).mp
    ((isNormBoundedInterpolable_iff_posSemidef_real zero_le_one Dstar M₁₂ᵀ).mpr hM₁₂_psd)
  let K₂ : Matrix m₁ n₂ ℝ := K₂tᵀ
  have hK₂_norm : ‖K₂‖ ≤ 1 := by dsimp only [K₂]; rwa [l2_opNorm_transpose]
  have hM₁₂_eq : Dstar * K₂ = M₁₂ := by
    have htr := congrArg Matrix.transpose hK₂t_eq
    simpa only [transpose_mul, hDstar_eq, transpose_transpose, K₂] using htr
  have hM₂₁_psd : ((1 : ℝ) ^ 2 • (Dᵀ * D) - M₂₁ᵀ * M₂₁).PosSemidef := by
    rw [one_pow, one_smul, hD_eq, hD_sq']
    refine posSemidef_real_iff_dotProduct.mpr ⟨?_, fun x₁ ↦ ?_⟩
    · exact hB_psd.isHermitian.isSymm.sub (by simp [IsSymm, transpose_mul])
    · rw [sub_mulVec, dotProduct_sub, hB_quad, dotProduct_transpose_mul_mulVec]
      linarith [hcol_vec x₁]
  obtain ⟨K₁, hK₁_norm, hM₂₁_eq⟩ := (isNormBoundedInterpolable_iff _ _ _).mp
    ((isNormBoundedInterpolable_iff_posSemidef_real zero_le_one D M₂₁).mpr hM₂₁_psd)
  have h_intertwine : Dstar * M₁₁ = M₁₁ * D := by
    have hAB : A * M₁₁ = M₁₁ * B := by
      dsimp only [A, B]
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
    exact hA_psd.isHermitian.cfc_mul_eq_mul_cfc hB_psd.isHermitian hAB Real.sqrt
  refine ⟨-(K₁ * M₁₁ᵀ * K₂), (fromBlocks_norm_le_iff zero_le_one _ _ _ _).mpr fun x₁ x₂ ↦ ?_⟩
  let y : m₁ → ℝ := K₂ *ᵥ x₂
  have hy_le : y ⬝ᵥ y ≤ x₂ ⬝ᵥ x₂ := by
    simpa [one_pow, one_mul, y] using
      (l2_opNorm_le_iff_forall_dotProduct_mulVec_le zero_le_one K₂).mp hK₂_norm x₂
  have h1 : M₁₁ *ᵥ x₁ + M₁₂ *ᵥ x₂ = M₁₁ *ᵥ x₁ + Dstar *ᵥ y := by
    rw [← hM₁₂_eq, mulVec_mulVec]
  have h2 : M₂₁ *ᵥ x₁ + -(K₁ * M₁₁ᵀ * K₂) *ᵥ x₂ = K₁ *ᵥ (D *ᵥ x₁ - M₁₁ᵀ *ᵥ y) := by
    dsimp only [y]
    rw [← hM₂₁_eq, neg_mulVec, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
      ← mulVec_mulVec, mulVec_sub]
    abel
  have hK₁_le : (K₁ *ᵥ (D *ᵥ x₁ - M₁₁ᵀ *ᵥ y)) ⬝ᵥ (K₁ *ᵥ (D *ᵥ x₁ - M₁₁ᵀ *ᵥ y)) ≤
      (D *ᵥ x₁ - M₁₁ᵀ *ᵥ y) ⬝ᵥ (D *ᵥ x₁ - M₁₁ᵀ *ᵥ y) := by
    simpa [one_pow, one_mul] using
      (l2_opNorm_le_iff_forall_dotProduct_mulVec_le zero_le_one K₁).mp hK₁_norm
        (D *ᵥ x₁ - M₁₁ᵀ *ᵥ y)
  have hx₁_id : (M₁₁ *ᵥ x₁) ⬝ᵥ (M₁₁ *ᵥ x₁) + (D *ᵥ x₁) ⬝ᵥ (D *ᵥ x₁) = x₁ ⬝ᵥ x₁ := by
    have hD_dot : (D *ᵥ x₁) ⬝ᵥ (D *ᵥ x₁) = x₁ ⬝ᵥ (B *ᵥ x₁) := by
      rw [← dotProduct_transpose_mul_mulVec, hD_eq, hD_sq']
    rw [hD_dot, hB_quad]; ring
  have hy_id : (Dstar *ᵥ y) ⬝ᵥ (Dstar *ᵥ y) + (M₁₁ᵀ *ᵥ y) ⬝ᵥ (M₁₁ᵀ *ᵥ y) = y ⬝ᵥ y := by
    have hDs_dot : (Dstar *ᵥ y) ⬝ᵥ (Dstar *ᵥ y) = y ⬝ᵥ (A *ᵥ y) := by
      rw [← dotProduct_transpose_mul_mulVec, hDstar_eq, hDstar_sq']
    rw [hDs_dot, hA_quad]; ring
  have hcross : (M₁₁ *ᵥ x₁) ⬝ᵥ (Dstar *ᵥ y) = (D *ᵥ x₁) ⬝ᵥ (M₁₁ᵀ *ᵥ y) := by
    calc (M₁₁ *ᵥ x₁) ⬝ᵥ (Dstar *ᵥ y)
      _ = ((M₁₁ *ᵥ x₁) ᵥ* Dstar) ⬝ᵥ y := dotProduct_mulVec _ _ _
      _ = (Dstarᵀ *ᵥ (M₁₁ *ᵥ x₁)) ⬝ᵥ y := by rw [← mulVec_transpose]
      _ = ((Dstar * M₁₁) *ᵥ x₁) ⬝ᵥ y := by rw [hDstar_eq, mulVec_mulVec]
      _ = ((M₁₁ * D) *ᵥ x₁) ⬝ᵥ y := by rw [h_intertwine]
      _ = (M₁₁ *ᵥ (D *ᵥ x₁)) ⬝ᵥ y := by rw [← mulVec_mulVec]
      _ = ((D *ᵥ x₁) ᵥ* M₁₁ᵀ) ⬝ᵥ y := by rw [← vecMul_transpose]
      _ = (D *ᵥ x₁) ⬝ᵥ (M₁₁ᵀ *ᵥ y) := (dotProduct_mulVec _ _ _).symm
  have hexpand :
      (M₁₁ *ᵥ x₁ + Dstar *ᵥ y) ⬝ᵥ (M₁₁ *ᵥ x₁ + Dstar *ᵥ y) +
        (D *ᵥ x₁ - M₁₁ᵀ *ᵥ y) ⬝ᵥ (D *ᵥ x₁ - M₁₁ᵀ *ᵥ y) =
      ((M₁₁ *ᵥ x₁) ⬝ᵥ (M₁₁ *ᵥ x₁) + (D *ᵥ x₁) ⬝ᵥ (D *ᵥ x₁)) +
        ((Dstar *ᵥ y) ⬝ᵥ (Dstar *ᵥ y) + (M₁₁ᵀ *ᵥ y) ⬝ᵥ (M₁₁ᵀ *ᵥ y)) +
        2 * ((M₁₁ *ᵥ x₁) ⬝ᵥ (Dstar *ᵥ y) - (D *ᵥ x₁) ⬝ᵥ (M₁₁ᵀ *ᵥ y)) := by
    simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
      dotProduct_comm (Dstar *ᵥ y) (M₁₁ *ᵥ x₁), dotProduct_comm (M₁₁ᵀ *ᵥ y) (D *ᵥ x₁)]
    ring
  rw [h1, h2]
  linarith [hK₁_le, hexpand, hx₁_id, hy_id, hcross, hy_le]

end Helpers

/-! ### 1. Parrott's $2 \times 2$ Contractive Block Completion Theorem -/

/-- **Parrott's $2 \times 2$ Contractive Block Matrix Completion Theorem.**
For `0 ≤ L` and real blocks `M₁₁ : Matrix m₁ n₁ ℝ`, `M₁₂ : Matrix m₁ n₂ ℝ`, and
`M₂₁ : Matrix m₂ n₁ ℝ`, there exists a completion block `M₂₂ : Matrix m₂ n₂ ℝ` satisfying
`‖Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂‖ ≤ L` if and only if both the first block row and the first
block column have Euclidean `ℓ₂` operator norm at most `L`. -/
theorem exists_fromBlocks_norm_le_iff {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    {L : ℝ} (hL : 0 ≤ L) (M₁₁ : Matrix m₁ n₁ ℝ) (M₁₂ : Matrix m₁ n₂ ℝ)
    (M₂₁ : Matrix m₂ n₁ ℝ) :
    (∃ M₂₂ : Matrix m₂ n₂ ℝ, ‖Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂‖ ≤ L) ↔
      ‖Matrix.fromBlocks M₁₁ M₁₂ (0 : Matrix m₂ n₁ ℝ) (0 : Matrix m₂ n₂ ℝ)‖ ≤ L ∧
        ‖Matrix.fromBlocks M₁₁ (0 : Matrix m₁ n₂ ℝ) M₂₁ (0 : Matrix m₂ n₂ ℝ)‖ ≤ L := by
  constructor
  · rintro ⟨M₂₂, hM⟩
    have hM' := (fromBlocks_norm_le_iff hL M₁₁ M₁₂ M₂₁ M₂₂).mp hM
    refine ⟨(fromBlocks_norm_le_iff hL _ _ _ _).mpr fun x₁ x₂ ↦ ?_,
      (fromBlocks_norm_le_iff hL _ _ _ _).mpr fun x₁ x₂ ↦ ?_⟩
    · simp only [zero_mulVec, add_zero, dotProduct_zero]
      linarith [hM' x₁ x₂, dotProduct_self_nonneg (M₂₁ *ᵥ x₁ + M₂₂ *ᵥ x₂)]
    · simp only [zero_mulVec, add_zero]
      have hx₀ := hM' x₁ 0
      simp only [mulVec_zero, add_zero, zero_dotProduct] at hx₀
      have hnonneg : 0 ≤ L ^ 2 * (x₂ ⬝ᵥ x₂) :=
        mul_nonneg (sq_nonneg L) (dotProduct_self_nonneg x₂)
      linarith
  · rintro ⟨hrow, hcol⟩
    rcases eq_or_lt_of_le hL with rfl | hL_pos
    · refine ⟨0, (fromBlocks_norm_le_iff le_rfl _ _ _ _).mpr fun x₁ x₂ ↦ ?_⟩
      have hr := (fromBlocks_norm_le_iff le_rfl _ _ _ _).mp hrow x₁ x₂
      have hc := (fromBlocks_norm_le_iff le_rfl _ _ _ _).mp hcol x₁ 0
      simp only [zero_mulVec, add_zero, dotProduct_zero, zero_pow (by decide : 2 ≠ 0),
        zero_mul] at hr hc ⊢
      have h₂₁_le : (M₂₁ *ᵥ x₁) ⬝ᵥ (M₂₁ *ᵥ x₁) ≤ 0 :=
        by linarith [dotProduct_self_nonneg (M₁₁ *ᵥ x₁)]
      linarith
    · have hL_ne : L ≠ 0 := hL_pos.ne'
      have hscale_row :
          ‖Matrix.fromBlocks (L⁻¹ • M₁₁) (L⁻¹ • M₁₂)
            (0 : Matrix m₂ n₁ ℝ) (0 : Matrix m₂ n₂ ℝ)‖ ≤ 1 := by
        have hsmul : Matrix.fromBlocks (L⁻¹ • M₁₁) (L⁻¹ • M₁₂)
            (0 : Matrix m₂ n₁ ℝ) (0 : Matrix m₂ n₂ ℝ) =
            L⁻¹ • Matrix.fromBlocks M₁₁ M₁₂ 0 0 := by
          ext (i | i) (j | j) <;> simp
        rw [hsmul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL)]
        exact (mul_le_mul_of_nonneg_left hrow (inv_nonneg.mpr hL)).trans_eq (inv_mul_cancel₀ hL_ne)
      have hscale_col :
          ‖Matrix.fromBlocks (L⁻¹ • M₁₁) (0 : Matrix m₁ n₂ ℝ)
            (L⁻¹ • M₂₁) (0 : Matrix m₂ n₂ ℝ)‖ ≤ 1 := by
        have hsmul : Matrix.fromBlocks (L⁻¹ • M₁₁) (0 : Matrix m₁ n₂ ℝ)
            (L⁻¹ • M₂₁) (0 : Matrix m₂ n₂ ℝ) =
            L⁻¹ • Matrix.fromBlocks M₁₁ 0 M₂₁ 0 := by
          ext (i | i) (j | j) <;> simp
        rw [hsmul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL)]
        exact (mul_le_mul_of_nonneg_left hcol (inv_nonneg.mpr hL)).trans_eq (inv_mul_cancel₀ hL_ne)
      obtain ⟨N₂₂, hN₂₂⟩ :=
        exists_contraction_unit_block (L⁻¹ • M₁₁) (L⁻¹ • M₁₂) (L⁻¹ • M₂₁) hscale_row hscale_col
      refine ⟨L • N₂₂, ?_⟩
      have hsmul : Matrix.fromBlocks M₁₁ M₁₂ M₂₁ (L • N₂₂) =
          L • Matrix.fromBlocks (L⁻¹ • M₁₁) (L⁻¹ • M₁₂) (L⁻¹ • M₂₁) N₂₂ := by
        ext (i | i) (j | j) <;> simp [← mul_assoc, mul_inv_cancel₀ hL_ne]
      rw [hsmul, norm_smul, Real.norm_of_nonneg hL]
      exact (mul_le_mul_of_nonneg_left hN₂₂ hL).trans_eq (mul_one L)

/-! ### 2. Bousselmi–Hendrickx–Glineur Simultaneous Linear Operator Interpolation -/

section SimultaneousInterpolation

private noncomputable def subspaceOrthoMatrix {n : Type*} [Fintype n]
    (S : Submodule ℝ (EuclideanSpace ℝ n)) :
    Matrix n (Fin (Module.finrank ℝ S) ⊕ Fin (Module.finrank ℝ ↥(Sᗮ))) ℝ :=
  let b₁ := stdOrthonormalBasis ℝ S
  let b₂ := stdOrthonormalBasis ℝ ↥(Sᗮ)
  Matrix.of fun i j ↦ Sum.elim (fun k ↦ (b₁ k : EuclideanSpace ℝ n).ofLp i)
    (fun k ↦ (b₂ k : EuclideanSpace ℝ n).ofLp i) j

private lemma transpose_mul_subspaceOrthoMatrix {n : Type*} [Fintype n]
    (S : Submodule ℝ (EuclideanSpace ℝ n)) :
    (subspaceOrthoMatrix S)ᵀ * subspaceOrthoMatrix S = 1 := by
  let b₁ := stdOrthonormalBasis ℝ S
  let b₂ := stdOrthonormalBasis ℝ ↥(Sᗮ)
  have h_inner_eq {u v : EuclideanSpace ℝ n} :
      (∑ r : n, u.ofLp r * v.ofLp r) = ⟪u, v⟫_ℝ := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [RCLike.inner_apply, mul_comm]
  refine Matrix.ext fun i j ↦ ?_
  rcases i with k₁ | k₁ <;> rcases j with k₂ | k₂
  · simp only [subspaceOrthoMatrix, Matrix.mul_apply, transpose_apply, of_apply, Sum.elim_inl,
      Matrix.one_apply, Sum.inl.injEq, h_inner_eq, ← Submodule.coe_inner]
    exact orthonormal_iff_ite.mp b₁.orthonormal k₁ k₂
  · simp only [subspaceOrthoMatrix, Matrix.mul_apply, transpose_apply, of_apply, Sum.elim_inl,
      Sum.elim_inr, Matrix.one_apply, reduceCtorEq, ↓reduceIte, h_inner_eq]
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal' S _).mp (b₂ k₂).2 _ (b₁ k₁).2
  · simp only [subspaceOrthoMatrix, Matrix.mul_apply, transpose_apply, of_apply, Sum.elim_inl,
      Sum.elim_inr, Matrix.one_apply, reduceCtorEq, ↓reduceIte, h_inner_eq]
    exact (Submodule.mem_orthogonal' S _).mp (b₂ k₁).2 _ (b₁ k₂).2
  · simp only [subspaceOrthoMatrix, Matrix.mul_apply, transpose_apply, of_apply, Sum.elim_inr,
      Matrix.one_apply, Sum.inr.injEq, h_inner_eq, ← Submodule.coe_inner]
    exact orthonormal_iff_ite.mp b₂.orthonormal k₁ k₂

private lemma starProjection_eq_sum_stdOrthonormalBasis {n : Type*} [Fintype n]
    (T : Submodule ℝ (EuclideanSpace ℝ n)) (v : EuclideanSpace ℝ n) :
    T.starProjection v = ∑ k, ⟪(stdOrthonormalBasis ℝ T k : EuclideanSpace ℝ n), v⟫_ℝ •
      (stdOrthonormalBasis ℝ T k : EuclideanSpace ℝ n) := by
  let b := stdOrthonormalBasis ℝ T
  have hcoe := congrArg Subtype.val (b.sum_repr (T.orthogonalProjectionOnto v))
  rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_sum] at hcoe
  rw [← hcoe]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Submodule.coe_smul_of_tower, b.repr_apply_apply]
  congr 1
  have horth : ⟪(b k : EuclideanSpace ℝ n), v - T.starProjection v⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal' T _).mp (Submodule.sub_starProjection_mem_orthogonal v) _
      (b k).2
  exact (sub_eq_zero.mp
    (inner_sub_right (𝕜 := ℝ) (b k : EuclideanSpace ℝ n) v (T.starProjection v) ▸ horth)).symm

private lemma subspaceOrthoMatrix_mul_transpose {n : Type*} [Fintype n] [DecidableEq n]
    (S : Submodule ℝ (EuclideanSpace ℝ n)) :
    subspaceOrthoMatrix S * (subspaceOrthoMatrix S)ᵀ = 1 := by
  have h_act (v : EuclideanSpace ℝ n) :
      (subspaceOrthoMatrix S * (subspaceOrthoMatrix S)ᵀ) *ᵥ v.ofLp = v.ofLp := by
    have hdecomp : (S.starProjection v : EuclideanSpace ℝ n) + Sᗮ.starProjection v = v := by
      have hid := DFunLike.congr_fun
        (Submodule.id_eq_sum_starProjection_self_orthogonalComplement (K := S)) v
      simp only [add_apply, ContinuousLinearMap.id_apply] at hid
      exact hid.symm
    ext i
    have hi := congrArg (fun w : EuclideanSpace ℝ n ↦ w.ofLp i) hdecomp
    rw [starProjection_eq_sum_stdOrthonormalBasis S v,
      starProjection_eq_sum_stdOrthonormalBasis Sᗮ v] at hi
    rw [← hi, ← mulVec_mulVec]
    simp only [subspaceOrthoMatrix, mulVec, dotProduct, transpose_apply, of_apply,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, PiLp.add_apply, WithLp.ofLp_sum,
      Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_
    · rw [mul_comm]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    · rw [mul_comm]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  refine Matrix.ext fun i j ↦ ?_
  have hij := congrFun (h_act (EuclideanSpace.single j 1)) i
  rw [Matrix.one_apply]
  simpa [mulVec, dotProduct, Pi.single_apply] using hij

private lemma l2_opNorm_le_one_of_transpose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {Q : Matrix m n ℝ} (hQ : Qᵀ * Q = 1) : ‖Q‖ ≤ 1 := by
  refine (l2_opNorm_le_iff_forall_dotProduct_mulVec_le zero_le_one Q).mpr fun x ↦ ?_
  have hdot : (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hQ, one_mulVec]
  rw [hdot, one_pow, one_mul]

/-- **Simultaneous Primal–Transpose Bounded-Norm Linear Operator Interpolation**
(Bousselmi–Hendrickx–Glineur, Theorem 3.1). For `0 ≤ L` and real matrices `X : Matrix n N₁ ℝ`,
`Y : Matrix m N₁ ℝ`, `U : Matrix m N₂ ℝ`, and `V : Matrix n N₂ ℝ`, there exists
`M : Matrix m n ℝ` satisfying `‖M‖ ≤ L`, `M * X = Y`, and `Mᵀ * U = V` if and only if
`Xᵀ * V = Yᵀ * U`, `(L ^ 2 • (Xᵀ * X) - Yᵀ * Y).PosSemidef`, and
`(L ^ 2 • (Uᵀ * U) - Vᵀ * V).PosSemidef`. -/
theorem exists_norm_le_and_mul_eq_and_transpose_mul_eq_iff {m n N₁ N₂ : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [Finite N₁] [Finite N₂]
    {L : ℝ} (hL : 0 ≤ L) (X : Matrix n N₁ ℝ) (Y : Matrix m N₁ ℝ)
    (U : Matrix m N₂ ℝ) (V : Matrix n N₂ ℝ) :
    (∃ M : Matrix m n ℝ, ‖M‖ ≤ L ∧ M * X = Y ∧ Mᵀ * U = V) ↔
      Xᵀ * V = Yᵀ * U ∧
        (L ^ 2 • (Xᵀ * X) - Yᵀ * Y).PosSemidef ∧
        (L ^ 2 • (Uᵀ * U) - Vᵀ * V).PosSemidef := by
  classical
  have := Fintype.ofFinite N₁
  have := Fintype.ofFinite N₂
  constructor
  · rintro ⟨M, hM, hMX, hMU⟩
    refine ⟨by rw [← hMU, ← Matrix.mul_assoc, ← transpose_mul, hMX],
      (isNormBoundedInterpolable_iff_posSemidef_real hL X Y).mp
        (isNormBoundedInterpolable_iff _ _ _ |>.mpr ⟨M, hM, hMX⟩),
      (isNormBoundedInterpolable_iff_posSemidef_real hL U V).mp
        (isNormBoundedInterpolable_iff _ _ _ |>.mpr ⟨Mᵀ, ?_, hMU⟩)⟩
    rwa [l2_opNorm_transpose]
  · rintro ⟨hXV, hXY, hUV⟩
    obtain ⟨M₁, hM₁_norm, hM₁X⟩ := (isNormBoundedInterpolable_iff _ _ _).mp
      ((isNormBoundedInterpolable_iff_posSemidef_real hL X Y).mpr hXY)
    obtain ⟨M₂t, hM₂t_norm, hM₂tU⟩ := (isNormBoundedInterpolable_iff _ _ _).mp
      ((isNormBoundedInterpolable_iff_posSemidef_real hL U V).mpr hUV)
    let M₂ : Matrix m n ℝ := M₂tᵀ
    have hM₂_norm : ‖M₂‖ ≤ L := by dsimp only [M₂]; rwa [l2_opNorm_transpose]
    have hM₂U : M₂ᵀ * U = V := by simpa [M₂] using hM₂tU
    have hUX : Uᵀ * M₁ * X = Uᵀ * M₂ * X := by
      calc Uᵀ * M₁ * X
        _ = Uᵀ * Y := by rw [Matrix.mul_assoc, hM₁X]
        _ = (Yᵀ * U)ᵀ := by simp [transpose_mul]
        _ = (Xᵀ * V)ᵀ := by rw [hXV]
        _ = (M₂ᵀ * U)ᵀ * X := by rw [← hM₂U]; simp [transpose_mul]
        _ = Uᵀ * M₂ * X := by simp [transpose_mul, Matrix.mul_assoc]
    let SX : Submodule ℝ (EuclideanSpace ℝ n) := LinearMap.range X.toEuclideanLin
    let SU : Submodule ℝ (EuclideanSpace ℝ m) := LinearMap.range U.toEuclideanLin
    let Qn := subspaceOrthoMatrix SX
    let Qm := subspaceOrthoMatrix SU
    have hQnT_Qn : Qnᵀ * Qn = 1 := transpose_mul_subspaceOrthoMatrix SX
    have hQn_QnT : Qn * Qnᵀ = 1 := subspaceOrthoMatrix_mul_transpose SX
    have hQmT_Qm : Qmᵀ * Qm = 1 := transpose_mul_subspaceOrthoMatrix SU
    have hQm_QmT : Qm * Qmᵀ = 1 := subspaceOrthoMatrix_mul_transpose SU
    have hQn_norm : ‖Qn‖ ≤ 1 := l2_opNorm_le_one_of_transpose_mul_self hQnT_Qn
    have hQnT_norm : ‖Qnᵀ‖ ≤ 1 := by rw [l2_opNorm_transpose]; exact hQn_norm
    have hQm_norm : ‖Qm‖ ≤ 1 := l2_opNorm_le_one_of_transpose_mul_self hQmT_Qm
    have hQmT_norm : ‖Qmᵀ‖ ≤ 1 := by rw [l2_opNorm_transpose]; exact hQm_norm
    have h_conj_norm {M' : Matrix m n ℝ} (hM' : ‖M'‖ ≤ L) : ‖Qmᵀ * M' * Qn‖ ≤ L := by
      calc ‖Qmᵀ * M' * Qn‖
        _ ≤ (‖Qmᵀ‖ * ‖M'‖) * ‖Qn‖ :=
            (l2_opNorm_mul _ _).trans
              (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
        _ ≤ (1 * L) * 1 :=
            mul_le_mul (mul_le_mul hQmT_norm hM' (norm_nonneg _) zero_le_one)
              hQn_norm (norm_nonneg _) (by linarith)
        _ = L := by ring
    let B₁ := Qmᵀ * M₁ * Qn
    let B₂ := Qmᵀ * M₂ * Qn
    have hB₁_norm : ‖B₁‖ ≤ L := h_conj_norm hM₁_norm
    have hB₂_norm : ‖B₂‖ ≤ L := h_conj_norm hM₂_norm
    let C₁₁ := B₁.toBlocks₁₁
    let C₂₁ := B₁.toBlocks₂₁
    let C₁₂ := B₂.toBlocks₁₂
    have hC₁₁_eq : B₂.toBlocks₁₁ = C₁₁ := by
      ext i j
      obtain ⟨wu, hwu⟩ := (stdOrthonormalBasis ℝ SU i).2
      obtain ⟨wx, hwx⟩ := (stdOrthonormalBasis ℝ SX j).2
      have hcol_u : (fun r ↦ Qm r (.inl i)) = U *ᵥ wu.ofLp := by
        ext r; simpa [Qm, subspaceOrthoMatrix] using
          (congrArg (fun z : EuclideanSpace ℝ m ↦ z.ofLp r) hwu).symm
      have hcol_x : (fun s ↦ Qn s (.inl j)) = X *ᵥ wx.ofLp := by
        ext s; simpa [Qn, subspaceOrthoMatrix] using
          (congrArg (fun z : EuclideanSpace ℝ n ↦ z.ofLp s) hwx).symm
      have hentry (M' : Matrix m n ℝ) :
          (Qmᵀ * M' * Qn) (.inl i) (.inl j) = wu.ofLp ⬝ᵥ ((Uᵀ * M' * X) *ᵥ wx.ofLp) := by
        calc (Qmᵀ * M' * Qn) (.inl i) (.inl j)
          _ = (fun r ↦ Qm r (.inl i)) ⬝ᵥ (M' *ᵥ fun s ↦ Qn s (.inl j)) := by
              simp only [Matrix.mul_apply, transpose_apply, mulVec, dotProduct, Finset.mul_sum,
                Finset.sum_mul, mul_assoc]
              exact Finset.sum_comm
          _ = (U *ᵥ wu.ofLp) ⬝ᵥ (M' *ᵥ (X *ᵥ wx.ofLp)) := by rw [hcol_u, hcol_x]
          _ = wu.ofLp ⬝ᵥ ((Uᵀ * M' * X) *ᵥ wx.ofLp) := by
              rw [mulVec_mulVec, dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul,
                ← Matrix.mul_assoc, ← dotProduct_mulVec]
      change (Qmᵀ * M₂ * Qn) (.inl i) (.inl j) = (Qmᵀ * M₁ * Qn) (.inl i) (.inl j)
      rw [hentry M₂, hentry M₁, hUX]
    have hcol_bound : ‖Matrix.fromBlocks C₁₁
        (0 : Matrix (Fin (Module.finrank ℝ SU)) (Fin (Module.finrank ℝ ↥(SXᗮ))) ℝ) C₂₁
        (0 : Matrix (Fin (Module.finrank ℝ ↥(SUᗮ))) (Fin (Module.finrank ℝ ↥(SXᗮ))) ℝ)‖ ≤ L := by
      have hB₁' := (fromBlocks_norm_le_iff hL B₁.toBlocks₁₁ B₁.toBlocks₁₂
        B₁.toBlocks₂₁ B₁.toBlocks₂₂).mp (by simpa [fromBlocks_toBlocks] using hB₁_norm)
      refine (fromBlocks_norm_le_iff hL C₁₁ _ C₂₁ _).mpr fun x₁ x₂ ↦ ?_
      have hx₀ := hB₁' x₁ 0
      simp only [mulVec_zero, add_zero, zero_mulVec, zero_dotProduct] at hx₀ ⊢
      linarith [mul_nonneg (sq_nonneg L) (dotProduct_self_nonneg x₂)]
    have hrow_bound : ‖Matrix.fromBlocks C₁₁ C₁₂
        (0 : Matrix (Fin (Module.finrank ℝ ↥(SUᗮ))) (Fin (Module.finrank ℝ SX)) ℝ)
        (0 : Matrix (Fin (Module.finrank ℝ ↥(SUᗮ))) (Fin (Module.finrank ℝ ↥(SXᗮ))) ℝ)‖ ≤ L := by
      have hB₂' := (fromBlocks_norm_le_iff hL B₂.toBlocks₁₁ B₂.toBlocks₁₂
        B₂.toBlocks₂₁ B₂.toBlocks₂₂).mp (by simpa [fromBlocks_toBlocks] using hB₂_norm)
      rw [hC₁₁_eq] at hB₂'
      refine (fromBlocks_norm_le_iff hL C₁₁ C₁₂ _ _).mpr fun x₁ x₂ ↦ ?_
      simp only [zero_mulVec, add_zero, dotProduct_zero]
      linarith [hB₂' x₁ x₂, dotProduct_self_nonneg (B₂.toBlocks₂₁ *ᵥ x₁ + B₂.toBlocks₂₂ *ᵥ x₂)]
    obtain ⟨C₂₂, hC_norm⟩ := (exists_fromBlocks_norm_le_iff hL C₁₁ C₁₂ C₂₁).mpr
      ⟨hrow_bound, hcol_bound⟩
    let C := Matrix.fromBlocks C₁₁ C₁₂ C₂₁ C₂₂
    let M : Matrix m n ℝ := Qm * C * Qnᵀ
    have hM_norm : ‖M‖ ≤ L := by
      calc ‖Qm * C * Qnᵀ‖
        _ ≤ (‖Qm‖ * ‖C‖) * ‖Qnᵀ‖ :=
            (l2_opNorm_mul _ _).trans
              (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
        _ ≤ (1 * L) * 1 :=
            mul_le_mul (mul_le_mul hQm_norm hC_norm (norm_nonneg _) zero_le_one)
              hQnT_norm (norm_nonneg _) (by linarith)
        _ = L := by ring
    have hQnTX_inr (k : Fin (Module.finrank ℝ ↥(SXᗮ))) (l : N₁) :
        (Qnᵀ * X) (.inr k) l = 0 := by
      have hmem : X.toEuclideanLin (EuclideanSpace.single l 1) ∈ SX := ⟨_, rfl⟩
      have horth := (Submodule.mem_orthogonal' SX _).mp (stdOrthonormalBasis ℝ ↥(SXᗮ) k).2
        _ hmem
      simp only [Matrix.mul_apply, transpose_apply]
      rw [real_inner_comm, PiLp.inner_apply] at horth
      simpa [Qn, subspaceOrthoMatrix, RCLike.inner_apply,
        Matrix.toEuclideanLin, mulVec, dotProduct, Pi.single_apply] using horth
    have hQmTU_inr (k : Fin (Module.finrank ℝ ↥(SUᗮ))) (l : N₂) :
        (Qmᵀ * U) (.inr k) l = 0 := by
      have hmem : U.toEuclideanLin (EuclideanSpace.single l 1) ∈ SU := ⟨_, rfl⟩
      have horth := (Submodule.mem_orthogonal' SU _).mp (stdOrthonormalBasis ℝ ↥(SUᗮ) k).2
        _ hmem
      simp only [Matrix.mul_apply, transpose_apply]
      rw [real_inner_comm, PiLp.inner_apply] at horth
      simpa [Qm, subspaceOrthoMatrix, RCLike.inner_apply,
        Matrix.toEuclideanLin, mulVec, dotProduct, Pi.single_apply] using horth
    have hCX : C * (Qnᵀ * X) = B₁ * (Qnᵀ * X) := by
      ext (i | i) l <;>
      · rw [Matrix.mul_apply, Matrix.mul_apply]
        simp [C, C₁₁, C₂₁, Fintype.sum_sum_type, hQnTX_inr, toBlocks₁₁, toBlocks₂₁]
    have hCTU : Cᵀ * (Qmᵀ * U) = B₂ᵀ * (Qmᵀ * U) := by
      ext (j | j) l
      · have h11 : ∀ i, B₂ (.inl i) (.inl j) = C₁₁ i j := fun i ↦
          congrFun (congrFun hC₁₁_eq i) j
        rw [Matrix.mul_apply, Matrix.mul_apply]
        simp [C, C₁₁, Fintype.sum_sum_type, hQmTU_inr, h11]
      · rw [Matrix.mul_apply, Matrix.mul_apply]
        simp [C, C₁₂, Fintype.sum_sum_type, hQmTU_inr, toBlocks₁₂]
    refine ⟨M, hM_norm, ?_, ?_⟩
    · calc M * X
        _ = Qm * (C * (Qnᵀ * X)) := by simp only [M, Matrix.mul_assoc]
        _ = (Qm * Qmᵀ) * M₁ * (Qn * Qnᵀ) * X := by rw [hCX]; simp only [B₁, Matrix.mul_assoc]
        _ = Y := by rw [hQm_QmT, Matrix.one_mul, hQn_QnT, Matrix.mul_one, hM₁X]
    · have hMT : Mᵀ = Qn * Cᵀ * Qmᵀ := by simp [M, transpose_mul, Matrix.mul_assoc]
      calc Mᵀ * U
        _ = Qn * (Cᵀ * (Qmᵀ * U)) := by rw [hMT]; simp only [Matrix.mul_assoc]
        _ = (Qn * Qnᵀ) * M₂ᵀ * (Qm * Qmᵀ) * U := by
            rw [hCTU]; simp only [B₂, transpose_mul, transpose_transpose, Matrix.mul_assoc]
        _ = V := by rw [hQn_QnT, Matrix.one_mul, hQm_QmT, Matrix.mul_one, hM₂U]

end SimultaneousInterpolation

/-! ### 3. Symmetric Interval Operator Interpolation -/

/-- **Symmetric Interval Operator Interpolation.**
For `μ ≤ L` and real matrices `X P : Matrix d N ℝ`, there exists a symmetric matrix
`Q : Matrix d d ℝ` satisfying `(Q - μ • 1).PosSemidef`, `(L • 1 - Q).PosSemidef`, and `Q * X = P`
if and only if `Xᵀ * P = Pᵀ * X` and `((P - μ • X)ᵀ * (L • X - P)).PosSemidef`. -/
theorem exists_isSymm_and_posSemidef_sub_and_mul_eq_iff {d N : Type*}
    [Fintype d] [DecidableEq d] [Finite N] {μ L : ℝ} (hμL : μ ≤ L)
    (X P : Matrix d N ℝ) :
    (∃ Q : Matrix d d ℝ,
        Q.IsSymm ∧ (Q - μ • 1).PosSemidef ∧ (L • 1 - Q).PosSemidef ∧ Q * X = P) ↔
      Xᵀ * P = Pᵀ * X ∧ ((P - μ • X)ᵀ * (L • X - P)).PosSemidef := by
  classical
  have := Fintype.ofFinite N
  constructor
  · rintro ⟨Q, hQ_symm, hQμ, hLQ, rfl⟩
    have hXP : Xᵀ * (Q * X) = (Q * X)ᵀ * X := by
      simp [transpose_mul, hQ_symm.eq, Matrix.mul_assoc]
    refine ⟨hXP, ?_⟩
    let S := cfc Real.sqrt (Q - μ • 1)
    obtain ⟨hS_symm, hS_sq⟩ := cfc_sqrt_isSymm_and_sq hQμ
    have hS_eq : Sᵀ = S := hS_symm.eq
    have hS_sq' : S * S = Q - μ • 1 := hS_sq
    have hcomm : (Q - μ • 1) * (L • 1 - Q) = (L • 1 - Q) * (Q - μ • 1) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]
      module
    have hS_comm : S * (L • 1 - Q) = (L • 1 - Q) * S :=
      hQμ.isHermitian.cfc_mul_eq_mul_cfc hQμ.isHermitian hcomm Real.sqrt
    have hprod : (Q * X - μ • X)ᵀ * (L • X - Q * X) = (S * X)ᵀ * (L • 1 - Q) * (S * X) := by
      have h1 : Q * X - μ • X = (Q - μ • 1) * X := by
        rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
      have h2 : L • X - Q * X = (L • 1 - Q) * X := by
        rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
      rw [h1, h2, transpose_mul, hQμ.isHermitian.isSymm.eq, ← hS_sq']
      calc Xᵀ * (S * S) * ((L • 1 - Q) * X)
        _ = Xᵀ * S * (S * (L • 1 - Q)) * X := by simp only [Matrix.mul_assoc]
        _ = Xᵀ * S * ((L • 1 - Q) * S) * X := by rw [hS_comm]
        _ = (S * X)ᵀ * (L • 1 - Q) * (S * X) := by
            simp only [transpose_mul, hS_eq, Matrix.mul_assoc]
    rw [hprod]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hLQ.conjTranspose_mul_mul_same (S * X)
  · rintro ⟨hXP, hPSD⟩
    let c : ℝ := (L + μ) / 2
    let r : ℝ := (L - μ) / 2
    have hr : 0 ≤ r := by dsimp only [r]; linarith
    let W : Matrix d N ℝ := P - c • X
    have hXW : Xᵀ * W = Wᵀ * X := by
      dsimp only [W]
      rw [Matrix.mul_sub, Matrix.mul_smul, transpose_sub, transpose_smul, Matrix.sub_mul,
        Matrix.smul_mul, hXP]
    have h_ident : r ^ 2 • (Xᵀ * X) - Wᵀ * W = (P - μ • X)ᵀ * (L • X - P) := by
      have hPμ : P - μ • X = W + r • X := by dsimp only [W, c, r]; ext i j; simp; ring
      have hLP : L • X - P = r • X - W := by dsimp only [W, c, r]; ext i j; simp; ring
      simp only [hPμ, hLP, transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_sub,
        Matrix.smul_mul, Matrix.mul_smul, hXW]
      module
    have hrW : (r ^ 2 • (Xᵀ * X) - Wᵀ * W).PosSemidef := h_ident.symm ▸ hPSD
    obtain ⟨M, hM_norm, hMX, hMTX⟩ :=
      (exists_norm_le_and_mul_eq_and_transpose_mul_eq_iff hr X W X W).mpr ⟨hXW, hrW, hrW⟩
    let R : Matrix d d ℝ := (1 / 2 : ℝ) • (M + Mᵀ)
    let Q : Matrix d d ℝ := R + c • 1
    have hR_symm : R.IsSymm := by
      dsimp only [R]; rw [IsSymm, transpose_smul, transpose_add, transpose_transpose, add_comm]
    have hQ_symm : Q.IsSymm := hR_symm.add (isSymm_one.smul c)
    have hR_norm : ‖R‖ ≤ r := by
      dsimp only [R]
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hadd : ‖M + Mᵀ‖ ≤ ‖M‖ + ‖Mᵀ‖ := norm_add_le M Mᵀ
      rw [l2_opNorm_transpose] at hadd; linarith
    have hR_quad (x : d → ℝ) : |x ⬝ᵥ (R *ᵥ x)| ≤ r * (x ⬝ᵥ x) := by
      let u : EuclideanSpace ℝ d := WithLp.toLp 2 x
      let v : EuclideanSpace ℝ d := WithLp.toLp 2 (R *ᵥ x)
      have huv : x ⬝ᵥ (R *ᵥ x) = ⟪u, v⟫_ℝ := by
        rw [PiLp.inner_apply, dotProduct]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [u, v, RCLike.inner_apply, mul_comm]
      have hv_le : ‖v‖ ≤ r * ‖u‖ := by
        have hsq := (l2_opNorm_le_iff_forall_dotProduct_mulVec_le hr R).mp hR_norm x
        rw [← euclidean_norm_sq_eq_dotProduct v, ← euclidean_norm_sq_eq_dotProduct u,
          ← mul_pow] at hsq
        exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).mp hsq
      rw [huv]
      calc |⟪u, v⟫_ℝ|
        _ ≤ ‖u‖ * (r * ‖u‖) :=
            (abs_real_inner_le_norm u v).trans (mul_le_mul_of_nonneg_left hv_le (norm_nonneg u))
        _ = r * (x ⬝ᵥ x) := by rw [← euclidean_norm_sq_eq_dotProduct]; ring
    refine ⟨Q, hQ_symm, ?_, ?_, ?_⟩
    · refine posSemidef_real_iff_dotProduct.mpr ⟨hQ_symm.sub (isSymm_one.smul μ), fun x ↦ ?_⟩
      have hQμ_eq : Q - μ • 1 = R + r • 1 := by dsimp only [Q, c, r]; ext i j; simp; ring
      have hmv : (R + r • 1) *ᵥ x = R *ᵥ x + r • x := by
        rw [add_mulVec, smul_mulVec r 1 x, one_mulVec]
      rw [hQμ_eq, hmv, dotProduct_add, dotProduct_smul, smul_eq_mul]
      linarith [(abs_le.mp (hR_quad x)).1]
    · refine posSemidef_real_iff_dotProduct.mpr ⟨(isSymm_one.smul L).sub hQ_symm, fun x ↦ ?_⟩
      have hLQ_eq : L • 1 - Q = r • 1 - R := by dsimp only [Q, c, r]; ext i j; simp; ring
      have hmv : (r • 1 - R) *ᵥ x = r • x - R *ᵥ x := by
        rw [sub_mulVec, smul_mulVec r 1 x, one_mulVec]
      rw [hLQ_eq, hmv, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      linarith [(abs_le.mp (hR_quad x)).2]
    · calc Q * X
        _ = (1 / 2 : ℝ) • (M * X + Mᵀ * X) + c • X := by
            dsimp only [Q, R]
            rw [Matrix.add_mul, Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
        _ = (1 / 2 : ℝ) • (W + W) + c • X := by rw [hMX, hMTX]
        _ = P := by dsimp only [W]; ext i j; simp; ring

/-! ### 4. Nontriviality and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Nontriviality witness for Parrott's completion on `Fin 1 ⊕ Fin 1`: for `M₁₁ = (3 / 5)`,
`M₁₂ = (4 / 5)`, and `M₂₁ = (4 / 5)`, both the zero-padded block row and block column have `ℓ₂`
operator norm at most `1`, and `M₂₂ = (-3 / 5)` achieves `‖fromBlocks M₁₁ M₁₂ M₂₁ M₂₂‖ ≤ 1`,
whereas the zero block `M₂₂ = 0` strictly exceeds operator norm `1`. -/
theorem exists_fromBlocks_norm_le_and_gt_zero_block :
    let M₁₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 3 / 5
    let M₁₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 4 / 5
    let M₂₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 4 / 5
    ‖Matrix.fromBlocks M₁₁ M₁₂ (0 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ 1 ∧
      ‖Matrix.fromBlocks M₁₁ (0 : Matrix (Fin 1) (Fin 1) ℝ) M₂₁
        (0 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ 1 ∧
      ‖Matrix.fromBlocks M₁₁ M₁₂ M₂₁ (Matrix.of fun _ _ ↦ -(3 / 5 : ℝ))‖ ≤ 1 ∧
      ¬ ‖Matrix.fromBlocks M₁₁ M₁₂ M₂₁ (0 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ 1 := by
  intro M₁₁ M₁₂ M₂₁
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (fromBlocks_norm_le_iff zero_le_one _ _ _ _).mpr fun x₁ x₂ ↦ ?_
    simp only [zero_mulVec, add_zero, dotProduct_zero]
    simp only [M₁₁, M₁₂, mulVec, dotProduct, Fin.sum_univ_one, of_apply, Pi.add_apply,
      one_pow, one_mul]
    nlinarith [sq_nonneg (4 * x₁ 0 - 3 * x₂ 0)]
  · refine (fromBlocks_norm_le_iff zero_le_one _ _ _ _).mpr fun x₁ x₂ ↦ ?_
    simp only [zero_mulVec, add_zero]
    simp only [M₁₁, M₂₁, mulVec, dotProduct, Fin.sum_univ_one, of_apply,
      one_pow, one_mul]
    nlinarith [sq_nonneg (x₂ 0)]
  · refine (fromBlocks_norm_le_iff zero_le_one _ _ _ _).mpr fun x₁ x₂ ↦ ?_
    simp only [M₁₁, M₁₂, M₂₁, mulVec, dotProduct, Fin.sum_univ_one, of_apply, Pi.add_apply,
      one_pow, one_mul]
    linarith
  · intro h0
    have h11 := (fromBlocks_norm_le_iff zero_le_one _ _ _ _).mp h0 (fun _ ↦ 1) (fun _ ↦ 1)
    simp only [zero_mulVec, add_zero] at h11
    simp only [M₁₁, M₁₂, M₂₁, mulVec, dotProduct, Fin.sum_univ_one, of_apply, Pi.add_apply,
      one_pow, one_mul] at h11
    norm_num at h11

/-- Sharpness of the cross-product condition `Xᵀ * V = Yᵀ * U` in
`exists_norm_le_and_mul_eq_and_transpose_mul_eq_iff`: on `Fin 2` with `L = 1`, `X = Y = U = 1`,
and `V = -1`, both PSD Gram conditions hold, yet `Xᵀ * V ≠ Yᵀ * U` and no matrix `M` satisfies
`M * X = Y` and `Mᵀ * U = V`. -/
theorem posSemidef_and_not_exists_mul_eq_of_transpose_mul_ne :
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Y : Matrix (Fin 2) (Fin 2) ℝ := 1
    let U : Matrix (Fin 2) (Fin 2) ℝ := 1
    let V : Matrix (Fin 2) (Fin 2) ℝ := -1
    ((1 : ℝ) ^ 2 • (Xᵀ * X) - Yᵀ * Y).PosSemidef ∧
      ((1 : ℝ) ^ 2 • (Uᵀ * U) - Vᵀ * V).PosSemidef ∧
      Xᵀ * V ≠ Yᵀ * U ∧
      ¬ ∃ M : Matrix (Fin 2) (Fin 2) ℝ, ‖M‖ ≤ 1 ∧ M * X = Y ∧ Mᵀ * U = V := by
  intro X Y U V
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 : (1 : ℝ) ^ 2 • (Xᵀ * X) - Yᵀ * Y = 0 := by simp [X, Y]
    rw [h0]; exact PosSemidef.zero
  · have h0 : (1 : ℝ) ^ 2 • (Uᵀ * U) - Vᵀ * V = 0 := by simp [U, V]
    rw [h0]; exact PosSemidef.zero
  · intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp [X, Y, U, V] at h00
    norm_num at h00
  · rintro ⟨M, -, hMX, hMU⟩
    simp only [X, Y, U, V, Matrix.mul_one] at hMX hMU
    subst hMX
    have h00 := congrFun (congrFun hMU 0) 0
    simp at h00
    norm_num at h00

/-- Sharpness of `0 ≤ L` in `exists_norm_le_and_mul_eq_and_transpose_mul_eq_iff`: on `Fin 2` with
`L = -1` and `X = Y = U = V = 1`, all three right-hand conditions hold, yet no matrix satisfies
`‖M‖ ≤ -1`. -/
theorem posSemidef_and_not_exists_norm_le_of_neg :
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    Xᵀ * X = Xᵀ * X ∧
      ((-1 : ℝ) ^ 2 • (Xᵀ * X) - Xᵀ * X).PosSemidef ∧
      ¬ ∃ M : Matrix (Fin 2) (Fin 2) ℝ, ‖M‖ ≤ -1 ∧ M * X = X ∧ Mᵀ * X = X := by
  intro X
  refine ⟨rfl, ?_, ?_⟩
  · have h0 : (-1 : ℝ) ^ 2 • (Xᵀ * X) - Xᵀ * X = 0 := by simp [X]
    rw [h0]; exact PosSemidef.zero
  · rintro ⟨M, hM, -⟩
    linarith [norm_nonneg M]

end Witnesses

end Matrix
