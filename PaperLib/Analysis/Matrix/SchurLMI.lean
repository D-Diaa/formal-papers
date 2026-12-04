module

public import PaperLib.Analysis.Matrix.DetHyperbolaProjection
public import PaperLib.Analysis.ODE.Contraction
public import PaperLib.LinearAlgebra.Matrix.AlbertSchur

import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Schur-Complement Linear Matrix Inequalities for $\ell^2$ Operator and Logarithmic Norms

This module establishes exact linear matrix inequality (LMI) characterizations of the Euclidean
($\ell^2$) induced operator norm `‖Matrix.toLpCLM 2 M‖` and the $\ell^2$ matrix logarithmic norm
`Matrix.lpLogNorm 2 A` for finite real square matrices, together with index-relabeling invariance
and spectral / Frobenius norm bounds. All results are proved under standard Lean axioms.

## Main declarations

* `Matrix.reindexLpIso`, `Matrix.reindexLpIso_apply`, `Matrix.reindexLpIso_symm_apply`,
  `Matrix.reindexLpIso_conj_toLpCLM`: the linear isometry equivalence
  `WithLp 2 (ι → ℝ) ≃ₗᵢ[ℝ] WithLp 2 (ι' → ℝ)` induced by an index bijection `e : ι ≃ ι'`,
  conjugating `Matrix.toLpCLM 2 A` to `Matrix.toLpCLM 2 (A.reindex e e)`.
* `Matrix.norm_toLpCLM_two_reindex`, `Matrix.lpLogNorm_two_reindex`,
  `Matrix.posSemidef_reindex_iff`, `Matrix.symmPart_reindex`: invariance of the $\ell^2$ operator
  norm, $\ell^2$ logarithmic norm, positive semidefiniteness, and symmetric part under index
  relabeling.
* `Matrix.lpLogNorm_two_le_iff_posSemidef_symmPart`, `Matrix.lpLogNorm_two_le_iff_symmPart_le`:
  exact LMI and Loewner-order characterizations of `Matrix.lpLogNorm 2 A ≤ b` via
  `Matrix.symmPart A`.
* `Matrix.norm_toLpCLM_two_le_iff_posSemidef_mul`: quadratic-form LMI characterization
  `‖Matrix.toLpCLM 2 M‖ ≤ b ↔ (b ^ 2 • 1 - Mᵀ * M).PosSemidef` for `0 ≤ b`.
* `Matrix.posSemidef_fromBlocks_l2_iff`, `Matrix.posSemidef_fromBlocks_l2_iff_unbounded`:
  Schur-complement block LMI characterization
  `(fromBlocks (b • 1) Mᵀ M (b • 1)).PosSemidef ↔ ‖Matrix.toLpCLM 2 M‖ ≤ b` (for `0 ≤ b`, and
  unconditionally as `0 ≤ b ∧ ‖Matrix.toLpCLM 2 M‖ ≤ b` on nonempty finite index types).
* `Matrix.norm_toLpCLM_two_le_of_sum_sq_le`, `Matrix.le_lpLogNorm_two_of_rayleigh`,
  `Matrix.le_norm_toLpCLM_two_of_vec`: Frobenius upper bound and Rayleigh / vector-action lower
  bounds for the $\ell^2$ operator and logarithmic norms.
* `Matrix.schurLMI_finTwo_witness`: non-degenerate `Fin 2` witness verifying feasibility, exact
  values, and sharpness of both LMI characterizations on concrete non-symmetric matrices.
-/

public section

open Filter Function Matrix
open scoped ENNReal NNReal Topology MatrixOrder

namespace Matrix

/-! ### 1. Index Relabeling Isometries and Invariance -/

section Reindex

/-- Linear isometry equivalence between `WithLp 2 (ι → ℝ)` and `WithLp 2 (ι' → ℝ)` induced by
an index bijection `e : ι ≃ ι'`. -/
noncomputable def reindexLpIso {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι ≃ ι') :
    WithLp 2 (ι → ℝ) ≃ₗᵢ[ℝ] WithLp 2 (ι' → ℝ) where
  toFun x := WithLp.toLp 2 (fun i' ↦ x.ofLp (e.symm i'))
  invFun y := WithLp.toLp 2 (fun i ↦ y.ofLp (e i))
  left_inv x := by ext i; simp
  right_inv y := by ext i'; simp
  map_add' _ _ := by ext i'; simp
  map_smul' _ _ := by ext i'; simp
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
    exact e.symm.sum_comp (fun i ↦ x.ofLp i ^ 2)

/-- Evaluation formula for `Matrix.reindexLpIso`. -/
@[simp]
theorem reindexLpIso_apply {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι ≃ ι')
    (x : WithLp 2 (ι → ℝ)) :
    reindexLpIso e x = WithLp.toLp 2 (fun i' ↦ x.ofLp (e.symm i')) := by rfl

/-- Evaluation formula for the inverse of `Matrix.reindexLpIso`. -/
@[simp]
theorem reindexLpIso_symm_apply {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι ≃ ι')
    (y : WithLp 2 (ι' → ℝ)) :
    (reindexLpIso e).symm y = WithLp.toLp 2 (fun i ↦ y.ofLp (e i)) := by rfl

/-- Conjugating `Matrix.toLpCLM 2 A` by `Matrix.reindexLpIso e` yields
`Matrix.toLpCLM 2 (A.reindex e e)`. -/
theorem reindexLpIso_conj_toLpCLM {ι ι' : Type*} [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] (e : ι ≃ ι') (A : Matrix ι ι ℝ) :
    (reindexLpIso e : WithLp 2 (ι → ℝ) →L[ℝ] WithLp 2 (ι' → ℝ)) ∘L
        toLpCLM 2 A ∘L
        ((reindexLpIso e).symm : WithLp 2 (ι' → ℝ) →L[ℝ] WithLp 2 (ι → ℝ)) =
      toLpCLM 2 (A.reindex e e) := by
  ext y i'
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe'', reindexLpIso_apply,
    reindexLpIso_symm_apply, toLpCLM_apply, WithLp.ofLp_toLp, mulVec, dotProduct, reindex_apply,
    submatrix_apply]
  exact (e.symm.sum_comp fun j ↦ A (e.symm i') j * y.ofLp (e j)).symm.trans
    (Finset.sum_congr rfl fun j _ ↦ by simp)

private lemma norm_conj_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) (T : E →L[ℝ] E) :
    ‖(e : E →L[ℝ] F) ∘L T ∘L (e.symm : F →L[ℝ] E)‖ = ‖T‖ := by
  rw [ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

private lemma logNorm_conj_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (T : E →L[ℝ] E) :
    ((e : E →L[ℝ] F) ∘L T ∘L (e.symm : F →L[ℝ] E)).logNorm = T.logNorm := by
  have h1 : ‖(1 : F →L[ℝ] F)‖ = ‖(1 : E →L[ℝ] E)‖ := by
    rw [show (1 : F →L[ℝ] F) = (e : E →L[ℝ] F) ∘L (1 : E →L[ℝ] E) ∘L (e.symm : F →L[ℝ] E) from
      by ext y; simp, norm_conj_linearIsometryEquiv]
  rw [ContinuousLinearMap.logNorm_eq_sInf, ContinuousLinearMap.logNorm_eq_sInf]
  congr 1; ext r; simp only [Set.mem_image, Set.mem_Ioi]
  refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
  rw [show 1 + t • ((e : E →L[ℝ] F) ∘L T ∘L (e.symm : F →L[ℝ] E)) =
      (e : E →L[ℝ] F) ∘L (1 + t • T) ∘L (e.symm : F →L[ℝ] E) from by ext y; simp,
    norm_conj_linearIsometryEquiv, h1]

/-- The $\ell^2$ operator norm of a real matrix is invariant under simultaneous row-and-column
reindexing. -/
theorem norm_toLpCLM_two_reindex {ι ι' : Type*} [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] (e : ι ≃ ι') (A : Matrix ι ι ℝ) :
    ‖toLpCLM 2 (A.reindex e e)‖ = ‖toLpCLM 2 A‖ := by
  rw [← reindexLpIso_conj_toLpCLM e A, norm_conj_linearIsometryEquiv]

/-- The $\ell^2$ logarithmic norm of a real matrix is invariant under simultaneous row-and-column
reindexing. -/
theorem lpLogNorm_two_reindex {ι ι' : Type*} [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] (e : ι ≃ ι') (A : Matrix ι ι ℝ) :
    lpLogNorm 2 (A.reindex e e) = lpLogNorm 2 A := by
  rw [lpLogNorm_def, lpLogNorm_def, ← reindexLpIso_conj_toLpCLM e A,
    logNorm_conj_linearIsometryEquiv]

/-- Positive semidefiniteness is invariant under simultaneous row-and-column reindexing. -/
theorem posSemidef_reindex_iff {ι ι' R : Type*} [CommRing R] [PartialOrder R] [StarRing R]
    (e : ι ≃ ι') (A : Matrix ι ι R) :
    (A.reindex e e).PosSemidef ↔ A.PosSemidef := by
  constructor
  · intro h
    have heq : A = (A.reindex e e).submatrix e e := by
      ext i j; simp [reindex_apply, submatrix_apply]
    rw [heq]; exact h.submatrix e
  · intro h; exact h.submatrix e.symm

/-- Taking the symmetric part commutes with simultaneous row-and-column reindexing. -/
theorem symmPart_reindex {ι ι' : Type*} (e : ι ≃ ι') (A : Matrix ι ι ℝ) :
    symmPart (A.reindex e e) = (symmPart A).reindex e e := by
  ext i j
  simp [symmPart_apply, reindex_apply]

end Reindex

/-! ### 2. Exact LMI Characterizations of `lpLogNorm 2` and `‖toLpCLM 2 ·‖` -/

section LmiEquivalence

/-- Exact LMI characterization of `Matrix.lpLogNorm 2`:
`lpLogNorm 2 A ≤ b ↔ (b • 1 - symmPart A).PosSemidef`. -/
theorem lpLogNorm_two_le_iff_posSemidef_symmPart {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (A : Matrix ι ι ℝ) (b : ℝ) :
    lpLogNorm 2 A ≤ b ↔ (b • (1 : Matrix ι ι ℝ) - symmPart A).PosSemidef := by
  rw [← weightedLogNorm_one_eq_lpLogNorm_two A,
    PosDef.weightedLogNorm_le_iff_posSemidef PosDef.one A b]
  have heq : (2 * b) • (1 : Matrix ι ι ℝ) - (1 * A + Aᵀ * 1) =
      (2 : ℝ) • (b • (1 : Matrix ι ι ℝ) - symmPart A) := by
    rw [Matrix.one_mul, Matrix.mul_one, smul_sub, symmPart_def, smul_smul, smul_smul]
    norm_num
  rw [heq]
  exact ⟨fun h ↦ by simpa [smul_smul] using h.smul (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹),
    fun h ↦ h.smul (by norm_num : (0 : ℝ) ≤ 2)⟩

/-- Equivalent Loewner-order characterization of `Matrix.lpLogNorm 2 A ≤ b`. -/
theorem lpLogNorm_two_le_iff_symmPart_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (b : ℝ) :
    lpLogNorm 2 A ≤ b ↔ symmPart A ≤ b • (1 : Matrix ι ι ℝ) := by
  rw [lpLogNorm_two_le_iff_posSemidef_symmPart, Matrix.le_iff]

private lemma norm_sq_toLpCLM_two_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    ‖toLpCLM 2 M x‖ ^ 2 = x.ofLp ⬝ᵥ ((Mᵀ * M) *ᵥ x.ofLp) := by
  rw [PiLp.norm_sq_eq_of_L2, toLpCLM_apply, WithLp.ofLp_toLp]
  have h1 : ∑ i, ‖(M *ᵥ x.ofLp) i‖ ^ 2 = (M *ᵥ x.ofLp) ⬝ᵥ (M *ᵥ x.ofLp) := by
    simp [dotProduct, sq]
  have hr : x.ofLp ⬝ᵥ ((Mᵀ * M) *ᵥ x.ofLp) = (M *ᵥ x.ofLp) ⬝ᵥ (M *ᵥ x.ofLp) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [hr, h1]

/-- Quadratic-form LMI characterization of `‖Matrix.toLpCLM 2 M‖ ≤ b` for `0 ≤ b`. -/
theorem norm_toLpCLM_two_le_iff_posSemidef_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) {b : ℝ} (hb : 0 ≤ b) :
    ‖toLpCLM 2 M‖ ≤ b ↔ (b ^ 2 • (1 : Matrix ι ι ℝ) - Mᵀ * M).PosSemidef := by
  have hHerm : (b ^ 2 • (1 : Matrix ι ι ℝ) - Mᵀ * M).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub,
      transpose_smul, transpose_one, transpose_mul, transpose_transpose]
  rw [posSemidef_iff_dotProduct_mulVec, and_iff_right hHerm,
    ContinuousLinearMap.opNorm_le_iff hb]
  constructor
  · intro h x
    have hsq : ‖toLpCLM 2 M (WithLp.toLp 2 x)‖ ^ 2 ≤ (b * ‖WithLp.toLp 2 x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (h (WithLp.toLp 2 x)) 2
    rw [norm_sq_toLpCLM_two_eq_dotProduct, mul_pow, PiLp.norm_sq_eq_of_L2] at hsq
    simp only [Real.norm_eq_abs, sq_abs, star_trivial, sub_mulVec, smul_mulVec,
      one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hsq ⊢
    have hdot : ∑ i, x i ^ 2 = x ⬝ᵥ x := by simp [dotProduct, sq]
    rw [hdot] at hsq; linarith
  · intro h x
    have h0 := h x.ofLp
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] at h0
    have hsq : ‖toLpCLM 2 M x‖ ^ 2 ≤ (b * ‖x‖) ^ 2 := by
      rw [norm_sq_toLpCLM_two_eq_dotProduct, mul_pow, PiLp.norm_sq_eq_of_L2]
      have hdot : ∑ i, ‖x.ofLp i‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by simp [dotProduct, sq]
      rw [hdot]; linarith
    exact (abs_le_of_sq_le_sq' hsq (mul_nonneg hb (norm_nonneg x))).2

/-- Schur-complement block LMI characterization of `‖Matrix.toLpCLM 2 M‖ ≤ b` for `0 ≤ b`. -/
theorem posSemidef_fromBlocks_l2_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) {b : ℝ} (hb : 0 ≤ b) :
    (fromBlocks (b • (1 : Matrix ι ι ℝ)) Mᵀ M (b • 1)).PosSemidef ↔
      ‖toLpCLM 2 M‖ ≤ b := by
  rcases eq_or_lt_of_le hb with rfl | hbpos
  · simp only [zero_smul]
    constructor
    · intro h
      have hmul := PosSemidef.mul_pinv_mul_eq_of_fromBlocks_transpose h
      simp only [pinv_zero, Matrix.mul_zero] at hmul
      have hM : M = 0 := by rw [← transpose_transpose M, ← hmul, transpose_zero]
      rw [hM, toLpCLM_zero, norm_zero]
    · intro h
      have hM : M = 0 := by
        ext i j
        have hij := congrArg (fun f ↦ (f (PiLp.single 2 j 1)).ofLp i) (norm_le_zero_iff.mp h)
        simpa [toLpCLM_apply, mulVec_single] using hij
      rw [hM, transpose_zero, fromBlocks_zero]
      exact PosSemidef.zero
  · have hS : (b • (1 : Matrix ι ι ℝ)).PosDef := PosDef.one.smul hbpos
    have hschur : (fromBlocks (b • (1 : Matrix ι ι ℝ)) Mᵀ M (b • 1)).PosSemidef ↔
        (b • (1 : Matrix ι ι ℝ) - Mᵀ * (b • (1 : Matrix ι ι ℝ))⁻¹ * M).PosSemidef := by
      have hMT : (Mᵀ)ᴴ = M := by
        rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose]
      simpa only [hMT] using PosSemidef.fromBlocks_iff_of_posDef₂₂ (b • 1) Mᵀ hS
    have hinv : (b • (1 : Matrix ι ι ℝ))⁻¹ = b⁻¹ • (1 : Matrix ι ι ℝ) := by
      refine inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        mul_inv_cancel₀ hbpos.ne', one_smul]
    rw [hschur, hinv, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      norm_toLpCLM_two_le_iff_posSemidef_mul M hbpos.le]
    have hscale : (b ^ 2 • (1 : Matrix ι ι ℝ) - Mᵀ * M) =
        b • (b • (1 : Matrix ι ι ℝ) - b⁻¹ • (Mᵀ * M)) := by
      rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hbpos.ne', one_smul, sq]
    rw [hscale]
    exact ⟨fun h ↦ h.smul hbpos.le, fun h ↦ by
      simpa [smul_smul, inv_mul_cancel₀ hbpos.ne'] using h.smul (inv_nonneg.mpr hbpos.le)⟩

/-- Unbounded Schur-complement block LMI characterization on a nonempty finite index type,
requiring no explicit nonnegativity hypothesis on `b`. -/
theorem posSemidef_fromBlocks_l2_iff_unbounded {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (M : Matrix ι ι ℝ) (b : ℝ) :
    (fromBlocks (b • (1 : Matrix ι ι ℝ)) Mᵀ M (b • 1)).PosSemidef ↔
      0 ≤ b ∧ ‖toLpCLM 2 M‖ ≤ b := by
  constructor
  · intro h
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have h0 := (posSemidef_iff_dotProduct_mulVec.mp h).2 (Sum.elim (Pi.single i₀ 1) 0)
    have hb : 0 ≤ b := by simpa [fromBlocks_mulVec, dotProduct_single] using h0
    exact ⟨hb, (posSemidef_fromBlocks_l2_iff M hb).mp h⟩
  · rintro ⟨hb, hnorm⟩
    exact (posSemidef_fromBlocks_l2_iff M hb).mpr hnorm

end LmiEquivalence

/-! ### 3. Frobenius Upper Bound and Vector-Action / Rayleigh Lower Bounds -/

section SpectralBounds

/-- Frobenius-norm upper bound on the $\ell^2$ operator norm `‖Matrix.toLpCLM 2 M‖`. -/
theorem norm_toLpCLM_two_le_of_sum_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) {b : ℝ} (hb : 0 ≤ b) (hsq : ∑ i, ∑ j, (M i j) ^ 2 ≤ b ^ 2) :
    ‖toLpCLM 2 M‖ ≤ b := by
  refine ContinuousLinearMap.opNorm_le_bound _ hb fun x ↦ ?_
  have hnorm : ‖toLpCLM 2 M x‖ ^ 2 ≤ (b * ‖x‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2]
    calc ∑ i, ‖(toLpCLM 2 M x).ofLp i‖ ^ 2
      _ = ∑ i, (∑ j, M i j * x.ofLp j) ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
          rw [toLpCLM_apply, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, mulVec, dotProduct]
      _ ≤ ∑ i, (∑ j, (M i j) ^ 2) * (∑ j, (x.ofLp j) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (∑ i, ∑ j, (M i j) ^ 2) * ∑ j, (x.ofLp j) ^ 2 := by rw [← Finset.sum_mul]
      _ ≤ b ^ 2 * ∑ j, ‖x.ofLp j‖ ^ 2 := by
          refine mul_le_mul hsq (Finset.sum_le_sum fun j _ ↦ ?_)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg b)
          simp [Real.norm_eq_abs]
  exact (abs_le_of_sq_le_sq' hnorm (mul_nonneg hb (norm_nonneg x))).2

/-- Rayleigh-quotient lower bound on `Matrix.lpLogNorm 2 M`. -/
theorem le_lpLogNorm_two_of_rayleigh {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (v : ι → ℝ) (hv : 0 < v ⬝ᵥ v) {r : ℝ}
    (hr : r * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v)) : r ≤ lpLogNorm 2 M := by
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have hinner := ContinuousLinearMap.inner_le_logNorm_mul_norm_sq (toLpCLM 2 M) x
  have h1 : inner ℝ x (toLpCLM 2 M x) = v ⬝ᵥ (M *ᵥ v) := by
    rw [PiLp.inner_apply]; simp [x, dotProduct, mul_comm]
  have h2 : ‖x‖ ^ 2 = v ⬝ᵥ v := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [x, dotProduct, sq]
  rw [h1, h2, ← lpLogNorm_def] at hinner
  nlinarith

/-- Vector-action lower bound on `‖Matrix.toLpCLM 2 M‖`. -/
theorem le_norm_toLpCLM_two_of_vec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (v : ι → ℝ) (hv : 0 < v ⬝ᵥ v) {r : ℝ}
    (hr : r ^ 2 * (v ⬝ᵥ v) ≤ (M *ᵥ v) ⬝ᵥ (M *ᵥ v)) : r ≤ ‖toLpCLM 2 M‖ := by
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have hle := (toLpCLM 2 M).le_opNorm x
  have hnsq : ‖toLpCLM 2 M x‖ ^ 2 = (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [x, dotProduct, sq]
  have hxsq : ‖x‖ ^ 2 = v ⬝ᵥ v := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [x, dotProduct, sq]
  have hsq : r ^ 2 * ‖x‖ ^ 2 ≤ (‖toLpCLM 2 M‖ * ‖x‖) ^ 2 := by
    rw [hxsq]; exact hr.trans (hnsq ▸ pow_le_pow_left₀ (norm_nonneg _) hle 2)
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr fun hx0 ↦ by
    rw [hx0, norm_zero, sq, mul_zero] at hxsq; linarith
  have hmul : r * ‖x‖ ≤ ‖toLpCLM 2 M‖ * ‖x‖ :=
    (abs_le_of_sq_le_sq' (by rwa [mul_pow]) (mul_nonneg (norm_nonneg _) hpos.le)).2
  exact le_of_mul_le_mul_right hmul hpos

end SpectralBounds

/-! ### 4. Non-Degenerate `Fin 2` Witness -/

section Witness

/-- Non-degenerate `Fin 2` witness exhibiting concrete non-symmetric matrices `A` and `M` that
realize the Schur-complement block LMI equivalence for `‖Matrix.toLpCLM 2 M‖` and the symmetric-part
LMI equivalence for `Matrix.lpLogNorm 2 A`, together with sharp infeasibility strictly below the
exact spectral thresholds. -/
theorem schurLMI_finTwo_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![(-2 : ℝ), 2; 0, -2]
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 3; 4, 0]
    (M ≠ Mᵀ ∧
      (∀ b : ℝ, 0 ≤ b →
        ((fromBlocks (b • (1 : Matrix (Fin 2) (Fin 2) ℝ)) Mᵀ M (b • 1)).PosSemidef ↔
          ‖toLpCLM 2 M‖ ≤ b)) ∧
      (fromBlocks ((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) Mᵀ M ((4 : ℝ) • 1)).PosSemidef ∧
      ‖toLpCLM 2 M‖ = 4 ∧
      ¬ (fromBlocks ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) Mᵀ M ((3 : ℝ) • 1)).PosSemidef) ∧
    (A ≠ Aᵀ ∧
      (∀ c : ℝ,
        ((c • (1 : Matrix (Fin 2) (Fin 2) ℝ) - symmPart A).PosSemidef ↔
          lpLogNorm 2 A ≤ c)) ∧
      ((-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - symmPart A).PosSemidef ∧
      lpLogNorm 2 A = -1 ∧
      ¬ ((-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - symmPart A).PosSemidef) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := !![(-2 : ℝ), 2; 0, -2]
  set M : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 3; 4, 0]
  have hM_nsym : M ≠ Mᵀ := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [M] at h01
  have hA_nsym : A ≠ Aᵀ := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [A] at h01
  have hM_le : ‖toLpCLM 2 M‖ ≤ 4 := by
    rw [norm_toLpCLM_two_le_iff_posSemidef_mul M (by norm_num : (0 : ℝ) ≤ 4)]
    have hdiag : (4 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Mᵀ * M =
        Matrix.diagonal ![0, 7] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    rw [hdiag]
    exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hM_ge : (4 : ℝ) ≤ ‖toLpCLM 2 M‖ := by
    refine le_norm_toLpCLM_two_of_vec M ![1, 0] ?_ ?_
    · simp [dotProduct, Fin.sum_univ_two]
    · simp [dotProduct, mulVec, Fin.sum_univ_two, M]; norm_num
  have hM_eq : ‖toLpCLM 2 M‖ = 4 := le_antisymm hM_le hM_ge
  have hM_psd4 :
      (fromBlocks ((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) Mᵀ M ((4 : ℝ) • 1)).PosSemidef :=
    (posSemidef_fromBlocks_l2_iff M (by norm_num)).mpr hM_le
  have hM_not3 :
      ¬ (fromBlocks ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) Mᵀ M ((3 : ℝ) • 1)).PosSemidef := by
    rw [posSemidef_fromBlocks_l2_iff M (by norm_num), hM_eq]
    norm_num
  have hA_psd1 : ((-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - symmPart A).PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [A, symmPart_apply]
    · simp only [star_trivial, dotProduct, Fin.sum_univ_two, mulVec, A]
      norm_num
      nlinarith [sq_nonneg (x 0 - x 1)]
  have hA_le : lpLogNorm 2 A ≤ -1 :=
    (lpLogNorm_two_le_iff_posSemidef_symmPart A (-1)).mpr hA_psd1
  have hA_ge : (-1 : ℝ) ≤ lpLogNorm 2 A := by
    refine le_lpLogNorm_two_of_rayleigh A ![1, 1] ?_ ?_
    · simp [dotProduct, Fin.sum_univ_two]
    · simp [dotProduct, mulVec, Fin.sum_univ_two, A]; norm_num
  have hA_eq : lpLogNorm 2 A = -1 := le_antisymm hA_le hA_ge
  have hA_not2 : ¬ ((-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - symmPart A).PosSemidef := by
    rw [← lpLogNorm_two_le_iff_posSemidef_symmPart, hA_eq]
    norm_num
  exact ⟨⟨hM_nsym, fun b hb ↦ posSemidef_fromBlocks_l2_iff M hb, hM_psd4, hM_eq, hM_not3⟩,
    ⟨hA_nsym, fun c ↦ (lpLogNorm_two_le_iff_posSemidef_symmPart A c).symm,
      hA_psd1, hA_eq, hA_not2⟩⟩

end Witness

end Matrix
