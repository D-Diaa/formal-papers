module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix

/-!
# Kernel-Coercive Saddle-Point Systems, Coupled Block Preconditioners, and Vanka Patch Smoothers

Algebraic and spectral theory of symmetric $2 \times 2$ saddle-point matrices with negated
constraint blocks, zero-diagonal obstructions for classical point splittings, $2 \times 2$ coupled
block preconditioners (exact and inexact), and multiplicative Vanka local-patch smoothers:

1. **Kernel-coercive $2 \times 2$ saddle-point matrices (`Matrix.negSaddleMatrix`)**: block,
   transpose, symmetry, and `mulVec` API for `[[A₂, -C₂ᵀ], [-C₂, 0]]`, injectivity, invertibility,
   and unique solvability under `C₂.HasFullRowRank` and positivity on `ker C₂ \ {0}`, quantitative
   coercivity equivalence, `PosSemidef` characterization, and singular-`A₂` compatibility.
2. **Zero-diagonal obstructions**: determinant and non-unit obstructions for `diagPart` and `sorM`
   (for all `ω`) at zero diagonal entries, specialized to `negSaddleMatrix A₂ C₂` (`[Nonempty m]`).
3. **Coupled $2 \times 2$ block preconditioners and approximations**: `coupledBlockMatrix`,
   `blockUpperPrecond`, `blockLowerPrecond`, and `blockDiagPrecond`; exact inverses and
   `(1 - A₁ ^ 2) * C₁ᵀ = 0` characterization refuting the uninverted upper-right formula;
   transpose-similarity characteristic-polynomial and spectral equivalence of `P₂⁻¹ * A` and
   `P₁⁻¹ * A`; `approxBlockUpperInv`, `approxBlockLowerInv`, `approxBlockDiagInv`; and $3 \times 3$
   regrouping via `Equiv.sumAssoc`.
4. **Vanka coupled local-patch smoothers**: `vankaPrimalPatch`, `vankaPatch`, `vankaRestrict`,
   `vankaLocalMatrix`, sharp local-patch invertibility (`isUnit_vankaLocalMatrix`,
   `PosSemidef.isUnit_vankaLocalMatrix_iff`), `vankaLocalCorr`, `vankaStep`, `vankaStepError`,
   local residual annihilation and idempotence at `ω = 1`, `vankaSweep`, `vankaSweepError`,
   `vankaPrecondInv`, and transpose reversal `(vankaPrecondInv ...)ᵀ = vankaPrecondInv ... reverse`.
5. **Concrete witnesses**: singular-primal `Fin 2` / `Fin 1` Vanka witness and coupled `Fin 2` SPD
   spectral-equivalence and uninverted-formula counterexample witness.

## Main declarations

- `Matrix.negSaddleMatrix`, `Matrix.transpose_negSaddleMatrix`, `Matrix.IsSymm.negSaddleMatrix`,
  `Matrix.negSaddleMatrix_mulVec_sumElim`, `Matrix.negSaddleMatrix_mulVec_injective`,
  `Matrix.isUnit_negSaddleMatrix_of_ker_pos`,
  `Matrix.existsUnique_negSaddleMatrix_mulVec_of_ker_pos`,
  `Matrix.exists_ker_coercive_iff_ker_pos`, `Matrix.isUnit_negSaddleMatrix_of_ker_coercive`,
  `Matrix.existsUnique_negSaddleMatrix_mulVec_of_ker_coercive`, `Matrix.PosSemidef.ker_pos_iff`,
  `Matrix.PosSemidef.isUnit_negSaddleMatrix_iff`, `Matrix.isUnit_negSaddleMatrix_of_posSemidef`,
  `Matrix.not_isUnit_and_not_posDef_of_exists_mulVec_eq_zero`,
  `Matrix.isUnit_negSaddleMatrix_and_not_isUnit_primal`.
- `Matrix.negSaddleMatrix_inr_inr`, `Matrix.det_diagPart_eq_zero_of_exists_diag_eq_zero`,
  `Matrix.not_isUnit_diagPart_of_exists_diag_eq_zero`,
  `Matrix.not_isMatrixSplitting_jacobi_of_exists_diag_eq_zero`, `Matrix.isLowerTriangular_sorM`,
  `Matrix.sorM_apply_self`, `Matrix.det_sorM`, `Matrix.det_sorM_eq_zero_of_exists_diag_eq_zero`,
  `Matrix.not_isUnit_sorM_of_exists_diag_eq_zero`,
  `Matrix.not_isMatrixSplitting_sor_of_exists_diag_eq_zero`,
  `Matrix.det_diagPart_negSaddleMatrix_eq_zero`, `Matrix.not_isUnit_diagPart_negSaddleMatrix`,
  `Matrix.not_isMatrixSplitting_jacobi_negSaddleMatrix`,
  `Matrix.det_sorM_reindex_negSaddleMatrix_eq_zero`,
  `Matrix.not_isUnit_sorM_reindex_negSaddleMatrix`,
  `Matrix.not_isMatrixSplitting_sor_reindex_negSaddleMatrix`,
  `Matrix.not_isMatrixSplitting_gaussSeidel_reindex_negSaddleMatrix`.
- `Matrix.coupledBlockMatrix`, `Matrix.blockUpperPrecond`, `Matrix.blockLowerPrecond`,
  `Matrix.blockDiagPrecond`, `Matrix.transpose_blockUpperPrecond`,
  `Matrix.transpose_blockLowerPrecond`, `Matrix.transpose_blockDiagPrecond`,
  `Matrix.isUnit_blockUpperPrecond_iff`, `Matrix.isUnit_blockLowerPrecond_iff`,
  `Matrix.isUnit_blockDiagPrecond_iff`, `Matrix.inv_blockUpperPrecond`,
  `Matrix.inv_blockLowerPrecond`, `Matrix.inv_blockDiagPrecond`,
  `Matrix.blockUpperPrecond_mul_uninvertedUpper`,
  `Matrix.uninvertedUpper_eq_inv_blockUpperPrecond_iff`,
  `Matrix.blockUpperPrecond_mul_uninvertedUpper_ne_one`,
  `Matrix.transpose_blockLowerPrecond_inv_mul_coupledBlockMatrix`,
  `Matrix.charpoly_blockLowerPrecond_inv_mul_coupledBlockMatrix`,
  `Matrix.spectrum_blockLowerPrecond_inv_mul_coupledBlockMatrix`,
  `Matrix.spectrum_map_blockLowerPrecond_inv_mul_coupledBlockMatrix`,
  `Matrix.approxBlockUpperInv`, `Matrix.approxBlockLowerInv`, `Matrix.approxBlockDiagInv`,
  `Matrix.isUnit_approxBlockUpperInv_iff`, `Matrix.isUnit_approxBlockLowerInv_iff`,
  `Matrix.isUnit_approxBlockDiagInv_iff`, `Matrix.approxBlockUpperInv_inv`,
  `Matrix.approxBlockLowerInv_inv`, `Matrix.approxBlockDiagInv_inv`,
  `Matrix.reindex_sumAssoc_fromBlocks3`,
  `Matrix.reindex_sumAssoc_fromBlocks3_eq_coupledBlockMatrix`.
- `Matrix.vankaPrimalPatch`, `Matrix.vankaPatch`, `Matrix.vankaRestrict`, `Matrix.vankaLocalMatrix`,
  `Matrix.vankaRestrict_mul_transpose`, `Matrix.vankaRestrict_mul_negSaddleMatrix_mul_transpose`,
  `Matrix.IsSymm.vankaLocalMatrix`, `Matrix.HasFullRowRank.exists_ne_zero_row`,
  `Matrix.isUnit_vankaLocalMatrix`, `Matrix.PosSemidef.isUnit_vankaLocalMatrix_iff`,
  `Matrix.isUnit_vankaLocalMatrix_of_posDef`, `Matrix.vankaLocalCorr`, `Matrix.vankaStep`,
  `Matrix.vankaStepError`, `Matrix.vankaStep_sub_of_mulVec_eq`,
  `Matrix.vankaRestrict_mul_negSaddleMatrix_mul_vankaStepError_one`,
  `Matrix.vankaStepError_one_mul_self`, `Matrix.vankaStep_one_eq_inv_mulVec_of_vankaPatch_eq_univ`,
  `Matrix.vankaSweep`, `Matrix.vankaSweepError`, `Matrix.vankaPrecondInv`,
  `Matrix.one_sub_vankaPrecondInv_mul_negSaddleMatrix`,
  `Matrix.vankaSweep_eq_add_vankaPrecondInv_mulVec_sub`, `Matrix.vankaSweep_zero`,
  `Matrix.transpose_vankaPrecondInv`, `Matrix.transpose_vankaPrecondInv_mulVec`,
  `Matrix.IsSymm.vankaPrecondInv_append_reverse`.
- `Matrix.exists_singular_primal_vanka_witness`,
  `Matrix.exists_coupled_blockPrecond_spectral_and_uninverted_witness`.
-/

public section

namespace Matrix

private lemma isUnit_of_mulVec_injective {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
    {M : Matrix I I K} (hinj : Function.Injective M.mulVec) : IsUnit M := by
  refine M.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr fun hdet ↦ ?_)
  obtain ⟨v, hv_ne, hv0⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  exact hv_ne (hinj (hv0.trans (mulVec_zero M).symm))

private lemma existsUnique_mulVec_of_isUnit {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
    {M : Matrix I I R} (hM : IsUnit M) (rhs : I → R) : ∃! z : I → R, M *ᵥ z = rhs := by
  have hdet : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM
  have hsol : M *ᵥ (M⁻¹ *ᵥ rhs) = rhs := by rw [mulVec_mulVec, mul_nonsing_inv M hdet, one_mulVec]
  exact ⟨M⁻¹ *ᵥ rhs, hsol, fun z hz ↦ mulVec_injective_of_isUnit hM (hz.trans hsol.symm)⟩

private lemma dotProduct_self_pos_of_ne_zero {n : Type*} [Fintype n] {u : n → ℝ} (hu : u ≠ 0) :
    0 < u ⬝ᵥ u := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hu
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hj₀) (by
    simpa only [dotProduct, sq] using
      Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (u j)) (Finset.mem_univ j₀))

/-! ### 1. Kernel-Coercive $2 \times 2$ Symmetric Saddle-Point Matrices -/

section NegSaddleDefs
variable {n m R : Type*}

section ZeroNeg
variable [Zero R] [Neg R] (A₂ : Matrix n n R) (C₂ : Matrix m n R)
/-- Symmetric $2 \times 2$ saddle-point matrix `[[A₂, -C₂ᵀ], [-C₂, 0]]`. -/
def negSaddleMatrix : Matrix (n ⊕ m) (n ⊕ m) R := fromBlocks A₂ (-C₂ᵀ) (-C₂) 0
/-- Definitional unfolding of `Matrix.negSaddleMatrix`. -/
theorem negSaddleMatrix_def : negSaddleMatrix A₂ C₂ = fromBlocks A₂ (-C₂ᵀ) (-C₂) 0 := by rfl
@[simp, grind =] theorem negSaddleMatrix_inl_inl (i j : n) :
    negSaddleMatrix A₂ C₂ (Sum.inl i) (Sum.inl j) = A₂ i j := by rfl
@[simp, grind =] theorem negSaddleMatrix_inl_inr (i : n) (j : m) :
    negSaddleMatrix A₂ C₂ (Sum.inl i) (Sum.inr j) = -C₂ j i := by rfl
@[simp, grind =] theorem negSaddleMatrix_inr_inl (i : m) (j : n) :
    negSaddleMatrix A₂ C₂ (Sum.inr i) (Sum.inl j) = -C₂ i j := by rfl
@[simp, grind =] theorem negSaddleMatrix_inr_inr (i j : m) :
    negSaddleMatrix A₂ C₂ (Sum.inr i) (Sum.inr j) = 0 := by rfl
@[simp, grind =] theorem transpose_negSaddleMatrix :
    (negSaddleMatrix A₂ C₂)ᵀ = negSaddleMatrix A₂ᵀ C₂ := by ext (i | i) (j | j) <;> rfl
end ZeroNeg

/-- If `A₂` is symmetric, then `negSaddleMatrix A₂ C₂` is symmetric. -/
theorem IsSymm.negSaddleMatrix [Zero R] [Neg R] {A₂ : Matrix n n R} (hA₂ : A₂.IsSymm)
    (C₂ : Matrix m n R) : (Matrix.negSaddleMatrix A₂ C₂).IsSymm := by
  rw [Matrix.IsSymm, transpose_negSaddleMatrix, hA₂.eq]
@[simp, grind =] theorem isSymm_negSaddleMatrix_iff [Zero R] [Neg R] {A₂ : Matrix n n R}
    {C₂ : Matrix m n R} : (negSaddleMatrix A₂ C₂).IsSymm ↔ A₂.IsSymm := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.negSaddleMatrix C₂⟩
  ext i j; exact congr_arg (fun M ↦ M (Sum.inl i) (Sum.inl j)) h.eq
@[simp, grind =] theorem negSaddleMatrix_mulVec_sumElim [Fintype n] [Fintype m] [Ring R]
    (A₂ : Matrix n n R) (C₂ : Matrix m n R) (u : n → R) (p : m → R) :
    negSaddleMatrix A₂ C₂ *ᵥ Sum.elim u p =
      Sum.elim (A₂ *ᵥ u - C₂ᵀ *ᵥ p) (-(C₂ *ᵥ u)) := by
  rw [negSaddleMatrix_def, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, neg_mulVec,
    neg_mulVec, zero_mulVec, add_zero, sub_eq_add_neg]
end NegSaddleDefs

section NegSaddleReal
variable {n m : Type*} [Fintype n]

/-- If `C₂` has full row rank and `A₂` is strictly positive on `ker C₂ \ {0}`, then
`(negSaddleMatrix A₂ C₂).mulVec` is injective. -/
theorem negSaddleMatrix_mulVec_injective [Fintype m] {A₂ : Matrix n n ℝ} {C₂ : Matrix m n ℝ}
    (hC₂ : C₂.HasFullRowRank)
    (hker : ∀ u : n → ℝ, C₂ *ᵥ u = 0 → u ≠ 0 → 0 < u ⬝ᵥ (A₂ *ᵥ u)) :
    Function.Injective (negSaddleMatrix A₂ C₂).mulVec := by
  intro z₁ z₂ hz
  have hsub : negSaddleMatrix A₂ C₂ *ᵥ (z₁ - z₂) = 0 := by rw [mulVec_sub, hz, sub_self]
  set u : n → ℝ := fun i ↦ (z₁ - z₂) (Sum.inl i); set p : m → ℝ := fun j ↦ (z₁ - z₂) (Sum.inr j)
  have hsum : Sum.elim u p = z₁ - z₂ := by ext (i | j) <;> rfl
  rw [← hsum, negSaddleMatrix_mulVec_sumElim] at hsub
  have hAu : A₂ *ᵥ u = C₂ᵀ *ᵥ p := sub_eq_zero.mp (funext fun i ↦ congr_fun hsub (Sum.inl i))
  have hCu : C₂ *ᵥ u = 0 := neg_eq_zero.mp (funext fun j ↦ congr_fun hsub (Sum.inr j))
  have hquad : u ⬝ᵥ (A₂ *ᵥ u) = 0 := by
    rw [hAu, dotProduct_mulVec, vecMul_transpose, hCu, zero_dotProduct]
  have hu0 : u = 0 := by by_contra hu_ne; exact (hker u hCu hu_ne).ne' hquad
  have hp0 : p = 0 := hC₂.transpose_mulVec_eq_zero_iff.mp (by rw [← hAu, hu0, mulVec_zero])
  exact sub_eq_zero.mp (by rw [← hsum, hu0, hp0]; ext (i | j) <;> rfl)

/-- **Brezzi kernel-positivity nonsingularity**: `negSaddleMatrix A₂ C₂` is invertible when `C₂`
has full row rank and `A₂` is strictly positive on `ker C₂ \ {0}`. -/
theorem isUnit_negSaddleMatrix_of_ker_pos [Fintype m] [DecidableEq n] [DecidableEq m]
    {A₂ : Matrix n n ℝ} {C₂ : Matrix m n ℝ} (hC₂ : C₂.HasFullRowRank)
    (hker : ∀ u : n → ℝ, C₂ *ᵥ u = 0 → u ≠ 0 → 0 < u ⬝ᵥ (A₂ *ᵥ u)) :
    IsUnit (negSaddleMatrix A₂ C₂) :=
  isUnit_of_mulVec_injective (negSaddleMatrix_mulVec_injective hC₂ hker)

/-- **Unique solvability under kernel positivity**. -/
theorem existsUnique_negSaddleMatrix_mulVec_of_ker_pos [Fintype m] {A₂ : Matrix n n ℝ}
    {C₂ : Matrix m n ℝ} (hC₂ : C₂.HasFullRowRank)
    (hker : ∀ u : n → ℝ, C₂ *ᵥ u = 0 → u ≠ 0 → 0 < u ⬝ᵥ (A₂ *ᵥ u)) (rhs : n ⊕ m → ℝ) :
    ∃! z : n ⊕ m → ℝ, negSaddleMatrix A₂ C₂ *ᵥ z = rhs := by
  classical exact existsUnique_mulVec_of_isUnit (isUnit_negSaddleMatrix_of_ker_pos hC₂ hker) rhs

/-- Quantitative kernel coercivity on `n → ℝ` is equivalent to strict positivity on
`ker C₂ \ {0}`. -/
theorem exists_ker_coercive_iff_ker_pos {A₂ : Matrix n n ℝ} {C₂ : Matrix m n ℝ} :
    (∃ α > 0, ∀ u : n → ℝ, C₂ *ᵥ u = 0 → α * (u ⬝ᵥ u) ≤ u ⬝ᵥ (A₂ *ᵥ u)) ↔
      ∀ u : n → ℝ, C₂ *ᵥ u = 0 → u ≠ 0 → 0 < u ⬝ᵥ (A₂ *ᵥ u) := by
  refine ⟨fun ⟨α, hα, hcoerc⟩ u hCu hu ↦
    lt_of_lt_of_le (mul_pos hα (dotProduct_self_pos_of_ne_zero hu)) (hcoerc u hCu), fun hpos ↦ ?_⟩
  let S : Set (n → ℝ) := {u | C₂ *ᵥ u = 0 ∧ u ⬝ᵥ u = 1}
  have hnorm_mem : ∀ {u : n → ℝ}, C₂ *ᵥ u = 0 → u ≠ 0 → (Real.sqrt (u ⬝ᵥ u))⁻¹ • u ∈ S := by
    intro u hCu hu; have hdot_pos := dotProduct_self_pos_of_ne_zero hu
    refine ⟨by rw [mulVec_smul, hCu, smul_zero], ?_⟩
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, inv_pow,
      Real.sq_sqrt hdot_pos.le, inv_mul_cancel₀ hdot_pos.ne']
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · refine ⟨1, zero_lt_one, fun u hCu ↦ ?_⟩
    by_cases hu : u = 0; · subst hu; simp
    · exact False.elim ((Set.eq_empty_iff_forall_notMem.mp hS_empty _) (hnorm_mem hCu hu))
  · have hcont_C : Continuous (fun u : n → ℝ ↦ C₂ *ᵥ u) :=
      continuous_pi fun i ↦ by simp only [mulVec, dotProduct]; fun_prop
    have hcont_n : Continuous (fun u : n → ℝ ↦ u ⬝ᵥ u) := by simp only [dotProduct]; fun_prop
    have hcont_f : Continuous (fun u : n → ℝ ↦ u ⬝ᵥ (A₂ *ᵥ u)) := by
      simp only [dotProduct, mulVec]; fun_prop
    have hS_closed : IsClosed S :=
      (isClosed_eq hcont_C continuous_const).inter (isClosed_eq hcont_n continuous_const)
    have hS_sub : S ⊆ Metric.closedBall (0 : n → ℝ) 1 := fun u ⟨_, hu1⟩ ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ ?_
      have hj_sq : (u j) ^ 2 ≤ 1 := hu1 ▸ by
        simpa only [dotProduct, sq] using
          Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (u k)) (Finset.mem_univ j)
      simpa only [Real.norm_eq_abs] using
        abs_le_one_iff_mul_self_le_one.mpr (by simpa [sq] using hj_sq)
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
      (IsCompact.of_isClosed_subset (isCompact_closedBall (0 : n → ℝ) 1) hS_closed
        hS_sub).exists_isMinOn hS_ne hcont_f.continuousOn
    refine ⟨u₀ ⬝ᵥ (A₂ *ᵥ u₀), hpos u₀ hu₀_mem.1 (fun h0 ↦ by simpa [h0] using hu₀_mem.2),
      fun u hCu ↦ ?_⟩
    by_cases hu : u = 0; · subst hu; simp
    · have hdot_pos := dotProduct_self_pos_of_ne_zero hu
      have hmin := isMinOn_iff.mp hu₀_min _ (hnorm_mem hCu hu)
      simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hmin
      have hmin' : u₀ ⬝ᵥ (A₂ *ᵥ u₀) ≤ (u ⬝ᵥ u)⁻¹ * (u ⬝ᵥ (A₂ *ᵥ u)) := by
        simpa only [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hdot_pos.le] using hmin
      exact (mul_le_mul_of_nonneg_right hmin' hdot_pos.le).trans_eq
        (by rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hdot_pos.ne', one_mul])

/-- **Brezzi quantitative kernel-coercivity nonsingularity**. -/
theorem isUnit_negSaddleMatrix_of_ker_coercive [Fintype m] [DecidableEq n] [DecidableEq m]
    {A₂ : Matrix n n ℝ} {C₂ : Matrix m n ℝ} (hC₂ : C₂.HasFullRowRank)
    (hcoerc : ∃ α > 0, ∀ u : n → ℝ, C₂ *ᵥ u = 0 → α * (u ⬝ᵥ u) ≤ u ⬝ᵥ (A₂ *ᵥ u)) :
    IsUnit (negSaddleMatrix A₂ C₂) :=
  isUnit_negSaddleMatrix_of_ker_pos hC₂ (exists_ker_coercive_iff_ker_pos.mp hcoerc)

/-- **Unique solvability under quantitative kernel coercivity**. -/
theorem existsUnique_negSaddleMatrix_mulVec_of_ker_coercive [Fintype m] {A₂ : Matrix n n ℝ}
    {C₂ : Matrix m n ℝ} (hC₂ : C₂.HasFullRowRank)
    (hcoerc : ∃ α > 0, ∀ u : n → ℝ, C₂ *ᵥ u = 0 → α * (u ⬝ᵥ u) ≤ u ⬝ᵥ (A₂ *ᵥ u))
    (rhs : n ⊕ m → ℝ) : ∃! z : n ⊕ m → ℝ, negSaddleMatrix A₂ C₂ *ᵥ z = rhs := by
  classical
  exact existsUnique_mulVec_of_isUnit (isUnit_negSaddleMatrix_of_ker_coercive hC₂ hcoerc) rhs

/-- For SPSD `A₂`, strict positivity on `ker C₂ \ {0}` is equivalent to `ker A₂ ∩ ker C₂ = {0}`. -/
theorem PosSemidef.ker_pos_iff {A₂ : Matrix n n ℝ} (hA₂ : A₂.PosSemidef) {C₂ : Matrix m n ℝ} :
    (∀ u : n → ℝ, C₂ *ᵥ u = 0 → u ≠ 0 → 0 < u ⬝ᵥ (A₂ *ᵥ u)) ↔
      ∀ u : n → ℝ, A₂ *ᵥ u = 0 → C₂ *ᵥ u = 0 → u = 0 := by
  refine ⟨fun hpos u hAu hCu ↦ by by_contra hu; exact (hpos u hCu hu).ne' (by simp [hAu]),
    fun hker u hCu hu ↦ ?_⟩
  refine lt_of_le_of_ne (by simpa only [star_trivial] using hA₂.dotProduct_mulVec_nonneg u)
    fun h0 ↦ hu (hker u ?_ hCu)
  exact hA₂.dotProduct_mulVec_zero_iff.mp (by simpa only [star_trivial] using h0.symm)

/-- When `A₂` is SPSD, `IsUnit (negSaddleMatrix A₂ C₂)` holds iff `C₂.HasFullRowRank` and `A₂` is
strictly positive on `ker C₂ \ {0}`. -/
theorem PosSemidef.isUnit_negSaddleMatrix_iff [Fintype m] [DecidableEq n] [DecidableEq m]
    {A₂ : Matrix n n ℝ} (hA₂ : A₂.PosSemidef) {C₂ : Matrix m n ℝ} :
    IsUnit (negSaddleMatrix A₂ C₂) ↔
      C₂.HasFullRowRank ∧ ∀ u : n → ℝ, C₂ *ᵥ u = 0 → u ≠ 0 → 0 < u ⬝ᵥ (A₂ *ᵥ u) := by
  refine ⟨fun hunit ↦ ?_, fun ⟨hC₂, hker⟩ ↦ isUnit_negSaddleMatrix_of_ker_pos hC₂ hker⟩
  have hinj := mulVec_injective_of_isUnit hunit
  refine ⟨hasFullRowRank_iff_transpose_mulVec_injective.mpr fun p₁ p₂ hp ↦ ?_,
    hA₂.ker_pos_iff.mpr fun u hAu hCu ↦ ?_⟩
  · have hz : negSaddleMatrix A₂ C₂ *ᵥ Sum.elim 0 (p₁ - p₂) = 0 := by
      simp only [negSaddleMatrix_mulVec_sumElim, mulVec_zero, mulVec_sub, hp, sub_self, neg_zero]
      ext (i | j) <;> rfl
    exact sub_eq_zero.mp (funext fun j ↦
      congr_fun (hinj (hz.trans (mulVec_zero _).symm)) (Sum.inr j))
  · have hz : negSaddleMatrix A₂ C₂ *ᵥ Sum.elim u 0 = 0 := by
      simp only [negSaddleMatrix_mulVec_sumElim, mulVec_zero, sub_zero, hAu, hCu, neg_zero]
      ext (i | j) <;> rfl
    exact funext fun i ↦ congr_fun (hinj (hz.trans (mulVec_zero _).symm)) (Sum.inl i)

/-- If `A₂` is SPSD with `ker A₂ ∩ ker C₂ = {0}` and `C₂.HasFullRowRank`, `negSaddleMatrix A₂ C₂`
is invertible. -/
theorem isUnit_negSaddleMatrix_of_posSemidef [Fintype m] [DecidableEq n] [DecidableEq m]
    {A₂ : Matrix n n ℝ} (hA₂ : A₂.PosSemidef) {C₂ : Matrix m n ℝ} (hC₂ : C₂.HasFullRowRank)
    (hker : ∀ u : n → ℝ, A₂ *ᵥ u = 0 → C₂ *ᵥ u = 0 → u = 0) :
    IsUnit (negSaddleMatrix A₂ C₂) :=
  isUnit_negSaddleMatrix_of_ker_pos hC₂ (hA₂.ker_pos_iff.mpr hker)

/-- Any real square matrix with a nonzero kernel vector is neither invertible nor SPD. -/
theorem not_isUnit_and_not_posDef_of_exists_mulVec_eq_zero [DecidableEq n] {A₂ : Matrix n n ℝ}
    (hsing : ∃ u : n → ℝ, u ≠ 0 ∧ A₂ *ᵥ u = 0) : ¬ IsUnit A₂ ∧ ¬ A₂.PosDef := by
  obtain ⟨u, hu_ne, hAu⟩ := hsing
  have hnot : ¬ IsUnit A₂ := fun hA ↦
    hu_ne (mulVec_injective_of_isUnit hA (hAu.trans (mulVec_zero A₂).symm))
  exact ⟨hnot, fun hpd ↦ hnot hpd.isUnit⟩

/-- **Singular-primal compatibility**: `negSaddleMatrix A₂ C₂` is invertible while `A₂` is singular
and not SPD whenever `C₂.HasFullRowRank`, `A₂ > 0` on `ker C₂ \ {0}`, and `ker A₂ ≠ {0}`. -/
theorem isUnit_negSaddleMatrix_and_not_isUnit_primal [Fintype m] [DecidableEq n] [DecidableEq m]
    {A₂ : Matrix n n ℝ} {C₂ : Matrix m n ℝ} (hC₂ : C₂.HasFullRowRank)
    (hker : ∀ u : n → ℝ, C₂ *ᵥ u = 0 → u ≠ 0 → 0 < u ⬝ᵥ (A₂ *ᵥ u))
    (hsing : ∃ u : n → ℝ, u ≠ 0 ∧ A₂ *ᵥ u = 0) :
    IsUnit (negSaddleMatrix A₂ C₂) ∧ ¬ IsUnit A₂ ∧ ¬ A₂.PosDef :=
  ⟨isUnit_negSaddleMatrix_of_ker_pos hC₂ hker,
    not_isUnit_and_not_posDef_of_exists_mulVec_eq_zero hsing⟩
end NegSaddleReal

/-! ### 2. Zero-Diagonal Singularity Obstructing Jacobi, Gauss–Seidel, and SOR -/

section ZeroDiagGeneral
section DiagObstruction
variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R] {M : Matrix I I R}
/-- If `M` has a zero diagonal entry, `det (diagPart M) = 0`. -/
theorem det_diagPart_eq_zero_of_exists_diag_eq_zero (h : ∃ k : I, M k k = 0) :
    M.diagPart.det = 0 := by
  obtain ⟨k, hk⟩ := h; rw [det_diagPart]; exact Finset.prod_eq_zero (Finset.mem_univ k) hk
/-- Over a nontrivial commutative ring, a zero diagonal entry makes `diagPart M` non-invertible. -/
theorem not_isUnit_diagPart_of_exists_diag_eq_zero [Nontrivial R] (h : ∃ k : I, M k k = 0) :
    ¬ IsUnit M.diagPart := fun hunit ↦ by
  have hdet := M.diagPart.isUnit_iff_isUnit_det.mp hunit
  rw [det_diagPart_eq_zero_of_exists_diag_eq_zero h] at hdet; exact not_isUnit_zero hdet
/-- Over a nontrivial commutative ring, a zero diagonal entry obstructs Jacobi splitting. -/
theorem not_isMatrixSplitting_jacobi_of_exists_diag_eq_zero [Nontrivial R]
    (h : ∃ k : I, M k k = 0) : ¬ M.IsMatrixSplitting M.diagPart (M.diagPart - M) := fun hsplit ↦
  not_isUnit_diagPart_of_exists_diag_eq_zero h hsplit.isUnit
end DiagObstruction

section SORObstruction
variable {I K : Type*} [LinearOrder I] [Field K]
/-- For every `ω`, the SOR preconditioner `M.sorM ω` is lower triangular. -/
theorem isLowerTriangular_sorM (M : Matrix I I K) (ω : K) :
    (M.sorM ω).IsLowerTriangular := fun i j hij ↦ by
  change i < j at hij; simp [sorM_def, hij.ne, not_lt_of_gt hij]
@[simp, grind =] theorem sorM_apply_self (M : Matrix I I K) (ω : K) (k : I) :
    M.sorM ω k k = ω⁻¹ * M k k := by simp [sorM_def]
/-- For every `ω : K`, `det (M.sorM ω) = ∏ k : I, (ω⁻¹ * M k k)`. -/
@[simp, grind =] theorem det_sorM [Fintype I] (M : Matrix I I K) (ω : K) :
    (M.sorM ω).det = ∏ k : I, (ω⁻¹ * M k k) := by
  rw [det_of_isLowerTriangular (M.sorM ω) (isLowerTriangular_sorM M ω)]
  exact Finset.prod_congr rfl fun k _ ↦ sorM_apply_self M ω k
/-- If `M` has a zero diagonal entry, `det (M.sorM ω) = 0` for every `ω : K`. -/
theorem det_sorM_eq_zero_of_exists_diag_eq_zero [Fintype I] {M : Matrix I I K}
    (h : ∃ k : I, M k k = 0) (ω : K) : (M.sorM ω).det = 0 := by
  obtain ⟨k, hk⟩ := h; rw [det_sorM]; exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
/-- If `M` has a zero diagonal entry, `M.sorM ω` is singular for every `ω : K`. -/
theorem not_isUnit_sorM_of_exists_diag_eq_zero [Fintype I] {M : Matrix I I K}
    (h : ∃ k : I, M k k = 0) (ω : K) : ¬ IsUnit (M.sorM ω) := fun hunit ↦ by
  have hdet := (M.sorM ω).isUnit_iff_isUnit_det.mp hunit
  rw [det_sorM_eq_zero_of_exists_diag_eq_zero h ω] at hdet; exact not_isUnit_zero hdet
/-- If `M` has a zero diagonal entry, `(M.sorM ω, M.sorN ω)` is not a nonsingular splitting. -/
theorem not_isMatrixSplitting_sor_of_exists_diag_eq_zero [Fintype I] {M : Matrix I I K}
    (h : ∃ k : I, M k k = 0) (ω : K) : ¬ M.IsMatrixSplitting (M.sorM ω) (M.sorN ω) := fun hsplit ↦
  not_isUnit_sorM_of_exists_diag_eq_zero h ω hsplit.isUnit
end SORObstruction
end ZeroDiagGeneral

section ZeroDiagNegSaddle
section JacobiNegSaddle
variable {n m R : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [CommRing R]
  [Nonempty m]
/-- When `[Nonempty m]`, `det (diagPart (negSaddleMatrix A₂ C₂)) = 0`. -/
theorem det_diagPart_negSaddleMatrix_eq_zero (A₂ : Matrix n n R) (C₂ : Matrix m n R) :
    (negSaddleMatrix A₂ C₂).diagPart.det = 0 :=
  let ⟨i₀⟩ := ‹Nonempty m›
  det_diagPart_eq_zero_of_exists_diag_eq_zero ⟨Sum.inr i₀, negSaddleMatrix_inr_inr A₂ C₂ i₀ i₀⟩
/-- When `[Nonempty m]` over a nontrivial commutative ring, `diagPart (negSaddleMatrix A₂ C₂)` is
not a unit. -/
theorem not_isUnit_diagPart_negSaddleMatrix [Nontrivial R] (A₂ : Matrix n n R)
    (C₂ : Matrix m n R) : ¬ IsUnit (negSaddleMatrix A₂ C₂).diagPart :=
  let ⟨i₀⟩ := ‹Nonempty m›
  not_isUnit_diagPart_of_exists_diag_eq_zero ⟨Sum.inr i₀, negSaddleMatrix_inr_inr A₂ C₂ i₀ i₀⟩
/-- When `[Nonempty m]` over a nontrivial commutative ring, Jacobi is not a nonsingular splitting of
`negSaddleMatrix A₂ C₂`. -/
theorem not_isMatrixSplitting_jacobi_negSaddleMatrix [Nontrivial R] (A₂ : Matrix n n R)
    (C₂ : Matrix m n R) :
    ¬ (negSaddleMatrix A₂ C₂).IsMatrixSplitting (negSaddleMatrix A₂ C₂).diagPart
      ((negSaddleMatrix A₂ C₂).diagPart - negSaddleMatrix A₂ C₂) :=
  let ⟨i₀⟩ := ‹Nonempty m›
  not_isMatrixSplitting_jacobi_of_exists_diag_eq_zero
    ⟨Sum.inr i₀, negSaddleMatrix_inr_inr A₂ C₂ i₀ i₀⟩
end JacobiNegSaddle

section ReindexedSOR
variable {n m I K : Type*} [Fintype I] [LinearOrder I] [Field K] [Nonempty m]
variable (A₂ : Matrix n n K) (C₂ : Matrix m n K) (e : n ⊕ m ≃ I)
/-- When `[Nonempty m]`, `det (sorM ((negSaddleMatrix A₂ C₂).reindex e e) ω) = 0` for all `ω`. -/
theorem det_sorM_reindex_negSaddleMatrix_eq_zero (ω : K) :
    (((negSaddleMatrix A₂ C₂).reindex e e).sorM ω).det = 0 :=
  let ⟨i₀⟩ := ‹Nonempty m›
  det_sorM_eq_zero_of_exists_diag_eq_zero ⟨e (Sum.inr i₀), by simp⟩ ω
/-- When `[Nonempty m]`, `sorM ((negSaddleMatrix A₂ C₂).reindex e e) ω` is singular for all `ω`. -/
theorem not_isUnit_sorM_reindex_negSaddleMatrix (ω : K) :
    ¬ IsUnit (((negSaddleMatrix A₂ C₂).reindex e e).sorM ω) :=
  let ⟨i₀⟩ := ‹Nonempty m›
  not_isUnit_sorM_of_exists_diag_eq_zero ⟨e (Sum.inr i₀), by simp⟩ ω
/-- When `[Nonempty m]`, SOR is not a nonsingular splitting of `(negSaddleMatrix A₂ C₂).reindex e e`
for any `ω : K`. -/
theorem not_isMatrixSplitting_sor_reindex_negSaddleMatrix (ω : K) :
    ¬ ((negSaddleMatrix A₂ C₂).reindex e e).IsMatrixSplitting
      (((negSaddleMatrix A₂ C₂).reindex e e).sorM ω)
      (((negSaddleMatrix A₂ C₂).reindex e e).sorN ω) :=
  let ⟨i₀⟩ := ‹Nonempty m›
  not_isMatrixSplitting_sor_of_exists_diag_eq_zero ⟨e (Sum.inr i₀), by simp⟩ ω
/-- When `[Nonempty m]`, Gauss–Seidel is not a nonsingular splitting of
`(negSaddleMatrix A₂ C₂).reindex e e`. -/
theorem not_isMatrixSplitting_gaussSeidel_reindex_negSaddleMatrix :
    ¬ ((negSaddleMatrix A₂ C₂).reindex e e).IsMatrixSplitting
      (((negSaddleMatrix A₂ C₂).reindex e e).diagPart -
        ((negSaddleMatrix A₂ C₂).reindex e e).strictLowerNegPart)
      ((negSaddleMatrix A₂ C₂).reindex e e).strictUpperNegPart := by
  simpa only [sorM_one, sorN_one] using not_isMatrixSplitting_sor_reindex_negSaddleMatrix A₂ C₂ e 1
end ReindexedSOR
end ZeroDiagNegSaddle

/-! ### 3. Coupled $2 \times 2$ Block Preconditioners ($P_1, P_2, P_3$) and Approximations -/

section BlockPrecondDefs
variable {n₁ n₂ R : Type*}

section Coupled
variable (A₁ : Matrix n₁ n₁ R) (C₁ : Matrix n₂ n₁ R) (B : Matrix n₂ n₂ R)
/-- Coupled symmetric-pattern $2 \times 2$ block matrix `[[A₁, C₁ᵀ], [C₁, B]]`. -/
def coupledBlockMatrix : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) R := fromBlocks A₁ C₁ᵀ C₁ B
theorem coupledBlockMatrix_def : coupledBlockMatrix A₁ C₁ B = fromBlocks A₁ C₁ᵀ C₁ B := by rfl
@[simp, grind =] theorem coupledBlockMatrix_inl_inl (i j : n₁) :
    coupledBlockMatrix A₁ C₁ B (Sum.inl i) (Sum.inl j) = A₁ i j := by rfl
@[simp, grind =] theorem coupledBlockMatrix_inl_inr (i : n₁) (j : n₂) :
    coupledBlockMatrix A₁ C₁ B (Sum.inl i) (Sum.inr j) = C₁ j i := by rfl
@[simp, grind =] theorem coupledBlockMatrix_inr_inl (i : n₂) (j : n₁) :
    coupledBlockMatrix A₁ C₁ B (Sum.inr i) (Sum.inl j) = C₁ i j := by rfl
@[simp, grind =] theorem coupledBlockMatrix_inr_inr (i j : n₂) :
    coupledBlockMatrix A₁ C₁ B (Sum.inr i) (Sum.inr j) = B i j := by rfl
@[simp, grind =] theorem transpose_coupledBlockMatrix :
    (coupledBlockMatrix A₁ C₁ B)ᵀ = coupledBlockMatrix A₁ᵀ C₁ Bᵀ := by ext (i | i) (j | j) <;> rfl
@[simp, grind =] theorem coupledBlockMatrix_mulVec_sumElim [Fintype n₁] [Fintype n₂]
    [NonUnitalNonAssocSemiring R] (x₁ : n₁ → R) (x₂ : n₂ → R) :
    coupledBlockMatrix A₁ C₁ B *ᵥ Sum.elim x₁ x₂ =
      Sum.elim (A₁ *ᵥ x₁ + C₁ᵀ *ᵥ x₂) (C₁ *ᵥ x₁ + B *ᵥ x₂) := by
  rw [coupledBlockMatrix_def, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
end Coupled

/-- If `A₁` and `B` are symmetric, `coupledBlockMatrix A₁ C₁ B` is symmetric. -/
theorem IsSymm.coupledBlockMatrix {A₁ : Matrix n₁ n₁ R} {B : Matrix n₂ n₂ R}
    (hA₁ : A₁.IsSymm) (C₁ : Matrix n₂ n₁ R) (hB : B.IsSymm) :
    (Matrix.coupledBlockMatrix A₁ C₁ B).IsSymm := by
  rw [Matrix.IsSymm, transpose_coupledBlockMatrix, hA₁.eq, hB.eq]

section PrecondZero
variable [Zero R] (A₁ : Matrix n₁ n₁ R) (C₁ : Matrix n₂ n₁ R) (B : Matrix n₂ n₂ R)
/-- Block upper-triangular preconditioner `P₁ = [[A₁, C₁ᵀ], [0, B]]`. -/
def blockUpperPrecond : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) R := fromBlocks A₁ C₁ᵀ 0 B
theorem blockUpperPrecond_def : blockUpperPrecond A₁ C₁ B = fromBlocks A₁ C₁ᵀ 0 B := by rfl
@[simp, grind =] theorem blockUpperPrecond_inl_inl (i j : n₁) :
    blockUpperPrecond A₁ C₁ B (Sum.inl i) (Sum.inl j) = A₁ i j := by rfl
@[simp, grind =] theorem blockUpperPrecond_inl_inr (i : n₁) (j : n₂) :
    blockUpperPrecond A₁ C₁ B (Sum.inl i) (Sum.inr j) = C₁ j i := by rfl
@[simp, grind =] theorem blockUpperPrecond_inr_inl (i : n₂) (j : n₁) :
    blockUpperPrecond A₁ C₁ B (Sum.inr i) (Sum.inl j) = 0 := by rfl
@[simp, grind =] theorem blockUpperPrecond_inr_inr (i j : n₂) :
    blockUpperPrecond A₁ C₁ B (Sum.inr i) (Sum.inr j) = B i j := by rfl
/-- Block lower-triangular preconditioner `P₂ = [[A₁, 0], [C₁, B]]`. -/
def blockLowerPrecond : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) R := fromBlocks A₁ 0 C₁ B
theorem blockLowerPrecond_def : blockLowerPrecond A₁ C₁ B = fromBlocks A₁ 0 C₁ B := by rfl
@[simp, grind =] theorem blockLowerPrecond_inl_inl (i j : n₁) :
    blockLowerPrecond A₁ C₁ B (Sum.inl i) (Sum.inl j) = A₁ i j := by rfl
@[simp, grind =] theorem blockLowerPrecond_inl_inr (i : n₁) (j : n₂) :
    blockLowerPrecond A₁ C₁ B (Sum.inl i) (Sum.inr j) = 0 := by rfl
@[simp, grind =] theorem blockLowerPrecond_inr_inl (i : n₂) (j : n₁) :
    blockLowerPrecond A₁ C₁ B (Sum.inr i) (Sum.inl j) = C₁ i j := by rfl
@[simp, grind =] theorem blockLowerPrecond_inr_inr (i j : n₂) :
    blockLowerPrecond A₁ C₁ B (Sum.inr i) (Sum.inr j) = B i j := by rfl
/-- Block-diagonal preconditioner `P₃ = [[A₁, 0], [0, B]]`. -/
def blockDiagPrecond : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) R := fromBlocks A₁ 0 0 B
theorem blockDiagPrecond_def : blockDiagPrecond A₁ B = fromBlocks A₁ 0 0 B := by rfl
@[simp, grind =] theorem blockDiagPrecond_inl_inl (i j : n₁) :
    blockDiagPrecond A₁ B (Sum.inl i) (Sum.inl j) = A₁ i j := by rfl
@[simp, grind =] theorem blockDiagPrecond_inl_inr (i : n₁) (j : n₂) :
    blockDiagPrecond A₁ B (Sum.inl i) (Sum.inr j) = 0 := by rfl
@[simp, grind =] theorem blockDiagPrecond_inr_inl (i : n₂) (j : n₁) :
    blockDiagPrecond A₁ B (Sum.inr i) (Sum.inl j) = 0 := by rfl
@[simp, grind =] theorem blockDiagPrecond_inr_inr (i j : n₂) :
    blockDiagPrecond A₁ B (Sum.inr i) (Sum.inr j) = B i j := by rfl
@[simp, grind =] theorem transpose_blockUpperPrecond :
    (blockUpperPrecond A₁ C₁ B)ᵀ = blockLowerPrecond A₁ᵀ C₁ Bᵀ := by ext (i | i) (j | j) <;> rfl
@[simp, grind =] theorem transpose_blockLowerPrecond :
    (blockLowerPrecond A₁ C₁ B)ᵀ = blockUpperPrecond A₁ᵀ C₁ Bᵀ := by ext (i | i) (j | j) <;> rfl
@[simp, grind =] theorem transpose_blockDiagPrecond :
    (blockDiagPrecond A₁ B)ᵀ = blockDiagPrecond A₁ᵀ Bᵀ := by ext (i | i) (j | j) <;> rfl
end PrecondZero

/-- If `A₁` and `B` are symmetric, `blockDiagPrecond A₁ B` is symmetric. -/
theorem IsSymm.blockDiagPrecond [Zero R] {A₁ : Matrix n₁ n₁ R} {B : Matrix n₂ n₂ R}
    (hA₁ : A₁.IsSymm) (hB : B.IsSymm) : (Matrix.blockDiagPrecond A₁ B).IsSymm := by
  rw [Matrix.IsSymm, transpose_blockDiagPrecond, hA₁.eq, hB.eq]
end BlockPrecondDefs

section BlockPrecondAlgebra
variable {n₁ n₂ R : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂] [CommRing R]

@[simp, grind =] theorem det_blockUpperPrecond (A₁ : Matrix n₁ n₁ R) (C₁ : Matrix n₂ n₁ R)
    (B : Matrix n₂ n₂ R) : (blockUpperPrecond A₁ C₁ B).det = A₁.det * B.det :=
  det_fromBlocks_zero₂₁ A₁ C₁ᵀ B
@[simp, grind =] theorem det_blockLowerPrecond (A₁ : Matrix n₁ n₁ R) (C₁ : Matrix n₂ n₁ R)
    (B : Matrix n₂ n₂ R) : (blockLowerPrecond A₁ C₁ B).det = A₁.det * B.det :=
  det_fromBlocks_zero₁₂ A₁ C₁ B
@[simp, grind =] theorem det_blockDiagPrecond (A₁ : Matrix n₁ n₁ R) (B : Matrix n₂ n₂ R) :
    (blockDiagPrecond A₁ B).det = A₁.det * B.det := det_fromBlocks_zero₂₁ A₁ 0 B
@[simp, grind =] theorem isUnit_blockUpperPrecond_iff {A₁ : Matrix n₁ n₁ R} {C₁ : Matrix n₂ n₁ R}
    {B : Matrix n₂ n₂ R} : IsUnit (blockUpperPrecond A₁ C₁ B) ↔ IsUnit A₁ ∧ IsUnit B :=
  isUnit_fromBlocks_zero₂₁
@[simp, grind =] theorem isUnit_blockLowerPrecond_iff {A₁ : Matrix n₁ n₁ R} {C₁ : Matrix n₂ n₁ R}
    {B : Matrix n₂ n₂ R} : IsUnit (blockLowerPrecond A₁ C₁ B) ↔ IsUnit A₁ ∧ IsUnit B :=
  isUnit_fromBlocks_zero₁₂
@[simp, grind =] theorem isUnit_blockDiagPrecond_iff {A₁ : Matrix n₁ n₁ R} {B : Matrix n₂ n₂ R} :
    IsUnit (blockDiagPrecond A₁ B) ↔ IsUnit A₁ ∧ IsUnit B := isUnit_fromBlocks_zero₂₁

/-- **Exact inverse of `blockUpperPrecond`** when `A₁` and `B` are units. -/
theorem inv_blockUpperPrecond {A₁ : Matrix n₁ n₁ R} (C₁ : Matrix n₂ n₁ R) {B : Matrix n₂ n₂ R}
    (hA₁ : IsUnit A₁) (hB : IsUnit B) :
    (blockUpperPrecond A₁ C₁ B)⁻¹ = fromBlocks A₁⁻¹ (-A₁⁻¹ * C₁ᵀ * B⁻¹) 0 B⁻¹ := by
  have hdetA := A₁.isUnit_iff_isUnit_det.mp hA₁; have hdetB := B.isUnit_iff_isUnit_det.mp hB
  apply Matrix.inv_eq_right_inv; rw [blockUpperPrecond_def, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    mul_nonsing_inv A₁ hdetA, mul_nonsing_inv B hdetB]
  have h12 : A₁ * (-A₁⁻¹ * C₁ᵀ * B⁻¹) + C₁ᵀ * B⁻¹ = 0 := by
    simp only [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, mul_nonsing_inv A₁ hdetA,
      Matrix.one_mul, neg_add_cancel]
  rw [h12, fromBlocks_one]

/-- **Exact inverse of `blockLowerPrecond`** when `A₁` and `B` are units. -/
theorem inv_blockLowerPrecond {A₁ : Matrix n₁ n₁ R} (C₁ : Matrix n₂ n₁ R) {B : Matrix n₂ n₂ R}
    (hA₁ : IsUnit A₁) (hB : IsUnit B) :
    (blockLowerPrecond A₁ C₁ B)⁻¹ = fromBlocks A₁⁻¹ 0 (-B⁻¹ * C₁ * A₁⁻¹) B⁻¹ := by
  have hdetA := A₁.isUnit_iff_isUnit_det.mp hA₁; have hdetB := B.isUnit_iff_isUnit_det.mp hB
  apply Matrix.inv_eq_right_inv; rw [blockLowerPrecond_def, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    mul_nonsing_inv A₁ hdetA, mul_nonsing_inv B hdetB]
  have h21 : C₁ * A₁⁻¹ + B * (-B⁻¹ * C₁ * A₁⁻¹) = 0 := by
    simp only [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, mul_nonsing_inv B hdetB,
      Matrix.one_mul, add_neg_cancel]
  rw [h21, fromBlocks_one]

/-- **Exact inverse of `blockDiagPrecond`** when `A₁` and `B` are units. -/
theorem inv_blockDiagPrecond {A₁ : Matrix n₁ n₁ R} {B : Matrix n₂ n₂ R}
    (hA₁ : IsUnit A₁) (hB : IsUnit B) :
    (blockDiagPrecond A₁ B)⁻¹ = fromBlocks A₁⁻¹ 0 0 B⁻¹ := by
  have hdetA := A₁.isUnit_iff_isUnit_det.mp hA₁; have hdetB := B.isUnit_iff_isUnit_det.mp hB
  apply Matrix.inv_eq_right_inv; rw [blockDiagPrecond_def, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    mul_nonsing_inv A₁ hdetA, mul_nonsing_inv B hdetB, fromBlocks_one]

/-- Multiplying `blockUpperPrecond A₁ C₁ B` by `fromBlocks A₁⁻¹ (-A₁ * C₁ᵀ * B⁻¹) 0 B⁻¹` leaves the
upper-right defect `(1 - A₁ ^ 2) * C₁ᵀ * B⁻¹`. -/
theorem blockUpperPrecond_mul_uninvertedUpper {A₁ : Matrix n₁ n₁ R} (C₁ : Matrix n₂ n₁ R)
    {B : Matrix n₂ n₂ R} (hA₁ : IsUnit A₁) (hB : IsUnit B) :
    blockUpperPrecond A₁ C₁ B * fromBlocks A₁⁻¹ (-A₁ * C₁ᵀ * B⁻¹) 0 B⁻¹ =
      fromBlocks 1 ((1 - A₁ ^ 2) * C₁ᵀ * B⁻¹) 0 1 := by
  have hdetA := A₁.isUnit_iff_isUnit_det.mp hA₁; have hdetB := B.isUnit_iff_isUnit_det.mp hB
  rw [blockUpperPrecond_def, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    mul_nonsing_inv A₁ hdetA, mul_nonsing_inv B hdetB]
  congr 1
  simp only [Matrix.sub_mul, Matrix.one_mul, sq, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  abel

/-- When `A₁` and `B` are units, `fromBlocks A₁⁻¹ (-A₁ * C₁ᵀ * B⁻¹) 0 B⁻¹` equals
`(blockUpperPrecond A₁ C₁ B)⁻¹` iff `(1 - A₁ ^ 2) * C₁ᵀ = 0`. -/
theorem uninvertedUpper_eq_inv_blockUpperPrecond_iff {A₁ : Matrix n₁ n₁ R} {C₁ : Matrix n₂ n₁ R}
    {B : Matrix n₂ n₂ R} (hA₁ : IsUnit A₁) (hB : IsUnit B) :
    fromBlocks A₁⁻¹ (-A₁ * C₁ᵀ * B⁻¹) 0 B⁻¹ = (blockUpperPrecond A₁ C₁ B)⁻¹ ↔
      (1 - A₁ ^ 2) * C₁ᵀ = 0 := by
  have hdetB := B.isUnit_iff_isUnit_det.mp hB
  have hdetP₁ := (blockUpperPrecond A₁ C₁ B).isUnit_iff_isUnit_det.mp
    (isUnit_blockUpperPrecond_iff.mpr ⟨hA₁, hB⟩)
  refine ⟨fun heq ↦ ?_, fun hzero ↦ ?_⟩
  · have hmul : blockUpperPrecond A₁ C₁ B * fromBlocks A₁⁻¹ (-A₁ * C₁ᵀ * B⁻¹) 0 B⁻¹ = 1 := by
      rw [heq, mul_nonsing_inv _ hdetP₁]
    rw [blockUpperPrecond_mul_uninvertedUpper C₁ hA₁ hB, ← fromBlocks_one, fromBlocks_inj] at hmul
    calc (1 - A₁ ^ 2) * C₁ᵀ = ((1 - A₁ ^ 2) * C₁ᵀ * B⁻¹) * B := by
            rw [Matrix.mul_assoc, nonsing_inv_mul B hdetB, Matrix.mul_one]
      _ = 0 := by rw [hmul.2.1, Matrix.zero_mul]
  · symm; apply Matrix.inv_eq_right_inv
    rw [blockUpperPrecond_mul_uninvertedUpper C₁ hA₁ hB, hzero, Matrix.zero_mul, fromBlocks_one]

/-- Whenever `(1 - A₁ ^ 2) * C₁ᵀ ≠ 0`, the uninverted upper-right formula is not a right inverse. -/
theorem blockUpperPrecond_mul_uninvertedUpper_ne_one {A₁ : Matrix n₁ n₁ R} {C₁ : Matrix n₂ n₁ R}
    {B : Matrix n₂ n₂ R} (hA₁ : IsUnit A₁) (hB : IsUnit B) (hne : (1 - A₁ ^ 2) * C₁ᵀ ≠ 0) :
    blockUpperPrecond A₁ C₁ B * fromBlocks A₁⁻¹ (-A₁ * C₁ᵀ * B⁻¹) 0 B⁻¹ ≠ 1 := fun h1 ↦
  hne ((uninvertedUpper_eq_inv_blockUpperPrecond_iff hA₁ hB).mp (Matrix.inv_eq_right_inv h1).symm)

/-- **Transpose-similarity identity**: `(P₂⁻¹ * A)ᵀ = P₁ * (P₁⁻¹ * A) * P₁⁻¹` when `A₁` and `B` are
invertible and symmetric. -/
theorem transpose_blockLowerPrecond_inv_mul_coupledBlockMatrix {A₁ : Matrix n₁ n₁ R}
    {C₁ : Matrix n₂ n₁ R} {B : Matrix n₂ n₂ R} (hA₁ : IsUnit A₁) (hB : IsUnit B)
    (hA₁_symm : A₁.IsSymm) (hB_symm : B.IsSymm) :
    ((blockLowerPrecond A₁ C₁ B)⁻¹ * coupledBlockMatrix A₁ C₁ B)ᵀ =
      blockUpperPrecond A₁ C₁ B *
        ((blockUpperPrecond A₁ C₁ B)⁻¹ * coupledBlockMatrix A₁ C₁ B) *
        (blockUpperPrecond A₁ C₁ B)⁻¹ := by
  have hdetP₁ := (blockUpperPrecond A₁ C₁ B).isUnit_iff_isUnit_det.mp
    (isUnit_blockUpperPrecond_iff.mpr ⟨hA₁, hB⟩)
  have hP₂T : (blockLowerPrecond A₁ C₁ B)ᵀ = blockUpperPrecond A₁ C₁ B := by
    rw [transpose_blockLowerPrecond, hA₁_symm.eq, hB_symm.eq]
  rw [transpose_mul, (hA₁_symm.coupledBlockMatrix C₁ hB_symm).eq, transpose_nonsing_inv, hP₂T,
    ← Matrix.mul_assoc (blockUpperPrecond A₁ C₁ B) (blockUpperPrecond A₁ C₁ B)⁻¹,
    mul_nonsing_inv _ hdetP₁, Matrix.one_mul]

/-- **Characteristic polynomial equality** of `P₂⁻¹ * A` and `P₁⁻¹ * A` when `A₁` and `B` are
invertible and symmetric. -/
theorem charpoly_blockLowerPrecond_inv_mul_coupledBlockMatrix {A₁ : Matrix n₁ n₁ R}
    {C₁ : Matrix n₂ n₁ R} {B : Matrix n₂ n₂ R} (hA₁ : IsUnit A₁) (hB : IsUnit B)
    (hA₁_symm : A₁.IsSymm) (hB_symm : B.IsSymm) :
    ((blockLowerPrecond A₁ C₁ B)⁻¹ * coupledBlockMatrix A₁ C₁ B).charpoly =
      ((blockUpperPrecond A₁ C₁ B)⁻¹ * coupledBlockMatrix A₁ C₁ B).charpoly := by
  have hdetP₁ := (blockUpperPrecond A₁ C₁ B).isUnit_iff_isUnit_det.mp
    (isUnit_blockUpperPrecond_iff.mpr ⟨hA₁, hB⟩)
  rw [← charpoly_transpose,
    transpose_blockLowerPrecond_inv_mul_coupledBlockMatrix hA₁ hB hA₁_symm hB_symm,
    ← Matrix.mul_assoc (blockUpperPrecond A₁ C₁ B) (blockUpperPrecond A₁ C₁ B)⁻¹,
    mul_nonsing_inv _ hdetP₁, Matrix.one_mul, Matrix.charpoly_mul_comm]

/-- **Extension-of-scalars spectral equality** of `(P₂⁻¹ * A).map f` and `(P₁⁻¹ * A).map f`. -/
theorem spectrum_map_blockLowerPrecond_inv_mul_coupledBlockMatrix {S : Type*} [CommRing S]
    (f : R →+* S) {A₁ : Matrix n₁ n₁ R} {C₁ : Matrix n₂ n₁ R} {B : Matrix n₂ n₂ R}
    (hA₁ : IsUnit A₁) (hB : IsUnit B) (hA₁_symm : A₁.IsSymm) (hB_symm : B.IsSymm) :
    spectrum S (((blockLowerPrecond A₁ C₁ B)⁻¹ * coupledBlockMatrix A₁ C₁ B).map f) =
      spectrum S (((blockUpperPrecond A₁ C₁ B)⁻¹ * coupledBlockMatrix A₁ C₁ B).map f) := by
  have hdetP₁ := (blockUpperPrecond A₁ C₁ B).isUnit_iff_isUnit_det.mp
    (isUnit_blockUpperPrecond_iff.mpr ⟨hA₁, hB⟩)
  let P := (blockUpperPrecond A₁ C₁ B).map f; let Q := ((blockUpperPrecond A₁ C₁ B)⁻¹).map f
  have hPQ : P * Q = 1 := by
    rw [← Matrix.map_mul, mul_nonsing_inv _ hdetP₁, Matrix.map_one f f.map_zero f.map_one]
  have hQP : Q * P = 1 := by
    rw [← Matrix.map_mul, nonsing_inv_mul _ hdetP₁, Matrix.map_one f f.map_zero f.map_one]
  have hP_u : IsUnit P := isUnit_iff_exists_inv.mpr ⟨Q, hPQ⟩
  have hQ_u : IsUnit Q := isUnit_iff_exists_inv.mpr ⟨P, hQP⟩
  let X := ((blockLowerPrecond A₁ C₁ B)⁻¹ * coupledBlockMatrix A₁ C₁ B).map f
  let Y := ((blockUpperPrecond A₁ C₁ B)⁻¹ * coupledBlockMatrix A₁ C₁ B).map f
  have hsim : Xᵀ = P * Y * Q := by
    change (((blockLowerPrecond A₁ C₁ B)⁻¹ * coupledBlockMatrix A₁ C₁ B)ᵀ).map f = _
    rw [transpose_blockLowerPrecond_inv_mul_coupledBlockMatrix hA₁ hB hA₁_symm hB_symm,
      Matrix.map_mul, Matrix.map_mul]
  ext μ; simp only [spectrum.mem_iff, not_iff_not]
  have hT : (algebraMap S (Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) S) μ - X)ᵀ =
      algebraMap S (Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) S) μ - Xᵀ := by
    ext i j; by_cases hij : i = j <;> simp [Algebra.algebraMap_eq_smul_one, hij, eq_comm]
  have hconj : algebraMap S (Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) S) μ - P * Y * Q =
      P * (algebraMap S (Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) S) μ - Y) * Q := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, hPQ]
  calc IsUnit (algebraMap S _ μ - X)
      ↔ IsUnit (algebraMap S _ μ - X)ᵀ.det := by rw [isUnit_iff_isUnit_det, det_transpose]
    _ ↔ IsUnit (P * (algebraMap S _ μ - Y) * Q) := by rw [← isUnit_iff_isUnit_det, hT, hsim, hconj]
    _ ↔ IsUnit (algebraMap S _ μ - Y) := by
      rw [IsUnit.mul_iff, IsUnit.mul_iff]
      exact ⟨fun ⟨⟨_, hY⟩, _⟩ ↦ hY, fun hY ↦ ⟨⟨hP_u, hY⟩, hQ_u⟩⟩

/-- **Spectral equivalence** of `P₂⁻¹ * A` and `P₁⁻¹ * A` when `A₁` and `B` are invertible and
symmetric. -/
theorem spectrum_blockLowerPrecond_inv_mul_coupledBlockMatrix {A₁ : Matrix n₁ n₁ R}
    {C₁ : Matrix n₂ n₁ R} {B : Matrix n₂ n₂ R} (hA₁ : IsUnit A₁) (hB : IsUnit B)
    (hA₁_symm : A₁.IsSymm) (hB_symm : B.IsSymm) :
    spectrum R ((blockLowerPrecond A₁ C₁ B)⁻¹ * coupledBlockMatrix A₁ C₁ B) =
      spectrum R ((blockUpperPrecond A₁ C₁ B)⁻¹ * coupledBlockMatrix A₁ C₁ B) := by
  simpa only [RingHom.coe_id, Matrix.map_id] using
    spectrum_map_blockLowerPrecond_inv_mul_coupledBlockMatrix (RingHom.id R)
      hA₁ hB hA₁_symm hB_symm
end BlockPrecondAlgebra

section ApproxBlockInv
section RingDefs
variable {n₁ n₂ R : Type*}
section RingOps
variable [Fintype n₁] [Fintype n₂] [Ring R]
variable (invA₁ : Matrix n₁ n₁ R) (C₁ : Matrix n₂ n₁ R) (invB : Matrix n₂ n₂ R)
/-- Approximate inverse `[[invA₁, -invA₁ * C₁ᵀ * invB], [0, invB]]` of `blockUpperPrecond`. -/
def approxBlockUpperInv : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) R :=
  fromBlocks invA₁ (-invA₁ * C₁ᵀ * invB) 0 invB
theorem approxBlockUpperInv_def :
    approxBlockUpperInv invA₁ C₁ invB = fromBlocks invA₁ (-invA₁ * C₁ᵀ * invB) 0 invB := by rfl
/-- Approximate inverse `[[invA₁, 0], [-invB * C₁ * invA₁, invB]]` of `blockLowerPrecond`. -/
def approxBlockLowerInv : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) R :=
  fromBlocks invA₁ 0 (-invB * C₁ * invA₁) invB
theorem approxBlockLowerInv_def :
    approxBlockLowerInv invA₁ C₁ invB = fromBlocks invA₁ 0 (-invB * C₁ * invA₁) invB := by rfl
@[simp, grind =] theorem approxBlockUpperInv_mulVec_sumElim (r₁ : n₁ → R) (r₂ : n₂ → R) :
    approxBlockUpperInv invA₁ C₁ invB *ᵥ Sum.elim r₁ r₂ =
      Sum.elim (invA₁ *ᵥ (r₁ - C₁ᵀ *ᵥ (invB *ᵥ r₂))) (invB *ᵥ r₂) := by
  rw [approxBlockUpperInv_def, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec,
    zero_add, mulVec_sub, Matrix.neg_mul, Matrix.neg_mul, neg_mulVec, mulVec_mulVec, mulVec_mulVec,
    sub_eq_add_neg]
@[simp, grind =] theorem approxBlockLowerInv_mulVec_sumElim (r₁ : n₁ → R) (r₂ : n₂ → R) :
    approxBlockLowerInv invA₁ C₁ invB *ᵥ Sum.elim r₁ r₂ =
      Sum.elim (invA₁ *ᵥ r₁) (invB *ᵥ (r₂ - C₁ *ᵥ (invA₁ *ᵥ r₁))) := by
  rw [approxBlockLowerInv_def, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec,
    add_zero, mulVec_sub, Matrix.neg_mul, Matrix.neg_mul, neg_mulVec, mulVec_mulVec, mulVec_mulVec,
    add_comm, sub_eq_add_neg]
end RingOps

/-- Approximate inverse `[[invA₁, 0], [0, invB]]` of `blockDiagPrecond`. -/
def approxBlockDiagInv [Zero R] (invA₁ : Matrix n₁ n₁ R) (invB : Matrix n₂ n₂ R) :
    Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) R := fromBlocks invA₁ 0 0 invB
theorem approxBlockDiagInv_def [Zero R] (invA₁ : Matrix n₁ n₁ R) (invB : Matrix n₂ n₂ R) :
    approxBlockDiagInv invA₁ invB = fromBlocks invA₁ 0 0 invB := by rfl
@[simp, grind =] theorem approxBlockDiagInv_mulVec_sumElim [Fintype n₁] [Fintype n₂]
    [NonUnitalNonAssocSemiring R] (invA₁ : Matrix n₁ n₁ R) (invB : Matrix n₂ n₂ R)
    (r₁ : n₁ → R) (r₂ : n₂ → R) :
    approxBlockDiagInv invA₁ invB *ᵥ Sum.elim r₁ r₂ = Sum.elim (invA₁ *ᵥ r₁) (invB *ᵥ r₂) := by
  rw [approxBlockDiagInv_def, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec,
    zero_mulVec, add_zero, zero_add]
@[simp, grind =] theorem transpose_approxBlockDiagInv [Zero R] (invA₁ : Matrix n₁ n₁ R)
    (invB : Matrix n₂ n₂ R) : (approxBlockDiagInv invA₁ invB)ᵀ = approxBlockDiagInv invA₁ᵀ invBᵀ :=
  by ext (i | i) (j | j) <;> rfl
end RingDefs

section CommRingProps
variable {n₁ n₂ R : Type*} [Fintype n₁] [Fintype n₂] [CommRing R]

@[simp, grind =] theorem transpose_approxBlockUpperInv
    (invA₁ : Matrix n₁ n₁ R) (C₁ : Matrix n₂ n₁ R) (invB : Matrix n₂ n₂ R) :
    (approxBlockUpperInv invA₁ C₁ invB)ᵀ = approxBlockLowerInv invA₁ᵀ C₁ invBᵀ := by
  rw [approxBlockUpperInv_def, approxBlockLowerInv_def, fromBlocks_transpose, transpose_zero,
    transpose_mul, transpose_mul, transpose_neg, transpose_transpose]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
@[simp, grind =] theorem transpose_approxBlockLowerInv
    (invA₁ : Matrix n₁ n₁ R) (C₁ : Matrix n₂ n₁ R) (invB : Matrix n₂ n₂ R) :
    (approxBlockLowerInv invA₁ C₁ invB)ᵀ = approxBlockUpperInv invA₁ᵀ C₁ invBᵀ := by
  rw [← transpose_transpose (approxBlockUpperInv invA₁ᵀ C₁ invBᵀ), transpose_approxBlockUpperInv,
    transpose_transpose, transpose_transpose]

section Decidable
variable [DecidableEq n₁] [DecidableEq n₂]
@[simp, grind =] theorem det_approxBlockUpperInv (invA₁ : Matrix n₁ n₁ R) (C₁ : Matrix n₂ n₁ R)
    (invB : Matrix n₂ n₂ R) : (approxBlockUpperInv invA₁ C₁ invB).det = invA₁.det * invB.det :=
  det_fromBlocks_zero₂₁ _ _ _
@[simp, grind =] theorem det_approxBlockLowerInv (invA₁ : Matrix n₁ n₁ R) (C₁ : Matrix n₂ n₁ R)
    (invB : Matrix n₂ n₂ R) : (approxBlockLowerInv invA₁ C₁ invB).det = invA₁.det * invB.det :=
  det_fromBlocks_zero₁₂ _ _ _
@[simp, grind =] theorem det_approxBlockDiagInv (invA₁ : Matrix n₁ n₁ R) (invB : Matrix n₂ n₂ R) :
    (approxBlockDiagInv invA₁ invB).det = invA₁.det * invB.det := det_fromBlocks_zero₂₁ _ _ _
@[simp, grind =] theorem isUnit_approxBlockUpperInv_iff {invA₁ : Matrix n₁ n₁ R}
    {C₁ : Matrix n₂ n₁ R} {invB : Matrix n₂ n₂ R} :
    IsUnit (approxBlockUpperInv invA₁ C₁ invB) ↔ IsUnit invA₁ ∧ IsUnit invB :=
  isUnit_fromBlocks_zero₂₁
@[simp, grind =] theorem isUnit_approxBlockLowerInv_iff {invA₁ : Matrix n₁ n₁ R}
    {C₁ : Matrix n₂ n₁ R} {invB : Matrix n₂ n₂ R} :
    IsUnit (approxBlockLowerInv invA₁ C₁ invB) ↔ IsUnit invA₁ ∧ IsUnit invB :=
  isUnit_fromBlocks_zero₁₂
@[simp, grind =] theorem isUnit_approxBlockDiagInv_iff {invA₁ : Matrix n₁ n₁ R}
    {invB : Matrix n₂ n₂ R} :
    IsUnit (approxBlockDiagInv invA₁ invB) ↔ IsUnit invA₁ ∧ IsUnit invB := isUnit_fromBlocks_zero₂₁
/-- Exact direct-solver specialization (`dd`) of `approxBlockUpperInv` at `(A₁⁻¹, B⁻¹)`. -/
theorem approxBlockUpperInv_inv {A₁ : Matrix n₁ n₁ R} (C₁ : Matrix n₂ n₁ R) {B : Matrix n₂ n₂ R}
    (hA₁ : IsUnit A₁) (hB : IsUnit B) :
    approxBlockUpperInv A₁⁻¹ C₁ B⁻¹ = (blockUpperPrecond A₁ C₁ B)⁻¹ :=
  (inv_blockUpperPrecond C₁ hA₁ hB).symm
/-- Exact direct-solver specialization (`dd`) of `approxBlockLowerInv` at `(A₁⁻¹, B⁻¹)`. -/
theorem approxBlockLowerInv_inv {A₁ : Matrix n₁ n₁ R} (C₁ : Matrix n₂ n₁ R) {B : Matrix n₂ n₂ R}
    (hA₁ : IsUnit A₁) (hB : IsUnit B) :
    approxBlockLowerInv A₁⁻¹ C₁ B⁻¹ = (blockLowerPrecond A₁ C₁ B)⁻¹ :=
  (inv_blockLowerPrecond C₁ hA₁ hB).symm
/-- Exact direct-solver specialization (`dd`) of `approxBlockDiagInv` at `(A₁⁻¹, B⁻¹)`. -/
theorem approxBlockDiagInv_inv {A₁ : Matrix n₁ n₁ R} {B : Matrix n₂ n₂ R}
    (hA₁ : IsUnit A₁) (hB : IsUnit B) :
    approxBlockDiagInv A₁⁻¹ B⁻¹ = (blockDiagPrecond A₁ B)⁻¹ := (inv_blockDiagPrecond hA₁ hB).symm
end Decidable
end CommRingProps
end ApproxBlockInv

section ReindexBridge
/-- Reindexing any $3 \times 3$ block matrix along `Equiv.sumAssoc` regroups the trailing
$2 \times 2$ subgrid into the lower-right block. -/
theorem reindex_sumAssoc_fromBlocks3 {n₁ m₁ l₁ n₂ m₂ l₂ α : Type*}
    (A₁₁ : Matrix n₁ n₂ α) (A₁₂ : Matrix n₁ m₂ α) (A₁₃ : Matrix n₁ l₂ α)
    (A₂₁ : Matrix m₁ n₂ α) (A₂₂ : Matrix m₁ m₂ α) (A₂₃ : Matrix m₁ l₂ α)
    (A₃₁ : Matrix l₁ n₂ α) (A₃₂ : Matrix l₁ m₂ α) (A₃₃ : Matrix l₁ l₂ α) :
    (fromBlocks3 A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃).reindex
      (Equiv.sumAssoc n₁ m₁ l₁) (Equiv.sumAssoc n₂ m₂ l₂) =
      fromBlocks A₁₁ (fromCols A₁₂ A₁₃) (fromRows A₂₁ A₃₁) (fromBlocks A₂₂ A₂₃ A₃₂ A₃₃) := by
  ext (i | (i | i)) (j | (j | j)) <;> simp [Equiv.sumAssoc]

/-- **Coupled $3 \times 3$ saddle-point regrouping identity** along `Equiv.sumAssoc n₁ n₂ m`. -/
theorem reindex_sumAssoc_fromBlocks3_eq_coupledBlockMatrix {n₁ n₂ m R : Type*} [Zero R] [Neg R]
    (A₁ : Matrix n₁ n₁ R) (C₁L : Matrix m n₁ R) (A₂ : Matrix n₂ n₂ R) (C₂ : Matrix m n₂ R) :
    (fromBlocks3 A₁ 0 C₁Lᵀ 0 A₂ (-C₂ᵀ) C₁L (-C₂) 0).reindex
      (Equiv.sumAssoc n₁ n₂ m) (Equiv.sumAssoc n₁ n₂ m) =
      coupledBlockMatrix A₁ (fromRows 0 C₁L) (negSaddleMatrix A₂ C₂) := by
  ext (i | (i | i)) (j | (j | j)) <;> simp [Equiv.sumAssoc]
end ReindexBridge

/-! ### 4. Vanka Coupled Local-Patch Smoothers -/

section VankaSmoother
/-- Every row of a full-row-rank matrix over a nontrivial commutative ring has a nonzero entry. -/
theorem HasFullRowRank.exists_ne_zero_row {m n R : Type*} [Fintype n] [CommRing R] [Nontrivial R]
    {C₂ : Matrix m n R} (hC₂ : C₂.HasFullRowRank) (i : m) : ∃ j : n, C₂ i j ≠ 0 := by
  classical
  obtain ⟨x, hx⟩ := hC₂.surjective_mulVec (fun i' ↦ if i' = i then 1 else 0)
  have hxi : (C₂ *ᵥ x) i = 1 := by simpa using congr_fun hx i
  by_contra! hall
  exact zero_ne_one ((by simp [mulVec, dotProduct, hall] : (C₂ *ᵥ x) i = 0).symm.trans hxi)

section PatchDefs
variable {n m : Type*} [Fintype n]
/-- Primal degrees of freedom `j : n` coupled to multiplier index `i : m` (`C₂ i j ≠ 0`). -/
noncomputable def vankaPrimalPatch (C₂ : Matrix m n ℝ) (i : m) : Finset n :=
  @Finset.filter n (fun j ↦ C₂ i j ≠ 0) (Classical.decPred _) Finset.univ
theorem vankaPrimalPatch_def (C₂ : Matrix m n ℝ) (i : m) :
    vankaPrimalPatch C₂ i =
      @Finset.filter n (fun j ↦ C₂ i j ≠ 0) (Classical.decPred _) Finset.univ := by rfl
@[simp, grind =] theorem mem_vankaPrimalPatch {C₂ : Matrix m n ℝ} {i : m} {j : n} :
    j ∈ vankaPrimalPatch C₂ i ↔ C₂ i j ≠ 0 := by simp [vankaPrimalPatch]

section DecidablePatch
variable [DecidableEq n] [DecidableEq m]
/-- Coupled Vanka patch `D_i ⊆ n ⊕ m` consisting of `Sum.inr i` and `Sum.inl j` (`C₂ i j ≠ 0`). -/
noncomputable def vankaPatch (C₂ : Matrix m n ℝ) (i : m) : Finset (n ⊕ m) :=
  (vankaPrimalPatch C₂ i).map Function.Embedding.inl ∪ {Sum.inr i}
theorem vankaPatch_def (C₂ : Matrix m n ℝ) (i : m) :
    vankaPatch C₂ i = (vankaPrimalPatch C₂ i).map Function.Embedding.inl ∪ {Sum.inr i} := by rfl
@[simp, grind =] theorem inl_mem_vankaPatch {C₂ : Matrix m n ℝ} {i : m} {j : n} :
    Sum.inl j ∈ vankaPatch C₂ i ↔ C₂ i j ≠ 0 := by simp [vankaPatch]
@[simp, grind =] theorem inr_mem_vankaPatch {C₂ : Matrix m n ℝ} {i i' : m} :
    Sum.inr i' ∈ vankaPatch C₂ i ↔ i' = i := by simp [vankaPatch]
theorem inr_self_mem_vankaPatch (C₂ : Matrix m n ℝ) (i : m) : Sum.inr i ∈ vankaPatch C₂ i := by simp

/-- Zero-one restriction matrix `R_i` extracting coordinates on `vankaPatch C₂ i`. -/
noncomputable def vankaRestrict (C₂ : Matrix m n ℝ) (i : m) :
    Matrix (vankaPatch C₂ i) (n ⊕ m) ℝ := fun p q ↦ if p.1 = q then 1 else 0
theorem vankaRestrict_def (C₂ : Matrix m n ℝ) (i : m) :
    vankaRestrict C₂ i = fun p q ↦ if p.1 = q then 1 else 0 := by rfl
@[simp, grind =] theorem vankaRestrict_apply (C₂ : Matrix m n ℝ) (i : m) (p : vankaPatch C₂ i)
    (q : n ⊕ m) : vankaRestrict C₂ i p q = if p.1 = q then 1 else 0 := by rfl
/-- Zero-extension action of `(vankaRestrict C₂ i)ᵀ` on local patch vectors. -/
theorem transpose_vankaRestrict_mulVec (C₂ : Matrix m n ℝ) (i : m) (y : vankaPatch C₂ i → ℝ)
    (q : n ⊕ m) :
    ((vankaRestrict C₂ i)ᵀ *ᵥ y) q = if hq : q ∈ vankaPatch C₂ i then y ⟨q, hq⟩ else 0 := by
  rw [mulVec, dotProduct]
  by_cases hq : q ∈ vankaPatch C₂ i
  · rw [Finset.sum_eq_single ⟨q, hq⟩]
    · simp [transpose_apply, hq]
    · intro p _ hp; simp [transpose_apply, show p.1 ≠ q from fun heq ↦ hp (Subtype.ext heq)]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · simp only [hq, ↓reduceDIte]
    exact Finset.sum_eq_zero fun p _ ↦ by
      simp [transpose_apply, show p.1 ≠ q from fun heq ↦ hq (heq ▸ p.2)]

/-- Local dense Vanka saddle-point matrix `B_i` on `vankaPatch C₂ i`. -/
noncomputable def vankaLocalMatrix (A₂ : Matrix n n ℝ) (C₂ : Matrix m n ℝ) (i : m) :
    Matrix (vankaPatch C₂ i) (vankaPatch C₂ i) ℝ :=
  (negSaddleMatrix A₂ C₂).submatrix Subtype.val Subtype.val
theorem vankaLocalMatrix_def (A₂ : Matrix n n ℝ) (C₂ : Matrix m n ℝ) (i : m) :
    vankaLocalMatrix A₂ C₂ i = (negSaddleMatrix A₂ C₂).submatrix Subtype.val Subtype.val := by rfl
@[simp, grind =] theorem vankaLocalMatrix_apply (A₂ : Matrix n n ℝ) (C₂ : Matrix m n ℝ) (i : m)
    (p q : vankaPatch C₂ i) :
    vankaLocalMatrix A₂ C₂ i p q = negSaddleMatrix A₂ C₂ p.1 q.1 := by rfl
@[simp, grind =] theorem transpose_vankaLocalMatrix (A₂ : Matrix n n ℝ) (C₂ : Matrix m n ℝ)
    (i : m) : (vankaLocalMatrix A₂ C₂ i)ᵀ = vankaLocalMatrix A₂ᵀ C₂ i := by
  ext p q; simp [vankaLocalMatrix_def, ← transpose_negSaddleMatrix]
/-- If `A₂` is symmetric, `vankaLocalMatrix A₂ C₂ i` is symmetric. -/
theorem IsSymm.vankaLocalMatrix {A₂ : Matrix n n ℝ} (hA₂ : A₂.IsSymm) (C₂ : Matrix m n ℝ)
    (i : m) : (Matrix.vankaLocalMatrix A₂ C₂ i).IsSymm := by
  rw [Matrix.IsSymm, transpose_vankaLocalMatrix, hA₂.eq]

/-- Local correction operator `R_iᵀ * B_i⁻¹ * R_i` extending `B_i⁻¹` by zero outside `D_i`. -/
noncomputable def vankaLocalCorr (A₂ : Matrix n n ℝ) (C₂ : Matrix m n ℝ) (i : m) :
    Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  (vankaRestrict C₂ i)ᵀ * (vankaLocalMatrix A₂ C₂ i)⁻¹ * vankaRestrict C₂ i
theorem vankaLocalCorr_def (A₂ : Matrix n n ℝ) (C₂ : Matrix m n ℝ) (i : m) :
    vankaLocalCorr A₂ C₂ i =
      (vankaRestrict C₂ i)ᵀ * (vankaLocalMatrix A₂ C₂ i)⁻¹ * vankaRestrict C₂ i := by rfl
/-- If `A₂` is symmetric, `vankaLocalCorr A₂ C₂ i` is symmetric. -/
theorem IsSymm.vankaLocalCorr {A₂ : Matrix n n ℝ} (hA₂ : A₂.IsSymm) (C₂ : Matrix m n ℝ) (i : m) :
    (Matrix.vankaLocalCorr A₂ C₂ i).IsSymm := by
  rw [Matrix.IsSymm, vankaLocalCorr_def, transpose_mul, transpose_mul, transpose_transpose,
    transpose_nonsing_inv, (hA₂.vankaLocalMatrix C₂ i).eq, Matrix.mul_assoc]

private lemma vankaLocalMatrix_mulVec_decomp (A₂ : Matrix n n ℝ) (C₂ : Matrix m n ℝ) (i : m)
    (z : vankaPatch C₂ i → ℝ) :
    let u : n → ℝ := fun k ↦ if hk : Sum.inl k ∈ vankaPatch C₂ i then z ⟨Sum.inl k, hk⟩ else 0
    let μ : ℝ := z ⟨Sum.inr i, inr_self_mem_vankaPatch C₂ i⟩
    (∀ j : n, (hj : Sum.inl j ∈ vankaPatch C₂ i) →
      (vankaLocalMatrix A₂ C₂ i *ᵥ z) ⟨Sum.inl j, hj⟩ = (A₂ *ᵥ u) j - C₂ i j * μ) ∧
    (vankaLocalMatrix A₂ C₂ i *ᵥ z) ⟨Sum.inr i, inr_self_mem_vankaPatch C₂ i⟩ = -(C₂ *ᵥ u) i := by
  intro u μ
  let zExt : n ⊕ m → ℝ := fun q ↦ if hq : q ∈ vankaPatch C₂ i then z ⟨q, hq⟩ else 0
  have hsum : ∀ x : n ⊕ m, ∑ q : vankaPatch C₂ i, negSaddleMatrix A₂ C₂ x q.1 * z q =
      (∑ k ∈ vankaPrimalPatch C₂ i, negSaddleMatrix A₂ C₂ x (Sum.inl k) * u k) +
        negSaddleMatrix A₂ C₂ x (Sum.inr i) * μ := fun x ↦ by
    have hdisj : Disjoint ((vankaPrimalPatch C₂ i).map Function.Embedding.inl) {Sum.inr i} := by
      simp
    rw [show (∑ q : vankaPatch C₂ i, negSaddleMatrix A₂ C₂ x q.1 * z q) =
        ∑ q : vankaPatch C₂ i, negSaddleMatrix A₂ C₂ x q.1 * zExt q.1 from
        Finset.sum_congr rfl fun ⟨q, hq⟩ _ ↦ by
          rw [show zExt q = z ⟨q, hq⟩ by simp only [zExt, hq, ↓reduceDIte]],
      Finset.sum_coe_sort (vankaPatch C₂ i) (fun q ↦ negSaddleMatrix A₂ C₂ x q * zExt q),
      vankaPatch_def, Finset.sum_union hdisj, Finset.sum_singleton,
      Finset.sum_map (vankaPrimalPatch C₂ i) Function.Embedding.inl
        (fun q ↦ negSaddleMatrix A₂ C₂ x q * zExt q)]
    congr 1; simp only [zExt, μ, inr_self_mem_vankaPatch, ↓reduceDIte]
  have hsupp : ∀ k, k ∉ vankaPrimalPatch C₂ i → u k = 0 := fun k hk ↦ by
    have hk' : Sum.inl k ∉ vankaPatch C₂ i := by simpa using hk
    simp only [u, hk', ↓reduceDIte]
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · change ∑ q : vankaPatch C₂ i, negSaddleMatrix A₂ C₂ (Sum.inl j) q.1 * z q = _
    rw [hsum (Sum.inl j)]
    have hAu : ∑ k ∈ vankaPrimalPatch C₂ i, A₂ j k * u k = (A₂ *ᵥ u) j := by
      rw [mulVec, dotProduct]; exact Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by
        rw [hsupp k hk, mul_zero]
    simp only [negSaddleMatrix_inl_inl, negSaddleMatrix_inl_inr, hAu, neg_mul, sub_eq_add_neg]
  · change ∑ q : vankaPatch C₂ i, negSaddleMatrix A₂ C₂ (Sum.inr i) q.1 * z q = _
    rw [hsum (Sum.inr i)]
    have hCu : ∑ k ∈ vankaPrimalPatch C₂ i, C₂ i k * u k = (C₂ *ᵥ u) i := by
      rw [mulVec, dotProduct]; exact Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by
        rw [hsupp k hk, mul_zero]
    simp only [negSaddleMatrix_inr_inl, negSaddleMatrix_inr_inr, zero_mul, add_zero, neg_mul,
      Finset.sum_neg_distrib, hCu]

/-- **Sharp local-patch invertibility**: `vankaLocalMatrix A₂ C₂ i` is invertible when row `i` of
`C₂` is nonzero and `A₂ > 0` on nonzero patch-supported `u` with `(C₂ *ᵥ u) i = 0`. -/
theorem isUnit_vankaLocalMatrix {A₂ : Matrix n n ℝ} {C₂ : Matrix m n ℝ} {i : m}
    (hrow : ∃ j : n, C₂ i j ≠ 0)
    (hker : ∀ u : n → ℝ, (∀ j, j ∉ vankaPrimalPatch C₂ i → u j = 0) →
      (C₂ *ᵥ u) i = 0 → u ≠ 0 → 0 < u ⬝ᵥ (A₂ *ᵥ u)) :
    IsUnit (vankaLocalMatrix A₂ C₂ i) := by
  refine isUnit_of_mulVec_injective fun z₁ z₂ hz ↦ ?_
  have hsub : vankaLocalMatrix A₂ C₂ i *ᵥ (z₁ - z₂) = 0 := by rw [mulVec_sub, hz, sub_self]
  set z := z₁ - z₂
  let u : n → ℝ := fun k ↦ if hk : Sum.inl k ∈ vankaPatch C₂ i then z ⟨Sum.inl k, hk⟩ else 0
  let μ : ℝ := z ⟨Sum.inr i, inr_self_mem_vankaPatch C₂ i⟩
  obtain ⟨hinl, hinr⟩ := vankaLocalMatrix_mulVec_decomp A₂ C₂ i z
  have hCu : (C₂ *ᵥ u) i = 0 :=
    neg_eq_zero.mp (hinr.symm.trans (congr_fun hsub ⟨Sum.inr i, inr_self_mem_vankaPatch C₂ i⟩))
  have hAu_p : ∀ j : n, (hj : Sum.inl j ∈ vankaPatch C₂ i) → (A₂ *ᵥ u) j = C₂ i j * μ :=
    fun j hj ↦ sub_eq_zero.mp ((hinl j hj).symm.trans (congr_fun hsub ⟨Sum.inl j, hj⟩))
  have hsupp : ∀ j, j ∉ vankaPrimalPatch C₂ i → u j = 0 := fun j hj ↦ by
    have hj' : Sum.inl j ∉ vankaPatch C₂ i := by simpa using hj
    simp only [u, hj', ↓reduceDIte]
  have hquad : u ⬝ᵥ (A₂ *ᵥ u) = 0 := by
    calc u ⬝ᵥ (A₂ *ᵥ u) = ∑ j ∈ vankaPrimalPatch C₂ i, u j * (A₂ *ᵥ u) j := by
            rw [dotProduct]; exact (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
              rw [hsupp j hj, zero_mul]).symm
      _ = ∑ j ∈ vankaPrimalPatch C₂ i, u j * (C₂ i j * μ) := Finset.sum_congr rfl fun j hj ↦ by
            rw [hAu_p j (inl_mem_vankaPatch.mpr (mem_vankaPrimalPatch.mp hj))]
      _ = (∑ j ∈ vankaPrimalPatch C₂ i, C₂ i j * u j) * μ := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (C₂ *ᵥ u) i * μ := by
            congr 1; rw [mulVec, dotProduct]
            exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by rw [hsupp j hj, mul_zero]
      _ = 0 := by rw [hCu, zero_mul]
  have hu0 : u = 0 := by by_contra hu_ne; exact (hker u hsupp hCu hu_ne).ne' hquad
  obtain ⟨j₀, hj₀⟩ := hrow
  have hμ0 : μ = 0 := by
    have h0 := hAu_p j₀ (inl_mem_vankaPatch.mpr hj₀)
    rw [hu0, mulVec_zero, Pi.zero_apply, eq_comm, mul_eq_zero] at h0; exact h0.resolve_left hj₀
  refine sub_eq_zero.mp (funext fun ⟨q, hq⟩ ↦ ?_)
  rcases q with j | i'
  · have huj : u j = 0 := congr_fun hu0 j
    simpa only [u, hq, ↓reduceDIte, z, Pi.zero_apply] using huj
  · have hqi : i' = i := inr_mem_vankaPatch.mp hq; subst i'; exact hμ0

/-- **Necessary and sufficient local-patch invertibility** when `A₂` is SPSD. -/
theorem PosSemidef.isUnit_vankaLocalMatrix_iff {A₂ : Matrix n n ℝ} (hA₂ : A₂.PosSemidef)
    {C₂ : Matrix m n ℝ} {i : m} :
    IsUnit (vankaLocalMatrix A₂ C₂ i) ↔ (∃ j : n, C₂ i j ≠ 0) ∧
      ∀ u : n → ℝ, (∀ j, j ∉ vankaPrimalPatch C₂ i → u j = 0) →
        (C₂ *ᵥ u) i = 0 → u ≠ 0 → 0 < u ⬝ᵥ (A₂ *ᵥ u) := by
  refine ⟨fun hunit ↦ ?_, fun ⟨hrow, hker⟩ ↦ isUnit_vankaLocalMatrix hrow hker⟩
  have hinj := mulVec_injective_of_isUnit hunit
  refine ⟨?_, fun u hsupp hCu hu_ne ↦ ?_⟩
  · by_contra! hall
    let z : vankaPatch C₂ i → ℝ := fun _ ↦ 1
    have hz_ne : z ≠ 0 := fun h0 ↦
      one_ne_zero (congr_fun h0 ⟨Sum.inr i, inr_self_mem_vankaPatch C₂ i⟩)
    have hLz : vankaLocalMatrix A₂ C₂ i *ᵥ z = 0 := by
      ext ⟨q, hq⟩; rcases q with j | i'
      · exact False.elim ((inl_mem_vankaPatch.mp hq) (hall j))
      · have hqi : i' = i := inr_mem_vankaPatch.mp hq; subst i'
        rw [(vankaLocalMatrix_mulVec_decomp A₂ C₂ i z).2]; simp [mulVec, dotProduct, hall]
    exact hz_ne (hinj (hLz.trans (mulVec_zero _).symm))
  · refine lt_of_le_of_ne (by simpa only [star_trivial] using hA₂.dotProduct_mulVec_nonneg u)
      fun h0 ↦ hu_ne ?_
    have hAu : A₂ *ᵥ u = 0 :=
      hA₂.dotProduct_mulVec_zero_iff.mp (by simpa only [star_trivial] using h0.symm)
    let z : vankaPatch C₂ i → ℝ := fun p ↦ match p.1 with | Sum.inl j => u j | Sum.inr _ => 0
    have hLz : vankaLocalMatrix A₂ C₂ i *ᵥ z = 0 := by
      obtain ⟨hinl, hinr⟩ := vankaLocalMatrix_mulVec_decomp A₂ C₂ i z
      have hu_eq : (fun k ↦ if hk : Sum.inl k ∈ vankaPatch C₂ i then z ⟨Sum.inl k, hk⟩ else 0) =
          u := funext fun k ↦ by
        by_cases hk : Sum.inl k ∈ vankaPatch C₂ i
        · simp only [hk, ↓reduceDIte, z]
        · simp only [hk, ↓reduceDIte]; exact (hsupp k (by simpa using hk)).symm
      ext ⟨q, hq⟩; rcases q with j | i'
      · rw [hinl j hq, hu_eq, hAu]; simp [z]
      · have hqi : i' = i := inr_mem_vankaPatch.mp hq
        subst i'; rw [hinr, hu_eq, hCu, neg_zero]; rfl
    have hz0 : z = 0 := hinj (hLz.trans (mulVec_zero _).symm)
    ext j; by_cases hj : Sum.inl j ∈ vankaPatch C₂ i
    · exact congr_fun hz0 ⟨Sum.inl j, hj⟩
    · exact hsupp j (by simpa using hj)

/-- When `A₂` is SPD and `C₂` has full row rank, every `vankaLocalMatrix A₂ C₂ i` is invertible. -/
theorem isUnit_vankaLocalMatrix_of_posDef {A₂ : Matrix n n ℝ} (hA₂ : A₂.PosDef)
    {C₂ : Matrix m n ℝ} (hC₂ : C₂.HasFullRowRank) (i : m) : IsUnit (vankaLocalMatrix A₂ C₂ i) :=
  isUnit_vankaLocalMatrix (hC₂.exists_ne_zero_row i) fun _ _ _ hu ↦ by
    simpa only [star_trivial] using hA₂.dotProduct_mulVec_pos hu
end DecidablePatch
end PatchDefs

section VankaSweeps
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

@[simp, grind =] theorem vankaRestrict_mulVec (C₂ : Matrix m n ℝ) (i : m) (x : n ⊕ m → ℝ)
    (p : vankaPatch C₂ i) : (vankaRestrict C₂ i *ᵥ x) p = x p.1 := by simp [mulVec, dotProduct]
/-- Orthonormality of patch restriction rows: `R_i * R_iᵀ = 1`. -/
@[simp, grind =] theorem vankaRestrict_mul_transpose (C₂ : Matrix m n ℝ) (i : m) :
    vankaRestrict C₂ i * (vankaRestrict C₂ i)ᵀ = 1 := by
  ext p p'; rw [Matrix.mul_apply, Finset.sum_eq_single p.1]
  · by_cases hpp : p = p'
    · subst hpp; simp [transpose_apply]
    · have hval : p.1 ≠ p'.1 := fun h ↦ hpp (Subtype.ext h)
      simp [transpose_apply, Matrix.one_apply_ne hpp, hval.symm]
  · intro q _ hqp; simp [transpose_apply, hqp.symm]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

/-- Galerkin extraction identity `R_i * negSaddleMatrix A₂ C₂ * R_iᵀ = vankaLocalMatrix A₂ C₂ i`. -/
theorem vankaRestrict_mul_negSaddleMatrix_mul_transpose (A₂ : Matrix n n ℝ) (C₂ : Matrix m n ℝ)
    (i : m) :
    vankaRestrict C₂ i * negSaddleMatrix A₂ C₂ * (vankaRestrict C₂ i)ᵀ =
      vankaLocalMatrix A₂ C₂ i := by
  ext p p'; rw [Matrix.mul_apply, Finset.sum_eq_single p'.1]
  · simp only [transpose_apply, vankaRestrict_apply, ↓reduceIte, mul_one]
    rw [Matrix.mul_apply, Finset.sum_eq_single p.1]
    · simp
    · intro q _ hqp; simp [hqp.symm]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  · intro q _ hqp'; simp [transpose_apply, hqp'.symm]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

/-- Full-patch partition-of-unity `R_iᵀ * R_i = 1` when `vankaPatch C₂ i = Finset.univ`. -/
theorem transpose_vankaRestrict_mul_vankaRestrict_of_eq_univ {C₂ : Matrix m n ℝ} {i : m}
    (hv : vankaPatch C₂ i = Finset.univ) : (vankaRestrict C₂ i)ᵀ * vankaRestrict C₂ i = 1 := by
  ext q₁ q₂; rw [Matrix.mul_apply]; have hmem : q₁ ∈ vankaPatch C₂ i := hv ▸ Finset.mem_univ q₁
  by_cases hq : q₁ = q₂
  · subst hq; rw [Finset.sum_eq_single ⟨q₁, hmem⟩]
    · simp [transpose_apply]
    · intro p _ hp; simp [transpose_apply, show p.1 ≠ q₁ from fun heq ↦ hp (Subtype.ext heq)]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  · rw [Matrix.one_apply_ne hq]; refine Finset.sum_eq_zero fun p _ ↦ ?_
    by_cases hp1 : p.1 = q₁; · simp [transpose_apply, hp1 ▸ hq]
    · simp [transpose_apply, hp1]

section StepAndSweepDefs
variable (A₂ : Matrix n n ℝ) (C₂ : Matrix m n ℝ) (ω : ℝ)
/-- One damped local Vanka update on patch `i : m` with relaxation `ω : ℝ`. -/
noncomputable def vankaStep (i : m) (b x : n ⊕ m → ℝ) : n ⊕ m → ℝ :=
  x + ω • (vankaLocalCorr A₂ C₂ i *ᵥ (b - negSaddleMatrix A₂ C₂ *ᵥ x))
theorem vankaStep_def (i : m) (b x : n ⊕ m → ℝ) :
    vankaStep A₂ C₂ ω i b x =
      x + ω • (vankaLocalCorr A₂ C₂ i *ᵥ (b - negSaddleMatrix A₂ C₂ *ᵥ x)) := by rfl
@[simp, grind =] theorem vankaStep_zero_omega (i : m) (b x : n ⊕ m → ℝ) :
    vankaStep A₂ C₂ 0 i b x = x := by simp [vankaStep_def]

/-- Error propagation matrix `1 - ω • (vankaLocalCorr A₂ C₂ i * negSaddleMatrix A₂ C₂)`. -/
noncomputable def vankaStepError (i : m) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  1 - ω • (vankaLocalCorr A₂ C₂ i * negSaddleMatrix A₂ C₂)
theorem vankaStepError_def (i : m) :
    vankaStepError A₂ C₂ ω i = 1 - ω • (vankaLocalCorr A₂ C₂ i * negSaddleMatrix A₂ C₂) := by rfl
@[simp, grind =] theorem vankaStepError_zero_omega (i : m) : vankaStepError A₂ C₂ 0 i = 1 := by
  simp [vankaStepError_def]
theorem vankaStep_eq_vankaStepError_mulVec_add (i : m) (b x : n ⊕ m → ℝ) :
    vankaStep A₂ C₂ ω i b x =
      vankaStepError A₂ C₂ ω i *ᵥ x + ω • (vankaLocalCorr A₂ C₂ i *ᵥ b) := by
  rw [vankaStep_def, vankaStepError_def, sub_mulVec, one_mulVec, smul_mulVec, mulVec_sub,
    mulVec_mulVec, smul_sub]
  ext q; simp only [Pi.add_apply, Pi.sub_apply]; ring
theorem vankaStep_sub_vankaStep (i : m) (b x y : n ⊕ m → ℝ) :
    vankaStep A₂ C₂ ω i b x - vankaStep A₂ C₂ ω i b y = vankaStepError A₂ C₂ ω i *ᵥ (x - y) := by
  rw [vankaStep_eq_vankaStepError_mulVec_add, vankaStep_eq_vankaStepError_mulVec_add,
    add_sub_add_right_eq_sub, ← mulVec_sub]

/-- Multiplicative Vanka sweep over `order : List m`. -/
noncomputable def vankaSweep : List m → (n ⊕ m → ℝ) → (n ⊕ m → ℝ) → (n ⊕ m → ℝ)
  | [], _, x => x
  | i :: is, b, x => vankaSweep is b (vankaStep A₂ C₂ ω i b x)
@[simp, grind =] theorem vankaSweep_nil (b x : n ⊕ m → ℝ) : vankaSweep A₂ C₂ ω [] b x = x := by rfl
@[simp, grind =] theorem vankaSweep_cons (i : m) (is : List m) (b x : n ⊕ m → ℝ) :
    vankaSweep A₂ C₂ ω (i :: is) b x = vankaSweep A₂ C₂ ω is b (vankaStep A₂ C₂ ω i b x) := by rfl
theorem vankaSweep_append (l₁ l₂ : List m) (b x : n ⊕ m → ℝ) :
    vankaSweep A₂ C₂ ω (l₁ ++ l₂) b x = vankaSweep A₂ C₂ ω l₂ b (vankaSweep A₂ C₂ ω l₁ b x) := by
  induction l₁ generalizing x with | nil => rfl | cons i _ ih => exact ih _

/-- Error propagation matrix of the multiplicative Vanka sweep over `order : List m`. -/
noncomputable def vankaSweepError : List m → Matrix (n ⊕ m) (n ⊕ m) ℝ
  | [] => 1
  | i :: is => vankaSweepError is * vankaStepError A₂ C₂ ω i
@[simp, grind =] theorem vankaSweepError_nil : vankaSweepError A₂ C₂ ω [] = 1 := by rfl
@[simp, grind =] theorem vankaSweepError_cons (i : m) (is : List m) :
    vankaSweepError A₂ C₂ ω (i :: is) =
      vankaSweepError A₂ C₂ ω is * vankaStepError A₂ C₂ ω i := by rfl
theorem vankaSweepError_append (l₁ l₂ : List m) :
    vankaSweepError A₂ C₂ ω (l₁ ++ l₂) =
      vankaSweepError A₂ C₂ ω l₂ * vankaSweepError A₂ C₂ ω l₁ := by
  induction l₁ with
  | nil => simp
  | cons i _ ih => rw [List.cons_append, vankaSweepError_cons, ih, vankaSweepError_cons,
      Matrix.mul_assoc]

/-- Effective linear preconditioner operator induced by one multiplicative Vanka sweep. -/
noncomputable def vankaPrecondInv : List m → Matrix (n ⊕ m) (n ⊕ m) ℝ
  | [] => 0
  | i :: is => ω • vankaLocalCorr A₂ C₂ i +
      vankaPrecondInv is * (1 - negSaddleMatrix A₂ C₂ * (ω • vankaLocalCorr A₂ C₂ i))
@[simp, grind =] theorem vankaPrecondInv_nil : vankaPrecondInv A₂ C₂ ω [] = 0 := by rfl
@[simp, grind =] theorem vankaPrecondInv_cons (i : m) (is : List m) :
    vankaPrecondInv A₂ C₂ ω (i :: is) = ω • vankaLocalCorr A₂ C₂ i +
      vankaPrecondInv A₂ C₂ ω is *
        (1 - negSaddleMatrix A₂ C₂ * (ω • vankaLocalCorr A₂ C₂ i)) := by rfl
theorem vankaPrecondInv_singleton (i : m) :
    vankaPrecondInv A₂ C₂ ω [i] = ω • vankaLocalCorr A₂ C₂ i := by simp

/-- **Fundamental operator identity**: `1 - vankaPrecondInv A₂ C₂ ω order * B = vankaSweepError`. -/
theorem one_sub_vankaPrecondInv_mul_negSaddleMatrix (order : List m) :
    1 - vankaPrecondInv A₂ C₂ ω order * negSaddleMatrix A₂ C₂ = vankaSweepError A₂ C₂ ω order := by
  induction order with
  | nil => simp
  | cons i is ih =>
    rw [vankaPrecondInv_cons, vankaSweepError_cons, ← ih, vankaStepError_def, ← smul_mul_assoc]
    set B := negSaddleMatrix A₂ C₂; set C := ω • vankaLocalCorr A₂ C₂ i
    set M := vankaPrecondInv A₂ C₂ ω is
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc]; abel

/-- **Affine residual representation of `vankaSweep`**. -/
theorem vankaSweep_eq_add_vankaPrecondInv_mulVec_sub (order : List m) (b x : n ⊕ m → ℝ) :
    vankaSweep A₂ C₂ ω order b x =
      x + vankaPrecondInv A₂ C₂ ω order *ᵥ (b - negSaddleMatrix A₂ C₂ *ᵥ x) := by
  induction order generalizing x with
  | nil => simp
  | cons i is ih =>
    rw [vankaSweep_cons, ih, vankaPrecondInv_cons]
    set B := negSaddleMatrix A₂ C₂; set C := ω • vankaLocalCorr A₂ C₂ i; set r := b - B *ᵥ x
    have hres : b - B *ᵥ (x + C *ᵥ r) = (1 - B * C) *ᵥ r := by
      rw [mulVec_add, sub_mulVec, one_mulVec, ← mulVec_mulVec]
      ext q; simp only [r, Pi.sub_apply, Pi.add_apply]; ring
    rw [show vankaStep A₂ C₂ ω i b x = x + C *ᵥ r by rw [vankaStep_def, smul_mulVec], hres,
      add_mulVec, mulVec_mulVec, add_assoc]

@[simp, grind =] theorem vankaSweep_zero (order : List m) (b : n ⊕ m → ℝ) :
    vankaSweep A₂ C₂ ω order b 0 = vankaPrecondInv A₂ C₂ ω order *ᵥ b := by
  rw [vankaSweep_eq_add_vankaPrecondInv_mulVec_sub, mulVec_zero, sub_zero, zero_add]

theorem vankaPrecondInv_append (l₁ l₂ : List m) :
    vankaPrecondInv A₂ C₂ ω (l₁ ++ l₂) = vankaPrecondInv A₂ C₂ ω l₁ +
      vankaPrecondInv A₂ C₂ ω l₂ * (1 - negSaddleMatrix A₂ C₂ * vankaPrecondInv A₂ C₂ ω l₁) := by
  induction l₁ with
  | nil => simp
  | cons i is ih =>
    set B := negSaddleMatrix A₂ C₂; set C := ω • vankaLocalCorr A₂ C₂ i
    set M₁ := vankaPrecondInv A₂ C₂ ω is; set M₂ := vankaPrecondInv A₂ C₂ ω l₂
    rw [List.cons_append, vankaPrecondInv_cons, ih, vankaPrecondInv_cons]
    change C + (M₁ + M₂ * (1 - B * M₁)) * (1 - B * C) =
      (C + M₁ * (1 - B * C)) + M₂ * (1 - B * (C + M₁ * (1 - B * C)))
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.mul_assoc]; abel

theorem vankaPrecondInv_append_eq_add_vankaSweepError_mul (l₁ l₂ : List m) :
    vankaPrecondInv A₂ C₂ ω (l₁ ++ l₂) = vankaPrecondInv A₂ C₂ ω l₂ +
      (1 - vankaPrecondInv A₂ C₂ ω l₂ * negSaddleMatrix A₂ C₂) * vankaPrecondInv A₂ C₂ ω l₁ := by
  rw [vankaPrecondInv_append, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_assoc]; abel
end StepAndSweepDefs

/-- **Single-step Vanka error recurrence** when `negSaddleMatrix A₂ C₂ *ᵥ x_star = b`. -/
theorem vankaStep_sub_of_mulVec_eq {A₂ : Matrix n n ℝ} {C₂ : Matrix m n ℝ} (ω : ℝ) (i : m)
    {b x_star : n ⊕ m → ℝ} (hx : negSaddleMatrix A₂ C₂ *ᵥ x_star = b) (x : n ⊕ m → ℝ) :
    vankaStep A₂ C₂ ω i b x - x_star = vankaStepError A₂ C₂ ω i *ᵥ (x - x_star) := by
  have hfix : vankaStep A₂ C₂ ω i b x_star = x_star := by
    rw [vankaStep_def, hx, sub_self, mulVec_zero, smul_zero, add_zero]
  simpa only [hfix] using vankaStep_sub_vankaStep A₂ C₂ ω i b x x_star

/-- **Sweep error recurrence** when `negSaddleMatrix A₂ C₂ *ᵥ x_star = b`. -/
theorem vankaSweep_sub_of_mulVec_eq {A₂ : Matrix n n ℝ} {C₂ : Matrix m n ℝ} (ω : ℝ)
    (order : List m) {b x_star : n ⊕ m → ℝ} (hx : negSaddleMatrix A₂ C₂ *ᵥ x_star = b)
    (x : n ⊕ m → ℝ) :
    vankaSweep A₂ C₂ ω order b x - x_star = vankaSweepError A₂ C₂ ω order *ᵥ (x - x_star) := by
  rw [vankaSweep_eq_add_vankaPrecondInv_mulVec_sub,
    show b - negSaddleMatrix A₂ C₂ *ᵥ x = -(negSaddleMatrix A₂ C₂ *ᵥ (x - x_star)) by
      rw [← hx, mulVec_sub, neg_sub],
    mulVec_neg, mulVec_mulVec, ← one_sub_vankaPrecondInv_mul_negSaddleMatrix, sub_mulVec,
    one_mulVec]
  abel

/-- When `vankaLocalMatrix A₂ C₂ i` is invertible, `R_i * B * vankaLocalCorr A₂ C₂ i = R_i`. -/
theorem vankaRestrict_mul_negSaddleMatrix_mul_vankaLocalCorr {A₂ : Matrix n n ℝ}
    {C₂ : Matrix m n ℝ} {i : m} (hloc : IsUnit (vankaLocalMatrix A₂ C₂ i)) :
    vankaRestrict C₂ i * negSaddleMatrix A₂ C₂ * vankaLocalCorr A₂ C₂ i = vankaRestrict C₂ i := by
  have hdet := (vankaLocalMatrix A₂ C₂ i).isUnit_iff_isUnit_det.mp hloc
  calc vankaRestrict C₂ i * negSaddleMatrix A₂ C₂ * vankaLocalCorr A₂ C₂ i
      = (vankaRestrict C₂ i * negSaddleMatrix A₂ C₂ * (vankaRestrict C₂ i)ᵀ) *
          (vankaLocalMatrix A₂ C₂ i)⁻¹ * vankaRestrict C₂ i := by
        simp only [vankaLocalCorr_def, Matrix.mul_assoc]
    _ = vankaRestrict C₂ i := by
        rw [vankaRestrict_mul_negSaddleMatrix_mul_transpose, mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- **Exact local residual annihilation at `ω = 1`**. -/
theorem vankaRestrict_mul_negSaddleMatrix_mul_vankaStepError_one {A₂ : Matrix n n ℝ}
    {C₂ : Matrix m n ℝ} {i : m} (hloc : IsUnit (vankaLocalMatrix A₂ C₂ i)) :
    vankaRestrict C₂ i * negSaddleMatrix A₂ C₂ * vankaStepError A₂ C₂ 1 i = 0 := by
  rw [vankaStepError_def, one_smul, Matrix.mul_sub, Matrix.mul_one,
    ← Matrix.mul_assoc (vankaRestrict C₂ i * negSaddleMatrix A₂ C₂),
    vankaRestrict_mul_negSaddleMatrix_mul_vankaLocalCorr hloc, sub_self]

/-- At `ω = 1`, the residual restricted to `vankaPatch C₂ i` vanishes identically. -/
theorem vankaRestrict_mulVec_sub_vankaStep_one {A₂ : Matrix n n ℝ} {C₂ : Matrix m n ℝ} {i : m}
    (hloc : IsUnit (vankaLocalMatrix A₂ C₂ i)) (b x : n ⊕ m → ℝ) :
    vankaRestrict C₂ i *ᵥ (b - negSaddleMatrix A₂ C₂ *ᵥ vankaStep A₂ C₂ 1 i b x) = 0 := by
  rw [show b - negSaddleMatrix A₂ C₂ *ᵥ vankaStep A₂ C₂ 1 i b x = (b - negSaddleMatrix A₂ C₂ *ᵥ x) -
      (negSaddleMatrix A₂ C₂ * vankaLocalCorr A₂ C₂ i) *ᵥ (b - negSaddleMatrix A₂ C₂ *ᵥ x) by
    rw [vankaStep_def, one_smul, mulVec_add, mulVec_mulVec, sub_add_eq_sub_sub],
    mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc,
    vankaRestrict_mul_negSaddleMatrix_mul_vankaLocalCorr hloc, sub_self]

/-- **Idempotence of `vankaStepError` at `ω = 1`**. -/
theorem vankaStepError_one_mul_self {A₂ : Matrix n n ℝ} {C₂ : Matrix m n ℝ} {i : m}
    (hloc : IsUnit (vankaLocalMatrix A₂ C₂ i)) :
    vankaStepError A₂ C₂ 1 i * vankaStepError A₂ C₂ 1 i = vankaStepError A₂ C₂ 1 i := by
  rw [vankaStepError_def, one_smul]
  set Q := vankaLocalCorr A₂ C₂ i; set B := negSaddleMatrix A₂ C₂
  have hQBQB : (Q * B) * (Q * B) = Q * B := by
    calc (Q * B) * (Q * B) = (vankaRestrict C₂ i)ᵀ * (vankaLocalMatrix A₂ C₂ i)⁻¹ *
          (vankaRestrict C₂ i * B * Q) * B := by simp only [Q, vankaLocalCorr_def, Matrix.mul_assoc]
      _ = Q * B := by rw [vankaRestrict_mul_negSaddleMatrix_mul_vankaLocalCorr hloc]; rfl
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hQBQB]; abel

/-- When `vankaPatch C₂ i = Finset.univ` and `B_i` is invertible, `vankaStepError A₂ C₂ 1 i = 0`. -/
theorem vankaStepError_one_eq_zero_of_vankaPatch_eq_univ {A₂ : Matrix n n ℝ} {C₂ : Matrix m n ℝ}
    {i : m} (hv : vankaPatch C₂ i = Finset.univ) (hloc : IsUnit (vankaLocalMatrix A₂ C₂ i)) :
    vankaStepError A₂ C₂ 1 i = 0 := by
  have hdet := (vankaLocalMatrix A₂ C₂ i).isUnit_iff_isUnit_det.mp hloc
  have hleft : vankaLocalCorr A₂ C₂ i * negSaddleMatrix A₂ C₂ = 1 := by
    calc vankaLocalCorr A₂ C₂ i * negSaddleMatrix A₂ C₂
        = vankaLocalCorr A₂ C₂ i * negSaddleMatrix A₂ C₂ *
            ((vankaRestrict C₂ i)ᵀ * vankaRestrict C₂ i) := by
          rw [transpose_vankaRestrict_mul_vankaRestrict_of_eq_univ hv, Matrix.mul_one]
      _ = (vankaRestrict C₂ i)ᵀ * ((vankaLocalMatrix A₂ C₂ i)⁻¹ *
            (vankaRestrict C₂ i * negSaddleMatrix A₂ C₂ * (vankaRestrict C₂ i)ᵀ)) *
            vankaRestrict C₂ i := by simp only [vankaLocalCorr_def, Matrix.mul_assoc]
      _ = 1 := by rw [vankaRestrict_mul_negSaddleMatrix_mul_transpose, nonsing_inv_mul _ hdet,
          Matrix.mul_one, transpose_vankaRestrict_mul_vankaRestrict_of_eq_univ hv]
  rw [vankaStepError_def, one_smul, hleft, sub_self]

/-- When `vankaPatch C₂ i = Finset.univ` and `B_i` is invertible, `vankaLocalCorr = B⁻¹`. -/
theorem vankaLocalCorr_eq_inv_of_vankaPatch_eq_univ {A₂ : Matrix n n ℝ} {C₂ : Matrix m n ℝ}
    {i : m} (hv : vankaPatch C₂ i = Finset.univ) (hloc : IsUnit (vankaLocalMatrix A₂ C₂ i)) :
    vankaLocalCorr A₂ C₂ i = (negSaddleMatrix A₂ C₂)⁻¹ := by
  have h0 := vankaStepError_one_eq_zero_of_vankaPatch_eq_univ hv hloc
  rw [vankaStepError_def, one_smul] at h0
  exact (Matrix.inv_eq_left_inv (sub_eq_zero.mp h0).symm).symm

/-- **Exact 1-step Vanka solve on a full patch**. -/
theorem vankaStep_one_eq_inv_mulVec_of_vankaPatch_eq_univ {A₂ : Matrix n n ℝ} {C₂ : Matrix m n ℝ}
    {i : m} (hv : vankaPatch C₂ i = Finset.univ) (hloc : IsUnit (vankaLocalMatrix A₂ C₂ i))
    (b x : n ⊕ m → ℝ) : vankaStep A₂ C₂ 1 i b x = (negSaddleMatrix A₂ C₂)⁻¹ *ᵥ b := by
  rw [vankaStep_eq_vankaStepError_mulVec_add,
    vankaStepError_one_eq_zero_of_vankaPatch_eq_univ hv hloc, zero_mulVec, zero_add, one_smul,
    vankaLocalCorr_eq_inv_of_vankaPatch_eq_univ hv hloc]

/-- **`Tvmult` transpose order-reversal theorem**: `(vankaPrecondInv A₂ C₂ ω order)ᵀ =
vankaPrecondInv A₂ C₂ ω order.reverse` when `A₂` is symmetric. -/
theorem transpose_vankaPrecondInv {A₂ : Matrix n n ℝ} (hA₂ : A₂.IsSymm) (C₂ : Matrix m n ℝ)
    (ω : ℝ) (order : List m) :
    (vankaPrecondInv A₂ C₂ ω order)ᵀ = vankaPrecondInv A₂ C₂ ω order.reverse := by
  have hB : (negSaddleMatrix A₂ C₂)ᵀ = negSaddleMatrix A₂ C₂ := (hA₂.negSaddleMatrix C₂).eq
  induction order with
  | nil => simp
  | cons i is ih =>
    have hCi : (ω • vankaLocalCorr A₂ C₂ i)ᵀ = ω • vankaLocalCorr A₂ C₂ i := by
      rw [transpose_smul, (hA₂.vankaLocalCorr C₂ i).eq]
    rw [List.reverse_cons, vankaPrecondInv_append_eq_add_vankaSweepError_mul,
      vankaPrecondInv_singleton, ← ih, vankaPrecondInv_cons, transpose_add, transpose_mul,
      transpose_sub, transpose_one, transpose_mul, hCi, hB]

/-- **`Tvmult` matrix-vector identity**: `(vankaPrecondInv A₂ C₂ ω order)ᵀ *ᵥ b =
vankaSweep A₂ C₂ ω order.reverse b 0` when `A₂` is symmetric. -/
theorem transpose_vankaPrecondInv_mulVec {A₂ : Matrix n n ℝ} (hA₂ : A₂.IsSymm)
    (C₂ : Matrix m n ℝ) (ω : ℝ) (order : List m) (b : n ⊕ m → ℝ) :
    (vankaPrecondInv A₂ C₂ ω order)ᵀ *ᵥ b = vankaSweep A₂ C₂ ω order.reverse b 0 := by
  rw [transpose_vankaPrecondInv hA₂, vankaSweep_zero]

/-- A forward-backward sweep `order ++ order.reverse` yields a symmetric preconditioner. -/
theorem IsSymm.vankaPrecondInv_append_reverse {A₂ : Matrix n n ℝ} (hA₂ : A₂.IsSymm)
    (C₂ : Matrix m n ℝ) (ω : ℝ) (order : List m) :
    (vankaPrecondInv A₂ C₂ ω (order ++ order.reverse)).IsSymm := by
  rw [Matrix.IsSymm, transpose_vankaPrecondInv hA₂, List.reverse_append, List.reverse_reverse]
end VankaSweeps
end VankaSmoother

/-! ### 5. Concrete Domain-Authentic Witnesses -/

section ConcreteWitnesses
/-- **Singular-primal Vanka witness** on `Fin 2` / `Fin 1`: `A₂` is SPSD, singular, and not SPD;
`B = negSaddleMatrix A₂ C₂` is invertible while Jacobi and SOR are singular; `vankaLocalMatrix` is
invertible and 1 Vanka step solves `B *ᵥ z = b` from any initial guess. -/
theorem exists_singular_primal_vanka_witness :
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![-1, 1]]
    let C₂ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
    let B := negSaddleMatrix A₂ C₂
    A₂.PosSemidef ∧ ¬ IsUnit A₂ ∧ ¬ A₂.PosDef ∧ C₂.HasFullRowRank ∧ IsUnit B ∧
      ¬ IsUnit B.diagPart ∧
      (∀ ω : ℝ, ¬ IsUnit ((B.reindex finSumFinEquiv finSumFinEquiv).sorM ω)) ∧
      IsUnit (vankaLocalMatrix A₂ C₂ 0) ∧
      (∀ b x : Fin 2 ⊕ Fin 1 → ℝ, vankaStep A₂ C₂ 1 0 b x = B⁻¹ *ᵥ b) ∧
      (∀ b x : Fin 2 ⊕ Fin 1 → ℝ, B *ᵥ vankaSweep A₂ C₂ 1 [0] b x = b) := by
  intro A₂ C₂ B
  have hA₂_vec : A₂ = vecMulVec ![1, -1] ![1, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₂, vecMulVec_apply]
  have hA₂_psd : A₂.PosSemidef := hA₂_vec ▸ by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star (![1, -1] : Fin 2 → ℝ)
  have hsing : ∃ u : Fin 2 → ℝ, u ≠ 0 ∧ A₂ *ᵥ u = 0 := ⟨![1, 1],
    fun h0 ↦ one_ne_zero (congr_fun h0 0),
    by ext i; fin_cases i <;> simp [A₂, mulVec, dotProduct, Fin.sum_univ_two]⟩
  obtain ⟨hnot_unit_A₂, hnot_pd_A₂⟩ := not_isUnit_and_not_posDef_of_exists_mulVec_eq_zero hsing
  have hC₂_rank : C₂.HasFullRowRank := by
    rw [hasFullRowRank_iff_surjective_mulVec]; intro y; refine ⟨![y 0, 0], ?_⟩
    ext i; fin_cases i; simp [C₂, mulVec, dotProduct, Fin.sum_univ_two]
  have hcoerc : ∃ α > 0, ∀ u : Fin 2 → ℝ, C₂ *ᵥ u = 0 → α * (u ⬝ᵥ u) ≤ u ⬝ᵥ (A₂ *ᵥ u) := by
    refine ⟨2, by norm_num, fun u hCu ↦ ?_⟩
    have hsum : u 0 + u 1 = 0 := by
      simpa [C₂, mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hCu 0
    have hlhs : 2 * (u ⬝ᵥ u) = 2 * ((u 0) ^ 2 + (u 1) ^ 2) := by
      simp [dotProduct, Fin.sum_univ_two]; ring
    have hrhs : u ⬝ᵥ (A₂ *ᵥ u) = (u 0 - u 1) ^ 2 := by
      simp [A₂, mulVec, dotProduct, Fin.sum_univ_two]; ring
    rw [hlhs, hrhs, eq_neg_of_add_eq_zero_right hsum]; linarith [sq_nonneg (u 0)]
  have hB_unit : IsUnit B := isUnit_negSaddleMatrix_of_ker_coercive hC₂_rank hcoerc
  have hpatch_univ : vankaPatch C₂ 0 = Finset.univ := by
    ext q; simp only [Finset.mem_univ, iff_true]
    rcases q with j | i; · fin_cases j <;> simp [C₂]
    · fin_cases i; simp
  have hloc_unit : IsUnit (vankaLocalMatrix A₂ C₂ 0) :=
    isUnit_vankaLocalMatrix ⟨0, by simp [C₂]⟩ fun u _ hCu0 hu ↦
      (exists_ker_coercive_iff_ker_pos.mp hcoerc) u (by ext i; fin_cases i; exact hCu0) hu
  have hdetB : IsUnit B.det := B.isUnit_iff_isUnit_det.mp hB_unit
  refine ⟨hA₂_psd, hnot_unit_A₂, hnot_pd_A₂, hC₂_rank, hB_unit,
    not_isUnit_diagPart_negSaddleMatrix A₂ C₂,
    not_isUnit_sorM_reindex_negSaddleMatrix A₂ C₂ finSumFinEquiv, hloc_unit,
    vankaStep_one_eq_inv_mulVec_of_vankaPatch_eq_univ hpatch_univ hloc_unit, fun b x ↦ ?_⟩
  rw [vankaSweep_cons, vankaSweep_nil,
    vankaStep_one_eq_inv_mulVec_of_vankaPatch_eq_univ hpatch_univ hloc_unit,
    mulVec_mulVec, mul_nonsing_inv B hdetB, one_mulVec]

/-- **Coupled block-preconditioner spectral equivalence and uninverted-formula witness**. -/
theorem exists_coupled_blockPrecond_spectral_and_uninverted_witness :
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, -1], ![-1, 2]]
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![-1, 1]]
    let C₂ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
    let C₁L : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let C₁ : Matrix (Fin 2 ⊕ Fin 1) (Fin 2) ℝ := fromRows 0 C₁L
    let B := negSaddleMatrix A₂ C₂; let A := coupledBlockMatrix A₁ C₁ B
    let P₁ := blockUpperPrecond A₁ C₁ B; let P₂ := blockLowerPrecond A₁ C₁ B
    A₁.PosDef ∧ IsUnit P₁ ∧ IsUnit P₂ ∧ IsUnit (blockDiagPrecond A₁ B) ∧
      (P₂⁻¹ * A).charpoly = (P₁⁻¹ * A).charpoly ∧
      spectrum ℝ (P₂⁻¹ * A) = spectrum ℝ (P₁⁻¹ * A) ∧
      spectrum ℂ ((P₂⁻¹ * A).map Complex.ofReal) =
        spectrum ℂ ((P₁⁻¹ * A).map Complex.ofReal) ∧
      (1 - A₁ ^ 2) * C₁ᵀ ≠ 0 ∧ fromBlocks A₁⁻¹ (-A₁ * C₁ᵀ * B⁻¹) 0 B⁻¹ ≠ P₁⁻¹ ∧
      P₁ * fromBlocks A₁⁻¹ (-A₁ * C₁ᵀ * B⁻¹) 0 B⁻¹ ≠ 1 := by
  intro A₁ A₂ C₂ C₁L C₁ B A P₁ P₂
  have hw := exists_singular_primal_vanka_witness
  have hA₁_eq : A₁ = 1 + A₂ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₁, A₂] <;> norm_num
  have hA₁_pd : A₁.PosDef := hA₁_eq ▸ PosDef.one.add_posSemidef hw.1
  have hA₁_symm : A₁.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hA₁_unit : IsUnit A₁ := hA₁_pd.isUnit
  have hA₂_symm : A₂.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hB_symm : B.IsSymm := hA₂_symm.negSaddleMatrix C₂
  have hB_unit : IsUnit B := hw.2.2.2.2.1
  have hdefect_ne : (1 - A₁ ^ 2) * C₁ᵀ ≠ 0 := fun h0 ↦ by
    let D : Matrix (Fin 2) (Fin 2 ⊕ Fin 1) ℝ := (1 - A₁ ^ 2) * C₁ᵀ
    have hval : D 0 (Sum.inr 0) = -4 := by
      simp only [D, A₁, C₁, C₁L, sq, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
        transpose_apply, fromRows_apply_inr, Matrix.of_apply, Fin.sum_univ_two]
      norm_num
    have h0D : D 0 (Sum.inr 0) = 0 := congr_fun (congr_fun h0 0) (Sum.inr 0)
    linarith
  refine ⟨hA₁_pd, isUnit_blockUpperPrecond_iff.mpr ⟨hA₁_unit, hB_unit⟩,
    isUnit_blockLowerPrecond_iff.mpr ⟨hA₁_unit, hB_unit⟩,
    isUnit_blockDiagPrecond_iff.mpr ⟨hA₁_unit, hB_unit⟩,
    charpoly_blockLowerPrecond_inv_mul_coupledBlockMatrix hA₁_unit hB_unit hA₁_symm hB_symm,
    spectrum_blockLowerPrecond_inv_mul_coupledBlockMatrix hA₁_unit hB_unit hA₁_symm hB_symm,
    spectrum_map_blockLowerPrecond_inv_mul_coupledBlockMatrix Complex.ofRealHom
      hA₁_unit hB_unit hA₁_symm hB_symm,
    hdefect_ne, mt (uninvertedUpper_eq_inv_blockUpperPrecond_iff hA₁_unit hB_unit).mp hdefect_ne,
    blockUpperPrecond_mul_uninvertedUpper_ne_one hA₁_unit hB_unit hdefect_ne⟩
end ConcreteWitnesses

end Matrix
