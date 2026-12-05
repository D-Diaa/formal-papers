module

public import PaperLib.LinearAlgebra.Matrix.CoreEP.CompositeInverses
public import TauCeti.Analysis.Matrix.SingularValues

/-!
# Hartwig–Spindelböck Decompositions and Block Generalized Inverses

This module develops Hartwig–Spindelböck unitary block decompositions over `RCLike` fields (`ℝ` and
`ℂ`) and derives closed-form `2 × 2` block formulas for generalized inverses together with block
characterizations of Core–EP matrices and EP-ness of the CMP inverse:

1. **Unitary-reindexing star-algebra equivalences and block inverse calculus**:
   `PaperLib.Matrix.unitaryReindexStarAlgEquiv` (`Matrix m m 𝕜 ≃⋆ₐ[𝕜] Matrix n n 𝕜`), equivariant
   transport of `pinv`, `drazinInverse`, `drazinIndex`, `corePart`, `dmpInverse`, `mpdInverse`,
   `cmpInverse`, `coreEPInverse`, `cceInverse`, `IsEP`, and `IsCoreEP`, and closed-form formulas
   for upper-row block matrices `fromBlocks M N 0 0` and coisometries `Q * Qᴴ + P * Pᴴ = 1`.
2. **Hartwig–Spindelböck decomposition and universal singular-value existence**:
   `PaperLib.Matrix.hartwigBlock`, `PaperLib.Matrix.IsHartwigSpindelbock`, and auxiliary `r × r`
   blocks `PaperLib.Matrix.hartwigHatQ`, `PaperLib.Matrix.hartwigDelta`, and
   `PaperLib.Matrix.hartwigTildeQ`, universal existence via SVD
   (`PaperLib.Matrix.exists_isHartwigSpindelbock`), and rank/singular-value recovery.
3. **Closed-form Hartwig–Spindelböck block formulas and Core–EP / CMP-EP criteria**:
   explicit `2 × 2` block formulas for `pinv`, `drazinInverse`, `corePart`, `dmpInverse`,
   `mpdInverse`, `cmpInverse`, `coreEPInverse`, and `cceInverse`, the Mehdipour–Salemi Core–EP
   criterion, and the Xu–Chen–Mosić EP characterizations of `cmpInverse A`.

## Main declarations

* `PaperLib.Matrix.unitaryReindexStarAlgEquiv`,
  `PaperLib.Matrix.drazinInverse_fromBlocks_zero_bottom`,
  `PaperLib.Matrix.coreEPInverse_fromBlocks_zero_bottom`,
  `PaperLib.Matrix.pinv_fromBlocks_conjTranspose_mul_col`,
  `PaperLib.Matrix.pinv_fromBlocks_mul_row`,
  `PaperLib.Matrix.isEP_fromBlocks_conjTranspose_mul_col_iff`.
* `PaperLib.Matrix.hartwigBlock`, `PaperLib.Matrix.IsHartwigSpindelbock`,
  `PaperLib.Matrix.hartwigHatQ`, `PaperLib.Matrix.hartwigDelta`,
  `PaperLib.Matrix.hartwigTildeQ`, `PaperLib.Matrix.exists_isHartwigSpindelbock_singularValues`,
  `PaperLib.Matrix.exists_isHartwigSpindelbock`,
  `PaperLib.Matrix.IsHartwigSpindelbock.rank_eq_card`,
  `PaperLib.Matrix.IsHartwigSpindelbock.exists_equiv_singularValues_eq`.
* `PaperLib.Matrix.IsHartwigSpindelbock.pinv_eq`,
  `PaperLib.Matrix.IsHartwigSpindelbock.drazinInverse_eq`,
  `PaperLib.Matrix.IsHartwigSpindelbock.corePart_eq`,
  `PaperLib.Matrix.IsHartwigSpindelbock.dmpInverse_eq`,
  `PaperLib.Matrix.IsHartwigSpindelbock.mpdInverse_eq`,
  `PaperLib.Matrix.IsHartwigSpindelbock.cmpInverse_eq`,
  `PaperLib.Matrix.IsHartwigSpindelbock.coreEPInverse_eq`,
  `PaperLib.Matrix.IsHartwigSpindelbock.cceInverse_eq`,
  `PaperLib.Matrix.IsHartwigSpindelbock.isCoreEP_iff`,
  `PaperLib.Matrix.IsHartwigSpindelbock.isEP_cmpInverse_iff`.

## References

* A. Ben-Israel and T. N. E. Greville, *Generalized Inverses: Theory and Applications*, 2nd ed.,
  Springer, 2003, doi:10.1007/b97366.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  doi:10.1017/cbo9781139020411.
* R. E. Hartwig and K. Spindelböck, *Matrices for which A* and A† commute*, Linear Multilinear
  Algebra (1983), doi:10.1080/03081088308817561.
* S. B. Malik and N. Thome, *On a new generalized inverse for matrices of an arbitrary index*,
  Appl. Math. Comput. (2013), doi:10.1016/j.amc.2013.10.060.
* H. Wang, *Core-EP decomposition and its applications*, Linear Algebra Appl. (2016),
  doi:10.1016/j.laa.2016.08.008.
* M. Mehdipour and A. Salemi, *On a new generalized inverse of matrices*, Linear Multilinear
  Algebra (2017), doi:10.1080/03081087.2017.1336200.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

open scoped ComplexOrder

/-! ### 1. Unitary-reindex `StarAlgEquiv` and block generalized inverse calculus -/

section UnitaryReindexDef
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

private lemma unitary_conjTranspose_mul_self (U : unitaryGroup n 𝕜) :
    (U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜) = 1 := by
  simpa only [star_eq_conjTranspose] using (Unitary.mem_iff.mp U.2).1

private lemma unitary_mul_conjTranspose_self (U : unitaryGroup n 𝕜) :
    (U : Matrix n n 𝕜) * (U : Matrix n n 𝕜)ᴴ = 1 := by
  simpa only [star_eq_conjTranspose] using (Unitary.mem_iff.mp U.2).2

/-- Reindexing along `e : m ≃ n` followed by conjugation `X ↦ U * X * Uᴴ` by `U : unitaryGroup n 𝕜`,
packaged as `Matrix m m 𝕜 ≃⋆ₐ[𝕜] Matrix n n 𝕜`. -/
@[expose] def unitaryReindexStarAlgEquiv (e : m ≃ n) (U : unitaryGroup n 𝕜) :
    Matrix m m 𝕜 ≃⋆ₐ[𝕜] Matrix n n 𝕜 where
  toFun M := (U : Matrix n n 𝕜) * M.submatrix e.symm e.symm * (U : Matrix n n 𝕜)ᴴ
  invFun N := ((U : Matrix n n 𝕜)ᴴ * N * (U : Matrix n n 𝕜)).submatrix e e
  left_inv M := by
    dsimp only
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, unitary_conjTranspose_mul_self U, Matrix.one_mul,
      Matrix.mul_assoc, unitary_conjTranspose_mul_self U, Matrix.mul_one]
    ext i j; simp
  right_inv N := by
    dsimp only
    have hsub : (((U : Matrix n n 𝕜)ᴴ * N * (U : Matrix n n 𝕜)).submatrix e e).submatrix
        e.symm e.symm = (U : Matrix n n 𝕜)ᴴ * N * (U : Matrix n n 𝕜) := by ext i j; simp
    rw [hsub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, unitary_mul_conjTranspose_self U,
      Matrix.one_mul, Matrix.mul_assoc, unitary_mul_conjTranspose_self U, Matrix.mul_one]
  map_mul' M₁ M₂ := by
    rw [(submatrix_mul_equiv M₁ M₂ _ e.symm _).symm]; symm
    calc ((U : Matrix n n 𝕜) * M₁.submatrix e.symm e.symm * (U : Matrix n n 𝕜)ᴴ) *
            ((U : Matrix n n 𝕜) * M₂.submatrix e.symm e.symm * (U : Matrix n n 𝕜)ᴴ)
        = (U : Matrix n n 𝕜) * M₁.submatrix e.symm e.symm *
            ((U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜)) *
            M₂.submatrix e.symm e.symm * (U : Matrix n n 𝕜)ᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [unitary_conjTranspose_mul_self U, Matrix.mul_one]; simp [Matrix.mul_assoc]
  map_add' M₁ M₂ := by
    change (U : Matrix n n 𝕜) * (M₁.submatrix e.symm e.symm + M₂.submatrix e.symm e.symm) *
        (U : Matrix n n 𝕜)ᴴ = _
    rw [Matrix.mul_add, Matrix.add_mul]
  map_star' M := by
    simp only [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_submatrix, Matrix.mul_assoc]
  map_smul' c M := by
    change (U : Matrix n n 𝕜) * (c • M.submatrix e.symm e.symm) * (U : Matrix n n 𝕜)ᴴ = _
    rw [mul_smul_comm, smul_mul_assoc]

/-- Forward action of `PaperLib.Matrix.unitaryReindexStarAlgEquiv`. -/
@[grind =] theorem unitaryReindexStarAlgEquiv_apply (e : m ≃ n) (U : unitaryGroup n 𝕜)
    (M : Matrix m m 𝕜) : unitaryReindexStarAlgEquiv e U M =
      (U : Matrix n n 𝕜) * M.submatrix e.symm e.symm * (U : Matrix n n 𝕜)ᴴ := rfl

/-- Inverse action of `PaperLib.Matrix.unitaryReindexStarAlgEquiv`. -/
@[grind =] theorem unitaryReindexStarAlgEquiv_symm_apply (e : m ≃ n) (U : unitaryGroup n 𝕜)
    (N : Matrix n n 𝕜) : (unitaryReindexStarAlgEquiv e U).symm N =
      ((U : Matrix n n 𝕜)ᴴ * N * (U : Matrix n n 𝕜)).submatrix e e := rfl
end UnitaryReindexDef

section StarAlgEquivPinvTransport
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
  (φ : Matrix m m 𝕜 ≃⋆ₐ[𝕜] Matrix n n 𝕜) (M : Matrix m m 𝕜)

/-- Any `𝕜`-star-algebra equivalence between matrix algebras commutes with `conjTranspose`. -/
theorem map_conjTranspose_starAlgEquiv : φ Mᴴ = (φ M)ᴴ := map_star φ M

/-- Any `𝕜`-star-algebra equivalence commutes with `Matrix.pinv`. -/
@[simp, grind =] theorem map_pinv_starAlgEquiv : φ M.pinv = (φ M).pinv := by
  refine eq_pinv_iff_isMoorePenroseInverse.mpr (isMoorePenroseInverse_iff.mpr ⟨?_, ?_, ?_, ?_⟩)
  · rw [← map_mul, ← map_mul, mul_pinv_mul_self]
  · rw [← map_mul, ← map_mul, pinv_mul_self_mul_pinv]
  · rw [IsHermitian, ← map_mul, ← map_conjTranspose_starAlgEquiv, (isHermitian_mul_pinv M).eq]
  · rw [IsHermitian, ← map_mul, ← map_conjTranspose_starAlgEquiv, (isHermitian_pinv_mul M).eq]

/-- Any `𝕜`-star-algebra equivalence preserves and reflects `PaperLib.Matrix.IsEP`. -/
@[simp, grind =] theorem isEP_starAlgEquiv_iff : IsEP (φ M) ↔ IsEP M := by
  rw [isEP_iff, isEP_iff, ← map_pinv_starAlgEquiv, ← map_mul, ← map_mul,
    (EquivLike.injective φ).eq_iff]
end StarAlgEquivPinvTransport

section StarAlgEquivDrazinTransport
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  (φ : Matrix m m 𝕜 ≃⋆ₐ[𝕜] Matrix n n 𝕜) (M : Matrix m m 𝕜)

/-- Any `𝕜`-star-algebra equivalence commutes with `drazinInverse`. -/
@[simp, grind =] theorem map_drazinInverse_starAlgEquiv :
    φ (drazinInverse M) = drazinInverse (φ M) := φ.toRingEquiv.map_drazinInverse M

/-- Any `𝕜`-star-algebra equivalence preserves `drazinIndex`. -/
@[simp, grind =] theorem drazinIndex_starAlgEquiv : drazinIndex (φ M) = drazinIndex M :=
  φ.toRingEquiv.drazinIndex_apply M

/-- Any `𝕜`-star-algebra equivalence commutes with `PaperLib.Matrix.corePart`. -/
@[simp, grind =] theorem map_corePart_starAlgEquiv : φ (corePart M) = corePart (φ M) := by
  rw [corePart_def, corePart_def, map_mul, map_mul, map_drazinInverse_starAlgEquiv]

/-- Any `𝕜`-star-algebra equivalence commutes with `PaperLib.Matrix.dmpInverse`. -/
@[simp, grind =] theorem map_dmpInverse_starAlgEquiv : φ (dmpInverse M) = dmpInverse (φ M) := by
  rw [dmpInverse_def, dmpInverse_def, map_mul, map_mul, map_drazinInverse_starAlgEquiv,
    map_pinv_starAlgEquiv]

/-- Any `𝕜`-star-algebra equivalence commutes with `PaperLib.Matrix.mpdInverse`. -/
@[simp, grind =] theorem map_mpdInverse_starAlgEquiv : φ (mpdInverse M) = mpdInverse (φ M) := by
  rw [mpdInverse_def, mpdInverse_def, map_mul, map_mul, map_pinv_starAlgEquiv,
    map_drazinInverse_starAlgEquiv]

/-- Any `𝕜`-star-algebra equivalence commutes with `PaperLib.Matrix.cmpInverse`. -/
@[simp, grind =] theorem map_cmpInverse_starAlgEquiv : φ (cmpInverse M) = cmpInverse (φ M) := by
  rw [cmpInverse_def, cmpInverse_def, map_mul, map_mul, map_pinv_starAlgEquiv,
    map_corePart_starAlgEquiv]

/-- Any `𝕜`-star-algebra equivalence commutes with `PaperLib.Matrix.coreEPInverse`. -/
@[simp, grind =] theorem map_coreEPInverse_starAlgEquiv :
    φ (coreEPInverse M) = coreEPInverse (φ M) := by
  rw [coreEPInverse_def, coreEPInverse_def, map_mul, map_mul, map_drazinInverse_starAlgEquiv,
    drazinIndex_starAlgEquiv, map_pinv_starAlgEquiv, map_pow]

/-- Any `𝕜`-star-algebra equivalence commutes with `PaperLib.Matrix.cceInverse`. -/
@[simp, grind =] theorem map_cceInverse_starAlgEquiv : φ (cceInverse M) = cceInverse (φ M) := by
  rw [cceInverse_def, cceInverse_def, map_mul, map_mul, map_mul, map_mul, map_pinv_starAlgEquiv,
    map_coreEPInverse_starAlgEquiv]

/-- Any `𝕜`-star-algebra equivalence preserves and reflects `PaperLib.Matrix.IsCoreEP`. -/
@[simp, grind =] theorem isCoreEP_starAlgEquiv_iff : IsCoreEP (φ M) ↔ IsCoreEP M := by
  rw [isCoreEP_iff, isCoreEP_iff, ← map_pinv_starAlgEquiv, ← map_corePart_starAlgEquiv,
    ← map_mul, ← map_mul, (EquivLike.injective φ).eq_iff]
end StarAlgEquivDrazinTransport

section DrazinCancellation
variable {𝕜 r s : Type*} [RCLike 𝕜] [Fintype r] [DecidableEq r]

/-- Left cancellation `drazinInverse M ^ 2 * N = 0 ↔ drazinInverse M * N = 0`. -/
theorem drazinInverse_sq_mul_eq_zero_iff (M : Matrix r r 𝕜) (N : Matrix r s 𝕜) :
    drazinInverse M ^ 2 * N = 0 ↔ drazinInverse M * N = 0 :=
  ⟨fun h ↦ by rw [← mul_drazinInverse_sq M, Matrix.mul_assoc, h, Matrix.mul_zero],
    fun h ↦ by rw [sq, Matrix.mul_assoc, h, Matrix.mul_zero]⟩

/-- For group-invertible `M`, `drazinInverse M * N = 0` holds iff `M * N = 0`. -/
theorem IsGroupInvertible.drazinInverse_mul_eq_zero_iff {M : Matrix r r 𝕜}
    (hM : IsGroupInvertible M) (N : Matrix r s 𝕜) : drazinInverse M * N = 0 ↔ M * N = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by
    rw [← drazinInverse_sq_mul_self M, Matrix.mul_assoc, h, Matrix.mul_zero]⟩
  calc M * N = (M * drazinInverse M * M) * N := by rw [IsGroupInvertible.mul_drazinInverse_mul hM]
    _ = M * (M * (drazinInverse M * N)) := by
          rw [Matrix.mul_assoc M (drazinInverse M) M, ← mul_drazinInverse_comm]
          simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h, Matrix.mul_zero, Matrix.mul_zero]
end DrazinCancellation

private lemma toBlocks₁₁_one {α r s : Type*} [Zero α] [One α] [DecidableEq r] [DecidableEq s] :
    (1 : Matrix (r ⊕ s) (r ⊕ s) α).toBlocks₁₁ = (1 : Matrix r r α) := by
  ext i j; simp [toBlocks₁₁, Matrix.one_apply]

section BlockZeroRangeAndPinv
variable {𝕜 r s : Type*} [RCLike 𝕜] [Fintype r] [Fintype s]

private lemma range_fromBlocks_zero_le_of_range_le {X Y : Matrix r r 𝕜}
    (hXY : LinearMap.range X.mulVecLin ≤ LinearMap.range Y.mulVecLin) :
    LinearMap.range (fromBlocks X (0 : Matrix r s 𝕜) (0 : Matrix s r 𝕜) 0).mulVecLin ≤
      LinearMap.range (fromBlocks Y (0 : Matrix r s 𝕜) (0 : Matrix s r 𝕜) 0).mulVecLin := by
  rintro w ⟨v, rfl⟩
  obtain ⟨u, hu⟩ : X *ᵥ (v ∘ Sum.inl) ∈ LinearMap.range Y.mulVecLin := hXY ⟨v ∘ Sum.inl, rfl⟩
  rw [mulVecLin_apply] at hu; refine ⟨Sum.elim u 0, ?_⟩
  conv_rhs => rw [← Sum.elim_comp_inl_inr v]
  simp [fromBlocks_mulVec, hu]

private lemma range_fromBlocks_zero_eq_of_range_eq {X Y : Matrix r r 𝕜}
    (hXY : LinearMap.range X.mulVecLin = LinearMap.range Y.mulVecLin) :
    LinearMap.range (fromBlocks X (0 : Matrix r s 𝕜) (0 : Matrix s r 𝕜) 0).mulVecLin =
      LinearMap.range (fromBlocks Y (0 : Matrix r s 𝕜) (0 : Matrix s r 𝕜) 0).mulVecLin :=
  le_antisymm (range_fromBlocks_zero_le_of_range_le hXY.le)
    (range_fromBlocks_zero_le_of_range_le hXY.ge)

/-- The Moore–Penrose pseudoinverse of `fromBlocks T 0 0 0` is `fromBlocks T.pinv 0 0 0`. -/
@[simp, grind =] theorem pinv_fromBlocks_zero_diag (T : Matrix r r 𝕜) :
    (fromBlocks T (0 : Matrix r s 𝕜) (0 : Matrix s r 𝕜) 0).pinv = fromBlocks T.pinv 0 0 0 := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr (isMoorePenroseInverse_iff.mpr ⟨?_, ?_, ?_, ?_⟩) <;>
    simp [IsHermitian, fromBlocks_multiply, fromBlocks_conjTranspose,
      (isHermitian_mul_pinv T).eq, (isHermitian_pinv_mul T).eq]
end BlockZeroRangeAndPinv

section UpperRowBlockInverses
variable {𝕜 r s : Type*} [RCLike 𝕜] [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s]
  (M : Matrix r r 𝕜) (N : Matrix r s 𝕜)

/-- Positive powers `(fromBlocks M N 0 0) ^ (k + 1) = fromBlocks (M ^ (k + 1)) (M ^ k * N) 0 0`. -/
theorem fromBlocks_zero_bottom_pow_succ (k : ℕ) :
    (fromBlocks M N (0 : Matrix s r 𝕜) 0) ^ (k + 1) = fromBlocks (M ^ (k + 1)) (M ^ k * N) 0 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (fromBlocks M N 0 0) (k + 1), ih, fromBlocks_multiply]; simp [pow_succ]

private lemma isDrazinInverseOf_fromBlocks_zero_bottom :
    IsDrazinInverseOf (fromBlocks M N (0 : Matrix s r 𝕜) 0)
      (fromBlocks (drazinInverse M) (drazinInverse M ^ 2 * N) 0 0) (drazinIndex M + 1) := by
  rw [isDrazinInverseOf_iff]
  have hMsq : M * (drazinInverse M ^ 2 * N) = drazinInverse M * N := by
    rw [← Matrix.mul_assoc, mul_drazinInverse_sq]
  refine ⟨?_, ?_, ?_⟩
  · rw [Commute, SemiconjBy, fromBlocks_multiply, fromBlocks_multiply]
    simp [hMsq, mul_drazinInverse_comm]
  · rw [fromBlocks_multiply, fromBlocks_multiply]
    have htr : drazinInverse M * M * (drazinInverse M ^ 2 * N) = drazinInverse M ^ 2 * N := by
      rw [Matrix.mul_assoc, hMsq, ← Matrix.mul_assoc, ← sq]
    simp [drazinInverse_mul_self, htr]
  · rw [fromBlocks_zero_bottom_pow_succ, fromBlocks_multiply, fromBlocks_multiply]
    simp [pow_succ_drazinIndex_mul_drazinInverse, ← pow_succ]

/-- **Drazin inverse of an upper-row block matrix**:
`drazinInverse (fromBlocks M N 0 0) = fromBlocks (drazinInverse M) (drazinInverse M ^ 2 * N) 0 0`.
-/
@[simp, grind =] theorem drazinInverse_fromBlocks_zero_bottom :
    drazinInverse (fromBlocks M N (0 : Matrix s r 𝕜) 0) =
      fromBlocks (drazinInverse M) (drazinInverse M ^ 2 * N) 0 0 :=
  (isDrazinInverseOf_fromBlocks_zero_bottom M N).eq_drazinInverse.symm

/-- The Drazin index of `fromBlocks M N 0 0` is at most `drazinIndex M + 1`. -/
theorem drazinIndex_fromBlocks_zero_bottom_le :
    drazinIndex (fromBlocks M N (0 : Matrix s r 𝕜) 0) ≤ drazinIndex M + 1 :=
  (isDrazinInverseOf_fromBlocks_zero_bottom M N).drazinIndex_le

/-- The Drazin index of `M` is bounded above by `drazinIndex (fromBlocks M N 0 0)`. -/
theorem drazinIndex_le_drazinIndex_fromBlocks_zero_bottom :
    drazinIndex M ≤ drazinIndex (fromBlocks M N (0 : Matrix s r 𝕜) 0) := by
  set B : Matrix (r ⊕ s) (r ⊕ s) 𝕜 := fromBlocks M N 0 0
  rcases Nat.eq_zero_or_pos (drazinIndex B) with hk0 | hkpos
  · rcases (drazinIndex_eq_zero_iff_isUnit.mp hk0).exists_left_inv with ⟨Y, hYB⟩
    have h1 : (Y * B).toBlocks₁₁ = 1 := by rw [hYB, toBlocks₁₁_one]
    have hYM : Y.toBlocks₁₁ * M = 1 := by
      rw [← fromBlocks_toBlocks Y] at h1; simpa [B, fromBlocks_multiply] using h1
    have hdet : IsUnit M.det := Ne.isUnit fun h0 ↦ one_ne_zero
      (by rw [← det_one (n := r) (R := 𝕜), ← hYM, det_mul, h0, mul_zero])
    rw [drazinIndex_eq_zero_iff_isUnit.mpr ((isUnit_iff_isUnit_det M).mpr hdet)]
    exact Nat.zero_le _
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hkpos)
    have hpow := pow_succ_drazinIndex_mul_drazinInverse B
    rw [hm, fromBlocks_zero_bottom_pow_succ M N (m + 1), fromBlocks_zero_bottom_pow_succ M N m,
      drazinInverse_fromBlocks_zero_bottom, fromBlocks_multiply] at hpow
    have htl : M ^ (m + 2) * drazinInverse M = M ^ (m + 1) := by
      simpa using (fromBlocks_inj.mp hpow).1
    have hdM : IsDrazinInverseOf M (drazinInverse M) (m + 1) :=
      ⟨commute_drazinInverse M, drazinInverse_mul_self M, by
        rw [Matrix.mul_assoc, ← mul_drazinInverse_comm, ← Matrix.mul_assoc, ← pow_succ, htl]⟩
    exact hm ▸ hdM.drazinIndex_le

/-- Weakened Drazin-index comparison `drazinIndex M ≤ drazinIndex (fromBlocks M N 0 0) + 1`. -/
theorem drazinIndex_le_drazinIndex_fromBlocks_zero_bottom_add_one :
    drazinIndex M ≤ drazinIndex (fromBlocks M N (0 : Matrix s r 𝕜) 0) + 1 :=
  (drazinIndex_le_drazinIndex_fromBlocks_zero_bottom M N).trans (Nat.le_succ _)

/-- At `k = drazinIndex B` for `B = fromBlocks M N 0 0`, the column space of `B ^ k` coincides with
the column space of `fromBlocks (M ^ drazinIndex M) 0 0 0`. -/
theorem range_pow_drazinIndex_fromBlocks_zero_bottom :
    LinearMap.range ((fromBlocks M N (0 : Matrix s r 𝕜) 0) ^
        drazinIndex (fromBlocks M N (0 : Matrix s r 𝕜) 0)).mulVecLin =
      LinearMap.range
        (fromBlocks (M ^ drazinIndex M) (0 : Matrix r s 𝕜) (0 : Matrix s r 𝕜) 0).mulVecLin := by
  rw [← range_pow_eq_of_drazinIndex_le (drazinIndex_fromBlocks_zero_bottom_le M N),
    fromBlocks_zero_bottom_pow_succ]
  ext w; simp only [LinearMap.mem_range, mulVecLin_apply]
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨Sum.elim (M *ᵥ (v ∘ Sum.inl) + N *ᵥ (v ∘ Sum.inr)) 0, ?_⟩
    conv_rhs => rw [← Sum.elim_comp_inl_inr v]
    simp [fromBlocks_mulVec, pow_succ, mulVec_add, mulVec_mulVec]
  · rintro ⟨v, rfl⟩
    obtain ⟨u, hu⟩ : M ^ drazinIndex M *ᵥ (v ∘ Sum.inl) ∈
        LinearMap.range (M ^ (drazinIndex M + 1)).mulVecLin := by
      rw [range_pow_eq_of_drazinIndex_le (Nat.le_succ _)]; exact ⟨v ∘ Sum.inl, rfl⟩
    rw [mulVecLin_apply] at hu; refine ⟨Sum.elim u 0, ?_⟩
    conv_rhs => rw [← Sum.elim_comp_inl_inr v]
    simp [fromBlocks_mulVec, hu]

/-- **Core–EP inverse of an upper-row block matrix**:
`coreEPInverse (fromBlocks M N 0 0) = fromBlocks (coreEPInverse M) 0 0 0`. -/
@[simp, grind =] theorem coreEPInverse_fromBlocks_zero_bottom :
    coreEPInverse (fromBlocks M N (0 : Matrix s r 𝕜) 0) = fromBlocks (coreEPInverse M) 0 0 0 := by
  symm; refine eq_coreEPInverse_iff.mpr ⟨?_, ?_, ?_⟩
  · rw [isOuterInverse_iff, fromBlocks_multiply, fromBlocks_multiply]
    simp [(isOuterInverse_coreEPInverse M).mul_mul_eq_right]
  · rw [range_pow_drazinIndex_fromBlocks_zero_bottom]
    exact range_fromBlocks_zero_eq_of_range_eq (range_coreEPInverse M)
  · rw [fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_zero,
      conjTranspose_zero, range_pow_drazinIndex_fromBlocks_zero_bottom]
    exact range_fromBlocks_zero_eq_of_range_eq (range_conjTranspose_coreEPInverse M)
end UpperRowBlockInverses

section ProjectorOrthogonality
variable {𝕜 r s : Type*} [RCLike 𝕜] [Fintype r]

/-- Because `T * T.pinv` is Hermitian, `(T * T.pinv) * P = 0` implies `Pᴴ * (T * T.pinv) = 0` and
`Pᴴ * (T * T.pinv) * Q = 0`. -/
theorem conjTranspose_mul_pinv_eq_zero_of_mul_pinv_mul_eq_zero {T : Matrix r r 𝕜}
    {P : Matrix r s 𝕜} (hP : (T * T.pinv) * P = 0) (Q : Matrix r r 𝕜) :
    Pᴴ * (T * T.pinv) = 0 ∧ Pᴴ * (T * T.pinv) * Q = 0 := by
  have hP' : Pᴴ * (T * T.pinv) = 0 := by
    rw [← conjTranspose_zero, ← hP, conjTranspose_mul, (isHermitian_mul_pinv T).eq]
  exact ⟨hP', by rw [hP', Matrix.zero_mul]⟩

private lemma mul_self_mul_pinv_mul_self {u : Type*} (X : Matrix u r 𝕜) (T : Matrix r r 𝕜) :
    X * T * (T.pinv * T) = X * T := by
  rw [Matrix.mul_assoc X, ← Matrix.mul_assoc T, mul_pinv_mul_self]

private lemma conjTranspose_mul_mul_pinv_mul {u v : Type*} (T : Matrix r r 𝕜)
    (A₁ : Matrix r u 𝕜) (A₂ : Matrix r v 𝕜) :
    (A₁ᴴ * T * (T.pinv * A₂))ᴴ = A₂ᴴ * T * (T.pinv * A₁) := by
  calc (A₁ᴴ * T * (T.pinv * A₂))ᴴ
      = A₂ᴴ * (T * T.pinv)ᴴ * A₁ := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = A₂ᴴ * T * (T.pinv * A₁) := by rw [(isHermitian_mul_pinv T).eq]; simp [Matrix.mul_assoc]

private lemma mul_mul_pinv_mul_eq_zero {u v : Type*} {T : Matrix r r 𝕜} {P : Matrix r v 𝕜}
    (hP : (T * T.pinv) * P = 0) (X : Matrix u r 𝕜) : X * T * (T.pinv * P) = 0 := by
  rw [Matrix.mul_assoc X, ← Matrix.mul_assoc T, hP, Matrix.mul_zero]
end ProjectorOrthogonality

section CoisometryBlockPinv
variable {𝕜 r s : Type*} [RCLike 𝕜] [Fintype r] [DecidableEq r] [Fintype s]
  {Q : Matrix r r 𝕜} {P : Matrix r s 𝕜}

private lemma mul_coisometry_add_mul {u v : Type*} (hQP : Q * Qᴴ + P * Pᴴ = 1)
    (L : Matrix u r 𝕜) (R : Matrix r v 𝕜) : L * Q * (Qᴴ * R) + L * P * (Pᴴ * R) = L * R := by
  calc L * Q * (Qᴴ * R) + L * P * (Pᴴ * R)
      = L * (Q * Qᴴ + P * Pᴴ) * R := by rw [Matrix.mul_add, Matrix.add_mul]; simp [Matrix.mul_assoc]
    _ = L * R := by rw [hQP, Matrix.mul_one]

private lemma mul_fromBlocks_conjTranspose_mul_col
    (hQP : Q * Qᴴ + P * Pᴴ = 1) (T : Matrix r r 𝕜) :
    fromBlocks (T.pinv * Q) (T.pinv * P) (0 : Matrix s r 𝕜) 0 *
      fromBlocks (Qᴴ * T) (0 : Matrix r s 𝕜) (Pᴴ * T) 0 = fromBlocks (T.pinv * T) 0 0 0 := by
  rw [fromBlocks_multiply]; simp [mul_coisometry_add_mul hQP]

/-- **Column partial-isometry block pseudoinverse formula**: if `Q * Qᴴ + P * Pᴴ = 1`, then
`(fromBlocks (Qᴴ * T) 0 (Pᴴ * T) 0).pinv = fromBlocks (T.pinv * Q) (T.pinv * P) 0 0`. -/
theorem pinv_fromBlocks_conjTranspose_mul_col (hQP : Q * Qᴴ + P * Pᴴ = 1) (T : Matrix r r 𝕜) :
    (fromBlocks (Qᴴ * T) (0 : Matrix r s 𝕜) (Pᴴ * T) 0).pinv =
      fromBlocks (T.pinv * Q) (T.pinv * P) 0 0 := by
  have hYX := mul_fromBlocks_conjTranspose_mul_col hQP T
  refine pinv_eq_iff_isMoorePenroseInverse.mpr (isMoorePenroseInverse_iff.mpr ⟨?_, ?_, ?_, ?_⟩)
  · rw [Matrix.mul_assoc, hYX, fromBlocks_multiply]; simp [mul_self_mul_pinv_mul_self]
  · rw [hYX, fromBlocks_multiply]; simp [← Matrix.mul_assoc]
  · rw [IsHermitian, fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, fromBlocks_conjTranspose]
    exact fromBlocks_inj.mpr ⟨conjTranspose_mul_mul_pinv_mul T Q Q,
      conjTranspose_mul_mul_pinv_mul T P Q, conjTranspose_mul_mul_pinv_mul T Q P,
      conjTranspose_mul_mul_pinv_mul T P P⟩
  · rw [hYX, IsHermitian, fromBlocks_conjTranspose]; simp [(isHermitian_pinv_mul T).eq]

/-- **Row coisometry block pseudoinverse formula**: if `Q * Qᴴ + P * Pᴴ = 1`, then
`(fromBlocks (T * Q) (T * P) 0 0).pinv = fromBlocks (Qᴴ * T.pinv) 0 (Pᴴ * T.pinv) 0`. -/
theorem pinv_fromBlocks_mul_row (hQP : Q * Qᴴ + P * Pᴴ = 1) (T : Matrix r r 𝕜) :
    (fromBlocks (T * Q) (T * P) (0 : Matrix s r 𝕜) 0).pinv =
      fromBlocks (Qᴴ * T.pinv) 0 (Pᴴ * T.pinv) 0 := by
  have hct : fromBlocks (T * Q) (T * P) (0 : Matrix s r 𝕜) 0 =
      (fromBlocks (Qᴴ * Tᴴ) (0 : Matrix r s 𝕜) (Pᴴ * Tᴴ) 0)ᴴ := by simp [fromBlocks_conjTranspose]
  rw [hct, pinv_conjTranspose, pinv_fromBlocks_conjTranspose_mul_col hQP Tᴴ,
    fromBlocks_conjTranspose]; simp [pinv_conjTranspose]

/-- **Two-condition EP characterization of a column partial-isometry block matrix**: when
`Q * Qᴴ + P * Pᴴ = 1`, `fromBlocks (Qᴴ * T) 0 (Pᴴ * T) 0` is EP iff
`Qᴴ * (T * T.pinv) * Q = T.pinv * T` and `(T * T.pinv) * P = 0`. -/
theorem isEP_fromBlocks_conjTranspose_mul_col_iff (hQP : Q * Qᴴ + P * Pᴴ = 1) (T : Matrix r r 𝕜) :
    IsEP (fromBlocks (Qᴴ * T) (0 : Matrix r s 𝕜) (Pᴴ * T) 0) ↔
      Qᴴ * (T * T.pinv) * Q = T.pinv * T ∧ (T * T.pinv) * P = 0 := by
  rw [isEP_iff, pinv_fromBlocks_conjTranspose_mul_col hQP T,
    mul_fromBlocks_conjTranspose_mul_col hQP T, fromBlocks_multiply]
  simp only [Matrix.mul_zero, add_zero, fromBlocks_inj]
  refine ⟨fun ⟨h11, h12, _, h22⟩ ↦ ⟨by simpa only [Matrix.mul_assoc] using h11, ?_⟩,
    fun ⟨hQ, hP⟩ ↦ ?_⟩
  · have h12' : Qᴴ * ((T * T.pinv) * P) = 0 := by simpa only [Matrix.mul_assoc] using h12
    have h22' : Pᴴ * ((T * T.pinv) * P) = 0 := by simpa only [Matrix.mul_assoc] using h22
    calc (T * T.pinv) * P = (Q * Qᴴ + P * Pᴴ) * ((T * T.pinv) * P) := by rw [hQP, Matrix.one_mul]
      _ = Q * (Qᴴ * ((T * T.pinv) * P)) + P * (Pᴴ * ((T * T.pinv) * P)) := by
            rw [Matrix.add_mul, Matrix.mul_assoc Q, Matrix.mul_assoc P]
      _ = 0 := by rw [h12', h22', Matrix.mul_zero, Matrix.mul_zero, add_zero]
  · obtain ⟨_, hPQ⟩ := conjTranspose_mul_pinv_eq_zero_of_mul_pinv_mul_eq_zero hP Q
    exact ⟨by simpa only [Matrix.mul_assoc] using hQ, mul_mul_pinv_mul_eq_zero hP Qᴴ,
      by simpa only [Matrix.mul_assoc] using hPQ, mul_mul_pinv_mul_eq_zero hP Pᴴ⟩

/-- Three-condition formulation of `PaperLib.Matrix.isEP_fromBlocks_conjTranspose_mul_col_iff`
including the redundant condition `Pᴴ * (T * T.pinv) * Q = 0`. -/
theorem isEP_fromBlocks_conjTranspose_mul_col_iff_three
    (hQP : Q * Qᴴ + P * Pᴴ = 1) (T : Matrix r r 𝕜) :
    IsEP (fromBlocks (Qᴴ * T) (0 : Matrix r s 𝕜) (Pᴴ * T) 0) ↔
      Qᴴ * (T * T.pinv) * Q = T.pinv * T ∧ (T * T.pinv) * P = 0 ∧
        Pᴴ * (T * T.pinv) * Q = 0 := by
  rw [isEP_fromBlocks_conjTranspose_mul_col_iff hQP T]
  exact ⟨fun ⟨hQ, hP⟩ ↦ ⟨hQ, hP, (conjTranspose_mul_pinv_eq_zero_of_mul_pinv_mul_eq_zero hP Q).2⟩,
    fun ⟨hQ, hP, _⟩ ↦ ⟨hQ, hP⟩⟩

/-- When `Q * Qᴴ + P * Pᴴ = 1` and `fromBlocks (Qᴴ * T) 0 (Pᴴ * T) 0` is EP, `P * Pᴴ` commutes with
`T * T.pinv`. -/
theorem commute_mul_conjTranspose_mul_pinv_of_isEP_fromBlocks (hQP : Q * Qᴴ + P * Pᴴ = 1)
    {T : Matrix r r 𝕜} (hEP : IsEP (fromBlocks (Qᴴ * T) (0 : Matrix r s 𝕜) (Pᴴ * T) 0)) :
    (P * Pᴴ) * (T * T.pinv) = (T * T.pinv) * (P * Pᴴ) := by
  have hP := ((isEP_fromBlocks_conjTranspose_mul_col_iff hQP T).mp hEP).2
  have hP' := (conjTranspose_mul_pinv_eq_zero_of_mul_pinv_mul_eq_zero hP Q).1
  rw [Matrix.mul_assoc P Pᴴ, hP', Matrix.mul_zero, ← Matrix.mul_assoc (T * T.pinv), hP,
    Matrix.zero_mul]

/-- When `Q * Qᴴ + P * Pᴴ = 1` and `fromBlocks (Qᴴ * T) 0 (Pᴴ * T) 0` is EP, `Q * Qᴴ` commutes with
`T * T.pinv`. -/
theorem commute_coisometry_left_mul_pinv_of_isEP_fromBlocks (hQP : Q * Qᴴ + P * Pᴴ = 1)
    {T : Matrix r r 𝕜} (hEP : IsEP (fromBlocks (Qᴴ * T) (0 : Matrix r s 𝕜) (Pᴴ * T) 0)) :
    (Q * Qᴴ) * (T * T.pinv) = (T * T.pinv) * (Q * Qᴴ) := by
  rw [eq_sub_of_add_eq hQP, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    commute_mul_conjTranspose_mul_pinv_of_isEP_fromBlocks hQP hEP]

/-- When `Q * Qᴴ + P * Pᴴ = 1` and `fromBlocks (Qᴴ * T) 0 (Pᴴ * T) 0` is EP,
`T * T.pinv = Q * (T.pinv * T) * Qᴴ`. -/
theorem mul_pinv_eq_mul_pinv_mul_conjTranspose_of_isEP_fromBlocks (hQP : Q * Qᴴ + P * Pᴴ = 1)
    {T : Matrix r r 𝕜} (hEP : IsEP (fromBlocks (Qᴴ * T) (0 : Matrix r s 𝕜) (Pᴴ * T) 0)) :
    T * T.pinv = Q * (T.pinv * T) * Qᴴ := by
  obtain ⟨hQ, hP⟩ := (isEP_fromBlocks_conjTranspose_mul_col_iff hQP T).mp hEP
  have hP' := (conjTranspose_mul_pinv_eq_zero_of_mul_pinv_mul_eq_zero hP Q).1
  calc T * T.pinv = (Q * Qᴴ + P * Pᴴ) * (T * T.pinv) * (Q * Qᴴ + P * Pᴴ) := by
          rw [hQP, Matrix.one_mul, Matrix.mul_one]
    _ = (Q * Qᴴ * (T * T.pinv) + P * (Pᴴ * (T * T.pinv))) * (Q * Qᴴ + P * Pᴴ) := by
          rw [Matrix.add_mul, Matrix.mul_assoc P]
    _ = Q * (Qᴴ * (T * T.pinv) * Q) * Qᴴ + Q * Qᴴ * ((T * T.pinv) * P) * Pᴴ := by
          rw [hP', Matrix.mul_zero, add_zero, Matrix.mul_add]; simp only [Matrix.mul_assoc]
    _ = Q * (T.pinv * T) * Qᴴ := by rw [hQ, hP, Matrix.mul_zero, Matrix.zero_mul, add_zero]
end CoisometryBlockPinv

/-! ### 2. Hartwig–Spindelböck decomposition and universal singular-value existence -/

section HartwigAuxBlocks
variable {𝕜 r s : Type*} [RCLike 𝕜] [Fintype r] [DecidableEq r]

/-- Un-conjugated Hartwig–Spindelböck block `fromBlocks (diagonal σ * Q) (diagonal σ * P) 0 0`. -/
@[expose] def hartwigBlock (σ : r → ℝ) (Q : Matrix r r 𝕜) (P : Matrix r s 𝕜) :
    Matrix (r ⊕ s) (r ⊕ s) 𝕜 :=
  fromBlocks (diagonal (fun i ↦ (σ i : 𝕜)) * Q) (diagonal (fun i ↦ (σ i : 𝕜)) * P) 0 0

/-- Definitional unfolding of `PaperLib.Matrix.hartwigBlock`. -/
theorem hartwigBlock_def (σ : r → ℝ) (Q : Matrix r r 𝕜) (P : Matrix r s 𝕜) :
    hartwigBlock σ Q P =
      fromBlocks (diagonal (fun i ↦ (σ i : 𝕜)) * Q) (diagonal (fun i ↦ (σ i : 𝕜)) * P) 0 0 := rfl

/-- Auxiliary `r × r` Hartwig–Spindelböck matrix $\hat{Q} = Q (\Sigma Q)^d$. -/
@[expose] noncomputable def hartwigHatQ (σ : r → ℝ) (Q : Matrix r r 𝕜) : Matrix r r 𝕜 :=
  Q * drazinInverse (diagonal (fun i ↦ (σ i : 𝕜)) * Q)

/-- Definitional unfolding of `PaperLib.Matrix.hartwigHatQ`. -/
theorem hartwigHatQ_def (σ : r → ℝ) (Q : Matrix r r 𝕜) :
    hartwigHatQ σ Q = Q * drazinInverse (diagonal (fun i ↦ (σ i : 𝕜)) * Q) := rfl

/-- Auxiliary `r × r` Hartwig–Spindelböck Hermitian projector $\Delta = \hat{Q} \hat{Q}^\dagger$. -/
@[expose] noncomputable def hartwigDelta (σ : r → ℝ) (Q : Matrix r r 𝕜) : Matrix r r 𝕜 :=
  hartwigHatQ σ Q * (hartwigHatQ σ Q).pinv

/-- Definitional unfolding of `PaperLib.Matrix.hartwigDelta`. -/
theorem hartwigDelta_def (σ : r → ℝ) (Q : Matrix r r 𝕜) :
    hartwigDelta σ Q = hartwigHatQ σ Q * (hartwigHatQ σ Q).pinv := rfl

/-- `PaperLib.Matrix.hartwigDelta σ Q` is Hermitian. -/
@[simp] theorem isHermitian_hartwigDelta (σ : r → ℝ) (Q : Matrix r r 𝕜) :
    (hartwigDelta σ Q).IsHermitian := isHermitian_mul_pinv (hartwigHatQ σ Q)

/-- If `hartwigDelta σ Q * P = 0`, then `Pᴴ * hartwigDelta σ Q = 0` and
`Pᴴ * hartwigDelta σ Q * Q = 0`. -/
theorem conjTranspose_mul_hartwigDelta_eq_zero {σ : r → ℝ} {Q : Matrix r r 𝕜} {P : Matrix r s 𝕜}
    (hP : hartwigDelta σ Q * P = 0) :
    Pᴴ * hartwigDelta σ Q = 0 ∧ Pᴴ * hartwigDelta σ Q * Q = 0 :=
  conjTranspose_mul_pinv_eq_zero_of_mul_pinv_mul_eq_zero hP Q

/-- Auxiliary `r × r` Hartwig–Spindelböck matrix $\tilde{Q} = Q (\Sigma Q)^{\dagger\circ}$. -/
@[expose] noncomputable def hartwigTildeQ (σ : r → ℝ) (Q : Matrix r r 𝕜) : Matrix r r 𝕜 :=
  Q * coreEPInverse (diagonal (fun i ↦ (σ i : 𝕜)) * Q)

/-- Definitional unfolding of `PaperLib.Matrix.hartwigTildeQ`. -/
theorem hartwigTildeQ_def (σ : r → ℝ) (Q : Matrix r r 𝕜) :
    hartwigTildeQ σ Q = Q * coreEPInverse (diagonal (fun i ↦ (σ i : 𝕜)) * Q) := rfl

private lemma mul_diagonal_inv_mul_diagonal {u v : Type*} {σ : r → ℝ}
    (hdet : IsUnit (diagonal fun i ↦ (σ i : 𝕜)).det) (X : Matrix u r 𝕜) (Y : Matrix r v 𝕜) :
    X * (diagonal fun i ↦ (σ i : 𝕜))⁻¹ * (diagonal (fun i ↦ (σ i : 𝕜)) * Y) = X * Y := by
  calc X * (diagonal fun i ↦ (σ i : 𝕜))⁻¹ * (diagonal (fun i ↦ (σ i : 𝕜)) * Y)
      = X * ((diagonal fun i ↦ (σ i : 𝕜))⁻¹ * diagonal fun i ↦ (σ i : 𝕜)) * Y := by
          simp only [Matrix.mul_assoc]
    _ = X * Y := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
end HartwigAuxBlocks

section HartwigSpindelbockPredicate
variable {𝕜 n r s : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
  [Fintype r] [DecidableEq r] [Fintype s]

/-- `IsHartwigSpindelbock A e U σ Q P` states that `A` decomposes along `e : r ⊕ s ≃ n` and
`U : unitaryGroup n 𝕜` as `unitaryReindexStarAlgEquiv e U (hartwigBlock σ Q P)` with `0 < σ i` and
`Q * Qᴴ + P * Pᴴ = 1`. -/
def IsHartwigSpindelbock (A : Matrix n n 𝕜) (e : r ⊕ s ≃ n) (U : unitaryGroup n 𝕜)
    (σ : r → ℝ) (Q : Matrix r r 𝕜) (P : Matrix r s 𝕜) : Prop :=
  (∀ i, 0 < σ i) ∧ Q * Qᴴ + P * Pᴴ = 1 ∧ A = unitaryReindexStarAlgEquiv e U (hartwigBlock σ Q P)

/-- Definitional unfolding of `PaperLib.Matrix.IsHartwigSpindelbock`. -/
theorem isHartwigSpindelbock_def (A : Matrix n n 𝕜) (e : r ⊕ s ≃ n) (U : unitaryGroup n 𝕜)
    (σ : r → ℝ) (Q : Matrix r r 𝕜) (P : Matrix r s 𝕜) :
    IsHartwigSpindelbock A e U σ Q P ↔ (∀ i, 0 < σ i) ∧ Q * Qᴴ + P * Pᴴ = 1 ∧
      A = unitaryReindexStarAlgEquiv e U (hartwigBlock σ Q P) := Iff.rfl

variable {A : Matrix n n 𝕜} {e : r ⊕ s ≃ n} {U : unitaryGroup n 𝕜}
  {σ : r → ℝ} {Q : Matrix r r 𝕜} {P : Matrix r s 𝕜}

/-- Equational characterization of `PaperLib.Matrix.IsHartwigSpindelbock`. -/
@[grind =] theorem isHartwigSpindelbock_iff :
    IsHartwigSpindelbock A e U σ Q P ↔ (∀ i, 0 < σ i) ∧ Q * Qᴴ + P * Pᴴ = 1 ∧
      A = unitaryReindexStarAlgEquiv e U (hartwigBlock σ Q P) := Iff.rfl

/-- Positivity `0 < σ i` of the diagonal entries in a Hartwig–Spindelböck decomposition. -/
theorem IsHartwigSpindelbock.sigma_pos (h : IsHartwigSpindelbock A e U σ Q P) (i : r) : 0 < σ i :=
  h.1 i

/-- Coisometry identity `Q * Qᴴ + P * Pᴴ = 1` in a Hartwig–Spindelböck decomposition. -/
theorem IsHartwigSpindelbock.row_coisometry (h : IsHartwigSpindelbock A e U σ Q P) :
    Q * Qᴴ + P * Pᴴ = 1 := h.2.1

/-- `StarAlgEquiv` factorization `A = unitaryReindexStarAlgEquiv e U (hartwigBlock σ Q P)`. -/
theorem IsHartwigSpindelbock.eq_unitaryReindex (h : IsHartwigSpindelbock A e U σ Q P) :
    A = unitaryReindexStarAlgEquiv e U (hartwigBlock σ Q P) := h.2.2

/-- Explicit matrix factorization `A = U * (hartwigBlock σ Q P).submatrix e.symm e.symm * Uᴴ`. -/
theorem IsHartwigSpindelbock.eq_mul_submatrix (h : IsHartwigSpindelbock A e U σ Q P) :
    A = (U : Matrix n n 𝕜) * (hartwigBlock σ Q P).submatrix e.symm e.symm *
      (U : Matrix n n 𝕜)ᴴ := by
  rw [← unitaryReindexStarAlgEquiv_apply]; exact h.2.2

/-- In any Hartwig–Spindelböck decomposition, `diagonal (fun i ↦ (σ i : 𝕜))` is a unit. -/
theorem IsHartwigSpindelbock.isUnit_diagonal (h : IsHartwigSpindelbock A e U σ Q P) :
    IsUnit (diagonal fun i ↦ (σ i : 𝕜)) := by
  rw [isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ RCLike.ofReal_ne_zero.mpr (h.sigma_pos i).ne'
end HartwigSpindelbockPredicate

section HartwigSpindelbockExistence
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma singularValues_toEuclideanLin_submatrix {m : Type*} [Fintype m] [DecidableEq m]
    (e : m ≃ n) (A : Matrix n n 𝕜) :
    (toEuclideanLin (A.submatrix e e)).singularValues = (toEuclideanLin A).singularValues := by
  let L : EuclideanSpace 𝕜 m ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 n :=
    { toFun := fun x ↦ WithLp.toLp 2 (x.ofLp ∘ e.symm)
      invFun := fun y ↦ WithLp.toLp 2 (y.ofLp ∘ e)
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl
      left_inv := fun x ↦ by ext i; simp
      right_inv := fun y ↦ by ext j; simp
      norm_map' := fun x ↦ by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        exact congrArg Real.sqrt (e.symm.sum_comp (fun i : m ↦ ‖x.ofLp i‖ ^ 2)) }
  have hcomp : toEuclideanLin (A.submatrix e e) =
      (L.symm : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 m) ∘ₗ
        toEuclideanLin A ∘ₗ (L : EuclideanSpace 𝕜 m →ₗ[𝕜] EuclideanSpace 𝕜 n) := by
    ext x i; change ∑ k : m, A (e i) (e k) * x.ofLp k = ∑ j : n, A (e i) j * x.ofLp (e.symm j)
    simpa only [Equiv.symm_apply_apply] using e.sum_comp fun j : n ↦ A (e i) j * x.ofLp (e.symm j)
  rw [hcomp, LinearMap.singularValues_linearIsometryEquiv_comp,
    LinearMap.singularValues_comp_linearIsometryEquiv]

private lemma finrank_range_toEuclideanLin (A : Matrix n n 𝕜) :
    Module.finrank 𝕜 (LinearMap.range (toEuclideanLin A)) = A.rank := by
  let L := (EuclideanSpace.equiv n 𝕜).toLinearEquiv
  have hrange : LinearMap.range (toEuclideanLin A) =
      (LinearMap.range A.mulVecLin).map L.symm.toLinearMap := by
    ext y; simp only [LinearMap.mem_range, Submodule.mem_map, mulVecLin_apply]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨A *ᵥ L x, ⟨L x, rfl⟩, hx ▸ rfl⟩,
      fun ⟨_, ⟨x, rfl⟩, hy⟩ ↦ ⟨L.symm x, hy ▸ rfl⟩⟩
  rw [hrange, LinearEquiv.finrank_map_eq L.symm, Matrix.rank]

private lemma exists_isHartwigSpindelbock_aux {m r s : ℕ} (A : Matrix n n 𝕜)
    (e₀ : Fin m ≃ n) (hcard : r + s = m)
    (hfr : Module.finrank 𝕜 (LinearMap.range (toEuclideanLin A)) = r) :
    ∃ (e : Fin r ⊕ Fin s ≃ n) (U : unitaryGroup n 𝕜)
      (σ : Fin r → ℝ) (Q : Matrix (Fin r) (Fin r) 𝕜) (P : Matrix (Fin r) (Fin s) 𝕜),
      IsHartwigSpindelbock A e U σ Q P ∧ Antitone σ ∧
        ∀ i : Fin r, σ i = (toEuclideanLin A).singularValues i := by
  let A₀ : Matrix (Fin m) (Fin m) 𝕜 := A.submatrix e₀ e₀
  have hsv : (toEuclideanLin A₀).singularValues = (toEuclideanLin A).singularValues :=
    singularValues_toEuclideanLin_submatrix e₀ A
  obtain ⟨U₀, V₀, hA₀⟩ := exists_unitary_mul_diagonal_mul_unitary A₀
  let es : Fin r ⊕ Fin s ≃ Fin m := finSumFinEquiv.trans (finCongr hcard)
  let σ : Fin r → ℝ := fun i ↦ (toEuclideanLin A).singularValues i
  have hσ_pos : ∀ i : Fin r, 0 < σ i := fun i ↦
    (LinearMap.singularValues_pos_iff_lt_finrank_range _).mpr (hfr ▸ i.isLt)
  let W₀ : unitaryGroup (Fin m) 𝕜 := V₀ * U₀
  let W₀_mat : Matrix (Fin m) (Fin m) 𝕜 := W₀
  let W : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) 𝕜 := W₀_mat.submatrix es es
  have hWW : W * Wᴴ = 1 := by
    dsimp only [W]; rw [conjTranspose_submatrix, submatrix_mul_equiv,
      unitary_mul_conjTranspose_self W₀, submatrix_one_equiv]
  have hQP : W.toBlocks₁₁ * W.toBlocks₁₁ᴴ + W.toBlocks₁₂ * W.toBlocks₁₂ᴴ = 1 := by
    have h1 : (W * Wᴴ).toBlocks₁₁ = 1 := by rw [hWW, toBlocks₁₁_one]
    rw [← fromBlocks_toBlocks W, fromBlocks_conjTranspose, fromBlocks_multiply] at h1; exact h1
  let U₀_mat : Matrix (Fin m) (Fin m) 𝕜 := U₀
  let U : unitaryGroup n 𝕜 :=
    ⟨U₀_mat.submatrix e₀.symm e₀.symm, submatrix_equiv_mem_unitary.mpr U₀.2⟩
  let D₀ : Matrix (Fin m) (Fin m) 𝕜 :=
    diagonal fun k : Fin m ↦ ((toEuclideanLin A₀).singularValues k : 𝕜)
  refine ⟨es.trans e₀, U, σ, W.toBlocks₁₁, W.toBlocks₁₂, ⟨hσ_pos, hQP, ?_⟩,
    fun _ _ hij ↦ (toEuclideanLin A).singularValues_antitone hij, fun _ ↦ rfl⟩
  have hD : D₀.submatrix es es = fromBlocks (diagonal fun i ↦ (σ i : 𝕜)) 0 0 0 := by
    ext x y; simp only [D₀, hsv, submatrix_apply, diagonal_apply, es.injective.eq_iff]
    rcases x with i | i <;> rcases y with j | j
    · simp [es, diagonal_apply, σ]
    · simp
    · simp
    · rcases eq_or_ne i j with rfl | hij
      · have h0 : (toEuclideanLin A).singularValues (r + i) = 0 :=
          (LinearMap.singularValues_eq_zero_iff_le_finrank_range _).mpr (hfr ▸ Nat.le_add_right _ _)
        simp [es, h0]
      · simp [hij]
  have hHB : hartwigBlock σ W.toBlocks₁₁ W.toBlocks₁₂ = (D₀ * W₀_mat).submatrix es es := by
    rw [← submatrix_mul_equiv D₀ W₀_mat es es es, hD]
    change _ = fromBlocks (diagonal fun i ↦ (σ i : 𝕜)) 0 0 0 * W
    rw [← fromBlocks_toBlocks W, fromBlocks_multiply]; simp [hartwigBlock_def]
  have hDWU : U₀_mat * (D₀ * W₀_mat) * U₀_matᴴ = A₀ := by
    calc U₀_mat * (D₀ * ((V₀ : Matrix (Fin m) (Fin m) 𝕜) * U₀_mat)) * U₀_matᴴ
        = U₀_mat * D₀ * (V₀ : Matrix (Fin m) (Fin m) 𝕜) * (U₀_mat * U₀_matᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = A₀ := by rw [unitary_mul_conjTranspose_self U₀, Matrix.mul_one, ← hA₀]
  rw [unitaryReindexStarAlgEquiv_apply, hHB]
  have hsub : ((D₀ * W₀_mat).submatrix es es).submatrix (es.trans e₀).symm (es.trans e₀).symm =
      (D₀ * W₀_mat).submatrix e₀.symm e₀.symm := by ext x y; simp
  rw [hsub]; symm; dsimp only [U]
  rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, hDWU]; ext x y; simp [A₀]

/-- **Universal existence and singular-value identification of the Hartwig–Spindelböck
decomposition**: every `A : Matrix n n 𝕜` admits a Hartwig–Spindelböck decomposition of rank
parameter `A.rank` whose diagonal entries equal the positive singular values of `A`. -/
theorem exists_isHartwigSpindelbock_singularValues (A : Matrix n n 𝕜) :
    ∃ (e : Fin A.rank ⊕ Fin (Fintype.card n - A.rank) ≃ n) (U : unitaryGroup n 𝕜)
      (σ : Fin A.rank → ℝ) (Q : Matrix (Fin A.rank) (Fin A.rank) 𝕜)
      (P : Matrix (Fin A.rank) (Fin (Fintype.card n - A.rank)) 𝕜),
      IsHartwigSpindelbock A e U σ Q P ∧ Antitone σ ∧
        ∀ i : Fin A.rank, σ i = (toEuclideanLin A).singularValues i :=
  exists_isHartwigSpindelbock_aux A (Fintype.equivFin n).symm
    (Nat.add_sub_of_le A.rank_le_card_height) (finrank_range_toEuclideanLin A)

/-- **Hartwig–Spindelböck decomposition theorem**: every square matrix `A : Matrix n n 𝕜` over an
`RCLike` field `𝕜` admits a Hartwig–Spindelböck decomposition of rank parameter `A.rank`. -/
theorem exists_isHartwigSpindelbock (A : Matrix n n 𝕜) :
    ∃ (e : Fin A.rank ⊕ Fin (Fintype.card n - A.rank) ≃ n) (U : unitaryGroup n 𝕜)
      (σ : Fin A.rank → ℝ) (Q : Matrix (Fin A.rank) (Fin A.rank) 𝕜)
      (P : Matrix (Fin A.rank) (Fin (Fintype.card n - A.rank)) 𝕜),
      IsHartwigSpindelbock A e U σ Q P := by
  obtain ⟨e, U, σ, Q, P, h, _, _⟩ := exists_isHartwigSpindelbock_singularValues A
  exact ⟨e, U, σ, Q, P, h⟩

/-- In any Hartwig–Spindelböck decomposition of `A`, `A * Aᴴ` diagonalizes in the same unitary
block coordinates as `fromBlocks (diagonal (σ ^ 2)) 0 0 0`. -/
theorem IsHartwigSpindelbock.mul_conjTranspose_eq {r s : Type*} [Fintype r] [DecidableEq r]
    [Fintype s] {A : Matrix n n 𝕜} {e : r ⊕ s ≃ n} {U : unitaryGroup n 𝕜}
    {σ : r → ℝ} {Q : Matrix r r 𝕜} {P : Matrix r s 𝕜} (h : IsHartwigSpindelbock A e U σ Q P) :
    A * Aᴴ =
      unitaryReindexStarAlgEquiv e U (fromBlocks (diagonal fun i ↦ ((σ i : 𝕜) ^ 2)) 0 0 0) := by
  rw [h.eq_unitaryReindex, ← map_conjTranspose_starAlgEquiv, ← map_mul]; congr 1
  have hdiagH : (diagonal fun i ↦ (σ i : 𝕜))ᴴ = diagonal fun i ↦ (σ i : 𝕜) := by
    rw [diagonal_conjTranspose]; congr 1; ext i; simp
  rw [hartwigBlock_def, fromBlocks_conjTranspose, conjTranspose_mul, conjTranspose_mul, hdiagH,
    conjTranspose_zero, fromBlocks_multiply, mul_coisometry_add_mul h.row_coisometry]
  simp [diagonal_mul_diagonal, sq]

private lemma hartwigBlock_mul_pinv {r s : Type*} [Fintype r] [DecidableEq r]
    [Fintype s] {σ : r → ℝ} {Q : Matrix r r 𝕜} {P : Matrix r s 𝕜}
    (hσ : IsUnit (diagonal fun i ↦ (σ i : 𝕜))) (hQP : Q * Qᴴ + P * Pᴴ = 1) :
    hartwigBlock σ Q P * (hartwigBlock σ Q P).pinv = fromBlocks 1 0 0 0 := by
  have hdet : IsUnit (diagonal fun i ↦ (σ i : 𝕜)).det := (isUnit_iff_isUnit_det _).mp hσ
  rw [hartwigBlock_def, pinv_fromBlocks_mul_row hQP, IsUnit.pinv_eq_inv hσ, fromBlocks_multiply,
    mul_coisometry_add_mul hQP, Matrix.mul_nonsing_inv _ hdet]; simp

/-- In any Hartwig–Spindelböck decomposition `IsHartwigSpindelbock A e U σ Q P`,
`A.rank = Fintype.card r`. -/
theorem IsHartwigSpindelbock.rank_eq_card {r s : Type*} [Fintype r] [DecidableEq r]
    [Fintype s] {A : Matrix n n 𝕜} {e : r ⊕ s ≃ n} {U : unitaryGroup n 𝕜}
    {σ : r → ℝ} {Q : Matrix r r 𝕜} {P : Matrix r s 𝕜}
    (h : IsHartwigSpindelbock A e U σ Q P) : A.rank = Fintype.card r := by
  classical
  have hU : IsUnit (U : Matrix n n 𝕜).det := UnitaryGroup.det_isUnit U
  have hUH : IsUnit (U : Matrix n n 𝕜)ᴴ.det := by rw [det_conjTranspose]; exact hU.star
  rw [h.eq_mul_submatrix, rank_mul_eq_left_of_isUnit_det _ _ hUH,
    rank_mul_eq_right_of_isUnit_det _ _ hU, rank_submatrix (hartwigBlock σ Q P) e.symm e.symm,
    ← (isReflexiveInverse_pinv (hartwigBlock σ Q P)).isInnerInverse.rank_mul_left,
    hartwigBlock_mul_pinv h.isUnit_diagonal h.row_coisometry,
    ← diagonal_one, ← diagonal_zero, fromBlocks_diagonal, rank_diagonal]
  exact Fintype.card_congr
    { toFun := fun z ↦ match z with | ⟨Sum.inl i, _⟩ => i | ⟨Sum.inr _, hx⟩ => (hx rfl).elim
      invFun := fun i ↦ ⟨Sum.inl i, one_ne_zero⟩
      left_inv := fun z ↦ match z with | ⟨Sum.inl _, _⟩ => rfl | ⟨Sum.inr _, hx⟩ => (hx rfl).elim
      right_inv := fun _ ↦ rfl }

private lemma singularValues_mul_conjTranspose_fin {m : ℕ} (B : Matrix (Fin m) (Fin m) 𝕜)
    (i : Fin m) :
    (toEuclideanLin (B * Bᴴ)).singularValues i = ((toEuclideanLin B).singularValues i) ^ 2 := by
  obtain ⟨U₀, V₀, hB⟩ := exists_unitary_mul_diagonal_mul_unitary B
  let s : Fin m → ℝ := fun k ↦ (toEuclideanLin B).singularValues k
  have hD : (diagonal fun k : Fin m ↦ (s k : 𝕜))ᴴ = diagonal fun k ↦ (s k : 𝕜) := by
    rw [diagonal_conjTranspose]; congr 1; ext a; simp
  have hBB : B * Bᴴ = (U₀ : Matrix (Fin m) (Fin m) 𝕜) * diagonal (fun k ↦ ((s k ^ 2 : ℝ) : 𝕜)) *
      ((star U₀ : unitaryGroup (Fin m) 𝕜) : Matrix (Fin m) (Fin m) 𝕜) := by
    calc B * Bᴴ = (U₀ : Matrix (Fin m) (Fin m) 𝕜) * diagonal (fun k ↦ (s k : 𝕜)) *
            ((V₀ : Matrix (Fin m) (Fin m) 𝕜) * (V₀ : Matrix (Fin m) (Fin m) 𝕜)ᴴ) *
            (diagonal fun k : Fin m ↦ (s k : 𝕜))ᴴ * (U₀ : Matrix (Fin m) (Fin m) 𝕜)ᴴ := by
            conv_lhs => rw [hB]
            simp only [s, conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by
            rw [hD, unitary_mul_conjTranspose_self V₀, Matrix.mul_one, Unitary.coe_star,
              star_eq_conjTranspose]; simp [Matrix.mul_assoc, diagonal_mul_diagonal, sq]
  exact singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary (B * Bᴴ)
    (fun k ↦ s k ^ 2) (fun _ ↦ sq_nonneg _)
    (fun _ _ hab ↦ pow_le_pow_left₀ ((toEuclideanLin B).singularValues_nonneg _)
      ((toEuclideanLin B).singularValues_antitone hab) 2) U₀ (star U₀) hBB i

/-- In any Hartwig–Spindelböck decomposition `IsHartwigSpindelbock A e U σ Q P`, there exists a
bijection `π : Fin (Fintype.card r) ≃ r` ordering `σ ∘ π` nonincreasingly so that `σ (π i)` equals
`(toEuclideanLin A).singularValues i`. -/
theorem IsHartwigSpindelbock.exists_equiv_singularValues_eq {r s : Type*} [Fintype r]
    [DecidableEq r] [Fintype s] {A : Matrix n n 𝕜} {e : r ⊕ s ≃ n}
    {U : unitaryGroup n 𝕜} {σ : r → ℝ} {Q : Matrix r r 𝕜} {P : Matrix r s 𝕜}
    (h : IsHartwigSpindelbock A e U σ Q P) :
    ∃ π : Fin (Fintype.card r) ≃ r, Antitone (σ ∘ π) ∧
      ∀ i : Fin (Fintype.card r), (toEuclideanLin A).singularValues i = σ (π i) := by
  let er : Fin (Fintype.card r) ≃ r := (Fintype.equivFin r).symm
  let π : Fin (Fintype.card r) ≃ r := (Tuple.sortDesc (σ ∘ er)).trans er
  have hanti : Antitone (σ ∘ π) := Tuple.antitone_sortDesc (σ ∘ er)
  refine ⟨π, hanti, fun i ↦ ?_⟩
  let es : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  have hcard : Fintype.card r + Fintype.card s = Fintype.card n := by
    rw [← Fintype.card_sum, Fintype.card_congr e]
  let eqv_sum : Fin (Fintype.card r) ⊕ Fin (Fintype.card s) ≃ Fin (Fintype.card n) :=
    finSumFinEquiv.trans (finCongr hcard)
  let e_fin : Fin (Fintype.card n) ≃ n := eqv_sum.symm.trans ((Equiv.sumCongr π es).trans e)
  let A₀ : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) 𝕜 := A.submatrix e_fin e_fin
  let d : Fin (Fintype.card n) → ℝ :=
    Sum.elim (fun k : Fin (Fintype.card r) ↦ σ (π k) ^ 2) (fun _ : Fin (Fintype.card s) ↦ 0) ∘
      eqv_sum.symm
  have hd_nonneg : ∀ k, 0 ≤ d k := fun k ↦ by
    rcases hxk : eqv_sum.symm k with a | b <;> simp [d, hxk, sq_nonneg]
  have hd_anti : Antitone d := fun a b hab ↦ by
    obtain ⟨xa, rfl⟩ := eqv_sum.surjective a; obtain ⟨xb, rfl⟩ := eqv_sum.surjective b
    simp only [d, Function.comp_apply, Equiv.symm_apply_apply]
    rcases xa with ia | ja <;> rcases xb with ib | jb
    · simp only [eqv_sum, Equiv.trans_apply, finCongr_apply, Fin.le_def, Fin.val_cast,
        finSumFinEquiv_apply_left, Fin.val_castAdd] at hab
      exact pow_le_pow_left₀ (h.sigma_pos _).le (hanti hab) 2
    · exact sq_nonneg _
    · simp only [eqv_sum, Equiv.trans_apply, finCongr_apply, Fin.le_def, Fin.val_cast,
        finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, Fin.val_natAdd,
        Fin.val_castAdd] at hab; omega
    · exact le_rfl
  let U₀ : unitaryGroup (Fin (Fintype.card n)) 𝕜 :=
    ⟨(U : Matrix n n 𝕜).submatrix e_fin e_fin, submatrix_equiv_mem_unitary.mpr U.2⟩
  have hAA₀ : A₀ * A₀ᴴ = (U₀ : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) 𝕜) *
      diagonal (fun k ↦ (d k : 𝕜)) * ((star U₀ : unitaryGroup (Fin (Fintype.card n)) 𝕜) :
        Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) 𝕜) := by
    have hsub : A₀ * A₀ᴴ = (A * Aᴴ).submatrix e_fin e_fin := by
      dsimp only [A₀]; rw [conjTranspose_submatrix, submatrix_mul_equiv]
    rw [hsub, h.mul_conjTranspose_eq, unitaryReindexStarAlgEquiv_apply, Unitary.coe_star,
      star_eq_conjTranspose]
    set M_diag : Matrix (r ⊕ s) (r ⊕ s) 𝕜 := fromBlocks (diagonal fun j ↦ ((σ j : 𝕜) ^ 2)) 0 0 0
    have hmid : (M_diag.submatrix e.symm e.symm).submatrix e_fin e_fin =
        diagonal fun k ↦ (d k : 𝕜) := by
      ext a b; obtain ⟨xa, rfl⟩ := eqv_sum.surjective a; obtain ⟨xb, rfl⟩ := eqv_sum.surjective b
      simp only [M_diag, submatrix_apply, e_fin, Equiv.trans_apply, Equiv.symm_apply_apply,
        diagonal_apply, eqv_sum.injective.eq_iff, d, Function.comp_apply]
      rcases xa with ia | ja <;> rcases xb with ib | jb
      · simp only [Equiv.sumCongr_apply, Sum.map_inl, fromBlocks_apply₁₁, diagonal_apply,
          π.apply_eq_iff_eq, Sum.inl.injEq, Sum.elim_inl, RCLike.ofReal_pow]
      · simp
      · simp
      · simp
    dsimp only [U₀]; symm
    rw [← hmid, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]
  let idx : Fin (Fintype.card n) := eqv_sum (Sum.inl i)
  have hsq := (singularValues_mul_conjTranspose_fin A₀ idx).symm.trans
    (singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary (A₀ * A₀ᴴ) d
      hd_nonneg hd_anti U₀ (star U₀) hAA₀ idx)
  have hidx_val : (idx : ℕ) = i := by simp [idx, eqv_sum]
  have hd_idx : d idx = σ (π i) ^ 2 := by simp [d, idx]
  rw [hidx_val, singularValues_toEuclideanLin_submatrix e_fin A, hd_idx] at hsq
  exact (sq_eq_sq₀ ((toEuclideanLin A).singularValues_nonneg i) (h.sigma_pos (π i)).le).mp hsq
end HartwigSpindelbockExistence

/-! ### 3. Hartwig–Spindelböck block formulas and Core–EP / CMP-EP criteria -/

section HartwigSpindelbockFormulas
variable {𝕜 n r s : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
  [Fintype r] [DecidableEq r] [Fintype s]
  {A : Matrix n n 𝕜} {e : r ⊕ s ≃ n} {U : unitaryGroup n 𝕜}
  {σ : r → ℝ} {Q : Matrix r r 𝕜} {P : Matrix r s 𝕜}

private lemma hartwigBlock_pinv_eq
    (hσ : IsUnit (diagonal fun i ↦ (σ i : 𝕜))) (hQP : Q * Qᴴ + P * Pᴴ = 1) :
    (hartwigBlock σ Q P).pinv = fromBlocks (Qᴴ * (diagonal fun i ↦ (σ i : 𝕜))⁻¹) 0
      (Pᴴ * (diagonal fun i ↦ (σ i : 𝕜))⁻¹) 0 := by
  rw [hartwigBlock_def, pinv_fromBlocks_mul_row hQP, IsUnit.pinv_eq_inv hσ]

private lemma hartwigBlock_pinv_mul
    (hσ : IsUnit (diagonal fun i ↦ (σ i : 𝕜))) (hQP : Q * Qᴴ + P * Pᴴ = 1) :
    (hartwigBlock σ Q P).pinv * hartwigBlock σ Q P =
      fromBlocks (Qᴴ * Q) (Qᴴ * P) (Pᴴ * Q) (Pᴴ * P) := by
  have hdet : IsUnit (diagonal fun i ↦ (σ i : 𝕜)).det := (isUnit_iff_isUnit_det _).mp hσ
  rw [hartwigBlock_pinv_eq hσ hQP, hartwigBlock_def, fromBlocks_multiply]
  simp [mul_diagonal_inv_mul_diagonal hdet]

/-- **Hartwig–Spindelböck block formula for `A.pinv`**. -/
theorem IsHartwigSpindelbock.pinv_eq (h : IsHartwigSpindelbock A e U σ Q P) :
    A.pinv = unitaryReindexStarAlgEquiv e U (fromBlocks (Qᴴ * (diagonal fun i ↦ (σ i : 𝕜))⁻¹) 0
      (Pᴴ * (diagonal fun i ↦ (σ i : 𝕜))⁻¹) 0) := by
  rw [h.eq_unitaryReindex, ← map_pinv_starAlgEquiv,
    hartwigBlock_pinv_eq h.isUnit_diagonal h.row_coisometry]

/-- **Hartwig–Spindelböck block formula for `drazinInverse A`**. -/
theorem IsHartwigSpindelbock.drazinInverse_eq (h : IsHartwigSpindelbock A e U σ Q P) :
    drazinInverse A = unitaryReindexStarAlgEquiv e U
      (fromBlocks (drazinInverse (diagonal (fun i ↦ (σ i : 𝕜)) * Q))
        (drazinInverse (diagonal (fun i ↦ (σ i : 𝕜)) * Q) ^ 2 *
          (diagonal (fun i ↦ (σ i : 𝕜)) * P)) 0 0) := by
  classical
  rw [h.eq_unitaryReindex, ← map_drazinInverse_starAlgEquiv, hartwigBlock_def,
    drazinInverse_fromBlocks_zero_bottom]

/-- **Hartwig–Spindelböck block formula for `corePart A`**. -/
theorem IsHartwigSpindelbock.corePart_eq (h : IsHartwigSpindelbock A e U σ Q P) :
    corePart A = unitaryReindexStarAlgEquiv e U (fromBlocks
      (diagonal (fun i ↦ (σ i : 𝕜)) * hartwigHatQ σ Q * (diagonal (fun i ↦ (σ i : 𝕜)) * Q))
      (diagonal (fun i ↦ (σ i : 𝕜)) * hartwigHatQ σ Q * (diagonal (fun i ↦ (σ i : 𝕜)) * P))
      0 0) := by
  classical
  rw [h.eq_unitaryReindex, ← map_corePart_starAlgEquiv, corePart_def]; congr 1
  rw [hartwigBlock_def, drazinInverse_fromBlocks_zero_bottom, fromBlocks_multiply,
    fromBlocks_multiply]; simp [hartwigHatQ_def, Matrix.mul_assoc]

/-- **Hartwig–Spindelböck block formula for `dmpInverse A`**. -/
theorem IsHartwigSpindelbock.dmpInverse_eq (h : IsHartwigSpindelbock A e U σ Q P) :
    dmpInverse A = unitaryReindexStarAlgEquiv e U
      (fromBlocks (drazinInverse (diagonal (fun i ↦ (σ i : 𝕜)) * Q)) 0 0 0) := by
  classical
  rw [h.eq_unitaryReindex, ← map_dmpInverse_starAlgEquiv, dmpInverse_def]; congr 1
  rw [Matrix.mul_assoc, hartwigBlock_mul_pinv h.isUnit_diagonal h.row_coisometry, hartwigBlock_def,
    drazinInverse_fromBlocks_zero_bottom, fromBlocks_multiply]; simp

/-- **Hartwig–Spindelböck block formula for `(dmpInverse A).pinv`**. -/
theorem IsHartwigSpindelbock.pinv_dmpInverse_eq (h : IsHartwigSpindelbock A e U σ Q P) :
    (dmpInverse A).pinv = unitaryReindexStarAlgEquiv e U
      (fromBlocks (drazinInverse (diagonal (fun i ↦ (σ i : 𝕜)) * Q)).pinv 0 0 0) := by
  rw [h.dmpInverse_eq, ← map_pinv_starAlgEquiv, pinv_fromBlocks_zero_diag]

/-- **Hartwig–Spindelböck block formula for `mpdInverse A`**. -/
theorem IsHartwigSpindelbock.mpdInverse_eq (h : IsHartwigSpindelbock A e U σ Q P) :
    mpdInverse A = unitaryReindexStarAlgEquiv e U (fromBlocks (Qᴴ * hartwigHatQ σ Q)
      (Qᴴ * hartwigHatQ σ Q * drazinInverse (diagonal (fun i ↦ (σ i : 𝕜)) * Q) *
        (diagonal (fun i ↦ (σ i : 𝕜)) * P)) (Pᴴ * hartwigHatQ σ Q)
      (Pᴴ * hartwigHatQ σ Q * drazinInverse (diagonal (fun i ↦ (σ i : 𝕜)) * Q) *
        (diagonal (fun i ↦ (σ i : 𝕜)) * P))) := by
  classical
  rw [h.eq_unitaryReindex, ← map_mpdInverse_starAlgEquiv, mpdInverse_def]; congr 1
  rw [hartwigBlock_pinv_mul h.isUnit_diagonal h.row_coisometry, hartwigBlock_def,
    drazinInverse_fromBlocks_zero_bottom, fromBlocks_multiply]
  simp [hartwigHatQ_def, sq, Matrix.mul_assoc]

/-- **Hartwig–Spindelböck block formula for `cmpInverse A`**. -/
theorem IsHartwigSpindelbock.cmpInverse_eq (h : IsHartwigSpindelbock A e U σ Q P) :
    cmpInverse A = unitaryReindexStarAlgEquiv e U
      (fromBlocks (Qᴴ * hartwigHatQ σ Q) 0 (Pᴴ * hartwigHatQ σ Q) 0) := by
  rw [cmpInverse_eq_mpdInverse_mul_pinv, Matrix.mul_assoc, h.mpdInverse_eq, h.eq_unitaryReindex,
    ← map_pinv_starAlgEquiv, ← map_mul, hartwigBlock_mul_pinv h.isUnit_diagonal h.row_coisometry,
    ← map_mul]; congr 1; simp [fromBlocks_multiply]

/-- **Hartwig–Spindelböck block formula for `(cmpInverse A).pinv`**. -/
theorem IsHartwigSpindelbock.pinv_cmpInverse_eq (h : IsHartwigSpindelbock A e U σ Q P) :
    (cmpInverse A).pinv = unitaryReindexStarAlgEquiv e U
      (fromBlocks ((hartwigHatQ σ Q).pinv * Q) ((hartwigHatQ σ Q).pinv * P) 0 0) := by
  rw [h.cmpInverse_eq, ← map_pinv_starAlgEquiv,
    pinv_fromBlocks_conjTranspose_mul_col h.row_coisometry]

/-- **Hartwig–Spindelböck block formula for `coreEPInverse A`**. -/
theorem IsHartwigSpindelbock.coreEPInverse_eq (h : IsHartwigSpindelbock A e U σ Q P) :
    coreEPInverse A = unitaryReindexStarAlgEquiv e U
      (fromBlocks (coreEPInverse (diagonal (fun i ↦ (σ i : 𝕜)) * Q)) 0 0 0) := by
  classical
  rw [h.eq_unitaryReindex, ← map_coreEPInverse_starAlgEquiv, hartwigBlock_def,
    coreEPInverse_fromBlocks_zero_bottom]

/-- **Hartwig–Spindelböck block formula for `cceInverse A`**. -/
theorem IsHartwigSpindelbock.cceInverse_eq (h : IsHartwigSpindelbock A e U σ Q P) :
    cceInverse A = unitaryReindexStarAlgEquiv e U
      (fromBlocks (Qᴴ * hartwigTildeQ σ Q) 0 (Pᴴ * hartwigTildeQ σ Q) 0) := by
  classical
  rw [h.eq_unitaryReindex, ← map_cceInverse_starAlgEquiv, cceInverse_def]; congr 1
  rw [Matrix.mul_assoc ((hartwigBlock σ Q P).pinv * hartwigBlock σ Q P *
      coreEPInverse (hartwigBlock σ Q P)),
    hartwigBlock_pinv_mul h.isUnit_diagonal h.row_coisometry,
    hartwigBlock_mul_pinv h.isUnit_diagonal h.row_coisometry]
  conv_lhs => enter [1, 2]; rw [hartwigBlock_def, coreEPInverse_fromBlocks_zero_bottom]
  rw [fromBlocks_multiply, fromBlocks_multiply]; simp [hartwigTildeQ_def, Matrix.mul_assoc]

/-- **Hartwig–Spindelböck block formula for `(cceInverse A).pinv`**. -/
theorem IsHartwigSpindelbock.pinv_cceInverse_eq (h : IsHartwigSpindelbock A e U σ Q P) :
    (cceInverse A).pinv = unitaryReindexStarAlgEquiv e U
      (fromBlocks ((hartwigTildeQ σ Q).pinv * Q) ((hartwigTildeQ σ Q).pinv * P) 0 0) := by
  rw [h.cceInverse_eq, ← map_pinv_starAlgEquiv,
    pinv_fromBlocks_conjTranspose_mul_col h.row_coisometry]

/-- **Mehdipour–Salemi block characterization of Core–EP matrices**: in Hartwig–Spindelböck
coordinates, `A` is Core–EP iff `Qᴴ * hartwigHatQ σ Q = drazinInverse (Σ * Q)`,
`Pᴴ * hartwigHatQ σ Q = 0`, and `drazinInverse (Σ * Q) * (Σ * P) = 0`. -/
theorem IsHartwigSpindelbock.isCoreEP_iff (h : IsHartwigSpindelbock A e U σ Q P) :
    IsCoreEP A ↔ Qᴴ * hartwigHatQ σ Q = drazinInverse (diagonal (fun i ↦ (σ i : 𝕜)) * Q) ∧
      Pᴴ * hartwigHatQ σ Q = 0 ∧ drazinInverse (diagonal (fun i ↦ (σ i : 𝕜)) * Q) *
        (diagonal (fun i ↦ (σ i : 𝕜)) * P) = 0 := by
  rw [isCoreEP_iff_cmpInverse_eq_drazinInverse, h.cmpInverse_eq, h.drazinInverse_eq,
    (EquivLike.injective (unitaryReindexStarAlgEquiv e U)).eq_iff, fromBlocks_inj]
  simp only [eq_comm (a := (0 : Matrix r s 𝕜)), drazinInverse_sq_mul_eq_zero_iff, and_true]; tauto

/-- **Xu–Chen–Mosić two-condition block characterization of EP-ness of `cmpInverse A`**:
`cmpInverse A` is EP iff `Qᴴ * hartwigDelta σ Q * Q = (hartwigHatQ σ Q).pinv * hartwigHatQ σ Q`
and `hartwigDelta σ Q * P = 0`. -/
theorem IsHartwigSpindelbock.isEP_cmpInverse_iff (h : IsHartwigSpindelbock A e U σ Q P) :
    IsEP (cmpInverse A) ↔
      Qᴴ * hartwigDelta σ Q * Q = (hartwigHatQ σ Q).pinv * hartwigHatQ σ Q ∧
        hartwigDelta σ Q * P = 0 := by
  rw [h.cmpInverse_eq, isEP_starAlgEquiv_iff,
    isEP_fromBlocks_conjTranspose_mul_col_iff h.row_coisometry, ← hartwigDelta_def]

/-- **Xu–Chen–Mosić three-condition block characterization of EP-ness of `cmpInverse A`**. -/
theorem IsHartwigSpindelbock.isEP_cmpInverse_iff_three (h : IsHartwigSpindelbock A e U σ Q P) :
    IsEP (cmpInverse A) ↔
      Qᴴ * hartwigDelta σ Q * Q = (hartwigHatQ σ Q).pinv * hartwigHatQ σ Q ∧
        hartwigDelta σ Q * P = 0 ∧ Pᴴ * hartwigDelta σ Q * Q = 0 := by
  rw [h.cmpInverse_eq, isEP_starAlgEquiv_iff,
    isEP_fromBlocks_conjTranspose_mul_col_iff_three h.row_coisometry, ← hartwigDelta_def]

/-- `cmpInverse A` is EP iff
`mpdInverse A * (cmpInverse A).pinv = (cmpInverse A).pinv * dmpInverse A`. -/
theorem IsHartwigSpindelbock.isEP_cmpInverse_iff_mpdInverse_mul_eq
    (h : IsHartwigSpindelbock A e U σ Q P) :
    IsEP (cmpInverse A) ↔
      mpdInverse A * (cmpInverse A).pinv = (cmpInverse A).pinv * dmpInverse A := by
  have hL : mpdInverse A * (cmpInverse A).pinv = cmpInverse A * (cmpInverse A).pinv := by
    rw [h.pinv_cmpInverse_eq, h.mpdInverse_eq, h.cmpInverse_eq, ← map_mul, ← map_mul]
    congr 1; simp [fromBlocks_multiply]
  have hR : (cmpInverse A).pinv * dmpInverse A = (cmpInverse A).pinv * cmpInverse A := by
    rw [h.pinv_cmpInverse_eq, h.dmpInverse_eq, h.cmpInverse_eq, ← map_mul, ← map_mul]; congr 1
    rw [fromBlocks_multiply, fromBlocks_multiply, mul_coisometry_add_mul h.row_coisometry]
    simp [hartwigHatQ_def, Matrix.mul_assoc]
  rw [isEP_iff, hL, hR]

/-- Whenever `cmpInverse A` is EP, `P * Pᴴ` commutes with `hartwigDelta σ Q`. -/
theorem IsHartwigSpindelbock.mul_conjTranspose_comm_hartwigDelta_right
    (h : IsHartwigSpindelbock A e U σ Q P) (hEP : IsEP (cmpInverse A)) :
    (P * Pᴴ) * hartwigDelta σ Q = hartwigDelta σ Q * (P * Pᴴ) := by
  rw [h.cmpInverse_eq, isEP_starAlgEquiv_iff] at hEP
  exact commute_mul_conjTranspose_mul_pinv_of_isEP_fromBlocks h.row_coisometry hEP

/-- Whenever `cmpInverse A` is EP, `Q * Qᴴ` commutes with `hartwigDelta σ Q`. -/
theorem IsHartwigSpindelbock.mul_conjTranspose_comm_hartwigDelta_left
    (h : IsHartwigSpindelbock A e U σ Q P) (hEP : IsEP (cmpInverse A)) :
    (Q * Qᴴ) * hartwigDelta σ Q = hartwigDelta σ Q * (Q * Qᴴ) := by
  rw [h.cmpInverse_eq, isEP_starAlgEquiv_iff] at hEP
  exact commute_coisometry_left_mul_pinv_of_isEP_fromBlocks h.row_coisometry hEP

/-- Whenever `cmpInverse A` is EP,
`hartwigDelta σ Q = Q * ((hartwigHatQ σ Q).pinv * hartwigHatQ σ Q) * Qᴴ`. -/
theorem IsHartwigSpindelbock.hartwigDelta_eq_of_isEP_cmpInverse
    (h : IsHartwigSpindelbock A e U σ Q P) (hEP : IsEP (cmpInverse A)) :
    hartwigDelta σ Q = Q * ((hartwigHatQ σ Q).pinv * hartwigHatQ σ Q) * Qᴴ := by
  rw [h.cmpInverse_eq, isEP_starAlgEquiv_iff] at hEP
  exact mul_pinv_eq_mul_pinv_mul_conjTranspose_of_isEP_fromBlocks h.row_coisometry hEP
end HartwigSpindelbockFormulas

end PaperLib.Matrix
