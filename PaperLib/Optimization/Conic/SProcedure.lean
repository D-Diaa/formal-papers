module

public import PaperLib.Analysis.Matrix.Cholesky
public import PaperLib.Analysis.Matrix.Loewner.Basic

import TauCeti.Analysis.Matrix.PosDef

/-!
# $\mathcal{S}$-Procedure, Negative-Semidefinite Schur Complements, and Euclidean Ellipsoids

For real finite-dimensional matrices and `EuclideanSpace ℝ n`, this module develops the
negative-semidefinite Loewner calculus, block Schur-complement equivalences, the homogeneous
quadratic $\mathcal{S}$-procedure with equality-constrained nullspace projection, and the
algebraic, topological, and linear matrix inequality (LMI) geometry of Euclidean ellipsoids:

1. **Negative-semidefinite Loewner order and block Schur complements**: quadratic-form
   characterization of `M ≤ 0`, congruence invariance `Nᵀ * M * N ≤ 0`, convexity of the
   negative-semidefinite and negative-definite cones, and exact negative-semidefinite and
   negative-definite block Schur-complement equivalences around either diagonal block.
2. **Homogeneous quadratic $\mathcal{S}$-procedure and nullspace reduction**: sufficient multiplier
   criteria for homogeneous quadratic implications with or without a linear equality constraint
   `Ψ *ᵥ x = 0`, nullspace parametrization `Matrix.IsNullspaceMatrix Ψ Ψ_perp`, and projected
   congruence reduction `Ψ_perpᵀ * (M₀ - ∑ i ∈ s, τ i • M i) * Ψ_perp ≤ 0`.
3. **Euclidean quadratic and factorized ellipsoids**: exact identification between
   `Matrix.quadraticEllipsoid c P = {x | ⟪x - c, P⁻¹.toEuclideanLin (x - c)⟫_ℝ ≤ 1}` and
   `Matrix.factorizedEllipsoid c E = (fun u ↦ c + E.toEuclideanLin u) '' Metric.closedBall 0 1`
   whenever `P.PosDef` and `P = E * Eᵀ`, together with convexity, closedness, compactness (via
   Cholesky factorization), Loewner monotonicity, and the exact block LMI representation
   `Matrix.ellipsoidLMI P v` with its joint convexity in `(P, e)`.
4. **Non-vacuity and sharpness witnesses**: concrete `Fin 2` positive and negative witnesses for
   `Matrix.IsNullspaceMatrix`, negative-semidefinite Schur complements, quadratic/factorized
   ellipsoid equality, and strict versus non-strict ellipsoid LMIs.

## Main declarations

- `Matrix.le_zero_iff_isSymm_and_forall_dotProduct_nonpos`,
  `Matrix.dotProduct_mulVec_nonpos_of_le_zero`,
  `Matrix.transpose_mul_mul_le_zero_of_le_zero`,
  `Matrix.one_sub_smul_add_smul_le_zero`, `Matrix.convex_setOf_le_zero`,
  `Matrix.convex_setOf_neg_posDef`, `Matrix.fromBlocks_le_zero_iff_of_posDef₁₁`,
  `Matrix.fromBlocks_le_zero_iff_of_posDef₂₂`,
  `Matrix.neg_fromBlocks_posDef_iff_of_posDef₁₁`,
  `Matrix.neg_fromBlocks_posDef_iff_of_posDef₂₂`: negative-semidefinite Loewner calculus,
  convexity, and block Schur-complement equivalences.
- `Matrix.dotProduct_mulVec_nonpos_of_sProcedure`,
  `Matrix.dotProduct_mulVec_nonpos_of_sProcedure_eq`, `Matrix.IsNullspaceMatrix`,
  `Matrix.isNullspaceMatrix_iff`, `Matrix.IsNullspaceMatrix.mul_eq_zero`,
  `Matrix.IsNullspaceMatrix.exists_mulVec_eq`, `Matrix.IsNullspaceMatrix.mulVec_eq_zero`,
  `Matrix.transpose_mul_mul_le_zero_of_sub_smul_le_zero`,
  `Matrix.IsNullspaceMatrix.dotProduct_mulVec_nonpos_of_projected_le_zero`,
  `Matrix.IsNullspaceMatrix.dotProduct_mulVec_nonpos_of_sProcedure_projected`: homogeneous
  quadratic $\mathcal{S}$-procedure and equality-constrained nullspace reduction.
- `Matrix.inner_toEuclideanLin_eq_dotProduct`, `Matrix.quadraticEllipsoid`,
  `Matrix.quadraticEllipsoid_def`, `Matrix.mem_quadraticEllipsoid_iff`,
  `Matrix.mem_quadraticEllipsoid_iff_dotProduct`, `Matrix.center_mem_quadraticEllipsoid`,
  `Matrix.factorizedEllipsoid`, `Matrix.factorizedEllipsoid_def`,
  `Matrix.mem_factorizedEllipsoid_iff`, `Matrix.center_mem_factorizedEllipsoid`,
  `Matrix.quadraticEllipsoid_eq_factorizedEllipsoid`,
  `Matrix.mem_quadraticEllipsoid_iff_mem_factorizedEllipsoid`, `Matrix.convex_quadraticEllipsoid`,
  `Matrix.isClosed_quadraticEllipsoid`, `Matrix.isCompact_quadraticEllipsoid`,
  `Matrix.quadraticEllipsoid_mono`, `Matrix.ellipsoidLMI`, `Matrix.ellipsoidLMI_def`,
  `Matrix.ellipsoidLMI_le_zero_iff`, `Matrix.neg_ellipsoidLMI_posDef_iff`,
  `Matrix.ellipsoidLMI_one_sub_smul_add_smul`, `Matrix.convex_setOf_ellipsoidLMI_le_zero`,
  `Matrix.convex_setOf_neg_ellipsoidLMI_posDef`: Euclidean quadratic/factorized ellipsoids and
  their jointly convex block LMI characterization.
- `Matrix.exists_isNullspaceMatrix_fin_two`, `Matrix.exists_not_isNullspaceMatrix_fin_two`,
  `Matrix.exists_fromBlocks_le_zero_witness_fin_two`,
  `Matrix.exists_quadraticEllipsoid_eq_factorizedEllipsoid_fin_two`,
  `Matrix.exists_ellipsoidLMI_strict_and_boundary_fin_two`: nontrivial `Fin 2` non-vacuity and
  sharpness witnesses.
-/

public section

noncomputable section

open Set
open scoped Matrix MatrixOrder InnerProductSpace

namespace Matrix

/-! ### Negative-Semidefinite Loewner Order and Block Schur Complements -/

section NegSemidefOrder

variable {n : Type*}

private lemma neg_isHermitian_iff_isSymm (M : Matrix n n ℝ) :
    (-M).IsHermitian ↔ M.IsSymm := by
  rw [isHermitian_iff_isSymm, IsSymm, transpose_neg, neg_inj]
  rfl

private lemma dotProduct_neg_mulVec [Fintype n] (M : Matrix n n ℝ) (x : n → ℝ) :
    star x ⬝ᵥ (-M) *ᵥ x = -(x ⬝ᵥ M *ᵥ x) := by
  simp only [star_trivial, neg_mulVec, dotProduct_neg]

/-- A real square matrix `M` is negative semidefinite (`M ≤ 0` in the Loewner order) if and only
if `M` is symmetric and `x ⬝ᵥ M *ᵥ x ≤ 0` for every vector `x`. -/
theorem le_zero_iff_isSymm_and_forall_dotProduct_nonpos [Fintype n] {M : Matrix n n ℝ} :
    M ≤ 0 ↔ M.IsSymm ∧ ∀ x : n → ℝ, x ⬝ᵥ M *ᵥ x ≤ 0 := by
  rw [Matrix.le_iff, zero_sub, posSemidef_iff_dotProduct_mulVec, neg_isHermitian_iff_isSymm]
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  rw [dotProduct_neg_mulVec, neg_nonneg]

/-- If `M ≤ 0` in the Loewner order, then its quadratic form is nonpositive at every vector `x`. -/
theorem dotProduct_mulVec_nonpos_of_le_zero [Fintype n] {M : Matrix n n ℝ} (hM : M ≤ 0)
    (x : n → ℝ) : x ⬝ᵥ M *ᵥ x ≤ 0 :=
  (le_zero_iff_isSymm_and_forall_dotProduct_nonpos.mp hM).2 x

/-- Congruence preserves negative semidefiniteness: if `M ≤ 0`, then `Nᵀ * M * N ≤ 0`. -/
theorem transpose_mul_mul_le_zero_of_le_zero {m : Type*} [Fintype n] [Finite m]
    {M : Matrix n n ℝ} (hM : M ≤ 0) (N : Matrix n m ℝ) : Nᵀ * M * N ≤ 0 := by
  rw [Matrix.le_iff, zero_sub] at hM ⊢
  have hneg : -(Nᵀ * M * N) = Nᴴ * (-M) * N := by
    simp only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_neg, Matrix.neg_mul]
  rw [hneg]
  exact hM.conjTranspose_mul_mul_same N

/-- Every convex combination of negative semidefinite real matrices is negative semidefinite. -/
theorem one_sub_smul_add_smul_le_zero {M₁ M₂ : Matrix n n ℝ} (hM₁ : M₁ ≤ 0) (hM₂ : M₂ ≤ 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (1 - t) • M₁ + t • M₂ ≤ 0 := by
  rw [Matrix.le_iff, zero_sub] at hM₁ hM₂ ⊢
  have hneg : -((1 - t) • M₁ + t • M₂) = (1 - t) • (-M₁) + t • (-M₂) := by
    simp only [neg_add, smul_neg]
  rw [hneg]
  exact (hM₁.smul (sub_nonneg.mpr ht.2)).add (hM₂.smul ht.1)

/-- The negative semidefinite cone `{M : Matrix n n ℝ | M ≤ 0}` is convex. -/
theorem convex_setOf_le_zero : Convex ℝ {M : Matrix n n ℝ | M ≤ 0} := by
  intro M₁ hM₁ M₂ hM₂ a b ha hb hab
  obtain rfl : a = 1 - b := by linarith
  exact one_sub_smul_add_smul_le_zero hM₁ hM₂ ⟨hb, by linarith⟩

/-- The negative definite cone `{M : Matrix n n ℝ | (-M).PosDef}` is convex. -/
theorem convex_setOf_neg_posDef : Convex ℝ {M : Matrix n n ℝ | (-M).PosDef} := by
  intro M₁ hM₁ M₂ hM₂ a b ha hb hab
  change (-(a • M₁ + b • M₂)).PosDef
  have hneg : -(a • M₁ + b • M₂) = a • (-M₁) + b • (-M₂) := by
    simp only [neg_add, smul_neg]
  rw [hneg]
  exact TauCeti.convex_setOfPred_posDef hM₁ hM₂ ha hb hab

end NegSemidefOrder

section BlockSchur

private lemma posDef_fromBlocks_iff_schur₁₁ {m n : Type*} [Fintype m] [DecidableEq m]
    [Finite n] {A : Matrix m m ℝ} (hA : A.PosDef) (B : Matrix m n ℝ) (D : Matrix n n ℝ) :
    (fromBlocks A B Bᵀ D).PosDef ↔ (D - Bᵀ * A⁻¹ * B).PosDef := by
  cases nonempty_fintype n
  let _ : Invertible A := hA.isUnit.invertible
  have hB : Bᵀ = Bᴴ := (conjTranspose_eq_transpose_of_trivial B).symm
  rw [hB, posDef_iff_dotProduct_mulVec, posDef_iff_dotProduct_mulVec,
    IsHermitian.fromBlocks₁₁ B D hA.isHermitian]
  refine and_congr_right fun _ ↦ ⟨fun h y hy ↦ ?_, fun h w hw ↦ ?_⟩
  · have hne : -((A⁻¹ * B) *ᵥ y) ⊕ᵥ y ≠ 0 := by
      intro h0
      exact hy (funext fun j ↦ by simpa using congrFun h0 (Sum.inr j))
    have hpos := h hne
    rwa [dotProduct_mulVec, schur_complement_eq₁₁ B D _ _ hA.isHermitian, neg_add_cancel,
      dotProduct_zero, zero_add, ← dotProduct_mulVec] at hpos
  · rw [dotProduct_mulVec, ← Sum.elim_comp_inl_inr w,
      schur_complement_eq₁₁ B D (w ∘ Sum.inl) (w ∘ Sum.inr) hA.isHermitian]
    by_cases hy : w ∘ Sum.inr = 0
    · have hx : w ∘ Sum.inl ≠ 0 := by
        intro hx0
        apply hw
        ext (i | j)
        · exact congrFun hx0 i
        · exact congrFun hy j
      have hterm : w ∘ Sum.inl + (A⁻¹ * B) *ᵥ (w ∘ Sum.inr) = w ∘ Sum.inl := by
        rw [hy, mulVec_zero, add_zero]
      rw [hterm, hy, star_zero, zero_vecMul, zero_dotProduct, add_zero, ← dotProduct_mulVec]
      exact hA.dotProduct_mulVec_pos hx
    · have h1 : 0 ≤ star (w ∘ Sum.inl + (A⁻¹ * B) *ᵥ (w ∘ Sum.inr)) ᵥ* A ⬝ᵥ
          (w ∘ Sum.inl + (A⁻¹ * B) *ᵥ (w ∘ Sum.inr)) := by
        rw [← dotProduct_mulVec]
        exact hA.posSemidef.dotProduct_mulVec_nonneg _
      have h2 : 0 < star (w ∘ Sum.inr) ᵥ* (D - Bᴴ * A⁻¹ * B) ⬝ᵥ (w ∘ Sum.inr) := by
        rw [← dotProduct_mulVec]
        exact h hy
      linarith

/-- **Negative-semidefinite block Schur complement (top-left pivot)**: for positive definite
`A : Matrix m m ℝ`, `fromBlocks (-A) B Bᵀ C ≤ 0` if and only if `C + Bᵀ * A⁻¹ * B ≤ 0`. -/
theorem fromBlocks_le_zero_iff_of_posDef₁₁ {m n : Type*} [Fintype m] [DecidableEq m] [Finite n]
    {A : Matrix m m ℝ} (hA : A.PosDef) (B : Matrix m n ℝ) (C : Matrix n n ℝ) :
    fromBlocks (-A) B Bᵀ C ≤ 0 ↔ C + Bᵀ * A⁻¹ * B ≤ 0 := by
  let _ : Invertible A := hA.isUnit.invertible
  rw [Matrix.le_iff, zero_sub, Matrix.le_iff, zero_sub]
  have hneg : -fromBlocks (-A) B Bᵀ C = fromBlocks A (-B) (-B)ᴴ (-C) := by
    rw [fromBlocks_neg, neg_neg, conjTranspose_eq_transpose_of_trivial, transpose_neg]
  have hschur : -(C + Bᵀ * A⁻¹ * B) = -C - (-B)ᴴ * A⁻¹ * (-B) := by
    simp only [conjTranspose_eq_transpose_of_trivial, transpose_neg, Matrix.neg_mul,
      Matrix.mul_neg, neg_neg, sub_eq_add_neg, neg_add]
  rw [hneg, hschur]
  exact hA.fromBlocks₁₁ (-B) (-C)

/-- **Negative-semidefinite block Schur complement (bottom-right pivot)**: for positive definite
`C : Matrix n n ℝ`, `fromBlocks A B Bᵀ (-C) ≤ 0` if and only if `A + B * C⁻¹ * Bᵀ ≤ 0`. -/
theorem fromBlocks_le_zero_iff_of_posDef₂₂ {m n : Type*} [Finite m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) {C : Matrix n n ℝ} (hC : C.PosDef) :
    fromBlocks A B Bᵀ (-C) ≤ 0 ↔ A + B * C⁻¹ * Bᵀ ≤ 0 := by
  let _ : Invertible C := hC.isUnit.invertible
  rw [Matrix.le_iff, zero_sub, Matrix.le_iff, zero_sub]
  have hneg : -fromBlocks A B Bᵀ (-C) = fromBlocks (-A) (-B) (-B)ᴴ C := by
    rw [fromBlocks_neg, neg_neg, conjTranspose_eq_transpose_of_trivial, transpose_neg]
  have hschur : -(A + B * C⁻¹ * Bᵀ) = -A - (-B) * C⁻¹ * (-B)ᴴ := by
    simp only [conjTranspose_eq_transpose_of_trivial, transpose_neg, Matrix.neg_mul,
      Matrix.mul_neg, neg_neg, sub_eq_add_neg, neg_add]
  rw [hneg, hschur]
  exact hC.fromBlocks₂₂ (-A) (-B)

/-- **Negative-definite block Schur complement (top-left pivot)**: for positive definite
`A : Matrix m m ℝ`, `(-fromBlocks (-A) B Bᵀ C).PosDef` if and only if
`(-(C + Bᵀ * A⁻¹ * B)).PosDef`. -/
theorem neg_fromBlocks_posDef_iff_of_posDef₁₁ {m n : Type*} [Fintype m] [DecidableEq m]
    [Finite n] {A : Matrix m m ℝ} (hA : A.PosDef) (B : Matrix m n ℝ) (C : Matrix n n ℝ) :
    (-fromBlocks (-A) B Bᵀ C).PosDef ↔ (-(C + Bᵀ * A⁻¹ * B)).PosDef := by
  have hneg : -fromBlocks (-A) B Bᵀ C = fromBlocks A (-B) (-B)ᵀ (-C) := by
    rw [fromBlocks_neg, neg_neg, transpose_neg]
  have hschur : -(C + Bᵀ * A⁻¹ * B) = -C - (-B)ᵀ * A⁻¹ * (-B) := by
    simp only [transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, sub_eq_add_neg, neg_add]
  rw [hneg, hschur]
  exact posDef_fromBlocks_iff_schur₁₁ hA (-B) (-C)

/-- **Negative-definite block Schur complement (bottom-right pivot)**: for positive definite
`C : Matrix n n ℝ`, `(-fromBlocks A B Bᵀ (-C)).PosDef` if and only if
`(-(A + B * C⁻¹ * Bᵀ)).PosDef`. -/
theorem neg_fromBlocks_posDef_iff_of_posDef₂₂ {m n : Type*} [Finite m] [Fintype n]
    [DecidableEq n] (A : Matrix m m ℝ) (B : Matrix m n ℝ) {C : Matrix n n ℝ} (hC : C.PosDef) :
    (-fromBlocks A B Bᵀ (-C)).PosDef ↔ (-(A + B * C⁻¹ * Bᵀ)).PosDef := by
  have hswap :
      (-fromBlocks A B Bᵀ (-C)).PosDef ↔
        ((-fromBlocks A B Bᵀ (-C)).submatrix (Equiv.sumComm n m) (Equiv.sumComm n m)).PosDef := by
    refine ⟨fun h ↦ h.submatrix (Equiv.sumComm n m).injective, fun h ↦ ?_⟩
    simpa [submatrix_submatrix] using h.submatrix (Equiv.sumComm n m).symm.injective
  have hsub :
      (-fromBlocks A B Bᵀ (-C)).submatrix (Equiv.sumComm n m) (Equiv.sumComm n m) =
        -fromBlocks (-C) Bᵀ Bᵀᵀ A := by
    ext (i | i) (j | j) <;> simp
  rw [hswap, hsub, neg_fromBlocks_posDef_iff_of_posDef₁₁ hC Bᵀ A, transpose_transpose]

end BlockSchur

/-! ### Homogeneous Quadratic $\mathcal{S}$-Procedure and Nullspace Reduction -/

section SProcedure

variable {n ι p q : Type*}

/-- **Homogeneous quadratic $\mathcal{S}$-procedure**: if nonnegative multipliers `τ i` (`i ∈ s`)
satisfy `M₀ - ∑ i ∈ s, τ i • M i ≤ 0`, then every vector `x` satisfying `x ⬝ᵥ M i *ᵥ x ≤ 0` for
all `i ∈ s` also satisfies `x ⬝ᵥ M₀ *ᵥ x ≤ 0`. -/
theorem dotProduct_mulVec_nonpos_of_sProcedure [Fintype n] {M₀ : Matrix n n ℝ}
    {s : Finset ι} {M : ι → Matrix n n ℝ} {τ : ι → ℝ} (hτ : ∀ i ∈ s, 0 ≤ τ i)
    (hLMI : M₀ - ∑ i ∈ s, τ i • M i ≤ 0) {x : n → ℝ} (hx : ∀ i ∈ s, x ⬝ᵥ M i *ᵥ x ≤ 0) :
    x ⬝ᵥ M₀ *ᵥ x ≤ 0 := by
  have hquad := dotProduct_mulVec_nonpos_of_le_zero hLMI x
  have hexpand :
      x ⬝ᵥ (M₀ - ∑ i ∈ s, τ i • M i) *ᵥ x =
        x ⬝ᵥ M₀ *ᵥ x - ∑ i ∈ s, τ i * (x ⬝ᵥ M i *ᵥ x) := by
    simp only [sub_mulVec, dotProduct_sub, sum_mulVec, dotProduct_sum, smul_mulVec,
      dotProduct_smul, smul_eq_mul]
  have hsum : ∑ i ∈ s, τ i * (x ⬝ᵥ M i *ᵥ x) ≤ 0 :=
    Finset.sum_nonpos fun i hi ↦ mul_nonpos_of_nonneg_of_nonpos (hτ i hi) (hx i hi)
  linarith

/-- **Equality-constrained homogeneous quadratic $\mathcal{S}$-procedure**: with an additional
linear equality constraint `Ψ *ᵥ x = 0` and unconstrained scalar multiplier `τ_eq : ℝ`, the LMI
`M₀ - ∑ i ∈ s, τ i • M i - τ_eq • (Ψᵀ * Ψ) ≤ 0` with `∀ i ∈ s, 0 ≤ τ i` certifies
`x ⬝ᵥ M₀ *ᵥ x ≤ 0` for every feasible `x`. -/
theorem dotProduct_mulVec_nonpos_of_sProcedure_eq [Fintype n] [Fintype p] {M₀ : Matrix n n ℝ}
    {s : Finset ι} {M : ι → Matrix n n ℝ} {τ : ι → ℝ} {Ψ : Matrix p n ℝ} (τ_eq : ℝ)
    (hτ : ∀ i ∈ s, 0 ≤ τ i) (hLMI : M₀ - ∑ i ∈ s, τ i • M i - τ_eq • (Ψᵀ * Ψ) ≤ 0)
    {x : n → ℝ} (hΨ : Ψ *ᵥ x = 0) (hx : ∀ i ∈ s, x ⬝ᵥ M i *ᵥ x ≤ 0) :
    x ⬝ᵥ M₀ *ᵥ x ≤ 0 := by
  have hquad := dotProduct_mulVec_nonpos_of_le_zero hLMI x
  have hgram : x ⬝ᵥ (Ψᵀ * Ψ) *ᵥ x = 0 := by
    rw [← mulVec_mulVec, hΨ, mulVec_zero, dotProduct_zero]
  have hexpand :
      x ⬝ᵥ (M₀ - ∑ i ∈ s, τ i • M i - τ_eq • (Ψᵀ * Ψ)) *ᵥ x =
        x ⬝ᵥ M₀ *ᵥ x - ∑ i ∈ s, τ i * (x ⬝ᵥ M i *ᵥ x) := by
    simp only [sub_mulVec, dotProduct_sub, sum_mulVec, dotProduct_sum, smul_mulVec,
      dotProduct_smul, smul_eq_mul, hgram, mul_zero, sub_zero]
  have hsum : ∑ i ∈ s, τ i * (x ⬝ᵥ M i *ᵥ x) ≤ 0 :=
    Finset.sum_nonpos fun i hi ↦ mul_nonpos_of_nonneg_of_nonpos (hτ i hi) (hx i hi)
  linarith

/-- A matrix `Ψ_perp : Matrix n q ℝ` is a *nullspace matrix* for `Ψ : Matrix p n ℝ` if
`Ψ * Ψ_perp = 0` and every solution `x` of `Ψ *ᵥ x = 0` lies in the column space of `Ψ_perp`. -/
def IsNullspaceMatrix [Fintype n] [Fintype q] (Ψ : Matrix p n ℝ) (Ψ_perp : Matrix n q ℝ) : Prop :=
  Ψ * Ψ_perp = 0 ∧ ∀ x : n → ℝ, Ψ *ᵥ x = 0 → ∃ z : q → ℝ, x = Ψ_perp *ᵥ z

/-- Characterization of `Matrix.IsNullspaceMatrix`. -/
@[simp, grind =]
theorem isNullspaceMatrix_iff [Fintype n] [Fintype q] {Ψ : Matrix p n ℝ}
    {Ψ_perp : Matrix n q ℝ} :
    IsNullspaceMatrix Ψ Ψ_perp ↔
      Ψ * Ψ_perp = 0 ∧ ∀ x : n → ℝ, Ψ *ᵥ x = 0 → ∃ z : q → ℝ, x = Ψ_perp *ᵥ z := by
  rfl

/-- A nullspace matrix `Ψ_perp` of `Ψ` annihilates `Ψ` on the right: `Ψ * Ψ_perp = 0`. -/
theorem IsNullspaceMatrix.mul_eq_zero [Fintype n] [Fintype q] {Ψ : Matrix p n ℝ}
    {Ψ_perp : Matrix n q ℝ} (h : IsNullspaceMatrix Ψ Ψ_perp) : Ψ * Ψ_perp = 0 :=
  h.1

/-- Every vector `x` in the kernel of `Ψ` factors as `x = Ψ_perp *ᵥ z`. -/
theorem IsNullspaceMatrix.exists_mulVec_eq [Fintype n] [Fintype q] {Ψ : Matrix p n ℝ}
    {Ψ_perp : Matrix n q ℝ} (h : IsNullspaceMatrix Ψ Ψ_perp) {x : n → ℝ} (hx : Ψ *ᵥ x = 0) :
    ∃ z : q → ℝ, x = Ψ_perp *ᵥ z :=
  h.2 x hx

/-- Every column-space vector `Ψ_perp *ᵥ z` lies in the kernel of `Ψ`. -/
theorem IsNullspaceMatrix.mulVec_eq_zero [Fintype n] [Fintype q] {Ψ : Matrix p n ℝ}
    {Ψ_perp : Matrix n q ℝ} (h : IsNullspaceMatrix Ψ Ψ_perp) (z : q → ℝ) :
    Ψ *ᵥ (Ψ_perp *ᵥ z) = 0 := by
  rw [mulVec_mulVec, h.mul_eq_zero, zero_mulVec]

/-- Congruence by any `Ψ_perp` with `Ψ * Ψ_perp = 0` eliminates the equality-penalty term
`τ • (Ψᵀ * Ψ)` from a negative-semidefinite matrix inequality. -/
theorem transpose_mul_mul_le_zero_of_sub_smul_le_zero [Fintype n] [Fintype p] [Finite q]
    {M : Matrix n n ℝ} {Ψ : Matrix p n ℝ} {Ψ_perp : Matrix n q ℝ} (τ : ℝ)
    (hLMI : M - τ • (Ψᵀ * Ψ) ≤ 0) (hΨ : Ψ * Ψ_perp = 0) :
    Ψ_perpᵀ * M * Ψ_perp ≤ 0 := by
  have hproj := transpose_mul_mul_le_zero_of_le_zero hLMI Ψ_perp
  have hkill : Ψ_perpᵀ * (Ψᵀ * Ψ) * Ψ_perp = 0 := by
    calc Ψ_perpᵀ * (Ψᵀ * Ψ) * Ψ_perp
        = (Ψ_perpᵀ * Ψᵀ) * (Ψ * Ψ_perp) := by simp only [Matrix.mul_assoc]
      _ = (Ψ_perpᵀ * Ψᵀ) * (0 : Matrix p q ℝ) := by rw [hΨ]
      _ = 0 := Matrix.mul_zero _
  have hEq : Ψ_perpᵀ * (M - τ • (Ψᵀ * Ψ)) * Ψ_perp = Ψ_perpᵀ * M * Ψ_perp := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hkill, smul_zero,
      sub_zero]
  rwa [hEq] at hproj

/-- **Nullspace projection criterion**: if `Ψ_perp` is a nullspace matrix for `Ψ` and
`Ψ_perpᵀ * M * Ψ_perp ≤ 0`, then `x ⬝ᵥ M *ᵥ x ≤ 0` for every `x` with `Ψ *ᵥ x = 0`. -/
theorem IsNullspaceMatrix.dotProduct_mulVec_nonpos_of_projected_le_zero [Fintype n] [Fintype q]
    {Ψ : Matrix p n ℝ} {Ψ_perp : Matrix n q ℝ} (hNull : IsNullspaceMatrix Ψ Ψ_perp)
    {M : Matrix n n ℝ} (hProj : Ψ_perpᵀ * M * Ψ_perp ≤ 0) {x : n → ℝ} (hx : Ψ *ᵥ x = 0) :
    x ⬝ᵥ M *ᵥ x ≤ 0 := by
  obtain ⟨z, rfl⟩ := hNull.exists_mulVec_eq hx
  have hquad := dotProduct_mulVec_nonpos_of_le_zero hProj z
  have hrew : z ⬝ᵥ (Ψ_perpᵀ * M * Ψ_perp) *ᵥ z = (Ψ_perp *ᵥ z) ⬝ᵥ M *ᵥ (Ψ_perp *ᵥ z) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rwa [hrew] at hquad

/-- **Projected homogeneous quadratic $\mathcal{S}$-procedure**: if `Ψ_perp` is a nullspace matrix
for `Ψ`, `∀ i ∈ s, 0 ≤ τ i`, and `Ψ_perpᵀ * (M₀ - ∑ i ∈ s, τ i • M i) * Ψ_perp ≤ 0`, then
`x ⬝ᵥ M₀ *ᵥ x ≤ 0` for every `x` with `Ψ *ᵥ x = 0` and `∀ i ∈ s, x ⬝ᵥ M i *ᵥ x ≤ 0`. -/
theorem IsNullspaceMatrix.dotProduct_mulVec_nonpos_of_sProcedure_projected [Fintype n] [Fintype q]
    {Ψ : Matrix p n ℝ} {Ψ_perp : Matrix n q ℝ} (hNull : IsNullspaceMatrix Ψ Ψ_perp)
    {M₀ : Matrix n n ℝ} {s : Finset ι} {M : ι → Matrix n n ℝ} {τ : ι → ℝ}
    (hτ : ∀ i ∈ s, 0 ≤ τ i) (hProj : Ψ_perpᵀ * (M₀ - ∑ i ∈ s, τ i • M i) * Ψ_perp ≤ 0)
    {x : n → ℝ} (hΨ : Ψ *ᵥ x = 0) (hx : ∀ i ∈ s, x ⬝ᵥ M i *ᵥ x ≤ 0) :
    x ⬝ᵥ M₀ *ᵥ x ≤ 0 := by
  have hquad := hNull.dotProduct_mulVec_nonpos_of_projected_le_zero hProj hΨ
  have hexpand :
      x ⬝ᵥ (M₀ - ∑ i ∈ s, τ i • M i) *ᵥ x =
        x ⬝ᵥ M₀ *ᵥ x - ∑ i ∈ s, τ i * (x ⬝ᵥ M i *ᵥ x) := by
    simp only [sub_mulVec, dotProduct_sub, sum_mulVec, dotProduct_sum, smul_mulVec,
      dotProduct_smul, smul_eq_mul]
  have hsum : ∑ i ∈ s, τ i * (x ⬝ᵥ M i *ᵥ x) ≤ 0 :=
    Finset.sum_nonpos fun i hi ↦ mul_nonpos_of_nonneg_of_nonpos (hτ i hi) (hx i hi)
  linarith

end SProcedure

/-! ### Euclidean Quadratic and Factorized Ellipsoids and LMI Representation -/

section Ellipsoids

variable {n : Type*} [Fintype n]

/-- Over `ℝ`, the Euclidean inner product `⟪x, M.toEuclideanLin y⟫_ℝ` equals the coordinate
bilinear pairing `x.ofLp ⬝ᵥ M *ᵥ y.ofLp`. -/
theorem inner_toEuclideanLin_eq_dotProduct [DecidableEq n] (M : Matrix n n ℝ)
    (x y : EuclideanSpace ℝ n) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = x.ofLp ⬝ᵥ M *ᵥ y.ofLp := by
  simp only [PiLp.inner_apply, toEuclideanLin, toLpLin_apply, RCLike.inner_apply, conj_trivial,
    dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- The quadratic ellipsoid centered at `c : EuclideanSpace ℝ n` with shape matrix
`P : Matrix n n ℝ`: `{x | ⟪x - c, P⁻¹.toEuclideanLin (x - c)⟫_ℝ ≤ 1}`. -/
def quadraticEllipsoid [DecidableEq n] (c : EuclideanSpace ℝ n) (P : Matrix n n ℝ) :
    Set (EuclideanSpace ℝ n) :=
  {x | ⟪x - c, P⁻¹.toEuclideanLin (x - c)⟫_ℝ ≤ 1}

/-- Definitional expansion of `Matrix.quadraticEllipsoid`. -/
lemma quadraticEllipsoid_def [DecidableEq n] (c : EuclideanSpace ℝ n) (P : Matrix n n ℝ) :
    quadraticEllipsoid c P = {x | ⟪x - c, P⁻¹.toEuclideanLin (x - c)⟫_ℝ ≤ 1} := by
  rfl

/-- Membership characterization for `Matrix.quadraticEllipsoid`. -/
@[simp, grind =]
lemma mem_quadraticEllipsoid_iff [DecidableEq n] {c x : EuclideanSpace ℝ n} {P : Matrix n n ℝ} :
    x ∈ quadraticEllipsoid c P ↔ ⟪x - c, P⁻¹.toEuclideanLin (x - c)⟫_ℝ ≤ 1 := by
  rfl

/-- Coordinate dot-product membership characterization for `Matrix.quadraticEllipsoid`. -/
theorem mem_quadraticEllipsoid_iff_dotProduct [DecidableEq n] {c x : EuclideanSpace ℝ n}
    {P : Matrix n n ℝ} :
    x ∈ quadraticEllipsoid c P ↔ (x - c).ofLp ⬝ᵥ P⁻¹ *ᵥ (x - c).ofLp ≤ 1 := by
  rw [mem_quadraticEllipsoid_iff, inner_toEuclideanLin_eq_dotProduct]

/-- The center `c` always belongs to `Matrix.quadraticEllipsoid c P`. -/
theorem center_mem_quadraticEllipsoid [DecidableEq n] (c : EuclideanSpace ℝ n) (P : Matrix n n ℝ) :
    c ∈ quadraticEllipsoid c P := by
  simp

/-- The factorized (affine unit-ball image) ellipsoid centered at `c : EuclideanSpace ℝ n` with
generator matrix `E : Matrix n n ℝ`: `(fun u ↦ c + E.toEuclideanLin u) '' Metric.closedBall 0 1`.
-/
def factorizedEllipsoid [DecidableEq n] (c : EuclideanSpace ℝ n) (E : Matrix n n ℝ) :
    Set (EuclideanSpace ℝ n) :=
  (fun u ↦ c + E.toEuclideanLin u) '' Metric.closedBall (0 : EuclideanSpace ℝ n) 1

/-- Definitional expansion of `Matrix.factorizedEllipsoid`. -/
lemma factorizedEllipsoid_def [DecidableEq n] (c : EuclideanSpace ℝ n) (E : Matrix n n ℝ) :
    factorizedEllipsoid c E =
      (fun u ↦ c + E.toEuclideanLin u) '' Metric.closedBall (0 : EuclideanSpace ℝ n) 1 := by
  rfl

/-- Membership characterization for `Matrix.factorizedEllipsoid`. -/
@[simp, grind =]
lemma mem_factorizedEllipsoid_iff [DecidableEq n] {c x : EuclideanSpace ℝ n} {E : Matrix n n ℝ} :
    x ∈ factorizedEllipsoid c E ↔
      ∃ u : EuclideanSpace ℝ n, ‖u‖ ≤ 1 ∧ c + E.toEuclideanLin u = x := by
  simp [factorizedEllipsoid_def, Metric.mem_closedBall, dist_zero_right]

/-- The center `c` always belongs to `Matrix.factorizedEllipsoid c E`. -/
theorem center_mem_factorizedEllipsoid [DecidableEq n] (c : EuclideanSpace ℝ n)
    (E : Matrix n n ℝ) : c ∈ factorizedEllipsoid c E :=
  mem_factorizedEllipsoid_iff.mpr ⟨0, by simp, by simp⟩

private lemma isUnit_of_posDef_eq_mul_transpose [DecidableEq n] {P E : Matrix n n ℝ}
    (hP : P.PosDef) (hE : P = E * Eᵀ) : IsUnit E := by
  have hdet : E.det ≠ 0 := by
    intro h0
    have hPdet : P.det = 0 := by rw [hE, det_mul, det_transpose, h0, zero_mul]
    exact hP.det_pos.ne' hPdet
  exact (isUnit_iff_isUnit_det E).mpr (isUnit_iff_ne_zero.mpr hdet)

/-- If `P` is positive definite and factors as `P = E * Eᵀ`, then `Matrix.quadraticEllipsoid c P`
equals `Matrix.factorizedEllipsoid c E`. -/
theorem quadraticEllipsoid_eq_factorizedEllipsoid [DecidableEq n] (c : EuclideanSpace ℝ n)
    {P E : Matrix n n ℝ} (hP : P.PosDef) (hE : P = E * Eᵀ) :
    quadraticEllipsoid c P = factorizedEllipsoid c E := by
  have hEu : IsUnit E := isUnit_of_posDef_eq_mul_transpose hP hE
  have hETu : IsUnit Eᵀ := by
    rw [isUnit_iff_isUnit_det, det_transpose, ← isUnit_iff_isUnit_det]
    exact hEu
  let _ : Invertible E := hEu.invertible
  let _ : Invertible Eᵀ := hETu.invertible
  have hPinv : P⁻¹ = (E⁻¹)ᵀ * E⁻¹ := by
    have hmul : P * ((E⁻¹)ᵀ * E⁻¹) = 1 := by
      calc P * ((E⁻¹)ᵀ * E⁻¹)
          = E * (Eᵀ * (Eᵀ)⁻¹) * E⁻¹ := by
              rw [hE, transpose_nonsing_inv]
              simp only [Matrix.mul_assoc]
        _ = E * 1 * E⁻¹ := by rw [Matrix.mul_inv_of_invertible]
        _ = 1 := by rw [Matrix.mul_one, Matrix.mul_inv_of_invertible]
    exact Matrix.inv_eq_right_inv hmul
  ext x
  rw [mem_quadraticEllipsoid_iff, mem_factorizedEllipsoid_iff, hPinv,
    inner_transpose_mul_self_toEuclideanLin]
  constructor
  · intro hx
    refine ⟨E⁻¹.toEuclideanLin (x - c), ?_, ?_⟩
    · have hsq : ‖E⁻¹.toEuclideanLin (x - c)‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by simpa using hx
      have habs := sq_le_sq.mp hsq
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg zero_le_one] at habs
    · rw [← mul_toEuclideanLin_apply, Matrix.mul_inv_of_invertible, toEuclideanLin, toLpLin_one,
        LinearMap.id_apply, add_sub_cancel]
  · rintro ⟨u, hu, rfl⟩
    rw [add_sub_cancel_left, ← mul_toEuclideanLin_apply, Matrix.inv_mul_of_invertible,
      toEuclideanLin, toLpLin_one, LinearMap.id_apply]
    nlinarith [norm_nonneg u]

/-- Membership form of `Matrix.quadraticEllipsoid_eq_factorizedEllipsoid`. -/
theorem mem_quadraticEllipsoid_iff_mem_factorizedEllipsoid [DecidableEq n]
    {c x : EuclideanSpace ℝ n} {P E : Matrix n n ℝ} (hP : P.PosDef) (hE : P = E * Eᵀ) :
    x ∈ quadraticEllipsoid c P ↔ x ∈ factorizedEllipsoid c E := by
  rw [quadraticEllipsoid_eq_factorizedEllipsoid c hP hE]

private lemma exists_factor_mul_transpose_self {P : Matrix n n ℝ}
    (hP : P.PosDef) : ∃ E : Matrix n n ℝ, P = E * Eᵀ := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  have hPf : (P.submatrix e.symm e.symm).PosSemidef := hP.posSemidef.submatrix e.symm
  obtain ⟨L, -, -, hL⟩ := hPf.exists_isLowerTriangular_mul_transpose_self
  refine ⟨L.submatrix e e, ?_⟩
  have hmul : L.submatrix e e * (L.submatrix e e)ᵀ = (L * Lᵀ).submatrix e e := by
    rw [transpose_submatrix, ← submatrix_mul_equiv L Lᵀ e e e]
  rw [hmul, ← hL]
  ext i j
  simp

/-- Every quadratic ellipsoid with positive definite shape matrix `P` is convex. -/
theorem convex_quadraticEllipsoid [DecidableEq n] (c : EuclideanSpace ℝ n) {P : Matrix n n ℝ}
    (hP : P.PosDef) : Convex ℝ (quadraticEllipsoid c P) := by
  obtain ⟨E, hE⟩ := exists_factor_mul_transpose_self hP
  rw [quadraticEllipsoid_eq_factorizedEllipsoid c hP hE]
  intro x hx y hy a b ha hb hab
  obtain ⟨u, hu, rfl⟩ := mem_factorizedEllipsoid_iff.mp hx
  obtain ⟨v, hv, rfl⟩ := mem_factorizedEllipsoid_iff.mp hy
  refine mem_factorizedEllipsoid_iff.mpr ⟨a • u + b • v, ?_, ?_⟩
  · have htri : ‖a • u + b • v‖ ≤ ‖a • u‖ + ‖b • v‖ := norm_add_le _ _
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at htri
    nlinarith
  · rw [map_add, map_smul, map_smul, smul_add, smul_add]
    have hc : a • c + b • c = c := by rw [← add_smul, hab, one_smul]
    calc c + (a • E.toEuclideanLin u + b • E.toEuclideanLin v)
        = (a • c + b • c) + (a • E.toEuclideanLin u + b • E.toEuclideanLin v) := by rw [hc]
      _ = (a • c + a • E.toEuclideanLin u) + (b • c + b • E.toEuclideanLin v) := by abel

/-- Every quadratic ellipsoid `Matrix.quadraticEllipsoid c P` is closed (for any `P : Matrix n n ℝ`,
including positive definite `P`). -/
theorem isClosed_quadraticEllipsoid [DecidableEq n] (c : EuclideanSpace ℝ n) (P : Matrix n n ℝ) :
    IsClosed (quadraticEllipsoid c P) := by
  rw [quadraticEllipsoid_def]
  have hcont_lin : Continuous (fun x : EuclideanSpace ℝ n ↦ P⁻¹.toEuclideanLin (x - c)) :=
    (LinearMap.continuous_of_finiteDimensional P⁻¹.toEuclideanLin).comp
      (continuous_id.sub continuous_const)
  have hcont : Continuous (fun x : EuclideanSpace ℝ n ↦ ⟪x - c, P⁻¹.toEuclideanLin (x - c)⟫_ℝ) :=
    (continuous_id.sub continuous_const).inner hcont_lin
  exact isClosed_le hcont continuous_const

/-- Every quadratic ellipsoid with positive definite shape matrix `P` is compact. -/
theorem isCompact_quadraticEllipsoid [DecidableEq n] (c : EuclideanSpace ℝ n) {P : Matrix n n ℝ}
    (hP : P.PosDef) : IsCompact (quadraticEllipsoid c P) := by
  obtain ⟨E, hE⟩ := exists_factor_mul_transpose_self hP
  rw [quadraticEllipsoid_eq_factorizedEllipsoid c hP hE, factorizedEllipsoid_def]
  have hcont : Continuous (fun u : EuclideanSpace ℝ n ↦ c + E.toEuclideanLin u) :=
    continuous_const.add (LinearMap.continuous_of_finiteDimensional E.toEuclideanLin)
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ n) 1).image hcont

/-- Loewner monotonicity of quadratic ellipsoids: if `0 < P₁ ≤ P₂`, then
`quadraticEllipsoid c P₁ ⊆ quadraticEllipsoid c P₂`. -/
theorem quadraticEllipsoid_mono [DecidableEq n] (c : EuclideanSpace ℝ n) {P₁ P₂ : Matrix n n ℝ}
    (hP₁ : P₁.PosDef) (hle : P₁ ≤ P₂) :
    quadraticEllipsoid c P₁ ⊆ quadraticEllipsoid c P₂ := by
  have hinv : P₂⁻¹ ≤ P₁⁻¹ := hP₁.inv_le_inv hle
  intro x hx
  rw [mem_quadraticEllipsoid_iff_dotProduct] at hx ⊢
  have hdiff : 0 ≤ (x - c).ofLp ⬝ᵥ (P₁⁻¹ - P₂⁻¹) *ᵥ (x - c).ofLp := by
    simpa only [star_trivial] using (Matrix.le_iff.mp hinv).dotProduct_mulVec_nonneg (x - c).ofLp
  rw [sub_mulVec, dotProduct_sub] at hdiff
  linarith

end Ellipsoids

section EllipsoidLMI

variable {n : Type*}

/-- Block linear matrix inequality representation of an ellipsoid membership constraint:
`ellipsoidLMI P v = fromBlocks (-P) (replicateCol Unit v.ofLp) (replicateRow Unit v.ofLp) (-1)`. -/
def ellipsoidLMI (P : Matrix n n ℝ) (v : EuclideanSpace ℝ n) :
    Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ :=
  fromBlocks (-P) (replicateCol Unit v.ofLp) (replicateRow Unit v.ofLp) (-1)

/-- Definitional expansion of `Matrix.ellipsoidLMI`. -/
lemma ellipsoidLMI_def (P : Matrix n n ℝ) (v : EuclideanSpace ℝ n) :
    ellipsoidLMI P v =
      fromBlocks (-P) (replicateCol Unit v.ofLp) (replicateRow Unit v.ofLp) (-1) := by
  rfl

private lemma replicateRow_mul_inv_mul_replicateCol [Fintype n] [DecidableEq n]
    (P : Matrix n n ℝ) (v : EuclideanSpace ℝ n) :
    replicateRow Unit v.ofLp * P⁻¹ * replicateCol Unit v.ofLp =
      Matrix.of fun (_ : Unit) (_ : Unit) ↦ ⟪v, P⁻¹.toEuclideanLin v⟫_ℝ := by
  ext ⟨⟩ ⟨⟩
  rw [Matrix.mul_assoc, ← replicateCol_mulVec, replicateRow_mul_replicateCol_apply,
    Matrix.of_apply, inner_toEuclideanLin_eq_dotProduct]

/-- **Ellipsoid LMI equivalence (non-strict)**: for positive definite `P`,
`ellipsoidLMI P v ≤ 0` if and only if `⟪v, P⁻¹.toEuclideanLin v⟫_ℝ ≤ 1`. -/
theorem ellipsoidLMI_le_zero_iff [Fintype n] [DecidableEq n] {P : Matrix n n ℝ} (hP : P.PosDef)
    (v : EuclideanSpace ℝ n) :
    ellipsoidLMI P v ≤ 0 ↔ ⟪v, P⁻¹.toEuclideanLin v⟫_ℝ ≤ 1 := by
  rw [ellipsoidLMI_def, ← transpose_replicateCol]
  rw [fromBlocks_le_zero_iff_of_posDef₁₁ hP (replicateCol Unit v.ofLp) (-1)]
  rw [transpose_replicateCol, replicateRow_mul_inv_mul_replicateCol,
    le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
  constructor
  · rintro ⟨-, hall⟩
    have h1 := hall (fun _ ↦ 1)
    simp only [dotProduct, mulVec, Fintype.sum_unique, Matrix.add_apply, Matrix.neg_apply,
      Matrix.one_apply_eq, Matrix.of_apply, mul_one, one_mul] at h1
    linarith
  · intro hv
    refine ⟨?_, fun x ↦ ?_⟩
    · ext ⟨⟩ ⟨⟩; rfl
    · simp only [dotProduct, mulVec, Fintype.sum_unique, Matrix.add_apply, Matrix.neg_apply,
        Matrix.one_apply_eq, Matrix.of_apply]
      have hsq : 0 ≤ x () * x () := mul_self_nonneg (x ())
      nlinarith

/-- **Ellipsoid LMI equivalence (strict)**: for positive definite `P`,
`(-ellipsoidLMI P v).PosDef` if and only if `⟪v, P⁻¹.toEuclideanLin v⟫_ℝ < 1`. -/
theorem neg_ellipsoidLMI_posDef_iff [Fintype n] [DecidableEq n] {P : Matrix n n ℝ} (hP : P.PosDef)
    (v : EuclideanSpace ℝ n) :
    (-ellipsoidLMI P v).PosDef ↔ ⟪v, P⁻¹.toEuclideanLin v⟫_ℝ < 1 := by
  rw [ellipsoidLMI_def, ← transpose_replicateCol]
  rw [neg_fromBlocks_posDef_iff_of_posDef₁₁ hP (replicateCol Unit v.ofLp) (-1)]
  rw [transpose_replicateCol, replicateRow_mul_inv_mul_replicateCol, posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨-, hpos⟩
    have hne : (fun _ : Unit ↦ (1 : ℝ)) ≠ 0 := fun h ↦ one_ne_zero (congrFun h ())
    have h1 := hpos hne
    simp only [star_trivial, dotProduct, mulVec, Fintype.sum_unique, Matrix.neg_apply,
      Matrix.add_apply, Matrix.one_apply_eq, Matrix.of_apply, mul_one, one_mul] at h1
    linarith
  · intro hv
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [isHermitian_iff_isSymm]
      ext ⟨⟩ ⟨⟩; rfl
    · have hx0 : x () ≠ 0 := fun h0 ↦ hx (funext fun ⟨⟩ ↦ h0)
      have hsq : 0 < x () * x () := mul_self_pos.mpr hx0
      simp only [star_trivial, dotProduct, mulVec, Fintype.sum_unique, Matrix.neg_apply,
        Matrix.add_apply, Matrix.one_apply_eq, Matrix.of_apply]
      nlinarith

/-- Affinity of `Matrix.ellipsoidLMI` under convex combinations `(1 - t) • · + t • ·`. -/
theorem ellipsoidLMI_one_sub_smul_add_smul (P₁ P₂ : Matrix n n ℝ)
    (v₁ v₂ : EuclideanSpace ℝ n) (t : ℝ) :
    ellipsoidLMI ((1 - t) • P₁ + t • P₂) ((1 - t) • v₁ + t • v₂) =
      (1 - t) • ellipsoidLMI P₁ v₁ + t • ellipsoidLMI P₂ v₂ := by
  ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [ellipsoidLMI_def] <;> ring

/-- Joint convexity of the non-strict ellipsoid containment LMI in `(P, e)`: the set
`{(P, e) | P.PosDef ∧ ellipsoidLMI P (z - e) ≤ 0}` is convex. -/
theorem convex_setOf_ellipsoidLMI_le_zero (z : EuclideanSpace ℝ n) :
    Convex ℝ {pe : Matrix n n ℝ × EuclideanSpace ℝ n |
      pe.1.PosDef ∧ ellipsoidLMI pe.1 (z - pe.2) ≤ 0} := by
  rintro ⟨P₁, e₁⟩ ⟨hP₁, hL₁⟩ ⟨P₂, e₂⟩ ⟨hP₂, hL₂⟩ a b ha hb hab
  obtain rfl : a = 1 - b := by linarith
  have hbIcc : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  refine ⟨hP₁.one_sub_smul_add_smul hP₂ hbIcc, ?_⟩
  have hz : z - ((1 - b) • e₁ + b • e₂) = (1 - b) • (z - e₁) + b • (z - e₂) := by
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [Prod.snd_add, Prod.fst_add, Prod.smul_fst, Prod.smul_snd, Prod.smul_fst, Prod.smul_snd, hz,
    ellipsoidLMI_one_sub_smul_add_smul]
  exact one_sub_smul_add_smul_le_zero hL₁ hL₂ hbIcc

/-- Joint convexity of the strict ellipsoid containment LMI in `(P, e)`: the set
`{(P, e) | P.PosDef ∧ (-ellipsoidLMI P (z - e)).PosDef}` is convex. -/
theorem convex_setOf_neg_ellipsoidLMI_posDef (z : EuclideanSpace ℝ n) :
    Convex ℝ {pe : Matrix n n ℝ × EuclideanSpace ℝ n |
      pe.1.PosDef ∧ (-ellipsoidLMI pe.1 (z - pe.2)).PosDef} := by
  rintro ⟨P₁, e₁⟩ ⟨hP₁, hL₁⟩ ⟨P₂, e₂⟩ ⟨hP₂, hL₂⟩ a b ha hb hab
  obtain rfl : a = 1 - b := by linarith
  have hbIcc : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  refine ⟨hP₁.one_sub_smul_add_smul hP₂ hbIcc, ?_⟩
  have hz : z - ((1 - b) • e₁ + b • e₂) = (1 - b) • (z - e₁) + b • (z - e₂) := by
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [Prod.snd_add, Prod.fst_add, Prod.smul_fst, Prod.smul_snd, Prod.smul_fst, Prod.smul_snd, hz,
    ellipsoidLMI_one_sub_smul_add_smul]
  exact convex_setOf_neg_posDef hL₁ hL₂ (sub_nonneg.mpr hbIcc.2) hbIcc.1 (sub_add_cancel 1 b)

end EllipsoidLMI

/-! ### Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

/-- Positive witness for `Matrix.IsNullspaceMatrix` on `Fin 2`: for the first-coordinate projection
`Ψ = Matrix.of ![![1, 0]]`, the second standard basis column `Ψ_perp = Matrix.of ![![0], ![1]]` is a
nullspace matrix. -/
theorem exists_isNullspaceMatrix_fin_two :
    ∃ (Ψ : Matrix (Fin 1) (Fin 2) ℝ) (Ψ_perp : Matrix (Fin 2) (Fin 1) ℝ),
      IsNullspaceMatrix Ψ Ψ_perp := by
  let Ψ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  let Ψ_perp : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
  refine ⟨Ψ, Ψ_perp, ?_, ?_⟩
  · ext i j
    fin_cases i; fin_cases j
    simp [Ψ, Ψ_perp, Matrix.mul_apply, Fin.sum_univ_two]
  · intro x hx
    have hx0 : x 0 = 0 := by
      have h0 := congrFun hx 0
      simpa [Ψ, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    refine ⟨fun _ ↦ x 1, ?_⟩
    ext i
    fin_cases i
    · simp [Ψ_perp, Matrix.mulVec, dotProduct, hx0]
    · simp [Ψ_perp, Matrix.mulVec, dotProduct]

/-- Negative witness for `Matrix.IsNullspaceMatrix` on `Fin 2`: the zero matrix fails to span the
nontrivial kernel of `Ψ = Matrix.of ![![1, 0]]`. -/
theorem exists_not_isNullspaceMatrix_fin_two :
    ∃ (Ψ : Matrix (Fin 1) (Fin 2) ℝ) (Ψ_perp : Matrix (Fin 2) (Fin 1) ℝ),
      ¬ IsNullspaceMatrix Ψ Ψ_perp := by
  let Ψ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  refine ⟨Ψ, 0, fun h ↦ ?_⟩
  have hx : Ψ *ᵥ ![0, 1] = 0 := by
    ext i; fin_cases i
    simp [Ψ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  obtain ⟨z, hz⟩ := h.exists_mulVec_eq hx
  have h1 := congrFun hz 1
  simp at h1

/-- Nontrivial `Fin 2` witness for `Matrix.fromBlocks_le_zero_iff_of_posDef₁₁`: taking `A = 1`,
`B = 1`, and `C = -1` satisfies `fromBlocks (-A) B Bᵀ C ≤ 0` and `C + Bᵀ * A⁻¹ * B = 0 ≤ 0`. -/
theorem exists_fromBlocks_le_zero_witness_fin_two :
    ∃ (A B C : Matrix (Fin 2) (Fin 2) ℝ),
      A.PosDef ∧ fromBlocks (-A) B Bᵀ C ≤ 0 ∧ C + Bᵀ * A⁻¹ * B ≤ 0 := by
  refine ⟨1, 1, -1, PosDef.one, ?_, ?_⟩
  · rw [fromBlocks_le_zero_iff_of_posDef₁₁ PosDef.one 1 (-1)]
    simp
  · simp

/-- Nontrivial `Fin 2` witness for `Matrix.quadraticEllipsoid_eq_factorizedEllipsoid` with a
non-identity diagonal positive-definite matrix `P = diagonal ![4, 9]` and factor
`E = diagonal ![2, 3]`. -/
theorem exists_quadraticEllipsoid_eq_factorizedEllipsoid_fin_two :
    ∃ (P E : Matrix (Fin 2) (Fin 2) ℝ),
      P.PosDef ∧ P = E * Eᵀ ∧
        quadraticEllipsoid (0 : EuclideanSpace ℝ (Fin 2)) P =
          factorizedEllipsoid (0 : EuclideanSpace ℝ (Fin 2)) E := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 9]
  let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
  have hP : P.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hE : P = E * Eᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, E, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  exact ⟨P, E, hP, hE, quadraticEllipsoid_eq_factorizedEllipsoid 0 hP hE⟩

/-- Nontrivial `Fin 2` witness separating strict and non-strict ellipsoid LMIs: for `P = 1`,
`v = 0` satisfies `(-ellipsoidLMI P v).PosDef`, whereas the unit vector `e₀ = (1, 0)` satisfies
`ellipsoidLMI P e₀ ≤ 0` and `¬ (-ellipsoidLMI P e₀).PosDef`. -/
theorem exists_ellipsoidLMI_strict_and_boundary_fin_two :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (v₀ v₁ : EuclideanSpace ℝ (Fin 2)),
      P.PosDef ∧ (-ellipsoidLMI P v₀).PosDef ∧
        ellipsoidLMI P v₁ ≤ 0 ∧ ¬ (-ellipsoidLMI P v₁).PosDef := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := 1
  let v₀ : EuclideanSpace ℝ (Fin 2) := 0
  let v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hP : P.PosDef := PosDef.one
  have hv₁ : ⟪v₁, P⁻¹.toEuclideanLin v₁⟫_ℝ = 1 := by
    rw [inner_toEuclideanLin_eq_dotProduct]
    simp [P, v₁, dotProduct, Fin.sum_univ_two]
  refine ⟨P, v₀, v₁, hP, ?_, ?_, ?_⟩
  · rw [neg_ellipsoidLMI_posDef_iff hP]
    simp [v₀]
  · rw [ellipsoidLMI_le_zero_iff hP, hv₁]
  · rw [neg_ellipsoidLMI_posDef_iff hP, hv₁]
    exact lt_irrefl 1

end Witnesses

end Matrix
