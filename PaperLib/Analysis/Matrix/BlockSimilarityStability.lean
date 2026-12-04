module

public import PaperLib.Analysis.Matrix.SimilarityNorm
public import PaperLib.Analysis.Matrix.StrongStability
public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Kronecker Operator Norms and Block-Diagonal Two-by-Two Similarity Stability

For real matrices under the Euclidean $\ell^2$ operator norm (`Matrix.Norms.L2Operator`) and their
Kronecker lifts $A \otimes I_E$ on $\ell^2(\iota, E)$ over an arbitrary real inner product space
`E`, this module develops:

1. **Universal Kronecker $\ell^2$ operator-norm bounds**: the positive-semidefiniteness
   certificate `‖A‖ ^ 2 • 1 - Aᵀ * A ≥ 0` and the universal bounds
   `‖kronIdMap A x‖ ≤ ‖A‖ * ‖x‖` and `‖kronIdCLM A‖ ≤ ‖A‖`, plus identity and composition laws
   for `Matrix.kronIdCLM`.
2. **Fiberwise $2 \times 2$ block-diagonal matrices**: `Matrix.diagTwoByTwoBlock` on `κ ⊕ κ` and
   its $2 \times 2$ fiber `Matrix.diagTwoByTwoFiber`, with block-entry, multiplication,
   determinant, unit-determinant, characteristic polynomial, and $\ell^2$ operator-norm API.
3. **Real similarity contraction for $2 \times 2$ and block-diagonal matrices**: every real
   $2 \times 2$ matrix or `diagTwoByTwoBlock` whose complex spectrum lies in the open unit disk
   is real-similar to a strict $\ell^2$ contraction `Γ` (`‖Γ‖ < 1`), handling distinct real
   eigenvalues, complex-conjugate eigenvalues via `Matrix.realModalBlock`, and defective repeated
   eigenvalues uniformly for both empty and nonempty finite index types `κ`.
4. **Kronecker-lifted contractions and strong stability**: lifting the contraction similarity to
   `kronIdCLM` on `PiLp 2 (fun _ : κ ⊕ κ ↦ E)` and certifying `Matrix.IsStrongStable`, alongside
   non-vacuity and sharpness witnesses across all three spectral regimes and at the unit circle.

## Main declarations

- `Matrix.posSemidef_l2_opNorm_sq_smul_one_sub_transpose_mul`,
  `Matrix.norm_kronIdMap_le_l2_opNorm`, `Matrix.norm_kronIdCLM_le_l2_opNorm`,
  `Matrix.kronIdCLM_id`, `Matrix.kronIdCLM_mul`.
- `Matrix.diagTwoByTwoFiber`, `Matrix.diagTwoByTwoFiber_def`, `Matrix.diagTwoByTwoFiber_apply`,
  `Matrix.det_diagTwoByTwoFiber`, `Matrix.diagTwoByTwoBlock`, `Matrix.diagTwoByTwoBlock_def`,
  `Matrix.diagTwoByTwoBlock_apply_inl_inl`, `Matrix.diagTwoByTwoBlock_apply_inl_inr`,
  `Matrix.diagTwoByTwoBlock_apply_inr_inl`, `Matrix.diagTwoByTwoBlock_apply_inr_inr`,
  `Matrix.diagTwoByTwoBlock_zero`, `Matrix.diagTwoByTwoBlock_one`, `Matrix.diagTwoByTwoBlock_map`,
  `Matrix.diagTwoByTwoBlock_mul`, `Matrix.diagTwoByTwoBlock_mul_eq_mul_of_fiber`,
  `Matrix.det_diagTwoByTwoBlock`, `Matrix.diagTwoByTwoBlock_det_isUnit_iff`,
  `Matrix.charpoly_diagTwoByTwoBlock`, `Matrix.l2_opNorm_diagTwoByTwoBlock_le`.
- `Matrix.aeval_charpoly_eq_zero_of_mulVec`,
  `Matrix.exists_realSimilarity_contraction_of_twoByTwo`,
  `Matrix.exists_realSimilarity_contraction_of_twoByTwo_of_charpoly`,
  `Matrix.exists_realSimilarity_contraction_diagBlocks`,
  `Matrix.exists_realSimilarity_contraction_diagBlocks_of_charpoly`,
  `Matrix.exists_kronIdCLM_similarity_contraction_diagBlocks`,
  `Matrix.exists_kronIdCLM_similarity_contraction_diagBlocks_of_charpoly`,
  `Matrix.isStrongStable_diagBlocks`, `Matrix.isStrongStable_diagBlocks_of_charpoly`.
- `Matrix.exists_realSimilarity_contraction_distinctReal_finTwo`,
  `Matrix.exists_realSimilarity_contraction_complexModal_finTwo`,
  `Matrix.exists_realSimilarity_contraction_jordanBlockTwo_half`,
  `Matrix.isStrongStable_mixedDiagBlocks_witness`,
  `Matrix.not_exists_realSimilarity_contraction_unitEigenvalue`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace

namespace Matrix

noncomputable section BlockSimilarityStability

/-! ### 1. Universal Kronecker `ℓ₂` Operator-Norm Bounds -/

section KroneckerNorm

/-- For any finite-dimensional real matrix `A : Matrix ι' ι ℝ`, the Gram deficit
`‖A‖ ^ 2 • 1 - Aᵀ * A` is positive semidefinite. -/
theorem posSemidef_l2_opNorm_sq_smul_one_sub_transpose_mul
    {ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι] (A : Matrix ι' ι ℝ) :
    (‖A‖ ^ 2 • (1 : Matrix ι ι ℝ) - Aᵀ * A).PosSemidef := by
  have hHerm : (‖A‖ ^ 2 • (1 : Matrix ι ι ℝ) - Aᵀ * A).IsHermitian := by
    refine (isHermitian_one.smul (IsSelfAdjoint.all (‖A‖ ^ 2))).sub ?_
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact isHermitian_conjTranspose_mul_self A
  refine PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
  rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  let y : EuclideanSpace ℝ ι' := (EuclideanSpace.equiv ι' ℝ).symm (A *ᵥ x.ofLp)
  have hvv : v ⬝ᵥ v = ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [x, dotProduct, sq]
  have hyy : (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = ‖y‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [y, x, dotProduct, sq]
  have hle : ‖y‖ ≤ ‖A‖ * ‖x‖ := A.l2_opNorm_mulVec x
  have hsq : ‖y‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖x‖ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg y) hle 2
  rw [hvv, hyy]
  linarith

/-- Universal Kronecker linear-map norm bound on `PiLp 2 (fun _ : ι ↦ E)` for any real inner
product space `E`: `‖kronIdMap A x‖ ≤ ‖A‖ * ‖x‖`. -/
theorem norm_kronIdMap_le_l2_opNorm
    {E ι ι' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] [Fintype ι'] [DecidableEq ι]
    (A : Matrix ι' ι ℝ) (x : PiLp 2 fun _ : ι ↦ E) :
    ‖kronIdMap A x‖ ≤ ‖A‖ * ‖x‖ :=
  norm_kronIdMap_le_of_mul_transpose (norm_nonneg A)
    (posSemidef_l2_opNorm_sq_smul_one_sub_transpose_mul A) x

/-- Universal Kronecker continuous-linear-map operator-norm bound on `PiLp 2` over any real inner
product space `E`: `‖kronIdCLM (E := E) A‖ ≤ ‖A‖`. -/
theorem norm_kronIdCLM_le_l2_opNorm
    {E ι ι' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] [Fintype ι'] [DecidableEq ι] (A : Matrix ι' ι ℝ) :
    ‖kronIdCLM (E := E) A‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ by
    rw [kronIdCLM_apply]
    exact norm_kronIdMap_le_l2_opNorm A x

/-- Identity law for `Matrix.kronIdCLM`: `kronIdCLM (E := E) (1 : Matrix ι ι ℝ) = 1`. -/
theorem kronIdCLM_id {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] [DecidableEq ι] :
    kronIdCLM (E := E) (1 : Matrix ι ι ℝ) = 1 := by
  ext x i
  simp [kronIdCLM_apply]

/-- Multiplicative composition law for `Matrix.kronIdCLM` on square matrices:
`kronIdCLM (E := E) (A * B) = kronIdCLM (E := E) A * kronIdCLM (E := E) B`. -/
theorem kronIdCLM_mul {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (A B : Matrix ι ι ℝ) :
    kronIdCLM (E := E) (A * B) = kronIdCLM (E := E) A * kronIdCLM (E := E) B := by
  ext x i
  simp only [mul_apply_eq_comp, kronIdCLM_apply, kronIdMap_mul, LinearMap.comp_apply]

end KroneckerNorm

/-! ### 2. Fiberwise `2 × 2` Block-Diagonal Matrices -/

section DiagTwoByTwoBlock

/-- The `i`-th `2 × 2` fiber matrix `Matrix.of ![![a i, b i], ![c i, d i]]` extracted from
`diagTwoByTwoBlock a b c d`. -/
def diagTwoByTwoFiber {κ R : Type*} (a b c d : κ → R) (i : κ) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![a i, b i], ![c i, d i]]

/-- Unfolded definition of `Matrix.diagTwoByTwoFiber`. -/
theorem diagTwoByTwoFiber_def {κ R : Type*} (a b c d : κ → R) (i : κ) :
    diagTwoByTwoFiber a b c d i = Matrix.of ![![a i, b i], ![c i, d i]] := by rfl

/-- Entrywise evaluation of `Matrix.diagTwoByTwoFiber`. -/
@[simp, grind =]
theorem diagTwoByTwoFiber_apply {κ R : Type*} (a b c d : κ → R) (i : κ) (r s : Fin 2) :
    diagTwoByTwoFiber a b c d i r s = ![![a i, b i], ![c i, d i]] r s := by rfl

/-- Determinant of a `2 × 2` fiber `diagTwoByTwoFiber a b c d i`. -/
@[simp, grind =]
theorem det_diagTwoByTwoFiber {κ R : Type*} [CommRing R] (a b c d : κ → R) (i : κ) :
    (diagTwoByTwoFiber a b c d i).det = a i * d i - b i * c i := by
  simp [diagTwoByTwoFiber_def, Matrix.det_fin_two]

/-- A `2 × 2` block matrix over `κ ⊕ κ` whose four `κ × κ` blocks are diagonal matrices
`diagonal a`, `diagonal b`, `diagonal c`, and `diagonal d`. -/
def diagTwoByTwoBlock {κ R : Type*} [DecidableEq κ] [Zero R] (a b c d : κ → R) :
    Matrix (κ ⊕ κ) (κ ⊕ κ) R :=
  Matrix.fromBlocks (diagonal a) (diagonal b) (diagonal c) (diagonal d)

/-- Unfolded definition of `Matrix.diagTwoByTwoBlock`. -/
theorem diagTwoByTwoBlock_def {κ R : Type*} [DecidableEq κ] [Zero R] (a b c d : κ → R) :
    diagTwoByTwoBlock a b c d =
      Matrix.fromBlocks (diagonal a) (diagonal b) (diagonal c) (diagonal d) := by rfl

/-- Top-left block entry of `Matrix.diagTwoByTwoBlock`. -/
@[simp, grind =]
theorem diagTwoByTwoBlock_apply_inl_inl {κ R : Type*} [DecidableEq κ] [Zero R]
    (a b c d : κ → R) (i j : κ) :
    diagTwoByTwoBlock a b c d (Sum.inl i) (Sum.inl j) = if i = j then a i else 0 := by
  simp [diagTwoByTwoBlock_def, diagonal_apply]

/-- Top-right block entry of `Matrix.diagTwoByTwoBlock`. -/
@[simp, grind =]
theorem diagTwoByTwoBlock_apply_inl_inr {κ R : Type*} [DecidableEq κ] [Zero R]
    (a b c d : κ → R) (i j : κ) :
    diagTwoByTwoBlock a b c d (Sum.inl i) (Sum.inr j) = if i = j then b i else 0 := by
  simp [diagTwoByTwoBlock_def, diagonal_apply]

/-- Bottom-left block entry of `Matrix.diagTwoByTwoBlock`. -/
@[simp, grind =]
theorem diagTwoByTwoBlock_apply_inr_inl {κ R : Type*} [DecidableEq κ] [Zero R]
    (a b c d : κ → R) (i j : κ) :
    diagTwoByTwoBlock a b c d (Sum.inr i) (Sum.inl j) = if i = j then c i else 0 := by
  simp [diagTwoByTwoBlock_def, diagonal_apply]

/-- Bottom-right block entry of `Matrix.diagTwoByTwoBlock`. -/
@[simp, grind =]
theorem diagTwoByTwoBlock_apply_inr_inr {κ R : Type*} [DecidableEq κ] [Zero R]
    (a b c d : κ → R) (i j : κ) :
    diagTwoByTwoBlock a b c d (Sum.inr i) (Sum.inr j) = if i = j then d i else 0 := by
  simp [diagTwoByTwoBlock_def, diagonal_apply]

/-- Zero `diagTwoByTwoBlock` equals `0`. -/
@[simp, grind =]
theorem diagTwoByTwoBlock_zero {κ R : Type*} [DecidableEq κ] [Zero R] :
    diagTwoByTwoBlock (0 : κ → R) 0 0 0 = 0 := by
  ext (i | i) (j | j) <;> simp

/-- Identity `diagTwoByTwoBlock` equals `1`. -/
@[simp, grind =]
theorem diagTwoByTwoBlock_one {κ R : Type*} [DecidableEq κ] [Zero R] [One R] :
    diagTwoByTwoBlock (fun _ : κ ↦ (1 : R)) 0 0 (fun _ ↦ 1) = 1 := by
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

/-- Mapping a zero-preserving function entrywise across `Matrix.diagTwoByTwoBlock`. -/
theorem diagTwoByTwoBlock_map {κ R S : Type*} [DecidableEq κ] [Zero R] [Zero S]
    (a b c d : κ → R) (f : R → S) (hf : f 0 = 0) :
    (diagTwoByTwoBlock a b c d).map f =
      diagTwoByTwoBlock (f ∘ a) (f ∘ b) (f ∘ c) (f ∘ d) := by
  ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp [hij, hf]

/-- Matrix multiplication of two `diagTwoByTwoBlock` matrices reduces fiberwise. -/
theorem diagTwoByTwoBlock_mul {κ R : Type*} [Fintype κ] [DecidableEq κ]
    [NonUnitalNonAssocSemiring R] (a b c d a' b' c' d' : κ → R) :
    diagTwoByTwoBlock a b c d * diagTwoByTwoBlock a' b' c' d' =
      diagTwoByTwoBlock (fun i ↦ a i * a' i + b i * c' i)
        (fun i ↦ a i * b' i + b i * d' i) (fun i ↦ c i * a' i + d i * c' i)
        (fun i ↦ c i * b' i + d i * d' i) := by
  simp only [diagTwoByTwoBlock_def, fromBlocks_multiply, diagonal_mul_diagonal, diagonal_add]

/-- Fiberwise intertwining `M_i * O_i = O_i * Γ_i` implies global block intertwining
`diagTwoByTwoBlock a b c d * diagTwoByTwoBlock o00 o01 o10 o11 = ...`. -/
theorem diagTwoByTwoBlock_mul_eq_mul_of_fiber {κ R : Type*} [Fintype κ] [DecidableEq κ]
    [NonUnitalNonAssocSemiring R]
    {a b c d o00 o01 o10 o11 g00 g01 g10 g11 : κ → R}
    (hf : ∀ i : κ,
      diagTwoByTwoFiber a b c d i * diagTwoByTwoFiber o00 o01 o10 o11 i =
        diagTwoByTwoFiber o00 o01 o10 o11 i * diagTwoByTwoFiber g00 g01 g10 g11 i) :
    diagTwoByTwoBlock a b c d * diagTwoByTwoBlock o00 o01 o10 o11 =
      diagTwoByTwoBlock o00 o01 o10 o11 * diagTwoByTwoBlock g00 g01 g10 g11 := by
  rw [diagTwoByTwoBlock_mul, diagTwoByTwoBlock_mul]
  have h00 : ∀ i, a i * o00 i + b i * o10 i = o00 i * g00 i + o01 i * g10 i := fun i ↦ by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun (hf i) 0) 0
  have h01 : ∀ i, a i * o01 i + b i * o11 i = o00 i * g01 i + o01 i * g11 i := fun i ↦ by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun (hf i) 0) 1
  have h10 : ∀ i, c i * o00 i + d i * o10 i = o10 i * g00 i + o11 i * g10 i := fun i ↦ by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun (hf i) 1) 0
  have h11 : ∀ i, c i * o01 i + d i * o11 i = o10 i * g01 i + o11 i * g11 i := fun i ↦ by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun (hf i) 1) 1
  simp only [funext h00, funext h01, funext h10, funext h11]

private def sumEquivProdFinTwo (κ : Type*) : κ ⊕ κ ≃ Fin 2 × κ where
  toFun := Sum.elim (fun i ↦ (0, i)) (fun i ↦ (1, i))
  invFun p := if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  left_inv x := by cases x <;> simp
  right_inv p := by rcases p with ⟨r, i⟩; fin_cases r <;> rfl

private lemma reindex_diagTwoByTwoBlock {κ R : Type*} [DecidableEq κ] [Zero R]
    (a b c d : κ → R) :
    (diagTwoByTwoBlock a b c d).reindex (sumEquivProdFinTwo κ) (sumEquivProdFinTwo κ) =
      blockDiagonal (diagTwoByTwoFiber a b c d) := by
  ext ⟨r, i⟩ ⟨s, j⟩
  fin_cases r <;> fin_cases s <;> by_cases hij : i = j <;>
    simp [sumEquivProdFinTwo, blockDiagonal_apply, hij]

/-- Determinant of `diagTwoByTwoBlock a b c d` as the product of the `2 × 2` fiber
determinants `∏ i : κ, (a i * d i - b i * c i)`. -/
@[simp, grind =]
theorem det_diagTwoByTwoBlock {κ R : Type*} [Fintype κ] [DecidableEq κ] [CommRing R]
    (a b c d : κ → R) :
    (diagTwoByTwoBlock a b c d).det = ∏ i : κ, (a i * d i - b i * c i) := by
  classical
  let _ : LinearOrder κ := LinearOrder.lift' (Fintype.equivFin κ) (Fintype.equivFin κ).injective
  have hre := congrArg Matrix.det (reindex_diagTwoByTwoBlock a b c d)
  rw [Matrix.det_reindex_self] at hre
  rw [hre, (blockTriangular_blockDiagonal (diagTwoByTwoFiber a b c d)).det_fintype]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  let e : { p : Fin 2 × κ // p.2 = i } ≃ Fin 2 :=
    { toFun := fun p ↦ p.1.1
      invFun := fun r ↦ ⟨(r, i), rfl⟩
      left_inv := fun ⟨⟨r, j⟩, hj⟩ ↦ by subst hj; rfl
      right_inv := fun _ ↦ rfl }
  have hsub : ((blockDiagonal (diagTwoByTwoFiber a b c d)).toSquareBlock Prod.snd i).reindex e e =
      diagTwoByTwoFiber a b c d i := by
    ext r s; simp [e, toSquareBlock_def, blockDiagonal_apply]
  rw [← det_diagTwoByTwoFiber a b c d i, ← hsub, Matrix.det_reindex_self]

/-- A `diagTwoByTwoBlock` matrix over a commutative ring has unit determinant if and only if
every `2 × 2` fiber determinant `a i * d i - b i * c i` is a unit. -/
theorem diagTwoByTwoBlock_det_isUnit_iff {κ R : Type*} [Fintype κ] [DecidableEq κ] [CommRing R]
    (a b c d : κ → R) :
    IsUnit (diagTwoByTwoBlock a b c d).det ↔ ∀ i : κ, IsUnit (a i * d i - b i * c i) := by
  rw [det_diagTwoByTwoBlock, IsUnit.prod_iff]
  simp

/-- Characteristic polynomial of `diagTwoByTwoBlock a b c d` as the product of the
characteristic polynomials of its `2 × 2` fibers. -/
theorem charpoly_diagTwoByTwoBlock {κ R : Type*} [Fintype κ] [DecidableEq κ] [CommRing R]
    (a b c d : κ → R) :
    (diagTwoByTwoBlock a b c d).charpoly =
      ∏ i : κ, (diagTwoByTwoFiber a b c d i).charpoly := by
  have hcm : (diagTwoByTwoBlock a b c d).charmatrix =
      diagTwoByTwoBlock (fun i ↦ Polynomial.X - Polynomial.C (a i))
        (fun i ↦ -Polynomial.C (b i)) (fun i ↦ -Polynomial.C (c i))
        (fun i ↦ Polynomial.X - Polynomial.C (d i)) := by
    ext (i | i) (j | j) <;> by_cases hij : i = j <;>
      simp [charmatrix, scalar_apply, hij]
  rw [charpoly, hcm, det_diagTwoByTwoBlock]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [charpoly, Matrix.det_fin_two]
  simp [charmatrix]

/-- Euclidean `ℓ₂` operator-norm bound for `diagTwoByTwoBlock`: if `0 ≤ r` and every `2 × 2`
fiber has `‖diagTwoByTwoFiber g00 g01 g10 g11 i‖ ≤ r`, then
`‖diagTwoByTwoBlock g00 g01 g10 g11‖ ≤ r`. -/
theorem l2_opNorm_diagTwoByTwoBlock_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (g00 g01 g10 g11 : κ → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hle : ∀ i : κ, ‖diagTwoByTwoFiber g00 g01 g10 g11 i‖ ≤ r) :
    ‖diagTwoByTwoBlock g00 g01 g10 g11‖ ≤ r := by
  refine l2_opNorm_le_of_forall_norm_toEuclideanLin_le hr fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg x))).mp ?_
  let M := diagTwoByTwoBlock g00 g01 g10 g11
  have hx : ‖x‖ ^ 2 = ∑ i : κ, (x (Sum.inl i) ^ 2 + x (Sum.inr i) ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    simp only [Real.norm_eq_abs, sq_abs]
  have hMx : ‖M.toEuclideanLin x‖ ^ 2 = ∑ i : κ,
      ((g00 i * x (Sum.inl i) + g01 i * x (Sum.inr i)) ^ 2 +
        (g10 i * x (Sum.inl i) + g11 i * x (Sum.inr i)) ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hL : M.toEuclideanLin x (Sum.inl i) =
        g00 i * x (Sum.inl i) + g01 i * x (Sum.inr i) := by
      simp [M, toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hR : M.toEuclideanLin x (Sum.inr i) =
        g10 i * x (Sum.inl i) + g11 i * x (Sum.inr i) := by
      simp [M, toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp only [Real.norm_eq_abs, sq_abs, hL, hR]
  rw [hMx, mul_pow, hx, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let xi : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x (Sum.inl i), x (Sum.inr i)]
  have hxi_sq : ‖xi‖ ^ 2 = x (Sum.inl i) ^ 2 + x (Sum.inr i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [xi, Real.norm_eq_abs, sq_abs]
  have hFi_sq : ‖(diagTwoByTwoFiber g00 g01 g10 g11 i).toEuclideanLin xi‖ ^ 2 =
      (g00 i * x (Sum.inl i) + g01 i * x (Sum.inr i)) ^ 2 +
        (g10 i * x (Sum.inl i) + g11 i * x (Sum.inr i)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [xi, toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hstep : ‖(diagTwoByTwoFiber g00 g01 g10 g11 i).toEuclideanLin xi‖ ≤ r * ‖xi‖ :=
    (norm_toEuclideanLin_le _ xi).trans (mul_le_mul_of_nonneg_right (hle i) (norm_nonneg xi))
  simpa only [hFi_sq, hxi_sq, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hstep 2

end DiagTwoByTwoBlock

/-! ### 3. Spectral Stability for `2 × 2` Real Matrices -/

section TwoByTwoSimilarity

/-- Any eigenvalue `z : S` of `M.map (algebraMap R S)` with nonzero eigenvector is a root of the
characteristic polynomial `M.charpoly`. -/
theorem aeval_charpoly_eq_zero_of_mulVec {n R S : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [Field S] [Algebra R S] {M : Matrix n n R} {z : S} {v : n → S}
    (hv : v ≠ 0) (heig : M.map (algebraMap R S) *ᵥ v = z • v) :
    Polynomial.aeval z M.charpoly = 0 := by
  have hker : (Matrix.scalar n z - M.map (algebraMap R S)) *ᵥ v = 0 := by
    rw [sub_mulVec]
    ext i
    simp [scalar_apply, heig]
  have hdet : (Matrix.scalar n z - M.map (algebraMap R S)).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, hker⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, ← Matrix.charpoly_map,
    Matrix.eval_charpoly]
  exact hdet

private lemma isRoot_charpoly_map_of_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} {μ : ℂ} {v : n → ℂ} (hv : v ≠ 0)
    (heig : M.map (algebraMap ℝ ℂ) *ᵥ v = μ • v) :
    (M.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ := by
  have haev := aeval_charpoly_eq_zero_of_mulVec hv heig
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, ← Matrix.charpoly_map] at haev
  exact haev

private lemma eq_mul_inv_of_mul_eq {n : Type*} [Fintype n] [DecidableEq n]
    {M O Γ : Matrix n n ℝ} (hO : IsUnit O.det) (h : M * O = O * Γ) :
    M = O * Γ * O⁻¹ := by
  calc M = M * (O * O⁻¹) := by rw [Matrix.mul_nonsing_inv O hO, Matrix.mul_one]
    _ = (M * O) * O⁻¹ := by rw [Matrix.mul_assoc]
    _ = O * Γ * O⁻¹ := by rw [h]

private lemma norm_lt_one_of_quad_root {a b c d : ℝ}
    (heig : ∀ (μ : ℂ) (v : Fin 2 → ℂ), v ≠ 0 →
      (Matrix.of ![![a, b], ![c, d]]).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1)
    {μ : ℂ} (hroot : (μ - (a : ℂ)) * (μ - (d : ℂ)) - (b : ℂ) * (c : ℂ) = 0) :
    ‖μ‖ < 1 := by
  by_cases hb : b ≠ 0
  · let v : Fin 2 → ℂ := ![(b : ℂ), μ - (a : ℂ)]
    have hv : v ≠ 0 := fun h ↦ by
      have h0 := congrFun h 0
      simp [v, hb] at h0
    refine heig μ v hv ?_
    ext i; fin_cases i <;> simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · ring
    · linear_combination -hroot
  · have hb0 : b = 0 := not_not.mp hb
    by_cases hc : c ≠ 0
    · let v : Fin 2 → ℂ := ![μ - (d : ℂ), (c : ℂ)]
      have hv : v ≠ 0 := fun h ↦ by
        have h1 := congrFun h 1
        simp [v, hc] at h1
      refine heig μ v hv ?_
      ext i; revert i; rw [Fin.forall_fin_two]; constructor
      · simp only [hb0, Complex.ofReal_zero, zero_mul, sub_zero, mul_eq_zero,
          sub_eq_zero] at hroot
        rcases hroot with rfl | rfl <;>
          simp [v, hb0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_apply, of_apply,
          cons_val_zero, cons_val_one, Complex.coe_algebraMap, Pi.smul_apply, smul_eq_mul, v]
        ring
    · have hc0 : c = 0 := not_not.mp hc
      simp only [hb0, hc0, Complex.ofReal_zero, mul_zero, sub_zero, mul_eq_zero, sub_eq_zero]
        at hroot
      rcases hroot with rfl | rfl
      · refine heig a ![(1 : ℂ), 0] (fun h ↦ by simpa using congrFun h 0) ?_
        ext i; fin_cases i <;> simp [hb0, hc0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · refine heig d ![0, (1 : ℂ)] (fun h ↦ by simpa using congrFun h 1) ?_
        ext i; fin_cases i <;> simp [hb0, hc0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma l2_opNorm_finTwo_nilpotent_le_one :
    ‖Matrix.of ![![0, (1 : ℝ)], ![0, 0]]‖ ≤ 1 := by
  refine l2_opNorm_le_of_forall_norm_toEuclideanLin_le zero_le_one fun x ↦ ?_
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg x)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, zero_add, add_zero,
    Real.norm_eq_abs, norm_zero, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow]
  nlinarith [sq_nonneg (x 0)]

private lemma l2_opNorm_diagonal_finTwo_lt_one {r₁ r₂ : ℝ} (hr₁ : |r₁| < 1) (hr₂ : |r₂| < 1) :
    ‖diagonal ![r₁, r₂]‖ < 1 := by
  have hle : ‖(![r₁, r₂] : Fin 2 → ℝ)‖ ≤ max |r₁| |r₂| := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    fin_cases i <;> simp [Real.norm_eq_abs]
  rw [l2_opNorm_diagonal]
  exact hle.trans_lt (max_lt hr₁ hr₂)

private lemma l2_opNorm_finTwo_jordan_lt_one {μ : ℝ} (hμ : |μ| < 1) :
    ‖Matrix.of ![![μ, (1 - |μ|) / 2], ![0, μ]]‖ < 1 := by
  let ε : ℝ := (1 - |μ|) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let Γ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![μ, ε], ![0, μ]]
  have hdecomp : Γ =
      μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + ε • Matrix.of ![![0, (1 : ℝ)], ![0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Γ]
  have hbound : ‖Γ‖ ≤ |μ| + ε := by
    rw [hdecomp]
    calc ‖μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + ε • Matrix.of ![![0, (1 : ℝ)], ![0, 0]]‖
        ≤ ‖μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ +
            ‖ε • Matrix.of ![![0, (1 : ℝ)], ![0, 0]]‖ := norm_add_le _ _
      _ = |μ| * ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ +
            |ε| * ‖Matrix.of ![![0, (1 : ℝ)], ![0, 0]]‖ := by
          simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ |μ| * 1 + ε * 1 := by
          rw [abs_of_pos hε]
          exact add_le_add (mul_le_mul_of_nonneg_left l2_opNorm_one_le (abs_nonneg μ))
            (mul_le_mul_of_nonneg_left l2_opNorm_finTwo_nilpotent_le_one hε.le)
      _ = |μ| + ε := by ring
  exact hbound.trans_lt (by dsimp [ε]; linarith)

private lemma exists_realSimilarity_of_pos_discriminant {a b c d : ℝ}
    (heig : ∀ (μ : ℂ) (v : Fin 2 → ℂ), v ≠ 0 →
      (Matrix.of ![![a, b], ![c, d]]).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1)
    (hpos : 0 < (a - d) ^ 2 + 4 * b * c) :
    ∃ O Γ : Matrix (Fin 2) (Fin 2) ℝ,
      IsUnit O.det ∧ Matrix.of ![![a, b], ![c, d]] = O * Γ * O⁻¹ ∧ ‖Γ‖ < 1 := by
  let s : ℝ := Real.sqrt ((a - d) ^ 2 + 4 * b * c)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  have hs_sq : s ^ 2 = (a - d) ^ 2 + 4 * b * c := Real.sq_sqrt hpos.le
  let r₁ : ℝ := (a + d + s) / 2
  let r₂ : ℝ := (a + d - s) / 2
  have hr₁_eq : (r₁ - a) * (r₁ - d) - b * c = 0 := by
    dsimp [r₁]; ring_nf; linear_combination hs_sq / 4
  have hr₂_eq : (r₂ - a) * (r₂ - d) - b * c = 0 := by
    dsimp [r₂]; ring_nf; linear_combination hs_sq / 4
  have hr₁_lt : |r₁| < 1 := by
    have hz : ((r₁ : ℂ) - (a : ℂ)) * ((r₁ : ℂ) - (d : ℂ)) - (b : ℂ) * (c : ℂ) = 0 := by
      exact_mod_cast hr₁_eq
    simpa [Real.norm_eq_abs] using norm_lt_one_of_quad_root heig hz
  have hr₂_lt : |r₂| < 1 := by
    have hz : ((r₂ : ℂ) - (a : ℂ)) * ((r₂ : ℂ) - (d : ℂ)) - (b : ℂ) * (c : ℂ) = 0 := by
      exact_mod_cast hr₂_eq
    simpa [Real.norm_eq_abs] using norm_lt_one_of_quad_root heig hz
  let Γ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![r₁, r₂]
  have hΓ : ‖Γ‖ < 1 := l2_opNorm_diagonal_finTwo_lt_one hr₁_lt hr₂_lt
  by_cases hb : b ≠ 0
  · let O : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![b, b], ![r₁ - a, r₂ - a]]
    have hO_det : O.det = -b * s := by simp [O, Matrix.det_fin_two, r₁, r₂]; ring
    have hO_unit : IsUnit O.det :=
      isUnit_iff_ne_zero.mpr (by rw [hO_det]; exact mul_ne_zero (neg_ne_zero.mpr hb) hs_pos.ne')
    refine ⟨O, Γ, hO_unit, eq_mul_inv_of_mul_eq hO_unit ?_, hΓ⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, O, Γ]
    · ring
    · ring
    · linear_combination -hr₁_eq
    · linear_combination -hr₂_eq
  · have hb0 : b = 0 := not_not.mp hb
    by_cases hc : c ≠ 0
    · let O : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![r₁ - d, r₂ - d], ![c, c]]
      have hO_det : O.det = c * s := by simp [O, Matrix.det_fin_two, r₁, r₂]; ring
      have hO_unit : IsUnit O.det :=
        isUnit_iff_ne_zero.mpr (by rw [hO_det]; exact mul_ne_zero hc hs_pos.ne')
      rw [hb0, zero_mul, sub_zero] at hr₁_eq hr₂_eq
      refine ⟨O, Γ, hO_unit, eq_mul_inv_of_mul_eq hO_unit ?_, hΓ⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hb0, O, Γ]
      · linear_combination -hr₁_eq
      · linear_combination -hr₂_eq
      · ring
      · ring
    · have hc0 : c = 0 := not_not.mp hc
      have ha_lt : |a| < 1 := by
        simpa [Real.norm_eq_abs] using
          norm_lt_one_of_quad_root heig (μ := (a : ℂ)) (by simp [hb0, hc0])
      have hd_lt : |d| < 1 := by
        simpa [Real.norm_eq_abs] using
          norm_lt_one_of_quad_root heig (μ := (d : ℂ)) (by simp [hb0, hc0])
      refine ⟨1, diagonal ![a, d], by simp, ?_, l2_opNorm_diagonal_finTwo_lt_one ha_lt hd_lt⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [hb0, hc0]

private lemma exists_realSimilarity_of_neg_discriminant {a b c d : ℝ}
    (heig : ∀ (μ : ℂ) (v : Fin 2 → ℂ), v ≠ 0 →
      (Matrix.of ![![a, b], ![c, d]]).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1)
    (hneg : (a - d) ^ 2 + 4 * b * c < 0) :
    ∃ O Γ : Matrix (Fin 2) (Fin 2) ℝ,
      IsUnit O.det ∧ Matrix.of ![![a, b], ![c, d]] = O * Γ * O⁻¹ ∧ ‖Γ‖ < 1 := by
  have hb : b ≠ 0 := by
    intro hb0
    rw [hb0, mul_zero, zero_mul] at hneg
    nlinarith [sq_nonneg (a - d)]
  let Δ : ℝ := -((a - d) ^ 2 + 4 * b * c)
  have hΔ : 0 < Δ := neg_pos.mpr hneg
  let α : ℝ := (a + d) / 2
  let β : ℝ := Real.sqrt Δ / 2
  have hβ_pos : 0 < β := div_pos (Real.sqrt_pos.mpr hΔ) two_pos
  have hΔ_sq : Real.sqrt Δ ^ 2 = -((a - d) ^ 2 + 4 * b * c) := Real.sq_sqrt hΔ.le
  have hβ_sq : β ^ 2 = Δ / 4 := by
    dsimp [β, Δ]
    rw [div_pow, show Real.sqrt (-((a - d) ^ 2 + 4 * b * c)) ^ 2 = -((a - d) ^ 2 + 4 * b * c) from
      hΔ_sq]
    norm_num
  have hroot :
      (((α : ℂ) + (β : ℂ) * Complex.I) - (a : ℂ)) *
          (((α : ℂ) + (β : ℂ) * Complex.I) - (d : ℂ)) - (b : ℂ) * (c : ℂ) = 0 := by
    have hβC : (β : ℂ) ^ 2 = -(((a : ℂ) - d) ^ 2 + 4 * b * c) / 4 := by
      exact_mod_cast hβ_sq
    have hαC : (α : ℂ) = ((a : ℂ) + d) / 2 := by dsimp [α]; push_cast; rfl
    rw [hαC]
    ring_nf
    rw [Complex.I_sq]
    linear_combination -hβC
  have hnorm_lt : ‖(α : ℂ) + (β : ℂ) * Complex.I‖ < 1 :=
    norm_lt_one_of_quad_root heig hroot
  have hnorm_eq : ‖(α : ℂ) + (β : ℂ) * Complex.I‖ = Real.sqrt (α ^ 2 + β ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
    congr 1
    simp [sq]
  have hΓ : ‖realModalBlock α β‖ < 1 := by
    rw [l2_opNorm_realModalBlock, ← hnorm_eq]
    exact hnorm_lt
  let O : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![b, 0], ![α - a, β]]
  have hO_det : O.det = b * β := by simp [O, Matrix.det_fin_two]
  have hO_unit : IsUnit O.det :=
    isUnit_iff_ne_zero.mpr (by rw [hO_det]; exact mul_ne_zero hb hβ_pos.ne')
  refine ⟨O, realModalBlock α β, hO_unit, eq_mul_inv_of_mul_eq hO_unit ?_, hΓ⟩
  ext i j; revert i j
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, of_apply,
    cons_val_zero, cons_val_one, realModalBlock_apply, O, α]
  refine ⟨⟨by ring, by ring⟩, ⟨?_, by ring⟩⟩
  dsimp [β]; rw [mul_neg, div_mul_div_comm, ← sq, hΔ_sq]; ring

private lemma exists_realSimilarity_of_zero_discriminant {a b c d : ℝ}
    (heig : ∀ (μ : ℂ) (v : Fin 2 → ℂ), v ≠ 0 →
      (Matrix.of ![![a, b], ![c, d]]).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1)
    (hzero : (a - d) ^ 2 + 4 * b * c = 0) :
    ∃ O Γ : Matrix (Fin 2) (Fin 2) ℝ,
      IsUnit O.det ∧ Matrix.of ![![a, b], ![c, d]] = O * Γ * O⁻¹ ∧ ‖Γ‖ < 1 := by
  let μ : ℝ := (a + d) / 2
  have hμ_eq : (μ - a) * (μ - d) - b * c = 0 := by
    dsimp [μ]; ring_nf; linear_combination -hzero / 4
  have hμ_lt : |μ| < 1 := by
    have hz : ((μ : ℂ) - (a : ℂ)) * ((μ : ℂ) - (d : ℂ)) - (b : ℂ) * (c : ℂ) = 0 := by
      exact_mod_cast hμ_eq
    simpa [Real.norm_eq_abs] using norm_lt_one_of_quad_root heig hz
  let ε : ℝ := (1 - |μ|) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let Γ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![μ, ε], ![0, μ]]
  have hΓ : ‖Γ‖ < 1 := l2_opNorm_finTwo_jordan_lt_one hμ_lt
  by_cases hb : b ≠ 0
  · let O : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![b, 0], ![μ - a, ε]]
    have hO_det : O.det = b * ε := by simp [O, Matrix.det_fin_two]
    have hO_unit : IsUnit O.det :=
      isUnit_iff_ne_zero.mpr (by rw [hO_det]; exact mul_ne_zero hb hε.ne')
    refine ⟨O, Γ, hO_unit, eq_mul_inv_of_mul_eq hO_unit ?_, hΓ⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, O, Γ, μ]
    · ring
    · linear_combination -hμ_eq
    · ring
  · have hb0 : b = 0 := not_not.mp hb
    have had : a = d := by
      rw [hb0, mul_zero, zero_mul, add_zero] at hzero
      linarith [sq_eq_zero_iff.mp hzero]
    have hμa : μ = a := by dsimp [μ]; linarith
    by_cases hc : c ≠ 0
    · let O : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, ε], ![c, 0]]
      have hO_det : O.det = -c * ε := by simp [O, Matrix.det_fin_two]; ring
      have hO_unit : IsUnit O.det :=
        isUnit_iff_ne_zero.mpr (by rw [hO_det]; exact mul_ne_zero (neg_ne_zero.mpr hc) hε.ne')
      refine ⟨O, Γ, hO_unit, eq_mul_inv_of_mul_eq hO_unit ?_, hΓ⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hb0, had, hμa, O, Γ] <;> ring
    · have hc0 : c = 0 := not_not.mp hc
      refine ⟨1, diagonal ![μ, μ], by simp, ?_, l2_opNorm_diagonal_finTwo_lt_one hμ_lt hμ_lt⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [hb0, hc0, had, hμa]

/-- **Spectral similarity contraction for `2 × 2` real matrices**: if every complex eigenvalue of
`M : Matrix (Fin 2) (Fin 2) ℝ` has norm strictly less than `1`, then `M` is real-similar
(`M = O * Γ * O⁻¹` with `IsUnit O.det`) to a strict `ℓ₂` contraction `‖Γ‖ < 1`. -/
theorem exists_realSimilarity_contraction_of_twoByTwo (M : Matrix (Fin 2) (Fin 2) ℝ)
    (heig : ∀ (μ : ℂ) (v : Fin 2 → ℂ), v ≠ 0 →
      M.map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) :
    ∃ O Γ : Matrix (Fin 2) (Fin 2) ℝ, IsUnit O.det ∧ M = O * Γ * O⁻¹ ∧ ‖Γ‖ < 1 := by
  let a : ℝ := M 0 0
  let b : ℝ := M 0 1
  let c : ℝ := M 1 0
  let d : ℝ := M 1 1
  have hM : M = Matrix.of ![![a, b], ![c, d]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hM] at heig ⊢
  rcases lt_trichotomy ((a - d) ^ 2 + 4 * b * c) 0 with hneg | hzero | hpos
  · exact exists_realSimilarity_of_neg_discriminant heig hneg
  · exact exists_realSimilarity_of_zero_discriminant heig hzero
  · exact exists_realSimilarity_of_pos_discriminant heig hpos

/-- Characteristic-polynomial form of `Matrix.exists_realSimilarity_contraction_of_twoByTwo`:
if every complex root of `(M.map (algebraMap ℝ ℂ)).charpoly` satisfies `‖μ‖ < 1`, then `M` is
real-similar to a strict `ℓ₂` contraction. -/
theorem exists_realSimilarity_contraction_of_twoByTwo_of_charpoly (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hchar : ∀ μ : ℂ, (M.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → ‖μ‖ < 1) :
    ∃ O Γ : Matrix (Fin 2) (Fin 2) ℝ, IsUnit O.det ∧ M = O * Γ * O⁻¹ ∧ ‖Γ‖ < 1 :=
  exists_realSimilarity_contraction_of_twoByTwo M fun _ _ hv heig ↦
    hchar _ (isRoot_charpoly_map_of_mulVec hv heig)

end TwoByTwoSimilarity

/-! ### 4. Block-Diagonal, Kronecker, and Strong Stability Lifts -/

section BlockDiagonalAndKronecker

private lemma fiber_eigenvector_of_diagTwoByTwoBlock {κ : Type*} [Fintype κ] [DecidableEq κ]
    {a b c d : κ → ℝ}
    (heig : ∀ (μ : ℂ) (v : κ ⊕ κ → ℂ), v ≠ 0 →
      (diagTwoByTwoBlock a b c d).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1)
    (i : κ) (μ : ℂ) (v : Fin 2 → ℂ) (hv : v ≠ 0)
    (hf : (diagTwoByTwoFiber a b c d i).map (algebraMap ℝ ℂ) *ᵥ v = μ • v) :
    ‖μ‖ < 1 := by
  let w : κ ⊕ κ → ℂ := Sum.elim (Pi.single i (v 0)) (Pi.single i (v 1))
  have hw : w ≠ 0 := by
    intro hw0
    apply hv
    have h0 : v 0 = 0 := by simpa [w] using congrFun hw0 (Sum.inl i)
    have h1 : v 1 = 0 := by simpa [w] using congrFun hw0 (Sum.inr i)
    ext r; fin_cases r <;> assumption
  refine heig μ w hw ?_
  rw [diagTwoByTwoBlock_map a b c d (algebraMap ℝ ℂ) (map_zero _)]
  have hf0 : (a i : ℂ) * v 0 + (b i : ℂ) * v 1 = μ * v 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hf 0
  have hf1 : (c i : ℂ) * v 0 + (d i : ℂ) * v 1 = μ * v 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hf 1
  ext (j | j)
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      diagTwoByTwoBlock_apply_inl_inl, diagTwoByTwoBlock_apply_inl_inr, Function.comp_apply,
      w, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
    by_cases hji : j = i
    · subst hji; simp [hf0]
    · simp [hji]
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      diagTwoByTwoBlock_apply_inr_inl, diagTwoByTwoBlock_apply_inr_inr, Function.comp_apply,
      w, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
    by_cases hji : j = i
    · subst hji; simp [hf1]
    · simp [hji]

/-- **Spectral similarity contraction for `diagTwoByTwoBlock`**: if every complex eigenvalue of
`diagTwoByTwoBlock a b c d` satisfies `‖μ‖ < 1`, then `diagTwoByTwoBlock a b c d` is real-similar
(`= O * Γ * O⁻¹` with `IsUnit O.det`) to a strict `ℓ₂` contraction `‖Γ‖ < 1`, uniformly for both
empty and nonempty finite index types `κ`. -/
theorem exists_realSimilarity_contraction_diagBlocks {κ : Type*} [Fintype κ] [DecidableEq κ]
    (a b c d : κ → ℝ)
    (heig : ∀ (μ : ℂ) (v : κ ⊕ κ → ℂ), v ≠ 0 →
      (diagTwoByTwoBlock a b c d).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) :
    ∃ O Γ : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ,
      IsUnit O.det ∧ diagTwoByTwoBlock a b c d = O * Γ * O⁻¹ ∧ ‖Γ‖ < 1 := by
  have hfib : ∀ i : κ, ∃ Oᵢ Γᵢ : Matrix (Fin 2) (Fin 2) ℝ,
      IsUnit Oᵢ.det ∧ diagTwoByTwoFiber a b c d i = Oᵢ * Γᵢ * Oᵢ⁻¹ ∧ ‖Γᵢ‖ < 1 :=
    fun i ↦ exists_realSimilarity_contraction_of_twoByTwo _
      (fiber_eigenvector_of_diagTwoByTwoBlock heig i)
  choose Oᵢ Γᵢ hOᵢ hsimᵢ hΓᵢ using hfib
  let o00 : κ → ℝ := fun i ↦ Oᵢ i 0 0
  let o01 : κ → ℝ := fun i ↦ Oᵢ i 0 1
  let o10 : κ → ℝ := fun i ↦ Oᵢ i 1 0
  let o11 : κ → ℝ := fun i ↦ Oᵢ i 1 1
  let g00 : κ → ℝ := fun i ↦ Γᵢ i 0 0
  let g01 : κ → ℝ := fun i ↦ Γᵢ i 0 1
  let g10 : κ → ℝ := fun i ↦ Γᵢ i 1 0
  let g11 : κ → ℝ := fun i ↦ Γᵢ i 1 1
  let O := diagTwoByTwoBlock o00 o01 o10 o11
  let Γ := diagTwoByTwoBlock g00 g01 g10 g11
  have hO_fib : ∀ i, diagTwoByTwoFiber o00 o01 o10 o11 i = Oᵢ i := fun i ↦ by
    ext r s; fin_cases r <;> fin_cases s <;> rfl
  have hΓ_fib : ∀ i, diagTwoByTwoFiber g00 g01 g10 g11 i = Γᵢ i := fun i ↦ by
    ext r s; fin_cases r <;> fin_cases s <;> rfl
  have hO_unit : IsUnit O.det := (diagTwoByTwoBlock_det_isUnit_iff o00 o01 o10 o11).mpr fun i ↦ by
    simpa [← det_diagTwoByTwoFiber, hO_fib i] using hOᵢ i
  have hmul : diagTwoByTwoBlock a b c d * O = O * Γ := by
    refine diagTwoByTwoBlock_mul_eq_mul_of_fiber fun i ↦ ?_
    rw [hO_fib i, hΓ_fib i]
    calc diagTwoByTwoFiber a b c d i * Oᵢ i
        = (Oᵢ i * Γᵢ i * (Oᵢ i)⁻¹) * Oᵢ i := by rw [hsimᵢ i]
      _ = Oᵢ i * Γᵢ i * ((Oᵢ i)⁻¹ * Oᵢ i) := by simp only [Matrix.mul_assoc]
      _ = Oᵢ i * Γᵢ i := by rw [Matrix.nonsing_inv_mul (Oᵢ i) (hOᵢ i), Matrix.mul_one]
  refine ⟨O, Γ, hO_unit, eq_mul_inv_of_mul_eq hO_unit hmul, ?_⟩
  by_cases hκ : Nonempty κ
  · let : Nonempty κ := hκ
    let r : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : κ ↦ ‖Γᵢ i‖
    have hr_nonneg : 0 ≤ r :=
      (norm_nonneg (Γᵢ (Classical.arbitrary κ))).trans
        (Finset.le_sup' (fun i : κ ↦ ‖Γᵢ i‖) (Finset.mem_univ _))
    have hle : ∀ i : κ, ‖diagTwoByTwoFiber g00 g01 g10 g11 i‖ ≤ r := fun i ↦ by
      rw [hΓ_fib i]
      exact Finset.le_sup' (fun j : κ ↦ ‖Γᵢ j‖) (Finset.mem_univ i)
    have hnorm_le : ‖Γ‖ ≤ r := l2_opNorm_diagTwoByTwoBlock_le g00 g01 g10 g11 hr_nonneg hle
    have hr_lt : r < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hΓᵢ i
    exact hnorm_le.trans_lt hr_lt
  · have : IsEmpty κ := not_nonempty_iff.mp hκ
    exact (l2_opNorm_diagTwoByTwoBlock_le g00 g01 g10 g11 le_rfl
      (fun i ↦ isEmptyElim i)).trans_lt zero_lt_one

/-- Characteristic-polynomial form of `Matrix.exists_realSimilarity_contraction_diagBlocks`. -/
theorem exists_realSimilarity_contraction_diagBlocks_of_charpoly
    {κ : Type*} [Fintype κ] [DecidableEq κ] (a b c d : κ → ℝ)
    (hchar : ∀ μ : ℂ, ((diagTwoByTwoBlock a b c d).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ →
      ‖μ‖ < 1) :
    ∃ O Γ : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ,
      IsUnit O.det ∧ diagTwoByTwoBlock a b c d = O * Γ * O⁻¹ ∧ ‖Γ‖ < 1 :=
  exists_realSimilarity_contraction_diagBlocks a b c d fun _ _ hv heig ↦
    hchar _ (isRoot_charpoly_map_of_mulVec hv heig)

/-- **Kronecker-lifted contraction similarity on `PiLp 2 (fun _ : κ ⊕ κ ↦ E)`**: for any real
inner product space `E`, if every complex eigenvalue of `diagTwoByTwoBlock a b c d` has norm
strictly less than `1`, then `kronIdCLM (E := E) (diagTwoByTwoBlock a b c d)` is similar via
an invertible continuous linear map `P` to a strict contraction `‖G‖ < 1`. -/
theorem exists_kronIdCLM_similarity_contraction_diagBlocks
    {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype κ] [DecidableEq κ] (a b c d : κ → ℝ)
    (heig : ∀ (μ : ℂ) (v : κ ⊕ κ → ℂ), v ≠ 0 →
      (diagTwoByTwoBlock a b c d).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) :
    ∃ P Pinv G : (PiLp 2 fun _ : κ ⊕ κ ↦ E) →L[ℝ] (PiLp 2 fun _ : κ ⊕ κ ↦ E),
      IsUnit P ∧ P * Pinv = 1 ∧ Pinv * P = 1 ∧
        kronIdCLM (E := E) (diagTwoByTwoBlock a b c d) = P * G * Pinv ∧ ‖G‖ < 1 := by
  obtain ⟨O, Γ, hO, hsim, hΓ⟩ := exists_realSimilarity_contraction_diagBlocks a b c d heig
  have hOOinv : kronIdCLM (E := E) O * kronIdCLM (E := E) O⁻¹ = 1 := by
    rw [← kronIdCLM_mul, Matrix.mul_nonsing_inv O hO, kronIdCLM_id]
  have hOinvO : kronIdCLM (E := E) O⁻¹ * kronIdCLM (E := E) O = 1 := by
    rw [← kronIdCLM_mul, Matrix.nonsing_inv_mul O hO, kronIdCLM_id]
  refine ⟨kronIdCLM (E := E) O, kronIdCLM (E := E) O⁻¹, kronIdCLM (E := E) Γ,
    ⟨⟨kronIdCLM O, kronIdCLM O⁻¹, hOOinv, hOinvO⟩, rfl⟩, hOOinv, hOinvO, ?_,
    (norm_kronIdCLM_le_l2_opNorm Γ).trans_lt hΓ⟩
  rw [hsim, kronIdCLM_mul, kronIdCLM_mul]

/-- Characteristic-polynomial form of
`Matrix.exists_kronIdCLM_similarity_contraction_diagBlocks`. -/
theorem exists_kronIdCLM_similarity_contraction_diagBlocks_of_charpoly
    {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype κ] [DecidableEq κ] (a b c d : κ → ℝ)
    (hchar : ∀ μ : ℂ, ((diagTwoByTwoBlock a b c d).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ →
      ‖μ‖ < 1) :
    ∃ P Pinv G : (PiLp 2 fun _ : κ ⊕ κ ↦ E) →L[ℝ] (PiLp 2 fun _ : κ ⊕ κ ↦ E),
      IsUnit P ∧ P * Pinv = 1 ∧ Pinv * P = 1 ∧
        kronIdCLM (E := E) (diagTwoByTwoBlock a b c d) = P * G * Pinv ∧ ‖G‖ < 1 :=
  exists_kronIdCLM_similarity_contraction_diagBlocks a b c d fun _ _ hv heig ↦
    hchar _ (isRoot_charpoly_map_of_mulVec hv heig)

/-- **Strong stability of Schur-stable `2 × 2` block-diagonal matrices**: if every complex
eigenvalue of `diagTwoByTwoBlock a b c d` satisfies `‖μ‖ < 1`, then `diagTwoByTwoBlock a b c d`
is `(κ₀, γ₀)`-strongly stable for explicit constants `κ₀ > 0` and `0 < γ₀ ≤ 1`. -/
theorem isStrongStable_diagBlocks {κ : Type*} [Fintype κ] [DecidableEq κ] (a b c d : κ → ℝ)
    (heig : ∀ (μ : ℂ) (v : κ ⊕ κ → ℂ), v ≠ 0 →
      (diagTwoByTwoBlock a b c d).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) :
    ∃ κ₀ γ₀ : ℝ, IsStrongStable (diagTwoByTwoBlock a b c d) κ₀ γ₀ := by
  obtain ⟨O, Γ, hO, hsim, hΓ⟩ := exists_realSimilarity_contraction_diagBlocks a b c d heig
  refine ⟨max 1 (‖O‖ * ‖O⁻¹‖), 1 - ‖Γ‖,
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), sub_pos.mpr hΓ,
    sub_le_self 1 (norm_nonneg Γ), O, Γ, hO, hsim, by linarith, le_max_right _ _⟩

/-- Characteristic-polynomial form of `Matrix.isStrongStable_diagBlocks`. -/
theorem isStrongStable_diagBlocks_of_charpoly {κ : Type*} [Fintype κ] [DecidableEq κ]
    (a b c d : κ → ℝ)
    (hchar : ∀ μ : ℂ, ((diagTwoByTwoBlock a b c d).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ →
      ‖μ‖ < 1) :
    ∃ κ₀ γ₀ : ℝ, IsStrongStable (diagTwoByTwoBlock a b c d) κ₀ γ₀ :=
  isStrongStable_diagBlocks a b c d fun _ _ hv heig ↦
    hchar _ (isRoot_charpoly_map_of_mulVec hv heig)

end BlockDiagonalAndKronecker

/-! ### 5. Spectral-Regime, Mixed-Block, and Unit-Circle Sharpness Witnesses -/

section Witnesses

private lemma isRoot_charpoly_finTwo_iff (M : Matrix (Fin 2) (Fin 2) ℝ) (μ : ℂ) :
    (M.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ ↔
      (μ - (M 0 0 : ℂ)) * (μ - (M 1 1 : ℂ)) - (M 0 1 : ℂ) * (M 1 0 : ℂ) = 0 := by
  rw [Polynomial.IsRoot, charpoly, Matrix.det_fin_two]
  simp [charmatrix]

/-- Distinct-real spectral witness: `M = Matrix.of ![![(1 / 2 : ℝ), 2], ![0, 1 / 4]]` has
`1 < ‖M‖` yet is real-similar to a strict `ℓ₂` contraction. -/
theorem exists_realSimilarity_contraction_distinctReal_finTwo :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 2 : ℝ), 2], ![0, 1 / 4]]
    1 < ‖M‖ ∧ ∃ O Γ : Matrix (Fin 2) (Fin 2) ℝ, IsUnit O.det ∧ M = O * Γ * O⁻¹ ∧ ‖Γ‖ < 1 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 2 : ℝ), 2], ![0, 1 / 4]]
  have hnorm : 1 < ‖M‖ := by
    have h01 : (2 : ℝ) ≤ ‖M‖ := by
      simpa [M] using Matrix.norm_apply_le_l2_opNorm M 0 1
    linarith
  refine ⟨hnorm, exists_realSimilarity_contraction_of_twoByTwo_of_charpoly M fun μ hμ ↦ ?_⟩
  rw [isRoot_charpoly_finTwo_iff] at hμ
  simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hμ
  norm_num at hμ
  rcases hμ with h | h
  · rw [sub_eq_zero.mp h]; norm_num
  · rw [sub_eq_zero.mp h]; norm_num

/-- Complex-conjugate modal witness: `M = Matrix.of ![![(1 / 2 : ℝ), 2], ![-1 / 8, 1 / 2]]`
satisfies `1 < ‖M‖`, is not real-diagonalizable, and is real-similar to a strict `ℓ₂`
contraction. -/
theorem exists_realSimilarity_contraction_complexModal_finTwo :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 2 : ℝ), 2], ![-1 / 8, 1 / 2]]
    1 < ‖M‖ ∧ ¬ IsRealDiagonalizable M ∧
      ∃ O Γ : Matrix (Fin 2) (Fin 2) ℝ, IsUnit O.det ∧ M = O * Γ * O⁻¹ ∧ ‖Γ‖ < 1 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 2 : ℝ), 2], ![-1 / 8, 1 / 2]]
  have hnorm : 1 < ‖M‖ := by
    have h01 : (2 : ℝ) ≤ ‖M‖ := by
      simpa [M] using Matrix.norm_apply_le_l2_opNorm M 0 1
    linarith
  have hnot : ¬ IsRealDiagonalizable M := by
    rintro ⟨V, d, hV, hdiag⟩
    have hFV : M * V = V * diagonal d := (inv_mul_mul_eq_diagonal_iff hV).mp hdiag
    let v : Fin 2 → ℝ := V *ᵥ Pi.single (0 : Fin 2) (1 : ℝ)
    have hv : v ≠ 0 := by
      intro hv0
      have hvec : (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) = 0 := by
        calc Pi.single (0 : Fin 2) (1 : ℝ)
            = (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ Pi.single 0 1 := (one_mulVec _).symm
          _ = (V⁻¹ * V) *ᵥ Pi.single 0 1 := by rw [nonsing_inv_mul V hV]
          _ = V⁻¹ *ᵥ v := (mulVec_mulVec _ V⁻¹ V).symm
          _ = 0 := by rw [hv0, mulVec_zero]
      have h0 := congrFun hvec 0
      simp at h0
    have heig : M *ᵥ v = d 0 • v := by
      rw [mulVec_mulVec, hFV, ← mulVec_mulVec, diagonal_mulVec_single, mul_one,
        show Pi.single (0 : Fin 2) (d 0) = d 0 • Pi.single (0 : Fin 2) (1 : ℝ) by
          ext j; fin_cases j <;> simp, mulVec_smul]
    have h0 : (1 / 2 : ℝ) * v 0 + 2 * v 1 = d 0 * v 0 := by
      simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun heig 0
    have h1 : (-1 / 8 : ℝ) * v 0 + (1 / 2 : ℝ) * v 1 = d 0 * v 1 := by
      simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun heig 1
    have hsq : ((d 0 - 1 / 2) ^ 2 + 1 / 4) * v 0 = 0 := by
      linear_combination -(d 0 - 1 / 2) * h0 - 2 * h1
    have hpos : (0 : ℝ) < (d 0 - 1 / 2) ^ 2 + 1 / 4 := by positivity
    have hv0 : v 0 = 0 := (mul_eq_zero.mp hsq).resolve_left hpos.ne'
    rw [hv0] at h0
    have hv1 : v 1 = 0 := by linarith
    exact hv (by ext i; fin_cases i <;> assumption)
  refine ⟨hnorm, hnot, exists_realSimilarity_contraction_of_twoByTwo_of_charpoly M fun μ hμ ↦ ?_⟩
  rw [isRoot_charpoly_finTwo_iff] at hμ
  simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hμ
  have hfac :
      (μ - ((1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I)) *
        (μ - ((1 / 2 : ℂ) - (1 / 2 : ℂ) * Complex.I)) = 0 := by
    ring_nf
    rw [Complex.I_sq]
    norm_num at hμ ⊢
    linear_combination hμ
  rcases mul_eq_zero.mp hfac with h | h
  · rw [sub_eq_zero.mp h, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm,
      Complex.normSq_apply]
    norm_num
  · rw [sub_eq_zero.mp h, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm,
      Complex.normSq_apply]
    norm_num

/-- Defective Jordan witness: `jordanBlockTwo (1 / 2 : ℝ)` is non-diagonalizable even over `ℂ` and
satisfies `1 < ‖jordanBlockTwo (1 / 2 : ℝ)‖`, yet is real-similar to a strict `ℓ₂` contraction. -/
theorem exists_realSimilarity_contraction_jordanBlockTwo_half :
    ¬ IsComplexDiagonalizable ((jordanBlockTwo (1 / 2 : ℝ)).map (algebraMap ℝ ℂ)) ∧
      1 < ‖jordanBlockTwo (1 / 2 : ℝ)‖ ∧
      ∃ O Γ : Matrix (Fin 2) (Fin 2) ℝ,
        IsUnit O.det ∧ jordanBlockTwo (1 / 2 : ℝ) = O * Γ * O⁻¹ ∧ ‖Γ‖ < 1 := by
  have hnorm : 1 < ‖jordanBlockTwo (1 / 2 : ℝ)‖ := by
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
    have hx : ‖x‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [x]; norm_num
    have hJx : ‖(jordanBlockTwo (1 / 2 : ℝ)).toEuclideanLin x‖ ^ 2 = 5 / 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [x, toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Real.norm_eq_abs,
        sq_abs]
      norm_num
    have hle := pow_le_pow_left₀ (norm_nonneg _)
      (norm_toEuclideanLin_le (jordanBlockTwo (1 / 2 : ℝ)) x) 2
    rw [hJx, mul_pow, hx] at hle
    have hsq : (1 : ℝ) < ‖jordanBlockTwo (1 / 2 : ℝ)‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (jordanBlockTwo (1 / 2 : ℝ))]
  refine ⟨not_isComplexDiagonalizable_jordanBlockTwo (1 / 2), hnorm,
    exists_realSimilarity_contraction_of_twoByTwo_of_charpoly _ fun μ hμ ↦ ?_⟩
  rw [isRoot_charpoly_finTwo_iff] at hμ
  simp only [jordanBlockTwo_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hμ
  norm_num at hμ
  rw [sub_eq_zero.mp hμ]
  norm_num

/-- Mixed-regime `Fin 3` block-diagonal strong-stability witness combining distinct real,
complex-conjugate, and defective Jordan fibers with `1 < ‖diagTwoByTwoBlock a b c d‖`. -/
theorem isStrongStable_mixedDiagBlocks_witness :
    let a : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1 / 2]
    let b : Fin 3 → ℝ := ![2, 2, 1]
    let c : Fin 3 → ℝ := ![0, -1 / 8, 0]
    let d : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1 / 2]
    Nontrivial (Fin 3) ∧ 1 < ‖diagTwoByTwoBlock a b c d‖ ∧
      ∃ κ₀ γ₀ : ℝ, IsStrongStable (diagTwoByTwoBlock a b c d) κ₀ γ₀ := by
  let a : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1 / 2]
  let b : Fin 3 → ℝ := ![2, 2, 1]
  let c : Fin 3 → ℝ := ![0, -1 / 8, 0]
  let d : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1 / 2]
  have hnorm : 1 < ‖diagTwoByTwoBlock a b c d‖ := by
    have hle := Matrix.norm_apply_le_l2_opNorm (diagTwoByTwoBlock a b c d)
      (Sum.inl 0) (Sum.inr 0)
    simp only [diagTwoByTwoBlock_apply_inl_inr, ↓reduceIte, Real.norm_eq_abs, b] at hle
    norm_num at hle
    linarith
  refine ⟨inferInstance, hnorm, isStrongStable_diagBlocks_of_charpoly a b c d fun μ hμ ↦ ?_⟩
  rw [diagTwoByTwoBlock_map a b c d (algebraMap ℝ ℂ) (map_zero _),
    charpoly_diagTwoByTwoBlock, Polynomial.isRoot_prod] at hμ
  obtain ⟨i, _, hi⟩ := hμ
  have hfib : ∀ j : Fin 3,
      diagTwoByTwoFiber (algebraMap ℝ ℂ ∘ a) (algebraMap ℝ ℂ ∘ b)
        (algebraMap ℝ ℂ ∘ c) (algebraMap ℝ ℂ ∘ d) j =
      (diagTwoByTwoFiber a b c d j).map (algebraMap ℝ ℂ) := fun j ↦ by
    ext r s; fin_cases r <;> fin_cases s <;> rfl
  fin_cases i <;> dsimp only at hi <;> rw [hfib, isRoot_charpoly_finTwo_iff] at hi
  · simp only [diagTwoByTwoFiber_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      a, b, c, d] at hi
    norm_num at hi
    rcases hi with h | h
    · rw [sub_eq_zero.mp h]; norm_num
    · rw [sub_eq_zero.mp h]; norm_num
  · simp only [diagTwoByTwoFiber_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      a, b, c, d] at hi
    have hfac :
        (μ - ((1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I)) *
          (μ - ((1 / 2 : ℂ) - (1 / 2 : ℂ) * Complex.I)) = 0 := by
      ring_nf
      rw [Complex.I_sq]
      norm_num at hi ⊢
      linear_combination hi
    rcases mul_eq_zero.mp hfac with h | h
    · rw [sub_eq_zero.mp h, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm,
        Complex.normSq_apply]
      norm_num
    · rw [sub_eq_zero.mp h, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm,
        Complex.normSq_apply]
      norm_num
  · simp only [diagTwoByTwoFiber_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      a, b, c, d] at hi
    norm_num at hi
    rw [sub_eq_zero.mp hi]
    norm_num

/-- Unit-circle sharpness witness: `realModalBlock 0 1` has complex eigenvalues `± Complex.I` on
the unit circle and therefore cannot be real-similar to any strict `ℓ₂` contraction `‖Γ‖ < 1`. -/
theorem not_exists_realSimilarity_contraction_unitEigenvalue :
    ¬ ∃ O Γ : Matrix (Fin 2) (Fin 2) ℝ,
      IsUnit O.det ∧ realModalBlock 0 1 = O * Γ * O⁻¹ ∧ ‖Γ‖ < 1 := by
  rintro ⟨O, Γ, hO, hsim, hΓ⟩
  let A : Matrix (Fin 2) (Fin 2) ℝ := O⁻¹
  have hA : IsUnit A.det := by
    dsimp [A]
    rw [det_nonsing_inv]
    exact hO.ringInverse
  have hconj : A * realModalBlock 0 1 * A⁻¹ = Γ := by
    dsimp [A]
    rw [nonsing_inv_nonsing_inv O hO, hsim]
    simp only [Matrix.mul_assoc]
    rw [nonsing_inv_mul O hO, Matrix.mul_one, ← Matrix.mul_assoc, nonsing_inv_mul O hO,
      Matrix.one_mul]
  have hv_ne : (![(1 : ℂ), Complex.I] : Fin 2 → ℂ) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp at h0
  have heig : (realModalBlock 0 1).map (algebraMap ℝ ℂ) *ᵥ ![(1 : ℂ), Complex.I] =
      Complex.I • ![(1 : ℂ), Complex.I] := by
    simpa using mulVec_realModalBlock_complex_plus 0 1
  have hle := norm_complex_eigenvalue_le_singleMetricStretching hA hv_ne heig
  rw [singleMetricStretching_def, hconj, Complex.norm_I] at hle
  linarith

end Witnesses

end BlockSimilarityStability

end Matrix
