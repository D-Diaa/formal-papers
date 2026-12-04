module

public import PaperLib.Analysis.OperatorSpace.BipartiteSeparability

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Low-Dimensional PPT Separability Base, Schur Normalization, and Normal Decomposition

Foundational block-matrix, Schur-complement, and spectral tools for `Fin 2 × Fin n` positive
partial transpose (`Matrix.IsPPT`) matrices, together with complete proofs that every PPT
matrix on `Fin 2 × Fin 1` and `Fin 2 × Fin 2` is separable (`Matrix.IsSeparableMatrix`).

## Main declarations

* `Matrix.isSeparableMatrix_of_isPPT_finTwo_finOne`,
  `Matrix.isSeparableMatrix_of_isPPT_finTwo_finTwo`:
  every PPT matrix on `Fin 2 × Fin 1` and `Fin 2 × Fin 2` is separable.
* `Matrix.block00`, `Matrix.block01`, `Matrix.block11` (with `_def`, `_apply`, Hermiticity,
  partial transpose, Kronecker congruence, `block00_posSemidef_of_posSemidef`,
  `block00_posDef_of_no_prodVec_ker`): `Fin n × Fin n` block extraction on `Fin 2 × Fin n`.
* `Matrix.exists_schur_normalized_of_block00_posDef`, `Matrix.schur_complement_of_block00_one`:
  `A⁻¹/²` congruence normalizing `block00 W` to `1` and Schur-complement positivity/rank formulas.
* `Matrix.exists_rankOne_vecMulVec_of_posSemidef_rank_one`,
  `Matrix.prodVec_mem_range_of_block00_one`,
  `Matrix.prodVec_mem_range_partialTransposeLeft_of_block00_one`: rank-one PSD factorization and
  product-vector range membership criteria.
* `Matrix.normal_matrix_unitary_diag`, `Matrix.isSeparableMatrix_of_block00_one_normal`: unitary
  diagonalization of finite normal complex matrices and separability for normal `block01`.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker

namespace Matrix

open PaperLib.Matrix

/-! ### 1. `2 × 1` PPT matrices are separable -/

/-- Every PPT matrix on `Fin 2 × Fin 1` is separable. -/
theorem isSeparableMatrix_of_isPPT_finTwo_finOne
    (W : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ) (hW : IsPPT W) :
    W.IsSeparableMatrix := by
  rcases posSemidef_iff_eq_sum_vecMulVec.mp hW.posSemidef with ⟨r, v, rfl⟩
  rw [isSeparableMatrix_iff]
  refine ⟨r, fun k i ↦ v k (i, 0), fun _ _ ↦ 1, Finset.sum_congr rfl fun k _ ↦ ?_⟩
  have hv : v k = prodVec (fun i ↦ v k (i, 0)) (fun _ ↦ 1) := by
    ext ⟨i, j⟩; fin_cases j; simp [prodVec_apply]
  rw [← hv]

/-! ### 2. Block extraction, `A⁻¹/²` normalization, and Schur complements on `Fin 2 × Fin n` -/

/-- Upper-left `n × n` block `(0,0)` of a matrix on `Fin 2 × Fin n`. -/
def block00 {n : ℕ} (W : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ := Matrix.of fun j l ↦ W (0, j) (0, l)

/-- Upper-right `n × n` block `(0,1)` of a matrix on `Fin 2 × Fin n`. -/
def block01 {n : ℕ} (W : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ := Matrix.of fun j l ↦ W (0, j) (1, l)

/-- Lower-right `n × n` block `(1,1)` of a matrix on `Fin 2 × Fin n`. -/
def block11 {n : ℕ} (W : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ := Matrix.of fun j l ↦ W (1, j) (1, l)

/-- Definitional expansion of `Matrix.block00`. -/
theorem block00_def {n : ℕ} (W : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) :
    block00 W = Matrix.of fun j l ↦ W (0, j) (0, l) := by rfl

/-- Definitional expansion of `Matrix.block01`. -/
theorem block01_def {n : ℕ} (W : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) :
    block01 W = Matrix.of fun j l ↦ W (0, j) (1, l) := by rfl

/-- Definitional expansion of `Matrix.block11`. -/
theorem block11_def {n : ℕ} (W : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) :
    block11 W = Matrix.of fun j l ↦ W (1, j) (1, l) := by rfl

/-- Entrywise evaluation of `Matrix.block00`. -/
@[simp, grind =]
theorem block00_apply {n : ℕ} (W : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) (j l : Fin n) :
    block00 W j l = W (0, j) (0, l) := by rfl

/-- Entrywise evaluation of `Matrix.block01`. -/
@[simp, grind =]
theorem block01_apply {n : ℕ} (W : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) (j l : Fin n) :
    block01 W j l = W (0, j) (1, l) := by rfl

/-- Entrywise evaluation of `Matrix.block11`. -/
@[simp, grind =]
theorem block11_apply {n : ℕ} (W : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) (j l : Fin n) :
    block11 W j l = W (1, j) (1, l) := by rfl

/-- The `(0,0)` block of a Hermitian matrix on `Fin 2 × Fin n` is Hermitian. -/
theorem isHermitian_block00 {n : ℕ} {W : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ}
    (hW : W.IsHermitian) : (block00 W).IsHermitian := by
  ext j l; simp [hW.apply (0, j) (0, l)]

/-- The `(1,1)` block of a Hermitian matrix on `Fin 2 × Fin n` is Hermitian. -/
theorem isHermitian_block11 {n : ℕ} {W : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ}
    (hW : W.IsHermitian) : (block11 W).IsHermitian := by
  ext j l; simp [hW.apply (1, j) (1, l)]

/-- Left partial transposition preserves `Matrix.block00`. -/
@[simp]
theorem block00_partialTransposeLeft {n : ℕ} (W : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) :
    block00 (partialTransposeLeft W) = block00 W := by ext j l; simp [partialTransposeLeft_apply]

/-- Left partial transposition preserves `Matrix.block11`. -/
@[simp]
theorem block11_partialTransposeLeft {n : ℕ} (W : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) :
    block11 (partialTransposeLeft W) = block11 W := by ext j l; simp [partialTransposeLeft_apply]

/-- For a Hermitian matrix, left partial transposition takes `Matrix.block01` to its conjugate
transpose. -/
theorem block01_partialTransposeLeft_of_isHermitian {n : ℕ}
    {W : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ} (hW : W.IsHermitian) :
    block01 (partialTransposeLeft W) = (block01 W)ᴴ := by
  ext j l; simp [partialTransposeLeft_apply, hW.apply (1, j) (0, l)]

private lemma entry_one_zero_of_isHermitian {n : ℕ}
    {W : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ} (hW : W.IsHermitian) (j l : Fin n) :
    W (1, j) (0, l) = (block01 W)ᴴ j l := by simp [hW.apply (1, j) (0, l)]

private lemma conj_kronecker_one_entry {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (W : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) (i k : Fin 2) (j l : Fin n) :
    (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ M) * W *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ M)ᴴ) (i, j) (k, l) =
      (M * Matrix.of (fun a b ↦ W (i, a) (k, b)) * Mᴴ) j l := by
  simp only [Matrix.mul_apply, kronecker_apply, conjTranspose_apply, Matrix.one_apply,
    Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k (fun b _ hb ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hb.symm])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  simp only [↓reduceIte, one_mul]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha.symm])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]; simp

/-- Conjugating `W` by `1 ⊗ₖ M` conjugates `Matrix.block00 W` by `M`. -/
theorem block00_conj_kronecker_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (W : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) :
    block00 (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ M) * W *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ M)ᴴ) = M * block00 W * Mᴴ := by
  ext j l; exact conj_kronecker_one_entry M W 0 0 j l

/-- Conjugating `W` by `1 ⊗ₖ M` conjugates `Matrix.block01 W` by `M`. -/
theorem block01_conj_kronecker_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (W : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) :
    block01 (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ M) * W *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ M)ᴴ) = M * block01 W * Mᴴ := by
  ext j l; exact conj_kronecker_one_entry M W 0 1 j l

/-- Conjugating `W` by `1 ⊗ₖ M` conjugates `Matrix.block11 W` by `M`. -/
theorem block11_conj_kronecker_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (W : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) :
    block11 (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ M) * W *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ M)ᴴ) = M * block11 W * Mᴴ := by
  ext j l; exact conj_kronecker_one_entry M W 1 1 j l

/-- The `(0,0)` block of a positive semidefinite matrix on `Fin 2 × Fin n` is positive
semidefinite. -/
theorem block00_posSemidef_of_posSemidef {n : ℕ}
    {W : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ} (hW : W.PosSemidef) :
    (block00 W).PosSemidef :=
  (show block00 W = W.submatrix (fun j ↦ (0, j)) (fun l ↦ (0, l)) from rfl) ▸
    hW.submatrix (fun j ↦ (0, j))

/-- If `W` is positive semidefinite and annihilates no nonzero product vector
`prodVec (Pi.single 0 1) y`, then `Matrix.block00 W` is positive definite. -/
theorem block00_posDef_of_no_prodVec_ker {n : ℕ}
    {W : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ} (hW : W.PosSemidef)
    (hker : ∀ y : Fin n → ℂ, y ≠ 0 → W *ᵥ prodVec (Pi.single 0 1) y ≠ 0) :
    (block00 W).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_block00 hW.isHermitian) fun y hy ↦ ?_
  let e₀ : Fin 2 → ℂ := Pi.single 0 1
  have hdot : star y ⬝ᵥ (block00 W *ᵥ y) = star (prodVec e₀ y) ⬝ᵥ (W *ᵥ prodVec e₀ y) := by
    simp [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, e₀, Pi.single_apply]
  rw [hdot]
  exact lt_of_le_of_ne (hW.dotProduct_mulVec_nonneg _) fun h0 ↦
    hker y hy (hW.dotProduct_mulVec_zero_iff.mp h0.symm)

private lemma uMul {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) : U.1 * U.1ᴴ = 1 :=
  Unitary.coe_mul_star_self U

private lemma conjMulU {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) : U.1ᴴ * U.1 = 1 :=
  Unitary.coe_star_mul_self U

private lemma unitary_diag_mul {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (a b : Fin n → ℂ) :
    (U.1 * Matrix.diagonal a * U.1ᴴ) * (U.1 * Matrix.diagonal b * U.1ᴴ) =
      U.1 * Matrix.diagonal (fun j ↦ a j * b j) * U.1ᴴ := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U.1ᴴ U.1, conjMulU U, Matrix.one_mul,
    ← Matrix.mul_assoc (Matrix.diagonal a), Matrix.diagonal_mul_diagonal]

private lemma conjTranspose_diagonal_eq {n : ℕ} (a : Fin n → ℂ) :
    (Matrix.diagonal a)ᴴ = Matrix.diagonal (star a) := by
  ext i j; by_cases hij : i = j <;> simp [conjTranspose_apply, hij, Ne.symm]

/-- If `W` is PPT and `Matrix.block00 W` is positive definite, then a `1 ⊗ₖ S` Kronecker
congruence produces a PPT matrix `W₁` with the same separability status, the same ranks of `W₁`
and `W₁.partialTransposeLeft`, and `Matrix.block00 W₁ = 1`. -/
theorem exists_schur_normalized_of_block00_posDef {n : ℕ}
    {W : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ}
    (hW : IsPPT W) (hAdef : (block00 W).PosDef) :
    ∃ W₁ : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ,
      IsPPT W₁ ∧ (W₁.IsSeparableMatrix ↔ W.IsSeparableMatrix) ∧
      W₁.rank = W.rank ∧
      (partialTransposeLeft W₁).rank = (partialTransposeLeft W).rank ∧
      block00 W₁ = 1 := by
  let hA := hAdef.isHermitian; let U := hA.eigenvectorUnitary; let ev := hA.eigenvalues
  have hev_pos : ∀ j, 0 < ev j := hAdef.eigenvalues_pos
  let d_inv : Fin n → ℂ := fun j ↦ ((Real.sqrt (ev j))⁻¹ : ℂ)
  let d_rt : Fin n → ℂ := fun j ↦ (Real.sqrt (ev j) : ℂ)
  have hsqrt (j : Fin n) : d_rt j ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hev_pos j)).ne'
  let S : Matrix (Fin n) (Fin n) ℂ := U.1 * Matrix.diagonal d_inv * U.1ᴴ
  let S_inv : Matrix (Fin n) (Fin n) ℂ := U.1 * Matrix.diagonal d_rt * U.1ᴴ
  have hdiag_lr : Matrix.diagonal (fun j ↦ d_inv j * d_rt j) = 1 := by
    ext j k; by_cases hjk : j = k; · subst hjk; simp [d_inv, d_rt, inv_mul_cancel₀ (hsqrt j)]
    · simp [hjk]
  have hS : IsUnit S := ⟨⟨S, S_inv,
    by rw [unitary_diag_mul, hdiag_lr, Matrix.mul_one, uMul U],
    by rw [unitary_diag_mul, show Matrix.diagonal (fun j ↦ d_rt j * d_inv j) = 1 by
      simpa only [mul_comm] using hdiag_lr, Matrix.mul_one, uMul U]⟩, rfl⟩
  have hS_herm : Sᴴ = S := by
    have hd : star d_inv = d_inv := by ext j; simp [d_inv, Complex.conj_ofReal]
    simp only [S, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_diagonal_eq, hd,
      Matrix.mul_assoc]
  have hspec : block00 W = U.1 * Matrix.diagonal (Complex.ofReal ∘ ev) * U.1ᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hA.spectral_theorem
  have hnorm00 : S * block00 W * Sᴴ = 1 := by
    rw [hS_herm, hspec, unitary_diag_mul, unitary_diag_mul, show
        Matrix.diagonal (fun j ↦ (d_inv j * (Complex.ofReal ∘ ev) j) * d_inv j) = 1 by
      ext j k; by_cases hjk : j = k
      · subst hjk; simp only [Function.comp_apply, d_inv, Matrix.diagonal_apply_eq, one_apply_eq]
        change (d_rt j)⁻¹ * (ev j : ℂ) * (d_rt j)⁻¹ = 1
        rw [show (ev j : ℂ) = d_rt j * d_rt j by
          simp [d_rt, ← Complex.ofReal_mul, Real.mul_self_sqrt (hev_pos j).le]]
        field_simp [hsqrt j]
      · simp [hjk], Matrix.mul_one, uMul U]
  let W₁ : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ :=
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ S) * W * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ S)ᴴ
  refine ⟨W₁, IsPPT.conj_kronecker hW _ S,
    isSeparableMatrix_conj_kronecker_iff_of_isUnit isUnit_one hS,
    rank_conj_kronecker_of_isUnit isUnit_one hS W, ?_,
    by simpa [W₁] using (block00_conj_kronecker_one S W).trans hnorm00⟩
  have h1star : (1 : Matrix (Fin 2) (Fin 2) ℂ).map star = 1 := by ext i j; simp [Matrix.one_apply]
  simpa only [W₁, partialTransposeLeft_kronecker_conj, h1star] using
    rank_conj_kronecker_of_isUnit isUnit_one hS (partialTransposeLeft W)

private def ofBlocks {n : ℕ} (A B₁ B₂ D : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ :=
  Matrix.of fun p q ↦ if p.1 = 0 then (if q.1 = 0 then A p.2 q.2 else B₁ p.2 q.2)
    else (if q.1 = 0 then B₂ p.2 q.2 else D p.2 q.2)

private lemma ofBlocks_conjTranspose {n : ℕ} (A B₁ B₂ D : Matrix (Fin n) (Fin n) ℂ) :
    (ofBlocks A B₁ B₂ D)ᴴ = ofBlocks Aᴴ B₂ᴴ B₁ᴴ Dᴴ := by
  ext ⟨i, j⟩ ⟨k, l⟩; fin_cases i <;> fin_cases k <;> simp [ofBlocks, conjTranspose_apply]

private lemma ofBlocks_mul {n : ℕ} (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin n) (Fin n) ℂ) :
    ofBlocks A₁ B₁ C₁ D₁ * ofBlocks A₂ B₂ C₂ D₂ = ofBlocks (A₁ * A₂ + B₁ * C₂)
      (A₁ * B₂ + B₁ * D₂) (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
  ext ⟨i, j⟩ ⟨k, l⟩; fin_cases i <;> fin_cases k <;>
    simp [ofBlocks, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma rank_ofBlocks_one_zero {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) :
    (ofBlocks 1 0 0 D).rank = n + D.rank := by
  let e : LinearMap.range (ofBlocks 1 0 0 D).mulVecLin ≃ₗ[ℂ]
      (Fin n → ℂ) × LinearMap.range D.mulVecLin :=
    { toFun := fun y ↦ (fun j ↦ y.1 (0, j), ⟨fun j ↦ y.1 (1, j), by
        rcases y.2 with ⟨x, hx⟩
        exact ⟨fun j ↦ x (1, j), by
          ext j; simpa [ofBlocks, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
            using congrFun hx (1, j)⟩⟩)
      invFun := fun ⟨a, b⟩ ↦ ⟨fun p ↦ if p.1 = 0 then a p.2 else b.1 p.2, by
        rcases b.2 with ⟨x, hx⟩
        refine ⟨fun p ↦ if p.1 = 0 then a p.2 else x p.2, ?_⟩
        ext ⟨i, j⟩; fin_cases i
        · simp [ofBlocks, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
            Matrix.one_apply]
        · simpa [ofBlocks, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
            using congrFun hx j⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by ext ⟨i, j⟩; fin_cases i <;> rfl)
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ Prod.ext rfl (Subtype.ext rfl)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [Matrix.rank, Matrix.rank, e.finrank_eq, Module.finrank_prod,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

private lemma schur_complement_posSemidef_aux {n : ℕ}
    {M : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ}
    (hHerm : M.IsHermitian) (h00 : block00 M = 1) (hM : M.PosSemidef) :
    (block11 M - (block01 M)ᴴ * block01 M).PosSemidef ∧
      M.rank = n + (block11 M - (block01 M)ᴴ * block01 M).rank := by
  let B := block01 M; let C := block11 M
  let L := ofBlocks 1 0 (-Bᴴ) 1; let L_inv := ofBlocks 1 0 Bᴴ 1
  have h1 : ofBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 0 1 = 1 := by
    ext ⟨i, j⟩ ⟨k, l⟩; fin_cases i <;> fin_cases k <;> simp [ofBlocks, Matrix.one_apply]
  have hL : IsUnit L := ⟨⟨L, L_inv, by simp [L, L_inv, ofBlocks_mul, h1],
    by simp [L, L_inv, ofBlocks_mul, h1]⟩, rfl⟩
  have hM_eq : M = ofBlocks 1 B Bᴴ C := by
    ext ⟨i, j⟩ ⟨k, l⟩; fin_cases i <;> fin_cases k <;>
      simp [ofBlocks, B, C, ← h00, entry_one_zero_of_isHermitian hHerm]
  have hcong : L * M * Lᴴ = ofBlocks 1 0 0 (C - Bᴴ * B) := by
    rw [hM_eq]; simp only [L, ofBlocks_conjTranspose, conjTranspose_one, conjTranspose_zero,
      conjTranspose_neg, conjTranspose_conjTranspose, ofBlocks_mul]
    simp [sub_eq_add_neg, add_comm]
  refine ⟨(show C - Bᴴ * B = (ofBlocks 1 0 0 (C - Bᴴ * B)).submatrix (fun j ↦ (1, j))
      (fun l ↦ (1, l)) by ext j l; simp [ofBlocks]) ▸
    (hcong ▸ hM.mul_mul_conjTranspose_same L).submatrix (fun j ↦ (1, j)), ?_⟩
  rw [← rank_conjTranspose_mul_mul hL M, hcong, rank_ofBlocks_one_zero]

/-- **Schur Complement for Block-Normalized Matrices**: for Hermitian `W₁` with
`Matrix.block00 W₁ = 1`, `W₁.PosSemidef` implies positive semidefiniteness of the Schur
complement `block11 W₁ - (block01 W₁)ᴴ * block01 W₁` and `W₁.rank = n + (...).rank`,
and symmetrically for `W₁.partialTransposeLeft` with
`block11 W₁ - block01 W₁ * (block01 W₁)ᴴ`. -/
theorem schur_complement_of_block00_one {n : ℕ}
    {W₁ : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ}
    (hHerm : W₁.IsHermitian) (h00 : block00 W₁ = 1) :
    (W₁.PosSemidef →
      (block11 W₁ - (block01 W₁)ᴴ * block01 W₁).PosSemidef ∧
      W₁.rank = n + (block11 W₁ - (block01 W₁)ᴴ * block01 W₁).rank) ∧
    ((partialTransposeLeft W₁).PosSemidef →
      (block11 W₁ - block01 W₁ * (block01 W₁)ᴴ).PosSemidef ∧
      (partialTransposeLeft W₁).rank =
        n + (block11 W₁ - block01 W₁ * (block01 W₁)ᴴ).rank) := by
  refine ⟨schur_complement_posSemidef_aux hHerm h00, fun hpt ↦ ?_⟩
  have haux := schur_complement_posSemidef_aux (isHermitian_partialTransposeLeft_iff.mpr hHerm)
    (by rw [block00_partialTransposeLeft, h00]) hpt
  rwa [block11_partialTransposeLeft, block01_partialTransposeLeft_of_isHermitian hHerm,
    conjTranspose_conjTranspose] at haux

/-! ### 3. Rank-one spectral factorization, product-vector range membership, and normal `B₁` -/

private lemma mul_vecMulVec_conjTranspose_self {m n : Type*} [Fintype n]
    (M : Matrix m n ℂ) (v : n → ℂ) :
    M * vecMulVec v (star v) * Mᴴ = vecMulVec (M *ᵥ v) (star (M *ᵥ v)) := by
  ext a b
  simp only [Matrix.mul_apply, vecMulVec_apply, conjTranspose_apply, Pi.star_apply, mulVec,
    dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- A rank-one positive semidefinite complex matrix factors as `vecMulVec u (star u)` with
`u ≠ 0`. -/
theorem exists_rankOne_vecMulVec_of_posSemidef_rank_one {n : ℕ}
    {D : Matrix (Fin n) (Fin n) ℂ} (hD : D.PosSemidef) (hrank : D.rank = 1) :
    ∃ u : Fin n → ℂ, u ≠ 0 ∧ D = vecMulVec u (star u) := by
  let hHerm := hD.isHermitian; let U := hHerm.eigenvectorUnitary; let ev := hHerm.eigenvalues
  have hspec : D = U.1 * Matrix.diagonal (Complex.ofReal ∘ ev) * U.1ᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
      using hHerm.spectral_theorem
  have hcard : Fintype.card {i : Fin n // (Complex.ofReal ∘ ev) i ≠ 0} = 1 := by
    rw [← Matrix.rank_diagonal (Complex.ofReal ∘ ev),
      ← rank_conjTranspose_mul_mul ⟨⟨U.1, U.1ᴴ, uMul U, conjMulU U⟩, rfl⟩
        (Matrix.diagonal (Complex.ofReal ∘ ev)), ← hspec, hrank]
  obtain ⟨⟨i₀, hi₀⟩, huniq⟩ := Fintype.card_eq_one_iff.mp hcard
  have hev_ne : ev i₀ ≠ 0 := fun h0 ↦ hi₀ (by simp [h0])
  have hev_pos : 0 < ev i₀ := lt_of_le_of_ne (hD.eigenvalues_nonneg i₀) hev_ne.symm
  have hev_zero : ∀ i : Fin n, i ≠ i₀ → ev i = 0 := fun i hi ↦ by
    by_contra hne; exact hi (congrArg Subtype.val (huniq ⟨i, Complex.ofReal_ne_zero.mpr hne⟩))
  let c : ℂ := (Real.sqrt (ev i₀) : ℂ); let w : Fin n → ℂ := c • Pi.single i₀ 1
  have hsq : c * star c = (ev i₀ : ℂ) := by
    simp [c, ← Complex.ofReal_mul, Real.mul_self_sqrt hev_pos.le]
  have hdiag : Matrix.diagonal (Complex.ofReal ∘ ev) = vecMulVec w (star w) := by
    ext i j; by_cases hi : i = i₀ <;> by_cases hj : j = i₀
    · subst hi hj; simpa [w, vecMulVec_apply] using hsq.symm
    · subst hi; simp [w, vecMulVec_apply, hj, Ne.symm hj]
    · subst hj; simp [w, vecMulVec_apply, hi]
    · by_cases hij : i = j <;> simp [w, vecMulVec_apply, hi, hj, hij, hev_zero]
  let u : Fin n → ℂ := U.1 *ᵥ w
  have hu_ne : u ≠ 0 :=
    fun hu0 ↦ (Real.sqrt_pos.mpr hev_pos).ne' <| Complex.ofReal_eq_zero.mp <| by
      have hback : U.1ᴴ *ᵥ u = w := by simp [u, mulVec_mulVec, conjMulU U]
      rw [hu0, mulVec_zero] at hback
      exact (by simpa [w] using congrFun hback.symm i₀ : c = 0)
  exact ⟨u, hu_ne, by rw [hspec, hdiag, mul_vecMulVec_conjTranspose_self]⟩

/-- **Product-Vector Range Membership**: if `W₁` is Hermitian with `Matrix.block00 W₁ = 1`,
`block11 W₁ = (block01 W₁)ᴴ * block01 W₁ + vecMulVec u (star u)` (`u ≠ 0`), and
`(block01 W₁)ᴴ *ᵥ y = μ • y - c • u`, then
`prodVec ![1, μ] y ∈ LinearMap.range W₁.mulVecLin`. -/
theorem prodVec_mem_range_of_block00_one {n : ℕ}
    {W₁ : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ}
    (hHerm : W₁.IsHermitian) (h00 : block00 W₁ = 1)
    {u y : Fin n → ℂ} (hu : u ≠ 0) {μ c : ℂ}
    (hC₁ : block11 W₁ = (block01 W₁)ᴴ * block01 W₁ + vecMulVec u (star u))
    (hy : (block01 W₁)ᴴ *ᵥ y = μ • y - c • u) :
    prodVec ![1, μ] y ∈ LinearMap.range W₁.mulVecLin := by
  have hudot : star u ⬝ᵥ u ≠ 0 := by
    have hpos := PosDef.one.dotProduct_mulVec_pos hu; rw [one_mulVec] at hpos; exact hpos.ne'
  let B₁ := block01 W₁; let ξ₁ : Fin n → ℂ := (c / (star u ⬝ᵥ u)) • u
  let ξ₀ : Fin n → ℂ := y - B₁ *ᵥ ξ₁
  refine ⟨fun p ↦ if p.1 = 0 then ξ₀ p.2 else ξ₁ p.2, ?_⟩
  ext ⟨i, j⟩
  simp only [mulVecLin_apply, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    prodVec_apply]
  fin_cases i
  · change ∑ x : Fin n, W₁ (0, j) (0, x) * ξ₀ x + ∑ x : Fin n, W₁ (0, j) (1, x) * ξ₁ x =
      ![1, μ] 0 * y j
    rw [show ∑ x : Fin n, W₁ (0, j) (0, x) * ξ₀ x = (block00 W₁ *ᵥ ξ₀) j from rfl, h00,
      one_mulVec, show ∑ x, W₁ (0, j) (1, x) * ξ₁ x = (B₁ *ᵥ ξ₁) j from rfl]
    simp [ξ₀]
  · simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
    have h10 : ∑ x : Fin n, W₁ (1, j) (0, x) * ξ₀ x = (B₁ᴴ *ᵥ ξ₀) j :=
      Finset.sum_congr rfl fun x _ ↦ by rw [entry_one_zero_of_isHermitian hHerm j x]
    have hvec : vecMulVec u (star u) *ᵥ ξ₁ = c • u := by
      ext k; change ∑ x : Fin n, u k * star (u x) * (c / (star u ⬝ᵥ u) * u x) = c * u k
      rw [show (∑ x, u k * star (u x) * (c / (star u ⬝ᵥ u) * u x)) =
          u k * (c / (star u ⬝ᵥ u)) * (star u ⬝ᵥ u) by
        simp only [dotProduct, Finset.mul_sum, Pi.star_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        mul_assoc, div_mul_cancel₀ _ hudot, mul_comm]
    have hcalc : B₁ᴴ *ᵥ ξ₀ + block11 W₁ *ᵥ ξ₁ = μ • y := by
      rw [hC₁, add_mulVec]
      change B₁ᴴ *ᵥ ξ₀ + ((B₁ᴴ * B₁) *ᵥ ξ₁ + vecMulVec u (star u) *ᵥ ξ₁) = μ • y
      rw [hvec, ← mulVec_mulVec]; dsimp only [ξ₀]; rw [mulVec_sub, hy]; abel
    simpa [h10, show ∑ x, W₁ (1, j) (1, x) * ξ₁ x = (block11 W₁ *ᵥ ξ₁) j from rfl] using
      congrFun hcalc j

/-- **Partial-Transpose Product-Vector Range Membership**: symmetric counterpart of
`Matrix.prodVec_mem_range_of_block00_one` for `W₁.partialTransposeLeft`. -/
theorem prodVec_mem_range_partialTransposeLeft_of_block00_one {n : ℕ}
    {W₁ : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ}
    (hHerm : W₁.IsHermitian) (h00 : block00 W₁ = 1)
    {v y : Fin n → ℂ} (hv : v ≠ 0) {μ c : ℂ}
    (hC₁ : block11 W₁ = block01 W₁ * (block01 W₁)ᴴ + vecMulVec v (star v))
    (hy : block01 W₁ *ᵥ y = μ • y - c • v) :
    prodVec ![1, μ] y ∈ LinearMap.range (partialTransposeLeft W₁).mulVecLin := by
  have hpt := block01_partialTransposeLeft_of_isHermitian hHerm
  exact prodVec_mem_range_of_block00_one (isHermitian_partialTransposeLeft_iff.mpr hHerm)
    (by rw [block00_partialTransposeLeft, h00]) hv
    (by rwa [block11_partialTransposeLeft, hpt, conjTranspose_conjTranspose])
    (by rwa [hpt, conjTranspose_conjTranspose])

private def liftUnit {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ M i' j') j) i

private lemma liftUnit_conjTranspose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    (liftUnit M)ᴴ = liftUnit Mᴴ := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;> simp [liftUnit]

private lemma liftUnit_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    liftUnit A * liftUnit B = liftUnit (A * B) := by
  ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_succ, liftUnit, Matrix.of_apply]
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp

private lemma liftUnit_one {n : ℕ} : liftUnit (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [liftUnit, Matrix.one_apply, eq_comm, Fin.succ_ne_zero, Fin.succ_inj]

/-- Every finite normal complex matrix `B` (`Bᴴ * B = B * Bᴴ`) is unitarily diagonalizable:
`B = U.1 * Matrix.diagonal d * U.1ᴴ`. -/
theorem normal_matrix_unitary_diag {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (hB : Bᴴ * B = B * Bᴴ) :
    ∃ (U : Matrix.unitaryGroup (Fin n) ℂ) (d : Fin n → ℂ),
      B = U.1 * Matrix.diagonal d * U.1ᴴ := by
  induction n with
  | zero => refine ⟨1, Fin.elim0, ?_⟩; ext i; exact Fin.elim0 i
  | succ n ih =>
    let _ : Nonempty (Fin (n + 1)) := ⟨0⟩
    obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue B.mulVecLin
    obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (Module.End.hasEigenvalue_iff.mp hlam)
    have hBu₀ : B *ᵥ u₀ = lam • u₀ := Module.End.mem_eigenspace_iff.mp hu₀_mem
    have hBHu₀ : Bᴴ *ᵥ u₀ = star lam • u₀ := by
      let A := B - lam • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
      have hA_norm : Aᴴ * A = A * Aᴴ := by
        simp only [A, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, Matrix.sub_mul,
          Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
          smul_sub, smul_smul, hB]; rw [mul_comm (star lam) lam]; abel
      have hdot : star (Aᴴ *ᵥ u₀) ⬝ᵥ
          ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ (Aᴴ *ᵥ u₀)) = 0 := by
        rw [one_mulVec, star_mulVec, ← dotProduct_mulVec, conjTranspose_conjTranspose,
          mulVec_mulVec, ← hA_norm, ← mulVec_mulVec,
          show A *ᵥ u₀ = 0 by simp [A, sub_mulVec, smul_mulVec, hBu₀],
          mulVec_zero, dotProduct_zero]
      have hzero := PosDef.one.posSemidef.dotProduct_mulVec_zero_iff.mp hdot
      rw [one_mulVec] at hzero
      exact sub_eq_zero.mp (by simpa [A, sub_mulVec, smul_mulVec] using hzero)
    obtain ⟨U₀, c, _, hU₀⟩ := exists_unitary_mulVec_single_zero (Nat.succ_pos n) u₀ hu₀_ne
    let C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := U₀.1ᴴ * B * U₀.1
    let e₀ : Fin (n + 1) → ℂ := Pi.single ⟨0, Nat.succ_pos n⟩ 1
    have hCe₀ : C *ᵥ e₀ = lam • e₀ := by
      dsimp only [C]; rw [← mulVec_mulVec, ← mulVec_mulVec, hU₀, mulVec_smul, hBu₀,
        smul_comm c lam u₀, mulVec_smul, ← hU₀, mulVec_mulVec, conjMulU U₀, one_mulVec]
    have hCHe₀ : Cᴴ *ᵥ e₀ = star lam • e₀ := by
      rw [show Cᴴ = U₀.1ᴴ * Bᴴ * U₀.1 by simp [C, conjTranspose_mul, Matrix.mul_assoc],
        ← mulVec_mulVec, ← mulVec_mulVec, hU₀, mulVec_smul, hBHu₀, smul_comm c (star lam) u₀,
        mulVec_smul, ← hU₀, mulVec_mulVec, conjMulU U₀, one_mulVec]
    have hC00 : C 0 0 = lam := by simpa [e₀, mulVec_single_one] using congrFun hCe₀ 0
    have hCi0 (i' : Fin n) : C i'.succ 0 = 0 := by
      simpa [e₀, mulVec_single_one] using congrFun hCe₀ i'.succ
    have hC0j (j' : Fin n) : C 0 j'.succ = 0 := by
      simpa [e₀, mulVec_single_one] using congrArg star (congrFun hCHe₀ j'.succ)
    have hC_norm : Cᴴ * C = C * Cᴴ := by
      simp only [C, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U₀.1 U₀.1ᴴ, uMul U₀, Matrix.one_mul,
        ← Matrix.mul_assoc U₀.1 U₀.1ᴴ, uMul U₀, Matrix.one_mul,
        ← Matrix.mul_assoc Bᴴ B U₀.1, hB, Matrix.mul_assoc B Bᴴ U₀.1]
    let B' : Matrix (Fin n) (Fin n) ℂ := C.submatrix Fin.succ Fin.succ
    have hB'_norm : B'ᴴ * B' = B' * B'ᴴ := by
      ext i j; have hent := congrFun (congrFun hC_norm i.succ) j.succ
      simp only [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_succ, hCi0, hC0j,
        star_zero, mul_zero, zero_add] at hent
      simpa [B', Matrix.mul_apply, conjTranspose_apply] using hent
    obtain ⟨U', d', hB'⟩ := ih B' hB'_norm
    let U₁ : Matrix.unitaryGroup (Fin (n + 1)) ℂ := ⟨liftUnit U'.1, by
      change (liftUnit U'.1)ᴴ * liftUnit U'.1 = 1 ∧ liftUnit U'.1 * (liftUnit U'.1)ᴴ = 1
      rw [liftUnit_conjTranspose, liftUnit_mul, liftUnit_mul, conjMulU U', uMul U', liftUnit_one]
      exact ⟨rfl, rfl⟩⟩
    let d : Fin (n + 1) → ℂ := Fin.cases lam d'
    have hC_eq : C = U₁.1 * Matrix.diagonal d * U₁.1ᴴ := by
      change C = liftUnit U'.1 * Matrix.diagonal d * (liftUnit U'.1)ᴴ
      rw [liftUnit_conjTranspose]; ext i j
      simp only [Matrix.mul_apply, Fin.sum_univ_succ, liftUnit, Matrix.of_apply,
        Matrix.diagonal_apply, Fin.succ_ne_zero, Fin.succ_inj, d]
      cases i using Fin.cases with
      | zero => cases j using Fin.cases <;> [simpa using hC00; simp [hC0j _, eq_comm]]
      | succ i' => cases j using Fin.cases with
        | zero => simp [hCi0 i', eq_comm]
        | succ j' =>
          have hsub := congrFun (congrFun hB' i') j'
          simp only [Matrix.mul_apply, conjTranspose_apply, B', Matrix.submatrix_apply,
            Matrix.diagonal_apply] at hsub
          simpa [eq_comm, Finset.sum_mul] using hsub
    refine ⟨U₀ * U₁, d, ?_⟩
    rw [show B = U₀.1 * C * U₀.1ᴴ by simp only [C, Matrix.mul_assoc]; rw [← Matrix.mul_assoc U₀.1,
      uMul U₀, Matrix.one_mul, Matrix.mul_one], hC_eq]
    simp [conjTranspose_mul, Matrix.mul_assoc]

private lemma schur_conj_lower {n : ℕ} {M B C D : Matrix (Fin n) (Fin n) ℂ}
    (hMR : Mᴴ * M = 1) (hC : C = Bᴴ * B + D) :
    M * C * Mᴴ = (M * B * Mᴴ)ᴴ * (M * B * Mᴴ) + M * D * Mᴴ := by
  rw [hC, Matrix.mul_add, Matrix.add_mul]; congr 1
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Mᴴ M, hMR, Matrix.one_mul]

private lemma schur_conj_upper {n : ℕ} {M B C D : Matrix (Fin n) (Fin n) ℂ}
    (hMR : Mᴴ * M = 1) (hC : C = B * Bᴴ + D) :
    M * C * Mᴴ = (M * B * Mᴴ) * (M * B * Mᴴ)ᴴ + M * D * Mᴴ := by
  rw [hC, Matrix.mul_add, Matrix.add_mul]; congr 1
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Mᴴ M, hMR, Matrix.one_mul]

/-- **Normal-Block Separability**: if `W₁` is Hermitian with `Matrix.block00 W₁ = 1`, positive
semidefinite Schur complement `block11 W₁ - (block01 W₁)ᴴ * block01 W₁`, and normal
off-diagonal block `(block01 W₁)ᴴ * block01 W₁ = block01 W₁ * (block01 W₁)ᴴ`, then `W₁` is
separable. -/
theorem isSeparableMatrix_of_block00_one_normal {n : ℕ}
    {W₁ : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ}
    (hHerm : W₁.IsHermitian) (h00 : block00 W₁ = 1)
    (hD : (block11 W₁ - (block01 W₁)ᴴ * block01 W₁).PosSemidef)
    (hnorm : (block01 W₁)ᴴ * block01 W₁ = block01 W₁ * (block01 W₁)ᴴ) :
    W₁.IsSeparableMatrix := by
  let B₁ := block01 W₁; let C₁ := block11 W₁; let D₁ := C₁ - B₁ᴴ * B₁
  obtain ⟨U, d, hB₁⟩ := normal_matrix_unitary_diag B₁ hnorm
  let W₂ : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ :=
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U.1ᴴ) * W₁ * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U.1ᴴ)ᴴ
  have h00₂ : block00 W₂ = 1 := by
    rw [block00_conj_kronecker_one, conjTranspose_conjTranspose, h00, Matrix.mul_one, conjMulU U]
  have h01₂ : block01 W₂ = Matrix.diagonal d := by
    dsimp only [B₁] at hB₁; rw [block01_conj_kronecker_one, conjTranspose_conjTranspose, hB₁]
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U.1ᴴ U.1,
      conjMulU U, Matrix.one_mul, Matrix.mul_one]
  have h11₂ : block11 W₂ = (Matrix.diagonal d)ᴴ * Matrix.diagonal d + U.1ᴴ * D₁ * U.1 := by
    have h := schur_conj_lower (M := U.1ᴴ) (by rw [conjTranspose_conjTranspose]; exact uMul U)
      (show C₁ = B₁ᴴ * B₁ + D₁ by simp [D₁])
    rw [conjTranspose_conjTranspose] at h
    simpa [W₂, block11_conj_kronecker_one, ← h01₂, block01_conj_kronecker_one] using h
  let P₁ : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ := ∑ k : Fin n,
    vecMulVec (prodVec ![1, star (d k)] (Pi.single k 1))
      (star (prodVec ![1, star (d k)] (Pi.single k 1)))
  rcases posSemidef_iff_eq_sum_vecMulVec.mp (by
      simpa [conjTranspose_conjTranspose] using hD.conjTranspose_mul_mul_same U.1) with ⟨r, v, hv⟩
  let P₂ : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ :=
    ∑ m : Fin r, vecMulVec (prodVec ![0, 1] (v m)) (star (prodVec ![0, 1] (v m)))
  have hW₂_eq : W₂ = P₁ + P₂ := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.add_apply, P₁, P₂, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply,
      prodVec_apply, star_mul]
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
    · rw [← block00_apply W₂ a b, h00₂]
      by_cases h : a = b <;> simp [Pi.single_apply, Matrix.one_apply, h]
    · rw [← block01_apply W₂ a b, h01₂]; by_cases h : a = b <;> simp [Pi.single_apply, h]
    · rw [entry_one_zero_of_isHermitian (W := W₂) (by change W₂ᴴ = W₂; simp only [W₂,
        conjTranspose_mul, conjTranspose_conjTranspose, hHerm.eq, Matrix.mul_assoc]) a b, h01₂]
      by_cases h : a = b <;> simp [Pi.single_apply, conjTranspose_apply, eq_comm, h]
    · have hv_ab := congrFun (congrFun hv a) b
      simp only [Matrix.sum_apply, vecMulVec_apply, Pi.star_apply] at hv_ab
      rw [← block11_apply W₂ a b, h11₂, Matrix.add_apply, hv_ab]
      by_cases h : a = b <;>
        simp [Pi.single_apply, Matrix.mul_apply, Matrix.diagonal_apply, eq_comm, h]
  exact (isSeparableMatrix_conj_kronecker_iff_of_isUnit isUnit_one
      ⟨⟨U.1ᴴ, U.1, conjMulU U, uMul U⟩, rfl⟩).mp (by
    simpa [W₂, hW₂_eq] using (IsSeparableMatrix.sum Finset.univ fun _ _ ↦
      IsSeparableMatrix.single _ _).add
      (IsSeparableMatrix.sum Finset.univ fun _ _ ↦ IsSeparableMatrix.single _ _))

/-! ### 4. `2 × 2` PPT matrices are separable -/

private lemma rank_finTwo_finTwo_le (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    A.rank ≤ 4 := by
  simpa [Matrix.rank, Module.finrank_fintype_fun_eq_card] using
    Submodule.finrank_le (LinearMap.range A.mulVecLin)

private lemma rankOne_commutator_zero_of_entry_zero {u v : Fin 2 → ℂ} (hv : v = star u)
    (hu1 : u 1 = 0) : vecMulVec v (star v) - vecMulVec u (star u) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply, hv, hu1, mul_comm]

private def fourierTwo : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2)⁻¹ : ℂ) • !![1, 1; Complex.I, -Complex.I]

private lemma fourierTwo_mul_conjTranspose : fourierTwo * fourierTwoᴴ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [fourierTwo, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply,
      Complex.conj_ofReal] <;> ring_nf <;>
    simp [Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]

private lemma fourierTwo_conjTranspose_mul : fourierTwoᴴ * fourierTwo = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [fourierTwo, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply,
      Complex.conj_ofReal] <;> ring_nf <;>
    simp [Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt zero_le_two] <;> norm_num

private lemma exists_diag_commutator_finTwo {B₁ : Matrix (Fin 2) (Fin 2) ℂ}
    (hK₁ : B₁ᴴ * B₁ - B₁ * B₁ᴴ ≠ 0) :
    ∃ (Q : Matrix.unitaryGroup (Fin 2) ℂ) (a : ℝ), 0 < a ∧
      B₁ᴴ * B₁ - B₁ * B₁ᴴ = Q.1 * Matrix.diagonal ![(-a : ℂ), (a : ℂ)] * Q.1ᴴ := by
  let K₁ := B₁ᴴ * B₁ - B₁ * B₁ᴴ
  have hK₁_herm : K₁.IsHermitian :=
    (isHermitian_conjTranspose_mul_self B₁).sub (isHermitian_mul_conjTranspose_self B₁)
  let Q₀ := hK₁_herm.eigenvectorUnitary; let μ₀ := hK₁_herm.eigenvalues
  have hK₁_spec : K₁ = Q₀.1 * Matrix.diagonal (Complex.ofReal ∘ μ₀) * Q₀.1ᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
      using hK₁_herm.spectral_theorem
  have hμ_sum : μ₀ 0 + μ₀ 1 = 0 := by
    have htr := hK₁_herm.trace_eq_sum_eigenvalues
    rw [show K₁.trace = 0 by simp [K₁, Matrix.trace_sub, Matrix.trace_mul_comm B₁ᴴ B₁],
      Fin.sum_univ_two] at htr
    exact Complex.ofReal_eq_zero.mp (by simpa [μ₀] using htr.symm)
  have hμ₀_ne : μ₀ 0 ≠ 0 := fun h0 ↦ hK₁ (hK₁_herm.eigenvalues_eq_zero_iff.mp (by
    ext i; fin_cases i <;> [exact h0; exact (by linarith : μ₀ 1 = 0)]))
  let S_swap : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
  have hS_unit : S_swap ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [S_swap, Matrix.mul_apply, Fin.sum_univ_two])
  rcases lt_or_gt_of_ne hμ₀_ne with hneg | hpos
  · refine ⟨Q₀, -μ₀ 0, neg_pos.mpr hneg, ?_⟩
    change K₁ = _; rw [hK₁_spec]; congr 2; ext i j
    fin_cases i <;> fin_cases j <;> simp [show μ₀ 1 = -μ₀ 0 by linarith]
  · refine ⟨Q₀ * ⟨S_swap, hS_unit⟩, μ₀ 0, hpos, ?_⟩
    have hμ1 : μ₀ 1 = -μ₀ 0 := by linarith
    have hdiag_conj : Matrix.diagonal (Complex.ofReal ∘ μ₀) =
        S_swap * Matrix.diagonal ![(-(μ₀ 0) : ℂ), (μ₀ 0 : ℂ)] * S_swapᴴ := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [S_swap, Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, hμ1]
    change K₁ = _; rw [hK₁_spec, hdiag_conj]
    simp only [Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc]

private lemma phase_align_rankOne_pair {u₂ v₂ : Fin 2 → ℂ} {a : ℝ} (ha_pos : 0 < a)
    (hK₂_eq : vecMulVec v₂ (star v₂) - vecMulVec u₂ (star u₂) =
      Matrix.diagonal ![(-a : ℂ), (a : ℂ)]) :
    ∃ u₂' : Fin 2 → ℂ,
      vecMulVec u₂' (star u₂') = vecMulVec u₂ (star u₂) ∧
      u₂' = ![star (v₂ 1), star (v₂ 0)] := by
  have he01 : v₂ 0 * star (v₂ 1) = u₂ 0 * star (u₂ 1) :=
    sub_eq_zero.mp (by simpa [vecMulVec_apply] using congrFun (congrFun hK₂_eq 0) 1)
  have hnorm0 : Complex.normSq (u₂ 0) - Complex.normSq (v₂ 0) = a := by
    have h := congrArg Complex.re (congrFun (congrFun hK₂_eq 0) 0)
    simp [vecMulVec_apply, Complex.mul_conj] at h; linarith
  have hnorm1 : Complex.normSq (v₂ 1) - Complex.normSq (u₂ 1) = a := by
    have h := congrArg Complex.re (congrFun (congrFun hK₂_eq 1) 1)
    simp [vecMulVec_apply, Complex.mul_conj] at h; linarith
  have hnorm_prod : Complex.normSq (v₂ 0) * Complex.normSq (v₂ 1) =
      Complex.normSq (u₂ 0) * Complex.normSq (u₂ 1) := by
    simpa [Complex.normSq_mul, Complex.star_def, Complex.normSq_conj] using
      congrArg Complex.normSq he01
  have hsq_01 : Complex.normSq (v₂ 0) = Complex.normSq (u₂ 1) := by
    rw [show Complex.normSq (u₂ 0) = Complex.normSq (v₂ 0) + a by linarith,
      show Complex.normSq (v₂ 1) = Complex.normSq (u₂ 1) + a by linarith] at hnorm_prod
    have hmul : (Complex.normSq (v₂ 0) - Complex.normSq (u₂ 1)) * a = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right ha_pos.ne')
  have hsq_10 : Complex.normSq (v₂ 1) = Complex.normSq (u₂ 0) := by linarith
  have hv₂1_ne : v₂ 1 ≠ 0 := fun h0 ↦ by
    simp [h0] at hnorm1; linarith [Complex.normSq_nonneg (u₂ 1)]
  let ζ : ℂ := star (u₂ 0) / v₂ 1
  have hvu : star (u₂ 0) * u₂ 0 = star (v₂ 1) * v₂ 1 := by
    simp only [Complex.star_def, mul_comm _ (u₂ 0), mul_comm _ (v₂ 1), Complex.mul_conj, hsq_10]
  have hcross : star (u₂ 0) * u₂ 1 = star (v₂ 0) * v₂ 1 := by
    simpa [star_mul, star_star, mul_comm] using (congrArg star he01).symm
  refine ⟨ζ • u₂, ?_, ?_⟩
  · have hζ_norm : ζ * star ζ = 1 := by
      have hden : star (v₂ 1) * v₂ 1 ≠ 0 := mul_ne_zero (star_ne_zero.mpr hv₂1_ne) hv₂1_ne
      rw [show ζ * star ζ = (star (u₂ 0) * u₂ 0) / (star (v₂ 1) * v₂ 1) by
        simp only [ζ, star_div₀, star_star]; ring, hvu, div_self hden]
    ext i j; simp only [vecMulVec_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul]
    rw [show ζ * u₂ i * (star (u₂ j) * star ζ) = (ζ * star ζ) * (u₂ i * star (u₂ j)) by ring,
      hζ_norm, one_mul]
  · ext i; fin_cases i
    · change ζ * u₂ 0 = star (v₂ 1)
      rw [div_mul_eq_mul_div, hvu, mul_div_cancel_right₀ _ hv₂1_ne]
    · change ζ * u₂ 1 = star (v₂ 0)
      rw [div_mul_eq_mul_div, hcross, mul_div_cancel_right₀ _ hv₂1_ne]

private lemma isSeparableMatrix_of_block00_one_rank_three
    {W₁ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hW₁ : IsPPT W₁) (h00₁ : block00 W₁ = 1)
    (hrk₁ : W₁.rank = 3) (hrkPT₁ : (partialTransposeLeft W₁).rank = 3)
    (hih₁ : ∀ W' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      IsPPT W' → pptRankSum W' < pptRankSum W₁ → W'.IsSeparableMatrix) :
    W₁.IsSeparableMatrix := by
  have hsc := schur_complement_of_block00_one hW₁.posSemidef.isHermitian h00₁
  obtain ⟨hD₁_psd, hD₁_rk⟩ := hsc.1 hW₁.posSemidef
  obtain ⟨hD₂_psd, hD₂_rk⟩ := hsc.2 hW₁.posSemidef_partialTransposeLeft
  obtain ⟨u₁, _, hD₁_eq⟩ := exists_rankOne_vecMulVec_of_posSemidef_rank_one hD₁_psd (by omega)
  obtain ⟨v₁, _, hD₂_eq⟩ := exists_rankOne_vecMulVec_of_posSemidef_rank_one hD₂_psd (by omega)
  let B₁ := block01 W₁; let C₁ := block11 W₁
  by_cases hK₁ : B₁ᴴ * B₁ - B₁ * B₁ᴴ = 0
  · exact isSeparableMatrix_of_block00_one_normal hW₁.posSemidef.isHermitian h00₁ hD₁_psd
      (sub_eq_zero.mp hK₁)
  obtain ⟨Q, a, ha_pos, hK₁_diag⟩ := exists_diag_commutator_finTwo hK₁
  let W₂ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Q.1ᴴ) * W₁ * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Q.1ᴴ)ᴴ
  have hQ_unit : IsUnit Q.1ᴴ := ⟨⟨Q.1ᴴ, Q.1, conjMulU Q, uMul Q⟩, rfl⟩
  have h00₂ : block00 W₂ = 1 := by
    rw [block00_conj_kronecker_one, conjTranspose_conjTranspose, h00₁, Matrix.mul_one, conjMulU Q]
  let B₂ := block01 W₂; let C₂ := block11 W₂
  let u₂ : Fin 2 → ℂ := Q.1ᴴ *ᵥ u₁; let v₂ : Fin 2 → ℂ := Q.1ᴴ *ᵥ v₁
  have hC₂_u : C₂ = B₂ᴴ * B₂ + vecMulVec u₂ (star u₂) := by
    have h := schur_conj_lower (M := Q.1ᴴ) (by rw [conjTranspose_conjTranspose]; exact uMul Q)
      (show C₁ = B₁ᴴ * B₁ + vecMulVec u₁ (star u₁) by rw [← hD₁_eq]; simp [C₁, B₁])
    rw [mul_vecMulVec_conjTranspose_self] at h
    simpa [W₂, C₂, B₂, u₂, block11_conj_kronecker_one, block01_conj_kronecker_one] using h
  have hC₂_v : C₂ = B₂ * B₂ᴴ + vecMulVec v₂ (star v₂) := by
    have h := schur_conj_upper (M := Q.1ᴴ) (by rw [conjTranspose_conjTranspose]; exact uMul Q)
      (show C₁ = B₁ * B₁ᴴ + vecMulVec v₁ (star v₁) by rw [← hD₂_eq]; simp [C₁, B₁])
    rw [mul_vecMulVec_conjTranspose_self] at h
    simpa [W₂, C₂, B₂, v₂, block11_conj_kronecker_one, block01_conj_kronecker_one] using h
  have hBB_diff : B₂ᴴ * B₂ - B₂ * B₂ᴴ = vecMulVec v₂ (star v₂) - vecMulVec u₂ (star u₂) := by
    rw [← add_sub_cancel_right (B₂ᴴ * B₂) (vecMulVec u₂ (star u₂)), hC₂_u.symm.trans hC₂_v]; abel
  have hK₂_eq : vecMulVec v₂ (star v₂) - vecMulVec u₂ (star u₂) =
      Matrix.diagonal ![(-a : ℂ), (a : ℂ)] := by
    have hB₂_eq : B₂ = Q.1ᴴ * B₁ * Q.1 := by
      simpa [B₂, W₂, B₁] using block01_conj_kronecker_one Q.1ᴴ W₁
    rw [← hBB_diff, show B₂ᴴ * B₂ - B₂ * B₂ᴴ = Q.1ᴴ * (B₁ᴴ * B₁ - B₁ * B₁ᴴ) * Q.1 by
      simp only [hB₂_eq, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_sub,
        Matrix.sub_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q.1, uMul Q, Matrix.one_mul,
        ← Matrix.mul_assoc Q.1, uMul Q, Matrix.one_mul], hK₁_diag]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q.1ᴴ, conjMulU Q, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨u₂', hu₂'_outer, hu₂'_val⟩ := phase_align_rankOne_pair ha_pos hK₂_eq
  have hB₂_diag : B₂ 0 0 = B₂ 1 1 := by
    have htr0 : (B₂ * Matrix.diagonal ![(-a : ℂ), (a : ℂ)]).trace = 0 := by
      rw [← hK₂_eq, ← hBB_diff, Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc B₂ B₂ B₂ᴴ,
        Matrix.trace_mul_comm (B₂ * B₂) B₂ᴴ, ← Matrix.mul_assoc B₂ᴴ B₂ B₂,
        Matrix.trace_mul_comm (B₂ᴴ * B₂) B₂, sub_self]
    rw [show (B₂ * Matrix.diagonal ![(-a : ℂ), (a : ℂ)]).trace = (a : ℂ) * (B₂ 1 1 - B₂ 0 0) by
      simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply]; ring] at htr0
    exact (sub_eq_zero.mp ((mul_eq_zero.mp htr0).resolve_left
      (Complex.ofReal_ne_zero.mpr ha_pos.ne'))).symm
  let U₂ := fourierTwo
  have hU₂_unit : IsUnit U₂ :=
    ⟨⟨U₂, U₂ᴴ, fourierTwo_mul_conjTranspose, fourierTwo_conjTranspose_mul⟩, rfl⟩
  let W' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U₂) * W₂ * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U₂)ᴴ
  have hW'_ppt : IsPPT W' := IsPPT.conj_kronecker (IsPPT.conj_kronecker hW₁ _ Q.1ᴴ) _ U₂
  have h00' : block00 W' = 1 := by
    rw [block00_conj_kronecker_one, h00₂, Matrix.mul_one, fourierTwo_mul_conjTranspose]
  let S := block01 W'; let u' : Fin 2 → ℂ := U₂ *ᵥ u₂'; let v' : Fin 2 → ℂ := U₂ *ᵥ v₂
  have hC'_u : block11 W' = Sᴴ * S + vecMulVec u' (star u') := by
    have h := schur_conj_lower fourierTwo_conjTranspose_mul (hC₂_u.trans (by rw [← hu₂'_outer]))
    simpa [W', S, u', block11_conj_kronecker_one, block01_conj_kronecker_one,
      mul_vecMulVec_conjTranspose_self] using h
  have hC'_v : block11 W' = S * Sᴴ + vecMulVec v' (star v') := by
    have h := schur_conj_upper fourierTwo_conjTranspose_mul hC₂_v
    simpa [W', S, v', block11_conj_kronecker_one, block01_conj_kronecker_one,
      mul_vecMulVec_conjTranspose_self] using h
  have hS_symm : S 0 1 = S 1 0 := by
    rw [show S = U₂ * B₂ * U₂ᴴ by simpa [S, W', B₂] using block01_conj_kronecker_one U₂ W₂]
    simp only [U₂, fourierTwo, Matrix.smul_mul, conjTranspose_smul, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Matrix.of_apply,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp [hB₂_diag]; ring
  have hv'_star : v' = star u' := by
    rw [show u' = star v' by ext i; fin_cases i <;>
      simp [u', v', hu₂'_val, U₂, fourierTwo, dotProduct, Fin.sum_univ_two,
        Complex.conj_ofReal] <;> ring, star_star]
  have hu'1_ne : u' 1 ≠ 0 := fun hu'1 ↦ by
    have hback (x : Fin 2 → ℂ) :
        U₂ᴴ * vecMulVec (U₂ *ᵥ x) (star (U₂ *ᵥ x)) * U₂ = vecMulVec x (star x) := by
      simpa [U₂, mulVec_mulVec, fourierTwo_conjTranspose_mul] using
        mul_vecMulVec_conjTranspose_self U₂ᴴ (U₂ *ᵥ x)
    have hdiag0 := congrArg (fun M ↦ U₂ᴴ * M * U₂)
      (rankOne_commutator_zero_of_entry_zero hv'_star hu'1)
    rw [Matrix.mul_sub, Matrix.sub_mul, hback v₂, hback u₂', hu₂'_outer, hK₂_eq,
      Matrix.mul_zero, Matrix.zero_mul] at hdiag0
    exact ha_pos.ne' (Complex.ofReal_eq_zero.mp (by simpa using congrFun (congrFun hdiag0 1) 1))
  have hu'_ne : u' ≠ 0 := fun h0 ↦ hu'1_ne (by simp [h0])
  have hv'_ne : v' ≠ 0 := fun h0 ↦ hu'1_ne (by simpa [hv'_star] using congrFun h0 1)
  let y : Fin 2 → ℂ := ![1, 0]; let c : ℂ := -(Sᴴ *ᵥ y) 1 / u' 1
  let μ : ℂ := (Sᴴ *ᵥ y) 0 + c * u' 0
  have hy_u : Sᴴ *ᵥ y = μ • y - c • u' := by
    ext i; fin_cases i <;> simp [y, μ, c, div_mul_cancel₀ _ hu'1_ne]
  have hy_v : S *ᵥ y = star μ • y - star c • v' := by
    rw [show S *ᵥ y = star (Sᴴ *ᵥ y) by ext i; fin_cases i <;>
      simp [mulVec, dotProduct, Fin.sum_univ_two, conjTranspose_apply, y, hS_symm], hy_u]
    ext i; simp only [Pi.star_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, star_sub,
      star_mul, hv'_star]; fin_cases i <;> simp [y, mul_comm]
  have hmem₁ :=
    prodVec_mem_range_of_block00_one hW'_ppt.posSemidef.isHermitian h00' hu'_ne hC'_u hy_u
  have hmem₂ : prodVec (star ![1, μ]) y ∈ LinearMap.range (partialTransposeLeft W').mulVecLin := by
    rw [show star ![1, μ] = ![1, star μ] by ext i; fin_cases i <;> simp]
    exact prodVec_mem_range_partialTransposeLeft_of_block00_one
      hW'_ppt.posSemidef.isHermitian h00' hv'_ne hC'_v hy_v
  have hrk_eq : pptRankSum W' = pptRankSum W₁ := by
    simpa [W'] using (pptRankSum_conj_kronecker_of_isUnit isUnit_one hU₂_unit _).trans
      (pptRankSum_conj_kronecker_of_isUnit isUnit_one hQ_unit W₁)
  exact (isSeparableMatrix_conj_kronecker_iff_of_isUnit isUnit_one hQ_unit).mp
    ((isSeparableMatrix_conj_kronecker_iff_of_isUnit isUnit_one hU₂_unit).mp
      (isSeparableMatrix_of_ppt_sub_prodVec hW'_ppt ![1, μ] y
        (fun h0 ↦ by simpa [y] using congrFun h0 (0, 0)) hmem₁ hmem₂
        fun W'' hW'' hlt ↦ hih₁ W'' hW'' (hrk_eq ▸ hlt)))

private lemma prodVec_mem_ker_of_finTwo_rank_le_two
    {A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hrk : A.rank ≤ 2) :
    ∃ (x y : Fin 2 → ℂ), x ≠ 0 ∧ y ≠ 0 ∧ A *ᵥ prodVec x y = 0 := by
  have hker : 2 ≤ Module.finrank ℂ (LinearMap.ker A.mulVecLin) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
      ← Matrix.rank] at hrn; omega
  obtain ⟨x, y, hx, hy, hmem⟩ :=
    exists_prodVec_mem_of_finrank_ge (by decide : 0 < 2) (LinearMap.ker A.mulVecLin) hker
  exact ⟨x, y, hx, hy, LinearMap.mem_ker.mp hmem⟩

private lemma isSeparableMatrix_of_finTwo_rank_four
    {W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hW : IsPPT W)
    (hrk4 : W.rank = 4) (hrkPT : 2 ≤ (partialTransposeLeft W).rank)
    (hih : ∀ W' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      IsPPT W' → pptRankSum W' < pptRankSum W → W'.IsSeparableMatrix) :
    W.IsSeparableMatrix := by
  have htop : LinearMap.range W.mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [← Matrix.rank, hrk4, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
      Fintype.card_fin])
  obtain ⟨x', y, hx', _, hmem₂⟩ := exists_prodVec_mem_of_finrank_ge (by decide : 0 < 2)
    (LinearMap.range (partialTransposeLeft W).mulVecLin) (by rwa [← Matrix.rank])
  have hx : star x' ≠ 0 := fun h0 ↦ hx' (by simpa using congrArg star h0)
  have hxy : prodVec (star x') y ≠ 0 := fun h0 ↦ by
    rcases (prodVec_eq_zero_iff (star x') y).mp h0 with h | h <;> contradiction
  exact isSeparableMatrix_of_ppt_sub_prodVec hW (star x') y hxy (by rw [htop]; trivial)
    (by simpa using hmem₂) hih

/-- Every PPT matrix on `Fin 2 × Fin 2` is separable. -/
theorem isSeparableMatrix_of_isPPT_finTwo_finTwo
    (W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hW : IsPPT W) :
    W.IsSeparableMatrix := by
  have hmain : ∀ N : ℕ, ∀ W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      pptRankSum W = N → IsPPT W → W.IsSeparableMatrix := fun N ↦ by
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro W hN hW
      have hih : ∀ W' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
          IsPPT W' → pptRankSum W' < pptRankSum W → W'.IsSeparableMatrix :=
        fun W' hW' hlt ↦ ih (pptRankSum W') (hN ▸ hlt) W' rfl hW'
      by_cases hW0 : W = 0; · exact hW0 ▸ IsSeparableMatrix.zero
      have hleW := rank_finTwo_finTwo_le W
      have hlePT := rank_finTwo_finTwo_le (partialTransposeLeft W)
      by_cases hrkW2 : W.rank ≤ 2
      · obtain ⟨x, y, hx, hy, hker⟩ := prodVec_mem_ker_of_finTwo_rank_le_two hrkW2
        exact isSeparableMatrix_of_prodVec_mem_ker_two
          isSeparableMatrix_of_isPPT_finTwo_finOne hW hx hy hker
      by_cases hrkPT2 : (partialTransposeLeft W).rank ≤ 2
      · obtain ⟨x, y, hx, hy, hker⟩ := prodVec_mem_ker_of_finTwo_rank_le_two hrkPT2
        exact isSeparableMatrix_of_prodVec_mem_ker_partialTransposeLeft_two
          isSeparableMatrix_of_isPPT_finTwo_finOne hW hx hy hker
      by_cases hrkW4 : W.rank = 4
      · exact isSeparableMatrix_of_finTwo_rank_four hW hrkW4 (by omega) hih
      by_cases hrkPT4 : (partialTransposeLeft W).rank = 4
      · exact isSeparableMatrix_partialTransposeLeft_iff.mp
          (isSeparableMatrix_of_finTwo_rank_four hW.partialTransposeLeft hrkPT4
            (by simpa using (by omega : 2 ≤ W.rank))
            fun W' hW' hlt ↦ hih W' hW' (by simpa using hlt))
      by_cases hker0 : ∃ y : Fin 2 → ℂ, y ≠ 0 ∧ W *ᵥ prodVec (Pi.single 0 1) y = 0
      · obtain ⟨y, hy, hWy⟩ := hker0
        exact isSeparableMatrix_of_prodVec_mem_ker_two isSeparableMatrix_of_isPPT_finTwo_finOne
          hW (fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h 0)) hy hWy
      push Not at hker0
      obtain ⟨W₁, hW₁, hsep₁, hrk₁, hrkPT₁, h00₁⟩ :=
        exists_schur_normalized_of_block00_posDef hW
          (block00_posDef_of_no_prodVec_ker hW.posSemidef hker0)
      have hsum₁ : pptRankSum W₁ = pptRankSum W := by simp [pptRankSum_def, hrk₁, hrkPT₁]
      exact hsep₁.mp (isSeparableMatrix_of_block00_one_rank_three hW₁ h00₁ (by omega) (by omega)
        fun W' hW' hlt ↦ hih W' hW' (hsum₁ ▸ hlt))
  exact hmain (pptRankSum W) W rfl hW

end Matrix
