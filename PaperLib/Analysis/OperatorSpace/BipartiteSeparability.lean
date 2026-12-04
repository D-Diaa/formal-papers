module

public import PaperLib.Analysis.OperatorSpace.Choi
public import PaperLib.LinearAlgebra.Matrix.PartialTranspose.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Bipartite Separable Matrices, Cone Duality, and Rank Reduction

Structural theory of separable bipartite complex matrices `Matrix.IsSeparableMatrix`, closedness
and Hahn–Banach duality of the decomposable Choi cone `Matrix.DecomposableCone`, and rank-reduction
lemmas on `Matrix.pptRankSum` used for low-dimensional PPT-separability and decomposable maps.

## Main declarations

* `Matrix.prodVec`: Kronecker product vector `fun p ↦ x p.1 * y p.2`, with star/Kronecker lemmas.
* `Matrix.IsSeparableMatrix`: finite sums of rank-one product states, closed under partial
  transpose, `Matrix.blockSwap`, index equivalences, Kronecker congruences, and zero-padding
  (`Matrix.isSeparableMatrix_of_isPPT_castLE`).
* `Matrix.DecomposableCone`, `Matrix.isClosed_decomposableCone`,
  `CStarMatrix.exists_qr_choiMatrix_eq_of_forall_isPositive_of_forall_isPPT_isSeparable`:
  closedness of the decomposable cone and Hahn–Banach duality for positive linear maps.
* `Matrix.pptRankSum`, `Matrix.rank_conjTranspose_mul_mul`, `Matrix.rank_conj_kronecker_of_isUnit`,
  `Matrix.rank_blockSwap`, `Matrix.posSemidef_sub_vecMulVec_rank_lt`,
  `Matrix.isSeparableMatrix_of_ppt_sub_prodVec`: PPT rank sum on `Matrix.rank` and rank-dropping
  subtraction along `pptRankSum`.
* `Matrix.exists_prodVec_mem_of_finrank_ge`, `Matrix.exists_unitary_mulVec_single_zero`,
  `Matrix.isSeparableMatrix_of_prodVec_mem_ker_two`,
  `Matrix.isSeparableMatrix_of_prodVec_mem_ker_partialTransposeLeft_two`: product vectors in
  subspaces of `ℂ^2 ⊗ ℂ^n`, unitary normalization, and kernel dimension reduction.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker

namespace Matrix

open PaperLib.Matrix

/-! ### 1. Product vectors -/

section ProdVec

/-- The Kronecker product vector `(x ⊗ y) (i, j) = x i * y j` on `m × n`. -/
def prodVec {m n R : Type*} [Mul R] (x : m → R) (y : n → R) : m × n → R :=
  fun p ↦ x p.1 * y p.2

/-- Definitional expansion of `Matrix.prodVec`. -/
theorem prodVec_def {m n R : Type*} [Mul R] (x : m → R) (y : n → R) :
    prodVec x y = fun p ↦ x p.1 * y p.2 := by rfl

/-- Entrywise evaluation of `Matrix.prodVec`. -/
@[simp, grind =]
theorem prodVec_apply {m n R : Type*} [Mul R] (x : m → R) (y : n → R) (p : m × n) :
    prodVec x y p = x p.1 * y p.2 := by rfl

/-- Product with the zero vector on the left is zero. -/
@[simp]
theorem prodVec_zero_left {m n R : Type*} [MulZeroClass R] (y : n → R) :
    prodVec (0 : m → R) y = 0 := by ext p; simp

/-- Product with the zero vector on the right is zero. -/
@[simp]
theorem prodVec_zero_right {m n R : Type*} [MulZeroClass R] (x : m → R) :
    prodVec x (0 : n → R) = 0 := by ext p; simp

/-- Over a ring with no zero divisors, `prodVec x y = 0` iff `x = 0` or `y = 0`. -/
theorem prodVec_eq_zero_iff {m n R : Type*} [MulZeroClass R] [NoZeroDivisors R]
    (x : m → R) (y : n → R) : prodVec x y = 0 ↔ x = 0 ∨ y = 0 := by
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> simp⟩
  by_contra hne
  push Not at hne
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne.1
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne.2
  exact mul_ne_zero hi hj (congrFun h (i, j))

/-- Entrywise star of a product vector over a commutative star-monoid. -/
theorem star_prodVec {m n R : Type*} [CommMonoid R] [StarMul R] (x : m → R) (y : n → R) :
    star (prodVec x y) = prodVec (star x) (star y) := by
  ext p; simp [star_mul, mul_comm]

/-- Scalar multiplication in the left factor of `Matrix.prodVec`. -/
theorem prodVec_smul_left {m n R α : Type*} [Mul R] [SMul α R] [IsScalarTower α R R]
    (c : α) (x : m → R) (y : n → R) : prodVec (c • x) y = c • prodVec x y := by
  ext p; simp [smul_mul_assoc]

/-- Scalar multiplication in the right factor of `Matrix.prodVec`. -/
theorem prodVec_smul_right {m n R α : Type*} [Mul R] [SMul α R] [SMulCommClass α R R]
    (c : α) (x : m → R) (y : n → R) : prodVec x (c • y) = c • prodVec x y := by
  ext p; simp [mul_smul_comm]

/-- Action of a Kronecker product matrix `U ⊗ₖ V` on a product vector `prodVec x y`. -/
theorem mulVec_kronecker_prodVec {m n m' n' R : Type*} [Fintype m] [Fintype n] [CommSemiring R]
    (U : Matrix m' m R) (V : Matrix n' n R) (x : m → R) (y : n → R) :
    (U ⊗ₖ V) *ᵥ prodVec x y = prodVec (U *ᵥ x) (V *ᵥ y) := by
  ext ⟨i, k⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, prodVec_apply,
    Fintype.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

end ProdVec

/-! ### 2. Separable matrices and symmetries -/

section Separable

/-- A bipartite matrix `W : Matrix (m × n) (m × n) ℂ` is **separable** if it is a finite sum of
unnormalized rank-one product states `vecMulVec (prodVec x y) (star (prodVec x y))`. -/
def IsSeparableMatrix {m n : Type*} (W : Matrix (m × n) (m × n) ℂ) : Prop :=
  ∃ (r : ℕ) (x : Fin r → m → ℂ) (y : Fin r → n → ℂ),
    W = ∑ k : Fin r, vecMulVec (prodVec (x k) (y k)) (star (prodVec (x k) (y k)))

/-- Definitional expansion of `Matrix.IsSeparableMatrix`. -/
theorem isSeparableMatrix_def {m n : Type*} (W : Matrix (m × n) (m × n) ℂ) :
    W.IsSeparableMatrix ↔ ∃ (r : ℕ) (x : Fin r → m → ℂ) (y : Fin r → n → ℂ),
      W = ∑ k : Fin r, vecMulVec (prodVec (x k) (y k)) (star (prodVec (x k) (y k))) := by
  rfl

/-- Characterization of `Matrix.IsSeparableMatrix` as a finite sum of product projections. -/
theorem isSeparableMatrix_iff {m n : Type*} {W : Matrix (m × n) (m × n) ℂ} :
    W.IsSeparableMatrix ↔ ∃ (r : ℕ) (x : Fin r → m → ℂ) (y : Fin r → n → ℂ),
      W = ∑ k : Fin r, vecMulVec (prodVec (x k) (y k)) (star (prodVec (x k) (y k))) := by
  rfl

/-- The zero bipartite matrix is separable. -/
theorem IsSeparableMatrix.zero {m n : Type*} :
    (0 : Matrix (m × n) (m × n) ℂ).IsSeparableMatrix :=
  ⟨0, Fin.elim0, Fin.elim0, by simp⟩

/-- Every rank-one product matrix `vecMulVec (prodVec x y) (star (prodVec x y))` is separable. -/
theorem IsSeparableMatrix.single {m n : Type*} (x : m → ℂ) (y : n → ℂ) :
    (vecMulVec (prodVec x y) (star (prodVec x y))).IsSeparableMatrix :=
  ⟨1, fun _ ↦ x, fun _ ↦ y, by simp⟩

/-- The sum of two separable matrices is separable. -/
theorem IsSeparableMatrix.add {m n : Type*} {W₁ W₂ : Matrix (m × n) (m × n) ℂ}
    (h₁ : W₁.IsSeparableMatrix) (h₂ : W₂.IsSeparableMatrix) :
    (W₁ + W₂).IsSeparableMatrix := by
  rcases h₁ with ⟨r₁, x₁, y₁, rfl⟩
  rcases h₂ with ⟨r₂, x₂, y₂, rfl⟩
  refine ⟨r₁ + r₂, Fin.addCases x₁ x₂, Fin.addCases y₁ y₂, ?_⟩
  rw [Fin.sum_univ_add]
  simp [Fin.addCases_left, Fin.addCases_right]

/-- Scaling a separable matrix by a nonnegative real scalar preserves separability. -/
theorem IsSeparableMatrix.smul {m n : Type*} {W : Matrix (m × n) (m × n) ℂ}
    (hW : W.IsSeparableMatrix) {c : ℝ} (hc : 0 ≤ c) : (c • W).IsSeparableMatrix := by
  rcases hW with ⟨r, x, y, rfl⟩
  refine ⟨r, fun k ↦ (Real.sqrt c : ℂ) • x k, y, ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ext p q
  have hsq : ((Real.sqrt c : ℂ) * (Real.sqrt c : ℂ)) = (c : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc]
  simp only [Matrix.smul_apply, Complex.real_smul, vecMulVec_apply, Pi.star_apply, prodVec_apply,
    Pi.smul_apply, smul_eq_mul, star_mul, Complex.star_def, Complex.conj_ofReal]
  calc (c : ℂ) * (x k p.1 * y k p.2 * (star (y k q.2) * star (x k q.1)))
      = ((Real.sqrt c : ℂ) * (Real.sqrt c : ℂ)) *
          (x k p.1 * y k p.2 * (star (y k q.2) * star (x k q.1))) := by rw [hsq]
    _ = (Real.sqrt c : ℂ) * x k p.1 * y k p.2 *
          (star (y k q.2) * (star (x k q.1) * (Real.sqrt c : ℂ))) := by ring

/-- A finite sum of separable matrices is separable. -/
theorem IsSeparableMatrix.sum {m n ι : Type*} (s : Finset ι)
    {f : ι → Matrix (m × n) (m × n) ℂ} (hf : ∀ i ∈ s, (f i).IsSeparableMatrix) :
    (∑ i ∈ s, f i).IsSeparableMatrix := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsSeparableMatrix.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Every separable matrix is positive semidefinite. -/
theorem IsSeparableMatrix.posSemidef {m n : Type*}
    {W : Matrix (m × n) (m × n) ℂ} (hW : W.IsSeparableMatrix) : W.PosSemidef := by
  rcases hW with ⟨r, x, y, rfl⟩
  exact posSemidef_sum _ fun k _ ↦ posSemidef_vecMulVec_self_star _

/-- Left partial transpose of a rank-one product matrix conjugates the first factor vector. -/
theorem partialTransposeLeft_vecMulVec_prodVec {m n R : Type*}
    [CommSemiring R] [StarMul R] (x : m → R) (y : n → R) :
    partialTransposeLeft (vecMulVec (prodVec x y) (star (prodVec x y))) =
      vecMulVec (prodVec (star x) y) (star (prodVec (star x) y)) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [partialTransposeLeft_apply, vecMulVec_apply, Pi.star_apply, prodVec_apply,
    star_mul, star_star]
  ac_rfl

/-- Right partial transpose of a rank-one product matrix conjugates the second factor vector. -/
theorem partialTransposeRight_vecMulVec_prodVec {m n R : Type*}
    [CommSemiring R] [StarMul R] (x : m → R) (y : n → R) :
    partialTransposeRight (vecMulVec (prodVec x y) (star (prodVec x y))) =
      vecMulVec (prodVec x (star y)) (star (prodVec x (star y))) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [partialTransposeRight_apply, vecMulVec_apply, Pi.star_apply, prodVec_apply,
    star_mul, star_star]
  ac_rfl

/-- Left partial transposition preserves separability. -/
theorem IsSeparableMatrix.partialTransposeLeft {m n : Type*} {W : Matrix (m × n) (m × n) ℂ}
    (hW : W.IsSeparableMatrix) : (partialTransposeLeft W).IsSeparableMatrix := by
  rcases hW with ⟨r, x, y, rfl⟩
  refine ⟨r, fun k ↦ star (x k), y, ?_⟩
  ext p q
  simp only [partialTransposeLeft_apply, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply,
    prodVec_apply, star_mul, star_star]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- `W.partialTransposeLeft` is separable iff `W` is separable. -/
@[simp]
theorem isSeparableMatrix_partialTransposeLeft_iff {m n : Type*}
    {W : Matrix (m × n) (m × n) ℂ} :
    (partialTransposeLeft W).IsSeparableMatrix ↔ W.IsSeparableMatrix :=
  ⟨fun h ↦ by simpa using h.partialTransposeLeft, IsSeparableMatrix.partialTransposeLeft⟩

/-- Every separable matrix has positive partial transpose (`IsPPT`). -/
theorem IsSeparableMatrix.isPPT {m n : Type*}
    {W : Matrix (m × n) (m × n) ℂ} (hW : W.IsSeparableMatrix) : IsPPT W :=
  isPPT_iff.mpr ⟨hW.posSemidef, hW.partialTransposeLeft.posSemidef⟩

/-- Bipartite block swapping preserves separability. -/
theorem IsSeparableMatrix.blockSwap {m n : Type*} {W : Matrix (m × n) (m × n) ℂ}
    (hW : W.IsSeparableMatrix) : (blockSwap W).IsSeparableMatrix := by
  rcases hW with ⟨r, x, y, rfl⟩
  refine ⟨r, y, x, ?_⟩
  ext ⟨i, j⟩ ⟨a, b⟩
  simp [blockSwap_apply, Matrix.sum_apply, vecMulVec_apply, prodVec_apply, mul_comm]

/-- `W.blockSwap` is separable iff `W` is separable. -/
@[simp]
theorem isSeparableMatrix_blockSwap_iff {m n : Type*} {W : Matrix (m × n) (m × n) ℂ} :
    (blockSwap W).IsSeparableMatrix ↔ W.IsSeparableMatrix :=
  ⟨fun h ↦ by simpa using h.blockSwap, IsSeparableMatrix.blockSwap⟩

/-- Reindexing both tensor factors by equivalences preserves separability. -/
theorem IsSeparableMatrix.submatrix_equiv {m n m' n' : Type*}
    {W : Matrix (m × n) (m × n) ℂ} (hW : W.IsSeparableMatrix)
    (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    (W.submatrix (Prod.map e₁ e₂) (Prod.map e₁ e₂)).IsSeparableMatrix := by
  rcases hW with ⟨r, x, y, rfl⟩
  refine ⟨r, fun k ↦ x k ∘ e₁, fun k ↦ y k ∘ e₂, ?_⟩
  ext p q; simp [Matrix.submatrix_apply, Matrix.sum_apply, vecMulVec_apply, prodVec_apply]

/-- Reindexing both tensor factors by equivalences preserves and reflects separability. -/
@[simp]
theorem isSeparableMatrix_submatrix_equiv_iff {m n m' n' : Type*}
    {W : Matrix (m × n) (m × n) ℂ} (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    (W.submatrix (Prod.map e₁ e₂) (Prod.map e₁ e₂)).IsSeparableMatrix ↔ W.IsSeparableMatrix := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.submatrix_equiv e₁ e₂⟩
  have h' := h.submatrix_equiv e₁.symm e₂.symm
  rwa [show (W.submatrix (Prod.map e₁ e₂) (Prod.map e₁ e₂)).submatrix
    (Prod.map e₁.symm e₂.symm) (Prod.map e₁.symm e₂.symm) = W by ext ⟨i, k⟩ ⟨j, l⟩; simp] at h'

/-- Left partial transpose of a Kronecker congruence `(U ⊗ₖ V) * W * (U ⊗ₖ V)ᴴ`. -/
theorem partialTransposeLeft_kronecker_conj {m n m' n' R : Type*}
    [Fintype m] [Fintype n] [CommSemiring R] [StarMul R]
    (U : Matrix m' m R) (V : Matrix n' n R) (W : Matrix (m × n) (m × n) R) :
    partialTransposeLeft ((U ⊗ₖ V) * W * (U ⊗ₖ V)ᴴ) =
      (U.map star ⊗ₖ V) * partialTransposeLeft W * (U.map star ⊗ₖ V)ᴴ := by
  ext ⟨i', k'⟩ ⟨j', l'⟩
  simp only [partialTransposeLeft_apply, Matrix.mul_apply, conjTranspose_apply, kronecker_apply,
    Matrix.map_apply, star_mul, star_star, Fintype.sum_prod_type, Finset.sum_mul]
  conv_lhs => enter [2, x₁]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, y₁]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦
    Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ ?_
  ring

/-- Arbitrary Kronecker congruences `(U ⊗ₖ V) * W * (U ⊗ₖ V)ᴴ` preserve `Matrix.IsPPT`. -/
theorem IsPPT.conj_kronecker {m n m' n' : Type*} [Fintype m] [Fintype n]
    {W : Matrix (m × n) (m × n) ℂ} (hW : IsPPT W)
    (U : Matrix m' m ℂ) (V : Matrix n' n ℂ) :
    IsPPT ((U ⊗ₖ V) * W * (U ⊗ₖ V)ᴴ) := by
  refine isPPT_iff.mpr ⟨hW.posSemidef.mul_mul_conjTranspose_same (U ⊗ₖ V), ?_⟩
  rw [partialTransposeLeft_kronecker_conj]
  exact hW.posSemidef_partialTransposeLeft.mul_mul_conjTranspose_same (U.map star ⊗ₖ V)

private lemma conj_kronecker_cancel {m n m' n' : Type*} [Fintype m] [Fintype n]
    [Fintype m'] [Fintype n'] [DecidableEq m] [DecidableEq n]
    {A₁ : Matrix m m' ℂ} {A₂ : Matrix n n' ℂ} {B₁ : Matrix m' m ℂ} {B₂ : Matrix n' n ℂ}
    (hA : A₁ * B₁ = 1) (hB : A₂ * B₂ = 1) (W : Matrix (m × n) (m × n) ℂ) :
    (A₁ ⊗ₖ A₂) * ((B₁ ⊗ₖ B₂) * W * (B₁ ⊗ₖ B₂)ᴴ) * (A₁ ⊗ₖ A₂)ᴴ = W := by
  have hL : (A₁ ⊗ₖ A₂) * (B₁ ⊗ₖ B₂) = 1 := by
    rw [← mul_kronecker_mul, hA, hB, one_kronecker_one]
  have hR : (B₁ ⊗ₖ B₂)ᴴ * (A₁ ⊗ₖ A₂)ᴴ = 1 := by rw [← conjTranspose_mul, hL, conjTranspose_one]
  calc (A₁ ⊗ₖ A₂) * ((B₁ ⊗ₖ B₂) * W * (B₁ ⊗ₖ B₂)ᴴ) * (A₁ ⊗ₖ A₂)ᴴ
      = ((A₁ ⊗ₖ A₂) * (B₁ ⊗ₖ B₂)) * W * ((B₁ ⊗ₖ B₂)ᴴ * (A₁ ⊗ₖ A₂)ᴴ) := by
          simp only [Matrix.mul_assoc]
    _ = W := by rw [hL, hR, Matrix.one_mul, Matrix.mul_one]

/-- Invertible Kronecker congruences preserve and reflect `Matrix.IsPPT`. -/
theorem isPPT_conj_kronecker_iff_of_isUnit {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {W : Matrix (m × n) (m × n) ℂ}
    {U : Matrix m m ℂ} {V : Matrix n n ℂ} (hU : IsUnit U) (hV : IsUnit V) :
    IsPPT ((U ⊗ₖ V) * W * (U ⊗ₖ V)ᴴ) ↔ IsPPT W := by
  refine ⟨fun h ↦ ?_, fun h ↦ IsPPT.conj_kronecker h U V⟩
  obtain ⟨u, rfl⟩ := hU
  obtain ⟨v, rfl⟩ := hV
  simpa only [conj_kronecker_cancel u.inv_mul v.inv_mul W] using
    IsPPT.conj_kronecker h (↑u⁻¹ : Matrix m m ℂ) (↑v⁻¹ : Matrix n n ℂ)

private lemma mul_vecMulVec_conjTranspose {α β : Type*} [Fintype β]
    (M : Matrix α β ℂ) (v : β → ℂ) :
    M * vecMulVec v (star v) * Mᴴ = vecMulVec (M *ᵥ v) (star (M *ᵥ v)) := by
  ext a b
  simp only [Matrix.mul_apply, vecMulVec_apply, conjTranspose_apply, Pi.star_apply, mulVec,
    dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Arbitrary Kronecker congruences `(U ⊗ₖ V) * W * (U ⊗ₖ V)ᴴ` preserve separability. -/
theorem IsSeparableMatrix.conj_kronecker {m n m' n' : Type*} [Fintype m] [Fintype n]
    {W : Matrix (m × n) (m × n) ℂ} (hW : W.IsSeparableMatrix)
    (U : Matrix m' m ℂ) (V : Matrix n' n ℂ) :
    ((U ⊗ₖ V) * W * (U ⊗ₖ V)ᴴ).IsSeparableMatrix := by
  rcases hW with ⟨r, x, y, rfl⟩
  refine ⟨r, fun k ↦ U *ᵥ x k, fun k ↦ V *ᵥ y k, ?_⟩
  rw [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦
    (mul_vecMulVec_conjTranspose (U ⊗ₖ V) _).trans (by rw [mulVec_kronecker_prodVec])

/-- Invertible Kronecker congruences preserve and reflect separability. -/
theorem isSeparableMatrix_conj_kronecker_iff_of_isUnit {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {W : Matrix (m × n) (m × n) ℂ}
    {U : Matrix m m ℂ} {V : Matrix n n ℂ} (hU : IsUnit U) (hV : IsUnit V) :
    ((U ⊗ₖ V) * W * (U ⊗ₖ V)ᴴ).IsSeparableMatrix ↔ W.IsSeparableMatrix := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.conj_kronecker U V⟩
  obtain ⟨u, rfl⟩ := hU
  obtain ⟨v, rfl⟩ := hV
  simpa only [conj_kronecker_cancel u.inv_mul v.inv_mul W] using
    h.conj_kronecker (↑u⁻¹ : Matrix m m ℂ) (↑v⁻¹ : Matrix n n ℂ)

private def embPartialIso {a b : ℕ} (hab : a ≤ b) : Matrix (Fin b) (Fin a) ℂ :=
  Matrix.of fun i j ↦ if i = Fin.castLE hab j then 1 else 0

private lemma embPartialIso_conjTranspose_mul {a b : ℕ} (hab : a ≤ b) :
    (embPartialIso hab)ᴴ * embPartialIso hab = 1 := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, embPartialIso, Matrix.of_apply, apply_ite star,
    star_one, star_zero, mul_ite, mul_one, mul_zero, Matrix.one_apply]
  rw [Finset.sum_eq_single (Fin.castLE hab i)
    (fun k _ hk ↦ by simp [hk]) (fun hk ↦ False.elim (hk (Finset.mem_univ _)))]
  by_cases hij : i = j <;> simp [hij]

/-- If every `IsPPT` matrix on `Fin m × Fin n` is separable, then every `IsPPT` matrix on
`Fin m' × Fin n'` is separable whenever `m' ≤ m` and `n' ≤ n`. -/
theorem isSeparableMatrix_of_isPPT_castLE {m n m' n' : ℕ} (hm : m' ≤ m) (hn : n' ≤ n)
    (h : ∀ W : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ, IsPPT W → W.IsSeparableMatrix)
    (W' : Matrix (Fin m' × Fin n') (Fin m' × Fin n') ℂ) (hW' : IsPPT W') :
    W'.IsSeparableMatrix := by
  let P := embPartialIso hm
  let Q := embPartialIso hn
  have hsep :=
    (h ((P ⊗ₖ Q) * W' * (P ⊗ₖ Q)ᴴ) (IsPPT.conj_kronecker hW' P Q)).conj_kronecker Pᴴ Qᴴ
  rwa [conj_kronecker_cancel (embPartialIso_conjTranspose_mul hm)
    (embPartialIso_conjTranspose_mul hn) W'] at hsep

end Separable

/-! ### 3. Closedness of the decomposable cone -/

section DecomposableCone

private lemma posSemidef_norm_le_trace_re {m : Type*} [Fintype m]
    {A : Matrix m m ℂ} (hA : A.PosSemidef) (p q : m) : ‖A p q‖ ≤ A.trace.re := by
  have hdiag (r : m) : 0 ≤ (A r r).re := (Complex.nonneg_iff.mp (hA.diag_nonneg (i := r))).1
  have hle (r : m) : (A r r).re ≤ A.trace.re := by
    rw [show A.trace.re = ∑ s : m, (A s s).re by simp [Matrix.trace]]
    exact Finset.single_le_sum (fun s _ ↦ hdiag s) (Finset.mem_univ r)
  have htr_nn : 0 ≤ A.trace.re := (hdiag p).trans (hle p)
  refine le_of_sq_le_sq ?_ htr_nn
  rw [← Complex.normSq_eq_norm_sq, sq]
  exact (hA.normSq_le p q).trans (mul_le_mul (hle p) (hle q) (hdiag q) htr_nn)

/-- A positive semidefinite complex matrix with zero real trace is zero. -/
theorem posSemidef_eq_zero_of_trace_re_eq_zero {m : Type*} [Fintype m]
    {A : Matrix m m ℂ} (hA : A.PosSemidef) (htr : A.trace.re = 0) : A = 0 := by
  ext p q
  exact norm_eq_zero.mp (le_antisymm (htr ▸ posSemidef_norm_le_trace_re hA p q) (norm_nonneg _))

/-- The **decomposable cone** in `Matrix (m × n) (m × n) ℂ`, consisting of matrices `Q + R^{T₂}`
with `Q` and `R` positive semidefinite. -/
def DecomposableCone (m n : Type*) :
    Set (Matrix (m × n) (m × n) ℂ) :=
  {M | ∃ Q R : Matrix (m × n) (m × n) ℂ,
    Q.PosSemidef ∧ R.PosSemidef ∧ M = Q + partialTransposeRight R}

/-- Definitional expansion of `Matrix.DecomposableCone`. -/
theorem decomposableCone_def (m n : Type*) :
    DecomposableCone m n = {M | ∃ Q R : Matrix (m × n) (m × n) ℂ,
      Q.PosSemidef ∧ R.PosSemidef ∧ M = Q + partialTransposeRight R} := by rfl

/-- Membership characterization for `Matrix.DecomposableCone`. -/
@[simp]
theorem mem_decomposableCone_iff {m n : Type*}
    {M : Matrix (m × n) (m × n) ℂ} :
    M ∈ DecomposableCone m n ↔ ∃ Q R : Matrix (m × n) (m × n) ℂ,
      Q.PosSemidef ∧ R.PosSemidef ∧ M = Q + partialTransposeRight R := by rfl

private lemma convex_decomposableCone (m n : Type*) :
    Convex ℝ (DecomposableCone m n) := by
  rintro M₁ h₁ M₂ h₂ a b ha hb _
  rcases mem_decomposableCone_iff.mp h₁ with ⟨Q₁, R₁, hQ₁, hR₁, rfl⟩
  rcases mem_decomposableCone_iff.mp h₂ with ⟨Q₂, R₂, hQ₂, hR₂, rfl⟩
  refine mem_decomposableCone_iff.mpr ⟨a • Q₁ + b • Q₂, a • R₁ + b • R₂,
    (hQ₁.smul ha).add (hQ₂.smul hb), (hR₁.smul ha).add (hR₂.smul hb), ?_⟩
  simp only [partialTransposeRight_add, partialTransposeRight_smul, smul_add]; abel

private lemma zero_mem_decomposableCone (m n : Type*) :
    (0 : Matrix (m × n) (m × n) ℂ) ∈ DecomposableCone m n :=
  mem_decomposableCone_iff.mpr ⟨0, 0, .zero, .zero, by simp⟩

private lemma smul_mem_decomposableCone {m n : Type*}
    {M : Matrix (m × n) (m × n) ℂ} (hM : M ∈ DecomposableCone m n) {t : ℝ} (ht : 0 ≤ t) :
    t • M ∈ DecomposableCone m n := by
  rcases mem_decomposableCone_iff.mp hM with ⟨Q, R, hQ, hR, rfl⟩
  exact mem_decomposableCone_iff.mpr ⟨t • Q, t • R, hQ.smul ht, hR.smul ht, by simp [smul_add]⟩

section ClosedCone
open scoped Matrix.Norms.Elementwise
open scoped Topology

private lemma norm_entry_le_trace_re_of_mem_decomposableCone {m n : Type*} [Fintype m] [Fintype n]
    {M : Matrix (m × n) (m × n) ℂ} (hM : M ∈ DecomposableCone m n) (p q : m × n) :
    ‖M p q‖ ≤ M.trace.re := by
  rcases mem_decomposableCone_iff.mp hM with ⟨Q, R, hQ, hR, rfl⟩
  have htr : (Q + partialTransposeRight R).trace.re = Q.trace.re + R.trace.re := by
    simp [Matrix.trace, Complex.re_sum, Finset.sum_add_distrib]
  rw [htr]
  refine (norm_add_le _ _).trans (add_le_add (posSemidef_norm_le_trace_re hQ p q) ?_)
  simpa [partialTransposeRight_apply] using posSemidef_norm_le_trace_re hR (p.1, q.2) (q.1, p.2)

private lemma isCompact_decomposableSlice (m n : Type*) [Fintype m] [Fintype n] :
    IsCompact {M : Matrix (m × n) (m × n) ℂ | ∃ Q R : Matrix (m × n) (m × n) ℂ,
      Q.PosSemidef ∧ R.PosSemidef ∧ Q.trace.re + R.trace.re = 1 ∧
      M = Q + partialTransposeRight R} := by
  let K : Set (Matrix (m × n) (m × n) ℂ × Matrix (m × n) (m × n) ℂ) :=
    {p | p.1.PosSemidef ∧ p.2.PosSemidef ∧ p.1.trace.re + p.2.trace.re = 1}
  have htr : Continuous (fun A : Matrix (m × n) (m × n) ℂ ↦ A.trace.re) :=
    Complex.continuous_re.comp continuous_id.matrix_trace
  have hK_closed : IsClosed K :=
    (isClosed_setOfPred_posSemidef.preimage continuous_fst).inter
      ((isClosed_setOfPred_posSemidef.preimage continuous_snd).inter
        (isClosed_eq ((htr.comp continuous_fst).add (htr.comp continuous_snd)) continuous_const))
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Matrix (m × n) (m × n) ℂ × _)]
    refine ⟨1, fun p ⟨hQ, hR, hsum⟩ ↦ ?_⟩
    have hQle : p.1.trace.re ≤ 1 := by linarith [(Complex.nonneg_iff.mp hR.trace_nonneg).1]
    have hRle : p.2.trace.re ≤ 1 := by linarith [(Complex.nonneg_iff.mp hQ.trace_nonneg).1]
    have h1 : ‖p.1‖ ≤ 1 := (Matrix.norm_le_iff zero_le_one).mpr fun i j ↦
      (posSemidef_norm_le_trace_re hQ i j).trans hQle
    have h2 : ‖p.2‖ ≤ 1 := (Matrix.norm_le_iff zero_le_one).mpr fun i j ↦
      (posSemidef_norm_le_trace_re hR i j).trans hRle
    simpa [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] using ⟨h1, h2⟩
  let f : Matrix (m × n) (m × n) ℂ × Matrix (m × n) (m × n) ℂ → Matrix (m × n) (m × n) ℂ :=
    fun p ↦ p.1 + partialTransposeRight p.2
  have hpt_cont : Continuous (fun A : Matrix (m × n) (m × n) ℂ ↦ partialTransposeRight A) := by
    refine continuous_pi fun p ↦ continuous_pi fun q ↦ ?_
    simp only [partialTransposeRight_apply]
    exact (continuous_apply (q.1, p.2)).comp (continuous_apply (p.1, q.2))
  have hf_cont : Continuous f := continuous_fst.add (hpt_cont.comp continuous_snd)
  have himg : f '' K = {M : Matrix (m × n) (m × n) ℂ | ∃ Q R : Matrix (m × n) (m × n) ℂ,
      Q.PosSemidef ∧ R.PosSemidef ∧ Q.trace.re + R.trace.re = 1 ∧
      M = Q + partialTransposeRight R} := by
    ext M
    simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists, K, f]
    exact ⟨fun ⟨Q, R, ⟨hQ, hR, ht⟩, hM⟩ ↦ ⟨Q, R, hQ, hR, ht, hM.symm⟩,
      fun ⟨Q, R, hQ, hR, ht, hM⟩ ↦ ⟨Q, R, ⟨hQ, hR, ht⟩, hM.symm⟩⟩
  rw [← himg]
  exact (Metric.isCompact_iff_isClosed_bounded.mpr ⟨hK_closed, hK_bdd⟩).image hf_cont

private lemma isClosed_decomposableCone_aux (m n : Type*) [Finite m] [Finite n] :
    IsClosed (DecomposableCone m n) := by
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  let S : Set (Matrix (m × n) (m × n) ℂ) :=
    {M | ∃ Q R : Matrix (m × n) (m × n) ℂ, Q.PosSemidef ∧ R.PosSemidef ∧
      Q.trace.re + R.trace.re = 1 ∧ M = Q + partialTransposeRight R}
  have : FirstCountableTopology (Matrix (m × n) (m × n) ℂ) :=
    inferInstanceAs <| FirstCountableTopology ((m × n) → (m × n) → ℂ)
  refine IsSeqClosed.isClosed fun W M hW hWM ↦ ?_
  rcases eq_or_ne M 0 with rfl | hM0
  · exact zero_mem_decomposableCone m n
  · have htr : Continuous (fun A : Matrix (m × n) (m × n) ℂ ↦ A.trace.re) :=
      Complex.continuous_re.comp continuous_id.matrix_trace
    have hW_tr : Filter.Tendsto (fun k ↦ (W k).trace.re) Filter.atTop (𝓝 M.trace.re) :=
      htr.continuousAt.tendsto.comp hWM
    obtain ⟨p₀, q₀, hp₀⟩ : ∃ p₀ q₀, M p₀ q₀ ≠ 0 := by
      by_contra h; push Not at h; exact hM0 (Matrix.ext h)
    have hM_tr_pos : 0 < M.trace.re := by
      have hle : Filter.Tendsto (fun k ↦ ‖W k p₀ q₀‖) Filter.atTop (𝓝 ‖M p₀ q₀‖) :=
        ((continuous_apply q₀).comp
          (continuous_apply p₀ : Continuous fun A : Matrix (m × n) (m × n) ℂ ↦ A p₀)
          ).norm.continuousAt.tendsto.comp hWM
      exact lt_of_lt_of_le (norm_pos_iff.mpr hp₀) (le_of_tendsto_of_tendsto hle hW_tr
        (Filter.Eventually.of_forall fun k ↦
          norm_entry_le_trace_re_of_mem_decomposableCone (hW k) p₀ q₀))
    have hev_mem : ∀ᶠ k in Filter.atTop, ((W k).trace.re)⁻¹ • W k ∈ S := by
      filter_upwards [hW_tr.eventually (lt_mem_nhds hM_tr_pos)] with k hk
      rcases mem_decomposableCone_iff.mp (hW k) with ⟨Q, R, hQ, hR, hWk⟩
      have htr_k : (W k).trace.re = Q.trace.re + R.trace.re := by
        simp [hWk, Matrix.trace, Complex.re_sum, Finset.sum_add_distrib]
      let c : ℝ := ((W k).trace.re)⁻¹
      refine ⟨c • Q, c • R, hQ.smul (inv_pos.mpr hk).le, hR.smul (inv_pos.mpr hk).le, ?_,
        by simp [c, hWk, smul_add]⟩
      have hsum : (c • Q).trace.re + (c • R).trace.re = c * (Q.trace.re + R.trace.re) := by
        simp [Matrix.trace_smul, Complex.real_smul, mul_add]
      rw [hsum, ← htr_k, inv_mul_cancel₀ hk.ne']
    have hlim_S := (isCompact_decomposableSlice m n).isClosed.mem_of_tendsto
      ((hW_tr.inv₀ hM_tr_pos.ne').smul hWM) hev_mem
    rcases hlim_S with ⟨Q, R, hQ, hR, _, hM⟩
    simpa [smul_smul, mul_inv_cancel₀ hM_tr_pos.ne'] using smul_mem_decomposableCone
      (mem_decomposableCone_iff.mpr ⟨Q, R, hQ, hR, hM⟩) hM_tr_pos.le

end ClosedCone

/-- The decomposable cone `Matrix.DecomposableCone m n` is closed in `Matrix (m × n) (m × n) ℂ`. -/
theorem isClosed_decomposableCone (m n : Type*) [Finite m] [Finite n] :
    IsClosed (DecomposableCone m n) :=
  isClosed_decomposableCone_aux m n

end DecomposableCone

end Matrix

/-! ### 4. Hahn–Banach separation duality for positive maps -/

namespace CStarMatrix

section Duality
open scoped Matrix

private lemma isSelfAdjoint_of_isPositive {m n : Type*} [Fintype m] [Fintype n]
    (Φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ)
    (hΦ : ∀ M : CStarMatrix m m ℂ, 0 ≤ M → 0 ≤ Φ M)
    {M : CStarMatrix m m ℂ} (hM : IsSelfAdjoint M) : IsSelfAdjoint (Φ M) := by
  classical
  have hMherm : (ofMatrix.symm M).IsHermitian := hM
  let ev := hMherm.eigenvalues
  let U : Matrix m m ℂ := hMherm.eigenvectorUnitary
  let P₁ : Matrix m m ℂ := U * Matrix.diagonal (fun i ↦ ((max (ev i) 0 : ℝ) : ℂ)) * Uᴴ
  let P₂ : Matrix m m ℂ := U * Matrix.diagonal (fun i ↦ ((max (-ev i) 0 : ℝ) : ℂ)) * Uᴴ
  have hP₁ : P₁.PosSemidef := (Matrix.PosSemidef.diagonal fun i ↦
    Complex.nonneg_iff.mpr ⟨le_max_right (ev i) 0, rfl⟩).mul_mul_conjTranspose_same U
  have hP₂ : P₂.PosSemidef := (Matrix.PosSemidef.diagonal fun i ↦
    Complex.nonneg_iff.mpr ⟨le_max_right (-ev i) 0, rfl⟩).mul_mul_conjTranspose_same U
  have hdiff : ofMatrix.symm M = P₁ - P₂ := by
    have hdiag : Matrix.diagonal (RCLike.ofReal ∘ ev) =
        Matrix.diagonal (fun i ↦ ((max (ev i) 0 : ℝ) : ℂ)) -
          Matrix.diagonal (fun i ↦ ((max (-ev i) 0 : ℝ) : ℂ)) := by
      ext i j; by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.sub_apply, Function.comp_apply]
        change (ev i : ℂ) = ((max (ev i) 0 : ℝ) : ℂ) - ((max (-ev i) 0 : ℝ) : ℂ)
        rw [← Complex.ofReal_sub, max_zero_sub_max_neg_zero_eq_self]
      · simp [hij]
    have hspec := hMherm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, hdiag, Matrix.mul_sub,
      Matrix.sub_mul] at hspec
    exact hspec
  have hMeq : M = ofMatrix P₁ - ofMatrix P₂ :=
    ofMatrix.symm.injective (by simpa [map_sub] using hdiff)
  rw [hMeq, map_sub]
  exact (nonneg_iff_posSemidef.mp (hΦ _ (nonneg_iff_posSemidef.mpr hP₁))).isHermitian.sub
    (nonneg_iff_posSemidef.mp (hΦ _ (nonneg_iff_posSemidef.mpr hP₂))).isHermitian

private lemma isHermitian_choiMatrix_flattened {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (Φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ)
    (hΦ : ∀ M : CStarMatrix m m ℂ, 0 ≤ M → 0 ≤ Φ M) :
    (ofMatrix.symm (blockNonUnitalStarAlgEquiv (choiMatrix Φ))).IsHermitian := by
  ext ⟨i, k⟩ ⟨j, l⟩
  have h1 : IsSelfAdjoint (stdBasis i j + stdBasis j i) := by
    rw [IsSelfAdjoint, star_add, star_stdBasis, star_stdBasis, add_comm]
  have h2 : IsSelfAdjoint (Complex.I • (stdBasis i j - stdBasis j i)) := by
    rw [IsSelfAdjoint, star_smul, star_sub, star_stdBasis, star_stdBasis, Complex.star_def,
      Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
  have hΦ1 := congrArg (fun Z ↦ Z k l) (isSelfAdjoint_of_isPositive Φ hΦ h1).star_eq
  have hΦ2 := congrArg (fun Z ↦ Z k l) (isSelfAdjoint_of_isPositive Φ hΦ h2).star_eq
  simp only [star_apply, map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply,
    smul_eq_mul, star_add, star_sub, star_mul, Complex.star_def, Complex.conj_I] at hΦ1 hΦ2
  simp only [Matrix.conjTranspose_apply, ofMatrix_symm_apply, blockNonUnitalStarAlgEquiv_apply,
    choiMatrix_apply, Complex.star_def]
  calc (starRingEnd ℂ) (Φ (stdBasis j i) l k)
      = ((starRingEnd ℂ (Φ (stdBasis i j) l k) + starRingEnd ℂ (Φ (stdBasis j i) l k)) -
          (starRingEnd ℂ (Φ (stdBasis i j) l k) - starRingEnd ℂ (Φ (stdBasis j i) l k)) *
            -Complex.I * Complex.I) / 2 := by
          rw [mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, mul_one]; ring
    _ = ((Φ (stdBasis i j) k l + Φ (stdBasis j i) k l) -
          Complex.I * (Φ (stdBasis i j) k l - Φ (stdBasis j i) k l) * Complex.I) / 2 := by
          rw [hΦ1, hΦ2]
    _ = Φ (stdBasis i j) k l := by
          rw [mul_right_comm, Complex.I_mul_I]; ring

private lemma matrix_eq_sum_single {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α ℂ) :
    A = ∑ p : α, ∑ q : α,
      ((A p q).re • Matrix.single p q (1 : ℂ) + (A p q).im • Matrix.single p q Complex.I) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply,
    Complex.real_smul]
  rw [Finset.sum_eq_single i (fun p _ hp ↦ Finset.sum_eq_zero fun q _ ↦ by simp [hp])
    (fun h ↦ False.elim (h (Finset.mem_univ _))),
    Finset.sum_eq_single j (fun q _ hq ↦ by simp [hq])
    (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  simp [Complex.re_add_im]

private lemma trace_prodVec_mul_choiMatrix {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (Φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) (u : m → ℂ) (v : n → ℂ) :
    (Matrix.vecMulVec (Matrix.prodVec u v) (star (Matrix.prodVec u v)) *
      ofMatrix.symm (blockNonUnitalStarAlgEquiv (choiMatrix Φ))).trace =
      star v ⬝ᵥ (ofMatrix.symm (Φ (ofMatrix (Matrix.vecMulVec (star u) u))) *ᵥ v) := by
  have hvec : ofMatrix (Matrix.vecMulVec (star u) u) =
      ∑ j : m, ∑ i : m, (star (u j) * u i) • stdBasis j i := by
    ext a b
    simp only [ofMatrix_apply, Matrix.vecMulVec_apply, Pi.star_apply, sum_apply, smul_apply,
      stdBasis_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a (fun j _ hj ↦ Finset.sum_eq_zero fun i _ ↦ by simp [hj])
      (fun h ↦ False.elim (h (Finset.mem_univ _))),
      Finset.sum_eq_single b (fun i _ hi ↦ by simp [hi])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp
  rw [hvec, map_sum]; simp_rw [map_sum, map_smul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Matrix.prodVec_apply, Pi.star_apply, ofMatrix_symm_apply, blockNonUnitalStarAlgEquiv_apply,
    choiMatrix_apply, dotProduct, Matrix.mulVec, sum_apply, smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum, star_mul]
  let f₁ : (m × n) × (m × n) → ℂ := fun p ↦
    u p.1.1 * v p.1.2 * (star (v p.2.2) * star (u p.2.1)) * Φ (stdBasis p.2.1 p.1.1) p.2.2 p.1.2
  let f₂ : (n × n) × (m × m) → ℂ := fun q ↦
    star (v q.1.1) * (star (u q.2.1) * u q.2.2 * Φ (stdBasis q.2.1 q.2.2) q.1.1 q.1.2 * v q.1.2)
  have h1 : (∑ p : m × n, ∑ q : m × n,
      u p.1 * v p.2 * (star (v q.2) * star (u q.1)) * Φ (stdBasis q.1 p.1) q.2 p.2) =
      ∑ z : (m × n) × (m × n), f₁ z := (Fintype.sum_prod_type f₁).symm
  have h2 : (∑ k : n, ∑ l : n, ∑ j : m, ∑ i : m,
      star (v k) * (star (u j) * u i * Φ (stdBasis j i) k l * v l)) =
      ∑ w : (n × n) × (m × m), f₂ w := by simp [f₂, Fintype.sum_prod_type]
  rw [h1, h2]
  let e : (m × n) × (m × n) ≃ (n × n) × (m × m) :=
    { toFun := fun p ↦ ((p.2.2, p.1.2), (p.2.1, p.1.1))
      invFun := fun q ↦ ((q.2.2, q.1.2), (q.2.1, q.1.1))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  refine Fintype.sum_equiv e f₁ f₂ fun ⟨⟨i, l⟩, ⟨j, k⟩⟩ ↦ ?_
  change u i * v l * (star (v k) * star (u j)) * Φ (stdBasis j i) k l =
    star (v k) * (star (u j) * u i * Φ (stdBasis j i) k l * v l)
  ring

private lemma trace_mul_vecMulVec {α : Type*} [Fintype α] (W : Matrix α α ℂ) (x : α → ℂ) :
    (W * Matrix.vecMulVec x (star x)).trace = star x ⬝ᵥ (W *ᵥ x) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma trace_partialTransposeLeft_mul {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix (m × n) (m × n) ℂ) :
    (PaperLib.Matrix.partialTransposeLeft A * B).trace =
      (A * PaperLib.Matrix.partialTransposeLeft B).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    PaperLib.Matrix.partialTransposeLeft_apply]
  let f₁ : (m × n) × (m × n) → ℂ := fun p ↦ A (p.2.1, p.1.2) (p.1.1, p.2.2) * B p.2 p.1
  let f₂ : (m × n) × (m × n) → ℂ := fun q ↦ A q.1 q.2 * B (q.1.1, q.2.2) (q.2.1, q.1.2)
  rw [(Fintype.sum_prod_type f₁).symm, (Fintype.sum_prod_type f₂).symm]
  let e : (m × n) × (m × n) ≃ (m × n) × (m × n) :=
    { toFun := fun p ↦ ((p.2.1, p.1.2), (p.1.1, p.2.2))
      invFun := fun p ↦ ((p.2.1, p.1.2), (p.1.1, p.2.2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  exact Fintype.sum_equiv e f₁ f₂ fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl

/-- **Hahn–Banach Duality for Positive Maps**: if every PPT matrix on `m × n` is separable, then
every positive complex-linear map `CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ` has a decomposable
Choi matrix `choiMatrix Φ = Q + R.map (transposeLinearMap n)` with `0 ≤ Q` and `0 ≤ R`. -/
theorem exists_qr_choiMatrix_eq_of_forall_isPositive_of_forall_isPPT_isSeparable
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (hsep : ∀ W : Matrix (m × n) (m × n) ℂ,
      PaperLib.Matrix.IsPPT W → Matrix.IsSeparableMatrix W)
    (Φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ)
    (hΦ : ∀ M : CStarMatrix m m ℂ, 0 ≤ M → 0 ≤ Φ M) :
    ∃ Q R : CStarMatrix m m (CStarMatrix n n ℂ),
      0 ≤ Q ∧ 0 ≤ R ∧ choiMatrix Φ = Q + R.map (transposeLinearMap n) := by
  classical
  let C : Matrix (m × n) (m × n) ℂ := ofMatrix.symm (blockNonUnitalStarAlgEquiv (choiMatrix Φ))
  have hC_herm : C.IsHermitian := isHermitian_choiMatrix_flattened Φ hΦ
  have hC_mem : C ∈ Matrix.DecomposableCone m n := by
    by_contra hnot
    obtain ⟨g, u, hg_lt, hu_lt⟩ := by
      open scoped Matrix.Norms.Elementwise in
      let _ : LocallyConvexSpace ℝ (Matrix (m × n) (m × n) ℂ) := NormedSpace.toLocallyConvexSpace
      exact geometric_hahn_banach_closed_point (Matrix.convex_decomposableCone m n)
        (Matrix.isClosed_decomposableCone m n) hnot
    have hu_pos : 0 < u := by simpa using hg_lt 0 (Matrix.zero_mem_decomposableCone m n)
    have hg_nonpos : ∀ M ∈ Matrix.DecomposableCone m n, g M ≤ 0 := fun M hM ↦ by
      by_contra hpos; push Not at hpos
      have hsc := hg_lt (((2 * u) / g M) • M) (Matrix.smul_mem_decomposableCone hM
        (div_nonneg (mul_nonneg (by norm_num) hu_pos.le) hpos.le))
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at hsc; linarith
    let f : Matrix (m × n) (m × n) ℂ →ₗ[ℝ] ℝ := -g.toLinearMap
    have hf_nonneg : ∀ M ∈ Matrix.DecomposableCone m n, 0 ≤ f M := fun M hM ↦ by
      simpa [f] using hg_nonpos M hM
    let W₀ : Matrix (m × n) (m × n) ℂ := Matrix.of fun p q ↦
      (f (Matrix.single q p (1 : ℂ)) : ℂ) - Complex.I * (f (Matrix.single q p Complex.I) : ℂ)
    have hW₀_trace (A : Matrix (m × n) (m × n) ℂ) : (W₀ * A).trace.re = f A := by
      have hsum : (W₀ * A).trace.re = ∑ p, ∑ q,
          ((A q p).re * f (Matrix.single q p (1 : ℂ)) +
            (A q p).im * f (Matrix.single q p Complex.I)) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum, W₀,
          Matrix.of_apply, sub_mul, mul_assoc]
        exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by simp; ring
      rw [hsum, Finset.sum_comm]
      conv_rhs => rw [matrix_eq_sum_single A]; simp only [map_sum, map_add, map_smul, smul_eq_mul]
    let W : Matrix (m × n) (m × n) ℂ := ((1 / 2 : ℝ) : ℂ) • (W₀ + W₀ᴴ)
    have hW_herm : W.IsHermitian := by
      ext p q
      simp only [W, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
        star_mul, Complex.star_def, Complex.conj_ofReal, star_add, Complex.conj_conj]; ring
    have hW_trace {A : Matrix (m × n) (m × n) ℂ} (hA : A.IsHermitian) :
        (W * A).trace.re = f A := by
      have hre : (W₀ᴴ * A).trace.re = (W₀ * A).trace.re := by
        have hstar : (W₀ᴴ * A).trace = star ((W₀ * A).trace) := by
          rw [show W₀ᴴ * A = (A * W₀)ᴴ by rw [Matrix.conjTranspose_mul, hA.eq],
            Matrix.trace_conjTranspose, Matrix.trace_mul_comm]
        rw [hstar, Complex.star_def, Complex.conj_re]
      rw [show W * A = ((1 / 2 : ℝ) : ℂ) • (W₀ * A + W₀ᴴ * A) by simp [W, Matrix.add_mul],
        Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Matrix.trace_add, Complex.add_re, hre, hW₀_trace A]
      ring
    have him_zero {A : Matrix (m × n) (m × n) ℂ} (hA : A.IsHermitian) (x : m × n → ℂ) :
        (star x ⬝ᵥ (A *ᵥ x)).im = 0 := by
      rw [← Complex.conj_eq_iff_im, ← Complex.star_def]
      exact hA.star_dotProduct_mulVec_comm x x
    have hW_psd : W.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hW_herm fun x ↦ by
      refine Complex.nonneg_iff.mpr ⟨?_, (him_zero hW_herm x).symm⟩
      rw [← trace_mul_vecMulVec, hW_trace (Matrix.posSemidef_vecMulVec_self_star x).isHermitian]
      exact hf_nonneg _ (Matrix.mem_decomposableCone_iff.mpr
        ⟨Matrix.vecMulVec x (star x), 0, Matrix.posSemidef_vecMulVec_self_star x, .zero, by simp⟩)
    have hW_pt_psd : (PaperLib.Matrix.partialTransposeLeft W).PosSemidef := by
      have hpt := PaperLib.Matrix.isHermitian_partialTransposeLeft_iff.mpr hW_herm
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hpt fun x ↦
        Complex.nonneg_iff.mpr ⟨?_, (him_zero hpt x).symm⟩
      rw [← trace_mul_vecMulVec, trace_partialTransposeLeft_mul,
        hW_trace (PaperLib.Matrix.isHermitian_partialTransposeLeft_iff.mpr
          (Matrix.posSemidef_vecMulVec_self_star x).isHermitian)]
      exact hf_nonneg _ (Matrix.mem_decomposableCone_iff.mpr
        ⟨0, (Matrix.vecMulVec x (star x))ᵀ, .zero,
          (Matrix.posSemidef_vecMulVec_self_star x).transpose, by
            ext ⟨i, k⟩ ⟨j, l⟩
            simp [PaperLib.Matrix.partialTransposeLeft_apply,
              PaperLib.Matrix.partialTransposeRight_apply, Matrix.vecMulVec_apply, mul_comm]⟩)
    rcases hsep W (PaperLib.Matrix.isPPT_iff.mpr ⟨hW_psd, hW_pt_psd⟩) with ⟨r, x, y, hW_eq⟩
    have hsum_nonneg : 0 ≤ ((∑ k : Fin r, Matrix.vecMulVec (Matrix.prodVec (x k) (y k))
        (star (Matrix.prodVec (x k) (y k)))) * C).trace.re := by
      rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_nonneg fun k _ ↦ ?_
      rw [trace_prodVec_mul_choiMatrix]
      have heq : Matrix.vecMulVec (star (x k)) (x k) =
          Matrix.vecMulVec (star (x k)) (star (star (x k))) := by rw [star_star]
      have hpu : 0 ≤ ofMatrix (Matrix.vecMulVec (star (x k)) (x k)) :=
        nonneg_iff_posSemidef.mpr (heq ▸ Matrix.posSemidef_vecMulVec_self_star (star (x k)))
      exact (nonneg_iff_posSemidef.mp (hΦ _ hpu)).re_dotProduct_nonneg (y k)
    have hneg : ((∑ k : Fin r, Matrix.vecMulVec (Matrix.prodVec (x k) (y k))
        (star (Matrix.prodVec (x k) (y k)))) * C).trace.re < 0 := by
      rw [← hW_eq, hW_trace hC_herm]; simpa [f] using hu_pos.trans hu_lt
    exact not_lt_of_ge hsum_nonneg hneg
  rcases Matrix.mem_decomposableCone_iff.mp hC_mem with ⟨Q₀, R₀, hQ₀, hR₀, hCeq⟩
  refine ⟨blockNonUnitalStarAlgEquiv.symm (ofMatrix Q₀),
    blockNonUnitalStarAlgEquiv.symm (ofMatrix R₀),
    (blockNonUnitalStarAlgEquiv_symm_nonneg_iff (ofMatrix Q₀)).mpr
      (nonneg_iff_posSemidef.mpr hQ₀),
    (blockNonUnitalStarAlgEquiv_symm_nonneg_iff (ofMatrix R₀)).mpr
      (nonneg_iff_posSemidef.mpr hR₀), ?_⟩
  ext i j k l
  simp only [add_apply, map_apply, blockNonUnitalStarAlgEquiv_symm_apply, ofMatrix_apply,
    transposeLinearMap_apply, transpose_apply, choiMatrix_apply]
  have h := congrArg (fun M : Matrix (m × n) (m × n) ℂ ↦ M (i, k) (j, l)) hCeq
  simpa [C, PaperLib.Matrix.partialTransposeRight_apply] using h

end Duality

end CStarMatrix

/-! ### 5. Matrix rank, rank-drop subtraction, and kernel reduction -/

namespace Matrix

open PaperLib.Matrix

section Rank

/-- The sum of the ranks of `W` and its left partial transpose `W.partialTransposeLeft`. -/
def pptRankSum {m n : Type*} [Fintype m] [Fintype n] (W : Matrix (m × n) (m × n) ℂ) : ℕ :=
  W.rank + (partialTransposeLeft W).rank

/-- Definitional expansion of `Matrix.pptRankSum`. -/
theorem pptRankSum_def {m n : Type*} [Fintype m] [Fintype n] (W : Matrix (m × n) (m × n) ℂ) :
    pptRankSum W = W.rank + (partialTransposeLeft W).rank := by rfl

/-- Conjugating a square matrix by an invertible matrix preserves `Matrix.rank`. -/
theorem rank_conjTranspose_mul_mul {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : IsUnit M) (W : Matrix m m ℂ) :
    (M * W * Mᴴ).rank = W.rank := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  rw [Matrix.rank_mul_eq_left_of_isUnit_det Mᴴ (M * W)
      (by rw [Matrix.det_conjTranspose]; exact hdet.star),
    Matrix.rank_mul_eq_right_of_isUnit_det M W hdet]

private lemma isUnit_kronecker {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {U : Matrix m m ℂ} {V : Matrix n n ℂ} (hU : IsUnit U) (hV : IsUnit V) : IsUnit (U ⊗ₖ V) := by
  obtain ⟨u, rfl⟩ := hU; obtain ⟨v, rfl⟩ := hV
  refine ⟨⟨(u : Matrix m m ℂ) ⊗ₖ (v : Matrix n n ℂ),
    (↑u⁻¹ : Matrix m m ℂ) ⊗ₖ (↑v⁻¹ : Matrix n n ℂ), ?_, ?_⟩, rfl⟩ <;>
    simp [← mul_kronecker_mul]

/-- Conjugating a bipartite matrix by a Kronecker product of invertible matrices preserves
`Matrix.rank`. -/
theorem rank_conj_kronecker_of_isUnit {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {U : Matrix m m ℂ} {V : Matrix n n ℂ}
    (hU : IsUnit U) (hV : IsUnit V) (W : Matrix (m × n) (m × n) ℂ) :
    ((U ⊗ₖ V) * W * (U ⊗ₖ V)ᴴ).rank = W.rank :=
  rank_conjTranspose_mul_mul (isUnit_kronecker hU hV) W

private lemma isUnit_map_star_iff {m : Type*} [Fintype m] [DecidableEq m] (U : Matrix m m ℂ) :
    IsUnit (U.map star) ↔ IsUnit U := by
  have hmap_mul (A B : Matrix m m ℂ) : A.map star * B.map star = (A * B).map star := by
    ext i j; simp [Matrix.mul_apply]
  have fwd : ∀ A : Matrix m m ℂ, IsUnit A → IsUnit (A.map star) := by
    rintro A ⟨u, rfl⟩
    refine ⟨⟨(u : Matrix m m ℂ).map star, (↑u⁻¹ : Matrix m m ℂ).map star, ?_, ?_⟩, rfl⟩
    · rw [hmap_mul, Units.mul_inv]; ext i j; simp [Matrix.one_apply]
    · rw [hmap_mul, Units.inv_mul]; ext i j; simp [Matrix.one_apply]
  exact ⟨fun h ↦ (show (U.map star).map star = U by ext; simp) ▸ fwd (U.map star) h, fwd U⟩

/-- Conjugating a bipartite matrix by a Kronecker product of invertible matrices preserves
`Matrix.pptRankSum`. -/
theorem pptRankSum_conj_kronecker_of_isUnit {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {U : Matrix m m ℂ} {V : Matrix n n ℂ}
    (hU : IsUnit U) (hV : IsUnit V) (W : Matrix (m × n) (m × n) ℂ) :
    pptRankSum ((U ⊗ₖ V) * W * (U ⊗ₖ V)ᴴ) = pptRankSum W := by
  rw [pptRankSum_def, pptRankSum_def, rank_conj_kronecker_of_isUnit hU hV,
    partialTransposeLeft_kronecker_conj,
    rank_conj_kronecker_of_isUnit ((isUnit_map_star_iff U).mpr hU) hV]

/-- `Matrix.pptRankSum` is invariant under left partial transposition. -/
@[simp]
theorem pptRankSum_partialTransposeLeft {m n : Type*} [Fintype m] [Fintype n]
    (W : Matrix (m × n) (m × n) ℂ) :
    pptRankSum (partialTransposeLeft W) = pptRankSum W := by
  simp [pptRankSum_def, add_comm]

/-- `Matrix.blockSwap` preserves `Matrix.rank`. -/
@[simp]
theorem rank_blockSwap {m n : Type*} [Fintype m] [Fintype n]
    (W : Matrix (m × n) (m × n) ℂ) : (blockSwap W).rank = W.rank := by
  rw [blockSwap_def]
  exact Matrix.rank_submatrix W (Equiv.prodComm n m) (Equiv.prodComm n m)

/-- `Matrix.blockSwap` preserves `Matrix.pptRankSum`. -/
@[simp]
theorem pptRankSum_blockSwap {m n : Type*} [Fintype m] [Fintype n]
    (W : Matrix (m × n) (m × n) ℂ) : pptRankSum (blockSwap W) = pptRankSum W := by
  have hpt : partialTransposeLeft (blockSwap W) = blockSwap (partialTransposeRight W) := by
    ext ⟨i, k⟩ ⟨j, l⟩; simp
  have htr : (partialTransposeRight W).rank = (partialTransposeLeft W).rank := by
    rw [← transpose_partialTransposeLeft]
    exact Matrix.rank_transpose (partialTransposeLeft W)
  simp [pptRankSum_def, hpt, htr]

private lemma rank_le_of_ker_le {m n : Type*} [Fintype n]
    {A B : Matrix m n ℂ} (hker : LinearMap.ker A.mulVecLin ≤ LinearMap.ker B.mulVecLin) :
    B.rank ≤ A.rank := by
  have hA := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hB := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  have hle := Submodule.finrank_mono hker
  rw [Matrix.rank, Matrix.rank]; omega

private lemma rank_lt_of_ker_lt {m n : Type*} [Fintype n]
    {A B : Matrix m n ℂ} (hker : LinearMap.ker A.mulVecLin < LinearMap.ker B.mulVecLin) :
    B.rank < A.rank := by
  have hA := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hB := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  have hlt : Module.finrank ℂ (LinearMap.ker A.mulVecLin) <
      Module.finrank ℂ (LinearMap.ker B.mulVecLin) := Submodule.finrank_strictMono hker
  rw [Matrix.rank, Matrix.rank]; omega

end Rank

/-! ### 6. Rank-drop subtraction, product vectors in subspaces, and kernel reduction -/

section RankReduction

private lemma posSemidef_cauchy_schwarz {m : Type*} [Fintype m]
    {W : Matrix m m ℂ} (hW : W.PosSemidef) (y ξ : m → ℂ) :
    ‖star y ⬝ᵥ (W *ᵥ ξ)‖ ^ 2 ≤ (star ξ ⬝ᵥ (W *ᵥ ξ)).re * (star y ⬝ᵥ (W *ᵥ y)).re := by
  let a : ℝ := (star ξ ⬝ᵥ (W *ᵥ ξ)).re
  have ha_nn : 0 ≤ a := hW.re_dotProduct_nonneg ξ
  have ha_eq : star ξ ⬝ᵥ (W *ᵥ ξ) = (a : ℂ) :=
    Complex.ext rfl (Complex.nonneg_iff.mp (hW.dotProduct_mulVec_nonneg ξ)).2.symm
  let z : ℂ := star ξ ⬝ᵥ (W *ᵥ y)
  have hsymm : star y ⬝ᵥ (W *ᵥ ξ) = (starRingEnd ℂ) z :=
    (hW.isHermitian.star_dotProduct_mulVec_comm ξ y).symm
  have hz_norm : ‖star y ⬝ᵥ (W *ᵥ ξ)‖ = ‖z‖ := by rw [hsymm, Complex.norm_conj]
  rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
  · have hWξ : W *ᵥ ξ = 0 := hW.dotProduct_mulVec_zero_iff.mp (by rw [ha_eq, ← ha0]; simp)
    change ‖star y ⬝ᵥ (W *ᵥ ξ)‖ ^ 2 ≤ a * (star y ⬝ᵥ (W *ᵥ y)).re
    rw [← ha0]; simp [hWξ]
  · let u : m → ℂ := (a : ℂ) • y - z • ξ
    have hu := hW.re_dotProduct_nonneg u
    have hnormSq : (starRingEnd ℂ) z * z = ((‖z‖ : ℂ) ^ 2) := by
      rw [mul_comm, Complex.mul_conj']
    have hcalc : star u ⬝ᵥ (W *ᵥ u) =
        ((a ^ 2 : ℝ) : ℂ) * (star y ⬝ᵥ (W *ᵥ y)) - ((a * ‖z‖ ^ 2 : ℝ) : ℂ) := by
      simp only [u, star_sub, star_smul, Complex.star_def, Complex.conj_ofReal, mulVec_sub,
        mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [hsymm, ha_eq]
      push_cast
      linear_combination -(a : ℂ) * hnormSq
    have hre : (star u ⬝ᵥ (W *ᵥ u)).re = a ^ 2 * (star y ⬝ᵥ (W *ᵥ y)).re - a * ‖z‖ ^ 2 := by
      rw [hcalc, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.ofReal_re]
    change 0 ≤ (star u ⬝ᵥ (W *ᵥ u)).re at hu
    rw [hre] at hu
    rw [hz_norm]
    nlinarith

/-- Rank-dropping subtraction for positive semidefinite complex matrices: subtracting `t • v vᴴ`
with `v = W *ᵥ ξ ≠ 0` preserves `PosSemidef` and does not increase `Matrix.rank` for all
`0 ≤ t ≤ (star ξ ⬝ᵥ v).re⁻¹`, while killing `ξ` and strictly dropping `Matrix.rank` at
`t = (star ξ ⬝ᵥ v).re⁻¹`. -/
theorem posSemidef_sub_vecMulVec_rank_lt {m : Type*} [Fintype m]
    {W : Matrix m m ℂ} (hW : W.PosSemidef) (ξ : m → ℂ) (hv : W *ᵥ ξ ≠ 0) :
    0 < (star ξ ⬝ᵥ (W *ᵥ ξ)).re⁻¹ ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ (star ξ ⬝ᵥ (W *ᵥ ξ)).re⁻¹ →
        (W - t • vecMulVec (W *ᵥ ξ) (star (W *ᵥ ξ))).PosSemidef ∧
        LinearMap.ker W.mulVecLin ≤
          LinearMap.ker (W - t • vecMulVec (W *ᵥ ξ) (star (W *ᵥ ξ))).mulVecLin ∧
        (W - t • vecMulVec (W *ᵥ ξ) (star (W *ᵥ ξ))).rank ≤ W.rank) ∧
      ((W - (star ξ ⬝ᵥ (W *ᵥ ξ)).re⁻¹ • vecMulVec (W *ᵥ ξ) (star (W *ᵥ ξ))) *ᵥ ξ = 0 ∧
        (W - (star ξ ⬝ᵥ (W *ᵥ ξ)).re⁻¹ • vecMulVec (W *ᵥ ξ) (star (W *ᵥ ξ))).rank <
          W.rank) := by
  let v : m → ℂ := W *ᵥ ξ
  have ha_pos : 0 < (star ξ ⬝ᵥ v).re := lt_of_le_of_ne (hW.re_dotProduct_nonneg ξ) fun h0 ↦ hv
    (hW.dotProduct_mulVec_zero_iff.mp (Complex.ext h0.symm
      (Complex.nonneg_iff.mp (hW.dotProduct_mulVec_nonneg ξ)).2.symm))
  let t₁ : ℝ := (star ξ ⬝ᵥ v).re⁻¹
  have ht₁_pos : 0 < t₁ := inv_pos.mpr ha_pos
  have hmul_v (z : m → ℂ) : vecMulVec v (star v) *ᵥ z = (star v ⬝ᵥ z) • v := by
    ext i
    simp only [mulVec, dotProduct, vecMulVec_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hstep (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ t₁) :
      (W - t • vecMulVec v (star v)).PosSemidef ∧
      LinearMap.ker W.mulVecLin ≤ LinearMap.ker (W - t • vecMulVec v (star v)).mulVecLin ∧
      (W - t • vecMulVec v (star v)).rank ≤ W.rank := by
    have hherm : (W - t • vecMulVec v (star v)).IsHermitian :=
      hW.isHermitian.sub (IsSelfAdjoint.smul (IsSelfAdjoint.of_nonneg ht0)
        (posSemidef_vecMulVec_self_star v).isHermitian)
    have hpsd : (W - t • vecMulVec v (star v)).PosSemidef := by
      refine PosSemidef.of_dotProduct_mulVec_nonneg hherm fun y ↦ Complex.nonneg_iff.mpr ⟨?_, ?_⟩
      · have hdot : star y ⬝ᵥ ((W - t • vecMulVec v (star v)) *ᵥ y) =
            star y ⬝ᵥ (W *ᵥ y) - (t : ℂ) * ((star y ⬝ᵥ v) * (star v ⬝ᵥ y)) := by
          simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, hmul_v, smul_eq_mul,
            Complex.real_smul]; ring
        have hconj : star v ⬝ᵥ y = star (star y ⬝ᵥ v) := by
          rw [star_mulVec, ← dotProduct_mulVec, hW.isHermitian.eq,
            hW.isHermitian.star_dotProduct_mulVec_comm y ξ]
        have hnorm : ((star y ⬝ᵥ v) * (star v ⬝ᵥ y)).re = ‖star y ⬝ᵥ v‖ ^ 2 := by
          rw [hconj, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
        rw [hdot, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, hnorm]
        have hle := (mul_le_mul_of_nonneg_right ht1 (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (posSemidef_cauchy_schwarz hW y ξ) ht₁_pos.le)
        rw [← mul_assoc, inv_mul_cancel₀ ha_pos.ne', one_mul] at hle
        linarith
      · exact (Complex.conj_eq_iff_im.mp
          (by simpa [Complex.star_def] using hherm.star_dotProduct_mulVec_comm y y)).symm
    have hker : LinearMap.ker W.mulVecLin ≤
        LinearMap.ker (W - t • vecMulVec v (star v)).mulVecLin := fun z hz ↦ by
        rw [LinearMap.mem_ker, mulVecLin_apply] at hz ⊢
        have hvz : star v ⬝ᵥ z = 0 := by
          rw [star_mulVec, ← dotProduct_mulVec, hW.isHermitian.eq, hz, dotProduct_zero]
        simp [sub_mulVec, smul_mulVec, hz, hmul_v, hvz]
    exact ⟨hpsd, hker, rank_le_of_ker_le hker⟩
  refine ⟨ht₁_pos, hstep, ?_⟩
  have hker_ξ : (W - t₁ • vecMulVec v (star v)) *ᵥ ξ = 0 := by
    have hdot : star v ⬝ᵥ ξ = ((star ξ ⬝ᵥ v).re : ℂ) := by
      rw [star_mulVec, ← dotProduct_mulVec, hW.isHermitian.eq]
      exact Complex.ext rfl (Complex.nonneg_iff.mp (hW.dotProduct_mulVec_nonneg ξ)).2.symm
    rw [sub_mulVec, smul_mulVec, hmul_v, hdot, ← smul_assoc, Complex.real_smul,
      ← Complex.ofReal_mul, inv_mul_cancel₀ ha_pos.ne', Complex.ofReal_one, one_smul, sub_self]
  refine ⟨hker_ξ, rank_lt_of_ker_lt (lt_of_le_of_ne (hstep t₁ ht₁_pos.le le_rfl).2.1
    fun heq ↦ hv ?_)⟩
  have hmem : ξ ∈ LinearMap.ker (W - t₁ • vecMulVec v (star v)).mulVecLin := hker_ξ
  rwa [← heq] at hmem

/-- **Product-Vector Rank-Reduction Step**: if `W` is PPT and there exists a nonzero product
vector `prodVec x y ∈ range W.mulVecLin` with
`prodVec (star x) y ∈ range W.partialTransposeLeft.mulVecLin`, then `W` is separable whenever all
PPT matrices of strictly smaller `pptRankSum` are separable. -/
theorem isSeparableMatrix_of_ppt_sub_prodVec {m n : Type*} [Fintype m] [Fintype n]
    {W : Matrix (m × n) (m × n) ℂ} (hW : IsPPT W) (x : m → ℂ) (y : n → ℂ)
    (hxy : prodVec x y ≠ 0)
    (hmem₁ : prodVec x y ∈ LinearMap.range W.mulVecLin)
    (hmem₂ : prodVec (star x) y ∈ LinearMap.range (partialTransposeLeft W).mulVecLin)
    (ih : ∀ W' : Matrix (m × n) (m × n) ℂ,
      IsPPT W' → pptRankSum W' < pptRankSum W → W'.IsSeparableMatrix) :
    W.IsSeparableMatrix := by
  obtain ⟨ξ₁, hξ₁⟩ := hmem₁
  obtain ⟨ξ₂, hξ₂⟩ := hmem₂
  simp only [mulVecLin_apply] at hξ₁ hξ₂
  have hxy' : prodVec (star x) y ≠ 0 := fun h0 ↦ by
    rcases (prodVec_eq_zero_iff (star x) y).mp h0 with hx | hy
    · exact hxy ((prodVec_eq_zero_iff x y).mpr (Or.inl (by simpa using congrArg star hx)))
    · exact hxy ((prodVec_eq_zero_iff x y).mpr (Or.inr hy))
  have h1 := posSemidef_sub_vecMulVec_rank_lt hW.posSemidef ξ₁ (hξ₁ ▸ hxy)
  have h2 := posSemidef_sub_vecMulVec_rank_lt hW.posSemidef_partialTransposeLeft ξ₂ (hξ₂ ▸ hxy')
  rw [hξ₁] at h1; rw [hξ₂] at h2
  let t : ℝ := min (star ξ₁ ⬝ᵥ prodVec x y).re⁻¹ (star ξ₂ ⬝ᵥ prodVec (star x) y).re⁻¹
  have ht_pos : 0 < t := lt_min h1.1 h2.1
  let P : Matrix (m × n) (m × n) ℂ := vecMulVec (prodVec x y) (star (prodVec x y))
  let W' : Matrix (m × n) (m × n) ℂ := W - t • P
  have hW'_pt : partialTransposeLeft W' = partialTransposeLeft W -
      t • vecMulVec (prodVec (star x) y) (star (prodVec (star x) y)) := by
    simp [W', P, partialTransposeLeft_vecMulVec_prodVec]
  have hW'_1 := h1.2.1 t ht_pos.le (min_le_left _ _)
  have hW'_2 := h2.2.1 t ht_pos.le (min_le_right _ _)
  have hW'_ppt : IsPPT W' := isPPT_iff.mpr ⟨hW'_1.1, hW'_pt ▸ hW'_2.1⟩
  have hrank_lt : pptRankSum W' < pptRankSum W := by
    rw [pptRankSum_def, pptRankSum_def, hW'_pt]
    rcases le_total (star ξ₁ ⬝ᵥ prodVec x y).re⁻¹
        (star ξ₂ ⬝ᵥ prodVec (star x) y).re⁻¹ with hle | hle
    · exact add_lt_add_of_lt_of_le (by simpa [W', P, t, min_eq_left hle] using h1.2.2.2) hW'_2.2.2
    · exact add_lt_add_of_le_of_lt hW'_1.2.2 (by simpa [t, min_eq_right hle] using h2.2.2.2)
  rw [show W = W' + t • P by simp [W']]
  exact (ih W' hW'_ppt hrank_lt).add ((IsSeparableMatrix.single x y).smul ht_pos.le)

/-- Every complex subspace `S ≤ (Fin 2 × Fin n → ℂ)` of dimension at least `n` (`0 < n`) contains
a nonzero product vector `prodVec x y`. -/
theorem exists_prodVec_mem_of_finrank_ge {n : ℕ} (hn_pos : 0 < n)
    (S : Submodule ℂ (Fin 2 × Fin n → ℂ)) (hn : n ≤ Module.finrank ℂ S) :
    ∃ (x : Fin 2 → ℂ) (y : Fin n → ℂ), x ≠ 0 ∧ y ≠ 0 ∧ prodVec x y ∈ S := by
  let L₀ : S →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun v j ↦ v.1 (0, j), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let L₁ : S →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun v j ↦ v.1 (1, j), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  by_cases hker : LinearMap.ker L₀ = ⊥
  · have hinj : Function.Injective L₀ := LinearMap.ker_eq_bot.mp hker
    have hsurj : Function.Surjective L₀ := LinearMap.range_eq_top.mp <|
      Submodule.eq_top_of_finrank_eq <| by
        have h1 : Module.finrank ℂ (LinearMap.range L₀) = Module.finrank ℂ S :=
          LinearMap.finrank_range_of_inj hinj
        have h2 : Module.finrank ℂ (LinearMap.range L₀) ≤ Module.finrank ℂ (Fin n → ℂ) :=
          Submodule.finrank_le _
        rw [Module.finrank_fin_fun] at h2 ⊢; omega
    let e : S ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.ofBijective L₀ ⟨hinj, hsurj⟩
    let _ : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
    obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue (L₁.comp e.symm.toLinearMap)
    obtain ⟨y, hy_mem, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (Module.End.hasEigenvalue_iff.mp hlam)
    have hTy : L₁ (e.symm y) = lam • y := Module.End.mem_eigenspace_iff.mp hy_mem
    refine ⟨![1, lam], y, fun h0 ↦ by simpa using congrFun h0 0, hy_ne, ?_⟩
    rw [show prodVec ![1, lam] y = (e.symm y).1 by
      ext ⟨i, j⟩; fin_cases i
      · have h0 : (e.symm y).1 (0, j) = y j := congrFun (e.apply_symm_apply y) j
        simp [prodVec_apply, h0]
      · have h1 : (e.symm y).1 (1, j) = lam * y j := congrFun hTy j
        simp [prodVec_apply, h1]]
    exact (e.symm y).2
  · obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hv0 : ∀ j : Fin n, v.1 (0, j) = 0 := fun j ↦ congrFun (LinearMap.mem_ker.mp hv_mem) j
    let y : Fin n → ℂ := fun j ↦ v.1 (1, j)
    refine ⟨![0, 1], y, fun h0 ↦ by simpa using congrFun h0 1,
      fun hy0 ↦ hv_ne (by ext ⟨i, j⟩; fin_cases i <;> [exact hv0 j; exact congrFun hy0 j]), ?_⟩
    rw [show prodVec ![0, 1] y = v.1 by
      ext ⟨i, j⟩; fin_cases i <;> simp [prodVec_apply, hv0, y]]
    exact v.2

/-- Every nonzero vector `x : Fin k → ℂ` (`0 < k`) is proportional to the first column of a unitary
matrix `U : Matrix.unitaryGroup (Fin k) ℂ`. -/
theorem exists_unitary_mulVec_single_zero {k : ℕ} (hk : 0 < k)
    (x : Fin k → ℂ) (hx : x ≠ 0) :
    ∃ (U : Matrix.unitaryGroup (Fin k) ℂ) (c : ℂ),
      c ≠ 0 ∧ U.1 *ᵥ Pi.single ⟨0, hk⟩ 1 = c • x := by
  let v : EuclideanSpace ℂ (Fin k) := WithLp.toLp 2 x
  have hv_ne : v ≠ 0 := fun h ↦ hx (by simpa [v] using congrArg WithLp.ofLp h)
  let c : ℂ := ((‖v‖ : ℝ) : ℂ)⁻¹
  have hc_ne : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv_ne))
  let u₀ : EuclideanSpace ℂ (Fin k) := c • v
  have hu₀_norm : ‖u₀‖ = 1 := by
    simp [u₀, c, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
  let s : Set (Fin k) := {⟨0, hk⟩}
  have hw_orth : Orthonormal ℂ (s.domRestrict fun i ↦ if i = ⟨0, hk⟩ then u₀ else 0) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hi0 : i = ⟨0, hk⟩ := Set.mem_singleton_iff.mp hi
    have hj0 : j = ⟨0, hk⟩ := Set.mem_singleton_iff.mp hj
    simp [hi0, hj0, inner_self_eq_norm_sq_to_K, hu₀_norm]
  obtain ⟨b, hb⟩ := hw_orth.exists_orthonormalBasis_extension_of_card_eq
    ((@finrank_euclideanSpace_fin ℂ _ k).trans (Fintype.card_fin k).symm)
  let U : Matrix.unitaryGroup (Fin k) ℂ :=
    ⟨(EuclideanSpace.basisFun (Fin k) ℂ).toBasis.toMatrix b.toBasis,
      (EuclideanSpace.basisFun (Fin k) ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩
  refine ⟨U, c, hc_ne, ?_⟩
  have hcol : U.1 *ᵥ Pi.single ⟨0, hk⟩ 1 = ⇑(b ⟨0, hk⟩) := by
    rw [mulVec_single_one]; ext i
    simp [U, Matrix.col_apply, Module.Basis.toMatrix_apply]
  rw [hcol, hb ⟨0, hk⟩ (Set.mem_singleton _)]; rfl

private lemma mulVec_prodVec_single {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix (m × n) (m × n) ℂ) (i₀ : m) (j₀ : n) :
    (A *ᵥ prodVec (Pi.single i₀ 1) (Pi.single j₀ 1)) = fun p ↦ A p (i₀, j₀) := by
  ext p
  simp only [mulVec, dotProduct, prodVec_apply, Fintype.sum_prod_type, Pi.single_apply]
  rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi])
    (fun h ↦ False.elim (h (Finset.mem_univ _))),
    Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [hj])
    (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  simp

private lemma dotProduct_prodVec_single {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (i₀ : m) (j₀ : n) (v : m × n → ℂ) :
    star (prodVec (Pi.single i₀ (1 : ℂ)) (Pi.single j₀ 1)) ⬝ᵥ v = v (i₀, j₀) := by
  simp only [dotProduct, Pi.star_apply, prodVec_apply, Fintype.sum_prod_type, Pi.single_apply]
  rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi])
    (fun h ↦ False.elim (h (Finset.mem_univ _))),
    Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [hj])
    (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  simp

private lemma isSeparableMatrix_of_zero_col_zero {n : ℕ}
    (ih : ∀ V : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ, IsPPT V → V.IsSeparableMatrix)
    {W : Matrix (Fin 2 × Fin (n + 1)) (Fin 2 × Fin (n + 1)) ℂ} (hW : IsPPT W)
    (hzero : ∀ p q : Fin 2 × Fin (n + 1), p.2 = 0 ∨ q.2 = 0 → W p q = 0) :
    W.IsSeparableMatrix := by
  let V : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ :=
    W.submatrix (Prod.map id Fin.succ) (Prod.map id Fin.succ)
  have hV_ppt : IsPPT V := isPPT_iff.mpr ⟨hW.posSemidef.submatrix _,
    (show partialTransposeLeft V = (partialTransposeLeft W).submatrix (Prod.map id Fin.succ)
      (Prod.map id Fin.succ) by
        ext ⟨i, k⟩ ⟨j, l⟩; simp [partialTransposeLeft_apply, V, Matrix.submatrix_apply]) ▸
      hW.posSemidef_partialTransposeLeft.submatrix _⟩
  let E : Matrix (Fin (n + 1)) (Fin n) ℂ := Matrix.of fun k l ↦ if k = l.succ then 1 else 0
  have hmul : ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ E) * V *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ E)ᴴ = W := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [Matrix.mul_apply, kronecker_apply, Matrix.one_apply, conjTranspose_apply, E,
      Matrix.of_apply, V, Matrix.submatrix_apply, Fintype.sum_prod_type]
    have hne (a : Fin n) : (0 : Fin (n + 1)) ≠ a.succ := (Fin.succ_ne_zero a).symm
    cases k using Fin.cases with
    | zero => rw [hzero (i, 0) (j, l) (Or.inl rfl)]; simp [hne]
    | succ k' =>
      cases l using Fin.cases with
      | zero => rw [hzero (i, k'.succ) (j, 0) (Or.inr rfl)]; simp [hne]
      | succ l' =>
        rw [Finset.sum_eq_single j (fun d _ hd ↦ Finset.sum_eq_zero fun b _ ↦ by simp [hd.symm])
            (fun h ↦ False.elim (h (Finset.mem_univ _))),
          Finset.sum_eq_single l' (fun b _ hb ↦ by simp [hb.symm])
            (fun h ↦ False.elim (h (Finset.mem_univ _))),
          Finset.sum_eq_single i (fun c _ hc ↦ by simp [hc.symm])
            (fun h ↦ False.elim (h (Finset.mem_univ _))),
          Finset.sum_eq_single k' (fun a _ ha ↦ by simp [ha.symm])
            (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        simp
  exact hmul ▸ (ih V hV_ppt).conj_kronecker (1 : Matrix (Fin 2) (Fin 2) ℂ) E

/-- **Kernel Reduction for `Fin 2 × Fin (n + 1)`**: if every `IsPPT` matrix on
`Fin 2 × Fin n` is separable and a PPT matrix `W` on `Fin 2 × Fin (n + 1)` annihilates a nonzero
product vector `prodVec x y`, then `W` is separable. -/
theorem isSeparableMatrix_of_prodVec_mem_ker_two {n : ℕ}
    (ih : ∀ V : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ, IsPPT V → V.IsSeparableMatrix)
    {W : Matrix (Fin 2 × Fin (n + 1)) (Fin 2 × Fin (n + 1)) ℂ} (hW : IsPPT W)
    {x : Fin 2 → ℂ} {y : Fin (n + 1) → ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hker : W *ᵥ prodVec x y = 0) : W.IsSeparableMatrix := by
  obtain ⟨U, a, _, hU⟩ := exists_unitary_mulVec_single_zero (by decide) x hx
  obtain ⟨V, b, _, hV⟩ := exists_unitary_mulVec_single_zero (Nat.succ_pos n) y hy
  let W' : Matrix (Fin 2 × Fin (n + 1)) (Fin 2 × Fin (n + 1)) ℂ :=
    (U.1ᴴ ⊗ₖ V.1ᴴ) * W * (U.1ᴴ ⊗ₖ V.1ᴴ)ᴴ
  have hW'_ppt : IsPPT W' := IsPPT.conj_kronecker hW U.1ᴴ V.1ᴴ
  have hker' : W' *ᵥ prodVec (Pi.single (0 : Fin 2) 1) (Pi.single (0 : Fin (n + 1)) 1) = 0 := by
    dsimp only [W']
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, conjTranspose_kronecker,
      conjTranspose_conjTranspose, conjTranspose_conjTranspose, mulVec_kronecker_prodVec]
    change (U.1ᴴ ⊗ₖ V.1ᴴ) *ᵥ (W *ᵥ prodVec (U.1 *ᵥ Pi.single ⟨0, by decide⟩ 1)
      (V.1 *ᵥ Pi.single ⟨0, Nat.succ_pos n⟩ 1)) = 0
    rw [hU, hV, prodVec_smul_left, prodVec_smul_right, smul_smul, mulVec_smul, hker, smul_zero,
      mulVec_zero]
  have hcol00 (p : Fin 2 × Fin (n + 1)) : W' p (0, 0) = 0 := by
    simpa [mulVec_prodVec_single] using congrFun hker' p
  have hrow00 (q : Fin 2 × Fin (n + 1)) : W' (0, 0) q = 0 := by
    simpa [hcol00 q] using (hW'_ppt.posSemidef.isHermitian.apply (0, 0) q).symm
  have h0_1 (k : Fin (n + 1)) : W' (0, k) (1, 0) = 0 := by
    simpa [partialTransposeLeft_apply] using
      hW'_ppt.posSemidef_partialTransposeLeft.eq_zero_of_apply_self_eq_zero_right
        (a := (1, k)) (b := (0, 0)) (by simpa [partialTransposeLeft_apply] using hcol00 (0, 0))
  let e₁ : Fin 2 → ℂ := Pi.single 1 1
  let ξ : Fin 2 × Fin (n + 1) → ℂ := prodVec e₁ (Pi.single 0 1)
  let c : Fin (n + 1) → ℂ := fun k ↦ W' (1, k) (1, 0)
  have hW'ξ : W' *ᵥ ξ = prodVec e₁ c := by
    ext ⟨i, k⟩; rw [mulVec_prodVec_single]; fin_cases i
    · simp [prodVec_apply, e₁, h0_1 k]
    · simp [prodVec_apply, e₁, c]
  have hW'ptξ : partialTransposeLeft W' *ᵥ ξ = prodVec e₁ c := by
    ext ⟨i, k⟩; rw [mulVec_prodVec_single]; simp only [partialTransposeLeft_apply]
    fin_cases i
    · simp [prodVec_apply, e₁, hcol00 (1, k)]
    · simp [prodVec_apply, e₁, c]
  have hW'_sep : W'.IsSeparableMatrix := by
    by_cases hc0 : c 0 = 0
    · refine isSeparableMatrix_of_zero_col_zero ih hW'_ppt fun p q hpq ↦ ?_
      rcases hpq with hp | hq
      · rcases p with ⟨i, k⟩; dsimp only at hp; subst hp; fin_cases i
        · exact hrow00 q
        · exact hW'_ppt.posSemidef.eq_zero_of_apply_self_eq_zero_left hc0
      · rcases q with ⟨j, l⟩; dsimp only at hq; subst hq; fin_cases j
        · exact hcol00 p
        · exact hW'_ppt.posSemidef.eq_zero_of_apply_self_eq_zero_right hc0
    · have hv_ne : W' *ᵥ ξ ≠ 0 := fun h0 ↦ by
        have h0' := congrFun h0 (1, 0)
        exact hc0 (by simpa [hW'ξ, prodVec_apply, e₁] using h0')
      have hv_pt_ne : partialTransposeLeft W' *ᵥ ξ ≠ 0 := fun h0 ↦ by
        have h0' := congrFun h0 (1, 0)
        exact hc0 (by simpa [hW'ptξ, prodVec_apply, e₁] using h0')
      have hdrop1 := posSemidef_sub_vecMulVec_rank_lt hW'_ppt.posSemidef ξ hv_ne
      have hdrop2 := posSemidef_sub_vecMulVec_rank_lt hW'_ppt.posSemidef_partialTransposeLeft ξ
        hv_pt_ne
      have hdot1 : star ξ ⬝ᵥ (W' *ᵥ ξ) = c 0 := by
        rw [hW'ξ, dotProduct_prodVec_single]; simp [prodVec_apply, e₁]
      have hdot2 : star ξ ⬝ᵥ (partialTransposeLeft W' *ᵥ ξ) = c 0 := by
        rw [hW'ptξ, dotProduct_prodVec_single]; simp [prodVec_apply, e₁]
      let t : ℝ := (c 0).re⁻¹
      let P : Matrix (Fin 2 × Fin (n + 1)) (Fin 2 × Fin (n + 1)) ℂ :=
        vecMulVec (prodVec e₁ c) (star (prodVec e₁ c))
      let W'' : Matrix (Fin 2 × Fin (n + 1)) (Fin 2 × Fin (n + 1)) ℂ := W' - t • P
      have ht_nn : 0 ≤ t := by simpa [t, hdot1] using hdrop1.1.le
      have hP_pt : partialTransposeLeft P = P := by
        have he₁ : star e₁ = e₁ := by ext i; simp [e₁, Pi.single_apply, apply_ite star]
        simpa [P, he₁] using partialTransposeLeft_vecMulVec_prodVec e₁ c
      have hW''_psd : W''.PosSemidef := by
        have h := (hdrop1.2.1 t ht_nn (by simp [t, hdot1])).1
        rwa [hW'ξ] at h
      have hW''_pt_psd : (partialTransposeLeft W'').PosSemidef := by
        have h := (hdrop2.2.1 t ht_nn (by simp [t, hdot2])).1
        rw [hW'ptξ] at h; simpa [W'', hP_pt] using h
      have hW''10 : W'' (1, 0) (1, 0) = 0 := by
        have hker'' := hdrop1.2.2.1
        have hdot1' : star ξ ⬝ᵥ prodVec e₁ c = c 0 := hW'ξ ▸ hdot1
        rw [hW'ξ, hdot1'] at hker''
        change W'' *ᵥ ξ = 0 at hker''
        have h0 := congrFun hker'' (1, 0)
        rwa [mulVec_prodVec_single] at h0
      have hW''_sep : W''.IsSeparableMatrix := by
        refine isSeparableMatrix_of_zero_col_zero ih (isPPT_iff.mpr ⟨hW''_psd, hW''_pt_psd⟩)
          fun p q hpq ↦ ?_
        rcases hpq with hp | hq
        · rcases p with ⟨i, k⟩; dsimp only at hp; subst hp; fin_cases i
          · simp [W'', P, hrow00 q, vecMulVec_apply, prodVec_apply, e₁]
          · exact hW''_psd.eq_zero_of_apply_self_eq_zero_left hW''10
        · rcases q with ⟨j, l⟩; dsimp only at hq; subst hq; fin_cases j
          · simp [W'', P, hcol00 p, vecMulVec_apply, prodVec_apply, e₁]
          · exact hW''_psd.eq_zero_of_apply_self_eq_zero_right hW''10
      rw [show W' = W'' + t • P by simp [W'']]
      exact hW''_sep.add ((IsSeparableMatrix.single e₁ c).smul ht_nn)
  have hUU : U.1 * U.1ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose, ← Unitary.coe_star]; exact Unitary.coe_mul_star_self U
  have hVV : V.1 * V.1ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose, ← Unitary.coe_star]; exact Unitary.coe_mul_star_self V
  exact conj_kronecker_cancel hUU hVV W ▸ hW'_sep.conj_kronecker U.1 V.1

/-- **Partial-Transpose Kernel Reduction for `Fin 2 × Fin (n + 1)`**: if every `IsPPT` matrix
on `Fin 2 × Fin n` is separable and `W.partialTransposeLeft` annihilates a nonzero product vector
`prodVec x y`, then `W` is separable. -/
theorem isSeparableMatrix_of_prodVec_mem_ker_partialTransposeLeft_two {n : ℕ}
    (ih : ∀ V : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ, IsPPT V → V.IsSeparableMatrix)
    {W : Matrix (Fin 2 × Fin (n + 1)) (Fin 2 × Fin (n + 1)) ℂ} (hW : IsPPT W)
    {x : Fin 2 → ℂ} {y : Fin (n + 1) → ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hker : partialTransposeLeft W *ᵥ prodVec x y = 0) : W.IsSeparableMatrix :=
  isSeparableMatrix_partialTransposeLeft_iff.mp
    (isSeparableMatrix_of_prodVec_mem_ker_two ih hW.partialTransposeLeft hx hy hker)

end RankReduction

end Matrix

end

end
