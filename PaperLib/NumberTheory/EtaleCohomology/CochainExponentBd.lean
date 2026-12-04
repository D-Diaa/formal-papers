module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Multiplicity
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Data.ZMod.Torsion
import TauCeti.NumberTheory.Padics.PadicValNat

/-!
# Bounded-Norm Integral Cochain Complexes and $\ell$-Adic Torsion Exponent Bounds

This module formalizes Soulé's and Gabber's bounded-norm integral cochain torsion order and
$\ell$-primary exponent bounds together with the universal-coefficient $\mathbb{Z}_\ell$-torsion
identification over concrete free $\mathbb{Z}$-modules (`colSqNorm`, `colEuclidNorm`,
`CochainComplexStep`, `SmithFactorization`, `torsionOrder`, `padicCohomologyTorsionEquivPrimary`,
`pow_padicValNat_le_of_pos`, `padicValNat_torsionOrder_le_soule_log`,
`padicValNat_torsionOrder_eq_zero_of_gt`), concrete ground realizations (`twoSixSmith`,
`skewThreeSmith`), and sharpness theorems (`sharp_*`).

## References

* C. Soulé (2003), *On the torsion in the homology of arithmetic groups*, LMS Lecture Note Ser. 303,
  pp. 265--274, Lemma 1 and Theorem 1; C. Soulé (1999), *J. Reine Angew. Math.* 517, Lemma 1.
* K. S. Brown (1982), *Cohomology of Groups*, Grad. Texts in Math. 87, Springer, Ch. VII and IX.
-/

@[expose] public section

namespace NumberTheory.EtaleCohomology.CochainExponentBd

open scoped BigOperators Matrix

/-! ### 1. Column Squared and Euclidean Norms and Block Operations -/

/-- Squared Euclidean norm $\sum_{i=0}^{m-1} A_{i,j}^2 \in \mathbb{Z}$ of column $j$ of $A$. -/
def colSqNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (j : Fin n) : ℤ := ∑ i : Fin m, (A i j) ^ 2

/-- Every column of the zero integer matrix has squared Euclidean norm zero. -/
@[scoped simp] theorem colSqNorm_zero {m n : ℕ} (j : Fin n) :
    colSqNorm (0 : Matrix (Fin m) (Fin n) ℤ) j = 0 := by simp [colSqNorm]

/-- The squared Euclidean norm of every column of an integer matrix is nonnegative. -/
theorem colSqNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (j : Fin n) :
    0 ≤ colSqNorm A j := Finset.sum_nonneg fun i _ ↦ sq_nonneg (A i j)

/-- A column has squared Euclidean norm zero if and only if all of its entries vanish. -/
theorem colSqNorm_eq_zero_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (j : Fin n) :
    colSqNorm A j = 0 ↔ ∀ i : Fin m, A i j = 0 := by
  rw [colSqNorm, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (A i j))]
  refine ⟨fun h i ↦ pow_eq_zero_iff two_ne_zero |>.mp (h i (Finset.mem_univ i)), fun h i _ ↦ ?_⟩
  rw [h i, sq, mul_zero]

/-- For a diagonal integer matrix $\mathrm{diag}(d)$, the $j$-th column squared norm is $d_j^2$. -/
@[scoped simp] theorem colSqNorm_diagonal {n : ℕ} (d : Fin n → ℤ) (j : Fin n) :
    colSqNorm (Matrix.diagonal d) j = (d j) ^ 2 := by
  rw [colSqNorm, Finset.sum_eq_single j]
  · simp [Matrix.diagonal_apply_eq]
  · exact fun i _ hij ↦ by simp [Matrix.diagonal_apply_ne _ hij]
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj

/-- Every column of the $n \times n$ identity matrix over $\mathbb{Z}$ has squared norm $1$. -/
@[scoped simp] theorem colSqNorm_one {n : ℕ} (j : Fin n) :
    colSqNorm (1 : Matrix (Fin n) (Fin n) ℤ) j = 1 := by
  rw [← Matrix.diagonal_one, colSqNorm_diagonal, one_pow]

/-- Vertical block stacking of two integer matrices sharing the column index `Fin n`. -/
def vertBlock {m₁ m₂ n : ℕ} (A₁ : Matrix (Fin m₁) (Fin n) ℤ) (A₂ : Matrix (Fin m₂) (Fin n) ℤ) :
    Matrix (Fin (m₁ + m₂)) (Fin n) ℤ :=
  Matrix.of fun i j ↦ Fin.addCases (fun i₁ ↦ A₁ i₁ j) (fun i₂ ↦ A₂ i₂ j) i

/-- Squared column norms add across vertical block stacking of integer matrices. -/
theorem colSqNorm_vertBlock {m₁ m₂ n : ℕ} (A₁ : Matrix (Fin m₁) (Fin n) ℤ)
    (A₂ : Matrix (Fin m₂) (Fin n) ℤ) (j : Fin n) :
    colSqNorm (vertBlock A₁ A₂) j = colSqNorm A₁ j + colSqNorm A₂ j := by
  rw [colSqNorm, Fin.sum_univ_add]
  congr 1
  · exact Finset.sum_congr rfl fun i₁ _ ↦ by simp [vertBlock, Fin.addCases_left]
  · exact Finset.sum_congr rfl fun i₂ _ ↦ by simp [vertBlock, Fin.addCases_right]

/-- Direct-sum (block-diagonal) combination of two integer differential matrices. -/
def diagBlock {m₁ m₂ n₁ n₂ : ℕ} (A₁ : Matrix (Fin m₁) (Fin n₁) ℤ)
    (A₂ : Matrix (Fin m₂) (Fin n₂) ℤ) : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℤ :=
  Matrix.of fun i j ↦ Fin.addCases
    (fun i₁ ↦ Fin.addCases (fun j₁ ↦ A₁ i₁ j₁) (fun _ ↦ 0) j)
    (fun i₂ ↦ Fin.addCases (fun _ ↦ 0) (fun j₂ ↦ A₂ i₂ j₂) j) i

/-- Left- and right-block column squared norm identities for a block-diagonal integer matrix. -/
theorem colSqNorm_diagBlock {m₁ m₂ n₁ n₂ : ℕ} (A₁ : Matrix (Fin m₁) (Fin n₁) ℤ)
    (A₂ : Matrix (Fin m₂) (Fin n₂) ℤ) (j₁ : Fin n₁) (j₂ : Fin n₂) :
    colSqNorm (diagBlock A₁ A₂) (Fin.castAdd n₂ j₁) = colSqNorm A₁ j₁ ∧
      colSqNorm (diagBlock A₁ A₂) (Fin.natAdd n₁ j₂) = colSqNorm A₂ j₂ := by
  refine ⟨?_, ?_⟩
  · rw [colSqNorm, Fin.sum_univ_add]
    have h₂ : ∑ x : Fin m₂, (diagBlock A₁ A₂ (Fin.natAdd m₁ x) (Fin.castAdd n₂ j₁)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by simp [diagBlock, Fin.addCases_right, Fin.addCases_left]
    rw [h₂, add_zero]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [diagBlock, Fin.addCases_left]
  · rw [colSqNorm, Fin.sum_univ_add]
    have h₁ : ∑ x : Fin m₁, (diagBlock A₁ A₂ (Fin.castAdd m₂ x) (Fin.natAdd n₁ j₂)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by simp [diagBlock, Fin.addCases_left, Fin.addCases_right]
    rw [h₁, zero_add]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [diagBlock, Fin.addCases_right]

/-- Extracting rows along an injective map cannot increase any column's squared Euclidean norm. -/
theorem colSqNorm_submatrix_le {m n r s : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    {rowEmb : Fin r → Fin m} (hRow : Function.Injective rowEmb) (colMap : Fin s → Fin n)
    (u : Fin s) : colSqNorm (A.submatrix rowEmb colMap) u ≤ colSqNorm A (colMap u) := by
  rw [colSqNorm, colSqNorm]
  let emb : Fin r ↪ Fin m := ⟨rowEmb, hRow⟩
  have hmap : ∑ v : Fin r, (A (rowEmb v) (colMap u)) ^ 2 =
      ∑ i ∈ Finset.univ.map emb, (A i (colMap u)) ^ 2 :=
    (Finset.sum_map Finset.univ emb fun i ↦ (A i (colMap u)) ^ 2).symm
  simpa only [Matrix.submatrix_apply, hmap] using
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.univ.map emb)) fun i _ _ ↦
      sq_nonneg (A i (colMap u))

/-- Embedding of column $j$ of $A$ into the Euclidean space $\mathbb{R}^m$. -/
noncomputable def euclidCol {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (j : Fin n) :
    EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i : Fin m ↦ (A i j : ℝ)

/-- Real Euclidean ($L^2$) length $\|A_{\bullet, j}\|_2 \in \mathbb{R}_{\ge 0}$ of column $j$. -/
noncomputable def colEuclidNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (j : Fin n) : ℝ :=
  ‖euclidCol A j‖

/-- The Euclidean norm of every column is nonnegative. -/
theorem colEuclidNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (j : Fin n) :
    0 ≤ colEuclidNorm A j := norm_nonneg (euclidCol A j)

/-- The square of `colEuclidNorm A j` coincides with `(colSqNorm A j : ℝ)`. -/
theorem colEuclidNorm_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (j : Fin n) :
    colEuclidNorm A j ^ 2 = (colSqNorm A j : ℝ) := by
  rw [colEuclidNorm, euclidCol, PiLp.norm_sq_eq_of_L2, colSqNorm, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, Int.cast_pow]

/-- Bounding `colSqNorm A j ≤ M ^ 2` bounds the Euclidean norm of `euclidCol A j` by `M`. -/
theorem norm_euclidCol_le_of_colSqNorm_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (j : Fin n) (M : ℕ) (hM : colSqNorm A j ≤ (M : ℤ) ^ 2) : ‖euclidCol A j‖ ≤ (M : ℝ) := by
  have hcast : (colSqNorm A j : ℝ) ≤ ((M : ℤ) ^ 2 : ℤ) := Int.cast_le.mpr hM
  rw [← colEuclidNorm_sq, colEuclidNorm] at hcast
  exact le_of_sq_le_sq (by simpa using hcast) (Nat.cast_nonneg M)

/-- Cauchy--Schwarz inequality for any pair of columns of an integer matrix over $\mathbb{Z}$. -/
theorem dotProduct_col_sq_le_mul_colSqNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (j₁ j₂ : Fin n) : (∑ i : Fin m, A i j₁ * A i j₂) ^ 2 ≤ colSqNorm A j₁ * colSqNorm A j₂ := by
  have hsq : (@inner ℝ _ _ (euclidCol A j₁) (euclidCol A j₂)) ^ 2 ≤
      (‖euclidCol A j₁‖ * ‖euclidCol A j₂‖) ^ 2 := by
    rw [← sq_abs (@inner ℝ _ _ (euclidCol A j₁) (euclidCol A j₂))]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  have hinn : @inner ℝ _ _ (euclidCol A j₁) (euclidCol A j₂) =
      ∑ i : Fin m, (A i j₁ : ℝ) * (A i j₂ : ℝ) := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [euclidCol, mul_comm]
  rw [hinn, mul_pow, ← colEuclidNorm, ← colEuclidNorm, colEuclidNorm_sq, colEuclidNorm_sq] at hsq
  exact_mod_cast hsq

/-! ### 2. Real and Integral Gram--Hadamard Determinant and Minor Inequalities -/

/-- **Gram--Hadamard determinant inequality over $\mathbb{R}$**. -/
theorem det_sq_le_prod_sum_sq_real {r : ℕ} (B : Matrix (Fin r) (Fin r) ℝ) :
    B.det ^ 2 ≤ ∏ j : Fin r, ∑ i : Fin r, (B i j) ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin r) ℝ
  let v : Fin r → EuclideanSpace ℝ (Fin r) := fun j ↦ WithLp.toLp 2 fun i ↦ B i j
  have hdet : b.toBasis.det v = B.det := by
    rw [Module.Basis.det_apply]
    exact congrArg Matrix.det (Matrix.ext fun i j ↦ by
      rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        EuclideanSpace.basisFun_repr])
  have hgram : (Matrix.gram ℝ v).det = B.det ^ 2 := by
    simpa [hdet, Real.norm_eq_abs, sq_abs] using b.det_gram_eq_norm_det_sq v
  have hle : B.det ^ 2 ≤ ∏ j : Fin r, ‖v j‖ ^ 2 :=
    hgram.symm.trans_le (by simpa using Matrix.re_det_gram_le_prod_norm_sq (𝕜 := ℝ) v)
  refine hle.trans (le_of_eq (Finset.prod_congr rfl fun j _ ↦ ?_))
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [v, Real.norm_eq_abs, sq_abs]

/-- **Gram--Hadamard determinant inequality over $\mathbb{Z}$**. -/
theorem det_sq_le_prod_colSqNorm {r : ℕ} (B : Matrix (Fin r) (Fin r) ℤ) :
    B.det ^ 2 ≤ ∏ j : Fin r, colSqNorm B j := by
  let BR : Matrix (Fin r) (Fin r) ℝ := B.map (Int.castRingHom ℝ)
  have hreal := det_sq_le_prod_sum_sq_real BR
  have hdet : BR.det = (B.det : ℝ) := by
    simpa [BR] using (RingHom.map_det (Int.castRingHom ℝ) B).symm
  have hprod : (∏ j : Fin r, ∑ i : Fin r, (BR i j) ^ 2) =
      ((∏ j : Fin r, colSqNorm B j : ℤ) : ℝ) := by
    rw [Int.cast_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by simp [BR, colSqNorm]
  rw [hdet, hprod] at hreal
  exact_mod_cast hreal

/-- Clamped Gram--Hadamard inequality $(\det B)^2 \le \prod_j \max(1, \mathrm{colSqNorm}(B, j))$. -/
theorem det_sq_le_prod_max_one_colSqNorm {r : ℕ} (B : Matrix (Fin r) (Fin r) ℤ) :
    B.det ^ 2 ≤ ∏ j : Fin r, max 1 (colSqNorm B j) :=
  (det_sq_le_prod_colSqNorm B).trans
    (Finset.prod_le_prod₀ (fun j _ ↦ colSqNorm_nonneg B j) fun _ _ ↦ le_max_right 1 _)

/-- Euclidean-norm Hadamard bound $|(\det B : \mathbb{R})| \le \prod_j \|B_{\bullet, j}\|_2$. -/
theorem abs_det_le_prod_colEuclidNorm {r : ℕ} (B : Matrix (Fin r) (Fin r) ℤ) :
    |(B.det : ℝ)| ≤ ∏ j : Fin r, colEuclidNorm B j := by
  have hsq : |(B.det : ℝ)| ^ 2 ≤ (∏ j : Fin r, colEuclidNorm B j) ^ 2 := by
    rw [sq_abs, ← Finset.prod_pow]
    have hcast : ((B.det ^ 2 : ℤ) : ℝ) ≤ ((∏ j : Fin r, colSqNorm B j : ℤ) : ℝ) :=
      Int.cast_le.mpr (det_sq_le_prod_colSqNorm B)
    rw [Int.cast_pow, Int.cast_prod] at hcast
    exact hcast.trans (le_of_eq (Finset.prod_congr rfl fun j _ ↦ (colEuclidNorm_sq B j).symm))
  exact le_of_sq_le_sq hsq (Finset.prod_nonneg fun j _ ↦ colEuclidNorm_nonneg B j)

/-- Rectangular Hadamard minor inequality along any injective row selection `rowEmb`. -/
theorem submatrix_det_sq_le_prod_max_one_colSqNorm {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    {rowEmb : Fin r → Fin m} (hRow : Function.Injective rowEmb) (colEmb : Fin r → Fin n) :
    (A.submatrix rowEmb colEmb).det ^ 2 ≤ ∏ u : Fin r, max 1 (colSqNorm A (colEmb u)) :=
  (det_sq_le_prod_max_one_colSqNorm (A.submatrix rowEmb colEmb)).trans
    (Finset.prod_le_prod₀ (fun _ _ ↦ le_trans zero_le_one (le_max_left 1 _)) fun u _ ↦
      max_le_max_left 1 (colSqNorm_submatrix_le A hRow colEmb u))

/-- Uniform $r \times r$ minor determinant bound when $\mathrm{colSqNorm}(A, j) \le M^2$. -/
theorem submatrix_natAbs_det_le_max_one_pow {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    {rowEmb : Fin r → Fin m} (hRow : Function.Injective rowEmb) (colEmb : Fin r → Fin n)
    (M : ℕ) (hM : ∀ j : Fin n, colSqNorm A j ≤ (M : ℤ) ^ 2) :
    (A.submatrix rowEmb colEmb).det.natAbs ≤ (max 1 M) ^ r := by
  set B : ℕ := max 1 M
  have hcol : ∀ u : Fin r, max 1 (colSqNorm A (colEmb u)) ≤ (B : ℤ) ^ 2 := fun u ↦ by
    refine max_le ?_ ((hM (colEmb u)).trans ?_)
    · have h1z : (1 : ℤ) ≤ (B : ℤ) := Int.ofNat_le.mpr (le_max_left 1 M)
      nlinarith
    · exact pow_le_pow_left₀ (Nat.cast_nonneg M) (Int.ofNat_le.mpr (le_max_right 1 M)) 2
  have hdet_sq : (A.submatrix rowEmb colEmb).det ^ 2 ≤ ((B ^ r : ℕ) : ℤ) ^ 2 := by
    calc
      (A.submatrix rowEmb colEmb).det ^ 2 ≤ ∏ u : Fin r, max 1 (colSqNorm A (colEmb u)) :=
        submatrix_det_sq_le_prod_max_one_colSqNorm A hRow colEmb
      _ ≤ ∏ _ : Fin r, ((B : ℤ) ^ 2) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ le_trans zero_le_one (le_max_left 1 _)) fun u _ ↦ hcol u
      _ = ((B ^ r : ℕ) : ℤ) ^ 2 := by
        rw [Finset.prod_const, Finset.card_fin, Nat.cast_pow, pow_right_comm]
  have hz : (((A.submatrix rowEmb colEmb).det.natAbs : ℤ) ^ 2) ≤ ((B ^ r : ℕ) : ℤ) ^ 2 := by
    simpa [Int.natAbs_sq] using hdet_sq
  exact le_of_pow_le_pow_left₀ two_ne_zero (Nat.zero_le _) (by exact_mod_cast hz)

/-! ### 3. Finite-Rank Integral Cochain Steps and Torsion Cokernel Reduction -/

/-- A 2-step finite-rank free integral cochain complex segment with Euclidean column bound. -/
structure CochainComplexStep (nSrc nMid nTgt : ℕ) where
  /-- Incoming coboundary matrix $d^q$ of shape $n_{\mathrm{mid}} \times n_{\mathrm{src}}$. -/
  dPrev : Matrix (Fin nMid) (Fin nSrc) ℤ
  /-- Outgoing cocycle matrix $d^{q+1}$ of shape $n_{\mathrm{tgt}} \times n_{\mathrm{mid}}$. -/
  dNext : Matrix (Fin nTgt) (Fin nMid) ℤ
  /-- Prescribed upper bound $M_q \in \mathbb{N}$ on the Euclidean column lengths of `dPrev`. -/
  colBound : ℕ

/-- Default zero `CochainComplexStep` instance in this namespace. -/
scoped instance instInhabitedCochainComplexStep (nSrc nMid nTgt : ℕ) :
    Inhabited (CochainComplexStep nSrc nMid nTgt) := ⟨⟨0, 0, 1⟩⟩

/-- Extensionality for `CochainComplexStep`. -/
@[scoped ext] theorem CochainComplexStep_ext {nSrc nMid nTgt : ℕ}
    {C₁ C₂ : CochainComplexStep nSrc nMid nTgt} (hPrev : C₁.dPrev = C₂.dPrev)
    (hNext : C₁.dNext = C₂.dNext) (hBound : C₁.colBound = C₂.colBound) : C₁ = C₂ := by
  rcases C₁ with ⟨_, _, _⟩
  rcases C₂ with ⟨_, _, _⟩
  simp_all

/-- Predicate expressing $d^{q+1} d^q = 0$ and $\mathrm{colSqNorm}(d^q, j) \le M_q^2$. -/
def IsBoundedCochainStep {nSrc nMid nTgt : ℕ} (C : CochainComplexStep nSrc nMid nTgt) : Prop :=
  C.dNext * C.dPrev = 0 ∧ ∀ j : Fin nSrc, colSqNorm C.dPrev j ≤ (C.colBound : ℤ) ^ 2

/-- $\mathbb{Z}$-linear differential `(Fin n → ℤ) →ₗ[ℤ] (Fin m → ℤ)` of an integer matrix. -/
def coboundaryLinMap {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : (Fin n → ℤ) →ₗ[ℤ] (Fin m → ℤ) :=
  A.mulVecLin

/-- Evaluation of `coboundaryLinMap` agrees with `Matrix.mulVec`. -/
@[scoped simp] theorem coboundaryLinMap_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (x : Fin n → ℤ) : coboundaryLinMap A x = A.mulVec x := rfl

/-- Composition of `coboundaryLinMap`s vanishes if and only if the matrix product vanishes. -/
theorem comp_coboundaryLinMap_eq_zero_iff {nSrc nMid nTgt : ℕ}
    (dPrev : Matrix (Fin nMid) (Fin nSrc) ℤ) (dNext : Matrix (Fin nTgt) (Fin nMid) ℤ) :
    (coboundaryLinMap dNext).comp (coboundaryLinMap dPrev) = 0 ↔ dNext * dPrev = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [coboundaryLinMap, coboundaryLinMap, ← Matrix.mulVecLin_mul] at h
    ext i j
    have hi := congrFun (LinearMap.congr_fun h (Pi.single j 1)) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using hi
  · rw [coboundaryLinMap, coboundaryLinMap, ← Matrix.mulVecLin_mul, h, Matrix.mulVecLin_zero]

/-- Image submodule $B^{q+1} = \mathrm{im}(d^q) \subseteq \mathbb{Z}^m$ of a coboundary matrix. -/
def coboundarySubmodule {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Submodule ℤ (Fin m → ℤ) :=
  LinearMap.range (coboundaryLinMap A)

/-- Kernel submodule $Z^{q+1} = \ker(d^{q+1}) \subseteq \mathbb{Z}^m$ of a cocycle matrix. -/
def cocycleSubmodule {p m : ℕ} (B : Matrix (Fin p) (Fin m) ℤ) : Submodule ℤ (Fin m → ℤ) :=
  LinearMap.ker (coboundaryLinMap B)

/-- When $d^{q+1} d^q = 0$, every coboundary lies in the cocycle submodule. -/
theorem coboundarySubmodule_le_cocycleSubmodule {nSrc nMid nTgt : ℕ}
    {dPrev : Matrix (Fin nMid) (Fin nSrc) ℤ} {dNext : Matrix (Fin nTgt) (Fin nMid) ℤ}
    (hcomp : dNext * dPrev = 0) : coboundarySubmodule dPrev ≤ cocycleSubmodule dNext := by
  rintro _ ⟨x, rfl⟩
  rw [cocycleSubmodule, LinearMap.mem_ker, coboundaryLinMap_apply, coboundaryLinMap_apply,
    Matrix.mulVec_mulVec, hcomp, Matrix.zero_mulVec]

/-- Integral torsion submodule $H^{q+1}(C^\bullet)_{\mathrm{tors}}$. -/
def cohomologyTorsion {nSrc nMid nTgt : ℕ} (C : CochainComplexStep nSrc nMid nTgt) :
    Submodule ℤ (cocycleSubmodule C.dNext ⧸
      (coboundarySubmodule C.dPrev).comap (cocycleSubmodule C.dNext).subtype) :=
  Submodule.torsion ℤ _

/-- Integral $\ell$-primary torsion submodule $H^{q+1}(C^\bullet)[\ell^\infty]$. -/
def cohomologyPrimaryTorsion (l : ℕ) {nSrc nMid nTgt : ℕ}
    (C : CochainComplexStep nSrc nMid nTgt) :
    Submodule ℤ (cocycleSubmodule C.dNext ⧸
      (coboundarySubmodule C.dPrev).comap (cocycleSubmodule C.dNext).subtype) :=
  Submodule.torsion' ℤ _ (Submonoid.powers (l : ℤ))

/-- Torsion submodule $\mathrm{coker}(A)_{\mathrm{tors}}$ of $\mathbb{Z}^m / \mathrm{im}(A)$. -/
def cokernelTorsion {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    Submodule ℤ ((Fin m → ℤ) ⧸ coboundarySubmodule A) :=
  Submodule.torsion ℤ ((Fin m → ℤ) ⧸ coboundarySubmodule A)

/-- Canonical $\mathbb{Z}$-linear injection $H^{q+1}(C^\bullet) \to \mathrm{coker}(d^q)$. -/
def cohomologyToCokernelMap {nSrc nMid nTgt : ℕ} (C : CochainComplexStep nSrc nMid nTgt) :
    (cocycleSubmodule C.dNext ⧸
        (coboundarySubmodule C.dPrev).comap (cocycleSubmodule C.dNext).subtype) →ₗ[ℤ]
      ((Fin nMid → ℤ) ⧸ coboundarySubmodule C.dPrev) :=
  Submodule.mapQ ((coboundarySubmodule C.dPrev).comap (cocycleSubmodule C.dNext).subtype)
    (coboundarySubmodule C.dPrev) (cocycleSubmodule C.dNext).subtype (le_refl _)

/-- Domain-generic torsion cokernel reduction over any integral domain $R$. -/
private theorem nonempty_torsion_cokernel_equiv_domain {R : Type*} [CommRing R] [IsDomain R]
    {nSrc nMid nTgt : ℕ} {dPrev : Matrix (Fin nMid) (Fin nSrc) R}
    {dNext : Matrix (Fin nTgt) (Fin nMid) R} (hcomp : dNext * dPrev = 0) :
    Nonempty (Submodule.torsion R (LinearMap.ker dNext.mulVecLin ⧸
        (LinearMap.range dPrev.mulVecLin).comap (LinearMap.ker dNext.mulVecLin).subtype) ≃ₗ[R]
      Submodule.torsion R ((Fin nMid → R) ⧸ LinearMap.range dPrev.mulVecLin)) := by
  let mapIncl : (LinearMap.ker dNext.mulVecLin ⧸
      (LinearMap.range dPrev.mulVecLin).comap (LinearMap.ker dNext.mulVecLin).subtype) →ₗ[R]
      ((Fin nMid → R) ⧸ LinearMap.range dPrev.mulVecLin) :=
    Submodule.mapQ _ _ (LinearMap.ker dNext.mulVecLin).subtype (le_refl _)
  have hIncl_inj : Function.Injective mapIncl := fun a b hab ↦ by
    obtain ⟨za, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨zb, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    refine (Submodule.Quotient.eq _).mpr (show za.1 - zb.1 ∈ LinearMap.range dPrev.mulVecLin from
      (Submodule.Quotient.mk_eq_zero _).mp ?_)
    change mapIncl (Submodule.Quotient.mk za - Submodule.Quotient.mk zb) = 0
    rw [LinearMap.map_sub, hab, sub_self]
  refine ⟨LinearEquiv.ofBijective
    (mapIncl.restrict fun x hx ↦ by
      obtain ⟨c, hc⟩ := hx
      exact ⟨c, by simpa using congrArg mapIncl hc⟩)
    ⟨fun a b hab ↦ Subtype.ext (hIncl_inj (congrArg Subtype.val hab)), fun y ↦ by
      obtain ⟨yQuot, c, hc⟩ := y
      obtain ⟨yVec, rfl⟩ := Submodule.Quotient.mk_surjective _ yQuot
      obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).mp hc
      change dPrev.mulVecLin x = (c : R) • yVec at hx
      have hy_ker : yVec ∈ LinearMap.ker dNext.mulVecLin := by
        rw [LinearMap.mem_ker]
        have hmul : (c : R) • (dNext.mulVecLin yVec) = 0 := by
          rw [← LinearMap.map_smul, ← hx, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
            Matrix.mulVec_mulVec, hcomp, Matrix.zero_mulVec]
        ext i
        exact (mul_eq_zero.mp (congrFun hmul i)).resolve_left (nonZeroDivisors.ne_zero c.2)
      let z := Submodule.Quotient.mk (p := (LinearMap.range dPrev.mulVecLin).comap
        (LinearMap.ker dNext.mulVecLin).subtype) ⟨yVec, hy_ker⟩
      exact ⟨⟨z, ⟨c, hIncl_inj (by
        change mapIncl ((c : R) • z) = mapIncl 0
        rw [LinearMap.map_smul, LinearMap.map_zero]
        exact hc)⟩⟩, rfl⟩⟩⟩

/-- `cohomologyToCokernelMap C` is unconditionally injective. -/
theorem cohomologyToCokernelMap_injective {nSrc nMid nTgt : ℕ}
    (C : CochainComplexStep nSrc nMid nTgt) : Function.Injective (cohomologyToCokernelMap C) := by
  intro a b hab
  obtain ⟨za, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨zb, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  refine (Submodule.Quotient.eq _).mpr (show za.1 - zb.1 ∈ coboundarySubmodule C.dPrev from
    (Submodule.Quotient.mk_eq_zero _).mp ?_)
  change cohomologyToCokernelMap C (Submodule.Quotient.mk za - Submodule.Quotient.mk zb) = 0
  rw [LinearMap.map_sub, hab, sub_self]

/-- Existence of Soulé's torsion cokernel isomorphism. -/
theorem nonempty_cohomologyTorsionEquivCokernel {nSrc nMid nTgt : ℕ}
    (C : CochainComplexStep nSrc nMid nTgt) (hcomp : C.dNext * C.dPrev = 0) :
    Nonempty (cohomologyTorsion C ≃ₗ[ℤ] cokernelTorsion C.dPrev) :=
  nonempty_torsion_cokernel_equiv_domain (R := ℤ) hcomp

/-- **Soulé's torsion cokernel reduction**: $H^{q+1}(C^\bullet)_{\mathrm{tors}} \simeq_{\mathbb{Z}}
\mathrm{coker}(d^q)_{\mathrm{tors}}$. -/
noncomputable def cohomologyTorsionEquivCokernel {nSrc nMid nTgt : ℕ}
    (C : CochainComplexStep nSrc nMid nTgt) (hcomp : C.dNext * C.dPrev = 0) :
    cohomologyTorsion C ≃ₗ[ℤ] cokernelTorsion C.dPrev :=
  Classical.choice (nonempty_cohomologyTorsionEquivCokernel C hcomp)

/-- Bijectivity witness for `cohomologyTorsionEquivCokernel`. -/
theorem bijective_cohomologyTorsionEquivCokernel {nSrc nMid nTgt : ℕ}
    (C : CochainComplexStep nSrc nMid nTgt) (hcomp : C.dNext * C.dPrev = 0) :
    Function.Bijective (cohomologyTorsionEquivCokernel C hcomp) :=
  (cohomologyTorsionEquivCokernel C hcomp).bijective

/-! ### 4. Smith Normal Form Factorization, Nonsingular Minors, and Torsion Order Bounds -/

/-- Rectangular $m \times n$ integer Smith diagonal matrix with leading diagonal $d$. -/
def smithDiagMatrix (m n r : ℕ) (d : Fin r → ℕ) : Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun i j ↦ if hr : i.1 = j.1 ∧ i.1 < r then (d ⟨i.1, hr.2⟩ : ℤ) else 0

/-- Determinant of the leading $r \times r$ square `smithDiagMatrix` equals $\prod_k d_k$. -/
theorem natAbs_det_smithDiagMatrix_self {r : ℕ} (d : Fin r → ℕ) :
    (smithDiagMatrix r r r d).det.natAbs = ∏ k : Fin r, d k := by
  have hdiag : smithDiagMatrix r r r d = Matrix.diagonal (fun k : Fin r ↦ (d k : ℤ)) := by
    ext i j
    simp only [smithDiagMatrix, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      rw [dite_eq_left ⟨rfl, i.2⟩, ite_eq_left rfl]
    · have hval : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
      rw [dite_eq_right (fun h ↦ hval h.1), ite_eq_right hij]
  rw [hdiag, Matrix.det_diagonal, ← Nat.cast_prod, Int.natAbs_natCast]

/-- Explicit integral Smith normal form factorization of `step.dPrev`. -/
structure SmithFactorization (nSrc nMid nTgt r : ℕ) where
  /-- Underlying bounded-norm integral cochain complex step. -/
  step : CochainComplexStep nSrc nMid nTgt
  /-- Left unimodular row basis change $U \in \mathrm{M}_{n_{\mathrm{mid}}}(\mathbb{Z})$. -/
  leftUnimod : Matrix (Fin nMid) (Fin nMid) ℤ
  /-- Integral two-sided inverse $U^{-1} \in \mathrm{M}_{n_{\mathrm{mid}}}(\mathbb{Z})$. -/
  leftInv : Matrix (Fin nMid) (Fin nMid) ℤ
  /-- Right unimodular column basis change $V \in \mathrm{M}_{n_{\mathrm{src}}}(\mathbb{Z})$. -/
  rightUnimod : Matrix (Fin nSrc) (Fin nSrc) ℤ
  /-- Integral two-sided inverse $V^{-1} \in \mathrm{M}_{n_{\mathrm{src}}}(\mathbb{Z})$. -/
  rightInv : Matrix (Fin nSrc) (Fin nSrc) ℤ
  /-- Nonzero Smith diagonal entries / elementary divisors $d_0, \dots, d_{r-1} \in \mathbb{N}$. -/
  invFactors : Fin r → ℕ

/-- Extensionality for `SmithFactorization`. -/
@[scoped ext] theorem SmithFactorization_ext {nSrc nMid nTgt r : ℕ}
    {S₁ S₂ : SmithFactorization nSrc nMid nTgt r} (hStep : S₁.step = S₂.step)
    (hLU : S₁.leftUnimod = S₂.leftUnimod) (hLI : S₁.leftInv = S₂.leftInv)
    (hRU : S₁.rightUnimod = S₂.rightUnimod) (hRI : S₁.rightInv = S₂.rightInv)
    (hInv : S₁.invFactors = S₂.invFactors) : S₁ = S₂ := by
  rcases S₁ with ⟨_, _, _, _, _, _⟩
  rcases S₂ with ⟨_, _, _, _, _, _⟩
  simp_all

/-- Predicate asserting $U d^q V = \Delta(d_0, \dots, d_{r-1})$ with $d_k \ge 1$. -/
def IsSmithFactorization {nSrc nMid nTgt r : ℕ} (S : SmithFactorization nSrc nMid nTgt r) : Prop :=
  IsBoundedCochainStep S.step ∧ r ≤ nMid ∧ r ≤ nSrc ∧
    S.leftUnimod * S.leftInv = 1 ∧ S.leftInv * S.leftUnimod = 1 ∧
    S.rightUnimod * S.rightInv = 1 ∧ S.rightInv * S.rightUnimod = 1 ∧
    S.leftUnimod * S.step.dPrev * S.rightUnimod = smithDiagMatrix nMid nSrc r S.invFactors ∧
    ∀ k : Fin r, 1 ≤ S.invFactors k

/-- Product $\prod_{k=0}^{r-1} d_k \in \mathbb{N}$ of the nonzero Smith invariant factors. -/
def torsionOrder {nSrc nMid nTgt r : ℕ} (S : SmithFactorization nSrc nMid nTgt r) : ℕ :=
  ∏ k : Fin r, S.invFactors k

/-- For any valid `SmithFactorization`, `torsionOrder S` is strictly positive. -/
theorem torsionOrder_pos {nSrc nMid nTgt r : ℕ}
    {S : SmithFactorization nSrc nMid nTgt r} (hS : IsSmithFactorization S) :
    0 < torsionOrder S := Finset.prod_pos fun k _ ↦ hS.2.2.2.2.2.2.2.2 k

/-- **Minor divisibility theorem**: `torsionOrder S` divides $|\det(d^q_{\iota, \kappa})|$. -/
theorem torsionOrder_dvd_submatrix_natAbs_det {nSrc nMid nTgt r : ℕ}
    {S : SmithFactorization nSrc nMid nTgt r} (hS : IsSmithFactorization S)
    (rowEmb : Fin r → Fin nMid) (colEmb : Fin r → Fin nSrc) :
    torsionOrder S ∣ (S.step.dPrev.submatrix rowEmb colEmb).det.natAbs := by
  obtain ⟨_, _, _, _, hLI, hRU, _, hSmith, _⟩ := hS
  let EL : Matrix (Fin nMid) (Fin r) ℤ := Matrix.of fun i k ↦ if i.1 = k.1 then 1 else 0
  let ER : Matrix (Fin r) (Fin nSrc) ℤ := Matrix.of fun k j ↦ if k.1 = j.1 then 1 else 0
  let D : Matrix (Fin r) (Fin r) ℤ := Matrix.diagonal fun k ↦ (S.invFactors k : ℤ)
  have hSD : smithDiagMatrix nMid nSrc r S.invFactors = EL * D * ER := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [EL, ER, D, Matrix.mul_diagonal, smithDiagMatrix, Matrix.of_apply]
    by_cases hr : i.1 = j.1 ∧ i.1 < r
    · rw [dite_eq_left hr, Finset.sum_eq_single ⟨i.1, hr.2⟩]
      · simp [hr.1]
      · exact fun k _ hk ↦ by simp [ite_eq_right (fun h : i.1 = k.1 ↦ hk (Fin.ext h.symm))]
      · exact fun hk₀ ↦ absurd (Finset.mem_univ _) hk₀
    · rw [dite_eq_right hr]
      refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
      by_cases hki : i.1 = k.1
      · simp [ite_eq_right (fun h : k.1 = j.1 ↦ hr ⟨hki.trans h, hki ▸ k.2⟩)]
      · simp [ite_eq_right hki]
  let P : Matrix (Fin nMid) (Fin r) ℤ := S.leftInv * EL
  let Q : Matrix (Fin r) (Fin nSrc) ℤ := ER * S.rightInv
  have hPDQ : S.step.dPrev = P * D * Q := by
    calc
      S.step.dPrev = (S.leftInv * S.leftUnimod) * S.step.dPrev * (S.rightUnimod * S.rightInv) := by
        rw [hLI, hRU, Matrix.one_mul, Matrix.mul_one]
      _ = S.leftInv * (S.leftUnimod * S.step.dPrev * S.rightUnimod) * S.rightInv := by
        simp only [Matrix.mul_assoc]
      _ = P * D * Q := by simp only [hSmith, hSD, P, Q, Matrix.mul_assoc]
  have hsub : S.step.dPrev.submatrix rowEmb colEmb =
      (P.submatrix rowEmb id) * D * (Q.submatrix id colEmb) :=
    Matrix.ext fun a b ↦ by simp only [hPDQ, Matrix.submatrix_apply, Matrix.mul_apply, id_eq]
  have hdet_dvd : D.det ∣ (S.step.dPrev.submatrix rowEmb colEmb).det := by
    rw [hsub, Matrix.det_mul, Matrix.det_mul]
    exact ⟨(P.submatrix rowEmb id).det * (Q.submatrix id colEmb).det, by ring⟩
  rw [show torsionOrder S = D.det.natAbs by
    rw [Matrix.det_diagonal, torsionOrder, ← Nat.cast_prod, Int.natAbs_natCast]]
  exact Int.natAbs_dvd_natAbs.mpr hdet_dvd

/-- Helper over $\mathbb{Q}$: extract $r$ linearly independent columns from $M$ when $\det(M P) \neq
0$. -/
private theorem exists_nonsingular_col_submatrix_rat {r n : ℕ}
    (M : Matrix (Fin r) (Fin n) ℚ) (P : Matrix (Fin n) (Fin r) ℚ) (hdet : (M * P).det ≠ 0) :
    ∃ colEmb : Fin r → Fin n, Function.Injective colEmb ∧ (M.submatrix id colEmb).det ≠ 0 := by
  classical
  have hspan_eq : Submodule.span ℚ (Set.range M.col) = LinearMap.range M.mulVecLin := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨j, rfl⟩
      exact ⟨Pi.single j 1, funext fun i ↦ by
        simp [Matrix.mulVec, dotProduct, Matrix.col, Pi.single_apply]⟩
    · rintro _ ⟨v, rfl⟩
      rw [Matrix.mulVecLin_apply, show M.mulVec v = ∑ j : Fin n, v j • M.col j from
        funext fun i ↦ by simp [Matrix.mulVec, dotProduct, Matrix.col, mul_comm]]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hspan : Module.finrank ℚ (Submodule.span ℚ (Set.range M.col)) = r := by
    rw [hspan_eq]
    refine le_antisymm (by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range M.mulVecLin)) ?_
    have hle : LinearMap.range (M * P).mulVecLin ≤ LinearMap.range M.mulVecLin := by
      rintro _ ⟨u, rfl⟩
      exact ⟨P.mulVec u, by simp [Matrix.mulVec_mulVec]⟩
    have hker : LinearMap.ker (M * P).mulVecLin = ⊥ :=
      (Submodule.eq_bot_iff _).mpr fun u hu ↦ Matrix.eq_zero_of_mulVec_eq_zero hdet hu
    have hfr := LinearMap.finrank_range_add_finrank_ker (M * P).mulVecLin
    rw [hker, finrank_bot, add_zero, Module.finrank_fin_fun] at hfr
    have hmono := Submodule.finrank_mono hle
    omega
  obtain ⟨I, hI_sub, hI_span, hI_ind⟩ := exists_linearIndependent ℚ (Set.range M.col)
  let instFinI : Fintype I := ((Set.finite_range M.col).subset hI_sub).fintype
  have hcard : Fintype.card I = r := by
    have h1 := finrank_span_eq_card (R := ℚ) hI_ind
    rw [show Submodule.span ℚ (Set.range ((↑) : I → Fin r → ℚ)) =
      Submodule.span ℚ (Set.range M.col) by simpa [Subtype.range_coe] using hI_span, hspan] at h1
    exact h1.symm
  let e : Fin r ≃ I := (Fintype.equivFinOfCardEq hcard).symm
  choose colEmb hcol using fun a : Fin r ↦ hI_sub (e a).2
  have hli : LinearIndependent ℚ ((M.submatrix id colEmb).col) := by
    rw [show (M.submatrix id colEmb).col = ((↑) : I → Fin r → ℚ) ∘ e from funext hcol]
    exact hI_ind.comp e e.injective
  refine ⟨colEmb, Function.Injective.of_comp (f := M.col) hli.injective, ?_⟩
  let N := M.submatrix id colEmb
  have hkerN : LinearMap.ker N.mulVecLin = ⊥ := (Submodule.eq_bot_iff _).mpr fun v hv ↦ funext
    (Fintype.linearIndependent_iff.mp hli v (funext fun i ↦ by
      simpa [N, Matrix.mulVec, dotProduct, Matrix.col, mul_comm] using congrFun hv i))
  have htopN : LinearMap.range N.mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq (by
    have hfr := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
    rw [hkerN, finrank_bot, add_zero] at hfr
    exact hfr)
  choose Wcol hWcol using fun j : Fin r ↦
    (show Pi.single j (1 : ℚ) ∈ LinearMap.range N.mulVecLin from htopN ▸ Submodule.mem_top)
  let X : Matrix (Fin r) (Fin r) ℚ := Matrix.of fun k j ↦ Wcol j k
  exact Matrix.det_ne_zero_of_right_inverse (show N * X = 1 from Matrix.ext fun i j ↦ by
    simpa [X, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply,
      eq_comm] using congrFun (hWcol j) i)

/-- **Automatic nonsingular minor existence** for every valid `SmithFactorization` of rank $r$. -/
theorem exists_nonsingular_minor_of_smith {nSrc nMid nTgt r : ℕ}
    {S : SmithFactorization nSrc nMid nTgt r} (hS : IsSmithFactorization S) :
    ∃ (rowEmb : Fin r → Fin nMid) (colEmb : Fin r → Fin nSrc),
      Function.Injective rowEmb ∧ Function.Injective colEmb ∧
        (S.step.dPrev.submatrix rowEmb colEmb).det ≠ 0 := by
  obtain ⟨_, hrm, hrn, _, _, _, _, hSmith, hd_pos⟩ := hS
  let AQ : Matrix (Fin nMid) (Fin nSrc) ℚ := S.step.dPrev.map (Int.castRingHom ℚ)
  let Usub : Matrix (Fin r) (Fin nMid) ℚ :=
    (S.leftUnimod.map (Int.castRingHom ℚ)).submatrix (Fin.castLE hrm) id
  let Vsub : Matrix (Fin nSrc) (Fin r) ℚ :=
    (S.rightUnimod.map (Int.castRingHom ℚ)).submatrix id (Fin.castLE hrn)
  let B : Matrix (Fin nMid) (Fin r) ℚ := AQ * Vsub
  have hUB : Usub * B = Matrix.diagonal (fun i : Fin r ↦ (S.invFactors i : ℚ)) := by
    have hUDV : S.leftUnimod.map (Int.castRingHom ℚ) * AQ *
        S.rightUnimod.map (Int.castRingHom ℚ) =
        (smithDiagMatrix nMid nSrc r S.invFactors).map (Int.castRingHom ℚ) := by
      simpa only [AQ, Matrix.map_mul] using congrArg (Matrix.map · (Int.castRingHom ℚ)) hSmith
    have hmul : Usub * B = (S.leftUnimod.map (Int.castRingHom ℚ) * AQ *
        S.rightUnimod.map (Int.castRingHom ℚ)).submatrix (Fin.castLE hrm) (Fin.castLE hrn) := by
      ext i k
      simp [Usub, B, Vsub, Matrix.mul_assoc, Matrix.mul_apply, Matrix.submatrix_apply]
    rw [hmul, hUDV]
    ext i k
    simp only [smithDiagMatrix, Matrix.submatrix_apply, Matrix.map_apply, Matrix.of_apply,
      Matrix.diagonal_apply]
    by_cases hik : i = k
    · subst hik
      rw [dite_eq_left ⟨rfl, i.2⟩, ite_eq_left rfl]
      simp
    · have hval : (Fin.castLE hrm i).1 ≠ (Fin.castLE hrn k).1 := fun h ↦ hik (Fin.ext h)
      rw [dite_eq_right (fun h ↦ hval h.1), ite_eq_right hik]
      simp
  have hUBt_det : (B.transpose * Usub.transpose).det ≠ 0 := by
    rw [← Matrix.transpose_mul, Matrix.det_transpose, hUB, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hd_pos i))
  obtain ⟨rowEmb, hrow_inj, hBt_det⟩ :=
    exists_nonsingular_col_submatrix_rat B.transpose Usub.transpose hUBt_det
  have hBsub_det : (AQ.submatrix rowEmb id * Vsub).det ≠ 0 := by
    rw [show AQ.submatrix rowEmb id * Vsub = B.submatrix rowEmb id from
      Matrix.ext fun a b ↦ by simp [B, Matrix.mul_apply], ← Matrix.det_transpose]
    exact hBt_det
  obtain ⟨colEmb, hcol_inj, hQ_det⟩ :=
    exists_nonsingular_col_submatrix_rat (AQ.submatrix rowEmb id) Vsub hBsub_det
  refine ⟨rowEmb, colEmb, hrow_inj, hcol_inj, fun hZ ↦ hQ_det ?_⟩
  simpa [AQ, hZ] using
    (RingHom.map_det_submatrix (Int.castRingHom ℚ) S.step.dPrev rowEmb colEmb).symm

/-- **Soulé's invariant-factor product bounds** in rank $r$ and cochain rank $n_{\mathrm{src}}$. -/
theorem torsionOrder_le_max_one_pow {nSrc nMid nTgt r : ℕ}
    {S : SmithFactorization nSrc nMid nTgt r} (hS : IsSmithFactorization S) :
    torsionOrder S ≤ (max 1 S.step.colBound) ^ r ∧
      torsionOrder S ≤ (max 1 S.step.colBound) ^ nSrc := by
  obtain ⟨rowEmb, colEmb, hRow, _, hdet_ne⟩ := exists_nonsingular_minor_of_smith hS
  have hr : torsionOrder S ≤ (max 1 S.step.colBound) ^ r :=
    (Nat.le_of_dvd (Int.natAbs_pos.mpr hdet_ne)
      (torsionOrder_dvd_submatrix_natAbs_det hS rowEmb colEmb)).trans
      (submatrix_natAbs_det_le_max_one_pow S.step.dPrev hRow colEmb S.step.colBound hS.1.2)
  exact ⟨hr, hr.trans (Nat.pow_le_pow_right (Nat.le_max_left 1 S.step.colBound) hS.2.2.1)⟩

/-- Characterization of the image of `smithDiagMatrix` over any commutative ring $R$. -/
private theorem mem_range_smithDiagMatrix_iff {R : Type*} [CommRing R] {m n r : ℕ}
    (hrm : r ≤ m) (hrn : r ≤ n) (d : Fin r → ℕ) (y : Fin m → R) :
    y ∈ LinearMap.range ((smithDiagMatrix m n r d).map (Int.castRingHom R)).mulVecLin ↔
      (∀ k : Fin r, ((d k : R) ∣ y (Fin.castLE hrm k))) ∧ ∀ i : Fin m, r ≤ i.1 → y i = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    refine ⟨fun k ↦ ⟨x (Fin.castLE hrn k), ?_⟩, fun i hi ↦ ?_⟩
    · rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        Finset.sum_eq_single (Fin.castLE hrn k)]
      · simp only [smithDiagMatrix, Matrix.map_apply, Matrix.of_apply]
        rw [dite_eq_left ⟨rfl, k.2⟩]
        simp
      · intro j _ hjk
        have hval : (Fin.castLE hrm k).1 ≠ j.1 := fun h ↦ hjk (Fin.ext h.symm)
        simp only [smithDiagMatrix, Matrix.map_apply, Matrix.of_apply]
        rw [dite_eq_right (fun h ↦ hval h.1)]
        simp
      · exact fun hk ↦ absurd (Finset.mem_univ _) hk
    · rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [smithDiagMatrix, Matrix.map_apply, Matrix.of_apply]
      rw [dite_eq_right (fun h ↦ not_lt.mpr hi h.2)]
      simp
  · rintro ⟨hdvd, htail⟩
    choose q hq using hdvd
    refine ⟨fun j ↦ if hj : j.1 < r then q ⟨j.1, hj⟩ else 0, funext fun i ↦ ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    by_cases hi : i.1 < r
    · let k₀ : Fin r := ⟨i.1, hi⟩
      rw [Finset.sum_eq_single (Fin.castLE hrn k₀)]
      · have hq₀ : y i = (d k₀ : R) * q k₀ := hq k₀
        have hj₀ : (Fin.castLE hrn k₀).1 < r := k₀.2
        simp only [smithDiagMatrix, Matrix.map_apply, Matrix.of_apply]
        rw [dite_eq_left ⟨(rfl : i.1 = k₀.1), hi⟩, dite_eq_left hj₀]
        simpa [k₀] using hq₀.symm
      · intro j _ hj
        have hval : i.1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
        simp only [smithDiagMatrix, Matrix.map_apply, Matrix.of_apply]
        rw [dite_eq_right (fun h ↦ hval h.1)]
        simp
      · exact fun hk ↦ absurd (Finset.mem_univ _) hk
    · rw [htail i (not_lt.mp hi)]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [smithDiagMatrix, Matrix.map_apply, Matrix.of_apply]
      rw [dite_eq_right (fun h ↦ hi h.2)]
      simp

/-- Domain-generic decomposition of torsion in $\mathrm{coker}(\Delta_R)$ into cyclic `ZMod`
factors over an integral domain $R$ of characteristic zero. -/
private theorem nonempty_cohomology_torsion_zmod_domain {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {nSrc nMid nTgt r : ℕ} (S : SmithFactorization nSrc nMid nTgt r)
    (hS : IsSmithFactorization S) (q : Fin r → ℕ) (hq : ∀ k : Fin r, 0 < q k)
    (φ : ∀ k : Fin r, R →+ ZMod (q k))
    (hker_iff : ∀ (k : Fin r) (w : R), (S.invFactors k : R) ∣ w ↔ φ k w = 0)
    (hnat : ∀ (k : Fin r) (a : ℕ), φ k (a : R) = (a : ZMod (q k))) :
    let dP := S.step.dPrev.map (Int.castRingHom R)
    let dN := S.step.dNext.map (Int.castRingHom R)
    Nonempty (Submodule.torsion R (LinearMap.ker dN.mulVecLin ⧸
        (LinearMap.range dP.mulVecLin).comap (LinearMap.ker dN.mulVecLin).subtype) ≃+
      ∀ k : Fin r, ZMod (q k)) := by
  intro dP dN
  let hrm := hS.2.1
  let hrn := hS.2.2.1
  let hd := hS.2.2.2.2.2.2.2.2
  let Δ := (smithDiagMatrix nMid nSrc r S.invFactors).map (Int.castRingHom R)
  have hcompR : dN * dP = 0 := by
    rw [← Matrix.map_mul, hS.1.1, Matrix.map_zero _ (map_zero _)]
  obtain ⟨e1⟩ := nonempty_torsion_cokernel_equiv_domain hcompR
  let U := S.leftUnimod.map (Int.castRingHom R)
  let Ui := S.leftInv.map (Int.castRingHom R)
  let V := S.rightUnimod.map (Int.castRingHom R)
  let Vi := S.rightInv.map (Int.castRingHom R)
  have hU : U * Ui = 1 := by
    rw [← Matrix.map_mul, hS.2.2.2.1, Matrix.map_one _ (map_zero _) (map_one _)]
  have hUi : Ui * U = 1 := by
    rw [← Matrix.map_mul, hS.2.2.2.2.1, Matrix.map_one _ (map_zero _) (map_one _)]
  have hV : V * Vi = 1 := by
    rw [← Matrix.map_mul, hS.2.2.2.2.2.1, Matrix.map_one _ (map_zero _) (map_one _)]
  have hUAV : U * dP * V = Δ := by simp only [U, dP, V, Δ, ← Matrix.map_mul, hS.2.2.2.2.2.2.2.1]
  have hfwd : LinearMap.range dP.mulVecLin ≤ (LinearMap.range Δ.mulVecLin).comap U.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    refine ⟨Vi.mulVec x, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
    rw [← hUAV, Matrix.mul_assoc _ V Vi, hV, Matrix.mul_one]
  have hbwd : LinearMap.range Δ.mulVecLin ≤ (LinearMap.range dP.mulVecLin).comap Ui.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    refine ⟨V.mulVec x, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
    rw [← hUAV, ← Matrix.mul_assoc Ui (U * dP) V, ← Matrix.mul_assoc Ui U dP, hUi, Matrix.one_mul]
  let eU : ((Fin nMid → R) ⧸ LinearMap.range dP.mulVecLin) ≃ₗ[R]
      ((Fin nMid → R) ⧸ LinearMap.range Δ.mulVecLin) :=
    LinearEquiv.ofLinearMap (Submodule.mapQ _ _ U.mulVecLin hfwd)
      (Submodule.mapQ _ _ Ui.mulVecLin hbwd)
      (by
        ext x
        change Submodule.Quotient.mk (U.mulVec (Ui.mulVec _)) = _
        rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
        rfl)
      (by
        ext x
        change Submodule.Quotient.mk (Ui.mulVec (U.mulVec _)) = _
        rw [Matrix.mulVec_mulVec, hUi, Matrix.one_mulVec]
        rfl)
  let e2 : Submodule.torsion R _ ≃ₗ[R] Submodule.torsion R _ :=
    LinearEquiv.ofBijective
      (eU.toLinearMap.restrict fun x hx ↦ by
        obtain ⟨c, hc⟩ := hx
        exact ⟨c, (eU.map_smul (c : R) x).symm.trans ((congrArg eU hc).trans eU.map_zero)⟩)
      ⟨fun a b hab ↦ Subtype.ext (eU.injective (congrArg Subtype.val hab)),
       fun y ↦ ⟨⟨eU.symm y.1, by
          obtain ⟨c, hc⟩ := y.2
          exact ⟨c, (eU.symm.map_smul (c : R) y.1).symm.trans
            ((congrArg eU.symm hc).trans eU.symm.map_zero)⟩⟩,
        Subtype.ext (eU.apply_symm_apply y.1)⟩⟩
  have htors_iff : ∀ y : Fin nMid → R,
      (Submodule.Quotient.mk y : (Fin nMid → R) ⧸ LinearMap.range Δ.mulVecLin) ∈
        Submodule.torsion R _ ↔ ∀ i : Fin nMid, r ≤ i.1 → y i = 0 := fun y ↦ by
    refine ⟨fun ⟨c, hc⟩ i hi ↦ ?_, fun htail ↦ ?_⟩
    · have hci := (mem_range_smithDiagMatrix_iff hrm hrn S.invFactors ((c : R) • y)).mp
        ((Submodule.Quotient.mk_eq_zero _).mp hc) |>.2 i hi
      exact (mul_eq_zero.mp hci).resolve_left (nonZeroDivisors.ne_zero c.2)
    · let D : ℕ := ∏ k : Fin r, S.invFactors k
      have hD_ne : (D : R) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_pos fun k _ ↦ hd k).ne'
      refine ⟨⟨(D : R), mem_nonZeroDivisors_of_ne_zero hD_ne⟩,
        (Submodule.Quotient.mk_eq_zero _).mpr ((mem_range_smithDiagMatrix_iff hrm hrn
          S.invFactors _).mpr ⟨fun k ↦ ?_, fun i hi ↦ ?_⟩)⟩
      · obtain ⟨u, hu⟩ := Finset.dvd_prod_of_mem S.invFactors (Finset.mem_univ k)
        refine ⟨(u : R) * y (Fin.castLE hrm k), ?_⟩
        change (D : R) * y (Fin.castLE hrm k) = (S.invFactors k : R) * _
        rw [show D = S.invFactors k * u from hu, Nat.cast_mul, mul_assoc]
      · change (D : R) * y i = 0
        rw [htail i hi, mul_zero]
  let proj : (Fin nMid → R) →+ ∀ k : Fin r, ZMod (q k) :=
    { toFun := fun y k ↦ φ k (y (Fin.castLE hrm k))
      map_zero' := funext fun k ↦ (φ k).map_zero
      map_add' := fun a b ↦ funext fun k ↦ (φ k).map_add _ _ }
  have hker : (LinearMap.range Δ.mulVecLin).toAddSubgroup ≤ proj.ker := fun y hy ↦
    funext fun k ↦ (hker_iff k _).mp
      ((mem_range_smithDiagMatrix_iff hrm hrn S.invFactors y).mp hy |>.1 k)
  let qHom : ((Fin nMid → R) ⧸ LinearMap.range Δ.mulVecLin) →+ ∀ k : Fin r, ZMod (q k) :=
    QuotientAddGroup.lift (LinearMap.range Δ.mulVecLin).toAddSubgroup proj hker
  refine ⟨(e1.trans e2).toAddEquiv.trans (AddEquiv.ofBijective
    (qHom.comp (Submodule.torsion R
      ((Fin nMid → R) ⧸ LinearMap.range Δ.mulVecLin)).subtype.toAddMonoidHom) ⟨?_, ?_⟩)⟩
  · rintro ⟨qa, ha⟩ ⟨qb, hb⟩ hab
    obtain ⟨ya, rfl⟩ := Submodule.Quotient.mk_surjective _ qa
    obtain ⟨yb, rfl⟩ := Submodule.Quotient.mk_surjective _ qb
    have htail := (htors_iff (ya - yb)).mp (Submodule.sub_mem _ ha hb)
    have hzero : qHom (Submodule.Quotient.mk (ya - yb)) = 0 :=
      (qHom.map_sub (Submodule.Quotient.mk ya) (Submodule.Quotient.mk yb)).trans
        (sub_eq_zero.mpr hab)
    exact Subtype.ext ((Submodule.Quotient.eq _).mpr ((mem_range_smithDiagMatrix_iff hrm hrn
      S.invFactors (ya - yb)).mpr ⟨fun k ↦ (hker_iff k _).mpr (congrFun hzero k), htail⟩))
  · intro z
    let y : Fin nMid → R := fun i ↦ if hi : i.1 < r then ((z ⟨i.1, hi⟩).val : R) else 0
    have hy_t := (htors_iff y).mpr fun i hi ↦ by simp [y, not_lt.mpr hi]
    refine ⟨⟨Submodule.Quotient.mk y, hy_t⟩, funext fun k ↦ ?_⟩
    have hqk : NeZero (q k) := ⟨(hq k).ne'⟩
    have hk_lt : (Fin.castLE hrm k).1 < r := k.2
    change φ k (if hi : (Fin.castLE hrm k).1 < r then ((z ⟨_, hi⟩).val : R) else 0) = z k
    rw [dite_eq_left hk_lt, show (⟨(Fin.castLE hrm k).1, hk_lt⟩ : Fin r) = k from rfl,
      hnat k (z k).val, ZMod.natCast_zmod_val]

/-- Existence of the elementary-divisor isomorphism for integral cohomology torsion. -/
theorem nonempty_cohomologyTorsionEquivZMod {nSrc nMid nTgt r : ℕ}
    (S : SmithFactorization nSrc nMid nTgt r) (hS : IsSmithFactorization S) :
    Nonempty (cohomologyTorsion S.step ≃+ ∀ k : Fin r, ZMod (S.invFactors k)) :=
  nonempty_cohomology_torsion_zmod_domain (R := ℤ) S hS S.invFactors
    hS.2.2.2.2.2.2.2.2 (fun k ↦ Int.castAddHom (ZMod (S.invFactors k)))
    (fun k w ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd w (S.invFactors k)).symm)
    (fun _ a ↦ Int.cast_natCast a)

/-- **Elementary-divisor decomposition of integral cohomology torsion**. -/
noncomputable def cohomologyTorsionEquivZMod {nSrc nMid nTgt r : ℕ}
    (S : SmithFactorization nSrc nMid nTgt r) (hS : IsSmithFactorization S) :
    cohomologyTorsion S.step ≃+ ∀ k : Fin r, ZMod (S.invFactors k) :=
  Classical.choice (nonempty_cohomologyTorsionEquivZMod S hS)

/-- Bijectivity witness for `cohomologyTorsionEquivZMod`. -/
theorem bijective_cohomologyTorsionEquivZMod {nSrc nMid nTgt r : ℕ}
    (S : SmithFactorization nSrc nMid nTgt r) (hS : IsSmithFactorization S) :
    Function.Bijective (cohomologyTorsionEquivZMod S hS) :=
  (cohomologyTorsionEquivZMod S hS).bijective

/-- Exact finite cardinalities and Soulé bound for integral cohomology and cokernel torsion. -/
theorem card_cohomologyTorsion_bounds {nSrc nMid nTgt r : ℕ}
    {S : SmithFactorization nSrc nMid nTgt r} (hS : IsSmithFactorization S) :
    Nat.card (cohomologyTorsion S.step) = torsionOrder S ∧
      Nat.card (cokernelTorsion S.step.dPrev) = torsionOrder S ∧
      Nat.card (cohomologyTorsion S.step) ≤ (max 1 S.step.colBound) ^ nSrc := by
  have hc : Nat.card (cohomologyTorsion S.step) = torsionOrder S := by
    rw [Nat.card_congr (cohomologyTorsionEquivZMod S hS).toEquiv, Nat.card_pi, torsionOrder]
    exact Finset.prod_congr rfl fun k _ ↦ Nat.card_zmod (S.invFactors k)
  have hck : Nat.card (cokernelTorsion S.step.dPrev) = torsionOrder S := by
    rw [← Nat.card_congr (cohomologyTorsionEquivCokernel S.step hS.1.1).toEquiv, hc]
  exact ⟨hc, hck, hc ▸ (torsionOrder_le_max_one_pow hS).2⟩

/-! ### 5. Universal-Coefficient $\mathbb{Z}_\ell$-Torsion Identification and Soulé's Bounds -/

/-- Base change $A \otimes_{\mathbb{Z}} \mathbb{Z}_\ell$ of an integer differential matrix. -/
noncomputable def padicDiff (l : ℕ) [Fact (Nat.Prime l)] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℤ_[l] := A.map (Int.castRingHom ℤ_[l])

/-- Coboundary $\mathbb{Z}_\ell$-submodule $\mathrm{im}(d^q \otimes \mathbb{Z}_\ell)$. -/
noncomputable def padicCoboundarySubmodule (l : ℕ) [Fact (Nat.Prime l)] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) : Submodule ℤ_[l] (Fin m → ℤ_[l]) :=
  LinearMap.range (padicDiff l A).mulVecLin

/-- Cocycle $\mathbb{Z}_\ell$-submodule $\ker(d^{q+1} \otimes \mathbb{Z}_\ell)$. -/
noncomputable def padicCocycleSubmodule (l : ℕ) [Fact (Nat.Prime l)] {p m : ℕ}
    (B : Matrix (Fin p) (Fin m) ℤ) : Submodule ℤ_[l] (Fin m → ℤ_[l]) :=
  LinearMap.ker (padicDiff l B).mulVecLin

/-- $\mathbb{Z}_\ell$-torsion submodule of base-changed cochain cohomology. -/
noncomputable def padicCohomologyTorsion (l : ℕ) [Fact (Nat.Prime l)] {nSrc nMid nTgt : ℕ}
    (C : CochainComplexStep nSrc nMid nTgt) :
    Submodule ℤ_[l] (padicCocycleSubmodule l C.dNext ⧸
      (padicCoboundarySubmodule l C.dPrev).comap (padicCocycleSubmodule l C.dNext).subtype) :=
  Submodule.torsion ℤ_[l] _

/-- Base change to $\mathbb{Z}_\ell$ preserves the cochain relation $d^{q+1} d^q = 0$. -/
theorem padicDiff_mul_eq_zero {l : ℕ} [Fact (Nat.Prime l)] {nSrc nMid nTgt : ℕ}
    {dPrev : Matrix (Fin nMid) (Fin nSrc) ℤ} {dNext : Matrix (Fin nTgt) (Fin nMid) ℤ}
    (hcomp : dNext * dPrev = 0) : padicDiff l dNext * padicDiff l dPrev = 0 := by
  rw [padicDiff, padicDiff, ← Matrix.map_mul, hcomp, Matrix.map_zero _ (map_zero _)]

/-- When $d^{q+1} d^q = 0$, every $\ell$-adic coboundary is an $\ell$-adic cocycle. -/
theorem padicCoboundary_le_padicCocycle (l : ℕ) [Fact (Nat.Prime l)]
    {nSrc nMid nTgt : ℕ} {dPrev : Matrix (Fin nMid) (Fin nSrc) ℤ}
    {dNext : Matrix (Fin nTgt) (Fin nMid) ℤ} (hcomp : dNext * dPrev = 0) :
    padicCoboundarySubmodule l dPrev ≤ padicCocycleSubmodule l dNext := by
  rintro _ ⟨x, rfl⟩
  rw [padicCocycleSubmodule, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
    Matrix.mulVec_mulVec, padicDiff_mul_eq_zero hcomp, Matrix.zero_mulVec]

/-- Existence of $(H^{q+1}(C^\bullet \otimes_{\mathbb{Z}} \mathbb{Z}_\ell))_{\mathrm{tors}}
\simeq_+ \prod_k \mathbb{Z} / \ell^{v_\ell(d_k)} \mathbb{Z}$. -/
theorem nonempty_padicCohomologyTorsionEquivZMod (l : ℕ) [Fact (Nat.Prime l)]
    {nSrc nMid nTgt r : ℕ} (S : SmithFactorization nSrc nMid nTgt r)
    (hS : IsSmithFactorization S) :
    Nonempty (padicCohomologyTorsion l S.step ≃+
      ∀ k : Fin r, ZMod (l ^ padicValNat l (S.invFactors k))) := by
  have hp : Nat.Prime l := Fact.out
  have hdvd_iff : ∀ (k : Fin r) (w : ℤ_[l]), (S.invFactors k : ℤ_[l]) ∣ w ↔
      PadicInt.toZModPow (padicValNat l (S.invFactors k)) w = 0 := fun k w ↦ by
    let d := S.invFactors k
    have hd : 1 ≤ d := hS.2.2.2.2.2.2.2.2 k
    let m := d.divMaxPow l
    let v := padicValNat l d
    have hfac : m * l ^ v = d := Nat.divMaxPow_mul_pow_padicValNat l d
    have hm_unit : IsUnit (m : ℤ_[l]) := by
      rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
      exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_divMaxPow hp.one_lt (Nat.ne_of_gt hd))
    obtain ⟨u, hu⟩ := hm_unit
    have hd_cast : (d : ℤ_[l]) = (u : ℤ_[l]) * (l : ℤ_[l]) ^ v := by
      rw [hu, ← hfac, Nat.cast_mul, Nat.cast_pow]
    have h1 : (d : ℤ_[l]) ∣ w ↔ (l : ℤ_[l]) ^ v ∣ w := by
      rw [hd_cast]
      refine ⟨fun ⟨z, hz⟩ ↦ ⟨(u : ℤ_[l]) * z, ?_⟩, fun ⟨z, hz⟩ ↦ ⟨u.inv * z, ?_⟩⟩
      · rw [hz]
        ring
      · calc
          w = (l : ℤ_[l]) ^ v * z := hz
          _ = ((u : ℤ_[l]) * u.inv) * ((l : ℤ_[l]) ^ v * z) := by rw [u.val_inv, one_mul]
          _ = (u : ℤ_[l]) * (l : ℤ_[l]) ^ v * (u.inv * z) := by ring
    rw [h1, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  exact nonempty_cohomology_torsion_zmod_domain (R := ℤ_[l]) S hS
    (fun k ↦ l ^ padicValNat l (S.invFactors k)) (fun _ ↦ Nat.pow_pos hp.pos)
    (fun k ↦ (PadicInt.toZModPow (padicValNat l (S.invFactors k))).toAddMonoidHom)
    hdvd_iff (fun k a ↦ map_natCast (PadicInt.toZModPow (padicValNat l (S.invFactors k))) a)

/-- $\mathbb{Z}_\ell$-torsion decomposition into cyclic $\ell$-power `ZMod` factors. -/
noncomputable def padicCohomologyTorsionEquivZMod (l : ℕ) [Fact (Nat.Prime l)]
    {nSrc nMid nTgt r : ℕ} (S : SmithFactorization nSrc nMid nTgt r) (hS : IsSmithFactorization S) :
    padicCohomologyTorsion l S.step ≃+ ∀ k : Fin r, ZMod (l ^ padicValNat l (S.invFactors k)) :=
  Classical.choice (nonempty_padicCohomologyTorsionEquivZMod l S hS)

/-- Bijectivity witness for `padicCohomologyTorsionEquivZMod`. -/
theorem bijective_padicCohomologyTorsionEquivZMod (l : ℕ) [Fact (Nat.Prime l)]
    {nSrc nMid nTgt r : ℕ} (S : SmithFactorization nSrc nMid nTgt r) (hS : IsSmithFactorization S) :
    Function.Bijective (padicCohomologyTorsionEquivZMod l S hS) :=
  (padicCohomologyTorsionEquivZMod l S hS).bijective

/-- In `ZMod d` ($d \ge 1$), $\ell$-power annihilation reduces to $\ell^{v_\ell(d)}$. -/
private theorem zmod_pow_prime_smul_eq_zero_iff {l d : ℕ} [Fact (Nat.Prime l)]
    (hd : 1 ≤ d) (x : ZMod d) :
    (∃ e : ℕ, ((l : ℤ) ^ e) • x = 0) ↔ (l ^ padicValNat l d) • x = 0 := by
  have hp : Nat.Prime l := Fact.out
  refine ⟨fun ⟨e, he⟩ ↦ ?_, fun h ↦ ⟨padicValNat l d, by
    rw [← Nat.cast_pow, natCast_zsmul]
    exact h⟩⟩
  let m := d.divMaxPow l
  let q := l ^ padicValNat l d
  have hfac : m * q = d := Nat.divMaxPow_mul_pow_padicValNat l d
  have hcop : m.Coprime (l ^ e) := ((hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_divMaxPow hp.one_lt (Nat.ne_of_gt hd))).pow_left e).symm
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  rw [zsmul_eq_mul, Int.cast_pow, Int.cast_natCast, ← Nat.cast_pow, ← Int.cast_natCast (l ^ e),
    ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd] at he
  rw [nsmul_eq_mul, ← Int.cast_natCast q, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hm_dvd_prod : (m : ℤ) ∣ ((l ^ e : ℕ) : ℤ) * z :=
    dvd_trans ⟨(q : ℤ), by exact_mod_cast hfac.symm⟩ he
  obtain ⟨t, rfl⟩ := Int.dvd_of_dvd_mul_right_of_gcd_one hm_dvd_prod hcop
  refine ⟨t, ?_⟩
  rw [← hfac, Nat.cast_mul]
  ring

/-- Existence of $H^{q+1}(C^\bullet)[\ell^\infty] \simeq_+ \prod_k \mathrm{ZMod}(\ell^{v_\ell})$. -/
theorem nonempty_cohomologyPrimaryTorsionEquivZMod (l : ℕ) [Fact (Nat.Prime l)]
    {nSrc nMid nTgt r : ℕ} (S : SmithFactorization nSrc nMid nTgt r) (hS : IsSmithFactorization S) :
    Nonempty (cohomologyPrimaryTorsion l S.step ≃+
      ∀ k : Fin r, ZMod (l ^ padicValNat l (S.invFactors k))) := by
  have hp : Nat.Prime l := Fact.out
  let hd := hS.2.2.2.2.2.2.2.2
  have hzmod : ∀ k : Fin r, Nonempty
      (Submodule.torsion' ℤ (ZMod (S.invFactors k)) (Submonoid.powers (l : ℤ)) ≃+
        ZMod (l ^ padicValNat l (S.invFactors k))) := fun k ↦ by
    let d := S.invFactors k
    let q := l ^ padicValNat l d
    let m := d.divMaxPow l
    have hqm : q * m = d := (mul_comm q m).trans (Nat.divMaxPow_mul_pow_padicValNat l d)
    have hq_ne : NeZero q := ⟨(Nat.pow_pos hp.pos).ne'⟩
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by
      have h0 : 0 = S.invFactors k := by simpa [d, hm0] using hqm
      exact absurd h0 (Nat.ne_of_gt (hd k)).symm
    have hm_ne : NeZero m := ⟨hm_pos.ne'⟩
    let castEquiv := (ZMod.ringEquivCongr hqm.symm).toAddEquiv
    have hmem_iff : ∀ x : ZMod d,
        x ∈ Submodule.torsion' ℤ (ZMod d) (Submonoid.powers (l : ℤ)) ↔
          castEquiv x ∈ AddSubgroup.torsionBy (ZMod (q * m)) (q : ℤ) := fun x ↦ by
      have hpow : x ∈ Submodule.torsion' ℤ (ZMod d) (Submonoid.powers (l : ℤ)) ↔
          ∃ e : ℕ, ((l : ℤ) ^ e) • x = 0 :=
        ⟨fun ⟨⟨_, ⟨e, rfl⟩⟩, hx⟩ ↦ ⟨e, hx⟩, fun ⟨e, hx⟩ ↦ ⟨⟨(l : ℤ) ^ e, ⟨e, rfl⟩⟩, hx⟩⟩
      rw [hpow, zmod_pow_prime_smul_eq_zero_iff (hd k) x, AddSubgroup.torsionBy.nsmul_iff]
      exact ⟨fun hx ↦ (castEquiv.toAddMonoidHom.map_nsmul q x).symm.trans
          ((congrArg castEquiv hx).trans castEquiv.map_zero),
        fun hx ↦ castEquiv.injective ((castEquiv.toAddMonoidHom.map_nsmul q x).trans
          (hx.trans castEquiv.map_zero.symm))⟩
    exact ⟨AddEquiv.trans
      { toFun := fun x ↦ ⟨castEquiv x.1, (hmem_iff x.1).mp x.2⟩
        invFun := fun y ↦ ⟨castEquiv.symm y.1,
          (hmem_iff (castEquiv.symm y.1)).mpr (by simp [castEquiv.apply_symm_apply, y.2])⟩
        left_inv := fun x ↦ Subtype.ext (castEquiv.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (castEquiv.apply_symm_apply y.1)
        map_add' := fun a b ↦ Subtype.ext (map_add castEquiv a.1 b.1) }
      (TauCeti.zmodTorsionByEquiv q m).symm⟩
  let eTors := cohomologyTorsionEquivZMod S hS
  have hsub : cohomologyPrimaryTorsion l S.step ≤ cohomologyTorsion S.step := by
    rintro x ⟨⟨_, ⟨e, rfl⟩⟩, hx⟩
    exact ⟨⟨(l : ℤ) ^ e, mem_nonZeroDivisors_of_ne_zero
      (pow_ne_zero e (Nat.cast_ne_zero.mpr hp.ne_zero))⟩, hx⟩
  have hcoord : ∀ z : ∀ k : Fin r, ZMod (S.invFactors k),
      (∃ e : ℕ, ((l : ℤ) ^ e) • z = 0) ↔
        ∀ k : Fin r, z k ∈ Submodule.torsion' ℤ (ZMod (S.invFactors k))
          (Submonoid.powers (l : ℤ)) := fun z ↦ by
    refine ⟨fun ⟨e, he⟩ k ↦ ⟨⟨(l : ℤ) ^ e, ⟨e, rfl⟩⟩, congrFun he k⟩, fun hall ↦ ?_⟩
    let eSum : ℕ := ∑ k : Fin r, padicValNat l (S.invFactors k)
    refine ⟨eSum, funext fun k ↦ ?_⟩
    obtain ⟨⟨_, ⟨e, rfl⟩⟩, hk⟩ := hall k
    have hk0 := (zmod_pow_prime_smul_eq_zero_iff (hd k) (z k)).mp ⟨e, hk⟩
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le
      (Finset.single_le_sum (f := fun i ↦ padicValNat l (S.invFactors i))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k))
    change ((l : ℤ) ^ eSum) • (z k) = 0
    rw [← Nat.cast_pow, show eSum = padicValNat l (S.invFactors k) + t from ht,
      add_comm, pow_add, natCast_zsmul, mul_smul, hk0, smul_zero]
  let toProd : cohomologyPrimaryTorsion l S.step →+
      ∀ k : Fin r, Submodule.torsion' ℤ (ZMod (S.invFactors k)) (Submonoid.powers (l : ℤ)) :=
    { toFun := fun x k ↦ by
        let xt : cohomologyTorsion S.step := ⟨x.1, hsub x.2⟩
        refine ⟨eTors xt k, ?_⟩
        obtain ⟨⟨_, ⟨e, rfl⟩⟩, hx⟩ := x.2
        have hz : ((l : ℤ) ^ e) • eTors xt = 0 :=
          (eTors.toAddMonoidHom.map_zsmul ((l : ℤ) ^ e) xt).symm.trans
            ((congrArg eTors (Subtype.ext hx)).trans eTors.map_zero)
        exact (hcoord (eTors xt)).mp ⟨e, hz⟩ k
      map_zero' := funext fun k ↦ Subtype.ext (congrFun eTors.map_zero k)
      map_add' := fun a b ↦ funext fun k ↦ Subtype.ext
        (congrFun (eTors.map_add ⟨a.1, hsub a.2⟩ ⟨b.1, hsub b.2⟩) k) }
  have hbij : Function.Bijective toProd := ⟨fun a b hab ↦ by
    have hab_t : (⟨a.1, hsub a.2⟩ : cohomologyTorsion S.step) = ⟨b.1, hsub b.2⟩ :=
      eTors.injective (funext fun k ↦ congrArg Subtype.val (congrFun hab k))
    exact Subtype.ext (congrArg (fun u : cohomologyTorsion S.step ↦ u.1) hab_t), fun w ↦ by
    let z : ∀ k : Fin r, ZMod (S.invFactors k) := fun k ↦ (w k).1
    obtain ⟨e, he⟩ := (hcoord z).mpr fun k ↦ (w k).2
    let xt : cohomologyTorsion S.step := eTors.symm z
    have hxt : ((l : ℤ) ^ e) • xt = 0 :=
      (eTors.symm.toAddMonoidHom.map_zsmul ((l : ℤ) ^ e) z).symm.trans
        ((congrArg eTors.symm he).trans eTors.symm.map_zero)
    exact ⟨⟨xt.1, ⟨⟨(l : ℤ) ^ e, ⟨e, rfl⟩⟩, congrArg Subtype.val hxt⟩⟩,
      funext fun k ↦ Subtype.ext (congrFun (eTors.apply_symm_apply z) k)⟩⟩
  exact ⟨(AddEquiv.ofBijective toProd hbij).trans
    (AddEquiv.piCongrRight fun k ↦ Classical.choice (hzmod k))⟩

/-- Decomposition of $H^{q+1}(C^\bullet)[\ell^\infty]$ into cyclic $\ell$-power `ZMod` factors. -/
noncomputable def cohomologyPrimaryTorsionEquivZMod (l : ℕ) [Fact (Nat.Prime l)]
    {nSrc nMid nTgt r : ℕ} (S : SmithFactorization nSrc nMid nTgt r) (hS : IsSmithFactorization S) :
    cohomologyPrimaryTorsion l S.step ≃+ ∀ k : Fin r, ZMod (l ^ padicValNat l (S.invFactors k)) :=
  Classical.choice (nonempty_cohomologyPrimaryTorsionEquivZMod l S hS)

/-- **Integral universal-coefficient $\mathbb{Z}_\ell$-torsion identification**. -/
noncomputable def padicCohomologyTorsionEquivPrimary (l : ℕ) [Fact (Nat.Prime l)]
    {nSrc nMid nTgt r : ℕ} (S : SmithFactorization nSrc nMid nTgt r) (hS : IsSmithFactorization S) :
    padicCohomologyTorsion l S.step ≃+ cohomologyPrimaryTorsion l S.step :=
  (padicCohomologyTorsionEquivZMod l S hS).trans (cohomologyPrimaryTorsionEquivZMod l S hS).symm

/-- Bijectivity witness for `padicCohomologyTorsionEquivPrimary` and primary decomposition. -/
theorem bijective_padicTorsionEquivPrimary (l : ℕ) [Fact (Nat.Prime l)]
    {nSrc nMid nTgt r : ℕ} (S : SmithFactorization nSrc nMid nTgt r) (hS : IsSmithFactorization S) :
    Function.Bijective (padicCohomologyTorsionEquivPrimary l S hS) ∧
      Function.Bijective (cohomologyPrimaryTorsionEquivZMod l S hS) :=
  ⟨(padicCohomologyTorsionEquivPrimary l S hS).bijective,
    (cohomologyPrimaryTorsionEquivZMod l S hS).bijective⟩

/-- Prime-adic valuation of a finite product of positive natural numbers is additive. -/
theorem padicValNat_prod_of_pos (l : ℕ) [Fact (Nat.Prime l)] {r : ℕ}
    (d : Fin r → ℕ) (hd : ∀ k : Fin r, 0 < d k) :
    padicValNat l (∏ k : Fin r, d k) = ∑ k : Fin r, padicValNat l (d k) := by
  have hp : Nat.Prime l := Fact.out
  refine Finset.cons_induction (by simp [Nat.padicValNat_def]) (fun a t _ ih ↦ ?_) Finset.univ
  rw [Finset.prod_cons, Finset.sum_cons, ← ih]
  have ha_pos : 0 < d a := hd a
  have ht_pos : 0 < ∏ k ∈ t, d k := Finset.prod_pos fun k _ ↦ hd k
  have hfa := (Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, ha_pos⟩).emultiplicity_eq_multiplicity
  have hft := (Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, ht_pos⟩).emultiplicity_eq_multiplicity
  have hfm := (Nat.finiteMultiplicity_iff.mpr
    ⟨hp.ne_one, Nat.mul_pos ha_pos ht_pos⟩).emultiplicity_eq_multiplicity
  have hem := hp.emultiplicity_mul (m := d a) (n := ∏ k ∈ t, d k)
  rw [hfm, hfa, hft, ← ENat.natCast_add, ENat.natCast_inj] at hem
  simpa only [Nat.padicValNat_def] using hem

/-- Exact finite cardinalities of integral $\ell$-primary and $\mathbb{Z}_\ell$-cochain torsion. -/
theorem card_padic_and_primary_torsion (l : ℕ) [Fact (Nat.Prime l)]
    {nSrc nMid nTgt r : ℕ} {S : SmithFactorization nSrc nMid nTgt r}
    (hS : IsSmithFactorization S) :
    Nat.card (cohomologyPrimaryTorsion l S.step) = l ^ padicValNat l (torsionOrder S) ∧
      Nat.card (padicCohomologyTorsion l S.step) = l ^ padicValNat l (torsionOrder S) := by
  have hp_card : Nat.card (cohomologyPrimaryTorsion l S.step) =
      l ^ padicValNat l (torsionOrder S) := by
    rw [Nat.card_congr (cohomologyPrimaryTorsionEquivZMod l S hS).toEquiv, Nat.card_pi]
    have hcards : (∏ k : Fin r, Nat.card (ZMod (l ^ padicValNat l (S.invFactors k)))) =
        ∏ k : Fin r, l ^ padicValNat l (S.invFactors k) :=
      Finset.prod_congr rfl fun _ _ ↦ Nat.card_zmod _
    rw [hcards, Finset.prod_pow_eq_pow_sum, torsionOrder,
      padicValNat_prod_of_pos l S.invFactors hS.2.2.2.2.2.2.2.2]
  refine ⟨hp_card, ?_⟩
  rw [Nat.card_congr (padicCohomologyTorsionEquivPrimary l S hS).toEquiv, hp_card]

/-- Multiplicative prime-power bound $\ell^{v_\ell(\mathrm{cardTors})} \le \mathrm{cardTors}$. -/
theorem pow_padicValNat_le_of_pos (l cardTors : ℕ) [Fact (Nat.Prime l)] (hcard : 0 < cardTors) :
    l ^ padicValNat l cardTors ≤ cardTors := by
  rw [Nat.padicValNat_def]
  exact Nat.le_of_dvd hcard ((Nat.finiteMultiplicity_iff.mpr
    ⟨(Fact.out : Nat.Prime l).ne_one, hcard⟩).pow_dvd_iff_le_multiplicity.mpr le_rfl)

/-- Multiplicative prime-power torsion bound on `torsionOrder S`. -/
theorem pow_padicValNat_torsionOrder_le (l : ℕ) [Fact (Nat.Prime l)]
    {nSrc nMid nTgt r : ℕ} {S : SmithFactorization nSrc nMid nTgt r}
    (hS : IsSmithFactorization S) :
    l ^ padicValNat l (torsionOrder S) ≤ torsionOrder S ∧
      l ^ padicValNat l (torsionOrder S) ≤ (max 1 S.step.colBound) ^ nSrc := by
  have h1 := pow_padicValNat_le_of_pos l (torsionOrder S) (torsionOrder_pos hS)
  exact ⟨h1, h1.trans (torsionOrder_le_max_one_pow hS).2⟩

/-- Strict positivity of `Real.log (l : ℝ)` for every prime $\ell$. -/
private theorem log_prime_pos (l : ℕ) [Fact (Nat.Prime l)] : 0 < Real.log (l : ℝ) :=
  Real.log_pos (Nat.one_lt_cast.mpr (Fact.out : Nat.Prime l).one_lt)

/-- **Soulé's logarithmic $\ell$-adic valuation bound (cardinality interface)**. -/
theorem padicValNat_le_soule_log_bound (l cardTors nq Mq : ℕ) [Fact (Nat.Prime l)]
    (hcard : 0 < cardTors) (hle : cardTors ≤ (max 1 Mq) ^ nq) :
    (padicValNat l cardTors : ℝ) ≤
      ((nq : ℝ) / Real.log (l : ℝ)) * Real.log (max (1 : ℝ) (Mq : ℝ)) := by
  have hmul : (padicValNat l cardTors : ℝ) * Real.log (l : ℝ) ≤
      (nq : ℝ) * Real.log (max (1 : ℝ) (Mq : ℝ)) := by
    calc
      (padicValNat l cardTors : ℝ) * Real.log (l : ℝ) ≤ Real.log (cardTors : ℝ) :=
        TauCeti.padicValNat_mul_log_le_log l cardTors
      _ ≤ Real.log (((max 1 Mq) ^ nq : ℕ) : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hcard) (Nat.cast_le.mpr hle)
      _ = (nq : ℝ) * Real.log (max (1 : ℝ) (Mq : ℝ)) := by
        have hmax_cast : ((max 1 Mq : ℕ) : ℝ) = max (1 : ℝ) (Mq : ℝ) := by
          push_cast
          rfl
        rw [Nat.cast_pow, hmax_cast, Real.log_pow]
  rw [div_mul_eq_mul_div, le_div_iff₀ (log_prime_pos l)]
  exact hmul

/-- **Soulé's logarithmic $\ell$-adic valuation bound on integral cochain torsion**. -/
theorem padicValNat_torsionOrder_le_soule_log (l : ℕ) [Fact (Nat.Prime l)]
    {nSrc nMid nTgt r : ℕ} {S : SmithFactorization nSrc nMid nTgt r}
    (hS : IsSmithFactorization S) :
    (padicValNat l (torsionOrder S) : ℝ) ≤
      ((nSrc : ℝ) / Real.log (l : ℝ)) * Real.log (max (1 : ℝ) (S.step.colBound : ℝ)) :=
  padicValNat_le_soule_log_bound l (torsionOrder S) nSrc S.step.colBound
    (torsionOrder_pos hS) (torsionOrder_le_max_one_pow hS).2

/-- Uniform $\ell$-exponent annihilation at $e_\ell = v_\ell(\mathrm{torsionOrder}(S))$. -/
theorem pow_padicValNat_smul_primaryTorsion_zero (l : ℕ) [Fact (Nat.Prime l)]
    {nSrc nMid nTgt r : ℕ} {S : SmithFactorization nSrc nMid nTgt r}
    (hS : IsSmithFactorization S) (x : cohomologyPrimaryTorsion l S.step) :
    (l ^ padicValNat l (torsionOrder S)) • x = 0 := by
  let eEquiv := cohomologyPrimaryTorsionEquivZMod l S hS
  apply eEquiv.injective
  change eEquiv.toAddMonoidHom ((l ^ padicValNat l (torsionOrder S)) • x) = eEquiv 0
  rw [eEquiv.toAddMonoidHom.map_nsmul, eEquiv.map_zero]
  ext k
  have hle : padicValNat l (S.invFactors k) ≤ padicValNat l (torsionOrder S) := by
    rw [torsionOrder, padicValNat_prod_of_pos l S.invFactors hS.2.2.2.2.2.2.2.2]
    exact Finset.single_le_sum (f := fun i ↦ padicValNat l (S.invFactors i))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hle
  change (l ^ padicValNat l (torsionOrder S)) • (eEquiv x k) = 0
  rw [ht, add_comm, pow_add, mul_smul]
  have hkill : (l ^ padicValNat l (S.invFactors k)) • (eEquiv x k) = 0 := by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rw [hkill, smul_zero]

/-- Uniform $\ell^e$-annihilation on both $H^{q+1}(C^\bullet)[\ell^\infty]$ and
$(H^{q+1}(C^\bullet \otimes_{\mathbb{Z}} \mathbb{Z}_\ell))_{\mathrm{tors}}$ when $v_\ell \le e$. -/
theorem pow_smul_torsion_zero_of_real_le (l : ℕ) [Fact (Nat.Prime l)]
    {nSrc nMid nTgt r : ℕ} {S : SmithFactorization nSrc nMid nTgt r}
    (hS : IsSmithFactorization S) {e : ℕ}
    (he : (padicValNat l (torsionOrder S) : ℝ) ≤ (e : ℝ))
    (x : cohomologyPrimaryTorsion l S.step) (y : padicCohomologyTorsion l S.step) :
    (l ^ e) • x = 0 ∧ (l ^ e) • y = 0 := by
  have hprim : ∀ z : cohomologyPrimaryTorsion l S.step, (l ^ e) • z = 0 := fun z ↦ by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.cast_le.mp he)
    rw [add_comm, pow_add, mul_smul, pow_padicValNat_smul_primaryTorsion_zero l hS z, smul_zero]
  refine ⟨hprim x, ?_⟩
  let eEquiv := padicCohomologyTorsionEquivPrimary l S hS
  apply eEquiv.injective
  change eEquiv.toAddMonoidHom ((l ^ e) • y) = eEquiv 0
  rw [eEquiv.toAddMonoidHom.map_nsmul, eEquiv.map_zero]
  exact hprim (eEquiv y)

/-- **Prime-threshold valuation vanishing (cardinality interface)**. -/
theorem padicValNat_zero_and_coprime_of_pow_lt (l cardTors nq Mq : ℕ) [Fact (Nat.Prime l)]
    (hcard : 0 < cardTors) (hle : cardTors ≤ (max 1 Mq) ^ nq) (hlt : (max 1 Mq) ^ nq < l) :
    padicValNat l cardTors = 0 ∧ Nat.Coprime l cardTors := by
  have hp : Nat.Prime l := Fact.out
  have hndvd : ¬(l ∣ cardTors) := fun hdvd ↦ by
    have hle_l : l ≤ cardTors := Nat.le_of_dvd hcard hdvd
    omega
  exact ⟨congrArg Prod.fst (Nat.maxPowDvdDiv_of_not_dvd hndvd), hp.coprime_iff_not_dvd.mpr hndvd⟩

/-- **Prime-threshold torsion vanishing on integral cochain cohomology**. -/
theorem padicValNat_torsionOrder_eq_zero_of_gt (l : ℕ) [Fact (Nat.Prime l)]
    {nSrc nMid nTgt r : ℕ} {S : SmithFactorization nSrc nMid nTgt r}
    (hS : IsSmithFactorization S) (hlt : (max 1 S.step.colBound) ^ nSrc < l) :
    padicValNat l (torsionOrder S) = 0 ∧ Nat.Coprime l (torsionOrder S) ∧
      Nat.card (padicCohomologyTorsion l S.step) = 1 := by
  obtain ⟨hv, hcop⟩ := padicValNat_zero_and_coprime_of_pow_lt l (torsionOrder S)
    nSrc S.step.colBound (torsionOrder_pos hS) (torsionOrder_le_max_one_pow hS).2 hlt
  refine ⟨hv, hcop, ?_⟩
  rw [(card_padic_and_primary_torsion l hS).2, hv, pow_zero]

/-! ### 6. Non-Degenerate Ground Realizations and Field-Complete Verification -/

/-- Ground realization 1 (`CochainComplexStep 2 3 2`) with invariant factors $(2, 6)$. -/
def twoSixStep : CochainComplexStep 2 3 2 :=
  ⟨Matrix.of ![![2, 2], ![0, 6], ![2, 8]], Matrix.of ![![1, 1, -1], ![-2, -2, 2]], 11⟩

/-- Ground realization 1 (`SmithFactorization 2 3 2 2`) with invariant factors $(2, 6)$. -/
def twoSixSmith : SmithFactorization 2 3 2 2 :=
  ⟨twoSixStep, Matrix.of ![![1, 0, 0], ![0, 1, 0], ![-1, -1, 1]],
    Matrix.of ![![1, 0, 0], ![0, 1, 0], ![1, 1, 1]],
    Matrix.of ![![1, -1], ![0, 1]], Matrix.of ![![1, 1], ![0, 1]], ![2, 6]⟩

/-- Ground verification that `twoSixStep` and `twoSixSmith` satisfy their structural predicates. -/
theorem isSmithFactorization_twoSixSmith :
    IsBoundedCochainStep twoSixStep ∧ IsSmithFactorization twoSixSmith :=
  have hB : IsBoundedCochainStep twoSixStep := ⟨by decide, by decide⟩
  ⟨hB, hB, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Ground evaluation of torsion order $12$ and $p$-adic valuations $v_2 = 2, v_3 = 1, v_5 = 0$. -/
theorem twoSixSmith_torsion_and_valuations :
    torsionOrder twoSixSmith = 12 ∧ padicValNat 2 (torsionOrder twoSixSmith) = 2 ∧
      padicValNat 3 (torsionOrder twoSixSmith) = 1 ∧
      padicValNat 5 (torsionOrder twoSixSmith) = 0 := by
  have hord : torsionOrder twoSixSmith = 12 := by
    simp [torsionOrder, twoSixSmith, Fin.prod_univ_two]
  refine ⟨hord, ?_, ?_, ?_⟩
  · rw [hord]
    exact congrArg Prod.fst (Nat.maxPowDvdDiv_of_pow_mul_eq (by decide)
      (show 2 ^ 2 * 3 = 12 from rfl) (by decide))
  · rw [hord]
    exact congrArg Prod.fst (Nat.maxPowDvdDiv_of_pow_mul_eq (by decide)
      (show 3 ^ 1 * 4 = 12 from rfl) (by decide))
  · rw [hord]
    exact congrArg Prod.fst (Nat.maxPowDvdDiv_of_not_dvd (by decide))

/-- Ground verification exercising every field of `twoSixStep` and `twoSixSmith`. -/
theorem twoSixSmith_fields_and_padic_card :
    twoSixStep.dPrev 2 1 = 8 ∧ twoSixStep.dNext 0 2 = -1 ∧
      twoSixSmith.leftUnimod.det * twoSixSmith.rightUnimod.det = 1 ∧
      @Nat.card (@padicCohomologyTorsion 2 ⟨by decide⟩ 2 3 2 twoSixStep) = 4 := by
  have hcard := (@card_padic_and_primary_torsion 2 ⟨by decide⟩
    2 3 2 2 twoSixSmith isSmithFactorization_twoSixSmith.2).2
  rw [twoSixSmith_torsion_and_valuations.2.1] at hcard
  exact ⟨rfl, rfl, by decide, hcard⟩

/-- Ground realization 2 (`CochainComplexStep 3 3 2`) with invariant factors $(2, 2)$. -/
def skewThreeStep : CochainComplexStep 3 3 2 :=
  ⟨Matrix.of ![![2, 0, 2], ![0, 2, 2], ![2, 2, 4]], Matrix.of ![![1, 1, -1], ![-1, -1, 1]], 5⟩

/-- Ground realization 2 (`SmithFactorization 3 3 2 2`) with rank $2$ and divisors $(2, 2)$. -/
def skewThreeSmith : SmithFactorization 3 3 2 2 :=
  ⟨skewThreeStep, Matrix.of ![![1, 0, 0], ![0, 1, 0], ![-1, -1, 1]],
    Matrix.of ![![1, 0, 0], ![0, 1, 0], ![1, 1, 1]],
    Matrix.of ![![1, 0, -1], ![0, 1, -1], ![0, 0, 1]],
    Matrix.of ![![1, 0, 1], ![0, 1, 1], ![0, 0, 1]], ![2, 2]⟩

/-- Ground verification that `skewThreeStep` and `skewThreeSmith` are valid. -/
theorem isSmithFactorization_skewThreeSmith :
    IsBoundedCochainStep skewThreeStep ∧ IsSmithFactorization skewThreeSmith :=
  have hB : IsBoundedCochainStep skewThreeStep := ⟨by decide, by decide⟩
  ⟨hB, hB, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Ground evaluation of torsion order $4$, $v_2(4) = 2$, and struct fields on `skewThreeSmith`. -/
theorem skewThreeSmith_fields_and_torsion :
    torsionOrder skewThreeSmith = 4 ∧ padicValNat 2 (torsionOrder skewThreeSmith) = 2 ∧
      skewThreeSmith.leftInv 2 0 + skewThreeSmith.rightInv 0 2 = 2 ∧
      Nat.card (cohomologyTorsion skewThreeStep) = 4 := by
  have hord : torsionOrder skewThreeSmith = 4 := by
    simp [torsionOrder, skewThreeSmith, Fin.prod_univ_two]
  have hcard := (card_cohomologyTorsion_bounds isSmithFactorization_skewThreeSmith.2).1
  rw [hord] at hcard
  refine ⟨hord, ?_, rfl, hcard⟩
  rw [hord]
  exact congrArg Prod.fst (Nat.maxPowDvdDiv_of_pow_mul_eq (by decide)
    (show 2 ^ 2 * 1 = 4 from rfl) (by decide))

/-- General existence producer for `CochainComplexStep` across arbitrary dimensions. -/
theorem exists_bounded_cochainComplexStep (nSrc nMid nTgt M : ℕ) :
    ∃ C : CochainComplexStep nSrc nMid nTgt, C.colBound = M ∧ IsBoundedCochainStep C :=
  ⟨⟨0, 0, M⟩, rfl, Matrix.zero_mul 0, fun j ↦ by simp [colSqNorm_zero]⟩

/-! ### 7. Sharpness and Optimality Theorems (`sharp_*`) -/

/-- Orthogonal $2 \times 2$ Hadamard $\pm 1$ matrix with columns $(1, 1)$ and $(1, -1)$. -/
def hadamardTwoMatrix : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 1], ![1, -1]]

/-- Cochain step wrapping `hadamardTwoMatrix` with Euclidean column bound $2$. -/
def hadamardTwoStep : CochainComplexStep 2 2 2 := ⟨hadamardTwoMatrix, 0, 2⟩

/-- Smith factorization of `hadamardTwoStep` with invariant factors $(1, 2)$. -/
def hadamardTwoSmith : SmithFactorization 2 2 2 2 :=
  ⟨hadamardTwoStep, Matrix.of ![![1, 0], ![1, -1]], Matrix.of ![![1, 0], ![1, -1]],
    Matrix.of ![![1, -1], ![0, 1]], Matrix.of ![![1, 1], ![0, 1]], ![1, 2]⟩

/-- **Sharpness Theorem 1 (`sharp_hadamard_orthogonal_two`)**: `hadamardTwoMatrix` achieves exact
equality in both the integer and real Euclidean Gram--Hadamard inequalities. -/
theorem sharp_hadamard_orthogonal_two :
    hadamardTwoMatrix.det ^ 2 = ∏ j : Fin 2, max 1 (colSqNorm hadamardTwoMatrix j) ∧
      |(hadamardTwoMatrix.det : ℝ)| = ∏ j : Fin 2, colEuclidNorm hadamardTwoMatrix j ∧
      IsSmithFactorization hadamardTwoSmith ∧
      Nat.card (cohomologyTorsion hadamardTwoStep) ^ 2 = 4 := by
  have hdet : hadamardTwoMatrix.det = -2 := by
    rw [Matrix.det_fin_two]
    decide
  have hcol0 : colSqNorm hadamardTwoMatrix 0 = 2 := by decide
  have hcol1 : colSqNorm hadamardTwoMatrix 1 = 2 := by decide
  have hSmith : IsSmithFactorization hadamardTwoSmith :=
    ⟨⟨by decide, by decide⟩, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide⟩
  refine ⟨?_, ?_, hSmith, ?_⟩
  · rw [hdet, Fin.prod_univ_two, hcol0, hcol1]
    decide
  · have hprod_nonneg : 0 ≤ ∏ j : Fin 2, colEuclidNorm hadamardTwoMatrix j :=
      Finset.prod_nonneg fun j _ ↦ colEuclidNorm_nonneg hadamardTwoMatrix j
    have hprod_sq : (∏ j : Fin 2, colEuclidNorm hadamardTwoMatrix j) ^ 2 = (2 : ℝ) ^ 2 := by
      rw [← Finset.prod_pow, Fin.prod_univ_two, colEuclidNorm_sq, colEuclidNorm_sq, hcol0, hcol1]
      norm_num
    rw [hdet, (sq_eq_sq₀ hprod_nonneg (by positivity)).mp hprod_sq]
    norm_num
  · have hcard := (card_cohomologyTorsion_bounds hSmith).1
    have hord : torsionOrder hadamardTwoSmith = 2 := by
      simp [torsionOrder, hadamardTwoSmith, Fin.prod_univ_two]
    change Nat.card (cohomologyTorsion hadamardTwoSmith.step) ^ 2 = 4
    rw [hcard, hord]
    decide

/-- Diagonal $2 \times 2$ cochain step with coboundary $\ell^k I_2$ and $M_q = \ell^k$. -/
def scaledDiagStep (l k : ℕ) : CochainComplexStep 2 2 2 :=
  ⟨Matrix.diagonal fun _ : Fin 2 ↦ ((l : ℤ) ^ k), 0, l ^ k⟩

/-- Canonical Smith factorization of `scaledDiagStep l k` with divisors $(\ell^k, \ell^k)$. -/
def scaledDiagSmith (l k : ℕ) : SmithFactorization 2 2 2 2 :=
  ⟨scaledDiagStep l k, 1, 1, 1, 1, fun _ : Fin 2 ↦ l ^ k⟩

/-- For every prime $\ell$ and $k \in \mathbb{N}$, `scaledDiagSmith l k` is valid. -/
theorem isSmithFactorization_scaledDiagSmith (l k : ℕ) [Fact (Nat.Prime l)] :
    IsSmithFactorization (scaledDiagSmith l k) := by
  have hp : Nat.Prime l := Fact.out
  refine ⟨⟨Matrix.zero_mul _, fun j ↦ ?_⟩,
    by decide, by decide, Matrix.mul_one 1, Matrix.mul_one 1,
    Matrix.mul_one 1, Matrix.mul_one 1, ?_, fun _ ↦ Nat.one_le_pow k l hp.pos⟩
  · change colSqNorm (Matrix.diagonal fun _ : Fin 2 ↦ ((l : ℤ) ^ k)) j ≤ ((l ^ k : ℕ) : ℤ) ^ 2
    rw [colSqNorm_diagonal, Nat.cast_pow]
  · simp only [scaledDiagSmith, scaledDiagStep, Matrix.one_mul, Matrix.mul_one]
    ext i j
    simp only [Matrix.diagonal_apply, smithDiagMatrix, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, dite_eq_left ⟨rfl, i.2⟩, Nat.cast_pow]
    · have hval : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
      rw [ite_eq_right hij, dite_eq_right (fun h ↦ hval h.1)]

/-- Existence producer for `SmithFactorization` with column bound $\ell^k$ and order $\ell^{2k}$. -/
theorem exists_scaled_smithFactorization (l k : ℕ) [Fact (Nat.Prime l)] :
    ∃ S : SmithFactorization 2 2 2 2,
      IsSmithFactorization S ∧ S.step.colBound = l ^ k ∧ torsionOrder S = l ^ (2 * k) := by
  refine ⟨scaledDiagSmith l k, isSmithFactorization_scaledDiagSmith l k, rfl, ?_⟩
  simp only [torsionOrder, scaledDiagSmith, Finset.prod_const, Finset.card_fin]
  rw [← pow_mul, mul_comm]

/-- **Sharpness Theorem 2 (`sharp_unbounded_padic_torsion_pow`)**: $d^q = \ell^k I_2$ attains
Soulé's multiplicative and logarithmic bounds with equality and grows unboundedly with $M_q$. -/
theorem sharp_unbounded_padic_torsion_pow (l k : ℕ) [Fact (Nat.Prime l)] :
    padicValNat l (torsionOrder (scaledDiagSmith l k)) = 2 * k ∧
      Nat.card (padicCohomologyTorsion l (scaledDiagStep l k)) = l ^ (2 * k) ∧
      (padicValNat l (torsionOrder (scaledDiagSmith l k)) : ℝ) =
        ((2 : ℝ) / Real.log (l : ℝ)) *
          Real.log (max (1 : ℝ) ((scaledDiagStep l k).colBound : ℝ)) := by
  have hp : Nat.Prime l := Fact.out
  have hS := isSmithFactorization_scaledDiagSmith l k
  have hord : torsionOrder (scaledDiagSmith l k) = l ^ (2 * k) := by
    simp only [torsionOrder, scaledDiagSmith, Finset.prod_const, Finset.card_fin]
    rw [← pow_mul, mul_comm]
  have hval : padicValNat l (torsionOrder (scaledDiagSmith l k)) = 2 * k := by
    rw [hord, Nat.padicValNat_def, multiplicity_base_pow hp.one_lt (2 * k)]
  have hcard : Nat.card (padicCohomologyTorsion l (scaledDiagStep l k)) = l ^ (2 * k) := by
    have hc := (card_padic_and_primary_torsion l hS).2
    rw [hval] at hc
    exact hc
  refine ⟨hval, hcard, ?_⟩
  rw [hval]
  have hcol : ((scaledDiagStep l k).colBound : ℝ) = (l : ℝ) ^ k := by simp [scaledDiagStep]
  have hge1 : (1 : ℝ) ≤ (l : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hp.one_lt.le)
  rw [hcol, max_eq_right hge1, Real.log_pow]
  have hlog_ne : Real.log (l : ℝ) ≠ 0 := (log_prime_pos l).ne'
  push_cast
  field_simp [hlog_ne]

/-- **Sharpness Corollary (`sharp_unbounded_valuation_growth`)**: arbitrarily large $\ell$-primary
cohomology torsion exponent. -/
theorem sharp_unbounded_valuation_growth (l N : ℕ) [Fact (Nat.Prime l)] :
    ∃ S : SmithFactorization 2 2 2 2,
      IsSmithFactorization S ∧ N < padicValNat l (torsionOrder S) := by
  refine ⟨scaledDiagSmith l (N + 1), isSmithFactorization_scaledDiagSmith l (N + 1), ?_⟩
  rw [(sharp_unbounded_padic_torsion_pow l (N + 1)).1]
  omega

/-- **Sharpness Theorem 3 (`sharp_boundary_prime_nonvanishing`)**: at the boundary prime
$\ell = M_q$, $\ell$-primary torsion has valuation $2 > 0$ and cardinality $\ell^2 > 1$. -/
theorem sharp_boundary_prime_nonvanishing (l : ℕ) [Fact (Nat.Prime l)] :
    IsSmithFactorization (scaledDiagSmith l 1) ∧ (scaledDiagStep l 1).colBound = l ∧
      padicValNat l (torsionOrder (scaledDiagSmith l 1)) = 2 ∧
      Nat.card (padicCohomologyTorsion l (scaledDiagStep l 1)) = l ^ 2 := by
  have hsh := sharp_unbounded_padic_torsion_pow l 1
  exact ⟨isSmithFactorization_scaledDiagSmith l 1, by simp [scaledDiagStep], hsh.1, hsh.2.1⟩

end NumberTheory.EtaleCohomology.CochainExponentBd
