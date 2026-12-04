module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.LinearAlgebra.Matrix.Gram

/-!
# Gabber's $L^2$-Gram and Hadamard Bounds on Integral Homology Torsion

For a three-term integral chain complex
$(\mathrm{Fin}\, a \to \mathbb{Z}) \xrightarrow{\partial_{k+1}}
 (\mathrm{Fin}\, b \to \mathbb{Z}) \xrightarrow{\partial_k}
 (\mathrm{Fin}\, c \to \mathbb{Z})$
with $\partial_k \circ \partial_{k+1} = 0$, Ofer Gabber's $L^2$-volume lemma bounds the torsion
subgroup order of $H_k = \ker(\partial_k) / \mathrm{im}(\partial_{k+1})$ by the Euclidean column
norms of $\partial_{k+1}$. We formalize (1) squared and $L^2$ column norms and Gram matrices over
$\mathbb{Z}$ and $\mathbb{R}$, (2) Hadamard's determinant inequality and rectangular Gram minor
bounds, (3) Smith factorizations, minor and squared Gram divisibility, and spanning-column
selection, (4) homology-to-cokernel torsion isomorphism, exact invariant-factor cardinality, top
annihilation, and unconditional PID diagonalization, and (5) Gabber--Soulé--Emery minor, sharp Gram
square-root, uniform power, and logarithmic bounds, with rank-2 and rank-3 ground chain steps.

## References
* C. Soulé, *J. Reine Angew. Math.* **517** (1999), 209--221, Lemma 3.
* M. Emery, *Proc. Amer. Math. Soc.* **142** (2014), 3353--3366.
-/

@[expose] public section

namespace Algebra.KTheory.GabberSmithTorsn

open scoped Matrix

/-! ## Section 1: Euclidean Column Norms and Gram Matrices over `ℤ` and `ℝ` -/

/-- Squared Euclidean norm `∑ i, B_{i,j}^2` of column `j` of `B : Matrix (Fin b) (Fin a) ℤ`. -/
def colNormSq {b a : ℕ} (B : Matrix (Fin b) (Fin a) ℤ) (j : Fin a) : ℤ := ∑ i : Fin b, B i j ^ 2
/-- Squared Euclidean norm `∑ i, M_{i,j}^2` of column `j` of `M : Matrix (Fin b) (Fin a) ℝ`. -/
def realColSq {b a : ℕ} (M : Matrix (Fin b) (Fin a) ℝ) (j : Fin a) : ℝ := ∑ i : Fin b, M i j ^ 2
/-- Euclidean `L²` norm `√(∑ i, B_{i,j}^2)` of column `j` of `B : Matrix (Fin b) (Fin a) ℤ`. -/
noncomputable def colEuclidNorm {b a : ℕ} (B : Matrix (Fin b) (Fin a) ℤ) (j : Fin a) : ℝ :=
  Real.sqrt (∑ i : Fin b, ((B i j : ℝ)) ^ 2)
/-- Euclidean `L²` norm `√(∑ i, M_{i,j}^2)` of column `j` of `M : Matrix (Fin b) (Fin a) ℝ`. -/
noncomputable def realColNorm {b a : ℕ} (M : Matrix (Fin b) (Fin a) ℝ) (j : Fin a) : ℝ :=
  Real.sqrt (∑ i : Fin b, M i j ^ 2)
/-- Integral Gram matrix `Bᵀ * B` of the columns of `B : Matrix (Fin b) (Fin a) ℤ`. -/
def intGramMat {b a : ℕ} (B : Matrix (Fin b) (Fin a) ℤ) : Matrix (Fin a) (Fin a) ℤ := Bᵀ * B
/-- Real Gram matrix `Mᵀ * M` of the columns of `M : Matrix (Fin b) (Fin a) ℝ`. -/
def realGramMat {b a : ℕ} (M : Matrix (Fin b) (Fin a) ℝ) : Matrix (Fin a) (Fin a) ℝ := Mᵀ * M
/-- Uniform column-norm cap `max(1, max_j ‖B_{•,j}‖₂)` of `B : Matrix (Fin b) (Fin a) ℤ`. -/
noncomputable def colNormCap {b a : ℕ} (B : Matrix (Fin b) (Fin a) ℤ) : ℝ :=
  (insert (1 : ℝ) (Finset.univ.image (colEuclidNorm B))).max' (Finset.insert_nonempty _ _)

private noncomputable def euclidCol {b a : ℕ} (M : Matrix (Fin b) (Fin a) ℝ) (j : Fin a) :
    EuclideanSpace ℝ (Fin b) := WithLp.toLp 2 (fun i : Fin b ↦ M i j)
/-- The squared column norm of the zero integral matrix vanishes. -/
@[scoped simp] theorem colNormSq_zero {b a : ℕ} (j : Fin a) :
    colNormSq (0 : Matrix (Fin b) (Fin a) ℤ) j = 0 := by simp [colNormSq]
/-- The Euclidean column norm of the zero integral matrix vanishes. -/
@[scoped simp] theorem colEuclidNorm_zero {b a : ℕ} (j : Fin a) :
    colEuclidNorm (0 : Matrix (Fin b) (Fin a) ℤ) j = 0 := by simp [colEuclidNorm]
/-- Diagonal entry `(j, j)` of `intGramMat B` equals `colNormSq B j`. -/
@[scoped simp] theorem intGramMat_diag_eq {b a : ℕ} (B : Matrix (Fin b) (Fin a) ℤ) (j : Fin a) :
    intGramMat B j j = colNormSq B j := by
  simp only [intGramMat, colNormSq, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring
/-- Diagonal entry `(j, j)` of `realGramMat M` equals `realColSq M j`. -/
@[scoped simp] theorem realGramMat_diag_eq {b a : ℕ} (M : Matrix (Fin b) (Fin a) ℝ) (j : Fin a) :
    realGramMat M j j = realColSq M j := by
  simp only [realGramMat, realColSq, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring
/-- Every integral Gram matrix is symmetric. -/
theorem isSymm_intGramMat {b a : ℕ} (B : Matrix (Fin b) (Fin a) ℤ) : (intGramMat B).IsSymm := by
  rw [Matrix.IsSymm, intGramMat, Matrix.transpose_mul, Matrix.transpose_transpose]
/-- Every real Gram matrix is symmetric. -/
theorem isSymm_realGramMat {b a : ℕ} (M : Matrix (Fin b) (Fin a) ℝ) : (realGramMat M).IsSymm := by
  rw [Matrix.IsSymm, realGramMat, Matrix.transpose_mul, Matrix.transpose_transpose]
private theorem map_intGramMat_real {b a : ℕ} (B : Matrix (Fin b) (Fin a) ℤ) :
    (intGramMat B).map (Int.cast : ℤ → ℝ) = realGramMat (B.map (Int.cast : ℤ → ℝ)) :=
  Matrix.ext fun _ _ ↦ by simp [intGramMat, realGramMat, Matrix.mul_apply]
/-- Every integral squared and Euclidean column norm is nonnegative. -/
theorem colEuclidNorm_nonneg {b a : ℕ} (B : Matrix (Fin b) (Fin a) ℤ) (j : Fin a) :
    0 ≤ colNormSq B j ∧ 0 ≤ colEuclidNorm B j :=
  ⟨Finset.sum_nonneg fun i _ ↦ sq_nonneg (B i j), Real.sqrt_nonneg _⟩
/-- Squaring `realColNorm M j` recovers `realColSq M j`. -/
@[scoped simp] theorem realColNorm_sq {b a : ℕ} (M : Matrix (Fin b) (Fin a) ℝ) (j : Fin a) :
    realColNorm M j ^ 2 = realColSq M j :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (M i j))
/-- Squaring `colEuclidNorm B j` recovers `(colNormSq B j : ℝ)`. -/
@[scoped simp] theorem colEuclidNorm_sq {b a : ℕ} (B : Matrix (Fin b) (Fin a) ℤ) (j : Fin a) :
    colEuclidNorm B j ^ 2 = (colNormSq B j : ℝ) := by
  rw [colEuclidNorm, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  simp [colNormSq]
/-- Any integral column having a nonzero entry has squared and Euclidean norm at least `1`. -/
theorem one_le_colEuclidNorm_of_ne_zero {b a : ℕ} {B : Matrix (Fin b) (Fin a) ℤ} {j : Fin a}
    {i₀ : Fin b} (hi : B i₀ j ≠ 0) : 1 ≤ colNormSq B j ∧ 1 ≤ colEuclidNorm B j := by
  have habs : 1 ≤ |B i₀ j| := abs_pos.mpr hi
  have hsq : 1 ≤ B i₀ j ^ 2 := by nlinarith [sq_abs (B i₀ j)]
  have hnorm : 1 ≤ colNormSq B j :=
    le_trans hsq (Finset.single_le_sum (fun i _ ↦ sq_nonneg (B i j)) (Finset.mem_univ i₀))
  refine ⟨hnorm, Real.one_le_sqrt.mpr ?_⟩
  have h1 : (1 : ℝ) ≤ (colNormSq B j : ℝ) := by exact_mod_cast hnorm
  simpa [colNormSq] using h1
/-- Scaling an integral matrix by `c : ℤ` multiplies every squared column norm by `c ^ 2`. -/
theorem colNormSq_smul {b a : ℕ} (c : ℤ) (B : Matrix (Fin b) (Fin a) ℤ) (j : Fin a) :
    colNormSq (c • B) j = c ^ 2 * colNormSq B j := by
  unfold colNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring
/-- Negating an integral matrix preserves every Euclidean column norm. -/
@[scoped simp] theorem colEuclidNorm_neg {b a : ℕ} (B : Matrix (Fin b) (Fin a) ℤ) (j : Fin a) :
    colEuclidNorm (-B) j = colEuclidNorm B j := by simp [colEuclidNorm]
/-- Scaling a real matrix by `c : ℝ` scales every Euclidean column norm by `|c|`. -/
theorem realColNorm_smul {b a : ℕ} (c : ℝ) (M : Matrix (Fin b) (Fin a) ℝ) (j : Fin a) :
    realColNorm (c • M) j = |c| * realColNorm M j := by
  unfold realColNorm
  have hsum : (∑ i : Fin b, (c • M) i j ^ 2) = c ^ 2 * ∑ i : Fin b, M i j ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
/-- Pythagorean column identity: orthogonal integral columns satisfy squared-norm additivity. -/
theorem colNormSq_add_of_ortho {b a : ℕ} (B : Matrix (Fin b) (Fin a) ℤ) {j k : Fin a}
    (horth : intGramMat B j k = 0) :
    (∑ i : Fin b, (B i j + B i k) ^ 2) = colNormSq B j + colNormSq B k := by
  have horth' : ∑ i : Fin b, B i j * B i k = 0 := by
    simpa [intGramMat, Matrix.mul_apply] using horth
  have hexp : (∑ i : Fin b, (B i j + B i k) ^ 2) =
      (∑ i : Fin b, B i j ^ 2) + 2 * (∑ i : Fin b, B i j * B i k) + ∑ i : Fin b, B i k ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hexp, horth']
  unfold colNormSq
  ring
/-- Left multiplication by an isometric row matrix `U` (`Uᵀ * U = 1`) preserves `realGramMat`
and `realColNorm`. -/
theorem realGramMat_mul_of_isometry {d b a : ℕ} {U : Matrix (Fin d) (Fin b) ℝ}
    (hU : Uᵀ * U = 1) (M : Matrix (Fin b) (Fin a) ℝ) (j : Fin a) :
    realGramMat (U * M) = realGramMat M ∧ realColNorm (U * M) j = realColNorm M j := by
  have hG : realGramMat (U * M) = realGramMat M := by
    unfold realGramMat
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Mᵀ Uᵀ U, hU, Matrix.mul_one]
  have hsq : realColSq (U * M) j = realColSq M j := by
    rw [← realGramMat_diag_eq, ← realGramMat_diag_eq, hG]
  exact ⟨hG, congrArg Real.sqrt hsq⟩
/-- Restricting rows along an injective map `I : Fin r → Fin b` decreases or preserves
`colEuclidNorm`. -/
theorem colEuclidNorm_submatrix_le {b a r s : ℕ} (B : Matrix (Fin b) (Fin a) ℤ)
    {I : Fin r → Fin b} (hI : Function.Injective I) (J : Fin s → Fin a) (t : Fin s) :
    colEuclidNorm (B.submatrix I J) t ≤ colEuclidNorm B (J t) := by
  have hsq : colNormSq (B.submatrix I J) t ≤ colNormSq B (J t) := by
    unfold colNormSq
    simp only [Matrix.submatrix_apply]
    rw [← Finset.sum_image (f := fun i : Fin b ↦ B i (J t) ^ 2) hI.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦
      sq_nonneg (B i (J t))
  have hc : (colNormSq (B.submatrix I J) t : ℝ) ≤ (colNormSq B (J t) : ℝ) := by exact_mod_cast hsq
  exact Real.sqrt_le_sqrt (by simpa [colNormSq] using hc)
private theorem gram_euclidCol_eq {b a : ℕ} (M : Matrix (Fin b) (Fin a) ℝ) :
    Matrix.gram ℝ (euclidCol M) = realGramMat M ∧
      ∀ j : Fin a, ‖euclidCol M j‖ ^ 2 = realColSq M j := by
  refine ⟨?_, fun j ↦ ?_⟩
  · ext j k
    rw [Matrix.gram_apply, realGramMat, Matrix.mul_apply, euclidCol, euclidCol, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  · rw [euclidCol, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
    simp [realColSq]
/-- `colNormCap B` is at least `1` and bounds every column norm `colEuclidNorm B j`. -/
theorem colNormCap_bounds {b a : ℕ} (B : Matrix (Fin b) (Fin a) ℤ) (j : Fin a) :
    1 ≤ colNormCap B ∧ colEuclidNorm B j ≤ colNormCap B :=
  ⟨Finset.le_max' _ (1 : ℝ) (Finset.mem_insert_self _ _),
   Finset.le_max' _ _
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem (colEuclidNorm B) (Finset.mem_univ j)))⟩

/-! ## Section 2: Hadamard's Determinant Inequality and Gram Minor Bounds -/

private theorem prod_real_le {r : ℕ} {f g : Fin r → ℝ}
    (hf : ∀ t, 0 ≤ f t) (hfg : ∀ t, f t ≤ g t) : (∏ t : Fin r, f t) ≤ ∏ t : Fin r, g t := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    exact mul_le_mul (ih (fun t ↦ hf t.castSucc) (fun t ↦ hfg t.castSucc))
      (hfg (Fin.last k)) (hf (Fin.last k))
      (Finset.prod_nonneg fun t _ ↦ le_trans (hf t.castSucc) (hfg t.castSucc))
/-- Selected `b × r` column submatrix `B_{•, J}` formed by columns `J : Fin r → Fin a`. -/
def colSubmat {b a r : ℕ} (B : Matrix (Fin b) (Fin a) ℤ) (J : Fin r → Fin a) :
    Matrix (Fin b) (Fin r) ℤ := B.submatrix _root_.id J
/-- Selected `r × r` minor submatrix `B_{I, J}` on rows `I` and columns `J`. -/
def minorSubmat {b a r : ℕ} (B : Matrix (Fin b) (Fin a) ℤ)
    (I : Fin r → Fin b) (J : Fin r → Fin a) : Matrix (Fin r) (Fin r) ℤ := B.submatrix I J
/-- Determinant `det(B_{I, J})` of the `r × r` minor on rows `I` and columns `J`. -/
def minorDet {b a r : ℕ} (B : Matrix (Fin b) (Fin a) ℤ)
    (I : Fin r → Fin b) (J : Fin r → Fin a) : ℤ := (minorSubmat B I J).det
/-- Gram determinant `det((B_{•, J})ᵀ * B_{•, J})` of `r` selected columns `J : Fin r → Fin a`. -/
def colGramDet {b a r : ℕ} (B : Matrix (Fin b) (Fin a) ℤ) (J : Fin r → Fin a) : ℤ :=
  (intGramMat (colSubmat B J)).det
/-- Column `t` of `colSubmat B J` has the same Euclidean norm as column `J t` of `B`. -/
@[scoped simp] theorem colEuclidNorm_colSubmat {b a r : ℕ} (B : Matrix (Fin b) (Fin a) ℤ)
    (J : Fin r → Fin a) (t : Fin r) : colEuclidNorm (colSubmat B J) t = colEuclidNorm B (J t) := rfl
/-- Duplicate selected rows `I s = I t` (`s ≠ t`) force `(minorSubmat B I J).det = 0`. -/
theorem minorDet_eq_zero_of_row_eq {b a r : ℕ} (B : Matrix (Fin b) (Fin a) ℤ)
    {I : Fin r → Fin b} {J : Fin r → Fin a} {s t : Fin r} (hst : s ≠ t) (hI : I s = I t) :
    (minorSubmat B I J).det = 0 :=
  Matrix.det_zero_of_row_eq hst (funext fun k ↦ by simp [minorSubmat, hI])
/-- Every rectangular real Gram matrix `Mᵀ * M` has nonnegative determinant. -/
theorem det_realGramMat_nonneg {b r : ℕ} (M : Matrix (Fin b) (Fin r) ℝ) :
    0 ≤ (realGramMat M).det :=
  (gram_euclidCol_eq M).1 ▸ (Matrix.posSemidef_gram ℝ (euclidCol M)).det_nonneg
/-- Every rectangular integral Gram matrix `Bᵀ * B` has nonnegative determinant. -/
theorem det_intGramMat_nonneg {b r : ℕ} (B : Matrix (Fin b) (Fin r) ℤ) :
    0 ≤ (intGramMat B).det := by
  have hcast : ((intGramMat B).det : ℝ) = (realGramMat (B.map (Int.cast : ℤ → ℝ))).det := by
    rw [Int.cast_det, map_intGramMat_real]
  have hreal : (0 : ℝ) ≤ ((intGramMat B).det : ℝ) := hcast.symm ▸ det_realGramMat_nonneg _
  exact_mod_cast hreal
/-- Over `ℤ`, `0 < det(Bᵀ * B)` holds if and only if the columns of `B` are `ℤ`-linearly
independent. -/
theorem det_intGramMat_pos_iff {b r : ℕ} (B : Matrix (Fin b) (Fin r) ℤ) :
    0 < (intGramMat B).det ↔ LinearIndependent ℤ B.col := by
  have hnonneg : 0 ≤ (intGramMat B).det := det_intGramMat_nonneg B
  have hne : (intGramMat B).det ≠ 0 ↔ LinearIndependent ℤ B.col := by
    have hmul : intGramMat B = Bᵀ * (Bᵀ)ᵀ := by simp [intGramMat]
    rw [hmul, Matrix.det_mul_transpose_ne_zero_iff]
    rfl
  exact ⟨fun hpos ↦ hne.mp (ne_of_gt hpos), fun hli ↦ lt_of_le_of_ne hnonneg (hne.mpr hli).symm⟩
/-- Hadamard's inequality for rectangular real Gram determinants. -/
theorem det_realGramMat_le_prod_realColSq {b r : ℕ} (M : Matrix (Fin b) (Fin r) ℝ) :
    (realGramMat M).det ≤ ∏ j : Fin r, realColSq M j ∧
      Real.sqrt (realGramMat M).det ≤ ∏ j : Fin r, realColNorm M j := by
  have hgram := Matrix.re_det_gram_le_prod_norm_sq (𝕜 := ℝ) (euclidCol M)
  rw [(gram_euclidCol_eq M).1, RCLike.re_to_real] at hgram
  have hsq_le : (realGramMat M).det ≤ ∏ j : Fin r, realColSq M j :=
    le_trans hgram (le_of_eq (Finset.prod_congr rfl fun j _ ↦ (gram_euclidCol_eq M).2 j))
  refine ⟨hsq_le, ?_⟩
  have hle := Real.sqrt_le_sqrt hsq_le
  have hnonneg : 0 ≤ ∏ j : Fin r, realColNorm M j :=
    Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have hsq : (∏ j : Fin r, realColSq M j) = (∏ j : Fin r, realColNorm M j) ^ 2 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun j _ ↦ (realColNorm_sq M j).symm
  rwa [hsq, Real.sqrt_sq hnonneg] at hle
/-- Hadamard's determinant inequality for a square real `n × n` matrix `M`. -/
theorem abs_det_le_prod_realColNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M.det ^ 2 ≤ ∏ j : Fin n, realColSq M j ∧ |M.det| ≤ ∏ j : Fin n, realColNorm M j := by
  have hsq : (realGramMat M).det = M.det ^ 2 := by
    rw [realGramMat, Matrix.det_mul, Matrix.det_transpose, sq]
  have hbd := det_realGramMat_le_prod_realColSq M
  have habs : |M.det| = Real.sqrt (realGramMat M).det := by rw [hsq, Real.sqrt_sq_eq_abs]
  exact ⟨hsq ▸ hbd.1, habs ▸ hbd.2⟩
/-- Hadamard's determinant inequality (`natAbs` form) for a square integral `n × n` matrix `B`. -/
theorem natAbs_det_le_prod_colEuclidNorm {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    (B.det.natAbs : ℝ) ≤ ∏ j : Fin n, colEuclidNorm B j := by
  let M : Matrix (Fin n) (Fin n) ℝ := B.map (Int.cast : ℤ → ℝ)
  have habs : (B.det.natAbs : ℝ) = |M.det| := by
    rw [← Int.cast_det B, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [habs]
  exact le_trans (abs_det_le_prod_realColNorm M).2
    (le_of_eq (Finset.prod_congr rfl fun j _ ↦ by simp [colEuclidNorm, realColNorm, M]))
/-- Hadamard bounds on any `r`-column Gram determinant `colGramDet B J`. -/
theorem colGramDet_le_prod_colNormSq {b a r : ℕ} (B : Matrix (Fin b) (Fin a) ℤ)
    (J : Fin r → Fin a) : colGramDet B J ≤ ∏ t : Fin r, colNormSq B (J t) ∧
      Real.sqrt (colGramDet B J : ℝ) ≤ ∏ t : Fin r, colEuclidNorm B (J t) := by
  let M : Matrix (Fin b) (Fin r) ℝ := (colSubmat B J).map (Int.cast : ℤ → ℝ)
  have hdet : (colGramDet B J : ℝ) = (realGramMat M).det := by
    dsimp [colGramDet, M]
    rw [Int.cast_det, map_intGramMat_real]
  have hbd := det_realGramMat_le_prod_realColSq M
  have hprod_sq : ((∏ t : Fin r, colNormSq B (J t) : ℤ) : ℝ) = ∏ t : Fin r, realColSq M t := by
    push_cast
    exact Finset.prod_congr rfl fun t _ ↦ by simp [colNormSq, realColSq, M, colSubmat]
  have hr : (colGramDet B J : ℝ) ≤ ((∏ t : Fin r, colNormSq B (J t) : ℤ) : ℝ) := by
    rw [hdet, hprod_sq]
    exact hbd.1
  refine ⟨by exact_mod_cast hr, ?_⟩
  rw [hdet]
  exact le_trans hbd.2
    (le_of_eq (Finset.prod_congr rfl fun t _ ↦ by simp [colEuclidNorm, realColNorm, M, colSubmat]))
/-- Whenever `0 < colGramDet B J`, every selected column `J t` has `1 ≤ colEuclidNorm B (J t)`. -/
theorem one_le_colEuclidNorm_of_colGramDet_pos {b a r : ℕ} {B : Matrix (Fin b) (Fin a) ℤ}
    {J : Fin r → Fin a} (hpos : 0 < colGramDet B J) (t : Fin r) :
    1 ≤ colEuclidNorm B (J t) := by
  have hcol_ne : (colSubmat B J).col t ≠ 0 :=
    ((det_intGramMat_pos_iff (colSubmat B J)).mp hpos).ne_zero t
  have hex : ∃ i : Fin b, B i (J t) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hcol_ne (funext fun i ↦ by simp [colSubmat, hall i])
  obtain ⟨i₀, hi₀⟩ := hex
  exact (one_le_colEuclidNorm_of_ne_zero hi₀).2
/-- Minor-determinant Hadamard bound for an injective row map `I : Fin r → Fin b`. -/
theorem minorDet_natAbs_le_prod_colEuclidNorm {b a r : ℕ} (B : Matrix (Fin b) (Fin a) ℤ)
    {I : Fin r → Fin b} (hI : Function.Injective I) (J : Fin r → Fin a) :
    ((minorDet B I J).natAbs : ℝ) ≤ ∏ t : Fin r, colEuclidNorm B (J t) :=
  le_trans (natAbs_det_le_prod_colEuclidNorm (minorSubmat B I J))
    (prod_real_le (fun t ↦ (colEuclidNorm_nonneg _ t).2)
      (fun t ↦ colEuclidNorm_submatrix_le B hI J t))

/-! ## Section 3: Smith Invariant Factors and Exact Minor & Gram Divisibility -/

/-- Smith factorization parameters `(leftUni, rightUni, invFactor)` of a `b × a` integral matrix. -/
structure SmithFactorization (b a r : ℕ) where
  /-- Left square `b × b` integral transformation matrix. -/
  leftUni : Matrix (Fin b) (Fin b) ℤ
  /-- Right square `a × a` integral transformation matrix. -/
  rightUni : Matrix (Fin a) (Fin a) ℤ
  /-- Diagonal invariant-factor sequence `Fin r → ℤ`. -/
  invFactor : Fin r → ℤ
/-- Rectangular `b × a` diagonal matrix placing `d : Fin r → ℤ` along the first `r` entries. -/
def smithDiagMat (b a r : ℕ) (d : Fin r → ℤ) : Matrix (Fin b) (Fin a) ℤ :=
  Matrix.of fun i j ↦ if h : i.val = j.val ∧ i.val < r then d ⟨i.val, h.2⟩ else 0
/-- Matrix `leftUni * smithDiagMat b a r invFactor * rightUni` reconstructed from `S`. -/
def smithMatrix {b a r : ℕ} (S : SmithFactorization b a r) : Matrix (Fin b) (Fin a) ℤ :=
  S.leftUni * smithDiagMat b a r S.invFactor * S.rightUni
/-- Unsigned natural-number product `∏ t, |d_t|` of the invariant factors of `S`. -/
def invFactorProd {b a r : ℕ} (S : SmithFactorization b a r) : ℕ :=
  ∏ t : Fin r, (S.invFactor t).natAbs
/-- Signed integer product `∏ t, d_t` of the invariant factors of `S`. -/
def signedFactorProd {b a r : ℕ} (S : SmithFactorization b a r) : ℤ := ∏ t : Fin r, S.invFactor t
/-- Unimodular reconstruction predicate (`IsUnit leftUni.det`, `IsUnit rightUni.det`, and
`B = smithMatrix S`). -/
def IsUnimodularFactor {b a r : ℕ} (B : Matrix (Fin b) (Fin a) ℤ)
    (S : SmithFactorization b a r) : Prop :=
  IsUnit S.leftUni.det ∧ IsUnit S.rightUni.det ∧ B = smithMatrix S
/-- Rank-bounded positivity predicate (`r ≤ b`, `r ≤ a`, and `∀ t, 1 ≤ S.invFactor t`). -/
def HasPosFactors {b a r : ℕ} (S : SmithFactorization b a r) : Prop :=
  r ≤ b ∧ r ≤ a ∧ ∀ t : Fin r, 1 ≤ S.invFactor t
/-- Divisibility-chain condition `d s ∣ d t` whenever `s.val ≤ t.val` on `Fin r`. -/
def IsDivisibleChain {r : ℕ} (d : Fin r → ℤ) : Prop := ∀ s t : Fin r, s.val ≤ t.val → d s ∣ d t
/-- Full Smith normal form predicate combining `IsUnimodularFactor`, `HasPosFactors`, and
`IsDivisibleChain`. -/
def IsSmithFactor {b a r : ℕ} (B : Matrix (Fin b) (Fin a) ℤ)
    (S : SmithFactorization b a r) : Prop :=
  IsUnimodularFactor B S ∧ HasPosFactors S ∧ IsDivisibleChain S.invFactor
private def leftTruncMat (b r : ℕ) : Matrix (Fin b) (Fin r) ℤ :=
  Matrix.of fun i t ↦ if i.val = t.val then 1 else 0
private def rightTruncMat (r a : ℕ) : Matrix (Fin r) (Fin a) ℤ :=
  Matrix.of fun t j ↦ if t.val = j.val then 1 else 0
private theorem smithDiagMat_apply_same {b a r : ℕ} (d : Fin r → ℤ) (i : Fin b) (j : Fin a)
    (heq : i.val = j.val) (hr : i.val < r) : smithDiagMat b a r d i j = d ⟨i.val, hr⟩ := by
  rw [smithDiagMat, Matrix.of_apply]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨heq, hr⟩)
private theorem smithDiagMat_apply_of_not {b a r : ℕ} (d : Fin r → ℤ) (i : Fin b) (j : Fin a)
    (h : ¬(i.val = j.val ∧ i.val < r)) : smithDiagMat b a r d i j = 0 := by
  rw [smithDiagMat, Matrix.of_apply]
  split_ifs
  rfl
/-- The zero diagonal vector produces the zero `b × a` matrix. -/
@[scoped simp] theorem smithDiagMat_zero (b a r : ℕ) :
    smithDiagMat b a r (0 : Fin r → ℤ) = 0 := Matrix.ext fun _ _ ↦ by simp [smithDiagMat]
private theorem rightTruncMat_mul_leftTruncMat {r a : ℕ} (hra : r ≤ a) :
    rightTruncMat r a * leftTruncMat a r = (1 : Matrix (Fin r) (Fin r) ℤ) := by
  ext s t
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hst : s = t
  · subst hst
    let j₀ : Fin a := ⟨s.val, Nat.lt_of_lt_of_le s.isLt hra⟩
    rw [Finset.sum_eq_single j₀]
    · simp [rightTruncMat, leftTruncMat, j₀]
    · exact fun j _ hj ↦ by
        simp [rightTruncMat, leftTruncMat, show j.val ≠ s.val from fun heq ↦ hj (Fin.ext heq)]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ j₀))
  · simp only [hst, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases h1 : s.val = j.val
    · simp [rightTruncMat, leftTruncMat, h1,
        show j.val ≠ t.val from fun hjt ↦ hst (Fin.ext (h1.trans hjt))]
    · simp [rightTruncMat, leftTruncMat, h1]
private theorem smithDiagMat_eq_trunc_mul (b a r : ℕ) (d : Fin r → ℤ) :
    smithDiagMat b a r d = leftTruncMat b r * Matrix.diagonal d * rightTruncMat r a := by
  ext i j
  rw [Matrix.mul_apply]
  have hdiag : ∀ t : Fin r,
      (leftTruncMat b r * Matrix.diagonal d) i t = if i.val = t.val then d t else 0 := fun t ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single t]
    · simp [leftTruncMat]
    · exact fun s _ hst ↦ by simp [Matrix.diagonal_apply_ne _ hst]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ t))
  simp_rw [hdiag, rightTruncMat, Matrix.of_apply]
  by_cases hij : i.val = j.val ∧ i.val < r
  · rw [smithDiagMat_apply_same d i j hij.1 hij.2]
    let t₀ : Fin r := ⟨i.val, hij.2⟩
    rw [Finset.sum_eq_single t₀]
    · split_ifs with h1 h2
      · simp [t₀]
      · exact False.elim (h2 hij.1)
      · exact False.elim (h1 rfl)
      · exact False.elim (h1 rfl)
    · exact fun t _ ht ↦ by
        simp only [show i.val ≠ t.val from fun heq ↦ ht (Fin.ext heq.symm), ↓reduceIte, zero_mul]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ t₀))
  · rw [smithDiagMat_apply_of_not d i j hij]
    symm
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    by_cases hit : i.val = t.val
    · simp only [hit, show t.val ≠ j.val from fun htj ↦ hij ⟨hit.trans htj, hit ▸ t.isLt⟩,
        ↓reduceIte, mul_zero]
    · simp only [hit, ↓reduceIte, zero_mul]
/-- `natAbs` of `signedFactorProd S` equals `invFactorProd S`. -/
@[scoped simp] theorem natAbs_signedFactorProd {b a r : ℕ} (S : SmithFactorization b a r) :
    (signedFactorProd S).natAbs = invFactorProd S := by
  unfold signedFactorProd invFactorProd
  induction r with
  | zero => simp
  | succ k ih =>
    let S' : SmithFactorization b a k :=
      { leftUni := S.leftUni, rightUni := S.rightUni, invFactor := fun t ↦ S.invFactor t.castSucc }
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Int.natAbs_mul]
    exact congrArg (· * (S.invFactor (Fin.last k)).natAbs) (ih S')
/-- Under `HasPosFactors S`, `(invFactorProd S : ℤ) = signedFactorProd S` and
`1 ≤ invFactorProd S`. -/
theorem coe_invFactorProd_of_pos {b a r : ℕ} {S : SmithFactorization b a r}
    (hpos : HasPosFactors S) :
    (invFactorProd S : ℤ) = signedFactorProd S ∧ 1 ≤ invFactorProd S := by
  obtain ⟨_, _, hd⟩ := hpos
  refine ⟨?_, Finset.one_le_prod fun t _ ↦ ?_⟩
  · unfold invFactorProd signedFactorProd
    push_cast
    exact Finset.prod_congr rfl fun t _ ↦ abs_of_nonneg (by linarith [hd t])
  · have ht := hd t
    omega
/-- The signed invariant-factor product divides every `r × r` minor of `B = smithMatrix S`. -/
theorem signedFactorProd_dvd_minorDet {b a r : ℕ} {B : Matrix (Fin b) (Fin a) ℤ}
    {S : SmithFactorization b a r} (hB : B = smithMatrix S)
    (I : Fin r → Fin b) (J : Fin r → Fin a) : signedFactorProd S ∣ minorDet B I J := by
  let L : Matrix (Fin b) (Fin r) ℤ := S.leftUni * leftTruncMat b r
  let R : Matrix (Fin r) (Fin a) ℤ := rightTruncMat r a * S.rightUni
  have hmat : smithMatrix S = L * Matrix.diagonal S.invFactor * R := by
    dsimp [smithMatrix, L, R]
    rw [smithDiagMat_eq_trunc_mul]
    simp only [Matrix.mul_assoc]
  have hsub : minorSubmat (smithMatrix S) I J =
      L.submatrix I _root_.id * Matrix.diagonal S.invFactor * R.submatrix _root_.id J :=
    hmat ▸ Matrix.ext fun _ _ ↦ by simp [minorSubmat, Matrix.mul_apply]
  rw [hB, minorDet, hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  refine ⟨(L.submatrix I _root_.id).det * (R.submatrix _root_.id J).det, ?_⟩
  unfold signedFactorProd
  ring
private theorem colGramDet_smithMatrix_eq {b a r : ℕ} (S : SmithFactorization b a r)
    (J : Fin r → Fin a) : colGramDet (smithMatrix S) J =
      signedFactorProd S ^ 2 * ((rightTruncMat r a * S.rightUni).submatrix _root_.id J).det ^ 2 *
        (intGramMat (S.leftUni * leftTruncMat b r)).det := by
  let L : Matrix (Fin b) (Fin r) ℤ := S.leftUni * leftTruncMat b r
  let Δ : Matrix (Fin r) (Fin r) ℤ := Matrix.diagonal S.invFactor
  let RJ : Matrix (Fin r) (Fin r) ℤ := (rightTruncMat r a * S.rightUni).submatrix _root_.id J
  have hmat : smithMatrix S = L * (Δ * (rightTruncMat r a * S.rightUni)) := by
    dsimp [smithMatrix, L, Δ]
    rw [smithDiagMat_eq_trunc_mul]
    simp only [Matrix.mul_assoc]
  have hsub : colSubmat (smithMatrix S) J = L * (Δ * RJ) := by
    rw [colSubmat, hmat]
    rfl
  have hgram : intGramMat (colSubmat (smithMatrix S) J) =
      (Δ * RJ)ᵀ * intGramMat L * (Δ * RJ) := by
    rw [hsub]
    unfold intGramMat
    rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [colGramDet, hgram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_mul, Matrix.det_diagonal]
  unfold signedFactorProd
  ring
private theorem one_le_det_intGramMat_leftTrunc {b r : ℕ} {P : Matrix (Fin b) (Fin b) ℤ}
    (hP : IsUnit P.det) (hrb : r ≤ b) : 1 ≤ (intGramMat (P * leftTruncMat b r)).det := by
  refine (det_intGramMat_pos_iff (P * leftTruncMat b r)).mpr (Fintype.linearIndependent_iff.mpr ?_)
  intro c hc t
  have hmul : (P * leftTruncMat b r).mulVec c = 0 :=
    funext fun i ↦ by simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hc i
  have hcan : (leftTruncMat b r).mulVec c = 0 := by
    have h1 := congrArg P⁻¹.mulVec hmul
    rwa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul P hP,
      Matrix.one_mul, Matrix.mulVec_zero] at h1
  let i₀ : Fin b := ⟨t.val, Nat.lt_of_lt_of_le t.isLt hrb⟩
  have hi := congrFun hcan i₀
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single t] at hi
  · simpa [leftTruncMat, i₀] using hi
  · exact fun s _ hst ↦ by
      simp [leftTruncMat, show i₀.val ≠ s.val from fun heq ↦ hst (Fin.ext heq.symm)]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ t))
/-- Exact positive-multiplier square factorization of `colGramDet (smithMatrix S) J` when
`IsUnit S.leftUni.det` and `r ≤ b`. -/
theorem exists_colGramDet_sq_mul {b a r : ℕ} (S : SmithFactorization b a r)
    (hL : IsUnit S.leftUni.det) (hrb : r ≤ b) (J : Fin r → Fin a) :
    ∃ m g : ℤ, 1 ≤ g ∧ colGramDet (smithMatrix S) J = signedFactorProd S ^ 2 * m ^ 2 * g :=
  ⟨((rightTruncMat r a * S.rightUni).submatrix _root_.id J).det,
   (intGramMat (S.leftUni * leftTruncMat b r)).det,
   one_le_det_intGramMat_leftTrunc hL hrb, colGramDet_smithMatrix_eq S J⟩
/-- The square `(signedFactorProd S)^2` divides every `r`-column Gram determinant `colGramDet B J`
whenever `B = smithMatrix S`. -/
theorem sq_signedFactorProd_dvd_colGramDet {b a r : ℕ} {B : Matrix (Fin b) (Fin a) ℤ}
    {S : SmithFactorization b a r} (hB : B = smithMatrix S) (J : Fin r → Fin a) :
    signedFactorProd S ^ 2 ∣ colGramDet B J := by
  rw [hB, colGramDet_smithMatrix_eq]
  refine ⟨((rightTruncMat r a * S.rightUni).submatrix _root_.id J).det ^ 2 *
    (intGramMat (S.leftUni * leftTruncMat b r)).det, ?_⟩
  ring
/-- Under `IsUnimodularFactor B S` and `HasPosFactors S`, there exists an injective column map
`J : Fin r → Fin a` with `0 < colGramDet B J`. -/
theorem exists_injective_pos_colGramDet {b a r : ℕ} {B : Matrix (Fin b) (Fin a) ℤ}
    {S : SmithFactorization b a r} (hU : IsUnimodularFactor B S) (hpos : HasPosFactors S) :
    ∃ J : Fin r → Fin a, Function.Injective J ∧ 0 < colGramDet B J := by
  obtain ⟨hL, hR, hB⟩ := hU
  obtain ⟨hrb, hra, hd⟩ := hpos
  let W : Matrix (Fin r) (Fin a) ℤ := rightTruncMat r a * S.rightUni
  let M : Matrix (Fin a) (Fin r) ℤ := S.rightUni⁻¹ * leftTruncMat a r
  have hWM : W * M = 1 := by
    dsimp [W, M]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc S.rightUni, Matrix.mul_nonsing_inv S.rightUni hR,
      Matrix.one_mul, rightTruncMat_mul_leftTruncMat hra]
  let WQ : Matrix (Fin r) (Fin a) ℚ := W.map (Int.cast : ℤ → ℚ)
  let MQ : Matrix (Fin a) (Fin r) ℚ := M.map (Int.cast : ℤ → ℚ)
  have hWMQ : WQ * MQ = 1 := Matrix.ext fun i j ↦ by
    have hij := congrArg (fun X ↦ X i j) hWM
    simp only [WQ, MQ, Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply] at hij ⊢
    exact_mod_cast hij
  have hspan : Submodule.span ℚ (Set.range WQ.col) = ⊤ := Submodule.eq_top_iff'.mpr fun v ↦ by
    have h1 : WQ.mulVec (MQ.mulVec v) = v := by
      rw [Matrix.mulVec_mulVec, hWMQ, Matrix.one_mulVec]
    have hv : v = ∑ j : Fin a, (MQ.mulVec v j) • WQ.col j :=
      funext fun i ↦ by simpa [Matrix.mulVec, dotProduct, mul_comm] using (congrFun h1 i).symm
    rw [hv]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  classical
  obtain ⟨κ, aIdx, ha_inj, hspan_a, hli_a⟩ := exists_linearIndependent'.{0} (K := ℚ) WQ.col
  rw [hspan] at hspan_a
  let _ : Fintype κ := Fintype.ofInjective aIdx ha_inj
  let bS : Module.Basis κ ℚ (Fin r → ℚ) := Module.Basis.mk hli_a hspan_a.ge
  have hcard : Fintype.card κ = r :=
    (Module.finrank_fin_fun (R := ℚ) (n := r)).symm.trans (Module.finrank_eq_card_basis bS) |>.symm
  let eS : Fin r ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  let J : Fin r → Fin a := aIdx ∘ eS
  let bJ : Module.Basis (Fin r) ℚ (Fin r → ℚ) := bS.reindex eS.symm
  have hmatJ : WQ.submatrix _root_.id J =
      LinearMap.toMatrix bJ (Pi.basisFun ℚ (Fin r)) LinearMap.id :=
    Matrix.ext fun i t ↦ by simp [Module.Basis.toMatrix_apply, Pi.basisFun_repr, bJ, bS, J]
  have hdetQ : IsUnit (WQ.submatrix _root_.id J).det :=
    hmatJ.symm ▸ LinearEquiv.isUnit_det (LinearEquiv.refl ℚ (Fin r → ℚ)) bJ (Pi.basisFun ℚ (Fin r))
  have hWJ_ne : (W.submatrix _root_.id J).det ≠ 0 := fun hzero ↦ hdetQ.ne_zero (by
    have hsubQ : WQ.submatrix _root_.id J = (W.submatrix _root_.id J).map (Int.cast : ℤ → ℚ) := rfl
    rw [hsubQ, ← Int.cast_det, hzero, Int.cast_zero])
  refine ⟨J, ha_inj.comp eS.injective, ?_⟩
  rw [hB, colGramDet_smithMatrix_eq]
  have h1 := coe_invFactorProd_of_pos ⟨hrb, hra, hd⟩
  have hip : 1 ≤ signedFactorProd S := by
    rw [← h1.1]
    exact_mod_cast h1.2
  have hprod_pos : 0 < signedFactorProd S ^ 2 := by positivity
  exact mul_pos (mul_pos hprod_pos (sq_pos_of_ne_zero hWJ_ne))
    (one_le_det_intGramMat_leftTrunc hL hrb)

/-! ## Section 4: Cokernel Torsion, Chain Complexes, and Unconditional PID Factorization -/

/-- Torsion submodule of the integral cokernel `(Fin b → ℤ) ⧸ range(B.mulVecLin)`. -/
def cokerTorsion {b a : ℕ} (B : Matrix (Fin b) (Fin a) ℤ) :
    Submodule ℤ ((Fin b → ℤ) ⧸ LinearMap.range B.mulVecLin) :=
  Submodule.torsion ℤ ((Fin b → ℤ) ⧸ LinearMap.range B.mulVecLin)
/-- Cardinality of the torsion subgroup of the integral cokernel `(Fin b → ℤ) ⧸ range(B)`. -/
noncomputable def cokerTorsionCard {b a : ℕ} (B : Matrix (Fin b) (Fin a) ℤ) : ℕ :=
  Nat.card ↥(cokerTorsion B)
/-- Consecutive integral boundary matrices `(Fin a → ℤ) →[incoming] (Fin b → ℤ) →[outgoing]
(Fin c → ℤ)` forming one homological degree of a chain complex. -/
structure IntegralChainStep (a b c : ℕ) where
  /-- Incoming boundary matrix `∂_{k+1} : ℤ^a → ℤ^b`. -/
  incoming : Matrix (Fin b) (Fin a) ℤ
  /-- Outgoing boundary matrix `∂_k : ℤ^b → ℤ^c`. -/
  outgoing : Matrix (Fin c) (Fin b) ℤ
/-- Chain-complex boundary condition `outgoing * incoming = 0` (`∂_k ∘ ∂_{k+1} = 0`). -/
def IsChainStep {a b c : ℕ} (C : IntegralChainStep a b c) : Prop := C.outgoing * C.incoming = 0
/-- Cycles submodule `ker(∂_k) ≤ (Fin b → ℤ)` of `C`. -/
def cycleSubmod {a b c : ℕ} (C : IntegralChainStep a b c) : Submodule ℤ (Fin b → ℤ) :=
  LinearMap.ker C.outgoing.mulVecLin
/-- Boundaries submodule pulled back inside `cycleSubmod C`. -/
def bdryInCycles {a b c : ℕ} (C : IntegralChainStep a b c) : Submodule ℤ ↥(cycleSubmod C) :=
  (LinearMap.range C.incoming.mulVecLin).comap (cycleSubmod C).subtype
/-- Torsion submodule `H_k(C_*)_{tors}` of `cycleSubmod C ⧸ bdryInCycles C`. -/
def homologyTorsion {a b c : ℕ} (C : IntegralChainStep a b c) :
    Submodule ℤ (↥(cycleSubmod C) ⧸ bdryInCycles C) :=
  Submodule.torsion ℤ (↥(cycleSubmod C) ⧸ bdryInCycles C)
/-- Cardinality `# H_k(C_*)_{tors}` of the integral homology torsion subgroup. -/
noncomputable def torsionOrder {a b c : ℕ} (C : IntegralChainStep a b c) : ℕ :=
  Nat.card ↥(homologyTorsion C)
/-- Membership in `cycleSubmod C` means `C.outgoing.mulVec y = 0`. -/
@[scoped simp] theorem mem_cycleSubmod_iff {a b c : ℕ} (C : IntegralChainStep a b c)
    (y : Fin b → ℤ) : y ∈ cycleSubmod C ↔ C.outgoing.mulVec y = 0 := Iff.rfl
/-- When the incoming boundary matrix vanishes, `bdryInCycles` is the bottom submodule. -/
@[scoped simp] theorem bdryInCycles_zero_incoming (a : ℕ) {b c : ℕ} (M : Matrix (Fin c) (Fin b) ℤ) :
    bdryInCycles { incoming := (0 : Matrix (Fin b) (Fin a) ℤ), outgoing := M } = ⊥ := by
  ext y
  simp [bdryInCycles]
/-- Under `IsChainStep C`, every boundary in `range(C.incoming)` is a cycle in `cycleSubmod C`. -/
theorem range_incoming_le_cycleSubmod {a b c : ℕ} {C : IntegralChainStep a b c}
    (hC : IsChainStep C) : LinearMap.range C.incoming.mulVecLin ≤ cycleSubmod C := by
  rintro _ ⟨x, rfl⟩
  rw [mem_cycleSubmod_iff, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hC, Matrix.zero_mulVec]
/-- Membership in `cokerTorsion B` holds iff some nonzero `n : ℤ` multiplies a representative
into `range(B.mulVecLin)`. -/
theorem mem_cokerTorsion_iff {b a : ℕ} (B : Matrix (Fin b) (Fin a) ℤ) (y : Fin b → ℤ) :
    Submodule.Quotient.mk y ∈ cokerTorsion B ↔
      ∃ n : ℤ, n ≠ 0 ∧ n • y ∈ LinearMap.range B.mulVecLin := by
  rw [cokerTorsion, Submodule.mem_torsion_iff]
  refine ⟨fun ⟨⟨n, hn⟩, hny⟩ ↦
    ⟨n, mem_nonZeroDivisors_iff_ne_zero.mp hn, (Submodule.Quotient.mk_eq_zero _).mp hny⟩,
    fun ⟨n, hn, hny⟩ ↦ ⟨⟨n, mem_nonZeroDivisors_iff_ne_zero.mpr hn⟩, ?_⟩⟩
  change Submodule.Quotient.mk (n • y) = 0
  exact (Submodule.Quotient.mk_eq_zero _).mpr hny
/-- Every `ℤ`-linear map between additive commutative groups preserves `ℤ`-torsion elements. -/
theorem map_mem_torsion {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    (f : M₁ →ₗ[ℤ] M₂) {x : M₁} (hx : x ∈ Submodule.torsion ℤ M₁) :
    f x ∈ Submodule.torsion ℤ M₂ := by
  rw [Submodule.mem_torsion_iff] at hx ⊢
  obtain ⟨⟨n, hn⟩, hnx⟩ := hx
  refine ⟨⟨n, hn⟩, ?_⟩
  change n • f x = 0
  have hnx' : n • x = 0 := hnx
  rw [← map_zsmul, hnx', map_zero]
/-- Canonical `ℤ`-linear isomorphism `H_k(C_*)_{tors} ≃ₗ[ℤ] coker(∂_{k+1})_{tors}` for any
integral chain step `C` satisfying `outgoing * incoming = 0`. -/
noncomputable def homologyTorsionEquiv {a b c : ℕ} (C : IntegralChainStep a b c)
    (hC : IsChainStep C) : ↥(homologyTorsion C) ≃ₗ[ℤ] ↥(cokerTorsion C.incoming) := by
  let incl : (↥(cycleSubmod C) ⧸ bdryInCycles C) →ₗ[ℤ]
      ((Fin b → ℤ) ⧸ LinearMap.range C.incoming.mulVecLin) :=
    (bdryInCycles C).liftQ
      ((LinearMap.range C.incoming.mulVecLin).mkQ.comp (cycleSubmod C).subtype)
      (fun y hy ↦ (Submodule.Quotient.mk_eq_zero _).mpr hy)
  have hincl_inj : Function.Injective incl := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hq0 : Submodule.Quotient.mk (y : Fin b → ℤ) =
        (0 : (Fin b → ℤ) ⧸ LinearMap.range C.incoming.mulVecLin) := LinearMap.mem_ker.mp hq
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      ((Submodule.Quotient.mk_eq_zero (LinearMap.range C.incoming.mulVecLin)).mp hq0)
  have hto : ∀ z : ↥(homologyTorsion C), incl z.1 ∈ cokerTorsion C.incoming :=
    fun z ↦ map_mem_torsion incl z.2
  have hsurj : ∀ w : ↥(cokerTorsion C.incoming),
      ∃ z : ↥(homologyTorsion C), (⟨incl z.1, hto z⟩ : ↥(cokerTorsion C.incoming)) = w := by
    rintro ⟨q, hq⟩
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨n, hn, hny⟩ := (mem_cokerTorsion_iff C.incoming y).mp hq
    have hy_cyc : y ∈ cycleSubmod C := by
      have hbd := range_incoming_le_cycleSubmod hC hny
      rw [mem_cycleSubmod_iff, Matrix.mulVec_smul] at hbd
      exact (mem_cycleSubmod_iff C y).mpr (funext fun k ↦ by
        have hk := congrFun hbd k
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
        exact (mul_eq_zero.mp hk).resolve_left hn)
    let y' : ↥(cycleSubmod C) := ⟨y, hy_cyc⟩
    have hy'_tors : (Submodule.Quotient.mk y' : ↥(cycleSubmod C) ⧸ bdryInCycles C) ∈
        homologyTorsion C := by
      rw [homologyTorsion, Submodule.mem_torsion_iff]
      refine ⟨⟨n, mem_nonZeroDivisors_iff_ne_zero.mpr hn⟩, ?_⟩
      change Submodule.Quotient.mk (n • y') = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr hny
    exact ⟨⟨Submodule.Quotient.mk y', hy'_tors⟩, Subtype.ext rfl⟩
  exact LinearEquiv.ofBijective
    { toFun := fun z ↦ ⟨incl z.1, hto z⟩
      map_add' := fun x y ↦ Subtype.ext (map_add incl x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (map_smul incl r x.1) }
    ⟨fun x y hxy ↦ Subtype.ext (hincl_inj (congrArg Subtype.val hxy)), hsurj⟩
/-- Applying `homologyTorsionEquiv C hC` to `0` returns `0`. -/
@[scoped simp] theorem homologyTorsionEquiv_zero {a b c : ℕ} (C : IntegralChainStep a b c)
    (hC : IsChainStep C) : homologyTorsionEquiv C hC 0 = 0 := map_zero (homologyTorsionEquiv C hC)
/-- Under `IsChainStep C`, `torsionOrder C` equals `cokerTorsionCard C.incoming`. -/
theorem torsionOrder_eq_cokerTorsionCard {a b c : ℕ} {C : IntegralChainStep a b c}
    (hC : IsChainStep C) : torsionOrder C = cokerTorsionCard C.incoming :=
  Nat.card_congr (homologyTorsionEquiv C hC).toEquiv
private theorem mulVec_smithDiagMat_lt {b a r : ℕ} (d : Fin r → ℤ) (x : Fin a → ℤ)
    {i : Fin b} (hr : i.val < r) (ha : i.val < a) :
    (smithDiagMat b a r d).mulVec x i = d ⟨i.val, hr⟩ * x ⟨i.val, ha⟩ := by
  rw [Matrix.mulVec, dotProduct]
  let j₀ : Fin a := ⟨i.val, ha⟩
  rw [Finset.sum_eq_single j₀]
  · rw [smithDiagMat_apply_same d i j₀ rfl hr]
  · exact fun j _ hj ↦ by
      rw [smithDiagMat_apply_of_not d i j (fun ⟨heq, _⟩ ↦ hj (Fin.ext heq.symm)), zero_mul]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ j₀))
private theorem mulVec_smithDiagMat_of_not {b a r : ℕ} (d : Fin r → ℤ) (x : Fin a → ℤ)
    {i : Fin b} (h : ¬(i.val < r ∧ i.val < a)) : (smithDiagMat b a r d).mulVec x i = 0 := by
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hne : ¬(i.val = j.val ∧ i.val < r) := fun ⟨heq, hr⟩ ↦ h ⟨hr, by omega⟩
  rw [smithDiagMat_apply_of_not d i j hne, zero_mul]
private noncomputable def unimodularVecEquiv {n : ℕ} (P : Matrix (Fin n) (Fin n) ℤ)
    (hP : IsUnit P.det) : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) where
  toFun := P.mulVecLin
  invFun := P⁻¹.mulVecLin
  left_inv x := by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hP]
  right_inv x := by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hP]
  map_add' x y := map_add P.mulVecLin x y
  map_smul' r x := map_smul P.mulVecLin r x
private theorem cokerTorsionCard_smithDiagMat {b a r : ℕ} {d : Fin r → ℤ}
    (hrb : r ≤ b) (hra : r ≤ a) (hd : ∀ t : Fin r, 1 ≤ d t) :
    Finite ↥(cokerTorsion (smithDiagMat b a r d)) ∧
      cokerTorsionCard (smithDiagMat b a r d) = ∏ t : Fin r, (d t).natAbs := by
  let D := smithDiagMat b a r d
  have hrange : ∀ y : Fin b → ℤ, y ∈ LinearMap.range D.mulVecLin ↔
      (∀ t : Fin r, d t ∣ y ⟨t.val, Nat.lt_of_lt_of_le t.isLt hrb⟩) ∧
        (∀ i : Fin b, ¬ i.val < r → y i = 0) := fun y ↦ by
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨fun t ↦ ?_, fun i hi ↦ mulVec_smithDiagMat_of_not d x (fun h ↦ hi h.1)⟩
      let i₀ : Fin b := ⟨t.val, Nat.lt_of_lt_of_le t.isLt hrb⟩
      change d t ∣ D.mulVec x i₀
      rw [mulVec_smithDiagMat_lt (b := b) (i := i₀) d x t.isLt (Nat.lt_of_lt_of_le t.isLt hra)]
      exact dvd_mul_right _ _
    · rintro ⟨hdvd, hzero⟩
      choose k hk using hdvd
      refine ⟨fun j ↦ if hj : j.val < r then k ⟨j.val, hj⟩ else 0, funext fun i ↦ ?_⟩
      change D.mulVec _ i = y i
      by_cases hi : i.val < r
      · rw [mulVec_smithDiagMat_lt d _ hi (Nat.lt_of_lt_of_le hi hra)]
        simp only [hi, ↓reduceDIte]
        exact (hk ⟨i.val, hi⟩).symm
      · rw [mulVec_smithDiagMat_of_not d _ (fun h ↦ hi h.1)]
        exact (hzero i hi).symm
  have htors : ∀ y : Fin b → ℤ,
      Submodule.Quotient.mk y ∈ cokerTorsion D ↔ ∀ i : Fin b, ¬ i.val < r → y i = 0 := fun y ↦ by
    rw [mem_cokerTorsion_iff]
    refine ⟨fun ⟨n, hn, hny⟩ i hi ↦
      (mul_eq_zero.mp ((hrange (n • y)).mp hny |>.2 i hi)).resolve_left hn, fun hy ↦ ?_⟩
    let S₀ : SmithFactorization b a r := { leftUni := 1, rightUni := 1, invFactor := d }
    have h1 := coe_invFactorProd_of_pos (S := S₀) ⟨hrb, hra, hd⟩
    have hN : 1 ≤ ∏ t : Fin r, d t := by
      change 1 ≤ signedFactorProd S₀
      rw [← h1.1]
      exact_mod_cast h1.2
    exact ⟨∏ t : Fin r, d t, by omega, (hrange _).mpr
      ⟨fun t ↦ dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem d (Finset.mem_univ t)) _,
       fun i hi ↦ by simp [hy i hi]⟩⟩
  have hd_cast : ∀ t : Fin r, ((d t).natAbs : ℤ) = d t := fun t ↦
    Int.natAbs_of_nonneg (by linarith [hd t])
  let proj : (Fin b → ℤ) →ₗ[ℤ] (∀ t : Fin r, ZMod (d t).natAbs) :=
    { toFun := fun y t ↦ (y ⟨t.val, Nat.lt_of_lt_of_le t.isLt hrb⟩ : ZMod (d t).natAbs)
      map_add' := fun x y ↦ funext fun t ↦ by simp
      map_smul' := fun n x ↦ funext fun t ↦ by simp [zsmul_eq_mul] }
  have hker : LinearMap.range D.mulVecLin ≤ LinearMap.ker proj := fun y hy ↦ funext fun t ↦ by
    change (y ⟨t.val, Nat.lt_of_lt_of_le t.isLt hrb⟩ : ZMod (d t).natAbs) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hd_cast t]
    exact (hrange y).mp hy |>.1 t
  let qMap := (LinearMap.range D.mulVecLin).liftQ proj hker
  have hne : ∀ t : Fin r, NeZero (d t).natAbs := fun t ↦ ⟨by
    have ht := hd t
    omega⟩
  let eZMod : ↥(cokerTorsion D) ≃ (∀ t : Fin r, ZMod (d t).natAbs) :=
    Equiv.ofBijective (fun z ↦ qMap z.1)
      ⟨fun z₁ z₂ heq ↦ by
        have heq' : qMap z₁.1 = qMap z₂.1 := heq
        apply Subtype.ext
        rw [← sub_eq_zero]
        obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (z₁.1 - z₂.1)
        have hsub_tors : z₁.1 - z₂.1 ∈ cokerTorsion D := (cokerTorsion D).sub_mem z₁.2 z₂.2
        rw [← hy] at hsub_tors ⊢
        have hq0 : qMap (Submodule.Quotient.mk y) = 0 := by rw [hy, map_sub, heq', sub_self]
        rw [Submodule.Quotient.mk_eq_zero]
        refine (hrange y).mpr ⟨fun t ↦ ?_, (htors y).mp hsub_tors⟩
        rw [← hd_cast t, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact congrFun hq0 t,
      fun w ↦ by
        let y : Fin b → ℤ := fun i ↦ if hi : i.val < r then ((w ⟨i.val, hi⟩).val : ℤ) else 0
        refine ⟨⟨Submodule.Quotient.mk y, (htors y).mpr fun i hi ↦ by simp [y, hi]⟩, funext fun t ↦
          ?_⟩
        have ht : (⟨t.val, Nat.lt_of_lt_of_le t.isLt hrb⟩ : Fin b).val < r := t.isLt
        change proj y t = w t
        simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, y, ht, ↓reduceDIte, Int.cast_natCast]
        exact @ZMod.natCast_zmod_val (d t).natAbs (hne t) (w t)⟩
  refine ⟨Finite.of_equiv _ eZMod.symm, ?_⟩
  rw [cokerTorsionCard, Nat.card_congr eZMod, Nat.card_pi]
  exact Finset.prod_congr rfl fun t _ ↦ Nat.card_zmod (d t).natAbs
/-- Under `IsUnimodularFactor B S` and `HasPosFactors S`, `cokerTorsion B` is finite and has
cardinality `invFactorProd S = ∏ t, |d_t|`. -/
theorem cokerTorsionCard_eq_invFactorProd {b a r : ℕ} {B : Matrix (Fin b) (Fin a) ℤ}
    {S : SmithFactorization b a r} (hU : IsUnimodularFactor B S) (hpos : HasPosFactors S) :
    Finite ↥(cokerTorsion B) ∧ cokerTorsionCard B = invFactorProd S := by
  obtain ⟨hL, hR, hB⟩ := hU
  obtain ⟨hrb, hra, hd⟩ := hpos
  let D := smithDiagMat b a r S.invFactor
  have hrange_eq : Submodule.map (unimodularVecEquiv S.leftUni hL : (Fin b → ℤ) →ₗ[ℤ] Fin b → ℤ)
      (LinearMap.range D.mulVecLin) = LinearMap.range B.mulVecLin := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨w, ⟨x, rfl⟩, rfl⟩
      refine ⟨S.rightUni⁻¹.mulVec x, ?_⟩
      change B.mulVec (S.rightUni⁻¹.mulVec x) = S.leftUni.mulVec (D.mulVec x)
      rw [hB, smithMatrix, Matrix.mulVec_mulVec, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv S.rightUni hR, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    · rintro ⟨x, rfl⟩
      refine ⟨D.mulVec (S.rightUni.mulVec x), ⟨S.rightUni.mulVec x, rfl⟩, ?_⟩
      change S.leftUni.mulVec (D.mulVec (S.rightUni.mulVec x)) = B.mulVec x
      rw [hB, smithMatrix, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  let eCoker := Submodule.Quotient.equiv _ _ (unimodularVecEquiv S.leftUni hL) hrange_eq
  let eTors : ↥(cokerTorsion D) ≃ ↥(cokerTorsion B) :=
    { toFun := fun z ↦ ⟨eCoker z.1, map_mem_torsion eCoker.toLinearMap z.2⟩
      invFun := fun w ↦ ⟨eCoker.symm w.1, map_mem_torsion eCoker.symm.toLinearMap w.2⟩
      left_inv := fun z ↦ Subtype.ext (eCoker.symm_apply_apply z.1)
      right_inv := fun w ↦ Subtype.ext (eCoker.apply_symm_apply w.1) }
  obtain ⟨hfinD, hcardD⟩ := cokerTorsionCard_smithDiagMat (a := a) hrb hra hd
  have _ : Finite ↥(cokerTorsion D) := hfinD
  exact ⟨Finite.of_equiv _ eTors, (Nat.card_congr eTors).symm.trans hcardD⟩
/-- Under `IsSmithFactor B S`, any maximal-index invariant factor `S.invFactor tMax` annihilates
every element of `cokerTorsion B`. -/
theorem top_invFactor_smul_cokerTorsion_eq_zero {b a r : ℕ} {B : Matrix (Fin b) (Fin a) ℤ}
    {S : SmithFactorization b a r} (hS : IsSmithFactor B S) {tMax : Fin r}
    (hMax : ∀ t : Fin r, t.val ≤ tMax.val) (z : (Fin b → ℤ) ⧸ LinearMap.range B.mulVecLin)
    (hz : z ∈ cokerTorsion B) : S.invFactor tMax • z = 0 := by
  obtain ⟨⟨hL, hR, hB⟩, ⟨hrb, hra, _⟩, hdiv⟩ := hS
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨n, hn, ⟨x, hx⟩⟩ := (mem_cokerTorsion_iff B y).mp hz
  rw [Matrix.mulVecLin_apply] at hx
  let w : Fin b → ℤ := S.leftUni⁻¹.mulVec y
  let u : Fin a → ℤ := S.rightUni.mulVec x
  have hnw : n • w = (smithDiagMat b a r S.invFactor).mulVec u := by
    have h1 := congrArg S.leftUni⁻¹.mulVec hx.symm
    rw [Matrix.mulVec_smul] at h1
    rw [h1, hB, smithMatrix, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul S.leftUni hL, Matrix.one_mul, ← Matrix.mulVec_mulVec]
  have hw_high : ∀ i : Fin b, ¬ i.val < r → w i = 0 := fun i hi ↦ by
    have hwi := congrFun hnw i
    rw [Pi.smul_apply, smul_eq_mul,
      mulVec_smithDiagMat_of_not S.invFactor u (fun h ↦ hi h.1)] at hwi
    exact (mul_eq_zero.mp hwi).resolve_left hn
  let kVec : Fin a → ℤ := fun j ↦
    if hj : j.val < r then
      (S.invFactor tMax / S.invFactor ⟨j.val, hj⟩) * w ⟨j.val, Nat.lt_of_lt_of_le hj hrb⟩ else 0
  have hdvd_w : S.invFactor tMax • w = (smithDiagMat b a r S.invFactor).mulVec kVec :=
    funext fun i ↦ by
      rw [Pi.smul_apply, smul_eq_mul]
      by_cases hi : i.val < r
      · rw [mulVec_smithDiagMat_lt S.invFactor kVec hi (Nat.lt_of_lt_of_le hi hra)]
        have hdt := hdiv ⟨i.val, hi⟩ tMax (hMax ⟨i.val, hi⟩)
        simp only [kVec, hi, ↓reduceDIte, Fin.eta]
        rw [← mul_assoc, Int.mul_ediv_cancel' hdt]
      · rw [mulVec_smithDiagMat_of_not S.invFactor kVec (fun h ↦ hi h.1), hw_high i hi, mul_zero]
  change Submodule.Quotient.mk (S.invFactor tMax • y) = 0
  refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨S.rightUni⁻¹.mulVec kVec, ?_⟩
  change B.mulVec (S.rightUni⁻¹.mulVec kVec) = S.invFactor tMax • y
  have hyw : y = S.leftUni.mulVec w := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S.leftUni hL, Matrix.one_mulVec]
  rw [hyw, ← Matrix.mulVec_smul, hdvd_w, hB, smithMatrix, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, Matrix.mul_nonsing_inv S.rightUni hR, Matrix.mul_one, ← Matrix.mulVec_mulVec]
private noncomputable def extendFinEmbedding {r b : ℕ} (hrb : r ≤ b)
    (f : Fin r ↪ Fin b) : Fin b ≃ Fin b := by
  classical
  let sL : Set (Fin b) := {i : Fin b | i.val < r}
  let sR : Set (Fin b) := Set.range f
  let eInit : sL ≃ sR := Equiv.ofBijective
    (fun i ↦ ⟨f ⟨i.1.val, i.2⟩, ⟨i.1.val, i.2⟩, rfl⟩)
    ⟨fun i₁ i₂ h ↦ by
      have hf : (⟨i₁.1.val, i₁.2⟩ : Fin r) = ⟨i₂.1.val, i₂.2⟩ :=
        f.injective (congrArg Subtype.val h)
      exact Subtype.ext (Fin.ext (congrArg (fun x : Fin r ↦ x.val) hf)),
     fun ⟨_, t, ht⟩ ↦ ⟨⟨⟨t.val, Nat.lt_of_lt_of_le t.isLt hrb⟩, t.isLt⟩, Subtype.ext ht⟩⟩
  have hcard : Fintype.card ↥(sLᶜ) = Fintype.card ↥(sRᶜ) := by
    have h1 := Fintype.card_compl_set sL
    have h2 := Fintype.card_compl_set sR
    have h3 : Fintype.card sL = Fintype.card sR := Fintype.card_congr eInit
    omega
  exact (Equiv.Set.sumCompl sL).symm.trans
    ((Equiv.sumCongr eInit (Fintype.equivOfCardEq hcard)).trans (Equiv.Set.sumCompl sR))
private theorem extendFinEmbedding_apply {r b : ℕ} (hrb : r ≤ b)
    (f : Fin r ↪ Fin b) (t : Fin r) :
    extendFinEmbedding hrb f ⟨t.val, Nat.lt_of_lt_of_le t.isLt hrb⟩ = f t := by
  classical
  let i₀ : Fin b := ⟨t.val, Nat.lt_of_lt_of_le t.isLt hrb⟩
  have hi₀ : i₀ ∈ {i : Fin b | i.val < r} := t.isLt
  change extendFinEmbedding hrb f i₀ = f t
  rw [extendFinEmbedding, Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_mem hi₀,
    Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.Set.sumCompl_apply_inl]
  rfl
/-- Every integral matrix `B : Matrix (Fin b) (Fin a) ℤ` admits a positive unimodular diagonal
factorization (`IsUnimodularFactor B S ∧ HasPosFactors S`) via PID Smith normal form. -/
theorem exists_unimodularFactor {b a : ℕ} (B : Matrix (Fin b) (Fin a) ℤ) :
    ∃ (r : ℕ) (S : SmithFactorization b a r), IsUnimodularFactor B S ∧ HasPosFactors S := by
  classical
  let N : Submodule ℤ (Fin b → ℤ) := LinearMap.range B.mulVecLin
  obtain ⟨r, snf⟩ := N.smithNormalForm (Pi.basisFun ℤ (Fin b))
  have hrb : r ≤ b := by simpa using Fintype.card_le_of_injective snf.f snf.f.injective
  have ha_ne : ∀ t : Fin r, snf.a t ≠ 0 := fun t ht0 ↦
    snf.bN.ne_zero t (Subtype.ext (by rw [snf.snf t, ht0, zero_smul, Submodule.coe_zero]))
  let σ : Fin b ≃ Fin b := extendFinEmbedding hrb snf.f
  let sgn : Fin b → ℤ := fun i ↦
    if hi : i.val < r then if 0 ≤ snf.a ⟨i.val, hi⟩ then 1 else -1 else 1
  have hsgn_unit : ∀ i : Fin b, IsUnit (sgn i) := fun i ↦ by
    dsimp [sgn]
    by_cases hi : i.val < r
    · simp only [hi, ↓reduceDIte]
      by_cases ha : 0 ≤ snf.a ⟨i.val, hi⟩
      · simp [ha]
      · simp [ha]
    · simp [hi]
  let bM2 : Module.Basis (Fin b) ℤ (Fin b → ℤ) :=
    (snf.bM.reindex σ.symm).unitsSMul fun i ↦ IsUnit.unit (hsgn_unit i)
  let d : Fin r → ℤ := fun t ↦ |snf.a t|
  have hbN_eq : ∀ t : Fin r,
      (snf.bN t : Fin b → ℤ) = d t • bM2 ⟨t.val, Nat.lt_of_lt_of_le t.isLt hrb⟩ := fun t ↦ by
    let i₀ : Fin b := ⟨t.val, Nat.lt_of_lt_of_le t.isLt hrb⟩
    have hb2 : bM2 i₀ = sgn i₀ • snf.bM (snf.f t) := by
      simp [bM2, Module.Basis.unitsSMul_apply, ← extendFinEmbedding_apply hrb snf.f t, σ, i₀]
    have hdt : d t * sgn i₀ = snf.a t := by
      dsimp [d, sgn, i₀]
      simp only [t.isLt, ↓reduceDIte]
      by_cases hnonneg : 0 ≤ snf.a t
      · simp only [hnonneg, ↓reduceIte, abs_of_nonneg hnonneg, mul_one]
      · simp only [hnonneg, ↓reduceIte, abs_of_neg (lt_of_not_ge hnonneg)]
        ring
    rw [hb2, smul_smul, hdt, snf.snf t]
  let fSurj : (Fin a → ℤ) →ₗ[ℤ] ↥N := B.mulVecLin.rangeRestrict
  choose u hu using fun t : Fin r ↦ LinearMap.surjective_rangeRestrict B.mulVecLin (snf.bN t)
  let sec : ↥N →ₗ[ℤ] (Fin a → ℤ) := snf.bN.constr ℤ u
  have hsec_bN : ∀ t : Fin r, sec (snf.bN t) = u t := fun t ↦ snf.bN.constr_basis ℤ u t
  have hf_sec : fSurj.comp sec = LinearMap.id := snf.bN.ext fun t ↦ by
    rw [LinearMap.comp_apply, hsec_bN t]
    exact hu t
  obtain ⟨k, bK⟩ := (LinearMap.ker B.mulVecLin).basisOfPid (Pi.basisFun ℤ (Fin a))
  let vecSum : Fin r ⊕ Fin k → (Fin a → ℤ) := Sum.elim u fun s ↦ (bK s : Fin a → ℤ)
  have hli_sum : LinearIndependent ℤ vecSum := Fintype.linearIndependent_iff.mpr fun c hc ↦ by
    rw [Fintype.sum_sum_type] at hc
    simp only [vecSum, Sum.elim_inl, Sum.elim_inr] at hc
    have hfx : fSurj (∑ t : Fin r, c (Sum.inl t) • u t +
        ∑ s : Fin k, c (Sum.inr s) • (bK s : Fin a → ℤ)) = 0 := by rw [hc, map_zero]
    rw [map_add, map_sum, map_sum] at hfx
    have hker_zero : ∑ s : Fin k, fSurj (c (Sum.inr s) • (bK s : Fin a → ℤ)) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by
        rw [map_smul, show fSurj (bK s) = 0 from Subtype.ext (bK s).2, smul_zero]
    rw [hker_zero, add_zero] at hfx
    have hfx' : ∑ t : Fin r, c (Sum.inl t) • snf.bN t = 0 := by
      rw [← hfx]
      exact Finset.sum_congr rfl fun t _ ↦ by
        rw [map_smul, show fSurj (u t) = snf.bN t from hu t]
    have hinl : ∀ t : Fin r, c (Sum.inl t) = 0 :=
      Fintype.linearIndependent_iff.mp snf.bN.linearIndependent (fun t ↦ c (Sum.inl t)) hfx'
    have hleft_zero : ∑ t : Fin r, c (Sum.inl t) • u t = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by rw [hinl t, zero_smul]
    rw [hleft_zero, zero_add] at hc
    have hcK : ∑ s : Fin k, c (Sum.inr s) • bK s = 0 := Subtype.ext (by simpa using hc)
    have hinr : ∀ s : Fin k, c (Sum.inr s) = 0 :=
      Fintype.linearIndependent_iff.mp bK.linearIndependent (fun s ↦ c (Sum.inr s)) hcK
    exact fun idx ↦ Sum.casesOn idx hinl hinr
  have hspan_sum : Submodule.span ℤ (Set.range vecSum) = ⊤ := Submodule.eq_top_iff'.mpr fun x ↦ by
    let x1 : Fin a → ℤ := sec (fSurj x)
    let x2 : Fin a → ℤ := x - x1
    have hx2_ker : x2 ∈ LinearMap.ker B.mulVecLin := by
      change B.mulVecLin (x - sec (fSurj x)) = 0
      rw [map_sub, sub_eq_zero]
      exact (congrArg Subtype.val (LinearMap.congr_fun hf_sec (fSurj x))).symm
    have hx1_eq : x1 = ∑ t : Fin r, (snf.bN.repr (fSurj x) t) • u t := by
      dsimp [x1]
      conv_lhs => rw [← snf.bN.sum_repr (fSurj x)]
      rw [map_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [map_smul, hsec_bN t]
    have hx1_mem : x1 ∈ Submodule.span ℤ (Set.range vecSum) := hx1_eq ▸ Submodule.sum_mem _
      fun t _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (Sum.inl t)))
    have hv : (∑ s : Fin k, (bK.repr ⟨x2, hx2_ker⟩ s) • bK s : ↥(LinearMap.ker B.mulVecLin)).1 =
        x2 := congrArg Subtype.val (bK.sum_repr ⟨x2, hx2_ker⟩)
    have hx2_eq : x2 = ∑ s : Fin k, (bK.repr ⟨x2, hx2_ker⟩ s) • (bK s : Fin a → ℤ) := by
      conv_lhs => rw [← hv]
      rw [Submodule.coe_sum]
      exact Finset.sum_congr rfl fun s _ ↦ Submodule.coe_smul _ _
    have hx2_mem : x2 ∈ Submodule.span ℤ (Set.range vecSum) := hx2_eq ▸ Submodule.sum_mem _
      fun s _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (Sum.inr s)))
    have hsum_eq : x = x1 + x2 := by
      dsimp [x2]
      abel
    exact hsum_eq ▸ Submodule.add_mem _ hx1_mem hx2_mem
  let bSum : Module.Basis (Fin r ⊕ Fin k) ℤ (Fin a → ℤ) := Module.Basis.mk hli_sum hspan_sum.ge
  have hrk : r + k = a := by
    have hfr := Module.finrank_eq_card_basis bSum
    rw [Module.finrank_fin_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hfr
    exact hfr.symm
  have hra : r ≤ a := by omega
  let eA : Fin r ⊕ Fin k ≃ Fin a := finSumFinEquiv.trans (finCongr hrk)
  let bA : Module.Basis (Fin a) ℤ (Fin a → ℤ) := bSum.reindex eA
  let P : Matrix (Fin b) (Fin b) ℤ := LinearMap.toMatrix bM2 (Pi.basisFun ℤ (Fin b)) LinearMap.id
  let Qinv : Matrix (Fin a) (Fin a) ℤ :=
    LinearMap.toMatrix bA (Pi.basisFun ℤ (Fin a)) LinearMap.id
  have hP_unit : IsUnit P.det :=
    LinearEquiv.isUnit_det (LinearEquiv.refl ℤ (Fin b → ℤ)) bM2 (Pi.basisFun ℤ (Fin b))
  have hQinv_unit : IsUnit Qinv.det :=
    LinearEquiv.isUnit_det (LinearEquiv.refl ℤ (Fin a → ℤ)) bA (Pi.basisFun ℤ (Fin a))
  have hQ_unit : IsUnit (Qinv⁻¹).det := IsUnit.of_mul_eq_one Qinv.det
    (by rw [mul_comm, ← Matrix.det_mul, Matrix.mul_nonsing_inv Qinv hQinv_unit, Matrix.det_one])
  refine ⟨r, { leftUni := P, rightUni := Qinv⁻¹, invFactor := d },
    ⟨hP_unit, hQ_unit, ?_⟩, ⟨hrb, hra, fun t ↦ abs_pos.mpr (ha_ne t)⟩⟩
  have hBQinv : B * Qinv = P * smithDiagMat b a r d := Matrix.ext fun m j ↦ by
    have hLHS : (B * Qinv) m j = B.mulVec (bA j) m := by
      simp [Qinv, Matrix.mul_apply, Matrix.mulVec, dotProduct, Module.Basis.toMatrix_apply,
        Pi.basisFun_repr]
    rw [hLHS]
    obtain ⟨t | s, rfl⟩ := eA.surjective j
    · have hbAj : bA (eA (Sum.inl t)) = u t := by simp [bA, bSum, vecSum]
      have hBu : B.mulVec (u t) = (snf.bN t : Fin b → ℤ) := congrArg Subtype.val (hu t)
      let i₀ : Fin b := ⟨t.val, Nat.lt_of_lt_of_le t.isLt hrb⟩
      have hj_val : (eA (Sum.inl t)).val = t.val := by simp [eA]
      rw [hbAj, hBu, hbN_eq t, Matrix.mul_apply, Finset.sum_eq_single i₀]
      · rw [smithDiagMat_apply_same d i₀ (eA (Sum.inl t)) hj_val.symm t.isLt]
        simp [P, Module.Basis.toMatrix_apply, Pi.basisFun_repr, i₀, mul_comm]
      · exact fun i _ hi_ne ↦ by
          rw [smithDiagMat_apply_of_not d i (eA (Sum.inl t))
            (fun ⟨heq, _⟩ ↦ hi_ne (Fin.ext (heq.trans hj_val))), mul_zero]
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ i₀))
    · have hbAj : bA (eA (Sum.inr s)) = (bK s : Fin a → ℤ) := by simp [bA, bSum, vecSum]
      have hBs : B.mulVec (bK s : Fin a → ℤ) = 0 := (bK s).2
      rw [hbAj, hBs, Pi.zero_apply, Matrix.mul_apply]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hj_val : (eA (Sum.inr s)).val = r + s.val := by simp [eA]
      rw [smithDiagMat_apply_of_not d i (eA (Sum.inr s)) (by omega), mul_zero]
  dsimp [smithMatrix]
  calc
    B = B * (Qinv * Qinv⁻¹) := by rw [Matrix.mul_nonsing_inv Qinv hQinv_unit, Matrix.mul_one]
    _ = (B * Qinv) * Qinv⁻¹ := (Matrix.mul_assoc B Qinv Qinv⁻¹).symm
    _ = P * smithDiagMat b a r d * Qinv⁻¹ := by rw [hBQinv]
/-- Every integral matrix `B` has finite cokernel torsion subgroup with `1 ≤ cokerTorsionCard B`. -/
theorem one_le_cokerTorsionCard {b a : ℕ} (B : Matrix (Fin b) (Fin a) ℤ) :
    Finite ↥(cokerTorsion B) ∧ 1 ≤ cokerTorsionCard B := by
  obtain ⟨r, S, hU, hpos⟩ := exists_unimodularFactor B
  obtain ⟨hfin, hcard⟩ := cokerTorsionCard_eq_invFactorProd hU hpos
  exact ⟨hfin, hcard ▸ (coe_invFactorProd_of_pos hpos).2⟩
/-- Every integral chain step `C` satisfying `IsChainStep C` has finite homology torsion with
`1 ≤ torsionOrder C`. -/
theorem one_le_torsionOrder {a b c : ℕ} {C : IntegralChainStep a b c} (hC : IsChainStep C) :
    Finite ↥(homologyTorsion C) ∧ 1 ≤ torsionOrder C := by
  obtain ⟨hfin, hpos⟩ := one_le_cokerTorsionCard C.incoming
  have _ : Finite ↥(cokerTorsion C.incoming) := hfin
  exact ⟨Finite.of_equiv _ (homologyTorsionEquiv C hC).toEquiv.symm,
    (torsionOrder_eq_cokerTorsionCard hC).symm ▸ hpos⟩

/-! ## Section 5: Gabber's Sharp `L²`-Gram, Uniform, and Logarithmic Torsion Bounds -/

/-- Selection `(rowIdx, colIdx)` of an `r × r` minor inside a `b × a` matrix. -/
structure MinorSelection (b a r : ℕ) where
  /-- Selected row indices `Fin r → Fin b`. -/
  rowIdx : Fin r → Fin b
  /-- Selected column indices `Fin r → Fin a`. -/
  colIdx : Fin r → Fin a
/-- Injective `r × r` minor selection whose minor determinant is nonzero. -/
def IsNonsingMinor {b a r : ℕ} (B : Matrix (Fin b) (Fin a) ℤ) (sel : MinorSelection b a r) : Prop :=
  Function.Injective sel.rowIdx ∧ Function.Injective sel.colIdx ∧
    minorDet B sel.rowIdx sel.colIdx ≠ 0
/-- **Gabber's Torsion Bound (Minor Variant)**: any nonsingular `r × r` minor of `C.incoming`
is a multiple of `# H_k(C_*)_{tors}` and dominates `# H_k(C_*)_{tors}` via `L²` column norms. -/
theorem gabber_minor_torsion_bound {a b c r : ℕ} {C : IntegralChainStep a b c}
    (hC : IsChainStep C) {S : SmithFactorization b a r}
    (hU : IsUnimodularFactor C.incoming S) (hpos : HasPosFactors S)
    {sel : MinorSelection b a r} (hsel : IsNonsingMinor C.incoming sel) :
    torsionOrder C ∣ (minorDet C.incoming sel.rowIdx sel.colIdx).natAbs ∧
      (torsionOrder C : ℝ) ≤ ∏ t : Fin r, colEuclidNorm C.incoming (sel.colIdx t) := by
  obtain ⟨hI, _, hdet_ne⟩ := hsel
  have hcard : torsionOrder C = invFactorProd S :=
    (torsionOrder_eq_cokerTorsionCard hC).trans (cokerTorsionCard_eq_invFactorProd hU hpos).2
  have hdvd_nat : invFactorProd S ∣ (minorDet C.incoming sel.rowIdx sel.colIdx).natAbs := by
    rw [← natAbs_signedFactorProd]
    exact Int.natAbs_dvd_natAbs.mpr (signedFactorProd_dvd_minorDet hU.2.2 sel.rowIdx sel.colIdx)
  rw [hcard]
  refine ⟨hdvd_nat, ?_⟩
  have hle_real : (invFactorProd S : ℝ) ≤
      ((minorDet C.incoming sel.rowIdx sel.colIdx).natAbs : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hdet_ne) hdvd_nat
  exact le_trans hle_real (minorDet_natAbs_le_prod_colEuclidNorm C.incoming hI sel.colIdx)
/-- **Gabber's Sharp Gram Divisibility and Square Bound** (Soulé 1999, Lemma 3). -/
theorem gabber_gram_sq_torsion_bound {a b c r : ℕ} {C : IntegralChainStep a b c}
    (hC : IsChainStep C) {S : SmithFactorization b a r}
    (hU : IsUnimodularFactor C.incoming S) (hpos : HasPosFactors S)
    {J : Fin r → Fin a} (hgram : 0 < colGramDet C.incoming J) :
    ((torsionOrder C : ℤ)) ^ 2 ∣ colGramDet C.incoming J ∧
      ((torsionOrder C : ℤ)) ^ 2 ≤ colGramDet C.incoming J := by
  have hcard : torsionOrder C = invFactorProd S :=
    (torsionOrder_eq_cokerTorsionCard hC).trans (cokerTorsionCard_eq_invFactorProd hU hpos).2
  have hcoe : (torsionOrder C : ℤ) = signedFactorProd S :=
    (congrArg Nat.cast hcard).trans (coe_invFactorProd_of_pos hpos).1
  rw [hcoe]
  have hdvd : signedFactorProd S ^ 2 ∣ colGramDet C.incoming J :=
    sq_signedFactorProd_dvd_colGramDet hU.2.2 J
  exact ⟨hdvd, Int.le_of_dvd hgram hdvd⟩
/-- **Gabber's Sharp `L²`-Gram Square-Root Bound** (Soulé 1999, Lemma 3). -/
theorem gabber_gram_sqrt_torsion_bound {a b c r : ℕ} {C : IntegralChainStep a b c}
    (hC : IsChainStep C) {S : SmithFactorization b a r}
    (hU : IsUnimodularFactor C.incoming S) (hpos : HasPosFactors S)
    {J : Fin r → Fin a} (hgram : 0 < colGramDet C.incoming J) :
    (torsionOrder C : ℝ) ≤ Real.sqrt (colGramDet C.incoming J : ℝ) ∧
      Real.sqrt (colGramDet C.incoming J : ℝ) ≤
        ∏ t : Fin r, colEuclidNorm C.incoming (J t) := by
  have hsq_real : (torsionOrder C : ℝ) ^ 2 ≤ (colGramDet C.incoming J : ℝ) := by
    exact_mod_cast (gabber_gram_sq_torsion_bound hC hU hpos hgram).2
  have hle_sqrt : (torsionOrder C : ℝ) ≤ Real.sqrt (colGramDet C.incoming J : ℝ) := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg (torsionOrder C))]
    exact Real.sqrt_le_sqrt hsq_real
  exact ⟨hle_sqrt, (colGramDet_le_prod_colNormSq C.incoming J).2⟩
/-- **Unconditional Spanning-Column Existence for Integral Chain Steps**. -/
theorem exists_spanning_cols_torsion_bound {a b c : ℕ} {C : IntegralChainStep a b c}
    (hC : IsChainStep C) : ∃ (r : ℕ) (J : Fin r → Fin a),
      r ≤ a ∧ Function.Injective J ∧
        (torsionOrder C : ℝ) ≤ ∏ t : Fin r, colEuclidNorm C.incoming (J t) := by
  obtain ⟨r, S, hU, hpos⟩ := exists_unimodularFactor C.incoming
  obtain ⟨J, hJ_inj, hgram⟩ := exists_injective_pos_colGramDet hU hpos
  have hbd := gabber_gram_sqrt_torsion_bound hC hU hpos hgram
  exact ⟨r, J, hpos.2.1, hJ_inj, le_trans hbd.1 hbd.2⟩
/-- Product-to-power monotonicity: if `1 ≤ M` bounds all column norms and `r ≤ a`, then
`∏ t, colEuclidNorm B (J t) ≤ M ^ r` and `M ^ r ≤ M ^ a`. -/
theorem prod_colEuclidNorm_le_pow {b a r : ℕ} (B : Matrix (Fin b) (Fin a) ℤ)
    (J : Fin r → Fin a) (M : ℝ) (hM1 : 1 ≤ M)
    (hB : ∀ j : Fin a, colEuclidNorm B j ≤ M) (hra : r ≤ a) :
    (∏ t : Fin r, colEuclidNorm B (J t)) ≤ M ^ r ∧ M ^ r ≤ M ^ a := by
  have hprod : (∏ t : Fin r, colEuclidNorm B (J t)) ≤ M ^ r := by
    calc
      (∏ t : Fin r, colEuclidNorm B (J t)) ≤ ∏ _t : Fin r, M :=
        prod_real_le (fun t ↦ (colEuclidNorm_nonneg B (J t)).2) (fun t ↦ hB (J t))
      _ = M ^ r := by simp
  exact ⟨hprod, pow_le_pow_right₀ hM1 hra⟩
/-- **Gabber's Uniform Torsion Bound** (Soulé 1999, Lemma 3, and Emery 2014). -/
theorem gabber_uniform_torsion_bound {a b c : ℕ} {C : IntegralChainStep a b c}
    (hC : IsChainStep C) (M : ℝ) (hM1 : 1 ≤ M)
    (hM : ∀ j : Fin a, colEuclidNorm C.incoming j ≤ M) : (torsionOrder C : ℝ) ≤ M ^ a := by
  obtain ⟨r, J, hra, _, hbd⟩ := exists_spanning_cols_torsion_bound hC
  have hpow := prod_colEuclidNorm_le_pow C.incoming J M hM1 hM hra
  exact le_trans hbd (le_trans hpow.1 hpow.2)
/-- **Parameter-Free Uniform Torsion Bound via `colNormCap`**. -/
theorem gabber_colNormCap_torsion_bound {a b c : ℕ} {C : IntegralChainStep a b c}
    (hC : IsChainStep C) : (torsionOrder C : ℝ) ≤ colNormCap C.incoming ^ a :=
  gabber_uniform_torsion_bound hC (colNormCap C.incoming)
    (Finset.le_max' _ (1 : ℝ) (Finset.mem_insert_self _ _))
    (fun j ↦ (colNormCap_bounds C.incoming j).2)
/-- Unconditional cokernel torsion bound `(cokerTorsionCard B : ℝ) ≤ colNormCap B ^ a`. -/
theorem cokerTorsionCard_le_colNormCap_pow {b a : ℕ} (B : Matrix (Fin b) (Fin a) ℤ) :
    (cokerTorsionCard B : ℝ) ≤ colNormCap B ^ a := by
  let C : IntegralChainStep a b 2 := { incoming := B, outgoing := 0 }
  have hC : IsChainStep C := by simp [IsChainStep, C]
  exact (torsionOrder_eq_cokerTorsionCard hC) ▸ gabber_colNormCap_torsion_bound hC
/-- **Logarithmic Gabber--Soulé Spanning-Column Bound**. -/
theorem log_torsionOrder_le_sum_log {a b c r : ℕ} {C : IntegralChainStep a b c}
    (hC : IsChainStep C) {S : SmithFactorization b a r}
    (hU : IsUnimodularFactor C.incoming S) (hpos : HasPosFactors S)
    {J : Fin r → Fin a} (hgram : 0 < colGramDet C.incoming J) :
    Real.log (torsionOrder C : ℝ) ≤
      ∑ t : Fin r, Real.log (colEuclidNorm C.incoming (J t)) := by
  have hT_pos : (0 : ℝ) < (torsionOrder C : ℝ) := by exact_mod_cast (one_le_torsionOrder hC).2
  have hcol_pos : ∀ t : Fin r, 0 < colEuclidNorm C.incoming (J t) := fun t ↦ by
    linarith [one_le_colEuclidNorm_of_colGramDet_pos hgram t]
  have hbd := gabber_gram_sqrt_torsion_bound hC hU hpos hgram
  calc
    Real.log (torsionOrder C : ℝ) ≤ Real.log (∏ t : Fin r, colEuclidNorm C.incoming (J t)) :=
      Real.log_le_log hT_pos (le_trans hbd.1 hbd.2)
    _ = ∑ t : Fin r, Real.log (colEuclidNorm C.incoming (J t)) :=
      Real.log_prod fun t _ ↦ ne_of_gt (hcol_pos t)
/-- **Guarded Logarithmic Uniform and Rank-Refined Gabber--Soulé Bounds**. -/
theorem log_torsionOrder_le_rank_mul_log {a b c r : ℕ} {C : IntegralChainStep a b c}
    (hC : IsChainStep C) {S : SmithFactorization b a r}
    (hU : IsUnimodularFactor C.incoming S) (hpos : HasPosFactors S)
    (M : ℝ) (hM1 : 1 ≤ M) (hM : ∀ j : Fin a, colEuclidNorm C.incoming j ≤ M) :
    Real.log (torsionOrder C : ℝ) ≤ (r : ℝ) * Real.log M ∧
      (r : ℝ) * Real.log M ≤ (a : ℝ) * Real.log M := by
  obtain ⟨J, _, hgram⟩ := exists_injective_pos_colGramDet hU hpos
  have hbd := gabber_gram_sqrt_torsion_bound hC hU hpos hgram
  have hpow := (prod_colEuclidNorm_le_pow C.incoming J M hM1 hM hpos.2.1).1
  have hT_pos : (0 : ℝ) < (torsionOrder C : ℝ) := by exact_mod_cast (one_le_torsionOrder hC).2
  have hlog_r : Real.log (torsionOrder C : ℝ) ≤ (r : ℝ) * Real.log M := by
    calc
      Real.log (torsionOrder C : ℝ) ≤ Real.log (M ^ r) :=
        Real.log_le_log hT_pos (le_trans (le_trans hbd.1 hbd.2) hpow)
      _ = (r : ℝ) * Real.log M := Real.log_pow M r
  have hra_real : (r : ℝ) ≤ (a : ℝ) := by exact_mod_cast hpos.2.1
  exact ⟨hlog_r, mul_le_mul_of_nonneg_right hra_real (Real.log_nonneg hM1)⟩

/-! ## Section 6: Concrete Non-Diagonal Rank-2 and Rank-3 Ground Constructions -/

private theorem fin_two_all {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) (i : Fin 2) : P i := by
  fin_cases i
  · exact h0
  · exact h1
private theorem fin_three_all {P : Fin 3 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) : P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
private theorem finTwo_vec_inj {n : ℕ} {x y : Fin n} (hxy : x ≠ y) :
    Function.Injective ![x, y] :=
  fin_two_all (fin_two_all (fun _ ↦ rfl) (fun h ↦ False.elim (hxy h)))
    (fin_two_all (fun h ↦ False.elim (hxy h.symm)) (fun _ ↦ rfl))
/-- Left `3 × 3` unimodular lower-triangular matrix of determinant `1` for Ground Family 1. -/
def shearLeftUni : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![1, 0, 0], ![1, 1, 0], ![0, 1, 1]]
/-- Right `2 × 2` unimodular upper-triangular shear matrix of determinant `1`. -/
def shearRightUni : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 1], ![0, 1]]
/-- Non-diagonal `3 × 2` integral boundary matrix with Smith invariant factors `(2, 6)`. -/
def shearBoundary : Matrix (Fin 3) (Fin 2) ℤ := Matrix.of ![![2, 2], ![2, 8], ![0, 6]]
/-- Outgoing `2 × 3` integral boundary matrix annihilating the image of `shearBoundary`. -/
def outgoingOne : Matrix (Fin 2) (Fin 3) ℤ := Matrix.of ![![1, -1, 1], ![-1, 1, -1]]
/-- Explicit rank-`2` Smith factorization of `shearBoundary` with invariant factors `![2, 6]`. -/
def smithTwoSix : SmithFactorization 3 2 2 :=
  { leftUni := shearLeftUni, rightUni := shearRightUni, invFactor := ![2, 6] }
/-- Concrete three-term integral chain step `ℤ² →[shearBoundary] ℤ³ →[outgoingOne] ℤ²`. -/
def chainStepOne : IntegralChainStep 2 3 2 := { incoming := shearBoundary, outgoing := outgoingOne }
/-- Nonsingular top `2 × 2` minor selection on `shearBoundary`. -/
def minorSelOne : MinorSelection 3 2 2 := { rowIdx := ![0, 1], colIdx := ![0, 1] }
/-- Left `3 × 3` unimodular unipotent matrix of determinant `1` for Ground Family 2. -/
def coupledLeftUni : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![1, 0, 0], ![1, 1, 0], ![1, 1, 1]]
/-- Right `3 × 3` unimodular bidiagonal matrix of determinant `1` for Ground Family 2. -/
def coupledRightUni : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![1, 1, 0], ![0, 1, 1], ![0, 0, 1]]
/-- Non-diagonal `3 × 3` integral boundary matrix of rank `2` with invariant factors `(3, 6)`. -/
def coupledBoundary : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![3, 3, 0], ![3, 9, 6], ![3, 9, 6]]
/-- Outgoing `2 × 3` integral boundary matrix annihilating the image of `coupledBoundary`. -/
def outgoingTwo : Matrix (Fin 2) (Fin 3) ℤ := Matrix.of ![![0, 1, -1], ![0, -2, 2]]
/-- Explicit rank-`2` Smith factorization of `coupledBoundary` with invariant factors `![3, 6]`. -/
def smithThreeSix : SmithFactorization 3 3 2 :=
  { leftUni := coupledLeftUni, rightUni := coupledRightUni, invFactor := ![3, 6] }
/-- Concrete three-term integral chain step `ℤ³ →[coupledBoundary] ℤ³ →[outgoingTwo] ℤ²`. -/
def chainStepTwo : IntegralChainStep 3 3 2 :=
  { incoming := coupledBoundary, outgoing := outgoingTwo }
/-- Nonsingular `2 × 2` minor selection `(rows = ![0, 1], cols = ![0, 2])` on `coupledBoundary`. -/
def minorSelTwo : MinorSelection 3 3 2 := { rowIdx := ![0, 1], colIdx := ![0, 2] }
/-- `shearLeftUni` and `shearRightUni` both have determinant `1`. -/
theorem shearUni_det_eq_one : Matrix.det shearLeftUni = 1 ∧ Matrix.det shearRightUni = 1 :=
  ⟨by simp [shearLeftUni, Matrix.det_fin_three], by simp [shearRightUni, Matrix.det_fin_two]⟩
/-- Column squared norms `(8, 104)` and full Gram determinant `432` of `shearBoundary`. -/
theorem shearBoundary_gram_values :
    colNormSq shearBoundary 0 = 8 ∧
      colNormSq shearBoundary 1 = 104 ∧ (intGramMat shearBoundary).det = 432 :=
  ⟨by simp [colNormSq, shearBoundary, Fin.sum_univ_three],
   by simp [colNormSq, shearBoundary, Fin.sum_univ_three],
   by simp [intGramMat, shearBoundary, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_three]⟩
/-- `smithTwoSix` reconstructs `shearBoundary` with invariant-factor product `12`. -/
theorem smithTwoSix_reconstructs :
    smithMatrix smithTwoSix = shearBoundary ∧ invFactorProd smithTwoSix = 12 := by
  refine ⟨?_, by simp [invFactorProd, smithTwoSix, Fin.prod_univ_two]⟩
  ext i j
  rw [smithMatrix, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
  unfold smithTwoSix shearLeftUni shearRightUni smithDiagMat shearBoundary
  revert i j
  exact fin_three_all (fin_two_all (by norm_num) (by norm_num))
    (fin_two_all (by norm_num) (by norm_num)) (fin_two_all (by norm_num) (by norm_num))
/-- `smithTwoSix` is a full Smith normal form factorization of `shearBoundary`. -/
theorem smithTwoSix_isSmithFactor :
    IsUnimodularFactor shearBoundary smithTwoSix ∧
      HasPosFactors smithTwoSix ∧ IsSmithFactor shearBoundary smithTwoSix := by
  obtain ⟨hdL, hdR⟩ := shearUni_det_eq_one
  have hU : IsUnimodularFactor shearBoundary smithTwoSix :=
    ⟨hdL.symm ▸ isUnit_one, hdR.symm ▸ isUnit_one, smithTwoSix_reconstructs.1.symm⟩
  have hpos : HasPosFactors smithTwoSix :=
    ⟨by norm_num, by norm_num, fin_two_all (by simp [smithTwoSix]) (by simp [smithTwoSix])⟩
  have hdiv : IsDivisibleChain smithTwoSix.invFactor :=
    fin_two_all
      (fin_two_all (fun _ ↦ by simp [smithTwoSix]) (fun _ ↦ ⟨3, by simp [smithTwoSix]⟩))
      (fin_two_all (fun h ↦ by simp at h) (fun _ ↦ by simp [smithTwoSix]))
  exact ⟨hU, hpos, ⟨hU, hpos, hdiv⟩⟩
/-- The invariant factors `![2, 6]` of `smithTwoSix` satisfy `IsDivisibleChain`. -/
theorem smithTwoSix_divisible : IsDivisibleChain smithTwoSix.invFactor :=
  smithTwoSix_isSmithFactor.2.2.2.2
/-- `chainStepOne` satisfies `outgoingOne 0 0 = 1` and `outgoingOne * shearBoundary = 0`. -/
theorem chainStepOne_isChain : outgoingOne 0 0 = 1 ∧ IsChainStep chainStepOne := by
  refine ⟨rfl, ?_⟩
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  unfold chainStepOne outgoingOne shearBoundary
  revert i j
  exact fin_two_all (fin_two_all (by norm_num) (by norm_num))
    (fin_two_all (by norm_num) (by norm_num))
/-- `minorSelOne` selects a nonsingular `2 × 2` minor of determinant `12` and Gram determinant
`432` on `shearBoundary`. -/
theorem minorSelOne_isNonsing :
    minorDet shearBoundary minorSelOne.rowIdx minorSelOne.colIdx = 12 ∧
      colGramDet shearBoundary minorSelOne.colIdx = 432 ∧
      IsNonsingMinor shearBoundary minorSelOne := by
  have hdet : minorDet shearBoundary minorSelOne.rowIdx minorSelOne.colIdx = 12 := by
    rw [minorDet, minorSubmat, Matrix.det_fin_two]
    norm_num [shearBoundary, minorSelOne]
  have hgram : colGramDet shearBoundary minorSelOne.colIdx = 432 := by
    rw [colGramDet, Matrix.det_fin_two]
    simp only [intGramMat, colSubmat, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.submatrix_apply, id_eq, Fin.sum_univ_three]
    norm_num [shearBoundary, minorSelOne]
  exact ⟨hdet, hgram, ⟨finTwo_vec_inj (by simp), finTwo_vec_inj (by simp), by omega⟩⟩
/-- Exact torsion order `12` and sharp Gabber Gram bound on `chainStepOne`. -/
theorem chainStepOne_torsion_and_bound :
    torsionOrder chainStepOne = 12 ∧
      (torsionOrder chainStepOne : ℝ) ≤
        Real.sqrt (colGramDet shearBoundary minorSelOne.colIdx : ℝ) ∧
      Real.sqrt (colGramDet shearBoundary minorSelOne.colIdx : ℝ) ≤
        ∏ t : Fin 2, colEuclidNorm shearBoundary (minorSelOne.colIdx t) := by
  have hord : torsionOrder chainStepOne = 12 := by
    rw [torsionOrder_eq_cokerTorsionCard chainStepOne_isChain.2]
    change cokerTorsionCard shearBoundary = 12
    rw [(cokerTorsionCard_eq_invFactorProd smithTwoSix_isSmithFactor.1
      smithTwoSix_isSmithFactor.2.1).2, smithTwoSix_reconstructs.2]
  have hpos : 0 < colGramDet chainStepOne.incoming minorSelOne.colIdx := by
    change 0 < colGramDet shearBoundary minorSelOne.colIdx
    rw [minorSelOne_isNonsing.2.1]
    norm_num
  have hbd := gabber_gram_sqrt_torsion_bound chainStepOne_isChain.2 smithTwoSix_isSmithFactor.1
    smithTwoSix_isSmithFactor.2.1 hpos
  exact ⟨hord, hbd.1, hbd.2⟩
/-- `coupledLeftUni` and `coupledRightUni` both have determinant `1`. -/
theorem coupledUni_det_eq_one : Matrix.det coupledLeftUni = 1 ∧ Matrix.det coupledRightUni = 1 :=
  ⟨by simp [coupledLeftUni, Matrix.det_fin_three], by simp [coupledRightUni, Matrix.det_fin_three]⟩
/-- Column squared norms `(27, 171, 72)` of the rank-`2` `3 × 3` matrix `coupledBoundary`. -/
theorem coupledBoundary_colNormSq :
    colNormSq coupledBoundary 0 = 27 ∧
      colNormSq coupledBoundary 1 = 171 ∧ colNormSq coupledBoundary 2 = 72 :=
  ⟨by simp [colNormSq, coupledBoundary, Fin.sum_univ_three],
   by simp [colNormSq, coupledBoundary, Fin.sum_univ_three],
   by simp [colNormSq, coupledBoundary, Fin.sum_univ_three]⟩
/-- `smithThreeSix` reconstructs `coupledBoundary` with invariant-factor product `18`. -/
theorem smithThreeSix_reconstructs :
    smithMatrix smithThreeSix = coupledBoundary ∧ invFactorProd smithThreeSix = 18 := by
  refine ⟨?_, by simp [invFactorProd, smithThreeSix, Fin.prod_univ_two]⟩
  ext i j
  rw [smithMatrix, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  unfold smithThreeSix coupledLeftUni coupledRightUni smithDiagMat coupledBoundary
  revert i j
  exact fin_three_all (fin_three_all (by norm_num) (by norm_num) (by norm_num))
    (fin_three_all (by norm_num) (by norm_num) (by norm_num))
    (fin_three_all (by norm_num) (by norm_num) (by norm_num))
/-- `smithThreeSix` is a full Smith normal form factorization of `coupledBoundary`. -/
theorem smithThreeSix_isSmithFactor :
    IsUnimodularFactor coupledBoundary smithThreeSix ∧
      HasPosFactors smithThreeSix ∧ IsSmithFactor coupledBoundary smithThreeSix := by
  obtain ⟨hdL, hdR⟩ := coupledUni_det_eq_one
  have hU : IsUnimodularFactor coupledBoundary smithThreeSix :=
    ⟨hdL.symm ▸ isUnit_one, hdR.symm ▸ isUnit_one, smithThreeSix_reconstructs.1.symm⟩
  have hpos : HasPosFactors smithThreeSix :=
    ⟨by norm_num, by norm_num, fin_two_all (by simp [smithThreeSix]) (by simp [smithThreeSix])⟩
  have hdiv : IsDivisibleChain smithThreeSix.invFactor :=
    fin_two_all
      (fin_two_all (fun _ ↦ by simp [smithThreeSix]) (fun _ ↦ ⟨2, by simp [smithThreeSix]⟩))
      (fin_two_all (fun h ↦ by simp at h) (fun _ ↦ by simp [smithThreeSix]))
  exact ⟨hU, hpos, ⟨hU, hpos, hdiv⟩⟩
/-- The invariant factors `![3, 6]` of `smithThreeSix` satisfy `IsDivisibleChain`. -/
theorem smithThreeSix_divisible : IsDivisibleChain smithThreeSix.invFactor :=
  smithThreeSix_isSmithFactor.2.2.2.2
/-- `chainStepTwo` satisfies `outgoingTwo 0 1 = 1` and `outgoingTwo * coupledBoundary = 0`. -/
theorem chainStepTwo_isChain : outgoingTwo 0 1 = 1 ∧ IsChainStep chainStepTwo := by
  refine ⟨rfl, ?_⟩
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  unfold chainStepTwo outgoingTwo coupledBoundary
  revert i j
  exact fin_two_all (fin_three_all (by norm_num) (by norm_num) (by norm_num))
    (fin_three_all (by norm_num) (by norm_num) (by norm_num))
/-- `minorSelTwo` selects a nonsingular `2 × 2` minor of determinant `18` and Gram determinant
`648 = 18² · 2` on `coupledBoundary`. -/
theorem minorSelTwo_isNonsing :
    minorDet coupledBoundary minorSelTwo.rowIdx minorSelTwo.colIdx = 18 ∧
      colGramDet coupledBoundary minorSelTwo.colIdx = 648 ∧
      IsNonsingMinor coupledBoundary minorSelTwo := by
  have hdet : minorDet coupledBoundary minorSelTwo.rowIdx minorSelTwo.colIdx = 18 := by
    rw [minorDet, minorSubmat, Matrix.det_fin_two]
    norm_num [coupledBoundary, minorSelTwo]
  have hgram : colGramDet coupledBoundary minorSelTwo.colIdx = 648 := by
    rw [colGramDet, Matrix.det_fin_two]
    simp only [intGramMat, colSubmat, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.submatrix_apply, id_eq, Fin.sum_univ_three]
    norm_num [coupledBoundary, minorSelTwo]
  exact ⟨hdet, hgram, ⟨finTwo_vec_inj (by simp), finTwo_vec_inj (by simp), by omega⟩⟩
/-- Exact torsion order `18` and sharp Gabber Gram bound on `chainStepTwo`. -/
theorem chainStepTwo_torsion_and_bound :
    torsionOrder chainStepTwo = 18 ∧
      (torsionOrder chainStepTwo : ℝ) ≤
        Real.sqrt (colGramDet coupledBoundary minorSelTwo.colIdx : ℝ) ∧
      Real.sqrt (colGramDet coupledBoundary minorSelTwo.colIdx : ℝ) ≤
        ∏ t : Fin 2, colEuclidNorm coupledBoundary (minorSelTwo.colIdx t) := by
  have hord : torsionOrder chainStepTwo = 18 := by
    rw [torsionOrder_eq_cokerTorsionCard chainStepTwo_isChain.2]
    change cokerTorsionCard coupledBoundary = 18
    rw [(cokerTorsionCard_eq_invFactorProd smithThreeSix_isSmithFactor.1
      smithThreeSix_isSmithFactor.2.1).2, smithThreeSix_reconstructs.2]
  have hpos : 0 < colGramDet chainStepTwo.incoming minorSelTwo.colIdx := by
    change 0 < colGramDet coupledBoundary minorSelTwo.colIdx
    rw [minorSelTwo_isNonsing.2.1]
    norm_num
  have hbd := gabber_gram_sqrt_torsion_bound chainStepTwo_isChain.2 smithThreeSix_isSmithFactor.1
    smithThreeSix_isSmithFactor.2.1 hpos
  exact ⟨hord, hbd.1, hbd.2⟩

end Algebra.KTheory.GabberSmithTorsn

end
