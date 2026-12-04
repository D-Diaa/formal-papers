module

public import PaperLib.Analysis.Matrix.LowRankTangent
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Low-Rank Spectral Gaps, Upper Off-Diagonal Norms, and Poincaré Separation

Reusable matrix spectral theory for finite real matrices under standard Lean axioms, built on top
of `Mathlib`'s Euclidean matrix operators and Hermitian spectrum, `TauCeti`'s Courant–Fischer and
interlacing APIs, and `PaperLib`'s orthonormal-column, spectral-norm, and Frobenius-norm
modules inside `namespace Matrix`.

## Main declarations

* `Matrix.minAbsEigenval`, `Matrix.maxAbsEigenval`, `Matrix.reducedConditionNumber`,
  `Matrix.indexEigenGap`, `Matrix.minIndexEigenGap`: extreme eigenvalue magnitudes, reduced
  condition number, individual spectral gaps, and global minimum spectral gap for `lam : Fin r → ℝ`.
* `Matrix.upperOffDiag`, `Matrix.matrixFrobNorm_upperOffDiag_sq`,
  `Matrix.matrixFrobNorm_sq_eq_diag_add_two_mul_upperOffDiag`: strictly upper off-diagonal
  projection and the Hermitian Frobenius norm decomposition into diagonal and upper off-diagonal
  parts.
* `Matrix.dropCol`, `Matrix.IsOrthonormalCols.dropCol`,
  `Matrix.mul_transpose_eq_vecMulVec_add_dropCol`: column deletion for orthonormal frames and
  rank-one projection splitting.
* `Matrix.isHermitian_mul_diagonal_mul_transpose`, `Matrix.mul_diagonal_mul_transpose_mul_self`,
  `Matrix.mul_diagonal_mul_transpose_mul_compl`,
  `Matrix.compl_transpose_mul_diagonal_mul_transpose`,
  `Matrix.mul_diagonal_mul_transpose_mulVec_col`, `Matrix.rank_mul_diagonal_mul_transpose_le`,
  `Matrix.rank_mul_diagonal_mul_transpose_eq`, `Matrix.spectralNorm_diagonal`,
  `Matrix.spectralNorm_mul_diagonal_mul_transpose`, `Matrix.norm_sq_transpose_mulVec_add_compl`:
  algebraic, rank, spectral-norm, and orthogonal-decomposition identities for low-rank symmetric
  signal matrices `U * diagonal lam * Uᵀ`.
* `Matrix.IsHermitian.conj_isOrthonormalCols`, `Matrix.IsHermitian.poincareSeparation_le`,
  `Matrix.IsHermitian.le_poincareSeparation`: the Poincaré separation theorem for Hermitian
  compressions `Qᵀ * A * Q` by matrices with orthonormal columns.
* `Matrix.lowRankSpectrum_rankTwo_witness`: concrete `3 × 3` rank-2 symmetric witness with
  distinct nonzero eigenvalues exercising all main constructions and bounds.
-/

public section

open scoped InnerProductSpace Matrix

namespace Matrix

/-! ### Private Helpers -/

section PrivateHelpers

private theorem erase_univ_nonempty_of_two_le {r : ℕ} (hr : 2 ≤ r) (j : Fin r) :
    (Finset.univ.erase j : Finset (Fin r)).Nonempty := by
  rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
  omega

private theorem toEuclideanLin_coord_aux {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (i : m) :
    (A.toEuclideanLin x).ofLp i = (A *ᵥ x.ofLp) i := rfl

private theorem mul_toEuclideanLin_aux {l m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private theorem one_toEuclideanLin_aux {m : Type*} [Fintype m] [DecidableEq m]
    (x : EuclideanSpace ℝ m) : (1 : Matrix m m ℝ).toEuclideanLin x = x := by
  ext i
  exact congrFun (Matrix.one_mulVec x.ofLp) i

private theorem inner_toEuclideanLin_transpose_aux {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  have hconj : Aᵀ = Aᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private noncomputable def isometryOfOrthonormalCols {n m : ℕ} {Q : Matrix (Fin n) (Fin m) ℝ}
    (hQ : Q.IsOrthonormalCols) :
    EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  Q.toEuclideanLin.isometryOfInner fun x y ↦ by
    rw [inner_toEuclideanLin_transpose_aux, ← mul_toEuclideanLin_aux,
      isOrthonormalCols_iff.mp hQ, one_toEuclideanLin_aux]

private theorem isometryOfOrthonormalCols_apply {n m : ℕ} {Q : Matrix (Fin n) (Fin m) ℝ}
    (hQ : Q.IsOrthonormalCols) (x : EuclideanSpace ℝ (Fin m)) :
    isometryOfOrthonormalCols hQ x = Q.toEuclideanLin x := rfl

private theorem real_hermitian_eq_transpose {n : Type*} {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    Aᵀ = A := by
  have h : Aᵀ = Aᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [h, hA.eq]

private theorem norm_sq_toLp_two_eq_dotProduct {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = dotProduct v v := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, sq]

private theorem dotProduct_transpose_mulVec_self {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (a : m → ℝ) :
    dotProduct (Mᵀ *ᵥ a) (Mᵀ *ᵥ a) = dotProduct a ((M * Mᵀ) *ᵥ a) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, dotProduct_comm]

end PrivateHelpers

/-! ### 1. Extreme Eigenvalue Magnitudes, Reduced Condition Number, and Eigenvalue Gaps -/

section EigenvalueGaps

/-- Minimum absolute value among the entries of `lam : Fin r → ℝ`, or `0` when `r = 0`. -/
noncomputable def minAbsEigenval {r : ℕ} (lam : Fin r → ℝ) : ℝ :=
  if h : 0 < r then
    (Finset.univ : Finset (Fin r)).inf' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i ↦ |lam i|)
  else 0

/-- Definitional expansion of `Matrix.minAbsEigenval`. -/
theorem minAbsEigenval_def {r : ℕ} (lam : Fin r → ℝ) :
    minAbsEigenval lam =
      if h : 0 < r then
        (Finset.univ : Finset (Fin r)).inf' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i ↦ |lam i|)
      else 0 := by rfl

/-- In dimension `0`, `minAbsEigenval` vanishes. -/
@[simp] theorem minAbsEigenval_zero_dim (lam : Fin 0 → ℝ) : minAbsEigenval lam = 0 := by
  rw [minAbsEigenval_def]
  simp

/-- Maximum absolute value among the entries of `lam : Fin r → ℝ`, or `0` when `r = 0`. -/
noncomputable def maxAbsEigenval {r : ℕ} (lam : Fin r → ℝ) : ℝ :=
  if h : 0 < r then
    (Finset.univ : Finset (Fin r)).sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i ↦ |lam i|)
  else 0

/-- Definitional expansion of `Matrix.maxAbsEigenval`. -/
theorem maxAbsEigenval_def {r : ℕ} (lam : Fin r → ℝ) :
    maxAbsEigenval lam =
      if h : 0 < r then
        (Finset.univ : Finset (Fin r)).sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i ↦ |lam i|)
      else 0 := by rfl

/-- In dimension `0`, `maxAbsEigenval` vanishes. -/
@[simp] theorem maxAbsEigenval_zero_dim (lam : Fin 0 → ℝ) : maxAbsEigenval lam = 0 := by
  rw [maxAbsEigenval_def]
  simp

/-- Reduced condition number `max_i |lam i| / min_i |lam i|` of a spectrum `lam : Fin r → ℝ`. -/
noncomputable def reducedConditionNumber {r : ℕ} (lam : Fin r → ℝ) : ℝ :=
  maxAbsEigenval lam / minAbsEigenval lam

/-- Definitional expansion of `Matrix.reducedConditionNumber`. -/
theorem reducedConditionNumber_def {r : ℕ} (lam : Fin r → ℝ) :
    reducedConditionNumber lam = maxAbsEigenval lam / minAbsEigenval lam := by rfl

/-- Spectral gap around index `j`: `min_{k ≠ j} |lam j - lam k|` when `2 ≤ r`, and `|lam j|` when
`r = 1`. -/
noncomputable def indexEigenGap {r : ℕ} (lam : Fin r → ℝ) (j : Fin r) : ℝ :=
  if h : (Finset.univ.erase j : Finset (Fin r)).Nonempty then
    (Finset.univ.erase j).inf' h (fun k ↦ |lam j - lam k|)
  else |lam j|

/-- Definitional expansion of `Matrix.indexEigenGap`. -/
theorem indexEigenGap_def {r : ℕ} (lam : Fin r → ℝ) (j : Fin r) :
    indexEigenGap lam j =
      if h : (Finset.univ.erase j : Finset (Fin r)).Nonempty then
        (Finset.univ.erase j).inf' h (fun k ↦ |lam j - lam k|)
      else |lam j| := by rfl

/-- Minimum spectral gap across all indices `j : Fin r`, or `0` when `r = 0`. -/
noncomputable def minIndexEigenGap {r : ℕ} (lam : Fin r → ℝ) : ℝ :=
  if h : 0 < r then
    (Finset.univ : Finset (Fin r)).inf' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (indexEigenGap lam)
  else 0

/-- Definitional expansion of `Matrix.minIndexEigenGap`. -/
theorem minIndexEigenGap_def {r : ℕ} (lam : Fin r → ℝ) :
    minIndexEigenGap lam =
      if h : 0 < r then
        (Finset.univ : Finset (Fin r)).inf' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (indexEigenGap lam)
      else 0 := by rfl

/-- In dimension `0`, `minIndexEigenGap` vanishes. -/
@[simp] theorem minIndexEigenGap_zero_dim (lam : Fin 0 → ℝ) : minIndexEigenGap lam = 0 := by
  rw [minIndexEigenGap_def]
  simp

/-- `minAbsEigenval lam` is always nonnegative. -/
theorem minAbsEigenval_nonneg {r : ℕ} (lam : Fin r → ℝ) : 0 ≤ minAbsEigenval lam := by
  rw [minAbsEigenval_def]
  split_ifs with h
  · exact Finset.le_inf' _ _ fun i _ ↦ abs_nonneg (lam i)
  · exact le_rfl

/-- `minAbsEigenval lam` is bounded above by `|lam i|` for every index `i`. -/
theorem minAbsEigenval_le {r : ℕ} (lam : Fin r → ℝ) (i : Fin r) :
    minAbsEigenval lam ≤ |lam i| := by
  have hr : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; exact i.elim0)
  rw [minAbsEigenval_def]
  split_ifs
  exact Finset.inf'_le (fun j ↦ |lam j|) (Finset.mem_univ i)

/-- Characterization of lower bounds on `minAbsEigenval lam` when `0 < r`. -/
theorem le_minAbsEigenval_iff {r : ℕ} {lam : Fin r → ℝ} (hr : 0 < r) {c : ℝ} :
    c ≤ minAbsEigenval lam ↔ ∀ i : Fin r, c ≤ |lam i| := by
  rw [minAbsEigenval_def]
  split_ifs
  exact ⟨fun hc i ↦ hc.trans (Finset.inf'_le _ (Finset.mem_univ i)),
    fun hc ↦ Finset.le_inf' _ _ fun i _ ↦ hc i⟩

/-- `maxAbsEigenval lam` is always nonnegative. -/
theorem maxAbsEigenval_nonneg {r : ℕ} (lam : Fin r → ℝ) : 0 ≤ maxAbsEigenval lam := by
  rw [maxAbsEigenval_def]
  split_ifs with h
  · exact le_trans (abs_nonneg (lam ⟨0, h⟩))
      (Finset.le_sup' (fun j ↦ |lam j|) (Finset.mem_univ ⟨0, h⟩))
  · exact le_rfl

/-- `|lam i|` is bounded above by `maxAbsEigenval lam` for every index `i`. -/
theorem le_maxAbsEigenval {r : ℕ} (lam : Fin r → ℝ) (i : Fin r) :
    |lam i| ≤ maxAbsEigenval lam := by
  have hr : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; exact i.elim0)
  rw [maxAbsEigenval_def]
  split_ifs
  exact Finset.le_sup' (fun j ↦ |lam j|) (Finset.mem_univ i)

/-- Characterization of upper bounds on `maxAbsEigenval lam` when `0 < r`. -/
theorem maxAbsEigenval_le_iff {r : ℕ} {lam : Fin r → ℝ} (hr : 0 < r) {c : ℝ} :
    maxAbsEigenval lam ≤ c ↔ ∀ i : Fin r, |lam i| ≤ c := by
  rw [maxAbsEigenval_def]
  split_ifs
  exact ⟨fun hc i ↦ (Finset.le_sup' (fun j ↦ |lam j|) (Finset.mem_univ i)).trans hc,
    fun hc ↦ Finset.sup'_le _ _ fun i _ ↦ hc i⟩

/-- `minAbsEigenval lam` never exceeds `maxAbsEigenval lam`. -/
theorem minAbsEigenval_le_maxAbsEigenval {r : ℕ} (lam : Fin r → ℝ) :
    minAbsEigenval lam ≤ maxAbsEigenval lam := by
  by_cases hr : 0 < r
  · exact (minAbsEigenval_le lam ⟨0, hr⟩).trans (le_maxAbsEigenval lam ⟨0, hr⟩)
  · rw [minAbsEigenval_def, maxAbsEigenval_def]
    simp [hr]

/-- `reducedConditionNumber lam` is always nonnegative. -/
theorem reducedConditionNumber_nonneg {r : ℕ} (lam : Fin r → ℝ) :
    0 ≤ reducedConditionNumber lam :=
  div_nonneg (maxAbsEigenval_nonneg lam) (minAbsEigenval_nonneg lam)

/-- When `0 < r` and `0 < minAbsEigenval lam`, the reduced condition number is at least `1`. -/
theorem one_le_reducedConditionNumber {r : ℕ} {lam : Fin r → ℝ} (hr : 0 < r)
    (hpos : 0 < minAbsEigenval lam) : 1 ≤ reducedConditionNumber lam := by
  rw [reducedConditionNumber_def, one_le_div hpos]
  exact (minAbsEigenval_le lam ⟨0, hr⟩).trans (le_maxAbsEigenval lam ⟨0, hr⟩)

/-- For `0 < r`, `minAbsEigenval lam` is strictly positive iff every entry `lam i` is nonzero. -/
theorem minAbsEigenval_pos_iff {r : ℕ} {lam : Fin r → ℝ} (hr : 0 < r) :
    0 < minAbsEigenval lam ↔ ∀ i : Fin r, lam i ≠ 0 := by
  rw [minAbsEigenval_def]
  split_ifs
  exact ⟨fun hpos i ↦ abs_pos.mp (lt_of_lt_of_le hpos (Finset.inf'_le _ (Finset.mem_univ i))),
    fun hne ↦ (Finset.lt_inf'_iff _).mpr fun i _ ↦ abs_pos.mpr (hne i)⟩

/-- `indexEigenGap lam j` is always nonnegative. -/
theorem indexEigenGap_nonneg {r : ℕ} (lam : Fin r → ℝ) (j : Fin r) :
    0 ≤ indexEigenGap lam j := by
  rw [indexEigenGap_def]
  split_ifs with h
  · exact Finset.le_inf' _ _ fun k _ ↦ abs_nonneg _
  · exact abs_nonneg _

/-- For `r = 1`, `indexEigenGap lam j` equals `|lam j|`. -/
@[simp] theorem indexEigenGap_fin_one (lam : Fin 1 → ℝ) (j : Fin 1) :
    indexEigenGap lam j = |lam j| := by
  rw [indexEigenGap_def]
  split_ifs with h
  · obtain ⟨k, hk⟩ := h
    exact ((Finset.mem_erase.mp hk).1 (Subsingleton.elim k j)).elim
  · rfl

/-- For any distinct index `k ≠ j`, `indexEigenGap lam j ≤ |lam j - lam k|`. -/
theorem indexEigenGap_le_abs_sub {r : ℕ} (lam : Fin r → ℝ) {j k : Fin r} (hkj : k ≠ j) :
    indexEigenGap lam j ≤ |lam j - lam k| := by
  have hkmem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩
  have hne : (Finset.univ.erase j : Finset (Fin r)).Nonempty := ⟨k, hkmem⟩
  rw [indexEigenGap_def]
  split_ifs
  exact Finset.inf'_le (fun l ↦ |lam j - lam l|) hkmem

/-- Characterization of lower bounds on `indexEigenGap lam j` when `2 ≤ r`. -/
theorem le_indexEigenGap_iff_of_two_le {r : ℕ} {lam : Fin r → ℝ} (hr : 2 ≤ r) (j : Fin r)
    {c : ℝ} : c ≤ indexEigenGap lam j ↔ ∀ k : Fin r, k ≠ j → c ≤ |lam j - lam k| := by
  have hne := erase_univ_nonempty_of_two_le hr j
  rw [indexEigenGap_def]
  split_ifs
  exact ⟨fun hc k hkj ↦ hc.trans (Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)),
    fun hc ↦ Finset.le_inf' _ _ fun k hk ↦ hc k (Finset.mem_erase.mp hk).1⟩

/-- For `2 ≤ r`, `indexEigenGap lam j` is strictly positive iff `lam j` is distinct from all
other entries `lam k` (`k ≠ j`). -/
theorem indexEigenGap_pos_iff_of_two_le {r : ℕ} {lam : Fin r → ℝ} (hr : 2 ≤ r) (j : Fin r) :
    0 < indexEigenGap lam j ↔ ∀ k ≠ j, lam j ≠ lam k := by
  have hne := erase_univ_nonempty_of_two_le hr j
  rw [indexEigenGap_def]
  split_ifs
  constructor
  · intro hpos k hkj
    have hlt : 0 < |lam j - lam k| :=
      lt_of_lt_of_le hpos (Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩))
    exact sub_ne_zero.mp (abs_pos.mp hlt)
  · intro hne_val
    exact (Finset.lt_inf'_iff _).mpr fun k hk ↦
      abs_pos.mpr (sub_ne_zero.mpr (hne_val k (Finset.mem_erase.mp hk).1))

/-- `minIndexEigenGap lam` is always nonnegative. -/
theorem minIndexEigenGap_nonneg {r : ℕ} (lam : Fin r → ℝ) : 0 ≤ minIndexEigenGap lam := by
  rw [minIndexEigenGap_def]
  split_ifs with h
  · exact Finset.le_inf' _ _ fun j _ ↦ indexEigenGap_nonneg lam j
  · exact le_rfl

/-- `minIndexEigenGap lam` is bounded above by `indexEigenGap lam j` for every `j`. -/
theorem minIndexEigenGap_le {r : ℕ} (lam : Fin r → ℝ) (j : Fin r) :
    minIndexEigenGap lam ≤ indexEigenGap lam j := by
  have hr : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; exact j.elim0)
  rw [minIndexEigenGap_def]
  split_ifs
  exact Finset.inf'_le (indexEigenGap lam) (Finset.mem_univ j)

/-- Characterization of lower bounds on `minIndexEigenGap lam` when `0 < r`. -/
theorem le_minIndexEigenGap_iff {r : ℕ} {lam : Fin r → ℝ} (hr : 0 < r) {c : ℝ} :
    c ≤ minIndexEigenGap lam ↔ ∀ j : Fin r, c ≤ indexEigenGap lam j := by
  rw [minIndexEigenGap_def]
  split_ifs
  exact ⟨fun hc j ↦ hc.trans (Finset.inf'_le _ (Finset.mem_univ j)),
    fun hc ↦ Finset.le_inf' _ _ fun j _ ↦ hc j⟩

/-- For `2 ≤ r`, `minIndexEigenGap lam` is strictly positive iff `lam` is injective (all entries
are pairwise distinct). -/
theorem minIndexEigenGap_pos_iff_of_two_le {r : ℕ} {lam : Fin r → ℝ} (hr : 2 ≤ r) :
    0 < minIndexEigenGap lam ↔ Function.Injective lam := by
  have hr0 : 0 < r := lt_of_lt_of_le Nat.two_pos hr
  rw [minIndexEigenGap_def]
  split_ifs
  constructor
  · intro hpos j k hjk
    have hj : 0 < indexEigenGap lam j :=
      lt_of_lt_of_le hpos (Finset.inf'_le _ (Finset.mem_univ j))
    by_contra hne
    exact ((indexEigenGap_pos_iff_of_two_le hr j).mp hj k (Ne.symm hne)) hjk
  · intro hinj
    exact (Finset.lt_inf'_iff _).mpr fun j _ ↦
      (indexEigenGap_pos_iff_of_two_le hr j).mpr fun k hkj hjk ↦ hkj (hinj hjk.symm)

/-- When `i ↦ |lam i|` is antitone and `0 < r`, `minAbsEigenval lam` is attained at the last
index `r - 1`. -/
theorem minAbsEigenval_eq_last {r : ℕ} {lam : Fin r → ℝ} (hr : 0 < r)
    (hanti : Antitone (fun i ↦ |lam i|)) :
    minAbsEigenval lam = |lam ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩| := by
  refine le_antisymm (minAbsEigenval_le lam ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩) ?_
  rw [le_minAbsEigenval_iff hr]
  intro i
  exact hanti (show i ≤ ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ from Nat.le_sub_one_of_lt i.2)

/-- When `i ↦ |lam i|` is antitone and `0 < r`, `maxAbsEigenval lam` is attained at index `0`. -/
theorem maxAbsEigenval_eq_zero {r : ℕ} {lam : Fin r → ℝ} (hr : 0 < r)
    (hanti : Antitone (fun i ↦ |lam i|)) : maxAbsEigenval lam = |lam ⟨0, hr⟩| := by
  refine le_antisymm ?_ (le_maxAbsEigenval lam ⟨0, hr⟩)
  rw [maxAbsEigenval_le_iff hr]
  intro i
  exact hanti (show ⟨0, hr⟩ ≤ i from Nat.zero_le i.1)

end EigenvalueGaps

/-! ### 2. Strictly Upper Off-Diagonal Projection and Hermitian Frobenius Norm Splitting -/

section UpperOffDiag

/-- Projection of a square matrix onto its strictly upper-triangular (upper off-diagonal) part. -/
def upperOffDiag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i < j then A i j else 0

/-- Definitional expansion of `Matrix.upperOffDiag`. -/
theorem upperOffDiag_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    upperOffDiag A = Matrix.of fun i j ↦ if i < j then A i j else 0 := by rfl

/-- Entrywise evaluation of `Matrix.upperOffDiag`. -/
@[simp] theorem upperOffDiag_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    upperOffDiag A i j = if i < j then A i j else 0 := by rfl

/-- Strictly above the diagonal (`i < j`), `upperOffDiag A i j = A i j`. -/
theorem upperOffDiag_apply_of_lt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n}
    (h : i < j) : upperOffDiag A i j = A i j := by
  simp [h]

/-- On or below the diagonal (`j ≤ i`), `upperOffDiag A i j = 0`. -/
theorem upperOffDiag_apply_of_ge {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n}
    (h : j ≤ i) : upperOffDiag A i j = 0 := by
  simp [not_lt_of_ge h]

/-- `upperOffDiag` maps the zero matrix to zero. -/
@[simp] theorem upperOffDiag_zero {n : ℕ} :
    upperOffDiag (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  ext i j
  simp

/-- `upperOffDiag` is additive. -/
@[simp] theorem upperOffDiag_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    upperOffDiag (A + B) = upperOffDiag A + upperOffDiag B := by
  ext i j
  simp only [upperOffDiag_apply, Matrix.add_apply]
  split_ifs <;> simp

/-- `upperOffDiag` is homogeneous under scalar multiplication. -/
@[simp] theorem upperOffDiag_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    upperOffDiag (c • A) = c • upperOffDiag A := by
  ext i j
  simp only [upperOffDiag_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- `upperOffDiag` is idempotent. -/
@[simp] theorem upperOffDiag_upperOffDiag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    upperOffDiag (upperOffDiag A) = upperOffDiag A := by
  ext i j
  simp only [upperOffDiag_apply]
  split_ifs <;> rfl

/-- Squared Frobenius norm of `upperOffDiag A` as the sum of squared strictly upper entries. -/
theorem matrixFrobNorm_upperOffDiag_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixFrobNorm (upperOffDiag A) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then A i j ^ 2 else 0 := by
  rw [matrixFrobNorm_sq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [upperOffDiag_apply, Real.norm_eq_abs, sq_abs]
  split_ifs <;> simp

/-- For any real symmetric (Hermitian) matrix `A`, the squared Frobenius norm splits as the sum of
squared diagonal entries plus twice the squared Frobenius norm of its strictly upper part. -/
theorem matrixFrobNorm_sq_eq_diag_add_two_mul_upperOffDiag {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    matrixFrobNorm A ^ 2 =
      (∑ i : Fin n, A i i ^ 2) + 2 * matrixFrobNorm (upperOffDiag A) ^ 2 := by
  have hsymm : ∀ i j : Fin n, A j i = A i j := fun i j ↦ by
    have := congrFun (congrFun (real_hermitian_eq_transpose hA) i) j
    simpa [Matrix.transpose_apply] using this
  have hsplit : ∀ i j : Fin n,
      ‖A i j‖ ^ 2 = (if i = j then A i j ^ 2 else 0) +
        (if i < j then A i j ^ 2 else 0) + (if j < i then A i j ^ 2 else 0) := by
    intro i j
    rw [Real.norm_eq_abs, sq_abs]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [ne_of_lt hij, hij, not_lt_of_gt hij]
    · simp
    · simp [ne_of_gt hji, not_lt_of_gt hji, hji]
  have hlower :
      (∑ i : Fin n, ∑ j : Fin n, if j < i then A i j ^ 2 else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i < j then A i j ^ 2 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsymm i j]
  have hdiag : (∑ i : Fin n, ∑ j : Fin n, if i = j then A i j ^ 2 else 0) =
      ∑ i : Fin n, A i i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  rw [matrixFrobNorm_sq, matrixFrobNorm_upperOffDiag_sq]
  calc ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2
      = ∑ i : Fin n, ∑ j : Fin n,
          ((if i = j then A i j ^ 2 else 0) + (if i < j then A i j ^ 2 else 0) +
            (if j < i then A i j ^ 2 else 0)) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit i j
    _ = (∑ i : Fin n, ∑ j : Fin n, if i = j then A i j ^ 2 else 0) +
          (∑ i : Fin n, ∑ j : Fin n, if i < j then A i j ^ 2 else 0) +
          (∑ i : Fin n, ∑ j : Fin n, if j < i then A i j ^ 2 else 0) := by
        simp only [Finset.sum_add_distrib]
    _ = (∑ i : Fin n, A i i ^ 2) +
          2 * ∑ i : Fin n, ∑ j : Fin n, if i < j then A i j ^ 2 else 0 := by
        rw [hdiag, hlower]
        ring

end UpperOffDiag

/-! ### 3. Column Deletion and Low-Rank Symmetric Eigendecomposition -/

section DropColAndLowRank

/-- Matrix obtained from `U : Matrix m (Fin (r + 1)) ℝ` by deleting column `k`. -/
def dropCol {m : Type*} {r : ℕ} (U : Matrix m (Fin (r + 1)) ℝ) (k : Fin (r + 1)) :
    Matrix m (Fin r) ℝ :=
  U.submatrix id (Fin.succAbove k)

/-- Definitional expansion of `Matrix.dropCol`. -/
theorem dropCol_def {m : Type*} {r : ℕ} (U : Matrix m (Fin (r + 1)) ℝ) (k : Fin (r + 1)) :
    dropCol U k = U.submatrix id (Fin.succAbove k) := by rfl

/-- Entrywise evaluation of `Matrix.dropCol`. -/
@[simp] theorem dropCol_apply {m : Type*} {r : ℕ} (U : Matrix m (Fin (r + 1)) ℝ)
    (k : Fin (r + 1)) (i : m) (j : Fin r) : dropCol U k i j = U i (k.succAbove j) := by rfl

/-- Deleting a column from an orthonormal-column matrix preserves column orthonormality. -/
theorem IsOrthonormalCols.dropCol {m : Type*} [Fintype m] {r : ℕ}
    {U : Matrix m (Fin (r + 1)) ℝ} (hU : U.IsOrthonormalCols) (k : Fin (r + 1)) :
    (Matrix.dropCol U k).IsOrthonormalCols := by
  rw [isOrthonormalCols_iff] at hU ⊢
  ext a b
  have hab := congrFun (congrFun hU (k.succAbove a)) (k.succAbove b)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
    k.succAbove_right_injective.eq_iff] at hab ⊢
  exact hab

/-- Rank-one splitting of the orthogonal projector `U * Uᵀ` along column `k` and the remaining
columns `dropCol U k`. -/
theorem mul_transpose_eq_vecMulVec_add_dropCol {m : Type*} {r : ℕ}
    (U : Matrix m (Fin (r + 1)) ℝ) (k : Fin (r + 1)) :
    U * Uᵀ = vecMulVec (fun i ↦ U i k) (fun i ↦ U i k) +
      dropCol U k * (dropCol U k)ᵀ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply,
    Matrix.vecMulVec_apply, dropCol_apply]
  exact Fin.sum_univ_succAbove (fun a ↦ U i a * U j a) k

/-- A real low-rank symmetric matrix `U * diagonal lam * Uᵀ` is Hermitian. -/
theorem isHermitian_mul_diagonal_mul_transpose {m n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix m n ℝ) (lam : n → ℝ) : (U * diagonal lam * Uᵀ).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_comm,
    mul_left_comm]

/-- Right action of `U * diagonal lam * Uᵀ` on `U` when `U` has orthonormal columns. -/
theorem mul_diagonal_mul_transpose_mul_self {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {U : Matrix m n ℝ} (hU : U.IsOrthonormalCols) (lam : n → ℝ) :
    (U * diagonal lam * Uᵀ) * U = U * diagonal lam := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, isOrthonormalCols_iff.mp hU, Matrix.mul_one]

/-- Right annihilation of an orthogonal complement `U_perp` by `U * diagonal lam * Uᵀ`. -/
theorem mul_diagonal_mul_transpose_mul_compl {m n s : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {U : Matrix m n ℝ} {U_perp : Matrix m s ℝ}
    (hUV : Uᵀ * U_perp = 0) (lam : n → ℝ) :
    (U * diagonal lam * Uᵀ) * U_perp = 0 := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hUV, Matrix.mul_zero, Matrix.mul_zero]

/-- Left annihilation of `U * diagonal lam * Uᵀ` by `U_perpᵀ` when `Uᵀ * U_perp = 0`. -/
theorem compl_transpose_mul_diagonal_mul_transpose {m n s : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {U : Matrix m n ℝ} {U_perp : Matrix m s ℝ}
    (hUV : Uᵀ * U_perp = 0) (lam : n → ℝ) :
    U_perpᵀ * (U * diagonal lam * Uᵀ) = 0 := by
  have hVU : U_perpᵀ * U = 0 := by
    have := congrArg Matrix.transpose hUV
    simpa [Matrix.transpose_mul] using this
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hVU, Matrix.zero_mul, Matrix.zero_mul]

/-- Each column `k` of `U` is an eigenvector of `U * diagonal lam * Uᵀ` with eigenvalue `lam k`. -/
theorem mul_diagonal_mul_transpose_mulVec_col {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {U : Matrix m n ℝ} (hU : U.IsOrthonormalCols) (lam : n → ℝ) (k : n) :
    (U * diagonal lam * Uᵀ) *ᵥ (fun i ↦ U i k) = lam k • (fun i ↦ U i k) := by
  have hcol : Uᵀ *ᵥ (fun j ↦ U j k) = Pi.single k (1 : ℝ) := by
    ext a
    have ha := congrFun (congrFun (isOrthonormalCols_iff.mp hU) a) k
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply, Pi.single_apply, eq_comm] using ha
  ext i
  rw [← Matrix.mulVec_mulVec, hcol, ← Matrix.mulVec_mulVec]
  simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply, mul_comm]

/-- A real symmetric matrix of the form `U * diagonal lam * Uᵀ` with `r` columns has rank at
most `r`. -/
theorem rank_mul_diagonal_mul_transpose_le {m : Type*} [Fintype m] {r : ℕ}
    (U : Matrix m (Fin r) ℝ) (lam : Fin r → ℝ) :
    (U * diagonal lam * Uᵀ).rank ≤ r := by
  calc (U * diagonal lam * Uᵀ).rank
      ≤ (U * diagonal lam).rank := Matrix.rank_mul_le_left _ _
    _ ≤ U.rank := Matrix.rank_mul_le_left _ _
    _ ≤ Module.finrank ℝ (Fin r → ℝ) := LinearMap.finrank_range_le U.mulVecLin
    _ = r := by simp

/-- When `U` has orthonormal columns and all `lam k` are nonzero, `U * diagonal lam * Uᵀ` has
exact rank `r`. -/
theorem rank_mul_diagonal_mul_transpose_eq {m : Type*} [Fintype m] {r : ℕ}
    {U : Matrix m (Fin r) ℝ} (hU : U.IsOrthonormalCols)
    {lam : Fin r → ℝ} (hlam : ∀ k, lam k ≠ 0) :
    (U * diagonal lam * Uᵀ).rank = r := by
  classical
  refine le_antisymm (rank_mul_diagonal_mul_transpose_le U lam) ?_
  have hdiag_inv :
      diagonal lam * diagonal (fun k ↦ (lam k)⁻¹) = (1 : Matrix (Fin r) (Fin r) ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [mul_inv_cancel₀ (hlam i)]
    · simp [hij]
  have hrank_diag : r ≤ (diagonal lam).rank := by
    have h1 : (1 : Matrix (Fin r) (Fin r) ℝ).rank = r := by
      simp [Matrix.rank_one]
    calc r = (1 : Matrix (Fin r) (Fin r) ℝ).rank := h1.symm
      _ = (diagonal lam * diagonal (fun k ↦ (lam k)⁻¹)).rank := by rw [hdiag_inv]
      _ ≤ (diagonal lam).rank := Matrix.rank_mul_le_left _ _
  have h1 : (U * diagonal lam * Uᵀ).rank = (diagonal lam * Uᵀ).rank := by
    rw [Matrix.mul_assoc]
    exact hU.rank_mul_left (diagonal lam * Uᵀ)
  have h2 : (diagonal lam * Uᵀ).rank = (U * diagonal lam).rank := by
    rw [← Matrix.rank_transpose (diagonal lam * Uᵀ), Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose]
  rw [h1, h2, hU.rank_mul_left (diagonal lam)]
  exact hrank_diag

/-- The spectral norm of a real diagonal matrix equals the maximum absolute diagonal entry. -/
theorem spectralNorm_diagonal {r : ℕ} (lam : Fin r → ℝ) :
    spectralNorm (diagonal lam) = maxAbsEigenval lam := by
  refine le_antisymm ?_ ?_
  · rw [spectralNorm_le_iff (maxAbsEigenval_nonneg lam)]
    intro x
    refine (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (maxAbsEigenval_nonneg lam) (norm_nonneg x))).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcoord : ((diagonal lam).toEuclideanLin x).ofLp i = lam i * x.ofLp i := by
      simp [toEuclideanLin_coord_aux, Matrix.mulVec_diagonal]
    rw [hcoord, Real.norm_eq_abs, abs_mul, mul_pow, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (le_maxAbsEigenval lam i) 2) (sq_nonneg _)
  · by_cases hr : 0 < r
    · rw [maxAbsEigenval_le_iff hr]
      intro i
      let v : Fin r → ℝ := Pi.single i (1 : ℝ)
      let e : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 v
      have he_norm : ‖e‖ = 1 := by
        have hsq : ‖e‖ ^ 2 = 1 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hterm : ∀ j : Fin r, ‖e.ofLp j‖ ^ 2 = if j = i then (1 : ℝ) else 0 := by
            intro j
            have hj : e.ofLp j = v j := rfl
            simp only [hj, v, Pi.single_apply]
            split_ifs <;> simp
          rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
          simp
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
      have hval : ‖(diagonal lam).toEuclideanLin e‖ = |lam i| := by
        have hsq : ‖(diagonal lam).toEuclideanLin e‖ ^ 2 = |lam i| ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hterm : ∀ j : Fin r,
              ‖((diagonal lam).toEuclideanLin e).ofLp j‖ ^ 2 =
                if j = i then |lam i| ^ 2 else 0 := by
            intro j
            have hj : ((diagonal lam).toEuclideanLin e).ofLp j =
                if j = i then lam i else 0 := by
              rw [toEuclideanLin_coord_aux, Matrix.mulVec_diagonal]
              change lam j * v j = if j = i then lam i else 0
              simp only [v, Pi.single_apply]
              split_ifs with hji
              · subst hji; simp
              · simp
            rw [hj]
            split_ifs <;> simp [Real.norm_eq_abs]
          rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
          simp
        exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq
      have hbound := norm_toEuclideanLin_le_spectralNorm (diagonal lam) e
      rwa [hval, he_norm, mul_one] at hbound
    · rw [maxAbsEigenval_def]
      simp [hr, spectralNorm_nonneg]

/-- When `U` has orthonormal columns, the spectral norm of `U * diagonal lam * Uᵀ` equals
`maxAbsEigenval lam`. -/
theorem spectralNorm_mul_diagonal_mul_transpose {m : Type*} [Fintype m] [DecidableEq m] {r : ℕ}
    {U : Matrix m (Fin r) ℝ} (hU : U.IsOrthonormalCols) (lam : Fin r → ℝ) :
    spectralNorm (U * diagonal lam * Uᵀ) = maxAbsEigenval lam := by
  rw [hU.spectralNorm_mul_transpose_right (U * diagonal lam),
    hU.spectralNorm_mul_left (diagonal lam), spectralNorm_diagonal]

/-- Pythagorean norm-squared identity for complementary projection factors satisfying
`U * Uᵀ + U_perp * U_perpᵀ = 1`. -/
theorem norm_sq_transpose_mulVec_add_compl {m n s : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype s] {U : Matrix m n ℝ} {U_perp : Matrix m s ℝ}
    (hsum : U * Uᵀ + U_perp * U_perpᵀ = 1) (a : m → ℝ) :
    ‖WithLp.toLp 2 (Uᵀ *ᵥ a)‖ ^ 2 + ‖WithLp.toLp 2 (U_perpᵀ *ᵥ a)‖ ^ 2 =
      ‖WithLp.toLp 2 a‖ ^ 2 := by
  rw [norm_sq_toLp_two_eq_dotProduct, norm_sq_toLp_two_eq_dotProduct,
    norm_sq_toLp_two_eq_dotProduct, dotProduct_transpose_mulVec_self U a,
    dotProduct_transpose_mulVec_self U_perp a, ← dotProduct_add, ← Matrix.add_mulVec, hsum,
    Matrix.one_mulVec]

end DropColAndLowRank

/-! ### 4. Poincaré Separation Theorem -/

section PoincareSeparation

/-- Compression `Qᵀ * A * Q` of a real symmetric (Hermitian) matrix `A` by any matrix `Q` is
Hermitian. -/
theorem IsHermitian.conj_isOrthonormalCols {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (Q : Matrix (Fin n) (Fin m) ℝ) : (Qᵀ * A * Q).IsHermitian := by
  rw [Matrix.IsHermitian]
  have hQ : Qᴴ = Qᵀ := by ext i j; simp [Matrix.conjTranspose_apply]
  have hQt : (Qᵀ)ᴴ = Q := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQ, hQt, hA.eq, Matrix.mul_assoc]

/-- **Poincaré separation theorem (upper bound).** For a real symmetric `n × n` matrix `A` and
an `n × m` matrix `Q` with orthonormal columns (`m ≤ n`), the `i`-th sorted eigenvalue of the
compression `Qᵀ * A * Q` is at most the `i`-th sorted eigenvalue of `A`. -/
theorem IsHermitian.poincareSeparation_le {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {Q : Matrix (Fin n) (Fin m) ℝ} (hQ : Q.IsOrthonormalCols)
    (hmn : m ≤ n) (i : Fin m) :
    (hA.conj_isOrthonormalCols Q).eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm i) ≤
      hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm ⟨i.1, lt_of_lt_of_le i.2 hmn⟩) := by
  have hquad : ∀ x : EuclideanSpace ℝ (Fin m),
      ⟪(Qᵀ * A * Q).toEuclideanLin x, x⟫_ℝ =
        ⟪A.toEuclideanLin (isometryOfOrthonormalCols hQ x),
          isometryOfOrthonormalCols hQ x⟫_ℝ := fun x ↦ by
    rw [isometryOfOrthonormalCols_apply, Matrix.mul_assoc, mul_toEuclideanLin_aux,
      mul_toEuclideanLin_aux, inner_toEuclideanLin_transpose_aux, Matrix.transpose_transpose]
  have hle := LinearMap.IsSymmetric.eigenvalues_le_eigenvalues_of_isometry
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA)
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (hA.conj_isOrthonormalCols Q))
    finrank_euclideanSpace finrank_euclideanSpace
    (isometryOfOrthonormalCols hQ) hquad
    (by simpa using hmn) (Fin.cast (Fintype.card_fin m).symm i)
  refine hle.trans_eq ?_
  congr 1

/-- **Poincaré separation theorem (lower bound).** For a real symmetric `n × n` matrix `A` and
an `n × m` matrix `Q` with orthonormal columns (`m ≤ n`), the `(i + (n - m))`-th sorted
eigenvalue of `A` is at most the `i`-th sorted eigenvalue of the compression `Qᵀ * A * Q`. -/
theorem IsHermitian.le_poincareSeparation {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {Q : Matrix (Fin n) (Fin m) ℝ} (hQ : Q.IsOrthonormalCols)
    (hmn : m ≤ n) (i : Fin m) :
    hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm ⟨i.1 + (n - m), by omega⟩) ≤
      (hA.conj_isOrthonormalCols Q).eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm i) := by
  have hquad : ∀ x : EuclideanSpace ℝ (Fin m),
      ⟪(Qᵀ * A * Q).toEuclideanLin x, x⟫_ℝ =
        ⟪A.toEuclideanLin (isometryOfOrthonormalCols hQ x),
          isometryOfOrthonormalCols hQ x⟫_ℝ := fun x ↦ by
    rw [isometryOfOrthonormalCols_apply, Matrix.mul_assoc, mul_toEuclideanLin_aux,
      mul_toEuclideanLin_aux, inner_toEuclideanLin_transpose_aux, Matrix.transpose_transpose]
  have hge := LinearMap.IsSymmetric.eigenvalues_le_eigenvalues_of_isometry'
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA)
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (hA.conj_isOrthonormalCols Q))
    finrank_euclideanSpace finrank_euclideanSpace
    (isometryOfOrthonormalCols hQ) hquad
    (by simpa using hmn) (Fin.cast (Fintype.card_fin m).symm i)
  refine Eq.trans_le ?_ hge
  congr 1
  ext
  simp

end PoincareSeparation

/-! ### 5. Nontrivial Concrete Witness -/

section Witness

/-- Concrete `3 × 3` rank-2 real symmetric witness with distinct nonzero eigenvalues `5` and `-2`,
orthonormal basis `U` rotated in the `(0, 1)` plane, nonzero strictly upper off-diagonal entry
`12 / 5`, column deletion `dropCol U 1`, and Poincaré separation on the compressed `2 × 2` block
`Uᵀ * S * U`. -/
theorem lowRankSpectrum_rankTwo_witness :
    let lam : Fin 2 → ℝ := ![5, -2]
    let U : Matrix (Fin 3) (Fin 2) ℝ := !![3 / 5, 0; 4 / 5, 0; 0, 1]
    let S : Matrix (Fin 3) (Fin 3) ℝ := U * diagonal lam * Uᵀ
    have hS : S.IsHermitian := isHermitian_mul_diagonal_mul_transpose U lam
    U.IsOrthonormalCols ∧
      S.rank = 2 ∧
      spectralNorm S = 5 ∧
      minAbsEigenval lam = 2 ∧
      maxAbsEigenval lam = 5 ∧
      reducedConditionNumber lam = 5 / 2 ∧
      indexEigenGap lam 0 = 7 ∧
      minIndexEigenGap lam = 7 ∧
      upperOffDiag S 0 1 = 12 / 5 ∧
      matrixFrobNorm (upperOffDiag S) ^ 2 = 144 / 25 ∧
      (dropCol U 1).IsOrthonormalCols ∧
      ∀ i : Fin 2,
        hS.eigenvalues₀ (Fin.cast (Fintype.card_fin 3).symm ⟨i.1 + (3 - 2), by omega⟩) ≤
          (hS.conj_isOrthonormalCols U).eigenvalues₀ (Fin.cast (Fintype.card_fin 2).symm i) ∧
        (hS.conj_isOrthonormalCols U).eigenvalues₀ (Fin.cast (Fintype.card_fin 2).symm i) ≤
          hS.eigenvalues₀ (Fin.cast (Fintype.card_fin 3).symm ⟨i.1, by omega⟩) := by
  intro lam U S hS
  have hU : U.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [U, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  have hlam_ne : ∀ k : Fin 2, lam k ≠ 0 := by
    intro k; fin_cases k <;> norm_num [lam]
  have hanti : Antitone (fun i : Fin 2 ↦ |lam i|) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · simp [lam]; norm_num
    · exact absurd (show (1 : ℕ) ≤ 0 from hij) (by decide)
    · exact le_rfl
  have hmin : minAbsEigenval lam = 2 := by
    rw [minAbsEigenval_eq_last Nat.two_pos hanti]
    norm_num [lam]
  have hmax : maxAbsEigenval lam = 5 := by
    rw [maxAbsEigenval_eq_zero Nat.two_pos hanti]
    norm_num [lam]
  have hgap0 : indexEigenGap lam 0 = 7 := by
    refine le_antisymm ?_ ?_
    · exact (indexEigenGap_le_abs_sub lam (k := 1) (by decide)).trans_eq (by norm_num [lam])
    · rw [le_indexEigenGap_iff_of_two_le le_rfl]
      intro k hk
      fin_cases k
      · exact (hk rfl).elim
      · norm_num [lam]
  have hgap1 : indexEigenGap lam 1 = 7 := by
    refine le_antisymm ?_ ?_
    · exact (indexEigenGap_le_abs_sub lam (k := 0) (by decide)).trans_eq (by norm_num [lam])
    · rw [le_indexEigenGap_iff_of_two_le le_rfl]
      intro k hk
      fin_cases k
      · norm_num [lam]
      · exact (hk rfl).elim
  have hmingap : minIndexEigenGap lam = 7 := by
    refine le_antisymm ((minIndexEigenGap_le lam 0).trans_eq hgap0) ?_
    rw [le_minIndexEigenGap_iff Nat.two_pos]
    intro j
    fin_cases j
    · exact le_of_eq hgap0.symm
    · exact le_of_eq hgap1.symm
  have hS_entry : ∀ i j : Fin 3, S i j = U i 0 * lam 0 * U j 0 + U i 1 * lam 1 * U j 1 := by
    intro i j
    simp [S, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
  have hS01 : S 0 1 = 12 / 5 := by
    rw [hS_entry]
    norm_num [U, lam]
  have hS02 : S 0 2 = 0 := by
    rw [hS_entry]
    norm_num [U, lam]
  have hS12 : S 1 2 = 0 := by
    rw [hS_entry]
    norm_num [U, lam]
  refine ⟨hU, rank_mul_diagonal_mul_transpose_eq hU hlam_ne, ?_, hmin, hmax, ?_, hgap0, hmingap,
    ?_, ?_, hU.dropCol 1, ?_⟩
  · rw [spectralNorm_mul_diagonal_mul_transpose hU lam, hmax]
  · rw [reducedConditionNumber_def, hmax, hmin]
  · rw [upperOffDiag_apply_of_lt S (by decide), hS01]
  · rw [matrixFrobNorm_upperOffDiag_sq]
    simp only [Fin.sum_univ_three]
    norm_num [hS01, hS02, hS12]
  · intro i
    exact ⟨Matrix.IsHermitian.le_poincareSeparation hS hU (by decide) i,
      Matrix.IsHermitian.poincareSeparation_le hS hU (by decide) i⟩

end Witness

end Matrix
