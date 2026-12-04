module

public import PaperLib.Statistics.HighDimensional.RestrictedIsometry
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complex Restricted Isometry Property, Real Block Embedding, and Mutual Coherence

This module develops the Euclidean $\ell_2$ norm and sesquilinear inner product on finite
complex coordinate spaces, $k$-sparse complex vectors, unit-norm column systems, mutual
coherence, the Complex Restricted Isometry Property (`Matrix.IsComplexRestrictedIsometry`),
zero-row and column-submatrix invariance, the $2m \times 2n$ real block embedding
(`Matrix.realifyRIP`) into `Matrix.IsRestrictedIsometry`, and the Gershgorin coherence-to-RIP
bound (`Matrix.isComplexRestrictedIsometry_of_isCoherenceBounded`).

## Main declarations

- `Matrix.cvecL2NormSq`, `Matrix.cvecL2Norm`, `Matrix.cvecInner`, `Matrix.IsComplexSparseVec`,
  `Matrix.cvecSparseSupport`: complex $\ell_2$ geometry and sparsity predicates.
- `Matrix.IsUnitNormCols`, `Matrix.IsCoherenceBounded`, `Matrix.columnCoherence`: unit-norm
  columns and mutual coherence parameter $\mu = \max_{r \ne s} |\langle u_r, u_s \rangle|$.
- `Matrix.IsComplexRestrictedIsometry`, `Matrix.padZeroRows`, `Matrix.submatrixCols`: complex RIP
  and structural preservation under zero-row padding and injective column selection.
- `Matrix.realifyRIP`, `Matrix.IsComplexRestrictedIsometry.isRestrictedIsometry_realifyRIP`:
  replacing each entry $a + i b$ by $\begin{psmallmatrix} a & b \\ -b & a \end{psmallmatrix}$
  transfers complex RIP of order $k$ and constant $\delta$ to real `Matrix.IsRestrictedIsometry`
  of the same order $k$ and constant $\delta$.
- `Matrix.isComplexRestrictedIsometry_of_isCoherenceBounded`,
  `Matrix.isComplexRestrictedIsometry_of_columnCoherence`: unit-norm column matrices with
  coherence $\mu$ satisfy complex RIP of order $k \ge 1$ with constant $(k - 1) \mu$.
- `Matrix.complexRIP_witness_identity_two`: concrete nontrivial witness on `Fin 2`.
-/

@[expose] public section

namespace Matrix

open PaperLib.Matrix

/-! ### 1. Complex coordinate $\ell_2$ geometry and sesquilinear inner product -/

section ComplexVecGeometry

variable {J : Type*} [Fintype J]

/-- Squared Euclidean $\ell_2$ norm $\sum_{j \in J} \|x_j\|^2$ of $x \in \mathbb{C}^J$. -/
noncomputable def cvecL2NormSq (x : J → ℂ) : ℝ :=
  ∑ j : J, ‖x j‖ ^ 2

/-- Definitional unfolding of `Matrix.cvecL2NormSq`. -/
lemma cvecL2NormSq_def (x : J → ℂ) :
    cvecL2NormSq x = ∑ j : J, ‖x j‖ ^ 2 := rfl

/-- Euclidean $\ell_2$ norm $\sqrt{\sum_{j \in J} \|x_j\|^2}$ of $x \in \mathbb{C}^J$. -/
noncomputable def cvecL2Norm (x : J → ℂ) : ℝ :=
  Real.sqrt (cvecL2NormSq x)

/-- Definitional unfolding of `Matrix.cvecL2Norm`. -/
lemma cvecL2Norm_def (x : J → ℂ) :
    cvecL2Norm x = Real.sqrt (cvecL2NormSq x) := rfl

/-- Sesquilinear inner product $\langle u, v \rangle = \sum_{j \in J} u_j \overline{v_j}$. -/
noncomputable def cvecInner (u v : J → ℂ) : ℂ :=
  ∑ j : J, u j * starRingEnd ℂ (v j)

/-- Definitional unfolding of `Matrix.cvecInner`. -/
lemma cvecInner_def (u v : J → ℂ) :
    cvecInner u v = ∑ j : J, u j * starRingEnd ℂ (v j) := rfl

/-- Nonnegativity of `Matrix.cvecL2NormSq`. -/
lemma cvecL2NormSq_nonneg (x : J → ℂ) : 0 ≤ cvecL2NormSq x :=
  Finset.sum_nonneg fun j _ ↦ sq_nonneg ‖x j‖

/-- Nonnegativity of `Matrix.cvecL2Norm`. -/
lemma cvecL2Norm_nonneg (x : J → ℂ) : 0 ≤ cvecL2Norm x :=
  Real.sqrt_nonneg _

/-- Squaring `Matrix.cvecL2Norm` recovers `Matrix.cvecL2NormSq`. -/
lemma sq_cvecL2Norm (x : J → ℂ) : (cvecL2Norm x) ^ 2 = cvecL2NormSq x :=
  Real.sq_sqrt (cvecL2NormSq_nonneg x)

/-- `Matrix.cvecL2NormSq` of the zero vector is `0`. -/
@[simp, grind =]
lemma cvecL2NormSq_zero : cvecL2NormSq (0 : J → ℂ) = 0 := by
  simp [cvecL2NormSq_def]

/-- `Matrix.cvecL2Norm` of the zero vector is `0`. -/
@[simp, grind =]
lemma cvecL2Norm_zero : cvecL2Norm (0 : J → ℂ) = 0 := by
  rw [cvecL2Norm_def, cvecL2NormSq_zero, Real.sqrt_zero]

/-- `Matrix.cvecL2NormSq` vanishes if and only if the vector is `0`. -/
@[simp]
lemma cvecL2NormSq_eq_zero_iff {x : J → ℂ} :
    cvecL2NormSq x = 0 ↔ x = 0 := by
  rw [cvecL2NormSq_def, Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg ‖x j‖]
  refine ⟨fun h ↦ funext fun j ↦ ?_, fun h j _ ↦ by simp [h]⟩
  have hj := h j (Finset.mem_univ j)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)

/-- `Matrix.cvecL2Norm` vanishes if and only if the vector is `0`. -/
@[simp]
lemma cvecL2Norm_eq_zero_iff {x : J → ℂ} :
    cvecL2Norm x = 0 ↔ x = 0 := by
  rw [cvecL2Norm_def, Real.sqrt_eq_zero (cvecL2NormSq_nonneg x), cvecL2NormSq_eq_zero_iff]

/-- Scaling law for `Matrix.cvecL2NormSq`. -/
@[simp, grind =]
lemma cvecL2NormSq_smul (c : ℂ) (x : J → ℂ) :
    cvecL2NormSq (c • x) = ‖c‖ ^ 2 * cvecL2NormSq x := by
  rw [cvecL2NormSq_def, cvecL2NormSq_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]

/-- Scaling law for `Matrix.cvecL2Norm`. -/
@[simp, grind =]
lemma cvecL2Norm_smul (c : ℂ) (x : J → ℂ) :
    cvecL2Norm (c • x) = ‖c‖ * cvecL2Norm x := by
  rw [cvecL2Norm_def, cvecL2NormSq_smul, Real.sqrt_mul (sq_nonneg ‖c‖),
    Real.sqrt_sq (norm_nonneg c), cvecL2Norm_def]

/-- Real/imaginary decomposition `‖z‖^2 = z.re^2 + z.im^2` summed over coordinates. -/
lemma cvecL2NormSq_eq_sum_re_sq_add_im_sq (x : J → ℂ) :
    cvecL2NormSq x = ∑ j : J, ((x j).re ^ 2 + (x j).im ^ 2) := by
  rw [cvecL2NormSq_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- Conjugate symmetry of `Matrix.cvecInner`. -/
lemma cvecInner_conj_symm (u v : J → ℂ) :
    starRingEnd ℂ (cvecInner u v) = cvecInner v u := by
  rw [cvecInner_def, cvecInner_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]

/-- Norm symmetry `‖cvecInner u v‖ = ‖cvecInner v u‖`. -/
lemma norm_cvecInner_comm (u v : J → ℂ) :
    ‖cvecInner u v‖ = ‖cvecInner v u‖ := by
  rw [← cvecInner_conj_symm, RCLike.norm_conj]

/-- Self inner product equals the coerced `Matrix.cvecL2NormSq`. -/
lemma cvecInner_self (x : J → ℂ) :
    cvecInner x x = (cvecL2NormSq x : ℂ) := by
  rw [cvecInner_def, cvecL2NormSq_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Real part of self inner product equals `Matrix.cvecL2NormSq`. -/
lemma re_cvecInner_self (x : J → ℂ) :
    (cvecInner x x).re = cvecL2NormSq x := by
  rw [cvecInner_self, Complex.ofReal_re]

/-- Zero left argument in `Matrix.cvecInner`. -/
@[simp]
lemma cvecInner_zero_left (v : J → ℂ) : cvecInner 0 v = 0 := by
  simp [cvecInner_def]

/-- Zero right argument in `Matrix.cvecInner`. -/
@[simp]
lemma cvecInner_zero_right (u : J → ℂ) : cvecInner u 0 = 0 := by
  simp [cvecInner_def]

/-- Additivity of `Matrix.cvecInner` in the left argument. -/
lemma cvecInner_add_left (u₁ u₂ v : J → ℂ) :
    cvecInner (u₁ + u₂) v = cvecInner u₁ v + cvecInner u₂ v := by
  rw [cvecInner_def, cvecInner_def, cvecInner_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.add_apply, add_mul]

/-- Additivity of `Matrix.cvecInner` in the right argument. -/
lemma cvecInner_add_right (u v₁ v₂ : J → ℂ) :
    cvecInner u (v₁ + v₂) = cvecInner u v₁ + cvecInner u v₂ := by
  rw [cvecInner_def, cvecInner_def, cvecInner_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.add_apply, map_add, mul_add]

/-- Left scalar linearity of `Matrix.cvecInner`. -/
lemma cvecInner_smul_left (c : ℂ) (u v : J → ℂ) :
    cvecInner (c • u) v = c * cvecInner u v := by
  rw [cvecInner_def, cvecInner_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Right conjugate-linearity of `Matrix.cvecInner`. -/
lemma cvecInner_smul_right (c : ℂ) (u v : J → ℂ) :
    cvecInner u (c • v) = starRingEnd ℂ c * cvecInner u v := by
  rw [cvecInner_def, cvecInner_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  ring

/-- Left finite-sum linearity of `Matrix.cvecInner`. -/
lemma cvecInner_sum_left {ι : Type*} (S : Finset ι) (f : ι → J → ℂ) (v : J → ℂ) :
    cvecInner (∑ i ∈ S, f i) v = ∑ i ∈ S, cvecInner (f i) v := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, cvecInner_add_left, ih, Finset.sum_insert ha]

/-- Right finite-sum linearity of `Matrix.cvecInner`. -/
lemma cvecInner_sum_right {ι : Type*} (S : Finset ι) (u : J → ℂ) (g : ι → J → ℂ) :
    cvecInner u (∑ i ∈ S, g i) = ∑ i ∈ S, cvecInner u (g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, cvecInner_add_right, ih, Finset.sum_insert ha]

/-- Cauchy–Schwarz inequality $|\langle u, v \rangle| \le \|u\|_2 \|v\|_2$ on $\mathbb{C}^J$. -/
theorem norm_cvecInner_le (u v : J → ℂ) :
    ‖cvecInner u v‖ ≤ cvecL2Norm u * cvecL2Norm v := by
  have h1 : ‖cvecInner u v‖ ≤ ∑ j : J, ‖u j‖ * ‖v j‖ := by
    rw [cvecInner_def]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul, RCLike.norm_conj]
  have h2 : (∑ j : J, ‖u j‖ * ‖v j‖) ^ 2 ≤ cvecL2NormSq u * cvecL2NormSq v := by
    rw [cvecL2NormSq_def, cvecL2NormSq_def]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖u j‖) (fun j ↦ ‖v j‖)
  have hnn : 0 ≤ cvecL2Norm u * cvecL2Norm v :=
    mul_nonneg (cvecL2Norm_nonneg u) (cvecL2Norm_nonneg v)
  refine h1.trans ?_
  rw [← Real.sqrt_sq (Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    ← Real.sqrt_sq hnn, mul_pow, sq_cvecL2Norm, sq_cvecL2Norm]
  exact Real.sqrt_le_sqrt h2

end ComplexVecGeometry

/-! ### 2. Complex sparsity, unit-norm columns, coherence, and Complex RIP -/

section ComplexRIPDefs

/-- Nonzero coordinate support $\{j \in J : x_j \ne 0\}$ of a complex vector. -/
noncomputable def cvecSparseSupport {J : Type*} [Fintype J] (x : J → ℂ) : Finset J := by
  classical exact Finset.univ.filter fun j ↦ x j ≠ 0

/-- Definitional unfolding of `Matrix.cvecSparseSupport`. -/
lemma cvecSparseSupport_def {J : Type*} [Fintype J] (x : J → ℂ) :
    cvecSparseSupport x = (by classical exact Finset.univ.filter fun j ↦ x j ≠ 0) := rfl

/-- Membership characterization for `Matrix.cvecSparseSupport`. -/
@[simp, grind =]
lemma mem_cvecSparseSupport_iff {J : Type*} [Fintype J] {x : J → ℂ} {j : J} :
    j ∈ cvecSparseSupport x ↔ x j ≠ 0 := by
  classical simp [cvecSparseSupport_def]

/-- Complex $k$-sparsity: $x \in \mathbb{C}^J$ vanishes outside a finite set of size at most $k$. -/
def IsComplexSparseVec {J : Type*} (k : ℕ) (x : J → ℂ) : Prop :=
  ∃ S : Finset J, S.card ≤ k ∧ ∀ j ∉ S, x j = 0

/-- Definitional unfolding of `Matrix.IsComplexSparseVec`. -/
lemma isComplexSparseVec_def {J : Type*} (k : ℕ) (x : J → ℂ) :
    IsComplexSparseVec k x = (∃ S : Finset J, S.card ≤ k ∧ ∀ j ∉ S, x j = 0) := rfl

/-- Zero vector is $k$-sparse for every $k$. -/
lemma isComplexSparseVec_zero {J : Type*} (k : ℕ) :
    IsComplexSparseVec k (0 : J → ℂ) :=
  ⟨∅, Nat.zero_le k, fun _ _ ↦ rfl⟩

/-- Support-cardinality characterization of `Matrix.IsComplexSparseVec`. -/
lemma isComplexSparseVec_iff_card_support_le {J : Type*} [Fintype J] {k : ℕ} {x : J → ℂ} :
    IsComplexSparseVec k x ↔ (cvecSparseSupport x).card ≤ k := by
  rw [isComplexSparseVec_def]
  refine ⟨fun ⟨S, hS, hx⟩ ↦ (Finset.card_le_card fun j hj ↦ ?_).trans hS,
    fun h ↦ ⟨cvecSparseSupport x, h, fun j hj ↦
      not_not.mp fun hne ↦ hj (mem_cvecSparseSupport_iff.mpr hne)⟩⟩
  by_contra hjS
  exact (mem_cvecSparseSupport_iff.mp hj) (hx j hjS)

/-- Monotonicity of `Matrix.IsComplexSparseVec` in the sparsity order. -/
lemma IsComplexSparseVec.mono {J : Type*} {k₁ k₂ : ℕ} {x : J → ℂ}
    (hk : k₁ ≤ k₂) (hx : IsComplexSparseVec k₁ x) : IsComplexSparseVec k₂ x := by
  rcases hx with ⟨S, hS, hx0⟩
  exact ⟨S, hS.trans hk, hx0⟩

/-- Every column of `Φ : Matrix m n ℂ` has unit Euclidean $\ell_2$ norm. -/
def IsUnitNormCols {m n : Type*} [Fintype m] (Φ : Matrix m n ℂ) : Prop :=
  ∀ j : n, cvecL2Norm (fun i ↦ Φ i j) = 1

/-- Definitional unfolding of `Matrix.IsUnitNormCols`. -/
lemma isUnitNormCols_def {m n : Type*} [Fintype m] (Φ : Matrix m n ℂ) :
    IsUnitNormCols Φ = (∀ j : n, cvecL2Norm (fun i ↦ Φ i j) = 1) := rfl

/-- Squared norm form of `Matrix.IsUnitNormCols`. -/
lemma IsUnitNormCols.cvecL2NormSq_col {m n : Type*} [Fintype m] {Φ : Matrix m n ℂ}
    (hΦ : Φ.IsUnitNormCols) (j : n) :
    cvecL2NormSq (fun i ↦ Φ i j) = 1 := by
  rw [← sq_cvecL2Norm, hΦ j, one_pow]

/-- Self inner product of a unit-norm column equals `1`. -/
lemma IsUnitNormCols.cvecInner_col_self {m n : Type*} [Fintype m] {Φ : Matrix m n ℂ}
    (hΦ : Φ.IsUnitNormCols) (j : n) :
    cvecInner (fun i ↦ Φ i j) (fun i ↦ Φ i j) = 1 := by
  rw [cvecInner_self, hΦ.cvecL2NormSq_col j, Complex.ofReal_one]

/-- Pairwise off-diagonal column inner-product bound $|\langle u_r, u_s \rangle| \le \mu$. -/
def IsCoherenceBounded {m n : Type*} [Fintype m] (Φ : Matrix m n ℂ) (μ : ℝ) : Prop :=
  0 ≤ μ ∧ ∀ r s : n, r ≠ s → ‖cvecInner (fun i ↦ Φ i r) (fun i ↦ Φ i s)‖ ≤ μ

/-- Definitional unfolding of `Matrix.IsCoherenceBounded`. -/
lemma isCoherenceBounded_def {m n : Type*} [Fintype m] (Φ : Matrix m n ℂ) (μ : ℝ) :
    IsCoherenceBounded Φ μ =
      (0 ≤ μ ∧ ∀ r s : n, r ≠ s → ‖cvecInner (fun i ↦ Φ i r) (fun i ↦ Φ i s)‖ ≤ μ) := rfl

/-- Monotonicity of `Matrix.IsCoherenceBounded` in the upper bound `μ`. -/
lemma IsCoherenceBounded.mono {m n : Type*} [Fintype m] {Φ : Matrix m n ℂ} {μ₁ μ₂ : ℝ}
    (hμ : μ₁ ≤ μ₂) (h : Φ.IsCoherenceBounded μ₁) : Φ.IsCoherenceBounded μ₂ :=
  ⟨h.1.trans hμ, fun r s hrs ↦ (h.2 r s hrs).trans hμ⟩

/-- Mutual coherence $\mu(\Phi) = \max_{r \ne s} |\langle u_r, u_s \rangle|$ (equal to `0` when
fewer than two columns exist). -/
noncomputable def columnCoherence {m n : Type*} [Fintype m] [Fintype n]
    (Φ : Matrix m n ℂ) : ℝ := by
  classical
  exact ((Finset.univ : Finset (n × n)).filter fun rs ↦ rs.1 ≠ rs.2).fold max 0
    (fun rs ↦ ‖cvecInner (fun i ↦ Φ i rs.1) (fun i ↦ Φ i rs.2)‖)

/-- Definitional unfolding of `Matrix.columnCoherence`. -/
lemma columnCoherence_def {m n : Type*} [Fintype m] [Fintype n] (Φ : Matrix m n ℂ) :
    columnCoherence Φ = (by
      classical
      exact ((Finset.univ : Finset (n × n)).filter fun rs ↦ rs.1 ≠ rs.2).fold max 0
        (fun rs ↦ ‖cvecInner (fun i ↦ Φ i rs.1) (fun i ↦ Φ i rs.2)‖)) := rfl

/-- Nonnegativity of `Matrix.columnCoherence`. -/
lemma columnCoherence_nonneg {m n : Type*} [Fintype m] [Fintype n] (Φ : Matrix m n ℂ) :
    0 ≤ columnCoherence Φ := by
  classical
  rw [columnCoherence_def, Finset.le_fold_max]
  exact Or.inl le_rfl

/-- Every off-diagonal column pair has inner-product norm bounded by `Matrix.columnCoherence`. -/
lemma norm_cvecInner_col_le_columnCoherence {m n : Type*} [Fintype m] [Fintype n]
    (Φ : Matrix m n ℂ) {r s : n} (hrs : r ≠ s) :
    ‖cvecInner (fun i ↦ Φ i r) (fun i ↦ Φ i s)‖ ≤ columnCoherence Φ := by
  classical
  rw [columnCoherence_def, Finset.le_fold_max]
  exact Or.inr ⟨(r, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrs⟩, le_rfl⟩

/-- `Φ` is coherence-bounded by `Φ.columnCoherence`. -/
lemma isCoherenceBounded_columnCoherence {m n : Type*} [Fintype m] [Fintype n]
    (Φ : Matrix m n ℂ) :
    Φ.IsCoherenceBounded Φ.columnCoherence :=
  ⟨columnCoherence_nonneg Φ, fun _ _ hrs ↦ norm_cvecInner_col_le_columnCoherence Φ hrs⟩

/-- Least-upper-bound characterization of `Matrix.columnCoherence`. -/
lemma columnCoherence_le_iff {m n : Type*} [Fintype m] [Fintype n] {Φ : Matrix m n ℂ} {μ : ℝ} :
    Φ.columnCoherence ≤ μ ↔ Φ.IsCoherenceBounded μ := by
  classical
  rw [columnCoherence_def, Finset.fold_max_le, isCoherenceBounded_def]
  refine ⟨fun ⟨h0, h⟩ ↦ ⟨h0, fun r s hrs ↦ h (r, s)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrs⟩)⟩,
    fun ⟨h0, h⟩ ↦ ⟨h0, fun rs hrs ↦ h rs.1 rs.2 (Finset.mem_filter.mp hrs).2⟩⟩

/-- Complex Restricted Isometry Property of sparsity order `k` and distortion constant `δ`:
`0 ≤ δ` and `(1 - δ) ‖x‖_2^2 ≤ ‖Φ x‖_2^2 ≤ (1 + δ) ‖x‖_2^2` for all complex `k`-sparse `x`. -/
def IsComplexRestrictedIsometry {m n : Type*} [Fintype m] [Fintype n]
    (Φ : Matrix m n ℂ) (k : ℕ) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ x : n → ℂ, IsComplexSparseVec k x →
    (1 - δ) * cvecL2NormSq x ≤ cvecL2NormSq (Φ *ᵥ x) ∧
      cvecL2NormSq (Φ *ᵥ x) ≤ (1 + δ) * cvecL2NormSq x

/-- Definitional unfolding of `Matrix.IsComplexRestrictedIsometry`. -/
lemma isComplexRestrictedIsometry_def {m n : Type*} [Fintype m] [Fintype n]
    (Φ : Matrix m n ℂ) (k : ℕ) (δ : ℝ) :
    IsComplexRestrictedIsometry Φ k δ =
      (0 ≤ δ ∧ ∀ x : n → ℂ, IsComplexSparseVec k x →
        (1 - δ) * cvecL2NormSq x ≤ cvecL2NormSq (Φ *ᵥ x) ∧
          cvecL2NormSq (Φ *ᵥ x) ≤ (1 + δ) * cvecL2NormSq x) := rfl

/-- Nonnegativity of the distortion parameter `δ` in `Matrix.IsComplexRestrictedIsometry`. -/
lemma IsComplexRestrictedIsometry.delta_nonneg {m n : Type*} [Fintype m] [Fintype n]
    {Φ : Matrix m n ℂ} {k : ℕ} {δ : ℝ} (h : Φ.IsComplexRestrictedIsometry k δ) :
    0 ≤ δ := h.1

/-- Lower norm-squared bound from `Matrix.IsComplexRestrictedIsometry`. -/
lemma IsComplexRestrictedIsometry.lower_bound {m n : Type*} [Fintype m] [Fintype n]
    {Φ : Matrix m n ℂ} {k : ℕ} {δ : ℝ} (h : Φ.IsComplexRestrictedIsometry k δ)
    {x : n → ℂ} (hx : IsComplexSparseVec k x) :
    (1 - δ) * cvecL2NormSq x ≤ cvecL2NormSq (Φ *ᵥ x) :=
  (h.2 x hx).1

/-- Upper norm-squared bound from `Matrix.IsComplexRestrictedIsometry`. -/
lemma IsComplexRestrictedIsometry.upper_bound {m n : Type*} [Fintype m] [Fintype n]
    {Φ : Matrix m n ℂ} {k : ℕ} {δ : ℝ} (h : Φ.IsComplexRestrictedIsometry k δ)
    {x : n → ℂ} (hx : IsComplexSparseVec k x) :
    cvecL2NormSq (Φ *ᵥ x) ≤ (1 + δ) * cvecL2NormSq x :=
  (h.2 x hx).2

/-- Absolute-deviation characterization of `Matrix.IsComplexRestrictedIsometry`. -/
lemma isComplexRestrictedIsometry_iff_abs {m n : Type*} [Fintype m] [Fintype n]
    {Φ : Matrix m n ℂ} {k : ℕ} {δ : ℝ} :
    Φ.IsComplexRestrictedIsometry k δ ↔
      0 ≤ δ ∧ ∀ x : n → ℂ, IsComplexSparseVec k x →
        |cvecL2NormSq (Φ *ᵥ x) - cvecL2NormSq x| ≤ δ * cvecL2NormSq x := by
  rw [isComplexRestrictedIsometry_def]
  refine ⟨fun ⟨hδ, h⟩ ↦ ⟨hδ, fun x hx ↦ ?_⟩, fun ⟨hδ, h⟩ ↦ ⟨hδ, fun x hx ↦ ?_⟩⟩
  · obtain ⟨hL, hU⟩ := h x hx
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  · have habs := abs_le.mp (h x hx)
    exact ⟨by linarith, by linarith⟩

/-- Monotonicity of `Matrix.IsComplexRestrictedIsometry` in sparsity order and distortion. -/
lemma IsComplexRestrictedIsometry.mono {m n : Type*} [Fintype m] [Fintype n]
    {Φ : Matrix m n ℂ} {k₁ k₂ : ℕ} {δ₁ δ₂ : ℝ}
    (hk : k₁ ≤ k₂) (hδ : δ₁ ≤ δ₂) (h : Φ.IsComplexRestrictedIsometry k₂ δ₁) :
    Φ.IsComplexRestrictedIsometry k₁ δ₂ := by
  refine ⟨h.1.trans hδ, fun x hx ↦ ?_⟩
  obtain ⟨hL, hU⟩ := h.2 x (hx.mono hk)
  have hx0 := cvecL2NormSq_nonneg x
  exact ⟨(mul_le_mul_of_nonneg_right (by linarith) hx0).trans hL,
    hU.trans (mul_le_mul_of_nonneg_right (by linarith) hx0)⟩

end ComplexRIPDefs

/-! ### 3. Zero-row padding, column submatrices, and $2m \times 2n$ real block embedding -/

section PaddingAndRealification

/-- Appends rows of zeros indexed by `m'` below `Φ : Matrix m n ℂ`. -/
def padZeroRows {m n : Type*} (m' : Type*) (Φ : Matrix m n ℂ) : Matrix (m ⊕ m') n ℂ :=
  Matrix.of fun i j ↦
    match i with
    | Sum.inl i₀ => Φ i₀ j
    | Sum.inr _ => 0

/-- Definitional unfolding of `Matrix.padZeroRows`. -/
lemma padZeroRows_def {m n : Type*} (m' : Type*) (Φ : Matrix m n ℂ) :
    padZeroRows m' Φ = Matrix.of fun i j ↦
      match i with
      | Sum.inl i₀ => Φ i₀ j
      | Sum.inr _ => 0 := rfl

/-- Zero-row padding preserves `cvecInner` between any two column vectors. -/
lemma cvecInner_padZeroRows_col {m m' n : Type*} [Fintype m] [Fintype m']
    (Φ : Matrix m n ℂ) (r s : n) :
    cvecInner (fun i ↦ padZeroRows m' Φ i r) (fun i ↦ padZeroRows m' Φ i s) =
      cvecInner (fun i ↦ Φ i r) (fun i ↦ Φ i s) := by
  simp [cvecInner_def, padZeroRows_def]

/-- Zero-row padding preserves Euclidean $\ell_2$ norm squared of matrix-vector products. -/
lemma cvecL2NormSq_padZeroRows_mulVec {m m' n : Type*} [Fintype m] [Fintype m'] [Fintype n]
    (Φ : Matrix m n ℂ) (x : n → ℂ) :
    cvecL2NormSq (padZeroRows m' Φ *ᵥ x) = cvecL2NormSq (Φ *ᵥ x) := by
  simp [cvecL2NormSq_def, padZeroRows_def, mulVec, dotProduct]

/-- Zero-row padding preserves `Matrix.IsUnitNormCols`. -/
lemma IsUnitNormCols.padZeroRows {m n : Type*} [Fintype m] (m' : Type*) [Fintype m']
    {Φ : Matrix m n ℂ} (hΦ : Φ.IsUnitNormCols) :
    (Φ.padZeroRows m').IsUnitNormCols := by
  intro j
  rw [cvecL2Norm_def, cvecL2NormSq_def]
  have hsq :
      (∑ i : m ⊕ m', ‖_root_.Matrix.padZeroRows m' Φ i j‖ ^ 2) =
        cvecL2NormSq (fun i ↦ Φ i j) := by
    simp [_root_.Matrix.padZeroRows_def, cvecL2NormSq_def]
  rw [hsq, hΦ.cvecL2NormSq_col j, Real.sqrt_one]

/-- Zero-row padding preserves `Matrix.IsCoherenceBounded`. -/
lemma IsCoherenceBounded.padZeroRows {m n : Type*} [Fintype m] (m' : Type*) [Fintype m']
    {Φ : Matrix m n ℂ} {μ : ℝ} (hΦ : Φ.IsCoherenceBounded μ) :
    (Φ.padZeroRows m').IsCoherenceBounded μ := by
  refine ⟨hΦ.1, fun r s hrs ↦ ?_⟩
  rw [cvecInner_padZeroRows_col]
  exact hΦ.2 r s hrs

/-- Zero-row padding preserves `Matrix.IsComplexRestrictedIsometry`. -/
theorem IsComplexRestrictedIsometry.padZeroRows {m n : Type*} [Fintype m] [Fintype n]
    (m' : Type*) [Fintype m'] {Φ : Matrix m n ℂ} {k : ℕ} {δ : ℝ}
    (hΦ : Φ.IsComplexRestrictedIsometry k δ) :
    (Φ.padZeroRows m').IsComplexRestrictedIsometry k δ := by
  refine ⟨hΦ.1, fun x hx ↦ ?_⟩
  rw [cvecL2NormSq_padZeroRows_mulVec]
  exact hΦ.2 x hx

/-- Selects a submatrix of columns of `Φ` along `e : n' → n`. -/
def submatrixCols {m n n' : Type*} (Φ : Matrix m n ℂ) (e : n' → n) : Matrix m n' ℂ :=
  Matrix.of fun i j ↦ Φ i (e j)

/-- Definitional unfolding of `Matrix.submatrixCols`. -/
lemma submatrixCols_def {m n n' : Type*} (Φ : Matrix m n ℂ) (e : n' → n) :
    submatrixCols Φ e = Matrix.of fun i j ↦ Φ i (e j) := rfl

/-- Column selection preserves `Matrix.IsUnitNormCols`. -/
lemma IsUnitNormCols.submatrixCols {m n n' : Type*} [Fintype m]
    {Φ : Matrix m n ℂ} (hΦ : Φ.IsUnitNormCols) (e : n' → n) :
    (Φ.submatrixCols e).IsUnitNormCols :=
  fun j ↦ hΦ (e j)

/-- Injective column selection preserves `Matrix.IsCoherenceBounded`. -/
lemma IsCoherenceBounded.submatrixCols {m n n' : Type*} [Fintype m]
    {Φ : Matrix m n ℂ} {μ : ℝ} (hΦ : Φ.IsCoherenceBounded μ)
    {e : n' → n} (he : Function.Injective e) :
    (Φ.submatrixCols e).IsCoherenceBounded μ :=
  ⟨hΦ.1, fun r s hrs ↦ hΦ.2 (e r) (e s) (fun h ↦ hrs (he h))⟩

/-- Injective column selection preserves `Matrix.IsComplexRestrictedIsometry`. -/
theorem IsComplexRestrictedIsometry.submatrixCols {m n n' : Type*}
    [Fintype m] [Fintype n] [Fintype n'] {Φ : Matrix m n ℂ} {k : ℕ} {δ : ℝ}
    (hΦ : Φ.IsComplexRestrictedIsometry k δ) {e : n' → n} (he : Function.Injective e) :
    (Φ.submatrixCols e).IsComplexRestrictedIsometry k δ := by
  classical
  refine ⟨hΦ.1, fun x hx ↦ ?_⟩
  rcases hx with ⟨S, hS, hx0⟩
  let y : n → ℂ := fun j ↦ ∑ j' ∈ Finset.univ.filter (fun j' ↦ e j' = j), x j'
  have hy_apply : ∀ j' : n', y (e j') = x j' := fun j' ↦ by
    have hflt : (Finset.univ.filter fun u : n' ↦ e u = e j') = {j'} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ he h, fun h ↦ h ▸ rfl⟩
    simp [y, hflt]
  have hy_zero_of_not_range : ∀ j : n, (∀ j' : n', e j' ≠ j) → y j = 0 := fun j hj ↦ by
    have hflt : (Finset.univ.filter fun u : n' ↦ e u = j) = ∅ := by
      ext u
      simp [hj u]
    simp [y, hflt]
  have hy_sparse : IsComplexSparseVec k y := by
    refine ⟨S.image e, Finset.card_image_le.trans hS, fun j hj ↦ ?_⟩
    by_cases hmem : ∃ j' : n', e j' = j
    · rcases hmem with ⟨j', rfl⟩
      rw [hy_apply]
      exact hx0 j' fun hj'S ↦ hj (Finset.mem_image_of_mem e hj'S)
    · push Not at hmem
      exact hy_zero_of_not_range j hmem
  have hnorm_eq : cvecL2NormSq y = cvecL2NormSq x := by
    rw [cvecL2NormSq_def, cvecL2NormSq_def]
    have hpart : (∑ j : n, ‖y j‖ ^ 2) = ∑ j ∈ Finset.univ.image e, ‖y j‖ ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      have hne : ∀ j' : n', e j' ≠ j := fun j' heq ↦
        hj (heq ▸ Finset.mem_image_of_mem e (Finset.mem_univ j'))
      simp [hy_zero_of_not_range j hne]
    rw [hpart, Finset.sum_image (fun a _ b _ hab ↦ he hab)]
    exact Finset.sum_congr rfl fun j' _ ↦ by rw [hy_apply]
  have hmul_eq : Φ *ᵥ y = Φ.submatrixCols e *ᵥ x := by
    ext i
    simp only [mulVec, dotProduct, submatrixCols_def, of_apply]
    have hpart : (∑ j : n, Φ i j * y j) = ∑ j ∈ Finset.univ.image e, Φ i j * y j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      have hne : ∀ j' : n', e j' ≠ j := fun j' heq ↦
        hj (heq ▸ Finset.mem_image_of_mem e (Finset.mem_univ j'))
      simp [hy_zero_of_not_range j hne]
    rw [hpart, Finset.sum_image (fun a _ b _ hab ↦ he hab)]
    exact Finset.sum_congr rfl fun j' _ ↦ by rw [hy_apply]
  obtain ⟨hL, hU⟩ := hΦ.2 y hy_sparse
  rw [hnorm_eq, hmul_eq] at hL hU
  exact ⟨hL, hU⟩

/-- Real $2m \times 2n$ block matrix replacing each complex entry $a + i b$ of `Φ` by
$\begin{psmallmatrix} a & b \\ -b & a \end{psmallmatrix}$. -/
def realifyRIP {m n : Type*} (Φ : Matrix m n ℂ) : Matrix (m × Fin 2) (n × Fin 2) ℝ :=
  Matrix.of fun ir js ↦
    if ir.2 = 0 then
      if js.2 = 0 then (Φ ir.1 js.1).re else (Φ ir.1 js.1).im
    else
      if js.2 = 0 then -(Φ ir.1 js.1).im else (Φ ir.1 js.1).re

/-- Definitional unfolding of `Matrix.realifyRIP`. -/
lemma realifyRIP_def {m n : Type*} (Φ : Matrix m n ℂ) :
    realifyRIP Φ = Matrix.of fun ir js ↦
      if ir.2 = 0 then
        if js.2 = 0 then (Φ ir.1 js.1).re else (Φ ir.1 js.1).im
      else
        if js.2 = 0 then -(Φ ir.1 js.1).im else (Φ ir.1 js.1).re := rfl

private def conjUnpack {n : Type*} (v : n × Fin 2 → ℝ) : n → ℂ :=
  fun j ↦ ⟨v (j, 0), -v (j, 1)⟩

private def conjPack {n : Type*} (x : n → ℂ) : n × Fin 2 → ℝ :=
  fun js ↦ if js.2 = 0 then (x js.1).re else -(x js.1).im

private lemma cvecL2NormSq_conjUnpack {n : Type*} [Fintype n] (v : n × Fin 2 → ℝ) :
    cvecL2NormSq (conjUnpack v) = vecL2NormSq v := by
  rw [cvecL2NormSq_eq_sum_re_sq_add_im_sq, vecL2NormSq_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.sum_univ_two]
  simp [conjUnpack]

private lemma mulVec_realifyRIP_eq {m n : Type*} [Fintype n]
    (Φ : Matrix m n ℂ) (v : n × Fin 2 → ℝ) (i : m) :
    (Φ.realifyRIP *ᵥ v) (i, 0) = ((Φ *ᵥ conjUnpack v) i).re ∧
      (Φ.realifyRIP *ᵥ v) (i, 1) = -((Φ *ᵥ conjUnpack v) i).im := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  constructor
  · simp only [mulVec, dotProduct, realifyRIP_def, of_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.isValue, h10, ↓reduceIte, Complex.re_sum, Complex.mul_re, conjUnpack]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  · simp only [mulVec, dotProduct, realifyRIP_def, of_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.isValue, h10, ↓reduceIte, Complex.im_sum, Complex.mul_im, conjUnpack,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma vecL2NormSq_mulVec_realifyRIP {m n : Type*} [Fintype m] [Fintype n]
    (Φ : Matrix m n ℂ) (v : n × Fin 2 → ℝ) :
    vecL2NormSq (Φ.realifyRIP *ᵥ v) = cvecL2NormSq (Φ *ᵥ conjUnpack v) := by
  rw [vecL2NormSq_def, Fintype.sum_prod_type, cvecL2NormSq_eq_sum_re_sq_add_im_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_two]
  obtain ⟨h0, h1⟩ := mulVec_realifyRIP_eq Φ v i
  rw [h0, h1]
  ring

/-- If `Φ : Matrix m n ℂ` satisfies complex RIP of order `k` with constant `δ`, then its
$2m \times 2n$ real block matrix `Φ.realifyRIP` satisfies real `Matrix.IsRestrictedIsometry`
of the same order `k` and constant `δ`. -/
theorem IsComplexRestrictedIsometry.isRestrictedIsometry_realifyRIP
    {m n : Type*} [Fintype m] [Fintype n] {Φ : Matrix m n ℂ} {k : ℕ} {δ : ℝ}
    (hΦ : Φ.IsComplexRestrictedIsometry k δ) :
    (Φ.realifyRIP).IsRestrictedIsometry k δ := by
  classical
  rw [isRestrictedIsometry_iff]
  refine ⟨hΦ.delta_nonneg, fun v hv ↦ ?_⟩
  rcases hv with ⟨S, hS, hv0⟩
  have hsp : IsComplexSparseVec k (conjUnpack v) := by
    refine ⟨S.image Prod.fst, Finset.card_image_le.trans hS, fun j hj ↦ ?_⟩
    have hj0 : (j, (0 : Fin 2)) ∉ S := fun h ↦ hj (Finset.mem_image_of_mem Prod.fst h)
    have hj1 : (j, (1 : Fin 2)) ∉ S := fun h ↦ hj (Finset.mem_image_of_mem Prod.fst h)
    apply Complex.ext <;> simp [conjUnpack, hv0 _ hj0, hv0 _ hj1]
  obtain ⟨hL, hU⟩ := hΦ.2 (conjUnpack v) hsp
  rw [cvecL2NormSq_conjUnpack, ← vecL2NormSq_mulVec_realifyRIP] at hL hU
  exact ⟨hL, hU⟩

/-- Converse real-to-complex transfer: if `Φ.realifyRIP` satisfies real RIP of order `2 * k`
with constant `δ`, then `Φ` satisfies complex RIP of order `k` with constant `δ`. -/
theorem IsComplexRestrictedIsometry.of_realifyRIP_two_mul
    {m n : Type*} [Fintype m] [Fintype n] {Φ : Matrix m n ℂ} {k : ℕ} {δ : ℝ}
    (hΦ : (Φ.realifyRIP).IsRestrictedIsometry (2 * k) δ) :
    Φ.IsComplexRestrictedIsometry k δ := by
  classical
  rw [isRestrictedIsometry_iff] at hΦ
  refine ⟨hΦ.1, fun x hx ↦ ?_⟩
  rcases hx with ⟨S, hS, hx0⟩
  let v := conjPack x
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hunpack : conjUnpack v = x := by
    ext j
    apply Complex.ext <;> simp [conjUnpack, v, conjPack, h10]
  have hv_sp : IsSparseVec (2 * k) v := by
    refine ⟨S ×ˢ Finset.univ, ?_, fun js hjs ↦ ?_⟩
    · rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      linarith
    · have hjS : js.1 ∉ S := fun h ↦ hjs (Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩)
      by_cases h0 : js.2 = 0 <;> simp [v, conjPack, h0, hx0 js.1 hjS]
  obtain ⟨hL, hU⟩ := hΦ.2 v hv_sp
  rw [vecL2NormSq_mulVec_realifyRIP, ← cvecL2NormSq_conjUnpack v, hunpack] at hL hU
  exact ⟨hL, hU⟩

end PaddingAndRealification

/-! ### 4. Gershgorin coherence-to-RIP bound -/

section CoherenceToRIP

private lemma mulVec_eq_sum_col_of_support {m n : Type*} [Fintype n]
    (Φ : Matrix m n ℂ) {S : Finset n} {x : n → ℂ} (hx : ∀ j ∉ S, x j = 0) :
    Φ *ᵥ x = ∑ j ∈ S, x j • fun i ↦ Φ i j := by
  ext i
  change (∑ j : n, Φ i j * x j) = (∑ j ∈ S, x j • fun i' ↦ Φ i' j) i
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  symm
  refine (Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ ?_).trans
    (Finset.sum_congr rfl fun j _ ↦ mul_comm (x j) (Φ i j))
  rw [hx j hj, zero_mul]

private lemma cvecL2NormSq_eq_sum_of_support {n : Type*} [Fintype n]
    {S : Finset n} {x : n → ℂ} (hx : ∀ j ∉ S, x j = 0) :
    cvecL2NormSq x = ∑ j ∈ S, ‖x j‖ ^ 2 := by
  rw [cvecL2NormSq_def]
  symm
  refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ ?_
  simp [hx j hj]

/-- Unit-norm column matrices with mutual coherence bounded by `μ` satisfy Complex RIP of
every order `k ≥ 1` with distortion constant `(k - 1) * μ`. -/
theorem isComplexRestrictedIsometry_of_isCoherenceBounded
    {m n : Type*} [Fintype m] [Fintype n] {Φ : Matrix m n ℂ} {μ : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hunit : Φ.IsUnitNormCols) (hcoh : Φ.IsCoherenceBounded μ) :
    Φ.IsComplexRestrictedIsometry k (((k : ℝ) - 1) * μ) := by
  classical
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hμ0 : 0 ≤ μ := hcoh.1
  rw [isComplexRestrictedIsometry_iff_abs]
  refine ⟨mul_nonneg (by linarith) hμ0, fun x hx ↦ ?_⟩
  rcases hx with ⟨S, hS, hx0⟩
  rw [mulVec_eq_sum_col_of_support Φ hx0, ← re_cvecInner_self,
    cvecInner_sum_left, cvecL2NormSq_eq_sum_of_support hx0]
  have hexp : (∑ r ∈ S, cvecInner (x r • fun i ↦ Φ i r) (∑ s ∈ S, x s • fun i ↦ Φ i s)).re =
      (∑ r ∈ S, ‖x r‖ ^ 2) +
        ∑ r ∈ S, ∑ s ∈ S.erase r,
          (x r * starRingEnd ℂ (x s) * cvecInner (fun i ↦ Φ i r) (fun i ↦ Φ i s)).re := by
    rw [Complex.re_sum]
    have hsplit : ∀ r ∈ S,
        (cvecInner (x r • fun i ↦ Φ i r) (∑ s ∈ S, x s • fun i ↦ Φ i s)).re =
          ‖x r‖ ^ 2 + ∑ s ∈ S.erase r,
            (x r * starRingEnd ℂ (x s) * cvecInner (fun i ↦ Φ i r) (fun i ↦ Φ i s)).re := by
      intro r hr
      rw [cvecInner_sum_right, Complex.re_sum, ← Finset.add_sum_erase _ _ hr]
      congr 1
      · rw [cvecInner_smul_left, cvecInner_smul_right, hunit.cvecInner_col_self r, mul_one,
          Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [cvecInner_smul_left, cvecInner_smul_right, mul_assoc]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  rw [hexp, add_sub_cancel_left]
  by_cases hS0 : S.card = 0
  · rw [Finset.card_eq_zero.mp hS0]
    simp
  have hS1 : 1 ≤ S.card := Nat.pos_of_ne_zero hS0
  have h1 : |∑ r ∈ S, ∑ s ∈ S.erase r,
        (x r * starRingEnd ℂ (x s) * cvecInner (fun i ↦ Φ i r) (fun i ↦ Φ i s)).re| ≤
      ∑ r ∈ S, ∑ s ∈ S.erase r, μ * (‖x r‖ * ‖x s‖) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs ↦ ?_)
    have hrs : r ≠ s := (Finset.ne_of_mem_erase hs).symm
    have hre := Complex.abs_re_le_norm
      (x r * starRingEnd ℂ (x s) * cvecInner (fun i ↦ Φ i r) (fun i ↦ Φ i s))
    rw [norm_mul, norm_mul, RCLike.norm_conj] at hre
    have hc := hcoh.2 r s hrs
    exact hre.trans ((mul_le_mul_of_nonneg_left hc
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (mul_comm _ _))
  have h2 : (∑ r ∈ S, ∑ s ∈ S.erase r, μ * (‖x r‖ * ‖x s‖)) ≤
      (μ / 2) * ∑ r ∈ S, ∑ s ∈ S.erase r, (‖x r‖ ^ 2 + ‖x s‖ ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    nlinarith [sq_nonneg (‖x r‖ - ‖x s‖)]
  have h3 : (∑ r ∈ S, ∑ s ∈ S.erase r, (‖x r‖ ^ 2 + ‖x s‖ ^ 2)) =
      2 * ((S.card : ℝ) - 1) * ∑ r ∈ S, ‖x r‖ ^ 2 := by
    have hleft : (∑ r ∈ S, ∑ s ∈ S.erase r, ‖x r‖ ^ 2) =
        ((S.card : ℝ) - 1) * ∑ r ∈ S, ‖x r‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.sum_const, Finset.card_erase_of_mem hr, nsmul_eq_mul, Nat.cast_sub hS1,
        Nat.cast_one]
    have hright : (∑ r ∈ S, ∑ s ∈ S.erase r, ‖x s‖ ^ 2) =
        ((S.card : ℝ) - 1) * ∑ s ∈ S, ‖x s‖ ^ 2 := by
      have hcomm : (∑ r ∈ S, ∑ s ∈ S.erase r, ‖x s‖ ^ 2) =
          ∑ r ∈ S, ∑ s ∈ S, if s ≠ r then ‖x s‖ ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext s
        simp [Finset.mem_erase, and_comm]
      rw [hcomm, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hflt : (∑ r ∈ S, if s ≠ r then ‖x s‖ ^ 2 else (0 : ℝ)) =
          ∑ r ∈ S.erase s, ‖x s‖ ^ 2 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext r
        simp [Finset.mem_erase, ne_comm, and_comm]
      rw [hflt, Finset.sum_const, Finset.card_erase_of_mem hs, nsmul_eq_mul, Nat.cast_sub hS1,
        Nat.cast_one]
    have hadd : (∑ r ∈ S, ∑ s ∈ S.erase r, (‖x r‖ ^ 2 + ‖x s‖ ^ 2)) =
        (∑ r ∈ S, ∑ s ∈ S.erase r, ‖x r‖ ^ 2) + ∑ r ∈ S, ∑ s ∈ S.erase r, ‖x s‖ ^ 2 := by
      simp_rw [Finset.sum_add_distrib]
    rw [hadd, hleft, hright]
    ring
  have hScardR : (S.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hS
  have hsum_nn : 0 ≤ ∑ r ∈ S, ‖x r‖ ^ 2 := Finset.sum_nonneg fun r _ ↦ sq_nonneg _
  calc |∑ r ∈ S, ∑ s ∈ S.erase r,
        (x r * starRingEnd ℂ (x s) * cvecInner (fun i ↦ Φ i r) (fun i ↦ Φ i s)).re|
      ≤ (μ / 2) * (2 * ((S.card : ℝ) - 1) * ∑ r ∈ S, ‖x r‖ ^ 2) := by
          exact h1.trans (h2.trans_eq (by rw [h3]))
    _ = ((S.card : ℝ) - 1) * μ * ∑ r ∈ S, ‖x r‖ ^ 2 := by ring
    _ ≤ ((k : ℝ) - 1) * μ * ∑ r ∈ S, ‖x r‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ hsum_nn
          exact mul_le_mul_of_nonneg_right (by linarith) hμ0

/-- Specialization of `isComplexRestrictedIsometry_of_isCoherenceBounded` to `Φ.columnCoherence`. -/
theorem isComplexRestrictedIsometry_of_columnCoherence
    {m n : Type*} [Fintype m] [Fintype n] {Φ : Matrix m n ℂ} {k : ℕ}
    (hk : 1 ≤ k) (hunit : Φ.IsUnitNormCols) :
    Φ.IsComplexRestrictedIsometry k (((k : ℝ) - 1) * Φ.columnCoherence) :=
  isComplexRestrictedIsometry_of_isCoherenceBounded hk hunit (isCoherenceBounded_columnCoherence Φ)

/-- Concrete nontrivial witness: the $2 \times 2$ complex identity matrix has unit-norm columns,
zero coherence, and both complex and realified RIP of order `2` with constant `0`. -/
theorem complexRIP_witness_identity_two :
    let Φ : Matrix (Fin 2) (Fin 2) ℂ := 1
    Φ.IsUnitNormCols ∧ Φ.columnCoherence = 0 ∧
      Φ.IsComplexRestrictedIsometry 2 0 ∧
      (Φ.realifyRIP).IsRestrictedIsometry 2 0 := by
  intro Φ
  have hunit : Φ.IsUnitNormCols := by
    intro j
    fin_cases j <;> simp [Φ, cvecL2Norm_def, cvecL2NormSq_def, Fin.sum_univ_two]
  have hcoh0 : Φ.IsCoherenceBounded 0 := by
    refine ⟨le_rfl, fun r s hrs ↦ ?_⟩
    fin_cases r <;> fin_cases s <;>
      simp_all [Φ, cvecInner_def, Fin.sum_univ_two]
  have hcc : Φ.columnCoherence = 0 :=
    le_antisymm (columnCoherence_le_iff.mpr hcoh0) (columnCoherence_nonneg Φ)
  have hrip : Φ.IsComplexRestrictedIsometry 2 0 := by
    simpa [hcc] using isComplexRestrictedIsometry_of_columnCoherence (k := 2) (by omega) hunit
  exact ⟨hunit, hcc, hrip, hrip.isRestrictedIsometry_realifyRIP⟩

end CoherenceToRIP

end Matrix
