module

public import PaperLib.NumericalAnalysis.LinearAlgebra.DiagonalSparsity.Diagonals
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Permutation

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Matrix Bandwidth, Clamped Bandwidth, Real Bandwidth, and $\varepsilon$-Bandwidth

Reusable numerical linear algebra infrastructure on `Matrix (Fin n) (Fin n) R`, built on
`Matrix.nonzeroDiagSet`, `Matrix.IsBanded`, and `Equiv.Perm.permMatrix`:

1. **Directed, total, and clamped bandwidths**: `Matrix.upperBandwidth` ($u(A)$),
   `Matrix.lowerBandwidth` ($l(A)$), `Matrix.totalBandwidth` ($b(A) = (u(A) + l(A))_+$ with
   `0 ≤ u(A) + l(A)`), and `Matrix.clampedBandwidth` ($b_+(A) = u(A)_+ + l(A)_+$), agreeing
   whenever $u(A), l(A) \ge 0$ (e.g., given a nonzero diagonal entry or `IsUnit A.det`).
2. **Permutation-minimized and perturbation-tolerant bandwidths**: `Matrix.realBandwidth` and
   `Matrix.realClampedBandwidth` (bridged to
   `P.permMatrix R * A * (P.permMatrix R)ᵀ = A.submatrix P P`), and `Matrix.epsBandwidth` /
   `Matrix.epsClampedBandwidth` over normwise perturbations `‖B‖ ≤ ε * ‖A‖`.
3. **Algebraic, product, and polynomial bounds**: zero, identity, diagonal, scaling, transpose, and
   conjugate-transpose identities; additive and multiplicative bounds (requiring $A + B \ne 0$ or
   $A B \ne 0$ for unclamped directed bounds vs. unconditional `totalBandwidth_mul_le`);
   unconditional `clampedBandwidth` / `realClampedBandwidth` polynomial bounds; and
   invertible-determinant / nonzero-diagonal polynomial bounds for `realBandwidth` and
   `epsBandwidth`.
4. **Concrete witnesses and sharpness**: `n × n` tridiagonal matrices ($b \ne 0$, $n \ge 2$) have
   `totalBandwidth = 2` and `realBandwidth = 2`; the `2 × 2` and `3 × 3` nilpotent Jordan blocks
   show that `IsUnit A.det` (or clamping) is essential and `p.coeff 0 = 0` alone does not suffice;
   plus concrete `Fin 2` `epsBandwidth` witnesses under elementwise and `ℓ²` operator norms.

## Main declarations

- `Matrix.upperBandwidth`, `Matrix.lowerBandwidth`, `Matrix.totalBandwidth`,
  `Matrix.clampedBandwidth`, `Matrix.zero_le_upperBandwidth_add_lowerBandwidth`,
  `Matrix.coe_totalBandwidth`, `Matrix.totalBandwidth_le_clampedBandwidth`,
  `Matrix.totalBandwidth_eq_clampedBandwidth_of_isUnit_det`.
- `Matrix.permMatrix_mul_mul_transpose_permMatrix`, `Matrix.realBandwidth`,
  `Matrix.realClampedBandwidth`, `Matrix.epsBandwidth`, `Matrix.epsClampedBandwidth`.
- `Matrix.upperBandwidth_add_le`, `Matrix.lowerBandwidth_add_le`, `Matrix.upperBandwidth_mul_le`,
  `Matrix.lowerBandwidth_mul_le`, `Matrix.totalBandwidth_mul_le`,
  `Matrix.clampedBandwidth_aeval_le`, `Matrix.realClampedBandwidth_aeval_le`,
  `Matrix.realBandwidth_aeval_le_of_isUnit`, `Matrix.epsBandwidth_aeval_le_of_isUnit`.
- `Matrix.tridiagonal_totalBandwidth_eq_two`, `Matrix.tridiagonal_realBandwidth_eq_two`,
  `Matrix.nilpotent_two_realBandwidth_eq_zero_and_one_add_eq_one`,
  `Matrix.nilpotent_three_realBandwidth_eq_zero_and_add_sq_eq_one`,
  `Matrix.epsBandwidth_fin_two_witness`, `Matrix.epsBandwidth_aeval_fin_two_witness`.
-/

@[expose] public section

open scoped Pointwise

namespace Matrix

/-! ### 1. Directed, Total, and Clamped Bandwidths -/

section BasicBandwidth

variable {n : ℕ} {R : Type*}

/-- Upper bandwidth $u(A)$: maximum nonzero diagonal index `(j : ℤ) - (i : ℤ)`
(or `0` if `A = 0`). -/
noncomputable def upperBandwidth [Zero R] (A : Matrix (Fin n) (Fin n) R) : ℤ :=
  if h : A.nonzeroDiagSet.Nonempty then A.nonzeroDiagSet.max' h else 0

theorem upperBandwidth_def [Zero R] (A : Matrix (Fin n) (Fin n) R) : A.upperBandwidth =
    if h : A.nonzeroDiagSet.Nonempty then A.nonzeroDiagSet.max' h else 0 := rfl

/-- Lower bandwidth $l(A)$: maximum negated nonzero diagonal index `(i : ℤ) - (j : ℤ)`
(or `0` if `A = 0`). -/
noncomputable def lowerBandwidth [Zero R] (A : Matrix (Fin n) (Fin n) R) : ℤ :=
  if h : (-A.nonzeroDiagSet).Nonempty then (-A.nonzeroDiagSet).max' h else 0

theorem lowerBandwidth_def [Zero R] (A : Matrix (Fin n) (Fin n) R) : A.lowerBandwidth =
    if h : (-A.nonzeroDiagSet).Nonempty then (-A.nonzeroDiagSet).max' h else 0 := rfl

/-- Total bandwidth $b(A) = (u(A) + l(A))_+$ of `A`. -/
noncomputable def totalBandwidth [Zero R] (A : Matrix (Fin n) (Fin n) R) : ℕ :=
  (A.upperBandwidth + A.lowerBandwidth).toNat

theorem totalBandwidth_def [Zero R] (A : Matrix (Fin n) (Fin n) R) :
    A.totalBandwidth = (A.upperBandwidth + A.lowerBandwidth).toNat := rfl

/-- Clamped bandwidth $b_+(A) = u(A)_+ + l(A)_+$ of `A`. -/
noncomputable def clampedBandwidth [Zero R] (A : Matrix (Fin n) (Fin n) R) : ℕ :=
  A.upperBandwidth.toNat + A.lowerBandwidth.toNat

theorem clampedBandwidth_def [Zero R] (A : Matrix (Fin n) (Fin n) R) :
    A.clampedBandwidth = A.upperBandwidth.toNat + A.lowerBandwidth.toNat := rfl

section NonzeroDiagHelpers
variable [Zero R]

theorem nonzeroDiagSet_nonempty_iff_ne_zero {A : Matrix (Fin n) (Fin n) R} :
    A.nonzeroDiagSet.Nonempty ↔ A ≠ 0 := by
  refine ⟨fun ⟨k, hk⟩ h0 ↦ by subst h0; simp at hk, fun hne ↦ ?_⟩
  have hij : ∃ i j : Fin n, A i j ≠ 0 := by
    by_contra h; push Not at h; exact hne (Matrix.ext fun i j ↦ h i j)
  rcases hij with ⟨i, j, hij⟩; exact ⟨(j : ℤ) - (i : ℤ), sub_mem_nonzeroDiagSet_of_ne_zero hij⟩

theorem nonzeroDiagSet_eq_empty_iff {A : Matrix (Fin n) (Fin n) R} :
    A.nonzeroDiagSet = ∅ ↔ A = 0 := by
  rw [← Finset.not_nonempty_iff_eq_empty, nonzeroDiagSet_nonempty_iff_ne_zero, not_not]

theorem le_upperBandwidth_of_mem_nonzeroDiagSet {A : Matrix (Fin n) (Fin n) R} {k : ℤ}
    (hk : k ∈ A.nonzeroDiagSet) : k ≤ A.upperBandwidth := by
  have h : A.nonzeroDiagSet.Nonempty := ⟨k, hk⟩
  simp only [upperBandwidth_def, h, ↓reduceDIte]; exact Finset.le_max' _ k hk

theorem sub_le_upperBandwidth_of_ne_zero {A : Matrix (Fin n) (Fin n) R} {i j : Fin n}
    (hij : A i j ≠ 0) : (j : ℤ) - (i : ℤ) ≤ A.upperBandwidth :=
  le_upperBandwidth_of_mem_nonzeroDiagSet (sub_mem_nonzeroDiagSet_of_ne_zero hij)

theorem upperBandwidth_mem_nonzeroDiagSet_of_ne_zero {A : Matrix (Fin n) (Fin n) R}
    (hA : A ≠ 0) : A.upperBandwidth ∈ A.nonzeroDiagSet := by
  have h := nonzeroDiagSet_nonempty_iff_ne_zero.mpr hA
  simp only [upperBandwidth_def, h, ↓reduceDIte]; exact Finset.max'_mem _ h

theorem lowerBandwidth_eq_upperBandwidth_transpose (A : Matrix (Fin n) (Fin n) R) :
    A.lowerBandwidth = Aᵀ.upperBandwidth := by
  simp only [lowerBandwidth_def, upperBandwidth_def, nonzeroDiagSet_transpose]

@[simp] theorem upperBandwidth_transpose (A : Matrix (Fin n) (Fin n) R) :
    Aᵀ.upperBandwidth = A.lowerBandwidth := (lowerBandwidth_eq_upperBandwidth_transpose A).symm

@[simp] theorem lowerBandwidth_transpose (A : Matrix (Fin n) (Fin n) R) :
    Aᵀ.lowerBandwidth = A.upperBandwidth := by
  rw [lowerBandwidth_eq_upperBandwidth_transpose, transpose_transpose]

theorem neg_le_lowerBandwidth_of_mem_nonzeroDiagSet {A : Matrix (Fin n) (Fin n) R} {k : ℤ}
    (hk : k ∈ A.nonzeroDiagSet) : -k ≤ A.lowerBandwidth := by
  rw [lowerBandwidth_eq_upperBandwidth_transpose]
  exact le_upperBandwidth_of_mem_nonzeroDiagSet
    (by rw [nonzeroDiagSet_transpose, Finset.mem_neg]; exact ⟨k, hk, rfl⟩)

theorem neg_lowerBandwidth_le_of_mem_nonzeroDiagSet {A : Matrix (Fin n) (Fin n) R} {k : ℤ}
    (hk : k ∈ A.nonzeroDiagSet) : -A.lowerBandwidth ≤ k := by
  have := neg_le_lowerBandwidth_of_mem_nonzeroDiagSet hk; omega

theorem sub_le_lowerBandwidth_of_ne_zero {A : Matrix (Fin n) (Fin n) R} {i j : Fin n}
    (hij : A i j ≠ 0) : (i : ℤ) - (j : ℤ) ≤ A.lowerBandwidth := by
  have := neg_le_lowerBandwidth_of_mem_nonzeroDiagSet (sub_mem_nonzeroDiagSet_of_ne_zero hij); omega

theorem neg_lowerBandwidth_mem_nonzeroDiagSet_of_ne_zero {A : Matrix (Fin n) (Fin n) R}
    (hA : A ≠ 0) : -A.lowerBandwidth ∈ A.nonzeroDiagSet := by
  have hAt : Aᵀ ≠ 0 := fun h ↦ hA (by simpa using congrArg Matrix.transpose h)
  have hmem := upperBandwidth_mem_nonzeroDiagSet_of_ne_zero hAt
  rw [upperBandwidth_transpose, nonzeroDiagSet_transpose, Finset.mem_neg] at hmem
  rcases hmem with ⟨y, hy, hy'⟩; rwa [show -A.lowerBandwidth = y by omega]

/-- For every square matrix `A`, `0 ≤ A.upperBandwidth + A.lowerBandwidth`. -/
theorem zero_le_upperBandwidth_add_lowerBandwidth (A : Matrix (Fin n) (Fin n) R) :
    0 ≤ A.upperBandwidth + A.lowerBandwidth := by
  by_cases hA : A = 0
  · subst hA; simp [upperBandwidth_def, lowerBandwidth_def]
  · obtain ⟨k, hk⟩ := nonzeroDiagSet_nonempty_iff_ne_zero.mpr hA
    have hu := le_upperBandwidth_of_mem_nonzeroDiagSet hk
    have hl := neg_le_lowerBandwidth_of_mem_nonzeroDiagSet hk; omega

@[simp] theorem coe_totalBandwidth (A : Matrix (Fin n) (Fin n) R) :
    (A.totalBandwidth : ℤ) = A.upperBandwidth + A.lowerBandwidth :=
  Int.toNat_of_nonneg (zero_le_upperBandwidth_add_lowerBandwidth A)

theorem totalBandwidth_le_clampedBandwidth (A : Matrix (Fin n) (Fin n) R) :
    A.totalBandwidth ≤ A.clampedBandwidth := by
  zify; rw [coe_totalBandwidth, clampedBandwidth_def]; push_cast; omega

theorem totalBandwidth_eq_clampedBandwidth_of_nonneg {A : Matrix (Fin n) (Fin n) R}
    (hu : 0 ≤ A.upperBandwidth) (hl : 0 ≤ A.lowerBandwidth) :
    A.totalBandwidth = A.clampedBandwidth := by
  zify; rw [coe_totalBandwidth, clampedBandwidth_def]; push_cast; omega

theorem upperBandwidth_nonneg_of_diag_ne_zero {A : Matrix (Fin n) (Fin n) R}
    (h : ∃ i : Fin n, A i i ≠ 0) : 0 ≤ A.upperBandwidth := by
  rcases h with ⟨i, hi⟩; simpa using sub_le_upperBandwidth_of_ne_zero hi

theorem lowerBandwidth_nonneg_of_diag_ne_zero {A : Matrix (Fin n) (Fin n) R}
    (h : ∃ i : Fin n, A i i ≠ 0) : 0 ≤ A.lowerBandwidth := by
  rcases h with ⟨i, hi⟩; simpa using sub_le_lowerBandwidth_of_ne_zero hi

theorem totalBandwidth_eq_clampedBandwidth_of_diag_ne_zero {A : Matrix (Fin n) (Fin n) R}
    (h : ∃ i : Fin n, A i i ≠ 0) : A.totalBandwidth = A.clampedBandwidth :=
  totalBandwidth_eq_clampedBandwidth_of_nonneg
    (upperBandwidth_nonneg_of_diag_ne_zero h) (lowerBandwidth_nonneg_of_diag_ne_zero h)

@[simp] theorem upperBandwidth_zero : (0 : Matrix (Fin n) (Fin n) R).upperBandwidth = 0 := by
  simp [upperBandwidth_def]

@[simp] theorem lowerBandwidth_zero : (0 : Matrix (Fin n) (Fin n) R).lowerBandwidth = 0 := by
  simp [lowerBandwidth_def]

@[simp] theorem totalBandwidth_zero : (0 : Matrix (Fin n) (Fin n) R).totalBandwidth = 0 := by
  simp [totalBandwidth_def]

@[simp] theorem clampedBandwidth_zero : (0 : Matrix (Fin n) (Fin n) R).clampedBandwidth = 0 := by
  simp [clampedBandwidth_def]

@[simp] theorem totalBandwidth_transpose (A : Matrix (Fin n) (Fin n) R) :
    Aᵀ.totalBandwidth = A.totalBandwidth := by simp [totalBandwidth_def, add_comm]

@[simp] theorem clampedBandwidth_transpose (A : Matrix (Fin n) (Fin n) R) :
    Aᵀ.clampedBandwidth = A.clampedBandwidth := by simp [clampedBandwidth_def, add_comm]

theorem upperBandwidth_eq_zero_of_subset_singleton_zero {A : Matrix (Fin n) (Fin n) R}
    (h : A.nonzeroDiagSet ⊆ {0}) : A.upperBandwidth = 0 := by
  by_cases hne : A.nonzeroDiagSet.Nonempty
  · have hsub : A.nonzeroDiagSet = {0} := Finset.eq_singleton_iff_nonempty_unique_mem.mpr
      ⟨hne, fun k hk ↦ Finset.mem_singleton.mp (h hk)⟩
    simp [upperBandwidth_def, hsub]
  · simp [upperBandwidth_def, hne]

theorem lowerBandwidth_eq_zero_of_subset_singleton_zero {A : Matrix (Fin n) (Fin n) R}
    (h : A.nonzeroDiagSet ⊆ {0}) : A.lowerBandwidth = 0 := by
  rw [lowerBandwidth_eq_upperBandwidth_transpose]
  refine upperBandwidth_eq_zero_of_subset_singleton_zero fun k hk ↦ ?_
  rw [nonzeroDiagSet_transpose, Finset.mem_neg] at hk
  rcases hk with ⟨y, hy, rfl⟩; simp [Finset.mem_singleton.mp (h hy)]

private lemma nonzeroDiagSet_diagonal_subset (d : Fin n → R) :
    (Matrix.diagonal d).nonzeroDiagSet ⊆ {0} := fun k hk ↦ by
  rcases mem_nonzeroDiagSet_iff.mp hk with ⟨i, j, rfl, hne⟩
  have hij : i = j := by_contra fun h ↦ hne (Matrix.diagonal_apply_ne d h)
  subst hij; simp

@[simp] theorem upperBandwidth_diagonal (d : Fin n → R) :
    (Matrix.diagonal d).upperBandwidth = 0 :=
  upperBandwidth_eq_zero_of_subset_singleton_zero (nonzeroDiagSet_diagonal_subset d)

@[simp] theorem lowerBandwidth_diagonal (d : Fin n → R) :
    (Matrix.diagonal d).lowerBandwidth = 0 :=
  lowerBandwidth_eq_zero_of_subset_singleton_zero (nonzeroDiagSet_diagonal_subset d)

@[simp] theorem totalBandwidth_diagonal (d : Fin n → R) :
    (Matrix.diagonal d).totalBandwidth = 0 := by
  simp [totalBandwidth_def]

@[simp] theorem clampedBandwidth_diagonal (d : Fin n → R) :
    (Matrix.diagonal d).clampedBandwidth = 0 := by simp [clampedBandwidth_def]

@[simp] theorem upperBandwidth_one [One R] : (1 : Matrix (Fin n) (Fin n) R).upperBandwidth = 0 :=
  upperBandwidth_eq_zero_of_subset_singleton_zero
    ((nonzeroDiagSet_one_subset (R := R) n).trans Finset.inter_subset_left)

@[simp] theorem lowerBandwidth_one [One R] : (1 : Matrix (Fin n) (Fin n) R).lowerBandwidth = 0 :=
  lowerBandwidth_eq_zero_of_subset_singleton_zero
    ((nonzeroDiagSet_one_subset (R := R) n).trans Finset.inter_subset_left)

@[simp] theorem totalBandwidth_one [One R] : (1 : Matrix (Fin n) (Fin n) R).totalBandwidth = 0 := by
  simp [totalBandwidth_def]

@[simp] theorem clampedBandwidth_one [One R] :
    (1 : Matrix (Fin n) (Fin n) R).clampedBandwidth = 0 := by simp [clampedBandwidth_def]

private lemma upper_lower_smul_le {S : Type*} [SMulZeroClass S R] {c : S}
    {A : Matrix (Fin n) (Fin n) R} (hcA : c • A ≠ 0) :
    (c • A).upperBandwidth ≤ A.upperBandwidth ∧ (c • A).lowerBandwidth ≤ A.lowerBandwidth := by
  have hu := le_upperBandwidth_of_mem_nonzeroDiagSet
    (nonzeroDiagSet_smul_subset c A (upperBandwidth_mem_nonzeroDiagSet_of_ne_zero hcA))
  have hl := neg_le_lowerBandwidth_of_mem_nonzeroDiagSet
    (nonzeroDiagSet_smul_subset c A (neg_lowerBandwidth_mem_nonzeroDiagSet_of_ne_zero hcA))
  exact ⟨hu, by omega⟩

theorem totalBandwidth_smul_le {S : Type*} [SMulZeroClass S R] (c : S)
    (A : Matrix (Fin n) (Fin n) R) :
    (c • A).totalBandwidth ≤ A.totalBandwidth := by
  by_cases hcA : c • A = 0
  · simp [hcA]
  · obtain ⟨hu, hl⟩ := upper_lower_smul_le hcA
    zify; rw [coe_totalBandwidth, coe_totalBandwidth]; omega

theorem clampedBandwidth_smul_le {S : Type*} [SMulZeroClass S R] (c : S)
    (A : Matrix (Fin n) (Fin n) R) : (c • A).clampedBandwidth ≤ A.clampedBandwidth := by
  by_cases hcA : c • A = 0 <;> [simp [hcA];
    (obtain ⟨hu, hl⟩ := upper_lower_smul_le hcA; rw [clampedBandwidth_def, clampedBandwidth_def];
     exact Nat.add_le_add (Int.toNat_le_toNat hu) (Int.toNat_le_toNat hl))]

theorem upperBandwidth_smul_of_ne_zero {S : Type*} [Zero S] [SMulZeroClass S R]
    [NoZeroSMulDivisors S R] {c : S} (hc : c ≠ 0) (A : Matrix (Fin n) (Fin n) R) :
    (c • A).upperBandwidth = A.upperBandwidth := by
  simp only [upperBandwidth_def, nonzeroDiagSet_smul hc A]

theorem lowerBandwidth_smul_of_ne_zero {S : Type*} [Zero S] [SMulZeroClass S R]
    [NoZeroSMulDivisors S R] {c : S} (hc : c ≠ 0) (A : Matrix (Fin n) (Fin n) R) :
    (c • A).lowerBandwidth = A.lowerBandwidth := by
  simp only [lowerBandwidth_def, nonzeroDiagSet_smul hc A]

theorem totalBandwidth_smul_of_ne_zero {S : Type*} [Zero S] [SMulZeroClass S R]
    [NoZeroSMulDivisors S R] {c : S} (hc : c ≠ 0) (A : Matrix (Fin n) (Fin n) R) :
    (c • A).totalBandwidth = A.totalBandwidth := by
  simp [totalBandwidth_def, upperBandwidth_smul_of_ne_zero hc, lowerBandwidth_smul_of_ne_zero hc]

theorem clampedBandwidth_smul_of_ne_zero {S : Type*} [Zero S] [SMulZeroClass S R]
    [NoZeroSMulDivisors S R] {c : S} (hc : c ≠ 0) (A : Matrix (Fin n) (Fin n) R) :
    (c • A).clampedBandwidth = A.clampedBandwidth := by
  simp [clampedBandwidth_def, upperBandwidth_smul_of_ne_zero hc, lowerBandwidth_smul_of_ne_zero hc]
end NonzeroDiagHelpers

section ConjTransposeBandwidth
variable [AddMonoid R] [StarAddMonoid R]
@[simp] theorem upperBandwidth_conjTranspose (A : Matrix (Fin n) (Fin n) R) :
    Aᴴ.upperBandwidth = A.lowerBandwidth := by
  simp only [upperBandwidth_def, lowerBandwidth_def, nonzeroDiagSet_conjTranspose]

@[simp] theorem lowerBandwidth_conjTranspose (A : Matrix (Fin n) (Fin n) R) :
    Aᴴ.lowerBandwidth = A.upperBandwidth := by
  simp only [lowerBandwidth_def, upperBandwidth_def, nonzeroDiagSet_conjTranspose, neg_neg]

@[simp] theorem totalBandwidth_conjTranspose (A : Matrix (Fin n) (Fin n) R) :
    Aᴴ.totalBandwidth = A.totalBandwidth := by simp [totalBandwidth_def, add_comm]

@[simp] theorem clampedBandwidth_conjTranspose (A : Matrix (Fin n) (Fin n) R) :
    Aᴴ.clampedBandwidth = A.clampedBandwidth := by simp [clampedBandwidth_def, add_comm]
end ConjTransposeBandwidth

section DeterminantNonneg
variable [CommRing R]

theorem upperBandwidth_nonneg_of_isUnit_det {A : Matrix (Fin n) (Fin n) R}
    (hdet : IsUnit A.det) : 0 ≤ A.upperBandwidth := by
  by_contra hneg; push Not at hneg
  have hne : A.nonzeroDiagSet.Nonempty := by
    by_contra hempty; simp [upperBandwidth_def, hempty] at hneg
  obtain ⟨i₀, _, -, hij₀⟩ := mem_nonzeroDiagSet_iff.mp hne.choose_spec
  have hle : ∀ i j : Fin n, i ≤ j → A i j = 0 := fun i j hij ↦ by
    by_contra hne_entry; have := sub_le_upperBandwidth_of_ne_zero hne_entry; omega
  have hdet0 : A.det = 0 := by
    rw [Matrix.det_of_isLowerTriangular A fun i j hij ↦ hle i j hij.le]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (hle i₀ i₀ le_rfl)
  rw [hdet0, isUnit_zero_iff] at hdet
  have : Subsingleton R := subsingleton_of_zero_eq_one hdet; exact hij₀ (Subsingleton.elim _ _)

theorem lowerBandwidth_nonneg_of_isUnit_det {A : Matrix (Fin n) (Fin n) R}
    (hdet : IsUnit A.det) : 0 ≤ A.lowerBandwidth := by
  rw [lowerBandwidth_eq_upperBandwidth_transpose]
  exact upperBandwidth_nonneg_of_isUnit_det (by simpa using hdet)

theorem totalBandwidth_eq_clampedBandwidth_of_isUnit_det {A : Matrix (Fin n) (Fin n) R}
    (hdet : IsUnit A.det) : A.totalBandwidth = A.clampedBandwidth :=
  totalBandwidth_eq_clampedBandwidth_of_nonneg
    (upperBandwidth_nonneg_of_isUnit_det hdet) (lowerBandwidth_nonneg_of_isUnit_det hdet)
end DeterminantNonneg
end BasicBandwidth

/-! ### 2. Permutation Similarity, Real Bandwidth, and $\varepsilon$-Bandwidth -/

section RealAndEpsBandwidth
variable {n : ℕ} {R : Type*}

/-- Conjugating `A` by `P.permMatrix R` coincides with `A.submatrix P P`. -/
theorem permMatrix_mul_mul_transpose_permMatrix [NonAssocSemiring R]
    (P : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) R) :
    P.permMatrix R * A * (P.permMatrix R)ᵀ = A.submatrix P P := by
  rw [PEquiv.toMatrix_toPEquiv_mul, transpose_permMatrix]
  change (A.submatrix P id) * P⁻¹.toPEquiv.toMatrix = A.submatrix P P
  rw [PEquiv.mul_toMatrix_toPEquiv]; rfl

theorem transpose_permMatrix_mul_mul_permMatrix [NonAssocSemiring R]
    (P : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) R) :
    (P.permMatrix R)ᵀ * A * P.permMatrix R = A.submatrix P.symm P.symm := by
  simpa [transpose_permMatrix, Equiv.Perm.inv_def] using
    permMatrix_mul_mul_transpose_permMatrix P.symm A

/-- Real bandwidth of `A`: minimum total bandwidth under symmetric permutations `A.submatrix P P`.
-/
noncomputable def realBandwidth [Zero R] (A : Matrix (Fin n) (Fin n) R) : ℕ :=
  sInf { l : ℕ | ∃ P : Equiv.Perm (Fin n), (A.submatrix P P).totalBandwidth = l }

theorem realBandwidth_def [Zero R] (A : Matrix (Fin n) (Fin n) R) : A.realBandwidth =
    sInf { l : ℕ | ∃ P : Equiv.Perm (Fin n), (A.submatrix P P).totalBandwidth = l } := rfl

/-- Real clamped bandwidth of `A`: minimum clamped bandwidth under `A.submatrix P P`. -/
noncomputable def realClampedBandwidth [Zero R] (A : Matrix (Fin n) (Fin n) R) : ℕ :=
  sInf { l : ℕ | ∃ P : Equiv.Perm (Fin n), (A.submatrix P P).clampedBandwidth = l }

theorem realClampedBandwidth_def [Zero R] (A : Matrix (Fin n) (Fin n) R) : A.realClampedBandwidth =
    sInf { l : ℕ | ∃ P : Equiv.Perm (Fin n), (A.submatrix P P).clampedBandwidth = l } := rfl

section RealBandwidthAPI
variable [Zero R]
theorem realBandwidth_le_of_perm (A : Matrix (Fin n) (Fin n) R) (P : Equiv.Perm (Fin n)) :
    A.realBandwidth ≤ (A.submatrix P P).totalBandwidth := Nat.sInf_le ⟨P, rfl⟩

theorem realClampedBandwidth_le_of_perm (A : Matrix (Fin n) (Fin n) R) (P : Equiv.Perm (Fin n)) :
    A.realClampedBandwidth ≤ (A.submatrix P P).clampedBandwidth := Nat.sInf_le ⟨P, rfl⟩

theorem realBandwidth_le_totalBandwidth (A : Matrix (Fin n) (Fin n) R) :
    A.realBandwidth ≤ A.totalBandwidth := realBandwidth_le_of_perm A 1

theorem realClampedBandwidth_le_clampedBandwidth (A : Matrix (Fin n) (Fin n) R) :
    A.realClampedBandwidth ≤ A.clampedBandwidth := realClampedBandwidth_le_of_perm A 1

theorem exists_perm_totalBandwidth_eq_realBandwidth (A : Matrix (Fin n) (Fin n) R) :
    ∃ P : Equiv.Perm (Fin n), (A.submatrix P P).totalBandwidth = A.realBandwidth :=
  Nat.sInf_mem (⟨A.totalBandwidth, 1, rfl⟩ :
    { l : ℕ | ∃ P : Equiv.Perm (Fin n), (A.submatrix P P).totalBandwidth = l }.Nonempty)

theorem exists_perm_clampedBandwidth_eq_realClampedBandwidth (A : Matrix (Fin n) (Fin n) R) :
    ∃ P : Equiv.Perm (Fin n), (A.submatrix P P).clampedBandwidth = A.realClampedBandwidth :=
  Nat.sInf_mem (⟨A.clampedBandwidth, 1, rfl⟩ :
    { l : ℕ | ∃ P : Equiv.Perm (Fin n), (A.submatrix P P).clampedBandwidth = l }.Nonempty)

theorem realBandwidth_le_realClampedBandwidth (A : Matrix (Fin n) (Fin n) R) :
    A.realBandwidth ≤ A.realClampedBandwidth := by
  obtain ⟨P, hP⟩ := exists_perm_clampedBandwidth_eq_realClampedBandwidth A
  exact (realBandwidth_le_of_perm A P).trans ((totalBandwidth_le_clampedBandwidth _).trans_eq hP)

@[simp] theorem realBandwidth_zero : (0 : Matrix (Fin n) (Fin n) R).realBandwidth = 0 :=
  Nat.eq_zero_of_le_zero ((realBandwidth_le_totalBandwidth _).trans_eq totalBandwidth_zero)

@[simp] theorem realClampedBandwidth_zero :
    (0 : Matrix (Fin n) (Fin n) R).realClampedBandwidth = 0 := Nat.eq_zero_of_le_zero
  ((realClampedBandwidth_le_clampedBandwidth _).trans_eq clampedBandwidth_zero)

@[simp] theorem realBandwidth_one [One R] : (1 : Matrix (Fin n) (Fin n) R).realBandwidth = 0 :=
  Nat.eq_zero_of_le_zero ((realBandwidth_le_totalBandwidth _).trans_eq totalBandwidth_one)

@[simp] theorem realClampedBandwidth_one [One R] :
    (1 : Matrix (Fin n) (Fin n) R).realClampedBandwidth = 0 := Nat.eq_zero_of_le_zero
  ((realClampedBandwidth_le_clampedBandwidth _).trans_eq clampedBandwidth_one)

@[simp] theorem realBandwidth_diagonal (d : Fin n → R) : (Matrix.diagonal d).realBandwidth = 0 :=
  Nat.eq_zero_of_le_zero ((realBandwidth_le_totalBandwidth _).trans_eq (totalBandwidth_diagonal d))

@[simp] theorem realClampedBandwidth_diagonal (d : Fin n → R) :
    (Matrix.diagonal d).realClampedBandwidth = 0 := Nat.eq_zero_of_le_zero
  ((realClampedBandwidth_le_clampedBandwidth _).trans_eq (clampedBandwidth_diagonal d))

@[simp] theorem realBandwidth_submatrix_perm (A : Matrix (Fin n) (Fin n) R)
    (P : Equiv.Perm (Fin n)) : (A.submatrix P P).realBandwidth = A.realBandwidth := by
  refine le_antisymm ?_ ?_
  · obtain ⟨Q, hQ⟩ := exists_perm_totalBandwidth_eq_realBandwidth A; rw [← hQ]
    exact Nat.sInf_le ⟨P.symm * Q, by rw [Matrix.submatrix_submatrix, show (P : Fin n → Fin n) ∘
      (P.symm * Q) = Q from funext fun x ↦ by simp]⟩
  · obtain ⟨Q, hQ⟩ := exists_perm_totalBandwidth_eq_realBandwidth (A.submatrix P P); rw [← hQ]
    exact Nat.sInf_le ⟨P * Q, by rw [Matrix.submatrix_submatrix]; rfl⟩

@[simp] theorem realClampedBandwidth_submatrix_perm (A : Matrix (Fin n) (Fin n) R)
    (P : Equiv.Perm (Fin n)) :
    (A.submatrix P P).realClampedBandwidth = A.realClampedBandwidth := by
  refine le_antisymm ?_ ?_
  · obtain ⟨Q, hQ⟩ := exists_perm_clampedBandwidth_eq_realClampedBandwidth A; rw [← hQ]
    exact Nat.sInf_le ⟨P.symm * Q, by rw [Matrix.submatrix_submatrix, show (P : Fin n → Fin n) ∘
      (P.symm * Q) = Q from funext fun x ↦ by simp]⟩
  · obtain ⟨Q, hQ⟩ := exists_perm_clampedBandwidth_eq_realClampedBandwidth (A.submatrix P P)
    rw [← hQ]; exact Nat.sInf_le ⟨P * Q, by rw [Matrix.submatrix_submatrix]; rfl⟩

@[simp] theorem realBandwidth_transpose (A : Matrix (Fin n) (Fin n) R) :
    Aᵀ.realBandwidth = A.realBandwidth := by
  simp only [realBandwidth_def, ← Matrix.transpose_submatrix, totalBandwidth_transpose]

@[simp] theorem realClampedBandwidth_transpose (A : Matrix (Fin n) (Fin n) R) :
    Aᵀ.realClampedBandwidth = A.realClampedBandwidth := by
  simp only [realClampedBandwidth_def, ← Matrix.transpose_submatrix, clampedBandwidth_transpose]

theorem realBandwidth_smul_le {S : Type*} [SMulZeroClass S R] (c : S)
    (A : Matrix (Fin n) (Fin n) R) : (c • A).realBandwidth ≤ A.realBandwidth := by
  obtain ⟨P, hP⟩ := exists_perm_totalBandwidth_eq_realBandwidth A; rw [← hP]
  exact (realBandwidth_le_of_perm _ P).trans <| by
    simpa [Matrix.submatrix_smul] using totalBandwidth_smul_le c (A.submatrix P P)

theorem realClampedBandwidth_smul_le {S : Type*} [SMulZeroClass S R] (c : S)
    (A : Matrix (Fin n) (Fin n) R) : (c • A).realClampedBandwidth ≤ A.realClampedBandwidth := by
  obtain ⟨P, hP⟩ := exists_perm_clampedBandwidth_eq_realClampedBandwidth A; rw [← hP]
  exact (realClampedBandwidth_le_of_perm _ P).trans <| by
    simpa [Matrix.submatrix_smul] using clampedBandwidth_smul_le c (A.submatrix P P)

theorem realBandwidth_smul_of_ne_zero {S : Type*} [Zero S] [SMulZeroClass S R]
    [NoZeroSMulDivisors S R] {c : S} (hc : c ≠ 0) (A : Matrix (Fin n) (Fin n) R) :
    (c • A).realBandwidth = A.realBandwidth := by
  simp [realBandwidth_def, Matrix.submatrix_smul, totalBandwidth_smul_of_ne_zero hc]

theorem realClampedBandwidth_smul_of_ne_zero {S : Type*} [Zero S] [SMulZeroClass S R]
    [NoZeroSMulDivisors S R] {c : S} (hc : c ≠ 0) (A : Matrix (Fin n) (Fin n) R) :
    (c • A).realClampedBandwidth = A.realClampedBandwidth := by
  simp [realClampedBandwidth_def, Matrix.submatrix_smul, clampedBandwidth_smul_of_ne_zero hc]

theorem realBandwidth_eq_realClampedBandwidth_of_diag_ne_zero {A : Matrix (Fin n) (Fin n) R}
    (h : ∃ i : Fin n, A i i ≠ 0) : A.realBandwidth = A.realClampedBandwidth := by
  refine le_antisymm (realBandwidth_le_realClampedBandwidth A) ?_
  obtain ⟨P, hP⟩ := exists_perm_totalBandwidth_eq_realBandwidth A; rcases h with ⟨i, hi⟩
  rw [← hP, totalBandwidth_eq_clampedBandwidth_of_diag_ne_zero ⟨P.symm i, by simpa using hi⟩]
  exact realClampedBandwidth_le_of_perm A P
end RealBandwidthAPI

theorem realBandwidth_eq_sInf_permMatrix [NonAssocSemiring R] (A : Matrix (Fin n) (Fin n) R) :
    A.realBandwidth = sInf { l : ℕ | ∃ P : Equiv.Perm (Fin n),
      (P.permMatrix R * A * (P.permMatrix R)ᵀ).totalBandwidth = l } := by
  rw [realBandwidth_def]; congr 1; ext l; simp only [Set.mem_ofPred_eq]
  exact exists_congr fun P ↦ by rw [permMatrix_mul_mul_transpose_permMatrix]

theorem realClampedBandwidth_eq_sInf_permMatrix [NonAssocSemiring R]
    (A : Matrix (Fin n) (Fin n) R) :
    A.realClampedBandwidth = sInf { l : ℕ | ∃ P : Equiv.Perm (Fin n),
      (P.permMatrix R * A * (P.permMatrix R)ᵀ).clampedBandwidth = l } := by
  rw [realClampedBandwidth_def]; congr 1; ext l; simp only [Set.mem_ofPred_eq]
  exact exists_congr fun P ↦ by rw [permMatrix_mul_mul_transpose_permMatrix]

theorem realBandwidth_eq_realClampedBandwidth_of_isUnit_det [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} (hdet : IsUnit A.det) :
    A.realBandwidth = A.realClampedBandwidth := by
  refine le_antisymm (realBandwidth_le_realClampedBandwidth A) ?_
  obtain ⟨P, hP⟩ := exists_perm_totalBandwidth_eq_realBandwidth A
  have hPdet : IsUnit (A.submatrix P P).det := by simpa [Matrix.det_submatrix_equiv_self]
  rw [← hP, totalBandwidth_eq_clampedBandwidth_of_isUnit_det hPdet]
  exact realClampedBandwidth_le_of_perm A P

section RealBandwidthConj
variable [AddMonoid R] [StarAddMonoid R]
@[simp] theorem realBandwidth_conjTranspose (A : Matrix (Fin n) (Fin n) R) :
    Aᴴ.realBandwidth = A.realBandwidth := by
  simp only [realBandwidth_def, ← Matrix.conjTranspose_submatrix, totalBandwidth_conjTranspose]

@[simp] theorem realClampedBandwidth_conjTranspose (A : Matrix (Fin n) (Fin n) R) :
    Aᴴ.realClampedBandwidth = A.realClampedBandwidth := by
  simp only [realClampedBandwidth_def, ← Matrix.conjTranspose_submatrix,
    clampedBandwidth_conjTranspose]
end RealBandwidthConj

section EpsBandwidth
variable [AddCommGroup R] [inst : NormedAddCommGroup (Matrix (Fin n) (Fin n) R)]

/-- The $\varepsilon$-bandwidth of `A`: minimum `realBandwidth (A - B)` over `‖B‖ ≤ ε * ‖A‖`. -/
noncomputable def epsBandwidth (ε : ℝ) (A : Matrix (Fin n) (Fin n) R) : ℕ :=
  sInf { l : ℕ | ∃ B : Matrix (Fin n) (Fin n) R, ‖B‖ ≤ ε * ‖A‖ ∧ (A - B).realBandwidth = l }

theorem epsBandwidth_def (ε : ℝ) (A : Matrix (Fin n) (Fin n) R) : A.epsBandwidth ε = sInf
    { l : ℕ | ∃ B : Matrix (Fin n) (Fin n) R, ‖B‖ ≤ ε * ‖A‖ ∧ (A - B).realBandwidth = l } := rfl

/-- The $\varepsilon$-clamped-bandwidth of `A`: minimum `realClampedBandwidth (A - B)` over
`‖B‖ ≤ ε * ‖A‖`. -/
noncomputable def epsClampedBandwidth (ε : ℝ) (A : Matrix (Fin n) (Fin n) R) : ℕ :=
  sInf { l : ℕ |
    ∃ B : Matrix (Fin n) (Fin n) R, ‖B‖ ≤ ε * ‖A‖ ∧ (A - B).realClampedBandwidth = l }

theorem epsClampedBandwidth_def (ε : ℝ) (A : Matrix (Fin n) (Fin n) R) :
    A.epsClampedBandwidth ε = sInf { l : ℕ |
      ∃ B : Matrix (Fin n) (Fin n) R, ‖B‖ ≤ ε * ‖A‖ ∧ (A - B).realClampedBandwidth = l } := rfl

private lemma norm_matrix_zero (hAdd : inst.toAddCommGroup = Matrix.addCommGroup) :
    ‖(0 : Matrix (Fin n) (Fin n) R)‖ = 0 := by
  have hz : (0 : Matrix (Fin n) (Fin n) R) = @Zero.zero _ inst.toAddCommGroup.toZero := by
    rw [hAdd]; rfl
  rw [hz]; exact norm_zero

private lemma eq_matrix_zero_of_norm_le_zero (hAdd : inst.toAddCommGroup = Matrix.addCommGroup)
    {B : Matrix (Fin n) (Fin n) R} (hB : ‖B‖ ≤ 0) : B = 0 := by
  have h0 : B = @Zero.zero _ inst.toAddCommGroup.toZero :=
    norm_eq_zero.mp (le_antisymm hB (norm_nonneg B))
  rw [h0, hAdd]; rfl

theorem epsBandwidth_nonneg_antitone (A : Matrix (Fin n) (Fin n) R) {ε₁ ε₂ : ℝ}
    (h₁ : 0 ≤ ε₁) (h₁₂ : ε₁ ≤ ε₂) (hAdd : inst.toAddCommGroup = Matrix.addCommGroup := by rfl) :
    A.epsBandwidth ε₂ ≤ A.epsBandwidth ε₁ :=
  le_csInf ⟨A.realBandwidth, 0, by rw [norm_matrix_zero hAdd]; exact mul_nonneg h₁ (norm_nonneg A),
      by simp⟩ fun _ ⟨B, hB, hl⟩ ↦
    Nat.sInf_le ⟨B, hB.trans (mul_le_mul_of_nonneg_right h₁₂ (norm_nonneg A)), hl⟩

theorem epsBandwidth_le_realBandwidth (A : Matrix (Fin n) (Fin n) R) {ε : ℝ} (hε : 0 ≤ ε)
    (hAdd : inst.toAddCommGroup = Matrix.addCommGroup := by rfl) :
    A.epsBandwidth ε ≤ A.realBandwidth :=
  Nat.sInf_le ⟨0, by rw [norm_matrix_zero hAdd]; exact mul_nonneg hε (norm_nonneg A), by simp⟩

theorem epsBandwidth_le_of_norm_sub_le (A C : Matrix (Fin n) (Fin n) R) {ε : ℝ}
    (hAC : ‖A - C‖ ≤ ε * ‖A‖) : A.epsBandwidth ε ≤ C.realBandwidth :=
  Nat.sInf_le ⟨A - C, hAC, by simp⟩

@[simp] theorem epsBandwidth_zero_eps (A : Matrix (Fin n) (Fin n) R)
    (hAdd : inst.toAddCommGroup = Matrix.addCommGroup := by rfl) :
    A.epsBandwidth 0 = A.realBandwidth := by
  refine le_antisymm (epsBandwidth_le_realBandwidth A le_rfl hAdd) ?_
  refine le_csInf ⟨A.realBandwidth, 0, by simp [norm_matrix_zero hAdd], by simp⟩ ?_
  rintro l ⟨B, hB, rfl⟩; rw [zero_mul] at hB; simp [eq_matrix_zero_of_norm_le_zero hAdd hB]

@[simp] theorem epsBandwidth_zero_matrix (ε : ℝ)
    (hAdd : inst.toAddCommGroup = Matrix.addCommGroup := by rfl) :
    (0 : Matrix (Fin n) (Fin n) R).epsBandwidth ε = 0 :=
  Nat.eq_zero_of_le_zero <| Nat.sInf_le ⟨0, by simp [norm_matrix_zero hAdd], by simp⟩

theorem epsBandwidth_eq_zero_of_one_le (A : Matrix (Fin n) (Fin n) R) {ε : ℝ} (hε : 1 ≤ ε) :
    A.epsBandwidth ε = 0 := Nat.eq_zero_of_le_zero <|
  Nat.sInf_le ⟨A, (by simpa using mul_le_mul_of_nonneg_right hε (norm_nonneg A)), by simp⟩

theorem epsClampedBandwidth_nonneg_antitone (A : Matrix (Fin n) (Fin n) R) {ε₁ ε₂ : ℝ}
    (h₁ : 0 ≤ ε₁) (h₁₂ : ε₁ ≤ ε₂) (hAdd : inst.toAddCommGroup = Matrix.addCommGroup := by rfl) :
    A.epsClampedBandwidth ε₂ ≤ A.epsClampedBandwidth ε₁ :=
  le_csInf ⟨A.realClampedBandwidth, 0,
      by rw [norm_matrix_zero hAdd]; exact mul_nonneg h₁ (norm_nonneg A), by simp⟩
    fun _ ⟨B, hB, hl⟩ ↦
      Nat.sInf_le ⟨B, hB.trans (mul_le_mul_of_nonneg_right h₁₂ (norm_nonneg A)), hl⟩

theorem epsClampedBandwidth_le_realClampedBandwidth (A : Matrix (Fin n) (Fin n) R) {ε : ℝ}
    (hε : 0 ≤ ε) (hAdd : inst.toAddCommGroup = Matrix.addCommGroup := by rfl) :
    A.epsClampedBandwidth ε ≤ A.realClampedBandwidth :=
  Nat.sInf_le ⟨0, by rw [norm_matrix_zero hAdd]; exact mul_nonneg hε (norm_nonneg A), by simp⟩

theorem epsClampedBandwidth_le_of_norm_sub_le (A C : Matrix (Fin n) (Fin n) R) {ε : ℝ}
    (hAC : ‖A - C‖ ≤ ε * ‖A‖) : A.epsClampedBandwidth ε ≤ C.realClampedBandwidth :=
  Nat.sInf_le ⟨A - C, hAC, by simp⟩

@[simp] theorem epsClampedBandwidth_zero_matrix (ε : ℝ)
    (hAdd : inst.toAddCommGroup = Matrix.addCommGroup := by rfl) :
    (0 : Matrix (Fin n) (Fin n) R).epsClampedBandwidth ε = 0 :=
  Nat.eq_zero_of_le_zero <| Nat.sInf_le ⟨0, by simp [norm_matrix_zero hAdd], by simp⟩

theorem epsBandwidth_le_epsClampedBandwidth (A : Matrix (Fin n) (Fin n) R) {ε : ℝ}
    (hε : 0 ≤ ε) (hAdd : inst.toAddCommGroup = Matrix.addCommGroup := by rfl) :
    A.epsBandwidth ε ≤ A.epsClampedBandwidth ε := by
  have hne : { l : ℕ | ∃ B : Matrix (Fin n) (Fin n) R,
      ‖B‖ ≤ ε * ‖A‖ ∧ (A - B).realClampedBandwidth = l }.Nonempty :=
    ⟨A.realClampedBandwidth, 0,
      by rw [norm_matrix_zero hAdd]; exact mul_nonneg hε (norm_nonneg A), by simp⟩
  obtain ⟨B, hB, hBeq⟩ := Nat.sInf_mem hne
  have hle : A.epsBandwidth ε ≤ (A - B).realBandwidth := Nat.sInf_le ⟨B, hB, rfl⟩
  exact hle.trans ((realBandwidth_le_realClampedBandwidth _).trans_eq hBeq)
end EpsBandwidth

end RealAndEpsBandwidth

/-! ### 3. Bandedness Bridge, Sum and Product Bounds, and Polynomial Bandwidth Bounds -/

section Bounds

variable {n : ℕ} {R : Type*}

section BandedBridge
variable [Zero R]

theorem isBanded_iff_lowerBandwidth_le_and_upperBandwidth_le {A : Matrix (Fin n) (Fin n) R}
    {l u : ℕ} : A.IsBanded l u ↔ A.lowerBandwidth ≤ (l : ℤ) ∧ A.upperBandwidth ≤ (u : ℤ) := by
  rw [isBanded_iff_nonzeroDiagSet_subset]
  refine ⟨fun hsub ↦ ⟨?_, ?_⟩, fun ⟨hl, hu⟩ k hk ↦ ?_⟩
  · by_cases hA : A = 0 <;> [simp [hA];
      (have hk := Finset.mem_Icc.mp (hsub (neg_lowerBandwidth_mem_nonzeroDiagSet_of_ne_zero hA));
       omega)]
  · by_cases hA : A = 0 <;> [simp [hA];
      (have hk := Finset.mem_Icc.mp (hsub (upperBandwidth_mem_nonzeroDiagSet_of_ne_zero hA));
       omega)]
  · rw [Finset.mem_Icc]
    have hlo := neg_lowerBandwidth_le_of_mem_nonzeroDiagSet hk
    have hhi := le_upperBandwidth_of_mem_nonzeroDiagSet hk; omega

theorem isBanded_iff_toNat_lowerBandwidth_le_and_toNat_upperBandwidth_le
    {A : Matrix (Fin n) (Fin n) R} {l u : ℕ} :
    A.IsBanded l u ↔ A.lowerBandwidth.toNat ≤ l ∧ A.upperBandwidth.toNat ≤ u := by
  rw [isBanded_iff_lowerBandwidth_le_and_upperBandwidth_le, Int.toNat_le, Int.toNat_le]

theorem isBanded_toNat_lowerBandwidth_toNat_upperBandwidth (A : Matrix (Fin n) (Fin n) R) :
    A.IsBanded A.lowerBandwidth.toNat A.upperBandwidth.toNat :=
  isBanded_iff_toNat_lowerBandwidth_le_and_toNat_upperBandwidth_le.mpr ⟨le_rfl, le_rfl⟩

theorem clampedBandwidth_le_of_isBanded {A : Matrix (Fin n) (Fin n) R} {l u : ℕ}
    (h : A.IsBanded l u) : A.clampedBandwidth ≤ l + u := by
  obtain ⟨hl, hu⟩ := isBanded_iff_toNat_lowerBandwidth_le_and_toNat_upperBandwidth_le.mp h
  rw [clampedBandwidth_def, add_comm l u]; exact Nat.add_le_add hu hl

theorem totalBandwidth_le_of_isBanded {A : Matrix (Fin n) (Fin n) R} {l u : ℕ}
    (h : A.IsBanded l u) : A.totalBandwidth ≤ l + u :=
  (totalBandwidth_le_clampedBandwidth A).trans (clampedBandwidth_le_of_isBanded h)
end BandedBridge

section AddAndMulBounds
theorem upperBandwidth_add_le [AddZeroClass R] {A B : Matrix (Fin n) (Fin n) R} (h : A + B ≠ 0) :
    (A + B).upperBandwidth ≤ max A.upperBandwidth B.upperBandwidth := by
  rcases Finset.mem_union.mp
      (nonzeroDiagSet_add_subset A B (upperBandwidth_mem_nonzeroDiagSet_of_ne_zero h)) with
    hA | hB
  · exact le_max_of_le_left (le_upperBandwidth_of_mem_nonzeroDiagSet hA)
  · exact le_max_of_le_right (le_upperBandwidth_of_mem_nonzeroDiagSet hB)

theorem lowerBandwidth_add_le [AddZeroClass R] {A B : Matrix (Fin n) (Fin n) R} (h : A + B ≠ 0) :
    (A + B).lowerBandwidth ≤ max A.lowerBandwidth B.lowerBandwidth := by
  simp only [lowerBandwidth_eq_upperBandwidth_transpose, transpose_add]
  exact upperBandwidth_add_le fun ht ↦ h (by
    simpa [transpose_add] using congrArg Matrix.transpose ht)

theorem upperBandwidth_add_le_max_zero [AddZeroClass R] (A B : Matrix (Fin n) (Fin n) R) :
    (A + B).upperBandwidth ≤ max (max A.upperBandwidth B.upperBandwidth) 0 := by
  by_cases h : A + B = 0 <;> [simp [h]; exact (upperBandwidth_add_le h).trans (le_max_left _ 0)]

theorem lowerBandwidth_add_le_max_zero [AddZeroClass R] (A B : Matrix (Fin n) (Fin n) R) :
    (A + B).lowerBandwidth ≤ max (max A.lowerBandwidth B.lowerBandwidth) 0 := by
  by_cases h : A + B = 0 <;> [simp [h]; exact (lowerBandwidth_add_le h).trans (le_max_left _ 0)]

theorem clampedBandwidth_add_le [AddZeroClass R] (A B : Matrix (Fin n) (Fin n) R) :
    (A + B).clampedBandwidth ≤ max A.upperBandwidth.toNat B.upperBandwidth.toNat +
      max A.lowerBandwidth.toNat B.lowerBandwidth.toNat := by
  have hA := (isBanded_toNat_lowerBandwidth_toNat_upperBandwidth A).mono
    (le_max_left _ B.lowerBandwidth.toNat) (le_max_left _ B.upperBandwidth.toNat)
  have hB := (isBanded_toNat_lowerBandwidth_toNat_upperBandwidth B).mono
    (le_max_right A.lowerBandwidth.toNat _) (le_max_right A.upperBandwidth.toNat _)
  exact (clampedBandwidth_le_of_isBanded (hA.add hB)).trans_eq (Nat.add_comm _ _)

theorem upperBandwidth_mul_le [Semiring R] {A B : Matrix (Fin n) (Fin n) R} (h : A * B ≠ 0) :
    (A * B).upperBandwidth ≤ A.upperBandwidth + B.upperBandwidth := by
  have hmem := (Finset.mem_inter.mp
    (nonzeroDiagSet_mul_subset A B (upperBandwidth_mem_nonzeroDiagSet_of_ne_zero h))).1
  rcases Finset.mem_add.mp hmem with ⟨a, ha, b, hb, hab⟩; rw [← hab]
  exact add_le_add (le_upperBandwidth_of_mem_nonzeroDiagSet ha)
    (le_upperBandwidth_of_mem_nonzeroDiagSet hb)

theorem lowerBandwidth_mul_le [Semiring R] {A B : Matrix (Fin n) (Fin n) R} (h : A * B ≠ 0) :
    (A * B).lowerBandwidth ≤ A.lowerBandwidth + B.lowerBandwidth := by
  have hmem := (Finset.mem_inter.mp
    (nonzeroDiagSet_mul_subset A B (neg_lowerBandwidth_mem_nonzeroDiagSet_of_ne_zero h))).1
  rcases Finset.mem_add.mp hmem with ⟨a, ha, b, hb, hab⟩
  have ha' := neg_le_lowerBandwidth_of_mem_nonzeroDiagSet ha
  have hb' := neg_le_lowerBandwidth_of_mem_nonzeroDiagSet hb; omega

theorem upperBandwidth_mul_le_max_zero [Semiring R] (A B : Matrix (Fin n) (Fin n) R) :
    (A * B).upperBandwidth ≤ max (A.upperBandwidth + B.upperBandwidth) 0 := by
  by_cases h : A * B = 0 <;> [simp [h]; exact (upperBandwidth_mul_le h).trans (le_max_left _ 0)]

theorem lowerBandwidth_mul_le_max_zero [Semiring R] (A B : Matrix (Fin n) (Fin n) R) :
    (A * B).lowerBandwidth ≤ max (A.lowerBandwidth + B.lowerBandwidth) 0 := by
  by_cases h : A * B = 0 <;> [simp [h]; exact (lowerBandwidth_mul_le h).trans (le_max_left _ 0)]

theorem totalBandwidth_mul_le [Semiring R] (A B : Matrix (Fin n) (Fin n) R) :
    (A * B).totalBandwidth ≤ A.totalBandwidth + B.totalBandwidth := by
  by_cases h : A * B = 0 <;> [simp [h];
    (have hu := upperBandwidth_mul_le h; have hl := lowerBandwidth_mul_le h;
     zify; rw [coe_totalBandwidth, coe_totalBandwidth, coe_totalBandwidth]; omega)]

theorem clampedBandwidth_mul_le [Semiring R] (A B : Matrix (Fin n) (Fin n) R) :
    (A * B).clampedBandwidth ≤ A.clampedBandwidth + B.clampedBandwidth := by
  have h := clampedBandwidth_le_of_isBanded
    ((isBanded_toNat_lowerBandwidth_toNat_upperBandwidth A).mul
      (isBanded_toNat_lowerBandwidth_toNat_upperBandwidth B))
  simp only [clampedBandwidth_def] at h ⊢; omega
end AddAndMulBounds

section SubmatrixAlgebraAndPoly
theorem submatrix_perm_mul [NonUnitalNonAssocSemiring R] (P : Equiv.Perm (Fin n))
    (A B : Matrix (Fin n) (Fin n) R) :
    (A * B).submatrix P P = A.submatrix P P * B.submatrix P P := by
  ext i j; simp only [submatrix_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp P fun r ↦ A (P i) r * B r (P j)).symm

theorem submatrix_perm_one [Zero R] [One R] (P : Equiv.Perm (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) R).submatrix P P = 1 := by
  ext i j; simp [Matrix.one_apply, P.injective.eq_iff]

theorem submatrix_perm_pow [Semiring R] (P : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) R) (k : ℕ) : (A ^ k).submatrix P P = (A.submatrix P P) ^ k := by
  induction k with | zero => simp | succ k ih => rw [pow_succ, pow_succ, submatrix_perm_mul, ih]

/-- Symmetric permutation conjugation as an `R`-algebra endomorphism of `Matrix (Fin n) (Fin n) R`.
-/
def submatrixPermAlgHom [CommSemiring R] (P : Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) R →ₐ[R] Matrix (Fin n) (Fin n) R where
  toFun A := A.submatrix P P
  map_one' := submatrix_perm_one P
  map_mul' _ _ := submatrix_perm_mul P _ _
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' r := by
    ext i j; simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, P.injective.eq_iff]

theorem submatrix_perm_aeval [CommSemiring R] (P : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) R) (p : Polynomial R) :
    (Polynomial.aeval A p).submatrix P P = Polynomial.aeval (A.submatrix P P) p :=
  (Polynomial.aeval_algHom_apply (submatrixPermAlgHom P) A p).symm

theorem totalBandwidth_pow_le [Semiring R] (A : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    (A ^ k).totalBandwidth ≤ k * A.totalBandwidth := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (totalBandwidth_mul_le (A ^ k) A).trans (Nat.add_le_add_right ih _)

theorem clampedBandwidth_pow_le [Semiring R] (A : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    (A ^ k).clampedBandwidth ≤ k * A.clampedBandwidth := by
  have h := clampedBandwidth_le_of_isBanded
    ((isBanded_toNat_lowerBandwidth_toNat_upperBandwidth A).pow k)
  calc (A ^ k).clampedBandwidth ≤ k * A.lowerBandwidth.toNat + k * A.upperBandwidth.toNat := h
    _ = k * A.clampedBandwidth := by rw [clampedBandwidth_def, Nat.mul_add, Nat.add_comm]

theorem realBandwidth_pow_le [Semiring R] (A : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    (A ^ k).realBandwidth ≤ k * A.realBandwidth := by
  obtain ⟨P, hP⟩ := exists_perm_totalBandwidth_eq_realBandwidth A; rw [← hP]
  refine (realBandwidth_le_of_perm _ P).trans ?_; rw [submatrix_perm_pow]
  exact totalBandwidth_pow_le _ k

theorem realClampedBandwidth_pow_le [Semiring R] (A : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    (A ^ k).realClampedBandwidth ≤ k * A.realClampedBandwidth := by
  obtain ⟨P, hP⟩ := exists_perm_clampedBandwidth_eq_realClampedBandwidth A; rw [← hP]
  refine (realClampedBandwidth_le_of_perm _ P).trans ?_
  rw [submatrix_perm_pow]; exact clampedBandwidth_pow_le _ k

theorem clampedBandwidth_aeval_le [CommSemiring R] (A : Matrix (Fin n) (Fin n) R)
    (p : Polynomial R) :
    (Polynomial.aeval A p).clampedBandwidth ≤ p.natDegree * A.clampedBandwidth := by
  have h := clampedBandwidth_le_of_isBanded
    ((isBanded_toNat_lowerBandwidth_toNat_upperBandwidth A).aeval p)
  calc (Polynomial.aeval A p).clampedBandwidth
      ≤ p.natDegree * A.lowerBandwidth.toNat + p.natDegree * A.upperBandwidth.toNat := h
    _ = p.natDegree * A.clampedBandwidth := by rw [clampedBandwidth_def, Nat.mul_add, Nat.add_comm]

theorem realClampedBandwidth_aeval_le [CommSemiring R] (A : Matrix (Fin n) (Fin n) R)
    (p : Polynomial R) :
    (Polynomial.aeval A p).realClampedBandwidth ≤ p.natDegree * A.realClampedBandwidth := by
  obtain ⟨P, hP⟩ := exists_perm_clampedBandwidth_eq_realClampedBandwidth A; rw [← hP]
  refine (realClampedBandwidth_le_of_perm _ P).trans ?_
  rw [submatrix_perm_aeval]; exact clampedBandwidth_aeval_le _ p

theorem realBandwidth_aeval_le_of_exists_clampedBandwidth_eq [CommSemiring R]
    {A : Matrix (Fin n) (Fin n) R}
    (h : ∃ P : Equiv.Perm (Fin n), (A.submatrix P P).clampedBandwidth = A.realBandwidth)
    (p : Polynomial R) : (Polynomial.aeval A p).realBandwidth ≤ p.natDegree * A.realBandwidth := by
  rcases h with ⟨P, hP⟩
  have hcb : A.realClampedBandwidth = A.realBandwidth :=
    le_antisymm ((realClampedBandwidth_le_of_perm A P).trans_eq hP)
      (realBandwidth_le_realClampedBandwidth A)
  exact (realBandwidth_le_realClampedBandwidth _).trans
    ((realClampedBandwidth_aeval_le A p).trans_eq (by rw [hcb]))

theorem realBandwidth_aeval_le_of_diag_ne_zero [CommSemiring R]
    {A : Matrix (Fin n) (Fin n) R} (h : ∃ i : Fin n, A i i ≠ 0) (p : Polynomial R) :
    (Polynomial.aeval A p).realBandwidth ≤ p.natDegree * A.realBandwidth := by
  rw [realBandwidth_eq_realClampedBandwidth_of_diag_ne_zero h]
  exact (realBandwidth_le_realClampedBandwidth _).trans (realClampedBandwidth_aeval_le A p)

theorem realBandwidth_aeval_le_of_isUnit [CommRing R] {A : Matrix (Fin n) (Fin n) R}
    (hdet : IsUnit A.det) (p : Polynomial R) :
    (Polynomial.aeval A p).realBandwidth ≤ p.natDegree * A.realBandwidth := by
  rw [realBandwidth_eq_realClampedBandwidth_of_isUnit_det hdet]
  exact (realBandwidth_le_realClampedBandwidth _).trans (realClampedBandwidth_aeval_le A p)
end SubmatrixAlgebraAndPoly

section EpsPoly

private lemma norm_sub_le_inv_norm_mul [CommRing R]
    [inst : NormedAddCommGroup (Matrix (Fin n) (Fin n) R)]
    (hAdd : inst.toAddCommGroup = Matrix.addCommGroup)
    {M C : Matrix (Fin n) (Fin n) R} (hM : M ≠ 0) : ‖M - C‖ ≤ (‖M‖⁻¹ * ‖M - C‖) * ‖M‖ := by
  have hM' : M ≠ @Zero.zero _ inst.toAddCommGroup.toZero := by rw [hAdd]; exact hM
  have hnorm : ‖M‖ ≠ 0 := norm_ne_zero_iff.mpr hM'
  rw [mul_comm _ ‖M‖, ← mul_assoc, mul_inv_cancel₀ hnorm, one_mul]

theorem epsClampedBandwidth_aeval_le [CommRing R]
    [inst : NormedAddCommGroup (Matrix (Fin n) (Fin n) R)]
    (A B : Matrix (Fin n) (Fin n) R) (p : Polynomial R) (hne : Polynomial.aeval A p ≠ 0)
    (hAdd : inst.toAddCommGroup = Matrix.addCommGroup := by rfl) :
    (Polynomial.aeval A p).epsClampedBandwidth
        (‖Polynomial.aeval A p‖⁻¹ * ‖Polynomial.aeval A p - Polynomial.aeval (A - B) p‖) ≤
      p.natDegree * (A - B).realClampedBandwidth :=
  (epsClampedBandwidth_le_of_norm_sub_le _ _ (norm_sub_le_inv_norm_mul hAdd hne)).trans
    (realClampedBandwidth_aeval_le (A - B) p)

theorem epsBandwidth_aeval_le_of_diag_ne_zero [CommRing R]
    [inst : NormedAddCommGroup (Matrix (Fin n) (Fin n) R)]
    (A B : Matrix (Fin n) (Fin n) R) (p : Polynomial R)
    (hne : Polynomial.aeval A p ≠ 0) (hdiag : ∃ i : Fin n, (A - B) i i ≠ 0)
    (hAdd : inst.toAddCommGroup = Matrix.addCommGroup := by rfl) :
    (Polynomial.aeval A p).epsBandwidth
        (‖Polynomial.aeval A p‖⁻¹ * ‖Polynomial.aeval A p - Polynomial.aeval (A - B) p‖) ≤
      p.natDegree * (A - B).realBandwidth :=
  (epsBandwidth_le_of_norm_sub_le _ _ (norm_sub_le_inv_norm_mul hAdd hne)).trans
    (realBandwidth_aeval_le_of_diag_ne_zero hdiag p)

theorem epsBandwidth_aeval_le_of_isUnit [CommRing R]
    [inst : NormedAddCommGroup (Matrix (Fin n) (Fin n) R)]
    (A B : Matrix (Fin n) (Fin n) R) (p : Polynomial R)
    (hne : Polynomial.aeval A p ≠ 0) (hdet : IsUnit (A - B).det)
    (hAdd : inst.toAddCommGroup = Matrix.addCommGroup := by rfl) :
    (Polynomial.aeval A p).epsBandwidth
        (‖Polynomial.aeval A p‖⁻¹ * ‖Polynomial.aeval A p - Polynomial.aeval (A - B) p‖) ≤
      p.natDegree * (A - B).realBandwidth :=
  (epsBandwidth_le_of_norm_sub_le _ _ (norm_sub_le_inv_norm_mul hAdd hne)).trans
    (realBandwidth_aeval_le_of_isUnit hdet p)
end EpsPoly
end Bounds

/-! ### 4. Concrete Witnesses and Sharpness Counterexamples -/

section Witnesses

private lemma totalBandwidth_eq_zero_of_nonzeroDiagSet_subset_singleton {n : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin n) (Fin n) R} (d : ℤ) (h : A.nonzeroDiagSet ⊆ {d}) : A.totalBandwidth = 0 := by
  by_cases hA : A = 0 <;> [simp [hA];
    (have hu := Finset.mem_singleton.mp (h (upperBandwidth_mem_nonzeroDiagSet_of_ne_zero hA));
     have hl := Finset.mem_singleton.mp (h (neg_lowerBandwidth_mem_nonzeroDiagSet_of_ne_zero hA));
     zify; rw [coe_totalBandwidth]; omega)]

theorem tridiagonal_totalBandwidth_eq_two {n : ℕ} {R : Type*} [Zero R] (a b : R)
    (hb : b ≠ 0) (hn : 2 ≤ n) :
    (Matrix.of fun i j : Fin n ↦
      if i = j then a
      else if (i : ℤ) - j = 1 ∨ (j : ℤ) - i = 1 then b else 0).totalBandwidth = 2 := by
  set T : Matrix (Fin n) (Fin n) R := Matrix.of fun i j : Fin n ↦
    if i = j then a else if (i : ℤ) - j = 1 ∨ (j : ℤ) - i = 1 then b else 0
  have hle := totalBandwidth_le_of_isBanded (A := T) (l := 1) (u := 1) fun i j hgt ↦ by
    have hne : i ≠ j := fun h ↦ by subst h; omega
    have h1 : ¬((i : ℤ) - j = 1 ∨ (j : ℤ) - i = 1) := by omega
    simp [T, hne, h1]
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  have h01 : T i0 i1 = b := by simp [T, i0, i1, show i0 ≠ i1 by simp [i0, i1, Fin.ext_iff]]
  have h10 : T i1 i0 = b := by simp [T, i0, i1, show i1 ≠ i0 by simp [i0, i1, Fin.ext_iff]]
  have hdiff : (i1 : ℤ) - (i0 : ℤ) = 1 := by simp [i0, i1]
  have hu := sub_le_upperBandwidth_of_ne_zero (h01.symm ▸ hb)
  have hl := sub_le_lowerBandwidth_of_ne_zero (h10.symm ▸ hb)
  have hge : 2 ≤ T.totalBandwidth := by zify; rw [coe_totalBandwidth]; omega
  omega

theorem tridiagonal_realBandwidth_eq_two {n : ℕ} {R : Type*} [Zero R] (a b : R)
    (hb : b ≠ 0) (hn : 2 ≤ n) :
    (Matrix.of fun i j : Fin n ↦
      if i = j then a else if (i : ℤ) - j = 1 ∨ (j : ℤ) - i = 1 then b else 0).realBandwidth =
      2 := by
  set T : Matrix (Fin n) (Fin n) R := Matrix.of fun i j : Fin n ↦
    if i = j then a else if (i : ℤ) - j = 1 ∨ (j : ℤ) - i = 1 then b else 0
  refine le_antisymm
    ((realBandwidth_le_totalBandwidth T).trans_eq (tridiagonal_totalBandwidth_eq_two a b hb hn)) ?_
  refine le_csInf (⟨T.totalBandwidth, 1, rfl⟩ :
    { l : ℕ | ∃ P : Equiv.Perm (Fin n), (T.submatrix P P).totalBandwidth = l }.Nonempty) ?_
  rintro l ⟨P, rfl⟩
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  let u := P.symm i0; let v := P.symm i1
  have huv_ne : u ≠ v := fun h ↦ by
    have := congrArg P h; simp [u, v, i0, i1, Fin.ext_iff] at this
  have h01 : (T.submatrix P P) u v = b := by
    simp [T, u, v, i0, i1, show i0 ≠ i1 by simp [i0, i1, Fin.ext_iff]]
  have h10 : (T.submatrix P P) v u = b := by
    simp [T, u, v, i0, i1, show i1 ≠ i0 by simp [i0, i1, Fin.ext_iff]]
  have huv_up := sub_le_upperBandwidth_of_ne_zero (h01.symm ▸ hb)
  have hvu_up := sub_le_upperBandwidth_of_ne_zero (h10.symm ▸ hb)
  have huv_lo := sub_le_lowerBandwidth_of_ne_zero (h01.symm ▸ hb)
  have hvu_lo := sub_le_lowerBandwidth_of_ne_zero (h10.symm ▸ hb)
  zify; rw [coe_totalBandwidth]; rcases lt_or_gt_of_ne huv_ne with hlt | hlt <;> omega

theorem nilpotent_two_realBandwidth_eq_zero_and_one_add_eq_one :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![0, 0]]
    A.realBandwidth = 0 ∧ (1 + A).realBandwidth = 1 ∧
      (1 + A = Polynomial.aeval A (1 + Polynomial.X : Polynomial ℂ)) := by
  intro A
  have hA_band : A.totalBandwidth = 0 :=
    totalBandwidth_eq_zero_of_nonzeroDiagSet_subset_singleton 1 fun k hk ↦ by
      rcases mem_nonzeroDiagSet_iff.mp hk with ⟨i, j, rfl, hij⟩
      fin_cases i <;> fin_cases j <;> simp [A] at hij ⊢
  have hA_real : A.realBandwidth = 0 :=
    Nat.eq_zero_of_le_zero ((realBandwidth_le_totalBandwidth A).trans_eq hA_band)
  have h1A_le : (1 + A).realBandwidth ≤ 1 := (realBandwidth_le_totalBandwidth _).trans <|
    totalBandwidth_le_of_isBanded (A := 1 + A) (l := 0) (u := 1) fun i j hgt ↦ by
      fin_cases i <;> fin_cases j <;> simp [A] at hgt ⊢
  have h1A_ge : 1 ≤ (1 + A).realBandwidth := by
    refine le_csInf (⟨(1 + A).totalBandwidth, 1, rfl⟩ :
      { l : ℕ | ∃ P : Equiv.Perm (Fin 2), ((1 + A).submatrix P P).totalBandwidth = l }.Nonempty) ?_
    rintro l ⟨P, rfl⟩; have hne : P 0 ≠ P 1 := P.injective.ne (by decide)
    zify; rw [coe_totalBandwidth]
    rcases (by omega : P 0 = 0 ∨ P 0 = 1) with h0 | h0 <;>
      rcases (by omega : P 1 = 0 ∨ P 1 = 1) with h1 | h1
    · exact (hne (h0.trans h1.symm)).elim
    · have hl0 := sub_le_lowerBandwidth_of_ne_zero (by simp [A, h0] :
        ((1 + A).submatrix P P) 0 0 ≠ 0)
      have hu1 := sub_le_upperBandwidth_of_ne_zero (by simp [A, h0, h1] :
        ((1 + A).submatrix P P) 0 1 ≠ 0)
      simp at hl0 hu1; omega
    · have hu0 := sub_le_upperBandwidth_of_ne_zero (by simp [A, h1] :
        ((1 + A).submatrix P P) 1 1 ≠ 0)
      have hl1 := sub_le_lowerBandwidth_of_ne_zero (by simp [A, h0, h1] :
        ((1 + A).submatrix P P) 1 0 ≠ 0)
      simp at hu0 hl1; omega
    · exact (hne (h0.trans h1.symm)).elim
  exact ⟨hA_real, le_antisymm h1A_le h1A_ge, by simp [map_add, map_one, Polynomial.aeval_X]⟩

theorem nilpotent_three_realBandwidth_eq_zero_and_add_sq_eq_one :
    let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![0, 1, 0], ![0, 0, 1], ![0, 0, 0]]
    let p : Polynomial ℂ := Polynomial.X + Polynomial.X ^ 2
    p.coeff 0 = 0 ∧ p.natDegree = 2 ∧ A.realBandwidth = 0 ∧
      (Polynomial.aeval A p).realBandwidth = 1 := by
  intro A p
  have hpdeg : p.natDegree = 2 := by
    rw [show p = Polynomial.X + Polynomial.X ^ 2 from rfl,
      Polynomial.natDegree_add_eq_right_of_natDegree_lt (by simp), Polynomial.natDegree_X_pow]
  have hA_band : A.totalBandwidth = 0 :=
    totalBandwidth_eq_zero_of_nonzeroDiagSet_subset_singleton 1 fun k hk ↦ by
      rcases mem_nonzeroDiagSet_iff.mp hk with ⟨i, j, rfl, hij⟩
      fin_cases i <;> fin_cases j <;> simp [A] at hij ⊢
  have hA_real : A.realBandwidth = 0 :=
    Nat.eq_zero_of_le_zero ((realBandwidth_le_totalBandwidth A).trans_eq hA_band)
  have hAp_sub : (Polynomial.aeval A p).nonzeroDiagSet ⊆ {1, 2} := fun k hk ↦ by
    rcases mem_nonzeroDiagSet_iff.mp hk with ⟨i, j, rfl, hij⟩
    fin_cases i <;> fin_cases j <;> simp [p, A, pow_two] at hij ⊢
  have hAp01 : (Polynomial.aeval A p) 0 1 ≠ 0 := by simp [p, A, pow_two]
  have hAp_le : (Polynomial.aeval A p).realBandwidth ≤ 1 := by
    refine (realBandwidth_le_totalBandwidth _).trans ?_
    have hne : Polynomial.aeval A p ≠ 0 :=
      fun h0 ↦ hAp01 (congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 1) h0)
    have hu := Finset.mem_insert.mp (hAp_sub (upperBandwidth_mem_nonzeroDiagSet_of_ne_zero hne))
    have hl := Finset.mem_insert.mp
      (hAp_sub (neg_lowerBandwidth_mem_nonzeroDiagSet_of_ne_zero hne))
    rcases hu with h1 | h2 <;> rcases hl with h3 | h4 <;> try rw [Finset.mem_singleton] at h2
    all_goals try rw [Finset.mem_singleton] at h4
    all_goals zify; rw [coe_totalBandwidth]; omega
  have hAp_ge : 1 ≤ (Polynomial.aeval A p).realBandwidth := by
    refine le_csInf (⟨(Polynomial.aeval A p).totalBandwidth, 1, rfl⟩ :
      { l : ℕ |
        ∃ P : Equiv.Perm (Fin 3),
          ((Polynomial.aeval A p).submatrix P P).totalBandwidth = l }.Nonempty) ?_
    rintro l ⟨P, rfl⟩
    have hpair : ∀ x y : Fin 3, x ≠ y →
        (Polynomial.aeval A p) x y ≠ 0 ∨ (Polynomial.aeval A p) y x ≠ 0 := fun x y hxy ↦ by
      fin_cases x <;> fin_cases y <;> simp [p, A, pow_two] at hxy ⊢
    set M := (Polynomial.aeval A p).submatrix P P
    have hm2 : (2 : ℤ) ≤ M.upperBandwidth ∨ (2 : ℤ) ≤ M.lowerBandwidth :=
      (hpair (P 0) (P 2) (P.injective.ne (by decide))).elim
        (fun h ↦ Or.inl (by simpa using sub_le_upperBandwidth_of_ne_zero (A := M) h))
        (fun h ↦ Or.inr (by simpa using sub_le_lowerBandwidth_of_ne_zero (A := M) h))
    have hm1 : (-1 : ℤ) ≤ M.upperBandwidth ∧ (-1 : ℤ) ≤ M.lowerBandwidth :=
      (hpair (P 0) (P 1) (P.injective.ne (by decide))).elim
        (fun h ↦ ⟨by have := sub_le_upperBandwidth_of_ne_zero (A := M) h; simp at this; omega,
          by simpa using sub_le_lowerBandwidth_of_ne_zero (A := M) h⟩)
        (fun h ↦ ⟨by simpa using sub_le_upperBandwidth_of_ne_zero (A := M) h,
          by have := sub_le_lowerBandwidth_of_ne_zero (A := M) h; simp at this; omega⟩)
    zify; rw [coe_totalBandwidth]; omega
  exact ⟨by simp [p], hpdeg, hA_real, le_antisymm hAp_le hAp_ge⟩

section EpsWitness
open scoped Matrix.Norms.Elementwise in
theorem epsBandwidth_fin_two_witness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1 / 4], ![1 / 4, 1]]
    M.realBandwidth = 2 ∧ M.epsBandwidth 0 = 2 ∧ M.epsBandwidth (1 / 4) = 0 := by
  intro M
  have hM_eq : M = Matrix.of fun i j : Fin 2 ↦
      if i = j then (1 : ℝ) else if (i : ℤ) - j = 1 ∨ (j : ℤ) - i = 1 then (1 / 4 : ℝ) else 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have hreal : M.realBandwidth = 2 := by
    rw [hM_eq]; exact tridiagonal_realBandwidth_eq_two (1 : ℝ) (1 / 4) (by norm_num) le_rfl
  have heps0 : M.epsBandwidth 0 = 2 := by rw [epsBandwidth_zero_eps, hreal]
  have hnormM : ‖M‖ = 1 := by rw [Matrix.norm_eq_sup_sup_nnNorm]; norm_num [M, Fin.univ_succ]
  have hnorm_sub : ‖M - 1‖ = 1 / 4 := by
    rw [Matrix.norm_eq_sup_sup_nnNorm]; norm_num [M, Fin.univ_succ, Matrix.one_apply]
  have heps_quarter : M.epsBandwidth (1 / 4) = 0 := Nat.eq_zero_of_le_zero <|
    (epsBandwidth_le_of_norm_sub_le M 1 (by rw [hnorm_sub, hnormM, mul_one])).trans_eq
      realBandwidth_one
  exact ⟨hreal, heps0, heps_quarter⟩

open scoped Matrix.Norms.L2Operator in
theorem epsBandwidth_aeval_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1 / 4], ![1 / 4, 1]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1 / 4], ![1 / 4, 0]]
    let p : Polynomial ℝ := Polynomial.X ^ 2
    let εp := ‖Polynomial.aeval A p‖⁻¹ * ‖Polynomial.aeval A p - Polynomial.aeval (A - B) p‖
    (Polynomial.aeval A p).epsBandwidth εp = 0 := by
  intro A B p εp
  have hAB : A - B = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [A, B]
  have hne : Polynomial.aeval A p ≠ 0 := by
    intro h0
    have h00 : (Polynomial.aeval A (Polynomial.X ^ 2 : Polynomial ℝ)) 0 0 = 0 := by
      simpa [p] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
    rw [map_pow, Polynomial.aeval_X, pow_two] at h00
    simp [A, Matrix.mul_apply, Fin.sum_univ_two] at h00; norm_num at h00
  have hdet : IsUnit (A - B).det := by rw [hAB, Matrix.det_one]; exact isUnit_one
  have hle := epsBandwidth_aeval_le_of_isUnit A B p hne hdet
  have hbw : (A - B).realBandwidth = 0 := by rw [hAB, realBandwidth_one]
  rw [hbw, mul_zero] at hle; exact Nat.eq_zero_of_le_zero hle
end EpsWitness

end Witnesses

end Matrix
