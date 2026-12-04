/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.CrossProduct
public import PaperLib.Geometry.Euclidean.Rodrigues
public import TauCeti.Algebra.Lie.Orthogonal.CrossProduct
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Algebraic Identities on $\mathfrak{so}(3)$, Frobenius Pairings, and the Anticommutator

Matrix anticommutator, real Frobenius trace pairings and $\mathrm{O}(n)/\mathrm{SO}(n)$ invariance,
the canonical basis of $\mathfrak{so}(3)$, and the algebraic and Frobenius identities underlying
exponential coordinates and parallel transport on $\mathrm{SO}(3)$.

## Main declarations

- **Matrix anticommutator**: `Matrix.anticommutator`, `Matrix.anticommutator_def`,
  `Matrix.anticommutator_apply`, `Matrix.anticommutator_comm`,
  `Matrix.anticommutator_zero_left`, `Matrix.anticommutator_zero_right`,
  `Matrix.anticommutator_neg_left`, `Matrix.anticommutator_neg_right`,
  `Matrix.anticommutator_add_left`, `Matrix.anticommutator_add_right`,
  `Matrix.anticommutator_sub_left`, `Matrix.anticommutator_sub_right`,
  `Matrix.anticommutator_smul_left`, `Matrix.anticommutator_smul_right`,
  `Matrix.anticommutator_sum_left`, `Matrix.anticommutator_sum_right`,
  `Matrix.anticommutator_self`, `Matrix.transpose_anticommutator`,
  `Matrix.isSymm_anticommutator_of_transpose_eq_neg`, `Matrix.isSymm_sq_of_transpose_eq_neg`.
- **Real Frobenius pairings and orthogonal invariance**:
  `Matrix.trace_mul_eq_neg_frobenius_inner_of_transpose_eq_neg`,
  `Matrix.trace_mul_eq_frobenius_inner_of_isSymm`,
  `Matrix.frobenius_inner_eq_zero_of_isSymm_of_transpose_eq_neg`,
  `Matrix.frobenius_inner_eq_zero_of_transpose_eq_neg_of_isSymm`,
  `Matrix.frobenius_inner_transpose_right_of_transpose_eq_neg`,
  `Matrix.frobenius_inner_mul_left_of_mem_orthogonalGroup`,
  `Matrix.frobenius_inner_mul_right_of_mem_orthogonalGroup`,
  `Matrix.frobenius_norm_sq_mul_left_of_mem_orthogonalGroup`,
  `Matrix.frobenius_norm_sq_mul_right_of_mem_orthogonalGroup`,
  `Matrix.frobenius_norm_rect_mul_left_of_mem_orthogonalGroup`,
  `Matrix.frobenius_norm_rect_mul_right_of_mem_orthogonalGroup`,
  `Matrix.frobenius_inner_mul_left_of_mem_specialOrthogonalGroup`,
  `Matrix.frobenius_inner_mul_right_of_mem_specialOrthogonalGroup`,
  `Matrix.frobenius_norm_sq_mul_left_of_mem_specialOrthogonalGroup`,
  `Matrix.frobenius_norm_sq_mul_right_of_mem_specialOrthogonalGroup`,
  `Matrix.frobenius_norm_mul_left_of_mem_specialOrthogonalGroup`,
  `Matrix.frobenius_norm_mul_right_of_mem_specialOrthogonalGroup`.
- **Canonical basis of $\mathfrak{so}(3)$ and $\mathrm{CommRing}$ identities**:
  `Matrix.so3Basis`, `Matrix.so3Basis_def`, `Matrix.so3Basis_mulVec`,
  `Matrix.transpose_so3Basis`, `Matrix.so3Basis_mem_so`,
  `Matrix.crossProductMatrix_eq_sum_so3Basis`, `Matrix.skewAxialVec_so3Basis`,
  `Matrix.linearIndependent_so3Basis`, `Matrix.crossProductMatrix_mul_crossProductMatrix`,
  `Matrix.anticommutator_so3Basis_crossProductMatrix`,
  `Matrix.isSymm_anticommutator_so3Basis_crossProductMatrix`,
  `Matrix.trace_crossProductMatrix_mul_crossProductMatrix`,
  `Matrix.crossProductMatrix_mul_crossProductMatrix_mul`,
  `Matrix.crossProductMatrix_pow_three`,
  `Matrix.smul_crossProductMatrix_sq_add_mul_so3Basis_mul`,
  `Matrix.trace_so3Basis_mul_four`.
- **Real Frobenius identities on $\mathfrak{so}(3)$**:
  `Matrix.frobenius_inner_crossProductMatrix`, `Matrix.frobenius_norm_sq_crossProductMatrix`,
  `Matrix.frobenius_inner_so3Basis`, `Matrix.frobenius_inner_crossProductMatrix_so3Basis`,
  `Matrix.frobenius_inner_crossProductMatrix_sq_sq`,
  `Matrix.frobenius_inner_crossProductMatrix_sq_anticommutator`,
  `Matrix.frobenius_inner_anticommutator_crossProductMatrix`.
- **Witnesses**:
  `Matrix.so3Basis_norm_sq_and_orth_witness`, `Matrix.so3Basis_nonabelian_witness`,
  `Matrix.anticommutator_so3Basis_not_mem_so_witness`,
  `Matrix.not_trace_mul_eq_neg_frobenius_inner_one`,
  `Matrix.not_frobenius_norm_sq_mul_left_two_smul`,
  `Matrix.frobenius_inner_so3_rotation_witness`.
-/

@[expose] public section

open PaperLib

namespace Matrix

/-! ### 1. Matrix anticommutator -/

section Anticommutator

variable {n R : Type*} [Fintype n]

/-- The matrix anticommutator `{A, B} = A * B + B * A`. -/
def anticommutator [NonUnitalNonAssocSemiring R] (A B : Matrix n n R) : Matrix n n R :=
  A * B + B * A

theorem anticommutator_def [NonUnitalNonAssocSemiring R] (A B : Matrix n n R) :
    anticommutator A B = A * B + B * A :=
  rfl

@[simp, grind =] theorem anticommutator_apply [NonUnitalNonAssocSemiring R]
    (A B : Matrix n n R) (i j : n) :
    anticommutator A B i j = (A * B) i j + (B * A) i j :=
  rfl

/-- Symmetry of the matrix anticommutator: `anticommutator A B = anticommutator B A`. -/
theorem anticommutator_comm [NonUnitalNonAssocSemiring R] (A B : Matrix n n R) :
    anticommutator A B = anticommutator B A :=
  add_comm _ _

@[simp] theorem anticommutator_zero_left [NonUnitalNonAssocSemiring R] (B : Matrix n n R) :
    anticommutator 0 B = 0 := by
  simp [anticommutator_def]

@[simp] theorem anticommutator_zero_right [NonUnitalNonAssocSemiring R] (A : Matrix n n R) :
    anticommutator A 0 = 0 := by
  simp [anticommutator_def]

@[simp] theorem anticommutator_neg_left [NonUnitalNonAssocRing R] (A B : Matrix n n R) :
    anticommutator (-A) B = -anticommutator A B := by
  simp [anticommutator_def, neg_add_rev, add_comm]

@[simp] theorem anticommutator_neg_right [NonUnitalNonAssocRing R] (A B : Matrix n n R) :
    anticommutator A (-B) = -anticommutator A B := by
  simp [anticommutator_def, neg_add_rev, add_comm]

/-- Left additivity of the matrix anticommutator. -/
theorem anticommutator_add_left [NonUnitalNonAssocSemiring R] (A₁ A₂ B : Matrix n n R) :
    anticommutator (A₁ + A₂) B = anticommutator A₁ B + anticommutator A₂ B := by
  simp only [anticommutator_def, Matrix.add_mul, Matrix.mul_add]
  abel

/-- Right additivity of the matrix anticommutator. -/
theorem anticommutator_add_right [NonUnitalNonAssocSemiring R] (A B₁ B₂ : Matrix n n R) :
    anticommutator A (B₁ + B₂) = anticommutator A B₁ + anticommutator A B₂ := by
  simp only [anticommutator_def, Matrix.mul_add, Matrix.add_mul]
  abel

/-- Left subtraction rule for the matrix anticommutator. -/
theorem anticommutator_sub_left [NonUnitalNonAssocRing R] (A₁ A₂ B : Matrix n n R) :
    anticommutator (A₁ - A₂) B = anticommutator A₁ B - anticommutator A₂ B := by
  simp only [anticommutator_def, Matrix.sub_mul, Matrix.mul_sub]
  abel

/-- Right subtraction rule for the matrix anticommutator. -/
theorem anticommutator_sub_right [NonUnitalNonAssocRing R] (A B₁ B₂ : Matrix n n R) :
    anticommutator A (B₁ - B₂) = anticommutator A B₁ - anticommutator A B₂ := by
  simp only [anticommutator_def, Matrix.mul_sub, Matrix.sub_mul]
  abel

@[simp] theorem anticommutator_smul_left [CommSemiring R] (r : R) (A B : Matrix n n R) :
    anticommutator (r • A) B = r • anticommutator A B := by
  simp [anticommutator_def, smul_add]

@[simp] theorem anticommutator_smul_right [CommSemiring R] (r : R) (A B : Matrix n n R) :
    anticommutator A (r • B) = r • anticommutator A B := by
  simp [anticommutator_def, smul_add]

/-- Left finite-sum linearity of the matrix anticommutator. -/
theorem anticommutator_sum_left {ι : Type*} [NonUnitalNonAssocSemiring R] (s : Finset ι)
    (f : ι → Matrix n n R) (B : Matrix n n R) :
    anticommutator (∑ i ∈ s, f i) B = ∑ i ∈ s, anticommutator (f i) B := by
  simp only [anticommutator_def, Matrix.sum_mul, Matrix.mul_sum, Finset.sum_add_distrib]

/-- Right finite-sum linearity of the matrix anticommutator. -/
theorem anticommutator_sum_right {ι : Type*} [NonUnitalNonAssocSemiring R] (s : Finset ι)
    (A : Matrix n n R) (f : ι → Matrix n n R) :
    anticommutator A (∑ i ∈ s, f i) = ∑ i ∈ s, anticommutator A (f i) := by
  simp only [anticommutator_def, Matrix.mul_sum, Matrix.sum_mul, Finset.sum_add_distrib]

/-- Self-anticommutator `{A, A} = 2 • (A * A)`. -/
theorem anticommutator_self [NonUnitalNonAssocSemiring R] (A : Matrix n n R) :
    anticommutator A A = 2 • (A * A) := by
  rw [anticommutator_def, two_nsmul]

@[simp] theorem transpose_anticommutator [NonUnitalCommSemiring R] (A B : Matrix n n R) :
    (anticommutator A B)ᵀ = anticommutator Aᵀ Bᵀ := by
  rw [anticommutator_def, transpose_add, transpose_mul, transpose_mul, add_comm,
    ← anticommutator_def]

/-- The anticommutator of two skew-symmetric matrices over a commutative ring is symmetric. -/
theorem isSymm_anticommutator_of_transpose_eq_neg [NonUnitalCommRing R] {A B : Matrix n n R}
    (hA : Aᵀ = -A) (hB : Bᵀ = -B) : (anticommutator A B).IsSymm := by
  rw [IsSymm, transpose_anticommutator, hA, hB, anticommutator_neg_left, anticommutator_neg_right,
    neg_neg]

/-- The square of a skew-symmetric matrix over a commutative ring is symmetric. -/
theorem isSymm_sq_of_transpose_eq_neg [DecidableEq n] [CommRing R] {A : Matrix n n R}
    (hA : Aᵀ = -A) : (A ^ 2).IsSymm := by
  rw [IsSymm, transpose_pow, hA, neg_sq]

end Anticommutator

/-! ### 2. Real Frobenius pairings and $\mathrm{O}(n)/\mathrm{SO}(n)$ invariance -/

section FrobeniusPairings

open scoped Matrix.Norms.Frobenius InnerProductSpace

/-- For a skew-symmetric real matrix `A` (`Aᵀ = -A`), the trace of `A * B` is minus the Frobenius
inner product `⟪A, B⟫_ℝ`. -/
theorem trace_mul_eq_neg_frobenius_inner_of_transpose_eq_neg {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} (hA : Aᵀ = -A) :
    (A * B).trace = -⟪A, B⟫_ℝ := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial, hA,
    neg_mul, trace_neg, neg_neg]

/-- For a symmetric real matrix `A`, the trace of `A * B` equals the Frobenius inner product
`⟪A, B⟫_ℝ`. -/
theorem trace_mul_eq_frobenius_inner_of_isSymm {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (hA : A.IsSymm) :
    (A * B).trace = ⟪A, B⟫_ℝ := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial, hA.eq]

/-- A symmetric real matrix and a skew-symmetric real matrix are Frobenius-orthogonal. -/
theorem frobenius_inner_eq_zero_of_isSymm_of_transpose_eq_neg {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : Bᵀ = -B) :
    ⟪A, B⟫_ℝ = 0 := by
  have h : ⟪A, B⟫_ℝ = -⟪A, B⟫_ℝ := by
    calc
      ⟪A, B⟫_ℝ = (A * B).trace := (trace_mul_eq_frobenius_inner_of_isSymm hA).symm
      _ = (Bᵀ * Aᵀ).trace := by rw [← trace_transpose, transpose_mul]
      _ = (-B * A).trace := by rw [hB, hA.eq]
      _ = -(A * B).trace := by rw [neg_mul, trace_neg, trace_mul_comm]
      _ = -⟪A, B⟫_ℝ := by rw [trace_mul_eq_frobenius_inner_of_isSymm hA]
  linarith

/-- A skew-symmetric real matrix and a symmetric real matrix are Frobenius-orthogonal. -/
theorem frobenius_inner_eq_zero_of_transpose_eq_neg_of_isSymm {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} (hA : Aᵀ = -A) (hB : B.IsSymm) :
    ⟪A, B⟫_ℝ = 0 := by
  rw [real_inner_comm]
  exact frobenius_inner_eq_zero_of_isSymm_of_transpose_eq_neg hB hA

/-- Taking the transpose in the right slot negates the Frobenius inner product against a
skew-symmetric real matrix. -/
theorem frobenius_inner_transpose_right_of_transpose_eq_neg {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} (hA : Aᵀ = -A) :
    ⟪A, Bᵀ⟫_ℝ = -⟪A, B⟫_ℝ := by
  calc
    ⟪A, Bᵀ⟫_ℝ = (Aᵀ * Bᵀ).trace := by
      rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial]
    _ = (-A * Bᵀ).trace := by rw [hA]
    _ = -(A * Bᵀ).trace := by rw [neg_mul, trace_neg]
    _ = -(B * Aᵀ).trace := by rw [← trace_transpose (A * Bᵀ), transpose_mul, transpose_transpose]
    _ = -(Aᵀ * B).trace := by rw [trace_mul_comm]
    _ = -⟪A, B⟫_ℝ := by
      rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial]

/-- Left multiplication by an orthogonal matrix preserves the real Frobenius inner product. -/
theorem frobenius_inner_mul_left_of_mem_orthogonalGroup {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] {Q : Matrix m m ℝ} (hQ : Q ∈ orthogonalGroup m ℝ) (A B : Matrix m n ℝ) :
    ⟪Q * A, Q * B⟫_ℝ = ⟪A, B⟫_ℝ := by
  simp only [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial]
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q B,
    (mem_orthogonalGroup_iff' m ℝ).mp hQ, Matrix.one_mul]

/-- Right multiplication by an orthogonal matrix preserves the real Frobenius inner product. -/
theorem frobenius_inner_mul_right_of_mem_orthogonalGroup {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {Q : Matrix n n ℝ} (hQ : Q ∈ orthogonalGroup n ℝ) (A B : Matrix m n ℝ) :
    ⟪A * Q, B * Q⟫_ℝ = ⟪A, B⟫_ℝ := by
  simp only [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial]
  rw [transpose_mul, trace_mul_comm, Matrix.mul_assoc, ← Matrix.mul_assoc Q Qᵀ,
    (mem_orthogonalGroup_iff n ℝ).mp hQ, Matrix.one_mul, trace_mul_comm]

/-- Left multiplication by an orthogonal matrix preserves the squared Frobenius norm. -/
theorem frobenius_norm_sq_mul_left_of_mem_orthogonalGroup {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] {Q : Matrix m m ℝ} (hQ : Q ∈ orthogonalGroup m ℝ) (A : Matrix m n ℝ) :
    ‖Q * A‖ ^ 2 = ‖A‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    frobenius_inner_mul_left_of_mem_orthogonalGroup hQ]

/-- Right multiplication by an orthogonal matrix preserves the squared Frobenius norm. -/
theorem frobenius_norm_sq_mul_right_of_mem_orthogonalGroup {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {Q : Matrix n n ℝ} (hQ : Q ∈ orthogonalGroup n ℝ) (A : Matrix m n ℝ) :
    ‖A * Q‖ ^ 2 = ‖A‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    frobenius_inner_mul_right_of_mem_orthogonalGroup hQ]

/-- Left multiplication by an orthogonal matrix preserves the Frobenius norm. -/
theorem frobenius_norm_rect_mul_left_of_mem_orthogonalGroup {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] {Q : Matrix m m ℝ} (hQ : Q ∈ orthogonalGroup m ℝ) (A : Matrix m n ℝ) :
    ‖Q * A‖ = ‖A‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (frobenius_norm_sq_mul_left_of_mem_orthogonalGroup hQ A)

/-- Right multiplication by an orthogonal matrix preserves the Frobenius norm. -/
theorem frobenius_norm_rect_mul_right_of_mem_orthogonalGroup {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {Q : Matrix n n ℝ} (hQ : Q ∈ orthogonalGroup n ℝ) (A : Matrix m n ℝ) :
    ‖A * Q‖ = ‖A‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (frobenius_norm_sq_mul_right_of_mem_orthogonalGroup hQ A)

/-- Left multiplication by a special orthogonal matrix preserves the real Frobenius inner
product. -/
theorem frobenius_inner_mul_left_of_mem_specialOrthogonalGroup {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq m] {R : Matrix m m ℝ} (hR : R ∈ specialOrthogonalGroup m ℝ)
    (A B : Matrix m n ℝ) :
    ⟪R * A, R * B⟫_ℝ = ⟪A, B⟫_ℝ :=
  frobenius_inner_mul_left_of_mem_orthogonalGroup (mem_specialOrthogonalGroup_iff.mp hR).1 A B

/-- Right multiplication by a special orthogonal matrix preserves the real Frobenius inner
product. -/
theorem frobenius_inner_mul_right_of_mem_specialOrthogonalGroup {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] {R : Matrix n n ℝ} (hR : R ∈ specialOrthogonalGroup n ℝ)
    (A B : Matrix m n ℝ) :
    ⟪A * R, B * R⟫_ℝ = ⟪A, B⟫_ℝ :=
  frobenius_inner_mul_right_of_mem_orthogonalGroup (mem_specialOrthogonalGroup_iff.mp hR).1 A B

/-- Left multiplication by a special orthogonal matrix preserves the squared Frobenius norm. -/
theorem frobenius_norm_sq_mul_left_of_mem_specialOrthogonalGroup {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq m] {R : Matrix m m ℝ} (hR : R ∈ specialOrthogonalGroup m ℝ)
    (A : Matrix m n ℝ) :
    ‖R * A‖ ^ 2 = ‖A‖ ^ 2 :=
  frobenius_norm_sq_mul_left_of_mem_orthogonalGroup (mem_specialOrthogonalGroup_iff.mp hR).1 A

/-- Right multiplication by a special orthogonal matrix preserves the squared Frobenius norm. -/
theorem frobenius_norm_sq_mul_right_of_mem_specialOrthogonalGroup {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] {R : Matrix n n ℝ} (hR : R ∈ specialOrthogonalGroup n ℝ)
    (A : Matrix m n ℝ) :
    ‖A * R‖ ^ 2 = ‖A‖ ^ 2 :=
  frobenius_norm_sq_mul_right_of_mem_orthogonalGroup (mem_specialOrthogonalGroup_iff.mp hR).1 A

/-- Left multiplication by a special orthogonal matrix preserves the Frobenius norm. -/
theorem frobenius_norm_mul_left_of_mem_specialOrthogonalGroup {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq m] {R : Matrix m m ℝ} (hR : R ∈ specialOrthogonalGroup m ℝ)
    (A : Matrix m n ℝ) :
    ‖R * A‖ = ‖A‖ :=
  frobenius_norm_rect_mul_left_of_mem_orthogonalGroup (mem_specialOrthogonalGroup_iff.mp hR).1 A

/-- Right multiplication by a special orthogonal matrix preserves the Frobenius norm. -/
theorem frobenius_norm_mul_right_of_mem_specialOrthogonalGroup {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] {R : Matrix n n ℝ} (hR : R ∈ specialOrthogonalGroup n ℝ)
    (A : Matrix m n ℝ) :
    ‖A * R‖ = ‖A‖ :=
  frobenius_norm_rect_mul_right_of_mem_orthogonalGroup (mem_specialOrthogonalGroup_iff.mp hR).1 A

end FrobeniusPairings

/-! ### 3. Canonical basis of $\mathfrak{so}(3)$ and $\mathrm{CommRing}$ identities -/

section CanonicalBasis

open TauCeti
  (crossProductMatrix crossProductMatrix_mulVec transpose_crossProductMatrix
   crossProductMatrix_mem_so crossProductMatrix_apply crossProductMatrix_cross)

/-- The canonical basis element $E_\alpha = \widehat{e_\alpha}$ of $\mathfrak{so}(3)$
associated with the standard basis vector `Pi.single α 1 : Fin 3 → R`. -/
def so3Basis (R : Type*) [CommRing R] (α : Fin 3) : Matrix (Fin 3) (Fin 3) R :=
  crossProductMatrix R (Pi.single α 1)

variable {R : Type*} [CommRing R]

theorem so3Basis_def (α : Fin 3) :
    so3Basis R α = crossProductMatrix R (Pi.single α 1) :=
  rfl

@[simp, grind =] theorem so3Basis_mulVec (α : Fin 3) (v : Fin 3 → R) :
    so3Basis R α *ᵥ v = Pi.single α 1 ⨯₃ v := by
  rw [so3Basis_def, crossProductMatrix_mulVec]

@[simp, grind =] theorem transpose_so3Basis (α : Fin 3) :
    (so3Basis R α)ᵀ = -so3Basis R α :=
  transpose_crossProductMatrix _

/-- Each canonical generator `so3Basis R α` belongs to the orthogonal Lie algebra
`LieAlgebra.Orthogonal.so (Fin 3) R`. -/
theorem so3Basis_mem_so (α : Fin 3) :
    so3Basis R α ∈ LieAlgebra.Orthogonal.so (Fin 3) R :=
  crossProductMatrix_mem_so _

/-- Expansion of the hat matrix `TauCeti.crossProductMatrix R x` in the canonical basis
`Matrix.so3Basis R`: $\widehat{x} = \sum_\alpha x_\alpha E_\alpha$. -/
theorem crossProductMatrix_eq_sum_so3Basis (x : Fin 3 → R) :
    crossProductMatrix R x = ∑ α : Fin 3, x α • so3Basis R α := by
  have hx : x = ∑ α : Fin 3, x α • Pi.single α (1 : R) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  simp only [map_sum, map_smul, so3Basis_def]

/-- Extracting the axial vector from `so3Basis R α` recovers the `α`-th standard basis
vector `Pi.single α 1`. -/
@[simp, grind =] theorem skewAxialVec_so3Basis (α : Fin 3) :
    Dynamics.skewAxialVec (so3Basis R α) = Pi.single α 1 := by
  rw [so3Basis_def, Dynamics.skewAxialVec_crossProductMatrix]

/-- The canonical generators `Matrix.so3Basis R` are linearly independent over any commutative
ring `R`. -/
theorem linearIndependent_so3Basis : LinearIndependent R (so3Basis R) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc α
  have hsum : crossProductMatrix R c = 0 := by
    rw [crossProductMatrix_eq_sum_so3Basis]
    exact hc
  have hax := congrArg Dynamics.skewAxialVec hsum
  rw [Dynamics.skewAxialVec_crossProductMatrix, Dynamics.skewAxialVec_zero_matrix] at hax
  exact congrFun hax α

end CanonicalBasis

section CommRingIdentities

open TauCeti (crossProductMatrix crossProductMatrix_mulVec transpose_crossProductMatrix)

variable {R : Type*} [CommRing R]

/-- Rank-one decomposition for the product of two hat matrices:
$\widehat{x} \widehat{y} = y x^\top - (x \cdot y) I$. -/
theorem crossProductMatrix_mul_crossProductMatrix (x y : Fin 3 → R) :
    crossProductMatrix R x * crossProductMatrix R y =
      Matrix.vecMulVec y x - (x ⬝ᵥ y) • (1 : Matrix (Fin 3) (Fin 3) R) := by
  refine Matrix.ext_of_mulVec_single fun i ↦ ?_
  rw [← Matrix.mulVec_mulVec, crossProductMatrix_mulVec, crossProductMatrix_mulVec,
    cross_cross_eq_smul_sub_smul', Matrix.sub_mulVec, Matrix.vecMulVec_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, op_smul_eq_smul, dotProduct_comm y x]

/-- Closed-form expression for the anticommutator `{E_α, x̂}`:
$\{E_\alpha, \widehat{x}\} = x e_\alpha^\top + e_\alpha x^\top - 2 x_\alpha I$. -/
theorem anticommutator_so3Basis_crossProductMatrix (α : Fin 3) (x : Fin 3 → R) :
    Matrix.anticommutator (so3Basis R α) (crossProductMatrix R x) =
      Matrix.vecMulVec x (Pi.single α 1) + Matrix.vecMulVec (Pi.single α 1) x -
        (2 * x α) • (1 : Matrix (Fin 3) (Fin 3) R) := by
  rw [Matrix.anticommutator_def, so3Basis_def, crossProductMatrix_mul_crossProductMatrix,
    crossProductMatrix_mul_crossProductMatrix, single_one_dotProduct,
    dotProduct_single_one, two_mul, add_smul]
  abel

/-- The anticommutator `{so3Basis R α, crossProductMatrix R x}` is symmetric. -/
theorem isSymm_anticommutator_so3Basis_crossProductMatrix (α : Fin 3) (x : Fin 3 → R) :
    (Matrix.anticommutator (so3Basis R α) (crossProductMatrix R x)).IsSymm :=
  Matrix.isSymm_anticommutator_of_transpose_eq_neg
    (transpose_so3Basis α) (transpose_crossProductMatrix x)

/-- Trace pairing of two hat matrices: $\mathrm{tr}(\widehat{x}\widehat{y}) = -2(x \cdot y)$. -/
theorem trace_crossProductMatrix_mul_crossProductMatrix (x y : Fin 3 → R) :
    (crossProductMatrix R x * crossProductMatrix R y).trace = -(2 * (x ⬝ᵥ y)) := by
  rw [crossProductMatrix_mul_crossProductMatrix, Matrix.trace_sub, Matrix.trace_vecMulVec,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, dotProduct_comm y x]
  norm_cast
  ring

/-- Triple hat-matrix identity: $\widehat{x}\widehat{y}\widehat{x} = -(x \cdot y)\widehat{x}$. -/
theorem crossProductMatrix_mul_crossProductMatrix_mul (x y : Fin 3 → R) :
    crossProductMatrix R x * crossProductMatrix R y * crossProductMatrix R x =
      -(x ⬝ᵥ y) • crossProductMatrix R x := by
  rw [crossProductMatrix_mul_crossProductMatrix, Matrix.sub_mul, Matrix.vecMulVec_mul,
    ← Matrix.mulVec_transpose, transpose_crossProductMatrix, Matrix.neg_mulVec,
    crossProductMatrix_mulVec, cross_self, neg_zero, Matrix.vecMulVec_zero, zero_sub,
    Matrix.smul_mul, Matrix.one_mul, neg_smul]

/-- Cubic relation for a hat matrix: $\widehat{x}^3 = -(x \cdot x)\widehat{x}$. -/
theorem crossProductMatrix_pow_three (x : Fin 3 → R) :
    crossProductMatrix R x ^ 3 = -(x ⬝ᵥ x) • crossProductMatrix R x := by
  rw [pow_succ, sq, crossProductMatrix_mul_crossProductMatrix_mul]

/-- Mixed quadratic–basis identity:
$x_\alpha \widehat{x}^2 + \widehat{x}^2 E_\alpha \widehat{x} = 0$. -/
theorem smul_crossProductMatrix_sq_add_mul_so3Basis_mul (α : Fin 3) (x : Fin 3 → R) :
    x α • crossProductMatrix R x ^ 2 +
      crossProductMatrix R x ^ 2 * so3Basis R α * crossProductMatrix R x = 0 := by
  have hfactor : x α • (1 : Matrix (Fin 3) (Fin 3) R) + so3Basis R α * crossProductMatrix R x =
      Matrix.vecMulVec x (Pi.single α 1) := by
    rw [so3Basis_def, crossProductMatrix_mul_crossProductMatrix, single_one_dotProduct]
    abel
  calc
    x α • crossProductMatrix R x ^ 2 +
        crossProductMatrix R x ^ 2 * so3Basis R α * crossProductMatrix R x
      = crossProductMatrix R x ^ 2 *
          (x α • (1 : Matrix (Fin 3) (Fin 3) R) + so3Basis R α * crossProductMatrix R x) := by
        rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc]
    _ = crossProductMatrix R x * (crossProductMatrix R x * Matrix.vecMulVec x (Pi.single α 1)) := by
        rw [hfactor, sq, Matrix.mul_assoc]
    _ = crossProductMatrix R x *
          Matrix.vecMulVec (crossProductMatrix R x *ᵥ x) (Pi.single α 1) := by
        rw [Matrix.mul_vecMulVec]
    _ = 0 := by
        rw [crossProductMatrix_mulVec, cross_self, Matrix.zero_vecMulVec, Matrix.mul_zero]

private lemma single_dotProduct_single (a b : Fin 3) :
    (Pi.single a (1 : R)) ⬝ᵥ (Pi.single b (1 : R)) = if a = b then 1 else 0 := by
  rw [single_one_dotProduct, Pi.single_apply]

/-- Fourfold product trace of canonical generators in $\mathfrak{so}(3)$:
$\mathrm{tr}(E_i E_j E_k E_l) = \delta_{il}\delta_{jk} + \delta_{ij}\delta_{kl}$. -/
theorem trace_so3Basis_mul_four (i j k l : Fin 3) :
    (so3Basis R i * so3Basis R j * so3Basis R k * so3Basis R l).trace =
      (if i = l then (1 : R) else 0) * (if j = k then 1 else 0) +
        (if i = j then 1 else 0) * (if k = l then 1 else 0) := by
  have hmul : so3Basis R i * so3Basis R j * so3Basis R k * so3Basis R l =
      (so3Basis R i * so3Basis R j) * (so3Basis R k * so3Basis R l) := by
    simp only [Matrix.mul_assoc]
  rw [hmul, so3Basis_def, so3Basis_def, so3Basis_def, so3Basis_def,
    crossProductMatrix_mul_crossProductMatrix, crossProductMatrix_mul_crossProductMatrix,
    single_dotProduct_single, single_dotProduct_single]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.vecMulVec_mul, Matrix.vecMul_vecMulVec,
    dotProduct_smul, single_dotProduct_single, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_vecMulVec, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul, Nat.cast_ofNat]
  have hlk : (if l = k then (1 : R) else 0) = if k = l then 1 else 0 := by
    simp only [eq_comm]
  have hji : (if j = i then (1 : R) else 0) = if i = j then 1 else 0 := by
    simp only [eq_comm]
  rw [hlk, hji]
  ring

end CommRingIdentities

/-! ### 4. Real Frobenius identities on $\mathfrak{so}(3)$ -/

section RealFrobenius

open TauCeti (crossProductMatrix transpose_crossProductMatrix)
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-- The real Frobenius inner product of two hat matrices is twice the Euclidean dot product:
$\langle \widehat{x}, \widehat{y} \rangle_{\mathrm{F}} = 2 (x \cdot y)$. -/
theorem frobenius_inner_crossProductMatrix (x y : Fin 3 → ℝ) :
    ⟪crossProductMatrix ℝ x, crossProductMatrix ℝ y⟫_ℝ = 2 * (x ⬝ᵥ y) := by
  have h := Matrix.trace_mul_eq_neg_frobenius_inner_of_transpose_eq_neg
    (B := crossProductMatrix ℝ y) (transpose_crossProductMatrix x)
  rw [trace_crossProductMatrix_mul_crossProductMatrix] at h
  linarith

/-- Squared Frobenius norm of a hat matrix: $\|\widehat{x}\|_{\mathrm{F}}^2 = 2 (x \cdot x)$. -/
theorem frobenius_norm_sq_crossProductMatrix (x : Fin 3 → ℝ) :
    ‖crossProductMatrix ℝ x‖ ^ 2 = 2 * (x ⬝ᵥ x) := by
  rw [← real_inner_self_eq_norm_sq, frobenius_inner_crossProductMatrix]

/-- Frobenius orthogonality of the canonical basis:
$\langle E_\alpha, E_\beta \rangle_{\mathrm{F}} = 2 \delta_{\alpha\beta}$. -/
theorem frobenius_inner_so3Basis (α β : Fin 3) :
    ⟪so3Basis ℝ α, so3Basis ℝ β⟫_ℝ = if α = β then 2 else 0 := by
  rw [so3Basis_def, so3Basis_def, frobenius_inner_crossProductMatrix, single_dotProduct_single]
  split_ifs <;> norm_num

/-- Frobenius pairing between a hat matrix and a canonical generator:
$\langle \widehat{x}, E_\alpha \rangle_{\mathrm{F}} = 2 x_\alpha$. -/
theorem frobenius_inner_crossProductMatrix_so3Basis (x : Fin 3 → ℝ) (α : Fin 3) :
    ⟪crossProductMatrix ℝ x, so3Basis ℝ α⟫_ℝ = 2 * x α := by
  rw [so3Basis_def, frobenius_inner_crossProductMatrix, dotProduct_single_one]

/-- Squared Frobenius norm of $\widehat{x}^2$:
$\langle \widehat{x}^2, \widehat{x}^2 \rangle_{\mathrm{F}} = 2 (x \cdot x)^2$. -/
theorem frobenius_inner_crossProductMatrix_sq_sq (x : Fin 3 → ℝ) :
    ⟪crossProductMatrix ℝ x ^ 2, crossProductMatrix ℝ x ^ 2⟫_ℝ = 2 * (x ⬝ᵥ x) ^ 2 := by
  have hsym : (crossProductMatrix ℝ x ^ 2).IsSymm :=
    Matrix.isSymm_sq_of_transpose_eq_neg (transpose_crossProductMatrix x)
  rw [← Matrix.trace_mul_eq_frobenius_inner_of_isSymm hsym, ← pow_add,
    show (2 + 2 : ℕ) = 1 + 3 by rfl, pow_add, pow_one, crossProductMatrix_pow_three,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    ← sq, trace_crossProductMatrix_sq]
  ring

/-- Frobenius pairing between $\widehat{x}^2$ and $\{E_\alpha, \widehat{x}\}$:
$\langle \widehat{x}^2, \{E_\alpha, \widehat{x}\} \rangle_{\mathrm{F}} = 4 x_\alpha (x \cdot x)$. -/
theorem frobenius_inner_crossProductMatrix_sq_anticommutator (α : Fin 3) (x : Fin 3 → ℝ) :
    ⟪crossProductMatrix ℝ x ^ 2,
        Matrix.anticommutator (so3Basis ℝ α) (crossProductMatrix ℝ x)⟫_ℝ =
      4 * x α * (x ⬝ᵥ x) := by
  have hsym : (crossProductMatrix ℝ x ^ 2).IsSymm :=
    Matrix.isSymm_sq_of_transpose_eq_neg (transpose_crossProductMatrix x)
  rw [← Matrix.trace_mul_eq_frobenius_inner_of_isSymm hsym, Matrix.anticommutator_def,
    Matrix.mul_add, Matrix.trace_add, ← Matrix.mul_assoc, Matrix.trace_mul_cycle,
    ← Matrix.mul_assoc, ← pow_succ', ← pow_succ, crossProductMatrix_pow_three,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_mul_eq_neg_frobenius_inner_of_transpose_eq_neg (transpose_crossProductMatrix x),
    frobenius_inner_crossProductMatrix_so3Basis]
  ring

/-- Frobenius pairing between anticommutators $\{E_\alpha, \widehat{x}\}$ and
$\{E_\beta, \widehat{x}\}$:
$\langle \{E_\alpha, \widehat{x}\}, \{E_\beta, \widehat{x}\} \rangle_{\mathrm{F}} =
  6 x_\alpha x_\beta + 2 \delta_{\alpha\beta} (x \cdot x)$. -/
theorem frobenius_inner_anticommutator_crossProductMatrix (α β : Fin 3) (x : Fin 3 → ℝ) :
    ⟪Matrix.anticommutator (so3Basis ℝ α) (crossProductMatrix ℝ x),
        Matrix.anticommutator (so3Basis ℝ β) (crossProductMatrix ℝ x)⟫_ℝ =
      6 * x α * x β + 2 * (if α = β then 1 else 0) * (x ⬝ᵥ x) := by
  have hsym := isSymm_anticommutator_so3Basis_crossProductMatrix (R := ℝ) α x
  rw [← Matrix.trace_mul_eq_frobenius_inner_of_isSymm hsym,
    anticommutator_so3Basis_crossProductMatrix, anticommutator_so3Basis_crossProductMatrix]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    Matrix.vecMulVec_mul, Matrix.vecMul_vecMulVec, dotProduct_smul,
    single_one_dotProduct, dotProduct_single_one, Pi.single_apply, Matrix.trace_sub,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_vecMulVec, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul, Nat.cast_ofNat]
  have hba : (if β = α then (1 : ℝ) else 0) = if α = β then 1 else 0 := by
    simp only [eq_comm]
  rw [hba]
  ring

end RealFrobenius

/-! ### 5. Positive and negative witnesses -/

section Witnesses

open TauCeti (crossProductMatrix_apply crossProductMatrix_cross)
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-- Positive witness: `so3Basis ℝ 0` has squared Frobenius norm `2` and is orthogonal to
`so3Basis ℝ 1`. -/
theorem so3Basis_norm_sq_and_orth_witness :
    ‖so3Basis ℝ (0 : Fin 3)‖ ^ 2 = 2 ∧
      ⟪so3Basis ℝ (0 : Fin 3), so3Basis ℝ (1 : Fin 3)⟫_ℝ = 0 := by
  refine ⟨?_, ?_⟩
  · rw [← real_inner_self_eq_norm_sq, frobenius_inner_so3Basis]
    norm_num
  · rw [frobenius_inner_so3Basis]
    norm_num

/-- Non-abelian Lie bracket witness on $\mathfrak{so}(3)$: `[E₀, E₁] = E₂ ≠ [E₁, E₀]`. -/
theorem so3Basis_nonabelian_witness :
    so3Basis ℝ (0 : Fin 3) * so3Basis ℝ (1 : Fin 3) -
        so3Basis ℝ (1 : Fin 3) * so3Basis ℝ (0 : Fin 3) = so3Basis ℝ (2 : Fin 3) ∧
      so3Basis ℝ (0 : Fin 3) * so3Basis ℝ (1 : Fin 3) -
        so3Basis ℝ (1 : Fin 3) * so3Basis ℝ (0 : Fin 3) ≠
      so3Basis ℝ (1 : Fin 3) * so3Basis ℝ (0 : Fin 3) -
        so3Basis ℝ (0 : Fin 3) * so3Basis ℝ (1 : Fin 3) := by
  have h01 : so3Basis ℝ (0 : Fin 3) * so3Basis ℝ (1 : Fin 3) -
      so3Basis ℝ (1 : Fin 3) * so3Basis ℝ (0 : Fin 3) = so3Basis ℝ (2 : Fin 3) := by
    rw [so3Basis_def, so3Basis_def, so3Basis_def, ← crossProductMatrix_cross]
    congr 1
    ext i
    fin_cases i <;> simp
  refine ⟨h01, fun hne ↦ ?_⟩
  have h10 : so3Basis ℝ (1 : Fin 3) * so3Basis ℝ (0 : Fin 3) -
      so3Basis ℝ (0 : Fin 3) * so3Basis ℝ (1 : Fin 3) = -so3Basis ℝ (2 : Fin 3) := by
    rw [← h01]; abel
  rw [h01, h10] at hne
  have h20 : so3Basis ℝ (2 : Fin 3) = 0 := by
    have : so3Basis ℝ (2 : Fin 3) + so3Basis ℝ (2 : Fin 3) = 0 := by
      simpa [eq_neg_iff_add_eq_zero] using hne
    have h2 : (2 : ℝ) • so3Basis ℝ (2 : Fin 3) = 0 := by
      rwa [two_smul]
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hentry := congrFun (congrFun h20 1) 0
  simp [so3Basis_def, crossProductMatrix_apply] at hentry

/-- Negative witness: `{E₀, E₁}` is nonzero and does not belong to `LieAlgebra.Orthogonal.so`. -/
theorem anticommutator_so3Basis_not_mem_so_witness :
    Matrix.anticommutator (so3Basis ℝ (0 : Fin 3)) (so3Basis ℝ (1 : Fin 3)) ≠ 0 ∧
      Matrix.anticommutator (so3Basis ℝ (0 : Fin 3)) (so3Basis ℝ (1 : Fin 3)) ∉
        LieAlgebra.Orthogonal.so (Fin 3) ℝ := by
  have hentry :
      Matrix.anticommutator (so3Basis ℝ (0 : Fin 3)) (so3Basis ℝ (1 : Fin 3)) 0 1 = 1 := by
    simp [Matrix.anticommutator_apply, so3Basis_def, crossProductMatrix_apply, Matrix.mul_apply,
      Fin.sum_univ_three]
  refine ⟨fun h0 ↦ ?_, fun hmem ↦ ?_⟩
  · have h := congrFun (congrFun h0 0) 1
    rw [hentry] at h
    norm_num at h
  · rw [LieAlgebra.Orthogonal.mem_so] at hmem
    have hsym := Matrix.isSymm_anticommutator_of_transpose_eq_neg
      (transpose_so3Basis (R := ℝ) 0) (transpose_so3Basis (R := ℝ) 1)
    rw [hsym.eq] at hmem
    have h := congrFun (congrFun hmem 0) 1
    rw [Matrix.neg_apply, hentry] at h
    norm_num at h

/-- Negative sharpness witness: the non-skew-symmetric matrix `1` fails
`trace_mul_eq_neg_frobenius_inner_of_transpose_eq_neg`. -/
theorem not_trace_mul_eq_neg_frobenius_inner_one :
    ((1 : Matrix (Fin 3) (Fin 3) ℝ) * 1).trace ≠ -⟪(1 : Matrix (Fin 3) (Fin 3) ℝ), 1⟫_ℝ := by
  have h1 : ((1 : Matrix (Fin 3) (Fin 3) ℝ) * 1).trace = 3 := by
    simp
  have h2 : -⟪(1 : Matrix (Fin 3) (Fin 3) ℝ), 1⟫_ℝ = -3 := by
    rw [← Matrix.trace_mul_eq_frobenius_inner_of_isSymm Matrix.isSymm_one]
    simp
  rw [h1, h2]
  norm_num

/-- Negative sharpness witness: the non-orthogonal matrix `2 • 1` scales the Frobenius norm of
`so3Basis ℝ 0`. -/
theorem not_frobenius_norm_sq_mul_left_two_smul :
    (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∉ Matrix.orthogonalGroup (Fin 3) ℝ ∧
      ‖((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * so3Basis ℝ (0 : Fin 3)‖ ^ 2 ≠
        ‖so3Basis ℝ (0 : Fin 3)‖ ^ 2 := by
  refine ⟨fun hmem ↦ ?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff] at hmem
    have h00 := congrFun (congrFun hmem 0) 0
    simp at h00
    norm_num at h00
  · rw [Matrix.smul_mul, Matrix.one_mul, norm_smul, Real.norm_ofNat, mul_pow,
      so3Basis_norm_sq_and_orth_witness.1]
    norm_num

/-- Positive $\mathrm{SO}(3)$ invariance witness: left multiplication by a nontrivial quarter-turn
rotation matrix `R ∈ SO(3)` (`R ≠ 1`) preserves the Frobenius norm and orthogonality of
`so3Basis ℝ 0` and `so3Basis ℝ 1`. -/
theorem frobenius_inner_so3_rotation_witness :
    ∃ R : Matrix (Fin 3) (Fin 3) ℝ,
      R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      R ≠ 1 ∧
      ⟪R * so3Basis ℝ (0 : Fin 3), R * so3Basis ℝ (1 : Fin 3)⟫_ℝ = 0 ∧
      ‖R * so3Basis ℝ (0 : Fin 3)‖ ^ 2 = 2 := by
  let R : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]]
  have hRmem : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, Fin.sum_univ_three]
    · rw [Matrix.det_fin_three]
      simp [R]
  refine ⟨R, hRmem, fun h1 ↦ ?_, ?_, ?_⟩
  · have h01 := congrFun (congrFun h1 0) 1
    simp [R] at h01
  · rw [Matrix.frobenius_inner_mul_left_of_mem_specialOrthogonalGroup hRmem,
      so3Basis_norm_sq_and_orth_witness.2]
  · rw [Matrix.frobenius_norm_sq_mul_left_of_mem_specialOrthogonalGroup hRmem,
      so3Basis_norm_sq_and_orth_witness.1]

end Witnesses

end Matrix
