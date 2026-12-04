module

public import PaperLib.LinearAlgebra.Quaternion.MatrixNorms
public import PaperLib.LinearAlgebra.Quaternion.RealEmbedding
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.Topology.Instances.Matrix

/-!
# Quaternionic Left and Right Eigenvalues

Because quaternion multiplication in $\mathbb{H}[R]$ is noncommutative, left and right scalar
multiplications on column vectors $x \in \mathbb{H}[R]^n$ yield two distinct eigenvalue problems:
a **left eigenpair** $(\mu, x)$ satisfies $x \neq 0$ and $A x = \mu x$, whereas a **right
eigenpair** $(\mu, y)$ satisfies $y \neq 0$ and $A y = y \mu$ (`MulOpposite.op μ • y`). Left
eigenvectors admit nonzero right quaternion scaling at a fixed left eigenvalue, and left spectra
are preserved under real similarity $S \in \mathrm{GL}_n(\mathbb{R})$ while changing under general
quaternionic similarity $S \in \mathrm{GL}_n(\mathbb{H})$.

Over $\mathbb{H} = \mathbb{H}[\mathbb{R}]$, `Matrix.quatToReal` identifies left singularity of
$A - \mu I_n$ with $\det(\Phi_{\mathbb{R}}(A - \mu I_n)) = 0$, proving under standard Lean axioms
that `A.quatLeftSpectrum` equals the diagonal range on diagonal and triangular matrices and is
closed and bounded by `A.quatSpectralNorm`, hence compact.

## Main declarations

* `Matrix.IsQuatLeftEigenpair`, `Matrix.quatLeftSpectrum`, `Matrix.IsQuatRightEigenpair`,
  `Matrix.quatRightSpectrum`: left and right eigenpairs and spectra over $\mathbb{H}[R]$.
* `Matrix.IsQuatLeftEigenpair.op_smul`, `Matrix.IsQuatLeftEigenpair.eq_of_vec`,
  `Matrix.IsQuatRightEigenpair.op_smul_conj`: right-scaling laws and eigenvalue uniqueness.
* `Matrix.quatLeftSpectrum_reindex`, `Matrix.quatLeftSpectrum_add_real_smul_one`,
  `Matrix.quatLeftSpectrum_real_smul`, `Matrix.quatLeftSpectrum_conj_real_units`,
  `Matrix.quatLeftSpectrum_diagonal`,
  `Matrix.quatLeftSpectrum_subset_range_diag_of_upperTriangular`,
  `Matrix.quatLeftSpectrum_eq_range_diag_of_upperTriangular`,
  `Matrix.quatLeftSpectrum_subset_range_diag_of_lowerTriangular`,
  `Matrix.quatLeftSpectrum_eq_range_diag_of_lowerTriangular`: structural, real-similarity,
  diagonal, and triangular evaluations.
* `Matrix.mem_quatLeftSpectrum_iff_not_isUnit`,
  `Matrix.mem_quatLeftSpectrum_iff_det_quatToReal_eq_zero`,
  `Matrix.zero_mem_quatLeftSpectrum_iff`, `Matrix.zero_mem_quatRightSpectrum_iff`: non-unit and
  real-block-determinant characterizations.
* `Matrix.norm_le_quatSpectralNorm_of_mem_quatLeftSpectrum`, `Matrix.isClosed_quatLeftSpectrum`,
  `Matrix.isCompact_quatLeftSpectrum`: spectral-norm bound and compactness.
* `Matrix.exists_quatLeftSpectrum_conj_units_ne`, `Matrix.quatLeftSpectrum_empty_of_isEmpty`,
  `Matrix.quatRightSpectrum_empty_of_isEmpty`: sharpness witnesses.
-/

public section

open scoped Quaternion Matrix

namespace Matrix

/-! ### Core definitions over commutative base rings -/

section CoreDefs

variable {R n : Type*} [CommRing R] [Fintype n]

/-- A pair $(\mu, x) \in \mathbb{H}[R] \times (\mathbb{H}[R])^n$ is a **left eigenpair** of
$A \in M_n(\mathbb{H}[R])$ if $x \neq 0$ and $A x = \mu x$ under left scalar multiplication. -/
def IsQuatLeftEigenpair (A : Matrix n n ℍ[R]) (μ : ℍ[R]) (x : n → ℍ[R]) : Prop :=
  x ≠ 0 ∧ A *ᵥ x = μ • x

/-- Defining formula for `Matrix.IsQuatLeftEigenpair`. -/
theorem isQuatLeftEigenpair_def (A : Matrix n n ℍ[R]) (μ : ℍ[R]) (x : n → ℍ[R]) :
    A.IsQuatLeftEigenpair μ x = (x ≠ 0 ∧ A *ᵥ x = μ • x) := (rfl)

@[simp, grind =]
theorem isQuatLeftEigenpair_iff {A : Matrix n n ℍ[R]} {μ : ℍ[R]} {x : n → ℍ[R]} :
    A.IsQuatLeftEigenpair μ x ↔ x ≠ 0 ∧ A *ᵥ x = μ • x := Iff.rfl

/-- The **quaternionic left spectrum** $\sigma_{\mathrm{L}}(A) \subseteq \mathbb{H}[R]$ of
$A \in M_n(\mathbb{H}[R])$, consisting of all $\mu \in \mathbb{H}[R]$ admitting a left eigenpair
$(\mu, x)$. -/
def quatLeftSpectrum (A : Matrix n n ℍ[R]) : Set ℍ[R] :=
  { μ | ∃ x, A.IsQuatLeftEigenpair μ x }

/-- Defining formula for `Matrix.quatLeftSpectrum`. -/
theorem quatLeftSpectrum_def (A : Matrix n n ℍ[R]) :
    A.quatLeftSpectrum = { μ | ∃ x, A.IsQuatLeftEigenpair μ x } := (rfl)

@[simp, grind =]
theorem mem_quatLeftSpectrum_iff {A : Matrix n n ℍ[R]} {μ : ℍ[R]} :
    μ ∈ A.quatLeftSpectrum ↔ ∃ x, A.IsQuatLeftEigenpair μ x := Iff.rfl

/-- A pair $(\mu, x) \in \mathbb{H}[R] \times (\mathbb{H}[R])^n$ is a **right eigenpair** of
$A \in M_n(\mathbb{H}[R])$ if $x \neq 0$ and $A x = x \mu$ (expressed via `MulOpposite.op μ • x`).
-/
def IsQuatRightEigenpair (A : Matrix n n ℍ[R]) (μ : ℍ[R]) (x : n → ℍ[R]) : Prop :=
  x ≠ 0 ∧ A *ᵥ x = MulOpposite.op μ • x

/-- Defining formula for `Matrix.IsQuatRightEigenpair`. -/
theorem isQuatRightEigenpair_def (A : Matrix n n ℍ[R]) (μ : ℍ[R]) (x : n → ℍ[R]) :
    A.IsQuatRightEigenpair μ x = (x ≠ 0 ∧ A *ᵥ x = MulOpposite.op μ • x) := (rfl)

@[simp, grind =]
theorem isQuatRightEigenpair_iff {A : Matrix n n ℍ[R]} {μ : ℍ[R]} {x : n → ℍ[R]} :
    A.IsQuatRightEigenpair μ x ↔ x ≠ 0 ∧ A *ᵥ x = MulOpposite.op μ • x := Iff.rfl

/-- The **quaternionic right spectrum** $\sigma_{\mathrm{R}}(A) \subseteq \mathbb{H}[R]$ of
$A \in M_n(\mathbb{H}[R])$, consisting of all $\mu \in \mathbb{H}[R]$ admitting a right eigenpair
$(\mu, x)$. -/
def quatRightSpectrum (A : Matrix n n ℍ[R]) : Set ℍ[R] :=
  { μ | ∃ x, A.IsQuatRightEigenpair μ x }

/-- Defining formula for `Matrix.quatRightSpectrum`. -/
theorem quatRightSpectrum_def (A : Matrix n n ℍ[R]) :
    A.quatRightSpectrum = { μ | ∃ x, A.IsQuatRightEigenpair μ x } := (rfl)

@[simp, grind =]
theorem mem_quatRightSpectrum_iff {A : Matrix n n ℍ[R]} {μ : ℍ[R]} :
    μ ∈ A.quatRightSpectrum ↔ ∃ x, A.IsQuatRightEigenpair μ x := Iff.rfl

/-- Simultaneous row-and-column submatrix reindexing by an equivalence preserves
`Matrix.quatLeftSpectrum`. -/
@[simp, grind =]
theorem quatLeftSpectrum_submatrix_equiv {m : Type*} [Fintype m] (e : m ≃ n)
    (A : Matrix n n ℍ[R]) :
    (A.submatrix e e).quatLeftSpectrum = A.quatLeftSpectrum := by
  ext μ; simp only [mem_quatLeftSpectrum_iff, isQuatLeftEigenpair_iff]
  refine ⟨fun ⟨x, hx0, hx⟩ ↦ ⟨x ∘ e.symm, ?_, ?_⟩, fun ⟨y, hy0, hy⟩ ↦ ⟨y ∘ e, ?_, ?_⟩⟩
  · exact fun h ↦ hx0 (funext fun j ↦ by simpa using congr_fun h (e j))
  · funext i; have hi := congr_fun hx (e.symm i)
    simp only [submatrix_apply, mulVec, dotProduct, Pi.smul_apply, Function.comp_apply,
      Equiv.apply_symm_apply] at hi ⊢
    rw [← hi, ← Equiv.sum_comp e.symm fun j ↦ A i (e j) * x j]; simp
  · exact fun h ↦ hy0 (funext fun i ↦ by simpa using congr_fun h (e.symm i))
  · funext j; have hj := congr_fun hy (e j)
    simp only [submatrix_apply, mulVec, dotProduct, Pi.smul_apply, Function.comp_apply] at hj ⊢
    rw [← hj]; exact Equiv.sum_comp e fun i ↦ A (e j) i * y i

/-- Simultaneous row-and-column reindexing preserves `Matrix.quatLeftSpectrum`. -/
theorem quatLeftSpectrum_reindex {m : Type*} [Fintype m] (e : m ≃ n) (A : Matrix m m ℍ[R]) :
    (Matrix.reindex e e A).quatLeftSpectrum = A.quatLeftSpectrum :=
  quatLeftSpectrum_submatrix_equiv e.symm A

/-- On an empty index type, `Matrix.quatLeftSpectrum` is empty. -/
@[simp, grind =]
theorem quatLeftSpectrum_empty_of_isEmpty [IsEmpty n] (A : Matrix n n ℍ[R]) :
    A.quatLeftSpectrum = ∅ := by ext μ; simp [Subsingleton.elim _ (0 : n → ℍ[R])]

/-- On an empty index type, `Matrix.quatRightSpectrum` is empty. -/
@[simp, grind =]
theorem quatRightSpectrum_empty_of_isEmpty [IsEmpty n] (A : Matrix n n ℍ[R]) :
    A.quatRightSpectrum = ∅ := by ext μ; simp [Subsingleton.elim _ (0 : n → ℍ[R])]

end CoreDefs

/-! ### Algebraic and structural properties over real quaternions -/

section RealQuatAlgebraic

variable {n : Type*} [Fintype n]

private theorem mulVec_op_smul {m : Type*} (A : Matrix m n ℍ[ℝ]) (x : n → ℍ[ℝ]) (q : ℍ[ℝ]) :
    A *ᵥ (MulOpposite.op q • x) = MulOpposite.op q • (A *ᵥ x) := funext fun i ↦ by
  simp [mulVec, dotProduct, MulOpposite.smul_eq_mul_unop, Finset.sum_mul, mul_assoc]

omit [Fintype n] in
private theorem op_smul_ne_zero {x : n → ℍ[ℝ]} (hx : x ≠ 0) {q : ℍ[ℝ]} (hq : q ≠ 0) :
    MulOpposite.op q • x ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact Function.ne_iff.mpr ⟨i, mul_ne_zero hi hq⟩

/-- Right scaling a left eigenvector by a nonzero quaternion $q \in \mathbb{H}$ preserves the left
eigenvalue $\mu$: if $A x = \mu x$, then $A (x q) = \mu (x q)$. -/
theorem IsQuatLeftEigenpair.op_smul {A : Matrix n n ℍ[ℝ]} {μ : ℍ[ℝ]} {x : n → ℍ[ℝ]}
    (h : A.IsQuatLeftEigenpair μ x) {q : ℍ[ℝ]} (hq : q ≠ 0) :
    A.IsQuatLeftEigenpair μ (MulOpposite.op q • x) :=
  ⟨op_smul_ne_zero h.1 hq, by
    rw [mulVec_op_smul, h.2]; funext i; simp [MulOpposite.smul_eq_mul_unop, mul_assoc]⟩

/-- A fixed nonzero vector $x \in \mathbb{H}^n$ has at most one left eigenvalue for $A$. -/
theorem IsQuatLeftEigenpair.eq_of_vec {A : Matrix n n ℍ[ℝ]} {μ ν : ℍ[ℝ]} {x : n → ℍ[ℝ]}
    (hμ : A.IsQuatLeftEigenpair μ x) (hν : A.IsQuatLeftEigenpair ν x) : μ = ν := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hμ.1
  exact mul_right_cancel₀ hi (congr_fun (hμ.2.symm.trans hν.2) i)

/-- Right scaling a right eigenvector $y$ by a nonzero quaternion $q \in \mathbb{H}$ conjugates
the right eigenvalue: if $A y = y \mu$, then $A (y q) = (y q)(q^{-1} \mu q)$. -/
theorem IsQuatRightEigenpair.op_smul_conj {A : Matrix n n ℍ[ℝ]} {μ : ℍ[ℝ]} {y : n → ℍ[ℝ]}
    (h : A.IsQuatRightEigenpair μ y) {q : ℍ[ℝ]} (hq : q ≠ 0) :
    A.IsQuatRightEigenpair (q⁻¹ * μ * q) (MulOpposite.op q • y) :=
  ⟨op_smul_ne_zero h.1 hq, by
    rw [mulVec_op_smul, h.2]; funext i
    simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    calc y i * μ * q = y i * (q * q⁻¹) * μ * q := by rw [mul_inv_cancel₀ hq, mul_one]
      _ = y i * q * (q⁻¹ * μ * q) := by simp only [mul_assoc]⟩

/-- Shifting $A$ by a real scalar multiple $\alpha I_n$ translates `Matrix.quatLeftSpectrum` by
$(\alpha : \mathbb{H})$. -/
theorem quatLeftSpectrum_add_real_smul_one [DecidableEq n] (A : Matrix n n ℍ[ℝ]) (α : ℝ) :
    (A + α • (1 : Matrix n n ℍ[ℝ])).quatLeftSpectrum =
      (· + (α : ℍ[ℝ])) '' A.quatLeftSpectrum := by
  have hshift : ∀ (μ : ℍ[ℝ]) (x : n → ℍ[ℝ]),
      (A + α • (1 : Matrix n n ℍ[ℝ])) *ᵥ x = (μ + (α : ℍ[ℝ])) • x ↔ A *ᵥ x = μ • x := fun μ x ↦ by
    have hone : (α • (1 : Matrix n n ℍ[ℝ])) *ᵥ x = (α : ℍ[ℝ]) • x := funext fun i ↦ by
      rw [smul_mulVec, one_mulVec, Pi.smul_apply, Algebra.smul_def,
        Quaternion.algebraMap_def, Pi.smul_apply, smul_eq_mul]
    simp only [add_mulVec, hone, add_smul, add_left_inj]
  ext ν; simp only [mem_quatLeftSpectrum_iff, isQuatLeftEigenpair_iff, Set.mem_image]
  refine ⟨fun ⟨x, hx0, hx⟩ ↦ ⟨ν - (α : ℍ[ℝ]), ⟨x, hx0, ?_⟩, sub_add_cancel _ _⟩,
    fun ⟨μ, ⟨x, hx0, hx⟩, hμ⟩ ↦ ⟨x, hx0, ?_⟩⟩
  · exact (hshift (ν - (α : ℍ[ℝ])) x).mp (by simpa [sub_add_cancel] using hx)
  · subst hμ; exact (hshift μ x).mpr hx

/-- Scaling $A$ by a nonzero real scalar $\beta \in \mathbb{R}$ scales `Matrix.quatLeftSpectrum`
by $\beta$. -/
theorem quatLeftSpectrum_real_smul (A : Matrix n n ℍ[ℝ]) {β : ℝ} (hβ : β ≠ 0) :
    (β • A).quatLeftSpectrum = (β • ·) '' A.quatLeftSpectrum := by
  have hsmul : ∀ (r : ℝ) (x : n → ℍ[ℝ]), (r • A) *ᵥ x = r • (A *ᵥ x) := fun r x ↦ funext fun i ↦ by
    simp [mulVec, dotProduct, Finset.smul_sum]
  ext ν; simp only [mem_quatLeftSpectrum_iff, isQuatLeftEigenpair_iff, Set.mem_image]
  refine ⟨fun ⟨x, hx0, hx⟩ ↦ ⟨β⁻¹ • ν, ⟨x, hx0, ?_⟩, smul_inv_smul₀ hβ ν⟩,
    fun ⟨μ, ⟨x, hx0, hx⟩, hμ⟩ ↦ ⟨x, hx0, ?_⟩⟩
  · have h1 := congr_arg (β⁻¹ • ·) hx; rw [hsmul, inv_smul_smul₀ hβ] at h1
    rw [h1]; funext i; exact (smul_assoc β⁻¹ ν (x i)).symm
  · subst hμ; rw [hsmul, hx]; funext i; exact (smul_assoc β μ (x i)).symm

private theorem quat_coe_mul (r s : ℝ) : ((r * s : ℝ) : ℍ[ℝ]) = (r : ℍ[ℝ]) * (s : ℍ[ℝ]) :=
  map_mul (algebraMap ℝ ℍ[ℝ]) r s

private theorem quat_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : ℍ[ℝ]) = ∑ i ∈ s, (f i : ℍ[ℝ]) :=
  map_sum (algebraMap ℝ ℍ[ℝ]) f s

private theorem map_coe_mul_map_coe {m p : Type*} (M : Matrix m n ℝ) (N : Matrix n p ℝ) :
    M.map Quaternion.coe * N.map Quaternion.coe = (M * N).map Quaternion.coe :=
  Matrix.ext fun i k ↦ by simp only [Matrix.mul_apply, map_apply, quat_coe_sum, quat_coe_mul]

private theorem map_coe_mulVec_smul {m : Type*} (M : Matrix m n ℝ) (μ : ℍ[ℝ]) (x : n → ℍ[ℝ]) :
    M.map Quaternion.coe *ᵥ (μ • x) = μ • (M.map Quaternion.coe *ᵥ x) := funext fun i ↦ by
  simp only [mulVec, dotProduct, map_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [← mul_assoc, ← mul_assoc, ← Quaternion.algebraMap_def, Algebra.commutes]

/-- Similarity by an invertible *real* matrix $S \in (M_n(\mathbb{R}))^{\times}$ preserves
`Matrix.quatLeftSpectrum`, because real entries lie in the center of $\mathbb{H}$. -/
theorem quatLeftSpectrum_conj_real_units [DecidableEq n] (A : Matrix n n ℍ[ℝ])
    (S : (Matrix n n ℝ)ˣ) :
    (((S⁻¹ : (Matrix n n ℝ)ˣ).1.map Quaternion.coe) * A *
      (S.1.map Quaternion.coe)).quatLeftSpectrum = A.quatLeftSpectrum := by
  set P : Matrix n n ℍ[ℝ] := S.1.map Quaternion.coe
  set Q : Matrix n n ℍ[ℝ] := (S⁻¹ : (Matrix n n ℝ)ˣ).1.map Quaternion.coe
  have hone : (1 : Matrix n n ℝ).map Quaternion.coe = (1 : Matrix n n ℍ[ℝ]) :=
    Matrix.ext fun i j ↦ by by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  have hQP : Q * P = 1 := by rw [map_coe_mul_map_coe, Units.inv_mul, hone]
  have hPQ : P * Q = 1 := by rw [map_coe_mul_map_coe, Units.mul_inv, hone]
  ext μ; simp only [mem_quatLeftSpectrum_iff, isQuatLeftEigenpair_iff]
  refine ⟨fun ⟨y, hy0, hy⟩ ↦ ⟨P *ᵥ y, ?_, ?_⟩, fun ⟨x, hx0, hx⟩ ↦ ⟨Q *ᵥ x, ?_, ?_⟩⟩
  · exact fun h ↦ hy0 (by rw [← one_mulVec y, ← hQP, ← mulVec_mulVec, h, mulVec_zero])
  · calc A *ᵥ (P *ᵥ y) = (P * Q) *ᵥ (A *ᵥ (P *ᵥ y)) := by rw [hPQ, one_mulVec]
      _ = P *ᵥ ((Q * A * P) *ᵥ y) := by simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = μ • (P *ᵥ y) := by rw [hy, map_coe_mulVec_smul]
  · exact fun h ↦ hx0 (by rw [← one_mulVec x, ← hPQ, ← mulVec_mulVec, h, mulVec_zero])
  · calc (Q * A * P) *ᵥ (Q *ᵥ x)
        = Q *ᵥ (A *ᵥ ((P * Q) *ᵥ x)) := by simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = μ • (Q *ᵥ x) := by rw [hPQ, one_mulVec, hx, map_coe_mulVec_smul]

/-- The left spectrum of a diagonal quaternionic matrix equals the range of its diagonal. -/
@[simp, grind =]
theorem quatLeftSpectrum_diagonal [DecidableEq n] (d : n → ℍ[ℝ]) :
    (Matrix.diagonal d).quatLeftSpectrum = Set.range d := by
  ext μ; simp only [mem_quatLeftSpectrum_iff, isQuatLeftEigenpair_iff, Set.mem_range]
  refine ⟨fun ⟨x, hx0, hx⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
    have h := congr_fun hx i; rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h
    exact ⟨i, mul_right_cancel₀ hi h⟩
  · subst hi
    refine ⟨Pi.single i 1, fun h ↦ by simpa using congr_fun h i, funext fun k ↦ ?_⟩
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hki : k = i <;> simp [hki, Pi.single_eq_of_ne]

/-! ### Non-unit and real-determinant characterizations -/

/-- A quaternion $\mu \in \mathbb{H}$ lies in `A.quatLeftSpectrum` if and only if the real block
embedding of $A - \mu I_n$ has determinant zero. -/
theorem mem_quatLeftSpectrum_iff_det_quatToReal_eq_zero [DecidableEq n]
    {A : Matrix n n ℍ[ℝ]} {μ : ℍ[ℝ]} :
    μ ∈ A.quatLeftSpectrum ↔ (A - Matrix.diagonal (fun _ ↦ μ)).quatToReal.det = 0 := by
  set B := A - Matrix.diagonal (fun _ ↦ μ)
  have hB : ∀ x : n → ℍ[ℝ], A *ᵥ x = μ • x ↔ B *ᵥ x = 0 := fun x ↦ by
    have hdiag : Matrix.diagonal (fun _ : n ↦ μ) *ᵥ x = μ • x := funext fun i ↦ by
      simp [mulVec_diagonal]
    rw [sub_mulVec, hdiag, sub_eq_zero]
  rw [mem_quatLeftSpectrum_iff]; simp only [isQuatLeftEigenpair_iff, hB]
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun ⟨x, hx0, hx⟩ ↦ ⟨Quaternion.vecToReal x, ?_, ?_⟩,
    fun ⟨v, hv0, hv⟩ ↦ ⟨(Quaternion.vecToRealLinearEquiv ℝ n).symm v, ?_, ?_⟩⟩
  · rwa [Ne, Quaternion.vecToReal_eq_zero_iff]
  · rw [← vecToReal_mulVec, hx, Quaternion.vecToReal_zero]
  · exact fun h ↦ hv0 (by
      rw [← Quaternion.vecToReal_vecToRealLinearEquiv_symm v, h, Quaternion.vecToReal_zero])
  · exact Quaternion.vecToReal_injective (by
      rw [vecToReal_mulVec, Quaternion.vecToReal_vecToRealLinearEquiv_symm, hv,
        Quaternion.vecToReal_zero])

/-- A quaternion $\mu \in \mathbb{H}$ lies in `A.quatLeftSpectrum` if and only if $A - \mu I_n$ is
not a unit in $M_n(\mathbb{H})$. -/
theorem mem_quatLeftSpectrum_iff_not_isUnit [DecidableEq n] {A : Matrix n n ℍ[ℝ]} {μ : ℍ[ℝ]} :
    μ ∈ A.quatLeftSpectrum ↔ ¬ IsUnit (A - Matrix.diagonal (fun _ ↦ μ)) := by
  rw [mem_quatLeftSpectrum_iff_det_quatToReal_eq_zero, ← isUnit_quatToReal_iff,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]

/-- Zero lies in `A.quatLeftSpectrum` if and only if $A$ is not a unit in $M_n(\mathbb{H})$. -/
theorem zero_mem_quatLeftSpectrum_iff [DecidableEq n] {A : Matrix n n ℍ[ℝ]} :
    (0 : ℍ[ℝ]) ∈ A.quatLeftSpectrum ↔ ¬ IsUnit A := by
  simpa using mem_quatLeftSpectrum_iff_not_isUnit (A := A) (μ := 0)

/-- Zero lies in `A.quatRightSpectrum` if and only if $A$ is not a unit in $M_n(\mathbb{H})$. -/
theorem zero_mem_quatRightSpectrum_iff [DecidableEq n] {A : Matrix n n ℍ[ℝ]} :
    (0 : ℍ[ℝ]) ∈ A.quatRightSpectrum ↔ ¬ IsUnit A := by
  rw [← zero_mem_quatLeftSpectrum_iff]
  simp [mem_quatRightSpectrum_iff, mem_quatLeftSpectrum_iff]

/-! ### Upper and lower triangular matrices -/

/-- Every left eigenvalue of an upper-triangular quaternionic matrix (`A.BlockTriangular id`) is a
diagonal entry of $A$. -/
theorem quatLeftSpectrum_subset_range_diag_of_upperTriangular [LinearOrder n]
    {A : Matrix n n ℍ[ℝ]} (hA : A.BlockTriangular id) :
    A.quatLeftSpectrum ⊆ Set.range A.diag := by
  classical
  rintro μ ⟨x, hx0, hx⟩
  let S : Finset n := Finset.univ.filter fun j ↦ x j ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx0
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let m : n := S.max' hS
  have hxm : x m ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hm_eq := congr_fun hx m
  rw [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hm_eq
  have hsum : ∑ j : n, A m j * x j = A m m * x m := by
    refine Finset.sum_eq_single m (fun j _ hjm ↦ ?_) (fun h ↦ (h (Finset.mem_univ m)).elim)
    rcases lt_or_gt_of_ne hjm with hlt | hgt
    · have hAmj : A m j = 0 := hA hlt; rw [hAmj, zero_mul]
    · have hxj : x j = 0 := by
        by_contra hxj
        exact not_le_of_gt hgt
          (Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩))
      rw [hxj, mul_zero]
  rw [hsum] at hm_eq; exact ⟨m, mul_right_cancel₀ hxm hm_eq⟩

/-- The left spectrum of an upper-triangular quaternionic matrix (`A.BlockTriangular id`) equals
the range of its diagonal. -/
theorem quatLeftSpectrum_eq_range_diag_of_upperTriangular [LinearOrder n]
    {A : Matrix n n ℍ[ℝ]} (hA : A.BlockTriangular id) :
    A.quatLeftSpectrum = Set.range A.diag := by
  refine Set.Subset.antisymm (quatLeftSpectrum_subset_range_diag_of_upperTriangular hA) ?_
  rintro _ ⟨i₀, rfl⟩
  rw [mem_quatLeftSpectrum_iff_det_quatToReal_eq_zero]
  set B := A - Matrix.diagonal (fun _ ↦ A.diag i₀)
  have hB_tri : B.quatToReal.BlockTriangular Prod.snd := fun p q hpq ↦ by
    have hBpq : B p.2 q.2 = 0 := by simp [B, hA hpq, diagonal_apply_ne _ hpq.ne']
    rw [quatToReal_apply_eq_leftMulMatrix, hBpq, map_zero]; rfl
  rw [hB_tri.det]
  refine Finset.prod_eq_zero (Finset.mem_image.mpr ⟨(0, i₀), Finset.mem_univ _, rfl⟩) ?_
  have hBii : B i₀ i₀ = 0 := by simp [B]
  have hblk0 : B.quatToReal.toSquareBlock Prod.snd i₀ = 0 :=
    Matrix.ext fun ⟨⟨a, i⟩, hi⟩ ⟨⟨b, j⟩, hj⟩ ↦ by
      dsimp [toSquareBlock] at hi hj ⊢; subst hi hj
      change B.quatToReal (a, j) (b, j) = 0
      rw [quatToReal_apply_eq_leftMulMatrix, hBii, map_zero]; rfl
  have : Nonempty {p : Fin 4 × n // p.2 = i₀} := ⟨⟨(0, i₀), rfl⟩⟩
  rw [hblk0, Matrix.det_zero]

/-- Every left eigenvalue of a lower-triangular quaternionic matrix
(`A.BlockTriangular OrderDual.toDual`) is a diagonal entry of $A$. -/
theorem quatLeftSpectrum_subset_range_diag_of_lowerTriangular [LinearOrder n]
    {A : Matrix n n ℍ[ℝ]} (hA : A.BlockTriangular OrderDual.toDual) :
    A.quatLeftSpectrum ⊆ Set.range A.diag := by
  let A' : Matrix nᵒᵈ nᵒᵈ ℍ[ℝ] := Matrix.reindex OrderDual.toDual OrderDual.toDual A
  have hsub := quatLeftSpectrum_subset_range_diag_of_upperTriangular (A := A') fun _ _ h ↦ hA h
  rw [quatLeftSpectrum_reindex] at hsub
  exact hsub.trans fun _ ⟨i, hi⟩ ↦ ⟨OrderDual.ofDual i, hi⟩

/-- The left spectrum of a lower-triangular quaternionic matrix
(`A.BlockTriangular OrderDual.toDual`) equals the range of its diagonal. -/
theorem quatLeftSpectrum_eq_range_diag_of_lowerTriangular [LinearOrder n]
    {A : Matrix n n ℍ[ℝ]} (hA : A.BlockTriangular OrderDual.toDual) :
    A.quatLeftSpectrum = Set.range A.diag := by
  let A' : Matrix nᵒᵈ nᵒᵈ ℍ[ℝ] := Matrix.reindex OrderDual.toDual OrderDual.toDual A
  have heq := quatLeftSpectrum_eq_range_diag_of_upperTriangular (A := A') fun _ _ h ↦ hA h
  rw [quatLeftSpectrum_reindex] at heq
  rw [heq]; ext μ; simp only [Set.mem_range]; exact OrderDual.toDual.surjective.exists

/-! ### Spectral-norm bound and compactness -/

private theorem norm_toLp_quat_smul (μ : ℍ[ℝ]) (x : n → ℍ[ℝ]) :
    ‖WithLp.toLp 2 (μ • x)‖ = ‖μ‖ * ‖WithLp.toLp 2 x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [norm_mul, mul_pow]

/-- Every left eigenvalue $\mu \in \sigma_{\mathrm{L}}(A)$ satisfies
$\|\mu\| \le \|A\|_2$ (`Matrix.quatSpectralNorm`). -/
theorem norm_le_quatSpectralNorm_of_mem_quatLeftSpectrum {A : Matrix n n ℍ[ℝ]} {μ : ℍ[ℝ]}
    (hμ : μ ∈ A.quatLeftSpectrum) : ‖μ‖ ≤ A.quatSpectralNorm := by
  obtain ⟨x, hx0, hx⟩ := hμ
  have hpos : 0 < ‖WithLp.toLp 2 x‖ := norm_pos_iff.mpr fun h ↦ hx0 (WithLp.toLp_injective 2 h)
  have hle := Matrix.norm_mulVec_le_quatSpectralNorm A x
  rw [hx, norm_toLp_quat_smul] at hle; exact le_of_mul_le_mul_right hle hpos

private theorem continuous_quatToReal {m p : Type*} :
    Continuous (quatToReal (R := ℝ) (m := m) (n := p)) := by
  let f : ℍ[ℝ] →ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun q ↦ ![q.re, q.imI, q.imJ, q.imK]
      map_add' := fun a b ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun r a ↦ by ext i; fin_cases i <;> rfl }
  have ht : Continuous f := f.continuous_of_finiteDimensional
  have h0 : Continuous fun q : ℍ[ℝ] ↦ q.re := (continuous_apply 0).comp ht
  have h1 : Continuous fun q : ℍ[ℝ] ↦ q.imI := (continuous_apply 1).comp ht
  have h2 : Continuous fun q : ℍ[ℝ] ↦ q.imJ := (continuous_apply 2).comp ht
  have h3 : Continuous fun q : ℍ[ℝ] ↦ q.imK := (continuous_apply 3).comp ht
  refine continuous_matrix fun ⟨a, i⟩ ⟨b, j⟩ ↦ ?_
  have he : Continuous fun Q : Matrix m p ℍ[ℝ] ↦ Q i j := continuous_apply_apply i j
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      quatToReal_apply_zero_zero, quatToReal_apply_zero_one, quatToReal_apply_zero_two,
      quatToReal_apply_zero_three, quatToReal_apply_one_zero, quatToReal_apply_one_one,
      quatToReal_apply_one_two, quatToReal_apply_one_three, quatToReal_apply_two_zero,
      quatToReal_apply_two_one, quatToReal_apply_two_two, quatToReal_apply_two_three,
      quatToReal_apply_three_zero, quatToReal_apply_three_one, quatToReal_apply_three_two,
      quatToReal_apply_three_three]
  all_goals first
    | exact h0.comp he | exact h1.comp he | exact h2.comp he | exact h3.comp he
    | exact (h1.comp he).neg | exact (h2.comp he).neg | exact (h3.comp he).neg

/-- The quaternionic left spectrum `A.quatLeftSpectrum` is closed in $\mathbb{H}$. -/
theorem isClosed_quatLeftSpectrum (A : Matrix n n ℍ[ℝ]) : IsClosed A.quatLeftSpectrum := by
  classical
  have hcont : Continuous fun μ : ℍ[ℝ] ↦ (A - Matrix.diagonal (fun _ ↦ μ)).quatToReal.det :=
    Continuous.matrix_det (continuous_quatToReal.comp (continuous_const.sub (continuous_matrix
      fun i j ↦ by
        by_cases hij : i = j
        · subst hij; exact continuous_id.congr fun μ ↦ (diagonal_apply_eq (fun _ : n ↦ μ) i).symm
        · simpa [diagonal_apply_ne _ hij] using continuous_const)))
  have hset : A.quatLeftSpectrum =
      (fun μ : ℍ[ℝ] ↦ (A - Matrix.diagonal (fun _ ↦ μ)).quatToReal.det) ⁻¹' {0} := by
    ext μ; exact mem_quatLeftSpectrum_iff_det_quatToReal_eq_zero
  rw [hset]; exact isClosed_singleton.preimage hcont

/-- The quaternionic left spectrum `A.quatLeftSpectrum` is compact in $\mathbb{H}$. -/
theorem isCompact_quatLeftSpectrum (A : Matrix n n ℍ[ℝ]) : IsCompact A.quatLeftSpectrum :=
  (isCompact_closedBall (0 : ℍ[ℝ]) A.quatSpectralNorm).of_isClosed_subset
    A.isClosed_quatLeftSpectrum fun μ hμ ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_le_quatSpectralNorm_of_mem_quatLeftSpectrum hμ

end RealQuatAlgebraic

/-! ### Sharpness witness for non-real quaternionic similarity -/

/-- Unlike similarity by invertible real matrices (`Matrix.quatLeftSpectrum_conj_real_units`),
similarity by a general invertible quaternionic matrix $S \in (M_2(\mathbb{H}))^{\times}$ can
change `Matrix.quatLeftSpectrum`: taking $A = \mathrm{diag}(\mathbf{i}, 0)$ and
$S = \mathrm{diag}(\mathbf{j}, 1)$ maps $\sigma_{\mathrm{L}}(A) = \{\mathbf{i}, 0\}$ to
$\sigma_{\mathrm{L}}(S^{-1} A S) = \{-\mathbf{i}, 0\}$. -/
theorem exists_quatLeftSpectrum_conj_units_ne :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (S : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ),
      ((S⁻¹ : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ).1 * A * S.1).quatLeftSpectrum ≠
        A.quatLeftSpectrum := by
  let qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩; let qj : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
  let A : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.diagonal ![qi, 0]
  have hm₁ : qj * (-qj) = 1 := by ext <;> norm_num [qj]
  have hm₂ : (-qj) * qj = 1 := by ext <;> norm_num [qj]
  let S : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ :=
    ⟨Matrix.diagonal ![qj, 1], Matrix.diagonal ![-qj, 1], by
      rw [diagonal_mul_diagonal]; exact Matrix.ext fun i j ↦ by
        by_cases hij : i = j
        · subst hij; fin_cases i <;> simp [hm₁, Matrix.one_apply_eq]
        · simp [hij, Matrix.one_apply_ne hij], by
      rw [diagonal_mul_diagonal]; exact Matrix.ext fun i j ↦ by
        by_cases hij : i = j
        · subst hij; fin_cases i <;> simp [hm₂, Matrix.one_apply_eq]
        · simp [hij, Matrix.one_apply_ne hij]⟩
  refine ⟨A, S, fun h ↦ ?_⟩
  have hconj : (S⁻¹ : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ).1 * A * S.1 = Matrix.diagonal ![-qi, 0] := by
    change Matrix.diagonal ![-qj, 1] * Matrix.diagonal ![qi, 0] * Matrix.diagonal ![qj, 1] = _
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; funext i; fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]; ext <;> norm_num [qi, qj]
    · simp
  have hmem : qi ∈ A.quatLeftSpectrum := by rw [quatLeftSpectrum_diagonal]; exact ⟨0, rfl⟩
  rw [← h, hconj, quatLeftSpectrum_diagonal] at hmem
  rcases hmem with ⟨i, hi⟩
  fin_cases i <;> (have hre := congr_arg QuaternionAlgebra.imI hi; norm_num [qi] at hre)

end Matrix
