module

public import PaperLib.Analysis.HarmonicAnalysis.QuaternionicHarmonic.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.LinearAlgebra.SymplecticGroup

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Complex Adjoint Representation and Wirtinger Differential Calculus on $\mathbb{H}^n$

Complex-adjoint matrix embedding $\tau$, symplectic group characterization, right complex
coordinates $z_A^{A'}$, complex Wirtinger differential operators $\nabla_A^{A'}$, Euler and
symplectic differential operators $R^{A'}$ and $\mathfrak{D}$, and formal polynomial Wirtinger
calculus on $\mathbb{H}^n = \mathrm{PiLp}\;2\;(\mathrm{Fin}\;n \to \mathbb{H})$
(Wang 2010, *J. Geom. Phys.* 60; Wang 2019, *Linear Algebra Appl.* 562;
Ahrens–Cowling–Martini–Müller 2020, *Math. Z.* 294).

## Main declarations

* `PaperLib.Quaternion.quatMatrixUpper`, `PaperLib.Quaternion.quatMatrixLower`,
  `PaperLib.Quaternion.quatMatrixToComplex`,
  `PaperLib.Quaternion.quatSympJ`, `PaperLib.Quaternion.mem_unitary_iff_quatMatrixToComplex`,
    `PaperLib.Quaternion.quatToComplexMatrix`,
  `PaperLib.Quaternion.mem_unitary_iff_quatToComplexMatrix`.
* `PaperLib.Quaternion.quatRealBasis`, `PaperLib.Quaternion.quatComplexCoord`,
  `PaperLib.Quaternion.quatWirtinger`,
  `PaperLib.Quaternion.quatWirtinger_comp`, `PaperLib.Quaternion.quatWirtinger_comm`,
    `PaperLib.Quaternion.quatWirtinger_quatComplexCoord`,
  `PaperLib.Quaternion.laplacian_eq_four_sum_quatWirtinger`,
  `PaperLib.Quaternion.quatEuler`, `PaperLib.Quaternion.quatSympD`.
* `PaperLib.Quaternion.quatPolyWirtinger`, `PaperLib.Quaternion.quatPolyEuler`,
  `PaperLib.Quaternion.quatPolySympD`,
    `PaperLib.Quaternion.quatPolyLaplacian`, `PaperLib.Quaternion.quatPolyNormSq`,
  `PaperLib.Quaternion.quatPolyEval`,
  `PaperLib.Quaternion.contDiff_quatPolyEval`, `PaperLib.Quaternion.quatWirtinger_quatPolyEval`.
-/

public section

open Filter Function InnerProductSpace Laplacian MeasureTheory Metric MulOpposite Set
open scoped ContDiff Matrix Quaternion RealInnerProductSpace RightActions

namespace PaperLib.Quaternion

open _root_.Quaternion

/-! ### 1. Matrix Complexification `τ` and Symplectic Characterization -/

section MatrixComplexification

private lemma quat_re_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ[ℝ]) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := map_sum (QuaternionAlgebra.reₗ (-1) 0 (-1)) f s

private lemma quat_imI_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ[ℝ]) :
    (∑ i ∈ s, f i).imI = ∑ i ∈ s, (f i).imI := map_sum (QuaternionAlgebra.imIₗ (-1) 0 (-1)) f s

private lemma quat_imJ_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ[ℝ]) :
    (∑ i ∈ s, f i).imJ = ∑ i ∈ s, (f i).imJ := map_sum (QuaternionAlgebra.imJₗ (-1) 0 (-1)) f s

private lemma quat_imK_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ[ℝ]) :
    (∑ i ∈ s, f i).imK = ∑ i ∈ s, (f i).imK := map_sum (QuaternionAlgebra.imKₗ (-1) 0 (-1)) f s

/-- Upper complex block $A \in M_{p \times m}(\mathbb{C})$ of $M \in M_{p \times m}(\mathbb{H})$
with $A_{ij} = \mathrm{Re}(M_{ij}) + \mathrm{Im}_{\mathbf{i}}(M_{ij})\,\mathbf{i}$. -/
def quatMatrixUpper {p m : Type*} (M : Matrix p m ℍ[ℝ]) : Matrix p m ℂ :=
  Matrix.of fun i j ↦ ⟨(M i j).re, (M i j).imI⟩

theorem quatMatrixUpper_def {p m : Type*} (M : Matrix p m ℍ[ℝ]) :
    quatMatrixUpper M = Matrix.of fun i j ↦ ⟨(M i j).re, (M i j).imI⟩ := (rfl)

@[simp, grind =] theorem quatMatrixUpper_apply {p m : Type*} (M : Matrix p m ℍ[ℝ])
    (i : p) (j : m) : quatMatrixUpper M i j = ⟨(M i j).re, (M i j).imI⟩ := (rfl)

/-- Lower complex block $B \in M_{p \times m}(\mathbb{C})$ of $M \in M_{p \times m}(\mathbb{H})$
with $B_{ij} = \mathrm{Im}_{\mathbf{j}}(M_{ij}) - \mathrm{Im}_{\mathbf{k}}(M_{ij})\,\mathbf{i}$. -/
def quatMatrixLower {p m : Type*} (M : Matrix p m ℍ[ℝ]) : Matrix p m ℂ :=
  Matrix.of fun i j ↦ ⟨(M i j).imJ, -(M i j).imK⟩

theorem quatMatrixLower_def {p m : Type*} (M : Matrix p m ℍ[ℝ]) :
    quatMatrixLower M = Matrix.of fun i j ↦ ⟨(M i j).imJ, -(M i j).imK⟩ := (rfl)

@[simp, grind =] theorem quatMatrixLower_apply {p m : Type*} (M : Matrix p m ℍ[ℝ])
    (i : p) (j : m) : quatMatrixLower M i j = ⟨(M i j).imJ, -(M i j).imK⟩ := (rfl)

/-- Decomposition of every quaternionic matrix entry as `M i j = (A i j : ℍ[ℝ]) + j * B i j`. -/
theorem quatMatrix_apply_eq_upper_add_j_mul_lower {p m : Type*} (M : Matrix p m ℍ[ℝ])
    (i : p) (j : m) : M i j = (quatMatrixUpper M i j : ℍ[ℝ]) +
      (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) * (quatMatrixLower M i j : ℍ[ℝ]) := by ext <;> simp

/-- Complexification embedding
$\tau(A + \mathbf{j} B) = \begin{pmatrix} A & -\overline{B} \\ B & \overline{A} \end{pmatrix}$
from $M_{p \times m}(\mathbb{H})$ into $M_{(p \oplus p) \times (m \oplus m)}(\mathbb{C})$. -/
def quatMatrixToComplex {p m : Type*} (M : Matrix p m ℍ[ℝ]) : Matrix (p ⊕ p) (m ⊕ m) ℂ :=
  Matrix.fromBlocks (quatMatrixUpper M) (-((quatMatrixLower M).map star))
    (quatMatrixLower M) ((quatMatrixUpper M).map star)

theorem quatMatrixToComplex_def {p m : Type*} (M : Matrix p m ℍ[ℝ]) :
    quatMatrixToComplex M = Matrix.fromBlocks (quatMatrixUpper M)
      (-((quatMatrixLower M).map star)) (quatMatrixLower M) ((quatMatrixUpper M).map star) := (rfl)

@[simp, grind =] theorem quatMatrixToComplex_apply_inl_inl {p m : Type*} (M : Matrix p m ℍ[ℝ])
    (i : p) (j : m) :
    quatMatrixToComplex M (Sum.inl i) (Sum.inl j) = ⟨(M i j).re, (M i j).imI⟩ := (rfl)

@[simp, grind =] theorem quatMatrixToComplex_apply_inl_inr {p m : Type*} (M : Matrix p m ℍ[ℝ])
    (i : p) (j : m) :
    quatMatrixToComplex M (Sum.inl i) (Sum.inr j) = ⟨-(M i j).imJ, -(M i j).imK⟩ := by
  simp [quatMatrixToComplex_def, Complex.ext_iff]

@[simp, grind =] theorem quatMatrixToComplex_apply_inr_inl {p m : Type*} (M : Matrix p m ℍ[ℝ])
    (i : p) (j : m) :
    quatMatrixToComplex M (Sum.inr i) (Sum.inl j) = ⟨(M i j).imJ, -(M i j).imK⟩ := (rfl)

@[simp, grind =] theorem quatMatrixToComplex_apply_inr_inr {p m : Type*} (M : Matrix p m ℍ[ℝ])
    (i : p) (j : m) :
    quatMatrixToComplex M (Sum.inr i) (Sum.inr j) = ⟨(M i j).re, -(M i j).imI⟩ := by
  simp [quatMatrixToComplex_def, Complex.ext_iff]

@[simp, grind =] theorem quatMatrixToComplex_zero {p m : Type*} :
    quatMatrixToComplex (0 : Matrix p m ℍ[ℝ]) = 0 := by
  ext (i | i) (j | j) <;> simp [Complex.ext_iff]

@[simp, grind =] theorem quatMatrixToComplex_one {p : Type*} [DecidableEq p] :
    quatMatrixToComplex (1 : Matrix p p ℍ[ℝ]) = 1 := by
  ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp [Matrix.one_apply, hij, Complex.ext_iff]

@[simp, grind =] theorem quatMatrixToComplex_add {p m : Type*} (M N : Matrix p m ℍ[ℝ]) :
    quatMatrixToComplex (M + N) = quatMatrixToComplex M + quatMatrixToComplex N := by
  ext (i | i) (j | j) <;> refine Complex.ext ?_ ?_ <;> simp <;> ring

@[simp, grind =] theorem quatMatrixToComplex_sub {p m : Type*} (M N : Matrix p m ℍ[ℝ]) :
    quatMatrixToComplex (M - N) = quatMatrixToComplex M - quatMatrixToComplex N := by
  ext (i | i) (j | j) <;> refine Complex.ext ?_ ?_ <;> simp <;> ring

@[simp, grind =] theorem quatMatrixToComplex_neg {p m : Type*} (M : Matrix p m ℍ[ℝ]) :
    quatMatrixToComplex (-M) = -quatMatrixToComplex M := by
  ext (i | i) (j | j) <;> simp [Complex.ext_iff]

@[simp, grind =] theorem quatMatrixToComplex_smul_real {p m : Type*} (r : ℝ)
    (M : Matrix p m ℍ[ℝ]) : quatMatrixToComplex (r • M) = r • quatMatrixToComplex M := by
  ext (i | i) (j | j) <;> simp [Complex.ext_iff]

/-- Multiplicativity of the complexification embedding $\tau$: $\tau(M N) = \tau(M)\,\tau(N)$. -/
@[simp, grind =] theorem quatMatrixToComplex_mul {p m k : Type*} [Fintype m]
    (M : Matrix p m ℍ[ℝ]) (N : Matrix m k ℍ[ℝ]) :
    quatMatrixToComplex (M * N) = quatMatrixToComplex M * quatMatrixToComplex N := by
  ext (i | i) (j | j) <;> refine Complex.ext ?_ ?_ <;>
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, quatMatrixToComplex_apply_inl_inl,
      quatMatrixToComplex_apply_inl_inr, quatMatrixToComplex_apply_inr_inl,
      quatMatrixToComplex_apply_inr_inr, quat_re_sum, quat_imI_sum, quat_imJ_sum, quat_imK_sum,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.re_sum, Complex.im_sum] <;>
    refine Finset.sum_congr rfl fun s _ ↦ ?_ <;> ring

/-- Conjugate-transpose compatibility: $\tau(M^*) = \tau(M)^*$. -/
@[simp, grind =] theorem quatMatrixToComplex_conjTranspose {p m : Type*} (M : Matrix p m ℍ[ℝ]) :
    quatMatrixToComplex Mᴴ = (quatMatrixToComplex M)ᴴ := by
  ext (i | i) (j | j) <;> simp [Matrix.conjTranspose_apply, Complex.ext_iff]

/-- Injectivity of `PaperLib.Quaternion.quatMatrixToComplex`. -/
theorem quatMatrixToComplex_injective {p m : Type*} :
    Function.Injective (quatMatrixToComplex (p := p) (m := m)) := by
  intro M N h; ext i j
  · exact congrArg Complex.re (congrFun₂ h (Sum.inl i) (Sum.inl j))
  · exact congrArg Complex.im (congrFun₂ h (Sum.inl i) (Sum.inl j))
  · exact congrArg Complex.re (congrFun₂ h (Sum.inr i) (Sum.inl j))
  · simpa [Complex.ext_iff] using congrArg Complex.im (congrFun₂ h (Sum.inr i) (Sum.inl j))

@[simp, grind =] theorem quatMatrixToComplex_inj {p m : Type*} {M N : Matrix p m ℍ[ℝ]} :
    quatMatrixToComplex M = quatMatrixToComplex N ↔ M = N := quatMatrixToComplex_injective.eq_iff

@[simp, grind =] theorem quatMatrixToComplex_eq_zero_iff {p m : Type*} {M : Matrix p m ℍ[ℝ]} :
    quatMatrixToComplex M = 0 ↔ M = 0 := by
  rw [← quatMatrixToComplex_zero, quatMatrixToComplex_inj]

@[simp, grind =] theorem quatMatrixToComplex_eq_one_iff {p : Type*} [DecidableEq p]
    {M : Matrix p p ℍ[ℝ]} :
    quatMatrixToComplex M = 1 ↔ M = 1 := by rw [← quatMatrixToComplex_one, quatMatrixToComplex_inj]

/-- Standard symplectic matrix $J_p = \begin{pmatrix} 0 & I_p \\ -I_p & 0 \end{pmatrix}$ on
$p \oplus p$ over $\mathbb{C}$ (equal to `-Matrix.J p ℂ`). -/
def quatSympJ (p : Type*) [DecidableEq p] : Matrix (p ⊕ p) (p ⊕ p) ℂ :=
  Matrix.fromBlocks 0 1 (-1) 0

theorem quatSympJ_def (p : Type*) [DecidableEq p] :
    quatSympJ p = Matrix.fromBlocks 0 1 (-1) 0 := (rfl)

theorem quatSympJ_eq_neg_J (p : Type*) [DecidableEq p] : quatSympJ p = -Matrix.J p ℂ := by
  rw [quatSympJ_def, Matrix.J, Matrix.fromBlocks_neg, neg_zero, neg_neg]

@[simp, grind =] theorem quatSympJ_apply_inl_inl {p : Type*} [DecidableEq p] (i j : p) :
    quatSympJ p (Sum.inl i) (Sum.inl j) = 0 := (rfl)

@[simp, grind =] theorem quatSympJ_apply_inl_inr {p : Type*} [DecidableEq p] (i j : p) :
    quatSympJ p (Sum.inl i) (Sum.inr j) = if i = j then 1 else 0 := (rfl)

@[simp, grind =] theorem quatSympJ_apply_inr_inl {p : Type*} [DecidableEq p] (i j : p) :
    quatSympJ p (Sum.inr i) (Sum.inl j) = if i = j then -1 else 0 := by
  rw [quatSympJ_def, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.one_apply]
  split_ifs <;> simp

@[simp, grind =] theorem quatSympJ_apply_inr_inr {p : Type*} [DecidableEq p] (i j : p) :
    quatSympJ p (Sum.inr i) (Sum.inr j) = 0 := (rfl)

@[simp, grind =] theorem quatSympJ_transpose (p : Type*) [DecidableEq p] :
    (quatSympJ p)ᵀ = -quatSympJ p := by
  rw [quatSympJ_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]; simp

@[simp, grind =] theorem quatSympJ_conjTranspose (p : Type*) [DecidableEq p] :
    (quatSympJ p)ᴴ = -quatSympJ p := by
  rw [quatSympJ_def, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_neg]; simp

@[simp, grind =] theorem quatSympJ_mul_self (p : Type*) [DecidableEq p] [Fintype p] :
    quatSympJ p * quatSympJ p = -1 := by
  rw [quatSympJ_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_neg, Matrix.neg_mul, Matrix.one_mul,
    add_zero, zero_add]
  rw [← neg_zero, ← Matrix.fromBlocks_neg, neg_zero, ← Matrix.fromBlocks_one]

/-- Rectangular symplectic transposition: $\tau(M^*) = J_m\,\tau(M)^{\mathsf{T}}\,(-J_p)$. -/
theorem quatMatrixToComplex_conjTranspose_eq {p m : Type*}
    [DecidableEq p] [DecidableEq m] [Fintype p] [Fintype m] (M : Matrix p m ℍ[ℝ]) :
    quatMatrixToComplex Mᴴ = quatSympJ m * (quatMatrixToComplex M)ᵀ * (-quatSympJ p) := by
  rw [quatMatrixToComplex_conjTranspose, quatMatrixToComplex_def, quatSympJ_def, quatSympJ_def,
    Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one,
    Matrix.neg_mul, Matrix.mul_neg, neg_zero, add_zero, zero_add, neg_neg, Complex.star_def]
  congr 1 <;> ext i j <;> simp

/-- Symplectic characterization of $\mathrm{Sp}(p)$:
$M \in \mathrm{Sp}(p) \iff \tau(M)\,J_p\,\tau(M)^{\mathsf{T}} = J_p$. -/
theorem mem_unitary_iff_quatMatrixToComplex {p : Type*} [Fintype p] [DecidableEq p]
    (M : Matrix p p ℍ[ℝ]) :
    M ∈ unitary (Matrix p p ℍ[ℝ]) ↔
      quatMatrixToComplex M * quatSympJ p * (quatMatrixToComplex M)ᵀ = quatSympJ p := by
  refine ⟨fun hM ↦ ?_, fun hsymp ↦ ?_⟩
  · have h1 := congrArg quatMatrixToComplex (by simpa [Matrix.star_eq_conjTranspose] using hM.2)
    rw [quatMatrixToComplex_mul, quatMatrixToComplex_one,
      quatMatrixToComplex_conjTranspose_eq] at h1
    calc quatMatrixToComplex M * quatSympJ p * (quatMatrixToComplex M)ᵀ
        = (quatMatrixToComplex M * (quatSympJ p * (quatMatrixToComplex M)ᵀ *
            (-quatSympJ p))) * quatSympJ p := by
          simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, quatSympJ_mul_self,
            neg_neg, Matrix.mul_one]
      _ = quatSympJ p := by rw [h1, Matrix.one_mul]
  · have h1 : quatMatrixToComplex M * quatMatrixToComplex Mᴴ = 1 := by
      rw [quatMatrixToComplex_conjTranspose_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        hsymp, Matrix.mul_neg, quatSympJ_mul_self, neg_neg]
    have hcomm := mul_eq_one_comm.mp h1
    refine ⟨?_, ?_⟩
    · simpa [Matrix.star_eq_conjTranspose] using quatMatrixToComplex_injective
        (by rw [quatMatrixToComplex_mul, hcomm, quatMatrixToComplex_one])
    · simpa [Matrix.star_eq_conjTranspose] using quatMatrixToComplex_injective
        (by rw [quatMatrixToComplex_mul, h1, quatMatrixToComplex_one])

theorem quatMatrixToComplex_mem_symplecticGroup {p : Type*} [Fintype p] [DecidableEq p]
    {M : Matrix p p ℍ[ℝ]} (hM : M ∈ unitary (Matrix p p ℍ[ℝ])) :
    quatMatrixToComplex M ∈ Matrix.symplecticGroup p ℂ := by
  rw [SymplecticGroup.mem_iff]
  have h := (mem_unitary_iff_quatMatrixToComplex M).mp hM
  rw [quatSympJ_eq_neg_J] at h; simpa [Matrix.mul_neg, Matrix.neg_mul, neg_inj] using h

/-- The $2 \times 2$ complex matrix representation of a quaternion $q \in \mathbb{H}$. -/
def quatToComplexMatrix (q : ℍ[ℝ]) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => ⟨q.re, q.imI⟩   | ⟨0, _⟩, ⟨1, _⟩ => ⟨-q.imJ, -q.imK⟩
    | ⟨1, _⟩, ⟨0, _⟩ => ⟨q.imJ, -q.imK⟩ | ⟨1, _⟩, ⟨1, _⟩ => ⟨q.re, -q.imI⟩

theorem quatToComplexMatrix_def (q : ℍ[ℝ]) :
    quatToComplexMatrix q = Matrix.of fun i j ↦ match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => ⟨q.re, q.imI⟩   | ⟨0, _⟩, ⟨1, _⟩ => ⟨-q.imJ, -q.imK⟩
      | ⟨1, _⟩, ⟨0, _⟩ => ⟨q.imJ, -q.imK⟩ | ⟨1, _⟩, ⟨1, _⟩ => ⟨q.re, -q.imI⟩ := (rfl)

@[simp, grind =] theorem quatToComplexMatrix_apply_zero_zero (q : ℍ[ℝ]) :
    quatToComplexMatrix q 0 0 = ⟨q.re, q.imI⟩ := (rfl)

@[simp, grind =] theorem quatToComplexMatrix_apply_zero_one (q : ℍ[ℝ]) :
    quatToComplexMatrix q 0 1 = ⟨-q.imJ, -q.imK⟩ := (rfl)

@[simp, grind =] theorem quatToComplexMatrix_apply_one_zero (q : ℍ[ℝ]) :
    quatToComplexMatrix q 1 0 = ⟨q.imJ, -q.imK⟩ := (rfl)

@[simp, grind =] theorem quatToComplexMatrix_apply_one_one (q : ℍ[ℝ]) :
    quatToComplexMatrix q 1 1 = ⟨q.re, -q.imI⟩ := (rfl)

@[simp, grind =] theorem quatToComplexMatrix_zero : quatToComplexMatrix (0 : ℍ[ℝ]) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff]

@[simp, grind =] theorem quatToComplexMatrix_one : quatToComplexMatrix (1 : ℍ[ℝ]) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff]

@[simp, grind =] theorem quatToComplexMatrix_add (p q : ℍ[ℝ]) :
    quatToComplexMatrix (p + q) = quatToComplexMatrix p + quatToComplexMatrix q := by
  ext i j; fin_cases i <;> fin_cases j <;> refine Complex.ext ?_ ?_ <;> simp <;> ring

@[simp, grind =] theorem quatToComplexMatrix_sub (p q : ℍ[ℝ]) :
    quatToComplexMatrix (p - q) = quatToComplexMatrix p - quatToComplexMatrix q := by
  ext i j; fin_cases i <;> fin_cases j <;> refine Complex.ext ?_ ?_ <;> simp <;> ring

@[simp, grind =] theorem quatToComplexMatrix_neg (q : ℍ[ℝ]) :
    quatToComplexMatrix (-q) = -quatToComplexMatrix q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff]

@[simp, grind =] theorem quatToComplexMatrix_smul_real (r : ℝ) (q : ℍ[ℝ]) :
    quatToComplexMatrix (r • q) = r • quatToComplexMatrix q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff]

@[simp, grind =] theorem quatToComplexMatrix_mul (p q : ℍ[ℝ]) :
    quatToComplexMatrix (p * q) = quatToComplexMatrix p * quatToComplexMatrix q := by
  ext i j; fin_cases i <;> fin_cases j <;> refine Complex.ext ?_ ?_ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

@[simp, grind =] theorem quatToComplexMatrix_star (q : ℍ[ℝ]) :
    quatToComplexMatrix (star q) = (quatToComplexMatrix q)ᴴ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, Complex.ext_iff]

theorem quatToComplexMatrix_injective : Function.Injective quatToComplexMatrix := by
  intro p q h; ext
  · exact congrArg Complex.re (congrFun₂ h 0 0)
  · exact congrArg Complex.im (congrFun₂ h 0 0)
  · exact congrArg Complex.re (congrFun₂ h 1 0)
  · simpa using congrArg Complex.im (congrFun₂ h 1 0)

@[simp, grind =] theorem quatToComplexMatrix_inj {p q : ℍ[ℝ]} :
    quatToComplexMatrix p = quatToComplexMatrix q ↔ p = q := quatToComplexMatrix_injective.eq_iff

theorem mem_unitary_iff_quatToComplexMatrix (q : ℍ[ℝ]) :
    q ∈ unitary ℍ[ℝ] ↔ quatToComplexMatrix q ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
  simp only [Unitary.mem_iff, Matrix.star_eq_conjTranspose, ← quatToComplexMatrix_star,
    ← quatToComplexMatrix_mul, ← quatToComplexMatrix_one, quatToComplexMatrix_injective.eq_iff]

end MatrixComplexification

/-! ### 2. Right Complex Coordinates `z_A^{A'}` and Wirtinger Calculus `∇_A^{A'}` -/

section WirtingerCalculus

private lemma fin2_eq (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

/-- Standard real orthonormal basis of `PiLp 2 (fun _ : Fin n ↦ ℍ[ℝ])` indexed by
`Fin 4 × Fin n`. -/
noncomputable def quatRealBasis (n : ℕ) :
    OrthonormalBasis (Fin 4 × Fin n) ℝ (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :=
  (EuclideanSpace.basisFun (Fin 4 × Fin n) ℝ).map (vecToRealIsometry n).symm

theorem quatRealBasis_def (n : ℕ) : quatRealBasis n =
    (EuclideanSpace.basisFun (Fin 4 × Fin n) ℝ).map (vecToRealIsometry n).symm := (rfl)

@[simp, grind =] theorem quatRealBasis_apply (n : ℕ) (k : Fin 4) (i : Fin n) :
    quatRealBasis n (k, i) =
      WithLp.toLp 2 (Pi.single i (Quaternion.orthonormalBasisOneIJK k)) := by
  rw [quatRealBasis_def, OrthonormalBasis.map_apply, vecToRealIsometry_symm_apply]
  refine PiLp.ext fun j ↦ ?_
  rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp, vecToRealLinearEquiv_symm_apply]
  simp only [EuclideanSpace.basisFun_apply, PiLp.ofLp_single]
  by_cases hji : j = i
  · subst hji; fin_cases k <;> ext <;> simp [Quaternion.coe_orthonormalBasisOneIJK]
  · ext <;> simp [hji]

theorem inner_quatRealBasis {n : ℕ} (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ])
    (k : Fin 4) (i : Fin n) :
    inner ℝ q (quatRealBasis n (k, i)) = match k with
      | ⟨0, _⟩ => (q i).re | ⟨1, _⟩ => (q i).imI | ⟨2, _⟩ => (q i).imJ | ⟨3, _⟩ => (q i).imK := by
  rw [quatRealBasis_apply, PiLp.inner_apply]
  have hsingle (j : Fin n) (hj : j ≠ i) : inner ℝ (q j) (Pi.single
      (M := fun _ : Fin n ↦ ℍ[ℝ]) i (Quaternion.orthonormalBasisOneIJK k) j) = 0 := by simp [hj]
  rw [Finset.sum_eq_single i (fun j _ hj ↦ hsingle j hj) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  fin_cases k <;> simp [Quaternion.inner_def, Quaternion.coe_orthonormalBasisOneIJK]

/-- Right complex coordinates `z_A^{A'}` on `PiLp 2 (fun _ : Fin n ↦ ℍ[ℝ])`, bundled as a
continuous `ℝ`-linear map `(PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) →L[ℝ] ((Fin n ⊕ Fin n) × Fin 2 → ℂ)`. -/
noncomputable def quatComplexCoord (n : ℕ) :
    (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) →L[ℝ] ((Fin n ⊕ Fin n) × Fin 2 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q p ↦ match p with
        | (Sum.inl i, ⟨0, _⟩) => ⟨(q i).re, (q i).imI⟩
        | (Sum.inl i, ⟨1, _⟩) => ⟨-(q i).imJ, -(q i).imK⟩
        | (Sum.inr i, ⟨0, _⟩) => ⟨(q i).imJ, -(q i).imK⟩
        | (Sum.inr i, ⟨1, _⟩) => ⟨(q i).re, -(q i).imI⟩
      map_add' := fun x y ↦ by
        ext ⟨(i | i), k⟩ <;> rcases fin2_eq k with rfl | rfl <;>
          refine Complex.ext ?_ ?_ <;> simp <;> ring
      map_smul' := fun r x ↦ by
        ext ⟨(i | i), k⟩ <;> rcases fin2_eq k with rfl | rfl <;> simp [Complex.ext_iff] }

theorem quatComplexCoord_def (n : ℕ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatComplexCoord n q = fun p ↦ match p with
      | (Sum.inl i, ⟨0, _⟩) => ⟨(q i).re, (q i).imI⟩
      | (Sum.inl i, ⟨1, _⟩) => ⟨-(q i).imJ, -(q i).imK⟩
      | (Sum.inr i, ⟨0, _⟩) => ⟨(q i).imJ, -(q i).imK⟩
      | (Sum.inr i, ⟨1, _⟩) => ⟨(q i).re, -(q i).imI⟩ := (rfl)

@[simp, grind =] theorem quatComplexCoord_apply_inl_zero {n : ℕ}
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) (i : Fin n) :
    quatComplexCoord n q (Sum.inl i, 0) = ⟨(q i).re, (q i).imI⟩ := (rfl)

@[simp, grind =] theorem quatComplexCoord_apply_inl_one {n : ℕ}
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) (i : Fin n) :
    quatComplexCoord n q (Sum.inl i, 1) = ⟨-(q i).imJ, -(q i).imK⟩ := (rfl)

@[simp, grind =] theorem quatComplexCoord_apply_inr_zero {n : ℕ}
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) (i : Fin n) :
    quatComplexCoord n q (Sum.inr i, 0) = ⟨(q i).imJ, -(q i).imK⟩ := (rfl)

@[simp, grind =] theorem quatComplexCoord_apply_inr_one {n : ℕ}
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) (i : Fin n) :
    quatComplexCoord n q (Sum.inr i, 1) = ⟨(q i).re, -(q i).imI⟩ := (rfl)

/-- Identification of `quatComplexCoord n q` with `quatMatrixToComplex` of `q` as a column. -/
theorem quatComplexCoord_eq_quatMatrixToComplex {n : ℕ}
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) (A : Fin n ⊕ Fin n) (A' : Fin 2) :
    quatComplexCoord n q (A, A') = quatMatrixToComplex (Matrix.replicateCol (Fin 1) q.ofLp) A
      (if A' = 0 then Sum.inl 0 else Sum.inr 0) := by
  rcases A with i | i <;> rcases fin2_eq A' with rfl | rfl <;> simp [Matrix.replicateCol_apply]

/-- Matrix multiplication covariance of `quatComplexCoord`: $\tau(M q) = \tau(M)\,\tau(q)$. -/
theorem quatComplexCoord_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℍ[ℝ])
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) (A : Fin n ⊕ Fin n) (A' : Fin 2) :
    quatComplexCoord n (WithLp.toLp 2 (M *ᵥ q.ofLp)) (A, A') =
      ∑ B : Fin n ⊕ Fin n, quatMatrixToComplex M A B * quatComplexCoord n q (B, A') := by
  rcases A with i | i <;> rcases fin2_eq A' with rfl | rfl <;> refine Complex.ext ?_ ?_ <;>
    simp only [Fintype.sum_sum_type, Matrix.mulVec, dotProduct, quatComplexCoord_apply_inl_zero,
      quatComplexCoord_apply_inl_one, quatComplexCoord_apply_inr_zero,
      quatComplexCoord_apply_inr_one, quatMatrixToComplex_apply_inl_inl,
      quatMatrixToComplex_apply_inl_inr, quatMatrixToComplex_apply_inr_inl,
      quatMatrixToComplex_apply_inr_inr, quat_re_sum, quat_imI_sum, quat_imJ_sum, quat_imK_sum,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.re_sum, Complex.im_sum] <;>
    refine Finset.sum_congr rfl fun j _ ↦ ?_ <;> ring

/-- Unitary left-action covariance: $\tau(U q) = \tau(U)\,\tau(q)$ for $U \in \mathrm{Sp}(n)$. -/
theorem quatComplexCoord_quatUnitaryMulVec {n : ℕ}
    (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ])
    (A : Fin n ⊕ Fin n) (A' : Fin 2) :
    quatComplexCoord n (quatUnitaryMulVec U q) (A, A') =
      ∑ B : Fin n ⊕ Fin n, quatMatrixToComplex U.1 A B * quatComplexCoord n q (B, A') := by
  rw [quatUnitaryMulVec_def, quatComplexCoord_mulVec]

/-- Right-multiplication covariance: $\tau(q p) = \tau(q)\,\tau(p)$ for $p \in \mathbb{H}$. -/
theorem quatComplexCoord_op_smul {n : ℕ} (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) (p : ℍ[ℝ])
    (A : Fin n ⊕ Fin n) (A' : Fin 2) : quatComplexCoord n (q <• p) (A, A') =
      ∑ B' : Fin 2, quatComplexCoord n q (A, B') * quatToComplexMatrix p B' A' := by
  rcases A with i | i <;> rcases fin2_eq A' with rfl | rfl <;> refine Complex.ext ?_ ?_ <;>
    simp [Fin.sum_univ_two] <;> ring

/-- Joint `Sp(n)Sp(1)` covariance in complex coordinates. -/
theorem quatComplexCoord_quatSpAction {n : ℕ}
    (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) (p : unitary ℍ[ℝ])
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) (A : Fin n ⊕ Fin n) (A' : Fin 2) :
    quatComplexCoord n (quatSpAction U p q) (A, A') =
      ∑ B : Fin n ⊕ Fin n, ∑ B' : Fin 2, quatMatrixToComplex U.1 A B *
        quatComplexCoord n q (B, B') * quatToComplexMatrix (star p.1) B' A' := by
  rw [quatSpAction_def, quatComplexCoord_op_smul]
  simp_rw [quatComplexCoord_quatUnitaryMulVec, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm

/-- Conjugate-symmetry relation $z_A^{1'} = -\sum_B J_A^B \overline{z_B^{0'}}$. -/
theorem quatComplexCoord_conj_symm {n : ℕ} (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) (A : Fin n ⊕ Fin n) :
    quatComplexCoord n q (A, 1) =
      -∑ B : Fin n ⊕ Fin n, quatSympJ (Fin n) A B * star (quatComplexCoord n q (B, 0)) := by
  rcases A with i | i <;> simp [Fintype.sum_sum_type, Complex.ext_iff]

/-- Antisymmetric $2 \times 2$ sign matrix
$\varepsilon = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$. -/
def sympSign2 (A' B' : Fin 2) : ℂ := if A' = B' then 0 else if A' = 0 then 1 else -1

@[simp, grind =] theorem sympSign2_zero_zero : sympSign2 0 0 = 0 := by simp [sympSign2]

@[simp, grind =] theorem sympSign2_zero_one : sympSign2 0 1 = 1 := by simp [sympSign2]

@[simp, grind =] theorem sympSign2_one_zero : sympSign2 1 0 = -1 := by simp [sympSign2]

@[simp, grind =] theorem sympSign2_one_one : sympSign2 1 1 = 0 := by simp [sympSign2]

private lemma ofReal_norm_sq_eq_sum {n : ℕ} (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    ((‖q‖ ^ 2 : ℝ) : ℂ) = ∑ i : Fin n, (((q i).re * (q i).re +
      (q i).imI * (q i).imI + (q i).imJ * (q i).imJ + (q i).imK * (q i).imK : ℝ) : ℂ) := by
  rw [PiLp.norm_sq_eq_of_L2, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sq ‖q i‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']; simp [sq]

/-- Symplectic norm-squared identity:
$\sum_{A, B} z_A^{A'} J_A^B z_B^{B'} = \varepsilon^{A'B'} \|q\|^2$. -/
theorem quatComplexCoord_symp_norm_sq {n : ℕ} (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) (A' B' : Fin 2) :
    ∑ A : Fin n ⊕ Fin n, ∑ B : Fin n ⊕ Fin n, quatComplexCoord n q (A, A') *
        quatSympJ (Fin n) A B * quatComplexCoord n q (B, B') =
      sympSign2 A' B' * ((‖q‖ ^ 2 : ℝ) : ℂ) := by
  have hterm (i : Fin n) : quatComplexCoord n q (Sum.inl i, A') *
        quatComplexCoord n q (Sum.inr i, B') - quatComplexCoord n q (Sum.inr i, A') *
        quatComplexCoord n q (Sum.inl i, B') = sympSign2 A' B' * (((q i).re * (q i).re +
        (q i).imI * (q i).imI + (q i).imJ * (q i).imJ + (q i).imK * (q i).imK : ℝ) : ℂ) := by
    rcases fin2_eq A' with rfl | rfl <;> rcases fin2_eq B' with rfl | rfl <;>
      refine Complex.ext ?_ ?_ <;> simp <;> ring
  calc ∑ A : Fin n ⊕ Fin n, ∑ B : Fin n ⊕ Fin n,
        quatComplexCoord n q (A, A') * quatSympJ (Fin n) A B * quatComplexCoord n q (B, B')
      = ∑ i : Fin n, (quatComplexCoord n q (Sum.inl i, A') * quatComplexCoord n q (Sum.inr i, B') -
          quatComplexCoord n q (Sum.inr i, A') * quatComplexCoord n q (Sum.inl i, B')) := by
        simp only [Fintype.sum_sum_type, quatSympJ_apply_inl_inl, quatSympJ_apply_inl_inr,
          quatSympJ_apply_inr_inl, quatSympJ_apply_inr_inr, mul_zero, zero_mul, add_zero,
          zero_add, mul_ite, mul_one, mul_neg, neg_mul, ite_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte, ← Finset.sum_add_distrib, sub_eq_add_neg]
    _ = sympSign2 A' B' * ((‖q‖ ^ 2 : ℝ) : ℂ) := by
        simp_rw [hterm, ← Finset.mul_sum, ← ofReal_norm_sq_eq_sum]

/-- Injectivity of `PaperLib.Quaternion.quatComplexCoord`. -/
theorem quatComplexCoord_injective (n : ℕ) : Function.Injective (quatComplexCoord n) := by
  intro x y h; refine PiLp.ext fun i ↦ ?_
  have h00 := congrFun h (Sum.inl i, 0); have h10 := congrFun h (Sum.inr i, 0)
  ext
  · exact congrArg Complex.re h00
  · exact congrArg Complex.im h00
  · exact congrArg Complex.re h10
  · simpa using congrArg Complex.im h10

/-- Complex Wirtinger derivative operators $\nabla_A^{A'}$ on $f : \mathbb{H}^n \to \mathbb{C}$,
chosen so that $\nabla_A^{A'} z_B^{B'} = \delta_{AB}\delta^{A'B'}$. -/
noncomputable def quatWirtinger {n : ℕ} (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ)
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) (A : Fin n ⊕ Fin n) (A' : Fin 2) : ℂ :=
  match A, A' with
  | Sum.inl i, ⟨0, _⟩ => (1 / 2 : ℂ) * (fderiv ℝ f q (quatRealBasis n (0, i)) -
      Complex.I * fderiv ℝ f q (quatRealBasis n (1, i)))
  | Sum.inl i, ⟨1, _⟩ => (1 / 2 : ℂ) * (-fderiv ℝ f q (quatRealBasis n (2, i)) +
      Complex.I * fderiv ℝ f q (quatRealBasis n (3, i)))
  | Sum.inr i, ⟨0, _⟩ => (1 / 2 : ℂ) * (fderiv ℝ f q (quatRealBasis n (2, i)) +
      Complex.I * fderiv ℝ f q (quatRealBasis n (3, i)))
  | Sum.inr i, ⟨1, _⟩ => (1 / 2 : ℂ) * (fderiv ℝ f q (quatRealBasis n (0, i)) +
      Complex.I * fderiv ℝ f q (quatRealBasis n (1, i)))

theorem quatWirtinger_def {n : ℕ} (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ)
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) (A : Fin n ⊕ Fin n) (A' : Fin 2) :
    quatWirtinger f q A A' = match A, A' with
      | Sum.inl i, ⟨0, _⟩ => (1 / 2 : ℂ) * (fderiv ℝ f q (quatRealBasis n (0, i)) -
          Complex.I * fderiv ℝ f q (quatRealBasis n (1, i)))
      | Sum.inl i, ⟨1, _⟩ => (1 / 2 : ℂ) * (-fderiv ℝ f q (quatRealBasis n (2, i)) +
          Complex.I * fderiv ℝ f q (quatRealBasis n (3, i)))
      | Sum.inr i, ⟨0, _⟩ => (1 / 2 : ℂ) * (fderiv ℝ f q (quatRealBasis n (2, i)) +
          Complex.I * fderiv ℝ f q (quatRealBasis n (3, i)))
      | Sum.inr i, ⟨1, _⟩ => (1 / 2 : ℂ) * (fderiv ℝ f q (quatRealBasis n (0, i)) +
          Complex.I * fderiv ℝ f q (quatRealBasis n (1, i))) := (rfl)

theorem quatWirtinger_apply_inl_zero {n : ℕ} (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ)
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) (i : Fin n) : quatWirtinger f q (Sum.inl i) 0 =
      (1 / 2 : ℂ) * (fderiv ℝ f q (quatRealBasis n (0, i)) -
        Complex.I * fderiv ℝ f q (quatRealBasis n (1, i))) := (rfl)

theorem quatWirtinger_apply_inl_one {n : ℕ} (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ)
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) (i : Fin n) : quatWirtinger f q (Sum.inl i) 1 =
      (1 / 2 : ℂ) * (-fderiv ℝ f q (quatRealBasis n (2, i)) +
        Complex.I * fderiv ℝ f q (quatRealBasis n (3, i))) := (rfl)

theorem quatWirtinger_apply_inr_zero {n : ℕ} (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ)
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) (i : Fin n) : quatWirtinger f q (Sum.inr i) 0 =
      (1 / 2 : ℂ) * (fderiv ℝ f q (quatRealBasis n (2, i)) +
        Complex.I * fderiv ℝ f q (quatRealBasis n (3, i))) := (rfl)

theorem quatWirtinger_apply_inr_one {n : ℕ} (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ)
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) (i : Fin n) : quatWirtinger f q (Sum.inr i) 1 =
      (1 / 2 : ℂ) * (fderiv ℝ f q (quatRealBasis n (0, i)) +
        Complex.I * fderiv ℝ f q (quatRealBasis n (1, i))) := (rfl)

private lemma quatWirtinger_eq_combo (n : ℕ) (A : Fin n ⊕ Fin n) (A' : Fin 2) :
    ∃ a₁ a₂ : ℂ, ∃ u₁ u₂ : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ],
      ∀ (g : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ) q,
        quatWirtinger g q A A' = (1 / 2 : ℂ) * (a₁ * fderiv ℝ g q u₁ + a₂ * fderiv ℝ g q u₂) := by
  rcases A with i | i <;> rcases fin2_eq A' with rfl | rfl
  · exact ⟨1, -Complex.I, quatRealBasis n (0, i), quatRealBasis n (1, i), fun g q ↦ by
      rw [quatWirtinger_apply_inl_zero]; ring⟩
  · exact ⟨-1, Complex.I, quatRealBasis n (2, i), quatRealBasis n (3, i), fun g q ↦ by
      rw [quatWirtinger_apply_inl_one]; ring⟩
  · exact ⟨1, Complex.I, quatRealBasis n (2, i), quatRealBasis n (3, i), fun g q ↦ by
      rw [quatWirtinger_apply_inr_zero]; ring⟩
  · exact ⟨1, Complex.I, quatRealBasis n (0, i), quatRealBasis n (1, i), fun g q ↦ by
      rw [quatWirtinger_apply_inr_one]; ring⟩

@[simp] theorem quatWirtinger_const {n : ℕ} (c : ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ])
    (A : Fin n ⊕ Fin n) (A' : Fin 2) : quatWirtinger (fun _ ↦ c) q A A' = 0 := by
  obtain ⟨a₁, a₂, u₁, u₂, h⟩ := quatWirtinger_eq_combo n A A'; simp [h]

theorem quatWirtinger_add {n : ℕ} {f g : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ}
    {q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]} (hf : DifferentiableAt ℝ f q)
    (hg : DifferentiableAt ℝ g q) (A : Fin n ⊕ Fin n) (A' : Fin 2) :
    quatWirtinger (fun x ↦ f x + g x) q A A' =
      quatWirtinger f q A A' + quatWirtinger g q A A' := by
  obtain ⟨a₁, a₂, u₁, u₂, h⟩ := quatWirtinger_eq_combo n A A'
  have hd (v) : fderiv ℝ (fun x ↦ f x + g x) q v = fderiv ℝ f q v + fderiv ℝ g q v := by
    rw [fderiv_fun_add hf hg]; rfl
  simp only [h, hd]; ring

theorem quatWirtinger_neg {n : ℕ} (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ)
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) (A : Fin n ⊕ Fin n) (A' : Fin 2) :
    quatWirtinger (fun x ↦ -f x) q A A' = -quatWirtinger f q A A' := by
  obtain ⟨a₁, a₂, u₁, u₂, h⟩ := quatWirtinger_eq_combo n A A'
  have hd (v) : fderiv ℝ (fun x ↦ -f x) q v = -fderiv ℝ f q v := by rw [fderiv_fun_neg]; rfl
  simp only [h, hd]; ring

theorem quatWirtinger_sub {n : ℕ} {f g : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ}
    {q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]} (hf : DifferentiableAt ℝ f q)
    (hg : DifferentiableAt ℝ g q) (A : Fin n ⊕ Fin n) (A' : Fin 2) :
    quatWirtinger (fun x ↦ f x - g x) q A A' =
      quatWirtinger f q A A' - quatWirtinger g q A A' := by
  obtain ⟨a₁, a₂, u₁, u₂, h⟩ := quatWirtinger_eq_combo n A A'
  have hd (v) : fderiv ℝ (fun x ↦ f x - g x) q v = fderiv ℝ f q v - fderiv ℝ g q v := by
    rw [fderiv_fun_sub hf hg]; rfl
  simp only [h, hd]; ring

theorem quatWirtinger_smul {n : ℕ} (c : ℂ) {f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ}
    {q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]} (hf : DifferentiableAt ℝ f q)
    (A : Fin n ⊕ Fin n) (A' : Fin 2) :
    quatWirtinger (fun x ↦ c * f x) q A A' = c * quatWirtinger f q A A' := by
  obtain ⟨a₁, a₂, u₁, u₂, h⟩ := quatWirtinger_eq_combo n A A'
  have hd (v) : fderiv ℝ (fun x ↦ c * f x) q v = c * fderiv ℝ f q v := by
    rw [fderiv_const_mul hf c]; rfl
  simp only [h, hd]; ring

theorem quatWirtinger_mul {n : ℕ} {f g : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ}
    {q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]} (hf : DifferentiableAt ℝ f q)
    (hg : DifferentiableAt ℝ g q) (A : Fin n ⊕ Fin n) (A' : Fin 2) :
    quatWirtinger (fun x ↦ f x * g x) q A A' =
      quatWirtinger f q A A' * g q + f q * quatWirtinger g q A A' := by
  obtain ⟨a₁, a₂, u₁, u₂, h⟩ := quatWirtinger_eq_combo n A A'
  have hd (v) : fderiv ℝ (fun x ↦ f x * g x) q v =
      f q * fderiv ℝ g q v + g q * fderiv ℝ f q v := by rw [fderiv_fun_mul hf hg]; rfl
  simp only [h, hd]; ring

private lemma fderiv_basis_eq_sum_quatWirtinger {n : ℕ}
    (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ])
    (k : Fin 4) (i : Fin n) :
    fderiv ℝ f q (quatRealBasis n (k, i)) = ∑ A : Fin n ⊕ Fin n, ∑ A' : Fin 2,
      quatComplexCoord n (quatRealBasis n (k, i)) (A, A') * quatWirtinger f q A A' := by
  have hsum (s : Fin n → Fin n ⊕ Fin n) (hs : ∀ j ≠ i, ∀ A',
      quatComplexCoord n (quatRealBasis n (k, i)) (s j, A') = 0) :
      ∑ j : Fin n, (quatComplexCoord n (quatRealBasis n (k, i)) (s j, 0) *
          quatWirtinger f q (s j) 0 + quatComplexCoord n (quatRealBasis n (k, i)) (s j, 1) *
          quatWirtinger f q (s j) 1) =
        quatComplexCoord n (quatRealBasis n (k, i)) (s i, 0) * quatWirtinger f q (s i) 0 +
        quatComplexCoord n (quatRealBasis n (k, i)) (s i, 1) * quatWirtinger f q (s i) 1 :=
    Finset.sum_eq_single i (fun j _ hj ↦ by rw [hs j hj 0, hs j hj 1]; simp)
      (fun hi ↦ absurd (Finset.mem_univ i) hi)
  simp only [Fintype.sum_sum_type, Fin.sum_univ_two]
  rw [hsum Sum.inl (fun j hj A' ↦ by rcases fin2_eq A' with rfl | rfl <;>
      simp [quatRealBasis_apply, hj, Complex.ext_iff]),
    hsum Sum.inr (fun j hj A' ↦ by rcases fin2_eq A' with rfl | rfl <;>
      simp [quatRealBasis_apply, hj, Complex.ext_iff])]
  fin_cases k <;> refine Complex.ext ?_ ?_ <;>
    simp [quatRealBasis_apply, Quaternion.coe_orthonormalBasisOneIJK,
      quatWirtinger_apply_inl_zero, quatWirtinger_apply_inl_one,
      quatWirtinger_apply_inr_zero, quatWirtinger_apply_inr_one] <;> ring

/-- Expansion of the real Fréchet derivative in complex Wirtinger coordinates:
`Df q v = ∑ A A', z_A^{A'}(v) * ∇_A^{A'} f(q)`. -/
theorem fderiv_apply_eq_sum_quatComplexCoord_mul_quatWirtinger {n : ℕ}
    (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ) (q v : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    fderiv ℝ f q v = ∑ A : Fin n ⊕ Fin n, ∑ A' : Fin 2,
      quatComplexCoord n v (A, A') * quatWirtinger f q A A' := by
  have hv : v = ∑ p : Fin 4 × Fin n, inner ℝ (quatRealBasis n p) v • quatRealBasis n p :=
    ((quatRealBasis n).sum_repr' v).symm
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, Complex.real_smul, Finset.sum_mul]
  calc ∑ p : Fin 4 × Fin n, ((inner ℝ (quatRealBasis n p) v : ℝ) : ℂ) *
          fderiv ℝ f q (quatRealBasis n p)
      = ∑ p : Fin 4 × Fin n, ∑ A : Fin n ⊕ Fin n, ∑ A' : Fin 2,
          ((inner ℝ (quatRealBasis n p) v : ℝ) : ℂ) *
            quatComplexCoord n (quatRealBasis n p) (A, A') * quatWirtinger f q A A' := by
        refine Finset.sum_congr rfl fun ⟨k, i⟩ _ ↦ ?_
        simp only [fderiv_basis_eq_sum_quatWirtinger, Finset.mul_sum, mul_assoc]
    _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- First-order chain rule for `quatWirtinger` under any differentiable map `ψ : ℍ^n → ℍ^n`. -/
theorem quatWirtinger_comp {n : ℕ} {f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ}
    {ψ : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ])}
    {q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]} (hf : DifferentiableAt ℝ f (ψ q))
    (hψ : DifferentiableAt ℝ ψ q) (A : Fin n ⊕ Fin n) (A' : Fin 2) :
    quatWirtinger (f ∘ ψ) q A A' = ∑ B : Fin n ⊕ Fin n, ∑ B' : Fin 2,
      quatWirtinger f (ψ q) B B' *
        quatWirtinger (fun x ↦ quatComplexCoord n (ψ x) (B, B')) q A A' := by
  let L (B : Fin n ⊕ Fin n) (B' : Fin 2) : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (B, B')).comp (quatComplexCoord n)
  have hcomp (v : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
      fderiv ℝ (f ∘ ψ) q v = ∑ B : Fin n ⊕ Fin n, ∑ B' : Fin 2,
        quatWirtinger f (ψ q) B B' * fderiv ℝ (fun x ↦ quatComplexCoord n (ψ x) (B, B')) q v := by
    rw [fderiv_comp q hf hψ, ContinuousLinearMap.comp_apply,
      fderiv_apply_eq_sum_quatComplexCoord_mul_quatWirtinger f (ψ q) (fderiv ℝ ψ q v)]
    refine Finset.sum_congr rfl fun B _ ↦ Finset.sum_congr rfl fun B' _ ↦ ?_
    have hL : fderiv ℝ (fun x ↦ quatComplexCoord n (ψ x) (B, B')) q =
        (L B B').comp (fderiv ℝ ψ q) := ((L B B').hasFDerivAt.comp q hψ.hasFDerivAt).fderiv
    rw [hL, ContinuousLinearMap.comp_apply, mul_comm]; rfl
  obtain ⟨a₁, a₂, u₁, u₂, h⟩ := quatWirtinger_eq_combo n A A'
  simp only [h, hcomp, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun B _ ↦ Finset.sum_congr rfl fun B' _ ↦ by ring

/-- Duality relation $\nabla_A^{A'} z_B^{B'} = \delta_{AB}\,\delta^{A'B'}$. -/
@[simp] theorem quatWirtinger_quatComplexCoord {n : ℕ} (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ])
    (A B : Fin n ⊕ Fin n) (A' B' : Fin 2) :
    quatWirtinger (fun x ↦ quatComplexCoord n x (B, B')) q A A' =
      if A = B ∧ A' = B' then 1 else 0 := by
  let L : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (B, B')).comp (quatComplexCoord n)
  have hf (v) : fderiv ℝ (fun x ↦ quatComplexCoord n x (B, B')) q v =
      quatComplexCoord n v (B, B') := by change fderiv ℝ L q v = L v; rw [L.fderiv]
  (rcases A with i | i <;> rcases B with j | j <;>
    rcases fin2_eq A' with rfl | rfl <;> rcases fin2_eq B' with rfl | rfl <;>
    (rw [quatWirtinger_def]; dsimp only; simp_rw [hf]
     by_cases hij : i = j <;>
       simp [hij, Quaternion.coe_orthonormalBasisOneIJK, Complex.ext_iff])) <;> norm_num

private lemma fderiv_half_combo {n : ℕ} {f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ}
    {q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]} (hf : DifferentiableAt ℝ (fderiv ℝ f) q)
    (a b : ℂ) (u₁ u₂ v : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    fderiv ℝ (fun x ↦ (1 / 2 : ℂ) * (a * fderiv ℝ f x u₁ + b * fderiv ℝ f x u₂)) q v =
      (1 / 2 : ℂ) * (a * fderiv ℝ (fderiv ℝ f) q v u₁ + b * fderiv ℝ (fderiv ℝ f) q v u₂) := by
  have hd : HasFDerivAt (fun x ↦ (1 / 2 : ℂ) * (a * fderiv ℝ f x u₁ + b * fderiv ℝ f x u₂))
      ((1 / 2 : ℂ) • (a • fderiv ℝ (fun x ↦ fderiv ℝ f x u₁) q +
        b • fderiv ℝ (fun x ↦ fderiv ℝ f x u₂) q)) q :=
    (((hf.clm_apply (differentiableAt_const u₁)).hasFDerivAt.const_mul a).add
      ((hf.clm_apply (differentiableAt_const u₂)).hasFDerivAt.const_mul b)).const_mul (1 / 2 : ℂ)
  rw [hd.fderiv]
  change (1 / 2 : ℂ) * (a * fderiv ℝ (fun x ↦ fderiv ℝ f x u₁) q v +
    b * fderiv ℝ (fun x ↦ fderiv ℝ f x u₂) q v) = _
  rw [fderiv_clm_apply hf (differentiableAt_const u₁),
    fderiv_clm_apply hf (differentiableAt_const u₂)]; simp

/-- $C^2$ commutativity of Wirtinger derivatives:
$\nabla_A^{A'}\nabla_B^{B'} f(q) = \nabla_B^{B'}\nabla_A^{A'} f(q)$. -/
theorem quatWirtinger_comm {n : ℕ} {f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ}
    {q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]} (hf : ContDiffAt ℝ 2 f q)
    (A B : Fin n ⊕ Fin n) (A' B' : Fin 2) :
    quatWirtinger (fun x ↦ quatWirtinger f x B B') q A A' =
      quatWirtinger (fun x ↦ quatWirtinger f x A A') q B B' := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) q :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hsymm : IsSymmSndFDerivAt ℝ f q := hf.isSymmSndFDerivAt (by simp)
  obtain ⟨a₁, a₂, u₁, u₂, hA⟩ := quatWirtinger_eq_combo n A A'
  obtain ⟨b₁, b₂, v₁, v₂, hB⟩ := quatWirtinger_eq_combo n B B'
  have hA' : (fun x ↦ quatWirtinger f x A A') =
      fun x ↦ (1 / 2 : ℂ) * (a₁ * fderiv ℝ f x u₁ + a₂ * fderiv ℝ f x u₂) := funext (hA f)
  have hB' : (fun x ↦ quatWirtinger f x B B') =
      fun x ↦ (1 / 2 : ℂ) * (b₁ * fderiv ℝ f x v₁ + b₂ * fderiv ℝ f x v₂) := funext (hB f)
  rw [hA (fun x ↦ quatWirtinger f x B B') q, hB (fun x ↦ quatWirtinger f x A A') q,
    hA', hB', fderiv_half_combo hfd, fderiv_half_combo hfd, fderiv_half_combo hfd,
    fderiv_half_combo hfd, hsymm v₁ u₁, hsymm v₂ u₁, hsymm v₁ u₂, hsymm v₂ u₂]; ring

/-- Euclidean Laplacian of a $C^2$ complex-valued function on $\mathbb{H}^n$ expressed as
$\Delta_0 f(q) = 4 \sum_{A,B} J_A^B \nabla_A^{0'}\nabla_B^{1'} f(q)$. -/
theorem laplacian_complex_eq_four_sum_quatWirtinger {n : ℕ}
    {f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ} {q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (hf : ContDiffAt ℝ 2 f q) : Δ f q = 4 * ∑ A : Fin n ⊕ Fin n, ∑ B : Fin n ⊕ Fin n,
      quatSympJ (Fin n) A B * quatWirtinger (fun x ↦ quatWirtinger f x B 1) q A 0 := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) q :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hsymm : IsSymmSndFDerivAt ℝ f q := hf.isSymmSndFDerivAt (by simp)
  have hΔ : Δ f q = ∑ i : Fin n, ∑ k : Fin 4,
      fderiv ℝ (fderiv ℝ f) q (quatRealBasis n (k, i)) (quatRealBasis n (k, i)) := by
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (quatRealBasis n) hfd, Fintype.sum_prod_type,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fderiv_clm_apply hfd (differentiableAt_const _)]; simp
  have hrhs : 4 * ∑ A : Fin n ⊕ Fin n, ∑ B : Fin n ⊕ Fin n,
      quatSympJ (Fin n) A B * quatWirtinger (fun x ↦ quatWirtinger f x B 1) q A 0 =
      ∑ i : Fin n, 4 * (quatWirtinger (fun x ↦ quatWirtinger f x (Sum.inr i) 1) q (Sum.inl i) 0 -
        quatWirtinger (fun x ↦ quatWirtinger f x (Sum.inl i) 1) q (Sum.inr i) 0) := by
    simp only [Fintype.sum_sum_type, quatSympJ_apply_inl_inl, quatSympJ_apply_inl_inr,
      quatSympJ_apply_inr_inl, quatSympJ_apply_inr_inr, zero_mul, Finset.sum_const_zero,
      add_zero, zero_add, ite_mul, one_mul, neg_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Finset.sum_add_distrib, sub_eq_add_neg, mul_add, Finset.mul_sum]; ring_nf
  have h_inl1 (i : Fin n) : (fun x ↦ quatWirtinger f x (Sum.inl i) 1) = fun x ↦ (1 / 2 : ℂ) *
      ((-1 : ℂ) * fderiv ℝ f x (quatRealBasis n (2, i)) +
        Complex.I * fderiv ℝ f x (quatRealBasis n (3, i))) :=
    funext fun x ↦ by rw [quatWirtinger_apply_inl_one]; ring
  have h_inr1 (i : Fin n) : (fun x ↦ quatWirtinger f x (Sum.inr i) 1) = fun x ↦ (1 / 2 : ℂ) *
      ((1 : ℂ) * fderiv ℝ f x (quatRealBasis n (0, i)) +
        Complex.I * fderiv ℝ f x (quatRealBasis n (1, i))) :=
    funext fun x ↦ by rw [quatWirtinger_apply_inr_one]; ring
  rw [hΔ, hrhs]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Fin.sum_univ_four, quatWirtinger_apply_inl_zero, quatWirtinger_apply_inr_zero,
    h_inl1, h_inr1, fderiv_half_combo hfd,
    hsymm (quatRealBasis n (1, i)) (quatRealBasis n (0, i)),
    hsymm (quatRealBasis n (3, i)) (quatRealBasis n (2, i))]
  calc ((fderiv ℝ (fderiv ℝ f) q) (quatRealBasis n (0, i))) (quatRealBasis n (0, i)) +
        ((fderiv ℝ (fderiv ℝ f) q) (quatRealBasis n (1, i))) (quatRealBasis n (1, i)) +
        ((fderiv ℝ (fderiv ℝ f) q) (quatRealBasis n (2, i))) (quatRealBasis n (2, i)) +
        ((fderiv ℝ (fderiv ℝ f) q) (quatRealBasis n (3, i))) (quatRealBasis n (3, i))
      = ((fderiv ℝ (fderiv ℝ f) q) (quatRealBasis n (0, i))) (quatRealBasis n (0, i)) -
          ((fderiv ℝ (fderiv ℝ f) q) (quatRealBasis n (1, i))) (quatRealBasis n (1, i)) *
            Complex.I ^ 2 +
        ((fderiv ℝ (fderiv ℝ f) q) (quatRealBasis n (2, i))) (quatRealBasis n (2, i)) -
          ((fderiv ℝ (fderiv ℝ f) q) (quatRealBasis n (3, i))) (quatRealBasis n (3, i)) *
            Complex.I ^ 2 := by rw [Complex.I_sq]; ring
    _ = _ := by ring

/-- Real and imaginary parts of the Euclidean Laplacian on $\mathbb{H}^n \to \mathbb{C}$:
$\Delta_0(\mathrm{Re}\,f) + \mathbf{i}\,\Delta_0(\mathrm{Im}\,f) =
4 \sum_{A, B} J_A^B \nabla_A^{0'} \nabla_B^{1'} f$. -/
theorem laplacian_eq_four_sum_quatWirtinger {n : ℕ}
    {f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ} {q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (hf : ContDiffAt ℝ 2 f q) :
    (Δ (fun x ↦ (f x).re) q : ℂ) + Complex.I * (Δ (fun x ↦ (f x).im) q : ℂ) =
      4 * ∑ A : Fin n ⊕ Fin n, ∑ B : Fin n ⊕ Fin n,
        quatSympJ (Fin n) A B * quatWirtinger (fun x ↦ quatWirtinger f x B 1) q A 0 := by
  have hre : Δ (fun x ↦ (f x).re) q = (Δ f q).re := hf.laplacian_CLM_comp_left (l := Complex.reCLM)
  have him : Δ (fun x ↦ (f x).im) q = (Δ f q).im := hf.laplacian_CLM_comp_left (l := Complex.imCLM)
  rw [hre, him, mul_comm Complex.I _, Complex.re_add_im,
    laplacian_complex_eq_four_sum_quatWirtinger hf]

/-- Euler-type complex radial operators $R^{A'} f(q) = \sum_A z_A^{A'}(q)\,\nabla_A^{A'} f(q)$. -/
noncomputable def quatEuler {n : ℕ} (A' : Fin 2)
    (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) : ℂ :=
  ∑ A : Fin n ⊕ Fin n, quatComplexCoord n q (A, A') * quatWirtinger f q A A'

theorem quatEuler_def {n : ℕ} (A' : Fin 2) (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ)
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) : quatEuler A' f q =
      ∑ A : Fin n ⊕ Fin n, quatComplexCoord n q (A, A') * quatWirtinger f q A A' := (rfl)

@[simp] theorem quatEuler_const {n : ℕ} (A' : Fin 2) (c : ℂ)
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) : quatEuler A' (fun _ ↦ c) q = 0 := by simp [quatEuler_def]

theorem quatEuler_add {n : ℕ} (A' : Fin 2) {f g : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ}
    {q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]} (hf : DifferentiableAt ℝ f q)
    (hg : DifferentiableAt ℝ g q) :
    quatEuler A' (fun x ↦ f x + g x) q = quatEuler A' f q + quatEuler A' g q := by
  simp [quatEuler_def, quatWirtinger_add hf hg, mul_add, Finset.sum_add_distrib]

theorem quatEuler_neg {n : ℕ} (A' : Fin 2) (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ)
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) : quatEuler A' (fun x ↦ -f x) q = -quatEuler A' f q := by
  simp [quatEuler_def, quatWirtinger_neg, Finset.sum_neg_distrib]

theorem quatEuler_sub {n : ℕ} (A' : Fin 2) {f g : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ}
    {q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]} (hf : DifferentiableAt ℝ f q)
    (hg : DifferentiableAt ℝ g q) :
    quatEuler A' (fun x ↦ f x - g x) q = quatEuler A' f q - quatEuler A' g q := by
  simp [quatEuler_def, quatWirtinger_sub hf hg, mul_sub, Finset.sum_sub_distrib]

theorem quatEuler_smul {n : ℕ} (A' : Fin 2) (c : ℂ)
    {f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ} {q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (hf : DifferentiableAt ℝ f q) : quatEuler A' (fun x ↦ c * f x) q = c * quatEuler A' f q := by
  simp only [quatEuler_def, quatWirtinger_smul c hf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ ↦ by ring

/-- Radial Euler identity: $(R^{0'} + R^{1'}) f(q) = Df(q)(q)$. -/
theorem quatEuler_add_eq_fderiv {n : ℕ} (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ)
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatEuler 0 f q + quatEuler 1 f q = fderiv ℝ f q q := by
  rw [fderiv_apply_eq_sum_quatComplexCoord_mul_quatWirtinger, quatEuler_def, quatEuler_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ ↦ by rw [Fin.sum_univ_two]

/-- Euler action on the squared Euclidean norm: $R^{A'}(\|q\|^2) = \|q\|^2$. -/
theorem quatEuler_norm_sq {n : ℕ} (A' : Fin 2) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatEuler A' (fun x ↦ ((‖x‖ ^ 2 : ℝ) : ℂ)) q = ((‖q‖ ^ 2 : ℝ) : ℂ) := by
  have hd (v : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
      fderiv ℝ (fun x ↦ ((‖x‖ ^ 2 : ℝ) : ℂ)) q v = ((2 * inner ℝ q v : ℝ) : ℂ) := by
    have h :=
      (Complex.ofRealCLM.hasFDerivAt.comp q (hasStrictFDerivAt_norm_sq q).hasFDerivAt).fderiv
    change fderiv ℝ (Complex.ofRealCLM ∘ fun x ↦ ‖x‖ ^ 2) q v = _
    rw [h]; simp [Complex.ofRealCLM_apply]
  have hterm (i : Fin n) : quatComplexCoord n q (Sum.inl i, A') * quatWirtinger
        (fun x ↦ ((‖x‖ ^ 2 : ℝ) : ℂ)) q (Sum.inl i) A' + quatComplexCoord n q (Sum.inr i, A') *
        quatWirtinger (fun x ↦ ((‖x‖ ^ 2 : ℝ) : ℂ)) q (Sum.inr i) A' = (((q i).re * (q i).re +
        (q i).imI * (q i).imI + (q i).imJ * (q i).imJ + (q i).imK * (q i).imK : ℝ) : ℂ) := by
    rcases fin2_eq A' with rfl | rfl
    · rw [quatWirtinger_apply_inl_zero, quatWirtinger_apply_inr_zero]
      simp only [hd, inner_quatRealBasis]; refine Complex.ext ?_ ?_ <;> simp <;> ring
    · rw [quatWirtinger_apply_inl_one, quatWirtinger_apply_inr_one]
      simp only [hd, inner_quatRealBasis]; refine Complex.ext ?_ ?_ <;> simp <;> ring
  rw [quatEuler_def, Fintype.sum_sum_type, ← Finset.sum_add_distrib, ofReal_norm_sq_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hterm i

/-- Second-order symplectic differential operator
$\mathfrak{D} f(q) = \sum_{A, B} z_A^{1'}(q)\,z_B^{0'}(q)\,\nabla_A^{0'}\nabla_B^{1'} f(q)$. -/
noncomputable def quatSympD {n : ℕ}
    (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) : ℂ :=
  ∑ A : Fin n ⊕ Fin n, ∑ B : Fin n ⊕ Fin n,
    quatComplexCoord n q (A, 1) * quatComplexCoord n q (B, 0) *
      quatWirtinger (fun x ↦ quatWirtinger f x B 1) q A 0

theorem quatSympD_def {n : ℕ} (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ)
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatSympD f q = ∑ A : Fin n ⊕ Fin n, ∑ B : Fin n ⊕ Fin n,
      quatComplexCoord n q (A, 1) * quatComplexCoord n q (B, 0) *
        quatWirtinger (fun x ↦ quatWirtinger f x B 1) q A 0 := (rfl)

theorem differentiableAt_quatComplexCoord {n : ℕ} (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ])
    (A : Fin n ⊕ Fin n) (A' : Fin 2) :
    DifferentiableAt ℝ (fun x ↦ quatComplexCoord n x (A, A')) q :=
  ((ContinuousLinearMap.proj (A, A')).comp (quatComplexCoord n)).differentiableAt

theorem contDiff_quatComplexCoord {n : ℕ} {k : ℕ∞ω} (A : Fin n ⊕ Fin n) (A' : Fin 2) :
    ContDiff ℝ k (fun x ↦ quatComplexCoord n x (A, A')) :=
  ((ContinuousLinearMap.proj (A, A')).comp (quatComplexCoord n)).contDiff

theorem contDiffOn_quatComplexCoord {n : ℕ} (s : Set (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]))
    (k : ℕ∞ω) (A : Fin n ⊕ Fin n) (A' : Fin 2) :
    ContDiffOn ℝ k (fun x ↦ quatComplexCoord n x (A, A')) s :=
  (contDiff_quatComplexCoord A A').contDiffOn

theorem differentiableAt_quatWirtinger {n : ℕ} {f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ}
    {q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]} (hf : ContDiffAt ℝ 2 f q) (A : Fin n ⊕ Fin n)
    (A' : Fin 2) : DifferentiableAt ℝ (fun x ↦ quatWirtinger f x A A') q := by
  obtain ⟨a₁, a₂, u₁, u₂, h⟩ := quatWirtinger_eq_combo n A A'; simp_rw [h]
  have hfd := (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  exact (((hfd.clm_apply (differentiableAt_const u₁)).const_mul a₁).add
    ((hfd.clm_apply (differentiableAt_const u₂)).const_mul a₂)).const_mul (1 / 2 : ℂ)

theorem contDiffOn_quatWirtinger {n : ℕ} {f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ}
    {s : Set (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ])} (hs : IsOpen s) {k : ℕ∞ω}
    (hf : ContDiffOn ℝ (k + 1) f s) (A : Fin n ⊕ Fin n) (A' : Fin 2) :
    ContDiffOn ℝ k (fun x ↦ quatWirtinger f x A A') s := by
  obtain ⟨a₁, a₂, u₁, u₂, h⟩ := quatWirtinger_eq_combo n A A'; simp_rw [h]
  have hfd := hf.fderiv_of_isOpen hs le_rfl
  exact (((hfd.clm_apply contDiffOn_const).const_smul a₁).add
    ((hfd.clm_apply contDiffOn_const).const_smul a₂)).const_smul (1 / 2 : ℂ)

theorem quatWirtinger_sum {n : ℕ} {ι : Type*} (t : Finset ι)
    (F : ι → (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ) {q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (hF : ∀ i ∈ t, DifferentiableAt ℝ (F i) q) (A : Fin n ⊕ Fin n) (A' : Fin 2) :
    quatWirtinger (fun x ↦ ∑ i ∈ t, F i x) q A A' = ∑ i ∈ t, quatWirtinger (F i) q A A' := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have h₁ := hF a (Finset.mem_insert_self a t)
    have h₂ : DifferentiableAt ℝ (fun x ↦ ∑ i ∈ t, F i x) q :=
      DifferentiableAt.fun_sum fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [quatWirtinger_add h₁ h₂, ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

end WirtingerCalculus

/-! ### 3. Formal Polynomial Wirtinger Operators and Smooth Evaluation -/

section PolynomialWirtingerCalculus

/-- Formal polynomial Wirtinger derivation $\partial_A^{A'}$ on
`MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ`. -/
noncomputable def quatPolyWirtinger {n : ℕ} (A : Fin n ⊕ Fin n) (A' : Fin 2) :
    Derivation ℂ (MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ)
      (MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :=
  MvPolynomial.pderiv (A, A')

theorem quatPolyWirtinger_def {n : ℕ} (A : Fin n ⊕ Fin n) (A' : Fin 2) :
    quatPolyWirtinger A A' = MvPolynomial.pderiv (R := ℂ) (A, A') := (rfl)

theorem quatPolyWirtinger_C {n : ℕ} (A : Fin n ⊕ Fin n) (A' : Fin 2) (c : ℂ) :
    quatPolyWirtinger A A' (MvPolynomial.C c) = 0 := MvPolynomial.pderiv_C

@[simp] theorem quatPolyWirtinger_X {n : ℕ} (A B : Fin n ⊕ Fin n) (A' B' : Fin 2) :
    quatPolyWirtinger A A' (MvPolynomial.X (B, B')) =
      if A = B ∧ A' = B' then 1 else 0 := by
  rw [quatPolyWirtinger_def, MvPolynomial.pderiv_X, Pi.single_apply]
  by_cases hAB : A = B <;> by_cases hA' : A' = B' <;> simp [hAB, hA', eq_comm]

theorem quatPolyWirtinger_mul {n : ℕ} (A : Fin n ⊕ Fin n) (A' : Fin 2)
    (P Q : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolyWirtinger A A' (P * Q) =
      quatPolyWirtinger A A' P * Q + P * quatPolyWirtinger A A' Q :=
  MvPolynomial.pderiv_mul

theorem quatPolyWirtinger_one {n : ℕ} (A : Fin n ⊕ Fin n) (A' : Fin 2) :
    quatPolyWirtinger A A' 1 = 0 := Derivation.map_one_eq_zero _

theorem quatPolyWirtinger_comm {n : ℕ} (A B : Fin n ⊕ Fin n) (A' B' : Fin 2)
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolyWirtinger A A' (quatPolyWirtinger B B' P) =
      quatPolyWirtinger B B' (quatPolyWirtinger A A' P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p u ih =>
    rcases u with ⟨C₀, C₀'⟩
    simp only [quatPolyWirtinger_mul, quatPolyWirtinger_X, map_add, ih]
    by_cases hA : A = C₀ ∧ A' = C₀' <;> by_cases hB : B = C₀ ∧ B' = C₀' <;> simp [hA, hB]

/-- Formal polynomial Euler operator $R^{A'}$ on `MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ`. -/
noncomputable def quatPolyEuler {n : ℕ} (A' : Fin 2)
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ :=
  ∑ A : Fin n ⊕ Fin n, MvPolynomial.X (A, A') * quatPolyWirtinger A A' P

theorem quatPolyEuler_def {n : ℕ} (A' : Fin 2)
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolyEuler A' P =
      ∑ A : Fin n ⊕ Fin n, MvPolynomial.X (A, A') * quatPolyWirtinger A A' P := (rfl)

/-- Formal polynomial symplectic second-order operator $\mathfrak{D}$. -/
noncomputable def quatPolySympD {n : ℕ}
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ :=
  ∑ A : Fin n ⊕ Fin n, ∑ B : Fin n ⊕ Fin n,
    MvPolynomial.X (A, 1) * MvPolynomial.X (B, 0) *
      quatPolyWirtinger A 0 (quatPolyWirtinger B 1 P)

theorem quatPolySympD_def {n : ℕ} (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolySympD P = ∑ A : Fin n ⊕ Fin n, ∑ B : Fin n ⊕ Fin n,
      MvPolynomial.X (A, 1) * MvPolynomial.X (B, 0) *
        quatPolyWirtinger A 0 (quatPolyWirtinger B 1 P) := (rfl)

/-- Formal polynomial Laplacian $4\sum_{A,B} J_A^B \partial_A^{0'}\partial_B^{1'} P$. -/
noncomputable def quatPolyLaplacian {n : ℕ}
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ :=
  4 * ∑ A : Fin n ⊕ Fin n, ∑ B : Fin n ⊕ Fin n,
    MvPolynomial.C (quatSympJ (Fin n) A B) * quatPolyWirtinger A 0 (quatPolyWirtinger B 1 P)

theorem quatPolyLaplacian_def {n : ℕ} (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolyLaplacian P = 4 * ∑ A : Fin n ⊕ Fin n, ∑ B : Fin n ⊕ Fin n,
      MvPolynomial.C (quatSympJ (Fin n) A B) *
        quatPolyWirtinger A 0 (quatPolyWirtinger B 1 P) := (rfl)

/-- Formal polynomial $\sum_{A,B} z_A^{0'} J_A^B z_B^{1'}$ representing $\|q\|^2$. -/
noncomputable def quatPolyNormSq (n : ℕ) : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ :=
  ∑ A : Fin n ⊕ Fin n, ∑ B : Fin n ⊕ Fin n,
    MvPolynomial.C (quatSympJ (Fin n) A B) * MvPolynomial.X (A, 0) * MvPolynomial.X (B, 1)

theorem quatPolyNormSq_def (n : ℕ) : quatPolyNormSq n =
    ∑ A : Fin n ⊕ Fin n, ∑ B : Fin n ⊕ Fin n,
      MvPolynomial.C (quatSympJ (Fin n) A B) *
        MvPolynomial.X (A, 0) * MvPolynomial.X (B, 1) := (rfl)

/-- Evaluation of a complex polynomial in the right complex coordinates $z_A^{A'}(q)$. -/
noncomputable def quatPolyEval {n : ℕ} (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ)
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) : ℂ :=
  MvPolynomial.aeval (quatComplexCoord n q) P

theorem quatPolyEval_def {n : ℕ} (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ)
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatPolyEval P q = MvPolynomial.aeval (quatComplexCoord n q) P := (rfl)

@[simp, grind =] theorem quatPolyEval_C {n : ℕ} (c : ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatPolyEval (MvPolynomial.C c) q = c := by simp [quatPolyEval_def]

@[simp, grind =] theorem quatPolyEval_X {n : ℕ} (A : Fin n ⊕ Fin n) (A' : Fin 2)
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatPolyEval (MvPolynomial.X (A, A')) q = quatComplexCoord n q (A, A') := by
  simp [quatPolyEval_def]

@[simp, grind =] theorem quatPolyEval_zero {n : ℕ} (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatPolyEval 0 q = 0 := by simp [quatPolyEval_def]

@[simp, grind =] theorem quatPolyEval_one {n : ℕ} (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatPolyEval 1 q = 1 := by simp [quatPolyEval_def]

@[simp, grind =] theorem quatPolyEval_add {n : ℕ}
    (P Q : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatPolyEval (P + Q) q = quatPolyEval P q + quatPolyEval Q q := by simp [quatPolyEval_def]

@[simp, grind =] theorem quatPolyEval_sub {n : ℕ}
    (P Q : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatPolyEval (P - Q) q = quatPolyEval P q - quatPolyEval Q q := by simp [quatPolyEval_def]

@[simp, grind =] theorem quatPolyEval_neg {n : ℕ}
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatPolyEval (-P) q = -quatPolyEval P q := by simp [quatPolyEval_def]

@[simp, grind =] theorem quatPolyEval_mul {n : ℕ}
    (P Q : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatPolyEval (P * Q) q = quatPolyEval P q * quatPolyEval Q q := by simp [quatPolyEval_def]

@[simp, grind =] theorem quatPolyEval_smul {n : ℕ} (c : ℂ)
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatPolyEval (c • P) q = c * quatPolyEval P q := by simp [quatPolyEval_def]

theorem quatPolyEval_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatPolyEval (∑ i ∈ s, F i) q = ∑ i ∈ s, quatPolyEval (F i) q := by
  simp [quatPolyEval_def, map_sum]

/-- Every polynomial evaluated in $z_A^{A'}(q)$ is smooth of order $k$ on $\mathbb{H}^n$. -/
theorem contDiff_quatPolyEval {n : ℕ} {k : ℕ∞ω}
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) : ContDiff ℝ k (quatPolyEval P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa [funext (quatPolyEval_C c)] using contDiff_const
  | add p q hp hq =>
    have h : quatPolyEval (p + q) = fun x ↦ quatPolyEval p x + quatPolyEval q x :=
      funext (quatPolyEval_add p q)
    rw [h]; exact hp.add hq
  | mul_X p u ih =>
    rcases u with ⟨A, A'⟩
    have h : quatPolyEval (p * MvPolynomial.X (A, A')) =
        fun x ↦ quatPolyEval p x * quatComplexCoord n x (A, A') :=
      funext fun x ↦ by simp
    rw [h]; exact ih.mul (contDiff_quatComplexCoord A A')

/-- Evaluation intertwines formal polynomial Wirtinger differentiation with `quatWirtinger`. -/
@[simp] theorem quatWirtinger_quatPolyEval {n : ℕ}
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ])
    (A : Fin n ⊕ Fin n) (A' : Fin 2) :
    quatWirtinger (quatPolyEval P) q A A' = quatPolyEval (quatPolyWirtinger A A' P) q := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [funext (quatPolyEval_C c)]
  | add p₁ p₂ hp₁ hp₂ =>
    have h : quatPolyEval (p₁ + p₂) = fun x ↦ quatPolyEval p₁ x + quatPolyEval p₂ x :=
      funext (quatPolyEval_add p₁ p₂)
    rw [h, quatWirtinger_add ((contDiff_quatPolyEval (k := 1) p₁).differentiable one_ne_zero q)
      ((contDiff_quatPolyEval (k := 1) p₂).differentiable one_ne_zero q), hp₁, hp₂, map_add,
      quatPolyEval_add]
  | mul_X p u ih =>
    rcases u with ⟨B, B'⟩
    have h : quatPolyEval (p * MvPolynomial.X (B, B')) =
        fun x ↦ quatPolyEval p x * quatComplexCoord n x (B, B') := funext fun x ↦ by simp
    rw [h, quatWirtinger_mul ((contDiff_quatPolyEval (k := 1) p).differentiable one_ne_zero q)
      (differentiableAt_quatComplexCoord q B B'), ih, quatWirtinger_quatComplexCoord,
      quatPolyWirtinger_mul, quatPolyWirtinger_X, quatPolyEval_add, quatPolyEval_mul,
      quatPolyEval_mul, quatPolyEval_X]
    split_ifs <;> simp

@[simp] theorem quatEuler_quatPolyEval {n : ℕ} (A' : Fin 2)
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatEuler A' (quatPolyEval P) q = quatPolyEval (quatPolyEuler A' P) q := by
  simp [quatEuler_def, quatPolyEuler_def, quatPolyEval_sum]

@[simp] theorem quatSympD_quatPolyEval {n : ℕ}
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatSympD (quatPolyEval P) q = quatPolyEval (quatPolySympD P) q := by
  simp only [quatSympD_def, quatPolySympD_def, quatPolyEval_sum, quatPolyEval_mul, quatPolyEval_X]
  refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ ?_
  have h : (fun x ↦ quatWirtinger (quatPolyEval P) x B 1) =
      quatPolyEval (quatPolyWirtinger B 1 P) := funext fun x ↦ quatWirtinger_quatPolyEval P x B 1
  rw [h, quatWirtinger_quatPolyEval]

@[simp] theorem laplacian_quatPolyEval {n : ℕ}
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    Δ (quatPolyEval P) q = quatPolyEval (quatPolyLaplacian P) q := by
  have hf : ContDiffAt ℝ 2 (quatPolyEval P) q := (contDiff_quatPolyEval (k := 2) P).contDiffAt
  rw [laplacian_complex_eq_four_sum_quatWirtinger hf, quatPolyLaplacian_def]
  have h4 : (4 : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) = MvPolynomial.C 4 :=
    (map_ofNat MvPolynomial.C 4).symm
  rw [h4, quatPolyEval_mul, quatPolyEval_C]
  congr 1; simp only [quatPolyEval_sum, quatPolyEval_mul, quatPolyEval_C]
  refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ ?_
  have h : (fun x ↦ quatWirtinger (quatPolyEval P) x B 1) =
      quatPolyEval (quatPolyWirtinger B 1 P) := funext fun x ↦ quatWirtinger_quatPolyEval P x B 1
  rw [h, quatWirtinger_quatPolyEval]

@[simp] theorem quatPolyEval_quatPolyNormSq {n : ℕ} (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatPolyEval (quatPolyNormSq n) q = ((‖q‖ ^ 2 : ℝ) : ℂ) := by
  simp only [quatPolyNormSq_def, quatPolyEval_sum, quatPolyEval_mul, quatPolyEval_C,
    quatPolyEval_X]
  have h := quatComplexCoord_symp_norm_sq q 0 1
  rw [sympSign2_zero_one, one_mul] at h
  rw [← h]; refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ by ring

end PolynomialWirtingerCalculus

end PaperLib.Quaternion
