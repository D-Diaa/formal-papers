module

public import PaperLib.NumberTheory.AutomorphicForm.IwasawaTruncation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Nonsplit Quadratic Torus Embeddings, Iwasawa Factorizations, and KMS Toeplitz Inverses

This module develops reusable matrix algebra for $2 \times 2$ nonsplit quadratic torus embeddings
$\iota_\tau(a, b) = \begin{pmatrix} a & b\tau \\ b & a \end{pmatrix}$ over a commutative ring $R$,
their diagonalization over split quadratic extensions, Bruhat–Iwasawa factorization
$\mathrm{GL}_2(F) = B(F)\,\iota_\tau(E^\times)$ and intersection $B(F) \cap \iota_\tau(E^\times) =
F^\times$ when $\tau$ is a nonsquare in a field $F$, local integral-basis and lower-unipotent
Iwasawa matrix factorizations, and the exact tridiagonal inverse of the Kac–Murdock–Szegő Toeplitz
matrix $A_{i, l} = y^{|i - l|}$ together with the resulting linear-system sum-of-coefficients
identity.

## Main declarations

- **Toric embedding**: `AutomorphicForm.toricMatrix`, `AutomorphicForm.toricMatrix_one`,
  `AutomorphicForm.toricMatrix_mul`, `AutomorphicForm.toricMatrix_add`,
  `AutomorphicForm.toricMatrix_smul`, `AutomorphicForm.det_toricMatrix`,
  `AutomorphicForm.vecMul_e1_toricMatrix`.
- **Split diagonalization**: `AutomorphicForm.splitBasisMatrix`,
  `AutomorphicForm.det_splitBasisMatrix`, `AutomorphicForm.toricMatrix_mul_splitBasisMatrix`,
  `AutomorphicForm.inv_splitBasisMatrix_mul_toricMatrix_mul`,
  `AutomorphicForm.vecMul_e1_toricMatrix_mul_splitBasisMatrix`.
- **Bruhat–Iwasawa torus factorization**: `AutomorphicForm.toricMatrix_det_ne_zero`,
  `AutomorphicForm.upperTri_inter_toricMatrix`,
  `AutomorphicForm.exists_upperTri_mul_toricMatrix`,
  `AutomorphicForm.exists_toricMatrix_det_ne_zero`,
  `AutomorphicForm.exists_toricMatrix_det_eq_zero`.
- **Local integral-basis and lower-unipotent factorizations**:
  `AutomorphicForm.integralBasisMatrix`, `AutomorphicForm.det_integralBasisMatrix`,
  `AutomorphicForm.vecMul_integralBasisMatrix`, `AutomorphicForm.lowerUnipotentGL2`,
  `AutomorphicForm.det_lowerUnipotentGL2`,
  `AutomorphicForm.lowerUnipotentGL2_pow_mul_diag_of_le`,
  `AutomorphicForm.lowerUnipotentGL2_pow_mul_diag_of_lt`.
- **Kac–Murdock–Szegő Toeplitz inverse**: `AutomorphicForm.kmsToeplitz`,
  `AutomorphicForm.kmsTridiag`, `AutomorphicForm.kmsTridiag_mul_kmsToeplitz`,
  `AutomorphicForm.kmsToeplitz_mul_kmsTridiag`,
  `AutomorphicForm.one_sub_sq_mul_sum_eq_of_kms_system`,
  `AutomorphicForm.sum_eq_of_kms_system`.
-/

@[expose] public section

namespace AutomorphicForm

/-! ### Nonsplit Quadratic Torus Embedding -/

section ToricMatrix

variable {R : Type*}

/-- Nonsplit quadratic torus embedding matrix
$\iota_\tau(a, b) = \begin{pmatrix} a & b\tau \\ b & a \end{pmatrix}$ over a commutative ring. -/
def toricMatrix [CommRing R] (τ a b : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a
    | 0, 1 => b * τ
    | 1, 0 => b
    | 1, 1 => a

/-- Definitional equation for `AutomorphicForm.toricMatrix`. -/
lemma toricMatrix_def [CommRing R] (τ a b : R) :
    toricMatrix τ a b =
      Matrix.of (fun i j : Fin 2 ↦
        match i, j with | 0, 0 => a | 0, 1 => b * τ | 1, 0 => b | 1, 1 => a) := rfl

@[simp, grind =] lemma toricMatrix_zero_zero [CommRing R] (τ a b : R) :
    toricMatrix τ a b 0 0 = a := rfl
@[simp, grind =] lemma toricMatrix_zero_one [CommRing R] (τ a b : R) :
    toricMatrix τ a b 0 1 = b * τ := rfl
@[simp, grind =] lemma toricMatrix_one_zero [CommRing R] (τ a b : R) :
    toricMatrix τ a b 1 0 = b := rfl
@[simp, grind =] lemma toricMatrix_one_one [CommRing R] (τ a b : R) :
    toricMatrix τ a b 1 1 = a := rfl

/-- The toric embedding sends $(1, 0)$ to the $2 \times 2$ identity matrix. -/
@[simp, grind =]
theorem toricMatrix_one [CommRing R] (τ : R) : toricMatrix τ 1 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The toric embedding sends $(0, 0)$ to the zero matrix. -/
@[simp, grind =]
lemma toricMatrix_zero [CommRing R] (τ : R) : toricMatrix τ 0 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Additivity of `AutomorphicForm.toricMatrix` in $(a, b)$. -/
theorem toricMatrix_add [CommRing R] (τ a₁ b₁ a₂ b₂ : R) :
    toricMatrix τ a₁ b₁ + toricMatrix τ a₂ b₂ = toricMatrix τ (a₁ + a₂) (b₁ + b₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [add_mul]

/-- Scalar multiplication of `AutomorphicForm.toricMatrix` in $(a, b)$. -/
theorem toricMatrix_smul [CommRing R] (τ c a b : R) :
    c • toricMatrix τ a b = toricMatrix τ (c * a) (c * b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_assoc]

/-- Multiplicativity of the quadratic torus embedding:
$\iota_\tau(a_1, b_1)\,\iota_\tau(a_2, b_2) =
\iota_\tau(a_1 a_2 + b_1 b_2 \tau, a_1 b_2 + b_1 a_2)$. -/
theorem toricMatrix_mul [CommRing R] (τ a₁ b₁ a₂ b₂ : R) :
    toricMatrix τ a₁ b₁ * toricMatrix τ a₂ b₂ =
      toricMatrix τ (a₁ * a₂ + b₁ * b₂ * τ) (a₁ * b₂ + b₁ * a₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> (simp [Matrix.mul_apply, Fin.sum_univ_two]; ring)

/-- The determinant of `AutomorphicForm.toricMatrix τ a b` is the relative quadratic norm
$a^2 - \tau b^2$. -/
@[simp, grind =]
theorem det_toricMatrix [CommRing R] (τ a b : R) :
    (toricMatrix τ a b).det = a ^ 2 - τ * b ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [toricMatrix_zero_zero, toricMatrix_zero_one, toricMatrix_one_zero,
    toricMatrix_one_one]
  ring

/-- Right action of `AutomorphicForm.toricMatrix τ a b` on the row vector $(0, 1)$ gives
$(b, a)$. -/
@[simp, grind =]
theorem vecMul_e1_toricMatrix [CommRing R] (τ a b : R) :
    Matrix.vecMul ![0, 1] (toricMatrix τ a b) = ![b, a] := by
  ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

end ToricMatrix

/-! ### Split Diagonalization of the Toric Embedding -/

section SplitDiagonalization

variable {R : Type*}

/-- Split eigenbasis matrix $\begin{pmatrix} \theta & -\theta \\ 1 & 1 \end{pmatrix}$ diagonalizing
`AutomorphicForm.toricMatrix τ a b` whenever $\theta^2 = \tau$. -/
def splitBasisMatrix [CommRing R] (θ : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    match i, j with | 0, 0 => θ | 0, 1 => -θ | 1, 0 => 1 | 1, 1 => 1

/-- Definitional equation for `AutomorphicForm.splitBasisMatrix`. -/
lemma splitBasisMatrix_def [CommRing R] (θ : R) :
    splitBasisMatrix θ =
      Matrix.of (fun i j : Fin 2 ↦
        match i, j with | 0, 0 => θ | 0, 1 => -θ | 1, 0 => 1 | 1, 1 => 1) := rfl

@[simp, grind =] lemma splitBasisMatrix_zero_zero [CommRing R] (θ : R) :
    splitBasisMatrix θ 0 0 = θ := rfl
@[simp, grind =] lemma splitBasisMatrix_zero_one [CommRing R] (θ : R) :
    splitBasisMatrix θ 0 1 = -θ := rfl
@[simp, grind =] lemma splitBasisMatrix_one_zero [CommRing R] (θ : R) :
    splitBasisMatrix θ 1 0 = 1 := rfl
@[simp, grind =] lemma splitBasisMatrix_one_one [CommRing R] (θ : R) :
    splitBasisMatrix θ 1 1 = 1 := rfl

/-- The determinant of `AutomorphicForm.splitBasisMatrix θ` is $2\theta$. -/
@[simp, grind =]
theorem det_splitBasisMatrix [CommRing R] (θ : R) :
    (splitBasisMatrix θ).det = 2 * θ := by
  rw [Matrix.det_fin_two]
  simp only [splitBasisMatrix_zero_zero, splitBasisMatrix_zero_one, splitBasisMatrix_one_zero,
    splitBasisMatrix_one_one]
  ring

/-- Eigenbasis intertwining identity
$\iota_\tau(a, b)\,S_\theta = S_\theta\,\mathrm{diag}(a + b\theta, a - b\theta)$
whenever $\theta^2 = \tau$. -/
theorem toricMatrix_mul_splitBasisMatrix [CommRing R] {τ θ : R} (hθ : θ ^ 2 = τ) (a b : R) :
    toricMatrix τ a b * splitBasisMatrix θ =
      splitBasisMatrix θ * Matrix.diagonal ![a + b * θ, a - b * θ] := by
  ext i j; fin_cases i <;> fin_cases j <;> (simp [Matrix.mul_apply, Fin.sum_univ_two, ← hθ]; ring)

/-- Conjugation diagonalization over a field $K$: whenever $\theta^2 = \tau$ and $2\theta \ne 0$,
$S_\theta^{-1}\,\iota_\tau(a, b)\,S_\theta = \mathrm{diag}(a + b\theta, a - b\theta)$. -/
theorem inv_splitBasisMatrix_mul_toricMatrix_mul {K : Type*} [Field K] {τ θ : K}
    (hθ : θ ^ 2 = τ) (h2θ : 2 * θ ≠ 0) (a b : K) :
    (splitBasisMatrix θ)⁻¹ * toricMatrix τ a b * splitBasisMatrix θ =
      Matrix.diagonal ![a + b * θ, a - b * θ] := by
  have hunit : IsUnit (splitBasisMatrix θ).det := by
    rw [det_splitBasisMatrix]; exact isUnit_iff_ne_zero.mpr h2θ
  calc
    (splitBasisMatrix θ)⁻¹ * toricMatrix τ a b * splitBasisMatrix θ
        = (splitBasisMatrix θ)⁻¹ * (toricMatrix τ a b * splitBasisMatrix θ) := by
            rw [Matrix.mul_assoc]
    _ = (splitBasisMatrix θ)⁻¹ *
          (splitBasisMatrix θ * Matrix.diagonal ![a + b * θ, a - b * θ]) := by
            rw [toricMatrix_mul_splitBasisMatrix hθ]
    _ = ((splitBasisMatrix θ)⁻¹ * splitBasisMatrix θ) *
          Matrix.diagonal ![a + b * θ, a - b * θ] := by rw [Matrix.mul_assoc]
    _ = Matrix.diagonal ![a + b * θ, a - b * θ] := by
          rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]

/-- Right action of $\iota_\tau(a, b)\,S_\theta$ on the row vector $(0, 1)$ gives
$(a + b\theta, a - b\theta)$. -/
theorem vecMul_e1_toricMatrix_mul_splitBasisMatrix [CommRing R] (τ θ a b : R) :
    Matrix.vecMul ![0, 1] (toricMatrix τ a b * splitBasisMatrix θ) =
      ![a + b * θ, a - b * θ] := by
  rw [← Matrix.vecMul_vecMul, vecMul_e1_toricMatrix]
  ext j; fin_cases j <;> (simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring)

end SplitDiagonalization

/-! ### Bruhat–Iwasawa Factorization for a Nonsplit Quadratic Torus -/

section TorusFactorization

variable {F : Type*} [Field F]

/-- Over a field $F$ with nonsquare $\tau$, every nonzero pair $(a, b)$ produces a matrix
`AutomorphicForm.toricMatrix τ a b` of nonzero determinant. -/
theorem toricMatrix_det_ne_zero {τ a b : F} (hτ : ¬ IsSquare τ) (hab : a ≠ 0 ∨ b ≠ 0) :
    (toricMatrix τ a b).det ≠ 0 := by
  rw [det_toricMatrix]
  intro hzero
  have hsq : a ^ 2 = τ * b ^ 2 := sub_eq_zero.mp hzero
  by_cases hb : b = 0
  · subst hb
    have ha : a = 0 := by
      rw [zero_pow two_ne_zero, mul_zero] at hsq
      exact (pow_eq_zero_iff two_ne_zero).mp hsq
    rcases hab with h | h
    · exact h ha
    · exact h rfl
  · apply hτ
    refine ⟨a / b, ?_⟩
    rw [div_mul_div_comm, ← sq, ← sq, hsq, mul_div_cancel_right₀ _ (pow_ne_zero 2 hb)]

/-- Intersection $B(F) \cap \iota_\tau(E^\times) = F^\times$: if `AutomorphicForm.toricMatrix τ a b`
is upper triangular, then $b = 0$ and the matrix is scalar $a \cdot I_2$. -/
theorem upperTri_inter_toricMatrix {R : Type*} [CommRing R] {τ a b : R}
    (h10 : toricMatrix τ a b 1 0 = 0) :
    b = 0 ∧ toricMatrix τ a b = a • (1 : Matrix (Fin 2) (Fin 2) R) := by
  have hb : b = 0 := h10
  refine ⟨hb, ?_⟩
  subst hb
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Bruhat–Iwasawa factorization $\mathrm{GL}_2(F) = B(F)\,\iota_\tau(E^\times)$: for any nonsquare
$\tau \in F$ and invertible $g \in M_2(F)$, there exist an invertible upper-triangular matrix $b$
and $(x, y) \ne (0, 0)$ such that $g = b\,\iota_\tau(x, y)$. -/
theorem exists_upperTri_mul_toricMatrix {τ : F} (hτ : ¬ IsSquare τ)
    {g : Matrix (Fin 2) (Fin 2) F} (hg : g.det ≠ 0) :
    ∃ (b : Matrix (Fin 2) (Fin 2) F) (x y : F),
      b 1 0 = 0 ∧ b.det ≠ 0 ∧ (x ≠ 0 ∨ y ≠ 0) ∧ g = b * toricMatrix τ x y := by
  have hxy : g 1 1 ≠ 0 ∨ g 1 0 ≠ 0 := by
    by_contra h
    push Not at h
    rcases h with ⟨h11, h10⟩
    apply hg
    rw [Matrix.det_fin_two, h11, h10]
    ring
  set T : Matrix (Fin 2) (Fin 2) F := toricMatrix τ (g 1 1) (g 1 0)
  have hTdet : T.det ≠ 0 := toricMatrix_det_ne_zero hτ hxy
  have hTunit : IsUnit T.det := isUnit_iff_ne_zero.mpr hTdet
  set b : Matrix (Fin 2) (Fin 2) F := g * T⁻¹
  have hb_mul : b * T = g := by
    dsimp [b]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hTunit, Matrix.mul_one]
  have hb_det : b.det ≠ 0 := by
    intro hbd
    apply hg
    rw [← hb_mul, Matrix.det_mul, hbd, zero_mul]
  have hb10 : b 1 0 = 0 := by
    have hinv : T⁻¹ = (T.det)⁻¹ • Matrix.of (fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => g 1 1
        | 0, 1 => -(g 1 0 * τ)
        | 1, 0 => -g 1 0
        | 1, 1 => g 1 1) := by
      rw [Matrix.inv_def, Matrix.adjugate_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [T]
    dsimp [b]
    rw [hinv, Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.of_apply, smul_eq_mul]
    ring
  exact ⟨b, g 1 1, g 1 0, hb10, hb_det, hxy, hb_mul.symm⟩

/-- Non-vacuity witness: over $\mathbb{Q}$ with $\tau = 2$, `toricMatrix 2 1 0` has nonzero
determinant. -/
theorem exists_toricMatrix_det_ne_zero :
    ∃ (a b : ℚ), (toricMatrix (2 : ℚ) a b).det ≠ 0 :=
  ⟨1, 0, by norm_num [det_toricMatrix]⟩

/-- Non-tautology witness: over $\mathbb{Q}$ with $\tau = 1$, `toricMatrix 1 1 1` is nonzero with
zero determinant. -/
theorem exists_toricMatrix_det_eq_zero :
    ∃ (τ a b : ℚ), (a ≠ 0 ∨ b ≠ 0) ∧ (toricMatrix τ a b).det = 0 :=
  ⟨1, 1, 1, Or.inl one_ne_zero, by norm_num [det_toricMatrix]⟩

end TorusFactorization

/-! ### Local Integral-Basis and Lower-Unipotent Iwasawa Factorizations -/

section LocalIwasawaFactorization

/-- Local integral-basis change matrix
$\begin{pmatrix} u^{-1} & -u_0 / u \\ 0 & 1 \end{pmatrix}$ over a field $F$. -/
def integralBasisMatrix {F : Type*} [Field F] (u₀ u : F) : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => u⁻¹
    | 0, 1 => -u₀ / u
    | 1, 0 => 0
    | 1, 1 => 1

/-- Definitional equation for `AutomorphicForm.integralBasisMatrix`. -/
lemma integralBasisMatrix_def {F : Type*} [Field F] (u₀ u : F) :
    integralBasisMatrix u₀ u =
      Matrix.of (fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => u⁻¹
        | 0, 1 => -u₀ / u
        | 1, 0 => 0
        | 1, 1 => 1) := rfl

@[simp, grind =]
lemma integralBasisMatrix_zero_zero {F : Type*} [Field F] (u₀ u : F) :
    integralBasisMatrix u₀ u 0 0 = u⁻¹ := rfl

@[simp, grind =]
lemma integralBasisMatrix_zero_one {F : Type*} [Field F] (u₀ u : F) :
    integralBasisMatrix u₀ u 0 1 = -u₀ / u := rfl

@[simp, grind =]
lemma integralBasisMatrix_one_zero {F : Type*} [Field F] (u₀ u : F) :
    integralBasisMatrix u₀ u 1 0 = 0 := rfl

@[simp, grind =]
lemma integralBasisMatrix_one_one {F : Type*} [Field F] (u₀ u : F) :
    integralBasisMatrix u₀ u 1 1 = 1 := rfl

/-- The determinant of `AutomorphicForm.integralBasisMatrix u₀ u` is $u^{-1}$. -/
@[simp, grind =]
theorem det_integralBasisMatrix {F : Type*} [Field F] (u₀ u : F) :
    (integralBasisMatrix u₀ u).det = u⁻¹ := by
  rw [Matrix.det_fin_two]
  simp only [integralBasisMatrix_zero_zero, integralBasisMatrix_zero_one,
    integralBasisMatrix_one_zero, integralBasisMatrix_one_one]
  ring

/-- Right action of `AutomorphicForm.integralBasisMatrix u₀ u` on $(t_1, t_2)$ produces
$(t_1 / u, t_2 - u_0 t_1 / u)$. -/
@[simp, grind =]
theorem vecMul_integralBasisMatrix {F : Type*} [Field F] (u₀ u t₁ t₂ : F) :
    Matrix.vecMul ![t₁, t₂] (integralBasisMatrix u₀ u) = ![t₁ / u, t₂ - u₀ * t₁ / u] := by
  ext j
  fin_cases j
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, div_eq_mul_inv]
  · simp only [Fin.mk_one, Fin.isValue, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, integralBasisMatrix_zero_one,
      integralBasisMatrix_one_one, mul_one]
    ring

/-- Lower-unipotent $2 \times 2$ matrix $\begin{pmatrix} 1 & 0 \\ x & 1 \end{pmatrix}$. -/
def lowerUnipotentGL2 {R : Type*} [Zero R] [One R] (x : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => x
    | 1, 1 => 1

/-- Definitional equation for `AutomorphicForm.lowerUnipotentGL2`. -/
lemma lowerUnipotentGL2_def {R : Type*} [Zero R] [One R] (x : R) :
    lowerUnipotentGL2 x =
      Matrix.of (fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => 1
        | 0, 1 => 0
        | 1, 0 => x
        | 1, 1 => 1) := rfl

@[simp, grind =]
lemma lowerUnipotentGL2_zero_zero {R : Type*} [Zero R] [One R] (x : R) :
    lowerUnipotentGL2 x 0 0 = 1 := rfl

@[simp, grind =]
lemma lowerUnipotentGL2_zero_one {R : Type*} [Zero R] [One R] (x : R) :
    lowerUnipotentGL2 x 0 1 = 0 := rfl

@[simp, grind =]
lemma lowerUnipotentGL2_one_zero {R : Type*} [Zero R] [One R] (x : R) :
    lowerUnipotentGL2 x 1 0 = x := rfl

@[simp, grind =]
lemma lowerUnipotentGL2_one_one {R : Type*} [Zero R] [One R] (x : R) :
    lowerUnipotentGL2 x 1 1 = 1 := rfl

/-- At $x = 0$, `AutomorphicForm.lowerUnipotentGL2` is the identity matrix. -/
@[simp, grind =]
lemma lowerUnipotentGL2_zero {R : Type*} [Semiring R] :
    lowerUnipotentGL2 (0 : R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Lower-unipotent multiplication law. -/
@[simp, grind =]
theorem lowerUnipotentGL2_mul {R : Type*} [Semiring R] (x y : R) :
    lowerUnipotentGL2 x * lowerUnipotentGL2 y = lowerUnipotentGL2 (x + y) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- The determinant of `AutomorphicForm.lowerUnipotentGL2 x` is $1$. -/
@[simp, grind =]
theorem det_lowerUnipotentGL2 {R : Type*} [CommRing R] (x : R) :
    (lowerUnipotentGL2 x).det = 1 := by
  rw [Matrix.det_fin_two]
  simp

/-- Iwasawa commutation for $i \le l$:
$\begin{pmatrix} 1 & 0 \\ \varpi^l & 1 \end{pmatrix} \mathrm{diag}(1, \varpi^i) =
\mathrm{diag}(1, \varpi^i) \begin{pmatrix} 1 & 0 \\ \varpi^{l - i} & 1 \end{pmatrix}$. -/
theorem lowerUnipotentGL2_pow_mul_diag_of_le {R : Type*} [CommRing R] (ϖ : R) {i l : ℕ}
    (hil : i ≤ l) :
    lowerUnipotentGL2 (ϖ ^ l) * Matrix.diagonal ![1, ϖ ^ i] =
      Matrix.diagonal ![1, ϖ ^ i] * lowerUnipotentGL2 (ϖ ^ (l - i)) := by
  ext r c
  fin_cases r <;> fin_cases c
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, Matrix.mul_apply, Fin.sum_univ_two,
      lowerUnipotentGL2_one_zero, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq,
      one_ne_zero, not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero, lowerUnipotentGL2_one_one,
      lowerUnipotentGL2_zero_zero, zero_add]
    rw [← pow_add, Nat.add_sub_of_le hil]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Iwasawa factorization for $l < i$:
$\begin{pmatrix} 1 & 0 \\ \varpi^l & 1 \end{pmatrix} \mathrm{diag}(1, \varpi^i) =
\begin{pmatrix} \varpi^{i - l} & 1 \\ 0 & \varpi^l \end{pmatrix}
\begin{pmatrix} 0 & -1 \\ 1 & \varpi^{i - l} \end{pmatrix}$. -/
theorem lowerUnipotentGL2_pow_mul_diag_of_lt {R : Type*} [CommRing R] (ϖ : R) {i l : ℕ}
    (hli : l < i) :
    lowerUnipotentGL2 (ϖ ^ l) * Matrix.diagonal ![1, ϖ ^ i] =
      upperTriGL2 (ϖ ^ (i - l)) 1 (ϖ ^ l) *
        Matrix.of (fun r c : Fin 2 ↦
          match r, c with
          | 0, 0 => (0 : R)
          | 0, 1 => -1
          | 1, 0 => 1
          | 1, 1 => ϖ ^ (i - l)) := by
  ext r c
  fin_cases r <;> fin_cases c
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two,
      lowerUnipotentGL2_zero_zero, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one,
      not_false_eq_true, lowerUnipotentGL2_zero_one, Matrix.diagonal_apply_eq,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, add_zero, upperTriGL2_zero_zero,
      Matrix.of_apply, upperTriGL2_zero_one, mul_neg, mul_one, one_mul]
    ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp only [Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      lowerUnipotentGL2_one_zero, lowerUnipotentGL2_one_one,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul,
      upperTriGL2_one_zero, Matrix.of_apply, upperTriGL2_one_one, mul_neg,
      Matrix.diagonal_apply, zero_ne_one, ite_false, ite_true, mul_zero, zero_add]
    rw [← pow_add, Nat.add_sub_of_le hli.le]
    ring

end LocalIwasawaFactorization

/-! ### Kac–Murdock–Szegő Toeplitz Matrix and Exact Tridiagonal Inverse -/

section KMSToeplitz

open Finset

private lemma int_natAbs_sub_symm (a b : ℤ) : Int.natAbs (a - b) = Int.natAbs (b - a) := by
  rw [← Int.natAbs_neg, neg_sub]

private lemma int_natAbs_sub_nat_cast (a b : ℕ) :
    Int.natAbs ((a : ℤ) - (b : ℤ)) = if a ≤ b then b - a else a - b := by
  split_ifs with h
  · have : (a : ℤ) - (b : ℤ) = -((b - a : ℕ) : ℤ) := by omega
    rw [this, Int.natAbs_neg, Int.natAbs_natCast]
  · have : (a : ℤ) - (b : ℤ) = ((a - b : ℕ) : ℤ) := by omega
    rw [this, Int.natAbs_natCast]

private lemma int_natAbs_sub_eq_sub_left {a b : ℕ} (h : a ≤ b) :
    Int.natAbs ((a : ℤ) - (b : ℤ)) = b - a := by
  rw [int_natAbs_sub_nat_cast, ite_eq_left h]

private lemma int_natAbs_sub_eq_sub_right {a b : ℕ} (h : b ≤ a) :
    Int.natAbs ((a : ℤ) - (b : ℤ)) = a - b := by
  rw [int_natAbs_sub_symm, int_natAbs_sub_eq_sub_left h]

/-- The $(r + 1) \times (r + 1)$ Kac–Murdock–Szegő Toeplitz matrix
$A_{i, l} = y^{|i - l|}$ over a commutative ring $R$. -/
def kmsToeplitz {R : Type*} [CommRing R] (r : ℕ) (y : R) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  Matrix.of fun i l ↦ y ^ Int.natAbs ((i : ℤ) - l)

/-- Definitional equation for `AutomorphicForm.kmsToeplitz`. -/
lemma kmsToeplitz_def {R : Type*} [CommRing R] (r : ℕ) (y : R) :
    kmsToeplitz r y = Matrix.of fun i l : Fin (r + 1) ↦ y ^ Int.natAbs ((i : ℤ) - l) := rfl

@[simp, grind =]
lemma kmsToeplitz_apply {R : Type*} [CommRing R] (r : ℕ) (y : R) (i l : Fin (r + 1)) :
    kmsToeplitz r y i l = y ^ Int.natAbs ((i : ℤ) - l) := rfl

/-- The $(r + 1) \times (r + 1)$ symmetric tridiagonal matrix scaled inverse to
`AutomorphicForm.kmsToeplitz r y` (for $r \ge 1$): diagonal entries $1$ at indices $0$ and $r$
and $1 + y^2$ at interior indices, super/subdiagonal entries $-y$, and $0$ elsewhere. -/
def kmsTridiag {R : Type*} [CommRing R] (r : ℕ) (y : R) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  Matrix.of fun i l ↦
    if i = l then
      if i = 0 ∨ i = Fin.last r then 1 else 1 + y ^ 2
    else if Int.natAbs ((i : ℤ) - l) = 1 then
      -y
    else
      0

/-- Definitional equation for `AutomorphicForm.kmsTridiag`. -/
lemma kmsTridiag_def {R : Type*} [CommRing R] (r : ℕ) (y : R) :
    kmsTridiag r y =
      Matrix.of fun i l : Fin (r + 1) ↦
        if i = l then
          if i = 0 ∨ i = Fin.last r then 1 else 1 + y ^ 2
        else if Int.natAbs ((i : ℤ) - l) = 1 then
          -y
        else
          0 := rfl

@[simp, grind =]
lemma kmsTridiag_apply {R : Type*} [CommRing R] (r : ℕ) (y : R) (i l : Fin (r + 1)) :
    kmsTridiag r y i l =
      if i = l then
        if i = 0 ∨ i = Fin.last r then 1 else 1 + y ^ 2
      else if Int.natAbs ((i : ℤ) - l) = 1 then
        -y
      else
        0 := rfl

/-- Symmetry of `AutomorphicForm.kmsToeplitz`. -/
lemma kmsToeplitz_transpose {R : Type*} [CommRing R] (r : ℕ) (y : R) :
    (kmsToeplitz r y).transpose = kmsToeplitz r y := by
  ext i l
  simp only [Matrix.transpose_apply, kmsToeplitz_apply]
  rw [int_natAbs_sub_symm]

/-- Symmetry of `AutomorphicForm.kmsTridiag`. -/
lemma kmsTridiag_transpose {R : Type*} [CommRing R] (r : ℕ) (y : R) :
    (kmsTridiag r y).transpose = kmsTridiag r y := by
  ext i l
  simp only [Matrix.transpose_apply, kmsTridiag_apply]
  by_cases hil : i = l
  · subst hil; simp
  · have hli : l ≠ i := fun h ↦ hil h.symm
    rw [ite_eq_right (fun h ↦ (hil h).elim), ite_eq_right (fun h ↦ (hli h).elim),
      int_natAbs_sub_symm]

private lemma kms_interior_cancel {R : Type*} [CommRing R] (y : R) (d : ℕ) :
    (1 + y ^ 2) * y ^ (d + 1) - y * y ^ (d + 2) - y * y ^ d = 0 := by
  rw [pow_add, pow_add, pow_one]; ring

private lemma kmsTridiag_row_zero_sum {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r) (y : R)
    (f : Fin (r + 1) → R) :
    ∑ k : Fin (r + 1), kmsTridiag r y 0 k * f k = f 0 - y * f ⟨1, by omega⟩ := by
  let idx1 : Fin (r + 1) := ⟨1, by omega⟩
  have h1_ne : idx1 ≠ 0 := fun h ↦ by simpa [idx1] using congrArg Fin.val h
  have hpair : ∑ k : Fin (r + 1), kmsTridiag r y 0 k * f k =
      kmsTridiag r y 0 0 * f 0 + kmsTridiag r y 0 idx1 * f idx1 := by
    rw [← Finset.sum_subset (Finset.subset_univ ({0, idx1} : Finset (Fin (r + 1))))]
    · rw [Finset.sum_pair h1_ne.symm]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hk0 : k.val ≠ 0 := fun hv ↦ hk.1 (Fin.ext hv)
      have hk1 : k.val ≠ 1 := fun hv ↦ hk.2 (Fin.ext (by simpa [idx1] using hv))
      have habs : Int.natAbs (((0 : Fin (r + 1)) : ℤ) - (k : ℤ)) ≠ 1 := by
        rw [Fin.val_zero, int_natAbs_sub_eq_sub_left (Nat.zero_le _)]; omega
      rw [kmsTridiag_apply, ite_eq_right (fun h ↦ (hk.1 h.symm).elim),
        ite_eq_right (fun h ↦ (habs h).elim), zero_mul]
  have hdiag : kmsTridiag r y 0 0 = 1 := by simp [kmsTridiag_apply]
  have hoff : kmsTridiag r y 0 idx1 = -y := by
    have habs1 : Int.natAbs (((0 : Fin (r + 1)) : ℤ) - (idx1 : ℤ)) = 1 := by
      rw [Fin.val_zero, int_natAbs_sub_eq_sub_left (Nat.zero_le _)]; simp [idx1]
    rw [kmsTridiag_apply, ite_eq_right (fun h ↦ (h1_ne.symm h).elim), ite_eq_left habs1]
  rw [hpair, hdiag, hoff]; ring

private lemma kmsTridiag_row_last_sum {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r) (y : R)
    (f : Fin (r + 1) → R) :
    ∑ k : Fin (r + 1), kmsTridiag r y (Fin.last r) k * f k =
      f (Fin.last r) - y * f ⟨r - 1, by omega⟩ := by
  let idxp : Fin (r + 1) := ⟨r - 1, by omega⟩
  have hprev_ne : idxp ≠ Fin.last r := fun h ↦ by
    have := congrArg Fin.val h; simp only [Fin.val_last, idxp] at this; omega
  have hpair : ∑ k : Fin (r + 1), kmsTridiag r y (Fin.last r) k * f k =
      kmsTridiag r y (Fin.last r) (Fin.last r) * f (Fin.last r) +
        kmsTridiag r y (Fin.last r) idxp * f idxp := by
    rw [← Finset.sum_subset
      (Finset.subset_univ ({Fin.last r, idxp} : Finset (Fin (r + 1))))]
    · rw [Finset.sum_pair hprev_ne.symm]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hkr : k.val ≠ r := fun hv ↦ hk.1 (Fin.ext (by simpa [Fin.val_last] using hv))
      have hkm : k.val ≠ r - 1 := fun hv ↦ hk.2 (Fin.ext (by simpa [idxp] using hv))
      have habs : Int.natAbs (((Fin.last r : Fin (r + 1)) : ℤ) - (k : ℤ)) ≠ 1 := by
        rw [Fin.val_last, int_natAbs_sub_eq_sub_right (Nat.lt_succ_iff.mp k.isLt)]; omega
      rw [kmsTridiag_apply, ite_eq_right (fun h ↦ (hk.1 h.symm).elim),
        ite_eq_right (fun h ↦ (habs h).elim), zero_mul]
  have hdiag : kmsTridiag r y (Fin.last r) (Fin.last r) = 1 := by simp [kmsTridiag_apply]
  have hoff : kmsTridiag r y (Fin.last r) idxp = -y := by
    have habs : Int.natAbs (((Fin.last r : Fin (r + 1)) : ℤ) - (idxp : ℤ)) = 1 := by
      rw [Fin.val_last, int_natAbs_sub_eq_sub_right (by dsimp [idxp]; omega)]
      dsimp [idxp]; omega
    rw [kmsTridiag_apply, ite_eq_right (fun h ↦ (hprev_ne.symm h).elim), ite_eq_left habs]
  rw [hpair, hdiag, hoff]; ring

private lemma kmsTridiag_row_interior_sum {R : Type*} [CommRing R] {r : ℕ} (y : R)
    {i : Fin (r + 1)} (hi0 : i ≠ 0) (hir : i ≠ Fin.last r) (f : Fin (r + 1) → R) :
    ∑ k : Fin (r + 1), kmsTridiag r y i k * f k =
      (1 + y ^ 2) * f i - y * f ⟨i.val - 1, by omega⟩ - y * f ⟨i.val + 1, by
        have h1 : i.val ≠ r := fun hv ↦ hir (Fin.ext (by simpa [Fin.val_last] using hv))
        omega⟩ := by
  have hi_pos : 0 < i.val := Nat.pos_of_ne_zero (fun hv ↦ hi0 (Fin.ext hv))
  have hi_lt : i.val < r := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt)
    (fun hv ↦ hir (Fin.ext (by simpa [Fin.val_last] using hv)))
  let iprev : Fin (r + 1) := ⟨i.val - 1, by omega⟩
  let inext : Fin (r + 1) := ⟨i.val + 1, by omega⟩
  have h1 : i ≠ iprev := fun h ↦ by have := congrArg Fin.val h; dsimp [iprev] at this; omega
  have h2 : i ≠ inext := fun h ↦ by have := congrArg Fin.val h; dsimp [inext] at this; omega
  have h3 : iprev ≠ inext := fun h ↦ by
    have := congrArg Fin.val h; dsimp [iprev, inext] at this; omega
  have htriple : ∑ k : Fin (r + 1), kmsTridiag r y i k * f k =
      kmsTridiag r y i i * f i + kmsTridiag r y i iprev * f iprev +
        kmsTridiag r y i inext * f inext := by
    rw [← Finset.sum_subset (Finset.subset_univ ({i, iprev, inext} : Finset (Fin (r + 1))))]
    · rw [Finset.sum_insert (by simp [h1, h2]), Finset.sum_pair h3, add_assoc]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hki : k.val ≠ i.val := fun hv ↦ hk.1 (Fin.ext hv)
      have hkp : k.val ≠ i.val - 1 := fun hv ↦ hk.2.1 (Fin.ext (by simpa [iprev] using hv))
      have hkn : k.val ≠ i.val + 1 := fun hv ↦ hk.2.2 (Fin.ext (by simpa [inext] using hv))
      have habs : Int.natAbs ((i : ℤ) - (k : ℤ)) ≠ 1 := by
        rw [int_natAbs_sub_nat_cast]; split_ifs <;> omega
      rw [kmsTridiag_apply, ite_eq_right (fun h ↦ (hk.1 h.symm).elim),
        ite_eq_right (fun h ↦ (habs h).elim), zero_mul]
  have hdiag : kmsTridiag r y i i = 1 + y ^ 2 := by
    rw [kmsTridiag_apply, ite_eq_left rfl,
      ite_eq_right (fun h ↦ by cases h with | inl h => exact hi0 h | inr h => exact hir h)]
  have hprev : kmsTridiag r y i iprev = -y := by
    have habs : Int.natAbs ((i : ℤ) - (iprev : ℤ)) = 1 := by
      rw [int_natAbs_sub_eq_sub_right (by dsimp [iprev]; omega)]; dsimp [iprev]; omega
    rw [kmsTridiag_apply, ite_eq_right (fun h ↦ (h1 h).elim), ite_eq_left habs]
  have hnext : kmsTridiag r y i inext = -y := by
    have habs : Int.natAbs ((i : ℤ) - (inext : ℤ)) = 1 := by
      rw [int_natAbs_sub_eq_sub_left (by dsimp [inext]; omega)]; dsimp [inext]; omega
    rw [kmsTridiag_apply, ite_eq_right (fun h ↦ (h2 h).elim), ite_eq_left habs]
  rw [htriple, hdiag, hprev, hnext]; ring

/-- Left scaled inverse identity for the Kac–Murdock–Szegő Toeplitz matrix: for every $r \ge 1$
and every element $y$ of a commutative ring $R$,
`kmsTridiag r y * kmsToeplitz r y = (1 - y ^ 2) • 1`. -/
theorem kmsTridiag_mul_kmsToeplitz {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r) (y : R) :
    kmsTridiag r y * kmsToeplitz r y =
      (1 - y ^ 2) • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) R) := by
  ext i l
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hi0 : i = 0
  · subst hi0
    rw [kmsTridiag_row_zero_sum hr y (fun k ↦ kmsToeplitz r y k l)]
    simp only [kmsToeplitz_apply]
    by_cases hl0 : l = 0
    · subst hl0
      rw [ite_eq_left rfl, mul_one, Fin.val_zero]
      have hd0 : Int.natAbs (((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) = 0 := by simp
      have hd1 : Int.natAbs (((⟨1, by omega⟩ : Fin (r + 1)) : ℤ) - ((0 : ℕ) : ℤ)) = 1 := by
        rw [int_natAbs_sub_eq_sub_right (Nat.zero_le _)]; simp
      rw [hd0, hd1, pow_zero, pow_one]; ring
    · have hl_pos : 1 ≤ l.val := Nat.pos_of_ne_zero (fun hv ↦ hl0 (Fin.ext hv))
      rw [ite_eq_right (fun h ↦ (hl0 h.symm).elim), mul_zero]
      have hd0 : Int.natAbs (((0 : Fin (r + 1)) : ℤ) - (l : ℤ)) = l.val := by
        rw [Fin.val_zero, int_natAbs_sub_eq_sub_left (Nat.zero_le _), Nat.sub_zero]
      have hd1 : Int.natAbs (((⟨1, by omega⟩ : Fin (r + 1)) : ℤ) - (l : ℤ)) = l.val - 1 :=
        int_natAbs_sub_eq_sub_left hl_pos
      rw [hd0, hd1, ← pow_succ', Nat.sub_add_cancel hl_pos, sub_self]
  · by_cases hir : i = Fin.last r
    · subst hir
      rw [kmsTridiag_row_last_sum hr y (fun k ↦ kmsToeplitz r y k l)]
      simp only [kmsToeplitz_apply]
      by_cases hlr : l = Fin.last r
      · subst hlr
        have hd0 : Int.natAbs (((Fin.last r : Fin (r + 1)) : ℤ) -
            ((Fin.last r : Fin (r + 1)) : ℤ)) = 0 := by
          rw [int_natAbs_sub_eq_sub_left le_rfl, Nat.sub_self]
        have hd1 : Int.natAbs (((⟨r - 1, by omega⟩ : Fin (r + 1)) : ℤ) -
            ((Fin.last r : Fin (r + 1)) : ℤ)) = 1 := by
          rw [int_natAbs_sub_eq_sub_left (by simp only [Fin.val_last]; omega), Fin.val_last]
          change r - (r - 1) = 1; omega
        rw [ite_eq_left rfl, mul_one, hd0, hd1, pow_zero, pow_one]; ring
      · have hl_lt : l.val < r := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp l.isLt)
          (fun hv ↦ hlr (Fin.ext (by simpa [Fin.val_last] using hv)))
        rw [ite_eq_right (fun h ↦ (hlr h.symm).elim), mul_zero]
        have hdr : Int.natAbs (((Fin.last r : Fin (r + 1)) : ℤ) - (l : ℤ)) = r - l.val := by
          rw [int_natAbs_sub_eq_sub_right (by rw [Fin.val_last]; exact hl_lt.le), Fin.val_last]
        have hdm : Int.natAbs (((⟨r - 1, by omega⟩ : Fin (r + 1)) : ℤ) - (l : ℤ)) =
            r - l.val - 1 := by
          rw [int_natAbs_sub_eq_sub_right (by change l.val ≤ r - 1; omega)]
          change (r - 1) - l.val = r - l.val - 1; omega
        rw [hdr, hdm, ← pow_succ', Nat.sub_add_cancel (by omega), sub_self]
    · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero (fun hv ↦ hi0 (Fin.ext hv))
      have hi_lt : i.val < r := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt)
        (fun hv ↦ hir (Fin.ext (by simpa [Fin.val_last] using hv)))
      rw [kmsTridiag_row_interior_sum y hi0 hir (fun k ↦ kmsToeplitz r y k l)]
      simp only [kmsToeplitz_apply]
      rcases lt_trichotomy i.val l.val with hlt | heq | hgt
      · rw [ite_eq_right (fun h ↦ by omega), mul_zero]
        rw [int_natAbs_sub_eq_sub_left hlt.le,
          int_natAbs_sub_eq_sub_left (by omega), int_natAbs_sub_eq_sub_left (by omega)]
        change (1 + y ^ 2) * y ^ (l.val - i.val) -
          y * y ^ (l.val - (i.val - 1)) - y * y ^ (l.val - (i.val + 1)) = 0
        set d : ℕ := l.val - i.val - 1
        have hk : l.val - i.val = d + 1 := by omega
        have hk1 : l.val - (i.val - 1) = d + 2 := by omega
        have hk2 : l.val - (i.val + 1) = d := by omega
        rw [hk, hk1, hk2]; exact kms_interior_cancel y d
      · have hil : i = l := Fin.ext heq
        subst hil
        rw [ite_eq_left rfl, mul_one, int_natAbs_sub_eq_sub_left le_rfl, Nat.sub_self,
          int_natAbs_sub_eq_sub_left (by omega), int_natAbs_sub_eq_sub_right (by omega)]
        change (1 + y ^ 2) * y ^ 0 - y * y ^ (i.val - (i.val - 1)) -
          y * y ^ (i.val + 1 - i.val) = 1 - y ^ 2
        have ha : i.val - (i.val - 1) = 1 := by omega
        have hb : i.val + 1 - i.val = 1 := by omega
        rw [ha, hb, pow_zero, pow_one]; ring
      · rw [ite_eq_right (fun h ↦ by omega), mul_zero,
          int_natAbs_sub_eq_sub_right hgt.le,
          int_natAbs_sub_eq_sub_right (by omega), int_natAbs_sub_eq_sub_right (by omega)]
        change (1 + y ^ 2) * y ^ (i.val - l.val) -
          y * y ^ ((i.val - 1) - l.val) - y * y ^ ((i.val + 1) - l.val) = 0
        set d : ℕ := i.val - l.val - 1
        have hk : i.val - l.val = d + 1 := by omega
        have hk1 : (i.val - 1) - l.val = d := by omega
        have hk2 : (i.val + 1) - l.val = d + 2 := by omega
        rw [hk, hk1, hk2, sub_right_comm]; exact kms_interior_cancel y d

/-- Right scaled inverse identity for the Kac–Murdock–Szegő Toeplitz matrix: for every $r \ge 1$
and every element $y$ of a commutative ring $R$,
`kmsToeplitz r y * kmsTridiag r y = (1 - y ^ 2) • 1`. -/
theorem kmsToeplitz_mul_kmsTridiag {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r) (y : R) :
    kmsToeplitz r y * kmsTridiag r y =
      (1 - y ^ 2) • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) R) := by
  have h := congrArg Matrix.transpose (kmsTridiag_mul_kmsToeplitz hr y)
  simpa only [Matrix.transpose_mul, kmsToeplitz_transpose, kmsTridiag_transpose,
    Matrix.transpose_smul, Matrix.transpose_one] using h

private lemma sum_kmsTridiag_row {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r) (y : R)
    (l : Fin (r + 1)) :
    ∑ j : Fin (r + 1), kmsTridiag r y l j =
      if l = 0 ∨ l = Fin.last r then 1 - y else (1 - y) ^ 2 := by
  have hmul : ∑ j : Fin (r + 1), kmsTridiag r y l j =
      ∑ j : Fin (r + 1), kmsTridiag r y l j * 1 :=
    Finset.sum_congr rfl fun _ _ ↦ (mul_one _).symm
  rw [hmul]
  by_cases hl0 : l = 0
  · subst hl0; rw [kmsTridiag_row_zero_sum hr y (fun _ ↦ 1), ite_eq_left (Or.inl rfl), mul_one]
  · by_cases hlr : l = Fin.last r
    · subst hlr; rw [kmsTridiag_row_last_sum hr y (fun _ ↦ 1), ite_eq_left (Or.inr rfl), mul_one]
    · rw [kmsTridiag_row_interior_sum y hl0 hlr (fun _ ↦ 1),
        ite_eq_right (fun h ↦ by cases h with | inl h => exact hl0 h | inr h => exact hlr h)]
      ring

/-- Sum-of-coefficients identity for a Kac–Murdock–Szegő linear system over any commutative ring
$R$: if $\sum_i \alpha_i y^{|l - i|} = U_l$ for all $l \in \mathrm{Fin}(r + 1)$ ($r \ge 1$), then
$(1 - y^2) \sum_i \alpha_i = (1 - y)(U_0 + U_r) + (1 - y)^2 \sum_{0 < l < r} U_l$. -/
theorem one_sub_sq_mul_sum_eq_of_kms_system {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r) (y : R)
    (α U : Fin (r + 1) → R)
    (hU : ∀ l : Fin (r + 1), ∑ i : Fin (r + 1), α i * y ^ Int.natAbs ((l : ℤ) - i) = U l) :
    (1 - y ^ 2) * ∑ i : Fin (r + 1), α i =
      (1 - y) * (U 0 + U (Fin.last r)) +
        (1 - y) ^ 2 * ∑ l ∈ (Finset.univ.erase (0 : Fin (r + 1))).erase (Fin.last r), U l := by
  have hne_end : (0 : Fin (r + 1)) ≠ Fin.last r := fun h ↦ by
    have := congrArg Fin.val h; simp only [Fin.val_zero, Fin.val_last] at this; omega
  have h1 : ∑ l : Fin (r + 1), (∑ j : Fin (r + 1), kmsTridiag r y l j) * U l =
      (1 - y ^ 2) * ∑ i : Fin (r + 1), α i := by
    calc
      ∑ l : Fin (r + 1), (∑ j : Fin (r + 1), kmsTridiag r y l j) * U l
          = ∑ l : Fin (r + 1), ∑ j : Fin (r + 1),
              kmsTridiag r y l j * (∑ i : Fin (r + 1), α i * kmsToeplitz r y l i) := by
                refine Finset.sum_congr rfl fun l _ ↦ ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [← hU l]; simp [kmsToeplitz_apply]
      _ = ∑ l : Fin (r + 1), ∑ j : Fin (r + 1), ∑ i : Fin (r + 1),
            α i * (kmsTridiag r y j l * kmsToeplitz r y l i) := by
              refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hsym := congrFun (congrFun (kmsTridiag_transpose r y) j) l
              rw [Matrix.transpose_apply] at hsym
              rw [hsym]; ring
      _ = ∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
            α i * (∑ l : Fin (r + 1), kmsTridiag r y j l * kmsToeplitz r y l i) := by
              rw [Finset.sum_comm]
              conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum]
      _ = ∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
            α i * ((kmsTridiag r y * kmsToeplitz r y) j i) := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Matrix.mul_apply]
      _ = (1 - y ^ 2) * ∑ i : Fin (r + 1), α i := by
              rw [kmsTridiag_mul_kmsToeplitz hr y, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_eq_single i]
              · simp [Matrix.smul_apply, mul_comm]
              · intro j _ hji; simp [Matrix.smul_apply, hji]
              · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hsplit : ∑ l : Fin (r + 1), (∑ j : Fin (r + 1), kmsTridiag r y l j) * U l =
      (∑ j : Fin (r + 1), kmsTridiag r y 0 j) * U 0 +
      (∑ j : Fin (r + 1), kmsTridiag r y (Fin.last r) j) * U (Fin.last r) +
      ∑ l ∈ (Finset.univ.erase (0 : Fin (r + 1))).erase (Fin.last r),
        (∑ j : Fin (r + 1), kmsTridiag r y l j) * U l := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (r + 1))),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_end.symm, Finset.mem_univ _⟩)]
    ring
  rw [← h1, hsplit, sum_kmsTridiag_row hr y 0, sum_kmsTridiag_row hr y (Fin.last r),
    ite_eq_left (Or.inl rfl : (0 : Fin (r + 1)) = 0 ∨ _),
    ite_eq_left (Or.inr rfl : Fin.last r = (0 : Fin (r + 1)) ∨ _)]
  have hint : ∑ l ∈ (Finset.univ.erase (0 : Fin (r + 1))).erase (Fin.last r),
      (∑ j : Fin (r + 1), kmsTridiag r y l j) * U l =
      (1 - y) ^ 2 * ∑ l ∈ (Finset.univ.erase (0 : Fin (r + 1))).erase (Fin.last r), U l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlr : l ≠ Fin.last r := (Finset.mem_erase.mp hl).1
    have hl0 : l ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
    rw [sum_kmsTridiag_row hr y l,
      ite_eq_right (fun h ↦ by cases h with | inl h => exact hl0 h | inr h => exact hlr h)]
  rw [hint]; ring

/-- Field form of the Kac–Murdock–Szegő sum-of-coefficients identity: over a field $K$ with
$y^2 \ne 1$, if $\sum_i \alpha_i y^{|l - i|} = U_l$ for all $l \in \mathrm{Fin}(r + 1)$ ($r \ge 1$),
then $\sum_i \alpha_i = (1 + y)^{-1}(U_0 + U_r) + \frac{1 - y}{1 + y}\sum_{0 < l < r} U_l$. -/
theorem sum_eq_of_kms_system {K : Type*} [Field K] {r : ℕ} (hr : 1 ≤ r) {y : K}
    (hy : y ^ 2 ≠ 1) (α U : Fin (r + 1) → K)
    (hU : ∀ l : Fin (r + 1), ∑ i : Fin (r + 1), α i * y ^ Int.natAbs ((l : ℤ) - i) = U l) :
    ∑ i : Fin (r + 1), α i =
      (1 + y)⁻¹ * (U 0 + U (Fin.last r)) +
        ((1 - y) / (1 + y)) *
          ∑ l ∈ (Finset.univ.erase (0 : Fin (r + 1))).erase (Fin.last r), U l := by
  have h1y2 : 1 - y ^ 2 ≠ 0 := sub_ne_zero.mpr hy.symm
  have h1py : 1 + y ≠ 0 := fun h ↦ h1y2 (by rw [eq_neg_of_add_eq_zero_right h]; ring)
  have h1my : 1 - y ≠ 0 := fun h ↦ h1y2 (by rw [← sub_eq_zero.mp h]; ring)
  have hring := one_sub_sq_mul_sum_eq_of_kms_system hr y α U hU
  apply mul_left_cancel₀ h1y2
  rw [hring, show 1 - y ^ 2 = (1 - y) * (1 + y) by ring]
  field_simp [h1py, h1my]

end KMSToeplitz

end AutomorphicForm
