module

public import PaperLib.NumberTheory.ContinuedFractions.SternDiatomic.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Stern–Brocot Matrices, Binary Words, and Row-Action Bridges

This module develops the $2 \times 2$ Stern–Brocot shear matrices $L = \begin{pmatrix} 1 & 1 \\
0 & 1 \end{pmatrix}$ and $R = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$, matrix word products
over arbitrary semirings, explicit determinants, inverses, and characteristic-$p$ periods over
rings and commutative rings, big-endian $n$-bit binary words `PaperLib.sternBinaryWord`, and the
row-vector action bridge identifying `Matrix.vecMul ![a, b] (PaperLib.sternBinaryMatrix R n k)`
with adjacent pairs of `PaperLib.sternRowGen a b n` and consecutive `PaperLib.Nat.fusc` values.

## Main declarations

* `PaperLib.sternMatrixL`, `PaperLib.sternMatrixR`: the elementary $2 \times 2$ Stern shear
  matrices $L$ and $R$ over any `Semiring R`.
* `PaperLib.sternLetterMatrix`, `PaperLib.sternWordMatrix`: single-bit matrix assignment and
  left-to-right matrix word product over any `Semiring R`.
* `PaperLib.sternBinaryWord`, `PaperLib.sternBinaryMatrix`: big-endian $n$-bit binary word of
  $k \bmod 2^n$ and the associated $2 \times 2$ Stern matrix product over any `Semiring R`.
* `PaperLib.sternMatrixL_pow`, `PaperLib.sternMatrixR_pow`, `PaperLib.sternMatrixL_pow_charP`,
  `PaperLib.sternMatrixR_pow_charP`: explicit power formulas over any `Semiring R` and periodicity
  $L^p = R^p = I_2$ under `CharP R p`.
* `PaperLib.sternMatrixLInv`, `PaperLib.sternMatrixRInv`, `PaperLib.det_sternMatrixL`,
  `PaperLib.det_sternMatrixR`, `PaperLib.det_sternWordMatrix`, `PaperLib.det_sternBinaryMatrix`,
  `PaperLib.isUnit_sternMatrixL`, `PaperLib.isUnit_sternMatrixR`,
  `PaperLib.isUnit_sternWordMatrix`, `PaperLib.isUnit_sternBinaryMatrix`: explicit inverses over
  any `Ring R` and unimodularity / invertibility over any `CommRing R`.
* `PaperLib.vecMul_sternMatrixL`, `PaperLib.vecMul_sternMatrixR`,
  `PaperLib.vecMul_sternBinaryMatrix_eq_sternRowGen`,
  `PaperLib.vecMul_zero_one_sternBinaryMatrix_nat`,
  `PaperLib.vecMul_one_one_sternBinaryMatrix_nat`,
  `PaperLib.vecMul_zero_one_sternBinaryMatrix`, `PaperLib.vecMul_one_one_sternBinaryMatrix`:
  row-vector action identities connecting Stern binary matrices directly to
  `PaperLib.sternRowGen` and `PaperLib.Nat.fusc`.

## References

* R. L. Graham, D. E. Knuth, and O. Patashnik, *Concrete Mathematics*, 2nd ed., Addison–Wesley,
  1994, ISBN `978-0-201-55802-9`.
* N. Calkin and H. S. Wilf, *Recounting the Rationals*, Amer. Math. Monthly **107** (2000),
  360–363, `doi:10.1080/00029890.2000.12005205`.
* S. Northshield, *Stern's Diatomic Sequence 0, 1, 1, 2, 1, 3, 2, 3, 1, 4, ...*, Amer. Math.
  Monthly **117** (2010), 581–598, `doi:10.4169/000298910x496714`.
-/

public section

namespace PaperLib

section SternMatricesSemiring

variable (R : Type*) [Semiring R]

/-- The left Stern–Brocot shear matrix $L = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ over a
semiring $R$, acting on row vectors by $[a, b] \mapsto [a, a + b]$. -/
@[expose]
def sternMatrixL : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![1, 1], ![0, 1]]

/-- The right Stern–Brocot shear matrix $R = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$ over a
semiring $R$, acting on row vectors by $[a, b] \mapsto [a + b, b]$. -/
@[expose]
def sternMatrixR : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![1, 0], ![1, 1]]

/-- Definitional unfolding of `sternMatrixL`. -/
theorem sternMatrixL_def : sternMatrixL R = Matrix.of ![![1, 1], ![0, 1]] := rfl

/-- Definitional unfolding of `sternMatrixR`. -/
theorem sternMatrixR_def : sternMatrixR R = Matrix.of ![![1, 0], ![1, 1]] := rfl

@[simp, grind =]
theorem sternMatrixL_apply_00 : sternMatrixL R 0 0 = 1 := rfl

@[simp, grind =]
theorem sternMatrixL_apply_01 : sternMatrixL R 0 1 = 1 := rfl

@[simp, grind =]
theorem sternMatrixL_apply_10 : sternMatrixL R 1 0 = 0 := rfl

@[simp, grind =]
theorem sternMatrixL_apply_11 : sternMatrixL R 1 1 = 1 := rfl

@[simp, grind =]
theorem sternMatrixR_apply_00 : sternMatrixR R 0 0 = 1 := rfl

@[simp, grind =]
theorem sternMatrixR_apply_01 : sternMatrixR R 0 1 = 0 := rfl

@[simp, grind =]
theorem sternMatrixR_apply_10 : sternMatrixR R 1 0 = 1 := rfl

@[simp, grind =]
theorem sternMatrixR_apply_11 : sternMatrixR R 1 1 = 1 := rfl

/-- Single-bit Stern matrix assignment: `false ↦ sternMatrixL R`, `true ↦ sternMatrixR R`. -/
@[expose]
def sternLetterMatrix : Bool → Matrix (Fin 2) (Fin 2) R
  | false => sternMatrixL R
  | true => sternMatrixR R

@[simp, grind =]
theorem sternLetterMatrix_false : sternLetterMatrix R false = sternMatrixL R := rfl

@[simp, grind =]
theorem sternLetterMatrix_true : sternLetterMatrix R true = sternMatrixR R := rfl

/-- Left-to-right product of Stern generator matrices along a binary word `w : List Bool`. -/
@[expose]
def sternWordMatrix : List Bool → Matrix (Fin 2) (Fin 2) R
  | [] => 1
  | b :: w => sternLetterMatrix R b * sternWordMatrix w

@[simp, grind =]
theorem sternWordMatrix_nil : sternWordMatrix R [] = 1 := rfl

@[simp, grind =]
theorem sternWordMatrix_cons (b : Bool) (w : List Bool) :
    sternWordMatrix R (b :: w) = sternLetterMatrix R b * sternWordMatrix R w := rfl

theorem sternWordMatrix_singleton (b : Bool) :
    sternWordMatrix R [b] = sternLetterMatrix R b := by
  simp [sternWordMatrix]

/-- Multiplicativity of `sternWordMatrix` under word concatenation. -/
@[simp, grind =]
theorem sternWordMatrix_append (w₁ w₂ : List Bool) :
    sternWordMatrix R (w₁ ++ w₂) = sternWordMatrix R w₁ * sternWordMatrix R w₂ := by
  induction w₁ with
  | nil => simp
  | cons b w₁ ih =>
    simp [sternWordMatrix_cons, ih, Matrix.mul_assoc]

/-- Mapping a semiring homomorphism entrywise across `sternMatrixL` preserves `sternMatrixL`. -/
@[simp]
theorem map_sternMatrixL {S : Type*} [Semiring S] (f : R →+* S) :
    (sternMatrixL R).map f = sternMatrixL S := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Mapping a semiring homomorphism entrywise across `sternMatrixR` preserves `sternMatrixR`. -/
@[simp]
theorem map_sternMatrixR {S : Type*} [Semiring S] (f : R →+* S) :
    (sternMatrixR R).map f = sternMatrixR S := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Mapping a semiring homomorphism entrywise across `sternWordMatrix` preserves
`sternWordMatrix`. -/
theorem map_sternWordMatrix {S : Type*} [Semiring S] (f : R →+* S) (w : List Bool) :
    (sternWordMatrix R w).map f = sternWordMatrix S w := by
  induction w with
  | nil =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | cons b w ih =>
    rw [sternWordMatrix_cons, sternWordMatrix_cons, Matrix.map_mul, ih]
    cases b <;> simp

/-- Explicit power formula for `sternMatrixL`:
$L^m = \begin{pmatrix} 1 & m \\ 0 & 1 \end{pmatrix}$ in any semiring $R$. -/
theorem sternMatrixL_pow (m : ℕ) :
    (sternMatrixL R) ^ m = Matrix.of ![![(1 : R), (m : R)], ![0, 1]] := by
  induction m with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ m ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- Explicit power formula for `sternMatrixR`:
$R^m = \begin{pmatrix} 1 & 0 \\ m & 1 \end{pmatrix}$ in any semiring $R$. -/
theorem sternMatrixR_pow (m : ℕ) :
    (sternMatrixR R) ^ m = Matrix.of ![![(1 : R), 0], ![(m : R), 1]] := by
  induction m with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ m ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- In characteristic $p$, the left Stern shear matrix satisfies $L^p = I_2$. -/
theorem sternMatrixL_pow_charP (p : ℕ) [CharP R p] : (sternMatrixL R) ^ p = 1 := by
  rw [sternMatrixL_pow, CharP.cast_eq_zero R p]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- In characteristic $p$, the right Stern shear matrix satisfies $R^p = I_2$. -/
theorem sternMatrixR_pow_charP (p : ℕ) [CharP R p] : (sternMatrixR R) ^ p = 1 := by
  rw [sternMatrixR_pow, CharP.cast_eq_zero R p]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Row-vector action of `sternMatrixL`: $[a, b] \cdot L = [a, a + b]$. -/
@[simp, grind =]
theorem vecMul_sternMatrixL (a b : R) :
    Matrix.vecMul ![a, b] (sternMatrixL R) = ![a, a + b] := by
  ext j
  fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- Row-vector action of `sternMatrixR`: $[a, b] \cdot R = [a + b, b]$. -/
@[simp, grind =]
theorem vecMul_sternMatrixR (a b : R) :
    Matrix.vecMul ![a, b] (sternMatrixR R) = ![a + b, b] := by
  ext j
  fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- Row-vector action of `sternWordMatrix` on concatenated words. -/
theorem vecMul_sternWordMatrix_append (v : Fin 2 → R) (w₁ w₂ : List Bool) :
    Matrix.vecMul v (sternWordMatrix R (w₁ ++ w₂)) =
      Matrix.vecMul (Matrix.vecMul v (sternWordMatrix R w₁)) (sternWordMatrix R w₂) := by
  rw [sternWordMatrix_append, Matrix.vecMul_vecMul]

end SternMatricesSemiring

section SternBinaryWords

/-- Big-endian $n$-bit binary representation of $k \bmod 2^n$ in `List Bool`
(`false` = $0$, `true` = $1$), so that for $k < 2^n$ the word indexes the $k$-th adjacent pair
in the $n$-th Stern row. -/
@[expose]
def sternBinaryWord : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, k => sternBinaryWord n (k / 2) ++ [decide (k % 2 = 1)]

@[simp, grind =]
theorem sternBinaryWord_zero (k : ℕ) : sternBinaryWord 0 k = [] := rfl

theorem sternBinaryWord_succ (n k : ℕ) :
    sternBinaryWord (n + 1) k = sternBinaryWord n (k / 2) ++ [decide (k % 2 = 1)] := rfl

@[simp, grind =]
theorem sternBinaryWord_succ_two_mul (n k : ℕ) :
    sternBinaryWord (n + 1) (2 * k) = sternBinaryWord n k ++ [false] := by
  have hdiv : 2 * k / 2 = k := by omega
  have hmod : 2 * k % 2 = 0 := by omega
  simp [sternBinaryWord_succ, hdiv, hmod]

@[simp, grind =]
theorem sternBinaryWord_succ_two_mul_add_one (n k : ℕ) :
    sternBinaryWord (n + 1) (2 * k + 1) = sternBinaryWord n k ++ [true] := by
  have hdiv : (2 * k + 1) / 2 = k := by omega
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  simp [sternBinaryWord_succ, hdiv, hmod]

@[simp, grind =]
theorem length_sternBinaryWord (n k : ℕ) : (sternBinaryWord n k).length = n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp [sternBinaryWord_succ, ih]

@[simp, grind =]
theorem sternBinaryWord_zero_right (n : ℕ) :
    sternBinaryWord n 0 = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sternBinaryWord_succ, Nat.zero_div, ih, List.replicate_succ']
    rfl

@[simp, grind =]
theorem sternBinaryWord_two_pow_sub_one (n : ℕ) :
    sternBinaryWord n (2 ^ n - 1) = List.replicate n true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hsplit : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by rw [pow_succ']; omega
    rw [hsplit, sternBinaryWord_succ_two_mul_add_one, ih, List.replicate_succ']

variable (R : Type*) [Semiring R]

/-- The $2 \times 2$ Stern matrix product attached to the $n$-bit big-endian binary representation
of $k$: `sternBinaryMatrix R n k = sternWordMatrix R (sternBinaryWord n k)`. -/
@[expose]
def sternBinaryMatrix (n k : ℕ) : Matrix (Fin 2) (Fin 2) R :=
  sternWordMatrix R (sternBinaryWord n k)

/-- Definitional unfolding of `sternBinaryMatrix`. -/
theorem sternBinaryMatrix_def (n k : ℕ) :
    sternBinaryMatrix R n k = sternWordMatrix R (sternBinaryWord n k) := rfl

@[simp, grind =]
theorem sternBinaryMatrix_zero (k : ℕ) : sternBinaryMatrix R 0 k = 1 := rfl

@[simp, grind =]
theorem sternBinaryMatrix_succ_two_mul (n k : ℕ) :
    sternBinaryMatrix R (n + 1) (2 * k) = sternBinaryMatrix R n k * sternMatrixL R := by
  simp [sternBinaryMatrix_def]

@[simp, grind =]
theorem sternBinaryMatrix_succ_two_mul_add_one (n k : ℕ) :
    sternBinaryMatrix R (n + 1) (2 * k + 1) = sternBinaryMatrix R n k * sternMatrixR R := by
  simp [sternBinaryMatrix_def]

theorem sternBinaryMatrix_succ (n k : ℕ) :
    sternBinaryMatrix R (n + 1) k =
      sternBinaryMatrix R n (k / 2) * sternLetterMatrix R (decide (k % 2 = 1)) := by
  simp [sternBinaryMatrix_def, sternBinaryWord_succ]

/-- Mapping a semiring homomorphism entrywise across `sternBinaryMatrix`. -/
theorem map_sternBinaryMatrix {S : Type*} [Semiring S] (f : R →+* S) (n k : ℕ) :
    (sternBinaryMatrix R n k).map f = sternBinaryMatrix S n k :=
  map_sternWordMatrix R f (sternBinaryWord n k)

end SternBinaryWords

section SternMatricesRing

variable (R : Type*) [Ring R]

/-- Explicit inverse $L^{-1} = \begin{pmatrix} 1 & -1 \\ 0 & 1 \end{pmatrix}$ of `sternMatrixL R`
over any ring $R$. -/
@[expose]
def sternMatrixLInv : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![1, -1], ![0, 1]]

/-- Explicit inverse $R^{-1} = \begin{pmatrix} 1 & 0 \\ -1 & 1 \end{pmatrix}$ of `sternMatrixR R`
over any ring $R$. -/
@[expose]
def sternMatrixRInv : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![1, 0], ![-1, 1]]

/-- Definitional unfolding of `sternMatrixLInv`. -/
theorem sternMatrixLInv_def : sternMatrixLInv R = Matrix.of ![![1, -1], ![0, 1]] := rfl

/-- Definitional unfolding of `sternMatrixRInv`. -/
theorem sternMatrixRInv_def : sternMatrixRInv R = Matrix.of ![![1, 0], ![-1, 1]] := rfl

@[simp, grind =]
theorem sternMatrixL_mul_inv : sternMatrixL R * sternMatrixLInv R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, sternMatrixLInv_def]

@[simp, grind =]
theorem sternMatrixLInv_mul : sternMatrixLInv R * sternMatrixL R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, sternMatrixLInv_def]

@[simp, grind =]
theorem sternMatrixR_mul_inv : sternMatrixR R * sternMatrixRInv R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, sternMatrixRInv_def]

@[simp, grind =]
theorem sternMatrixRInv_mul : sternMatrixRInv R * sternMatrixR R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, sternMatrixRInv_def]

/-- `sternMatrixL R` is a unit in $M_2(R)$ over any ring $R$. -/
theorem isUnit_sternMatrixL : IsUnit (sternMatrixL R) :=
  ⟨⟨sternMatrixL R, sternMatrixLInv R, sternMatrixL_mul_inv R, sternMatrixLInv_mul R⟩, rfl⟩

/-- `sternMatrixR R` is a unit in $M_2(R)$ over any ring $R$. -/
theorem isUnit_sternMatrixR : IsUnit (sternMatrixR R) :=
  ⟨⟨sternMatrixR R, sternMatrixRInv R, sternMatrixR_mul_inv R, sternMatrixRInv_mul R⟩, rfl⟩

/-- Every single-bit Stern generator `sternLetterMatrix R b` is a unit over any ring $R$. -/
theorem isUnit_sternLetterMatrix (b : Bool) : IsUnit (sternLetterMatrix R b) := by
  cases b
  · exact isUnit_sternMatrixL R
  · exact isUnit_sternMatrixR R

/-- Every Stern word matrix `sternWordMatrix R w` is a unit over any ring $R$. -/
theorem isUnit_sternWordMatrix (w : List Bool) : IsUnit (sternWordMatrix R w) := by
  induction w with
  | nil => exact isUnit_one
  | cons b w ih =>
    rw [sternWordMatrix_cons]
    exact (isUnit_sternLetterMatrix R b).mul ih

/-- Every Stern binary matrix `sternBinaryMatrix R n k` is a unit over any ring $R$. -/
theorem isUnit_sternBinaryMatrix (n k : ℕ) : IsUnit (sternBinaryMatrix R n k) :=
  isUnit_sternWordMatrix R (sternBinaryWord n k)

end SternMatricesRing

section SternMatricesCommRing

variable (R : Type*) [CommRing R]

/-- Determinant of the left Stern shear matrix: $\det(L) = 1$. -/
@[simp, grind =]
theorem det_sternMatrixL : (sternMatrixL R).det = 1 := by
  simp [Matrix.det_fin_two]

/-- Determinant of the right Stern shear matrix: $\det(R) = 1$. -/
@[simp, grind =]
theorem det_sternMatrixR : (sternMatrixR R).det = 1 := by
  simp [Matrix.det_fin_two]

/-- Determinant of `sternLetterMatrix R b` is $1$. -/
@[simp, grind =]
theorem det_sternLetterMatrix (b : Bool) : (sternLetterMatrix R b).det = 1 := by
  cases b <;> simp

/-- Determinant of every Stern word matrix `sternWordMatrix R w` is $1$. -/
@[simp, grind =]
theorem det_sternWordMatrix (w : List Bool) : (sternWordMatrix R w).det = 1 := by
  induction w with
  | nil => simp
  | cons b w ih =>
    rw [sternWordMatrix_cons, Matrix.det_mul, det_sternLetterMatrix, ih, mul_one]

/-- Determinant of every Stern binary matrix `sternBinaryMatrix R n k` is $1$. -/
@[simp, grind =]
theorem det_sternBinaryMatrix (n k : ℕ) : (sternBinaryMatrix R n k).det = 1 :=
  det_sternWordMatrix R (sternBinaryWord n k)

/-- The matrix inverse `(sternMatrixL R)⁻¹` equals `sternMatrixLInv R`. -/
@[simp]
theorem sternMatrixL_inv_eq : (sternMatrixL R)⁻¹ = sternMatrixLInv R := by
  have h := Matrix.mul_nonsing_inv (sternMatrixL R) (by simp : IsUnit (sternMatrixL R).det)
  calc
    (sternMatrixL R)⁻¹ = 1 * (sternMatrixL R)⁻¹ := (Matrix.one_mul _).symm
    _ = (sternMatrixLInv R * sternMatrixL R) * (sternMatrixL R)⁻¹ := by
      rw [sternMatrixLInv_mul]
    _ = sternMatrixLInv R * (sternMatrixL R * (sternMatrixL R)⁻¹) := Matrix.mul_assoc _ _ _
    _ = sternMatrixLInv R := by rw [h, Matrix.mul_one]

/-- The matrix inverse `(sternMatrixR R)⁻¹` equals `sternMatrixRInv R`. -/
@[simp]
theorem sternMatrixR_inv_eq : (sternMatrixR R)⁻¹ = sternMatrixRInv R := by
  have h := Matrix.mul_nonsing_inv (sternMatrixR R) (by simp : IsUnit (sternMatrixR R).det)
  calc
    (sternMatrixR R)⁻¹ = 1 * (sternMatrixR R)⁻¹ := (Matrix.one_mul _).symm
    _ = (sternMatrixRInv R * sternMatrixR R) * (sternMatrixR R)⁻¹ := by
      rw [sternMatrixRInv_mul]
    _ = sternMatrixRInv R * (sternMatrixR R * (sternMatrixR R)⁻¹) := Matrix.mul_assoc _ _ _
    _ = sternMatrixRInv R := by rw [h, Matrix.mul_one]

end SternMatricesCommRing

section SternRowBridge

/-- Row-vector bridge between `sternBinaryMatrix` and adjacent pairs of `sternRowGen`: over any
semiring $R$, for all $a, b \in R$, $n \in \mathbb{N}$, and $k < 2^n$,
`Matrix.vecMul ![a, b] (sternBinaryMatrix R n k)` equals
`![(sternRowGen a b n)[k], (sternRowGen a b n)[k + 1]]`. -/
theorem vecMul_sternBinaryMatrix_eq_sternRowGen {R : Type*} [Semiring R] (a b : R) (n k : ℕ)
    (hk : k < 2 ^ n) :
    Matrix.vecMul ![a, b] (sternBinaryMatrix R n k) =
      ![(sternRowGen a b n)[k]'(by rw [length_sternRowGen]; omega),
        (sternRowGen a b n)[k + 1]'(by rw [length_sternRowGen]; omega)] := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    simp
  | succ n ih =>
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have hm : m < 2 ^ n := by rw [pow_succ'] at hk; omega
      rw [sternBinaryMatrix_succ_two_mul, ← Matrix.vecMul_vecMul, ih m hm, vecMul_sternMatrixL]
      ext j
      fin_cases j
      · exact (sternRowGen_getElem_two_mul a b n m (by omega) _).symm
      · exact (sternRowGen_getElem_two_mul_add_one a b n m hm _).symm
    · have hm : m < 2 ^ n := by rw [pow_succ'] at hk; omega
      have hsucc : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      rw [sternBinaryMatrix_succ_two_mul_add_one, ← Matrix.vecMul_vecMul, ih m hm,
        vecMul_sternMatrixR]
      ext j
      fin_cases j
      · exact (sternRowGen_getElem_two_mul_add_one a b n m hm _).symm
      · dsimp
        have hstep := sternRowGen_getElem_two_mul a b n (m + 1) (by omega)
          (by rw [length_sternRowGen, pow_succ']; omega)
        simp only [sternRowGen_succ] at hstep
        simpa only [hsucc] using hstep.symm

/-- Over $\mathbb{N}$, multiplying `![0, 1]` on the right by `sternBinaryMatrix ℕ n k` ($k < 2^n$)
produces the consecutive `Nat.fusc` pair `![Nat.fusc k, Nat.fusc (k + 1)]`. -/
theorem vecMul_zero_one_sternBinaryMatrix_nat (n k : ℕ) (hk : k < 2 ^ n) :
    Matrix.vecMul ![(0 : ℕ), 1] (sternBinaryMatrix ℕ n k) = ![Nat.fusc k, Nat.fusc (k + 1)] := by
  rw [vecMul_sternBinaryMatrix_eq_sternRowGen (0 : ℕ) 1 n k hk]
  ext j
  fin_cases j
  · simp [sternRowGen_zero_one_getElem_eq_fusc n k (by omega)]
  · simp [sternRowGen_zero_one_getElem_eq_fusc n (k + 1) (by omega)]

/-- Over $\mathbb{N}$, multiplying `![1, 1]` on the right by `sternBinaryMatrix ℕ n k` ($k < 2^n$)
produces `![Nat.fusc (2 ^ n + k), Nat.fusc (2 ^ n + k + 1)]`. -/
theorem vecMul_one_one_sternBinaryMatrix_nat (n k : ℕ) (hk : k < 2 ^ n) :
    Matrix.vecMul ![(1 : ℕ), 1] (sternBinaryMatrix ℕ n k) =
      ![Nat.fusc (2 ^ n + k), Nat.fusc (2 ^ n + k + 1)] := by
  rw [vecMul_sternBinaryMatrix_eq_sternRowGen (1 : ℕ) 1 n k hk]
  ext j
  fin_cases j
  · exact sternRow_getElem_eq_fusc n k (by omega) _
  · dsimp
    have harg : 2 ^ n + (k + 1) = 2 ^ n + k + 1 := by omega
    have h := sternRow_getElem_eq_fusc n (k + 1) (by omega)
      (by rw [length_sternRow]; omega)
    rw [harg] at h
    exact h

/-- Over any semiring $R$, multiplying `![(0 : R), 1]` on the right by `sternBinaryMatrix R n k`
($k < 2^n$) produces `![(Nat.fusc k : R), (Nat.fusc (k + 1) : R)]`. -/
theorem vecMul_zero_one_sternBinaryMatrix (R : Type*) [Semiring R] (n k : ℕ) (hk : k < 2 ^ n) :
    Matrix.vecMul ![(0 : R), 1] (sternBinaryMatrix R n k) =
      ![(Nat.fusc k : R), (Nat.fusc (k + 1) : R)] := by
  rw [vecMul_sternBinaryMatrix_eq_sternRowGen (0 : R) 1 n k hk]
  ext j
  fin_cases j
  · simp [sternRowGen_getElem_linear (0 : R) 1 n k (by omega)]
  · simp [sternRowGen_getElem_linear (0 : R) 1 n (k + 1) (by omega)]

/-- Over any semiring $R$, multiplying `![(1 : R), 1]` on the right by `sternBinaryMatrix R n k`
($k < 2^n$) produces `![(Nat.fusc (2 ^ n + k) : R), (Nat.fusc (2 ^ n + k + 1) : R)]`. -/
theorem vecMul_one_one_sternBinaryMatrix (R : Type*) [Semiring R] (n k : ℕ) (hk : k < 2 ^ n) :
    Matrix.vecMul ![(1 : R), 1] (sternBinaryMatrix R n k) =
      ![(Nat.fusc (2 ^ n + k) : R), (Nat.fusc (2 ^ n + k + 1) : R)] := by
  rw [vecMul_sternBinaryMatrix_eq_sternRowGen (1 : R) 1 n k hk]
  ext j
  fin_cases j
  · dsimp
    rw [sternRowGen_getElem_linear (1 : R) 1 n k (by omega), nsmul_eq_mul, nsmul_eq_mul, mul_one,
      mul_one, ← Nat.cast_add, ← Nat.fusc_two_pow_add_eq (by omega)]
  · dsimp
    have harg : 2 ^ n + (k + 1) = 2 ^ n + k + 1 := by omega
    rw [sternRowGen_getElem_linear (1 : R) 1 n (k + 1) (by omega), nsmul_eq_mul, nsmul_eq_mul,
      mul_one, mul_one, ← Nat.cast_add, ← Nat.fusc_two_pow_add_eq (by omega), harg]

end SternRowBridge

end PaperLib
