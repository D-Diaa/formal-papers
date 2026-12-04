module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Orthogonal and Symplectic Parabolic Block Matrices and Trace Sums

This module develops a $3 \times 3$ partitioned matrix calculus on `Matrix.OrthogonalIndex` for
$(2n+1) \times (2n+1)$ matrices and establishes Bruhat parabolic trace identities for split odd
orthogonal groups $\mathrm{O}(2n+1, R)$ and $\mathrm{SO}(2n+1, R)$ and symplectic groups
$\mathrm{Sp}(2n, R)$ over commutative rings.

## Main declarations

- `Matrix.OrthogonalIndex`, `Matrix.unitMatrix`, `Matrix.fromBlocks3`: partitioned
  $(2n+1) \times (2n+1)$ index type, scalar $1 \times 1$ matrix constructor, and $3 \times 3$ block
  matrix constructor with block extractors `Matrix.blockA` through `Matrix.blocki`.
- `Matrix.projDiag`, `Matrix.splitOrthogonalForm`, `Matrix.weylSigma`, `Matrix.rhoMatrix`: rank-$r$
  diagonal projection, split odd-orthogonal bilinear form, Weyl representative $\sigma_r$, and
  reflection matrix $\rho$.
- `Matrix.parabolicDiag`, `Matrix.parabolicUnipotent`, `Matrix.IsParabolicUnipotentPair`,
  `Matrix.parabolicUnipotent_mul_splitOrthogonalForm_mul_transpose_eq_iff`: Levi and unipotent
  parabolic block factors and characterization of split orthogonal form preservation.
- `Matrix.mkParabolicQMat`, `Matrix.siegelParabolicMat`, `Matrix.weylSigmaSymplecticMat`,
  `Matrix.parabolicTraceCore`: composite parabolic matrices and core Bruhat trace functional.
- `Matrix.trace_mkParabolicQMat_mul_weylSigma`,
  `Matrix.trace_rhoMatrix_mul_mkParabolicQMat_mul_weylSigma`,
  `Matrix.trace_siegelParabolicMat_mul_weylSigmaSymplecticMat`,
  `Matrix.trace_siegelParabolicMat_mul_weylSigmaSymplecticMat_eq`,
  `Matrix.sum_addChar_trace_mul_diagonal_mul_projDiag`: orthogonal and symplectic parabolic trace
  identities and character sums over diagonal unipotent blocks.
-/

@[expose] public section

open Finset

namespace Matrix

/-! ### Partitioned $3 \times 3$ block matrices on `OrthogonalIndex` -/

section PartitionedBlocks

/-- The block index type `(Fin n ⊕ Fin n) ⊕ Unit` for $(2n+1) \times (2n+1)$ matrices decomposed
into two blocks of size $n$ and one block of size $1$. -/
abbrev OrthogonalIndex (n : ℕ) : Type := (Fin n ⊕ Fin n) ⊕ Unit

variable {n r : ℕ} {R : Type*}

/-- Converts a scalar $c \in R$ into a $1 \times 1$ matrix `Matrix Unit Unit R`. -/
def unitMatrix (c : R) : Matrix Unit Unit R := of fun _ _ ↦ c

/-- Definitional unfolding for `Matrix.unitMatrix`. -/
theorem unitMatrix_def (c : R) : unitMatrix c = of fun _ _ ↦ c := rfl

/-- Entry evaluation of the $1 \times 1$ scalar matrix `unitMatrix c`. -/
@[simp, grind =]
theorem unitMatrix_apply (c : R) (u v : Unit) : unitMatrix c u v = c := rfl

/-- The $1 \times 1$ matrix attached to $1 \in R$ is the identity matrix on `Unit`. -/
@[simp, grind =]
theorem unitMatrix_one [Zero R] [One R] : unitMatrix (1 : R) = 1 := by ext ⟨⟩ ⟨⟩; rfl

/-- Any $1 \times 1$ matrix `unitMatrix c` is invariant under transposition. -/
@[simp, grind =]
theorem unitMatrix_transpose (c : R) : (unitMatrix c)ᵀ = unitMatrix c := by ext ⟨⟩ ⟨⟩; rfl

/-- Constructs a $3 \times 3$ block matrix on `OrthogonalIndex n = (Fin n ⊕ Fin n) ⊕ Unit` from
blocks $A, B, C, D$ ($n \times n$), $e, f$ ($n \times 1$), $g, h$ ($1 \times n$), and $i$
($1 \times 1$). -/
def fromBlocks3 (A B : Matrix (Fin n) (Fin n) R) (e : Matrix (Fin n) Unit R)
    (C D : Matrix (Fin n) (Fin n) R) (f : Matrix (Fin n) Unit R)
    (g h : Matrix Unit (Fin n) R) (i : Matrix Unit Unit R) :
    Matrix (OrthogonalIndex n) (OrthogonalIndex n) R :=
  fromBlocks (fromBlocks A B C D) (fromRows e f) (fromCols g h) i

/-- Definitional unfolding for `Matrix.fromBlocks3`. -/
theorem fromBlocks3_def (A B : Matrix (Fin n) (Fin n) R) (e : Matrix (Fin n) Unit R)
    (C D : Matrix (Fin n) (Fin n) R) (f : Matrix (Fin n) Unit R)
    (g h : Matrix Unit (Fin n) R) (i : Matrix Unit Unit R) :
    fromBlocks3 A B e C D f g h i =
      fromBlocks (fromBlocks A B C D) (fromRows e f) (fromCols g h) i := rfl

/-- Extracts the $(1, 1)$ block $A$ ($n \times n$) of a matrix on `OrthogonalIndex n`. -/
def blockA (w : Matrix (OrthogonalIndex n) (OrthogonalIndex n) R) : Matrix (Fin n) (Fin n) R :=
  w.toBlocks₁₁.toBlocks₁₁

/-- Definitional unfolding for `Matrix.blockA`. -/
theorem blockA_def (w : Matrix (OrthogonalIndex n) (OrthogonalIndex n) R) :
    blockA w = w.toBlocks₁₁.toBlocks₁₁ := rfl

/-- Extracts the $(1, 2)$ block $B$ ($n \times n$) of a matrix on `OrthogonalIndex n`. -/
def blockB (w : Matrix (OrthogonalIndex n) (OrthogonalIndex n) R) : Matrix (Fin n) (Fin n) R :=
  w.toBlocks₁₁.toBlocks₁₂

/-- Definitional unfolding for `Matrix.blockB`. -/
theorem blockB_def (w : Matrix (OrthogonalIndex n) (OrthogonalIndex n) R) :
    blockB w = w.toBlocks₁₁.toBlocks₁₂ := rfl

/-- Extracts the $(1, 3)$ block $e$ ($n \times 1$) of a matrix on `OrthogonalIndex n`. -/
def blocke (w : Matrix (OrthogonalIndex n) (OrthogonalIndex n) R) : Matrix (Fin n) Unit R :=
  w.toBlocks₁₂.toRows₁

/-- Definitional unfolding for `Matrix.blocke`. -/
theorem blocke_def (w : Matrix (OrthogonalIndex n) (OrthogonalIndex n) R) :
    blocke w = w.toBlocks₁₂.toRows₁ := rfl

/-- Extracts the $(2, 1)$ block $C$ ($n \times n$) of a matrix on `OrthogonalIndex n`. -/
def blockC (w : Matrix (OrthogonalIndex n) (OrthogonalIndex n) R) : Matrix (Fin n) (Fin n) R :=
  w.toBlocks₁₁.toBlocks₂₁

/-- Definitional unfolding for `Matrix.blockC`. -/
theorem blockC_def (w : Matrix (OrthogonalIndex n) (OrthogonalIndex n) R) :
    blockC w = w.toBlocks₁₁.toBlocks₂₁ := rfl

/-- Extracts the $(2, 2)$ block $D$ ($n \times n$) of a matrix on `OrthogonalIndex n`. -/
def blockD (w : Matrix (OrthogonalIndex n) (OrthogonalIndex n) R) : Matrix (Fin n) (Fin n) R :=
  w.toBlocks₁₁.toBlocks₂₂

/-- Definitional unfolding for `Matrix.blockD`. -/
theorem blockD_def (w : Matrix (OrthogonalIndex n) (OrthogonalIndex n) R) :
    blockD w = w.toBlocks₁₁.toBlocks₂₂ := rfl

/-- Extracts the $(2, 3)$ block $f$ ($n \times 1$) of a matrix on `OrthogonalIndex n`. -/
def blockf (w : Matrix (OrthogonalIndex n) (OrthogonalIndex n) R) : Matrix (Fin n) Unit R :=
  w.toBlocks₁₂.toRows₂

/-- Definitional unfolding for `Matrix.blockf`. -/
theorem blockf_def (w : Matrix (OrthogonalIndex n) (OrthogonalIndex n) R) :
    blockf w = w.toBlocks₁₂.toRows₂ := rfl

/-- Extracts the $(3, 1)$ block $g$ ($1 \times n$) of a matrix on `OrthogonalIndex n`. -/
def blockg (w : Matrix (OrthogonalIndex n) (OrthogonalIndex n) R) : Matrix Unit (Fin n) R :=
  w.toBlocks₂₁.toCols₁

/-- Definitional unfolding for `Matrix.blockg`. -/
theorem blockg_def (w : Matrix (OrthogonalIndex n) (OrthogonalIndex n) R) :
    blockg w = w.toBlocks₂₁.toCols₁ := rfl

/-- Extracts the $(3, 2)$ block $h$ ($1 \times n$) of a matrix on `OrthogonalIndex n`. -/
def blockh (w : Matrix (OrthogonalIndex n) (OrthogonalIndex n) R) : Matrix Unit (Fin n) R :=
  w.toBlocks₂₁.toCols₂

/-- Definitional unfolding for `Matrix.blockh`. -/
theorem blockh_def (w : Matrix (OrthogonalIndex n) (OrthogonalIndex n) R) :
    blockh w = w.toBlocks₂₁.toCols₂ := rfl

/-- Extracts the $(3, 3)$ block $i$ ($1 \times 1$) of a matrix on `OrthogonalIndex n`. -/
def blocki (w : Matrix (OrthogonalIndex n) (OrthogonalIndex n) R) : Matrix Unit Unit R :=
  w.toBlocks₂₂

/-- Definitional unfolding for `Matrix.blocki`. -/
theorem blocki_def (w : Matrix (OrthogonalIndex n) (OrthogonalIndex n) R) :
    blocki w = w.toBlocks₂₂ := rfl

/-- Extracting `blockA` from `fromBlocks3` recovers the $(1, 1)$ block $A$. -/
@[simp, grind =]
theorem blockA_fromBlocks3 (A B : Matrix (Fin n) (Fin n) R) (e : Matrix (Fin n) Unit R)
    (C D : Matrix (Fin n) (Fin n) R) (f : Matrix (Fin n) Unit R)
    (g h : Matrix Unit (Fin n) R) (i : Matrix Unit Unit R) :
    blockA (fromBlocks3 A B e C D f g h i) = A := rfl

/-- Extracting `blockB` from `fromBlocks3` recovers the $(1, 2)$ block $B$. -/
@[simp, grind =]
theorem blockB_fromBlocks3 (A B : Matrix (Fin n) (Fin n) R) (e : Matrix (Fin n) Unit R)
    (C D : Matrix (Fin n) (Fin n) R) (f : Matrix (Fin n) Unit R)
    (g h : Matrix Unit (Fin n) R) (i : Matrix Unit Unit R) :
    blockB (fromBlocks3 A B e C D f g h i) = B := rfl

/-- Extracting `blocke` from `fromBlocks3` recovers the $(1, 3)$ block $e$. -/
@[simp, grind =]
theorem blocke_fromBlocks3 (A B : Matrix (Fin n) (Fin n) R) (e : Matrix (Fin n) Unit R)
    (C D : Matrix (Fin n) (Fin n) R) (f : Matrix (Fin n) Unit R)
    (g h : Matrix Unit (Fin n) R) (i : Matrix Unit Unit R) :
    blocke (fromBlocks3 A B e C D f g h i) = e := rfl

/-- Extracting `blockC` from `fromBlocks3` recovers the $(2, 1)$ block $C$. -/
@[simp, grind =]
theorem blockC_fromBlocks3 (A B : Matrix (Fin n) (Fin n) R) (e : Matrix (Fin n) Unit R)
    (C D : Matrix (Fin n) (Fin n) R) (f : Matrix (Fin n) Unit R)
    (g h : Matrix Unit (Fin n) R) (i : Matrix Unit Unit R) :
    blockC (fromBlocks3 A B e C D f g h i) = C := rfl

/-- Extracting `blockD` from `fromBlocks3` recovers the $(2, 2)$ block $D$. -/
@[simp, grind =]
theorem blockD_fromBlocks3 (A B : Matrix (Fin n) (Fin n) R) (e : Matrix (Fin n) Unit R)
    (C D : Matrix (Fin n) (Fin n) R) (f : Matrix (Fin n) Unit R)
    (g h : Matrix Unit (Fin n) R) (i : Matrix Unit Unit R) :
    blockD (fromBlocks3 A B e C D f g h i) = D := rfl

/-- Extracting `blockf` from `fromBlocks3` recovers the $(2, 3)$ block $f$. -/
@[simp, grind =]
theorem blockf_fromBlocks3 (A B : Matrix (Fin n) (Fin n) R) (e : Matrix (Fin n) Unit R)
    (C D : Matrix (Fin n) (Fin n) R) (f : Matrix (Fin n) Unit R)
    (g h : Matrix Unit (Fin n) R) (i : Matrix Unit Unit R) :
    blockf (fromBlocks3 A B e C D f g h i) = f := rfl

/-- Extracting `blockg` from `fromBlocks3` recovers the $(3, 1)$ block $g$. -/
@[simp, grind =]
theorem blockg_fromBlocks3 (A B : Matrix (Fin n) (Fin n) R) (e : Matrix (Fin n) Unit R)
    (C D : Matrix (Fin n) (Fin n) R) (f : Matrix (Fin n) Unit R)
    (g h : Matrix Unit (Fin n) R) (i : Matrix Unit Unit R) :
    blockg (fromBlocks3 A B e C D f g h i) = g := rfl

/-- Extracting `blockh` from `fromBlocks3` recovers the $(3, 2)$ block $h$. -/
@[simp, grind =]
theorem blockh_fromBlocks3 (A B : Matrix (Fin n) (Fin n) R) (e : Matrix (Fin n) Unit R)
    (C D : Matrix (Fin n) (Fin n) R) (f : Matrix (Fin n) Unit R)
    (g h : Matrix Unit (Fin n) R) (i : Matrix Unit Unit R) :
    blockh (fromBlocks3 A B e C D f g h i) = h := rfl

/-- Extracting `blocki` from `fromBlocks3` recovers the $(3, 3)$ block $i$. -/
@[simp, grind =]
theorem blocki_fromBlocks3 (A B : Matrix (Fin n) (Fin n) R) (e : Matrix (Fin n) Unit R)
    (C D : Matrix (Fin n) (Fin n) R) (f : Matrix (Fin n) Unit R)
    (g h : Matrix Unit (Fin n) R) (i : Matrix Unit Unit R) :
    blocki (fromBlocks3 A B e C D f g h i) = i := rfl

/-- Reassembling the nine extracted blocks via `fromBlocks3` recovers the original matrix. -/
@[simp, grind =]
theorem fromBlocks3_blocks (w : Matrix (OrthogonalIndex n) (OrthogonalIndex n) R) :
    fromBlocks3 (blockA w) (blockB w) (blocke w) (blockC w) (blockD w) (blockf w)
      (blockg w) (blockh w) (blocki w) = w := by
  simp only [fromBlocks3, blockA, blockB, blocke, blockC, blockD, blockf, blockg, blockh, blocki,
    fromBlocks_toBlocks, fromRows_toRows, fromCols_toCols]

/-- Transposing a $3 \times 3$ block matrix transposes each block and reflects across the main
block diagonal. -/
@[simp, grind =]
theorem fromBlocks3_transpose (A B : Matrix (Fin n) (Fin n) R) (e : Matrix (Fin n) Unit R)
    (C D : Matrix (Fin n) (Fin n) R) (f : Matrix (Fin n) Unit R)
    (g h : Matrix Unit (Fin n) R) (i : Matrix Unit Unit R) :
    (fromBlocks3 A B e C D f g h i)ᵀ = fromBlocks3 Aᵀ Cᵀ gᵀ Bᵀ Dᵀ hᵀ eᵀ fᵀ iᵀ := by
  simp [fromBlocks3, fromBlocks_transpose, transpose_fromRows, transpose_fromCols]

/-- Row-partitioned $2 \times 1$ block matrices add componentwise. -/
@[simp, grind =]
theorem fromRows_add {m₁ m₂ k : Type*} [Add R]
    (e₁ : Matrix m₁ k R) (f₁ : Matrix m₂ k R) (e₂ : Matrix m₁ k R) (f₂ : Matrix m₂ k R) :
    fromRows e₁ f₁ + fromRows e₂ f₂ = fromRows (e₁ + e₂) (f₁ + f₂) := by
  ext (_ | _) _ <;> rfl

/-- Column-partitioned $1 \times 2$ block matrices add componentwise. -/
@[simp, grind =]
theorem fromCols_add {k n₁ n₂ : Type*} [Add R]
    (g₁ : Matrix k n₁ R) (h₁ : Matrix k n₂ R) (g₂ : Matrix k n₁ R) (h₂ : Matrix k n₂ R) :
    fromCols g₁ h₁ + fromCols g₂ h₂ = fromCols (g₁ + g₂) (h₁ + h₂) := by
  ext _ (_ | _) <;> rfl

/-- Block multiplication rule for $3 \times 3$ partitioned matrices constructed via
`fromBlocks3`. -/
@[simp, grind =]
theorem fromBlocks3_mul [Semiring R]
    (A₁ B₁ : Matrix (Fin n) (Fin n) R) (e₁ : Matrix (Fin n) Unit R)
    (C₁ D₁ : Matrix (Fin n) (Fin n) R) (f₁ : Matrix (Fin n) Unit R)
    (g₁ h₁ : Matrix Unit (Fin n) R) (i₁ : Matrix Unit Unit R)
    (A₂ B₂ : Matrix (Fin n) (Fin n) R) (e₂ : Matrix (Fin n) Unit R)
    (C₂ D₂ : Matrix (Fin n) (Fin n) R) (f₂ : Matrix (Fin n) Unit R)
    (g₂ h₂ : Matrix Unit (Fin n) R) (i₂ : Matrix Unit Unit R) :
    fromBlocks3 A₁ B₁ e₁ C₁ D₁ f₁ g₁ h₁ i₁ * fromBlocks3 A₂ B₂ e₂ C₂ D₂ f₂ g₂ h₂ i₂ =
      fromBlocks3
        (A₁ * A₂ + B₁ * C₂ + e₁ * g₂) (A₁ * B₂ + B₁ * D₂ + e₁ * h₂) (A₁ * e₂ + B₁ * f₂ + e₁ * i₂)
        (C₁ * A₂ + D₁ * C₂ + f₁ * g₂) (C₁ * B₂ + D₁ * D₂ + f₁ * h₂) (C₁ * e₂ + D₁ * f₂ + f₁ * i₂)
        (g₁ * A₂ + h₁ * C₂ + i₁ * g₂) (g₁ * B₂ + h₁ * D₂ + i₁ * h₂)
        (g₁ * e₂ + h₁ * f₂ + i₁ * i₂) := by
  simp [fromBlocks3, fromBlocks_multiply, fromBlocks_mul_fromRows,
    fromCols_mul_fromBlocks, fromCols_mul_fromRows, fromBlocks_add, fromRows_add, fromCols_add,
    add_assoc]

/-- The trace of a $3 \times 3$ block matrix is the sum of the traces of its diagonal blocks. -/
@[simp, grind =]
theorem trace_fromBlocks3 [AddCommMonoid R]
    (A B : Matrix (Fin n) (Fin n) R) (e : Matrix (Fin n) Unit R)
    (C D : Matrix (Fin n) (Fin n) R) (f : Matrix (Fin n) Unit R)
    (g h : Matrix Unit (Fin n) R) (i : Matrix Unit Unit R) :
    (fromBlocks3 A B e C D f g h i).trace = A.trace + D.trace + i () () := by
  simp [fromBlocks3, Matrix.trace, Fintype.sum_sum_type]

/-- The diagonal projection matrix $I_r = \mathrm{diag}(\underbrace{1, \dots, 1}_{r},
\underbrace{0, \dots, 0}_{n-r})$ on `Fin n`. -/
def projDiag (n r : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin n) (Fin n) R :=
  diagonal fun i : Fin n ↦ if i.val < r then 1 else 0

/-- Definitional unfolding for `Matrix.projDiag`. -/
theorem projDiag_def (n r : ℕ) (R : Type*) [Zero R] [One R] :
    projDiag n r R = diagonal fun i : Fin n ↦ if i.val < r then 1 else 0 := rfl

/-- Diagonal entry of the projection matrix `projDiag n r R`: `1` when `i.val < r` and `0`
otherwise. -/
@[simp, grind =]
theorem projDiag_apply_self [Zero R] [One R] (i : Fin n) :
    projDiag n r R i i = if i.val < r then 1 else 0 := by
  simp [projDiag]

/-- Off-diagonal entries of the projection matrix `projDiag n r R` vanish. -/
@[simp, grind =]
theorem projDiag_apply_of_ne [Zero R] [One R] {i j : Fin n} (h : i ≠ j) :
    projDiag n r R i j = 0 := by
  simp [projDiag, h]

end PartitionedBlocks

/-! ### Orthogonal and symplectic parabolic matrices and Bruhat trace identities -/

section ParabolicTraceIdentities

variable {n r : ℕ} {R : Type*} [CommRing R]

variable (r) in
/-- The diagonal projection matrix $I_r$ is symmetric: $I_r^T = I_r$. -/
@[simp, grind =]
theorem projDiag_transpose : (projDiag n r R)ᵀ = projDiag n r R := by simp [projDiag]

variable (r) in
/-- The diagonal projection matrix $I_r$ is idempotent: $I_r^2 = I_r$. -/
@[simp, grind =]
theorem projDiag_mul_self : projDiag n r R * projDiag n r R = projDiag n r R := by
  ext i j; simp only [projDiag, diagonal_mul_diagonal]
  by_cases hij : i = j
  · subst hij; by_cases hr : i.val < r <;> simp [hr]
  · simp [hij]

variable (n r R) in
/-- The Weyl element $\sigma_r = \begin{bmatrix} 1 - I_r & I_r & 0 \\ I_r & 1 - I_r & 0 \\
0 & 0 & 1 \end{bmatrix}$ on `OrthogonalIndex n`. -/
def weylSigma : Matrix (OrthogonalIndex n) (OrthogonalIndex n) R :=
  fromBlocks3 (1 - projDiag n r R) (projDiag n r R) 0 (projDiag n r R) (1 - projDiag n r R) 0 0 0 1

variable (n r R) in
/-- Definitional unfolding for `Matrix.weylSigma`. -/
theorem weylSigma_def :
    weylSigma n r R =
      fromBlocks3 (1 - projDiag n r R) (projDiag n r R) 0 (projDiag n r R) (1 - projDiag n r R)
        0 0 0 1 := rfl

variable (n R) in
/-- The reflection matrix $\rho = \mathrm{diag}(1_n, 1_n, -1)$ on `OrthogonalIndex n`. -/
def rhoMatrix : Matrix (OrthogonalIndex n) (OrthogonalIndex n) R :=
  fromBlocks3 1 0 0 0 1 0 0 0 (-1)

variable (n R) in
/-- Definitional unfolding for `Matrix.rhoMatrix`. -/
theorem rhoMatrix_def : rhoMatrix n R = fromBlocks3 1 0 0 0 1 0 0 0 (-1) := rfl

variable (n R) in
/-- The split orthogonal symmetric bilinear form matrix
$J_{2n+1} = \begin{bmatrix} 0 & 1_n & 0 \\ 1_n & 0 & 0 \\ 0 & 0 & 1 \end{bmatrix}$ on
`OrthogonalIndex n`. -/
def splitOrthogonalForm : Matrix (OrthogonalIndex n) (OrthogonalIndex n) R :=
  fromBlocks3 0 1 0 1 0 0 0 0 1

variable (n R) in
/-- Definitional unfolding for `Matrix.splitOrthogonalForm`. -/
theorem splitOrthogonalForm_def :
    splitOrthogonalForm n R = fromBlocks3 0 1 0 1 0 0 0 0 1 := rfl

/-- The diagonal block factor $\begin{bmatrix} A & 0 & 0 \\ 0 & (A^{-1})^T & 0 \\
0 & 0 & i \end{bmatrix}$ appearing in the parabolic subgroup of $\mathrm{O}(2n+1, R)$. -/
def parabolicDiag (A : GL (Fin n) R) (i : R) :
    Matrix (OrthogonalIndex n) (OrthogonalIndex n) R :=
  fromBlocks3 A.val 0 0 0 (A⁻¹.val)ᵀ 0 0 0 (unitMatrix i)

/-- Definitional unfolding for `Matrix.parabolicDiag`. -/
theorem parabolicDiag_def (A : GL (Fin n) R) (i : R) :
    parabolicDiag A i = fromBlocks3 A.val 0 0 0 (A⁻¹.val)ᵀ 0 0 0 (unitMatrix i) := rfl

/-- The unipotent block factor $\begin{bmatrix} 1_n & B & -h^T \\ 0 & 1_n & 0 \\
0 & h & 1 \end{bmatrix}$ appearing in the parabolic subgroup of $\mathrm{O}(2n+1, R)$. -/
def parabolicUnipotent (B : Matrix (Fin n) (Fin n) R) (h : Matrix Unit (Fin n) R) :
    Matrix (OrthogonalIndex n) (OrthogonalIndex n) R :=
  fromBlocks3 1 B (-hᵀ) 0 1 0 0 h 1

/-- Definitional unfolding for `Matrix.parabolicUnipotent`. -/
theorem parabolicUnipotent_def (B : Matrix (Fin n) (Fin n) R) (h : Matrix Unit (Fin n) R) :
    parabolicUnipotent B h = fromBlocks3 1 B (-hᵀ) 0 1 0 0 h 1 := rfl

/-- Predicate on a pair $(B, h)$ of an $n \times n$ matrix $B$ and a $1 \times n$ row vector $h$
stating the orthogonal unipotent relation $B + B^T + h^T h = 0$. -/
def IsParabolicUnipotentPair (B : Matrix (Fin n) (Fin n) R) (h : Matrix Unit (Fin n) R) : Prop :=
  B + Bᵀ + hᵀ * h = 0

/-- Unfolding equivalence for `IsParabolicUnipotentPair`. -/
@[simp, grind =]
theorem isParabolicUnipotentPair_iff {B : Matrix (Fin n) (Fin n) R}
    {h : Matrix Unit (Fin n) R} : IsParabolicUnipotentPair B h ↔ B + Bᵀ + hᵀ * h = 0 := Iff.rfl

/-- The unipotent block `parabolicUnipotent B h` preserves the split orthogonal form
`splitOrthogonalForm n R` if and only if `(B, h)` satisfies `IsParabolicUnipotentPair B h`. -/
@[simp, grind =]
theorem parabolicUnipotent_mul_splitOrthogonalForm_mul_transpose_eq_iff
    (B : Matrix (Fin n) (Fin n) R) (h : Matrix Unit (Fin n) R) :
    parabolicUnipotent B h * splitOrthogonalForm n R * (parabolicUnipotent B h)ᵀ =
      splitOrthogonalForm n R ↔ IsParabolicUnipotentPair B h := by
  have hprod : parabolicUnipotent B h * splitOrthogonalForm n R * (parabolicUnipotent B h)ᵀ =
      fromBlocks3 (B + Bᵀ + hᵀ * h) 1 0 1 0 0 0 0 1 := by
    simp [parabolicUnipotent, splitOrthogonalForm]
  rw [hprod, isParabolicUnipotentPair_iff]
  exact ⟨fun heq ↦ by simpa [splitOrthogonalForm] using congr_arg blockA heq,
    fun h0 ↦ by rw [h0, splitOrthogonalForm]⟩

/-- The zero pair $(0, 0)$ satisfies `IsParabolicUnipotentPair`. -/
theorem isParabolicUnipotentPair_zero :
    IsParabolicUnipotentPair (0 : Matrix (Fin n) (Fin n) R) 0 := by simp [IsParabolicUnipotentPair]

/-- The parabolic matrix $d(A, 1) u(B, h)$ in $Q(2n+1, R)$ constructed from $A \in \mathrm{GL}_n(R)$
and $(B, h)$. -/
def mkParabolicQMat (A : GL (Fin n) R) (B : Matrix (Fin n) (Fin n) R)
    (h : Matrix Unit (Fin n) R) : Matrix (OrthogonalIndex n) (OrthogonalIndex n) R :=
  parabolicDiag A 1 * parabolicUnipotent B h

/-- Definitional unfolding for `Matrix.mkParabolicQMat`. -/
theorem mkParabolicQMat_def (A : GL (Fin n) R) (B : Matrix (Fin n) (Fin n) R)
    (h : Matrix Unit (Fin n) R) :
    mkParabolicQMat A B h = parabolicDiag A 1 * parabolicUnipotent B h := rfl

/-- Explicit $3 \times 3$ block form of `mkParabolicQMat A B h`. -/
@[grind =]
theorem mkParabolicQMat_eq_fromBlocks3 (A : GL (Fin n) R) (B : Matrix (Fin n) (Fin n) R)
    (h : Matrix Unit (Fin n) R) :
    mkParabolicQMat A B h =
      fromBlocks3 A.val (A.val * B) (-A.val * hᵀ) 0 (A⁻¹.val)ᵀ 0 0 h 1 := by
  simp [mkParabolicQMat, parabolicDiag, parabolicUnipotent, unitMatrix_one, fromBlocks3_mul,
    Matrix.mul_neg]

/-- The Siegel parabolic matrix $\hat{p}(A, S) = \begin{bmatrix} A & A S \\ 0 & (A^{-1})^T
\end{bmatrix}$ on `Fin n ⊕ Fin n`. -/
def siegelParabolicMat (A : GL (Fin n) R) (S : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  fromBlocks A.val (A.val * S) 0 (A⁻¹.val)ᵀ

/-- Definitional unfolding for `Matrix.siegelParabolicMat`. -/
theorem siegelParabolicMat_def (A : GL (Fin n) R) (S : Matrix (Fin n) (Fin n) R) :
    siegelParabolicMat A S = fromBlocks A.val (A.val * S) 0 (A⁻¹.val)ᵀ := rfl

variable (n r R) in
/-- The symplectic Weyl representative $\hat{\sigma}_r = \begin{bmatrix} 1 - I_r & -I_r \\
I_r & 1 - I_r \end{bmatrix}$ on `Fin n ⊕ Fin n`. -/
def weylSigmaSymplecticMat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  fromBlocks (1 - projDiag n r R) (-projDiag n r R) (projDiag n r R) (1 - projDiag n r R)

variable (n r R) in
/-- Definitional unfolding for `Matrix.weylSigmaSymplecticMat`. -/
theorem weylSigmaSymplecticMat_def :
    weylSigmaSymplecticMat n r R =
      fromBlocks (1 - projDiag n r R) (-projDiag n r R) (projDiag n r R) (1 - projDiag n r R) := rfl

/-- Core trace functional on $(2n+1) \times (2n+1)$ partitioned matrices attached to the Bruhat
Weyl representative $\sigma_r$:
$\mathcal{T}_r(w) := \mathrm{Tr}(A(w)(1_n - I_r)) +
  \mathrm{Tr}(D(w)(1_n - I_r)) + \mathrm{Tr}(B(w) I_r).$ -/
def parabolicTraceCore (r : ℕ) (w : Matrix (OrthogonalIndex n) (OrthogonalIndex n) R) : R :=
  (blockA w * (1 - projDiag n r R)).trace + (blockD w * (1 - projDiag n r R)).trace +
    (blockB w * projDiag n r R).trace

/-- Definitional unfolding for `Matrix.parabolicTraceCore`. -/
theorem parabolicTraceCore_def (r : ℕ) (w : Matrix (OrthogonalIndex n) (OrthogonalIndex n) R) :
    parabolicTraceCore r w =
      (blockA w * (1 - projDiag n r R)).trace + (blockD w * (1 - projDiag n r R)).trace +
        (blockB w * projDiag n r R).trace := rfl

/-- For any matrix $w$ on `OrthogonalIndex n` with $C(w) = 0$, $f(w) = 0$, $g(w) = 0$, and
$i(w) = 1$, $\mathrm{Tr}(w \sigma_r) = 1 + \mathcal{T}_r(w)$. -/
theorem trace_mul_weylSigma_of_blocks (r : ℕ)
    (w : Matrix (OrthogonalIndex n) (OrthogonalIndex n) R)
    (hC : blockC w = 0) (hf : blockf w = 0) (hg : blockg w = 0) (hi : blocki w = 1) :
    (w * weylSigma n r R).trace = 1 + parabolicTraceCore r w := by
  conv_lhs => rw [← fromBlocks3_blocks w, weylSigma]
  rw [hC, hf, hg, hi, fromBlocks3_mul, trace_fromBlocks3]
  simp only [parabolicTraceCore, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one,
    add_zero, zero_add, trace_add, one_apply_eq]
  ring

/-- For any matrix $w$ on `OrthogonalIndex n` with $C(w) = 0$, $f(w) = 0$, $g(w) = 0$, and
$i(w) = 1$, $\mathrm{Tr}(\rho w \sigma_r) = -1 + \mathcal{T}_r(w)$. -/
theorem trace_rhoMatrix_mul_mul_weylSigma_of_blocks (r : ℕ)
    (w : Matrix (OrthogonalIndex n) (OrthogonalIndex n) R)
    (hC : blockC w = 0) (hf : blockf w = 0) (hg : blockg w = 0) (hi : blocki w = 1) :
    (rhoMatrix n R * w * weylSigma n r R).trace = -1 + parabolicTraceCore r w := by
  conv_lhs => rw [← fromBlocks3_blocks w, rhoMatrix, weylSigma]
  rw [hC, hf, hg, hi, fromBlocks3_mul, fromBlocks3_mul, trace_fromBlocks3]
  have hneg1 : (-1 : Matrix Unit Unit R) () () = -1 := by rw [Matrix.neg_apply, Matrix.one_apply_eq]
  simp only [parabolicTraceCore, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one,
    Matrix.neg_mul, add_zero, zero_add, trace_add, hneg1]
  ring

/-- Evaluation of `parabolicTraceCore` on `mkParabolicQMat A B h`. -/
@[simp, grind =]
theorem parabolicTraceCore_mkParabolicQMat (r : ℕ) (A : GL (Fin n) R)
    (B : Matrix (Fin n) (Fin n) R) (h : Matrix Unit (Fin n) R) :
    parabolicTraceCore r (mkParabolicQMat A B h) =
      (A.val * (1 - projDiag n r R)).trace + ((A⁻¹.val)ᵀ * (1 - projDiag n r R)).trace +
        (A.val * B * projDiag n r R).trace := by
  rw [parabolicTraceCore, mkParabolicQMat_eq_fromBlocks3, blockA_fromBlocks3, blockD_fromBlocks3,
    blockB_fromBlocks3]

/-- For $w = d(A, 1) u(B, h) = \mathrm{mkParabolicQMat}(A, B, h)$,
$\mathrm{Tr}(w \sigma_r) = \mathrm{Tr}(A(1_n - I_r) + A B I_r) +
  \mathrm{Tr}((A^{-1})^T (1_n - I_r)) + 1.$ -/
theorem trace_mkParabolicQMat_mul_weylSigma (r : ℕ) (A : GL (Fin n) R)
    (B : Matrix (Fin n) (Fin n) R) (h : Matrix Unit (Fin n) R) :
    (mkParabolicQMat A B h * weylSigma n r R).trace =
      (A.val * (1 - projDiag n r R) + A.val * B * projDiag n r R).trace +
        ((A⁻¹.val)ᵀ * (1 - projDiag n r R)).trace + 1 := by
  rw [trace_mul_weylSigma_of_blocks r (mkParabolicQMat A B h), parabolicTraceCore_mkParabolicQMat,
    trace_add]
  · ring
  all_goals rw [mkParabolicQMat_eq_fromBlocks3]; rfl

/-- For $w = d(A, 1) u(B, h) = \mathrm{mkParabolicQMat}(A, B, h)$,
$\mathrm{Tr}(\rho w \sigma_r) = \mathrm{Tr}(A(1_n - I_r) + A B I_r) +
  \mathrm{Tr}((A^{-1})^T (1_n - I_r)) - 1.$ -/
theorem trace_rhoMatrix_mul_mkParabolicQMat_mul_weylSigma (r : ℕ) (A : GL (Fin n) R)
    (B : Matrix (Fin n) (Fin n) R) (h : Matrix Unit (Fin n) R) :
    (rhoMatrix n R * mkParabolicQMat A B h * weylSigma n r R).trace =
      (A.val * (1 - projDiag n r R) + A.val * B * projDiag n r R).trace +
        ((A⁻¹.val)ᵀ * (1 - projDiag n r R)).trace - 1 := by
  rw [trace_rhoMatrix_mul_mul_weylSigma_of_blocks r (mkParabolicQMat A B h),
    parabolicTraceCore_mkParabolicQMat, trace_add]
  · ring
  all_goals rw [mkParabolicQMat_eq_fromBlocks3]; rfl

/-- Trace formula for the symplectic Siegel parabolic matrix $\hat{p}(A, S)$ multiplied by the
symplectic Weyl representative $\hat{\sigma}_r$:
$\mathrm{Tr}(\hat{p}(A, S) \hat{\sigma}_r) =
  \mathrm{Tr}(A(1_n - I_r)) + \mathrm{Tr}((A^{-1})^T (1_n - I_r)) +
  \mathrm{Tr}(A S I_r) = \mathcal{T}_r(q(A, S, 0)).$ -/
theorem trace_siegelParabolicMat_mul_weylSigmaSymplecticMat (r : ℕ) (A : GL (Fin n) R)
    (S : Matrix (Fin n) (Fin n) R) :
    (siegelParabolicMat A S * weylSigmaSymplecticMat n r R).trace =
      parabolicTraceCore r (mkParabolicQMat A S 0) := by
  rw [siegelParabolicMat_def, weylSigmaSymplecticMat_def, fromBlocks_multiply]
  simp only [Matrix.trace, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₂₂,
    Matrix.add_apply, diag_apply, Matrix.zero_mul, zero_add, sum_add_distrib,
    parabolicTraceCore_mkParabolicQMat]
  ring

/-- Transposed unipotent trace identity $\mathrm{Tr}(A U^T I_r) = \mathrm{Tr}(A^T I_r U)$. -/
theorem trace_mul_transpose_mul_projDiag (A U : Matrix (Fin n) (Fin n) R) (r : ℕ) :
    (A * Uᵀ * projDiag n r R).trace = (Aᵀ * projDiag n r R * U).trace := by
  set Ir := projDiag n r R
  calc (A * Uᵀ * Ir).trace = (A * Uᵀ * Ir)ᵀ.trace := (Matrix.trace_transpose _).symm
    _ = (Irᵀ * (Uᵀᵀ * Aᵀ)).trace := by simp only [transpose_mul, Matrix.mul_assoc]
    _ = ((Ir * U) * Aᵀ).trace := by rw [projDiag_transpose, transpose_transpose, Matrix.mul_assoc]
    _ = (Aᵀ * Ir * U).trace := by rw [Matrix.trace_mul_comm (Ir * U) Aᵀ, Matrix.mul_assoc]

/-- Skew-symmetric unipotent trace identity:
$\mathrm{Tr}(A (U - U^T) I_r) = \mathrm{Tr}((I_r A - A^T I_r) U)$. -/
theorem trace_mul_sub_transpose_mul_projDiag (A U : Matrix (Fin n) (Fin n) R) (r : ℕ) :
    (A * (U - Uᵀ) * projDiag n r R).trace =
      ((projDiag n r R * A - Aᵀ * projDiag n r R) * U).trace := by
  rw [mul_sub, sub_mul, trace_sub, Matrix.trace_mul_comm (A * U) (projDiag n r R),
    ← Matrix.mul_assoc (projDiag n r R) A U, trace_mul_transpose_mul_projDiag, ← trace_sub, sub_mul]

/-- Symmetric unipotent trace identity:
$\mathrm{Tr}(A (U + U^T) I_r) = \mathrm{Tr}((I_r A + A^T I_r) U)$. -/
theorem trace_mul_add_transpose_mul_projDiag (A U : Matrix (Fin n) (Fin n) R) (r : ℕ) :
    (A * (U + Uᵀ) * projDiag n r R).trace =
      ((projDiag n r R * A + Aᵀ * projDiag n r R) * U).trace := by
  rw [mul_add, add_mul, trace_add, Matrix.trace_mul_comm (A * U) (projDiag n r R),
    ← Matrix.mul_assoc (projDiag n r R) A U, trace_mul_transpose_mul_projDiag, ← trace_add, add_mul]

/-- For a parabolic unipotent pair `(B, h)`, the symmetric part `B + Bᵀ` in the parabolic trace
core satisfies $\mathrm{Tr}(A (B + B^T) I_r) = -\mathrm{Tr}(A h^T h I_r)$. -/
theorem IsParabolicUnipotentPair.trace_mul_add_transpose_mul_projDiag
    {B : Matrix (Fin n) (Fin n) R} {h : Matrix Unit (Fin n) R}
    (hB : IsParabolicUnipotentPair B h) (A : Matrix (Fin n) (Fin n) R) (r : ℕ) :
    (A * (B + Bᵀ) * projDiag n r R).trace = -(A * (hᵀ * h) * projDiag n r R).trace := by
  rw [eq_neg_of_add_eq_zero_left hB, Matrix.mul_neg, Matrix.neg_mul, trace_neg]

/-- Diagonal unipotent trace identity:
$\mathrm{Tr}(A \cdot \mathrm{diagonal}(d) \cdot I_r) = \sum_{i \in \mathrm{Fin}\,n}
d_i (I_r A)_{i, i}$. -/
theorem trace_mul_diagonal_mul_projDiag (A : Matrix (Fin n) (Fin n) R) (d : Fin n → R) (r : ℕ) :
    (A * diagonal d * projDiag n r R).trace =
      ∑ i : Fin n, d i * diag (projDiag n r R * A) i := by
  rw [Matrix.trace_mul_comm (A * diagonal d) (projDiag n r R), ← Matrix.mul_assoc,
    Matrix.trace_mul_comm (projDiag n r R * A) (diagonal d)]
  simp [Matrix.trace]

/-- Character sum over diagonal unipotent blocks: for a primitive additive character $\psi$ on a
finite commutative ring $R$ and any $A \in M_n(R)$,
$\sum_{d : \mathrm{Fin}\,n \to R} \psi(\mathrm{Tr}(A \cdot \mathrm{diagonal}(d)
  \cdot I_r)) =
  \begin{cases} |R|^n, & \text{if } \forall i,\, (I_r A)_{i, i} = 0, \\
  0, & \text{otherwise.} \end{cases}$ -/
theorem sum_addChar_trace_mul_diagonal_mul_projDiag [Fintype R] [DecidableEq R]
    {ψ : AddChar R ℂ} (hψ : ψ.IsPrimitive) (A : Matrix (Fin n) (Fin n) R) (r : ℕ) :
    (∑ d : Fin n → R, ψ (A * diagonal d * projDiag n r R).trace) =
      if ∀ i : Fin n, diag (projDiag n r R * A) i = 0 then (Fintype.card R : ℂ) ^ n else 0 := by
  have hsum : ∀ d : Fin n → R,
      ψ (∑ i : Fin n, d i * diag (projDiag n r R * A) i) =
        ∏ i : Fin n, ψ (d i * diag (projDiag n r R * A) i) := fun d ↦ by
    induction (univ : Finset (Fin n)) using Finset.cons_induction <;>
      simp only [sum_cons, prod_cons, AddChar.map_add_eq_mul, sum_empty, prod_empty,
        AddChar.map_zero_eq_one, *]
  simp_rw [trace_mul_diagonal_mul_projDiag, hsum]
  rw [← Fintype.prod_sum (f := fun i x ↦ ψ (x * diag (projDiag n r R * A) i))]
  have hfactor : ∀ i : Fin n,
      (∑ x : R, ψ (x * diag (projDiag n r R * A) i)) =
        if diag (projDiag n r R * A) i = 0 then (Fintype.card R : ℂ) else 0 :=
    fun i ↦ by simpa [-diag_apply] using AddChar.sum_mulShift (diag (projDiag n r R * A) i) hψ
  simp_rw [hfactor]
  by_cases hall : ∀ i : Fin n, diag (projDiag n r R * A) i = 0
  · simp [-diag_apply, hall]
  · simp only [hall, ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ := not_forall.mp hall
    exact prod_eq_zero (mem_univ i₀) (by simp only [hi₀, ↓reduceIte])

end ParabolicTraceIdentities

end Matrix
