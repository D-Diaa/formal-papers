module

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Algebra.Regular.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Endoscopic-Klingen Congruence Ideals and Symplectic Selmer Lattices for GSp(4)

This module develops the algebraic and cohomological machinery of Ribet--Urban lattice rescaling,
endoscopic Yoshida and Klingen--Eisenstein congruence cocycles, and Bloch--Kato Selmer torsion
bounds for genus-two symplectic Galois representations:
1. Block `2 x 2` symplectic similitude matrices (`symplecticForm4`, `IsSymplecticSimilitude`,
   `symplecticAdjoint`) and Siegel Levi, parabolic, and unipotent characterizations.
2. Ribet--Urban lattice rescaling (`latticeScaleDiag`, `SympCongruenceRep`), dual-lattice
   equivalence under `IsRegular`, twisted `1`-cocycles (`IsTwistedCocycle`), and `Sym₂` symmetry.
3. Twisted coboundaries (`IsTwistedCoboundary`), unipotent Siegel splitting, Bloch--Kato Selmer
   submodules (`blochKatoSelmerSubmodule`, `sympBlochKatoSelmerSubmodule`), and `p ^ m` torsion.
4. Yoshida `2 ⊕ 2` (`yoshidaHomEquivFin4`, `sym2Submodule`) versus Klingen `1 ⊕ 2 ⊕ 1`
   (`IsInKlingenPerp`, `klingenLeviBlock`) and Saito--Kurokawa projection (`SaitoKurokawaTwist`).
5. Closed ground realizations over `ℤ`, `ZMod 25`, and `ZMod 9` plus sharpness counterexamples
   over `ℚ`, `ZMod 5`, `ZMod 25`, and `ZMod 2`.

## References
* E. Urban, *Selmer groups and the Eisenstein--Klingen ideal*, Duke Math. J. **106** (2001),
  485--525, and Compos. Math. **127** (2001), 273--307.
* K. A. Ribet, *A modular construction of unramified p-extensions of ℚ(μₚ)*, Invent. Math. **34**
  (1976), 151--162.
* J. Brown, *Saito--Kurokawa lifts and applications to the Bloch--Kato conjecture*, Compos. Math.
  **143** (2007), 290--322.
* T. Berger and K. Klosin, *Deformations of Saito--Kurokawa representations and the Bloch--Kato
  conjecture*, Doc. Math. **25** (2020), 425--466.
-/

@[expose] public section

namespace NumberTheory.GaloisDeformation.UrbanSympLattice

/-! ### 1. Block `2 x 2` Symplectic Similitude Group `GSp₄(R)` and Siegel Parabolic Constraints -/

/-- Explicit constructor for a `2 x 2` matrix `[[a, b], [c, d]]` indexed by `Fin 2`. -/
def mat2 {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![a, b], ![c, d]]
/-- Upper-left `(0, 0)` entry of `mat2 a b c d`. -/
@[scoped simp] theorem mat2_zero_zero {R : Type*} (a b c d : R) : mat2 a b c d 0 0 = a := rfl
/-- Upper-right `(0, 1)` entry of `mat2 a b c d`. -/
@[scoped simp] theorem mat2_zero_one {R : Type*} (a b c d : R) : mat2 a b c d 0 1 = b := rfl
/-- Lower-left `(1, 0)` entry of `mat2 a b c d`. -/
@[scoped simp] theorem mat2_one_zero {R : Type*} (a b c d : R) : mat2 a b c d 1 0 = c := rfl
/-- Lower-right `(1, 1)` entry of `mat2 a b c d`. -/
@[scoped simp] theorem mat2_one_one {R : Type*} (a b c d : R) : mat2 a b c d 1 1 = d := rfl
/-- Entrywise extensionality for `2 x 2` matrices over `Fin 2`. -/
theorem mat2_ext_iff {R : Type*} {M N : Matrix (Fin 2) (Fin 2) R} :
    M = N ↔ M 0 0 = N 0 0 ∧ M 0 1 = N 0 1 ∧ M 1 0 = N 1 0 ∧ M 1 1 = N 1 1 := by
  rw [← Matrix.ext_iff]
  simp only [Fin.forall_fin_two, and_assoc]
/-- Decomposition of any `2 x 2` matrix as `mat2` of its four entries. -/
theorem eq_mat2_entries {R : Type*} (M : Matrix (Fin 2) (Fin 2) R) :
    M = mat2 (M 0 0) (M 0 1) (M 1 0) (M 1 1) := mat2_ext_iff.mpr ⟨rfl, rfl, rfl, rfl⟩
/-- The `2 x 2` zero matrix expressed via `mat2`. -/
theorem mat2_zero {R : Type*} [Zero R] : mat2 (0 : R) 0 0 0 = 0 :=
  mat2_ext_iff.mpr ⟨rfl, rfl, rfl, rfl⟩
/-- The `2 x 2` identity matrix expressed via `mat2`. -/
theorem mat2_one {R : Type*} [Zero R] [One R] : mat2 (1 : R) 0 0 1 = 1 :=
  mat2_ext_iff.mpr ⟨rfl, rfl, rfl, rfl⟩
/-- Addition of two `mat2` matrices. -/
theorem mat2_add {R : Type*} [Add R] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
    mat2 a₁ b₁ c₁ d₁ + mat2 a₂ b₂ c₂ d₂ = mat2 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) :=
  mat2_ext_iff.mpr ⟨rfl, rfl, rfl, rfl⟩
/-- Subtraction of two `mat2` matrices. -/
theorem mat2_sub {R : Type*} [Sub R] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
    mat2 a₁ b₁ c₁ d₁ - mat2 a₂ b₂ c₂ d₂ = mat2 (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) (d₁ - d₂) :=
  mat2_ext_iff.mpr ⟨rfl, rfl, rfl, rfl⟩
/-- Scalar multiplication on `mat2`. -/
theorem mat2_smul {S R : Type*} [SMul S R] (s : S) (a b c d : R) :
    s • mat2 a b c d = mat2 (s • a) (s • b) (s • c) (s • d) :=
  mat2_ext_iff.mpr ⟨rfl, rfl, rfl, rfl⟩
/-- Transpose of `mat2 a b c d` swaps `b` and `c`. -/
@[scoped simp] theorem mat2_transpose {R : Type*} (a b c d : R) :
    (mat2 a b c d).transpose = mat2 a c b d := mat2_ext_iff.mpr ⟨rfl, rfl, rfl, rfl⟩
/-- Product of two `2 x 2` matrices constructed via `mat2`. -/
theorem mat2_mul {R : Type*} [Semiring R] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
    mat2 a₁ b₁ c₁ d₁ * mat2 a₂ b₂ c₂ d₂ =
      mat2 (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂) (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  rw [mat2_ext_iff]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
/-- Action of a function entrywise on `mat2`. -/
theorem mat2_map {R S : Type*} (f : R → S) (a b c d : R) :
    (mat2 a b c d).map f = mat2 (f a) (f b) (f c) (f d) := mat2_ext_iff.mpr ⟨rfl, rfl, rfl, rfl⟩
/-- Determinant of `mat2 a b c d` equals `a * d - b * c`. -/
theorem det_mat2 {R : Type*} [CommRing R] (a b c d : R) : (mat2 a b c d).det = a * d - b * c :=
  Matrix.det_fin_two (mat2 a b c d)
/-- Standard `4 x 4` alternating symplectic matrix `J₄ = [[0, I₂], [-I₂, 0]]` on `Fin 2 ⊕ Fin 2`. -/
def symplecticForm4 (R : Type*) [CommRing R] : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R :=
  Matrix.fromBlocks 0 1 (-1) 0
/-- Skew-symmetry `J₄ᵀ = -J₄` of the standard symplectic matrix. -/
@[scoped simp] theorem symplecticForm4_transpose (R : Type*) [CommRing R] :
    (symplecticForm4 R).transpose = -symplecticForm4 R := by
  simp [symplecticForm4, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
/-- Complex-structure identity `J₄ * J₄ = -I₄` for the standard symplectic matrix. -/
@[scoped simp] theorem symplecticForm4_mul_self (R : Type*) [CommRing R] :
    symplecticForm4 R * symplecticForm4 R = -1 := by
  rw [symplecticForm4, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_neg]
  simp
/-- Ring homomorphisms preserve `symplecticForm4` entrywise. -/
theorem symplecticForm4_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (symplecticForm4 R).map f = symplecticForm4 S := by
  rw [← Matrix.ext_iff]
  simp [Sum.forall, Fin.forall_fin_two, symplecticForm4]
/-- Symplectic similitude condition `Mᵀ J₄ M = μ • J₄` defining `GSp₄(R)` with multiplier `μ`. -/
def IsSymplecticSimilitude {R : Type*} [CommRing R]
    (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) (μ : R) : Prop :=
  M.transpose * symplecticForm4 R * M = μ • symplecticForm4 R
/-- Exact `2 x 2` block characterization of `IsSymplecticSimilitude` on `Matrix.fromBlocks`. -/
theorem isSymplecticSimilitude_fromBlocks_iff {R : Type*} [CommRing R]
    (A B C D : Matrix (Fin 2) (Fin 2) R) (μ : R) :
    IsSymplecticSimilitude (Matrix.fromBlocks A B C D) μ ↔
      A.transpose * C = C.transpose * A ∧ B.transpose * D = D.transpose * B ∧
      A.transpose * D - C.transpose * B = μ • (1 : Matrix (Fin 2) (Fin 2) R) := by
  rw [IsSymplecticSimilitude, symplecticForm4, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul,
    Matrix.fromBlocks_inj]
  simp only [mul_zero, add_zero, zero_add, Matrix.mul_one, mul_neg, neg_mul, smul_zero, smul_neg]
  constructor
  · rintro ⟨h11, h12, _, h22⟩
    exact ⟨eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using h11),
      eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using h22),
      by simpa [sub_eq_add_neg, add_comm] using h12⟩
  · rintro ⟨hAC, hBD, hAD⟩
    refine ⟨by rw [hAC, neg_add_cancel], by rw [← hAD, sub_eq_add_neg, add_comm], ?_,
      by rw [hBD, neg_add_cancel]⟩
    have htr : D.transpose * A - B.transpose * C = μ • (1 : Matrix (Fin 2) (Fin 2) R) := by
      simpa only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_smul, Matrix.transpose_one] using congrArg Matrix.transpose hAD
    rw [← htr, neg_sub, sub_eq_add_neg, add_comm]
/-- The `4 x 4` identity matrix belongs to `GSp₄(R)` with unit similitude `μ = 1`. -/
theorem isSymplecticSimilitude_one (R : Type*) [CommRing R] :
    IsSymplecticSimilitude (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) 1 := by
  rw [IsSymplecticSimilitude, Matrix.transpose_one, one_mul, mul_one, one_smul]
/-- The alternating matrix `symplecticForm4 R` satisfies `IsSymplecticSimilitude` with `μ = 1`. -/
theorem isSymplecticSimilitude_symplecticForm4 (R : Type*) [CommRing R] :
    IsSymplecticSimilitude (symplecticForm4 R) 1 := by
  rw [IsSymplecticSimilitude, symplecticForm4_transpose, neg_mul, symplecticForm4_mul_self,
    neg_neg, one_mul, one_smul]
/-- Any scalar homothety `c • 1` belongs to `GSp₄(R)` with similitude factor `c * c`. -/
theorem isSymplecticSimilitude_smul_one {R : Type*} [CommRing R] (c : R) :
    IsSymplecticSimilitude (c • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R)) (c * c) := by
  rw [IsSymplecticSimilitude, Matrix.transpose_smul, Matrix.transpose_one, smul_mul_assoc,
    one_mul, mul_smul_comm, mul_one, smul_smul]
/-- Closure of `GSp₄(R)` under multiplication with multiplicative similitude `μ(M₁ M₂) = μ₁ μ₂`. -/
theorem isSymplecticSimilitude_mul {R : Type*} [CommRing R]
    {M₁ M₂ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R} {μ₁ μ₂ : R}
    (h₁ : IsSymplecticSimilitude M₁ μ₁) (h₂ : IsSymplecticSimilitude M₂ μ₂) :
    IsSymplecticSimilitude (M₁ * M₂) (μ₁ * μ₂) := by
  rw [IsSymplecticSimilitude, Matrix.transpose_mul]
  calc
    M₂.transpose * M₁.transpose * symplecticForm4 R * (M₁ * M₂)
        = M₂.transpose * (M₁.transpose * symplecticForm4 R * M₁) * M₂ := by simp only [mul_assoc]
    _ = μ₁ • (M₂.transpose * symplecticForm4 R * M₂) := by
          rw [h₁]
          simp only [mul_smul_comm, smul_mul_assoc]
    _ = (μ₁ * μ₂) • symplecticForm4 R := by rw [h₂, smul_smul]
/-- Multiplicative power rule `μ(M ^ n) = μ ^ n` for symplectic similitudes. -/
theorem isSymplecticSimilitude_pow {R : Type*} [CommRing R]
    {M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R} {μ : R}
    (hM : IsSymplecticSimilitude M μ) (n : ℕ) : IsSymplecticSimilitude (M ^ n) (μ ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using isSymplecticSimilitude_one R
  | succ k ih => simpa only [pow_succ] using isSymplecticSimilitude_mul ih hM
/-- Functoriality of `IsSymplecticSimilitude` along any ring homomorphism `f : R →+* S`. -/
theorem isSymplecticSimilitude_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R} {μ : R}
    (hM : IsSymplecticSimilitude M μ) : IsSymplecticSimilitude (M.map f) (f μ) := by
  have htr : (M.map f).transpose = M.transpose.map f := rfl
  rw [IsSymplecticSimilitude, htr, ← symplecticForm4_map f, ← Matrix.map_mul, ← Matrix.map_mul, hM]
  ext i j
  simp [Matrix.smul_apply]
/-- Uniqueness of the similitude multiplier `μ` over any commutative ring `R`. -/
theorem similitude_unique {R : Type*} [CommRing R]
    {M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R} {μ₁ μ₂ : R}
    (h₁ : IsSymplecticSimilitude M μ₁) (h₂ : IsSymplecticSimilitude M μ₂) : μ₁ = μ₂ := by
  simpa [symplecticForm4] using congrFun (congrFun (h₁.symm.trans h₂) (Sum.inl 0)) (Sum.inr 0)
/-- Contragredient symplectic adjoint `-J₄ Mᵀ J₄` used to invert `GSp₄` elements. -/
def symplecticAdjoint {R : Type*} [CommRing R]
    (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R :=
  -symplecticForm4 R * M.transpose * symplecticForm4 R
/-- Explicit block formula `[[Dᵀ, -Bᵀ], [-Cᵀ, Aᵀ]]` for `symplecticAdjoint`. -/
theorem symplecticAdjoint_fromBlocks {R : Type*} [CommRing R]
    (A B C D : Matrix (Fin 2) (Fin 2) R) : symplecticAdjoint (Matrix.fromBlocks A B C D) =
      Matrix.fromBlocks D.transpose (-B.transpose) (-C.transpose) A.transpose := by
  rw [symplecticAdjoint, symplecticForm4, Matrix.fromBlocks_neg, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp
/-- Left multiplication by `symplecticAdjoint M` yields `μ • 1` whenever `M ∈ GSp₄(R)`. -/
theorem symplecticAdjoint_mul_of_similitude {R : Type*} [CommRing R]
    {M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R} {μ : R}
    (hM : IsSymplecticSimilitude M μ) : symplecticAdjoint M * M = μ • 1 := by
  calc
    symplecticAdjoint M * M = -symplecticForm4 R * (M.transpose * symplecticForm4 R * M) := by
          simp only [symplecticAdjoint, mul_assoc]
    _ = μ • (-(symplecticForm4 R * symplecticForm4 R)) := by
          rw [hM]
          simp only [mul_smul_comm, neg_mul]
    _ = μ • 1 := by rw [symplecticForm4_mul_self, neg_neg]
/-- Right multiplication `M * symplecticAdjoint M = u • 1` when `μ = u` is a unit in `R`. -/
theorem mul_symplecticAdjoint_of_unit {R : Type*} [CommRing R]
    {M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R} (u : Rˣ)
    (hM : IsSymplecticSimilitude M (u : R)) : M * symplecticAdjoint M = (u : R) • 1 := by
  have hright : M * ((↑u⁻¹ : R) • symplecticAdjoint M) = 1 := mul_eq_one_comm.mp (by
    rw [smul_mul_assoc, symplecticAdjoint_mul_of_similitude hM, smul_smul, Units.inv_mul, one_smul])
  calc
    M * symplecticAdjoint M = (u : R) • (M * ((↑u⁻¹ : R) • symplecticAdjoint M)) := by
          rw [mul_smul_comm, smul_smul, Units.mul_inv, one_smul]
    _ = (u : R) • 1 := by rw [hright]
/-- Inversion inside `GSp₄(R)`: `(u⁻¹ • symplecticAdjoint M)` has similitude `u⁻¹`. -/
theorem isSymplecticSimilitude_inv_of_unit {R : Type*} [CommRing R]
    {M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R} (u : Rˣ)
    (hM : IsSymplecticSimilitude M (u : R)) :
    IsSymplecticSimilitude ((↑u⁻¹ : R) • symplecticAdjoint M) (↑u⁻¹ : R) := by
  let N := (↑u⁻¹ : R) • symplecticAdjoint M
  have hN : M * N = 1 := mul_eq_one_comm.mp (by
    rw [smul_mul_assoc, symplecticAdjoint_mul_of_similitude hM, smul_smul, Units.inv_mul, one_smul])
  have hNt : N.transpose * M.transpose = 1 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_one] using congrArg Matrix.transpose hN
  rw [IsSymplecticSimilitude]
  calc
    N.transpose * symplecticForm4 R * N
        = (↑u⁻¹ : R) • (N.transpose * ((u : R) • symplecticForm4 R) * N) := by
          simp only [mul_smul_comm, smul_mul_assoc, smul_smul, Units.inv_mul, one_smul]
    _ = (↑u⁻¹ : R) • ((N.transpose * M.transpose) * symplecticForm4 R * (M * N)) := by
          rw [← hM]
          simp only [mul_assoc]
    _ = (↑u⁻¹ : R) • symplecticForm4 R := by rw [hNt, hN, one_mul, mul_one]
/-- Block-diagonal Siegel Levi embedding `diag(A, D)` into `4 x 4` block matrices. -/
def siegelDiagBlock {R : Type*} [Zero R] (A D : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R := Matrix.fromBlocks A 0 0 D
/-- Block-diagonal Siegel Levi matrices multiply componentwise. -/
theorem siegelDiagBlock_mul {R : Type*} [CommRing R] (A₁ D₁ A₂ D₂ : Matrix (Fin 2) (Fin 2) R) :
    siegelDiagBlock A₁ D₁ * siegelDiagBlock A₂ D₂ = siegelDiagBlock (A₁ * A₂) (D₁ * D₂) := by
  simp [siegelDiagBlock, Matrix.fromBlocks_multiply]
/-- Siegel Levi similitude criterion: `diag(A, D) ∈ GSp₄(R)` iff `Aᵀ D = μ • I₂`. -/
theorem isSymplecticSimilitude_siegelDiagBlock_iff {R : Type*} [CommRing R]
    (A D : Matrix (Fin 2) (Fin 2) R) (μ : R) : IsSymplecticSimilitude (siegelDiagBlock A D) μ ↔
      A.transpose * D = μ • (1 : Matrix (Fin 2) (Fin 2) R) := by
  rw [siegelDiagBlock, isSymplecticSimilitude_fromBlocks_iff]
  simp
/-- Upper-triangular Siegel parabolic block matrix `[[A, B], [0, D]]`. -/
def siegelUpperBlock {R : Type*} [Zero R] (A B D : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R := Matrix.fromBlocks A B 0 D
/-- Multiplication law for upper-triangular Siegel parabolic block matrices. -/
theorem siegelUpperBlock_mul {R : Type*} [CommRing R]
    (A₁ B₁ D₁ A₂ B₂ D₂ : Matrix (Fin 2) (Fin 2) R) :
    siegelUpperBlock A₁ B₁ D₁ * siegelUpperBlock A₂ B₂ D₂ =
      siegelUpperBlock (A₁ * A₂) (A₁ * B₂ + B₁ * D₂) (D₁ * D₂) := by
  simp [siegelUpperBlock, Matrix.fromBlocks_multiply]
/-- Exact Siegel parabolic `GSp₄` criterion: `Aᵀ D = μ I₂` and `Bᵀ D = Dᵀ B`. -/
theorem isSymplecticSimilitude_siegelUpperBlock_iff {R : Type*} [CommRing R]
    (A B D : Matrix (Fin 2) (Fin 2) R) (μ : R) :
    IsSymplecticSimilitude (siegelUpperBlock A B D) μ ↔
      A.transpose * D = μ • (1 : Matrix (Fin 2) (Fin 2) R) ∧ B.transpose * D = D.transpose * B := by
  rw [siegelUpperBlock, isSymplecticSimilitude_fromBlocks_iff]
  simp only [mul_zero, Matrix.transpose_zero, zero_mul, sub_zero, true_and]
  exact and_comm
/-- Siegel unipotent upper-right matrix `[[I₂, S], [0, I₂]]`. -/
def siegelUnipotent {R : Type*} [CommRing R] (S : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R := siegelUpperBlock 1 S 1
/-- At `S = 0`, `siegelUnipotent 0` is the `4 x 4` identity matrix. -/
@[scoped simp] theorem siegelUnipotent_zero (R : Type*) [CommRing R] :
    siegelUnipotent (0 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  simp [siegelUnipotent, siegelUpperBlock, Matrix.fromBlocks_one]
/-- Additive homomorphism law on `siegelUnipotent`. -/
theorem siegelUnipotent_add {R : Type*} [CommRing R] (S₁ S₂ : Matrix (Fin 2) (Fin 2) R) :
    siegelUnipotent (S₁ + S₂) = siegelUnipotent S₁ * siegelUnipotent S₂ := by
  rw [siegelUnipotent, siegelUnipotent, siegelUnipotent, siegelUpperBlock_mul]
  simp [add_comm]
/-- Right inverse law `siegelUnipotent S * siegelUnipotent (-S) = 1`. -/
theorem mul_siegelUnipotent_neg {R : Type*} [CommRing R] (S : Matrix (Fin 2) (Fin 2) R) :
    siegelUnipotent S * siegelUnipotent (-S) = 1 := by
  rw [← siegelUnipotent_add, add_neg_cancel, siegelUnipotent_zero]
/-- Siegel unipotent radical characterization: `[[I₂, S], [0, I₂]] ∈ Sp₄(R)` iff `Sᵀ = S`. -/
theorem isSymplecticSimilitude_siegelUnipotent_iff {R : Type*} [CommRing R]
    (S : Matrix (Fin 2) (Fin 2) R) :
    IsSymplecticSimilitude (siegelUnipotent S) 1 ↔ S.transpose = S := by
  rw [siegelUnipotent, isSymplecticSimilitude_siegelUpperBlock_iff]
  simp

/-! ### 2. Urban--Ribet Symplectic Lattice Rescaling and Congruence Cocycles -/

/-- Ribet--Urban diagonal lattice rescaling operator `diag(I₂, ϖ^m I₂)`. -/
def latticeScaleDiag {R : Type*} [CommRing R] (ϖ : R) (m : ℕ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R := siegelDiagBlock 1 ((ϖ ^ m) • 1)
/-- The rescaling matrix `diag(I₂, ϖ^m I₂)` has symplectic similitude `ϖ ^ m`. -/
theorem isSymplecticSimilitude_latticeScaleDiag {R : Type*} [CommRing R] (ϖ : R) (m : ℕ) :
    IsSymplecticSimilitude (latticeScaleDiag ϖ m) (ϖ ^ m) := by
  rw [latticeScaleDiag, isSymplecticSimilitude_siegelDiagBlock_iff]
  simp
/-- Exponent additivity for `latticeScaleDiag`. -/
theorem latticeScaleDiag_mul {R : Type*} [CommRing R] (ϖ : R) (m n : ℕ) :
    latticeScaleDiag ϖ m * latticeScaleDiag ϖ n = latticeScaleDiag ϖ (m + n) := by
  rw [latticeScaleDiag, latticeScaleDiag, latticeScaleDiag, siegelDiagBlock_mul,
    mul_one, smul_mul_assoc, one_mul, smul_smul, ← pow_add]

/-- Integral representation specification with lower-left block scaled by `uniformizer ^ level`. -/
structure SympCongruenceRep (G R : Type*) where
  /-- Upper-left `2 x 2` block map `g ↦ A(g)`. -/
  upperLeft : G → Matrix (Fin 2) (Fin 2) R
  /-- Rescaled upper-right `2 x 2` extension block map `g ↦ U(g)`. -/
  upperRight : G → Matrix (Fin 2) (Fin 2) R
  /-- Rescaled lower-left `2 x 2` congruence block map `g ↦ C₀(g)`. -/
  lowerLeft : G → Matrix (Fin 2) (Fin 2) R
  /-- Lower-right `2 x 2` block map `g ↦ D(g)`. -/
  lowerRight : G → Matrix (Fin 2) (Fin 2) R
  /-- Similitude multiplier map `g ↦ μ(g)`. -/
  similitude : G → R
  /-- Congruence uniformizer or modulus generator `ϖ ∈ R`. -/
  uniformizer : R
  /-- Congruence exponent `m : ℕ` specifying level `ϖ ^ m`. -/
  level : ℕ

/-- Componentwise extensionality for `SympCongruenceRep`. -/
theorem sympCongruenceRep_ext {G R : Type*} {L₁ L₂ : SympCongruenceRep G R}
    (hUL : L₁.upperLeft = L₂.upperLeft) (hUR : L₁.upperRight = L₂.upperRight)
    (hLL : L₁.lowerLeft = L₂.lowerLeft) (hLR : L₁.lowerRight = L₂.lowerRight)
    (hSim : L₁.similitude = L₂.similitude) (hUni : L₁.uniformizer = L₂.uniformizer)
    (hLev : L₁.level = L₂.level) : L₁ = L₂ := by
  cases L₁
  cases L₂
  congr
/-- Ribet--Urban lattice realization `[[A(g), U(g)], [ϖ^m C₀(g), D(g)]]` with integral `U(g)`. -/
def rawRepMatrix {G R : Type*} [CommRing R] (L : SympCongruenceRep G R) (g : G) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R :=
  Matrix.fromBlocks (L.upperLeft g) (L.upperRight g)
    ((L.uniformizer ^ L.level) • L.lowerLeft g) (L.lowerRight g)
/-- Dual lattice realization `[[A(g), ϖ^m U(g)], [C₀(g), D(g)]]` before rescaling `U(g)`. -/
def dualLatticeMatrix {G R : Type*} [CommRing R] (L : SympCongruenceRep G R) (g : G) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R :=
  Matrix.fromBlocks (L.upperLeft g) ((L.uniformizer ^ L.level) • L.upperRight g)
    (L.lowerLeft g) (L.lowerRight g)
/-- Exact Ribet--Urban intertwining identity between `dualLatticeMatrix` and `rawRepMatrix`. -/
theorem latticeScaleDiag_intertwine {G R : Type*} [CommRing R] (L : SympCongruenceRep G R) (g : G) :
    latticeScaleDiag L.uniformizer L.level * dualLatticeMatrix L g =
      rawRepMatrix L g * latticeScaleDiag L.uniformizer L.level := by
  rw [latticeScaleDiag, siegelDiagBlock, dualLatticeMatrix, rawRepMatrix,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp
/-- Equivalence of `GSp₄` similitude on `rawRepMatrix` and `dualLatticeMatrix` under regularity. -/
theorem isSymplecticSimilitude_raw_iff_dual {G R : Type*} [CommRing R]
    (L : SympCongruenceRep G R) (hreg : IsRegular (L.uniformizer ^ L.level)) (g : G) :
    IsSymplecticSimilitude (rawRepMatrix L g) (L.similitude g) ↔
      IsSymplecticSimilitude (dualLatticeMatrix L g) (L.similitude g) := by
  rw [rawRepMatrix, dualLatticeMatrix, isSymplecticSimilitude_fromBlocks_iff,
    isSymplecticSimilitude_fromBlocks_iff]
  simp only [Matrix.transpose_smul, mul_smul_comm, smul_mul_assoc]
  constructor
  · rintro ⟨hAC, hUD, hAD⟩
    refine ⟨?_, congrArg (L.uniformizer ^ L.level • ·) hUD, hAD⟩
    ext i j
    exact hreg.left (by simpa [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun hAC i) j)
  · rintro ⟨hAC, hUD, hAD⟩
    refine ⟨congrArg (L.uniformizer ^ L.level • ·) hAC, ?_, hAD⟩
    ext i j
    exact hreg.left (by simpa [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun hUD i) j)
/-- Predicate that `L : SympCongruenceRep G R` defines a multiplicative `GSp₄(R)` representation. -/
def IsCongruenceRep {G R : Type*} [Monoid G] [CommRing R] (L : SympCongruenceRep G R) : Prop :=
  rawRepMatrix L 1 = 1 ∧ (∀ g h : G, rawRepMatrix L (g * h) = rawRepMatrix L g * rawRepMatrix L h) ∧
  ∀ g : G, IsSymplecticSimilitude (rawRepMatrix L g) (L.similitude g)
/-- Upper-left diagonal block reduced along a ring homomorphism `π : R →+* Q`. -/
def reducedDiagLeft {G R Q : Type*} [CommRing R] [CommRing Q]
    (L : SympCongruenceRep G R) (π : R →+* Q) (g : G) : Matrix (Fin 2) (Fin 2) Q :=
  (L.upperLeft g).map π
/-- Lower-right diagonal block reduced along a ring homomorphism `π : R →+* Q`. -/
def reducedDiagRight {G R Q : Type*} [CommRing R] [CommRing Q]
    (L : SympCongruenceRep G R) (π : R →+* Q) (g : G) : Matrix (Fin 2) (Fin 2) Q :=
  (L.lowerRight g).map π
/-- Extracted off-diagonal extension block `u(g) = U(g) mod ker π` over `Q`. -/
def reducedUpperRight {G R Q : Type*} [CommRing R] [CommRing Q]
    (L : SympCongruenceRep G R) (π : R →+* Q) (g : G) : Matrix (Fin 2) (Fin 2) Q :=
  (L.upperRight g).map π
/-- Whenever `π (ϖ ^ m) = 0`, `rawRepMatrix L g` reduces to an upper-triangular Siegel block. -/
theorem map_rawRepMatrix_eq_siegelUpperBlock {G R Q : Type*} [CommRing R] [CommRing Q]
    (L : SympCongruenceRep G R) (π : R →+* Q) (hπ : π (L.uniformizer ^ L.level) = 0) (g : G) :
    (rawRepMatrix L g).map π = siegelUpperBlock (reducedDiagLeft L π g)
      (reducedUpperRight L π g) (reducedDiagRight L π g) := by
  rw [← Matrix.ext_iff]
  simp [Sum.forall, rawRepMatrix, siegelUpperBlock, reducedDiagLeft, reducedDiagRight,
    reducedUpperRight, hπ]
/-- Twisted `1`-cocycle equation `u(g h) = ρ₁(g) u(h) + u(g) ρ₂(h)` for `2 x 2` matrix blocks. -/
def IsTwistedCocycle {G Q : Type*} [Mul G] [CommRing Q]
    (ρ₁ ρ₂ u : G → Matrix (Fin 2) (Fin 2) Q) : Prop :=
  ∀ g h : G, u (g * h) = ρ₁ g * u h + u g * ρ₂ h
/-- Ribet--Urban Cocycle Theorem (modulo `ker π` form) from mod-`ker π` multiplicativity. -/
theorem isTwistedCocycle_of_mod_mul {G R Q : Type*} [Monoid G] [CommRing R] [CommRing Q]
    (L : SympCongruenceRep G R) (π : R →+* Q) (hπ : π (L.uniformizer ^ L.level) = 0)
    (hmul : ∀ g h : G, (rawRepMatrix L (g * h)).map π =
      (rawRepMatrix L g).map π * (rawRepMatrix L h).map π) :
    (∀ g h : G, reducedDiagLeft L π (g * h) = reducedDiagLeft L π g * reducedDiagLeft L π h) ∧
      (∀ g h : G, reducedDiagRight L π (g * h) = reducedDiagRight L π g * reducedDiagRight L π h) ∧
      IsTwistedCocycle (reducedDiagLeft L π) (reducedDiagRight L π) (reducedUpperRight L π) := by
  have hblk : ∀ g h : G, siegelUpperBlock (reducedDiagLeft L π (g * h))
      (reducedUpperRight L π (g * h)) (reducedDiagRight L π (g * h)) =
        siegelUpperBlock (reducedDiagLeft L π g * reducedDiagLeft L π h)
          (reducedDiagLeft L π g * reducedUpperRight L π h +
            reducedUpperRight L π g * reducedDiagRight L π h)
          (reducedDiagRight L π g * reducedDiagRight L π h) := fun g h => by
    rw [← map_rawRepMatrix_eq_siegelUpperBlock L π hπ (g * h), hmul g h,
      map_rawRepMatrix_eq_siegelUpperBlock L π hπ g,
      map_rawRepMatrix_eq_siegelUpperBlock L π hπ h, siegelUpperBlock_mul]
  exact ⟨fun g h => (Matrix.fromBlocks_inj.mp (hblk g h)).1,
    fun g h => (Matrix.fromBlocks_inj.mp (hblk g h)).2.2.2,
    fun g h => (Matrix.fromBlocks_inj.mp (hblk g h)).2.1⟩
/-- Ribet--Urban Cocycle Theorem for any integral `IsCongruenceRep L` and `π(ϖ^m) = 0`. -/
theorem isTwistedCocycle_reducedUpperRight {G R Q : Type*} [Monoid G] [CommRing R] [CommRing Q]
    {L : SympCongruenceRep G R} (hL : IsCongruenceRep L)
    (π : R →+* Q) (hπ : π (L.uniformizer ^ L.level) = 0) :
    IsTwistedCocycle (reducedDiagLeft L π) (reducedDiagRight L π) (reducedUpperRight L π) :=
  (isTwistedCocycle_of_mod_mul L π hπ fun g h => by rw [hL.2.1 g h, Matrix.map_mul]).2.2
/-- Identity normalization of the reduced diagonal and upper-right blocks. -/
theorem reducedBlocks_one {G R Q : Type*} [Monoid G] [CommRing R] [CommRing Q]
    {L : SympCongruenceRep G R} (hL : IsCongruenceRep L)
    (π : R →+* Q) (hπ : π (L.uniformizer ^ L.level) = 0) :
    reducedDiagLeft L π 1 = 1 ∧ reducedDiagRight L π 1 = 1 ∧ reducedUpperRight L π 1 = 0 := by
  have hone : siegelUpperBlock (reducedDiagLeft L π 1) (reducedUpperRight L π 1)
      (reducedDiagRight L π 1) = Matrix.fromBlocks 1 0 0 1 := by
    rw [← map_rawRepMatrix_eq_siegelUpperBlock L π hπ 1, hL.1, ← Matrix.ext_iff]
    simp [Sum.forall, Fin.forall_fin_two]
  have hinj := Matrix.fromBlocks_inj.mp hone
  exact ⟨hinj.1, hinj.2.2.2, hinj.2.1⟩
/-- Canonical mod-`(ϖ^m)` Ribet--Urban cocycle theorem over `R ⧸ Ideal.span {ϖ^m}`. -/
theorem isTwistedCocycle_quotient {G R : Type*} [Monoid G] [CommRing R]
    {L : SympCongruenceRep G R} (hL : IsCongruenceRep L) :
    IsTwistedCocycle
      (reducedDiagLeft L (Ideal.Quotient.mk (Ideal.span {L.uniformizer ^ L.level})))
      (reducedDiagRight L (Ideal.Quotient.mk (Ideal.span {L.uniformizer ^ L.level})))
      (reducedUpperRight L (Ideal.Quotient.mk (Ideal.span {L.uniformizer ^ L.level}))) :=
  isTwistedCocycle_reducedUpperRight hL (Ideal.Quotient.mk (Ideal.span {L.uniformizer ^ L.level}))
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl))
/-- Symplectic Cocycle Symmetry and Diagonal Duality modulo `ker π`. -/
theorem symplectic_symmetry_reducedUpperRight {G R Q : Type*} [CommRing R] [CommRing Q]
    (L : SympCongruenceRep G R) (π : R →+* Q) (hπ : π (L.uniformizer ^ L.level) = 0)
    {g : G} (hsymp : IsSymplecticSimilitude (rawRepMatrix L g) (L.similitude g)) :
    (reducedDiagLeft L π g).transpose * reducedDiagRight L π g =
        π (L.similitude g) • (1 : Matrix (Fin 2) (Fin 2) Q) ∧
      (reducedUpperRight L π g).transpose * reducedDiagRight L π g =
        (reducedDiagRight L π g).transpose * reducedUpperRight L π g := by
  have hmap := isSymplecticSimilitude_map π hsymp
  rwa [map_rawRepMatrix_eq_siegelUpperBlock L π hπ g,
    isSymplecticSimilitude_siegelUpperBlock_iff] at hmap
/-- Right-normalized inhomogeneous cocycle `c(g) = u(g) * ρ₂(g⁻¹)` on a group `G`. -/
def normalizedSympCocycle {G Q : Type*} [Group G] [CommRing Q]
    (ρ₂ u : G → Matrix (Fin 2) (Fin 2) Q) (g : G) : Matrix (Fin 2) (Fin 2) Q := u g * ρ₂ g⁻¹
/-- Inhomogeneous adjoint `1`-cocycle law `c(g h) = ρ₁(g) c(h) ρ₂(g⁻¹) + c(g)`. -/
theorem normalizedSympCocycle_mul {G Q : Type*} [Group G] [CommRing Q]
    {ρ₁ ρ₂ u : G → Matrix (Fin 2) (Fin 2) Q} (hρ₂_one : ρ₂ 1 = 1)
    (hρ₂_mul : ∀ g h : G, ρ₂ (g * h) = ρ₂ g * ρ₂ h) (hu : IsTwistedCocycle ρ₁ ρ₂ u) (g h : G) :
    normalizedSympCocycle ρ₂ u (g * h) =
      ρ₁ g * normalizedSympCocycle ρ₂ u h * ρ₂ g⁻¹ + normalizedSympCocycle ρ₂ u g := by
  have hinv : ρ₂ (g * h)⁻¹ = ρ₂ h⁻¹ * ρ₂ g⁻¹ := by rw [mul_inv_rev, hρ₂_mul]
  have hcancel : ρ₂ h * ρ₂ h⁻¹ = 1 := by rw [← hρ₂_mul, mul_inv_cancel, hρ₂_one]
  calc
    normalizedSympCocycle ρ₂ u (g * h) = (ρ₁ g * u h + u g * ρ₂ h) * (ρ₂ h⁻¹ * ρ₂ g⁻¹) := by
          rw [normalizedSympCocycle, hu g h, hinv]
    _ = ρ₁ g * (u h * ρ₂ h⁻¹) * ρ₂ g⁻¹ + u g * (ρ₂ h * ρ₂ h⁻¹) * ρ₂ g⁻¹ := by
          simp only [add_mul, mul_assoc]
    _ = ρ₁ g * normalizedSympCocycle ρ₂ u h * ρ₂ g⁻¹ + normalizedSympCocycle ρ₂ u g := by
          rw [hcancel, mul_one]
          rfl
/-- Equivalence between `u(g)ᵀ ρ₂(g) = ρ₂(g)ᵀ u(g)` and `Sym₂` symmetry `c(g)ᵀ = c(g)`. -/
theorem normalizedSympCocycle_transpose_iff {G Q : Type*} [Group G] [CommRing Q]
    {ρ₂ u : G → Matrix (Fin 2) (Fin 2) Q}
    (hρ₂_one : ρ₂ 1 = 1) (hρ₂_mul : ∀ x y : G, ρ₂ (x * y) = ρ₂ x * ρ₂ y) (g : G) :
    (normalizedSympCocycle ρ₂ u g).transpose = normalizedSympCocycle ρ₂ u g ↔
      (u g).transpose * ρ₂ g = (ρ₂ g).transpose * u g := by
  have hR : ρ₂ g * ρ₂ g⁻¹ = 1 := by rw [← hρ₂_mul, mul_inv_cancel, hρ₂_one]
  have hL : ρ₂ g⁻¹ * ρ₂ g = 1 := by rw [← hρ₂_mul, inv_mul_cancel, hρ₂_one]
  constructor
  · intro hsym
    calc
      (u g).transpose * ρ₂ g = (ρ₂ g).transpose * ((ρ₂ g⁻¹).transpose * (u g).transpose) * ρ₂ g :=
            by rw [← mul_assoc, ← Matrix.transpose_mul, hL, Matrix.transpose_one, one_mul]
      _ = (ρ₂ g).transpose * (normalizedSympCocycle ρ₂ u g).transpose * ρ₂ g := by
            simp only [normalizedSympCocycle, Matrix.transpose_mul, mul_assoc]
      _ = (ρ₂ g).transpose * u g := by
            rw [hsym, normalizedSympCocycle, mul_assoc, mul_assoc, hL, mul_one]
  · intro hUD
    calc
      (normalizedSympCocycle ρ₂ u g).transpose
          = (ρ₂ g⁻¹).transpose * ((u g).transpose * ρ₂ g) * ρ₂ g⁻¹ := by
            rw [normalizedSympCocycle, Matrix.transpose_mul, mul_assoc, mul_assoc, hR, mul_one]
      _ = ((ρ₂ g * ρ₂ g⁻¹).transpose) * u g * ρ₂ g⁻¹ := by
            rw [hUD, Matrix.transpose_mul]
            simp only [mul_assoc]
      _ = normalizedSympCocycle ρ₂ u g := by rw [hR, Matrix.transpose_one, one_mul,
            normalizedSympCocycle]
/-- For any `IsCongruenceRep L` on a group `G`, the normalized cocycle lies in `Sym₂(Q)`. -/
theorem normalizedSympCocycle_reduced_symm {G R Q : Type*} [Group G] [CommRing R] [CommRing Q]
    {L : SympCongruenceRep G R} (hL : IsCongruenceRep L)
    (π : R →+* Q) (hπ : π (L.uniformizer ^ L.level) = 0) (g : G) :
    (normalizedSympCocycle (reducedDiagRight L π) (reducedUpperRight L π) g).transpose =
      normalizedSympCocycle (reducedDiagRight L π) (reducedUpperRight L π) g := by
  have h1 : reducedDiagRight L π 1 = 1 := (reducedBlocks_one hL π hπ).2.1
  have hmul := (isTwistedCocycle_of_mod_mul L π hπ fun x y => by
    rw [hL.2.1 x y, Matrix.map_mul]).2.1
  exact (normalizedSympCocycle_transpose_iff h1 hmul g).mpr
    (symplectic_symmetry_reducedUpperRight L π hπ (hL.2.2 g)).2

/-! ### 3. Coboundaries, Unipotent Splitting, Bloch--Kato Selmer Submodules, and `p^m`-Torsion -/

/-- Twisted `1`-coboundary predicate `u(g) = ρ₁(g) X - X ρ₂(g)` for some `X ∈ M₂(Q)`. -/
def IsTwistedCoboundary {G Q : Type*} [CommRing Q]
    (ρ₁ ρ₂ u : G → Matrix (Fin 2) (Fin 2) Q) : Prop :=
  ∃ X : Matrix (Fin 2) (Fin 2) Q, ∀ g : G, u g = ρ₁ g * X - X * ρ₂ g
/-- `Q`-linear coboundary operator sending `X ∈ M₂(Q)` to `g ↦ ρ₁(g) X - X ρ₂(g)`. -/
def twistedCoboundaryLinearMap {G Q : Type*} [CommRing Q]
    (ρ₁ ρ₂ : G → Matrix (Fin 2) (Fin 2) Q) :
    Matrix (Fin 2) (Fin 2) Q →ₗ[Q] (G → Matrix (Fin 2) (Fin 2) Q) where
  toFun X g := ρ₁ g * X - X * ρ₂ g
  map_add' X Y := by
    ext g i j
    simp only [Pi.add_apply, Matrix.sub_apply, Matrix.add_apply, mul_add, add_mul]
    ring
  map_smul' r X := by
    ext g i j
    simp only [Pi.smul_apply, Matrix.smul_apply, Matrix.sub_apply, mul_smul_comm,
      smul_mul_assoc, smul_eq_mul, RingHom.id_apply]
    ring
/-- Evaluation of `twistedCoboundaryLinearMap` at `(X, g)`. -/
@[scoped simp] theorem twistedCoboundaryLinearMap_apply {G Q : Type*} [CommRing Q]
    (ρ₁ ρ₂ : G → Matrix (Fin 2) (Fin 2) Q) (X : Matrix (Fin 2) (Fin 2) Q) (g : G) :
    twistedCoboundaryLinearMap ρ₁ ρ₂ X g = ρ₁ g * X - X * ρ₂ g := rfl
/-- Every twisted coboundary is a twisted `1`-cocycle when `ρ₁` and `ρ₂` are multiplicative. -/
theorem isTwistedCocycle_of_coboundary {G Q : Type*} [Mul G] [CommRing Q]
    {ρ₁ ρ₂ u : G → Matrix (Fin 2) (Fin 2) Q}
    (hρ₁ : ∀ g h : G, ρ₁ (g * h) = ρ₁ g * ρ₁ h) (hρ₂ : ∀ g h : G, ρ₂ (g * h) = ρ₂ g * ρ₂ h)
    (hu : IsTwistedCoboundary ρ₁ ρ₂ u) : IsTwistedCocycle ρ₁ ρ₂ u := by
  rcases hu with ⟨X, hX⟩
  intro g h
  rw [hX (g * h), hX g, hX h, hρ₁ g h, hρ₂ g h, mul_sub, sub_mul]
  simp only [mul_assoc]
  abel
/-- `Q`-submodule `Z¹(G, Hom(ρ₂, ρ₁))` of all twisted `1`-cocycles. -/
def twistedCocycleSubmodule {G Q : Type*} [Mul G] [CommRing Q]
    (ρ₁ ρ₂ : G → Matrix (Fin 2) (Fin 2) Q) : Submodule Q (G → Matrix (Fin 2) (Fin 2) Q) where
  carrier := {u | IsTwistedCocycle ρ₁ ρ₂ u}
  zero_mem' _ _ := by simp
  add_mem' {u₁ u₂} hu₁ hu₂ g h := by
    simp only [Pi.add_apply, hu₁ g h, hu₂ g h, mul_add, add_mul]
    abel
  smul_mem' r {u} hu g h := by
    simp only [Pi.smul_apply, hu g h, mul_smul_comm, smul_mul_assoc, smul_add]
/-- Symplectic `Q`-submodule of twisted `1`-cocycles satisfying `u(g)ᵀ ρ₂(g) = ρ₂(g)ᵀ u(g)`. -/
def sympCocycleSubmodule {G Q : Type*} [Mul G] [CommRing Q]
    (ρ₁ ρ₂ : G → Matrix (Fin 2) (Fin 2) Q) : Submodule Q (G → Matrix (Fin 2) (Fin 2) Q) where
  carrier := {u | IsTwistedCocycle ρ₁ ρ₂ u ∧
    ∀ g : G, (u g).transpose * ρ₂ g = (ρ₂ g).transpose * u g}
  zero_mem' := ⟨fun _ _ => by simp, fun _ => by simp⟩
  add_mem' {u₁ u₂} hu₁ hu₂ := ⟨(twistedCocycleSubmodule ρ₁ ρ₂).add_mem hu₁.1 hu₂.1, fun g => by
    simp only [Pi.add_apply, Matrix.transpose_add, add_mul, mul_add, hu₁.2 g, hu₂.2 g]⟩
  smul_mem' r {u} hu := ⟨(twistedCocycleSubmodule ρ₁ ρ₂).smul_mem r hu.1, fun g => by
    simp only [Pi.smul_apply, Matrix.transpose_smul, smul_mul_assoc, mul_smul_comm, hu.2 g]⟩
/-- Inclusion of `sympCocycleSubmodule` into `twistedCocycleSubmodule`. -/
theorem sympCocycleSubmodule_le {G Q : Type*} [Mul G] [CommRing Q]
    (ρ₁ ρ₂ : G → Matrix (Fin 2) (Fin 2) Q) :
    sympCocycleSubmodule ρ₁ ρ₂ ≤ twistedCocycleSubmodule ρ₁ ρ₂ := fun _ hu => hu.1
/-- `Q`-submodule `B¹(G, Hom(ρ₂, ρ₁))` of twisted `1`-coboundaries. -/
def twistedCoboundarySubmodule {G Q : Type*} [CommRing Q]
    (ρ₁ ρ₂ : G → Matrix (Fin 2) (Fin 2) Q) : Submodule Q (G → Matrix (Fin 2) (Fin 2) Q) :=
  LinearMap.range (twistedCoboundaryLinearMap ρ₁ ρ₂)
/-- Inclusion `B¹ ≤ Z¹` when `ρ₁` and `ρ₂` are multiplicative. -/
theorem twistedCoboundarySubmodule_le_cocycle {G Q : Type*} [Mul G] [CommRing Q]
    {ρ₁ ρ₂ : G → Matrix (Fin 2) (Fin 2) Q}
    (hρ₁ : ∀ g h : G, ρ₁ (g * h) = ρ₁ g * ρ₁ h) (hρ₂ : ∀ g h : G, ρ₂ (g * h) = ρ₂ g * ρ₂ h) :
    twistedCoboundarySubmodule ρ₁ ρ₂ ≤ twistedCocycleSubmodule ρ₁ ρ₂ := by
  rintro u ⟨X, rfl⟩
  exact isTwistedCocycle_of_coboundary hρ₁ hρ₂ ⟨X, fun _ => rfl⟩
/-- Pullback of `twistedCoboundarySubmodule` inside `twistedCocycleSubmodule`. -/
def coboundaryInCocycle {G Q : Type*} [Mul G] [CommRing Q]
    (ρ₁ ρ₂ : G → Matrix (Fin 2) (Fin 2) Q) : Submodule Q ↥(twistedCocycleSubmodule ρ₁ ρ₂) :=
  (twistedCoboundarySubmodule ρ₁ ρ₂).comap (twistedCocycleSubmodule ρ₁ ρ₂).subtype
/-- Unipotent conjugation formula on `siegelUpperBlock`. -/
theorem siegelUnipotent_conj_siegelUpperBlock {Q : Type*} [CommRing Q]
    (A U D X : Matrix (Fin 2) (Fin 2) Q) :
    siegelUnipotent X * siegelUpperBlock A U D * siegelUnipotent (-X) =
      siegelUpperBlock A (U - (A * X - X * D)) D := by
  rw [siegelUnipotent, siegelUnipotent, siegelUpperBlock_mul, siegelUpperBlock_mul]
  simp only [one_mul, mul_one, mul_neg]
  congr 1
  abel
/-- Ribet--Urban Splitting Equivalence between `IsTwistedCoboundary` and unipotent splitting. -/
theorem isTwistedCoboundary_iff_unipotent_split {G Q : Type*} [CommRing Q]
    (ρ₁ ρ₂ u : G → Matrix (Fin 2) (Fin 2) Q) :
    IsTwistedCoboundary ρ₁ ρ₂ u ↔ ∃ X : Matrix (Fin 2) (Fin 2) Q, ∀ g : G,
      siegelUnipotent X * siegelUpperBlock (ρ₁ g) (u g) (ρ₂ g) * siegelUnipotent (-X) =
        siegelDiagBlock (ρ₁ g) (ρ₂ g) := by
  constructor
  · rintro ⟨X, hX⟩
    refine ⟨X, fun g => ?_⟩
    rw [siegelUnipotent_conj_siegelUpperBlock, hX g, sub_self, siegelUpperBlock, siegelDiagBlock]
  · rintro ⟨X, hX⟩
    refine ⟨X, fun g => ?_⟩
    have hblk : siegelUpperBlock (ρ₁ g) (u g - (ρ₁ g * X - X * ρ₂ g)) (ρ₂ g) =
        siegelDiagBlock (ρ₁ g) (ρ₂ g) := by rw [← siegelUnipotent_conj_siegelUpperBlock, hX g]
    exact sub_eq_zero.mp (Matrix.fromBlocks_inj.mp hblk).2.1

/-- Local Selmer filter of inertia subgroups outside `S`, `decompP` at `p`, and `crystP`. -/
structure BlochKatoLocalFilter (V G Q : Type*) [Group G] [CommRing Q] where
  /-- Inertia subgroups `I_v ≤ G` at unramified places `v : V`. -/
  inertia : V → Subgroup G
  /-- Decomposition subgroup `G_p ≤ G` at the residual characteristic `p`. -/
  decompP : Subgroup G
  /-- Local crystalline `Q`-submodule inside `(decompP → Matrix (Fin 2) (Fin 2) Q)`. -/
  crystP : Submodule Q (decompP → Matrix (Fin 2) (Fin 2) Q)

/-- Componentwise extensionality for `BlochKatoLocalFilter`. -/
theorem blochKatoLocalFilter_ext {V G Q : Type*} [Group G] [CommRing Q]
    {F₁ F₂ : BlochKatoLocalFilter V G Q} (hI : F₁.inertia = F₂.inertia)
    (hD : F₁.decompP = F₂.decompP) (hC : hD ▸ F₁.crystP = F₂.crystP) : F₁ = F₂ := by
  rcases F₁ with ⟨I₁, D₁, C₁⟩
  rcases F₂ with ⟨I₂, D₂, C₂⟩
  dsimp only at hI hD hC
  subst hI hD hC
  rfl
/-- Restriction linear map from global cochains on `G` to local cochains on `F.decompP`. -/
def restrictDecompLinearMap {V G Q : Type*} [Group G] [CommRing Q]
    (F : BlochKatoLocalFilter V G Q) :
    (G → Matrix (Fin 2) (Fin 2) Q) →ₗ[Q] (F.decompP → Matrix (Fin 2) (Fin 2) Q) where
  toFun u γ := u γ.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Pointwise evaluation of `restrictDecompLinearMap`. -/
@[scoped simp] theorem restrictDecompLinearMap_apply {V G Q : Type*} [Group G] [CommRing Q]
    (F : BlochKatoLocalFilter V G Q) (u : G → Matrix (Fin 2) (Fin 2) Q) (γ : F.decompP) :
    restrictDecompLinearMap F u γ = u γ.1 := rfl
/-- Bloch--Kato cocycle submodule `Z¹_f(G, Hom(ρ₂, ρ₁))` of unramified and crystalline cocycles. -/
def blochKatoCocycleSubmodule {V G Q : Type*} [Group G] [CommRing Q]
    (ρ₁ ρ₂ : G → Matrix (Fin 2) (Fin 2) Q) (F : BlochKatoLocalFilter V G Q) :
    Submodule Q (G → Matrix (Fin 2) (Fin 2) Q) where
  carrier := {u | IsTwistedCocycle ρ₁ ρ₂ u ∧ (∀ v : V, ∀ γ : G, γ ∈ F.inertia v → u γ = 0) ∧
    restrictDecompLinearMap F u ∈ F.crystP}
  zero_mem' := ⟨fun _ _ => by simp, fun _ _ _ => rfl, F.crystP.zero_mem⟩
  add_mem' {u₁ u₂} hu₁ hu₂ := ⟨(twistedCocycleSubmodule ρ₁ ρ₂).add_mem hu₁.1 hu₂.1,
    fun v γ hγ => by simp [hu₁.2.1 v γ hγ, hu₂.2.1 v γ hγ],
    by simpa only [map_add] using F.crystP.add_mem hu₁.2.2 hu₂.2.2⟩
  smul_mem' r {u} hu := ⟨(twistedCocycleSubmodule ρ₁ ρ₂).smul_mem r hu.1,
    fun v γ hγ => by simp [hu.2.1 v γ hγ],
    by simpa only [map_smul] using F.crystP.smul_mem r hu.2.2⟩
/-- Symplectic Bloch--Kato cocycle submodule `blochKatoCocycleSubmodule ⊓ sympCocycleSubmodule`. -/
def sympBlochKatoCocycleSubmodule {V G Q : Type*} [Group G] [CommRing Q]
    (ρ₁ ρ₂ : G → Matrix (Fin 2) (Fin 2) Q) (F : BlochKatoLocalFilter V G Q) :
    Submodule Q (G → Matrix (Fin 2) (Fin 2) Q) :=
  blochKatoCocycleSubmodule ρ₁ ρ₂ F ⊓ sympCocycleSubmodule ρ₁ ρ₂
/-- Inclusion of `sympBlochKatoCocycleSubmodule` into `blochKatoCocycleSubmodule`. -/
theorem sympBlochKatoCocycleSubmodule_le {V G Q : Type*} [Group G] [CommRing Q]
    (ρ₁ ρ₂ : G → Matrix (Fin 2) (Fin 2) Q) (F : BlochKatoLocalFilter V G Q) :
    sympBlochKatoCocycleSubmodule ρ₁ ρ₂ F ≤ blochKatoCocycleSubmodule ρ₁ ρ₂ F := inf_le_left
/-- Bloch--Kato Selmer submodule `H¹_f(G, Hom(ρ₂, ρ₁))` inside `Z¹ ⧸ B¹`. -/
def blochKatoSelmerSubmodule {V G Q : Type*} [Group G] [CommRing Q]
    (ρ₁ ρ₂ : G → Matrix (Fin 2) (Fin 2) Q) (F : BlochKatoLocalFilter V G Q) :
    Submodule Q (↥(twistedCocycleSubmodule ρ₁ ρ₂) ⧸ coboundaryInCocycle ρ₁ ρ₂) :=
  ((blochKatoCocycleSubmodule ρ₁ ρ₂ F).comap
    (twistedCocycleSubmodule ρ₁ ρ₂).subtype).map (Submodule.mkQ (coboundaryInCocycle ρ₁ ρ₂))
/-- Symplectic Bloch--Kato Selmer submodule inside `Z¹ ⧸ B¹`. -/
def sympBlochKatoSelmerSubmodule {V G Q : Type*} [Group G] [CommRing Q]
    (ρ₁ ρ₂ : G → Matrix (Fin 2) (Fin 2) Q) (F : BlochKatoLocalFilter V G Q) :
    Submodule Q (↥(twistedCocycleSubmodule ρ₁ ρ₂) ⧸ coboundaryInCocycle ρ₁ ρ₂) :=
  ((sympBlochKatoCocycleSubmodule ρ₁ ρ₂ F).comap
    (twistedCocycleSubmodule ρ₁ ρ₂).subtype).map (Submodule.mkQ (coboundaryInCocycle ρ₁ ρ₂))
/-- Inclusion of `sympBlochKatoSelmerSubmodule` into `blochKatoSelmerSubmodule`. -/
theorem sympBlochKatoSelmerSubmodule_le {V G Q : Type*} [Group G] [CommRing Q]
    (ρ₁ ρ₂ : G → Matrix (Fin 2) (Fin 2) Q) (F : BlochKatoLocalFilter V G Q) :
    sympBlochKatoSelmerSubmodule ρ₁ ρ₂ F ≤ blochKatoSelmerSubmodule ρ₁ ρ₂ F :=
  Submodule.map_mono (Submodule.comap_mono inf_le_left)
/-- Canonical element of `blochKatoSelmerSubmodule` attached to `u ∈ blochKatoCocycleSubmodule`. -/
def selmerClassOfCocycle {V G Q : Type*} [Group G] [CommRing Q]
    (ρ₁ ρ₂ : G → Matrix (Fin 2) (Fin 2) Q) (F : BlochKatoLocalFilter V G Q)
    (u : G → Matrix (Fin 2) (Fin 2) Q) (hu : u ∈ blochKatoCocycleSubmodule ρ₁ ρ₂ F) :
    ↥(blochKatoSelmerSubmodule ρ₁ ρ₂ F) :=
  ⟨Submodule.Quotient.mk ⟨u, hu.1⟩, ⟨⟨u, hu.1⟩, hu, rfl⟩⟩
/-- Canonical element of `sympBlochKatoSelmerSubmodule` attached to a symplectic Selmer cocycle. -/
def sympSelmerClassOfCocycle {V G Q : Type*} [Group G] [CommRing Q]
    (ρ₁ ρ₂ : G → Matrix (Fin 2) (Fin 2) Q) (F : BlochKatoLocalFilter V G Q)
    (u : G → Matrix (Fin 2) (Fin 2) Q) (hu : u ∈ sympBlochKatoCocycleSubmodule ρ₁ ρ₂ F) :
    ↥(sympBlochKatoSelmerSubmodule ρ₁ ρ₂ F) :=
  ⟨Submodule.Quotient.mk ⟨u, hu.1.1⟩, ⟨⟨u, hu.1.1⟩, hu, rfl⟩⟩
/-- `selmerClassOfCocycle` vanishes if and only if `u` is a twisted `1`-coboundary. -/
theorem selmerClassOfCocycle_eq_zero_iff {V G Q : Type*} [Group G] [CommRing Q]
    (ρ₁ ρ₂ : G → Matrix (Fin 2) (Fin 2) Q) (F : BlochKatoLocalFilter V G Q)
    (u : G → Matrix (Fin 2) (Fin 2) Q) (hu : u ∈ blochKatoCocycleSubmodule ρ₁ ρ₂ F) :
    selmerClassOfCocycle ρ₁ ρ₂ F u hu = 0 ↔ IsTwistedCoboundary ρ₁ ρ₂ u := by
  rw [Subtype.ext_iff]
  change Submodule.Quotient.mk ⟨u, hu.1⟩ = (0 : ↥(twistedCocycleSubmodule ρ₁ ρ₂) ⧸
    coboundaryInCocycle ρ₁ ρ₂) ↔ IsTwistedCoboundary ρ₁ ρ₂ u
  rw [Submodule.Quotient.mk_eq_zero]
  refine ⟨fun ⟨X, hX⟩ => ⟨X, fun g => (congrFun hX g).symm⟩, fun ⟨X, hX⟩ => ⟨X, ?_⟩⟩
  ext g i j
  exact (congrFun (congrFun (hX g) i) j).symm
/-- `sympSelmerClassOfCocycle` vanishes if and only if `u` is a twisted `1`-coboundary. -/
theorem sympSelmerClassOfCocycle_eq_zero_iff {V G Q : Type*} [Group G] [CommRing Q]
    (ρ₁ ρ₂ : G → Matrix (Fin 2) (Fin 2) Q) (F : BlochKatoLocalFilter V G Q)
    (u : G → Matrix (Fin 2) (Fin 2) Q) (hu : u ∈ sympBlochKatoCocycleSubmodule ρ₁ ρ₂ F) :
    sympSelmerClassOfCocycle ρ₁ ρ₂ F u hu = 0 ↔ IsTwistedCoboundary ρ₁ ρ₂ u := by
  rw [Subtype.ext_iff, ← selmerClassOfCocycle_eq_zero_iff ρ₁ ρ₂ F u hu.1, Subtype.ext_iff]
  rfl
/-- Any twisted `1`-coboundary vanishes wherever `ρ₁ g₀ = c • I₂` and `ρ₂ g₀ = c • I₂`. -/
theorem coboundary_eq_zero_at_scalar {G Q : Type*} [CommRing Q]
    {ρ₁ ρ₂ u : G → Matrix (Fin 2) (Fin 2) Q} {g₀ : G} {c : Q}
    (h₁ : ρ₁ g₀ = c • 1) (h₂ : ρ₂ g₀ = c • 1) (hcb : IsTwistedCoboundary ρ₁ ρ₂ u) :
    u g₀ = 0 := by
  rcases hcb with ⟨X, hX⟩
  rw [hX g₀, h₁, h₂, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, sub_self]
/-- Ribet--Urban Non-Splitting Criterion at a scalar-central element `g₀` with `u g₀ ≠ 0`. -/
theorem not_isTwistedCoboundary_of_scalar_ne_zero {G Q : Type*} [CommRing Q]
    {ρ₁ ρ₂ u : G → Matrix (Fin 2) (Fin 2) Q} {g₀ : G} {c : Q}
    (h₁ : ρ₁ g₀ = c • 1) (h₂ : ρ₂ g₀ = c • 1) (hne : u g₀ ≠ 0) :
    ¬ IsTwistedCoboundary ρ₁ ρ₂ u :=
  fun hcb => hne (coboundary_eq_zero_at_scalar h₁ h₂ hcb)
/-- Triviality of the scalar annihilator of `[u]` when an entry `u g₀ i j` is a unit. -/
theorem eq_zero_of_smul_sympSelmer_eq_zero {V G Q : Type*} [Group G] [CommRing Q]
    {ρ₁ ρ₂ : G → Matrix (Fin 2) (Fin 2) Q} {F : BlochKatoLocalFilter V G Q}
    {u : G → Matrix (Fin 2) (Fin 2) Q} (hu : u ∈ sympBlochKatoCocycleSubmodule ρ₁ ρ₂ F)
    {g₀ : G} {c : Q} (h₁ : ρ₁ g₀ = c • 1) (h₂ : ρ₂ g₀ = c • 1) {i j : Fin 2}
    (hunit : IsUnit (u g₀ i j)) {r : Q} (hr : r • sympSelmerClassOfCocycle ρ₁ ρ₂ F u hu = 0) :
    r = 0 := by
  have hru_mem := (sympBlochKatoCocycleSubmodule ρ₁ ρ₂ F).smul_mem r hu
  have hcls : sympSelmerClassOfCocycle ρ₁ ρ₂ F (r • u) hru_mem = 0 :=
    Subtype.ext (Subtype.ext_iff.mp hr)
  have hcb := (sympSelmerClassOfCocycle_eq_zero_iff ρ₁ ρ₂ F (r • u) hru_mem).mp hcls
  have hentry : r * u g₀ i j = 0 := by
    simpa [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul] using
      congrFun (congrFun (coboundary_eq_zero_at_scalar h₁ h₂ hcb) i) j
  rcases hunit with ⟨u₀, hu₀⟩
  have hmul : r * (u₀ : Q) * (↑u₀⁻¹ : Q) = 0 := by rw [hu₀, hentry, zero_mul]
  simpa [mul_assoc] using hmul
/-- General cyclic `ZMod N` torsion divisibility and lower bound on any finite `ZMod N`-module. -/
theorem card_dvd_and_le_of_torsion_free_elem {N : ℕ} (hN : 2 ≤ N)
    {M : Type*} [AddCommGroup M] [Module (ZMod N) M] [Finite M]
    (x : M) (hx : ∀ r : ZMod N, r • x = 0 → r = 0) :
    N ∣ Nat.card M ∧ N ≤ Nat.card M ∧ 2 ≤ Nat.card M := by
  let f : ZMod N →ₗ[ZMod N] M := LinearMap.toSpanSingleton (ZMod N) M x
  have hf : Function.Injective f := fun a b hab =>
    sub_eq_zero.mp (hx (a - b) (by simpa [f, sub_smul, sub_eq_zero] using hab))
  have hcard : Nat.card ↥(LinearMap.range f) = N :=
    (Nat.card_congr (LinearEquiv.ofInjective f hf).toEquiv).symm.trans (Nat.card_zmod N)
  have hdvd : N ∣ Nat.card M := by
    rw [← hcard]
    exact Dvd.intro_left (LinearMap.range f).toAddSubgroup.index
      (AddSubgroup.index_mul_card (LinearMap.range f).toAddSubgroup)
  have hle : N ≤ Nat.card M := Nat.le_of_dvd Nat.card_pos hdvd
  exact ⟨hdvd, hle, le_trans hN hle⟩
/-- Urban--Berger--Klosin `p^m` Selmer Torsion Lower Bound on `sympBlochKatoSelmerSubmodule`. -/
theorem pow_dvd_card_sympBlochKatoSelmer {V G : Type*} [Group G] {p m : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m)
    {ρ₁ ρ₂ : G → Matrix (Fin 2) (Fin 2) (ZMod (p ^ m))}
    {F : BlochKatoLocalFilter V G (ZMod (p ^ m))} [Finite ↥(sympBlochKatoSelmerSubmodule ρ₁ ρ₂ F)]
    {u : G → Matrix (Fin 2) (Fin 2) (ZMod (p ^ m))} (hu : u ∈ sympBlochKatoCocycleSubmodule ρ₁ ρ₂ F)
    {g₀ : G} {c : ZMod (p ^ m)} (h₁ : ρ₁ g₀ = c • 1) (h₂ : ρ₂ g₀ = c • 1)
    {i j : Fin 2} (hunit : IsUnit (u g₀ i j)) :
    p ^ m ∣ Nat.card ↥(sympBlochKatoSelmerSubmodule ρ₁ ρ₂ F) ∧
      p ^ m ≤ Nat.card ↥(sympBlochKatoSelmerSubmodule ρ₁ ρ₂ F) := by
  have hpm : 2 ≤ p ^ m := le_trans (by simpa using Nat.pow_le_pow_right (by omega) hm)
    (Nat.pow_le_pow_left hp m)
  have hmain := card_dvd_and_le_of_torsion_free_elem hpm (sympSelmerClassOfCocycle ρ₁ ρ₂ F u hu)
    (fun r hr => eq_zero_of_smul_sympSelmer_eq_zero hu h₁ h₂ hunit hr)
  exact ⟨hmain.1, hmain.2.1⟩
/-- Full Bloch--Kato Selmer `p^m` divisibility and lower bound (`blochKatoSelmerSubmodule`). -/
theorem pow_dvd_card_blochKatoSelmer {V G : Type*} [Group G] {p m : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m)
    {ρ₁ ρ₂ : G → Matrix (Fin 2) (Fin 2) (ZMod (p ^ m))}
    {F : BlochKatoLocalFilter V G (ZMod (p ^ m))} [Finite ↥(blochKatoSelmerSubmodule ρ₁ ρ₂ F)]
    {u : G → Matrix (Fin 2) (Fin 2) (ZMod (p ^ m))} (hu : u ∈ sympBlochKatoCocycleSubmodule ρ₁ ρ₂ F)
    {g₀ : G} {c : ZMod (p ^ m)} (h₁ : ρ₁ g₀ = c • 1) (h₂ : ρ₂ g₀ = c • 1)
    {i j : Fin 2} (hunit : IsUnit (u g₀ i j)) :
    p ^ m ∣ Nat.card ↥(blochKatoSelmerSubmodule ρ₁ ρ₂ F) ∧
      p ^ m ≤ Nat.card ↥(blochKatoSelmerSubmodule ρ₁ ρ₂ F) := by
  have hFinSymp : Finite ↥(sympBlochKatoSelmerSubmodule ρ₁ ρ₂ F) := Finite.of_injective
    (Submodule.inclusion (sympBlochKatoSelmerSubmodule_le ρ₁ ρ₂ F))
    (Submodule.inclusion_injective (sympBlochKatoSelmerSubmodule_le ρ₁ ρ₂ F))
  have hsymp := pow_dvd_card_sympBlochKatoSelmer hp hm hu h₁ h₂ hunit
  have hsub : (sympBlochKatoSelmerSubmodule ρ₁ ρ₂ F).toAddSubgroup ≤
      (blochKatoSelmerSubmodule ρ₁ ρ₂ F).toAddSubgroup :=
    (Submodule.toAddSubgroup_le _ _).mpr (sympBlochKatoSelmerSubmodule_le ρ₁ ρ₂ F)
  have hdvd := dvd_trans hsymp.1 (AddSubgroup.card_dvd_of_le hsub)
  exact ⟨hdvd, Nat.le_of_dvd Nat.card_pos hdvd⟩
/-- Extraction of a genuine `sympBlochKatoCocycleSubmodule` element from `IsCongruenceRep`. -/
theorem mem_sympBlochKatoCocycle_of_congruenceRep {V G R Q : Type*}
    [Group G] [CommRing R] [CommRing Q] {L : SympCongruenceRep G R} (hL : IsCongruenceRep L)
    (π : R →+* Q) (hπ : π (L.uniformizer ^ L.level) = 0) (F : BlochKatoLocalFilter V G Q)
    (hinert : ∀ v : V, ∀ γ : G, γ ∈ F.inertia v → reducedUpperRight L π γ = 0)
    (hcryst : restrictDecompLinearMap F (reducedUpperRight L π) ∈ F.crystP) :
    reducedUpperRight L π ∈
      sympBlochKatoCocycleSubmodule (reducedDiagLeft L π) (reducedDiagRight L π) F :=
  ⟨⟨isTwistedCocycle_reducedUpperRight hL π hπ, hinert, hcryst⟩,
    ⟨isTwistedCocycle_reducedUpperRight hL π hπ,
      fun g => (symplectic_symmetry_reducedUpperRight L π hπ (hL.2.2 g)).2⟩⟩
/-- End-to-End Urban Congruence-to-Selmer Divisibility Theorem. -/
theorem urban_congruence_selmer_divisibility {V G R : Type*} [Group G] [CommRing R]
    {p m : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m) {L : SympCongruenceRep G R} (hL : IsCongruenceRep L)
    (π : R →+* ZMod (p ^ m)) (hπ : π (L.uniformizer ^ L.level) = 0)
    (F : BlochKatoLocalFilter V G (ZMod (p ^ m)))
    [Finite ↥(sympBlochKatoSelmerSubmodule (reducedDiagLeft L π) (reducedDiagRight L π) F)]
    (hinert : ∀ v : V, ∀ γ : G, γ ∈ F.inertia v → reducedUpperRight L π γ = 0)
    (hcryst : restrictDecompLinearMap F (reducedUpperRight L π) ∈ F.crystP)
    {g₀ : G} {c : ZMod (p ^ m)} (h₁ : reducedDiagLeft L π g₀ = c • 1)
    (h₂ : reducedDiagRight L π g₀ = c • 1) {i j : Fin 2}
    (hunit : IsUnit (reducedUpperRight L π g₀ i j)) :
    p ^ m ∣ Nat.card ↥(sympBlochKatoSelmerSubmodule
        (reducedDiagLeft L π) (reducedDiagRight L π) F) ∧
      p ^ m ≤ Nat.card ↥(sympBlochKatoSelmerSubmodule
        (reducedDiagLeft L π) (reducedDiagRight L π) F) :=
  pow_dvd_card_sympBlochKatoSelmer hp hm
    (mem_sympBlochKatoCocycle_of_congruenceRep hL π hπ F hinert hcryst) h₁ h₂ hunit

/-! ### 4. Yoshida `2 ⊕ 2` vs Klingen `1 ⊕ 2 ⊕ 1` and Saito--Kurokawa Specialization -/

/-- `Q`-submodule `Sym₂(Q) ≤ M₂(Q)` of symmetric `2 x 2` matrices (`Sᵀ = S`). -/
def sym2Submodule (Q : Type*) [CommRing Q] : Submodule Q (Matrix (Fin 2) (Fin 2) Q) where
  carrier := {S | S.transpose = S}
  zero_mem' := Matrix.transpose_zero
  add_mem' {S₁ S₂} h₁ h₂ := (Matrix.transpose_add S₁ S₂).trans (congrArg₂ (· + ·) h₁ h₂)
  smul_mem' r {S} hS := (Matrix.transpose_smul r S).trans (congrArg (r • ·) hS)
/-- Linear isomorphism `M₂(Q) ≃ₗ[Q] (Fin 4 → Q)` exhibiting rank `4` of the Yoshida `Hom` block. -/
def yoshidaHomEquivFin4 (Q : Type*) [CommRing Q] : Matrix (Fin 2) (Fin 2) Q ≃ₗ[Q] (Fin 4 → Q) where
  toFun M := ![M 0 0, M 0 1, M 1 0, M 1 1]
  map_add' _ _ := by
    rw [funext_iff]
    simp [Fin.forall_fin_succ]
  map_smul' _ _ := by
    rw [funext_iff]
    simp [Fin.forall_fin_succ]
  invFun v := mat2 (v 0) (v 1) (v 2) (v 3)
  left_inv M := (eq_mat2_entries M).symm
  right_inv _ := by
    rw [funext_iff]
    simp [Fin.forall_fin_succ]
/-- Evaluation of `yoshidaHomEquivFin4` at coordinate `0`. -/
@[scoped simp] theorem yoshidaHomEquivFin4_zero {Q : Type*} [CommRing Q]
    (M : Matrix (Fin 2) (Fin 2) Q) : yoshidaHomEquivFin4 Q M 0 = M 0 0 := rfl
/-- Linear isomorphism `Sym₂(Q) ≃ₗ[Q] (Fin 3 → Q)` exhibiting rank `3` of `sym2Submodule`. -/
def sym2EquivFin3 (Q : Type*) [CommRing Q] : ↥(sym2Submodule Q) ≃ₗ[Q] (Fin 3 → Q) where
  toFun S := ![S.1 0 0, S.1 0 1, S.1 1 1]
  map_add' _ _ := by
    rw [funext_iff]
    simp [Fin.forall_fin_succ]
  map_smul' _ _ := by
    rw [funext_iff]
    simp [Fin.forall_fin_succ]
  invFun v := ⟨mat2 (v 0) (v 1) (v 1) (v 2), mat2_transpose (v 0) (v 1) (v 1) (v 2)⟩
  left_inv S := Subtype.ext (mat2_ext_iff.mpr ⟨rfl, rfl, (congrFun (congrFun S.2 0) 1).symm, rfl⟩)
  right_inv _ := by
    rw [funext_iff]
    simp [Fin.forall_fin_succ]
/-- Evaluation of `sym2EquivFin3` at coordinate `1` (the shared off-diagonal entry). -/
@[scoped simp] theorem sym2EquivFin3_one {Q : Type*} [CommRing Q] (S : ↥(sym2Submodule Q)) :
    sym2EquivFin3 Q S 1 = S.1 0 1 := rfl
/-- Exact cardinality comparison over `ZMod N` (`2 ≤ N`): `#Sym₂ = N³` vs `#M₂ = N⁴`. -/
theorem card_sym2_and_mat2_zmod {N : ℕ} (hN : 2 ≤ N) :
    Nat.card ↥(sym2Submodule (ZMod N)) = N ^ 3 ∧
      Nat.card (Matrix (Fin 2) (Fin 2) (ZMod N)) = N ^ 4 ∧
      Nat.card ↥(sym2Submodule (ZMod N)) < Nat.card (Matrix (Fin 2) (Fin 2) (ZMod N)) := by
  have h3 : Nat.card ↥(sym2Submodule (ZMod N)) = N ^ 3 := by
    rw [Nat.card_congr (sym2EquivFin3 (ZMod N)).toEquiv, Nat.card_fun,
      Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]
  have h4 : Nat.card (Matrix (Fin 2) (Fin 2) (ZMod N)) = N ^ 4 := by
    rw [Nat.card_congr (yoshidaHomEquivFin4 (ZMod N)).toEquiv, Nat.card_fun,
      Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]
  refine ⟨h3, h4, ?_⟩
  rw [h3, h4]
  exact Nat.pow_lt_pow_right (by omega) (by norm_num)
/-- First standard isotropic basis vector `e₀ = (1, 0, 0, 0)` defining the Klingen line. -/
def klingenIsoVec (R : Type*) [CommRing R] : Fin 2 ⊕ Fin 2 → R := Pi.single (Sum.inl 0) 1
/-- Membership in the `3`-dimensional Klingen hyperplane `e₀^⊥ = {w | w(inr 0) = 0}`. -/
def IsInKlingenPerp {R : Type*} [CommRing R] (w : Fin 2 ⊕ Fin 2 → R) : Prop := w (Sum.inr 0) = 0
/-- Isotropy of `klingenIsoVec R`: `e₀` lies inside its own symplectic perp `e₀^⊥`. -/
theorem isInKlingenPerp_klingenIsoVec (R : Type*) [CommRing R] :
    IsInKlingenPerp (klingenIsoVec R) := by simp [IsInKlingenPerp, klingenIsoVec]
/-- Exact symplectic-orthogonality evaluation `⟨w, J₄ e₀⟩ = -w(inr 0)`. -/
theorem sympPairing_klingenIsoVec_eq {R : Type*} [CommRing R] (w : Fin 2 ⊕ Fin 2 → R) :
    dotProduct w (Matrix.mulVec (symplecticForm4 R) (klingenIsoVec R)) = -w (Sum.inr 0) := by
  simp [dotProduct, Matrix.mulVec, symplecticForm4, klingenIsoVec, Fintype.sum_sum_type,
    Fin.sum_univ_two, Pi.single_apply]
/-- A vector `w` is `J₄`-orthogonal to `klingenIsoVec R` iff `IsInKlingenPerp w`. -/
theorem sympPairing_eq_zero_iff_klingenPerp {R : Type*} [CommRing R] (w : Fin 2 ⊕ Fin 2 → R) :
    dotProduct w (Matrix.mulVec (symplecticForm4 R) (klingenIsoVec R)) = 0 ↔ IsInKlingenPerp w := by
  rw [sympPairing_klingenIsoVec_eq, neg_eq_zero, IsInKlingenPerp]
private theorem dotProduct_mulVec_transpose {ι R : Type*} [Fintype ι] [CommRing R]
    (A : Matrix ι ι R) (w x : ι → R) :
    dotProduct (Matrix.mulVec A w) x = dotProduct w (Matrix.mulVec A.transpose x) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
/-- Klingen `1 ⊕ 2 ⊕ 1` Flag Theorem: stabilizing `R · e₀` with regular `α` stabilizes `e₀^⊥`. -/
theorem isInKlingenPerp_mulVec_of_eigenvec {R : Type*} [CommRing R]
    {M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R} {μ α : R} (hM : IsSymplecticSimilitude M μ)
    (heig : Matrix.mulVec M (klingenIsoVec R) = α • klingenIsoVec R)
    (hreg : IsRegular α) {w : Fin 2 ⊕ Fin 2 → R} (hw : IsInKlingenPerp w) :
    IsInKlingenPerp (Matrix.mulVec M w) := by
  rw [← sympPairing_eq_zero_iff_klingenPerp]
  have hpair : dotProduct (Matrix.mulVec M w)
      (Matrix.mulVec (symplecticForm4 R) (Matrix.mulVec M (klingenIsoVec R))) =
      μ * dotProduct w (Matrix.mulVec (symplecticForm4 R) (klingenIsoVec R)) := by
    rw [dotProduct_mulVec_transpose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hM,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [heig, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
    (sympPairing_eq_zero_iff_klingenPerp w).mpr hw, mul_zero] at hpair
  exact hreg.left (by simpa using hpair)
/-- Explicit Klingen Levi embedding `GL₁ × GL₂ → GSp₄` along `(e₀, e₁, f₁, f₀)`. -/
def klingenLeviBlock {R : Type*} [CommRing R] (a d : R) (H : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R :=
  Matrix.fromBlocks (mat2 a 0 0 (H 0 0)) (mat2 0 0 0 (H 0 1))
    (mat2 0 0 0 (H 1 0)) (mat2 d 0 0 (H 1 1))
/-- `klingenLeviBlock a d H` stabilizes `klingenIsoVec R` with eigenvalue `a`. -/
theorem klingenLeviBlock_mulVec_isoVec {R : Type*} [CommRing R]
    (a d : R) (H : Matrix (Fin 2) (Fin 2) R) :
    Matrix.mulVec (klingenLeviBlock a d H) (klingenIsoVec R) = a • klingenIsoVec R := by
  rw [funext_iff]
  simp [Sum.forall, Fin.forall_fin_two, klingenLeviBlock, klingenIsoVec,
    Matrix.mulVec, dotProduct, Pi.single_apply]
/-- Klingen Levi `GSp₄` Criterion: `IsSymplecticSimilitude` iff `a * d = μ ∧ H.det = μ`. -/
theorem isSymplecticSimilitude_klingenLeviBlock_iff {R : Type*} [CommRing R]
    (a d : R) (H : Matrix (Fin 2) (Fin 2) R) (μ : R) :
    IsSymplecticSimilitude (klingenLeviBlock a d H) μ ↔ a * d = μ ∧ H.det = μ := by
  rw [klingenLeviBlock, isSymplecticSimilitude_fromBlocks_iff]
  simp only [mat2_transpose, mat2_mul, mul_zero, zero_mul, add_zero, zero_add, mat2_sub,
    Matrix.det_fin_two]
  constructor
  · rintro ⟨_, _, hAD⟩
    have h00 := congrFun (congrFun hAD 0) 0
    have h11 := congrFun (congrFun hAD 1) 1
    simp only [mat2_zero_zero, mat2_one_one, sub_zero, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] at h00 h11
    refine ⟨h00, ?_⟩
    rw [← h11]
    ring
  · rintro ⟨had, hdet⟩
    refine ⟨mat2_ext_iff.mpr ⟨rfl, rfl, rfl, mul_comm _ _⟩,
      mat2_ext_iff.mpr ⟨rfl, rfl, rfl, mul_comm _ _⟩,
      mat2_ext_iff.mpr ⟨by simp [had], by simp, by simp, ?_⟩⟩
    simp only [mat2_one_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [← hdet]
    ring

/-- Saito--Kurokawa twist pairing `cuspRep`, `cycChar`, and weight shift `d = k - 2`. -/
structure SaitoKurokawaTwist (G Q : Type*) [Group G] [CommRing Q] where
  /-- Two-dimensional cusp-form Galois representation `ρbar_f : G → M₂(Q)`. -/
  cuspRep : G → Matrix (Fin 2) (Fin 2) Q
  /-- Cyclotomic character `χ_cyc : G →* Qˣ`. -/
  cycChar : G →* Qˣ
  /-- Nonnegative weight shift `d = k - 2` so the Eisenstein block is `χ^(d+1) ⊕ χ^d`. -/
  weightShift : ℕ

/-- Componentwise extensionality for `SaitoKurokawaTwist`. -/
theorem saitoKurokawaTwist_ext {G Q : Type*} [Group G] [CommRing Q]
    {T₁ T₂ : SaitoKurokawaTwist G Q} (hR : T₁.cuspRep = T₂.cuspRep)
    (hC : T₁.cycChar = T₂.cycChar) (hW : T₁.weightShift = T₂.weightShift) : T₁ = T₂ := by
  cases T₁
  cases T₂
  congr
/-- Reducible Klingen--Eisenstein `2 x 2` block `diag(χ^(d+1), χ^d)` attached to `T`. -/
def skDiagRight {G Q : Type*} [Group G] [CommRing Q]
    (T : SaitoKurokawaTwist G Q) (g : G) : Matrix (Fin 2) (Fin 2) Q :=
  mat2 ((T.cycChar g ^ (T.weightShift + 1) : Qˣ) : Q) 0 0 ((T.cycChar g ^ T.weightShift : Qˣ) : Q)
/-- Determinant of `skDiagRight T g` equals `χ_cyc(g)^(2d + 1) = χ_cyc(g)^(2k - 3)`. -/
theorem det_skDiagRight {G Q : Type*} [Group G] [CommRing Q]
    (T : SaitoKurokawaTwist G Q) (g : G) :
    (skDiagRight T g).det = ((T.cycChar g ^ (2 * T.weightShift + 1) : Qˣ) : Q) := by
  rw [skDiagRight, det_mat2, mul_zero, sub_zero, ← Units.val_mul, ← pow_add]
  have hexp : T.weightShift + 1 + T.weightShift = 2 * T.weightShift + 1 := by omega
  rw [hexp]
/-- Multiplicative homomorphism law for `skDiagRight T`. -/
theorem skDiagRight_mul {G Q : Type*} [Group G] [CommRing Q]
    (T : SaitoKurokawaTwist G Q) (g h : G) :
    skDiagRight T (g * h) = skDiagRight T g * skDiagRight T h := by
  rw [skDiagRight, skDiagRight, skDiagRight, mat2_mul]
  simp [map_mul, mul_pow]
/-- Well-formedness predicate for a Saito--Kurokawa representation with determinant `χ^(2d + 1)`. -/
def IsSaitoKurokawaRep {G Q : Type*} [Group G] [CommRing Q] (T : SaitoKurokawaTwist G Q) : Prop :=
  T.cuspRep 1 = 1 ∧ (∀ g h : G, T.cuspRep (g * h) = T.cuspRep g * T.cuspRep h) ∧
  ∀ g : G, (T.cuspRep g).det = ((T.cycChar g ^ (2 * T.weightShift + 1) : Qˣ) : Q)
/-- Tate-twisted `2 x 2` representation `ρbar_f(1 - k) = χ_cyc(g⁻¹)^(d+1) • cuspRep`. -/
def skTateTwistedRep {G Q : Type*} [Group G] [CommRing Q]
    (T : SaitoKurokawaTwist G Q) (g : G) : Matrix (Fin 2) (Fin 2) Q :=
  ((T.cycChar g⁻¹ ^ (T.weightShift + 1) : Qˣ) : Q) • T.cuspRep g
/-- Two-dimensional vector `1`-cocycle equation `w(g h) = ρ(g) *ᵥ w(h) + w(g)`. -/
def IsVecCocycle {G Q : Type*} [Mul G] [CommRing Q]
    (ρ : G → Matrix (Fin 2) (Fin 2) Q) (w : G → Fin 2 → Q) : Prop :=
  ∀ g h : G, w (g * h) = Matrix.mulVec (ρ g) (w h) + w g
/-- Two-dimensional vector `1`-coboundary predicate `w(g) = ρ(g) *ᵥ v - v`. -/
def IsVecCoboundary {G Q : Type*} [CommRing Q]
    (ρ : G → Matrix (Fin 2) (Fin 2) Q) (w : G → Fin 2 → Q) : Prop :=
  ∃ v : Fin 2 → Q, ∀ g : G, w g = Matrix.mulVec (ρ g) v - v
/-- Saito--Kurokawa column-`0` Tate-twisted cocycle projection into `Fin 2 → Q`. -/
def skColZeroTwist {G Q : Type*} [Group G] [CommRing Q]
    (T : SaitoKurokawaTwist G Q) (u : G → Matrix (Fin 2) (Fin 2) Q) (g : G) : Fin 2 → Q :=
  ((T.cycChar g⁻¹ ^ (T.weightShift + 1) : Qˣ) : Q) • fun i => u g i 0
/-- Brown--Berger--Klosin Projection Theorem (Cocycle Part). -/
theorem isVecCocycle_skColZeroTwist {G Q : Type*} [Group G] [CommRing Q]
    (T : SaitoKurokawaTwist G Q) {u : G → Matrix (Fin 2) (Fin 2) Q}
    (hu : IsTwistedCocycle T.cuspRep (skDiagRight T) u) :
    IsVecCocycle (skTateTwistedRep T) (skColZeroTwist T u) := by
  intro g h
  set cg : Q := ((T.cycChar g⁻¹ ^ (T.weightShift + 1) : Qˣ) : Q)
  set ch : Q := ((T.cycChar h⁻¹ ^ (T.weightShift + 1) : Qˣ) : Q)
  set chp : Q := ((T.cycChar h ^ (T.weightShift + 1) : Qˣ) : Q)
  have hχ : ((T.cycChar (g * h)⁻¹ ^ (T.weightShift + 1) : Qˣ) : Q) = cg * ch := by
    simp only [cg, ch, mul_inv_rev, map_mul, mul_pow, Units.val_mul, mul_comm]
  have hcancel : chp * ch = 1 := by
    simp only [chp, ch, ← Units.val_mul, ← mul_pow, ← map_mul, mul_inv_cancel, map_one, one_pow,
      Units.val_one]
  ext i
  have hcol : u (g * h) i 0 = Matrix.mulVec (T.cuspRep g) (fun k => u h k 0) i + u g i 0 * chp := by
    rw [hu g h]
    simp [skDiagRight, chp, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp only [skColZeroTwist, skTateTwistedRep, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    hcol, hχ, Matrix.smul_mulVec, Matrix.mulVec_smul]
  calc
    cg * ch * (Matrix.mulVec (T.cuspRep g) (fun k => u h k 0) i + u g i 0 * chp)
        = cg * (ch * Matrix.mulVec (T.cuspRep g) (fun k => u h k 0) i) +
            cg * u g i 0 * (chp * ch) := by ring
    _ = ch * (cg * Matrix.mulVec (T.cuspRep g) (fun k => u h k 0) i) + cg * u g i 0 := by
          rw [hcancel, mul_one]
          ring
/-- Brown--Berger--Klosin Projection Theorem (Coboundary Part). -/
theorem isVecCoboundary_skColZeroTwist {G Q : Type*} [Group G] [CommRing Q]
    (T : SaitoKurokawaTwist G Q) {u : G → Matrix (Fin 2) (Fin 2) Q}
    (hcb : IsTwistedCoboundary T.cuspRep (skDiagRight T) u) :
    IsVecCoboundary (skTateTwistedRep T) (skColZeroTwist T u) := by
  rcases hcb with ⟨X, hX⟩
  refine ⟨fun i => X i 0, fun g => ?_⟩
  set cg : Q := ((T.cycChar g⁻¹ ^ (T.weightShift + 1) : Qˣ) : Q)
  set cgp : Q := ((T.cycChar g ^ (T.weightShift + 1) : Qˣ) : Q)
  have hcancel : cg * cgp = 1 := by
    simp only [cg, cgp, ← Units.val_mul, ← mul_pow, ← map_mul, inv_mul_cancel, map_one, one_pow,
      Units.val_one]
  ext i
  have hcol : u g i 0 = Matrix.mulVec (T.cuspRep g) (fun k => X k 0) i - X i 0 * cgp := by
    rw [hX g]
    simp [skDiagRight, cgp, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp only [skColZeroTwist, skTateTwistedRep, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    hcol, Matrix.smul_mulVec]
  calc
    cg * (Matrix.mulVec (T.cuspRep g) (fun k => X k 0) i - X i 0 * cgp)
        = cg * Matrix.mulVec (T.cuspRep g) (fun k => X k 0) i - X i 0 * (cg * cgp) := by ring
    _ = cg * Matrix.mulVec (T.cuspRep g) (fun k => X k 0) i - X i 0 := by rw [hcancel, mul_one]
/-- Inertia vanishing is preserved under `skColZeroTwist`. -/
theorem skColZeroTwist_eq_zero_of_eq_zero {G Q : Type*} [Group G] [CommRing Q]
    (T : SaitoKurokawaTwist G Q) {u : G → Matrix (Fin 2) (Fin 2) Q} {γ : G} (hγ : u γ = 0) :
    skColZeroTwist T u γ = 0 := by
  ext i
  simp [skColZeroTwist, hγ]

/-! ### 5. Closed Ground Realizations Over `ℤ`, `ZMod 25`, and `ZMod 9` -/

/-- Concrete `4 x 4` symplectic similitude matrix over `ℤ` with nontrivial multiplier `μ = 2`. -/
def sympMatIntMu2 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ :=
  Matrix.fromBlocks (mat2 2 0 0 2) (mat2 1 0 0 0) (mat2 2 0 0 0) (mat2 2 0 0 1)
/-- Ground verification that `sympMatIntMu2 ∈ GSp₄(ℤ)` with nontrivial similitude `μ = 2`. -/
theorem isSymplecticSimilitude_sympMatIntMu2 : IsSymplecticSimilitude sympMatIntMu2 2 := by
  rw [sympMatIntMu2, isSymplecticSimilitude_fromBlocks_iff]
  simp only [mat2_transpose, mat2_mul, mat2_sub]
  exact ⟨rfl, rfl, mat2_ext_iff.mpr (by decide)⟩
/-- Concrete `4 x 4` symplectic similitude matrix over `ZMod 25` with multiplier `μ = 3`. -/
def sympMatMod25Mu3 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 25) :=
  siegelUpperBlock (mat2 3 0 0 3) (mat2 2 4 4 1) 1
/-- Ground verification that `sympMatMod25Mu3 ∈ GSp₄(ℤ / 25ℤ)` with similitude `μ = 3`. -/
theorem isSymplecticSimilitude_sympMatMod25Mu3 : IsSymplecticSimilitude sympMatMod25Mu3 3 := by
  rw [sympMatMod25Mu3, isSymplecticSimilitude_siegelUpperBlock_iff]
  simp only [mat2_transpose, Matrix.mul_one, Matrix.transpose_one, one_mul]
  exact ⟨mat2_ext_iff.mpr (by decide), trivial⟩
/-- Parametric integral `Sp₄(ℤ)` congruence representation on `Multiplicative ℤ` for `(ϖ, m)`. -/
def urbanRepIntFamily (ϖ : ℤ) (m : ℕ) : SympCongruenceRep (Multiplicative ℤ) ℤ where
  upperLeft g := mat2 (1 - (ϖ ^ m) * Multiplicative.toAdd g) 0 0 1
  upperRight g := mat2 (Multiplicative.toAdd g) 0 0 0
  lowerLeft g := mat2 (-(ϖ ^ m) * Multiplicative.toAdd g) 0 0 0
  lowerRight g := mat2 (1 + (ϖ ^ m) * Multiplicative.toAdd g) 0 0 1
  similitude _ := 1
  uniformizer := ϖ
  level := m
private theorem mat2_ul_eq {R : Type*} [Zero R] {a₁ a₂ d : R} (h : a₁ = a₂) :
    mat2 a₁ 0 0 d = mat2 a₂ 0 0 d := by rw [h]
/-- Every `urbanRepIntFamily ϖ m` satisfies `IsCongruenceRep` over `ℤ`. -/
theorem isCongruenceRep_urbanRepIntFamily (ϖ : ℤ) (m : ℕ) :
    IsCongruenceRep (urbanRepIntFamily ϖ m) := by
  refine ⟨by simp [rawRepMatrix, urbanRepIntFamily, mat2_zero, mat2_one, Matrix.fromBlocks_one],
    fun g h => ?_, fun g => ?_⟩
  · rw [rawRepMatrix, rawRepMatrix, rawRepMatrix, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
    simp only [urbanRepIntFamily, toAdd_mul, mat2_smul, smul_eq_mul, mat2_mul, mat2_add,
      mul_zero, zero_mul, add_zero, zero_add, mul_one]
    exact ⟨mat2_ul_eq (by ring), mat2_ul_eq (by ring), mat2_ul_eq (by ring), mat2_ul_eq (by ring)⟩
  · rw [rawRepMatrix, isSymplecticSimilitude_fromBlocks_iff]
    simp only [urbanRepIntFamily, mat2_smul, smul_eq_mul, mat2_transpose, mat2_mul, mat2_sub,
      one_smul, mul_zero, zero_mul, add_zero, mul_one, sub_zero]
    refine ⟨mat2_ul_eq (by ring), mat2_ul_eq (by ring), ?_⟩
    rw [← mat2_one]
    exact mat2_ul_eq (by ring)
/-- Ground integral `Sp₄(ℤ)` congruence representation at `ϖ = 5`, `m = 2` (`5² = 25`). -/
def urbanRepInt25 : SympCongruenceRep (Multiplicative ℤ) ℤ := urbanRepIntFamily 5 2
/-- Ground integral `Sp₄(ℤ)` congruence representation at `ϖ = 3`, `m = 2` (`3² = 9`). -/
def urbanRepInt9 : SympCongruenceRep (Multiplicative ℤ) ℤ := urbanRepIntFamily 3 2
/-- Closed `0`-binder ground verification of `urbanRepInt25` with nonzero lower-left block. -/
theorem isCongruenceRep_urbanRepInt25 :
    IsCongruenceRep (urbanRepInt25 : SympCongruenceRep (Multiplicative ℤ) ℤ) ∧
      urbanRepInt25.lowerLeft (Multiplicative.ofAdd 1) 0 0 = -25 :=
  ⟨isCongruenceRep_urbanRepIntFamily 5 2, rfl⟩
/-- Closed `0`-binder ground verification of `urbanRepInt9` with nonzero lower-left block. -/
theorem isCongruenceRep_urbanRepInt9 :
    IsCongruenceRep (urbanRepInt9 : SympCongruenceRep (Multiplicative ℤ) ℤ) ∧
      urbanRepInt9.lowerLeft (Multiplicative.ofAdd 1) 0 0 = -9 :=
  ⟨isCongruenceRep_urbanRepIntFamily 3 2, rfl⟩
/-- Finite-quotient `GSp₄(ZMod (p ^ m))` congruence representation on `Multiplicative`. -/
def urbanRepFinPow (p m : ℕ) :
    SympCongruenceRep (Multiplicative (ZMod (p ^ m))) (ZMod (p ^ m)) where
  upperLeft _ := 1
  upperRight g := mat2 (Multiplicative.toAdd g) 0 0 0
  lowerLeft g := mat2 (Multiplicative.toAdd g) 0 0 0
  lowerRight _ := 1
  similitude _ := 1
  uniformizer := p
  level := m
/-- Every `urbanRepFinPow p m` satisfies `IsCongruenceRep`. -/
theorem isCongruenceRep_urbanRepFinPow (p m : ℕ) : IsCongruenceRep (urbanRepFinPow p m) := by
  have hpow : ((p : ZMod (p ^ m)) ^ m) = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  refine ⟨by simp [rawRepMatrix, urbanRepFinPow, hpow, mat2_zero, Matrix.fromBlocks_one],
    fun g h => ?_, fun g => ?_⟩
  · simp only [rawRepMatrix, urbanRepFinPow, hpow, zero_smul, Matrix.fromBlocks_multiply,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, toAdd_mul, Matrix.fromBlocks_inj,
      true_and, and_true]
    rw [mat2_add, add_zero, add_comm]
  · simp only [rawRepMatrix, urbanRepFinPow, hpow, zero_smul]
    rw [isSymplecticSimilitude_fromBlocks_iff]
    simp
/-- Ground finite-quotient `GSp₄(ZMod (5 ^ 2))` congruence representation (`5² = 25`). -/
def urbanRepFin25 : SympCongruenceRep (Multiplicative (ZMod (5 ^ 2))) (ZMod (5 ^ 2)) :=
  urbanRepFinPow 5 2
/-- Ground finite-quotient `GSp₄(ZMod (3 ^ 2))` congruence representation (`3² = 9`). -/
def urbanRepFin9 : SympCongruenceRep (Multiplicative (ZMod (3 ^ 2))) (ZMod (3 ^ 2)) :=
  urbanRepFinPow 3 2
/-- Closed `0`-binder verification of `IsCongruenceRep urbanRepFin25`. -/
theorem isCongruenceRep_urbanRepFin25 :
    IsCongruenceRep (urbanRepFin25 :
      SympCongruenceRep (Multiplicative (ZMod (5 ^ 2))) (ZMod (5 ^ 2))) :=
  isCongruenceRep_urbanRepFinPow 5 2
/-- Closed `0`-binder verification of `IsCongruenceRep urbanRepFin9`. -/
theorem isCongruenceRep_urbanRepFin9 :
    IsCongruenceRep (urbanRepFin9 :
      SympCongruenceRep (Multiplicative (ZMod (3 ^ 2))) (ZMod (3 ^ 2))) :=
  isCongruenceRep_urbanRepFinPow 3 2
/-- Ground `BlochKatoLocalFilter` on `Multiplicative ℤ` over `ZMod 25` with nontrivial inertia. -/
def localFilterIntMod25 : BlochKatoLocalFilter (Fin 2) (Multiplicative ℤ) (ZMod 25) where
  inertia i := if i = 0 then Subgroup.zpowers (Multiplicative.ofAdd 25)
    else Subgroup.zpowers (Multiplicative.ofAdd 50)
  decompP := Subgroup.zpowers (Multiplicative.ofAdd 5)
  crystP := ⊤
/-- Parametric finite `BlochKatoLocalFilter` on `Multiplicative (ZMod (p ^ m))`. -/
def localFilterFinPow (p m : ℕ) :
    BlochKatoLocalFilter (Fin 2) (Multiplicative (ZMod (p ^ m))) (ZMod (p ^ m)) where
  inertia _ := ⊥
  decompP := Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ m)))
  crystP := ⊤
/-- Ground `BlochKatoLocalFilter` on `Multiplicative (ZMod (5 ^ 2))`. -/
def localFilterFin25 :
    BlochKatoLocalFilter (Fin 2) (Multiplicative (ZMod (5 ^ 2))) (ZMod (5 ^ 2)) :=
  localFilterFinPow 5 2
/-- Ground `BlochKatoLocalFilter` on `Multiplicative (ZMod (3 ^ 2))`. -/
def localFilterFin9 :
    BlochKatoLocalFilter (Fin 2) (Multiplicative (ZMod (3 ^ 2))) (ZMod (3 ^ 2)) :=
  localFilterFinPow 3 2
/-- Mod-`25` reduction of `urbanRepInt25` is a non-coboundary symplectic Selmer cocycle. -/
theorem urbanRepInt25_mod25_selmer_noncoboundary :
    reducedUpperRight urbanRepInt25 (Int.castRingHom (ZMod 25)) ∈ sympBlochKatoCocycleSubmodule
        (reducedDiagLeft urbanRepInt25 (Int.castRingHom (ZMod 25)))
        (reducedDiagRight urbanRepInt25 (Int.castRingHom (ZMod 25)))
        (localFilterIntMod25 : BlochKatoLocalFilter (Fin 2) (Multiplicative ℤ) (ZMod 25)) ∧
      ¬ IsTwistedCoboundary (reducedDiagLeft urbanRepInt25 (Int.castRingHom (ZMod 25)))
          (reducedDiagRight urbanRepInt25 (Int.castRingHom (ZMod 25)))
          (reducedUpperRight urbanRepInt25 (Int.castRingHom (ZMod 25))) := by
  let π := Int.castRingHom (ZMod 25)
  have hπ : π (urbanRepInt25.uniformizer ^ urbanRepInt25.level) = 0 := by decide
  have hzpow : ∀ m : ℤ, ((m : ℤ) : ZMod 25) = 0 → ∀ γ ∈ Subgroup.zpowers (Multiplicative.ofAdd m),
      reducedUpperRight urbanRepInt25 π γ = 0 := by
    intro m hm γ hγ
    rcases Subgroup.mem_zpowers_iff.mp hγ with ⟨k, rfl⟩
    have hto : Multiplicative.toAdd (Multiplicative.ofAdd m ^ k) = k * m := by simp
    dsimp only [reducedUpperRight, urbanRepInt25, urbanRepIntFamily, π]
    rw [hto, mat2_map]
    have hcast : ((k * m : ℤ) : ZMod 25) = 0 := by
      push_cast
      rw [hm, mul_zero]
    simp [hcast, mat2_zero]
  have hmem : reducedUpperRight urbanRepInt25 π ∈ sympBlochKatoCocycleSubmodule
      (reducedDiagLeft urbanRepInt25 π) (reducedDiagRight urbanRepInt25 π) localFilterIntMod25 := by
    refine mem_sympBlochKatoCocycle_of_congruenceRep isCongruenceRep_urbanRepInt25.1
      π hπ localFilterIntMod25 ?_ trivial
    intro v γ hγ
    fin_cases v
    · exact hzpow 25 (by decide) γ hγ
    · exact hzpow 50 (by decide) γ hγ
  refine ⟨hmem, not_isTwistedCoboundary_of_scalar_ne_zero (g₀ := Multiplicative.ofAdd 1)
    (c := (1 : ZMod 25)) (mat2_ext_iff.mpr (by decide)) (mat2_ext_iff.mpr (by decide)) ?_⟩
  intro hzero
  have h00 := congrFun (congrFun hzero 0) 0
  simp only [reducedUpperRight, urbanRepInt25, urbanRepIntFamily, toAdd_ofAdd, mat2_map,
    mat2_zero_zero, Int.coe_castRingHom, Int.cast_one, Matrix.zero_apply] at h00
  exact absurd h00 (by decide)
/-- General divisibility `p ^ m ∣ Nat.card H¹_f` for `urbanRepFinPow p m` (`2 ≤ p`, `1 ≤ m`). -/
theorem pow_dvd_card_sympSelmer_finPow {p m : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m) :
    p ^ m ∣ Nat.card ↥(sympBlochKatoSelmerSubmodule
        (reducedDiagLeft (urbanRepFinPow p m) (RingHom.id (ZMod (p ^ m))))
        (reducedDiagRight (urbanRepFinPow p m) (RingHom.id (ZMod (p ^ m))))
        (localFilterFinPow p m)) ∧
      p ^ m ≤ Nat.card ↥(sympBlochKatoSelmerSubmodule
        (reducedDiagLeft (urbanRepFinPow p m) (RingHom.id (ZMod (p ^ m))))
        (reducedDiagRight (urbanRepFinPow p m) (RingHom.id (ZMod (p ^ m))))
        (localFilterFinPow p m)) := by
  let Q := ZMod (p ^ m)
  let G := Multiplicative Q
  have hpm : 2 ≤ p ^ m := le_trans (by simpa using Nat.pow_le_pow_right (by omega) hm)
    (Nat.pow_le_pow_left hp m)
  have hNe : NeZero (p ^ m) := ⟨by omega⟩
  let ρ₁ := reducedDiagLeft (urbanRepFinPow p m) (RingHom.id Q)
  let ρ₂ := reducedDiagRight (urbanRepFinPow p m) (RingHom.id Q)
  have hG : Finite G := Finite.of_equiv Q Multiplicative.ofAdd
  have hMat : Finite (Matrix (Fin 2) (Fin 2) Q) := Pi.finite
  have hFun : Finite (G → Matrix (Fin 2) (Fin 2) Q) := Pi.finite
  have hCoc : Finite ↥(twistedCocycleSubmodule ρ₁ ρ₂) := Subtype.finite
  have hQuot : Finite (↥(twistedCocycleSubmodule ρ₁ ρ₂) ⧸ coboundaryInCocycle ρ₁ ρ₂) :=
    Quotient.finite _
  have hFin : Finite ↥(sympBlochKatoSelmerSubmodule ρ₁ ρ₂ (localFilterFinPow p m)) :=
    Subtype.finite
  have hπ : RingHom.id Q ((urbanRepFinPow p m).uniformizer ^ (urbanRepFinPow p m).level) = 0 := by
    change ((p : Q) ^ m) = 0
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hinert : ∀ v : Fin 2, ∀ γ : G, γ ∈ (localFilterFinPow p m).inertia v →
      reducedUpperRight (urbanRepFinPow p m) (RingHom.id Q) γ = 0 := by
    intro v γ hγ
    rw [localFilterFinPow, Subgroup.mem_bot] at hγ
    subst hγ
    simp [reducedUpperRight, urbanRepFinPow, mat2_zero]
  have h1 : ρ₁ (Multiplicative.ofAdd 1) = (1 : Q) • 1 := (one_smul Q 1).symm
  have h2 : ρ₂ (Multiplicative.ofAdd 1) = (1 : Q) • 1 := (one_smul Q 1).symm
  have hunit : IsUnit (reducedUpperRight (urbanRepFinPow p m) (RingHom.id Q)
      (Multiplicative.ofAdd 1) 0 0) := by simp [reducedUpperRight, urbanRepFinPow]
  exact urban_congruence_selmer_divisibility hp hm (isCongruenceRep_urbanRepFinPow p m)
    (RingHom.id Q) hπ (localFilterFinPow p m) hinert trivial h1 h2 hunit
/-- Closed `0`-binder ground theorem establishing `25 ∣ Nat.card H¹_f` and `25 ≤ Nat.card H¹_f`. -/
theorem card_sympSelmer_urbanRepFin25 :
    25 ∣ Nat.card ↥(sympBlochKatoSelmerSubmodule
        (reducedDiagLeft urbanRepFin25 (RingHom.id (ZMod (5 ^ 2))))
        (reducedDiagRight urbanRepFin25 (RingHom.id (ZMod (5 ^ 2))))
        (localFilterFin25 :
          BlochKatoLocalFilter (Fin 2) (Multiplicative (ZMod (5 ^ 2))) (ZMod (5 ^ 2)))) ∧
      25 ≤ Nat.card ↥(sympBlochKatoSelmerSubmodule
        (reducedDiagLeft urbanRepFin25 (RingHom.id (ZMod (5 ^ 2))))
        (reducedDiagRight urbanRepFin25 (RingHom.id (ZMod (5 ^ 2)))) localFilterFin25) :=
  pow_dvd_card_sympSelmer_finPow (p := 5) (m := 2) (by omega) (by omega)
/-- Closed `0`-binder ground theorem establishing `9 ∣ Nat.card H¹_f` and `9 ≤ Nat.card H¹_f`. -/
theorem card_sympSelmer_urbanRepFin9 :
    9 ∣ Nat.card ↥(sympBlochKatoSelmerSubmodule
        (reducedDiagLeft urbanRepFin9 (RingHom.id (ZMod (3 ^ 2))))
        (reducedDiagRight urbanRepFin9 (RingHom.id (ZMod (3 ^ 2))))
        (localFilterFin9 :
          BlochKatoLocalFilter (Fin 2) (Multiplicative (ZMod (3 ^ 2))) (ZMod (3 ^ 2)))) ∧
      9 ≤ Nat.card ↥(sympBlochKatoSelmerSubmodule
        (reducedDiagLeft urbanRepFin9 (RingHom.id (ZMod (3 ^ 2))))
        (reducedDiagRight urbanRepFin9 (RingHom.id (ZMod (3 ^ 2)))) localFilterFin9) :=
  pow_dvd_card_sympSelmer_finPow (p := 3) (m := 2) (by omega) (by omega)
/-- Parametric cyclic Saito--Kurokawa twist on `Multiplicative ℤ` generated by a unit `u₀ ∈ Qˣ`. -/
def skTwistOfUnit {Q : Type*} [CommRing Q] (u₀ : Qˣ) (d : ℕ) :
    SaitoKurokawaTwist (Multiplicative ℤ) Q where
  cuspRep g := mat2 ((u₀ ^ (((2 * d + 1 : ℕ) : ℤ) * Multiplicative.toAdd g) : Qˣ) : Q) 0 0 1
  cycChar :=
    { toFun := fun g => u₀ ^ Multiplicative.toAdd g
      map_one' := by simp
      map_mul' := fun g h => by rw [toAdd_mul, zpow_add] }
  weightShift := d
/-- Every `skTwistOfUnit u₀ d` satisfies `IsSaitoKurokawaRep`. -/
theorem isSaitoKurokawaRep_skTwistOfUnit {Q : Type*} [CommRing Q] (u₀ : Qˣ) (d : ℕ) :
    IsSaitoKurokawaRep (skTwistOfUnit u₀ d) := by
  refine ⟨by simp [skTwistOfUnit, mat2_one], fun g h => ?_, fun g => ?_⟩
  · dsimp only [skTwistOfUnit]
    rw [mat2_mul, toAdd_mul]
    have hz : ((2 * d + 1 : ℕ) : ℤ) * (Multiplicative.toAdd g + Multiplicative.toAdd h) =
        ((2 * d + 1 : ℕ) : ℤ) * Multiplicative.toAdd g +
          ((2 * d + 1 : ℕ) : ℤ) * Multiplicative.toAdd h := by ring
    rw [hz, zpow_add, Units.val_mul]
    simp
  · dsimp only [skTwistOfUnit]
    rw [det_mat2, mul_one, mul_zero, sub_zero, mul_comm, zpow_mul, zpow_natCast]
    rfl
/-- Ground `SaitoKurokawaTwist` over `ZMod 25` with order-`4` character generator `7` (`d = 1`). -/
def skTwistMod25 : SaitoKurokawaTwist (Multiplicative ℤ) (ZMod 25) :=
  skTwistOfUnit { val := 7, inv := 18, val_inv := by decide, inv_val := by decide } 1
/-- Ground `SaitoKurokawaTwist` over `ZMod 9` with order-`2` character generator `8` (`d = 1`). -/
def skTwistMod9 : SaitoKurokawaTwist (Multiplicative ℤ) (ZMod 9) :=
  skTwistOfUnit { val := 8, inv := 8, val_inv := by decide, inv_val := by decide } 1
/-- Closed `0`-binder ground verification of `IsSaitoKurokawaRep skTwistMod25`. -/
theorem isSaitoKurokawaRep_skTwistMod25 :
    IsSaitoKurokawaRep (skTwistMod25 : SaitoKurokawaTwist (Multiplicative ℤ) (ZMod 25)) ∧
      ((skTwistMod25.cycChar (Multiplicative.ofAdd 1) : (ZMod 25)ˣ) : ZMod 25) = 7 :=
  ⟨isSaitoKurokawaRep_skTwistOfUnit _ 1, rfl⟩
/-- Closed `0`-binder ground verification of `IsSaitoKurokawaRep skTwistMod9`. -/
theorem isSaitoKurokawaRep_skTwistMod9 :
    IsSaitoKurokawaRep (skTwistMod9 : SaitoKurokawaTwist (Multiplicative ℤ) (ZMod 9)) ∧
      ((skTwistMod9.cycChar (Multiplicative.ofAdd 1) : (ZMod 9)ˣ) : ZMod 9) = 8 :=
  ⟨isSaitoKurokawaRep_skTwistOfUnit _ 1, rfl⟩

/-! ### 6. Sharpness Counterexamples and Characteristic-`2` Collapse Contrast -/

/-- Non-symmetric skew extension block `B = [[0, 1], [-1, 0]]` over `ℚ`. -/
def skewExtBlockQ : Matrix (Fin 2) (Fin 2) ℚ := mat2 0 1 (-1) 0
/-- Invertible `GL₄(ℚ)` upper-block extension `[[I₂, B], [0, I₂]]` with skew-symmetric `B`. -/
def gl4SkewUpperQ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ := siegelUnipotent skewExtBlockQ
/-- Non-symmetric skew extension block `B = [[0, 1], [-1, 0]]` over `ZMod 5`. -/
def skewExtBlockMod5 : Matrix (Fin 2) (Fin 2) (ZMod 5) := mat2 0 1 (-1) 0
/-- Invertible `GL₄(ZMod 5)` upper-block extension with skew-symmetric `B`. -/
def gl4SkewUpperMod5 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 5) :=
  siegelUnipotent skewExtBlockMod5
/-- Closed `0`-binder verification of invertibility and skew-symmetry over `ℚ` and `ZMod 5`. -/
theorem gl4SkewUpper_invertible_and_skew :
    gl4SkewUpperQ * siegelUnipotent (-skewExtBlockQ) = 1 ∧
      skewExtBlockQ.transpose = -skewExtBlockQ ∧
      gl4SkewUpperMod5 * siegelUnipotent (-skewExtBlockMod5) = 1 ∧
      skewExtBlockMod5.transpose = -skewExtBlockMod5 := by
  refine ⟨mul_siegelUnipotent_neg skewExtBlockQ, ?_,
    mul_siegelUnipotent_neg skewExtBlockMod5, mat2_ext_iff.mpr (by decide)⟩
  rw [skewExtBlockQ, mat2_transpose, mat2_ext_iff]
  norm_num
/-- Sharpness Theorem (a, over `ℚ`): `gl4SkewUpperQ` fails `IsSymplecticSimilitude` for all `μ`. -/
theorem not_isSymplecticSimilitude_gl4SkewUpperQ (μ : ℚ) :
    ¬ IsSymplecticSimilitude gl4SkewUpperQ μ := by
  rw [gl4SkewUpperQ, siegelUnipotent, isSymplecticSimilitude_siegelUpperBlock_iff]
  rintro ⟨_, hsym⟩
  simp only [Matrix.mul_one, Matrix.transpose_one, one_mul, skewExtBlockQ, mat2_transpose] at hsym
  have h01 := congrFun (congrFun hsym 0) 1
  norm_num at h01
/-- Sharpness Theorem (a, over `ZMod 5`): `gl4SkewUpperMod5` fails `IsSymplecticSimilitude`. -/
theorem not_isSymplecticSimilitude_gl4SkewUpperMod5 (μ : ZMod 5) :
    ¬ IsSymplecticSimilitude gl4SkewUpperMod5 μ := by
  rw [gl4SkewUpperMod5, siegelUnipotent, isSymplecticSimilitude_siegelUpperBlock_iff]
  rintro ⟨_, hsym⟩
  simp only [Matrix.mul_one, Matrix.transpose_one, one_mul, skewExtBlockMod5,
    mat2_transpose] at hsym
  have h01 := congrFun (congrFun hsym 0) 1
  simp only [mat2_zero_one] at h01
  revert h01
  decide
/-- Nontrivial diagonal representation `g ↦ diag(2^n, 13^n)` over `ZMod 25`. -/
def splitDiagLeftMod25 (g : Multiplicative ℤ) : Matrix (Fin 2) (Fin 2) (ZMod 25) :=
  let u2 : (ZMod 25)ˣ := { val := 2, inv := 13, val_inv := by decide, inv_val := by decide }
  mat2 ((u2 ^ Multiplicative.toAdd g : (ZMod 25)ˣ) : ZMod 25) 0 0
    ((u2 ^ (-Multiplicative.toAdd g) : (ZMod 25)ˣ) : ZMod 25)
/-- Nonzero off-diagonal cocycle arising from unipotent conjugation of `splitDiagLeftMod25`. -/
def splitCoboundaryMod25 (g : Multiplicative ℤ) : Matrix (Fin 2) (Fin 2) (ZMod 25) :=
  splitDiagLeftMod25 g * mat2 1 0 0 0 - mat2 1 0 0 0
/-- Sharpness Theorem (b): `splitCoboundaryMod25` is nonzero yet satisfies `IsTwistedCoboundary`. -/
theorem splitCoboundaryMod25_nonzero_yet_coboundary :
    splitCoboundaryMod25 (Multiplicative.ofAdd 1) 0 0 = 1 ∧
      IsTwistedCocycle splitDiagLeftMod25 (fun _ => 1) splitCoboundaryMod25 ∧
      IsTwistedCoboundary splitDiagLeftMod25 (fun _ => 1) splitCoboundaryMod25 := by
  have hcb : IsTwistedCoboundary splitDiagLeftMod25 (fun _ => 1) splitCoboundaryMod25 :=
    ⟨mat2 1 0 0 0, fun g => by simp [splitCoboundaryMod25]⟩
  have hmul : ∀ g h : Multiplicative ℤ,
      splitDiagLeftMod25 (g * h) = splitDiagLeftMod25 g * splitDiagLeftMod25 h := by
    intro g h
    dsimp only [splitDiagLeftMod25]
    rw [toAdd_mul, neg_add, zpow_add, zpow_add, Units.val_mul, Units.val_mul, mat2_mul]
    simp
  refine ⟨?_, isTwistedCocycle_of_coboundary hmul (fun _ _ => (mul_one 1).symm) hcb, hcb⟩
  simp only [splitCoboundaryMod25, splitDiagLeftMod25, toAdd_ofAdd, zpow_one, mat2_mul,
    mat2_sub, mat2_zero_zero, mul_one, mul_zero, add_zero]
  decide
/-- Skew-symmetric block `[[0, 1], [-1, 0]]` over characteristic `2` (`ZMod 2`). -/
def skewExtBlockMod2 : Matrix (Fin 2) (Fin 2) (ZMod 2) := mat2 0 1 (-1) 0
/-- Upper-block matrix `[[I₂, B], [0, I₂]]` over `ZMod 2` showing characteristic-`2` collapse. -/
def char2CollapseUpperMod2 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2) :=
  siegelUnipotent skewExtBlockMod2
/-- Sharpness Theorem (c): in characteristic `2` (`ZMod 2`), `char2CollapseUpperMod2 ∈ Sp₄`. -/
theorem isSymplecticSimilitude_char2Collapse :
    skewExtBlockMod2.transpose = skewExtBlockMod2 ∧
      skewExtBlockMod2.transpose = -skewExtBlockMod2 ∧
      IsSymplecticSimilitude char2CollapseUpperMod2 1 := by
  have hsym : skewExtBlockMod2.transpose = skewExtBlockMod2 := mat2_ext_iff.mpr (by decide)
  exact ⟨hsym, mat2_ext_iff.mpr (by decide),
    (isSymplecticSimilitude_siegelUnipotent_iff skewExtBlockMod2).mpr hsym⟩

end NumberTheory.GaloisDeformation.UrbanSympLattice
