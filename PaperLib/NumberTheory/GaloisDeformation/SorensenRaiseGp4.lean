module

public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sorensen Level-Raising Congruence Criterion for $\mathrm{GSp}_4$ Spinor Representations

This module develops the concrete algebraic and matrix-theoretic foundations of C. M. Sorensen's
modulo-$\ell$ level-raising congruence criterion for globally generic cohomological
$\mathrm{GSp}_4$ automorphic representations and definite inner-form algebraic modular forms
(Sorensen, *J. Inst. Math. Jussieu* 8, 2009, 595-643, *Doc. Math.* 15, 2010, 623-670, and
*Ann. of Math.* 172, 2010, 1387-1427, Theorem B, building on Ribet, *Invent. Math.* 78, 1984,
497-526, Bellaiche-Chenevier, *Asterisque* 324, 2009, and Gee-Taibi, *J. Eur. Math. Soc.* 21,
2019, 1445-1500):

1. **Degree-4 Spinor Satake Polynomials, Base Change, and Matrix Realizations**:
   For four spinor Satake parameters $(\alpha_1, \alpha_2, \beta_1, \beta_2)$ with symplectic
   similitude $\mu$ (`SpinorRoot`, `IsSympPaired`), we construct `spinorPoly`, prove the symmetric
   Hecke identities (`spinorT1`, `spinorT2`, `spinorT3`, `spinorNorm`), functoriality under
   `mapSpinorRoot`, the reciprocal functional equation, and Cayley-Hamilton identities for
   `spinorDiag` and `spinorBlock`.
2. **Iwahori-Spherical Steinberg Monodromy Pairs and the Level-Raising Discriminant**:
   For $4 \times 4$ Frobenius-monodromy pairs $(F, N)$ at $q \ge 2$ satisfying $N \neq 0$,
   $N^2 = 0$, and $F N = q N F$ (`SteinbergPair`, `IsSteinbergMonod`), nilpotence and nonvanishing
   force a Steinberg eigenvalue ratio $\lambda_i = q \lambda_j$ (`i ≠ j`), equivalently vanishing
   of `levelRaiseDisc`, invariant under invertible matrix conjugation.
3. **Paramodular and Siegel Ihara-Sorensen Degeneracy Non-Surjectivity**:
   We connect the paired ($\alpha_1 = q \beta_1$) and Siegel ($\alpha_1 = q \alpha_2$,
   $\beta_2 = q \beta_1$) Steinberg loci to explicit $2 \times 2$ Ihara-Sorensen degeneracy
   matrices `iharaPar` and `iharaSieg`, proving determinant vanishing and non-surjectivity.
4. **Definite Inner-Form Congruence Lattice, Non-Eisenstein Separation, and Level Raising**:
   On a finite-rank integral old/new Hecke lattice (`DefiniteLattice`, `IsHeckeCompat`,
   `IsPrimLattice`) with non-Eisenstein Hecke separation (`IsNonEisenstein`), modulo-$\ell$ old
   Gram kernel vectors transfer to nonzero modulo-$\ell$ $q$-new Hecke eigenvectors and lift via
   Deligne-Serre diagonalization (`exists_eigenform_of_mod_eigenvec`) to a single $q$-new
   eigenform congruent modulo $\ell$ (`sorensen_level_raising_congruence`,
   `sorensen_siegel_level_raising`), paired with ground producers and sharpness counterexamples.
-/

@[expose] public section

namespace NumberTheory.GaloisDeformation.SorensenRaiseGp4

open Matrix Polynomial

/-! ### Internal `Fin 4` indexing and determinant helpers -/

private theorem v4_0 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 0 = a := rfl
private theorem v4_1 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
private theorem v4_2 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
private theorem v4_3 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

private theorem mat4_eq {α : Type*} {A B : Matrix (Fin 4) (Fin 4) α}
    (h0 : A 0 0 = B 0 0 ∧ A 0 1 = B 0 1 ∧ A 0 2 = B 0 2 ∧ A 0 3 = B 0 3)
    (h1 : A 1 0 = B 1 0 ∧ A 1 1 = B 1 1 ∧ A 1 2 = B 1 2 ∧ A 1 3 = B 1 3)
    (h2 : A 2 0 = B 2 0 ∧ A 2 1 = B 2 1 ∧ A 2 2 = B 2 2 ∧ A 2 3 = B 2 3)
    (h3 : A 3 0 = B 3 0 ∧ A 3 1 = B 3 1 ∧ A 3 2 = B 3 2 ∧ A 3 3 = B 3 3) : A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h0.1
    · exact h0.2.1
    · exact h0.2.2.1
    · exact h0.2.2.2
  · fin_cases j
    · exact h1.1
    · exact h1.2.1
    · exact h1.2.2.1
    · exact h1.2.2.2
  · fin_cases j
    · exact h2.1
    · exact h2.2.1
    · exact h2.2.2.1
    · exact h2.2.2.2
  · fin_cases j
    · exact h3.1
    · exact h3.2.1
    · exact h3.2.2.1
    · exact h3.2.2.2

private theorem det_fin4_eq {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 - M 1 2 * M 2 1 * M 3 3 +
        M 1 2 * M 2 3 * M 3 1 + M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) -
      M 0 1 * (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2 - M 1 2 * M 2 0 * M 3 3 +
        M 1 2 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0) +
      M 0 2 * (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1 - M 1 1 * M 2 0 * M 3 3 +
        M 1 1 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0) -
      M 0 3 * (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 - M 1 1 * M 2 0 * M 3 2 +
        M 1 1 * M 2 2 * M 3 0 + M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  rw [Matrix.det_fin_three, Matrix.det_fin_three, Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Fin.isValue, Fin.val_zero, pow_zero, one_mul, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Matrix.submatrix_apply, Fin.succAbove_zero, Fin.val_one, pow_one,
    neg_mul, Fin.val_two]
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  have hs1 : Fin.succAbove (1 : Fin 4) 0 = 0 ∧ Fin.succAbove (1 : Fin 4) 1 = 2 ∧
      Fin.succAbove (1 : Fin 4) 2 = 3 := ⟨rfl, rfl, rfl⟩
  have hs2 : Fin.succAbove (2 : Fin 4) 0 = 0 ∧ Fin.succAbove (2 : Fin 4) 1 = 1 ∧
      Fin.succAbove (2 : Fin 4) 2 = 3 := ⟨rfl, rfl, rfl⟩
  have hs3 : Fin.succAbove (3 : Fin 4) 0 = 0 ∧ Fin.succAbove (3 : Fin 4) 1 = 1 ∧
      Fin.succAbove (3 : Fin 4) 2 = 2 := ⟨rfl, rfl, rfl⟩
  have hf2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  rw [h3, hs1.1, hs1.2.1, hs1.2.2, hs2.1, hs2.2.1, hs2.2.2, hs3.1, hs3.2.1, hs3.2.2, hf2]
  ring

/-! ### 1. Spinor Satake Parameters, Hecke Invariants, and Spinor Euler Polynomials -/

section SpinorSatake

/-- Four spinor Satake root parameters `(α₁, α₂, β₁, β₂)` and symplectic similitude `simil`. -/
structure SpinorRoot (R : Type*) where
  /-- First spinor root parameter `α₁`. -/
  α₁ : R
  /-- Second spinor root parameter `α₂`. -/
  α₂ : R
  /-- Dual spinor root parameter `β₁` paired with `α₁`. -/
  β₁ : R
  /-- Dual spinor root parameter `β₂` paired with `α₂`. -/
  β₂ : R
  /-- Symplectic similitude multiplier `μ`. -/
  simil : R

/-- Extensionality for `SpinorRoot`. -/
@[scoped ext]
theorem SpinorRoot.ext {R : Type*} {s₁ s₂ : SpinorRoot R}
    (h1 : s₁.α₁ = s₂.α₁) (h2 : s₁.α₂ = s₂.α₂) (h3 : s₁.β₁ = s₂.β₁)
    (h4 : s₁.β₂ = s₂.β₂) (h5 : s₁.simil = s₂.simil) : s₁ = s₂ := by
  cases s₁
  cases s₂
  simp only [mk.injEq]
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Symplectic pairing law `α₁ * β₁ = μ` and `α₂ * β₂ = μ` for a `SpinorRoot` tuple. -/
def IsSympPaired {R : Type*} [CommRing R] (s : SpinorRoot R) : Prop :=
  s.α₁ * s.β₁ = s.simil ∧ s.α₂ * s.β₂ = s.simil

/-- Functorial ring base-change of a `SpinorRoot` tuple along `φ : R →+* S`. -/
def mapSpinorRoot {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (s : SpinorRoot R) : SpinorRoot S :=
  ⟨φ s.α₁, φ s.α₂, φ s.β₁, φ s.β₂, φ s.simil⟩

/-- `mapSpinorRoot φ` preserves `IsSympPaired` and maps `simil` via `φ`. -/
theorem isSympPaired_mapSpinorRoot {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {s : SpinorRoot R} (hs : IsSympPaired s) :
    IsSympPaired (mapSpinorRoot φ s) ∧ (mapSpinorRoot φ s).simil = φ s.simil := by
  rcases hs with ⟨h1, h2⟩
  refine ⟨⟨?_, ?_⟩, rfl⟩
  · change φ s.α₁ * φ s.β₁ = φ s.simil
    rw [← map_mul, h1]
  · change φ s.α₂ * φ s.β₂ = φ s.simil
    rw [← map_mul, h2]

/-- First spinor Hecke trace invariant `T₁ = α₁ + α₂ + β₁ + β₂`. -/
def spinorT1 {R : Type*} [CommRing R] (s : SpinorRoot R) : R :=
  s.α₁ + s.α₂ + s.β₁ + s.β₂

/-- Second elementary symmetric spinor Hecke invariant. -/
def spinorT2 {R : Type*} [CommRing R] (s : SpinorRoot R) : R :=
  s.α₁ * s.α₂ + s.α₁ * s.β₁ + s.α₁ * s.β₂ + s.α₂ * s.β₁ + s.α₂ * s.β₂ + s.β₁ * s.β₂

/-- Third elementary symmetric spinor invariant. -/
def spinorT3 {R : Type*} [CommRing R] (s : SpinorRoot R) : R :=
  s.α₁ * s.α₂ * s.β₁ + s.α₁ * s.α₂ * s.β₂ + s.α₁ * s.β₁ * s.β₂ + s.α₂ * s.β₁ * s.β₂

/-- Fourth elementary symmetric spinor norm `α₁ α₂ β₁ β₂`. -/
def spinorNorm {R : Type*} [CommRing R] (s : SpinorRoot R) : R :=
  s.α₁ * s.α₂ * s.β₁ * s.β₂

/-- Ring homomorphisms commute with all four symmetric spinor Hecke invariants. -/
theorem map_spinor_invariants {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (s : SpinorRoot R) :
    spinorT1 (mapSpinorRoot φ s) = φ (spinorT1 s) ∧
      spinorT2 (mapSpinorRoot φ s) = φ (spinorT2 s) ∧
      spinorT3 (mapSpinorRoot φ s) = φ (spinorT3 s) ∧
      spinorNorm (mapSpinorRoot φ s) = φ (spinorNorm s) :=
  ⟨by simp [spinorT1, mapSpinorRoot], by simp [spinorT2, mapSpinorRoot],
    by simp [spinorT3, mapSpinorRoot], by simp [spinorNorm, mapSpinorRoot]⟩

/-- Under `IsSympPaired`, `T₂ = (α₁ + β₁) * (α₂ + β₂) + 2 * μ`. -/
theorem spinorT2_of_symp {R : Type*} [CommRing R] {s : SpinorRoot R} (hs : IsSympPaired s) :
    spinorT2 s = (s.α₁ + s.β₁) * (s.α₂ + s.β₂) + 2 * s.simil := by
  rcases hs with ⟨h1, h2⟩
  unfold spinorT2
  linear_combination h1 + h2

/-- Under `IsSympPaired`, the third invariant satisfies `T₃ = μ * T₁`. -/
theorem spinorT3_of_symp {R : Type*} [CommRing R] {s : SpinorRoot R} (hs : IsSympPaired s) :
    spinorT3 s = s.simil * spinorT1 s := by
  rcases hs with ⟨h1, h2⟩
  unfold spinorT3 spinorT1
  linear_combination (s.α₂ + s.β₂) * h1 + (s.α₁ + s.β₁) * h2

/-- Under `IsSympPaired`, the fourth symmetric norm equals `μ ^ 2`. -/
theorem spinorNorm_of_symp {R : Type*} [CommRing R] {s : SpinorRoot R} (hs : IsSympPaired s) :
    spinorNorm s = s.simil ^ 2 := by
  rcases hs with ⟨h1, h2⟩
  unfold spinorNorm
  calc
    s.α₁ * s.α₂ * s.β₁ * s.β₂ = (s.α₁ * s.β₁) * (s.α₂ * s.β₂) := by ring
    _ = s.simil * s.simil := by rw [h1, h2]
    _ = s.simil ^ 2 := by ring

/-- Monic degree-4 spinor Satake polynomial `(X - α₁) * (X - α₂) * (X - β₁) * (X - β₂)`. -/
noncomputable def spinorPoly {R : Type*} [CommRing R] (s : SpinorRoot R) : Polynomial R :=
  (X - C s.α₁) * (X - C s.α₂) * (X - C s.β₁) * (X - C s.β₂)

/-- Pointwise evaluation of `spinorPoly`. -/
@[scoped simp]
theorem eval_spinorPoly {R : Type*} [CommRing R] (s : SpinorRoot R) (x : R) :
    (spinorPoly s).eval x = (x - s.α₁) * (x - s.α₂) * (x - s.β₁) * (x - s.β₂) := by
  simp [spinorPoly]

/-- `Polynomial.map φ` commutes with `spinorPoly` along any ring homomorphism `φ : R →+* S`. -/
theorem map_spinorPoly {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (s : SpinorRoot R) :
    (spinorPoly s).map φ = spinorPoly (mapSpinorRoot φ s) := by
  simp [spinorPoly, mapSpinorRoot]

/-- Expanded symmetric-function form of `spinorPoly`. -/
theorem spinorPoly_eq_expanded {R : Type*} [CommRing R] (s : SpinorRoot R) :
    spinorPoly s =
      X ^ 4 - C (spinorT1 s) * X ^ 3 + C (spinorT2 s) * X ^ 2 -
        C (spinorT3 s) * X + C (spinorNorm s) := by
  unfold spinorPoly spinorT1 spinorT2 spinorT3 spinorNorm
  simp only [map_add, map_mul]
  ring

/-- `spinorPoly s` is monic over any commutative ring. -/
theorem spinorPoly_monic {R : Type*} [CommRing R] (s : SpinorRoot R) :
    (spinorPoly s).Monic := by
  unfold spinorPoly
  exact (((monic_X_sub_C s.α₁).mul (monic_X_sub_C s.α₂)).mul
    (monic_X_sub_C s.β₁)).mul (monic_X_sub_C s.β₂)

/-- Over any nontrivial commutative ring, `spinorPoly s` has exact degree `4`. -/
theorem degree_spinorPoly {R : Type*} [CommRing R] [Nontrivial R] (s : SpinorRoot R) :
    (spinorPoly s).degree = 4 := by
  unfold spinorPoly
  rw [(monic_X_sub_C s.β₂).degree_mul, (monic_X_sub_C s.β₁).degree_mul,
    (monic_X_sub_C s.α₂).degree_mul, degree_X_sub_C, degree_X_sub_C,
    degree_X_sub_C, degree_X_sub_C]
  rfl

/-- All four spinor Satake parameters are roots of `spinorPoly s`. -/
theorem eval_spinorPoly_roots {R : Type*} [CommRing R] (s : SpinorRoot R) :
    (spinorPoly s).eval s.α₁ = 0 ∧ (spinorPoly s).eval s.α₂ = 0 ∧
      (spinorPoly s).eval s.β₁ = 0 ∧ (spinorPoly s).eval s.β₂ = 0 :=
  ⟨by simp, by simp, by simp, by simp⟩

/-- Cubic and quadratic coefficients of `spinorPoly` recover `-spinorT1` and `spinorT2`. -/
theorem coeff_spinorPoly_high {R : Type*} [CommRing R] (s : SpinorRoot R) :
    (spinorPoly s).coeff 3 = -spinorT1 s ∧ (spinorPoly s).coeff 2 = spinorT2 s := by
  rw [spinorPoly_eq_expanded]
  exact ⟨by simp [coeff_X_pow], by simp [coeff_X_pow]⟩

/-- Linear and constant coefficients of `spinorPoly` recover `-spinorT3` and `spinorNorm`. -/
theorem coeff_spinorPoly_low {R : Type*} [CommRing R] (s : SpinorRoot R) :
    (spinorPoly s).coeff 1 = -spinorT3 s ∧ (spinorPoly s).coeff 0 = spinorNorm s := by
  rw [spinorPoly_eq_expanded]
  exact ⟨by simp [coeff_X_pow], by simp [coeff_X_pow]⟩

/-- Division-free reciprocal functional equation for `spinorPoly`: when `IsSympPaired s` and
`x * y = s.simil`, `x ^ 4 * P(y) = μ ^ 2 * P(x)`. -/
theorem spinorPoly_reciprocal_ring {R : Type*} [CommRing R] {s : SpinorRoot R}
    (hs : IsSympPaired s) {x y : R} (hxy : x * y = s.simil) :
    x ^ 4 * (spinorPoly s).eval y = s.simil ^ 2 * (spinorPoly s).eval x := by
  rcases hs with ⟨h1, h2⟩
  rw [eval_spinorPoly, eval_spinorPoly]
  have f1 : x * (y - s.α₁) = s.α₁ * (s.β₁ - x) := by linear_combination hxy - h1
  have f2 : x * (y - s.α₂) = s.α₂ * (s.β₂ - x) := by linear_combination hxy - h2
  have f3 : x * (y - s.β₁) = s.β₁ * (s.α₁ - x) := by linear_combination hxy - h1
  have f4 : x * (y - s.β₂) = s.β₂ * (s.α₂ - x) := by linear_combination hxy - h2
  calc
    x ^ 4 * ((y - s.α₁) * (y - s.α₂) * (y - s.β₁) * (y - s.β₂))
      = (x * (y - s.α₁)) * (x * (y - s.α₂)) * (x * (y - s.β₁)) * (x * (y - s.β₂)) := by ring
    _ = (s.α₁ * (s.β₁ - x)) * (s.α₂ * (s.β₂ - x)) *
          (s.β₁ * (s.α₁ - x)) * (s.β₂ * (s.α₂ - x)) := by rw [f1, f2, f3, f4]
    _ = (s.α₁ * s.β₁) * (s.α₂ * s.β₂) *
          ((x - s.α₁) * (x - s.α₂) * (x - s.β₁) * (x - s.β₂)) := by ring
    _ = s.simil ^ 2 * ((x - s.α₁) * (x - s.α₂) * (x - s.β₁) * (x - s.β₂)) := by
      rw [h1, h2]
      ring

/-- Field-level reciprocal functional equation for `spinorPoly` at `x ≠ 0`. -/
theorem spinorPoly_reciprocal_field {K : Type*} [Field K] {s : SpinorRoot K}
    (hs : IsSympPaired s) {x : K} (hx : x ≠ 0) :
    x ^ 4 * (spinorPoly s).eval (s.simil * x⁻¹) = s.simil ^ 2 * (spinorPoly s).eval x := by
  apply spinorPoly_reciprocal_ring hs
  calc
    x * (s.simil * x⁻¹) = s.simil * (x * x⁻¹) := by ring
    _ = s.simil * 1 := by rw [mul_inv_cancel₀ hx]
    _ = s.simil := mul_one s.simil

/-! ### 2. `Fin 4` Spinor Matrix Realizations (`spinorDiag` and `spinorBlock`) -/

/-- Ordered `Fin 4` eigenvalue tuple `![α₁, α₂, β₁, β₂]` attached to `s : SpinorRoot R`. -/
def spinorVec {R : Type*} (s : SpinorRoot R) : Fin 4 → R :=
  ![s.α₁, s.α₂, s.β₁, s.β₂]

/-- Coordinate unfolding of `spinorVec` at all four `Fin 4` indices. -/
@[scoped simp]
theorem spinorVec_coords {R : Type*} (s : SpinorRoot R) :
    spinorVec s 0 = s.α₁ ∧ spinorVec s 1 = s.α₂ ∧
      spinorVec s 2 = s.β₁ ∧ spinorVec s 3 = s.β₂ :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `spinorVec` commutes with `mapSpinorRoot φ`. -/
theorem spinorVec_mapSpinorRoot {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (s : SpinorRoot R) :
    spinorVec (mapSpinorRoot φ s) = φ ∘ spinorVec s := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · rfl

/-- Diagonal $4 \times 4$ semisimple spinor Frobenius matrix `diag(α₁, α₂, β₁, β₂)`. -/
def spinorDiag {R : Type*} [CommRing R] (s : SpinorRoot R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.diagonal (spinorVec s)

/-- Upper-block unipotent-perturbed $4 \times 4$ Iwahori Frobenius matrix. -/
def spinorBlock {R : Type*} [CommRing R] (s : SpinorRoot R) (u v : R) :
    Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![s.α₁, 0, u, 0], ![0, s.α₂, 0, v], ![0, 0, s.β₁, 0], ![0, 0, 0, s.β₂]]

/-- Off-diagonal upper entries of `spinorBlock` at `(0, 2)` and `(1, 3)`. -/
@[scoped simp]
theorem spinorBlock_upper_entries {R : Type*} [CommRing R] (s : SpinorRoot R) (u v : R) :
    spinorBlock s u v 0 2 = u ∧ spinorBlock s u v 1 3 = v :=
  ⟨rfl, rfl⟩

/-- At `u = 0` and `v = 0`, `spinorBlock` reduces to `spinorDiag`. -/
theorem spinorBlock_zero_zero {R : Type*} [CommRing R] (s : SpinorRoot R) :
    spinorBlock s 0 0 = spinorDiag s :=
  mat4_eq ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩

/-- Trace of `spinorDiag s` equals `spinorT1 s`. -/
@[scoped simp]
theorem trace_spinorDiag {R : Type*} [CommRing R] (s : SpinorRoot R) :
    (spinorDiag s).trace = spinorT1 s := by
  simp only [spinorDiag, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq,
    Fin.sum_univ_four]
  rfl

/-- Trace of `spinorBlock s u v` equals `spinorT1 s` independently of `(u, v)`. -/
@[scoped simp]
theorem trace_spinorBlock {R : Type*} [CommRing R] (s : SpinorRoot R) (u v : R) :
    (spinorBlock s u v).trace = spinorT1 s := by
  simp only [spinorBlock, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four]
  rfl

/-- Determinant of `spinorDiag s` equals `spinorNorm s`. -/
@[scoped simp]
theorem det_spinorDiag {R : Type*} [CommRing R] (s : SpinorRoot R) :
    (spinorDiag s).det = spinorNorm s := by
  rw [spinorDiag, Matrix.det_diagonal, Fin.prod_univ_four]
  rfl

/-- Determinant of `spinorBlock s u v` equals `spinorNorm s` independently of `(u, v)`. -/
@[scoped simp]
theorem det_spinorBlock {R : Type*} [CommRing R] (s : SpinorRoot R) (u v : R) :
    (spinorBlock s u v).det = spinorNorm s := by
  rw [det_fin4_eq]
  simp only [spinorBlock, spinorNorm, Matrix.of_apply, v4_0, v4_1, v4_2, v4_3]
  ring

/-- Characteristic polynomial of `spinorDiag s` equals `spinorPoly s`. -/
theorem charpoly_spinorDiag {R : Type*} [CommRing R] (s : SpinorRoot R) :
    (spinorDiag s).charpoly = spinorPoly s := by
  rw [spinorDiag, Matrix.charpoly_diagonal, Fin.prod_univ_four]
  rfl

/-- Characteristic polynomial of `spinorBlock s u v` equals `spinorPoly s` for all `(u, v)`. -/
theorem charpoly_spinorBlock {R : Type*} [CommRing R] (s : SpinorRoot R) (u v : R) :
    (spinorBlock s u v).charpoly = spinorPoly s := by
  rw [Matrix.charpoly, det_fin4_eq]
  have d00 : (spinorBlock s u v).charmatrix 0 0 = X - C s.α₁ := by
    simp [Matrix.charmatrix, spinorBlock]
  have d11 : (spinorBlock s u v).charmatrix 1 1 = X - C s.α₂ := by
    simp [Matrix.charmatrix, spinorBlock]
  have d22 : (spinorBlock s u v).charmatrix 2 2 = X - C s.β₁ := by
    have e : spinorBlock s u v 2 2 = s.β₁ := rfl
    simp [Matrix.charmatrix, e]
  have d33 : (spinorBlock s u v).charmatrix 3 3 = X - C s.β₂ := by
    have e : spinorBlock s u v 3 3 = s.β₂ := rfl
    simp [Matrix.charmatrix, e]
  have z10 : (spinorBlock s u v).charmatrix 1 0 = 0 := by simp [Matrix.charmatrix, spinorBlock]
  have z20 : (spinorBlock s u v).charmatrix 2 0 = 0 := by
    have e : spinorBlock s u v 2 0 = 0 := rfl
    simp [Matrix.charmatrix, e]
  have z21 : (spinorBlock s u v).charmatrix 2 1 = 0 := by
    have e : spinorBlock s u v 2 1 = 0 := rfl
    simp [Matrix.charmatrix, e]
  have z30 : (spinorBlock s u v).charmatrix 3 0 = 0 := by
    have e : spinorBlock s u v 3 0 = 0 := rfl
    simp [Matrix.charmatrix, e]
  have z31 : (spinorBlock s u v).charmatrix 3 1 = 0 := by
    have e : spinorBlock s u v 3 1 = 0 := rfl
    simp [Matrix.charmatrix, e]
  have z32 : (spinorBlock s u v).charmatrix 3 2 = 0 := by
    have e : spinorBlock s u v 3 2 = 0 := rfl
    simp [Matrix.charmatrix, e]
  rw [d00, d11, d22, d33, z10, z20, z21, z30, z31, z32]
  unfold spinorPoly
  ring

/-- Both `spinorDiag s` and `spinorBlock s u v` are annihilated by `spinorPoly s`. -/
theorem aeval_spinorBlock_eq_zero {R : Type*} [CommRing R] (s : SpinorRoot R) (u v : R) :
    Polynomial.aeval (spinorDiag s) (spinorPoly s) = 0 ∧
      Polynomial.aeval (spinorBlock s u v) (spinorPoly s) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [← charpoly_spinorDiag s]
    exact Matrix.aeval_self_charpoly (spinorDiag s)
  · rw [← charpoly_spinorBlock s u v]
    exact Matrix.aeval_self_charpoly (spinorBlock s u v)

/-! ### Ground `SpinorRoot` producers over `ZMod 5`, `ZMod 7`, and `ZMod 11` -/

/-- Closed ground `SpinorRoot` producer over `ZMod 5` with roots `(2, 3, 4, 1)` and `simil = 3`. -/
def spinorEx5 : SpinorRoot (ZMod 5) :=
  ⟨2, 3, 4, 1, 3⟩

/-- Closed ground `SpinorRoot` producer over `ZMod 7` with roots `(2, 3, 5, 1)` and `simil = 3`. -/
def spinorEx7 : SpinorRoot (ZMod 7) :=
  ⟨2, 3, 5, 1, 3⟩

/-- Closed ground `SpinorRoot` producer over `ZMod 11` with roots `(2, 4, 6, 3)` and `simil = 1`. -/
def spinorEx11 : SpinorRoot (ZMod 11) :=
  ⟨2, 4, 6, 3, 1⟩

/-- Ground verification for `spinorEx5` exercising `IsSympPaired`, `spinorT1`, `spinorT2`,
and `spinorBlock`. -/
theorem spinorEx5_props :
    IsSympPaired spinorEx5 ∧ spinorT1 spinorEx5 = 0 ∧
      spinorT2 spinorEx5 = 0 ∧ spinorBlock spinorEx5 1 2 0 2 = 1 :=
  ⟨⟨by decide, by decide⟩, by decide, by decide, rfl⟩

/-- Ground verification for `spinorEx7` exercising `IsSympPaired`, `spinorT1`, `spinorT3`,
and `spinorNorm`. -/
theorem spinorEx7_props :
    IsSympPaired spinorEx7 ∧ spinorT1 spinorEx7 = 4 ∧
      spinorT3 spinorEx7 = 5 ∧ spinorNorm spinorEx7 = 2 :=
  ⟨⟨by decide, by decide⟩, by decide, by decide, by decide⟩

/-- Ground verification for `spinorEx11` exercising `IsSympPaired`, `spinorT1`, `spinorT2`,
and `spinorNorm`. -/
theorem spinorEx11_props :
    IsSympPaired spinorEx11 ∧ spinorT1 spinorEx11 = 4 ∧
      spinorT2 spinorEx11 = 3 ∧ spinorNorm spinorEx11 = 1 :=
  ⟨⟨by decide, by decide⟩, by decide, by decide, by decide⟩

/-! ### 3. Iwahori-Spherical Steinberg Monodromy Pairs and Eigenvalue Ratio Criterion -/

/-- Local Iwahori Frobenius-monodromy pair `(frob, monod)` at residue cardinality `qNat`. -/
structure SteinbergPair (R : Type*) where
  /-- Local Frobenius operator `F` on the 4-dimensional spinor space. -/
  frob : Matrix (Fin 4) (Fin 4) R
  /-- Local monodromy nilpotent operator `N` on the 4-dimensional spinor space. -/
  monod : Matrix (Fin 4) (Fin 4) R
  /-- Residue cardinality `q` of the unramified good prime. -/
  qNat : ℕ

/-- Extensionality for `SteinbergPair`. -/
@[scoped ext]
theorem SteinbergPair.ext {R : Type*} {P₁ P₂ : SteinbergPair R}
    (hf : P₁.frob = P₂.frob) (hm : P₁.monod = P₂.monod) (hq : P₁.qNat = P₂.qNat) :
    P₁ = P₂ := by
  cases P₁
  cases P₂
  simp only [mk.injEq]
  exact ⟨hf, hm, hq⟩

/-- Iwahori-Steinberg monodromy axioms: `2 ≤ q`, `N ≠ 0`, `N ^ 2 = 0`, and `F * N = q • (N * F)`. -/
def IsSteinbergMonod {R : Type*} [CommRing R] (P : SteinbergPair R) : Prop :=
  2 ≤ P.qNat ∧ P.monod ≠ 0 ∧ P.monod * P.monod = 0 ∧
    P.frob * P.monod = (P.qNat : R) • (P.monod * P.frob)

/-- Functorial ring base-change of a `SteinbergPair` along `φ : R →+* S`. -/
def mapSteinbergPair {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (P : SteinbergPair R) : SteinbergPair S :=
  ⟨P.frob.map φ, P.monod.map φ, P.qNat⟩

/-- Whenever `IsSteinbergMonod P` and `P.monod.map φ ≠ 0`, `mapSteinbergPair φ P` satisfies
`IsSteinbergMonod`. -/
theorem isSteinbergMonod_mapSteinbergPair {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {P : SteinbergPair R}
    (hP : IsSteinbergMonod P) (hmon : P.monod.map φ ≠ 0) :
    IsSteinbergMonod (mapSteinbergPair φ P) := by
  rcases hP with ⟨hq, _, hsq, hinter⟩
  refine ⟨hq, hmon, ?_, ?_⟩
  · change P.monod.map φ * P.monod.map φ = 0
    rw [← Matrix.map_mul, hsq, Matrix.map_zero _ (map_zero φ)]
  · change P.frob.map φ * P.monod.map φ = (P.qNat : S) • (P.monod.map φ * P.frob.map φ)
    rw [← Matrix.map_mul, hinter]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_natCast]
    rw [← Matrix.map_mul]
    rfl

/-- Rank-1 Klingen/paramodular Steinberg pair with `N = E_{0, 2}` and `diag(q * a, b, a, d)`. -/
def klingenPair {R : Type*} [CommRing R] (q : ℕ) (a b d : R) : SteinbergPair R :=
  ⟨Matrix.diagonal ![(q : R) * a, b, a, d], Matrix.single (0 : Fin 4) (2 : Fin 4) (1 : R), q⟩

/-- Rank-2 Siegel-parabolic Steinberg pair with `N = E_{0, 2} + E_{1, 3}` and
`diag(q * a, q * b, a, b)`. -/
def siegelPair {R : Type*} [CommRing R] (q : ℕ) (a b : R) : SteinbergPair R :=
  ⟨Matrix.diagonal ![(q : R) * a, (q : R) * b, a, b],
    Matrix.single (0 : Fin 4) (2 : Fin 4) (1 : R) +
      Matrix.single (1 : Fin 4) (3 : Fin 4) (1 : R), q⟩

private theorem diag_mul_single_intertwine {R : Type*} [CommRing R] (d : Fin 4 → R)
    (i₀ j₀ : Fin 4) (q : R) (h : d i₀ = q * d j₀) :
    Matrix.diagonal d * Matrix.single i₀ j₀ (1 : R) =
      q • (Matrix.single i₀ j₀ (1 : R) * Matrix.diagonal d) := by
  ext i j
  by_cases hi : i₀ = i
  · subst hi
    by_cases hj : j₀ = j
    · subst hj
      simp [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.single, h]
    · simp [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.single, hj]
  · simp [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.single, hi]

/-- Over `[Nontrivial R]` and `2 ≤ q`, `klingenPair q a b d` satisfies `IsSteinbergMonod`. -/
theorem isSteinbergMonod_klingenPair {R : Type*} [CommRing R] [Nontrivial R]
    {q : ℕ} (hq : 2 ≤ q) (a b d : R) :
    IsSteinbergMonod (klingenPair q a b d) := by
  refine ⟨hq, ?_, ?_, diag_mul_single_intertwine ![(q : R) * a, b, a, d] 0 2 (q : R) rfl⟩
  · intro h0
    have h02 : (klingenPair q a b d).monod 0 2 = (0 : R) := by
      rw [h0]
      rfl
    simp [klingenPair, Matrix.single] at h02
  · simp [klingenPair, Matrix.single_mul_single_of_ne]

/-- Over `[Nontrivial R]` and `2 ≤ q`, `siegelPair q a b` satisfies `IsSteinbergMonod`. -/
theorem isSteinbergMonod_siegelPair {R : Type*} [CommRing R] [Nontrivial R]
    {q : ℕ} (hq : 2 ≤ q) (a b : R) :
    IsSteinbergMonod (siegelPair q a b) := by
  refine ⟨hq, ?_, ?_, ?_⟩
  · intro h0
    have h02 : (siegelPair q a b).monod 0 2 = (0 : R) := by
      rw [h0]
      rfl
    simp [siegelPair, Matrix.single] at h02
  · simp only [siegelPair, add_mul, mul_add, Matrix.single_mul_single_of_ne, Fin.isValue,
      ne_eq, not_false_eq_true, Fin.reduceEq, add_zero]
  · unfold siegelPair
    dsimp only
    rw [mul_add, add_mul, smul_add]
    exact congrArg₂ (· + ·)
      (diag_mul_single_intertwine ![(q : R) * a, (q : R) * b, a, b] 0 2 (q : R) rfl)
      (diag_mul_single_intertwine ![(q : R) * a, (q : R) * b, a, b] 1 3 (q : R) rfl)

/-- Trace formulas for `klingenPair` and `siegelPair` Frobenius matrices. -/
theorem trace_steinberg_pairs {R : Type*} [CommRing R] (q : ℕ) (a b d : R) :
    (klingenPair q a b d).frob.trace = (q : R) * a + b + a + d ∧
      (siegelPair q a b).frob.trace = ((q : R) + 1) * (a + b) := by
  refine ⟨?_, ?_⟩
  · simp only [klingenPair, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq,
      Fin.sum_univ_four]
    rfl
  · simp only [siegelPair, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq,
      Fin.sum_univ_four, v4_0, v4_1, v4_2, v4_3]
    ring

/-- Closed ground `SteinbergPair` producer over `ZMod 5` at `q = 2`. -/
def steinbergEx5 : SteinbergPair (ZMod 5) :=
  klingenPair 2 2 3 1

/-- Closed ground `SteinbergPair` producer over `ZMod 7` at `q = 3`. -/
def steinbergEx7 : SteinbergPair (ZMod 7) :=
  siegelPair 3 2 5

/-- Closed ground `SteinbergPair` producer over `ZMod 11` at `q = 2`. -/
def steinbergEx11 : SteinbergPair (ZMod 11) :=
  klingenPair 2 3 4 5

/-- Ground verification of `IsSteinbergMonod` and Frobenius trace for `steinbergEx5`. -/
theorem steinbergEx5_valid :
    IsSteinbergMonod steinbergEx5 ∧ steinbergEx5.qNat = 2 ∧
      steinbergEx5.frob.trace = 0 ∧ steinbergEx5.monod 0 2 = 1 := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, rfl, by decide, ?_⟩
  simp [steinbergEx5, klingenPair, Matrix.single]

/-- Ground verification of `IsSteinbergMonod` and Frobenius trace for `steinbergEx7`. -/
theorem steinbergEx7_valid :
    IsSteinbergMonod steinbergEx7 ∧ steinbergEx7.qNat = 3 ∧
      steinbergEx7.frob.trace = 0 ∧ steinbergEx7.monod 1 3 = 1 := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, rfl, by decide, ?_⟩
  simp [steinbergEx7, siegelPair, Matrix.single]

/-- Ground verification of `IsSteinbergMonod` and Frobenius trace for `steinbergEx11`. -/
theorem steinbergEx11_valid :
    IsSteinbergMonod steinbergEx11 ∧ steinbergEx11.qNat = 2 ∧
      steinbergEx11.frob.trace = 7 ∧ steinbergEx11.monod 0 2 = 1 := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, rfl, by decide, ?_⟩
  simp [steinbergEx11, klingenPair, Matrix.single]

/-- Steinberg eigenvalue ratio predicate: `∃ i ≠ j, lam i = (q : R) * lam j`. -/
def HasSteinbergRatio {R : Type*} [CommRing R] (q : ℕ) (lam : Fin 4 → R) : Prop :=
  ∃ i j : Fin 4, i ≠ j ∧ lam i = (q : R) * lam j

/-- The 12-factor level-raising Steinberg resultant `∏_{i} ∏_{j ≠ i} (lam i - q * lam j)`. -/
def levelRaiseDisc {R : Type*} [CommRing R] (q : ℕ) (lam : Fin 4 → R) : R :=
  ∏ i : Fin 4, ∏ j ∈ Finset.univ.erase i, (lam i - (q : R) * lam j)

/-- Ring homomorphisms commute with `levelRaiseDisc`. -/
theorem map_levelRaiseDisc {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (q : ℕ) (lam : Fin 4 → R) :
    φ (levelRaiseDisc q lam) = levelRaiseDisc q (φ ∘ lam) := by
  unfold levelRaiseDisc
  simp [map_prod]

/-- Over an integral domain, `HasSteinbergRatio q lam` holds iff `levelRaiseDisc q lam = 0`. -/
theorem hasSteinbergRatio_iff_disc_eq_zero {K : Type*} [CommRing K] [IsDomain K]
    (q : ℕ) (lam : Fin 4 → K) :
    HasSteinbergRatio q lam ↔ levelRaiseDisc q lam = 0 := by
  unfold HasSteinbergRatio levelRaiseDisc
  rw [Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨i, j, hij, hrel⟩
    refine ⟨i, Finset.mem_univ i, ?_⟩
    rw [Finset.prod_eq_zero_iff]
    exact ⟨j, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩, sub_eq_zero.mpr hrel⟩
  · rintro ⟨i, _, hi⟩
    rw [Finset.prod_eq_zero_iff] at hi
    rcases hi with ⟨j, hj, hsub⟩
    exact ⟨i, j, (Finset.mem_erase.mp hj).1.symm, sub_eq_zero.mp hsub⟩

/-- Modulo-`l` specialization of `levelRaiseDisc` for integral `s : SpinorRoot ℤ`. -/
theorem hasSteinbergRatio_mod_of_int_disc_zero {q l : ℕ} [Fact l.Prime] {s : SpinorRoot ℤ}
    (hdisc : ((levelRaiseDisc q (spinorVec s) : ℤ) : ZMod l) = 0) :
    HasSteinbergRatio q (spinorVec (mapSpinorRoot (Int.castRingHom (ZMod l)) s)) := by
  rw [hasSteinbergRatio_iff_disc_eq_zero, spinorVec_mapSpinorRoot, ← map_levelRaiseDisc]
  exact hdisc

private theorem exists_offdiag_ne_zero_of_sq_eq_zero {K : Type*} [CommRing K] [IsDomain K]
    {N : Matrix (Fin 4) (Fin 4) K} (hN : N ≠ 0) (hsq : N * N = 0) :
    ∃ i j : Fin 4, i ≠ j ∧ N i j ≠ 0 := by
  by_contra hall
  have hall' (i j : Fin 4) (hij : i ≠ j) : N i j = 0 := by
    by_contra hne
    exact hall ⟨i, j, hij, hne⟩
  apply hN
  ext i j
  by_cases hij : i = j
  · subst hij
    have hdiag : (N * N) i i = 0 := by
      rw [hsq]
      rfl
    rw [Matrix.mul_apply, Finset.sum_eq_single i] at hdiag
    · exact mul_self_eq_zero.mp hdiag
    · intro m _ hmi
      rw [hall' i m hmi.symm, zero_mul]
    · exact fun hi => absurd (Finset.mem_univ i) hi
  · exact hall' i j hij

/-- Core Steinberg monodromy theorem (diagonal Frobenius form): over any integral domain `K`, if
`IsSteinbergMonod P` and `P.frob = Matrix.diagonal lam`, then `HasSteinbergRatio P.qNat lam`. -/
theorem hasSteinbergRatio_of_diag_monod {K : Type*} [CommRing K] [IsDomain K]
    {P : SteinbergPair K} {lam : Fin 4 → K}
    (hP : IsSteinbergMonod P) (hf : P.frob = Matrix.diagonal lam) :
    HasSteinbergRatio P.qNat lam := by
  rcases hP with ⟨_, hN, hsq, hinter⟩
  obtain ⟨i, j, hij, hNij⟩ := exists_offdiag_ne_zero_of_sq_eq_zero hN hsq
  refine ⟨i, j, hij, ?_⟩
  have hent := congrFun (congrFun hinter i) j
  rw [hf, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul] at hent
  have hzero : (lam i - (P.qNat : K) * lam j) * P.monod i j = 0 := by linear_combination hent
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hNij)

/-- Vanishing of `levelRaiseDisc` for a diagonalizable Frobenius in a Steinberg monodromy pair. -/
theorem levelRaiseDisc_eq_zero_of_monod {K : Type*} [CommRing K] [IsDomain K]
    {P : SteinbergPair K} {lam : Fin 4 → K}
    (hP : IsSteinbergMonod P) (hf : P.frob = Matrix.diagonal lam) :
    levelRaiseDisc P.qNat lam = 0 :=
  (hasSteinbergRatio_iff_disc_eq_zero P.qNat lam).mp (hasSteinbergRatio_of_diag_monod hP hf)

/-- Basis-independent Steinberg monodromy theorem: if `IsUnit U.det` and
`U * P.frob = Matrix.diagonal lam * U`, then `IsSteinbergMonod P` forces
`HasSteinbergRatio P.qNat lam`. -/
theorem hasSteinbergRatio_of_conj_monod {K : Type*} [Field K]
    {P : SteinbergPair K} {U : Matrix (Fin 4) (Fin 4) K} {lam : Fin 4 → K}
    (hP : IsSteinbergMonod P) (hU : IsUnit U.det)
    (hconj : U * P.frob = Matrix.diagonal lam * U) :
    HasSteinbergRatio P.qNat lam := by
  rcases hP with ⟨hq, hN, hsq, hinter⟩
  let P' : SteinbergPair K := ⟨Matrix.diagonal lam, U * P.monod * U⁻¹, P.qNat⟩
  have hUU : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U hU
  have hUinvU : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U hU
  have hP' : IsSteinbergMonod P' := by
    refine ⟨hq, ?_, ?_, ?_⟩
    · intro h0
      change U * P.monod * U⁻¹ = 0 at h0
      apply hN
      calc
        P.monod = (U⁻¹ * U) * P.monod * (U⁻¹ * U) := by simp [hUinvU]
        _ = U⁻¹ * (U * P.monod * U⁻¹) * U := by simp only [Matrix.mul_assoc]
        _ = U⁻¹ * 0 * U := by rw [h0]
        _ = 0 := by simp
    · change (U * P.monod * U⁻¹) * (U * P.monod * U⁻¹) = 0
      calc
        (U * P.monod * U⁻¹) * (U * P.monod * U⁻¹)
          = U * P.monod * ((U⁻¹ * U) * (P.monod * U⁻¹)) := by simp only [Matrix.mul_assoc]
        _ = U * (P.monod * (P.monod * U⁻¹)) := by
            rw [hUinvU, Matrix.one_mul, Matrix.mul_assoc]
        _ = U * (P.monod * P.monod) * U⁻¹ := by simp only [Matrix.mul_assoc]
        _ = 0 := by
          rw [hsq]
          simp
    · change Matrix.diagonal lam * (U * P.monod * U⁻¹) =
        (P.qNat : K) • ((U * P.monod * U⁻¹) * Matrix.diagonal lam)
      have hf' : P.frob * U⁻¹ = U⁻¹ * Matrix.diagonal lam := by
        calc
          P.frob * U⁻¹ = (U⁻¹ * U) * P.frob * U⁻¹ := by rw [hUinvU, Matrix.one_mul]
          _ = U⁻¹ * (U * P.frob) * U⁻¹ := by simp only [Matrix.mul_assoc]
          _ = U⁻¹ * (Matrix.diagonal lam * U) * U⁻¹ := by rw [hconj]
          _ = U⁻¹ * Matrix.diagonal lam * (U * U⁻¹) := by simp only [Matrix.mul_assoc]
          _ = U⁻¹ * Matrix.diagonal lam := by rw [hUU, Matrix.mul_one]
      calc
        Matrix.diagonal lam * (U * P.monod * U⁻¹)
          = (Matrix.diagonal lam * U) * P.monod * U⁻¹ := by simp only [Matrix.mul_assoc]
        _ = U * (P.frob * P.monod) * U⁻¹ := by
            rw [← hconj]
            simp only [Matrix.mul_assoc]
        _ = U * ((P.qNat : K) • (P.monod * P.frob)) * U⁻¹ := by rw [hinter]
        _ = (P.qNat : K) • (U * P.monod * (P.frob * U⁻¹)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = (P.qNat : K) • ((U * P.monod * U⁻¹) * Matrix.diagonal lam) := by
          rw [hf']
          simp only [Matrix.mul_assoc]
  exact hasSteinbergRatio_of_diag_monod (P := P') hP' rfl

/-- Vanishing of `levelRaiseDisc` under invertible conjugation `U * P.frob = diagonal lam * U`. -/
theorem levelRaiseDisc_eq_zero_of_conj {K : Type*} [Field K]
    {P : SteinbergPair K} {U : Matrix (Fin 4) (Fin 4) K} {lam : Fin 4 → K}
    (hP : IsSteinbergMonod P) (hU : IsUnit U.det)
    (hconj : U * P.frob = Matrix.diagonal lam * U) :
    levelRaiseDisc P.qNat lam = 0 :=
  (hasSteinbergRatio_iff_disc_eq_zero P.qNat lam).mp
    (hasSteinbergRatio_of_conj_monod hP hU hconj)

/-! ### 4. Paired and Siegel Steinberg Spinor Loci & Ihara-Sorensen Degeneracy Matrices -/

/-- Paramodular/paired Steinberg spinor root tuple `(q * b, a₂, b, b₂)` with `simil = q * b ^ 2`. -/
def parSteinbergRoot {R : Type*} [CommRing R] (q : ℕ) (b a₂ b₂ : R) : SpinorRoot R :=
  ⟨(q : R) * b, a₂, b, b₂, (q : R) * b ^ 2⟩

/-- Siegel-parabolic Steinberg spinor root tuple `(q * a, a, b, q * b)` with `simil = q * a * b`. -/
def siegSteinbergRoot {R : Type*} [CommRing R] (q : ℕ) (a b : R) : SpinorRoot R :=
  ⟨(q : R) * a, a, b, (q : R) * b, (q : R) * a * b⟩

/-- `parSteinbergRoot q b a₂ b₂` satisfies `IsSympPaired` whenever `a₂ * b₂ = q * b ^ 2`. -/
theorem isSympPaired_parSteinbergRoot {R : Type*} [CommRing R] (q : ℕ) (b a₂ b₂ : R)
    (h2 : a₂ * b₂ = (q : R) * b ^ 2) :
    IsSympPaired (parSteinbergRoot q b a₂ b₂) := by
  refine ⟨?_, h2⟩
  unfold parSteinbergRoot
  ring

/-- `siegSteinbergRoot q a b` unconditionally satisfies `IsSympPaired`. -/
theorem isSympPaired_siegSteinbergRoot {R : Type*} [CommRing R] (q : ℕ) (a b : R) :
    IsSympPaired (siegSteinbergRoot q a b) := by
  refine ⟨?_, ?_⟩
  · unfold siegSteinbergRoot
    ring
  · unfold siegSteinbergRoot
    ring

/-- Both `parSteinbergRoot` and `siegSteinbergRoot` satisfy `HasSteinbergRatio q`. -/
theorem hasSteinbergRatio_steinbergRoots {R : Type*} [CommRing R] (q : ℕ) (a b a₂ b₂ : R) :
    HasSteinbergRatio q (spinorVec (parSteinbergRoot q b a₂ b₂)) ∧
      HasSteinbergRatio q (spinorVec (siegSteinbergRoot q a b)) :=
  ⟨⟨0, 2, by decide, rfl⟩, ⟨0, 1, by decide, rfl⟩⟩

/-- Paired Steinberg `(q + 1)` congruence relation `q * (α₁ + β₁) ^ 2 = (q + 1) ^ 2 * μ`. -/
theorem par_steinberg_trace_sq {R : Type*} [CommRing R] {s : SpinorRoot R}
    (hs : IsSympPaired s) {q : ℕ} (hpair : s.α₁ = (q : R) * s.β₁) :
    (q : R) * (s.α₁ + s.β₁) ^ 2 = ((q : R) + 1) ^ 2 * s.simil := by
  rcases hs with ⟨h1, _⟩
  rw [← h1, hpair]
  ring

/-- Sorensen Siegel-Steinberg Hecke polynomial congruence for `s = siegSteinbergRoot q a b`. -/
theorem sieg_steinberg_hecke_rel {R : Type*} [CommRing R] (q : ℕ) (a b : R) :
    spinorT1 (siegSteinbergRoot q a b) = ((q : R) + 1) * (a + b) ∧
      ((q : R) + 1) ^ 2 *
          ((q : R) * spinorT2 (siegSteinbergRoot q a b) -
            ((q : R) ^ 2 + 1) * (siegSteinbergRoot q a b).simil) =
        (q : R) ^ 2 * spinorT1 (siegSteinbergRoot q a b) ^ 2 := by
  refine ⟨?_, ?_⟩
  · unfold spinorT1 siegSteinbergRoot
    ring
  · unfold spinorT1 spinorT2 siegSteinbergRoot
    ring

/-- Over a field with `s.simil ≠ 0`, an unpaired Steinberg ratio `s.α₁ = (q : K) * s.α₂` under
`IsSympPaired s` forces `s.β₂ = (q : K) * s.β₁` and Sorensen's Siegel Hecke congruence. -/
theorem sieg_congruence_of_alpha_ratio {K : Type*} [Field K] {s : SpinorRoot K}
    (hs : IsSympPaired s) (hμ : s.simil ≠ 0) {q : ℕ} (hratio : s.α₁ = (q : K) * s.α₂) :
    s.β₂ = (q : K) * s.β₁ ∧
      ((q : K) + 1) ^ 2 * ((q : K) * spinorT2 s - ((q : K) ^ 2 + 1) * s.simil) =
        (q : K) ^ 2 * spinorT1 s ^ 2 := by
  rcases hs with ⟨h1, h2⟩
  have hα2_ne : s.α₂ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h2
    exact hμ h2.symm
  have hb2 : s.β₂ = (q : K) * s.β₁ := by
    apply mul_left_cancel₀ hα2_ne
    calc
      s.α₂ * s.β₂ = s.simil := h2
      _ = ((q : K) * s.α₂) * s.β₁ := by rw [← h1, hratio]
      _ = s.α₂ * ((q : K) * s.β₁) := by ring
  have hs_eq : s = siegSteinbergRoot q s.α₂ s.β₁ := by
    refine SpinorRoot.ext hratio rfl rfl hb2 ?_
    rw [← h1, hratio]
    unfold siegSteinbergRoot
    ring
  refine ⟨hb2, ?_⟩
  rw [hs_eq]
  exact (sieg_steinberg_hecke_rel q s.α₂ s.β₁).2

/-- The $2 \times 2$ paramodular Ihara-Sorensen oldform degeneracy matrix. -/
def iharaPar {R : Type*} [CommRing R] (q : ℕ) (t μ : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![(q : R) + 1, t], ![(q : R) * t, ((q : R) + 1) * μ]]

/-- The $2 \times 2$ Siegel Ihara-Sorensen oldform degeneracy matrix. -/
def iharaSieg {R : Type*} [CommRing R] (q : ℕ) (t₁ t₂ μ : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![(q : R) + 1, (q : R) * t₁],
    ![(q : R) * t₁, ((q : R) + 1) * ((q : R) * t₂ - ((q : R) ^ 2 + 1) * μ)]]

/-- Exact determinant formula `(q + 1) ^ 2 * μ - q * t ^ 2` for `iharaPar`. -/
@[scoped simp]
theorem det_iharaPar {R : Type*} [CommRing R] (q : ℕ) (t μ : R) :
    (iharaPar q t μ).det = ((q : R) + 1) ^ 2 * μ - (q : R) * t ^ 2 := by
  rw [Matrix.det_fin_two]
  dsimp [iharaPar]
  ring

/-- Exact determinant formula for `iharaSieg`. -/
@[scoped simp]
theorem det_iharaSieg {R : Type*} [CommRing R] (q : ℕ) (t₁ t₂ μ : R) :
    (iharaSieg q t₁ t₂ μ).det =
      ((q : R) + 1) ^ 2 * ((q : R) * t₂ - ((q : R) ^ 2 + 1) * μ) - (q : R) ^ 2 * t₁ ^ 2 := by
  rw [Matrix.det_fin_two]
  dsimp [iharaSieg]
  ring

/-- Under `s.α₁ = q * s.β₁` and `IsSympPaired s`, `iharaPar` has vanishing determinant and
explicit nonzero kernel vector `![-s.β₁, 1]` over `[Nontrivial R]`. -/
theorem iharaPar_kernel_of_steinberg {R : Type*} [CommRing R] [Nontrivial R]
    {s : SpinorRoot R} (hs : IsSympPaired s) {q : ℕ} (hpair : s.α₁ = (q : R) * s.β₁) :
    (iharaPar q (s.α₁ + s.β₁) s.simil).det = 0 ∧
      (iharaPar q (s.α₁ + s.β₁) s.simil).mulVec ![-s.β₁, 1] = 0 ∧
      (![-s.β₁, (1 : R)] : Fin 2 → R) ≠ 0 := by
  refine ⟨?_, ?_, fun h0 => one_ne_zero (congrFun h0 1)⟩
  · rw [det_iharaPar, par_steinberg_trace_sq hs hpair, sub_self]
  · rcases hs with ⟨h1, _⟩
    have r0 : (iharaPar q (s.α₁ + s.β₁) s.simil).mulVec ![-s.β₁, 1] 0 = 0 := by
      simp only [iharaPar, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination hpair
    have r1 : (iharaPar q (s.α₁ + s.β₁) s.simil).mulVec ![-s.β₁, 1] 1 = 0 := by
      simp only [iharaPar, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← h1, hpair]
      ring
    ext i
    fin_cases i
    · exact r0
    · exact r1

/-- On the Siegel Steinberg locus `s = siegSteinbergRoot q a b`, `iharaSieg` has vanishing
determinant and explicit nonzero kernel vector `![-(q : R) * (a + b), 1]`. -/
theorem iharaSieg_kernel_of_steinberg {R : Type*} [CommRing R] [Nontrivial R]
    (q : ℕ) (a b : R) :
    (iharaSieg q (spinorT1 (siegSteinbergRoot q a b))
        (spinorT2 (siegSteinbergRoot q a b)) (siegSteinbergRoot q a b).simil).det = 0 ∧
      (iharaSieg q (spinorT1 (siegSteinbergRoot q a b))
          (spinorT2 (siegSteinbergRoot q a b)) (siegSteinbergRoot q a b).simil).mulVec
            ![-(q : R) * (a + b), 1] = 0 ∧
      (![-(q : R) * (a + b), (1 : R)] : Fin 2 → R) ≠ 0 := by
  obtain ⟨ht1, hrel⟩ := sieg_steinberg_hecke_rel q a b
  refine ⟨?_, ?_, fun h0 => one_ne_zero (congrFun h0 1)⟩
  · rw [det_iharaSieg, hrel, sub_self]
  · have r0 : (iharaSieg q (spinorT1 (siegSteinbergRoot q a b))
        (spinorT2 (siegSteinbergRoot q a b)) (siegSteinbergRoot q a b).simil).mulVec
          ![-(q : R) * (a + b), 1] 0 = 0 := by
      simp only [iharaSieg, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ht1]
      ring
    have r1 : (iharaSieg q (spinorT1 (siegSteinbergRoot q a b))
        (spinorT2 (siegSteinbergRoot q a b)) (siegSteinbergRoot q a b).simil).mulVec
          ![-(q : R) * (a + b), 1] 1 = 0 := by
      simp only [iharaSieg, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      unfold spinorT1 spinorT2 siegSteinbergRoot
      ring
    ext i
    fin_cases i
    · exact r0
    · exact r1

private theorem not_surjective_mulVec_of_det_zero {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} {D : Matrix (Fin n) (Fin n) R} (hdet : D.det = 0) :
    ¬ Function.Surjective D.mulVec := by
  intro hsurj
  choose Bcol hBcol using fun j : Fin n => hsurj (fun i => (1 : Matrix (Fin n) (Fin n) R) i j)
  let B : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => Bcol j i
  have hDB : D * B = 1 := by
    ext i j
    simpa [B, Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (hBcol j) i
  have hdet1 : (D * B).det = (1 : R) := by rw [hDB, Matrix.det_one]
  rw [Matrix.det_mul, hdet, zero_mul] at hdet1
  exact zero_ne_one hdet1

/-- Degeneracy non-surjectivity on the paired Steinberg locus: `iharaPar` fails to be surjective
on `Fin 2 → R` and possesses a nontrivial cokernel functional `![-q * s.β₁, 1]`. -/
theorem not_surjective_iharaPar_of_steinberg {R : Type*} [CommRing R] [Nontrivial R]
    {s : SpinorRoot R} (hs : IsSympPaired s) {q : ℕ} (hpair : s.α₁ = (q : R) * s.β₁) :
    ¬ Function.Surjective (iharaPar q (s.α₁ + s.β₁) s.simil).mulVec ∧
      (iharaPar q (s.α₁ + s.β₁) s.simil).transpose.mulVec ![-(q : R) * s.β₁, 1] = 0 ∧
      (![-(q : R) * s.β₁, (1 : R)] : Fin 2 → R) ≠ 0 := by
  obtain ⟨hdet, _, _⟩ := iharaPar_kernel_of_steinberg hs hpair
  refine ⟨not_surjective_mulVec_of_det_zero hdet, ?_, fun h0 => one_ne_zero (congrFun h0 1)⟩
  rcases hs with ⟨h1, _⟩
  have r0 : (iharaPar q (s.α₁ + s.β₁) s.simil).transpose.mulVec ![-(q : R) * s.β₁, 1] 0 = 0 := by
    simp only [iharaPar, Matrix.transpose_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hpair]
    ring
  have r1 : (iharaPar q (s.α₁ + s.β₁) s.simil).transpose.mulVec ![-(q : R) * s.β₁, 1] 1 = 0 := by
    simp only [iharaPar, Matrix.transpose_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← h1, hpair]
    ring
  ext i
  fin_cases i
  · exact r0
  · exact r1

/-- Degeneracy non-surjectivity on the Siegel Steinberg locus: `iharaSieg` is symmetric and fails
to be surjective on `Fin 2 → R`. -/
theorem not_surjective_iharaSieg_of_steinberg {R : Type*} [CommRing R] [Nontrivial R]
    (q : ℕ) (a b : R) :
    (iharaSieg q (spinorT1 (siegSteinbergRoot q a b))
        (spinorT2 (siegSteinbergRoot q a b)) (siegSteinbergRoot q a b).simil).transpose =
      iharaSieg q (spinorT1 (siegSteinbergRoot q a b))
        (spinorT2 (siegSteinbergRoot q a b)) (siegSteinbergRoot q a b).simil ∧
      ¬ Function.Surjective (iharaSieg q (spinorT1 (siegSteinbergRoot q a b))
        (spinorT2 (siegSteinbergRoot q a b)) (siegSteinbergRoot q a b).simil).mulVec := by
  obtain ⟨hdet, _, _⟩ := iharaSieg_kernel_of_steinberg q a b
  refine ⟨?_, not_surjective_mulVec_of_det_zero hdet⟩
  ext i j
  fin_cases i
  · fin_cases j
    · rfl
    · rfl
  · fin_cases j
    · rfl
    · rfl

/-- Modulo-`l` prime coprimality guarantee: for `[Fact l.Prime]` and `Nat.Coprime q l`, the
residue `(q : ZMod l)` is a nonzero unit. -/
theorem zmod_prime_q_unit_of_coprime {q l : ℕ} [Fact l.Prime] (hcop : Nat.Coprime q l) :
    IsUnit (q : ZMod l) ∧ (q : ZMod l) ≠ 0 := by
  have hu : IsUnit (q : ZMod l) := (ZMod.isUnit_iff_coprime q l).mpr hcop
  exact ⟨hu, hu.ne_zero⟩

/-! ### 5. Definite Inner-Form Congruence Lattice, Non-Eisenstein Localization, & Level Raising -/

/-- Integral old/new Hecke congruence lattice on a definite inner form of $\mathrm{GSp}_4$. -/
structure DefiniteLattice (nOld nNew : ℕ) (ι : Type*) where
  /-- Integral oldform degeneracy/Petersson Gram matrix on `ℤ^{nOld}`. -/
  oldGram : Matrix (Fin nOld) (Fin nOld) ℤ
  /-- Integral congruence projection/coupling matrix from `ℤ^{nOld}` to `ℤ^{nNew}`. -/
  congMap : Matrix (Fin nNew) (Fin nOld) ℤ
  /-- Away-from-`q` integral Hecke operators on the oldform lattice `ℤ^{nOld}`. -/
  heckeOld : ι → Matrix (Fin nOld) (Fin nOld) ℤ
  /-- Away-from-`q` integral Hecke operators on the newform lattice `ℤ^{nNew}`. -/
  heckeNew : ι → Matrix (Fin nNew) (Fin nNew) ℤ

/-- Extensionality for `DefiniteLattice`. -/
@[scoped ext]
theorem DefiniteLattice.ext {nOld nNew : ℕ} {ι : Type*}
    {L₁ L₂ : DefiniteLattice nOld nNew ι}
    (hg : L₁.oldGram = L₂.oldGram) (hc : L₁.congMap = L₂.congMap)
    (ho : L₁.heckeOld = L₂.heckeOld) (hn : L₁.heckeNew = L₂.heckeNew) : L₁ = L₂ := by
  cases L₁
  cases L₂
  simp only [mk.injEq]
  exact ⟨hg, hc, ho, hn⟩

/-- Equivariance of the congruence coupling `congMap` for all away-from-`q` Hecke operators. -/
def IsHeckeCompat {nOld nNew : ℕ} {ι : Type*} (L : DefiniteLattice nOld nNew ι) : Prop :=
  ∀ t : ι, L.congMap * L.heckeOld t = L.heckeNew t * L.congMap

/-- Primitivity of the integral lattice embedding `(oldGram, congMap)` modulo `l`. -/
def IsPrimLattice {nOld nNew : ℕ} {ι : Type*} (l : ℕ)
    (L : DefiniteLattice nOld nNew ι) : Prop :=
  ∀ v : Fin nOld → ZMod l,
    (L.oldGram.map (Int.castRingHom (ZMod l))).mulVec v = 0 →
    (L.congMap.map (Int.castRingHom (ZMod l))).mulVec v = 0 →
    v = 0

/-- Simultaneous nonzero modulo-`l` Hecke eigenvector predicate for `H`. -/
def IsModEigenvec {n : ℕ} {ι : Type*} (l : ℕ) (H : ι → Matrix (Fin n) (Fin n) ℤ)
    (eig : ι → ZMod l) (w : Fin n → ZMod l) : Prop :=
  w ≠ 0 ∧ ∀ t : ι, ((H t).map (Int.castRingHom (ZMod l))).mulVec w = eig t • w

/-- Non-Eisenstein residual Hecke separation: `∃ t₀, eig t₀ ≠ eisEig t₀`. -/
def IsNonEisenstein {ι : Type*} {l : ℕ} (eig eisEig : ι → ZMod l) : Prop :=
  ∃ t₀ : ι, eig t₀ ≠ eisEig t₀

/-- Localization away from Eisenstein/CAP summands over `ZMod l` (`[Fact l.Prime]`). -/
theorem eq_zero_of_isNonEisenstein {m : ℕ} {ι : Type*} {l : ℕ} [Fact l.Prime]
    {eig eisEig : ι → ZMod l} (hneis : IsNonEisenstein eig eisEig)
    {wEis : Fin m → ZMod l} (heq : ∀ t : ι, eig t • wEis = eisEig t • wEis) :
    wEis = 0 := by
  rcases hneis with ⟨t₀, ht₀⟩
  have hdiff : (eig t₀ - eisEig t₀) • wEis = 0 := by rw [sub_smul, heq t₀, sub_self]
  exact (smul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr ht₀)

/-- Ribet-Sorensen modulo-`l` congruence transfer from an `oldGram`-annihilated oldform modulo-`l`
eigenvector `vOld` to a nonzero modulo-`l` $q$-new Hecke eigenvector `congMap(vOld) mod l`. -/
theorem exists_new_mod_eigenvec {nOld nNew : ℕ} {ι : Type*} {l : ℕ}
    {L : DefiniteLattice nOld nNew ι} {eig : ι → ZMod l} {vOld : Fin nOld → ZMod l}
    (hcomp : IsHeckeCompat L) (hprim : IsPrimLattice l L)
    (heig : IsModEigenvec l L.heckeOld eig vOld)
    (hker : (L.oldGram.map (Int.castRingHom (ZMod l))).mulVec vOld = 0) :
    IsModEigenvec l L.heckeNew eig
      ((L.congMap.map (Int.castRingHom (ZMod l))).mulVec vOld) := by
  rcases heig with ⟨hv_ne, hv_hecke⟩
  let φ : ℤ →+* ZMod l := Int.castRingHom (ZMod l)
  refine ⟨fun hw0 => hv_ne (hprim vOld hker hw0), fun t => ?_⟩
  have hmap : (L.heckeNew t).map φ * L.congMap.map φ =
      L.congMap.map φ * (L.heckeOld t).map φ := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, hcomp t]
  calc
    ((L.heckeNew t).map φ).mulVec ((L.congMap.map φ).mulVec vOld)
      = (((L.heckeNew t).map φ) * (L.congMap.map φ)).mulVec vOld := by rw [Matrix.mulVec_mulVec]
    _ = ((L.congMap.map φ) * ((L.heckeOld t).map φ)).mulVec vOld := by rw [hmap]
    _ = (L.congMap.map φ).mulVec (((L.heckeOld t).map φ).mulVec vOld) := by
        rw [← Matrix.mulVec_mulVec]
    _ = (L.congMap.map φ).mulVec (eig t • vOld) := by rw [hv_hecke t]
    _ = eig t • (L.congMap.map φ).mulVec vOld := Matrix.mulVec_smul _ _ _

/-- Deligne-Serre simultaneous eigenform lifting over `ZMod l` (`[Fact l.Prime]`) via an
invertible diagonalizing change-of-basis matrix `Q` (`IsUnit Q.det`). -/
theorem exists_eigenform_of_mod_eigenvec {nNew : ℕ} {ι : Type*} {l : ℕ}
    [Fact l.Prime] {H : ι → Matrix (Fin nNew) (Fin nNew) ℤ}
    {eig : ι → ZMod l} {w : Fin nNew → ZMod l}
    {Q : Matrix (Fin nNew) (Fin nNew) (ZMod l)} {newEig : Fin nNew → ι → ZMod l}
    (hw : IsModEigenvec l H eig w) (hQ : IsUnit Q.det)
    (hdiag : ∀ t : ι,
      Q * (H t).map (Int.castRingHom (ZMod l)) = Matrix.diagonal (fun j => newEig j t) * Q) :
    ∃ j₀ : Fin nNew, ∀ t : ι, newEig j₀ t = eig t := by
  rcases hw with ⟨hw_ne, hw_hecke⟩
  let u : Fin nNew → ZMod l := Q.mulVec w
  have hu_ne : u ≠ 0 := by
    intro hu0
    change Q.mulVec w = 0 at hu0
    apply hw_ne
    calc
      w = (Q⁻¹ * Q).mulVec w := by rw [Matrix.nonsing_inv_mul Q hQ, Matrix.one_mulVec]
      _ = Q⁻¹.mulVec (Q.mulVec w) := by rw [← Matrix.mulVec_mulVec]
      _ = Q⁻¹.mulVec 0 := by rw [hu0]
      _ = 0 := Matrix.mulVec_zero Q⁻¹
  have hex : ∃ j₀ : Fin nNew, u j₀ ≠ 0 := by
    by_contra hall
    apply hu_ne
    ext j
    by_contra hj
    exact hall ⟨j, hj⟩
  rcases hex with ⟨j₀, huj₀⟩
  refine ⟨j₀, fun t => ?_⟩
  have hvec : (Matrix.diagonal (fun j => newEig j t)).mulVec u = eig t • u := by
    calc
      (Matrix.diagonal (fun j => newEig j t)).mulVec (Q.mulVec w)
        = (Matrix.diagonal (fun j => newEig j t) * Q).mulVec w := by rw [Matrix.mulVec_mulVec]
      _ = (Q * (H t).map (Int.castRingHom (ZMod l))).mulVec w := by rw [← hdiag t]
      _ = Q.mulVec (((H t).map (Int.castRingHom (ZMod l))).mulVec w) := by
          rw [← Matrix.mulVec_mulVec]
      _ = Q.mulVec (eig t • w) := by rw [hw_hecke t]
      _ = eig t • Q.mulVec w := Matrix.mulVec_smul Q (eig t) w
  have hj₀ := congrFun hvec j₀
  rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hj₀
  exact mul_right_cancel₀ huj₀ hj₀

/-- **Sorensen's Mod-`l` Level-Raising Congruence Criterion (Paramodular/Paired Steinberg Locus)**:
under `2 ≤ q`, `Nat.Coprime q l`, `[Fact l.Prime]`, `IsNonEisenstein eig eisEig`, and the paired
Steinberg relation `s.α₁ = (q : ZMod l) * s.β₁` on `DefiniteLattice 2 nNew ι`, `oldGram mod l`
fails to be surjective and there exists a non-Eisenstein $q$-new eigenform `j₀` matching `eig`. -/
theorem sorensen_level_raising_congruence {nNew : ℕ} {ι : Type*} {q l : ℕ} [Fact l.Prime]
    (hq : 2 ≤ q) (hcop : Nat.Coprime q l)
    {eig eisEig : ι → ZMod l} (hneis : IsNonEisenstein eig eisEig)
    {s : SpinorRoot (ZMod l)} (hs : IsSympPaired s) (hpair : s.α₁ = (q : ZMod l) * s.β₁)
    {L : DefiniteLattice 2 nNew ι} (hcomp : IsHeckeCompat L) (hprim : IsPrimLattice l L)
    (hgram : L.oldGram.map (Int.castRingHom (ZMod l)) = iharaPar q (s.α₁ + s.β₁) s.simil)
    (hold : ∀ t : ι,
      ((L.heckeOld t).map (Int.castRingHom (ZMod l))).mulVec ![-s.β₁, 1] = eig t • ![-s.β₁, 1])
    {Q : Matrix (Fin nNew) (Fin nNew) (ZMod l)} {newEig : Fin nNew → ι → ZMod l}
    (hQ : IsUnit Q.det)
    (hdiag : ∀ t : ι,
      Q * (L.heckeNew t).map (Int.castRingHom (ZMod l)) =
        Matrix.diagonal (fun j => newEig j t) * Q) :
    (q : ZMod l) ≠ 0 ∧
      ¬ Function.Surjective (L.oldGram.map (Int.castRingHom (ZMod l))).mulVec ∧
      levelRaiseDisc q (spinorVec s) = 0 ∧
      ∃ j₀ : Fin nNew, (∀ t : ι, newEig j₀ t = eig t) ∧ IsNonEisenstein (newEig j₀) eisEig := by
  have hqunit := zmod_prime_q_unit_of_coprime (l := l) hcop
  have hdisc : levelRaiseDisc q (spinorVec s) = 0 := by
    rw [← hasSteinbergRatio_iff_disc_eq_zero]
    exact ⟨0, 2, by decide, hpair⟩
  have hnsurj : ¬ Function.Surjective (L.oldGram.map (Int.castRingHom (ZMod l))).mulVec := by
    rw [hgram]
    exact (not_surjective_iharaPar_of_steinberg hs hpair).1
  obtain ⟨_, hker_ihara, hv_ne⟩ := iharaPar_kernel_of_steinberg hs hpair
  have hker : (L.oldGram.map (Int.castRingHom (ZMod l))).mulVec ![-s.β₁, 1] = 0 := by
    rw [hgram]
    exact hker_ihara
  have heig_old : IsModEigenvec l L.heckeOld eig ![-s.β₁, 1] := ⟨hv_ne, hold⟩
  have hnew_vec := exists_new_mod_eigenvec hcomp hprim heig_old hker
  obtain ⟨j₀, hj₀⟩ := exists_eigenform_of_mod_eigenvec hnew_vec hQ hdiag
  have hneis_j : IsNonEisenstein (newEig j₀) eisEig := by
    rcases hneis with ⟨t₀, ht₀⟩
    refine ⟨t₀, ?_⟩
    rw [hj₀ t₀]
    exact ht₀
  have _ := hq
  exact ⟨hqunit.2, hnsurj, hdisc, j₀, hj₀, hneis_j⟩

/-- **Sorensen's Mod-`l` Level-Raising Congruence Criterion (Siegel Steinberg Locus)**:
for `s = siegSteinbergRoot q a b` over `ZMod l` (`[Fact l.Prime]`, `2 ≤ q`, `Nat.Coprime q l`),
`oldGram mod l` fails to be surjective and a single $q$-new eigenform `j₀` matches `eig`. -/
theorem sorensen_siegel_level_raising {nNew : ℕ} {ι : Type*} {q l : ℕ} [Fact l.Prime]
    (hq : 2 ≤ q) (hcop : Nat.Coprime q l) (a b : ZMod l)
    {L : DefiniteLattice 2 nNew ι} (hcomp : IsHeckeCompat L) (hprim : IsPrimLattice l L)
    (hgram : L.oldGram.map (Int.castRingHom (ZMod l)) =
      iharaSieg q (spinorT1 (siegSteinbergRoot q a b))
        (spinorT2 (siegSteinbergRoot q a b)) (siegSteinbergRoot q a b).simil)
    {eig : ι → ZMod l}
    (hold : ∀ t : ι,
      ((L.heckeOld t).map (Int.castRingHom (ZMod l))).mulVec ![-(q : ZMod l) * (a + b), 1] =
        eig t • ![-(q : ZMod l) * (a + b), 1])
    {Q : Matrix (Fin nNew) (Fin nNew) (ZMod l)} {newEig : Fin nNew → ι → ZMod l}
    (hQ : IsUnit Q.det)
    (hdiag : ∀ t : ι,
      Q * (L.heckeNew t).map (Int.castRingHom (ZMod l)) =
        Matrix.diagonal (fun j => newEig j t) * Q) :
    2 ≤ q ∧ (q : ZMod l) ≠ 0 ∧
      ¬ Function.Surjective (L.oldGram.map (Int.castRingHom (ZMod l))).mulVec ∧
      ∃ j₀ : Fin nNew, ∀ t : ι, newEig j₀ t = eig t := by
  have hqunit := zmod_prime_q_unit_of_coprime (l := l) hcop
  have hnsurj : ¬ Function.Surjective (L.oldGram.map (Int.castRingHom (ZMod l))).mulVec := by
    rw [hgram]
    exact (not_surjective_iharaSieg_of_steinberg q a b).2
  obtain ⟨_, hker_sieg, hv_ne⟩ := iharaSieg_kernel_of_steinberg q a b
  have hker : (L.oldGram.map (Int.castRingHom (ZMod l))).mulVec
      ![-(q : ZMod l) * (a + b), 1] = 0 := by
    rw [hgram]
    exact hker_sieg
  have heig_old : IsModEigenvec l L.heckeOld eig ![-(q : ZMod l) * (a + b), 1] := ⟨hv_ne, hold⟩
  have hnew_vec := exists_new_mod_eigenvec hcomp hprim heig_old hker
  exact ⟨hq, hqunit.2, hnsurj, exists_eigenform_of_mod_eigenvec hnew_vec hQ hdiag⟩

/-! ### Ground `DefiniteLattice` producers over `Fin 2` at `l = 5` and `l = 7` -/

/-- Closed ground `DefiniteLattice 2 2 (Fin 2)` producer at `l = 5` (`oldGram.det = 5`). -/
def definiteEx5 : DefiniteLattice 2 2 (Fin 2) where
  oldGram := Matrix.of ![![3, 2], ![2, 3]]
  congMap := Matrix.of ![![1, 2], ![2, 4]]
  heckeOld := fun i =>
    match i with
    | 0 => Matrix.of ![![2, 2], ![1, 3]]
    | 1 => Matrix.of ![![3, 4], ![2, 5]]
  heckeNew := fun i =>
    match i with
    | 0 => Matrix.of ![![2, 1], ![2, 3]]
    | 1 => Matrix.of ![![3, 2], ![4, 5]]

/-- Closed ground `DefiniteLattice 2 2 (Fin 2)` producer at `l = 7` (`oldGram.det = 7`). -/
def definiteEx7 : DefiniteLattice 2 2 (Fin 2) where
  oldGram := Matrix.of ![![4, 3], ![3, 4]]
  congMap := Matrix.of ![![1, 2], ![2, 4]]
  heckeOld := fun i =>
    match i with
    | 0 => Matrix.of ![![3, 2], ![1, 4]]
    | 1 => Matrix.of ![![5, 4], ![2, 7]]
  heckeNew := fun i =>
    match i with
    | 0 => Matrix.of ![![3, 1], ![2, 4]]
    | 1 => Matrix.of ![![5, 2], ![4, 7]]

/-- Ground verification that `definiteEx5` satisfies `IsHeckeCompat`, `IsPrimLattice 5`, and
`IsNonEisenstein` with distinct Hecke operators at `0` and `1`. -/
theorem definiteEx5_props :
    IsHeckeCompat definiteEx5 ∧ IsPrimLattice 5 definiteEx5 ∧
      IsNonEisenstein (![4, 2] : Fin 2 → ZMod 5) ![3, 2] ∧
      definiteEx5.heckeOld 0 ≠ definiteEx5.heckeOld 1 := by
  have hcomp : IsHeckeCompat definiteEx5 := by
    unfold IsHeckeCompat
    decide
  refine ⟨hcomp, ?_, ⟨0, by decide⟩, fun h => absurd (congrFun (congrFun h 0) 0) (by decide)⟩
  intro v hg hc
  have hg0 : 3 * v 0 + 2 * v 1 = 0 := by
    simpa [definiteEx5, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hg 0
  have hc0 : v 0 + 2 * v 1 = 0 := by
    simpa [definiteEx5, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hc 0
  have hv0 : (2 : ZMod 5) * v 0 = 0 := by linear_combination hg0 - hc0
  have h6 : (6 : ZMod 5) = 1 := by decide
  have cancel2 (x : ZMod 5) (hx : (2 : ZMod 5) * x = 0) : x = 0 := by
    calc
      x = 1 * x := (one_mul _).symm
      _ = (6 : ZMod 5) * x := by rw [h6]
      _ = 3 * ((2 : ZMod 5) * x) := by ring
      _ = 0 := by rw [hx, mul_zero]
  have hv0_z : v 0 = 0 := cancel2 (v 0) hv0
  have hv1_z : v 1 = 0 := cancel2 (v 1) (by simpa [hv0_z] using hc0)
  ext i
  fin_cases i
  · exact hv0_z
  · exact hv1_z

/-- Ground verification that `definiteEx5` transfers `![1, 1]` to the nonzero modulo-5 $q$-new
eigenvector `![3, 1]` with Hecke eigenvalues `(4, 2)` and Gram determinant `5`. -/
theorem definiteEx5_new_eigenvec :
    IsModEigenvec 5 definiteEx5.heckeNew ![4, 2]
      ((definiteEx5.congMap.map (Int.castRingHom (ZMod 5))).mulVec ![1, 1]) ∧
      (definiteEx5.congMap.map (Int.castRingHom (ZMod 5))).mulVec ![1, 1] = ![3, 1] ∧
      definiteEx5.oldGram.det = 5 := by
  obtain ⟨hcomp, hprim, _, _⟩ := definiteEx5_props
  have hold : IsModEigenvec 5 definiteEx5.heckeOld ![4, 2] ![1, 1] := ⟨by decide, by decide⟩
  have hker : (definiteEx5.oldGram.map (Int.castRingHom (ZMod 5))).mulVec ![1, 1] = 0 := by decide
  have hdet : definiteEx5.oldGram.det = 5 := by
    rw [Matrix.det_fin_two]
    decide
  exact ⟨exists_new_mod_eigenvec hcomp hprim hold hker, by decide, hdet⟩

/-- Ground verification that `definiteEx7` satisfies `IsHeckeCompat`, `IsPrimLattice 7`, and
transfers `![1, 1]` to a genuine modulo-7 $q$-new Hecke eigenvector. -/
theorem definiteEx7_props :
    IsHeckeCompat definiteEx7 ∧ IsPrimLattice 7 definiteEx7 ∧
      IsModEigenvec 7 definiteEx7.heckeNew ![5, 2]
        ((definiteEx7.congMap.map (Int.castRingHom (ZMod 7))).mulVec ![1, 1]) ∧
      definiteEx7.heckeNew 0 ≠ definiteEx7.heckeNew 1 := by
  have hcomp : IsHeckeCompat definiteEx7 := by
    unfold IsHeckeCompat
    decide
  have hprim : IsPrimLattice 7 definiteEx7 := by
    intro v hg hc
    have hg0 : 4 * v 0 + 3 * v 1 = 0 := by
      simpa [definiteEx7, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hg 0
    have hc0 : v 0 + 2 * v 1 = 0 := by
      simpa [definiteEx7, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hc 0
    have hv1 : (2 : ZMod 7) * v 1 = 0 := by
      have hsub : (-5 : ZMod 7) * v 1 = 0 := by linear_combination hg0 - 4 * hc0
      have h25 : (-5 : ZMod 7) = 2 := by decide
      rw [h25] at hsub
      exact hsub
    have hv1_z : v 1 = 0 := by
      have h8 : (8 : ZMod 7) = 1 := by decide
      calc
        v 1 = 1 * v 1 := (one_mul _).symm
        _ = (8 : ZMod 7) * v 1 := by rw [h8]
        _ = 4 * ((2 : ZMod 7) * v 1) := by ring
        _ = 0 := by rw [hv1, mul_zero]
    have hv0_z : v 0 = 0 := by simpa [hv1_z] using hc0
    ext i
    fin_cases i
    · exact hv0_z
    · exact hv1_z
  have hold : IsModEigenvec 7 definiteEx7.heckeOld ![5, 2] ![1, 1] := ⟨by decide, by decide⟩
  have hker : (definiteEx7.oldGram.map (Int.castRingHom (ZMod 7))).mulVec ![1, 1] = 0 := by decide
  have hne : definiteEx7.heckeNew 0 ≠ definiteEx7.heckeNew 1 := fun h =>
    absurd (congrFun (congrFun h 0) 0) (by decide)
  exact ⟨hcomp, hprim, exists_new_mod_eigenvec hcomp hprim hold hker, hne⟩

/-! ### 6. Sharpness Counterexamples -/

/-- General converse obstruction: whenever `levelRaiseDisc P.qNat lam ≠ 0` over an integral
domain, no nilpotent monodromy operator `P.monod` can satisfy `IsSteinbergMonod P` with
`P.frob = Matrix.diagonal lam`. -/
theorem no_steinberg_of_disc_ne_zero {K : Type*} [CommRing K] [IsDomain K]
    {P : SteinbergPair K} {lam : Fin 4 → K}
    (hdisc : levelRaiseDisc P.qNat lam ≠ 0) (hf : P.frob = Matrix.diagonal lam) :
    ¬ IsSteinbergMonod P :=
  fun hP => hdisc (levelRaiseDisc_eq_zero_of_monod hP hf)

/-- Closed sharpness tuple `![1, 1, 4, 4]` in `ZMod 5` avoiding `q = 2 mod 5`. -/
def nonRatioDiagEx5 : Fin 4 → ZMod 5 :=
  ![1, 1, 4, 4]

/-- Ground evaluation of `levelRaiseDisc 2 nonRatioDiagEx5 = 1` over `ZMod 5`. -/
theorem nonRatioDiagEx5_disc :
    levelRaiseDisc 2 nonRatioDiagEx5 = 1 ∧ nonRatioDiagEx5 2 = 4 :=
  ⟨by decide, rfl⟩

/-- Sharpness counterexample 1: for `nonRatioDiagEx5` at `q = 2` in `ZMod 5`, every `4 × 4`
matrix `N` fails `IsSteinbergMonod ⟨Matrix.diagonal nonRatioDiagEx5, N, 2⟩`. -/
theorem no_steinberg_ex5_disc_ne_zero :
    levelRaiseDisc 2 nonRatioDiagEx5 ≠ 0 ∧
      ∀ N : Matrix (Fin 4) (Fin 4) (ZMod 5),
        ¬ IsSteinbergMonod ⟨Matrix.diagonal nonRatioDiagEx5, N, 2⟩ := by
  have hne : levelRaiseDisc 2 nonRatioDiagEx5 ≠ 0 := by
    rw [nonRatioDiagEx5_disc.1]
    decide
  refine ⟨hne, fun N => ?_⟩
  have h5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact @no_steinberg_of_disc_ne_zero (ZMod 5) _ (@Field.isDomain (ZMod 5) (@ZMod.instField 5 h5))
    ⟨Matrix.diagonal nonRatioDiagEx5, N, 2⟩ nonRatioDiagEx5 hne rfl

/-- Sharpness counterexample 2a: away from the Steinberg congruence (`q = 2, t = 1, μ = 1` over
`ZMod 5`), `iharaPar 2 1 1` has unit determinant `2 ≠ 0` and trivial modulo-5 kernel. -/
theorem iharaPar_sharp_ex5 :
    (iharaPar 2 (1 : ZMod 5) 1).det = 2 ∧
      IsUnit (iharaPar 2 (1 : ZMod 5) 1).det ∧
      ∀ v : Fin 2 → ZMod 5, (iharaPar 2 (1 : ZMod 5) 1).mulVec v = 0 → v = 0 := by
  have hd : (iharaPar 2 (1 : ZMod 5) 1).det = 2 := by
    rw [det_iharaPar]
    decide
  have hu : IsUnit (iharaPar 2 (1 : ZMod 5) 1).det := by
    rw [hd]
    exact ⟨Units.mkOfMulEqOne 2 3 (by decide), rfl⟩
  refine ⟨hd, hu, fun v hv => ?_⟩
  calc
    v = ((iharaPar 2 (1 : ZMod 5) 1)⁻¹ * iharaPar 2 (1 : ZMod 5) 1).mulVec v := by
      rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
    _ = (iharaPar 2 (1 : ZMod 5) 1)⁻¹.mulVec ((iharaPar 2 (1 : ZMod 5) 1).mulVec v) := by
      rw [← Matrix.mulVec_mulVec]
    _ = (iharaPar 2 (1 : ZMod 5) 1)⁻¹.mulVec 0 := by rw [hv]
    _ = 0 := Matrix.mulVec_zero _

/-- Closed sharpness root tuple over `ZMod 5` at the non-coprime prime `q = 5`. -/
def ramifiedRootEx5 : SpinorRoot (ZMod 5) :=
  ⟨0, 2, 1, 0, 0⟩

/-- Sharpness counterexample 2b (necessity of `Nat.Coprime q l`): at `q = 5` and `l = 5`
(`Nat.gcd 5 5 = 5 ≠ 1`), `ramifiedRootEx5` satisfies `IsSympPaired` and `HasSteinbergRatio 5`,
yet `(5 : ZMod 5) = 0` forces `(spinorDiag ramifiedRootEx5).det = 0`. -/
theorem ramifiedRootEx5_degenerate :
    Nat.gcd 5 5 = 5 ∧ IsSympPaired ramifiedRootEx5 ∧
      HasSteinbergRatio 5 (spinorVec ramifiedRootEx5) ∧
      (spinorDiag ramifiedRootEx5).det = 0 := by
  refine ⟨by decide, ⟨by decide, by decide⟩, ⟨0, 2, by decide, by decide⟩, ?_⟩
  rw [det_spinorDiag]
  decide

end SpinorSatake

end NumberTheory.GaloisDeformation.SorensenRaiseGp4
