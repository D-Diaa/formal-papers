/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Klingen-Parabolic Eisenstein Constant Terms, Iwasawa Specialization, and Congruence Ideals

This module develops the skew-Hermitian $\mathrm{GU}(2, 2)$ matrix geometry, ordinary Hecke
$p$-stabilization, two-variable cyclotomic--anticyclotomic Iwasawa specialization homomorphisms,
Siegel boundary constant-term divisibility, Eisenstein congruence ideal containment, and reducible
Galois cocycle lattice divisibility underlying the Klingen-parabolic Eisenstein method of
Christopher Skinner and Eric Urban (Chapter 6 and Theorem 12.10) at primes $p \ge 5$:

1. **Skew-Hermitian $\mathrm{GU}(2, 2)$ Matrix Geometry and Siegel/Klingen Parabolic Subgroups**.
2. **Ordinary $p$-Stabilization and Two-Variable Cyclotomic--Anticyclotomic Iwasawa Algebra**.
3. **Klingen Eisenstein Constant-Term Divisibility, Congruence Ideal, and Galois Lattice**.
4. **Closed Ground Realizations and Hypothesis-Sharpness Counterexamples**.
-/

@[expose] public section

namespace PaperLib.NumberTheory.EulerSystems.KlingenEisResidue

open Matrix Polynomial

/-! ### 1. Skew-Hermitian `GU(2, 2)` Matrix Geometry and Siegel/Klingen Parabolic Subgroups -/

private theorem vec2_0 {α : Type*} (a b : α) : ![a, b] 0 = a := rfl
private theorem vec2_1 {α : Type*} (a b : α) : ![a, b] 1 = b := rfl
private theorem vec4_0 {α : Type*} (a b c d : α) : ![a, b, c, d] 0 = a := rfl
private theorem vec4_1 {α : Type*} (a b c d : α) : ![a, b, c, d] 1 = b := rfl
private theorem vec4_2 {α : Type*} (a b c d : α) : ![a, b, c, d] 2 = c := rfl
private theorem vec4_3 {α : Type*} (a b c d : α) : ![a, b, c, d] 3 = d := rfl

private theorem mat2_ext {R : Type*} {M N : Matrix (Fin 2) (Fin 2) R}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) : M = N := by
  ext i j
  fin_cases i
  · fin_cases j
    exacts [h00, h01]
  · fin_cases j
    exacts [h10, h11]

private theorem mat4_ext {R : Type*} {M N : Matrix (Fin 4) (Fin 4) R}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1) (h02 : M 0 2 = N 0 2) (h03 : M 0 3 = N 0 3)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) (h12 : M 1 2 = N 1 2) (h13 : M 1 3 = N 1 3)
    (h20 : M 2 0 = N 2 0) (h21 : M 2 1 = N 2 1) (h22 : M 2 2 = N 2 2) (h23 : M 2 3 = N 2 3)
    (h30 : M 3 0 = N 3 0) (h31 : M 3 1 = N 3 1) (h32 : M 3 2 = N 3 2) (h33 : M 3 3 = N 3 3) :
    M = N := by
  ext i j
  fin_cases i
  · fin_cases j
    exacts [h00, h01, h02, h03]
  · fin_cases j
    exacts [h10, h11, h12, h13]
  · fin_cases j
    exacts [h20, h21, h22, h23]
  · fin_cases j
    exacts [h30, h31, h32, h33]

private theorem one2_eq (R : Type*) [CommRing R] :
    (1 : Matrix (Fin 2) (Fin 2) R) = Matrix.of ![![1, 0], ![0, 1]] := by
  refine mat2_ext ?_ ?_ ?_ ?_
  all_goals simp

private theorem one4_eq (R : Type*) [CommRing R] :
    (1 : Matrix (Fin 4) (Fin 4) R) =
      Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] := by
  refine mat4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp

private theorem fin4_succAbove_eval :
    Fin.succAbove (0 : Fin 4) 0 = 1 ∧ Fin.succAbove (0 : Fin 4) 1 = 2 ∧
      Fin.succAbove (0 : Fin 4) 2 = 3 ∧ Fin.succAbove (1 : Fin 4) 0 = 0 ∧
      Fin.succAbove (1 : Fin 4) 1 = 2 ∧ Fin.succAbove (1 : Fin 4) 2 = 3 ∧
      Fin.succAbove (2 : Fin 4) 0 = 0 ∧ Fin.succAbove (2 : Fin 4) 1 = 1 ∧
      Fin.succAbove (2 : Fin 4) 2 = 3 ∧ Fin.succAbove (3 : Fin 4) 0 = 0 ∧
      Fin.succAbove (3 : Fin 4) 1 = 1 ∧ Fin.succAbove (3 : Fin 4) 2 = 2 := by
  decide

private theorem det4_formula {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
          M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) + M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
          M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) + M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
          M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) + M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
          M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) + M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Matrix.det_fin_three]
  rcases fin4_succAbove_eval with ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32⟩
  have hs2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [hs2, h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32,
    Fin.val_zero, Fin.val_one, Fin.val_two, hv3, pow_zero, pow_one]
  ring

/-- The standard `2 × 2` split skew-Hermitian pairing matrix `J_{1,1} = [[0, 1], [-1, 0]]`. -/
def j11Matrix (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![0, 1], ![-1, 0]]

/-- The standard `4 × 4` split skew-Hermitian pairing matrix `J_{2,2} = [[0, I₂], [-I₂, 0]]`. -/
def j22Matrix (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![-1, 0, 0, 0], ![0, -1, 0, 0]]

/-- Conjugate-transpose `g^* = (g.map σ)^T` of a matrix with respect to `σ : R →+* R`. -/
def conjTransposeMap {m n R : Type*} [CommRing R] (σ : R →+* R)
    (g : Matrix m n R) : Matrix n m R :=
  (g.map σ).transpose

/-- Entrywise evaluation of `conjTransposeMap σ g`. -/
@[scoped simp]
theorem conjTransposeMap_apply {m n R : Type*} [CommRing R] (σ : R →+* R)
    (g : Matrix m n R) (i : n) (j : m) : conjTransposeMap σ g i j = σ (g j i) :=
  rfl

/-- `conjTransposeMap σ` preserves the identity matrix. -/
@[scoped simp]
theorem conjTransposeMap_one {n R : Type*} [DecidableEq n] [CommRing R] (σ : R →+* R) :
    conjTransposeMap σ (1 : Matrix n n R) = 1 := by
  ext i j
  by_cases h : j = i
  · subst h
    simp [conjTransposeMap]
  · have hij : i ≠ j := fun h' => h h'.symm
    simp [conjTransposeMap, h, hij]

/-- `conjTransposeMap σ` reverses matrix multiplication over any commutative ring. -/
theorem conjTransposeMap_mul {l m n R : Type*} [Fintype m] [CommRing R] (σ : R →+* R)
    (A : Matrix l m R) (B : Matrix m n R) :
    conjTransposeMap σ (A * B) = conjTransposeMap σ B * conjTransposeMap σ A := by
  ext i j
  simp only [conjTransposeMap_apply, Matrix.mul_apply, map_sum, map_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Involutive property `(g^*)^* = g` when `σ` is an involution on `R`. -/
theorem conjTransposeMap_involutive {m n R : Type*} [CommRing R] (σ : R →+* R)
    (hσ : ∀ x : R, σ (σ x) = x) (g : Matrix m n R) :
    conjTransposeMap σ (conjTransposeMap σ g) = g := by
  ext i j
  exact hσ (g i j)

/-- Determinant of `j11Matrix R` equals `1`. -/
@[scoped simp]
theorem det_j11Matrix (R : Type*) [CommRing R] : (j11Matrix R).det = 1 := by
  simp [j11Matrix, Matrix.det_fin_two]

/-- Square of `j11Matrix R` equals `-1`. -/
theorem j11Matrix_sq (R : Type*) [CommRing R] :
    j11Matrix R * j11Matrix R = -(1 : Matrix (Fin 2) (Fin 2) R) := by
  refine mat2_ext ?_ ?_ ?_ ?_
  all_goals simp [j11Matrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- Conjugate-transpose of `j22Matrix R` equals `-j22Matrix R` for every `σ : R →+* R`. -/
@[scoped simp]
theorem conjTransposeMap_j22Matrix {R : Type*} [CommRing R] (σ : R →+* R) :
    conjTransposeMap σ (j22Matrix R) = -j22Matrix R := by
  refine mat4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [j22Matrix, conjTransposeMap, vec4_2, vec4_3]

/-- Square identity `J_{2,2}^2 = -I_4` in `Matrix (Fin 4) (Fin 4) R`. -/
theorem j22Matrix_sq (R : Type*) [CommRing R] :
    j22Matrix R * j22Matrix R = -(1 : Matrix (Fin 4) (Fin 4) R) := by
  refine mat4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [j22Matrix, Matrix.mul_apply, Fin.sum_univ_four, vec4_2, vec4_3]

/-- Determinant of the `4 × 4` skew-Hermitian form `J_{2,2}` equals `1` and is a unit. -/
theorem det_j22Matrix (R : Type*) [CommRing R] :
    (j22Matrix R).det = 1 ∧ IsUnit (j22Matrix R).det := by
  have hdet : (j22Matrix R).det = 1 := by
    rw [det4_formula]
    simp [j22Matrix, vec4_2, vec4_3]
  exact ⟨hdet, hdet ▸ isUnit_one⟩

/-- Predicate that `h ∈ M_2(R)` preserves `J_{1,1}` with similitude multiplier `μ ∈ R`. -/
def PreservesGU11Similitude {R : Type*} [CommRing R] (σ : R →+* R)
    (h : Matrix (Fin 2) (Fin 2) R) (μ : R) : Prop :=
  conjTransposeMap σ h * j11Matrix R * h = μ • j11Matrix R

/-- Predicate that `g ∈ M_4(R)` preserves `J_{2,2}` with similitude multiplier `μ ∈ R`. -/
def PreservesGU22Similitude {R : Type*} [CommRing R] (σ : R →+* R)
    (g : Matrix (Fin 4) (Fin 4) R) (μ : R) : Prop :=
  conjTransposeMap σ g * j22Matrix R * g = μ • j22Matrix R

/-- Every `h ∈ M_2(R)` in the split case `σ = id` preserves `J_{1,1}` with similitude `h.det`. -/
theorem preservesGU11Similitude_id_det {R : Type*} [CommRing R] (h : Matrix (Fin 2) (Fin 2) R) :
    PreservesGU11Similitude (RingHom.id R) h h.det := by
  unfold PreservesGU11Similitude
  refine mat2_ext ?_ ?_ ?_ ?_
  all_goals
    simp only [j11Matrix, conjTransposeMap_apply, RingHom.id_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, vec2_0, vec2_1, Matrix.smul_apply, smul_eq_mul,
      Matrix.det_fin_two]
    ring

/-- The identity matrix preserves `J_{2,2}` with similitude factor `1`. -/
theorem preservesGU22Similitude_one {R : Type*} [CommRing R] (σ : R →+* R) :
    PreservesGU22Similitude σ 1 1 := by
  unfold PreservesGU22Similitude
  rw [conjTransposeMap_one, one_mul, mul_one, one_smul]

/-- The skew-Hermitian form `J_{2,2}` preserves `J_{2,2}` with similitude factor `1`. -/
theorem preservesGU22Similitude_j22Matrix {R : Type*} [CommRing R] (σ : R →+* R) :
    PreservesGU22Similitude σ (j22Matrix R) 1 := by
  unfold PreservesGU22Similitude
  rw [conjTransposeMap_j22Matrix, Matrix.neg_mul, Matrix.neg_mul, j22Matrix_sq]
  simp

/-- Multiplicativity of `GU(2, 2)` similitude preservation under matrix multiplication. -/
theorem preservesGU22Similitude_mul {R : Type*} [CommRing R] (σ : R →+* R)
    {g₁ g₂ : Matrix (Fin 4) (Fin 4) R} {μ₁ μ₂ : R}
    (h₁ : PreservesGU22Similitude σ g₁ μ₁) (h₂ : PreservesGU22Similitude σ g₂ μ₂) :
    PreservesGU22Similitude σ (g₁ * g₂) (μ₁ * μ₂) := by
  unfold PreservesGU22Similitude at h₁ h₂ ⊢
  calc
    conjTransposeMap σ (g₁ * g₂) * j22Matrix R * (g₁ * g₂)
        = conjTransposeMap σ g₂ * (conjTransposeMap σ g₁ * j22Matrix R * g₁) * g₂ := by
          rw [conjTransposeMap_mul]
          simp only [Matrix.mul_assoc]
    _ = conjTransposeMap σ g₂ * (μ₁ • j22Matrix R) * g₂ := by rw [h₁]
    _ = μ₁ • (conjTransposeMap σ g₂ * j22Matrix R * g₂) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = (μ₁ * μ₂) • j22Matrix R := by rw [h₂, smul_smul]

/-- Unit-inversion closure for invertible `g : (M_4(R))ˣ` and unit multiplier `μ : Rˣ`. -/
theorem preservesGU22Similitude_unit_inv {R : Type*} [CommRing R] (σ : R →+* R)
    (g : (Matrix (Fin 4) (Fin 4) R)ˣ) (μ : Rˣ)
    (hg : PreservesGU22Similitude σ g.val μ.val) :
    PreservesGU22Similitude σ g.inv μ.inv := by
  unfold PreservesGU22Similitude at hg ⊢
  have hleft : conjTransposeMap σ g.inv * conjTransposeMap σ g.val = 1 := by
    rw [← conjTransposeMap_mul, g.val_inv, conjTransposeMap_one]
  calc
    conjTransposeMap σ g.inv * j22Matrix R * g.inv
        = μ.inv • (conjTransposeMap σ g.inv * (μ.val • j22Matrix R) * g.inv) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, μ.inv_val, one_smul]
    _ = μ.inv • (conjTransposeMap σ g.inv *
          (conjTransposeMap σ g.val * j22Matrix R * g.val) * g.inv) := by rw [← hg]
    _ = μ.inv • ((conjTransposeMap σ g.inv * conjTransposeMap σ g.val) *
          j22Matrix R * (g.val * g.inv)) := by simp only [Matrix.mul_assoc]
    _ = μ.inv • j22Matrix R := by rw [hleft, g.val_inv, one_mul, mul_one]

/-- Uniqueness of the `GU(2, 2)` similitude multiplier over any commutative ring. -/
theorem similitude_multiplier_unique {R : Type*} [CommRing R] (σ : R →+* R)
    {g : Matrix (Fin 4) (Fin 4) R} {μ₁ μ₂ : R}
    (h₁ : PreservesGU22Similitude σ g μ₁) (h₂ : PreservesGU22Similitude σ g μ₂) :
    μ₁ = μ₂ := by
  have hmat : (μ₁ • j22Matrix R) 0 2 = (μ₂ • j22Matrix R) 0 2 := by rw [← h₁, ← h₂]
  simpa [j22Matrix, vec4_2] using hmat

/-- When `σ` is an involution on `R`, any `GU(2, 2)` similitude factor satisfies `σ μ = μ`. -/
theorem sigma_similitude_fixed {R : Type*} [CommRing R] (σ : R →+* R)
    (hσ : ∀ x : R, σ (σ x) = x) {g : Matrix (Fin 4) (Fin 4) R} {μ : R}
    (hg : PreservesGU22Similitude σ g μ) : σ μ = μ := by
  have hconj := congrArg (conjTransposeMap σ) hg
  have hlhs : conjTransposeMap σ (conjTransposeMap σ g * j22Matrix R * g) =
      -(conjTransposeMap σ g * j22Matrix R * g) := by
    rw [conjTransposeMap_mul, conjTransposeMap_mul, conjTransposeMap_involutive σ hσ,
      conjTransposeMap_j22Matrix]
    simp [Matrix.mul_assoc]
  have hrhs : conjTransposeMap σ (μ • j22Matrix R) = -(σ μ • j22Matrix R) := by
    refine mat4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp [conjTransposeMap, j22Matrix, vec4_2, vec4_3]
  rw [hlhs, hg, hrhs] at hconj
  have hsymm : μ = σ μ := by
    simpa [j22Matrix, vec4_2] using congr_fun (congr_fun hconj 0) 2
  exact hsymm.symm

/-- Determinant-multiplier relation `σ(det g) * det g = μ ^ 4` for `g ∈ GU(2, 2)`. -/
theorem det_mul_sigma_det_eq_similitude_pow_four {R : Type*} [CommRing R] (σ : R →+* R)
    {g : Matrix (Fin 4) (Fin 4) R} {μ : R} (hg : PreservesGU22Similitude σ g μ) :
    σ g.det * g.det = μ ^ 4 := by
  have hdet := congrArg Matrix.det hg
  have hmap : (conjTransposeMap σ g).det = σ g.det := by
    rw [conjTransposeMap, Matrix.det_transpose]
    exact (σ.map_det g).symm
  rw [Matrix.det_mul, Matrix.det_mul, hmap, (det_j22Matrix R).1, mul_one,
    Matrix.det_smul, Fintype.card_fin, (det_j22Matrix R).1, mul_one] at hdet
  exact hdet

/-- Predicate that `g ∈ M_4(R)` lies in the Siegel parabolic subgroup (vanishing lower-left
`2 × 2` block, stabilizing `span(e₀, e₁)`). -/
def IsSiegelParabolicMatrix {R : Type*} [CommRing R] (g : Matrix (Fin 4) (Fin 4) R) : Prop :=
  g 2 0 = 0 ∧ g 2 1 = 0 ∧ g 3 0 = 0 ∧ g 3 1 = 0

/-- Predicate that `g ∈ M_4(R)` stabilizes the isotropic line `R · e₀`. -/
def IsKlingenLineStabilizer {R : Type*} [CommRing R] (g : Matrix (Fin 4) (Fin 4) R) : Prop :=
  g 1 0 = 0 ∧ g 2 0 = 0 ∧ g 3 0 = 0

/-- Siegel Levi block-diagonal embedding `diag(A, μ (A⁻¹)^*) ∈ M_4(R)` for `A : (M_2(R))ˣ`. -/
def siegelLeviDiag {R : Type*} [CommRing R] (σ : R →+* R)
    (A : (Matrix (Fin 2) (Fin 2) R)ˣ) (μ : R) : Matrix (Fin 4) (Fin 4) R :=
  let D := conjTransposeMap σ A.inv
  Matrix.of
    ![![A.val 0 0, A.val 0 1, 0, 0],
      ![A.val 1 0, A.val 1 1, 0, 0],
      ![0, 0, μ * D 0 0, μ * D 0 1],
      ![0, 0, μ * D 1 0, μ * D 1 1]]

/-- Siegel unipotent upper-triangular embedding `[[I₂, S], [0, I₂]] ∈ M_4(R)`. -/
def siegelUnipotent {R : Type*} [CommRing R]
    (S : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![1, 0, S 0 0, S 0 1], ![0, 1, S 1 0, S 1 1], ![0, 0, 1, 0], ![0, 0, 0, 1]]

/-- Every `siegelLeviDiag` and `siegelUnipotent` matrix lies in `IsSiegelParabolicMatrix`. -/
theorem isSiegelParabolic_levi_and_unipotent {R : Type*} [CommRing R] (σ : R →+* R)
    (A : (Matrix (Fin 2) (Fin 2) R)ˣ) (μ : R) (S : Matrix (Fin 2) (Fin 2) R) :
    IsSiegelParabolicMatrix (siegelLeviDiag σ A μ) ∧
      IsSiegelParabolicMatrix (siegelUnipotent S) :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

/-- `siegelLeviDiag` maps `(1, 1)` to the `4 × 4` identity matrix. -/
@[scoped simp]
theorem siegelLeviDiag_one {R : Type*} [CommRing R] (σ : R →+* R) :
    siegelLeviDiag σ 1 1 = (1 : Matrix (Fin 4) (Fin 4) R) := by
  refine mat4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [siegelLeviDiag, conjTransposeMap, vec4_2, vec4_3]

/-- Multiplicativity and split determinant formula `det = μ ^ 2` of `siegelLeviDiag`. -/
theorem siegelLeviDiag_mul_and_det {R : Type*} [CommRing R] (σ : R →+* R)
    (A B : (Matrix (Fin 2) (Fin 2) R)ˣ) (μ₁ μ₂ : R) :
    siegelLeviDiag σ (A * B) (μ₁ * μ₂) = siegelLeviDiag σ A μ₁ * siegelLeviDiag σ B μ₂ ∧
      (siegelLeviDiag (RingHom.id R) A μ₁).det = μ₁ ^ 2 := by
  have hab : (A * B).inv = B.inv * A.inv := rfl
  have hconj : conjTransposeMap σ (A * B).inv =
      conjTransposeMap σ A.inv * conjTransposeMap σ B.inv := by rw [hab, conjTransposeMap_mul]
  have hc00 := congr_fun (congr_fun hconj 0) 0
  have hc01 := congr_fun (congr_fun hconj 0) 1
  have hc10 := congr_fun (congr_fun hconj 1) 0
  have hc11 := congr_fun (congr_fun hconj 1) 1
  have hv : (A * B).val = A.val * B.val := rfl
  have hv00 := congr_fun (congr_fun hv 0) 0
  have hv01 := congr_fun (congr_fun hv 0) 1
  have hv10 := congr_fun (congr_fun hv 1) 0
  have hv11 := congr_fun (congr_fun hv 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at hc00 hc01 hc10 hc11 hv00 hv01 hv10 hv11
  constructor
  · refine mat4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      simp only [siegelLeviDiag, Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply,
        vec4_0, vec4_1, vec4_2, vec4_3, hv00, hv01, hv10, hv11, hc00, hc01, hc10, hc11]
      ring
  · have hdetA : A.val.det * A.inv.det = 1 := by
      rw [← Matrix.det_mul, A.val_inv, Matrix.det_one]
    simp only [Matrix.det_fin_two] at hdetA
    rw [det4_formula]
    simp only [siegelLeviDiag, conjTransposeMap_apply, RingHom.id_apply, Matrix.of_apply,
      vec4_0, vec4_1, vec4_2, vec4_3]
    linear_combination μ₁ ^ 2 * hdetA

/-- `siegelLeviDiag σ A μ` preserves `J_{2,2}` with similitude `μ` when `σ` is an involution
fixing `μ`. -/
theorem preservesGU22Similitude_siegelLeviDiag {R : Type*} [CommRing R] (σ : R →+* R)
    (hσ : ∀ x : R, σ (σ x) = x) (A : (Matrix (Fin 2) (Fin 2) R)ˣ) {μ : R} (hμ : σ μ = μ) :
    PreservesGU22Similitude σ (siegelLeviDiag σ A μ) μ := by
  unfold PreservesGU22Similitude
  have h1 : conjTransposeMap σ A.val * conjTransposeMap σ A.inv = 1 := by
    rw [← conjTransposeMap_mul, A.inv_val, conjTransposeMap_one]
  have h2 : A.inv * A.val = 1 := A.inv_val
  rw [one2_eq] at h1 h2
  have h1_00 := congr_fun (congr_fun h1 0) 0
  have h1_01 := congr_fun (congr_fun h1 0) 1
  have h1_10 := congr_fun (congr_fun h1 1) 0
  have h1_11 := congr_fun (congr_fun h1 1) 1
  have h2_00 := congr_fun (congr_fun h2 0) 0
  have h2_01 := congr_fun (congr_fun h2 0) 1
  have h2_10 := congr_fun (congr_fun h2 1) 0
  have h2_11 := congr_fun (congr_fun h2 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, conjTransposeMap_apply, Matrix.of_apply,
    vec2_0, vec2_1] at h1_00 h1_01 h1_10 h1_11
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    vec2_0, vec2_1] at h2_00 h2_01 h2_10 h2_11
  refine mat4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [siegelLeviDiag, j22Matrix, conjTransposeMap_apply, Matrix.mul_apply,
      Fin.sum_univ_four, Matrix.of_apply, vec4_0, vec4_1, vec4_2, vec4_3,
      Matrix.smul_apply, smul_eq_mul, map_zero, map_mul, hσ, hμ,
      mul_zero, zero_mul, mul_one, mul_neg, add_zero, zero_add]
  · linear_combination μ * h1_00
  · linear_combination μ * h1_01
  · linear_combination μ * h1_10
  · linear_combination μ * h1_11
  · linear_combination -μ * h2_00
  · linear_combination -μ * h2_01
  · linear_combination -μ * h2_10
  · linear_combination -μ * h2_11

/-- Zero matrix maps to the `4 × 4` identity matrix under `siegelUnipotent`. -/
@[scoped simp]
theorem siegelUnipotent_zero (R : Type*) [CommRing R] :
    siegelUnipotent (0 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  refine mat4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [siegelUnipotent, vec4_2, vec4_3]

/-- Additive-to-multiplicative group law and unit determinant of `siegelUnipotent`. -/
theorem siegelUnipotent_add_and_det {R : Type*} [CommRing R]
    (S₁ S₂ : Matrix (Fin 2) (Fin 2) R) :
    siegelUnipotent (S₁ + S₂) = siegelUnipotent S₁ * siegelUnipotent S₂ ∧
      (siegelUnipotent S₁).det = 1 := by
  constructor
  · refine mat4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      simp only [siegelUnipotent, Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply,
        vec4_0, vec4_1, vec4_2, vec4_3, Matrix.add_apply]
      ring
  · rw [det4_formula]
    simp [siegelUnipotent, vec4_2, vec4_3]

/-- Explicit invertible `4 × 4` matrix unit `(M_4(R))ˣ` attached to `siegelUnipotent S`. -/
def siegelUnipotentUnit {R : Type*} [CommRing R]
    (S : Matrix (Fin 2) (Fin 2) R) : (Matrix (Fin 4) (Fin 4) R)ˣ where
  val := siegelUnipotent S
  inv := siegelUnipotent (-S)
  val_inv := by rw [← (siegelUnipotent_add_and_det S (-S)).1, add_neg_cancel, siegelUnipotent_zero]
  inv_val := by rw [← (siegelUnipotent_add_and_det (-S) S).1, neg_add_cancel, siegelUnipotent_zero]

/-- Adjoint conjugation action of the Siegel Levi subgroup on `siegelUnipotent`:
`m_Si(A, μ) * n_Si(S) * m_Si(A⁻¹, μ⁻¹) = n_Si(μ⁻¹ • (A * S * A^*))`. -/
theorem siegelLeviDiag_conj_siegelUnipotent {R : Type*} [CommRing R] (σ : R →+* R)
    (A : (Matrix (Fin 2) (Fin 2) R)ˣ) (μ : Rˣ) (S : Matrix (Fin 2) (Fin 2) R) :
    siegelLeviDiag σ A μ.val * siegelUnipotent S *
        siegelLeviDiag σ ⟨A.inv, A.val, A.inv_val, A.val_inv⟩ μ.inv =
      siegelUnipotent (μ.inv • (A.val * S * conjTransposeMap σ A.val)) := by
  have hAA : A.val * A.inv = 1 := A.val_inv
  have hD : conjTransposeMap σ A.inv * conjTransposeMap σ A.val = 1 := by
    rw [← conjTransposeMap_mul, A.val_inv, conjTransposeMap_one]
  rw [one2_eq] at hAA hD
  have ha00 := congr_fun (congr_fun hAA 0) 0
  have ha01 := congr_fun (congr_fun hAA 0) 1
  have ha10 := congr_fun (congr_fun hAA 1) 0
  have ha11 := congr_fun (congr_fun hAA 1) 1
  have hd00 := congr_fun (congr_fun hD 0) 0
  have hd01 := congr_fun (congr_fun hD 0) 1
  have hd10 := congr_fun (congr_fun hD 1) 0
  have hd11 := congr_fun (congr_fun hD 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    vec2_0, vec2_1] at ha00 ha01 ha10 ha11
  simp only [Matrix.mul_apply, Fin.sum_univ_two, conjTransposeMap_apply, Matrix.of_apply,
    vec2_0, vec2_1] at hd00 hd01 hd10 hd11
  have hmu : μ.val * μ.inv = 1 := μ.val_inv
  refine mat4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [siegelLeviDiag, siegelUnipotent, conjTransposeMap_apply, Matrix.mul_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four, Fin.sum_univ_two, Matrix.of_apply,
      vec4_0, vec4_1, vec4_2, vec4_3, mul_zero, zero_mul, mul_one, add_zero, zero_add]
  · linear_combination ha00
  · linear_combination ha01
  · ring
  · ring
  · linear_combination ha10
  · linear_combination ha11
  · ring
  · ring
  · linear_combination (μ.val * μ.inv) * hd00 + hmu
  · linear_combination (μ.val * μ.inv) * hd01
  · linear_combination (μ.val * μ.inv) * hd10
  · linear_combination (μ.val * μ.inv) * hd11 + hmu

/-- `siegelUnipotent S` preserves `J_{2,2}` with similitude `1` iff `conjTransposeMap σ S = S`. -/
theorem preservesGU22Similitude_siegelUnipotent_iff {R : Type*} [CommRing R] (σ : R →+* R)
    (S : Matrix (Fin 2) (Fin 2) R) :
    PreservesGU22Similitude σ (siegelUnipotent S) 1 ↔ conjTransposeMap σ S = S := by
  constructor
  · intro h
    unfold PreservesGU22Similitude at h
    have h22 := congr_fun (congr_fun h 2) 2
    have h23 := congr_fun (congr_fun h 2) 3
    have h32 := congr_fun (congr_fun h 3) 2
    have h33 := congr_fun (congr_fun h 3) 3
    simp only [siegelUnipotent, j22Matrix, conjTransposeMap_apply, Matrix.mul_apply,
      Fin.sum_univ_four, Matrix.of_apply, vec4_0, vec4_1, vec4_2, vec4_3,
      Matrix.smul_apply, smul_eq_mul, map_zero, map_one] at h22 h23 h32 h33
    refine mat2_ext ?_ ?_ ?_ ?_
    · rw [conjTransposeMap_apply]
      linear_combination h22
    · rw [conjTransposeMap_apply]
      linear_combination h23
    · rw [conjTransposeMap_apply]
      linear_combination h32
    · rw [conjTransposeMap_apply]
      linear_combination h33
  · intro hS
    unfold PreservesGU22Similitude
    have hs00 := congr_fun (congr_fun hS 0) 0
    have hs01 := congr_fun (congr_fun hS 0) 1
    have hs10 := congr_fun (congr_fun hS 1) 0
    have hs11 := congr_fun (congr_fun hS 1) 1
    simp only [conjTransposeMap_apply] at hs00 hs01 hs10 hs11
    refine mat4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      simp only [siegelUnipotent, j22Matrix, conjTransposeMap_apply, Matrix.mul_apply,
        Fin.sum_univ_four, Matrix.of_apply, vec4_0, vec4_1, vec4_2, vec4_3,
        Matrix.smul_apply, smul_eq_mul, map_zero, map_one, hs00, hs01, hs10, hs11]
      ring

/-- Klingen Levi `(1, 2, 1)` block embedding `m_Kl(t, h, μ)` for `t : Rˣ` and `h ∈ M_2(R)`. -/
def klingenLeviBlock {R : Type*} [CommRing R] (σ : R →+* R)
    (t : Rˣ) (h : Matrix (Fin 2) (Fin 2) R) (μ : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of
    ![![t.val, 0, 0, 0], ![0, h 0 0, 0, h 0 1], ![0, 0, μ * σ t.inv, 0], ![0, h 1 0, 0, h 1 1]]

/-- `klingenLeviBlock` maps `(1, 1, 1)` to the `4 × 4` identity matrix. -/
@[scoped simp]
theorem klingenLeviBlock_one {R : Type*} [CommRing R] (σ : R →+* R) :
    klingenLeviBlock σ 1 1 1 = (1 : Matrix (Fin 4) (Fin 4) R) := by
  refine mat4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [klingenLeviBlock, vec4_2, vec4_3]

/-- Multiplicativity and determinant formula of `klingenLeviBlock`. -/
theorem klingenLeviBlock_mul_and_det {R : Type*} [CommRing R] (σ : R →+* R)
    (t₁ t₂ : Rˣ) (h₁ h₂ : Matrix (Fin 2) (Fin 2) R) (μ₁ μ₂ : R) :
    klingenLeviBlock σ (t₁ * t₂) (h₁ * h₂) (μ₁ * μ₂) =
        klingenLeviBlock σ t₁ h₁ μ₁ * klingenLeviBlock σ t₂ h₂ μ₂ ∧
      (klingenLeviBlock σ t₁ h₁ μ₁).det = t₁.val * μ₁ * σ t₁.inv * h₁.det := by
  have htinv : (t₁ * t₂).inv = t₂.inv * t₁.inv := rfl
  have htval : (t₁ * t₂).val = t₁.val * t₂.val := rfl
  constructor
  · refine mat4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      simp only [klingenLeviBlock, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two,
        Matrix.of_apply, vec4_0, vec4_1, vec4_2, vec4_3, htinv, htval, map_mul]
      ring
  · rw [det4_formula]
    simp only [klingenLeviBlock, Matrix.det_fin_two, Matrix.of_apply,
      vec4_0, vec4_1, vec4_2, vec4_3]
    ring

/-- `klingenLeviBlock σ t h μ` preserves `J_{2,2}` whenever `h` preserves `J_{1,1}` and `σ` is an
involution fixing `μ`. -/
theorem preservesGU22Similitude_klingenLeviBlock {R : Type*} [CommRing R] (σ : R →+* R)
    (hσ : ∀ x : R, σ (σ x) = x) (t : Rˣ) {h : Matrix (Fin 2) (Fin 2) R} {μ : R}
    (hμ : σ μ = μ) (hh : PreservesGU11Similitude σ h μ) :
    PreservesGU22Similitude σ (klingenLeviBlock σ t h μ) μ := by
  unfold PreservesGU11Similitude at hh
  unfold PreservesGU22Similitude
  have hh00 := congr_fun (congr_fun hh 0) 0
  have hh01 := congr_fun (congr_fun hh 0) 1
  have hh10 := congr_fun (congr_fun hh 1) 0
  have hh11 := congr_fun (congr_fun hh 1) 1
  simp only [j11Matrix, conjTransposeMap_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, vec2_0, vec2_1, Matrix.smul_apply, smul_eq_mul] at hh00 hh01 hh10 hh11
  have ht : σ t.val * σ t.inv = 1 := by rw [← map_mul, t.val_inv, map_one]
  have ht' : t.inv * t.val = 1 := t.inv_val
  refine mat4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [klingenLeviBlock, j22Matrix, conjTransposeMap_apply, Matrix.mul_apply,
      Fin.sum_univ_four, Matrix.of_apply, vec4_0, vec4_1, vec4_2, vec4_3,
      Matrix.smul_apply, smul_eq_mul, map_zero, map_mul, hσ, hμ,
      mul_zero, zero_mul, mul_one, mul_neg, add_zero, zero_add]
  · linear_combination μ * ht
  · linear_combination hh00
  · linear_combination hh01
  · linear_combination -μ * ht'
  · linear_combination hh10
  · linear_combination hh11

/-- Klingen-to-Siegel Levi intersection: `klingenLeviBlock σ t h μ` stabilizes `e₀` and lies in
the Siegel parabolic subgroup if and only if `h 1 0 = 0`. -/
theorem isSiegelParabolic_klingenLeviBlock_iff {R : Type*} [CommRing R] (σ : R →+* R)
    (t : Rˣ) (h : Matrix (Fin 2) (Fin 2) R) (μ : R) :
    IsKlingenLineStabilizer (klingenLeviBlock σ t h μ) ∧
      (IsSiegelParabolicMatrix (klingenLeviBlock σ t h μ) ↔ h 1 0 = 0) := by
  refine ⟨⟨rfl, rfl, rfl⟩, ?_⟩
  simp [IsSiegelParabolicMatrix, klingenLeviBlock]

/-- Coordinate parameters `(x, y, z) ∈ R³` of the Klingen Heisenberg unipotent radical `N_Kl`. -/
structure KlingenHeisenbergElement (R : Type*) where
  /-- First Heisenberg translation coordinate along `e₁`. -/
  xCoord : R
  /-- Dual Heisenberg translation coordinate along `e₃`. -/
  yCoord : R
  /-- Central Heisenberg coordinate along the isotropic line `e₀`. -/
  zCenter : R

/-- Explicit `4 × 4` matrix embedding `u_Kl(x, y, z)` of the Klingen Heisenberg radical. -/
def klingenHeisenberg {R : Type*} [CommRing R]
    (u : KlingenHeisenbergElement R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of
    ![![1, u.xCoord, u.zCenter, u.yCoord], ![0, 1, u.yCoord, 0],
      ![0, 0, 1, 0], ![0, 0, -u.xCoord, 1]]

/-- Non-abelian Heisenberg multiplication `(x₁ + x₂, y₁ + y₂, z₁ + z₂ + x₁ y₂ - y₁ x₂)`. -/
def heisenbergMul {R : Type*} [CommRing R]
    (u₁ u₂ : KlingenHeisenbergElement R) : KlingenHeisenbergElement R :=
  ⟨u₁.xCoord + u₂.xCoord, u₁.yCoord + u₂.yCoord,
    u₁.zCenter + u₂.zCenter + u₁.xCoord * u₂.yCoord - u₁.yCoord * u₂.xCoord⟩

/-- `klingenHeisenberg ⟨0, 0, 0⟩` is the `4 × 4` identity matrix. -/
@[scoped simp]
theorem klingenHeisenberg_zero (R : Type*) [CommRing R] :
    klingenHeisenberg (⟨0, 0, 0⟩ : KlingenHeisenbergElement R) = 1 := by
  refine mat4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [klingenHeisenberg, vec4_2, vec4_3]

/-- Exact Heisenberg group homomorphism, inversion, and determinant `1` for `klingenHeisenberg`. -/
theorem klingenHeisenberg_mul_inv_det {R : Type*} [CommRing R]
    (u₁ u₂ : KlingenHeisenbergElement R) :
    klingenHeisenberg u₁ * klingenHeisenberg u₂ = klingenHeisenberg (heisenbergMul u₁ u₂) ∧
      klingenHeisenberg u₁ * klingenHeisenberg ⟨-u₁.xCoord, -u₁.yCoord, -u₁.zCenter⟩ = 1 ∧
      (klingenHeisenberg u₁).det = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · refine mat4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      simp only [klingenHeisenberg, heisenbergMul, Matrix.mul_apply, Fin.sum_univ_four,
        Matrix.of_apply, vec4_0, vec4_1, vec4_2, vec4_3]
      ring
  · rw [one4_eq]
    refine mat4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      simp only [klingenHeisenberg, Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply,
        vec4_0, vec4_1, vec4_2, vec4_3]
      ring
  · rw [det4_formula]
    simp [klingenHeisenberg, vec4_2, vec4_3]

/-- Every `klingenHeisenberg u` preserves `J_{2,2}`, stabilizes `e₀`, and lies in `P_Si`. -/
theorem preservesGU22Similitude_klingenHeisenberg {R : Type*} [CommRing R]
    (u : KlingenHeisenbergElement R) :
    PreservesGU22Similitude (RingHom.id R) (klingenHeisenberg u) 1 ∧
      IsKlingenLineStabilizer (klingenHeisenberg u) ∧
      IsSiegelParabolicMatrix (klingenHeisenberg u) := by
  refine ⟨?_, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩
  unfold PreservesGU22Similitude
  refine mat4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [klingenHeisenberg, j22Matrix, conjTransposeMap_apply, RingHom.id_apply,
      Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply, vec4_0, vec4_1, vec4_2, vec4_3,
      Matrix.smul_apply, smul_eq_mul]
    ring

/-- Upper-triangular `2 × 2` unipotent unit `[[1, x], [0, 1]] ∈ (M_2(R))ˣ`. -/
def upperUnipotentUnit2 {R : Type*} [CommRing R] (x : R) : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := Matrix.of ![![1, x], ![0, 1]]
  inv := Matrix.of ![![1, -x], ![0, 1]]
  val_inv := by
    rw [one2_eq]
    refine mat2_ext ?_ ?_ ?_ ?_
    all_goals
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, vec2_0, vec2_1]
      ring
  inv_val := by
    rw [one2_eq]
    refine mat2_ext ?_ ?_ ?_ ?_
    all_goals
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, vec2_0, vec2_1]
      ring

/-- Skinner--Urban Fourier--Jacobi factorization of `klingenHeisenberg` inside `P_Si`. -/
theorem klingenHeisenberg_eq_siegel_decomp {R : Type*} [CommRing R]
    (u : KlingenHeisenbergElement R) :
    klingenHeisenberg u =
      siegelUnipotent (Matrix.of ![![u.zCenter + u.xCoord * u.yCoord, u.yCoord], ![u.yCoord, 0]]) *
        siegelLeviDiag (RingHom.id R) (upperUnipotentUnit2 u.xCoord) 1 := by
  refine mat4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [klingenHeisenberg, siegelUnipotent, siegelLeviDiag, upperUnipotentUnit2,
      conjTransposeMap_apply, RingHom.id_apply, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.of_apply, vec4_0, vec4_1, vec4_2, vec4_3, vec2_0, vec2_1]
    ring

/-- Multiplicative commutator identity `[u₁, u₂] = u_Kl(0, 0, 2(x₁ y₂ - y₁ x₂))` in `N_Kl`. -/
theorem klingenHeisenberg_commutator {R : Type*} [CommRing R]
    (u₁ u₂ : KlingenHeisenbergElement R) :
    klingenHeisenberg u₁ * klingenHeisenberg u₂ *
        klingenHeisenberg ⟨-u₁.xCoord, -u₁.yCoord, -u₁.zCenter⟩ *
        klingenHeisenberg ⟨-u₂.xCoord, -u₂.yCoord, -u₂.zCenter⟩ =
      klingenHeisenberg ⟨0, 0, 2 * (u₁.xCoord * u₂.yCoord - u₁.yCoord * u₂.xCoord)⟩ := by
  rw [(klingenHeisenberg_mul_inv_det u₁ u₂).1,
    (klingenHeisenberg_mul_inv_det _ _).1, (klingenHeisenberg_mul_inv_det _ _).1]
  refine congrArg klingenHeisenberg ?_
  simp only [heisenbergMul, KlingenHeisenbergElement.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

/-! ### 2. Ordinary `p`-Stabilization and Two-Variable Iwasawa Specialization -/

/-- Quadratic Hecke polynomial `X² - a_p X + p^(2m + 1) ∈ R[X]` for weight `2m + 2`. -/
noncomputable def heckeQuadPoly (R : Type*) [CommRing R] (ap : R) (p m : ℕ) : Polynomial R :=
  X ^ 2 - C ap * X + C ((p : R) ^ (2 * m + 1))

/-- Ordinary `p`-stabilized Hecke eigenpair `(α_p, β_p) ∈ Rˣ × R`. -/
structure OrdinaryHeckeEigenpair (R : Type*) [CommRing R] where
  /-- Distinguished invertible `p`-ordinary Hecke root `α_p ∈ Rˣ`. -/
  alpha : Rˣ
  /-- Companion Satake parameter `β_p ∈ R`. -/
  beta : R

/-- Predicate that `pair = (α_p, β_p)` is an ordinary `p`-stabilization at a prime `p ≥ 5`. -/
def IsOrdinaryStabilization {R : Type*} [CommRing R] (p m : ℕ) (ap : R)
    (pair : OrdinaryHeckeEigenpair R) : Prop :=
  5 ≤ p ∧ Nat.Prime p ∧ pair.alpha.val + pair.beta = ap ∧
    pair.alpha.val * pair.beta = (p : R) ^ (2 * m + 1)

/-- Algebraic Euler `p`-stabilization factor `1 - β_p y` at Frobenius/Tate variable `y ∈ R`. -/
def eulerStabilizationFactor {R : Type*} [CommRing R]
    (pair : OrdinaryHeckeEigenpair R) (y : R) : R :=
  1 - pair.beta * y

/-- At `y = 0`, `eulerStabilizationFactor pair 0 = 1`. -/
@[scoped simp]
theorem eulerStabilizationFactor_zero {R : Type*} [CommRing R]
    (pair : OrdinaryHeckeEigenpair R) : eulerStabilizationFactor pair 0 = 1 := by
  simp [eulerStabilizationFactor]

/-- Quadratic factorization `(X - α_p)(X - β_p)` and root vanishing of `heckeQuadPoly`. -/
theorem heckeQuadPoly_factorization_and_roots {R : Type*} [CommRing R] {p m : ℕ} {ap : R}
    {pair : OrdinaryHeckeEigenpair R} (hord : IsOrdinaryStabilization p m ap pair) :
    heckeQuadPoly R ap p m = (X - C pair.alpha.val) * (X - C pair.beta) ∧
      (heckeQuadPoly R ap p m).eval pair.alpha.val = 0 ∧
      (heckeQuadPoly R ap p m).eval pair.beta = 0 := by
  rcases hord with ⟨_, _, hsum, hprod⟩
  have hfac : heckeQuadPoly R ap p m = (X - C pair.alpha.val) * (X - C pair.beta) := by
    unfold heckeQuadPoly
    rw [← hsum, ← hprod, map_add, map_mul]
    ring
  exact ⟨hfac, by simp [hfac], by simp [hfac]⟩

/-- Companion root formula `β_p = α_p⁻¹ p^(2m+1)` and Dwork--Hida modulo-`(p)` congruences. -/
theorem ordinary_companion_and_mod_p_congruence {R : Type*} [CommRing R] {p m : ℕ} {ap : R}
    {pair : OrdinaryHeckeEigenpair R} (hord : IsOrdinaryStabilization p m ap pair) (y : R) :
    pair.beta = pair.alpha.inv * (p : R) ^ (2 * m + 1) ∧
      Ideal.Quotient.mk (Ideal.span {(p : R)}) pair.beta = 0 ∧
      Ideal.Quotient.mk (Ideal.span {(p : R)}) pair.alpha.val =
        Ideal.Quotient.mk (Ideal.span {(p : R)}) ap ∧
      Ideal.Quotient.mk (Ideal.span {(p : R)}) (eulerStabilizationFactor pair y) = 1 := by
  rcases hord with ⟨_, _, hsum, hprod⟩
  have hbeta : pair.beta = pair.alpha.inv * (p : R) ^ (2 * m + 1) := by
    linear_combination pair.alpha.inv * hprod - pair.beta * pair.alpha.inv_val
  have hqbeta : Ideal.Quotient.mk (Ideal.span {(p : R)}) pair.beta = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    refine ⟨pair.alpha.inv * (p : R) ^ (2 * m), ?_⟩
    rw [hbeta, pow_succ]
    ring
  refine ⟨hbeta, hqbeta, by rw [← hsum, map_add, hqbeta, add_zero], ?_⟩
  unfold eulerStabilizationFactor
  rw [map_sub, map_one, map_mul, hqbeta, zero_mul, sub_zero]

/-- Reciprocal Hecke Euler polynomial factorization isolating `eulerStabilizationFactor`. -/
theorem reciprocal_hecke_euler_factorization {R : Type*} [CommRing R] {p m : ℕ} {ap : R}
    {pair : OrdinaryHeckeEigenpair R} (hord : IsOrdinaryStabilization p m ap pair) (y : R) :
    (1 - C pair.alpha.val * X) * (1 - C pair.beta * X) =
        1 - C ap * X + C ((p : R) ^ (2 * m + 1)) * X ^ 2 ∧
      (1 - pair.alpha.val * y) * eulerStabilizationFactor pair y =
        1 - ap * y + (p : R) ^ (2 * m + 1) * y ^ 2 := by
  rcases hord with ⟨_, _, hsum, hprod⟩
  refine ⟨?_, ?_⟩
  · rw [← hsum, ← hprod, map_add, map_mul]
    ring
  · unfold eulerStabilizationFactor
    rw [← hsum, ← hprod]
    ring

/-- Residual simple-root separability: `α_p - β_p` is a unit in `R ⧸ Ideal.span {(p : R)}`. -/
theorem ordinary_root_diff_unit_mod_p {R : Type*} [CommRing R] {p m : ℕ} {ap : R}
    {pair : OrdinaryHeckeEigenpair R} (hord : IsOrdinaryStabilization p m ap pair) :
    Ideal.Quotient.mk (Ideal.span {(p : R)}) (pair.alpha.val - pair.beta) *
        Ideal.Quotient.mk (Ideal.span {(p : R)}) pair.alpha.inv = 1 ∧
      IsUnit (Ideal.Quotient.mk (Ideal.span {(p : R)}) (pair.alpha.val - pair.beta)) := by
  have hmod := ordinary_companion_and_mod_p_congruence hord 0
  have hmul : Ideal.Quotient.mk (Ideal.span {(p : R)}) (pair.alpha.val - pair.beta) *
      Ideal.Quotient.mk (Ideal.span {(p : R)}) pair.alpha.inv = 1 := by
    rw [map_sub, hmod.2.1, sub_zero, ← map_mul, pair.alpha.val_inv, map_one]
  have hmul' : Ideal.Quotient.mk (Ideal.span {(p : R)}) pair.alpha.inv *
      Ideal.Quotient.mk (Ideal.span {(p : R)}) (pair.alpha.val - pair.beta) = 1 := by
    rw [mul_comm, hmul]
  exact ⟨hmul, ⟨⟨_, _, hmul, hmul'⟩, rfl⟩⟩

/-- Two-variable cyclotomic--anticyclotomic Iwasawa specialization `R[T₀, T₁] →+* R`. -/
noncomputable def iwasawaSpecHom (R : Type*) [CommRing R]
    (wCyc wAnti : R) : MvPolynomial (Fin 2) R →+* R :=
  MvPolynomial.eval ![wCyc, wAnti]

/-- Anticyclotomic-trivial slice homomorphism `R[T₀, T₁] →+* R[X]` (`T₀ ↦ X, T₁ ↦ 0`). -/
noncomputable def cycSliceHom (R : Type*) [CommRing R] :
    MvPolynomial (Fin 2) R →+* Polynomial R :=
  (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial R)]).toRingHom

/-- Cyclotomic-trivial slice homomorphism `R[T₀, T₁] →+* R[X]` (`T₀ ↦ 0, T₁ ↦ X`). -/
noncomputable def antiSliceHom (R : Type*) [CommRing R] :
    MvPolynomial (Fin 2) R →+* Polynomial R :=
  (MvPolynomial.aeval ![(0 : Polynomial R), Polynomial.X]).toRingHom

/-- Canonical ring homomorphism embedding `R[X]` into formal Iwasawa `PowerSeries R`. -/
noncomputable def polyToPowerSeriesHom (R : Type*) [CommRing R] :
    Polynomial R →+* PowerSeries R :=
  Polynomial.coeToPowerSeries.ringHom

private theorem mvPoly2_hom_ext {R S : Type*} [CommRing R] [CommRing S]
    {f g : MvPolynomial (Fin 2) R →+* S}
    (hC : ∀ r : R, f (MvPolynomial.C r) = g (MvPolynomial.C r))
    (h0 : f (MvPolynomial.X 0) = g (MvPolynomial.X 0))
    (h1 : f (MvPolynomial.X 1) = g (MvPolynomial.X 1)) : f = g := by
  refine MvPolynomial.ringHom_ext hC fun i => ?_
  fin_cases i
  exacts [h0, h1]

/-- Evaluation rules of `iwasawaSpecHom` and `cycSliceHom` on the Iwasawa generators. -/
@[scoped simp]
theorem iwasawaSpecHom_generators (R : Type*) [CommRing R] (wCyc wAnti : R) :
    iwasawaSpecHom R wCyc wAnti (MvPolynomial.X 0) = wCyc ∧
      iwasawaSpecHom R wCyc wAnti (MvPolynomial.X 1) = wAnti ∧
      cycSliceHom R (MvPolynomial.X 0) = Polynomial.X ∧
      cycSliceHom R (MvPolynomial.X 1) = 0 := by
  simp [iwasawaSpecHom, cycSliceHom]

/-- Specialization along `wAnti = 0` factors through `cycSliceHom`, and `PowerSeries.constantCoeff`
recovers the augmentation specialization `(0, 0)`. -/
theorem iwasawaSpec_cycSlice_commute {R : Type*} [CommRing R] (w : R)
    (P : MvPolynomial (Fin 2) R) :
    iwasawaSpecHom R w 0 P = (cycSliceHom R P).eval w ∧
      PowerSeries.constantCoeff (polyToPowerSeriesHom R (cycSliceHom R P)) =
        iwasawaSpecHom R 0 0 P := by
  have hcomp : ∀ u : R, (Polynomial.evalRingHom u).comp (cycSliceHom R) = iwasawaSpecHom R u 0 :=
    fun u => mvPoly2_hom_ext (fun r => by simp [cycSliceHom, iwasawaSpecHom])
      (by simp [cycSliceHom, iwasawaSpecHom]) (by simp [cycSliceHom, iwasawaSpecHom])
  have h1 : iwasawaSpecHom R w 0 P = (cycSliceHom R P).eval w := by
    simpa [RingHom.comp_apply] using (RingHom.congr_fun (hcomp w) P).symm
  have h0 : iwasawaSpecHom R 0 0 P = (cycSliceHom R P).eval 0 := by
    simpa [RingHom.comp_apply] using (RingHom.congr_fun (hcomp 0) P).symm
  refine ⟨h1, ?_⟩
  rw [h0, polyToPowerSeriesHom, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero]

/-- Specialization along `wCyc = 0` factors through `antiSliceHom`, and `cycSliceHom` agrees with
`antiSliceHom` at the central point `0`. -/
theorem antiSlice_commute_and_central_compat {R : Type*} [CommRing R] (w : R)
    (P : MvPolynomial (Fin 2) R) :
    iwasawaSpecHom R 0 w P = (antiSliceHom R P).eval w ∧
      (cycSliceHom R P).eval 0 = (antiSliceHom R P).eval 0 := by
  have hcomp : (Polynomial.evalRingHom w).comp (antiSliceHom R) = iwasawaSpecHom R 0 w :=
    mvPoly2_hom_ext (fun r => by simp [antiSliceHom, iwasawaSpecHom])
      (by simp [antiSliceHom, iwasawaSpecHom]) (by simp [antiSliceHom, iwasawaSpecHom])
  have hcomp0 : (Polynomial.evalRingHom (0 : R)).comp (cycSliceHom R) =
      (Polynomial.evalRingHom (0 : R)).comp (antiSliceHom R) :=
    mvPoly2_hom_ext (fun r => by simp [cycSliceHom, antiSliceHom])
      (by simp [cycSliceHom, antiSliceHom]) (by simp [cycSliceHom, antiSliceHom])
  exact ⟨by simpa [RingHom.comp_apply] using (RingHom.congr_fun hcomp P).symm,
    by simpa [RingHom.comp_apply] using RingHom.congr_fun hcomp0 P⟩

/-- Two-variable Iwasawa divisibility `L ∣ C₀` transfers across `cycSliceHom`, `antiSliceHom`,
`polyToPowerSeriesHom`, and `iwasawaSpecHom R wCyc wAnti`. -/
theorem dvd_iwasawaSpec_and_powerSeries_of_dvd {R : Type*} [CommRing R]
    {L C₀ : MvPolynomial (Fin 2) R} (hdvd : L ∣ C₀) (wCyc wAnti : R) :
    cycSliceHom R L ∣ cycSliceHom R C₀ ∧
      antiSliceHom R L ∣ antiSliceHom R C₀ ∧
      polyToPowerSeriesHom R (cycSliceHom R L) ∣ polyToPowerSeriesHom R (cycSliceHom R C₀) ∧
      iwasawaSpecHom R wCyc wAnti L ∣ iwasawaSpecHom R wCyc wAnti C₀ :=
  ⟨map_dvd (cycSliceHom R) hdvd, map_dvd (antiSliceHom R) hdvd,
    map_dvd (polyToPowerSeriesHom R) (map_dvd (cycSliceHom R) hdvd),
    map_dvd (iwasawaSpecHom R wCyc wAnti) hdvd⟩

/-! ### 3. Klingen Eisenstein Constant Terms, Congruence Ideal, and Reducible Galois Lattice -/

/-- Formal Fourier--Jacobi expansion along the Siegel parabolic unipotent radical over `A`. -/
structure FourierJacobiSeries (A : Type*) where
  /-- Degenerate (`0`-th) Fourier--Jacobi constant term along the Siegel parabolic boundary. -/
  boundaryTerm : A
  /-- Positive-index (`k + 1`-st) interior Fourier--Jacobi coefficients. -/
  interiorCoeff : ℕ → A

/-- Siegel boundary constant-term operator extracting the degenerate Fourier--Jacobi term. -/
def siegelConstantTerm {A : Type*} (F : FourierJacobiSeries A) : A :=
  F.boundaryTerm

/-- Predicate that a Fourier--Jacobi expansion is cuspidal (`siegelConstantTerm F = 0`). -/
def IsCuspidalSeries {A : Type*} [Zero A] (F : FourierJacobiSeries A) : Prop :=
  siegelConstantTerm F = 0

/-- Functorial base-change map on `FourierJacobiSeries` induced by `φ : A →+* B`. -/
def mapFourierJacobiSeries {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (F : FourierJacobiSeries A) : FourierJacobiSeries B :=
  ⟨φ F.boundaryTerm, fun k => φ (F.interiorCoeff k)⟩

/-- Cuspidal truncation obtained by killing the Siegel boundary constant term. -/
def cuspidalPartSeries {A : Type*} [Zero A] (F : FourierJacobiSeries A) : FourierJacobiSeries A :=
  ⟨0, F.interiorCoeff⟩

/-- `siegelConstantTerm` commutes with `mapFourierJacobiSeries`. -/
@[scoped simp]
theorem siegelConstantTerm_map {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (F : FourierJacobiSeries A) :
    siegelConstantTerm (mapFourierJacobiSeries φ F) = φ (siegelConstantTerm F) :=
  rfl

/-- `cuspidalPartSeries F` is cuspidal and preserves all interior Fourier--Jacobi coefficients. -/
theorem isCuspidal_cuspidalPartSeries {A : Type*} [CommRing A] (F : FourierJacobiSeries A) :
    IsCuspidalSeries (cuspidalPartSeries F) ∧
      ∀ k : ℕ, (cuspidalPartSeries F).interiorCoeff k = F.interiorCoeff k :=
  ⟨rfl, fun _ => rfl⟩

private theorem mem_ideal_of_span_top_mul {A : Type*} [CommRing A] {T : Set A} {I : Ideal A}
    {d : A} (hTop : Ideal.span T = ⊤) (hmul : ∀ x ∈ T, x * d ∈ I) : d ∈ I := by
  have hle : Ideal.span T * Ideal.span {d} ≤ I := by
    rw [Ideal.span_mul_span, Ideal.span_le]
    rintro z hz
    rcases Set.mem_mul.mp hz with ⟨x, hx, y, hy, rfl⟩
    rw [Set.mem_singleton_iff.mp hy]
    exact hmul x hx
  rw [hTop, Ideal.top_mul] at hle
  exact hle (Ideal.subset_span (Set.mem_singleton d))

/-- Skinner--Urban constant-term vanishing and primitive cuspidal reduction modulo `(pAdicL)`. -/
theorem isCuspidal_and_nontrivial_mod_pAdicL {A : Type*} [CommRing A]
    (E : FourierJacobiSeries A) (u pAdicL : A) (S : Finset ℕ)
    (hc0 : siegelConstantTerm E = u * pAdicL) (hNonUnit : ¬ IsUnit pAdicL)
    (hPrim : Ideal.span (insert pAdicL (E.interiorCoeff '' (S : Set ℕ))) = ⊤) :
    IsCuspidalSeries (mapFourierJacobiSeries (Ideal.Quotient.mk (Ideal.span {pAdicL})) E) ∧
      ∃ k ∈ S,
        (mapFourierJacobiSeries (Ideal.Quotient.mk (Ideal.span {pAdicL})) E).interiorCoeff k ≠
          0 := by
  have hcusp :
      IsCuspidalSeries (mapFourierJacobiSeries (Ideal.Quotient.mk (Ideal.span {pAdicL})) E) := by
    unfold IsCuspidalSeries
    rw [siegelConstantTerm_map, hc0, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨u, mul_comm u pAdicL⟩
  refine ⟨hcusp, ?_⟩
  by_contra hNoK
  have hsub : insert pAdicL (E.interiorCoeff '' (S : Set ℕ)) ⊆ Ideal.span {pAdicL} := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with hxp | ⟨k, hkS, rfl⟩
    · rw [hxp]
      exact Ideal.subset_span (Set.mem_singleton pAdicL)
    · have hk0 : (mapFourierJacobiSeries (Ideal.Quotient.mk (Ideal.span {pAdicL})) E).interiorCoeff
          k = 0 := by
        by_contra hne
        exact hNoK ⟨k, Finset.mem_coe.mp hkS, hne⟩
      exact (Ideal.Quotient.eq_zero_iff_mem).mp hk0
  have htop : (⊤ : Ideal A) ≤ Ideal.span {pAdicL} := hPrim ▸ Ideal.span_le.mpr hsub
  rcases Ideal.mem_span_singleton.mp (htop Submodule.mem_top) with ⟨v, hv⟩
  exact hNonUnit ⟨⟨pAdicL, v, hv.symm, mul_comm pAdicL v ▸ hv.symm⟩, rfl⟩

/-- The Eisenstein congruence ideal `I_Eis ⊆ A` generated by all Hecke eigenvalue differences
`eigCusp l - eigEis l` (`l ∈ ℕ`). -/
def eisensteinCongruenceIdeal {A : Type*} [CommRing A] (eigCusp eigEis : ℕ → A) : Ideal A :=
  Ideal.span (Set.range fun l : ℕ => eigCusp l - eigEis l)

/-- Principal-ideal containment `I_Eis ≤ (pAdicL)` and elementwise divisibility
`pAdicL ∣ eigCusp l - eigEis l` from Siegel constant-term divisibility and primitive interior
Fourier--Jacobi coefficients. -/
theorem eisensteinIdeal_le_span_pAdicL {A : Type*} [CommRing A]
    (E C : FourierJacobiSeries A) (eigCusp eigEis : ℕ → A) (u pAdicL : A) (S : Finset ℕ)
    (hc0 : siegelConstantTerm E = u * pAdicL)
    (hUnitFJ : Ideal.span (E.interiorCoeff '' (S : Set ℕ)) = ⊤)
    (hCongFJ : ∀ k ∈ S, E.interiorCoeff k - C.interiorCoeff k ∈ Ideal.span {siegelConstantTerm E})
    (hHecke : ∀ l : ℕ, ∀ k ∈ S,
      eigEis l * E.interiorCoeff k - eigCusp l * C.interiorCoeff k ∈
        Ideal.span {siegelConstantTerm E}) :
    eisensteinCongruenceIdeal eigCusp eigEis ≤ Ideal.span {pAdicL} ∧
      ∀ l : ℕ, pAdicL ∣ eigCusp l - eigEis l := by
  have hc0_le : Ideal.span {siegelConstantTerm E} ≤ Ideal.span {pAdicL} := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton, hc0]
    exact ⟨u, mul_comm u pAdicL⟩
  have hdiff : ∀ l : ℕ, eigCusp l - eigEis l ∈ Ideal.span {pAdicL} := by
    intro l
    refine mem_ideal_of_span_top_mul hUnitFJ ?_
    rintro x ⟨k, hkS, rfl⟩
    have hkS' : k ∈ S := Finset.mem_coe.mp hkS
    have h1 := Ideal.mul_mem_left _ (eigCusp l) (hCongFJ k hkS')
    have h2 := hHecke l k hkS'
    have hcomb : E.interiorCoeff k * (eigCusp l - eigEis l) =
        eigCusp l * (E.interiorCoeff k - C.interiorCoeff k) -
          (eigEis l * E.interiorCoeff k - eigCusp l * C.interiorCoeff k) := by ring
    rw [hcomb]
    exact hc0_le (Ideal.sub_mem _ h1 h2)
  have hle : eisensteinCongruenceIdeal eigCusp eigEis ≤ Ideal.span {pAdicL} := by
    unfold eisensteinCongruenceIdeal
    rw [Ideal.span_le]
    rintro x ⟨l, rfl⟩
    exact hdiff l
  exact ⟨hle, fun l => Ideal.mem_span_singleton.mp (hdiff l)⟩

/-- Hecke-eigenvalue congruence transfer modulo `pAdicL`: reducing modulo `Ideal.span {pAdicL}`
yields a cuspidal reduction of `E` and `eigCusp l ≡ eigEis l (mod pAdicL)` for all `l : ℕ`. -/
theorem cuspidalCongruenceModL {A : Type*} [CommRing A]
    (E C : FourierJacobiSeries A) (eigCusp eigEis : ℕ → A) (u pAdicL : A) (S : Finset ℕ)
    (hc0 : siegelConstantTerm E = u * pAdicL)
    (hUnitFJ : Ideal.span (E.interiorCoeff '' (S : Set ℕ)) = ⊤)
    (hCongFJ : ∀ k ∈ S, E.interiorCoeff k - C.interiorCoeff k ∈ Ideal.span {siegelConstantTerm E})
    (hHecke : ∀ l : ℕ, ∀ k ∈ S,
      eigEis l * E.interiorCoeff k - eigCusp l * C.interiorCoeff k ∈
        Ideal.span {siegelConstantTerm E}) :
    IsCuspidalSeries (mapFourierJacobiSeries (Ideal.Quotient.mk (Ideal.span {pAdicL})) E) ∧
      ∀ l : ℕ,
        Ideal.Quotient.mk (Ideal.span {pAdicL}) (eigCusp l) =
          Ideal.Quotient.mk (Ideal.span {pAdicL}) (eigEis l) := by
  have hdvd := (eisensteinIdeal_le_span_pAdicL E C eigCusp eigEis u pAdicL S
    hc0 hUnitFJ hCongFJ hHecke).2
  refine ⟨?_, fun l => Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (hdvd l))⟩
  unfold IsCuspidalSeries
  rw [siegelConstantTerm_map, hc0, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact ⟨u, mul_comm u pAdicL⟩

/-- Arithmetic specialization prime-power valuation bound at primes `p ≥ 5`. -/
theorem padicValInt_spec_pAdicL_le_eigenval {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {eigCusp eigEis : ℕ → MvPolynomial (Fin 2) ℤ} {L : MvPolynomial (Fin 2) ℤ}
    (hIdeal : eisensteinCongruenceIdeal eigCusp eigEis ≤ Ideal.span {L})
    (wCyc wAnti : ℤ) (l : ℕ)
    (hDiffNe : (iwasawaSpecHom ℤ wCyc wAnti (eigCusp l) : ℤ) -
      iwasawaSpecHom ℤ wCyc wAnti (eigEis l) ≠ 0) :
    p ≠ 2 ∧ p ≠ 3 ∧ iwasawaSpecHom ℤ wCyc wAnti L ≠ 0 ∧
      padicValInt p (iwasawaSpecHom ℤ wCyc wAnti L) ≤
        padicValInt p ((iwasawaSpecHom ℤ wCyc wAnti (eigCusp l) : ℤ) -
          iwasawaSpecHom ℤ wCyc wAnti (eigEis l)) := by
  have hdvdPoly : L ∣ eigCusp l - eigEis l :=
    Ideal.mem_span_singleton.mp (hIdeal (Ideal.subset_span ⟨l, rfl⟩))
  have hdvdInt : iwasawaSpecHom ℤ wCyc wAnti L ∣
      (iwasawaSpecHom ℤ wCyc wAnti (eigCusp l) : ℤ) - iwasawaSpecHom ℤ wCyc wAnti (eigEis l) := by
    simpa [map_sub] using map_dvd (iwasawaSpecHom ℤ wCyc wAnti) hdvdPoly
  have hLNe : iwasawaSpecHom ℤ wCyc wAnti L ≠ 0 := fun h0 =>
    hDiffNe (zero_dvd_iff.mp (h0 ▸ hdvdInt))
  have hpow := dvd_trans (padicValInt_dvd (p := p) (iwasawaSpecHom ℤ wCyc wAnti L)) hdvdInt
  have hle : padicValInt p (iwasawaSpecHom ℤ wCyc wAnti L) ≤
      padicValInt p ((iwasawaSpecHom ℤ wCyc wAnti (eigCusp l) : ℤ) -
        iwasawaSpecHom ℤ wCyc wAnti (eigEis l)) :=
    ((padicValInt_dvd_iff (p := p) _ _).mp hpow).resolve_left hDiffNe
  exact ⟨by omega, by omega, hLNe, hle⟩

/-- Upper-triangular `2 × 2`-block Galois extension matrix `[[D₁, B], [0, D₂]] ∈ M_4(A)`. -/
def upperExtMatrix {A : Type*} [CommRing A]
    (D₁ D₂ B : Matrix (Fin 2) (Fin 2) A) : Matrix (Fin 4) (Fin 4) A :=
  Matrix.of
    ![![D₁ 0 0, D₁ 0 1, B 0 0, B 0 1], ![D₁ 1 0, D₁ 1 1, B 1 0, B 1 1],
      ![0, 0, D₂ 0 0, D₂ 0 1], ![0, 0, D₂ 1 0, D₂ 1 1]]

/-- `upperExtMatrix 1 1 0` equals the `4 × 4` identity matrix. -/
@[scoped simp]
theorem upperExtMatrix_one_zero (A : Type*) [CommRing A] :
    upperExtMatrix (1 : Matrix (Fin 2) (Fin 2) A) 1 0 = 1 := by
  refine mat4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [upperExtMatrix, vec4_2, vec4_3]

/-- Exact `1`-cocycle multiplication law, trace invariance, and determinant multiplicativity of
`upperExtMatrix`. -/
theorem upperExtMatrix_mul_trace_det {A : Type*} [CommRing A]
    (D₁ D₂ B D₁' D₂' B' : Matrix (Fin 2) (Fin 2) A) :
    upperExtMatrix D₁ D₂ B * upperExtMatrix D₁' D₂' B' =
        upperExtMatrix (D₁ * D₁') (D₂ * D₂') (D₁ * B' + B * D₂') ∧
      (upperExtMatrix D₁ D₂ B).trace = D₁.trace + D₂.trace ∧
      (upperExtMatrix D₁ D₂ B).det = D₁.det * D₂.det := by
  refine ⟨?_, ?_, ?_⟩
  · refine mat4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      simp only [upperExtMatrix, Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_four,
        Fin.sum_univ_two, Matrix.of_apply, vec4_0, vec4_1, vec4_2, vec4_3]
      ring
  · simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four, Fin.sum_univ_two,
      upperExtMatrix, Matrix.of_apply, vec4_0, vec4_1, vec4_2, vec4_3]
    ring
  · rw [det4_formula]
    simp only [upperExtMatrix, Matrix.det_fin_two, Matrix.of_apply, vec4_0, vec4_1, vec4_2, vec4_3]
    ring

/-- Unipotent basis-change coboundary identity for `upperExtMatrix`. -/
theorem conj_siegelUnipotent_upperExtMatrix {A : Type*} [CommRing A]
    (D₁ D₂ B U : Matrix (Fin 2) (Fin 2) A) :
    siegelUnipotent U * upperExtMatrix D₁ D₂ B * siegelUnipotent (-U) =
      upperExtMatrix D₁ D₂ (B - (D₁ * U - U * D₂)) := by
  refine mat4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [siegelUnipotent, upperExtMatrix, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.neg_apply, Fin.sum_univ_four, Fin.sum_univ_two, Matrix.of_apply,
      vec4_0, vec4_1, vec4_2, vec4_3]
    ring

/-- Predicate that a `2 × 2` cocycle block `B` on `ker(D₁ ⊕ D₂)` is non-zero modulo `I`. -/
def isNonSplitOnKer {A : Type*} [CommRing A] (I : Ideal A) (B : Matrix (Fin 2) (Fin 2) A) : Prop :=
  ∃ i j : Fin 2, Ideal.Quotient.mk I (B i j) ≠ 0

/-- Ideal in `A` spanned by all matrix entries of a Galois cocycle family `B`. -/
def cocycleSpanIdeal {ι A : Type*} [CommRing A] (B : ι → Matrix (Fin 2) (Fin 2) A) : Ideal A :=
  Ideal.span {x : A | ∃ g : ι, ∃ i j : Fin 2, B g i j = x}

/-- Unipotent conjugation invariance on `ker(D₁ ⊕ D₂)` under `isNonSplitOnKer I B`. -/
theorem not_split_mod_ideal_of_isNonSplitOnKer {A : Type*} [CommRing A] {I : Ideal A}
    {B : Matrix (Fin 2) (Fin 2) A} (hns : isNonSplitOnKer I B) (U : Matrix (Fin 2) (Fin 2) A) :
    ∃ r : Fin 2, ∃ c : Fin 2,
      Ideal.Quotient.mk I
        ((siegelUnipotent U * upperExtMatrix 1 1 B * siegelUnipotent (-U))
          ⟨r.val, by omega⟩ ⟨c.val + 2, by omega⟩) ≠ 0 := by
  rcases hns with ⟨i, j, hij⟩
  refine ⟨i, j, ?_⟩
  rw [conj_siegelUnipotent_upperExtMatrix]
  have hsub : (1 : Matrix (Fin 2) (Fin 2) A) * U - U * 1 = 0 := by simp
  rw [hsub, sub_zero]
  fin_cases i
  · fin_cases j
    exacts [by simpa [upperExtMatrix, vec4_0, vec4_2] using hij,
      by simpa [upperExtMatrix, vec4_0, vec4_3] using hij]
  · fin_cases j
    exacts [by simpa [upperExtMatrix, vec4_1, vec4_2] using hij,
      by simpa [upperExtMatrix, vec4_1, vec4_3] using hij]

/-- Ribet--Skinner--Urban lattice non-splitness from `cocycleSpanIdeal B ⊔ I = ⊤` (`I ≠ ⊤`). -/
theorem isNonSplitOnKer_of_cocycleSpan_sup_eq_top {ι A : Type*} [CommRing A]
    {I : Ideal A} {B : ι → Matrix (Fin 2) (Fin 2) A}
    (hI : I ≠ ⊤) (hSup : cocycleSpanIdeal B ⊔ I = ⊤) : ∃ g : ι, isNonSplitOnKer I (B g) := by
  by_contra hNoG
  have hle : cocycleSpanIdeal B ≤ I := by
    unfold cocycleSpanIdeal
    rw [Ideal.span_le]
    rintro x ⟨g, i, j, rfl⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by_contra fun hne => hNoG ⟨g, i, j, hne⟩)
  exact hI (by rw [← sup_eq_right.mpr hle, hSup])

/-- End-to-end Skinner--Urban Theorem 12.10 Selmer divisibility transfer:
`selmerGen ∈ I_Eis`, `pAdicL ∣ selmerGen`, and `Module.annihilator A M ≤ Ideal.span {pAdicL}`. -/
theorem skinner_urban_pAdicL_dvd_selmerGen {ι A M : Type*} [CommRing A] [AddCommGroup M]
    [Module A M] (eigCusp eigEis : ℕ → A) (pAdicL selmerGen : A)
    (B : ι → Matrix (Fin 2) (Fin 2) A)
    (surj : M →ₗ[A] A ⧸ eisensteinCongruenceIdeal eigCusp eigEis) (hSurj : Function.Surjective surj)
    (hEisLe : eisensteinCongruenceIdeal eigCusp eigEis ≤ Ideal.span {pAdicL})
    (hCocycleTop : cocycleSpanIdeal B ⊔ eisensteinCongruenceIdeal eigCusp eigEis = ⊤)
    (hAnnCocycle : ∀ g : ι, ∀ i j : Fin 2,
      selmerGen * B g i j ∈ eisensteinCongruenceIdeal eigCusp eigEis) :
    selmerGen ∈ eisensteinCongruenceIdeal eigCusp eigEis ∧
      pAdicL ∣ selmerGen ∧ Module.annihilator A M ≤ Ideal.span {pAdicL} := by
  let IEis := eisensteinCongruenceIdeal eigCusp eigEis
  have hSpanUnion : Ideal.span ({x : A | ∃ g : ι, ∃ i j : Fin 2, B g i j = x} ∪ (IEis : Set A)) =
      ⊤ := by
    rw [Ideal.span_union, Ideal.span_eq]
    exact hCocycleTop
  have hMemEis : selmerGen ∈ IEis := by
    refine mem_ideal_of_span_top_mul hSpanUnion ?_
    rintro x (⟨g, i, j, rfl⟩ | hxEis)
    · rw [mul_comm]
      exact hAnnCocycle g i j
    · exact Ideal.mul_mem_right selmerGen IEis hxEis
  have hAnnLe : Module.annihilator A M ≤ Ideal.span {pAdicL} := by
    intro a ha
    rcases hSurj 1 with ⟨m, hm⟩
    have hsmul : a • (1 : A ⧸ IEis) = 0 := by
      rw [← hm, ← map_smul, Module.mem_annihilator.mp ha m, map_zero]
    exact hEisLe (Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [Algebra.smul_def] using hsmul))
  exact ⟨hMemEis, Ideal.mem_span_singleton.mp (hEisLe hMemEis), hAnnLe⟩

end PaperLib.NumberTheory.EulerSystems.KlingenEisResidue
