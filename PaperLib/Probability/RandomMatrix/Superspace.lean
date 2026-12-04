module

public import PaperLib.Algebra.Superalgebra.Supermatrix.HolomorphicSuperfunction
public import PaperLib.Probability.RandomMatrix.DysonEnsemble
public import PaperLib.Probability.RandomMatrix.SuperbosonizationConst

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Dyson Superspaces, Orthosymplectic Supergroups, and Supersymmetric Wishart Matrices

Foundational superspace geometry and supermatrix algebra across the three Dyson symmetry classes
$\beta \in \{1, 2, 4\}$ under standard Lean axioms:

1. **Charge-conjugation matrices and orthosymplectic supergroups**:
   * `ProbabilityTheory.dysonDualSymplecticForm` and `ProbabilityTheory.dysonSuperChargeMatrix`:
     the block charge-conjugation supermatrix $\widehat{Y}_{\beta, p, q}$ with
     `dysonSuperChargeMatrix_hMul_superTranspose` and `dysonSuperChargeMatrix_conj`.
   * `ProbabilityTheory.IsOrthosymplecticSupermatrix` and
     `ProbabilityTheory.OrthosymplecticSupergroup`: the orthosymplectic/unitary supergroup
     $U^{(\beta)}(p/q)$ equipped with a `Group` structure under `hMul` and `superAdjoint`.
2. **Wick rotation operators**:
   * `ProbabilityTheory.dysonWickDiag` and `ProbabilityTheory.dysonWickCol`: generalized Wick
     rotation supermatrices $\widehat{\Pi}_{\psi}^{(\mathrm{C})} =
     \mathrm{diag}(I_{\gamma_2 c}, e^{i\psi/2} I_{\gamma_1 d})$, with
     `dysonWickCol_zero`, `dysonWickCol_mul_eq_add`, and `dysonWickCol_superAdjoint`.
3. **Rectangular Dyson supermatrices and supersymmetric Wishart matrices**:
   * `ProbabilityTheory.DysonRectBosonCoord`, `ProbabilityTheory.dysonBosonicRectBlock`,
     `ProbabilityTheory.dysonFermionicRectBlock`, `ProbabilityTheory.dysonOddRightBlock`,
     `ProbabilityTheory.dysonOddLeftBlock`, and `ProbabilityTheory.dysonRectSupermatrix`:
     $(\gamma_2 c \mid \gamma_1 d) \times (\gamma_2 a \mid \gamma_1 b)$ rectangular supermatrices
     $\widehat{V}$, with charge-conjugation symmetry `dysonRectSupermatrix_conj_of_ne_two` for
     $\beta \in \{1, 4\}$ and sharpness witness `dysonRectSupermatrix_conj_unitary_ne` at
     $\beta = 2$.
   * `ProbabilityTheory.dysonWishartSupermatrix` and
     `ProbabilityTheory.dysonWickWishartSupermatrix`: supersymmetric Wishart supermatrices
     $\widehat{B} = \tilde{\gamma}^{-1} \widehat{V} \widehat{V}^\dagger$ and their Wick rotations
     $\widehat{B}_\psi$, with self-adjointness and orthosymplectic invariance.
4. **Symmetric and circular superspaces and complex-power superdeterminants**:
   * `ProbabilityTheory.dysonSymmOffDiag`, `ProbabilityTheory.mkDysonSupermatrix`,
     `ProbabilityTheory.dysonHermSupermatrix`, `ProbabilityTheory.dysonShiftedSupermatrix`, and
     `ProbabilityTheory.dysonCircularSupermatrix`: Zirnbauer symmetric and circular supermatrix
     parameterizations $\Sigma_{\beta, cd}^{0(\dagger)}$, $\hat{\rho}$, and
     $\Sigma_{\beta, cd}^{0(\mathrm{c})}$.
   * `ProbabilityTheory.grassmannDetCpow` and `ProbabilityTheory.dysonCircularSdetPow`:
     complex-power superdeterminant evaluation $\mathrm{Sdet}\,\rho^\kappa$ and compatibility
     `grassmannDetCpow_natCast` with integer powers of the determinant.

## References

* F. A. Berezin, *Introduction to Superanalysis*, D. Reidel, Dordrecht (1987).
* M. R. Zirnbauer, "Riemannian symmetric superspaces and their origin in random-matrix theory",
  *J. Math. Phys.* **37** (1996), 4986--5018.
* M. Kieburg, H.-J. Sommers, and T. Guhr, "Comparison of the superbosonization formula and the
  generalized Hubbard-Stratonovich transformation", *J. Phys. A: Math. Theor.* **42** (2009),
  275206.
-/

public section

noncomputable section

open Superalgebra PaperLib.Superalgebra
open scoped BigOperators Matrix

namespace ProbabilityTheory

/-! ### Section 1: Charge-Conjugation Supermatrix and Orthosymplectic Supergroup -/

/-- Dual symplectic form on `Fin (β.gamma1 * q)`: equal to `dysonSymplecticJ q` when $\beta = 1$
and `1` when $\beta \in \{2, 4\}$. -/
def dysonDualSymplecticForm (β : DysonIndex) (q : ℕ) :
    Matrix (Fin (β.gamma1 * q)) (Fin (β.gamma1 * q)) ℂ :=
  if h1 : (β : ℕ) = 1 then
    let e : Fin (2 * q) ≃ Fin (β.gamma1 * q) :=
      finCongr (by simp [DysonIndex.gamma1_def, h1])
    Matrix.reindex e e (dysonSymplecticJ q)
  else 1

theorem dysonDualSymplecticForm_def (β : DysonIndex) (q : ℕ) :
    dysonDualSymplecticForm β q =
      if h1 : (β : ℕ) = 1 then
        let e : Fin (2 * q) ≃ Fin (β.gamma1 * q) :=
          finCongr (by simp [DysonIndex.gamma1_def, h1])
        Matrix.reindex e e (dysonSymplecticJ q)
      else 1 := by rfl

theorem dysonSymplecticForm_mul_transpose (β : DysonIndex) (p : ℕ) :
    dysonSymplecticForm β p * (dysonSymplecticForm β p)ᵀ = 1 := by
  rw [dysonSymplecticForm_transpose]
  split_ifs with h
  · rw [mul_neg, dysonSymplecticForm_sq]
    simp [h]
  · rw [dysonSymplecticForm_def]
    simp [h]

theorem dysonSymplecticForm_transpose_mul (β : DysonIndex) (p : ℕ) :
    (dysonSymplecticForm β p)ᵀ * dysonSymplecticForm β p = 1 := by
  rw [dysonSymplecticForm_transpose]
  split_ifs with h
  · rw [neg_mul, dysonSymplecticForm_sq]
    simp [h]
  · rw [dysonSymplecticForm_def]
    simp [h]

private lemma dysonSymplecticJ_map_star (N : ℕ) :
    (dysonSymplecticJ N).map star = dysonSymplecticJ N := by
  rw [dysonSymplecticJ_def]
  ext i j
  simp only [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.J]
  rcases (dysonSplitEquiv N).symm i with i₁ | i₂ <;>
  rcases (dysonSplitEquiv N).symm j with j₁ | j₂
  · simp
  · simp only [Matrix.fromBlocks_apply₁₂]
    rcases eq_or_ne i₁ j₂ with rfl | hij
    · simp
    · simp [hij]
  · simp only [Matrix.fromBlocks_apply₂₁]
    rcases eq_or_ne i₂ j₁ with rfl | hij
    · simp
    · simp [hij]
  · simp

theorem dysonSymplecticForm_map_star (β : DysonIndex) (p : ℕ) :
    (dysonSymplecticForm β p).map star = dysonSymplecticForm β p := by
  rw [dysonSymplecticForm_def]
  split_ifs with h
  · ext i j
    simp only [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact congrFun (congrFun (dysonSymplecticJ_map_star p) _) _
  · ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij]

@[simp]
theorem dysonDualSymplecticForm_mul_transpose (β : DysonIndex) (q : ℕ) :
    dysonDualSymplecticForm β q * (dysonDualSymplecticForm β q)ᵀ = 1 := by
  rw [dysonDualSymplecticForm_def]
  split_ifs with h1
  · let e : Fin (2 * q) ≃ Fin (β.gamma1 * q) := finCongr (by simp [DysonIndex.gamma1_def, h1])
    rw [Matrix.transpose_reindex, dysonSymplecticJ_transpose,
      show Matrix.reindex e e (dysonSymplecticJ q) =
        Matrix.reindexAlgEquiv ℂ ℂ e (dysonSymplecticJ q) by rw [Matrix.coe_reindexAlgEquiv],
      show Matrix.reindex e e (-dysonSymplecticJ q) =
        Matrix.reindexAlgEquiv ℂ ℂ e (-dysonSymplecticJ q) by rw [Matrix.coe_reindexAlgEquiv],
      ← map_mul, mul_neg, dysonSymplecticJ_sq, neg_neg, map_one]
  · simp

@[simp]
theorem dysonDualSymplecticForm_transpose_mul (β : DysonIndex) (q : ℕ) :
    (dysonDualSymplecticForm β q)ᵀ * dysonDualSymplecticForm β q = 1 := by
  rw [dysonDualSymplecticForm_def]
  split_ifs with h1
  · let e : Fin (2 * q) ≃ Fin (β.gamma1 * q) := finCongr (by simp [DysonIndex.gamma1_def, h1])
    rw [Matrix.transpose_reindex, dysonSymplecticJ_transpose,
      show Matrix.reindex e e (dysonSymplecticJ q) =
        Matrix.reindexAlgEquiv ℂ ℂ e (dysonSymplecticJ q) by rw [Matrix.coe_reindexAlgEquiv],
      show Matrix.reindex e e (-dysonSymplecticJ q) =
        Matrix.reindexAlgEquiv ℂ ℂ e (-dysonSymplecticJ q) by rw [Matrix.coe_reindexAlgEquiv],
      ← map_mul, neg_mul, dysonSymplecticJ_sq, neg_neg, map_one]
  · simp

theorem dysonDualSymplecticForm_map_star (β : DysonIndex) (q : ℕ) :
    (dysonDualSymplecticForm β q).map star = dysonDualSymplecticForm β q := by
  rw [dysonDualSymplecticForm_def]
  split_ifs with h1
  · ext i j
    simp only [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact congrFun (congrFun (dysonSymplecticJ_map_star q) _) _
  · ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij]

private lemma map_evenOfScalar_mul {K : ℕ} {m n r : Type*} [Fintype n]
    (A : Matrix m n ℂ) (B : Matrix n r ℂ) :
    A.map (evenOfScalar K) * B.map (evenOfScalar K) = (A * B).map (evenOfScalar K) := by
  ext i j : 2
  simp only [Matrix.mul_apply, Matrix.map_apply, Submodule.coe_sum, SetLike.GradeZero.coe_mul,
    coe_evenOfScalar, map_sum, map_mul]

private lemma map_evenOfScalar_one {K : ℕ} {m : Type*} [DecidableEq m] :
    (1 : Matrix m m ℂ).map (evenOfScalar K) = 1 := by
  ext i j : 2
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [hij]

private lemma map_evenOfScalar_transpose {K : ℕ} {m n : Type*} (A : Matrix m n ℂ) :
    (A.map (evenOfScalar K))ᵀ = (Aᵀ).map (evenOfScalar K) := by
  ext i j : 2; rfl

private lemma rectSupermatrix_conj_one {K : ℕ} {m n : Type*} [DecidableEq m] [DecidableEq n] :
    (1 : RectSupermatrix (grassmannGrading K) m n m n).conj = 1 := by
  ext i j : 3
  · rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij]
  · simp
  · simp
  · rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij]

private lemma hMul_one_right {K : ℕ} {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₂] [Fintype n₂] [DecidableEq m₂] [DecidableEq n₂]
    (M : RectSupermatrix (grassmannGrading K) m₁ n₁ m₂ n₂) :
    M.hMul (1 : RectSupermatrix (grassmannGrading K) m₂ n₂ m₂ n₂) = M :=
  RectSupermatrix.toMatrix_injective <| by
    rw [RectSupermatrix.toMatrix_hMul, RectSupermatrix.toMatrix_one, Matrix.mul_one]

private lemma one_hMul_left {K : ℕ} {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [DecidableEq m₁] [DecidableEq n₁]
    (M : RectSupermatrix (grassmannGrading K) m₁ n₁ m₂ n₂) :
    (1 : RectSupermatrix (grassmannGrading K) m₁ n₁ m₁ n₁).hMul M = M :=
  RectSupermatrix.toMatrix_injective <| by
    rw [RectSupermatrix.toMatrix_hMul, RectSupermatrix.toMatrix_one, Matrix.one_mul]

/-- Block-diagonal Dyson charge-conjugation supermatrix $\widehat{Y}_{\beta, p, q}$ of size
$(\gamma_2(\beta) p \mid \gamma_1(\beta) q)$ over `ComplexGrassmannAlgebra K`. -/
def dysonSuperChargeMatrix (β : DysonIndex) (p q K : ℕ) :
    RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * p)) (Fin (β.gamma1 * q))
      (Fin (β.gamma2 * p)) (Fin (β.gamma1 * q)) where
  P := (dysonSymplecticForm β p)ᵀ.map (evenOfScalar K)
  Q := 0
  R := 0
  S := (dysonDualSymplecticForm β q)ᵀ.map (evenOfScalar K)

theorem dysonSuperChargeMatrix_def (β : DysonIndex) (p q K : ℕ) :
    dysonSuperChargeMatrix β p q K =
      ⟨(dysonSymplecticForm β p)ᵀ.map (evenOfScalar K), 0, 0,
       (dysonDualSymplecticForm β q)ᵀ.map (evenOfScalar K)⟩ := by rfl

@[simp]
theorem dysonSuperChargeMatrix_hMul_superTranspose (β : DysonIndex) (p q K : ℕ) :
    (dysonSuperChargeMatrix β p q K).hMul (dysonSuperChargeMatrix β p q K).superTranspose = 1 := by
  rw [dysonSuperChargeMatrix_def]
  ext i j : 2
  · simp only [RectSupermatrix.hMul_P, RectSupermatrix.superTranspose_P, oddMulOdd_zero_left,
      add_zero, map_evenOfScalar_transpose, Matrix.transpose_transpose, map_evenOfScalar_mul,
      dysonSymplecticForm_transpose_mul, map_evenOfScalar_one, RectSupermatrix.one_P]
  · simp
  · simp
  · simp only [RectSupermatrix.hMul_S, RectSupermatrix.superTranspose_S, oddMulOdd_zero_left,
      zero_add, map_evenOfScalar_transpose, Matrix.transpose_transpose, map_evenOfScalar_mul,
      dysonDualSymplecticForm_transpose_mul, map_evenOfScalar_one, RectSupermatrix.one_S]

@[simp]
theorem superTranspose_hMul_dysonSuperChargeMatrix (β : DysonIndex) (p q K : ℕ) :
    (dysonSuperChargeMatrix β p q K).superTranspose.hMul (dysonSuperChargeMatrix β p q K) = 1 := by
  rw [dysonSuperChargeMatrix_def]
  ext i j : 2
  · simp only [RectSupermatrix.hMul_P, RectSupermatrix.superTranspose_P, oddMulOdd_zero_right,
      add_zero, map_evenOfScalar_transpose, Matrix.transpose_transpose, map_evenOfScalar_mul,
      dysonSymplecticForm_mul_transpose, map_evenOfScalar_one, RectSupermatrix.one_P]
  · simp
  · simp
  · simp only [RectSupermatrix.hMul_S, RectSupermatrix.superTranspose_S, oddMulOdd_zero_right,
      zero_add, map_evenOfScalar_transpose, Matrix.transpose_transpose, map_evenOfScalar_mul,
      dysonDualSymplecticForm_mul_transpose, map_evenOfScalar_one, RectSupermatrix.one_S]

@[simp]
theorem dysonSuperChargeMatrix_conj (β : DysonIndex) (p q K : ℕ) :
    (dysonSuperChargeMatrix β p q K).conj = dysonSuperChargeMatrix β p q K := by
  ext i j : 3
  · simp only [RectSupermatrix.conj_P_apply, dysonSuperChargeMatrix_def, Matrix.map_apply,
      Matrix.transpose_apply, coe_evenOfScalar, Algebra.algebraMap_eq_smul_one,
      SuperStarAlgebra.superStar_smul, SuperStarAlgebra.superStar_one]
    have hstar := congrFun (congrFun (dysonSymplecticForm_map_star β p) j) i
    simp only [Matrix.map_apply] at hstar
    rw [hstar]
  · simp [dysonSuperChargeMatrix_def]
  · simp [dysonSuperChargeMatrix_def]
  · simp only [RectSupermatrix.conj_S_apply, dysonSuperChargeMatrix_def, Matrix.map_apply,
      Matrix.transpose_apply, coe_evenOfScalar, Algebra.algebraMap_eq_smul_one,
      SuperStarAlgebra.superStar_smul, SuperStarAlgebra.superStar_one]
    have hstar := congrFun (congrFun (dysonDualSymplecticForm_map_star β q) j) i
    simp only [Matrix.map_apply] at hstar
    rw [hstar]

/-- Entrywise second-kind conjugation preserves `hMul` on `RectSupermatrix`. -/
theorem rectSupermatrix_conj_hMul {K : ℕ} {m₁ n₁ m₂ n₂ m₃ n₃ : Type*} [Fintype m₂] [Fintype n₂]
    (M : RectSupermatrix (grassmannGrading K) m₁ n₁ m₂ n₂)
    (N : RectSupermatrix (grassmannGrading K) m₂ n₂ m₃ n₃) :
    (M.hMul N).conj = M.conj.hMul N.conj := by
  ext i j : 3 <;>
    simp [RectSupermatrix.hMul_def, Matrix.mul_apply, coe_oddMulOdd_apply,
      coe_evenOddMulLeft_apply, coe_evenOddMulRight_apply, superStar_sum]

/-- Predicate characterizing elements $U \in U^{(\beta)}(p/q)$ of the Dyson orthosymplectic /
unitary supergroup over `ComplexGrassmannAlgebra K`. -/
def IsOrthosymplecticSupermatrix (β : DysonIndex) (p q K : ℕ)
    (U : RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * p)) (Fin (β.gamma1 * q))
      (Fin (β.gamma2 * p)) (Fin (β.gamma1 * q))) : Prop :=
  U.hMul U.superAdjoint = 1 ∧
    U.superAdjoint.hMul U = 1 ∧
    ((β : ℕ) ≠ 2 → U.conj =
      (dysonSuperChargeMatrix β p q K).hMul
        (U.hMul (dysonSuperChargeMatrix β p q K).superTranspose))

theorem isOrthosymplecticSupermatrix_def (β : DysonIndex) (p q K : ℕ)
    (U : RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * p)) (Fin (β.gamma1 * q))
      (Fin (β.gamma2 * p)) (Fin (β.gamma1 * q))) :
    IsOrthosymplecticSupermatrix β p q K U ↔
      U.hMul U.superAdjoint = 1 ∧
        U.superAdjoint.hMul U = 1 ∧
        ((β : ℕ) ≠ 2 → U.conj =
          (dysonSuperChargeMatrix β p q K).hMul
            (U.hMul (dysonSuperChargeMatrix β p q K).superTranspose)) := Iff.rfl

theorem isOrthosymplecticSupermatrix_one (β : DysonIndex) (p q K : ℕ) :
    IsOrthosymplecticSupermatrix β p q K 1 := by
  have h1mul : ∀ M : RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * p)) (Fin (β.gamma1 * q))
      (Fin (β.gamma2 * p)) (Fin (β.gamma1 * q)),
      (1 : RectSupermatrix (grassmannGrading K) _ _ _ _).hMul M = M := fun M ↦ by
    rw [← RectSupermatrix.mul_eq_hMul, one_mul]
  refine ⟨by rw [RectSupermatrix.superAdjoint_one, h1mul],
    by rw [RectSupermatrix.superAdjoint_one, h1mul], fun _ ↦ ?_⟩
  rw [rectSupermatrix_conj_one, h1mul, dysonSuperChargeMatrix_hMul_superTranspose]

theorem isOrthosymplecticSupermatrix_hMul {β : DysonIndex} {p q K : ℕ}
    {U₁ U₂ : RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * p)) (Fin (β.gamma1 * q))
      (Fin (β.gamma2 * p)) (Fin (β.gamma1 * q))}
    (h₁ : IsOrthosymplecticSupermatrix β p q K U₁)
    (h₂ : IsOrthosymplecticSupermatrix β p q K U₂) :
    IsOrthosymplecticSupermatrix β p q K (U₁.hMul U₂) := by
  refine ⟨?_, ?_, fun hβ ↦ ?_⟩
  · rw [RectSupermatrix.superAdjoint_hMul, ← RectSupermatrix.hMul_assoc,
      RectSupermatrix.hMul_assoc U₁ U₂ U₂.superAdjoint, h₂.1,
      ← RectSupermatrix.mul_eq_hMul U₁ 1, mul_one, h₁.1]
  · rw [RectSupermatrix.superAdjoint_hMul, ← RectSupermatrix.hMul_assoc,
      RectSupermatrix.hMul_assoc U₂.superAdjoint U₁.superAdjoint U₁, h₁.2.1,
      ← RectSupermatrix.mul_eq_hMul U₂.superAdjoint 1, mul_one, h₂.2.1]
  · rw [rectSupermatrix_conj_hMul, h₁.2.2 hβ, h₂.2.2 hβ,
      RectSupermatrix.hMul_assoc (dysonSuperChargeMatrix β p q K),
      ← RectSupermatrix.hMul_assoc (U₁.hMul _),
      RectSupermatrix.hMul_assoc U₁ _ (dysonSuperChargeMatrix β p q K),
      superTranspose_hMul_dysonSuperChargeMatrix,
      ← RectSupermatrix.mul_eq_hMul U₁ 1, mul_one,
      RectSupermatrix.hMul_assoc U₁ U₂]

theorem isOrthosymplecticSupermatrix_superAdjoint {β : DysonIndex} {p q K : ℕ}
    {U : RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * p)) (Fin (β.gamma1 * q))
      (Fin (β.gamma2 * p)) (Fin (β.gamma1 * q))}
    (hU : IsOrthosymplecticSupermatrix β p q K U) :
    IsOrthosymplecticSupermatrix β p q K U.superAdjoint := by
  refine ⟨by simpa using hU.2.1, by simpa using hU.1, fun hβ ↦ ?_⟩
  let W := (dysonSuperChargeMatrix β p q K).hMul
    (U.superAdjoint.hMul (dysonSuperChargeMatrix β p q K).superTranspose)
  have hL : U.superAdjoint.conj.hMul U.conj = 1 := by
    rw [← rectSupermatrix_conj_hMul, hU.2.1, rectSupermatrix_conj_one]
  have hUconj_inv : U.conj.hMul W = 1 := by
    rw [hU.2.2 hβ]
    change ((dysonSuperChargeMatrix β p q K).hMul
      (U.hMul (dysonSuperChargeMatrix β p q K).superTranspose)).hMul
      ((dysonSuperChargeMatrix β p q K).hMul
        (U.superAdjoint.hMul (dysonSuperChargeMatrix β p q K).superTranspose)) = 1
    rw [RectSupermatrix.hMul_assoc (dysonSuperChargeMatrix β p q K),
      ← RectSupermatrix.hMul_assoc (U.hMul _),
      RectSupermatrix.hMul_assoc U _ (dysonSuperChargeMatrix β p q K),
      superTranspose_hMul_dysonSuperChargeMatrix,
      ← RectSupermatrix.mul_eq_hMul U 1, mul_one,
      ← RectSupermatrix.hMul_assoc U U.superAdjoint, hU.1,
      ← RectSupermatrix.mul_eq_hMul 1 _, one_mul,
      dysonSuperChargeMatrix_hMul_superTranspose]
  have heq : (U.superAdjoint.conj.hMul U.conj).hMul W =
      (1 : RectSupermatrix (grassmannGrading K) _ _ _ _).hMul W :=
    congrArg (fun X ↦ X.hMul W) hL
  rw [RectSupermatrix.hMul_assoc, hUconj_inv,
    ← RectSupermatrix.mul_eq_hMul U.superAdjoint.conj 1, mul_one,
    ← RectSupermatrix.mul_eq_hMul 1 W, one_mul] at heq
  exact heq

/-- The Dyson orthosymplectic / unitary supergroup $U^{(\beta)}(p/q)$ over
`ComplexGrassmannAlgebra K`. -/
abbrev OrthosymplecticSupergroup (β : DysonIndex) (p q K : ℕ) : Type :=
  {U : RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * p)) (Fin (β.gamma1 * q))
      (Fin (β.gamma2 * p)) (Fin (β.gamma1 * q)) //
    IsOrthosymplecticSupermatrix β p q K U}

namespace OrthosymplecticSupergroup

variable {β : DysonIndex} {p q K : ℕ}

@[ext]
theorem ext {U₁ U₂ : OrthosymplecticSupergroup β p q K}
    (h : U₁.val = U₂.val) : U₁ = U₂ :=
  Subtype.ext h

instance instOne : One (OrthosymplecticSupergroup β p q K) :=
  ⟨⟨1, isOrthosymplecticSupermatrix_one β p q K⟩⟩

instance instInhabited : Inhabited (OrthosymplecticSupergroup β p q K) := ⟨1⟩

instance instMul : Mul (OrthosymplecticSupergroup β p q K) :=
  ⟨fun U₁ U₂ ↦ ⟨U₁.val.hMul U₂.val, isOrthosymplecticSupermatrix_hMul U₁.prop U₂.prop⟩⟩

instance instInv : Inv (OrthosymplecticSupergroup β p q K) :=
  ⟨fun U ↦ ⟨U.val.superAdjoint, isOrthosymplecticSupermatrix_superAdjoint U.prop⟩⟩

@[simp] theorem coe_one : (1 : OrthosymplecticSupergroup β p q K).val = 1 := by rfl

@[simp] theorem coe_mul (U₁ U₂ : OrthosymplecticSupergroup β p q K) :
    (U₁ * U₂ : OrthosymplecticSupergroup β p q K).val = U₁.val.hMul U₂.val := by rfl

@[simp] theorem coe_inv (U : OrthosymplecticSupergroup β p q K) :
    (U⁻¹ : OrthosymplecticSupergroup β p q K).val = U.val.superAdjoint := by rfl

instance instGroup : Group (OrthosymplecticSupergroup β p q K) where
  mul_assoc U₁ U₂ U₃ := Subtype.ext (RectSupermatrix.hMul_assoc U₁.val U₂.val U₃.val)
  one_mul U := Subtype.ext (by
    change (1 : RectSupermatrix (grassmannGrading K) _ _ _ _).hMul U.val = U.val
    rw [← RectSupermatrix.mul_eq_hMul, one_mul])
  mul_one U := Subtype.ext (by
    change U.val.hMul (1 : RectSupermatrix (grassmannGrading K) _ _ _ _) = U.val
    rw [← RectSupermatrix.mul_eq_hMul, mul_one])
  inv_mul_cancel U := Subtype.ext (((isOrthosymplecticSupermatrix_def β p q K U.val).mp U.prop).2.1)

end OrthosymplecticSupergroup

/-! ### Section 2: Generalized Wick Rotation Operators -/

/-- Block-diagonal generalized Wick rotation supermatrix $\mathrm{diag}(I_m, \lambda I_n)$ over
`ComplexGrassmannAlgebra K`. -/
def dysonWickDiag (m n K : ℕ) (phase : ℂ) :
    RectSupermatrix (grassmannGrading K) (Fin m) (Fin n) (Fin m) (Fin n) where
  P := 1
  Q := 0
  R := 0
  S := (phase • (1 : Matrix (Fin n) (Fin n) ℂ)).map (evenOfScalar K)

theorem dysonWickDiag_def (m n K : ℕ) (phase : ℂ) :
    dysonWickDiag m n K phase =
      ⟨1, 0, 0, (phase • (1 : Matrix (Fin n) (Fin n) ℂ)).map (evenOfScalar K)⟩ := by rfl

/-- Column/superspace Wick rotation operator
$\widehat{\Pi}_{\psi}^{(\mathrm{C})} =
\mathrm{diag}(I_{\gamma_2 c}, e^{i\psi/2} I_{\gamma_1 d})$. -/
def dysonWickCol (β : DysonIndex) (c d K : ℕ) (ψ : ℝ) :
    RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d)) :=
  dysonWickDiag (β.gamma2 * c) (β.gamma1 * d) K (Complex.exp (Complex.I * (ψ : ℂ) / 2))

theorem dysonWickCol_def (β : DysonIndex) (c d K : ℕ) (ψ : ℝ) :
    dysonWickCol β c d K ψ =
      dysonWickDiag (β.gamma2 * c) (β.gamma1 * d) K
        (Complex.exp (Complex.I * (ψ : ℂ) / 2)) := by rfl

@[simp]
theorem dysonWickCol_zero (β : DysonIndex) (c d K : ℕ) :
    dysonWickCol β c d K 0 = 1 := by
  rw [dysonWickCol_def, dysonWickDiag_def]
  ext i j : 2
  · rfl
  · rfl
  · rfl
  · change (((Complex.exp (Complex.I * ((0 : ℝ) : ℂ) / 2)) •
        (1 : Matrix (Fin (β.gamma1 * d)) (Fin (β.gamma1 * d)) ℂ)).map (evenOfScalar K)) i j =
      (1 : Matrix (Fin (β.gamma1 * d)) (Fin (β.gamma1 * d)) ↥(grassmannGrading K 0)) i j
    simp only [Complex.ofReal_zero, mul_zero, zero_div, Complex.exp_zero, one_smul]
    rw [map_evenOfScalar_one]

theorem dysonWickCol_mul_eq_add (β : DysonIndex) (c d K : ℕ) (ψ₁ ψ₂ : ℝ) :
    (dysonWickCol β c d K ψ₁).hMul (dysonWickCol β c d K ψ₂) =
      dysonWickCol β c d K (ψ₁ + ψ₂) := by
  rw [dysonWickCol_def, dysonWickCol_def, dysonWickCol_def,
    dysonWickDiag_def, dysonWickDiag_def, dysonWickDiag_def]
  ext i j : 2
  · simp
  · simp
  · simp
  · simp only [RectSupermatrix.hMul_S, oddMulOdd_zero_left, zero_add, map_evenOfScalar_mul,
      smul_mul_smul, mul_one, ← Complex.exp_add]
    congr 3
    push_cast
    ring

theorem dysonWickCol_superAdjoint (β : DysonIndex) (c d K : ℕ) (ψ : ℝ) :
    (dysonWickCol β c d K ψ).superAdjoint = dysonWickCol β c d K (-ψ) := by
  ext i j : 3
  · rcases eq_or_ne i j with rfl | hij
    · simp [dysonWickCol_def, dysonWickDiag_def]
    · simp [dysonWickCol_def, dysonWickDiag_def, hij, hij.symm]
  · simp [dysonWickCol_def, dysonWickDiag_def]
  · simp [dysonWickCol_def, dysonWickDiag_def]
  · simp only [RectSupermatrix.superAdjoint_S_apply, dysonWickCol_def, dysonWickDiag_def,
      Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, coe_evenOfScalar,
      Algebra.algebraMap_eq_smul_one, SuperStarAlgebra.superStar_smul,
      SuperStarAlgebra.superStar_one]
    rcases eq_or_ne i j with rfl | hij
    · simp only [Matrix.one_apply_eq, mul_one]
      congr 1
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp [map_ofNat, neg_div]
    · simp [hij, hij.symm]

/-! ### Section 3: Rectangular Dyson Supermatrices and Wishart Supermatrices -/

/-- Real bosonic coordinate space $\mathbb{R}^{\beta a c} \times \mathbb{R}^{(4/\beta) b d}$
of rectangular $(\gamma_2 c \mid \gamma_1 d) \times (\gamma_2 a \mid \gamma_1 b)$ Dyson
supermatrices. -/
abbrev DysonRectBosonCoord (β : DysonIndex) (a b c d : ℕ) : Type :=
  (Fin a → Fin c → Fin β → ℝ) × (Fin b → Fin d → Fin β.dual → ℝ)

/-- Top-left bosonic rectangular block `Matrix (Fin (β.gamma2 * r)) (Fin (β.gamma2 * s)) ℂ` built
from real coordinates `u : Fin s → Fin r → Fin β → ℝ`. -/
def dysonBosonicRectBlock (β : DysonIndex) (r s : ℕ)
    (u : Fin s → Fin r → Fin β → ℝ) :
    Matrix (Fin (β.gamma2 * r)) (Fin (β.gamma2 * s)) ℂ :=
  if h1 : (β : ℕ) = 1 then
    let er : Fin r ≃ Fin (β.gamma2 * r) := finCongr (by simp [DysonIndex.gamma2_def, h1])
    let es : Fin s ≃ Fin (β.gamma2 * s) := finCongr (by simp [DysonIndex.gamma2_def, h1])
    Matrix.reindex er es (Matrix.of fun n j ↦ (u j n ⟨0, by omega⟩ : ℂ))
  else if h2 : (β : ℕ) = 2 then
    let er : Fin r ≃ Fin (β.gamma2 * r) := finCongr (by simp [DysonIndex.gamma2_def, h2])
    let es : Fin s ≃ Fin (β.gamma2 * s) := finCongr (by simp [DysonIndex.gamma2_def, h2])
    Matrix.reindex er es (Matrix.of fun n j ↦
      (u j n ⟨0, by omega⟩ : ℂ) - Complex.I * (u j n ⟨1, by omega⟩ : ℂ))
  else
    have h4 : (β : ℕ) = 4 := by rcases β.2 with h | h | h <;> omega
    let er : Fin r ⊕ Fin r ≃ Fin (β.gamma2 * r) :=
      (dysonSplitEquiv r).trans (finCongr (by simp [DysonIndex.gamma2_def, h4]))
    let es : Fin s ⊕ Fin s ≃ Fin (β.gamma2 * s) :=
      (dysonSplitEquiv s).trans (finCongr (by simp [DysonIndex.gamma2_def, h4]))
    let z1 : Matrix (Fin r) (Fin s) ℂ :=
      Matrix.of fun n j ↦ (u j n ⟨0, by omega⟩ : ℂ) + Complex.I * (u j n ⟨1, by omega⟩ : ℂ)
    let z2 : Matrix (Fin r) (Fin s) ℂ :=
      Matrix.of fun n j ↦ (u j n ⟨2, by omega⟩ : ℂ) + Complex.I * (u j n ⟨3, by omega⟩ : ℂ)
    Matrix.reindex er es (Matrix.fromBlocks (z1.map star) (z2.map star) (-z2) z1)

theorem dysonBosonicRectBlock_def (β : DysonIndex) (r s : ℕ)
    (u : Fin s → Fin r → Fin β → ℝ) :
    dysonBosonicRectBlock β r s u =
      if h1 : (β : ℕ) = 1 then
        let er : Fin r ≃ Fin (β.gamma2 * r) := finCongr (by simp [DysonIndex.gamma2_def, h1])
        let es : Fin s ≃ Fin (β.gamma2 * s) := finCongr (by simp [DysonIndex.gamma2_def, h1])
        Matrix.reindex er es (Matrix.of fun n j ↦ (u j n ⟨0, by omega⟩ : ℂ))
      else if h2 : (β : ℕ) = 2 then
        let er : Fin r ≃ Fin (β.gamma2 * r) := finCongr (by simp [DysonIndex.gamma2_def, h2])
        let es : Fin s ≃ Fin (β.gamma2 * s) := finCongr (by simp [DysonIndex.gamma2_def, h2])
        Matrix.reindex er es (Matrix.of fun n j ↦
          (u j n ⟨0, by omega⟩ : ℂ) - Complex.I * (u j n ⟨1, by omega⟩ : ℂ))
      else
        have h4 : (β : ℕ) = 4 := by rcases β.2 with h | h | h <;> omega
        let er : Fin r ⊕ Fin r ≃ Fin (β.gamma2 * r) :=
          (dysonSplitEquiv r).trans (finCongr (by simp [DysonIndex.gamma2_def, h4]))
        let es : Fin s ⊕ Fin s ≃ Fin (β.gamma2 * s) :=
          (dysonSplitEquiv s).trans (finCongr (by simp [DysonIndex.gamma2_def, h4]))
        let z1 : Matrix (Fin r) (Fin s) ℂ :=
          Matrix.of fun n j ↦ (u j n ⟨0, by omega⟩ : ℂ) + Complex.I * (u j n ⟨1, by omega⟩ : ℂ)
        let z2 : Matrix (Fin r) (Fin s) ℂ :=
          Matrix.of fun n j ↦ (u j n ⟨2, by omega⟩ : ℂ) + Complex.I * (u j n ⟨3, by omega⟩ : ℂ)
        Matrix.reindex er es (Matrix.fromBlocks (z1.map star) (z2.map star) (-z2) z1) := by rfl

/-- Bottom-right bosonic rectangular block `Matrix (Fin (β.gamma1 * d)) (Fin (β.gamma1 * b)) ℂ`
built from real coordinates `v : Fin b → Fin d → Fin β.dual → ℝ`. -/
def dysonFermionicRectBlock (β : DysonIndex) (d b : ℕ)
    (v : Fin b → Fin d → Fin β.dual → ℝ) :
    Matrix (Fin (β.gamma1 * d)) (Fin (β.gamma1 * b)) ℂ :=
  if h1 : (β : ℕ) = 1 then
    have hd4 : (β.dual : ℕ) = 4 := by rw [DysonIndex.dual_def, h1]
    let ed : Fin d ⊕ Fin d ≃ Fin (β.gamma1 * d) :=
      (dysonSplitEquiv d).trans (finCongr (by simp [DysonIndex.gamma1_def, h1]))
    let eb : Fin b ⊕ Fin b ≃ Fin (β.gamma1 * b) :=
      (dysonSplitEquiv b).trans (finCongr (by simp [DysonIndex.gamma1_def, h1]))
    let z1 : Matrix (Fin d) (Fin b) ℂ :=
      Matrix.of fun n j ↦ (v j n ⟨0, by omega⟩ : ℂ) + Complex.I * (v j n ⟨1, by omega⟩ : ℂ)
    let z2 : Matrix (Fin d) (Fin b) ℂ :=
      Matrix.of fun n j ↦ (v j n ⟨2, by omega⟩ : ℂ) + Complex.I * (v j n ⟨3, by omega⟩ : ℂ)
    Matrix.reindex ed eb (Matrix.fromBlocks (z1.map star) (z2.map star) (-z2) z1)
  else if h2 : (β : ℕ) = 2 then
    have hd2 : (β.dual : ℕ) = 2 := by rw [DysonIndex.dual_def, h2]
    let ed : Fin d ≃ Fin (β.gamma1 * d) := finCongr (by simp [DysonIndex.gamma1_def, h1])
    let eb : Fin b ≃ Fin (β.gamma1 * b) := finCongr (by simp [DysonIndex.gamma1_def, h1])
    Matrix.reindex ed eb (Matrix.of fun n j ↦
      (v j n ⟨0, by omega⟩ : ℂ) - Complex.I * (v j n ⟨1, by omega⟩ : ℂ))
  else
    have h4 : (β : ℕ) = 4 := by rcases β.2 with h | h | h <;> omega
    have hd1 : (β.dual : ℕ) = 1 := by rw [DysonIndex.dual_def, h4]
    let ed : Fin d ≃ Fin (β.gamma1 * d) := finCongr (by simp [DysonIndex.gamma1_def, h1])
    let eb : Fin b ≃ Fin (β.gamma1 * b) := finCongr (by simp [DysonIndex.gamma1_def, h1])
    Matrix.reindex ed eb (Matrix.of fun n j ↦ (v j n ⟨0, by omega⟩ : ℂ))

theorem dysonFermionicRectBlock_def (β : DysonIndex) (d b : ℕ)
    (v : Fin b → Fin d → Fin β.dual → ℝ) :
    dysonFermionicRectBlock β d b v =
      if h1 : (β : ℕ) = 1 then
        have hd4 : (β.dual : ℕ) = 4 := by rw [DysonIndex.dual_def, h1]
        let ed : Fin d ⊕ Fin d ≃ Fin (β.gamma1 * d) :=
          (dysonSplitEquiv d).trans (finCongr (by simp [DysonIndex.gamma1_def, h1]))
        let eb : Fin b ⊕ Fin b ≃ Fin (β.gamma1 * b) :=
          (dysonSplitEquiv b).trans (finCongr (by simp [DysonIndex.gamma1_def, h1]))
        let z1 : Matrix (Fin d) (Fin b) ℂ :=
          Matrix.of fun n j ↦ (v j n ⟨0, by omega⟩ : ℂ) + Complex.I * (v j n ⟨1, by omega⟩ : ℂ)
        let z2 : Matrix (Fin d) (Fin b) ℂ :=
          Matrix.of fun n j ↦ (v j n ⟨2, by omega⟩ : ℂ) + Complex.I * (v j n ⟨3, by omega⟩ : ℂ)
        Matrix.reindex ed eb (Matrix.fromBlocks (z1.map star) (z2.map star) (-z2) z1)
      else if h2 : (β : ℕ) = 2 then
        have hd2 : (β.dual : ℕ) = 2 := by rw [DysonIndex.dual_def, h2]
        let ed : Fin d ≃ Fin (β.gamma1 * d) := finCongr (by simp [DysonIndex.gamma1_def, h1])
        let eb : Fin b ≃ Fin (β.gamma1 * b) := finCongr (by simp [DysonIndex.gamma1_def, h1])
        Matrix.reindex ed eb (Matrix.of fun n j ↦
          (v j n ⟨0, by omega⟩ : ℂ) - Complex.I * (v j n ⟨1, by omega⟩ : ℂ))
      else
        have h4 : (β : ℕ) = 4 := by rcases β.2 with h | h | h <;> omega
        have hd1 : (β.dual : ℕ) = 1 := by rw [DysonIndex.dual_def, h4]
        let ed : Fin d ≃ Fin (β.gamma1 * d) := finCongr (by simp [DysonIndex.gamma1_def, h1])
        let eb : Fin b ≃ Fin (β.gamma1 * b) := finCongr (by simp [DysonIndex.gamma1_def, h1])
        Matrix.reindex ed eb (Matrix.of fun n j ↦ (v j n ⟨0, by omega⟩ : ℂ)) := by rfl

private lemma quat_block_map_star {r s : ℕ} (z1 z2 : Matrix (Fin r) (Fin s) ℂ) :
    Matrix.J (Fin r) ℂ * Matrix.fromBlocks (z1.map star) (z2.map star) (-z2) z1 *
      (Matrix.J (Fin s) ℂ)ᵀ =
      (Matrix.fromBlocks (z1.map star) (z2.map star) (-z2) z1).map star := by
  simp only [Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_map]
  refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> simp

theorem dysonBosonicRectBlock_map_star_of_ne_two {β : DysonIndex} (hβ : (β : ℕ) ≠ 2) (r s : ℕ)
    (u : Fin s → Fin r → Fin β → ℝ) :
    (dysonBosonicRectBlock β r s u).map star =
      dysonSymplecticForm β r * dysonBosonicRectBlock β r s u *
        (dysonSymplecticForm β s)ᵀ := by
  rcases β.eq_cases with rfl | rfl | rfl
  · ext i j
    simp [dysonBosonicRectBlock, dysonSymplecticForm_orthogonal]
  · exact absurd rfl hβ
  · have h4 : (DysonIndex.symplectic : ℕ) = 4 := rfl
    let er : Fin r ⊕ Fin r ≃ Fin (DysonIndex.symplectic.gamma2 * r) :=
      (dysonSplitEquiv r).trans (finCongr (by rw [DysonIndex.gamma2_symplectic]))
    let es : Fin s ⊕ Fin s ≃ Fin (DysonIndex.symplectic.gamma2 * s) :=
      (dysonSplitEquiv s).trans (finCongr (by rw [DysonIndex.gamma2_symplectic]))
    let z1 : Matrix (Fin r) (Fin s) ℂ :=
      Matrix.of fun n j ↦
        (u j n ⟨0, by rw [h4]; omega⟩ : ℂ) + Complex.I * (u j n ⟨1, by rw [h4]; omega⟩ : ℂ)
    let z2 : Matrix (Fin r) (Fin s) ℂ :=
      Matrix.of fun n j ↦
        (u j n ⟨2, by rw [h4]; omega⟩ : ℂ) + Complex.I * (u j n ⟨3, by rw [h4]; omega⟩ : ℂ)
    let M := Matrix.fromBlocks (z1.map star) (z2.map star) (-z2) z1
    have hM : dysonBosonicRectBlock DysonIndex.symplectic r s u = Matrix.reindex er es M := by
      ext i j; simp [dysonBosonicRectBlock, er, es, M, z1, z2]
    have hJr : dysonSymplecticForm DysonIndex.symplectic r =
        Matrix.reindex er er (Matrix.J (Fin r) ℂ) := by
      ext i j; simp [dysonSymplecticForm_def, dysonSymplecticJ_def, er]
    have hJs' : dysonSymplecticForm DysonIndex.symplectic s =
        Matrix.reindex es es (Matrix.J (Fin s) ℂ) := by
      ext i j; simp [dysonSymplecticForm_def, dysonSymplecticJ_def, es]
    have hJs : (dysonSymplecticForm DysonIndex.symplectic s)ᵀ =
        Matrix.reindex es es ((Matrix.J (Fin s) ℂ)ᵀ) := by
      rw [hJs', Matrix.transpose_reindex]
    rw [hM, hJr, hJs]
    change (M.map star).submatrix er.symm es.symm =
      (Matrix.J (Fin r) ℂ).submatrix er.symm er.symm *
        M.submatrix er.symm es.symm *
        ((Matrix.J (Fin s) ℂ)ᵀ).submatrix es.symm es.symm
    rw [Matrix.submatrix_mul_equiv _ _ _ er.symm _,
      Matrix.submatrix_mul_equiv _ _ _ es.symm _,
      quat_block_map_star]

theorem dysonFermionicRectBlock_map_star_of_ne_two {β : DysonIndex} (hβ : (β : ℕ) ≠ 2) (d b : ℕ)
    (v : Fin b → Fin d → Fin β.dual → ℝ) :
    (dysonFermionicRectBlock β d b v).map star =
      dysonDualSymplecticForm β d * dysonFermionicRectBlock β d b v *
        (dysonDualSymplecticForm β b)ᵀ := by
  rcases β.eq_cases with rfl | rfl | rfl
  · have hd4 : (DysonIndex.orthogonal.dual : ℕ) = 4 := by
      rw [DysonIndex.dual_def, DysonIndex.orthogonal_val]
    let ed : Fin d ⊕ Fin d ≃ Fin (DysonIndex.orthogonal.gamma1 * d) :=
      (dysonSplitEquiv d).trans (finCongr (by rw [DysonIndex.gamma1_orthogonal]))
    let eb : Fin b ⊕ Fin b ≃ Fin (DysonIndex.orthogonal.gamma1 * b) :=
      (dysonSplitEquiv b).trans (finCongr (by rw [DysonIndex.gamma1_orthogonal]))
    let z1 : Matrix (Fin d) (Fin b) ℂ :=
      Matrix.of fun n j ↦
        (v j n ⟨0, by rw [hd4]; omega⟩ : ℂ) + Complex.I * (v j n ⟨1, by rw [hd4]; omega⟩ : ℂ)
    let z2 : Matrix (Fin d) (Fin b) ℂ :=
      Matrix.of fun n j ↦
        (v j n ⟨2, by rw [hd4]; omega⟩ : ℂ) + Complex.I * (v j n ⟨3, by rw [hd4]; omega⟩ : ℂ)
    let M := Matrix.fromBlocks (z1.map star) (z2.map star) (-z2) z1
    have hM : dysonFermionicRectBlock DysonIndex.orthogonal d b v = Matrix.reindex ed eb M := by
      ext i j; simp [dysonFermionicRectBlock, ed, eb, M, z1, z2]
    have hJd : dysonDualSymplecticForm DysonIndex.orthogonal d =
        Matrix.reindex ed ed (Matrix.J (Fin d) ℂ) := by
      ext i j; simp [dysonDualSymplecticForm_def, dysonSymplecticJ_def, ed]
    have hJb' : dysonDualSymplecticForm DysonIndex.orthogonal b =
        Matrix.reindex eb eb (Matrix.J (Fin b) ℂ) := by
      ext i j; simp [dysonDualSymplecticForm_def, dysonSymplecticJ_def, eb]
    have hJb : (dysonDualSymplecticForm DysonIndex.orthogonal b)ᵀ =
        Matrix.reindex eb eb ((Matrix.J (Fin b) ℂ)ᵀ) := by
      rw [hJb', Matrix.transpose_reindex]
    rw [hM, hJd, hJb]
    change (M.map star).submatrix ed.symm eb.symm =
      (Matrix.J (Fin d) ℂ).submatrix ed.symm ed.symm *
        M.submatrix ed.symm eb.symm *
        ((Matrix.J (Fin b) ℂ)ᵀ).submatrix eb.symm eb.symm
    rw [Matrix.submatrix_mul_equiv _ _ _ ed.symm _,
      Matrix.submatrix_mul_equiv _ _ _ eb.symm _,
      quat_block_map_star]
  · exact absurd rfl hβ
  · ext i j
    simp [dysonFermionicRectBlock, dysonDualSymplecticForm_def]

/-- Top-right odd block $Q(\widehat{V})$ of size $(\gamma_2 c) \times (\gamma_1 b)$ built from
Grassmann pairs `ζ, ζ_star : Fin b → Fin c → ↥(grassmannGrading K 1)`. -/
def dysonOddRightBlock (β : DysonIndex) (c b K : ℕ)
    (ζ ζ_star : Fin b → Fin c → ↥(grassmannGrading K 1)) :
    Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma1 * b)) ↥(grassmannGrading K 1) :=
  if h1 : (β : ℕ) = 1 then
    let ec : Fin c ≃ Fin (β.gamma2 * c) := finCongr (by simp [DysonIndex.gamma2_def, h1])
    let eb : Fin b ⊕ Fin b ≃ Fin (β.gamma1 * b) :=
      (dysonSplitEquiv b).trans (finCongr (by simp [DysonIndex.gamma1_def, h1]))
    Matrix.reindex ec eb (Matrix.of fun n j ↦
      match j with
      | Sum.inl m => ζ_star m n
      | Sum.inr m => -ζ m n)
  else if h2 : (β : ℕ) = 2 then
    let ec : Fin c ≃ Fin (β.gamma2 * c) := finCongr (by simp [DysonIndex.gamma2_def, h2])
    let eb : Fin b ≃ Fin (β.gamma1 * b) := finCongr (by simp [DysonIndex.gamma1_def, h2])
    Matrix.reindex ec eb (Matrix.of fun n m ↦ ζ_star m n)
  else
    have h4 : (β : ℕ) = 4 := by rcases β.2 with h | h | h <;> omega
    let ec : Fin c ⊕ Fin c ≃ Fin (β.gamma2 * c) :=
      (dysonSplitEquiv c).trans (finCongr (by simp [DysonIndex.gamma2_def, h4]))
    let eb : Fin b ≃ Fin (β.gamma1 * b) := finCongr (by simp [DysonIndex.gamma1_def, h1])
    Matrix.reindex ec eb (Matrix.of fun i m ↦
      match i with
      | Sum.inl n => ζ_star m n
      | Sum.inr n => -ζ m n)

theorem dysonOddRightBlock_def (β : DysonIndex) (c b K : ℕ)
    (ζ ζ_star : Fin b → Fin c → ↥(grassmannGrading K 1)) :
    dysonOddRightBlock β c b K ζ ζ_star =
      if h1 : (β : ℕ) = 1 then
        let ec : Fin c ≃ Fin (β.gamma2 * c) := finCongr (by simp [DysonIndex.gamma2_def, h1])
        let eb : Fin b ⊕ Fin b ≃ Fin (β.gamma1 * b) :=
          (dysonSplitEquiv b).trans (finCongr (by simp [DysonIndex.gamma1_def, h1]))
        Matrix.reindex ec eb (Matrix.of fun n j ↦
          match j with
          | Sum.inl m => ζ_star m n
          | Sum.inr m => -ζ m n)
      else if h2 : (β : ℕ) = 2 then
        let ec : Fin c ≃ Fin (β.gamma2 * c) := finCongr (by simp [DysonIndex.gamma2_def, h2])
        let eb : Fin b ≃ Fin (β.gamma1 * b) := finCongr (by simp [DysonIndex.gamma1_def, h2])
        Matrix.reindex ec eb (Matrix.of fun n m ↦ ζ_star m n)
      else
        have h4 : (β : ℕ) = 4 := by rcases β.2 with h | h | h <;> omega
        let ec : Fin c ⊕ Fin c ≃ Fin (β.gamma2 * c) :=
          (dysonSplitEquiv c).trans (finCongr (by simp [DysonIndex.gamma2_def, h4]))
        let eb : Fin b ≃ Fin (β.gamma1 * b) := finCongr (by simp [DysonIndex.gamma1_def, h1])
        Matrix.reindex ec eb (Matrix.of fun i m ↦
          match i with
          | Sum.inl n => ζ_star m n
          | Sum.inr n => -ζ m n) := by rfl

/-- Bottom-left odd block $R(\widehat{V})$ of size $(\gamma_1 d) \times (\gamma_2 a)$ built from
Grassmann pairs `χ, χ_star : Fin a → Fin d → ↥(grassmannGrading K 1)`. -/
def dysonOddLeftBlock (β : DysonIndex) (d a K : ℕ)
    (χ χ_star : Fin a → Fin d → ↥(grassmannGrading K 1)) :
    Matrix (Fin (β.gamma1 * d)) (Fin (β.gamma2 * a)) ↥(grassmannGrading K 1) :=
  if h1 : (β : ℕ) = 1 then
    let ed : Fin d ⊕ Fin d ≃ Fin (β.gamma1 * d) :=
      (dysonSplitEquiv d).trans (finCongr (by simp [DysonIndex.gamma1_def, h1]))
    let ea : Fin a ≃ Fin (β.gamma2 * a) := finCongr (by simp [DysonIndex.gamma2_def, h1])
    Matrix.reindex ed ea (Matrix.of fun i m ↦
      match i with
      | Sum.inl n => -χ_star m n
      | Sum.inr n => χ m n)
  else if h2 : (β : ℕ) = 2 then
    let ed : Fin d ≃ Fin (β.gamma1 * d) := finCongr (by simp [DysonIndex.gamma1_def, h2])
    let ea : Fin a ≃ Fin (β.gamma2 * a) := finCongr (by simp [DysonIndex.gamma2_def, h2])
    Matrix.reindex ed ea (Matrix.of fun n m ↦ -χ_star m n)
  else
    have h4 : (β : ℕ) = 4 := by rcases β.2 with h | h | h <;> omega
    let ed : Fin d ≃ Fin (β.gamma1 * d) := finCongr (by simp [DysonIndex.gamma1_def, h1])
    let ea : Fin a ⊕ Fin a ≃ Fin (β.gamma2 * a) :=
      (dysonSplitEquiv a).trans (finCongr (by simp [DysonIndex.gamma2_def, h4]))
    Matrix.reindex ed ea (Matrix.of fun n j ↦
      match j with
      | Sum.inl m => -χ_star m n
      | Sum.inr m => χ m n)

theorem dysonOddLeftBlock_def (β : DysonIndex) (d a K : ℕ)
    (χ χ_star : Fin a → Fin d → ↥(grassmannGrading K 1)) :
    dysonOddLeftBlock β d a K χ χ_star =
      if h1 : (β : ℕ) = 1 then
        let ed : Fin d ⊕ Fin d ≃ Fin (β.gamma1 * d) :=
          (dysonSplitEquiv d).trans (finCongr (by simp [DysonIndex.gamma1_def, h1]))
        let ea : Fin a ≃ Fin (β.gamma2 * a) := finCongr (by simp [DysonIndex.gamma2_def, h1])
        Matrix.reindex ed ea (Matrix.of fun i m ↦
          match i with
          | Sum.inl n => -χ_star m n
          | Sum.inr n => χ m n)
      else if h2 : (β : ℕ) = 2 then
        let ed : Fin d ≃ Fin (β.gamma1 * d) := finCongr (by simp [DysonIndex.gamma1_def, h2])
        let ea : Fin a ≃ Fin (β.gamma2 * a) := finCongr (by simp [DysonIndex.gamma2_def, h2])
        Matrix.reindex ed ea (Matrix.of fun n m ↦ -χ_star m n)
      else
        have h4 : (β : ℕ) = 4 := by rcases β.2 with h | h | h <;> omega
        let ed : Fin d ≃ Fin (β.gamma1 * d) := finCongr (by simp [DysonIndex.gamma1_def, h1])
        let ea : Fin a ⊕ Fin a ≃ Fin (β.gamma2 * a) :=
          (dysonSplitEquiv a).trans (finCongr (by simp [DysonIndex.gamma2_def, h4]))
        Matrix.reindex ed ea (Matrix.of fun n j ↦
          match j with
          | Sum.inl m => -χ_star m n
          | Sum.inr m => χ m n) := by rfl

/-- Rectangular $(\gamma_2 c \mid \gamma_1 d) \times (\gamma_2 a \mid \gamma_1 b)$ Dyson
supermatrix $\widehat{V}$ built from real bosonic coordinates `(x, y)` and odd Grassmann pairs
`(ζ, ζ_star)` and `(χ, χ_star)`. -/
def dysonRectSupermatrix (β : DysonIndex) (a b c d K : ℕ)
    (xy : DysonRectBosonCoord β a b c d)
    (ζ ζ_star : Fin b → Fin c → ↥(grassmannGrading K 1))
    (χ χ_star : Fin a → Fin d → ↥(grassmannGrading K 1)) :
    RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))
      (Fin (β.gamma2 * a)) (Fin (β.gamma1 * b)) where
  P := (dysonBosonicRectBlock β c a xy.1).map (evenOfScalar K)
  Q := dysonOddRightBlock β c b K ζ ζ_star
  R := dysonOddLeftBlock β d a K χ χ_star
  S := (dysonFermionicRectBlock β d b xy.2).map (evenOfScalar K)

theorem dysonRectSupermatrix_def (β : DysonIndex) (a b c d K : ℕ)
    (xy : DysonRectBosonCoord β a b c d)
    (ζ ζ_star : Fin b → Fin c → ↥(grassmannGrading K 1))
    (χ χ_star : Fin a → Fin d → ↥(grassmannGrading K 1)) :
    dysonRectSupermatrix β a b c d K xy ζ ζ_star χ χ_star =
      ⟨(dysonBosonicRectBlock β c a xy.1).map (evenOfScalar K),
       dysonOddRightBlock β c b K ζ ζ_star,
       dysonOddLeftBlock β d a K χ χ_star,
       (dysonFermionicRectBlock β d b xy.2).map (evenOfScalar K)⟩ := by rfl

private lemma diagEven_hMul_hMul_diagEven {K : ℕ} {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    (A₁ : Matrix m₁ m₁ ↥(grassmannGrading K 0))
    (B₁ : Matrix n₁ n₁ ↥(grassmannGrading K 0))
    (V : RectSupermatrix (grassmannGrading K) m₁ n₁ m₂ n₂)
    (A₂ : Matrix m₂ m₂ ↥(grassmannGrading K 0))
    (B₂ : Matrix n₂ n₂ ↥(grassmannGrading K 0)) :
    (⟨A₁, 0, 0, B₁⟩ : RectSupermatrix (grassmannGrading K) m₁ n₁ m₁ n₁).hMul
      (V.hMul ⟨A₂, 0, 0, B₂⟩) =
    ⟨A₁ * (V.P * A₂),
     evenOddMulLeft A₁ (evenOddMulRight V.Q B₂),
     evenOddMulLeft B₁ (evenOddMulRight V.R A₂),
     B₁ * (V.S * B₂)⟩ := by
  ext i j : 2 <;> simp [RectSupermatrix.hMul_def]

private lemma odd_sum_J_right {K r s : ℕ} {m₁ m₂ : Type*} [Fintype m₂]
    (e₁ : Fin r ≃ m₁) (e₂ : Fin s ⊕ Fin s ≃ m₂)
    (A B : Fin s → Fin r → ↥(grassmannGrading K 1))
    (i : m₁) (j : m₂) :
    (evenOddMulRight
      (Matrix.reindex e₁ e₂ (Matrix.of fun n q ↦
        match q with | Sum.inl m => A m n | Sum.inr m => B m n))
      ((Matrix.reindex e₂ e₂ (Matrix.J (Fin s) ℂ)).map (evenOfScalar K)) i j :
        ComplexGrassmannAlgebra K) =
    match e₂.symm j with
    | Sum.inl m => (B m (e₁.symm i) : ComplexGrassmannAlgebra K)
    | Sum.inr m => -(A m (e₁.symm i) : ComplexGrassmannAlgebra K) := by
  rw [coe_evenOddMulRight_apply, ← Equiv.sum_comp e₂]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.of_apply,
    Matrix.map_apply, coe_evenOfScalar, Fintype.sum_sum_type, Matrix.J]
  rcases e₂.symm j with m | m
  · simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, map_zero,
      mul_zero, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single m]
    · simp
    · intro m' _ hm'; simp [hm']
    · intro h; exact absurd (Finset.mem_univ m) h
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, map_zero,
      mul_zero, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single m]
    · simp
    · intro m' _ hm'; simp [hm']
    · intro h; exact absurd (Finset.mem_univ m) h

private lemma odd_sum_J_left {K r s : ℕ} {m₁ m₂ : Type*} [Fintype m₁]
    (e₁ : Fin r ⊕ Fin r ≃ m₁) (e₂ : Fin s ≃ m₂)
    (A B : Fin s → Fin r → ↥(grassmannGrading K 1))
    (i : m₁) (j : m₂) :
    (evenOddMulLeft
      ((Matrix.reindex e₁ e₁ ((Matrix.J (Fin r) ℂ)ᵀ)).map (evenOfScalar K))
      (Matrix.reindex e₁ e₂ (Matrix.of fun p m ↦
        match p with | Sum.inl n => A m n | Sum.inr n => B m n)) i j :
        ComplexGrassmannAlgebra K) =
    match e₁.symm i with
    | Sum.inl n => (B (e₂.symm j) n : ComplexGrassmannAlgebra K)
    | Sum.inr n => -(A (e₂.symm j) n : ComplexGrassmannAlgebra K) := by
  rw [coe_evenOddMulLeft_apply, ← Equiv.sum_comp e₁]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.of_apply,
    Matrix.map_apply, coe_evenOfScalar, Fintype.sum_sum_type, Matrix.J, Matrix.transpose_apply]
  rcases e₁.symm i with n | n
  · simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, map_zero,
      zero_mul, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single n]
    · simp
    · intro n' _ hn'; simp [hn']
    · intro h; exact absurd (Finset.mem_univ n) h
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, map_zero,
      zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single n]
    · simp
    · intro n' _ hn'; simp [hn']
    · intro h; exact absurd (Finset.mem_univ n) h

/-- Charge-conjugation symmetry $\widehat{V}^* = \widehat{Y}_{cd} \widehat{V} \widehat{Y}_{ab}^T$
for orthogonal and symplectic Dyson classes $\beta \in \{1, 4\}$. -/
theorem dysonRectSupermatrix_conj_of_ne_two {β : DysonIndex} (hβ : (β : ℕ) ≠ 2)
    (a b c d K : ℕ) (xy : DysonRectBosonCoord β a b c d)
    (ζ ζ_star : Fin b → Fin c → ↥(grassmannGrading K 1))
    (χ χ_star : Fin a → Fin d → ↥(grassmannGrading K 1))
    (hζ : ∀ m n, (ζ_star m n : ComplexGrassmannAlgebra K) =
      superStar (ζ m n : ComplexGrassmannAlgebra K))
    (hχ : ∀ m n, (χ_star m n : ComplexGrassmannAlgebra K) =
      superStar (χ m n : ComplexGrassmannAlgebra K)) :
    (dysonRectSupermatrix β a b c d K xy ζ ζ_star χ χ_star).conj =
      (dysonSuperChargeMatrix β c d K).hMul
        ((dysonRectSupermatrix β a b c d K xy ζ ζ_star χ χ_star).hMul
          (dysonSuperChargeMatrix β a b K).superTranspose) := by
  have hζ2 : ∀ m n, superStar (ζ_star m n : ComplexGrassmannAlgebra K) =
      -(ζ m n : ComplexGrassmannAlgebra K) :=
    fun m n ↦ by rw [hζ m n]; exact SuperStarAlgebra.superStar_superStar_of_mem_one (ζ m n).2
  have hχ2 : ∀ m n, superStar (χ_star m n : ComplexGrassmannAlgebra K) =
      -(χ m n : ComplexGrassmannAlgebra K) :=
    fun m n ↦ by rw [hχ m n]; exact SuperStarAlgebra.superStar_superStar_of_mem_one (χ m n).2
  have hYT : (dysonSuperChargeMatrix β a b K).superTranspose =
      ⟨(dysonSymplecticForm β a).map (evenOfScalar K), 0, 0,
       (dysonDualSymplecticForm β b).map (evenOfScalar K)⟩ := by
    rw [dysonSuperChargeMatrix_def, RectSupermatrix.superTranspose_def,
      map_evenOfScalar_transpose, map_evenOfScalar_transpose,
      Matrix.transpose_transpose, Matrix.transpose_transpose]
    simp
  rw [hYT, dysonSuperChargeMatrix_def, diagEven_hMul_hMul_diagEven]
  ext i j : 3
  · have hPswap : (dysonSymplecticForm β c)ᵀ * dysonBosonicRectBlock β c a xy.1 *
        dysonSymplecticForm β a =
        dysonSymplecticForm β c * dysonBosonicRectBlock β c a xy.1 *
          (dysonSymplecticForm β a)ᵀ := by
      rw [dysonSymplecticForm_transpose, dysonSymplecticForm_transpose]
      split_ifs with h4
      · simp
      · rw [dysonSymplecticForm_def, dysonSymplecticForm_def]
        simp [h4]
    change superStar (((dysonBosonicRectBlock β c a xy.1).map (evenOfScalar K) i j :
        ↥(grassmannGrading K 0)) : ComplexGrassmannAlgebra K) =
      ((((dysonSymplecticForm β c)ᵀ.map (evenOfScalar K) *
        ((dysonBosonicRectBlock β c a xy.1).map (evenOfScalar K) *
          (dysonSymplecticForm β a).map (evenOfScalar K))) i j :
            ↥(grassmannGrading K 0)) : ComplexGrassmannAlgebra K)
    rw [map_evenOfScalar_mul, map_evenOfScalar_mul, ← Matrix.mul_assoc, hPswap]
    simp only [Matrix.map_apply, coe_evenOfScalar, Algebra.algebraMap_eq_smul_one,
      SuperStarAlgebra.superStar_smul, SuperStarAlgebra.superStar_one]
    have hP := congrFun (congrFun (dysonBosonicRectBlock_map_star_of_ne_two hβ c a xy.1) i) j
    simp only [Matrix.map_apply] at hP
    rw [hP]
  · rw [RectSupermatrix.conj_Q_apply, dysonRectSupermatrix_def]
    rcases β.eq_cases with rfl | rfl | rfl
    · let ec : Fin c ≃ Fin (DysonIndex.orthogonal.gamma2 * c) :=
        finCongr (by rw [DysonIndex.gamma2_orthogonal, one_mul])
      let eb : Fin b ⊕ Fin b ≃ Fin (DysonIndex.orthogonal.gamma1 * b) :=
        (dysonSplitEquiv b).trans (finCongr (by rw [DysonIndex.gamma1_orthogonal]))
      have hP1 : (dysonSymplecticForm DysonIndex.orthogonal c)ᵀ = 1 := by
        rw [dysonSymplecticForm_orthogonal, Matrix.transpose_one]
      have hJ : dysonDualSymplecticForm DysonIndex.orthogonal b =
          Matrix.reindex eb eb (Matrix.J (Fin b) ℂ) := by
        ext r s; simp [dysonDualSymplecticForm_def, dysonSymplecticJ_def, eb]
      have hQ : dysonOddRightBlock DysonIndex.orthogonal c b K ζ ζ_star =
          Matrix.reindex ec eb (Matrix.of fun n q ↦
            match q with | Sum.inl m => ζ_star m n | Sum.inr m => -ζ m n) := by
        ext r s; simp [dysonOddRightBlock, ec, eb]
      change superStar (dysonOddRightBlock DysonIndex.orthogonal c b K ζ ζ_star i j :
        ComplexGrassmannAlgebra K) = _
      rw [hP1, map_evenOfScalar_one, evenOddMulLeft_one_left, hJ, hQ,
        odd_sum_J_right ec eb ζ_star (fun m n ↦ -ζ m n) i j]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
      rcases eb.symm j with m | m
      · simp [hζ2 m (ec.symm i)]
      · simp [hζ m (ec.symm i)]
    · exact absurd rfl hβ
    · let ec : Fin c ⊕ Fin c ≃ Fin (DysonIndex.symplectic.gamma2 * c) :=
        (dysonSplitEquiv c).trans (finCongr (by rw [DysonIndex.gamma2_symplectic]))
      let eb : Fin b ≃ Fin (DysonIndex.symplectic.gamma1 * b) :=
        finCongr (by rw [DysonIndex.gamma1_symplectic, one_mul])
      have hS1 : dysonDualSymplecticForm DysonIndex.symplectic b = 1 := by
        rw [dysonDualSymplecticForm_def]; simp
      have hJ' : dysonSymplecticForm DysonIndex.symplectic c =
          Matrix.reindex ec ec (Matrix.J (Fin c) ℂ) := by
        ext r s; simp [dysonSymplecticForm_def, dysonSymplecticJ_def, ec]
      have hJ : (dysonSymplecticForm DysonIndex.symplectic c)ᵀ =
          Matrix.reindex ec ec ((Matrix.J (Fin c) ℂ)ᵀ) := by
        rw [hJ', Matrix.transpose_reindex]
      have hQ : dysonOddRightBlock DysonIndex.symplectic c b K ζ ζ_star =
          Matrix.reindex ec eb (Matrix.of fun p m ↦
            match p with | Sum.inl n => ζ_star m n | Sum.inr n => -ζ m n) := by
        ext r s; simp [dysonOddRightBlock, ec, eb]
      change superStar (dysonOddRightBlock DysonIndex.symplectic c b K ζ ζ_star i j :
        ComplexGrassmannAlgebra K) = _
      rw [hS1, map_evenOfScalar_one, evenOddMulRight_one_right, hJ, hQ,
        odd_sum_J_left ec eb ζ_star (fun m n ↦ -ζ m n) i j]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
      rcases ec.symm i with n | n
      · simp [hζ2 (eb.symm j) n]
      · simp [hζ (eb.symm j) n]
  · rw [RectSupermatrix.conj_R_apply, dysonRectSupermatrix_def]
    rcases β.eq_cases with rfl | rfl | rfl
    · let ed : Fin d ⊕ Fin d ≃ Fin (DysonIndex.orthogonal.gamma1 * d) :=
        (dysonSplitEquiv d).trans (finCongr (by rw [DysonIndex.gamma1_orthogonal]))
      let ea : Fin a ≃ Fin (DysonIndex.orthogonal.gamma2 * a) :=
        finCongr (by rw [DysonIndex.gamma2_orthogonal, one_mul])
      have hP1 : dysonSymplecticForm DysonIndex.orthogonal a = 1 :=
        dysonSymplecticForm_orthogonal a
      have hJ' : dysonDualSymplecticForm DysonIndex.orthogonal d =
          Matrix.reindex ed ed (Matrix.J (Fin d) ℂ) := by
        ext r s; simp [dysonDualSymplecticForm_def, dysonSymplecticJ_def, ed]
      have hJ : (dysonDualSymplecticForm DysonIndex.orthogonal d)ᵀ =
          Matrix.reindex ed ed ((Matrix.J (Fin d) ℂ)ᵀ) := by
        rw [hJ', Matrix.transpose_reindex]
      have hR : dysonOddLeftBlock DysonIndex.orthogonal d a K χ χ_star =
          Matrix.reindex ed ea (Matrix.of fun p m ↦
            match p with | Sum.inl n => -χ_star m n | Sum.inr n => χ m n) := by
        ext r s; simp [dysonOddLeftBlock, ed, ea]
      change superStar (dysonOddLeftBlock DysonIndex.orthogonal d a K χ χ_star i j :
        ComplexGrassmannAlgebra K) = _
      rw [hP1, map_evenOfScalar_one, evenOddMulRight_one_right, hJ, hR,
        odd_sum_J_left ed ea (fun m n ↦ -χ_star m n) χ i j]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
      rcases ed.symm i with n | n
      · simp [hχ2 (ea.symm j) n]
      · simp [hχ (ea.symm j) n]
    · exact absurd rfl hβ
    · let ed : Fin d ≃ Fin (DysonIndex.symplectic.gamma1 * d) :=
        finCongr (by rw [DysonIndex.gamma1_symplectic, one_mul])
      let ea : Fin a ⊕ Fin a ≃ Fin (DysonIndex.symplectic.gamma2 * a) :=
        (dysonSplitEquiv a).trans (finCongr (by rw [DysonIndex.gamma2_symplectic]))
      have hS1 : (dysonDualSymplecticForm DysonIndex.symplectic d)ᵀ = 1 := by
        rw [dysonDualSymplecticForm_def]; simp
      have hJ : dysonSymplecticForm DysonIndex.symplectic a =
          Matrix.reindex ea ea (Matrix.J (Fin a) ℂ) := by
        ext r s; simp [dysonSymplecticForm_def, dysonSymplecticJ_def, ea]
      have hR : dysonOddLeftBlock DysonIndex.symplectic d a K χ χ_star =
          Matrix.reindex ed ea (Matrix.of fun n q ↦
            match q with | Sum.inl m => -χ_star m n | Sum.inr m => χ m n) := by
        ext r s; simp [dysonOddLeftBlock, ed, ea]
      change superStar (dysonOddLeftBlock DysonIndex.symplectic d a K χ χ_star i j :
        ComplexGrassmannAlgebra K) = _
      rw [hS1, map_evenOfScalar_one, evenOddMulLeft_one_left, hJ, hR,
        odd_sum_J_right ed ea (fun m n ↦ -χ_star m n) χ i j]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
      rcases ea.symm j with m | m
      · simp [hχ2 m (ed.symm i)]
      · simp [hχ m (ed.symm i)]
  · have hSswap : (dysonDualSymplecticForm β d)ᵀ * dysonFermionicRectBlock β d b xy.2 *
        dysonDualSymplecticForm β b =
        dysonDualSymplecticForm β d * dysonFermionicRectBlock β d b xy.2 *
          (dysonDualSymplecticForm β b)ᵀ := by
      rw [dysonDualSymplecticForm_def, dysonDualSymplecticForm_def]
      split_ifs with h1
      · rw [Matrix.transpose_reindex, Matrix.transpose_reindex,
          dysonSymplecticJ_transpose, dysonSymplecticJ_transpose]
        simp [Matrix.submatrix_neg]
      · simp
    change superStar (((dysonFermionicRectBlock β d b xy.2).map (evenOfScalar K) i j :
        ↥(grassmannGrading K 0)) : ComplexGrassmannAlgebra K) =
      ((((dysonDualSymplecticForm β d)ᵀ.map (evenOfScalar K) *
        ((dysonFermionicRectBlock β d b xy.2).map (evenOfScalar K) *
          (dysonDualSymplecticForm β b).map (evenOfScalar K))) i j :
            ↥(grassmannGrading K 0)) : ComplexGrassmannAlgebra K)
    rw [map_evenOfScalar_mul, map_evenOfScalar_mul, ← Matrix.mul_assoc, hSswap]
    simp only [Matrix.map_apply, coe_evenOfScalar, Algebra.algebraMap_eq_smul_one,
      SuperStarAlgebra.superStar_smul, SuperStarAlgebra.superStar_one]
    have hS := congrFun (congrFun (dysonFermionicRectBlock_map_star_of_ne_two hβ d b xy.2) i) j
    simp only [Matrix.map_apply] at hS
    rw [hS]

/-- Sharpness witness at $\beta = 2$: when $a = c = 1, b = d = 0$ and $x_{001} = 1 \neq 0$,
$\widehat{V}^* \neq \widehat{Y}_{10} \widehat{V} \widehat{Y}_{10}^T$ because
$\widehat{Y}_{10}|_{\beta=2} = I_1$ while $z_{00} = i$ has $z_{00}^* \neq z_{00}$. -/
theorem dysonRectSupermatrix_conj_unitary_ne :
    let xy : DysonRectBosonCoord DysonIndex.unitary 1 0 1 0 :=
      (fun _ _ l ↦ if l.1 = 0 then 0 else 1, fun i ↦ Fin.elim0 i)
    let V := dysonRectSupermatrix DysonIndex.unitary 1 0 1 0 0 xy
      (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
      (fun _ i ↦ Fin.elim0 i) (fun _ i ↦ Fin.elim0 i)
    V.conj ≠ (dysonSuperChargeMatrix DysonIndex.unitary 1 0 0).hMul
      (V.hMul (dysonSuperChargeMatrix DysonIndex.unitary 1 0 0).superTranspose) := by
  intro xy V h
  have hY : dysonSuperChargeMatrix DysonIndex.unitary 1 0 0 = 1 := by
    ext r s : 2
    · simp [dysonSuperChargeMatrix_def, dysonSymplecticForm_unitary, map_evenOfScalar_one]
    · exact Fin.elim0 (finCongr (Nat.mul_zero _) s)
    · exact Fin.elim0 (finCongr (Nat.mul_zero _) r)
    · exact Fin.elim0 (finCongr (Nat.mul_zero _) r)
  have hYT : (dysonSuperChargeMatrix DysonIndex.unitary 1 0 0).superTranspose = 1 := by
    rw [hY]; ext r s : 2
    · rw [RectSupermatrix.superTranspose_P, RectSupermatrix.one_P, Matrix.transpose_one]
    · exact Fin.elim0 (finCongr (Nat.mul_zero _) s)
    · exact Fin.elim0 (finCongr (Nat.mul_zero _) r)
    · exact Fin.elim0 (finCongr (Nat.mul_zero _) r)
  rw [hYT, hY, hMul_one_right, one_hMul_left] at h
  let i0 : Fin (DysonIndex.unitary.gamma2 * 1) := ⟨0, by simp [DysonIndex.gamma2_unitary]⟩
  have hP := congrArg (fun M ↦ grassmannBody 0 (M.P i0 i0 : ComplexGrassmannAlgebra 0)) h
  dsimp only [V, xy] at hP
  simp only [RectSupermatrix.conj_P_apply, dysonRectSupermatrix_def, Matrix.map_apply,
    coe_evenOfScalar, Algebra.algebraMap_eq_smul_one, SuperStarAlgebra.superStar_smul,
    SuperStarAlgebra.superStar_one, dysonBosonicRectBlock, DysonIndex.unitary_val,
    show ¬(2 = 1) by decide, ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.of_apply, map_smul, map_one, smul_eq_mul] at hP
  have him := congrArg Complex.im hP
  norm_num at him

/-- Supersymmetric Wishart supermatrix $\widehat{B} = \tilde{\gamma}^{-1} V V^\dagger$. -/
def dysonWishartSupermatrix (β : DysonIndex) {c d a b K : ℕ}
    (V : RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))
      (Fin (β.gamma2 * a)) (Fin (β.gamma1 * b))) :
    RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d)) :=
  ((β.gammaTilde : ℂ)⁻¹) • (V.hMul V.superAdjoint)

theorem dysonWishartSupermatrix_def (β : DysonIndex) {c d a b K : ℕ}
    (V : RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))
      (Fin (β.gamma2 * a)) (Fin (β.gamma1 * b))) :
    dysonWishartSupermatrix β V = ((β.gammaTilde : ℂ)⁻¹) • (V.hMul V.superAdjoint) := by rfl

/-- Every supersymmetric Wishart supermatrix $\widehat{B}$ is self-adjoint:
$\widehat{B}^\dagger = \widehat{B}$. -/
@[simp]
theorem dysonWishartSupermatrix_superAdjoint (β : DysonIndex) {c d a b K : ℕ}
    (V : RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))
      (Fin (β.gamma2 * a)) (Fin (β.gamma1 * b))) :
    (dysonWishartSupermatrix β V).superAdjoint = dysonWishartSupermatrix β V := by
  rw [dysonWishartSupermatrix_def, RectSupermatrix.superAdjoint_smul,
    RectSupermatrix.superAdjoint_hMul, RectSupermatrix.superAdjoint_superAdjoint]
  have hstar : star ((β.gammaTilde : ℂ)⁻¹) = (β.gammaTilde : ℂ)⁻¹ := by simp
  rw [hstar]

/-- Wick-rotated supersymmetric Wishart supermatrix
$\widehat{B}_\psi = \widehat{\Pi}_\psi^{(\mathrm{C})} \widehat{B}
\widehat{\Pi}_\psi^{(\mathrm{C})}$. -/
def dysonWickWishartSupermatrix (β : DysonIndex) {c d a b K : ℕ}
    (V : RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))
      (Fin (β.gamma2 * a)) (Fin (β.gamma1 * b))) (ψ : ℝ) :
    RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d)) :=
  (dysonWickCol β c d K ψ).hMul
    ((dysonWishartSupermatrix β V).hMul (dysonWickCol β c d K ψ))

theorem dysonWickWishartSupermatrix_def (β : DysonIndex) {c d a b K : ℕ}
    (V : RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))
      (Fin (β.gamma2 * a)) (Fin (β.gamma1 * b))) (ψ : ℝ) :
    dysonWickWishartSupermatrix β V ψ =
      (dysonWickCol β c d K ψ).hMul
        ((dysonWishartSupermatrix β V).hMul (dysonWickCol β c d K ψ)) := by rfl

@[simp]
theorem dysonWickWishartSupermatrix_zero (β : DysonIndex) {c d a b K : ℕ}
    (V : RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))
      (Fin (β.gamma2 * a)) (Fin (β.gamma1 * b))) :
    dysonWickWishartSupermatrix β V 0 = dysonWishartSupermatrix β V := by
  rw [dysonWickWishartSupermatrix_def, dysonWickCol_zero, hMul_one_right, one_hMul_left]

/-- Invariance of $\widehat{B}_\psi$ under right action $V \mapsto V U^\dagger$ of any
$U \in U^{(\beta)}(a/b)$. -/
theorem dysonWickWishartSupermatrix_orthosymplectic_invariant (β : DysonIndex) {c d a b K : ℕ}
    (V : RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))
      (Fin (β.gamma2 * a)) (Fin (β.gamma1 * b)))
    (U : OrthosymplecticSupergroup β a b K) (ψ : ℝ) :
    dysonWickWishartSupermatrix β (V.hMul U.val.superAdjoint) ψ =
      dysonWickWishartSupermatrix β V ψ := by
  rw [dysonWickWishartSupermatrix_def, dysonWickWishartSupermatrix_def,
    dysonWishartSupermatrix_def, dysonWishartSupermatrix_def]
  congr 2; congr 1
  have hinv := ((isOrthosymplecticSupermatrix_def β a b K U.val).mp U.prop).2.1
  rw [RectSupermatrix.superAdjoint_hMul, RectSupermatrix.superAdjoint_superAdjoint,
    ← RectSupermatrix.hMul_assoc, RectSupermatrix.hMul_assoc V U.val.superAdjoint U.val,
    hinv, hMul_one_right]

/-! ### Section 4: Symmetric and Circular Superspaces and Complex-Power Superdeterminants -/

/-- Off-diagonal Boson-Fermion Grassmann block $\rho_\eta$ of size
$(\gamma_2 p) \times (\gamma_1 q)$ in Zirnbauer's symmetric superspaces $\Sigma_{\beta, pq}$. -/
def dysonSymmOffDiag (β : DysonIndex) (p q K : ℕ)
    (η η_star : Fin p → Fin q → ↥(grassmannGrading K 1)) :
    Matrix (Fin (β.gamma2 * p)) (Fin (β.gamma1 * q)) ↥(grassmannGrading K 1) :=
  if h1 : (β : ℕ) = 1 then
    let ep : Fin p ≃ Fin (β.gamma2 * p) := finCongr (by simp [DysonIndex.gamma2_def, h1])
    let eq : Fin q ⊕ Fin q ≃ Fin (β.gamma1 * q) :=
      (dysonSplitEquiv q).trans (finCongr (by simp [DysonIndex.gamma1_def, h1]))
    Matrix.reindex ep eq (Matrix.of fun n j ↦
      match j with
      | Sum.inl m => η n m
      | Sum.inr m => η_star n m)
  else if h2 : (β : ℕ) = 2 then
    let ep : Fin p ≃ Fin (β.gamma2 * p) := finCongr (by simp [DysonIndex.gamma2_def, h2])
    let eq : Fin q ≃ Fin (β.gamma1 * q) := finCongr (by simp [DysonIndex.gamma1_def, h2])
    Matrix.reindex ep eq (Matrix.of fun n m ↦ η n m)
  else
    have h4 : (β : ℕ) = 4 := by rcases β.2 with h | h | h <;> omega
    let ep : Fin p ⊕ Fin p ≃ Fin (β.gamma2 * p) :=
      (dysonSplitEquiv p).trans (finCongr (by simp [DysonIndex.gamma2_def, h4]))
    let eq : Fin q ≃ Fin (β.gamma1 * q) := finCongr (by simp [DysonIndex.gamma1_def, h1])
    Matrix.reindex ep eq (Matrix.of fun i m ↦
      match i with
      | Sum.inl n => η n m
      | Sum.inr n => η_star n m)

/-- Odd conjugate transpose $\rho_\eta^\dagger = (\rho_\eta^*)^T$ of an odd rectangular block. -/
def oddBlockAdjoint {K : ℕ} {m n : Type*}
    (Q : Matrix m n ↥(grassmannGrading K 1)) : Matrix n m ↥(grassmannGrading K 1) :=
  (Q.map fun x ↦ ⟨superStar (x : ComplexGrassmannAlgebra K), SuperStarAlgebra.superStar_mem x.2⟩)ᵀ

@[simp]
theorem oddBlockAdjoint_apply {K : ℕ} {m n : Type*}
    (Q : Matrix m n ↥(grassmannGrading K 1)) (i : n) (j : m) :
    (oddBlockAdjoint Q i j : ComplexGrassmannAlgebra K) =
      superStar (Q j i : ComplexGrassmannAlgebra K) := by rfl

/-- Identification of Zirnbauer's off-diagonal block $\rho_\eta$ with `dysonOddRightBlock`. -/
theorem dysonSymmOffDiag_eq_dysonOddRightBlock (β : DysonIndex) (p q K : ℕ)
    (η η_star : Fin p → Fin q → ↥(grassmannGrading K 1)) :
    dysonSymmOffDiag β p q K η η_star =
      dysonOddRightBlock β p q K (fun m n ↦ -η_star n m) (fun m n ↦ η n m) := by
  rcases β.eq_cases with rfl | rfl | rfl
  · ext i j
    simp only [dysonSymmOffDiag, dysonOddRightBlock, DysonIndex.orthogonal_val, ↓reduceDIte,
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
    rcases (dysonSplitEquiv q).symm (Fin.cast (by rw [DysonIndex.gamma1_orthogonal]) j) with
      _m | _m <;> simp
  · ext i j
    simp [dysonSymmOffDiag, dysonOddRightBlock]
  · ext i j
    simp only [dysonSymmOffDiag, dysonOddRightBlock, DysonIndex.symplectic_val,
      show ¬(4 = 1) by decide, show ¬(4 = 2) by decide, ↓reduceDIte, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.of_apply]
    rcases (dysonSplitEquiv p).symm (Fin.cast (by rw [DysonIndex.gamma2_symplectic]) i) with
      _n | _n <;> simp

/-- Identification of $-\rho_\eta^\dagger$ with `dysonOddLeftBlock` whenever $\eta^* = (\eta)^*$. -/
theorem neg_oddBlockAdjoint_dysonSymmOffDiag (β : DysonIndex) (p q K : ℕ)
    (η η_star : Fin p → Fin q → ↥(grassmannGrading K 1))
    (hη : ∀ m n, (η_star m n : ComplexGrassmannAlgebra K) =
      superStar (η m n : ComplexGrassmannAlgebra K)) :
    -oddBlockAdjoint (dysonSymmOffDiag β p q K η η_star) =
      dysonOddLeftBlock β q p K η η_star := by
  rcases β.eq_cases with rfl | rfl | rfl
  · ext i j : 2
    simp only [Matrix.neg_apply, Submodule.coe_neg, oddBlockAdjoint_apply,
      dysonSymmOffDiag, dysonOddLeftBlock, DysonIndex.orthogonal_val, ↓reduceDIte,
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
    split
    · simp [hη _ _]
    · simp [hη _ _, SuperStarAlgebra.superStar_superStar_of_mem_one (η _ _).2]
  · ext i j : 2
    simp [Matrix.neg_apply, oddBlockAdjoint_apply,
      dysonSymmOffDiag, dysonOddLeftBlock, hη _ _]
  · ext i j : 2
    simp only [Matrix.neg_apply, Submodule.coe_neg, oddBlockAdjoint_apply,
      dysonSymmOffDiag, dysonOddLeftBlock, DysonIndex.symplectic_val,
      show ¬(4 = 1) by decide, show ¬(4 = 2) by decide, ↓reduceDIte, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.of_apply]
    split
    · simp [hη _ _]
    · simp [hη _ _, SuperStarAlgebra.superStar_superStar_of_mem_one (η _ _).2]

/-- General Zirnbauer block supermatrix $\begin{pmatrix} P_1 & \rho_\eta \\ -\rho_\eta^\dagger & S_2
\end{pmatrix}$ of size $(\gamma_2 c \mid \gamma_1 d)$. -/
def mkDysonSupermatrix (β : DysonIndex) (c d K : ℕ)
    (P₁ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ↥(grassmannGrading K 0))
    (η η_star : Fin c → Fin d → ↥(grassmannGrading K 1))
    (S₂ : Matrix (Fin (β.gamma1 * d)) (Fin (β.gamma1 * d)) ↥(grassmannGrading K 0)) :
    RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d)) where
  P := P₁
  Q := dysonSymmOffDiag β c d K η η_star
  R := -oddBlockAdjoint (dysonSymmOffDiag β c d K η η_star)
  S := S₂

theorem mkDysonSupermatrix_def (β : DysonIndex) (c d K : ℕ)
    (P₁ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ↥(grassmannGrading K 0))
    (η η_star : Fin c → Fin d → ↥(grassmannGrading K 1))
    (S₂ : Matrix (Fin (β.gamma1 * d)) (Fin (β.gamma1 * d)) ↥(grassmannGrading K 0)) :
    mkDysonSupermatrix β c d K P₁ η η_star S₂ =
      ⟨P₁, dysonSymmOffDiag β c d K η η_star,
       -oddBlockAdjoint (dysonSymmOffDiag β c d K η η_star), S₂⟩ := by rfl

/-- Hermitian symmetric-superspace parameterization $\rho \in \Sigma_{\beta, cd}^{0(\dagger)}$
built from $\rho_1 \in \mathrm{Herm}(\beta, c)$, $\rho_2 \in \mathrm{Herm}(4/\beta, d)$, and
Grassmann pairs $(\eta, \eta^*)$. -/
def dysonHermSupermatrix (β : DysonIndex) (c d K : ℕ)
    (ρ₁ : DysonHermMatrix β c) (ρ₂ : DysonHermMatrix β.dual d)
    (η η_star : Fin c → Fin d → ↥(grassmannGrading K 1)) :
    RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d)) :=
  mkDysonSupermatrix β c d K
    ((ρ₁ : Matrix _ _ ℂ).map (evenOfScalar K))
    η η_star
    ((Matrix.reindex (finCongr (by rw [β.gamma2_dual]))
      (finCongr (by rw [β.gamma2_dual]))
      (ρ₂ : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ)).map (evenOfScalar K))

theorem dysonHermSupermatrix_def (β : DysonIndex) (c d K : ℕ)
    (ρ₁ : DysonHermMatrix β c) (ρ₂ : DysonHermMatrix β.dual d)
    (η η_star : Fin c → Fin d → ↥(grassmannGrading K 1)) :
    dysonHermSupermatrix β c d K ρ₁ ρ₂ η η_star =
      mkDysonSupermatrix β c d K
        ((ρ₁ : Matrix _ _ ℂ).map (evenOfScalar K))
        η η_star
        ((Matrix.reindex (finCongr (by rw [β.gamma2_dual]))
          (finCongr (by rw [β.gamma2_dual]))
          (ρ₂ : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ)).map
            (evenOfScalar K)) := by
  rfl

/-- Shifted Hubbard--Stratonovich supermatrix $\hat{\rho}$ with Boson-Boson block $\rho_1$,
Wick-rotated off-diagonal blocks $\pm e^{i\psi/2} \rho_\eta$, and Fermion-Fermion block
$e^{i\psi}(\rho_2 - \rho_\eta^\dagger \rho_1^{-1} \rho_\eta)$. -/
def dysonShiftedSupermatrix (β : DysonIndex) (c d K : ℕ)
    (ρ₁ : DysonHermMatrix β c)
    (ρ₂ : Matrix (Fin (β.gamma1 * d)) (Fin (β.gamma1 * d)) ℂ)
    (η η_star : Fin c → Fin d → ↥(grassmannGrading K 1)) (ψ : ℝ) :
    RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d)) :=
  let Q := dysonSymmOffDiag β c d K η η_star
  let Qdag := oddBlockAdjoint Q
  let P₁inv := ((ρ₁ : Matrix _ _ ℂ)⁻¹).map (evenOfScalar K)
  let nilp := oddMulOdd (evenOddMulRight Qdag P₁inv) Q
  (dysonWickCol β c d K ψ).hMul
    ((mkDysonSupermatrix β c d K ((ρ₁ : Matrix _ _ ℂ).map (evenOfScalar K)) η η_star
      (ρ₂.map (evenOfScalar K) - nilp)).hMul (dysonWickCol β c d K ψ))

theorem dysonShiftedSupermatrix_def (β : DysonIndex) (c d K : ℕ)
    (ρ₁ : DysonHermMatrix β c)
    (ρ₂ : Matrix (Fin (β.gamma1 * d)) (Fin (β.gamma1 * d)) ℂ)
    (η η_star : Fin c → Fin d → ↥(grassmannGrading K 1)) (ψ : ℝ) :
    dysonShiftedSupermatrix β c d K ρ₁ ρ₂ η η_star ψ =
      let Q := dysonSymmOffDiag β c d K η η_star
      let Qdag := oddBlockAdjoint Q
      let P₁inv := ((ρ₁ : Matrix _ _ ℂ)⁻¹).map (evenOfScalar K)
      let nilp := oddMulOdd (evenOddMulRight Qdag P₁inv) Q
      (dysonWickCol β c d K ψ).hMul
        ((mkDysonSupermatrix β c d K ((ρ₁ : Matrix _ _ ℂ).map (evenOfScalar K)) η η_star
          (ρ₂.map (evenOfScalar K) - nilp)).hMul (dysonWickCol β c d K ψ)) := by
  rfl

/-- Circular-superspace parameterization $\rho \in \Sigma_{\beta, cd}^{0(\mathrm{c})}$ built from
$\rho_1 \in \mathrm{Herm}(\beta, c)$, $\rho_2 \in \mathrm{CU}^{(4/\beta)}(d)$, and Grassmann pairs
$(\eta, \eta^*)$. -/
def dysonCircularSupermatrix (β : DysonIndex) (c d K : ℕ)
    (ρ₁ : DysonHermMatrix β c) (ρ₂ : CircularEnsemble β.dual d)
    (η η_star : Fin c → Fin d → ↥(grassmannGrading K 1)) :
    RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d)) :=
  mkDysonSupermatrix β c d K
    ((ρ₁ : Matrix _ _ ℂ).map (evenOfScalar K))
    η η_star
    ((Matrix.reindex (finCongr (by rw [β.gamma2_dual]))
      (finCongr (by rw [β.gamma2_dual]))
      (ρ₂ : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ)).map (evenOfScalar K))

theorem dysonCircularSupermatrix_def (β : DysonIndex) (c d K : ℕ)
    (ρ₁ : DysonHermMatrix β c) (ρ₂ : CircularEnsemble β.dual d)
    (η η_star : Fin c → Fin d → ↥(grassmannGrading K 1)) :
    dysonCircularSupermatrix β c d K ρ₁ ρ₂ η η_star =
      mkDysonSupermatrix β c d K
        ((ρ₁ : Matrix _ _ ℂ).map (evenOfScalar K))
        η η_star
        ((Matrix.reindex (finCongr (by rw [β.gamma2_dual]))
          (finCongr (by rw [β.gamma2_dual]))
          (ρ₂ : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ)).map
            (evenOfScalar K)) := by
  rfl

/-- Complex-power evaluation $\det(M)^\kappa$ of an even Grassmann matrix determinant via
`grassmannTaylorEval`. -/
def grassmannDetCpow {K : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ↥(grassmannGrading K 0)) (κ : ℂ) : ComplexGrassmannAlgebra K :=
  grassmannTaylorEval K (fun z : ℂ ↦ z ^ κ) (M.det : ComplexGrassmannAlgebra K)

theorem grassmannDetCpow_def {K : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ↥(grassmannGrading K 0)) (κ : ℂ) :
    grassmannDetCpow M κ =
      grassmannTaylorEval K (fun z : ℂ ↦ z ^ κ) (M.det : ComplexGrassmannAlgebra K) := by rfl

/-- Compatibility of `grassmannDetCpow` with natural-number powers `n : ℕ`. -/
@[simp]
theorem grassmannDetCpow_natCast {K : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ↥(grassmannGrading K 0)) (n : ℕ) :
    grassmannDetCpow M (n : ℂ) = ((M.det ^ n : ↥(grassmannGrading K 0)) :
      ComplexGrassmannAlgebra K) := by
  have hpow : ∀ k : ℕ, ((M.det ^ k : ↥(grassmannGrading K 0)) : ComplexGrassmannAlgebra K) =
      (M.det : ComplexGrassmannAlgebra K) ^ k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, pow_succ, SetLike.GradeZero.coe_mul, ih]
  have hfun : (fun z : ℂ ↦ z ^ (n : ℂ)) = fun z : ℂ ↦ Polynomial.eval z (Polynomial.X ^ n) := by
    ext z; simp [Complex.cpow_natCast]
  rw [grassmannDetCpow_def, hfun, grassmannTaylorEval_poly K (Polynomial.X ^ n) M.det.2,
    map_pow, Polynomial.aeval_X, hpow n]

/-- Complex-power superdeterminant factor $\mathrm{Sdet}\,\rho^\kappa =
\det(\rho_1 + \rho_\eta \rho_2^{-1} \rho_\eta^\dagger)^\kappa \prod_{j=1}^d
e^{-i \gamma_1 \kappa \varphi_j}$ on $\Sigma_{\beta, cd}^{0(\mathrm{c})}$ in eigenvalue-angle
coordinates $\rho_2 = U \mathrm{diag}(e^{i\varphi}) U^\dagger$. -/
def dysonCircularSdetPow (β : DysonIndex) (c d K : ℕ)
    (ρ₁ : DysonHermMatrix β c)
    (η η_star : Fin c → Fin d → ↥(grassmannGrading K 1))
    (ρ₂_inv : Matrix (Fin (β.gamma1 * d)) (Fin (β.gamma1 * d)) ℂ)
    (φ : Fin d → ℝ) (κ : ℝ) : ComplexGrassmannAlgebra K :=
  let Q := dysonSymmOffDiag β c d K η η_star
  let R := -oddBlockAdjoint Q
  let schur := (ρ₁ : Matrix _ _ ℂ).map (evenOfScalar K) -
    oddMulOdd (evenOddMulRight Q (ρ₂_inv.map (evenOfScalar K))) R
  (∏ j : Fin d, Complex.exp (-Complex.I * (β.gamma1 : ℂ) * (κ : ℂ) * (φ j : ℂ))) •
    grassmannDetCpow schur (κ : ℂ)

theorem dysonCircularSdetPow_def (β : DysonIndex) (c d K : ℕ)
    (ρ₁ : DysonHermMatrix β c)
    (η η_star : Fin c → Fin d → ↥(grassmannGrading K 1))
    (ρ₂_inv : Matrix (Fin (β.gamma1 * d)) (Fin (β.gamma1 * d)) ℂ)
    (φ : Fin d → ℝ) (κ : ℝ) :
    dysonCircularSdetPow β c d K ρ₁ η η_star ρ₂_inv φ κ =
      let Q := dysonSymmOffDiag β c d K η η_star
      let R := -oddBlockAdjoint Q
      let schur := (ρ₁ : Matrix _ _ ℂ).map (evenOfScalar K) -
        oddMulOdd (evenOddMulRight Q (ρ₂_inv.map (evenOfScalar K))) R
      (∏ j : Fin d, Complex.exp (-Complex.I * (β.gamma1 : ℂ) * (κ : ℂ) * (φ j : ℂ))) •
        grassmannDetCpow schur (κ : ℂ) := by
  rfl

end ProbabilityTheory

end
