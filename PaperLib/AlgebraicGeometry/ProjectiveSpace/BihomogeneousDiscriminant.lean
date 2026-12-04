module

public import PaperLib.AlgebraicGeometry.ProjectiveSpace.BihomogeneousForm
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Data.Matrix.Block
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Symmetric Quadric Matrices, Planar Discriminant Sextics, and Beauville's Smoothness Criterion

Building on `PaperLib.AlgebraicGeometry.ProjectiveSpace.BihomogeneousForm`, this module
develops symmetric Hessian quadric matrices (`quadMatrixRight`, `quadMatrixLeft`), their
$4 \times 4$ Verra double-cover blocks, planar discriminant sextics (`discSexticRight`,
`discSexticLeft`), geometric smoothness (`IsSmoothPlaneCurve`, `IsSmoothBihomogeneousForm`),
$\mathrm{PGL}_3$-projective equivalence (`AreProjectivelyEquivalent`), Beauville's quadric-bundle
smoothness criterion, and positive/negative witnesses over $\mathbb{Q}$.

## Main declarations

- `quadMatrixRight`, `quadMatrixLeft`, `quadMatrixRight_isSymm`, `quadMatrixLeft_isSymm`,
  `isHomogeneous_quadMatrixRight_entry`, `isHomogeneous_quadMatrixLeft_entry`,
  `two_smul_eq_sum_quadMatrixRight`, `two_smul_eq_sum_quadMatrixLeft`.
- `verraDoubleCoverMatrixRight`, `verraDoubleCoverMatrixLeft`,
  `det_verraDoubleCoverMatrixRight`, `det_verraDoubleCoverMatrixLeft`,
  `discSexticRight`, `discSexticLeft`, `isHomogeneous_discSexticRight`,
  `isHomogeneous_discSexticLeft`, `discSexticLeft_eq_discSexticRight_swap`,
  `discSexticRight_bihomSwap`.
- `IsSmoothPlaneCurve`, `IsSmoothBihomogeneousForm`, `planeLinearChange`,
  `AreProjectivelyEquivalent`, `AreProjectivelyEquivalent.refl`, `AreProjectivelyEquivalent.symm`,
  `AreProjectivelyEquivalent.trans`, `IsSmoothPlaneCurve.of_areProjectivelyEquivalent`.
- `isSmoothBihomogeneousForm_of_isSmoothPlaneCurve_discSexticRight`,
  `isSmoothBihomogeneousForm_of_isSmoothPlaneCurve_discSexticLeft`,
  `isSmoothPlaneCurve_fermatSextic_rat`, `not_isSmoothPlaneCurve_X_pow_six_rat`,
  `isSmoothBihomogeneousForm_one_one_rat`, `not_isSmoothBihomogeneousForm_two_two_monomial_rat`,
  `smoothHankelBihomForm`, `isSmoothPlaneCurve_discSexticRight_smoothHankelBihomForm_rat`,
  `isSmoothBihomogeneousForm_smoothHankelBihomForm_rat`.
-/

@[expose] public section

namespace AlgebraicGeometry

open MvPolynomial Matrix

/-! ### Part 1: Symmetric quadric matrices and planar discriminant sextics -/

section QuadricMatricesAndDiscriminants

variable {R : Type*} [CommRing R]

/-- The symmetric $3 \times 3$ Hessian / doubled quadratic-form matrix in the right variables
$y_0, y_1, y_2$, with $(j, k)$-entry $\mathrm{proj}_L(\partial_{y_j} \partial_{y_k} F) \in
R[x_0, x_1, x_2]$. -/
noncomputable def quadMatrixRight (F : BihomPoly R) :
    Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) R) :=
  Matrix.of fun j k ↦ projLeftAlgHom R (pderiv (Sum.inr j) (pderiv (Sum.inr k) F))

/-- The dual symmetric $3 \times 3$ quadratic-form matrix in the left variables $x_0, x_1, x_2$,
defined by swapping factors: `quadMatrixLeft F := quadMatrixRight (bihomSwapAlgEquiv R F)`. -/
noncomputable def quadMatrixLeft (F : BihomPoly R) :
    Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) R) :=
  quadMatrixRight (bihomSwapAlgEquiv R F)

/-- Unfolding identity for `AlgebraicGeometry.quadMatrixRight`. -/
theorem quadMatrixRight_def (F : BihomPoly R) :
    quadMatrixRight F =
      Matrix.of fun j k ↦ projLeftAlgHom R (pderiv (Sum.inr j) (pderiv (Sum.inr k) F)) := rfl

/-- Unfolding identity for `AlgebraicGeometry.quadMatrixLeft`. -/
theorem quadMatrixLeft_def (F : BihomPoly R) :
    quadMatrixLeft F = quadMatrixRight (bihomSwapAlgEquiv R F) := rfl

@[simp, grind =]
theorem quadMatrixRight_apply (F : BihomPoly R) (j k : Fin 3) :
    quadMatrixRight F j k = projLeftAlgHom R (pderiv (Sum.inr j) (pderiv (Sum.inr k) F)) := rfl

@[simp, grind =]
theorem quadMatrixRight_bihomSwap (F : BihomPoly R) :
    quadMatrixRight (bihomSwapAlgEquiv R F) = quadMatrixLeft F := rfl

@[simp, grind =]
theorem quadMatrixLeft_bihomSwap (F : BihomPoly R) :
    quadMatrixLeft (bihomSwapAlgEquiv R F) = quadMatrixRight F := by
  rw [quadMatrixLeft_def, bihomSwapAlgEquiv_involutive]

/-- Entry formula for `AlgebraicGeometry.quadMatrixLeft`:
`(quadMatrixLeft F) i j = projRightAlgHom R (pderiv (Sum.inl i) (pderiv (Sum.inl j) F))`. -/
theorem quadMatrixLeft_apply (F : BihomPoly R) (i j : Fin 3) :
    quadMatrixLeft F i j = projRightAlgHom R (pderiv (Sum.inl i) (pderiv (Sum.inl j) F)) := by
  rw [quadMatrixLeft_def, quadMatrixRight_apply, pderiv_inr_bihomSwapAlgEquiv,
    pderiv_inr_bihomSwapAlgEquiv, projLeftAlgHom_bihomSwapAlgEquiv]

/-- `quadMatrixRight F` is symmetric for every polynomial $F \in R[x, y]$. -/
theorem quadMatrixRight_isSymm (F : BihomPoly R) : (quadMatrixRight F).IsSymm := by
  ext j k; simp only [Matrix.transpose_apply, quadMatrixRight_apply, pderiv_comm]

/-- `quadMatrixLeft F` is symmetric for every polynomial $F \in R[x, y]$. -/
theorem quadMatrixLeft_isSymm (F : BihomPoly R) : (quadMatrixLeft F).IsSymm :=
  quadMatrixRight_isSymm (bihomSwapAlgEquiv R F)

/-- Base change commutes with `quadMatrixRight`. -/
theorem quadMatrixRight_map {S : Type*} [CommRing S] (φ : R →+* S) (F : BihomPoly R) :
    quadMatrixRight (MvPolynomial.map φ F) = (quadMatrixRight F).map (MvPolynomial.map φ) := by
  ext j k; simp [quadMatrixRight_apply, pderiv_map]

/-- Base change commutes with `quadMatrixLeft`. -/
theorem quadMatrixLeft_map {S : Type*} [CommRing S] (φ : R →+* S) (F : BihomPoly R) :
    quadMatrixLeft (MvPolynomial.map φ F) = (quadMatrixLeft F).map (MvPolynomial.map φ) := by
  rw [quadMatrixLeft_def, ← map_bihomSwapAlgEquiv, quadMatrixRight_map, quadMatrixLeft_def]

/-- For a $(d_1, 2)$-bihomogeneous polynomial $F$, every entry of `quadMatrixRight F` is
homogeneous of degree $d_1$. -/
theorem isHomogeneous_quadMatrixRight_entry {d₁ : ℕ} {F : BihomPoly R}
    (hF : IsBihomogeneous d₁ 2 F) (j k : Fin 3) : (quadMatrixRight F j k).IsHomogeneous d₁ := by
  rw [quadMatrixRight_apply]
  exact isHomogeneous_projLeftAlgHom ((hF.pderiv_inr k).pderiv_inr j)

/-- For a $(2, d_2)$-bihomogeneous polynomial $F$, every entry of `quadMatrixLeft F` is
homogeneous of degree $d_2$. -/
theorem isHomogeneous_quadMatrixLeft_entry {d₂ : ℕ} {F : BihomPoly R}
    (hF : IsBihomogeneous 2 d₂ F) (i j : Fin 3) : (quadMatrixLeft F i j).IsHomogeneous d₂ :=
  isHomogeneous_quadMatrixRight_entry (isBihomogeneous_bihomSwap hF) i j

/-- First-order Euler reconstruction along the right variables:
$\partial_{y_k} F = \sum_j \mathrm{embedLeft}(Q_{j, k}) y_j$ for $(d_1, 2)$-bihomogeneous $F$. -/
theorem pderiv_inr_eq_sum_quadMatrixRight {d₁ : ℕ} {F : BihomPoly R}
    (hF : IsBihomogeneous d₁ 2 F) (k : Fin 3) :
    pderiv (Sum.inr k) F =
      ∑ j : Fin 3, embedLeftAlgHom R (quadMatrixRight F j k) * bihomY j := by
  have hk := hF.pderiv_inr k
  have heul := hk.sum_bihomY_mul_pderiv_inr
  rw [one_smul] at heul
  rw [← heul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [quadMatrixRight_apply,
    embedLeftAlgHom_projLeftAlgHom_of_isBihomogeneous (hk.pderiv_inr j), mul_comm]

/-- Quadratic-form reconstruction identity along the right variables:
$2 F = \sum_{j, k} \mathrm{embedLeft}(Q_{j, k}) y_j y_k$ for $(d_1, 2)$-bihomogeneous $F$. -/
theorem two_smul_eq_sum_quadMatrixRight {d₁ : ℕ} {F : BihomPoly R}
    (hF : IsBihomogeneous d₁ 2 F) :
    2 • F = ∑ j : Fin 3, ∑ k : Fin 3,
      embedLeftAlgHom R (quadMatrixRight F j k) * bihomY j * bihomY k := by
  rw [← hF.sum_bihomY_mul_pderiv_inr]
  trans ∑ k : Fin 3, ∑ j : Fin 3,
      embedLeftAlgHom R (quadMatrixRight F j k) * bihomY j * bihomY k
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pderiv_inr_eq_sum_quadMatrixRight hF k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  · exact Finset.sum_comm

/-- Quadratic-form reconstruction identity along the left variables:
$2 F = \sum_{i, j} \mathrm{embedRight}(Q^L_{i, j}) x_i x_j$ for $(2, d_2)$-bihomogeneous $F$. -/
theorem two_smul_eq_sum_quadMatrixLeft {d₂ : ℕ} {F : BihomPoly R}
    (hF : IsBihomogeneous 2 d₂ F) :
    2 • F = ∑ i : Fin 3, ∑ j : Fin 3,
      embedRightAlgHom R (quadMatrixLeft F i j) * bihomX i * bihomX j := by
  have h := congrArg (bihomSwapAlgEquiv R)
    (two_smul_eq_sum_quadMatrixRight (isBihomogeneous_bihomSwap hF))
  simp only [map_nsmul, bihomSwapAlgEquiv_involutive, map_sum, map_mul,
    bihomSwapAlgEquiv_embedLeftAlgHom, bihomSwapAlgEquiv_bihomY, quadMatrixRight_bihomSwap] at h
  exact h

/-- The $4 \times 4$ block-diagonal Verra double-cover quadric matrix
$\mathrm{diag}(-2, Q_R(F))$ attached to the right quadric fibration. -/
noncomputable def verraDoubleCoverMatrixRight (F : BihomPoly R) :
    Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) (MvPolynomial (Fin 3) R) :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ (-2 : MvPolynomial (Fin 3) R)) 0 0 (quadMatrixRight F)

/-- The $4 \times 4$ block-diagonal Verra double-cover quadric matrix
$\mathrm{diag}(-2, Q_L(F))$ attached to the left quadric fibration. -/
noncomputable def verraDoubleCoverMatrixLeft (F : BihomPoly R) :
    Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) (MvPolynomial (Fin 3) R) :=
  verraDoubleCoverMatrixRight (bihomSwapAlgEquiv R F)

/-- Unfolding identity for `AlgebraicGeometry.verraDoubleCoverMatrixRight`. -/
theorem verraDoubleCoverMatrixRight_def (F : BihomPoly R) :
    verraDoubleCoverMatrixRight F =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ (-2 : MvPolynomial (Fin 3) R)) 0 0
        (quadMatrixRight F) := rfl

/-- Unfolding identity for `AlgebraicGeometry.verraDoubleCoverMatrixLeft`. -/
theorem verraDoubleCoverMatrixLeft_def (F : BihomPoly R) :
    verraDoubleCoverMatrixLeft F = verraDoubleCoverMatrixRight (bihomSwapAlgEquiv R F) := rfl

/-- `verraDoubleCoverMatrixRight F` is symmetric. -/
theorem verraDoubleCoverMatrixRight_isSymm (F : BihomPoly R) :
    (verraDoubleCoverMatrixRight F).IsSymm := by
  rw [verraDoubleCoverMatrixRight_def]
  refine Matrix.ext fun a b ↦ ?_
  rcases a with i | i <;> rcases b with j | j
  · rfl
  · rfl
  · rfl
  · exact congrFun (congrFun (quadMatrixRight_isSymm F) i) j

/-- `verraDoubleCoverMatrixLeft F` is symmetric. -/
theorem verraDoubleCoverMatrixLeft_isSymm (F : BihomPoly R) :
    (verraDoubleCoverMatrixLeft F).IsSymm :=
  verraDoubleCoverMatrixRight_isSymm (bihomSwapAlgEquiv R F)

/-- Determinant of the $4 \times 4$ Verra double-cover right quadric matrix:
$\det(\mathrm{diag}(-2, Q_R(F))) = -2 \det(Q_R(F))$. -/
theorem det_verraDoubleCoverMatrixRight (F : BihomPoly R) :
    (verraDoubleCoverMatrixRight F).det = -2 * (quadMatrixRight F).det := by
  rw [verraDoubleCoverMatrixRight_def, Matrix.det_fromBlocks_zero₁₂, Matrix.det_unique]; rfl

/-- Determinant of the $4 \times 4$ Verra double-cover left quadric matrix:
$\det(\mathrm{diag}(-2, Q_L(F))) = -2 \det(Q_L(F))$. -/
theorem det_verraDoubleCoverMatrixLeft (F : BihomPoly R) :
    (verraDoubleCoverMatrixLeft F).det = -2 * (quadMatrixLeft F).det :=
  det_verraDoubleCoverMatrixRight (bihomSwapAlgEquiv R F)

/-- The right planar discriminant sextic $\det(Q_R(F)) \in R[x_0, x_1, x_2]$. -/
noncomputable def discSexticRight (F : BihomPoly R) : MvPolynomial (Fin 3) R :=
  (quadMatrixRight F).det

/-- The left planar discriminant sextic $\det(Q_L(F)) \in R[y_0, y_1, y_2]$. -/
noncomputable def discSexticLeft (F : BihomPoly R) : MvPolynomial (Fin 3) R :=
  (quadMatrixLeft F).det

/-- Unfolding identity for `AlgebraicGeometry.discSexticRight`. -/
theorem discSexticRight_def (F : BihomPoly R) : discSexticRight F = (quadMatrixRight F).det := rfl

/-- Unfolding identity for `AlgebraicGeometry.discSexticLeft`. -/
theorem discSexticLeft_def (F : BihomPoly R) : discSexticLeft F = (quadMatrixLeft F).det := rfl

/-- Factor-swap identity identifying `discSexticLeft F` with
`discSexticRight (bihomSwapAlgEquiv R F)`. -/
theorem discSexticLeft_eq_discSexticRight_swap (F : BihomPoly R) :
    discSexticLeft F = discSexticRight (bihomSwapAlgEquiv R F) := rfl

@[simp, grind =]
theorem discSexticRight_bihomSwap (F : BihomPoly R) :
    discSexticRight (bihomSwapAlgEquiv R F) = discSexticLeft F := rfl

@[simp, grind =]
theorem discSexticLeft_bihomSwap (F : BihomPoly R) :
    discSexticLeft (bihomSwapAlgEquiv R F) = discSexticRight F := by
  rw [discSexticLeft_eq_discSexticRight_swap, bihomSwapAlgEquiv_involutive]

/-- Base change commutes with `discSexticRight`. -/
theorem discSexticRight_map {S : Type*} [CommRing S] (φ : R →+* S) (F : BihomPoly R) :
    discSexticRight (MvPolynomial.map φ F) = MvPolynomial.map φ (discSexticRight F) := by
  rw [discSexticRight_def, discSexticRight_def, quadMatrixRight_map]
  exact (RingHom.map_det (MvPolynomial.map φ) (quadMatrixRight F)).symm

/-- Base change commutes with `discSexticLeft`. -/
theorem discSexticLeft_map {S : Type*} [CommRing S] (φ : R →+* S) (F : BihomPoly R) :
    discSexticLeft (MvPolynomial.map φ F) = MvPolynomial.map φ (discSexticLeft F) := by
  rw [discSexticLeft_eq_discSexticRight_swap, ← map_bihomSwapAlgEquiv, discSexticRight_map,
    discSexticRight_bihomSwap]

/-- General degree-$3 d_1$ homogeneity of `discSexticRight F` for $(d_1, 2)$-bihomogeneous $F$. -/
theorem isHomogeneous_discSexticRight_of_isBihomogeneous {d₁ : ℕ} {F : BihomPoly R}
    (hF : IsBihomogeneous d₁ 2 F) : (discSexticRight F).IsHomogeneous (3 * d₁) := by
  rw [discSexticRight_def, Matrix.det_fin_three]
  have h := isHomogeneous_quadMatrixRight_entry hF
  rw [show 3 * d₁ = d₁ + d₁ + d₁ by omega]
  exact (((((((h 0 0).mul (h 1 1)).mul (h 2 2)).sub (((h 0 0).mul (h 1 2)).mul (h 2 1))).sub
    (((h 0 1).mul (h 1 0)).mul (h 2 2))).add (((h 0 1).mul (h 1 2)).mul (h 2 0))).add
    (((h 0 2).mul (h 1 0)).mul (h 2 1))).sub (((h 0 2).mul (h 1 1)).mul (h 2 0))

/-- For any $(2, 2)$-bihomogeneous form $F$, `discSexticRight F` is homogeneous of degree $6$. -/
theorem isHomogeneous_discSexticRight {F : BihomPoly R} (hF : IsBihomogeneous 2 2 F) :
    (discSexticRight F).IsHomogeneous 6 :=
  isHomogeneous_discSexticRight_of_isBihomogeneous hF

/-- For any $(2, 2)$-bihomogeneous form $F$, `discSexticLeft F` is homogeneous of degree $6$. -/
theorem isHomogeneous_discSexticLeft {F : BihomPoly R} (hF : IsBihomogeneous 2 2 F) :
    (discSexticLeft F).IsHomogeneous 6 :=
  isHomogeneous_discSexticRight (isBihomogeneous_bihomSwap hF)

end QuadricMatricesAndDiscriminants

/-! ### Part 2: Geometric smoothness and $\mathrm{PGL}_3$-equivalence -/

section GeometricSmoothnessAndProjectiveEquivalence

/-- Linear change of variables $M^* : R[X_0, X_1, X_2] \to R[X_0, X_1, X_2]$ induced by a
$3 \times 3$ matrix $M$, sending $X_i \mapsto \sum_{j=0}^2 M_{i, j} X_j$. -/
noncomputable def planeLinearChange {R : Type*} [CommSemiring R] (M : Matrix (Fin 3) (Fin 3) R) :
    MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 3) R :=
  MvPolynomial.aeval fun i ↦ ∑ j : Fin 3, C (M i j) * X j

/-- Unfolding identity for `AlgebraicGeometry.planeLinearChange`. -/
theorem planeLinearChange_def {R : Type*} [CommSemiring R] (M : Matrix (Fin 3) (Fin 3) R) :
    planeLinearChange M = MvPolynomial.aeval fun i ↦ ∑ j : Fin 3, C (M i j) * X j := rfl

@[simp, grind =]
theorem planeLinearChange_X {R : Type*} [CommSemiring R] (M : Matrix (Fin 3) (Fin 3) R)
    (i : Fin 3) : planeLinearChange M (X i) = ∑ j : Fin 3, C (M i j) * X j := by
  simp [planeLinearChange_def]

@[simp, grind =]
theorem planeLinearChange_one {R : Type*} [CommSemiring R] (f : MvPolynomial (Fin 3) R) :
    planeLinearChange (1 : Matrix (Fin 3) (Fin 3) R) f = f := by
  change planeLinearChange (1 : Matrix (Fin 3) (Fin 3) R) f = AlgHom.id R _ f
  congr 1; apply MvPolynomial.algHom_ext; intro i; simp [Matrix.one_apply]

/-- Composition law for linear coordinate changes: $M^*(N^* f) = (N M)^* f$. -/
theorem planeLinearChange_comp {R : Type*} [CommSemiring R]
    (M N : Matrix (Fin 3) (Fin 3) R) (f : MvPolynomial (Fin 3) R) :
    planeLinearChange M (planeLinearChange N f) = planeLinearChange (N * M) f := by
  change ((planeLinearChange M).comp (planeLinearChange N)) f = planeLinearChange (N * M) f
  congr 1; apply MvPolynomial.algHom_ext; intro i
  simp only [AlgHom.comp_apply, planeLinearChange_X, map_sum, map_mul]
  simp_rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq]
  calc
    ∑ k : Fin 3, C (N i k) * ∑ j : Fin 3, C (M k j) * X j
        = ∑ k : Fin 3, ∑ j : Fin 3, C (N i k * M k j) * X j :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, mul_assoc]
    _ = ∑ j : Fin 3, ∑ k : Fin 3, C (N i k * M k j) * X j := Finset.sum_comm
    _ = ∑ j : Fin 3, C ((N * M) i j) * X j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mul_apply, map_sum, Finset.sum_mul]

/-- Pointwise evaluation of a linear change of variables: $(M^* f)(x) = f(M x)$. -/
@[simp, grind =]
theorem eval_planeLinearChange {R : Type*} [CommSemiring R]
    (M : Matrix (Fin 3) (Fin 3) R) (x : Fin 3 → R) (f : MvPolynomial (Fin 3) R) :
    eval x (planeLinearChange M f) = eval (M.mulVec x) f := by
  change ((aeval x).comp (planeLinearChange M)) f = aeval (M.mulVec x) f
  congr 1; apply MvPolynomial.algHom_ext; intro i; simp [Matrix.mulVec, dotProduct]

/-- Chain rule for partial derivatives under `planeLinearChange M`. -/
theorem eval_pderiv_planeLinearChange {R : Type*} [CommSemiring R]
    (M : Matrix (Fin 3) (Fin 3) R) (x : Fin 3 → R) (j : Fin 3) (f : MvPolynomial (Fin 3) R) :
    eval x (pderiv j (planeLinearChange M f)) =
      ∑ k : Fin 3, M k j * eval (M.mulVec x) (pderiv k f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp [planeLinearChange_def]
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hp,
      eval_planeLinearChange, eval_planeLinearChange]
    have hX : eval x (pderiv j (planeLinearChange M (X i))) = M i j := by
      simp [planeLinearChange_X, map_sum, Derivation.leibniz, pderiv_X, Pi.single_apply,
        Finset.sum_ite_eq']
    rw [hX]
    trans eval (M.mulVec x) p * M i j +
        (eval (M.mulVec x) (X i) * ∑ k : Fin 3, M k j * eval (M.mulVec x) (pderiv k p))
    · ring
    · simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, eval_X, pderiv_X,
        Pi.single_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · simp [apply_ite (eval (M.mulVec x)), mul_comm]
      · exact Finset.sum_congr rfl fun k _ ↦ by ring

variable {K : Type*} [Field K]

/-- A homogeneous ternary polynomial $f \in K[X_0, X_1, X_2]$ of degree $d$ defines a
*geometrically smooth plane curve* over a field $K$ if $f$ is homogeneous of degree $d$ and at
every nonzero point $x \in \overline{K}^3$ with $f(x) = 0$, some partial derivative
$\partial_i f(x)$ is nonzero. -/
def IsSmoothPlaneCurve (d : ℕ) (f : MvPolynomial (Fin 3) K) : Prop :=
  f.IsHomogeneous d ∧
    ∀ x : Fin 3 → AlgebraicClosure K, x ≠ 0 →
      eval x (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) f) = 0 →
      ∃ i : Fin 3, eval x
        (pderiv i (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) f)) ≠ 0

/-- Definitional characterization of `AlgebraicGeometry.IsSmoothPlaneCurve`. -/
@[simp, grind =]
theorem isSmoothPlaneCurve_iff (d : ℕ) (f : MvPolynomial (Fin 3) K) :
    IsSmoothPlaneCurve d f ↔
      f.IsHomogeneous d ∧
        ∀ x : Fin 3 → AlgebraicClosure K, x ≠ 0 →
          eval x (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) f) = 0 →
          ∃ i : Fin 3, eval x
            (pderiv i (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) f)) ≠ 0 := Iff.rfl

/-- Every polynomial satisfying `IsSmoothPlaneCurve d` is homogeneous of degree $d$. -/
theorem IsSmoothPlaneCurve.isHomogeneous {d : ℕ} {f : MvPolynomial (Fin 3) K}
    (hf : IsSmoothPlaneCurve d f) : f.IsHomogeneous d := hf.1

/-- Every polynomial satisfying `IsSmoothPlaneCurve d` is nonzero. -/
theorem IsSmoothPlaneCurve.ne_zero {d : ℕ} {f : MvPolynomial (Fin 3) K}
    (hf : IsSmoothPlaneCurve d f) : f ≠ 0 := by
  rintro rfl
  have hx : (![(1 : AlgebraicClosure K), 0, 0] : Fin 3 → AlgebraicClosure K) ≠ 0 :=
    fun h0 ↦ one_ne_zero (congrFun h0 0)
  obtain ⟨i, hi⟩ := hf.2 ![1, 0, 0] hx (by simp)
  simp at hi

/-- A bihomogeneous polynomial $F \in K[x, y]$ of bidegree $(d_1, d_2)$ defines a *geometrically
smooth hypersurface* in $\mathbb{P}^2 \times \mathbb{P}^2$ over $K$ if $F$ is $(d_1, d_2)$-
bihomogeneous and at every geometric point $(x, y) \in \overline{K}^3 \times \overline{K}^3$ with
$x \neq 0$, $y \neq 0$, and $F(x, y) = 0$, some partial derivative of $F$ is nonzero. -/
def IsSmoothBihomogeneousForm (d₁ d₂ : ℕ) (F : BihomPoly K) : Prop :=
  IsBihomogeneous d₁ d₂ F ∧
    ∀ x y : Fin 3 → AlgebraicClosure K, x ≠ 0 → y ≠ 0 →
      eval (Sum.elim x y) (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) F) = 0 →
      ∃ v : Fin 3 ⊕ Fin 3, eval (Sum.elim x y)
        (pderiv v (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) F)) ≠ 0

/-- Definitional characterization of `AlgebraicGeometry.IsSmoothBihomogeneousForm`. -/
@[simp, grind =]
theorem isSmoothBihomogeneousForm_iff (d₁ d₂ : ℕ) (F : BihomPoly K) :
    IsSmoothBihomogeneousForm d₁ d₂ F ↔
      IsBihomogeneous d₁ d₂ F ∧
        ∀ x y : Fin 3 → AlgebraicClosure K, x ≠ 0 → y ≠ 0 →
          eval (Sum.elim x y) (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) F) = 0 →
          ∃ v : Fin 3 ⊕ Fin 3, eval (Sum.elim x y)
            (pderiv v (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) F)) ≠ 0 := Iff.rfl

/-- Every polynomial satisfying `IsSmoothBihomogeneousForm d₁ d₂` is $(d_1, d_2)$-bihomogeneous. -/
theorem IsSmoothBihomogeneousForm.isBihomogeneous {d₁ d₂ : ℕ} {F : BihomPoly K}
    (hF : IsSmoothBihomogeneousForm d₁ d₂ F) : IsBihomogeneous d₁ d₂ F := hF.1

/-- Every polynomial satisfying `IsSmoothBihomogeneousForm d₁ d₂` is nonzero. -/
theorem IsSmoothBihomogeneousForm.ne_zero {d₁ d₂ : ℕ} {F : BihomPoly K}
    (hF : IsSmoothBihomogeneousForm d₁ d₂ F) : F ≠ 0 := by
  rintro rfl
  have hx : (![(1 : AlgebraicClosure K), 0, 0] : Fin 3 → AlgebraicClosure K) ≠ 0 :=
    fun h0 ↦ one_ne_zero (congrFun h0 0)
  obtain ⟨v, hv⟩ := hF.2 ![1, 0, 0] ![1, 0, 0] hx hx (by simp)
  simp at hv

/-- Factor swap preserves geometric smoothness, exchanging $(d_1, d_2) \mapsto (d_2, d_1)$. -/
theorem IsSmoothBihomogeneousForm.bihomSwap {d₁ d₂ : ℕ} {F : BihomPoly K}
    (hF : IsSmoothBihomogeneousForm d₁ d₂ F) :
    IsSmoothBihomogeneousForm d₂ d₁ (bihomSwapAlgEquiv K F) := by
  refine ⟨isBihomogeneous_bihomSwap hF.1, ?_⟩
  intro x y hx hy heval
  rw [map_bihomSwapAlgEquiv, eval_bihomSwapAlgEquiv] at heval
  obtain ⟨v, hv⟩ := hF.2 y x hy hx heval
  rcases v with i | j
  · exact ⟨Sum.inr i, by
      rwa [map_bihomSwapAlgEquiv, pderiv_inr_bihomSwapAlgEquiv, eval_bihomSwapAlgEquiv]⟩
  · exact ⟨Sum.inl j, by
      rwa [map_bihomSwapAlgEquiv, pderiv_inl_bihomSwapAlgEquiv, eval_bihomSwapAlgEquiv]⟩

/-- Swapping the two $\mathbb{P}^2$ factors preserves `IsSmoothBihomogeneousForm` as an
equivalence. -/
theorem isSmoothBihomogeneousForm_bihomSwap_iff (d₁ d₂ : ℕ) (F : BihomPoly K) :
    IsSmoothBihomogeneousForm d₂ d₁ (bihomSwapAlgEquiv K F) ↔
      IsSmoothBihomogeneousForm d₁ d₂ F :=
  ⟨fun h ↦ by simpa using h.bihomSwap, fun h ↦ h.bihomSwap⟩

/-- Two degree-$d$ ternary forms $f, g \in K[X_0, X_1, X_2]$ are *geometrically projectively
equivalent* ($\mathrm{PGL}_3(\overline{K})$-equivalent) if both are homogeneous of degree $d$ and
there exist $M \in \mathrm{GL}_3(\overline{K})$ and $c \in \overline{K}^\times$ with
$g = c \cdot M^* f$ over `AlgebraicClosure K`. -/
def AreProjectivelyEquivalent (d : ℕ) (f g : MvPolynomial (Fin 3) K) : Prop :=
  f.IsHomogeneous d ∧ g.IsHomogeneous d ∧
    ∃ (M : Matrix (Fin 3) (Fin 3) (AlgebraicClosure K)) (c : (AlgebraicClosure K)ˣ),
      IsUnit M.det ∧
        MvPolynomial.map (algebraMap K (AlgebraicClosure K)) g =
          C (c : AlgebraicClosure K) *
            planeLinearChange M (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) f)

/-- Definitional characterization of `AlgebraicGeometry.AreProjectivelyEquivalent`. -/
@[simp, grind =]
theorem areProjectivelyEquivalent_iff (d : ℕ) (f g : MvPolynomial (Fin 3) K) :
    AreProjectivelyEquivalent d f g ↔
      f.IsHomogeneous d ∧ g.IsHomogeneous d ∧
        ∃ (M : Matrix (Fin 3) (Fin 3) (AlgebraicClosure K)) (c : (AlgebraicClosure K)ˣ),
          IsUnit M.det ∧
            MvPolynomial.map (algebraMap K (AlgebraicClosure K)) g =
              C (c : AlgebraicClosure K) *
                planeLinearChange M (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) f) :=
  Iff.rfl

namespace AreProjectivelyEquivalent

/-- Reflexivity of `AreProjectivelyEquivalent` on degree-$d$ homogeneous forms. -/
theorem refl {d : ℕ} {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous d) :
    AreProjectivelyEquivalent d f f := ⟨hf, hf, 1, 1, by simp, by simp⟩

/-- Symmetry of `AreProjectivelyEquivalent`. -/
theorem symm {d : ℕ} {f g : MvPolynomial (Fin 3) K} (h : AreProjectivelyEquivalent d f g) :
    AreProjectivelyEquivalent d g f := by
  rcases h with ⟨hf, hg, M, c, hM, heq⟩
  refine ⟨hg, hf, M⁻¹, c⁻¹, by rw [Matrix.det_nonsing_inv]; exact hM.ringInverse, ?_⟩
  have hstep := congrArg (planeLinearChange M⁻¹) heq
  rw [map_mul, planeLinearChange_def, aeval_C, algebraMap_eq, ← planeLinearChange_def,
    planeLinearChange_comp, Matrix.mul_nonsing_inv M hM, planeLinearChange_one] at hstep
  calc
    MvPolynomial.map (algebraMap K (AlgebraicClosure K)) f
        = C ((c⁻¹ : (AlgebraicClosure K)ˣ) : AlgebraicClosure K) *
            (C (c : AlgebraicClosure K) *
              MvPolynomial.map (algebraMap K (AlgebraicClosure K)) f) := by
          rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
    _ = C ((c⁻¹ : (AlgebraicClosure K)ˣ) : AlgebraicClosure K) *
          planeLinearChange M⁻¹ (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) g) := by
          rw [← hstep]

/-- Transitivity of `AreProjectivelyEquivalent`. -/
theorem trans {d : ℕ} {f g h : MvPolynomial (Fin 3) K}
    (h₁ : AreProjectivelyEquivalent d f g) (h₂ : AreProjectivelyEquivalent d g h) :
    AreProjectivelyEquivalent d f h := by
  rcases h₁ with ⟨hf, _, M₁, c₁, hM₁, heq₁⟩
  rcases h₂ with ⟨_, hh, M₂, c₂, hM₂, heq₂⟩
  refine ⟨hf, hh, M₁ * M₂, c₂ * c₁, by rw [Matrix.det_mul]; exact hM₁.mul hM₂, ?_⟩
  rw [heq₂, heq₁, map_mul, planeLinearChange_def, aeval_C, algebraMap_eq,
    ← planeLinearChange_def, planeLinearChange_comp, ← mul_assoc, ← map_mul]
  rfl

end AreProjectivelyEquivalent

/-- Projective equivalence preserves geometric smoothness of plane curves. -/
theorem IsSmoothPlaneCurve.of_areProjectivelyEquivalent {d : ℕ} {f g : MvPolynomial (Fin 3) K}
    (hf : IsSmoothPlaneCurve d f) (heq : AreProjectivelyEquivalent d f g) :
    IsSmoothPlaneCurve d g := by
  rcases heq with ⟨_, hg, M, c, hM, hmap⟩
  refine ⟨hg, fun x hx hgx ↦ ?_⟩
  let ι := algebraMap K (AlgebraicClosure K)
  have hMx : M.mulVec x ≠ 0 := fun h0 ↦ hx <| by
    have hinv := congrArg M⁻¹.mulVec h0
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hinv
  have hfx : eval (M.mulVec x) (MvPolynomial.map ι f) = 0 := by
    rw [hmap, map_mul, eval_C, eval_planeLinearChange] at hgx
    exact (mul_eq_zero.mp hgx).resolve_left c.ne_zero
  obtain ⟨k, hk⟩ := hf.2 (M.mulVec x) hMx hfx
  by_contra! hgrad
  have hMT : Mᵀ.mulVec (fun r ↦ eval (M.mulVec x) (pderiv r (MvPolynomial.map ι f))) = 0 := by
    ext j
    have hj := hgrad j
    rw [hmap, pderiv_C_mul, map_mul, eval_C, eval_pderiv_planeLinearChange] at hj
    simpa [Matrix.mulVec, dotProduct] using (mul_eq_zero.mp hj).resolve_left c.ne_zero
  have hMT_det : IsUnit Mᵀ.det := by rwa [Matrix.det_transpose]
  have hzero := congrArg Mᵀ⁻¹.mulVec hMT
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Mᵀ hMT_det, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hzero
  exact hk (congrFun hzero k)

end GeometricSmoothnessAndProjectiveEquivalence

/-! ### Part 3: Beauville's quadric-bundle smoothness criterion -/

section BeauvilleSmoothnessCriterion

private def cofactor3 {R : Type*} [CommRing R] (N : Matrix (Fin 3) (Fin 3) R) :
    Fin 3 → Fin 3 → R
  | 0, 0 => N 1 1 * N 2 2 - N 1 2 * N 2 1
  | 0, 1 => -(N 0 1 * N 2 2 - N 0 2 * N 2 1)
  | 0, 2 => N 0 1 * N 1 2 - N 0 2 * N 1 1
  | 1, 0 => -(N 1 0 * N 2 2 - N 1 2 * N 2 0)
  | 1, 1 => N 0 0 * N 2 2 - N 0 2 * N 2 0
  | 1, 2 => -(N 0 0 * N 1 2 - N 0 2 * N 1 0)
  | 2, 0 => N 1 0 * N 2 1 - N 1 1 * N 2 0
  | 2, 1 => -(N 0 0 * N 2 1 - N 0 1 * N 2 0)
  | 2, 2 => N 0 0 * N 1 1 - N 0 1 * N 1 0

private lemma mulVec_eq_zero_rows {R : Type*} [Semiring R] {N : Matrix (Fin 3) (Fin 3) R}
    {v : Fin 3 → R} (hv : N.mulVec v = 0) :
    N 0 0 * v 0 + N 0 1 * v 1 + N 0 2 * v 2 = 0 ∧
      N 1 0 * v 0 + N 1 1 * v 1 + N 1 2 * v 2 = 0 ∧
      N 2 0 * v 0 + N 2 1 * v 1 + N 2 2 * v 2 = 0 := by
  have hrow : ∀ r : Fin 3, N r 0 * v 0 + N r 1 * v 1 + N r 2 * v 2 = 0 := fun r ↦ by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hv r
  exact ⟨hrow 0, hrow 1, hrow 2⟩

private lemma det_mul_coord_eq_zero {R : Type*} [CommRing R] (N : Matrix (Fin 3) (Fin 3) R)
    (v : Fin 3 → R) (hv : N.mulVec v = 0) (k : Fin 3) : N.det * v k = 0 := by
  obtain ⟨h0, h1, h2⟩ := mulVec_eq_zero_rows hv
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.det_fin_three] <;>
    grind

private lemma cofactor3_mul_coord {R : Type*} [CommRing R] (N : Matrix (Fin 3) (Fin 3) R)
    (v : Fin 3 → R) (hv : N.mulVec v = 0) (i j k : Fin 3) :
    cofactor3 N j i * v k = cofactor3 N k i * v j := by
  obtain ⟨h0, h1, h2⟩ := mulVec_eq_zero_rows hv
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cofactor3] <;> grind

private lemma cofactor3_symm {R : Type*} [CommRing R] {N : Matrix (Fin 3) (Fin 3) R}
    (hSymm : N.IsSymm) (i j : Fin 3) : cofactor3 N j i = cofactor3 N i j := by
  have s10 : N 1 0 = N 0 1 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hSymm 0) 1
  have s20 : N 2 0 = N 0 2 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hSymm 0) 2
  have s21 : N 2 1 = N 1 2 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hSymm 1) 2
  fin_cases i <;> fin_cases j <;>
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cofactor3] <;>
    rw [s10, s20, s21] <;> ring

private lemma cofactor3_mul_sq {R : Type*} [CommRing R] {N : Matrix (Fin 3) (Fin 3) R}
    (hSymm : N.IsSymm) {v : Fin 3 → R} (hv : N.mulVec v = 0) (i j k : Fin 3) :
    cofactor3 N j i * v k ^ 2 = cofactor3 N k k * (v i * v j) := by
  calc
    cofactor3 N j i * v k ^ 2 = (cofactor3 N j i * v k) * v k := by ring
    _ = (cofactor3 N k i * v j) * v k := by rw [cofactor3_mul_coord N v hv i j k]
    _ = (cofactor3 N i k * v k) * v j := by rw [cofactor3_symm hSymm i k]; ring
    _ = (cofactor3 N k k * v i) * v j := by rw [cofactor3_mul_coord N v hv k i k]
    _ = cofactor3 N k k * (v i * v j) := by ring

private lemma eval_pderiv_det_fin_three {R : Type*} [CommRing R]
    (M : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) R)) (x : Fin 3 → R) (m : Fin 3) :
    eval x (pderiv m M.det) =
      ∑ i : Fin 3, ∑ j : Fin 3, cofactor3 (M.map (eval x)) j i * eval x (pderiv m (M i j)) := by
  rw [Matrix.det_fin_three]
  simp only [Fin.sum_univ_three, map_sub, map_add, map_mul, Derivation.leibniz, smul_eq_mul,
    Matrix.map_apply, cofactor3]
  ring

private lemma two_smul_pderiv_inl_eq_sum_quadMatrixRight {R : Type*} [CommRing R]
    {F : BihomPoly R} (hF : IsBihomogeneous 2 2 F) (m : Fin 3) :
    2 • pderiv (Sum.inl m) F =
      ∑ j : Fin 3, ∑ k : Fin 3,
        embedLeftAlgHom R (pderiv m (quadMatrixRight F j k)) * bihomY j * bihomY k := by
  have hrec := congrArg (pderiv (Sum.inl m)) (two_smul_eq_sum_quadMatrixRight hF)
  rw [map_nsmul] at hrec
  refine hrec.trans ?_
  simp only [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Derivation.leibniz, Derivation.leibniz]; simp [smul_eq_mul]; ring

variable {K : Type*} [Field K]

/-- **Beauville's quadric-bundle smoothness criterion (right discriminant)**: for any
$(2, 2)$-bihomogeneous form $F \in K[x, y]$, if the planar discriminant sextic `discSexticRight F`
is geometrically smooth, then $F$ defines a geometrically smooth $(2, 2)$-hypersurface in
$\mathbb{P}^2 \times \mathbb{P}^2$. -/
theorem isSmoothBihomogeneousForm_of_isSmoothPlaneCurve_discSexticRight
    {F : BihomPoly K} (hF : IsBihomogeneous 2 2 F)
    (hS : IsSmoothPlaneCurve 6 (discSexticRight F)) :
    IsSmoothBihomogeneousForm 2 2 F := by
  refine ⟨hF, fun x y hx hy _ ↦ ?_⟩
  by_contra! hgrad
  let ι := algebraMap K (AlgebraicClosure K)
  let Fbar := MvPolynomial.map ι F
  have hFbar : IsBihomogeneous 2 2 Fbar := hF.map ι
  have hSymm : ((quadMatrixRight Fbar).map (eval x)).IsSymm := by
    refine Matrix.ext fun i j ↦ ?_
    simpa [Matrix.transpose_apply] using
      congrArg (eval x) (congrFun (congrFun (quadMatrixRight_isSymm Fbar) i) j)
  have hNy : ((quadMatrixRight Fbar).map (eval x)).mulVec y = 0 := by
    ext k
    have hk : eval (Sum.elim x y) (pderiv (Sum.inr k) Fbar) = 0 := hgrad (Sum.inr k)
    rw [pderiv_inr_eq_sum_quadMatrixRight hFbar k] at hk
    simp only [map_sum, map_mul, eval_embedLeftAlgHom, eval_bihomY] at hk
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← hk]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hs := congrFun (congrFun (quadMatrixRight_isSymm Fbar) j) k
    rw [Matrix.transpose_apply] at hs; rw [Matrix.map_apply, hs]
  obtain ⟨k, hyk⟩ : ∃ k : Fin 3, y k ≠ 0 := Function.ne_iff.mp hy
  have hdet0 : ((quadMatrixRight Fbar).map (eval x)).det = 0 :=
    (mul_eq_zero.mp (det_mul_coord_eq_zero _ y hNy k)).resolve_right hyk
  have hS_map : MvPolynomial.map ι (discSexticRight F) = (quadMatrixRight Fbar).det := by
    rw [← discSexticRight_map, discSexticRight_def]
  have hSeval : eval x (MvPolynomial.map ι (discSexticRight F)) = 0 := by
    rw [hS_map]; exact (RingHom.map_det (eval x) (quadMatrixRight Fbar)).trans hdet0
  obtain ⟨m, hm⟩ := hS.2 x hx hSeval
  apply hm; rw [hS_map]
  apply (mul_eq_zero.mp ?_).resolve_right (pow_ne_zero 2 hyk)
  rw [eval_pderiv_det_fin_three (quadMatrixRight Fbar) x m, Finset.sum_mul]
  simp_rw [Finset.sum_mul]
  have hstep : ∑ i : Fin 3, ∑ j : Fin 3,
      cofactor3 ((quadMatrixRight Fbar).map (eval x)) j i *
        eval x (pderiv m (quadMatrixRight Fbar i j)) * y k ^ 2 =
      cofactor3 ((quadMatrixRight Fbar).map (eval x)) k k * ∑ i : Fin 3, ∑ j : Fin 3,
        eval x (pderiv m (quadMatrixRight Fbar i j)) * y i * y j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    linear_combination eval x (pderiv m (quadMatrixRight Fbar i j)) *
      cofactor3_mul_sq hSymm hNy i j k
  rw [hstep]
  have hxm : eval (Sum.elim x y) (2 • pderiv (Sum.inl m) Fbar) = 0 := by
    rw [map_nsmul, hgrad (Sum.inl m), smul_zero]
  rw [two_smul_pderiv_inl_eq_sum_quadMatrixRight hFbar m] at hxm
  simp only [map_sum, map_mul, eval_embedLeftAlgHom, eval_bihomY] at hxm
  rw [hxm, mul_zero]

/-- **Beauville's quadric-bundle smoothness criterion (left discriminant)**: geometric smoothness
of `discSexticLeft F` implies geometric smoothness of the $(2, 2)$-bihomogeneous form $F$. -/
theorem isSmoothBihomogeneousForm_of_isSmoothPlaneCurve_discSexticLeft
    {F : BihomPoly K} (hF : IsBihomogeneous 2 2 F)
    (hS : IsSmoothPlaneCurve 6 (discSexticLeft F)) :
    IsSmoothBihomogeneousForm 2 2 F := by
  rw [← isSmoothBihomogeneousForm_bihomSwap_iff]
  exact isSmoothBihomogeneousForm_of_isSmoothPlaneCurve_discSexticRight
    (isBihomogeneous_bihomSwap hF) (by rwa [discSexticRight_bihomSwap])

end BeauvilleSmoothnessCriterion

/-! ### Part 4: Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive witness: the Fermat sextic $X_0^6 + X_1^6 + X_2^6$ is smooth over $\mathbb{Q}$. -/
theorem isSmoothPlaneCurve_fermatSextic_rat :
    IsSmoothPlaneCurve 6 ((X 0 ^ 6 + X 1 ^ 6 + X 2 ^ 6 : MvPolynomial (Fin 3) ℚ)) := by
  refine ⟨(((isHomogeneous_X ℚ (0 : Fin 3)).pow 6).add
      ((isHomogeneous_X ℚ (1 : Fin 3)).pow 6)).add ((isHomogeneous_X ℚ (2 : Fin 3)).pow 6), ?_⟩
  intro x hx _; by_contra! hgrad; apply hx; ext i
  have h6 : (6 : AlgebraicClosure ℚ) * x i ^ 5 = 0 := by
    fin_cases i
    · simpa [pderiv_X] using hgrad 0
    · simpa [pderiv_X] using hgrad 1
    · simpa [pderiv_X] using hgrad 2
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h6).resolve_left (by norm_num))

/-- Negative witness: $X_0^6$ is singular at $[0 : 1 : 0]$ over $\mathbb{Q}$. -/
theorem not_isSmoothPlaneCurve_X_pow_six_rat :
    ¬ IsSmoothPlaneCurve 6 ((X 0 ^ 6 : MvPolynomial (Fin 3) ℚ)) := by
  intro h
  obtain ⟨i, hi⟩ := h.2 ![0, 1, 0] (fun h0 ↦ one_ne_zero (congrFun h0 1)) (by simp)
  fin_cases i <;> simp [pderiv_X] at hi

/-- Positive witness: $x_0 y_0 + x_1 y_1 + x_2 y_2$ is a smooth $(1, 1)$-form over $\mathbb{Q}$. -/
theorem isSmoothBihomogeneousForm_one_one_rat :
    IsSmoothBihomogeneousForm 1 1
      (bihomX 0 * bihomY 0 + bihomX 1 * bihomY 1 + bihomX 2 * bihomY 2 : BihomPoly ℚ) := by
  refine ⟨(((isBihomogeneous_bihomX 0).mul (isBihomogeneous_bihomY 0)).add
      ((isBihomogeneous_bihomX 1).mul (isBihomogeneous_bihomY 1))).add
      ((isBihomogeneous_bihomX 2).mul (isBihomogeneous_bihomY 2)), fun _ y _ hy _ ↦ ?_⟩
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, y j ≠ 0 := Function.ne_iff.mp hy
  exact ⟨Sum.inl j, by fin_cases j <;> simpa [Derivation.leibniz, smul_eq_mul] using hj⟩

/-- Negative witness: $x_0^2 y_0^2$ is singular at $([1 : 0 : 0], [0 : 1 : 0])$ over $\mathbb{Q}$.
-/
theorem not_isSmoothBihomogeneousForm_two_two_monomial_rat :
    ¬ IsSmoothBihomogeneousForm 2 2 (bihomX 0 ^ 2 * bihomY 0 ^ 2 : BihomPoly ℚ) := by
  intro h
  obtain ⟨v, hv⟩ := h.2 ![1, 0, 0] ![0, 1, 0] (fun h0 ↦ one_ne_zero (congrFun h0 0))
    (fun h0 ↦ one_ne_zero (congrFun h0 1)) (by simp)
  rcases v with i | j
  · fin_cases i <;> simp [Derivation.leibniz, smul_eq_mul] at hv
  · fin_cases j <;> simp [Derivation.leibniz, smul_eq_mul] at hv

/-- A smooth signed-Hankel $(2, 2)$-bihomogeneous form whose right discriminant sextic is
$8(-X_0^6 - X_1^6 + X_2^6 + X_0^2 X_1^2 X_2^2)$. -/
noncomputable def smoothHankelBihomForm {R : Type*} [CommRing R] : BihomPoly R :=
  bihomX 0 ^ 2 * bihomY 0 ^ 2 - bihomX 2 ^ 2 * bihomY 1 ^ 2 + bihomX 1 ^ 2 * bihomY 2 ^ 2 +
    2 * bihomX 1 ^ 2 * bihomY 0 * bihomY 1 + 2 * bihomX 2 ^ 2 * bihomY 0 * bihomY 2 +
    2 * bihomX 0 ^ 2 * bihomY 1 * bihomY 2

/-- Unfolding identity for `AlgebraicGeometry.smoothHankelBihomForm`. -/
theorem smoothHankelBihomForm_def {R : Type*} [CommRing R] :
    (smoothHankelBihomForm : BihomPoly R) =
      bihomX 0 ^ 2 * bihomY 0 ^ 2 - bihomX 2 ^ 2 * bihomY 1 ^ 2 + bihomX 1 ^ 2 * bihomY 2 ^ 2 +
        2 * bihomX 1 ^ 2 * bihomY 0 * bihomY 1 + 2 * bihomX 2 ^ 2 * bihomY 0 * bihomY 2 +
        2 * bihomX 0 ^ 2 * bihomY 1 * bihomY 2 := rfl

/-- `smoothHankelBihomForm` is $(2, 2)$-bihomogeneous over every commutative ring. -/
theorem isBihomogeneous_smoothHankelBihomForm {R : Type*} [CommRing R] :
    IsBihomogeneous 2 2 (smoothHankelBihomForm : BihomPoly R) := by
  have hx2 : ∀ i : Fin 3, IsBihomogeneous 2 0 (bihomX i ^ 2 : BihomPoly R) := fun i ↦ by
    simpa using (isBihomogeneous_bihomX (R := R) i).pow 2
  have hy2 : ∀ j : Fin 3, IsBihomogeneous 0 2 (bihomY j ^ 2 : BihomPoly R) := fun j ↦ by
    simpa using (isBihomogeneous_bihomY (R := R) j).pow 2
  have h2m : ∀ i j k : Fin 3,
      IsBihomogeneous 2 2 (2 * bihomX i ^ 2 * bihomY j * bihomY k : BihomPoly R) := fun i j k ↦ by
    have h := (hx2 i).mul ((isBihomogeneous_bihomY j).mul (isBihomogeneous_bihomY k))
    convert h.add h using 1; ring
  rw [smoothHankelBihomForm_def]
  exact ((((((hx2 0).mul (hy2 0)).sub ((hx2 2).mul (hy2 1))).add ((hx2 1).mul (hy2 2))).add
    (h2m 1 0 1)).add (h2m 2 0 2)).add (h2m 0 1 2)

private lemma discSexticRight_smoothHankelBihomForm {R : Type*} [CommRing R] :
    discSexticRight (smoothHankelBihomForm : BihomPoly R) =
      C 8 * (-(X 0 ^ 6) - X 1 ^ 6 + X 2 ^ 6 + X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2) := by
  have hQ : quadMatrixRight (smoothHankelBihomForm : BihomPoly R) =
      Matrix.of fun
        | 0, 0 => 2 * X 0 ^ 2 | 0, 1 => 2 * X 1 ^ 2 | 0, 2 => 2 * X 2 ^ 2
        | 1, 0 => 2 * X 1 ^ 2 | 1, 1 => -(2 * X 2 ^ 2) | 1, 2 => 2 * X 0 ^ 2
        | 2, 0 => 2 * X 2 ^ 2 | 2, 1 => 2 * X 0 ^ 2 | 2, 2 => 2 * X 1 ^ 2 := by
    refine Matrix.ext fun j k ↦ ?_
    rw [quadMatrixRight_apply, smoothHankelBihomForm_def]
    fin_cases j <;> fin_cases k <;> simp [Derivation.leibniz, smul_eq_mul, map_ofNat] <;> ring
  rw [discSexticRight_def, hQ, Matrix.det_fin_three]; simp only [Matrix.of_apply, map_ofNat]; ring

/-- Active witness for Beauville's criterion: `discSexticRight smoothHankelBihomForm` is smooth
over $\mathbb{Q}$. -/
theorem isSmoothPlaneCurve_discSexticRight_smoothHankelBihomForm_rat :
    IsSmoothPlaneCurve 6 (discSexticRight (smoothHankelBihomForm : BihomPoly ℚ)) := by
  refine ⟨isHomogeneous_discSexticRight isBihomogeneous_smoothHankelBihomForm, fun x hx _ ↦ ?_⟩
  by_contra! hgrad
  have hS : MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ))
      (discSexticRight (smoothHankelBihomForm : BihomPoly ℚ)) =
      C 8 * (-(X 0 ^ 6) - X 1 ^ 6 + X 2 ^ 6 + X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2) := by
    rw [discSexticRight_smoothHankelBihomForm]; simp
  have h0 : 16 * x 0 * (-3 * x 0 ^ 4 + x 1 ^ 2 * x 2 ^ 2) = 0 := by
    have h := hgrad 0; rw [hS] at h
    convert h using 1; simp [Derivation.leibniz, pderiv_X, smul_eq_mul]; ring
  have h1 : 16 * x 1 * (-3 * x 1 ^ 4 + x 0 ^ 2 * x 2 ^ 2) = 0 := by
    have h := hgrad 1; rw [hS] at h
    convert h using 1; simp [Derivation.leibniz, pderiv_X, smul_eq_mul]; ring
  have h2 : 16 * x 2 * (3 * x 2 ^ 4 + x 0 ^ 2 * x 1 ^ 2) = 0 := by
    have h := hgrad 2; rw [hS] at h
    convert h using 1; simp [Derivation.leibniz, pderiv_X, smul_eq_mul]; ring
  have h16 : (16 : AlgebraicClosure ℚ) ≠ 0 := by norm_num
  have hpow : ∀ c a : AlgebraicClosure ℚ, c ≠ 0 → c * a ^ 5 = 0 → a = 0 :=
    fun c a hc hca ↦ eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hca).resolve_left hc)
  by_cases hx0 : x 0 = 0
  · have hx1 : x 1 = 0 := hpow (-48) (x 1) (by norm_num) (by rw [hx0] at h1; linear_combination h1)
    have hx2 : x 2 = 0 := hpow 48 (x 2) (by norm_num) (by rw [hx0] at h2; linear_combination h2)
    exact hx (funext fun i ↦ by fin_cases i <;> assumption)
  · by_cases hx1 : x 1 = 0
    · exact hx0 (hpow (-48) (x 0) (by norm_num) (by rw [hx1] at h0; linear_combination h0))
    · by_cases hx2 : x 2 = 0
      · exact hx0 (hpow (-48) (x 0) (by norm_num) (by rw [hx2] at h0; linear_combination h0))
      · have e0 := (mul_eq_zero.mp h0).resolve_left (mul_ne_zero h16 hx0)
        have e1 := (mul_eq_zero.mp h1).resolve_left (mul_ne_zero h16 hx1)
        have e2 := (mul_eq_zero.mp h2).resolve_left (mul_ne_zero h16 hx2)
        have hprod : (28 : AlgebraicClosure ℚ) * (x 0 * x 1 * x 2) ^ 4 = 0 := by
          linear_combination -9 * x 1 ^ 4 * x 2 ^ 4 * e0 - 3 * x 1 ^ 2 * x 2 ^ 6 * e1 +
            x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 4 * e2
        exact pow_ne_zero 4 (mul_ne_zero (mul_ne_zero hx0 hx1) hx2)
          ((mul_eq_zero.mp hprod).resolve_left (by norm_num))

/-- Positive witness for `IsSmoothBihomogeneousForm 2 2`: `smoothHankelBihomForm` is geometrically
smooth over $\mathbb{Q}$ by Beauville's criterion. -/
theorem isSmoothBihomogeneousForm_smoothHankelBihomForm_rat :
    IsSmoothBihomogeneousForm 2 2 (smoothHankelBihomForm : BihomPoly ℚ) :=
  isSmoothBihomogeneousForm_of_isSmoothPlaneCurve_discSexticRight
    isBihomogeneous_smoothHankelBihomForm
    isSmoothPlaneCurve_discSexticRight_smoothHankelBihomForm_rat

end Witnesses

end AlgebraicGeometry
