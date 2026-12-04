module

public import PaperLib.AlgebraicGeometry.RealMatrix.SpecialLinear

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.Roots

/-!
# Indefinite Orthogonal Groups, Irreducibility, and Arithmetic Orthogonal Lattices

This module develops diagonal indefinite quadratic forms $Q_{\mu,\nu}$ on $\mathbb{R}^{p+q}$,
their real and integer special orthogonal groups $\mathrm{SO}(p, q)(\mathbb{R})$ and
$\mathrm{SO}(Q_{\mu,\nu})(\mathbb{R})$, diagonal scaling conjugacy and conjugacy invariance of
Zariski-geometric linear-action properties, real irreducibility of $\mathrm{SO}(p, q)(\mathbb{R})$
and $\mathrm{SO}(Q_{\mu,\nu})(\mathbb{R})$ for $p, q \ge 1$ and $p + q \ge 3$, the (Lean with
standard axioms) arithmetic orthogonal lattice interface `HasArithmeticOrthogonalLattice`, and an
unconditional
signature $(2, 1)$ arithmetic lattice witness via the spin homomorphism
$\mathrm{SL}_2(\mathbb{R}) \to \mathrm{SO}(2, 1)(\mathbb{R})$.

## Main declarations

* `RealMatrix.indefiniteDiagWeights`, `RealMatrix.signatureDiagWeights`,
  `RealMatrix.indefiniteQuadForm`: diagonal indefinite quadratic forms and their splitting,
  scaling, and dot-product identities.
* `RealMatrix.specialOrthogonalDiag`, `RealMatrix.specialOrthogonalPQ`,
  `RealMatrix.specialOrthogonalIndefinite`, `RealMatrix.indefiniteScaleGL`: diagonal special
  orthogonal groups, Zariski closedness, quadratic-form invariance, and scaling conjugacy.
* `RealMatrix.isIrreducibleLinearAction_conj`, `RealMatrix.isStronglyIrreducible_conj`,
  `RealMatrix.isZariskiConnected_conj`, `RealMatrix.hasNoCompactFactors_conj`: conjugacy
  invariance in `GL (Fin N) ℝ`.
* `RealMatrix.isIrreducibleLinearAction_specialOrthogonal`,
  `RealMatrix.isIrreducibleLinearAction_specialOrthogonalPQ`,
  `RealMatrix.isIrreducibleLinearAction_specialOrthogonalIndefinite`: real irreducibility of
  compact $\mathrm{SO}(n)$ ($n \ge 1$) and indefinite $\mathrm{SO}(p, q)$ /
  $\mathrm{SO}(Q_{\mu,\nu})$ ($p, q \ge 1$, $p + q \ge 3$).
* `RealMatrix.HasArithmeticOrthogonalLattice`,
  `RealMatrix.exists_fg_stronglyIrreducible_of_hasArithmeticOrthogonalLattice`: proved in Lean with
  standard axioms, arithmetic
  orthogonal lattice predicate and extraction of strongly irreducible finitely generated subgroups.
* `RealMatrix.unipotentOrthogonalIntSubgroup`,
  `RealMatrix.unipotentOrthogonalIntSubgroup_map_le_specialOrthogonalPQ`,
  `RealMatrix.isZariskiConnected_zariskiClosureGL_unipotentOrthogonalIntSubgroup`,
  `RealMatrix.hasNoCompactFactors_zariskiClosureGL_unipotentOrthogonalIntSubgroup`,
  `RealMatrix.hasArithmeticOrthogonalLattice_two_one`,
  `RealMatrix.isStronglyIrreducible_unipotentOrthogonalIntSubgroup_two_one`: unconditional
  signature $(2, 1)$ arithmetic lattice witness.
* `RealMatrix.not_isIrreducibleLinearAction_specialOrthogonalPQ_one_one`: sharpness witness
  showing $p + q \ge 3$ is necessary for irreducibility of $\mathrm{SO}(p, q)$.
-/

@[expose] public section

namespace RealMatrix

open Matrix MvPolynomial

/-! ## Diagonal Indefinite Quadratic Forms and Special Orthogonal Groups -/

section DiagonalOrthogonal

/-- Diagonal weight vector on `Fin (p + q)` equal to `μ` on the first `p` coordinates and `-ν` on
the last `q` coordinates. -/
def indefiniteDiagWeights {p q : ℕ} (μ : Fin p → ℝ) (ν : Fin q → ℝ) : Fin (p + q) → ℝ :=
  Fin.addCases μ (fun j ↦ -ν j)

lemma indefiniteDiagWeights_def {p q : ℕ} (μ : Fin p → ℝ) (ν : Fin q → ℝ) :
    indefiniteDiagWeights μ ν = Fin.addCases μ (fun j ↦ -ν j) := rfl

@[simp, grind =] theorem indefiniteDiagWeights_castAdd {p q : ℕ} (μ : Fin p → ℝ) (ν : Fin q → ℝ)
    (i : Fin p) : indefiniteDiagWeights μ ν (Fin.castAdd q i) = μ i := Fin.addCases_left i

@[simp, grind =] theorem indefiniteDiagWeights_natAdd {p q : ℕ} (μ : Fin p → ℝ) (ν : Fin q → ℝ)
    (j : Fin q) : indefiniteDiagWeights μ ν (Fin.natAdd p j) = -ν j := Fin.addCases_right j

/-- Standard signature `(p, q)` diagonal weights (`1` on the first `p`, `-1` on the last `q`). -/
def signatureDiagWeights (p q : ℕ) : Fin (p + q) → ℝ :=
  indefiniteDiagWeights (fun _ ↦ 1) (fun _ ↦ 1)

lemma signatureDiagWeights_def (p q : ℕ) :
    signatureDiagWeights p q = indefiniteDiagWeights (fun _ ↦ 1) (fun _ ↦ 1) := rfl

@[simp, grind =] theorem signatureDiagWeights_castAdd (p q : ℕ) (i : Fin p) :
    signatureDiagWeights p q (Fin.castAdd q i) = 1 := indefiniteDiagWeights_castAdd _ _ i

@[simp, grind =] theorem signatureDiagWeights_natAdd (p q : ℕ) (j : Fin q) :
    signatureDiagWeights p q (Fin.natAdd p j) = -1 := indefiniteDiagWeights_natAdd _ _ j

/-- The diagonal indefinite quadratic form
`Q_{μ,ν}(z) = ∑ i, μ i * z_i^2 - ∑ j, ν j * z_{p + j}^2`. -/
def indefiniteQuadForm {p q : ℕ} (μ : Fin p → ℝ) (ν : Fin q → ℝ) (z : Fin (p + q) → ℝ) : ℝ :=
  ∑ i : Fin (p + q), indefiniteDiagWeights μ ν i * (z i) ^ 2

lemma indefiniteQuadForm_def {p q : ℕ} (μ : Fin p → ℝ) (ν : Fin q → ℝ) (z : Fin (p + q) → ℝ) :
    indefiniteQuadForm μ ν z = ∑ i : Fin (p + q), indefiniteDiagWeights μ ν i * (z i) ^ 2 := rfl

/-- Splitting `indefiniteQuadForm` into its positive and negative coordinate blocks. -/
theorem indefiniteQuadForm_split {p q : ℕ} (μ : Fin p → ℝ) (ν : Fin q → ℝ) (z : Fin (p + q) → ℝ) :
    indefiniteQuadForm μ ν z =
      (∑ i : Fin p, μ i * (z (Fin.castAdd q i)) ^ 2) -
        ∑ j : Fin q, ν j * (z (Fin.natAdd p j)) ^ 2 := by
  rw [indefiniteQuadForm_def, Fin.sum_univ_add]
  simp only [indefiniteDiagWeights_castAdd, indefiniteDiagWeights_natAdd, neg_mul,
    Finset.sum_neg_distrib, sub_eq_add_neg]

@[simp] theorem indefiniteQuadForm_smul {p q : ℕ} (μ : Fin p → ℝ) (ν : Fin q → ℝ) (c : ℝ)
    (z : Fin (p + q) → ℝ) : indefiniteQuadForm μ ν (c • z) = c ^ 2 * indefiniteQuadForm μ ν z := by
  simp only [indefiniteQuadForm_def, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Matrix dot-product representation of `indefiniteQuadForm`. -/
theorem indefiniteQuadForm_eq_dotProduct {p q : ℕ} (μ : Fin p → ℝ) (ν : Fin q → ℝ)
    (z : Fin (p + q) → ℝ) :
    indefiniteQuadForm μ ν z =
      dotProduct z ((Matrix.diagonal (indefiniteDiagWeights μ ν)).mulVec z) := by
  simp only [indefiniteQuadForm_def, dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The special orthogonal group `SO(diag w, ℝ) ≤ GL (Fin N) ℝ` preserving `Matrix.diagonal w`
with determinant `1`. -/
def specialOrthogonalDiag {N : ℕ} (w : Fin N → ℝ) : Subgroup (GL (Fin N) ℝ) where
  carrier := {g : GL (Fin N) ℝ |
    (g : Matrix (Fin N) (Fin N) ℝ)ᵀ * Matrix.diagonal w * (g : Matrix (Fin N) (Fin N) ℝ) =
      Matrix.diagonal w ∧ (g : Matrix (Fin N) (Fin N) ℝ).det = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := ⟨by
    calc ((a * b : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ)ᵀ * Matrix.diagonal w *
          ((a * b : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ)
        = (b : Matrix (Fin N) (Fin N) ℝ)ᵀ * ((a : Matrix (Fin N) (Fin N) ℝ)ᵀ * Matrix.diagonal w *
            (a : Matrix (Fin N) (Fin N) ℝ)) * (b : Matrix (Fin N) (Fin N) ℝ) := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Matrix.diagonal w := by rw [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  inv_mem' {a} ha := by
    have hdet : ((a⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ).det = 1 := by
      have hm : ((a⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ).det *
          (a : Matrix (Fin N) (Fin N) ℝ).det = 1 := by
        rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
      rw [ha.2, mul_one] at hm; exact hm
    have hL : ((a⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ)ᵀ *
        (a : Matrix (Fin N) (Fin N) ℝ)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.transpose_one]
    refine ⟨?_, hdet⟩
    calc ((a⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ)ᵀ * Matrix.diagonal w *
          ((a⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ)
        = (((a⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ)ᵀ * (a : Matrix (Fin N) (Fin N) ℝ)ᵀ) *
            Matrix.diagonal w * ((a : Matrix (Fin N) (Fin N) ℝ) *
              ((a⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ)) := by
          conv_lhs => rw [← ha.1]
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal w := by rw [hL, a.mul_inv, Matrix.one_mul, Matrix.mul_one]

lemma specialOrthogonalDiag_def {N : ℕ} (w : Fin N → ℝ) :
    (specialOrthogonalDiag w : Set (GL (Fin N) ℝ)) =
      {g : GL (Fin N) ℝ |
        (g : Matrix (Fin N) (Fin N) ℝ)ᵀ * Matrix.diagonal w * (g : Matrix (Fin N) (Fin N) ℝ) =
          Matrix.diagonal w ∧ (g : Matrix (Fin N) (Fin N) ℝ).det = 1} := rfl

@[simp, grind =] theorem mem_specialOrthogonalDiag_iff {N : ℕ} {w : Fin N → ℝ}
    {g : GL (Fin N) ℝ} :
    g ∈ specialOrthogonalDiag w ↔
      (g : Matrix (Fin N) (Fin N) ℝ)ᵀ * Matrix.diagonal w * (g : Matrix (Fin N) (Fin N) ℝ) =
        Matrix.diagonal w ∧ (g : Matrix (Fin N) (Fin N) ℝ).det = 1 := Iff.rfl

/-- `glMatrixSet (specialOrthogonalDiag w)` is Zariski closed in `Matrix (Fin N) (Fin N) ℝ`. -/
theorem isMatrixZariskiClosed_specialOrthogonalDiag {N : ℕ} (w : Fin N → ℝ) :
    IsMatrixZariskiClosed (glMatrixSet (specialOrthogonalDiag w)) := by
  let P : Fin N → Fin N → MvPolynomial (Fin N × Fin N) ℝ :=
    fun i j ↦ ∑ k : Fin N, C (w k) * X (k, i) * X (k, j)
  have heval : ∀ (A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N),
      matrixEval A (P i j) = (Aᵀ * Matrix.diagonal w * A) i j := fun A i j ↦ by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [P, matrixEval_sum, matrixEval_mul, matrixEval_C, matrixEval_X,
      Matrix.diagonal_mul, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hset : glMatrixSet (specialOrthogonalDiag w) =
      (⋂ p : Fin N × Fin N,
        {A : Matrix (Fin N) (Fin N) ℝ |
          matrixEval A (P p.1 p.2) = matrixEval A (C (Matrix.diagonal w p.1 p.2))}) ∩
      {A : Matrix (Fin N) (Fin N) ℝ | A.det = 1} := by
    ext A; simp only [mem_glMatrixSet_iff, mem_specialOrthogonalDiag_iff, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_ofPred_eq, heval, matrixEval_C]
    exact ⟨fun ⟨_, ⟨ho, hd⟩, hA⟩ ↦ hA ▸ ⟨fun p ↦ by rw [ho], hd⟩,
      fun ⟨ho, hd⟩ ↦ ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero A (hd ▸ one_ne_zero),
        ⟨Matrix.ext fun i j ↦ ho (i, j), hd⟩, rfl⟩⟩
  rw [hset]
  exact (isMatrixZariskiClosed_iInter fun _ ↦ isMatrixZariskiClosed_eq_of_poly _ _).inter
    isMatrixZariskiClosed_det_eq_one

/-- `specialOrthogonalDiag w` equals its Zariski closure in `GL (Fin N) ℝ`. -/
theorem zariskiClosureGL_specialOrthogonalDiag {N : ℕ} (w : Fin N → ℝ) :
    zariskiClosureGL (specialOrthogonalDiag w) = specialOrthogonalDiag w :=
  zariskiClosureGL_eq_self_of_isClosed (isMatrixZariskiClosed_specialOrthogonalDiag w)

/-- Elements of `specialOrthogonalDiag (indefiniteDiagWeights μ ν)` preserve
`indefiniteQuadForm`. -/
theorem indefiniteQuadForm_mulVec_of_mem {p q : ℕ} {μ : Fin p → ℝ} {ν : Fin q → ℝ}
    {g : GL (Fin (p + q)) ℝ} (hg : g ∈ specialOrthogonalDiag (indefiniteDiagWeights μ ν))
    (z : Fin (p + q) → ℝ) :
    indefiniteQuadForm μ ν ((g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) *ᵥ z) =
      indefiniteQuadForm μ ν z := by
  rw [indefiniteQuadForm_eq_dotProduct, indefiniteQuadForm_eq_dotProduct,
    Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, (mem_specialOrthogonalDiag_iff.1 hg).1]

/-- The standard indefinite special orthogonal group `SO(p, q)(ℝ) ≤ GL (Fin (p + q)) ℝ`. -/
def specialOrthogonalPQ (p q : ℕ) : Subgroup (GL (Fin (p + q)) ℝ) :=
  specialOrthogonalDiag (signatureDiagWeights p q)

lemma specialOrthogonalPQ_def (p q : ℕ) :
    specialOrthogonalPQ p q = specialOrthogonalDiag (signatureDiagWeights p q) := rfl

@[simp, grind =] theorem mem_specialOrthogonalPQ_iff {p q : ℕ} {g : GL (Fin (p + q)) ℝ} :
    g ∈ specialOrthogonalPQ p q ↔
      (g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)ᵀ * Matrix.diagonal (signatureDiagWeights p q) *
        (g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) = Matrix.diagonal (signatureDiagWeights p q) ∧
        (g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ).det = 1 := mem_specialOrthogonalDiag_iff

/-- The special orthogonal group `SO(Q_{μ,ν})(ℝ) ≤ GL (Fin (p + q)) ℝ` of a weighted diagonal
indefinite quadratic form. -/
def specialOrthogonalIndefinite {p q : ℕ} (μ : Fin p → ℝ) (ν : Fin q → ℝ) :
    Subgroup (GL (Fin (p + q)) ℝ) := specialOrthogonalDiag (indefiniteDiagWeights μ ν)

lemma specialOrthogonalIndefinite_def {p q : ℕ} (μ : Fin p → ℝ) (ν : Fin q → ℝ) :
    specialOrthogonalIndefinite μ ν = specialOrthogonalDiag (indefiniteDiagWeights μ ν) := rfl

@[simp, grind =] theorem mem_specialOrthogonalIndefinite_iff {p q : ℕ} {μ : Fin p → ℝ}
    {ν : Fin q → ℝ} {g : GL (Fin (p + q)) ℝ} :
    g ∈ specialOrthogonalIndefinite μ ν ↔
      (g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)ᵀ * Matrix.diagonal (indefiniteDiagWeights μ ν) *
        (g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) =
          Matrix.diagonal (indefiniteDiagWeights μ ν) ∧
        (g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ).det = 1 := mem_specialOrthogonalDiag_iff

/-- Diagonal scaling matrix in `GL (Fin (p + q)) ℝ` with diagonal entries `√(μ i)` and `√(ν j)`
conjugating `specialOrthogonalIndefinite μ ν` onto `specialOrthogonalPQ p q`. -/
noncomputable def indefiniteScaleGL {p q : ℕ} (μ : Fin p → ℝ) (ν : Fin q → ℝ)
    (hμ : ∀ i, 0 < μ i) (hν : ∀ j, 0 < ν j) : GL (Fin (p + q)) ℝ :=
  let d : Fin (p + q) → ℝ := Fin.addCases (fun i ↦ Real.sqrt (μ i)) (fun j ↦ Real.sqrt (ν j))
  have hd : ∀ k, d k ≠ 0 := Fin.addCases
    (fun i ↦ by simpa [d] using (Real.sqrt_pos.2 (hμ i)).ne')
    (fun j ↦ by simpa [d] using (Real.sqrt_pos.2 (hν j)).ne')
  { val := Matrix.diagonal d
    inv := Matrix.diagonal fun k ↦ (d k)⁻¹
    val_inv := by
      rw [Matrix.diagonal_mul_diagonal]; ext i j
      by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (hd i)]
      · simp [hij]
    inv_val := by
      rw [Matrix.diagonal_mul_diagonal]; ext i j
      by_cases hij : i = j
      · subst hij; simp [inv_mul_cancel₀ (hd i)]
      · simp [hij] }

@[simp] theorem indefiniteScaleGL_coe {p q : ℕ} (μ : Fin p → ℝ) (ν : Fin q → ℝ)
    (hμ : ∀ i, 0 < μ i) (hν : ∀ j, 0 < ν j) :
    (indefiniteScaleGL μ ν hμ hν : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) =
      Matrix.diagonal (Fin.addCases (fun i ↦ Real.sqrt (μ i)) (fun j ↦ Real.sqrt (ν j))) := rfl

/-- Diagonal scaling conjugates `specialOrthogonalIndefinite μ ν` to `specialOrthogonalPQ p q`. -/
theorem specialOrthogonalIndefinite_conj {p q : ℕ} {μ : Fin p → ℝ} {ν : Fin q → ℝ}
    (hμ : ∀ i, 0 < μ i) (hν : ∀ j, 0 < ν j) (g : GL (Fin (p + q)) ℝ) :
    g ∈ specialOrthogonalIndefinite μ ν ↔
      indefiniteScaleGL μ ν hμ hν * g * (indefiniteScaleGL μ ν hμ hν)⁻¹ ∈
        specialOrthogonalPQ p q := by
  let S := indefiniteScaleGL μ ν hμ hν
  let d : Fin (p + q) → ℝ := Fin.addCases (fun i ↦ Real.sqrt (μ i)) (fun j ↦ Real.sqrt (ν j))
  have hSval : (S : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) = Matrix.diagonal d := rfl
  have hSival : ((S⁻¹ : GL (Fin (p + q)) ℝ) : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) =
      Matrix.diagonal fun k ↦ (d k)⁻¹ := rfl
  have hSmT : (S : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)ᵀ = S := by
    rw [hSval, Matrix.diagonal_transpose]
  have hSmiT : ((S⁻¹ : GL (Fin (p + q)) ℝ) : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)ᵀ =
      (S⁻¹ : GL (Fin (p + q)) ℝ) := by rw [hSival, Matrix.diagonal_transpose]
  have hJS : (S : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) *
      Matrix.diagonal (signatureDiagWeights p q) * S =
      Matrix.diagonal (indefiniteDiagWeights μ ν) := by
    rw [hSval, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp [d, Real.mul_self_sqrt (hμ i).le]
    · simp [d, Real.mul_self_sqrt (hν j).le]
  have hdet_eq : ((S * g * S⁻¹ : GL (Fin (p + q)) ℝ) : Matrix (Fin (p + q)) (Fin (p + q)) ℝ).det =
      (g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ).det := by
    have hSSi_det : (S : Matrix (Fin (p + q)) (Fin (p + q)) ℝ).det *
        ((S⁻¹ : GL (Fin (p + q)) ℝ) : Matrix (Fin (p + q)) (Fin (p + q)) ℝ).det = 1 := by
      rw [← Matrix.det_mul, S.mul_inv, Matrix.det_one]
    simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul]
    linear_combination (g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ).det * hSSi_det
  rw [mem_specialOrthogonalIndefinite_iff, mem_specialOrthogonalPQ_iff, hdet_eq]
  refine and_congr_left fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc ((S * g * S⁻¹ : GL (Fin (p + q)) ℝ) : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)ᵀ *
            Matrix.diagonal (signatureDiagWeights p q) *
            ((S * g * S⁻¹ : GL (Fin (p + q)) ℝ) : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)
        = ((S⁻¹ : GL (Fin (p + q)) ℝ) : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) *
            ((g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)ᵀ *
              ((S : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) *
                Matrix.diagonal (signatureDiagWeights p q) * S) *
              (g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)) * (S⁻¹ : GL (Fin (p + q)) ℝ) := by
          simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.transpose_mul, hSmT, hSmiT,
            Matrix.mul_assoc]
      _ = (((S⁻¹ : GL (Fin (p + q)) ℝ) : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) * S) *
            Matrix.diagonal (signatureDiagWeights p q) * (S * (S⁻¹ : GL (Fin (p + q)) ℝ)) := by
          rw [hJS, h, ← hJS]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (signatureDiagWeights p q) := by
          rw [S.inv_mul, S.mul_inv, Matrix.one_mul, Matrix.mul_one]
  · calc (g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)ᵀ *
            Matrix.diagonal (indefiniteDiagWeights μ ν) *
            (g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)
        = (S : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) *
            (((S * g * S⁻¹ : GL (Fin (p + q)) ℝ) : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)ᵀ *
              Matrix.diagonal (signatureDiagWeights p q) *
              ((S * g * S⁻¹ : GL (Fin (p + q)) ℝ) : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)) *
            S := by
          rw [← hJS]
          simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.transpose_mul, hSmT, hSmiT]
          calc (g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)ᵀ *
                  ((S : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) *
                    Matrix.diagonal (signatureDiagWeights p q) * S) *
                  (g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)
              = ((S : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) * (S⁻¹ : GL (Fin (p + q)) ℝ)) *
                  ((g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)ᵀ *
                    ((S : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) *
                      Matrix.diagonal (signatureDiagWeights p q) * S) *
                    (g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)) *
                  ((S⁻¹ : GL (Fin (p + q)) ℝ) * S) := by
                rw [S.mul_inv, S.inv_mul, Matrix.one_mul, Matrix.mul_one]
            _ = _ := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (indefiniteDiagWeights μ ν) := by rw [h, hJS]

end DiagonalOrthogonal

/-! ## Conjugacy Invariance in `GL (Fin N) ℝ` -/

section Conjugacy

open scoped Matrix.Norms.Elementwise

variable {N : ℕ}

private lemma map_conj_inv_conj (S : GL (Fin N) ℝ) (G : Subgroup (GL (Fin N) ℝ)) :
    (G.map (MulAut.conj S).toMonoidHom).map (MulAut.conj S⁻¹).toMonoidHom = G := by
  ext g; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  refine ⟨fun ⟨_, ⟨a, ha, rfl⟩, hEq⟩ ↦ (by simpa [mul_assoc] using hEq : a = g) ▸ ha,
    fun hg ↦ ⟨S * g * S⁻¹, ⟨g, hg, rfl⟩, by group⟩⟩

/-- Conjugating a subgroup of `GL (Fin N) ℝ` preserves irreducibility of its linear action. -/
theorem isIrreducibleLinearAction_conj (S : GL (Fin N) ℝ) (G : Subgroup (GL (Fin N) ℝ)) :
    IsIrreducibleLinearAction (G.map (MulAut.conj S).toMonoidHom) ↔
      IsIrreducibleLinearAction G := by
  have hfwd : ∀ (T : GL (Fin N) ℝ) (H : Subgroup (GL (Fin N) ℝ)),
      IsIrreducibleLinearAction H →
        IsIrreducibleLinearAction (H.map (MulAut.conj T).toMonoidHom) := by
    intro T H hH; rw [isIrreducibleLinearAction_iff] at hH ⊢; refine ⟨hH.1, fun W hW ↦ ?_⟩
    let eT : (Fin N → ℝ) ≃ₗ[ℝ] (Fin N → ℝ) := (Matrix.GeneralLinearGroup.toLin T).toLinearEquiv
    let W' : Submodule ℝ (Fin N → ℝ) := W.comap eT.toLinearMap
    have hW' : ∀ g ∈ H, ∀ v ∈ W', (g : Matrix (Fin N) (Fin N) ℝ) *ᵥ v ∈ W' := fun g hg v hv ↦ by
      have hconj := hW (T * g * T⁻¹) ⟨g, hg, rfl⟩ (eT v) hv
      have heq : ((T * g * T⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) *ᵥ
          ((T : Matrix (Fin N) (Fin N) ℝ) *ᵥ v) =
          (T : Matrix (Fin N) (Fin N) ℝ) *ᵥ ((g : Matrix (Fin N) (Fin N) ℝ) *ᵥ v) := by
        simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      change (T : Matrix (Fin N) (Fin N) ℝ) *ᵥ ((g : Matrix (Fin N) (Fin N) ℝ) *ᵥ v) ∈ W
      exact heq ▸ hconj
    rcases hH.2 W' hW' with hbot | htop
    · left; ext x
      refine ⟨fun hxW ↦ ?_, fun hx0 ↦ (Submodule.mem_bot ℝ).1 hx0 ▸ W.zero_mem⟩
      have hmem : eT.symm x ∈ W' := by change eT (eT.symm x) ∈ W; simpa using hxW
      rw [hbot, Submodule.mem_bot] at hmem
      exact (Submodule.mem_bot ℝ).2 (by simpa using congrArg eT hmem)
    · right; rw [eq_top_iff]; intro x _
      have hmem : eT.symm x ∈ W' := htop ▸ Submodule.mem_top
      change eT (eT.symm x) ∈ W at hmem; simpa using hmem
  exact ⟨fun h ↦ map_conj_inv_conj S G ▸ hfwd S⁻¹ _ h, hfwd S G⟩

/-- Conjugating a subgroup of `GL (Fin N) ℝ` preserves strong irreducibility. -/
theorem isStronglyIrreducible_conj (S : GL (Fin N) ℝ) (G : Subgroup (GL (Fin N) ℝ)) :
    IsStronglyIrreducible (G.map (MulAut.conj S).toMonoidHom) ↔ IsStronglyIrreducible G := by
  have hfwd : ∀ (T : GL (Fin N) ℝ) (H : Subgroup (GL (Fin N) ℝ)),
      IsStronglyIrreducible H → IsStronglyIrreducible (H.map (MulAut.conj T).toMonoidHom) := by
    intro T H hH Γ' hle hfin
    let e := (MulAut.conj T : GL (Fin N) ℝ ≃* GL (Fin N) ℝ)
    let Γ₀ : Subgroup (GL (Fin N) ℝ) := Γ'.map e.symm.toMonoidHom
    have hΓ₀_le : Γ₀ ≤ H := by
      rintro _ ⟨g, hg, rfl⟩; obtain ⟨h, hh, rfl⟩ := hle hg; exact (e.symm_apply_apply h).symm ▸ hh
    have hΓ'_eq : Γ' = Γ₀.map e.toMonoidHom := by
      ext g; simp only [Γ₀, Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
      exact ⟨fun hg ↦ ⟨e.symm g, ⟨g, hg, rfl⟩, e.apply_symm_apply g⟩,
        fun ⟨_, ⟨a, ha, rfl⟩, hEq⟩ ↦ (hEq.symm.trans (e.apply_symm_apply a)) ▸ ha⟩
    have hfin₀ : Γ₀.relIndex H ≠ 0 :=
      (hΓ'_eq ▸ Subgroup.relIndex_map_map_of_injective Γ₀ H e.injective) ▸ hfin
    rw [hΓ'_eq, isIrreducibleLinearAction_conj]; exact hH Γ₀ hΓ₀_le hfin₀
  exact ⟨fun h ↦ map_conj_inv_conj S G ▸ hfwd S⁻¹ _ h, hfwd S G⟩

/-- Conjugating a subgroup of `GL (Fin N) ℝ` preserves Zariski connectedness. -/
theorem isZariskiConnected_conj (S : GL (Fin N) ℝ) (G : Subgroup (GL (Fin N) ℝ)) :
    IsZariskiConnected (glMatrixSet (G.map (MulAut.conj S).toMonoidHom)) ↔
      IsZariskiConnected (glMatrixSet G) := by
  have hfwd : ∀ (T : GL (Fin N) ℝ) (H : Subgroup (GL (Fin N) ℝ)),
      IsZariskiConnected (glMatrixSet H) →
        IsZariskiConnected (glMatrixSet (H.map (MulAut.conj T).toMonoidHom)) := by
    intro T H hH
    let f : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ :=
      fun A ↦ (T : Matrix (Fin N) (Fin N) ℝ) * A * ((T⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ)
    have hf : IsPolyMatrixMap f := (isPolyMatrixMap_mul_right _).comp (isPolyMatrixMap_mul_left _)
    have him : glMatrixSet (H.map (MulAut.conj T).toMonoidHom) = f '' glMatrixSet H := by
      ext A; simp only [mem_glMatrixSet_iff, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply, Set.mem_image]
      exact ⟨fun ⟨_, ⟨g, hg, rfl⟩, hA⟩ ↦ ⟨g, ⟨g, hg, rfl⟩, hA ▸ by simp [f, Matrix.mul_assoc]⟩,
        fun ⟨_, ⟨g, hg, rfl⟩, hA⟩ ↦ ⟨T * g * T⁻¹, ⟨g, hg, rfl⟩, hA ▸ by simp [f, Matrix.mul_assoc]⟩⟩
    rw [him]; exact hf.isZariskiConnected_image hH
  exact ⟨fun h ↦ map_conj_inv_conj S G ▸ hfwd S⁻¹ _ h, hfwd S G⟩

/-- Conjugating a subgroup of `GL (Fin N) ℝ` preserves `HasNoCompactFactors`. -/
theorem hasNoCompactFactors_conj (S : GL (Fin N) ℝ) (G : Subgroup (GL (Fin N) ℝ)) :
    HasNoCompactFactors (G.map (MulAut.conj S).toMonoidHom) ↔ HasNoCompactFactors G := by
  have hfwd : ∀ (T : GL (Fin N) ℝ) (H : Subgroup (GL (Fin N) ℝ)),
      HasNoCompactFactors H → HasNoCompactFactors (H.map (MulAut.conj T).toMonoidHom) := by
    intro T H hH r ρ hρ hbdd ⟨_, h, hh, rfl⟩
    let cHom : H →* GL (Fin N) ℝ :=
      (MulAut.conj T : GL (Fin N) ℝ ≃* GL (Fin N) ℝ).toMonoidHom.comp H.subtype
    have hcMem : ∀ x : H, cHom x ∈ H.map (MulAut.conj T).toMonoidHom := fun x ↦ ⟨x.1, x.2, rfl⟩
    exact hH r (ρ.comp (cHom.codRestrict _ hcMem)) (hρ.comp (IsPolyGroupHom.conj T H) hcMem)
      (hbdd.subset fun _ ⟨x, hx⟩ ↦ ⟨⟨cHom x, hcMem x⟩, hx⟩) ⟨h, hh⟩
  exact ⟨fun h ↦ map_conj_inv_conj S G ▸ hfwd S⁻¹ _ h, hfwd S G⟩

end Conjugacy

/-! ## Real Irreducibility of `SO(n)`, `SO(p, q)`, and `SO(Q_{μ,ν})` -/

section Irreducibility

/-- Plane 2D matrix modifying only the `(i, j)` coordinate plane (`i ≠ j`) by `[[a₁₁, a₁₂],
[a₂₁, a₂₂]]` and acting as the identity on all other coordinates. -/
private def planeMat {n : ℕ} (i j : Fin n) (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b ↦
    if a = i ∧ b = i then a₁₁ else if a = i ∧ b = j then a₁₂
    else if a = j ∧ b = i then a₂₁ else if a = j ∧ b = j then a₂₂
    else if a = b then 1 else 0

private lemma planeMat_det {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) :
    (planeMat i j a₁₁ a₁₂ a₂₁ a₂₂).det = a₁₁ * a₂₂ - a₁₂ * a₂₁ := by
  let P : Fin n → Prop := fun k ↦ k = i ∨ k = j
  let e : {k : Fin n // P k} ⊕ {k : Fin n // ¬ P k} ≃ Fin n := Equiv.sumCompl P
  have hblock : (planeMat i j a₁₁ a₁₂ a₂₁ a₂₂).submatrix e e =
      Matrix.fromBlocks
        (Matrix.of fun a b : {k : Fin n // P k} ↦ planeMat i j a₁₁ a₁₂ a₂₁ a₂₂ a.1 b.1) 0 0 1 := by
    ext a b
    rcases a with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases b with ⟨b, hb⟩ | ⟨b, hb⟩
    · rfl
    · have hbi : b ≠ i := fun h ↦ hb (Or.inl h)
      have hbj : b ≠ j := fun h ↦ hb (Or.inr h)
      have hab : a ≠ b := fun h ↦ hb (h ▸ ha)
      simp [e, planeMat, hbi, hbj, hab]
    · have hai : a ≠ i := fun h ↦ ha (Or.inl h)
      have haj : a ≠ j := fun h ↦ ha (Or.inr h)
      have hab : a ≠ b := fun h ↦ ha (h.symm ▸ hb)
      simp [e, planeMat, hai, haj, hab]
    · have hai : a ≠ i := fun h ↦ ha (Or.inl h)
      have haj : a ≠ j := fun h ↦ ha (Or.inr h)
      simp [e, planeMat, hai, haj, Matrix.one_apply, Subtype.ext_iff]
  rw [← Matrix.det_submatrix_equiv_self e, hblock, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, mul_one]
  let f : Fin 2 ≃ {k : Fin n // P k} :=
    { toFun := fun t ↦ if t = 0 then ⟨i, Or.inl rfl⟩ else ⟨j, Or.inr rfl⟩
      invFun := fun k ↦ if k.1 = i then 0 else 1
      left_inv := fun t ↦ by fin_cases t <;> simp [hij.symm]
      right_inv := fun ⟨_, hk⟩ ↦ by rcases hk with rfl | rfl <;> simp [hij.symm] }
  rw [← Matrix.det_submatrix_equiv_self f, Matrix.det_fin_two]
  simp [f, planeMat, hij, hij.symm]

private lemma sum_split_two {n : ℕ} {i j : Fin n} (hij : i ≠ j) (f : Fin n → ℝ) :
    ∑ k : Fin n, f k = f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩), add_assoc]

private lemma planeMat_orth {n : ℕ} {i j : Fin n} (hij : i ≠ j) {w : Fin n → ℝ}
    {a₁₁ a₁₂ a₂₁ a₂₂ : ℝ}
    (h11 : a₁₁ ^ 2 * w i + a₂₁ ^ 2 * w j = w i)
    (h12 : a₁₁ * a₁₂ * w i + a₂₁ * a₂₂ * w j = 0)
    (h22 : a₁₂ ^ 2 * w i + a₂₂ ^ 2 * w j = w j) :
    (planeMat i j a₁₁ a₁₂ a₂₁ a₂₂)ᵀ * Matrix.diagonal w * planeMat i j a₁₁ a₁₂ a₂₁ a₂₂ =
      Matrix.diagonal w := by
  ext a b; rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp_rw [Matrix.diagonal_mul, Matrix.transpose_apply]; rw [sum_split_two hij]
  have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
      planeMat i j a₁₁ a₁₂ a₂₁ a₂₂ k a * (w k * planeMat i j a₁₁ a₁₂ a₂₁ a₂₂ k b) =
      if a ≠ i ∧ a ≠ j ∧ a = b then w a else 0 := by
    have hrew : ∀ k ∈ (Finset.univ.erase i).erase j,
        planeMat i j a₁₁ a₁₂ a₂₁ a₂₂ k a * (w k * planeMat i j a₁₁ a₁₂ a₂₁ a₂₂ k b) =
        if k = a ∧ a = b then w a else 0 := fun k hk ↦ by
      have hkj : k ≠ j := (Finset.mem_erase.1 hk).1
      have hki : k ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
      simp only [planeMat, Matrix.of_apply, hki, hkj, false_and, ite_false]
      by_cases hka : k = a
      · subst hka; by_cases hab : k = b <;> simp [hab]
      · simp [hka]
    rw [Finset.sum_congr rfl hrew]
    by_cases hab : a = b
    · subst hab; by_cases hai : a = i
      · simp [hai]
      · by_cases haj : a = j
        · simp [haj]
        · simp [hai, haj, Finset.sum_ite_eq', Finset.mem_erase.2
            ⟨haj, Finset.mem_erase.2 ⟨hai, Finset.mem_univ a⟩⟩]
    · simp [hab]
  rw [hrest]
  by_cases hai : a = i
  · subst hai; by_cases hbi : b = a
    · subst hbi; simp [planeMat, hij, hij.symm]; linarith [h11]
    · by_cases hbj : b = j
      · subst hbj; simp [planeMat, hij, hij.symm]; linarith [h12]
      · simp [planeMat, hij, hij.symm, hbi, hbj, Ne.symm hbi, Ne.symm hbj]
  · by_cases haj : a = j
    · subst haj; by_cases hbi : b = i
      · subst hbi; simp [planeMat, hij, hij.symm]; linarith [h12]
      · by_cases hbj : b = a
        · subst hbj; simp [planeMat, hij.symm]; linarith [h22]
        · simp [planeMat, hij, hij.symm, hbi, hbj, Ne.symm hbi, Ne.symm hbj]
    · by_cases hab : a = b
      · subst hab; simp [planeMat, hai, haj, Ne.symm hai, Ne.symm haj]
      · simp [planeMat, hai, haj, Ne.symm hai, Ne.symm haj, hab]

private lemma planeMat_mulVec {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (v : Fin n → ℝ) :
    (planeMat i j a₁₁ a₁₂ a₂₁ a₂₂ *ᵥ v) i = a₁₁ * v i + a₁₂ * v j ∧
    (planeMat i j a₁₁ a₁₂ a₂₁ a₂₂ *ᵥ v) j = a₂₁ * v i + a₂₂ * v j ∧
    ∀ k : Fin n, k ≠ i → k ≠ j → (planeMat i j a₁₁ a₁₂ a₂₁ a₂₂ *ᵥ v) k = v k := by
  refine ⟨?_, ?_, fun k hki hkj ↦ ?_⟩
  · simp only [Matrix.mulVec, dotProduct]; rw [sum_split_two hij]
    rw [Finset.sum_eq_zero fun l hl ↦ by
      have hlj : l ≠ j := (Finset.mem_erase.1 hl).1
      have hli : l ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hl).2).1
      simp [planeMat, hij, hli, hlj, Ne.symm hli]]
    simp [planeMat, hij.symm]
  · simp only [Matrix.mulVec, dotProduct]; rw [sum_split_two hij]
    rw [Finset.sum_eq_zero fun l hl ↦ by
      have hlj : l ≠ j := (Finset.mem_erase.1 hl).1
      have hli : l ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hl).2).1
      simp [planeMat, hij.symm, hli, hlj, Ne.symm hlj]]
    simp [planeMat, hij, hij.symm]
  · simp only [Matrix.mulVec, dotProduct]; rw [Finset.sum_eq_single k]
    · simp [planeMat, hki, hkj]
    · intro l _ hlk; simp [planeMat, hki, hkj, Ne.symm hlk]
    · intro h; exact absurd (Finset.mem_univ k) h

private noncomputable def givensGL {n : ℕ} {i j : Fin n} (hij : i ≠ j) {c s : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) : GL (Fin n) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (planeMat i j c (-s) s c)
    (by rw [planeMat_det hij]; linarith [hcs])

private lemma givensGL_mem_specialOrthogonal {n : ℕ} {i j : Fin n} (hij : i ≠ j) {c s : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) :
    givensGL hij hcs ∈ specialOrthogonalDiag (fun _ : Fin n ↦ (1 : ℝ)) := by
  rw [mem_specialOrthogonalDiag_iff]
  refine ⟨planeMat_orth hij (by linarith [hcs]) (by ring) (by linarith [hcs]), ?_⟩
  change (planeMat i j c (-s) s c).det = 1; rw [planeMat_det hij]; linarith [hcs]

/-- Compact `SO(n)(ℝ) = specialOrthogonalDiag (fun _ ↦ 1)` acts irreducibly on `ℝ^n` for `1 ≤ n`. -/
theorem isIrreducibleLinearAction_specialOrthogonal (n : ℕ) (hn : 1 ≤ n) :
    IsIrreducibleLinearAction (specialOrthogonalDiag (fun _ : Fin n ↦ (1 : ℝ))) := by
  rw [isIrreducibleLinearAction_iff]; refine ⟨by omega, fun W hW ↦ ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨v₀, hv₀W, hv₀ne⟩ := (Submodule.ne_bot_iff W).1 hbot
    let i0 : Fin n := ⟨0, by omega⟩
    have hv1 : ∃ v ∈ W, v i0 ≠ 0 := by
      obtain ⟨k, hk⟩ : ∃ k : Fin n, v₀ k ≠ 0 := by
        by_contra hall; push Not at hall; exact hv₀ne (funext hall)
      by_cases hki0 : k = i0
      · exact ⟨v₀, hv₀W, hki0 ▸ hk⟩
      · have hne : i0 ≠ k := Ne.symm hki0
        have hcs : (0 : ℝ) ^ 2 + 1 ^ 2 = 1 := by norm_num
        obtain ⟨hgi0, _, _⟩ := planeMat_mulVec hne 0 (-1) 1 0 v₀
        refine ⟨(givensGL hne hcs : Matrix (Fin n) (Fin n) ℝ) *ᵥ v₀,
          hW _ (givensGL_mem_specialOrthogonal hne hcs) v₀ hv₀W, ?_⟩
        change (planeMat i0 k 0 (-1) 1 0 *ᵥ v₀) i0 ≠ 0; rw [hgi0]; simpa using hk
    obtain ⟨v₁, hv₁W, hv₁i0⟩ := hv1
    have hstep : ∀ t : ℕ, t ≤ n →
        ∃ w ∈ W, w i0 ≠ 0 ∧ ∀ j : Fin n, 1 ≤ j.val → j.val < t → w j = 0 := by
      intro t ht; induction t with
      | zero => exact ⟨v₁, hv₁W, hv₁i0, fun _ _ hj ↦ by omega⟩
      | succ t ih =>
        obtain ⟨w, hwW, hwi0, hwt⟩ := ih (by omega)
        by_cases ht0 : t = 0
        · exact ⟨w, hwW, hwi0, fun _ hj1 hjt ↦ by omega⟩
        · let jt : Fin n := ⟨t, by omega⟩
          have hne : i0 ≠ jt := fun h ↦ ht0 (congrArg Fin.val h).symm
          let r : ℝ := Real.sqrt (w i0 ^ 2 + w jt ^ 2)
          have hrpos : 0 < r := Real.sqrt_pos.2 (by positivity)
          have hr2 : r ^ 2 = w i0 ^ 2 + w jt ^ 2 := Real.sq_sqrt (by positivity)
          let c : ℝ := w i0 / r; let s : ℝ := -w jt / r
          have hcs : c ^ 2 + s ^ 2 = 1 := by
            dsimp only [c, s]; field_simp [hrpos.ne']; linarith [hr2]
          obtain ⟨hgi0, hgjt, hgrest⟩ := planeMat_mulVec hne c (-s) s c w
          refine ⟨(givensGL hne hcs : Matrix (Fin n) (Fin n) ℝ) *ᵥ w,
            hW _ (givensGL_mem_specialOrthogonal hne hcs) w hwW, ?_, fun j hj1 hjt ↦ ?_⟩
          · change (planeMat i0 jt c (-s) s c *ᵥ w) i0 ≠ 0; rw [hgi0]
            have heq : c * w i0 + (-s) * w jt = r := by
              dsimp only [c, s]; field_simp [hrpos.ne']; linarith [hr2]
            rw [heq]; exact hrpos.ne'
          · by_cases hjt_eq : j.val = t
            · rw [show j = jt from Fin.ext hjt_eq]
              change (planeMat i0 jt c (-s) s c *ᵥ w) jt = 0; rw [hgjt]; dsimp only [c, s]; ring
            · have hji0 : j ≠ i0 := fun h ↦ by have : j.val = 0 := congrArg Fin.val h; omega
              have hjne : j ≠ jt := fun h ↦ hjt_eq (congrArg Fin.val h)
              change (planeMat i0 jt c (-s) s c *ᵥ w) j = 0
              rw [hgrest j hji0 hjne]; exact hwt j hj1 (by omega)
    obtain ⟨w, hwW, hwi0, hwall⟩ := hstep n le_rfl
    have he0 : Pi.single i0 (1 : ℝ) ∈ W := by
      have heq : (w i0)⁻¹ • w = Pi.single i0 (1 : ℝ) := by
        ext k; by_cases hki0 : k = i0
        · subst hki0; simp [inv_mul_cancel₀ hwi0]
        · have hk1 : 1 ≤ k.val := by have : k.val ≠ 0 := fun hv ↦ hki0 (Fin.ext hv); omega
          simp [Pi.single_eq_of_ne hki0, hwall k hk1 k.isLt]
      exact heq ▸ W.smul_mem (w i0)⁻¹ hwW
    have hek : ∀ k : Fin n, Pi.single k (1 : ℝ) ∈ W := fun k ↦ by
      by_cases hki0 : k = i0
      · exact hki0 ▸ he0
      · have hne : i0 ≠ k := Ne.symm hki0
        have hcs : (0 : ℝ) ^ 2 + 1 ^ 2 = 1 := by norm_num
        obtain ⟨hgi0, hgk, hgrest⟩ := planeMat_mulVec hne 0 (-1) 1 0 (Pi.single i0 (1 : ℝ))
        have heq : (givensGL hne hcs : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single i0 (1 : ℝ) =
            Pi.single k (1 : ℝ) := by
          ext j; by_cases hji0 : j = i0
          · subst hji0; change (planeMat i0 k 0 (-1) 1 0 *ᵥ Pi.single i0 1) i0 = _
            rw [hgi0]; simp [Pi.single_eq_of_ne hki0, Pi.single_eq_of_ne hne]
          · by_cases hjk : j = k
            · subst hjk; change (planeMat i0 j 0 (-1) 1 0 *ᵥ Pi.single i0 1) j = _
              rw [hgk]; simp [Pi.single_eq_of_ne hki0]
            · change (planeMat i0 k 0 (-1) 1 0 *ᵥ Pi.single i0 1) j = _
              rw [hgrest j hji0 hjk]; simp [Pi.single_eq_of_ne hji0, Pi.single_eq_of_ne hjk]
        exact heq ▸ hW _ (givensGL_mem_specialOrthogonal hne hcs) _ he0
    rw [eq_top_iff]; intro x _
    have hx : x = ∑ k : Fin n, x k • Pi.single k (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hx]; exact W.sum_mem fun k _ ↦ W.smul_mem (x k) (hek k)

private lemma castAdd_ne_natAdd {p q : ℕ} (i : Fin p) (j : Fin q) :
    Fin.castAdd q i ≠ Fin.natAdd p j := fun h ↦ by
  have := congrArg Fin.val h; simp at this; omega

private noncomputable def hypBoostGL (p q : ℕ) (i : Fin p) (j : Fin q) : GL (Fin (p + q)) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (planeMat (Fin.castAdd q i) (Fin.natAdd p j) (5 / 3) (4 / 3) (4 / 3) (5 / 3))
    (by rw [planeMat_det (castAdd_ne_natAdd i j)]; norm_num)

private lemma hypBoostGL_mem_specialOrthogonalPQ (p q : ℕ) (i : Fin p) (j : Fin q) :
    hypBoostGL p q i j ∈ specialOrthogonalPQ p q := by
  rw [mem_specialOrthogonalPQ_iff]
  have hij := castAdd_ne_natAdd i j
  have hwi := signatureDiagWeights_castAdd p q i
  have hwj := signatureDiagWeights_natAdd p q j
  refine ⟨planeMat_orth hij (by rw [hwi, hwj]; norm_num) (by rw [hwi, hwj]; norm_num)
    (by rw [hwi, hwj]; norm_num), ?_⟩
  change (planeMat (Fin.castAdd q i) (Fin.natAdd p j) (5 / 3) (4 / 3) (4 / 3) (5 / 3)).det = 1
  rw [planeMat_det hij]; norm_num

private def blockDiagMat {p q : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin q) (Fin q) ℝ) :
    Matrix (Fin (p + q)) (Fin (p + q)) ℝ :=
  (Matrix.fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

private lemma blockDiagMat_mul {p q : ℕ} (A₁ A₂ : Matrix (Fin p) (Fin p) ℝ)
    (B₁ B₂ : Matrix (Fin q) (Fin q) ℝ) :
    blockDiagMat A₁ B₁ * blockDiagMat A₂ B₂ = blockDiagMat (A₁ * A₂) (B₁ * B₂) := by
  simp only [blockDiagMat,
    Matrix.submatrix_mul_equiv (Matrix.fromBlocks A₁ 0 0 B₁) (Matrix.fromBlocks A₂ 0 0 B₂)
      finSumFinEquiv.symm finSumFinEquiv.symm finSumFinEquiv.symm,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

private def blockDiagGL {p q : ℕ} (g₁ : GL (Fin p) ℝ) (g₂ : GL (Fin q) ℝ) : GL (Fin (p + q)) ℝ :=
  have h1 : blockDiagMat (1 : Matrix (Fin p) (Fin p) ℝ) (1 : Matrix (Fin q) (Fin q) ℝ) = 1 := by
    rw [blockDiagMat, Matrix.fromBlocks_one]; ext i j; simp [Matrix.one_apply]
  { val := blockDiagMat g₁ g₂
    inv := blockDiagMat (g₁⁻¹ : GL (Fin p) ℝ) (g₂⁻¹ : GL (Fin q) ℝ)
    val_inv := by rw [blockDiagMat_mul, g₁.mul_inv, g₂.mul_inv, h1]
    inv_val := by rw [blockDiagMat_mul, g₁.inv_mul, g₂.inv_mul, h1] }

private lemma blockDiagGL_mem_specialOrthogonalPQ {p q : ℕ}
    {g₁ : GL (Fin p) ℝ} {g₂ : GL (Fin q) ℝ}
    (h₁ : g₁ ∈ specialOrthogonalDiag (fun _ : Fin p ↦ (1 : ℝ)))
    (h₂ : g₂ ∈ specialOrthogonalDiag (fun _ : Fin q ↦ (1 : ℝ))) :
    blockDiagGL g₁ g₂ ∈ specialOrthogonalPQ p q := by
  rw [mem_specialOrthogonalDiag_iff, Matrix.diagonal_one, Matrix.mul_one] at h₁ h₂
  rw [mem_specialOrthogonalPQ_iff]
  have hdiag : Matrix.diagonal (signatureDiagWeights p q) =
      blockDiagMat (1 : Matrix (Fin p) (Fin p) ℝ) (-1 : Matrix (Fin q) (Fin q) ℝ) := by
    ext a b; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) a <;>
      refine Fin.addCases (fun i' ↦ ?_) (fun j' ↦ ?_) b
    · simp [blockDiagMat, Matrix.diagonal_apply, Matrix.one_apply,
        finSumFinEquiv_symm_apply_castAdd]
    · simp [blockDiagMat, castAdd_ne_natAdd, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd]
    · simp [blockDiagMat, (castAdd_ne_natAdd i' j).symm, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd]
    · by_cases hjj : j = j'
      · subst hjj; simp [blockDiagMat, finSumFinEquiv_symm_apply_natAdd]
      · simp [blockDiagMat, finSumFinEquiv_symm_apply_natAdd, hjj]
  have htr :
      (blockDiagMat (g₁ : Matrix (Fin p) (Fin p) ℝ) (g₂ : Matrix (Fin q) (Fin q) ℝ))ᵀ =
      blockDiagMat (g₁ : Matrix (Fin p) (Fin p) ℝ)ᵀ (g₂ : Matrix (Fin q) (Fin q) ℝ)ᵀ := by
    ext i j; simp only [Matrix.transpose_apply, blockDiagMat, Matrix.submatrix_apply]
    cases finSumFinEquiv.symm j <;> cases finSumFinEquiv.symm i <;> rfl
  refine ⟨?_, ?_⟩
  · change (blockDiagMat (g₁ : Matrix (Fin p) (Fin p) ℝ) (g₂ : Matrix (Fin q) (Fin q) ℝ))ᵀ *
      Matrix.diagonal (signatureDiagWeights p q) *
      blockDiagMat (g₁ : Matrix (Fin p) (Fin p) ℝ) (g₂ : Matrix (Fin q) (Fin q) ℝ) =
      Matrix.diagonal (signatureDiagWeights p q)
    rw [hdiag, htr, blockDiagMat_mul, blockDiagMat_mul]; simp [h₁.1, h₂.1]
  · change (blockDiagMat (g₁ : Matrix (Fin p) (Fin p) ℝ)
      (g₂ : Matrix (Fin q) (Fin q) ℝ)).det = 1
    rw [blockDiagMat, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁,
      h₁.2, h₂.2, mul_one]

/-- Helper proving irreducibility of `SO(p, q)` when `1 ≤ p` and `2 ≤ q`. -/
private lemma isIrreducibleLinearAction_specialOrthogonalPQ_of_two_le_right {p q : ℕ}
    (hp : 1 ≤ p) (hq : 2 ≤ q) : IsIrreducibleLinearAction (specialOrthogonalPQ p q) := by
  let splitEquiv : (Fin (p + q) → ℝ) ≃ₗ[ℝ] (Fin p → ℝ) × (Fin q → ℝ) :=
    { toFun := fun z ↦ (fun i ↦ z (Fin.castAdd q i), fun j ↦ z (Fin.natAdd p j))
      invFun := fun vw ↦ Fin.addCases vw.1 vw.2
      left_inv := fun z ↦ funext (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp))
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let toGL : GL (Fin (p + q)) ℝ →*
      (((Fin p → ℝ) × (Fin q → ℝ)) ≃ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) :=
    { toFun := fun g ↦
        splitEquiv.symm.trans ((Matrix.GeneralLinearGroup.toLin g).toLinearEquiv.trans splitEquiv)
      map_one' := by ext ⟨v, w⟩ <;> simp [splitEquiv]
      map_mul' := fun a b ↦ by
        apply LinearEquiv.ext; rintro ⟨v, w⟩
        change splitEquiv ((a * b : GL (Fin (p + q)) ℝ) *ᵥ splitEquiv.symm (v, w)) =
          splitEquiv ((a : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) *ᵥ
            splitEquiv.symm (splitEquiv ((b : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) *ᵥ
              splitEquiv.symm (v, w))))
        rw [splitEquiv.symm_apply_apply, Matrix.GeneralLinearGroup.coe_mul, Matrix.mulVec_mulVec] }
  let toLinHom (n : ℕ) : GL (Fin n) ℝ →* ((Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) :=
    { toFun := fun g ↦ (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv
      map_one' := by ext v; simp
      map_mul' := fun a b ↦ by ext v; simp [Matrix.mulVec_mulVec] }
  let H := (specialOrthogonalDiag (fun _ : Fin p ↦ (1 : ℝ))).map (toLinHom p)
  let K := (specialOrthogonalDiag (fun _ : Fin q ↦ (1 : ℝ))).map (toLinHom q)
  let G := (specialOrthogonalPQ p q).map toGL
  have hWdim : 1 < Module.finrank ℝ (Fin q → ℝ) := by rw [Module.finrank_fin_fun]; omega
  have hH : ∀ U : Submodule ℝ (Fin p → ℝ), (∀ h ∈ H, ∀ v ∈ U, h v ∈ U) → U = ⊥ ∨ U = ⊤ :=
    fun U hU ↦ (isIrreducibleLinearAction_iff.1
      (isIrreducibleLinearAction_specialOrthogonal p hp)).2 U fun g hg v hv ↦
        hU (toLinHom p g) ⟨g, hg, rfl⟩ v hv
  have hK : ∀ U : Submodule ℝ (Fin q → ℝ), (∀ k ∈ K, ∀ w ∈ U, k w ∈ U) → U = ⊥ ∨ U = ⊤ :=
    fun U hU ↦ (isIrreducibleLinearAction_iff.1
      (isIrreducibleLinearAction_specialOrthogonal q (by omega))).2 U fun g hg w hw ↦
        hU (toLinHom q g) ⟨g, hg, rfl⟩ w hw
  have hHK : ∀ h ∈ H, ∀ k ∈ K, h.prodCongr k ∈ G := by
    rintro _ ⟨g₁, hg₁, rfl⟩ _ ⟨g₂, hg₂, rfl⟩
    refine ⟨blockDiagGL g₁ g₂, blockDiagGL_mem_specialOrthogonalPQ hg₁ hg₂, ?_⟩
    ext ⟨v, w⟩
    · change (blockDiagMat (g₁ : Matrix (Fin p) (Fin p) ℝ) (g₂ : Matrix (Fin q) (Fin q) ℝ) *ᵥ
        Fin.addCases v w) (Fin.castAdd q _) = ((g₁ : Matrix (Fin p) (Fin p) ℝ) *ᵥ v) _
      simp only [blockDiagMat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
        finSumFinEquiv_symm_apply_castAdd]; rw [Fin.sum_univ_add]
      simp [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
    · change (blockDiagMat (g₁ : Matrix (Fin p) (Fin p) ℝ) (g₂ : Matrix (Fin q) (Fin q) ℝ) *ᵥ
        Fin.addCases v w) (Fin.natAdd p _) = ((g₂ : Matrix (Fin q) (Fin q) ℝ) *ᵥ w) _
      simp only [blockDiagMat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
        finSumFinEquiv_symm_apply_natAdd]; rw [Fin.sum_univ_add]
      simp [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
  let i0 : Fin p := ⟨0, by omega⟩; let j0 : Fin q := ⟨0, by omega⟩
  have hV_not_inv : ¬ ∀ g ∈ G, ∀ v : Fin p → ℝ, (g (v, 0)).2 = 0 := fun hall ↦ by
    have h0 := congrFun (hall (toGL (hypBoostGL p q i0 j0))
      ⟨hypBoostGL p q i0 j0, hypBoostGL_mem_specialOrthogonalPQ p q i0 j0, rfl⟩
      (Pi.single i0 1)) j0
    obtain ⟨_, hmv, _⟩ := planeMat_mulVec (castAdd_ne_natAdd i0 j0) (5 / 3) (4 / 3) (4 / 3) (5 / 3)
      (Fin.addCases (Pi.single i0 (1 : ℝ)) (0 : Fin q → ℝ))
    change (planeMat (Fin.castAdd q i0) (Fin.natAdd p j0) (5 / 3) (4 / 3) (4 / 3) (5 / 3) *ᵥ
      Fin.addCases (Pi.single i0 (1 : ℝ)) (0 : Fin q → ℝ)) (Fin.natAdd p j0) = 0 at h0
    rw [hmv] at h0; simp at h0
  have hW_not_inv : ¬ ∀ g ∈ G, ∀ w : Fin q → ℝ, (g (0, w)).1 = 0 := fun hall ↦ by
    have h0 := congrFun (hall (toGL (hypBoostGL p q i0 j0))
      ⟨hypBoostGL p q i0 j0, hypBoostGL_mem_specialOrthogonalPQ p q i0 j0, rfl⟩
      (Pi.single j0 1)) i0
    obtain ⟨hmv, _, _⟩ := planeMat_mulVec (castAdd_ne_natAdd i0 j0) (5 / 3) (4 / 3) (4 / 3) (5 / 3)
      (Fin.addCases (0 : Fin p → ℝ) (Pi.single j0 (1 : ℝ)))
    change (planeMat (Fin.castAdd q i0) (Fin.natAdd p j0) (5 / 3) (4 / 3) (4 / 3) (5 / 3) *ᵥ
      Fin.addCases (0 : Fin p → ℝ) (Pi.single j0 (1 : ℝ))) (Fin.castAdd q i0) = 0 at h0
    rw [hmv] at h0; simp at h0
  rw [isIrreducibleLinearAction_iff]; refine ⟨by omega, fun W hW ↦ ?_⟩
  let M : Submodule ℝ ((Fin p → ℝ) × (Fin q → ℝ)) := W.map splitEquiv.toLinearMap
  have hM : ∀ g ∈ G, ∀ x ∈ M, g x ∈ M := by
    rintro _ ⟨g, hg, rfl⟩ _ ⟨v, hv, rfl⟩
    exact ⟨(g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) *ᵥ v, hW g hg v hv, by simp [toGL]⟩
  rcases isIrreducibleLinearAction_directSum hWdim hH hK hHK hV_not_inv hW_not_inv M hM with
      hbot | htop
  · left; ext v; refine ⟨fun hv ↦ ?_, fun hv ↦ (Submodule.mem_bot ℝ).1 hv ▸ W.zero_mem⟩
    have hmem : splitEquiv v ∈ M := ⟨v, hv, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact (Submodule.mem_bot ℝ).2 (splitEquiv.injective (by simpa using hmem))
  · right; rw [eq_top_iff]; intro v _
    obtain ⟨u, hu, huv⟩ := (htop ▸ Submodule.mem_top : splitEquiv v ∈ M)
    exact splitEquiv.injective huv ▸ hu

/-- The standard indefinite special orthogonal group `SO(p, q)(ℝ)` acts irreducibly on `ℝ^(p+q)`
whenever `1 ≤ p`, `1 ≤ q`, and `3 ≤ p + q`. -/
theorem isIrreducibleLinearAction_specialOrthogonalPQ {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpq : 3 ≤ p + q) : IsIrreducibleLinearAction (specialOrthogonalPQ p q) := by
  by_cases hq2 : 2 ≤ q
  · exact isIrreducibleLinearAction_specialOrthogonalPQ_of_two_le_right hp hq2
  · have hqp := isIrreducibleLinearAction_specialOrthogonalPQ_of_two_le_right hq (by omega : 2 ≤ p)
    let e : Fin (q + p) ≃ Fin (p + q) :=
      finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin q) (Fin p)).trans finSumFinEquiv)
    let eLin : (Fin (q + p) → ℝ) ≃ₗ[ℝ] (Fin (p + q) → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ e.symm
    let eGL : GL (Fin (q + p)) ℝ ≃* GL (Fin (p + q)) ℝ := Matrix.GeneralLinearGroup.reindex ℝ e
    have he_weights : ∀ k : Fin (q + p),
        signatureDiagWeights p q (e k) = -signatureDiagWeights q p k := fun k ↦ by
      refine Fin.addCases (fun j ↦ ?_) (fun i ↦ ?_) k
      · simp [e, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_apply_right]
      · simp [e, finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_apply_left]
    have he_val : ∀ g : GL (Fin (q + p)) ℝ,
        ((eGL g : GL (Fin (p + q)) ℝ) : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) =
          (g : Matrix (Fin (q + p)) (Fin (q + p)) ℝ).submatrix e.symm e.symm := fun _ ↦ rfl
    have he_mem : ∀ g : GL (Fin (q + p)) ℝ,
        g ∈ specialOrthogonalPQ q p → eGL g ∈ specialOrthogonalPQ p q := fun g hg ↦ by
      rw [mem_specialOrthogonalPQ_iff] at hg ⊢
      refine ⟨?_, by rw [he_val g, Matrix.det_submatrix_equiv_self, hg.2]⟩
      have hdiag : Matrix.diagonal (signatureDiagWeights p q) =
          -(Matrix.diagonal (signatureDiagWeights q p)).submatrix e.symm e.symm := by
        ext a b; by_cases hab : a = b
        · subst hab
          have := he_weights (e.symm a); simp only [Equiv.apply_symm_apply] at this; simp [this]
        · simp [hab]
      have htr : ((g : Matrix (Fin (q + p)) (Fin (q + p)) ℝ).submatrix e.symm e.symm)ᵀ =
          (g : Matrix (Fin (q + p)) (Fin (q + p)) ℝ)ᵀ.submatrix e.symm e.symm := by ext i j; rfl
      rw [he_val g, hdiag, htr, Matrix.mul_neg, Matrix.neg_mul,
        Matrix.submatrix_mul_equiv _ _ e.symm e.symm e.symm,
        Matrix.submatrix_mul_equiv _ _ e.symm e.symm e.symm, hg.1]
    rw [isIrreducibleLinearAction_iff] at hqp ⊢; refine ⟨by omega, fun W hW ↦ ?_⟩
    let W' : Submodule ℝ (Fin (q + p) → ℝ) := W.comap eLin.toLinearMap
    have hW' : ∀ g ∈ specialOrthogonalPQ q p, ∀ v ∈ W',
        (g : Matrix (Fin (q + p)) (Fin (q + p)) ℝ) *ᵥ v ∈ W' := fun g hg v hv ↦ by
      have hact := hW (eGL g) (he_mem g hg) (eLin v) hv
      have heq : ((eGL g : GL (Fin (p + q)) ℝ) : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) *ᵥ eLin v =
          eLin ((g : Matrix (Fin (q + p)) (Fin (q + p)) ℝ) *ᵥ v) := by
        rw [he_val g]; ext i
        simp only [eLin, LinearEquiv.funCongrLeft_apply, Matrix.mulVec, dotProduct,
          Matrix.submatrix_apply]
        exact Equiv.sum_comp e.symm fun k ↦
          (g : Matrix (Fin (q + p)) (Fin (q + p)) ℝ) (e.symm i) k * v k
      change eLin ((g : Matrix (Fin (q + p)) (Fin (q + p)) ℝ) *ᵥ v) ∈ W; exact heq ▸ hact
    rcases hqp.2 W' hW' with hbot | htop
    · left; ext v; refine ⟨fun hv ↦ ?_, fun hv ↦ (Submodule.mem_bot ℝ).1 hv ▸ W.zero_mem⟩
      have hmem : eLin.symm v ∈ W' := by change eLin (eLin.symm v) ∈ W; simpa using hv
      rw [hbot, Submodule.mem_bot] at hmem
      exact (Submodule.mem_bot ℝ).2 (by simpa using congrArg eLin hmem)
    · right; rw [eq_top_iff]; intro v _
      have hmem : eLin.symm v ∈ W' := htop ▸ Submodule.mem_top
      change eLin (eLin.symm v) ∈ W at hmem; simpa using hmem

/-- Every positive-weighted indefinite special orthogonal group `SO(Q_{μ,ν})(ℝ)` acts irreducibly
on `ℝ^(p+q)` whenever `1 ≤ p`, `1 ≤ q`, and `3 ≤ p + q`. -/
theorem isIrreducibleLinearAction_specialOrthogonalIndefinite {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpq : 3 ≤ p + q) {μ : Fin p → ℝ} {ν : Fin q → ℝ} (hμ : ∀ i, 0 < μ i) (hν : ∀ j, 0 < ν j) :
    IsIrreducibleLinearAction (specialOrthogonalIndefinite μ ν) := by
  let S := indefiniteScaleGL μ ν hμ hν
  have hmap : (specialOrthogonalIndefinite μ ν).map (MulAut.conj S).toMonoidHom =
      specialOrthogonalPQ p q := by
    ext g; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    refine ⟨fun ⟨a, ha, hEq⟩ ↦ hEq ▸ (specialOrthogonalIndefinite_conj hμ hν a).1 ha, fun hg ↦ ?_⟩
    have hconj : S * (S⁻¹ * g * S) * S⁻¹ = g := by group
    exact ⟨S⁻¹ * g * S, (specialOrthogonalIndefinite_conj hμ hν _).2 (hconj.symm ▸ hg), hconj⟩
  rw [← isIrreducibleLinearAction_conj S, hmap]
  exact isIrreducibleLinearAction_specialOrthogonalPQ hp hq hpq

/-- Sharpness witness: `SO(1, 1)(ℝ)` does not act irreducibly on `ℝ^2` because the isotropic
eigenline `{(t, t) : t ∈ ℝ}` is invariant. -/
theorem not_isIrreducibleLinearAction_specialOrthogonalPQ_one_one :
    ¬ IsIrreducibleLinearAction (specialOrthogonalPQ 1 1) := by
  rw [isIrreducibleLinearAction_iff]; rintro ⟨_, hirr⟩
  let u : Fin (1 + 1) → ℝ := fun _ ↦ 1
  let W : Submodule ℝ (Fin (1 + 1) → ℝ) := Submodule.span ℝ {u}
  have hW : ∀ g ∈ specialOrthogonalPQ 1 1, ∀ v ∈ W,
      (g : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ) *ᵥ v ∈ W := by
    intro g hg v hv; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    rw [Matrix.mulVec_smul]; refine Submodule.smul_mem W c ?_
    obtain ⟨horth, hdet⟩ := mem_specialOrthogonalPQ_iff.1 hg; rw [Matrix.mul_assoc] at horth
    have h00 := congrArg (fun M : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ ↦ M 0 0) horth
    have h01 := congrArg (fun M : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ ↦ M 0 1) horth
    have h11 := congrArg (fun M : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ ↦ M 1 1) horth
    have hw0 : signatureDiagWeights 1 1 0 = 1 := signatureDiagWeights_castAdd 1 1 0
    have hw1 : signatureDiagWeights 1 1 1 = -1 := signatureDiagWeights_natAdd 1 1 0
    have h00' : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 - g 1 0 ^ 2 = 1 := by
      have : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (1 * g 0 0) + g 1 0 * (-1 * g 1 0) = 1 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two, hw0, hw1] using h00
      linarith
    have h01' : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * g 0 1 - g 1 0 * g 1 1 = 0 := by
      have : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (1 * g 0 1) + g 1 0 * (-1 * g 1 1) = 0 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two, hw0, hw1] using h01
      linarith
    have h11' : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2 - g 1 1 ^ 2 = -1 := by
      have : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (1 * g 0 1) + g 1 1 * (-1 * g 1 1) = -1 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two, hw0, hw1] using h11
      linarith
    have hdet' : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      simpa [Matrix.det_fin_two] using hdet
    have hsq : (g 0 0 - g 1 1) ^ 2 + (g 0 1 - g 1 0) ^ 2 = 0 := by
      nlinarith [h00', h01', h11', hdet']
    have hdiag : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = g 1 1 ∧ g 0 1 = g 1 0 :=
      ⟨sub_eq_zero.1 (by nlinarith [sq_nonneg (g 0 0 - g 1 1), sq_nonneg (g 0 1 - g 1 0)]),
       sub_eq_zero.1 (by nlinarith [sq_nonneg (g 0 0 - g 1 1), sq_nonneg (g 0 1 - g 1 0)])⟩
    have heq : (g : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ) *ᵥ u = (g 0 0 + g 0 1) • u := by
      ext i; fin_cases i
      · simp [u, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · simp [u, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hdiag.1, hdiag.2]; ring
    rw [heq]; exact Submodule.smul_mem W _ (Submodule.subset_span (Set.mem_singleton u))
  rcases hirr W hW with hbot | htop
  · have hu : u ∈ (⊥ : Submodule ℝ (Fin (1 + 1) → ℝ)) :=
      hbot ▸ Submodule.subset_span (Set.mem_singleton u)
    have := congrFun ((Submodule.mem_bot ℝ).1 hu) 0; simp [u] at this
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
      (htop ▸ Submodule.mem_top : (fun i : Fin (1 + 1) ↦ if i = 0 then (1 : ℝ) else 0) ∈ W)
    have h0 := congrFun hc 0; have h1 := congrFun hc 1; simp [u] at h0 h1; linarith

end Irreducibility

/-! ## standard Lean axioms Arithmetic Orthogonal Lattice Interface -/

section ArithmeticLattice

/-- Under standard Lean axioms, predicate asserting that the integer orthogonal group of `Q_{μ,ν}`
admits a
finitely generated nontrivial subgroup `Γ ≤ GL (Fin (p + q)) ℤ` whose real image lies in
`SO(Q_{μ,ν})(ℝ)` and has Zariski connected, compact-factor-free, irreducibly acting Zariski
closure. -/
def HasArithmeticOrthogonalLattice {p q : ℕ} (μ : Fin p → ℕ) (ν : Fin q → ℕ) : Prop :=
  ∃ Γ : Subgroup (GL (Fin (p + q)) ℤ),
    Group.FG Γ ∧ Nontrivial Γ ∧
    Γ.map intToRealGL ≤
      specialOrthogonalIndefinite (fun i ↦ (μ i : ℝ)) (fun j ↦ (ν j : ℝ)) ∧
    IsZariskiConnected (glMatrixSet (zariskiClosureGL (Γ.map intToRealGL))) ∧
    HasNoCompactFactors (zariskiClosureGL (Γ.map intToRealGL)) ∧
    IsIrreducibleLinearAction (zariskiClosureGL (Γ.map intToRealGL))

lemma hasArithmeticOrthogonalLattice_def {p q : ℕ} (μ : Fin p → ℕ) (ν : Fin q → ℕ) :
    HasArithmeticOrthogonalLattice μ ν =
      (∃ Γ : Subgroup (GL (Fin (p + q)) ℤ),
        Group.FG Γ ∧ Nontrivial Γ ∧
        Γ.map intToRealGL ≤
          specialOrthogonalIndefinite (fun i ↦ (μ i : ℝ)) (fun j ↦ (ν j : ℝ)) ∧
        IsZariskiConnected (glMatrixSet (zariskiClosureGL (Γ.map intToRealGL))) ∧
        HasNoCompactFactors (zariskiClosureGL (Γ.map intToRealGL)) ∧
        IsIrreducibleLinearAction (zariskiClosureGL (Γ.map intToRealGL))) := rfl

/-- From `HasArithmeticOrthogonalLattice μ ν`, extract a finitely generated nontrivial subgroup
`Γ ≤ GL (Fin (p + q)) ℤ` preserving `indefiniteQuadForm`, whose real image is strongly irreducible
with Zariski connected, compact-factor-free Zariski closure. -/
theorem exists_fg_stronglyIrreducible_of_hasArithmeticOrthogonalLattice {p q : ℕ}
    {μ : Fin p → ℕ} {ν : Fin q → ℕ} (h : HasArithmeticOrthogonalLattice μ ν) :
    ∃ Γ : Subgroup (GL (Fin (p + q)) ℤ),
      Group.FG Γ ∧ Nontrivial Γ ∧
      (∀ γ ∈ Γ, ∀ z : Fin (p + q) → ℝ,
        indefiniteQuadForm (fun i ↦ (μ i : ℝ)) (fun j ↦ (ν j : ℝ))
          ((intToRealGL γ : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) *ᵥ z) =
        indefiniteQuadForm (fun i ↦ (μ i : ℝ)) (fun j ↦ (ν j : ℝ)) z) ∧
      IsStronglyIrreducible (Γ.map intToRealGL) ∧
      IsZariskiConnected (glMatrixSet (zariskiClosureGL (Γ.map intToRealGL))) ∧
      HasNoCompactFactors (zariskiClosureGL (Γ.map intToRealGL)) := by
  obtain ⟨Γ, hfg, hnt, hle, hconn, hncf, hirr⟩ := h
  exact ⟨Γ, hfg, hnt, fun γ hγ z ↦ indefiniteQuadForm_mulVec_of_mem (hle ⟨γ, hγ, rfl⟩) z,
    isStronglyIrreducible_of_isZariskiConnected_of_isIrreducibleLinearAction hconn hirr,
    hconn, hncf⟩

end ArithmeticLattice

/-! ## Unconditional Signature `(2, 1)` Arithmetic Lattice via Spin Homomorphism -/

section SignatureTwoOne

/-- Explicit polynomial spin representation `Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 3) (Fin 3) ℝ`
induced by congruence `M ↦ g M gᵀ` on `2 × 2` symmetric matrices `[[z + x, y], [y, z - x]]`. -/
private noncomputable def spinMat (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let a := A 0 0; let b := A 0 1; let c := A 1 0; let d := A 1 1
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) / 2
    else if i = 0 ∧ j = 1 then a * b - c * d
    else if i = 0 ∧ j = 2 then (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) / 2
    else if i = 1 ∧ j = 0 then a * c - b * d
    else if i = 1 ∧ j = 1 then a * d + b * c
    else if i = 1 ∧ j = 2 then a * c + b * d
    else if i = 2 ∧ j = 0 then (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) / 2
    else if i = 2 ∧ j = 1 then a * b + c * d
    else (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) / 2

private lemma spinMat_one : spinMat (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinMat]

private lemma spinMat_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    spinMat (A * B) = spinMat A * spinMat B := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [spinMat, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring

private lemma spinMat_orth {A : Matrix (Fin 2) (Fin 2) ℝ} (hdet : A.det = 1) :
    (spinMat A)ᵀ * Matrix.diagonal (signatureDiagWeights 2 1) * spinMat A =
      Matrix.diagonal (signatureDiagWeights 2 1) := by
  have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdet
  have hw0 : signatureDiagWeights 2 1 0 = 1 := signatureDiagWeights_castAdd 2 1 0
  have hw1 : signatureDiagWeights 2 1 1 = 1 := signatureDiagWeights_castAdd 2 1 1
  have hw2 : signatureDiagWeights 2 1 2 = -1 := signatureDiagWeights_natAdd 2 1 0
  rw [Matrix.mul_assoc]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, hw0, hw1, hw2, spinMat]
  · linear_combination (A 0 0 * A 1 1 - A 0 1 * A 1 0 + 1) * hd
  · ring
  · ring
  · ring
  · linear_combination (A 0 0 * A 1 1 - A 0 1 * A 1 0 + 1) * hd
  · ring
  · ring
  · ring
  · linear_combination -(A 0 0 * A 1 1 - A 0 1 * A 1 0 + 1) * hd

private lemma spinMat_det {A : Matrix (Fin 2) (Fin 2) ℝ} (hdet : A.det = 1) :
    (spinMat A).det = 1 := by
  have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdet
  have hcube : (A 0 0 * A 1 1 - A 0 1 * A 1 0) ^ 3 = 1 := by rw [hd]; norm_num
  rw [Matrix.det_fin_three]
  simp only [spinMat, Matrix.of_apply, Fin.isValue, true_and, false_and, ite_true, ite_false,
    Fin.reduceEq]
  linear_combination hcube

private lemma isPolyMatrixMap_spinMat : IsPolyMatrixMap spinMat := by
  let x00 : MvPolynomial (Fin 2 × Fin 2) ℝ := X (0, 0)
  let x01 : MvPolynomial (Fin 2 × Fin 2) ℝ := X (0, 1)
  let x10 : MvPolynomial (Fin 2 × Fin 2) ℝ := X (1, 0)
  let x11 : MvPolynomial (Fin 2 × Fin 2) ℝ := X (1, 1)
  refine ⟨fun i j ↦
    if i = 0 ∧ j = 0 then C (1 / 2 : ℝ) * (x00 ^ 2 - x01 ^ 2 - x10 ^ 2 + x11 ^ 2)
    else if i = 0 ∧ j = 1 then x00 * x01 - x10 * x11
    else if i = 0 ∧ j = 2 then C (1 / 2 : ℝ) * (x00 ^ 2 + x01 ^ 2 - x10 ^ 2 - x11 ^ 2)
    else if i = 1 ∧ j = 0 then x00 * x10 - x01 * x11
    else if i = 1 ∧ j = 1 then x00 * x11 + x01 * x10
    else if i = 1 ∧ j = 2 then x00 * x10 + x01 * x11
    else if i = 2 ∧ j = 0 then C (1 / 2 : ℝ) * (x00 ^ 2 - x01 ^ 2 + x10 ^ 2 - x11 ^ 2)
    else if i = 2 ∧ j = 1 then x00 * x01 + x10 * x11
    else C (1 / 2 : ℝ) * (x00 ^ 2 + x01 ^ 2 + x10 ^ 2 + x11 ^ 2), fun A i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp [spinMat, x00, x01, x10, x11] <;> ring

private noncomputable def spinHom : slTwoSubgroup →* GL (Fin (2 + 1)) ℝ where
  toFun g :=
    { val := spinMat (g.1 : Matrix (Fin 2) (Fin 2) ℝ)
      inv := spinMat ((g.1⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
      val_inv := by
        rw [← spinMat_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, spinMat_one]
      inv_val := by
        rw [← spinMat_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, spinMat_one] }
  map_one' := Units.ext spinMat_one
  map_mul' a b := Units.ext (spinMat_mul a.1 b.1)

private lemma isPolyGroupHom_spinHom : IsPolyGroupHom spinHom :=
  ⟨spinMat, isPolyMatrixMap_spinMat, fun _ ↦ rfl⟩

private lemma det_eq_one_of_mem_slTwoSubgroup {g : GL (Fin 2) ℝ} (hg : g ∈ slTwoSubgroup) :
    (g : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
  obtain ⟨s, hs⟩ := hg; have : (g : Matrix (Fin 2) (Fin 2) ℝ) = s.1 := by rw [← hs]; rfl
  rw [this]; exact s.2

private lemma spinHom_mem_specialOrthogonalPQ (g : slTwoSubgroup) :
    spinHom g ∈ specialOrthogonalPQ 2 1 :=
  mem_specialOrthogonalPQ_iff.2 ⟨spinMat_orth (det_eq_one_of_mem_slTwoSubgroup g.2),
    spinMat_det (det_eq_one_of_mem_slTwoSubgroup g.2)⟩

/-- Unipotent integer matrix `A_+(k) ∈ Matrix (Fin 3) (Fin 3) ℤ` preserving `x^2 + y^2 - z^2`. -/
def unipPlusIntMat (k : ℤ) : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℤ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 - 2 * k ^ 2 else if i = 0 ∧ j = 1 then 2 * k
    else if i = 0 ∧ j = 2 then 2 * k ^ 2 else if i = 1 ∧ j = 0 then -2 * k
    else if i = 1 ∧ j = 1 then 1 else if i = 1 ∧ j = 2 then 2 * k
    else if i = 2 ∧ j = 0 then -2 * k ^ 2 else if i = 2 ∧ j = 1 then 2 * k
    else 1 + 2 * k ^ 2

/-- Opposite unipotent integer matrix `A_-(k) ∈ Matrix (Fin 3) (Fin 3) ℤ`. -/
def unipMinusIntMat (k : ℤ) : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℤ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 - 2 * k ^ 2 else if i = 0 ∧ j = 1 then -2 * k
    else if i = 0 ∧ j = 2 then -2 * k ^ 2 else if i = 1 ∧ j = 0 then 2 * k
    else if i = 1 ∧ j = 1 then 1 else if i = 1 ∧ j = 2 then 2 * k
    else if i = 2 ∧ j = 0 then 2 * k ^ 2 else if i = 2 ∧ j = 1 then 2 * k
    else 1 + 2 * k ^ 2

/-- Unipotent integer element `A_+(k) ∈ GL (Fin 3) ℤ`. -/
def unipPlusIntGL (k : ℤ) : GL (Fin (2 + 1)) ℤ :=
  { val := unipPlusIntMat k, inv := unipPlusIntMat (-k)
    val_inv := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [unipPlusIntMat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
    inv_val := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [unipPlusIntMat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring }

/-- Opposite unipotent integer element `A_-(k) ∈ GL (Fin 3) ℤ`. -/
def unipMinusIntGL (k : ℤ) : GL (Fin (2 + 1)) ℤ :=
  { val := unipMinusIntMat k, inv := unipMinusIntMat (-k)
    val_inv := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [unipMinusIntMat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
    inv_val := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [unipMinusIntMat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring }

private def utTwoGL (t : ℝ) : GL (Fin 2) ℝ :=
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then t else if i = j then 1 else 0
  let Mi : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -t else if i = j then 1 else 0
  { val := M, inv := Mi
    val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [M, Mi, Matrix.mul_apply]
    inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [M, Mi, Matrix.mul_apply] }

private def ltTwoGL (t : ℝ) : GL (Fin 2) ℝ :=
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then t else if i = j then 1 else 0
  let Mi : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then -t else if i = j then 1 else 0
  { val := M, inv := Mi
    val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [M, Mi, Matrix.mul_apply]
    inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [M, Mi, Matrix.mul_apply] }

private lemma utTwoGL_mem_slTwoSubgroup (t : ℝ) : utTwoGL t ∈ slTwoSubgroup :=
  ⟨⟨(utTwoGL t : Matrix (Fin 2) (Fin 2) ℝ), by simp [utTwoGL, Matrix.det_fin_two]⟩, Units.ext rfl⟩

private lemma ltTwoGL_mem_slTwoSubgroup (t : ℝ) : ltTwoGL t ∈ slTwoSubgroup :=
  ⟨⟨(ltTwoGL t : Matrix (Fin 2) (Fin 2) ℝ), by simp [ltTwoGL, Matrix.det_fin_two]⟩, Units.ext rfl⟩

private lemma spinHom_utTwoGL_two :
    spinHom ⟨utTwoGL 2, utTwoGL_mem_slTwoSubgroup 2⟩ =
      intToRealGL (unipPlusIntGL 1) := by
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;>
    simp [spinHom, spinMat, utTwoGL, unipPlusIntGL, unipPlusIntMat] <;> norm_num

private lemma spinHom_ltTwoGL_two :
    spinHom ⟨ltTwoGL 2, ltTwoGL_mem_slTwoSubgroup 2⟩ =
      intToRealGL (unipMinusIntGL 1) := by
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;>
    simp [spinHom, spinMat, ltTwoGL, unipMinusIntGL, unipMinusIntMat] <;> norm_num

/-- The 2-generator arithmetic unipotent subgroup `⟨A_+(1), A_-(1)⟩ ≤ GL (Fin (2 + 1)) ℤ`
preserving `x^2 + y^2 - z^2`. -/
def unipotentOrthogonalIntSubgroup : Subgroup (GL (Fin (2 + 1)) ℤ) :=
  Subgroup.closure ({unipPlusIntGL 1, unipMinusIntGL 1} : Set (GL (Fin (2 + 1)) ℤ))

lemma unipotentOrthogonalIntSubgroup_def :
    unipotentOrthogonalIntSubgroup =
      Subgroup.closure ({unipPlusIntGL 1, unipMinusIntGL 1} : Set (GL (Fin (2 + 1)) ℤ)) := rfl

/-- `unipotentOrthogonalIntSubgroup` is finitely generated (2-generated). -/
instance : Group.FG unipotentOrthogonalIntSubgroup := by
  rw [unipotentOrthogonalIntSubgroup_def]
  infer_instance

/-- `unipotentOrthogonalIntSubgroup` is nontrivial since `A_+(1) ≠ 1`. -/
instance : Nontrivial unipotentOrthogonalIntSubgroup :=
  ⟨⟨⟨unipPlusIntGL 1, Subgroup.subset_closure (by simp)⟩, 1, fun h ↦ by
    have := congrArg (fun x : unipotentOrthogonalIntSubgroup ↦
      (x.1 : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℤ) 0 1) h
    simp [unipPlusIntGL, unipPlusIntMat] at this⟩⟩

/-- Key Zariski-density lemma: the 2-generator subgroup `⟨U_+(2), U_-(2)⟩ ≤ SL(2, ℝ)` is Zariski
dense in `SL(2, ℝ)`. -/
private lemma slTwoSubgroup_le_zariskiClosure_twoTransvections :
    slTwoSubgroup ≤
      zariskiClosureGL (Subgroup.closure ({utTwoGL 2, ltTwoGL 2} : Set (GL (Fin 2) ℝ))) := by
  let Δ := Subgroup.closure ({utTwoGL 2, ltTwoGL 2} : Set (GL (Fin 2) ℝ))
  have hut_pow : ∀ n : ℕ, utTwoGL (2 * (n : ℝ)) ∈ Δ := fun n ↦ by
    have hpow : (utTwoGL 2) ^ n = utTwoGL (2 * (n : ℝ)) := by
      induction n with
      | zero => apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [utTwoGL]
      | succ n ih =>
        rw [pow_succ, ih]; apply Units.ext; ext i j
        fin_cases i <;> fin_cases j <;> simp [utTwoGL, Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [← hpow]; exact Δ.pow_mem (Subgroup.subset_closure (by simp)) n
  have hlt_pow : ∀ n : ℕ, ltTwoGL (2 * (n : ℝ)) ∈ Δ := fun n ↦ by
    have hpow : (ltTwoGL 2) ^ n = ltTwoGL (2 * (n : ℝ)) := by
      induction n with
      | zero => apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [ltTwoGL]
      | succ n ih =>
        rw [pow_succ, ih]; apply Units.ext; ext i j
        fin_cases i <;> fin_cases j <;> simp [ltTwoGL, Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [← hpow]; exact Δ.pow_mem (Subgroup.subset_closure (by simp)) n
  have hpoly_zero : ∀ (P : Polynomial ℝ), (∀ n : ℕ, P.eval (2 * (n : ℝ)) = 0) → P = 0 := by
    intro P hP; by_contra hP0
    have hfin : (Set.range fun n : ℕ ↦ (2 * (n : ℝ))).Finite :=
      P.roots.toFinset.finite_toSet.subset fun _ ⟨n, hn⟩ ↦ hn ▸ by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot]
        exact hP n
    have hinj : Function.Injective fun n : ℕ ↦ (2 * (n : ℝ)) := fun m n hmn ↦ by
      have : (m : ℝ) = (n : ℝ) := by linarith
      exact_mod_cast this
    exact Set.infinite_range_of_injective hinj hfin
  have hcurve_mem : ∀ (γ : ℝ → GL (Fin 2) ℝ)
      (toP : MvPolynomial (Fin 2 × Fin 2) ℝ →+* Polynomial ℝ),
      (∀ n : ℕ, γ (2 * (n : ℝ)) ∈ Δ) →
      (∀ p s, matrixEval (γ s : Matrix (Fin 2) (Fin 2) ℝ) p = (toP p).eval s) →
      ∀ t : ℝ, γ t ∈ zariskiClosureGL Δ := fun γ toP hpow hev t ↦ by
    rw [mem_zariskiClosureGL_iff, mem_matrixZariskiClosure_iff]; intro p hp
    rw [hev p t, hpoly_zero (toP p) fun n ↦ (hev p _).symm.trans (hp _ ⟨γ (2 * n), hpow n, rfl⟩)]
    simp
  have hut_all : ∀ t : ℝ, utTwoGL t ∈ zariskiClosureGL Δ :=
    hcurve_mem utTwoGL (MvPolynomial.eval₂Hom Polynomial.C fun kl : Fin 2 × Fin 2 ↦
        if kl = (0, 1) then Polynomial.X else if kl.1 = kl.2 then 1 else 0) hut_pow fun p s ↦ by
      induction p using MvPolynomial.induction_on with
      | C _ => simp
      | add _ _ h₁ h₂ => simp [h₁, h₂]
      | mul_X _ kl h₁ =>
        rw [matrixEval_mul, map_mul, Polynomial.eval_mul, h₁]
        rcases kl with ⟨k, l⟩; fin_cases k <;> fin_cases l <;> simp [utTwoGL]
  have hlt_all : ∀ t : ℝ, ltTwoGL t ∈ zariskiClosureGL Δ :=
    hcurve_mem ltTwoGL (MvPolynomial.eval₂Hom Polynomial.C fun kl : Fin 2 × Fin 2 ↦
        if kl = (1, 0) then Polynomial.X else if kl.1 = kl.2 then 1 else 0) hlt_pow fun p s ↦ by
      induction p using MvPolynomial.induction_on with
      | C _ => simp
      | add _ _ h₁ h₂ => simp [h₁, h₂]
      | mul_X _ kl h₁ =>
        rw [matrixEval_mul, map_mul, Polynomial.eval_mul, h₁]
        rcases kl with ⟨k, l⟩; fin_cases k <;> fin_cases l <;> simp [ltTwoGL]
  intro g hg
  have hdetg : (g : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := det_eq_one_of_mem_slTwoSubgroup hg
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdetg
  have hnz : ∀ h : GL (Fin 2) ℝ, (h : Matrix (Fin 2) (Fin 2) ℝ).det = 1 → h 0 0 ≠ 0 →
      h ∈ zariskiClosureGL Δ := fun h hdh ha ↦ by
    have hdh' : h 0 0 * h 1 1 - h 0 1 * h 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdh
    have heq : h = ltTwoGL (h 1 0 / h 0 0) * ((utTwoGL (h 0 0) * ltTwoGL (-(h 0 0)⁻¹) *
        utTwoGL (h 0 0)) * (utTwoGL (-1) * ltTwoGL 1 * utTwoGL (-1))) *
        utTwoGL (h 0 1 / h 0 0) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [ltTwoGL, utTwoGL, Matrix.mul_apply, Fin.sum_univ_two]
      · field_simp [ha]; left; ring
      · field_simp [ha]; ring
      · field_simp [ha]; ring
      · field_simp [ha]; linear_combination hdh'
    rw [heq]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (hlt_all _)
      (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (hut_all _) (hlt_all _))
        (hut_all _))
        (Subgroup.mul_mem _ (Subgroup.mul_mem _ (hut_all _) (hlt_all _)) (hut_all _))))
      (hut_all _)
  by_cases ha : g 0 0 = 0
  · have hc : g 1 0 ≠ 0 := fun h ↦ by
      rw [ha, h, zero_mul, mul_zero, sub_self] at hdet; norm_num at hdet
    have hdet' : ((utTwoGL 1 * g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
      rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul, hdetg, mul_one]
      simp [utTwoGL, Matrix.det_fin_two]
    have hprod := hnz (utTwoGL 1 * g) hdet' (by
      simpa [utTwoGL, Matrix.mul_apply, Fin.sum_univ_two, ha] using hc)
    have hinv : utTwoGL (-1) * utTwoGL 1 = 1 := Units.ext (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [utTwoGL, Matrix.mul_apply])
    simpa [← mul_assoc, hinv] using Subgroup.mul_mem _ (hut_all (-1)) hprod
  · exact hnz g hdetg ha

/-- The image of `SL(2, ℝ)` under `spinHom` acts irreducibly on `ℝ^3`. -/
private lemma isIrreducibleLinearAction_spinHom_range :
    IsIrreducibleLinearAction spinHom.range := by
  rw [isIrreducibleLinearAction_iff]; refine ⟨by decide, fun W hW ↦ ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨v, hvW, hv0⟩ := (Submodule.ne_bot_iff W).1 hbot
    let e0 : Fin 3 → ℝ := Pi.single 0 1; let e1 : Fin 3 → ℝ := Pi.single 1 1
    let e2 : Fin 3 → ℝ := Pi.single 2 1
    have hplus : ∀ t : ℝ, ∀ w ∈ W, spinMat (utTwoGL t : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w ∈ W :=
      fun t w hw ↦ hW _ ⟨⟨utTwoGL t, utTwoGL_mem_slTwoSubgroup t⟩, rfl⟩ w hw
    have hminus : ∀ t : ℝ, ∀ w ∈ W, spinMat (ltTwoGL t : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w ∈ W :=
      fun t w hw ↦ hW _ ⟨⟨ltTwoGL t, ltTwoGL_mem_slTwoSubgroup t⟩, rfl⟩ w hw
    have hdiff_plus : ∀ w ∈ W, (w 2 - w 0) • (e0 + e2) ∈ W := fun w hw ↦ by
      have heq : spinMat (utTwoGL 1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w +
          spinMat (utTwoGL (-1) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w - (2 : ℝ) • w =
          (w 2 - w 0) • (e0 + e2) := by
        ext i; fin_cases i <;>
          simp [e0, e2, spinMat, utTwoGL, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
      exact heq ▸ W.sub_mem (W.add_mem (hplus 1 w hw) (hplus (-1) w hw)) (W.smul_mem 2 hw)
    have hdiff_minus : ∀ w ∈ W, (w 2 + w 0) • (e2 - e0) ∈ W := fun w hw ↦ by
      have heq : spinMat (ltTwoGL 1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w +
          spinMat (ltTwoGL (-1) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w - (2 : ℝ) • w =
          (w 2 + w 0) • (e2 - e0) := by
        ext i; fin_cases i <;>
          simp [e0, e2, spinMat, ltTwoGL, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
      exact heq ▸ W.sub_mem (W.add_mem (hminus 1 w hw) (hminus (-1) w hw)) (W.smul_mem 2 hw)
    have hfirst_plus : ∀ w ∈ W,
        (2 : ℝ)⁻¹ • (spinMat (utTwoGL 1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w -
          spinMat (utTwoGL (-1) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w) =
          w 1 • (e0 + e2) + (w 2 - w 0) • e1 := fun w _ ↦ by
      ext i; fin_cases i <;>
        simp [e0, e1, e2, spinMat, utTwoGL, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
    have he02_or : e0 + e2 ∈ W ∨ e2 - e0 ∈ W := by
      by_cases h1 : v 2 - v 0 ≠ 0
      · exact Or.inl (by simpa [h1] using W.smul_mem (v 2 - v 0)⁻¹ (hdiff_plus v hvW))
      · push Not at h1; by_cases h2 : v 2 + v 0 ≠ 0
        · exact Or.inr (by simpa [h2] using W.smul_mem (v 2 + v 0)⁻¹ (hdiff_minus v hvW))
        · push Not at h2
          have hv00 : v 0 = 0 := by linarith
          have hv20 : v 2 = 0 := by linarith
          have hv1 : v 1 ≠ 0 := fun hv10 ↦ hv0 (funext fun i ↦ by fin_cases i <;> assumption)
          have hmem : v 1 • (e0 + e2) ∈ W := by
            have hlin := hfirst_plus v hvW; rw [hv00, hv20, sub_self, zero_smul, add_zero] at hlin
            exact hlin ▸ W.smul_mem _ (W.sub_mem (hplus 1 v hvW) (hplus (-1) v hvW))
          exact Or.inl (by simpa [hv1] using W.smul_mem (v 1)⁻¹ hmem)
    have hboth : e0 + e2 ∈ W ∧ e2 - e0 ∈ W := by
      rcases he02_or with hmem | hmem
      · refine ⟨hmem, ?_⟩
        have hdm := hdiff_minus (e0 + e2) hmem
        have hval : (e0 + e2) 2 + (e0 + e2) 0 = 2 := by simp [e0, e2]; norm_num
        rw [hval] at hdm; simpa using W.smul_mem (2 : ℝ)⁻¹ hdm
      · refine ⟨?_, hmem⟩
        have hdp := hdiff_plus (e2 - e0) hmem
        have hval : (e2 - e0) 2 - (e2 - e0) 0 = 2 := by simp [e0, e2]; norm_num
        rw [hval] at hdp; simpa using W.smul_mem (2 : ℝ)⁻¹ hdp
    have he1W : e1 ∈ W := by
      have hlin := hfirst_plus (e2 - e0) hboth.2
      have hv1 : (e2 - e0) 1 = 0 := by simp [e0, e2]
      have hv20 : (e2 - e0) 2 - (e2 - e0) 0 = 2 := by simp [e0, e2]; norm_num
      rw [hv1, hv20, zero_smul, zero_add] at hlin
      have h2e1 : (2 : ℝ) • e1 ∈ W :=
        hlin ▸ W.smul_mem _ (W.sub_mem (hplus 1 _ hboth.2) (hplus (-1) _ hboth.2))
      simpa using W.smul_mem (2 : ℝ)⁻¹ h2e1
    have he0W : e0 ∈ W :=
      (by ext i; fin_cases i <;> simp [e0, e2]; ring :
        (2 : ℝ)⁻¹ • ((e0 + e2) - (e2 - e0)) = e0) ▸ W.smul_mem _ (W.sub_mem hboth.1 hboth.2)
    have he2W : e2 ∈ W :=
      (by ext i; fin_cases i <;> simp [e0, e2]; ring :
        (2 : ℝ)⁻¹ • ((e0 + e2) + (e2 - e0)) = e2) ▸ W.smul_mem _ (W.add_mem hboth.1 hboth.2)
    rw [eq_top_iff]; intro x _
    have hx : x = x 0 • e0 + x 1 • e1 + x 2 • e2 := by ext i; fin_cases i <;> simp [e0, e1, e2]
    rw [hx]; exact W.add_mem (W.add_mem (W.smul_mem _ he0W) (W.smul_mem _ he1W)) (W.smul_mem _ he2W)

private lemma unipotentOrthogonal_map_eq_spinHom_image :
    unipotentOrthogonalIntSubgroup.map intToRealGL =
      ((Subgroup.closure ({utTwoGL 2, ltTwoGL 2} : Set (GL (Fin 2) ℝ))).subgroupOf
        slTwoSubgroup).map spinHom := by
  let Δ := Subgroup.closure ({utTwoGL 2, ltTwoGL 2} : Set (GL (Fin 2) ℝ))
  let target : Subgroup (GL (Fin (2 + 1)) ℝ) :=
    Subgroup.closure (intToRealGL '' {unipPlusIntGL 1, unipMinusIntGL 1})
  rw [unipotentOrthogonalIntSubgroup_def, MonoidHom.map_closure]
  refine le_antisymm ((Subgroup.closure_le _).2 ?_) ?_
  · rintro _ ⟨g, (rfl | rfl), rfl⟩
    · exact ⟨⟨utTwoGL 2, utTwoGL_mem_slTwoSubgroup 2⟩, Subgroup.subset_closure (by simp),
        spinHom_utTwoGL_two⟩
    · exact ⟨⟨ltTwoGL 2, ltTwoGL_mem_slTwoSubgroup 2⟩, Subgroup.subset_closure (by simp),
        spinHom_ltTwoGL_two⟩
  · rintro _ ⟨g, hg, rfl⟩
    have hcl : Δ ≤ (target.comap spinHom).map slTwoSubgroup.subtype := by
      rw [Subgroup.closure_le]; rintro x (rfl | rfl)
      · refine ⟨⟨utTwoGL 2, utTwoGL_mem_slTwoSubgroup 2⟩, ?_, rfl⟩
        change spinHom ⟨utTwoGL 2, utTwoGL_mem_slTwoSubgroup 2⟩ ∈ target
        rw [spinHom_utTwoGL_two]; exact Subgroup.subset_closure ⟨unipPlusIntGL 1, by simp, rfl⟩
      · refine ⟨⟨ltTwoGL 2, ltTwoGL_mem_slTwoSubgroup 2⟩, ?_, rfl⟩
        change spinHom ⟨ltTwoGL 2, ltTwoGL_mem_slTwoSubgroup 2⟩ ∈ target
        rw [spinHom_ltTwoGL_two]; exact Subgroup.subset_closure ⟨unipMinusIntGL 1, by simp, rfl⟩
    obtain ⟨y, hy, hyEq⟩ := hcl hg
    exact (Subtype.ext hyEq : y = g) ▸ hy

private lemma borelDensityProp_slTwo_twoTransvections :
    BorelDensityProp slTwoSubgroup
      (Subgroup.closure ({utTwoGL 2, ltTwoGL 2} : Set (GL (Fin 2) ℝ))) :=
  ⟨(Subgroup.closure_le _).2 (by
    rintro g (rfl | rfl)
    · exact utTwoGL_mem_slTwoSubgroup 2
    · exact ltTwoGL_mem_slTwoSubgroup 2), slTwoSubgroup_le_zariskiClosure_twoTransvections⟩

/-- The real image of `unipotentOrthogonalIntSubgroup` lies in `SO(2, 1)(ℝ)`. -/
theorem unipotentOrthogonalIntSubgroup_map_le_specialOrthogonalPQ :
    unipotentOrthogonalIntSubgroup.map intToRealGL ≤ specialOrthogonalPQ 2 1 := by
  rw [unipotentOrthogonal_map_eq_spinHom_image]
  rintro _ ⟨g, _, rfl⟩
  exact spinHom_mem_specialOrthogonalPQ g

/-- The Zariski closure of the real image of `unipotentOrthogonalIntSubgroup` is Zariski
connected. -/
theorem isZariskiConnected_zariskiClosureGL_unipotentOrthogonalIntSubgroup :
    IsZariskiConnected
      (glMatrixSet (zariskiClosureGL (unipotentOrthogonalIntSubgroup.map intToRealGL))) := by
  have hbd := borelDensityProp_slTwo_twoTransvections
  rw [unipotentOrthogonal_map_eq_spinHom_image]
  exact isZariskiConnected_zariskiClosure_image_of_isPolyGroupHom
    isZariskiConnected_slTwoSubgroup hbd.1 hbd.2 isPolyGroupHom_spinHom

/-- The Zariski closure of the real image of `unipotentOrthogonalIntSubgroup` has no compact
factors. -/
theorem hasNoCompactFactors_zariskiClosureGL_unipotentOrthogonalIntSubgroup :
    HasNoCompactFactors (zariskiClosureGL (unipotentOrthogonalIntSubgroup.map intToRealGL)) := by
  have hbd := borelDensityProp_slTwo_twoTransvections
  rw [unipotentOrthogonal_map_eq_spinHom_image]
  exact hasNoCompactFactors_zariskiClosure_image_of_isPolyGroupHom
    hasNoCompactFactors_slTwoSubgroup hbd.1 hbd.2 isPolyGroupHom_spinHom

/-- Unconditional signature `(2, 1)` arithmetic orthogonal lattice witness for
`Q(x, y, z) = x^2 + y^2 - z^2`. -/
theorem hasArithmeticOrthogonalLattice_two_one :
    HasArithmeticOrthogonalLattice (fun _ : Fin 2 ↦ 1) (fun _ : Fin 1 ↦ 1) := by
  refine ⟨unipotentOrthogonalIntSubgroup, inferInstance, inferInstance, ?_,
    isZariskiConnected_zariskiClosureGL_unipotentOrthogonalIntSubgroup,
    hasNoCompactFactors_zariskiClosureGL_unipotentOrthogonalIntSubgroup, ?_⟩
  · simpa [specialOrthogonalIndefinite_def, specialOrthogonalPQ_def, signatureDiagWeights_def] using
      unipotentOrthogonalIntSubgroup_map_le_specialOrthogonalPQ
  · rw [unipotentOrthogonal_map_eq_spinHom_image]
    exact isIrreducibleLinearAction_spinHom_range.mono
      (borelDensityProp_slTwo_twoTransvections.range_of_isPolyGroupHom isPolyGroupHom_spinHom).2

/-- The real image of `unipotentOrthogonalIntSubgroup` is strongly irreducible in `GL (Fin 3) ℝ`. -/
theorem isStronglyIrreducible_unipotentOrthogonalIntSubgroup_two_one :
    IsStronglyIrreducible (unipotentOrthogonalIntSubgroup.map intToRealGL) := by
  refine isStronglyIrreducible_of_isZariskiConnected_of_isIrreducibleLinearAction
    isZariskiConnected_zariskiClosureGL_unipotentOrthogonalIntSubgroup ?_
  rw [unipotentOrthogonal_map_eq_spinHom_image]
  exact isIrreducibleLinearAction_spinHom_range.mono
    (borelDensityProp_slTwo_twoTransvections.range_of_isPolyGroupHom isPolyGroupHom_spinHom).2

end SignatureTwoOne

end RealMatrix
