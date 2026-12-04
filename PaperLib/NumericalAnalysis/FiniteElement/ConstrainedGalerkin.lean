/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.HarmonicOscillator
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Algebra.Order.Star.Real

/-!
# Constrained Galerkin Condensation and Generalized Shift-Invert Eigenproblems

Finite-dimensional linear algebra, constrained subspace prolongation, shift-invert spectral
equivalence, and free normal-mode dynamics for constrained Galerkin discretizations:

1. **Congruent Galerkin condensation (`congruenceMatrix`)**: linearity, symmetry preservation,
   quadratic-form pullback, positive-definiteness under injective prolongation, and nonsingularity.
2. **Row-echelon and block prolongation (`echelonConstraintMatrix`, `echelonProlongationMatrix`,
   `paddedEchelonConstraintMatrix`, `blockProlongation`)**: nullspace parameterization
   `range P_B = ker [I_r | B]`, exact constrained subspace dimension formulas with redundant zero
   rows, block Galerkin condensation, and non-commutativity of Galerkin condensation with
   unconstrained solution projection.
3. **Generalized symmetric definite eigenproblems and shift-invert equivalence
   (`IsGeneralizedEigenpair`, `IsShiftInvertEigenpair`)**: Rayleigh quotient positivity, modal
   `M`- and `K`-orthogonality, equivalence between `K c = μ M c` and the shifted reciprocal
   problem `M c = θ (K - σ M) c`, shifted resolvent operator eigenpairs `((K - σ M)⁻¹ * M) c =
   (μ - σ)⁻¹ c`, Helmholtz scalar-mass positivity, and free normal-mode trajectory existence and
   uniqueness via `PaperLib.ODE.normalModeMotion` under standard Lean axioms.

## Main definitions

* `PaperLib.NumericalAnalysis.FiniteElement.congruenceMatrix`: congruent matrix `Pᵀ * A * P`.
* `PaperLib.NumericalAnalysis.FiniteElement.echelonConstraintMatrix`,
  `PaperLib.NumericalAnalysis.FiniteElement.echelonProlongationMatrix`,
  `PaperLib.NumericalAnalysis.FiniteElement.paddedEchelonConstraintMatrix`,
  `PaperLib.NumericalAnalysis.FiniteElement.blockProlongation`: echelon and block prolongation
  operators.
* `PaperLib.NumericalAnalysis.FiniteElement.IsGeneralizedEigenpair`,
  `PaperLib.NumericalAnalysis.FiniteElement.IsShiftInvertEigenpair`: generalized and shifted
  shift-invert eigenpair predicates.

## Main results

* `PaperLib.NumericalAnalysis.FiniteElement.posDef_congruenceMatrix_of_injective`,
  `PaperLib.NumericalAnalysis.FiniteElement.range_echelonProlongation_eq_ker`,
  `PaperLib.NumericalAnalysis.FiniteElement.finrank_ker_paddedEchelonConstraint_eq_sub`,
  `PaperLib.NumericalAnalysis.FiniteElement.posDef_congruenceMatrix_blockProlongation`,
  `PaperLib.NumericalAnalysis.FiniteElement.exists_galerkin_projection_noncommute`.
* `PaperLib.NumericalAnalysis.FiniteElement.isGeneralizedEigenpair_pos`,
  `PaperLib.NumericalAnalysis.FiniteElement.isGeneralizedEigenpair_orthogonal`,
  `PaperLib.NumericalAnalysis.FiniteElement.isGeneralizedEigenpair_iff_shiftInvert`,
  `PaperLib.NumericalAnalysis.FiniteElement.isShiftInvertEigenpair_iff_inv_mul`,
  `PaperLib.NumericalAnalysis.FiniteElement.shiftInvert_operator_eigenpair`,
  `PaperLib.NumericalAnalysis.FiniteElement.helmholtz_scalarMass_posDef`,
  `PaperLib.NumericalAnalysis.FiniteElement.hasDerivAt_normalModeMotion_of_isGeneralizedEigenpair`,
  `PaperLib.NumericalAnalysis.FiniteElement.eq_normalModeMotion_of_isGeneralizedEigenpair`.

## References

* B. N. Parlett, *The Symmetric Eigenvalue Problem*, SIAM, 1998, doi:10.1137/1.9781611971163.
* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  2013, doi:10.56021/9781421407944.
* Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003,
  doi:10.1137/1.9780898718003.
* I. Babuška and J. Osborn, "Eigenvalue problems", *Handbook of Numerical Analysis*, Vol. II,
  Elsevier, 1991, pp. 641–787, doi:10.1016/s1570-8659(05)80042-0.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, New York, 2008, doi:10.1007/978-0-387-75934-0.
-/

public section

open Matrix

namespace PaperLib.NumericalAnalysis.FiniteElement

/-! ### 1. Constrained Subspace Prolongation and Congruent Galerkin Condensation -/

section Congruence

variable {m n : Type*} [Fintype n]

/-- Congruent Galerkin condensed matrix `Pᵀ * A * P` induced by a prolongation matrix `P`. -/
@[expose]
def congruenceMatrix (P : Matrix n m ℝ) (A : Matrix n n ℝ) : Matrix m m ℝ := Pᵀ * A * P

@[simp, grind =]
theorem congruenceMatrix_zero (P : Matrix n m ℝ) : congruenceMatrix P 0 = 0 := by
  simp [congruenceMatrix]

@[simp, grind =]
theorem congruenceMatrix_add (P : Matrix n m ℝ) (A B : Matrix n n ℝ) :
    congruenceMatrix P (A + B) = congruenceMatrix P A + congruenceMatrix P B := by
  simp [congruenceMatrix, Matrix.mul_add, Matrix.add_mul]

@[simp, grind =]
theorem congruenceMatrix_smul (P : Matrix n m ℝ) (c : ℝ) (A : Matrix n n ℝ) :
    congruenceMatrix P (c • A) = c • congruenceMatrix P A := by
  simp [congruenceMatrix]

/-- Congruence preserves symmetry of real matrices. -/
theorem congruenceMatrix_isSymm {P : Matrix n m ℝ} {A : Matrix n n ℝ} (hA : A.IsSymm) :
    (congruenceMatrix P A).IsSymm := by
  simp [Matrix.IsSymm, congruenceMatrix, Matrix.transpose_mul, Matrix.mul_assoc, hA.eq]

/-- Quadratic form identity for the congruent Galerkin condensed matrix. -/
theorem dotProduct_congruenceMatrix_mulVec [Fintype m] (P : Matrix n m ℝ) (A : Matrix n n ℝ)
    (x : m → ℝ) :
    x ⬝ᵥ (congruenceMatrix P A).mulVec x = P.mulVec x ⬝ᵥ A.mulVec (P.mulVec x) := by
  rw [congruenceMatrix, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Congruence by an injective prolongation preserves positive definiteness. -/
theorem posDef_congruenceMatrix_of_injective [Fintype m] {P : Matrix n m ℝ} {A : Matrix n n ℝ}
    (hA : A.PosDef) (hP : Function.Injective P.mulVec) : (congruenceMatrix P A).PosDef := by
  rw [congruenceMatrix, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hA.conjTranspose_mul_mul_same hP

/-- A positive definite matrix condensed by an injective prolongation has unit determinant. -/
theorem congruenceMatrix_isUnit_det_of_posDef [Fintype m] [DecidableEq m]
    {P : Matrix n m ℝ} {A : Matrix n n ℝ} (hA : A.PosDef) (hP : Function.Injective P.mulVec) :
    IsUnit (congruenceMatrix P A).det :=
  (posDef_congruenceMatrix_of_injective hA hP).det_pos.ne'.isUnit

/-- A positive definite matrix condensed by an injective prolongation is nonsingular. -/
theorem congruenceMatrix_det_ne_zero_of_posDef [Fintype m] [DecidableEq m]
    {P : Matrix n m ℝ} {A : Matrix n n ℝ} (hA : A.PosDef) (hP : Function.Injective P.mulVec) :
    (congruenceMatrix P A).det ≠ 0 :=
  (posDef_congruenceMatrix_of_injective hA hP).det_pos.ne'

end Congruence

section EchelonProlongation

variable {r k rn : Type*}

/-- Row-echelon linear constraint matrix `C = [I_r | B]` acting on `r ⊕ k → ℝ`. -/
@[expose]
def echelonConstraintMatrix [DecidableEq r] (B : Matrix r k ℝ) : Matrix r (r ⊕ k) ℝ :=
  Matrix.of fun i j ↦ match j with
    | Sum.inl i' => (1 : Matrix r r ℝ) i i'
    | Sum.inr j' => B i j'

/-- Canonical nullspace prolongation matrix `P = [-B; I_k]` parameterizing `ker [I_r | B]`. -/
@[expose]
def echelonProlongationMatrix [DecidableEq k] (B : Matrix r k ℝ) : Matrix (r ⊕ k) k ℝ :=
  Matrix.of fun i j ↦ match i with
    | Sum.inl i' => -B i' j
    | Sum.inr j' => (1 : Matrix k k ℝ) j' j

@[simp, grind =]
theorem echelonConstraintMatrix_apply_inl [DecidableEq r] (B : Matrix r k ℝ) (i i' : r) :
    echelonConstraintMatrix B i (Sum.inl i') = (1 : Matrix r r ℝ) i i' := by rfl

@[simp, grind =]
theorem echelonConstraintMatrix_apply_inr [DecidableEq r] (B : Matrix r k ℝ) (i : r) (j : k) :
    echelonConstraintMatrix B i (Sum.inr j) = B i j := by rfl

@[simp, grind =]
theorem echelonProlongationMatrix_apply_inl [DecidableEq k] (B : Matrix r k ℝ) (i : r) (j : k) :
    echelonProlongationMatrix B (Sum.inl i) j = -B i j := by rfl

@[simp, grind =]
theorem echelonProlongationMatrix_apply_inr [DecidableEq k] (B : Matrix r k ℝ) (j' j : k) :
    echelonProlongationMatrix B (Sum.inr j') j = (1 : Matrix k k ℝ) j' j := by rfl

/-- Action of `echelonConstraintMatrix B` on a block vector `x : r ⊕ k → ℝ`. -/
theorem echelonConstraintMatrix_mulVec [Fintype r] [Fintype k] [DecidableEq r]
    (B : Matrix r k ℝ) (x : r ⊕ k → ℝ) (i : r) :
    (echelonConstraintMatrix B).mulVec x i = x (Sum.inl i) + B.mulVec (x ∘ Sum.inr) i := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

@[simp, grind =]
theorem echelonProlongationMatrix_mulVec_inl [Fintype k] [DecidableEq k]
    (B : Matrix r k ℝ) (y : k → ℝ) (i : r) :
    (echelonProlongationMatrix B).mulVec y (Sum.inl i) = -B.mulVec y i := by
  simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]

@[simp, grind =]
theorem echelonProlongationMatrix_mulVec_inr [Fintype k] [DecidableEq k]
    (B : Matrix r k ℝ) (y : k → ℝ) (j : k) :
    (echelonProlongationMatrix B).mulVec y (Sum.inr j) = y j := by
  simp [Matrix.mulVec, dotProduct, Matrix.one_apply]

/-- The row-echelon constraint matrix annihilates its canonical prolongation matrix. -/
theorem echelonConstraintMatrix_mul_prolongation [Fintype r] [Fintype k]
    [DecidableEq r] [DecidableEq k] (B : Matrix r k ℝ) :
    echelonConstraintMatrix B * echelonProlongationMatrix B = 0 := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

/-- The canonical row-echelon prolongation matrix has injective column action. -/
theorem echelonProlongationMatrix_injective [Fintype k] [DecidableEq k] (B : Matrix r k ℝ) :
    Function.Injective (echelonProlongationMatrix B).mulVec := fun _ _ h ↦
  funext fun j ↦ by simpa using congrFun h (Sum.inr j)

/-- The range of `echelonProlongationMatrix B` equals the kernel of `echelonConstraintMatrix B`. -/
theorem range_echelonProlongation_eq_ker [Fintype r] [Fintype k]
    [DecidableEq r] [DecidableEq k] (B : Matrix r k ℝ) :
    LinearMap.range (echelonProlongationMatrix B).mulVecLin =
      LinearMap.ker (echelonConstraintMatrix B).mulVecLin := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      echelonConstraintMatrix_mul_prolongation, Matrix.zero_mulVec]
  · intro hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff] at hx
    refine ⟨x ∘ Sum.inr, funext fun z ↦ ?_⟩
    rcases z with i | j
    · have hi := hx i
      rw [Pi.zero_apply, echelonConstraintMatrix_mulVec, add_eq_zero_iff_eq_neg] at hi
      simpa [Matrix.mulVecLin_apply] using hi.symm
    · simp

/-- The constrained subspace `ker [I_r | B]` has dimension equal to `Fintype.card k`. -/
theorem finrank_ker_echelonConstraint [Fintype r] [Fintype k] [DecidableEq r] (B : Matrix r k ℝ) :
    Module.finrank ℝ (LinearMap.ker (echelonConstraintMatrix B).mulVecLin) = Fintype.card k := by
  classical
  rw [← range_echelonProlongation_eq_ker]
  have hinj : Function.Injective (echelonProlongationMatrix B).mulVecLin :=
    echelonProlongationMatrix_injective B
  rw [(LinearEquiv.ofInjective _ hinj).symm.finrank_eq, Module.finrank_pi]

/-- Row-echelon constraint matrix augmented with `rn`-indexed redundant zero rows. -/
@[expose]
def paddedEchelonConstraintMatrix [DecidableEq r] (rn : Type*) (B : Matrix r k ℝ) :
    Matrix (r ⊕ rn) (r ⊕ k) ℝ :=
  Matrix.of fun i j ↦ match i with
    | Sum.inl i' => echelonConstraintMatrix B i' j
    | Sum.inr _ => 0

/-- Appending redundant zero rows does not change the constraint kernel. -/
theorem ker_paddedEchelonConstraint_eq_ker [Fintype r] [Fintype k] [DecidableEq r]
    (rn : Type*) (B : Matrix r k ℝ) :
    LinearMap.ker (paddedEchelonConstraintMatrix rn B).mulVecLin =
      LinearMap.ker (echelonConstraintMatrix B).mulVecLin := by
  ext x
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff, Pi.zero_apply,
    Matrix.mulVec, dotProduct, paddedEchelonConstraintMatrix, Matrix.of_apply]
  exact ⟨fun h i ↦ h (Sum.inl i), fun h j ↦ match j with | Sum.inl i => h i | Sum.inr _ => by simp⟩

/-- The constrained subspace dimension with `rn` redundant null rows equals `Fintype.card k`. -/
theorem finrank_ker_paddedEchelonConstraint [Fintype r] [Fintype k] [DecidableEq r]
    (rn : Type*) (B : Matrix r k ℝ) :
    Module.finrank ℝ (LinearMap.ker (paddedEchelonConstraintMatrix rn B).mulVecLin) =
      Fintype.card k := by
  rw [ker_paddedEchelonConstraint_eq_ker, finrank_ker_echelonConstraint]

/-- Subtractive dimension formula `totalCols - (totalRows - nullRows)` for the constrained
subspace with `rn` redundant null rows. -/
theorem finrank_ker_paddedEchelonConstraint_eq_sub [Fintype r] [Fintype k] [Fintype rn]
    [DecidableEq r] (B : Matrix r k ℝ) :
    Module.finrank ℝ (LinearMap.ker (paddedEchelonConstraintMatrix rn B).mulVecLin) =
      Fintype.card (r ⊕ k) - (Fintype.card (r ⊕ rn) - Fintype.card rn) := by
  rw [finrank_ker_paddedEchelonConstraint, Fintype.card_sum, Fintype.card_sum]
  omega

end EchelonProlongation

section BlockCondensation

variable {i b k : Type*}

/-- Block-diagonal prolongation acting as the identity on interior indices `i` and as `Pb` on
constrained boundary indices `b`. -/
@[expose]
def blockProlongation [DecidableEq i] (Pb : Matrix b k ℝ) : Matrix (i ⊕ b) (i ⊕ k) ℝ :=
  Matrix.fromBlocks (1 : Matrix i i ℝ) 0 0 Pb

@[simp, grind =]
theorem blockProlongation_mulVec_inl [Fintype i] [Fintype k] [DecidableEq i]
    (Pb : Matrix b k ℝ) (x : i ⊕ k → ℝ) (p : i) :
    (blockProlongation Pb).mulVec x (Sum.inl p) = x (Sum.inl p) := by
  simp [blockProlongation, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

@[simp, grind =]
theorem blockProlongation_mulVec_inr [Fintype i] [Fintype k] [DecidableEq i]
    (Pb : Matrix b k ℝ) (x : i ⊕ k → ℝ) (p : b) :
    (blockProlongation Pb).mulVec x (Sum.inr p) = Pb.mulVec (x ∘ Sum.inr) p := by
  simp [blockProlongation, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Block prolongation is injective whenever its boundary block `Pb` is injective. -/
theorem blockProlongation_injective [Fintype i] [Fintype k] [DecidableEq i]
    {Pb : Matrix b k ℝ} (hPb : Function.Injective Pb.mulVec) :
    Function.Injective (blockProlongation (i := i) Pb).mulVec := by
  intro x₁ x₂ h
  have hinr : x₁ ∘ Sum.inr = x₂ ∘ Sum.inr :=
    hPb (funext fun p ↦ by simpa using congrFun h (Sum.inr p))
  ext (p | q)
  · simpa using congrFun h (Sum.inl p)
  · exact congrFun hinr q

/-- Block Galerkin condensation preserves positive definiteness for injective `Pb`. -/
theorem posDef_congruenceMatrix_blockProlongation [Fintype i] [Fintype b] [Fintype k]
    [DecidableEq i] {Pb : Matrix b k ℝ} {A : Matrix (i ⊕ b) (i ⊕ b) ℝ}
    (hA : A.PosDef) (hPb : Function.Injective Pb.mulVec) :
    (congruenceMatrix (blockProlongation (i := i) Pb) A).PosDef :=
  posDef_congruenceMatrix_of_injective hA (blockProlongation_injective hPb)

/-- Constrained Galerkin condensation does not commute in general with solving the unconstrained
system and orthogonally projecting onto the constrained subspace: even for a `2 × 2` symmetric
positive definite matrix `K` and orthonormal prolongation `P` (`Pᵀ P = I`), the condensed solution
`P (Pᵀ K P)⁻¹ Pᵀ F` differs from `P Pᵀ (K⁻¹ F)`. -/
theorem exists_galerkin_projection_noncommute :
    ∃ (K : Matrix (Fin 2) (Fin 2) ℝ) (P : Matrix (Fin 2) (Fin 1) ℝ) (F : Fin 2 → ℝ),
      K.PosDef ∧ Function.Injective P.mulVec ∧ Pᵀ * P = 1 ∧
        P.mulVec ((congruenceMatrix P K)⁻¹.mulVec (Pᵀ.mulVec F)) ≠
          P.mulVec (Pᵀ.mulVec (K⁻¹.mulVec F)) := by
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (2 : ℝ) else 1
  let P : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
  let F : Fin 2 → ℝ := fun i ↦ if i = 0 then (0 : ℝ) else 1
  have hK_symm : K.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K]
  have hK_pd : K.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hK_symm fun x hx ↦ ?_
    have hq : star x ⬝ᵥ K.mulVec x = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
      simp [K, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hq]
    by_contra hle
    push Not at hle
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
    exact hx (funext fun i ↦ by fin_cases i <;> assumption)
  have hP_inj : Function.Injective P.mulVec := fun _ _ h ↦
    funext fun j ↦ by fin_cases j; simpa [P, Matrix.mulVec, dotProduct] using congrFun h 0
  have hP_orth : Pᵀ * P = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [P, Matrix.mul_apply]
  have hPF : Pᵀ.mulVec F = 0 := by
    ext j
    fin_cases j
    simp [P, F, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hKinv_vec : K⁻¹.mulVec F = fun i ↦ if i = 0 then (-1 / 3 : ℝ) else (2 / 3 : ℝ) := by
    apply Matrix.mulVec_injective_of_isUnit hK_pd.isUnit
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv K hK_pd.det_pos.ne'.isUnit, Matrix.one_mulVec]
    ext i
    fin_cases i <;> simp [K, F, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  refine ⟨K, P, F, hK_pd, hP_inj, hP_orth, fun heq ↦ ?_⟩
  have h0 := congrFun heq 0
  rw [hPF, Matrix.mulVec_zero, Matrix.mulVec_zero, hKinv_vec] at h0
  simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
  norm_num at h0

end BlockCondensation

/-! ### 2. Generalized Symmetric Definite Eigenproblem and Shift-Invert Spectral Equivalence -/

section Eigenproblem

variable {n : Type*} [Fintype n]

/-- A pair `(μ, c)` is a generalized eigenpair of `(M, K)` when `c ≠ 0` and `K c = μ M c`. -/
@[expose]
def IsGeneralizedEigenpair (M K : Matrix n n ℝ) (μ : ℝ) (c : n → ℝ) : Prop :=
  c ≠ 0 ∧ K.mulVec c = μ • M.mulVec c

/-- Equivalence characterization of `IsGeneralizedEigenpair`. -/
theorem isGeneralizedEigenpair_iff (M K : Matrix n n ℝ) (μ : ℝ) (c : n → ℝ) :
    IsGeneralizedEigenpair M K μ c ↔ c ≠ 0 ∧ K.mulVec c = μ • M.mulVec c :=
  Iff.rfl

/-- A pair `(θ, c)` is a shift-invert eigenpair of `(M, K)` at shift `σ` when `c ≠ 0` and
`M c = θ (K - σ M) c`. -/
@[expose]
def IsShiftInvertEigenpair (M K : Matrix n n ℝ) (σ θ : ℝ) (c : n → ℝ) : Prop :=
  c ≠ 0 ∧ M.mulVec c = θ • (K - σ • M).mulVec c

/-- Equivalence characterization of `IsShiftInvertEigenpair`. -/
theorem isShiftInvertEigenpair_iff (M K : Matrix n n ℝ) (σ θ : ℝ) (c : n → ℝ) :
    IsShiftInvertEigenpair M K σ θ c ↔ c ≠ 0 ∧ M.mulVec c = θ • (K - σ • M).mulVec c :=
  Iff.rfl

/-- Rayleigh quotient identity for a generalized eigenpair. -/
theorem IsGeneralizedEigenpair.rayleigh_eq {M K : Matrix n n ℝ} {μ : ℝ} {c : n → ℝ}
    (h : IsGeneralizedEigenpair M K μ c) : c ⬝ᵥ K.mulVec c = μ * (c ⬝ᵥ M.mulVec c) := by
  rw [h.2, dotProduct_smul, smul_eq_mul]

/-- Every generalized eigenvalue of a symmetric positive definite pencil `(M, K)` is positive. -/
theorem isGeneralizedEigenpair_pos {M K : Matrix n n ℝ} {μ : ℝ} {c : n → ℝ}
    (hM : M.PosDef) (hK : K.PosDef) (h : IsGeneralizedEigenpair M K μ c) : 0 < μ := by
  have hMc : 0 < c ⬝ᵥ M.mulVec c := by simpa using hM.dotProduct_mulVec_pos h.1
  have hKc : 0 < c ⬝ᵥ K.mulVec c := by simpa using hK.dotProduct_mulVec_pos h.1
  rw [h.rayleigh_eq] at hKc
  exact pos_of_mul_pos_left hKc hMc.le

/-- Generalized eigenvectors of a symmetric pencil `(M, K)` with distinct eigenvalues are both
`M`-orthogonal and `K`-orthogonal. -/
theorem isGeneralizedEigenpair_orthogonal {M K : Matrix n n ℝ} {μ₁ μ₂ : ℝ} {c₁ c₂ : n → ℝ}
    (hM : M.IsSymm) (hK : K.IsSymm) (h₁ : IsGeneralizedEigenpair M K μ₁ c₁)
    (h₂ : IsGeneralizedEigenpair M K μ₂ c₂) (hne : μ₁ ≠ μ₂) :
    c₁ ⬝ᵥ M.mulVec c₂ = 0 ∧ c₁ ⬝ᵥ K.mulVec c₂ = 0 := by
  have hK_sym : c₁ ⬝ᵥ K.mulVec c₂ = c₂ ⬝ᵥ K.mulVec c₁ := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hK.eq, dotProduct_comm]
  have hM_sym : c₁ ⬝ᵥ M.mulVec c₂ = c₂ ⬝ᵥ M.mulVec c₁ := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]
  have e1 : c₁ ⬝ᵥ K.mulVec c₂ = μ₂ * (c₁ ⬝ᵥ M.mulVec c₂) := by
    rw [h₂.2, dotProduct_smul, smul_eq_mul]
  have e2 : c₁ ⬝ᵥ K.mulVec c₂ = μ₁ * (c₁ ⬝ᵥ M.mulVec c₂) := by
    rw [hK_sym, h₁.2, dotProduct_smul, smul_eq_mul, ← hM_sym]
  have hM0 : c₁ ⬝ᵥ M.mulVec c₂ = 0 :=
    (mul_eq_zero.mp (by linarith : (μ₂ - μ₁) * (c₁ ⬝ᵥ M.mulVec c₂) = 0)).resolve_left
      (sub_ne_zero.mpr hne.symm)
  exact ⟨hM0, by rw [e1, hM0, mul_zero]⟩

/-- Shifted pencil action `(K - σ M) c = (μ - σ) M c` on a generalized eigenvector. -/
theorem shiftInvert_sub_mulVec {M K : Matrix n n ℝ} {μ σ : ℝ} {c : n → ℝ}
    (h : IsGeneralizedEigenpair M K μ c) : (K - σ • M).mulVec c = (μ - σ) • M.mulVec c := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, h.2, sub_smul]

/-- For `σ ≠ μ`, the generalized eigenproblem `K c = μ M c` is equivalent to the shift-invert
eigenproblem `M c = (μ - σ)⁻¹ (K - σ M) c` at shift `σ`. -/
theorem isGeneralizedEigenpair_iff_shiftInvert {M K : Matrix n n ℝ} {μ σ : ℝ} {c : n → ℝ}
    (hσ : σ ≠ μ) :
    IsGeneralizedEigenpair M K μ c ↔ IsShiftInvertEigenpair M K σ (μ - σ)⁻¹ c := by
  have hne : μ - σ ≠ 0 := sub_ne_zero.mpr hσ.symm
  simp only [isGeneralizedEigenpair_iff, isShiftInvertEigenpair_iff,
    Matrix.sub_mulVec, Matrix.smul_mulVec]
  refine ⟨fun ⟨hc, h⟩ ↦ ⟨hc, ?_⟩, fun ⟨hc, h⟩ ↦ ⟨hc, ?_⟩⟩
  · rw [h, ← sub_smul, smul_smul, inv_mul_cancel₀ hne, one_smul]
  · have hmul := congrArg ((μ - σ) • ·) h
    rw [smul_smul, mul_inv_cancel₀ hne, one_smul] at hmul
    have hKc : K.mulVec c = (μ - σ) • M.mulVec c + σ • M.mulVec c :=
      eq_add_of_sub_eq hmul.symm
    rw [hKc, ← add_smul, sub_add_cancel]

/-- When `K - σ M` has unit determinant, a shift-invert eigenpair `(θ, c)` at shift `σ` is
equivalent to `c ≠ 0` and `((K - σ M)⁻¹ * M) c = θ c`. -/
theorem isShiftInvertEigenpair_iff_inv_mul [DecidableEq n] {M K : Matrix n n ℝ} {σ θ : ℝ}
    {c : n → ℝ} (hu : IsUnit (K - σ • M).det) :
    IsShiftInvertEigenpair M K σ θ c ↔ c ≠ 0 ∧ ((K - σ • M)⁻¹ * M).mulVec c = θ • c := by
  rw [isShiftInvertEigenpair_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul := congrArg (K - σ • M)⁻¹.mulVec h
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] at hmul
    exact hmul
  · have hmul := congrArg (K - σ • M).mulVec h
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul,
      Matrix.mulVec_smul] at hmul
    exact hmul

/-- Shift-invert spectral transformation: when `σ ≠ μ` and `K - σ M` is nonsingular, a
generalized eigenvector `c` for `μ` satisfies `((K - σ M)⁻¹ * M) c = (μ - σ)⁻¹ c`. -/
theorem shiftInvert_operator_eigenpair [DecidableEq n] {M K : Matrix n n ℝ} {μ σ : ℝ} {c : n → ℝ}
    (h : IsGeneralizedEigenpair M K μ c) (hσ : σ ≠ μ) (hu : IsUnit (K - σ • M).det) :
    ((K - σ • M)⁻¹ * M).mulVec c = (μ - σ)⁻¹ • c :=
  ((isShiftInvertEigenpair_iff_inv_mul hu).mp
    ((isGeneralizedEigenpair_iff_shiftInvert hσ).mp h)).2

omit [Fintype n] in
/-- For a nonnegative scalar mass density `ρ` and positive definite stiffness `K`, the shifted
frequency-domain operator `ω² ρ I + K` is positive definite. -/
theorem helmholtz_scalarMass_posDef [DecidableEq n] {K : Matrix n n ℝ} (hK : K.PosDef)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (ω : ℝ) : (ω ^ 2 • (ρ • (1 : Matrix n n ℝ)) + K).PosDef :=
  Matrix.PosDef.posSemidef_add ((Matrix.PosSemidef.one.smul hρ).smul (sq_nonneg ω)) hK

/-- Every generalized eigenpair `(μ, c)` of a positive definite pencil `(M, K)` induces a
free normal-mode trajectory `PaperLib.ODE.normalModeMotion (√μ) (α • c) (β • c)` solving
`u'' = -(M⁻¹ * K) u`. -/
theorem hasDerivAt_normalModeMotion_of_isGeneralizedEigenpair [DecidableEq n] {M K : Matrix n n ℝ}
    {μ : ℝ} {c : n → ℝ} (hM : M.PosDef) (hK : K.PosDef) (h : IsGeneralizedEigenpair M K μ c)
    (α β t : ℝ) :
    HasDerivAt (PaperLib.ODE.normalModeMotion (Real.sqrt μ) (α • c) (β • c))
      (PaperLib.ODE.normalModeMotion (Real.sqrt μ) (β • c) (-(Real.sqrt μ ^ 2) • (α • c)) t)
      t ∧
    HasDerivAt
      (PaperLib.ODE.normalModeMotion (Real.sqrt μ) (β • c) (-(Real.sqrt μ ^ 2) • (α • c)))
      ((-(M⁻¹ * K)).mulVec (PaperLib.ODE.normalModeMotion (Real.sqrt μ) (α • c) (β • c) t)) t := by
  let A : (n → ℝ) →L[ℝ] (n → ℝ) := (-(M⁻¹ * K)).mulVecLin.toContinuousLinearMap
  have heig : A c = -(Real.sqrt μ ^ 2) • c := by
    change (-(M⁻¹ * K)).mulVec c = -(Real.sqrt μ ^ 2) • c
    rw [Real.sq_sqrt (isGeneralizedEigenpair_pos hM hK h).le, Matrix.neg_mulVec,
      ← Matrix.mulVec_mulVec, h.2, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hM.det_pos.ne'.isUnit, Matrix.one_mulVec, neg_smul]
  exact ⟨PaperLib.ODE.hasDerivAt_normalModeMotion (Real.sqrt μ) (α • c) (β • c) t,
    PaperLib.ODE.hasDerivAt_normalModeMotion_of_apply_eq (A := A)
      (by rw [map_smul, heig, smul_comm]) (by rw [map_smul, heig, smul_comm]) t⟩

/-- Uniqueness of free modal trajectories for `u'' = -(M⁻¹ * K) u` with initial data in the span
of a generalized eigenvector `c`. -/
theorem eq_normalModeMotion_of_isGeneralizedEigenpair [DecidableEq n] {M K : Matrix n n ℝ}
    {μ : ℝ} {c : n → ℝ} (hM : M.PosDef) (hK : K.PosDef) (h : IsGeneralizedEigenpair M K μ c)
    {α β : ℝ} {u u' : ℝ → n → ℝ} (hu : ∀ t, HasDerivAt u (u' t) t)
    (hu' : ∀ t, HasDerivAt u' ((-(M⁻¹ * K)).mulVec (u t)) t)
    (h0 : u 0 = α • c) (h0' : u' 0 = β • c) :
    u = PaperLib.ODE.normalModeMotion (Real.sqrt μ) (α • c) (β • c) := by
  let A : (n → ℝ) →L[ℝ] (n → ℝ) := (-(M⁻¹ * K)).mulVecLin.toContinuousLinearMap
  have hmode := fun t ↦ hasDerivAt_normalModeMotion_of_isGeneralizedEigenpair hM hK h α β t
  exact PaperLib.ODE.eq_of_hasDerivAt_of_hasDerivAt_apply (A := A) hu hu'
    (fun t ↦ (hmode t).1) (fun t ↦ (hmode t).2) (t₀ := 0) (by simpa using h0) (by simpa using h0')

end Eigenproblem

/-! ### 3. Non-Vacuity and Sharpness Checks -/

section NonVacuity

private theorem example_diag_posDef : (Matrix.diagonal (![1, 4] : Fin 2 → ℝ)).PosDef :=
  Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num

example :
    ∃ (M K : Matrix (Fin 2) (Fin 2) ℝ) (μ : ℝ) (c : Fin 2 → ℝ),
      M.PosDef ∧ K.PosDef ∧ IsGeneralizedEigenpair M K μ c := by
  refine ⟨1, Matrix.diagonal ![1, 4], 4, ![0, 1], Matrix.PosDef.one, example_diag_posDef,
    ⟨fun h ↦ by simpa using congrFun h 1, ?_⟩⟩
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

example :
    ∃ (M K : Matrix (Fin 2) (Fin 2) ℝ) (μ : ℝ) (c : Fin 2 → ℝ),
      M.PosDef ∧ K.PosDef ∧ c ≠ 0 ∧ ¬ IsGeneralizedEigenpair M K μ c := by
  refine ⟨1, Matrix.diagonal ![1, 4], 1, ![1, 1], Matrix.PosDef.one, example_diag_posDef,
    fun h ↦ by simpa using congrFun h 0, fun ⟨_, heq⟩ ↦ ?_⟩
  have h1 := congrFun heq 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1

example :
    ∃ (M K : Matrix (Fin 2) (Fin 2) ℝ) (σ θ : ℝ) (c : Fin 2 → ℝ),
      M.PosDef ∧ K.PosDef ∧ σ ≠ 0 ∧ IsShiftInvertEigenpair M K σ θ c := by
  have heig : IsGeneralizedEigenpair (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix.diagonal ![1, 4]) 4 ![0, 1] := by
    refine ⟨fun h ↦ by simpa using congrFun h 1, ?_⟩
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ⟨1, Matrix.diagonal ![1, 4], 1, (4 - 1)⁻¹, ![0, 1], Matrix.PosDef.one,
    example_diag_posDef, one_ne_zero,
    (isGeneralizedEigenpair_iff_shiftInvert (by norm_num)).mp heig⟩

example :
    ∃ (M K : Matrix (Fin 2) (Fin 2) ℝ) (σ θ : ℝ) (c : Fin 2 → ℝ),
      M.PosDef ∧ K.PosDef ∧ c ≠ 0 ∧ ¬ IsShiftInvertEigenpair M K σ θ c := by
  refine ⟨1, Matrix.diagonal ![1, 4], 0, 1, ![1, 1], Matrix.PosDef.one, example_diag_posDef,
    fun h ↦ by simpa using congrFun h 0, fun ⟨_, heq⟩ ↦ ?_⟩
  have h1 := congrFun heq 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1

end NonVacuity

end PaperLib.NumericalAnalysis.FiniteElement
