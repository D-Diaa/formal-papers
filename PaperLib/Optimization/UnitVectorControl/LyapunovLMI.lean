module

public import PaperLib.Optimization.Control.Passivity.LocalLaSalle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Spectral Quadratic Bounds, Schur Complements, and Unit-Vector Lyapunov Calculus

This module develops spectral Rayleigh quotient bounds, positive-definiteness Schur complement
and block congruence criteria, and homogeneous unit-vector lifting Lyapunov calculus on real
Euclidean space in `Dynamics`:

1. **Spectral Rayleigh quotient bounds**: lower and upper quadratic form bounds for real
   Hermitian matrices via spectral diagonalization, minimum eigenvalue extraction
   `Dynamics.posDefMinEigenvalue` for positive-definite matrices, Loewner order characterization
   via quadratic forms, and the inverse bound $X \succeq I \implies X^{-1} \preceq I$.
2. **Schur complement and block congruence criteria**: rank-one off-diagonal row bounds from
   block positive semidefiniteness, positive definiteness of $2 \times 2$ and $3 \times 3$
   symmetric block matrices via LDU congruence and Schur complements.
3. **Unit-vector lifting and homogeneous Lyapunov calculus**: radial square-root scaling
   `Dynamics.uvcScale`, lifted state `Dynamics.uvcLift`, rank-one unit-vector projection
   `Dynamics.uvcProj`, homogeneous Lyapunov function `Dynamics.uvcLyapunov`, continuity and
   exact radial-projection derivative along differentiable trajectories, and finite-time
   convergence to the origin on the unit sublevel set.

## Main declarations

* `Dynamics.posSemidef_sub_smul_one_of_le_eigenvalues`,
  `Dynamics.dotProduct_mulVec_ge_of_le_eigenvalues`,
  `Dynamics.posSemidef_smul_one_sub_of_eigenvalues_le`,
  `Dynamics.dotProduct_mulVec_le_of_eigenvalues_le`,
  `Dynamics.posDefMinEigenvalue`, `Dynamics.posDefMinEigenvalue_def`,
  `Dynamics.posDefMinEigenvalue_pos`, `Dynamics.posDefMinEigenvalue_mul_dotProduct_le`,
  `Dynamics.posSemidef_sub_smul_one_iff_dotProduct`, `Dynamics.posSemidef_sub_smul_one_iff`,
  `Dynamics.inv_posDef_le_one_of_one_le`, `Dynamics.dotProduct_inv_mulVec_le_of_one_le`.
* `Dynamics.dotProduct_inv_mulVec_le_of_posSemidef_fromBlocks`,
  `Dynamics.posSemidef_fromBlocks_row_bound`,
  `Dynamics.abs_dotProduct_le_of_posSemidef_fromBlocks`,
  `Dynamics.posSemidef_fromBlocks_inv_row_bound`,
  `Dynamics.abs_dotProduct_le_of_posSemidef_fromBlocks_inv`,
  `Dynamics.posDef_fromBlocks₂₂`, `Dynamics.posDef_schur_upperLeft_of_fromBlocks`,
  `Dynamics.posDef_fromBlocks₂₂_iff`, `Dynamics.posDef_schur_upperLeft_of_fromBlocks₃`,
  `Dynamics.posDef_fromBlocks₃`, `Dynamics.posDef_schur_upperLeft_of_nested_fromBlocks`.
* `Dynamics.uvcScale`, `Dynamics.uvcScale_def`, `Dynamics.uvcScale_zero`,
  `Dynamics.uvcScale_of_ne_zero`, `Dynamics.uvcScale_eq_inv_sqrt`, `Dynamics.uvcScale_nonneg`,
  `Dynamics.uvcScale_pos`, `Dynamics.uvcScale_sq`, `Dynamics.uvcLift`, `Dynamics.uvcLift_def`,
  `Dynamics.uvcLift_zero`, `Dynamics.uvcLift_apply`, `Dynamics.norm_uvcLift`,
  `Dynamics.norm_sq_uvcLift`, `Dynamics.uvcScale_smul_uvcLift`, `Dynamics.uvcLift_eq_zero_iff`,
  `Dynamics.continuous_uvcLift`, `Dynamics.uvcProj`, `Dynamics.uvcProj_def`,
  `Dynamics.uvcProj_zero`, `Dynamics.uvcProj_apply`, `Dynamics.uvcProj_isSymm`,
  `Dynamics.uvcProj_isHermitian`, `Dynamics.toEuclideanLin_uvcProj_apply`,
  `Dynamics.uvcProj_mul_self`, `Dynamics.norm_toEuclideanLin_uvcProj`,
  `Dynamics.hasDerivAt_uvcLift`.
* `Dynamics.uvcLyapunov`, `Dynamics.uvcLyapunov_def`, `Dynamics.uvcLyapunov_zero`,
  `Dynamics.uvcLyapunov_of_ne_zero`, `Dynamics.uvcLyapunov_eq_quadratic`,
  `Dynamics.uvcLyapunov_ge_minEigenvalue_mul_norm`, `Dynamics.uvcLyapunov_pos_of_ne_zero`,
  `Dynamics.uvcLyapunov_nonneg`, `Dynamics.uvcLyapunov_eq_zero_iff`,
  `Dynamics.continuous_uvcLyapunov`, `Dynamics.hasDerivAt_uvcLyapunov`,
  `Dynamics.exists_eq_zero_of_uvcLyapunov_deriv_le`.
-/

@[expose] public section

open Filter Matrix Set Topology
open scoped ComplexOrder

namespace Dynamics

/-! ### 1. Spectral Rayleigh quotient bounds and Loewner order -/

section SpectralRayleigh

private lemma eq_eigenvectorUnitary_mul_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    M = (hM.eigenvectorUnitary : Matrix n n ℝ) * Matrix.diagonal hM.eigenvalues *
      (hM.eigenvectorUnitary : Matrix n n ℝ)ᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hM.spectral_theorem

/-- If every eigenvalue of a real Hermitian matrix $M$ is at least $c$, then $M - c I$ is
positive semidefinite. -/
theorem posSemidef_sub_smul_one_of_le_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) {c : ℝ} (hc : ∀ i, c ≤ hM.eigenvalues i) :
    (M - c • (1 : Matrix n n ℝ)).PosSemidef := by
  let U : Matrix n n ℝ := hM.eigenvectorUnitary
  have hU : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hdiag :
      M - c • (1 : Matrix n n ℝ) =
        U * Matrix.diagonal (fun i ↦ hM.eigenvalues i - c) * Uᴴ := by
    calc
      M - c • (1 : Matrix n n ℝ)
          = U * Matrix.diagonal hM.eigenvalues * Uᴴ - c • (1 : Matrix n n ℝ) := by
            conv_lhs => rw [eq_eigenvectorUnitary_mul_diagonal hM]
      _ = U * Matrix.diagonal hM.eigenvalues * Uᴴ - U * (c • (1 : Matrix n n ℝ)) * Uᴴ := by
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU]
      _ = U * (Matrix.diagonal hM.eigenvalues - c • (1 : Matrix n n ℝ)) * Uᴴ := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = U * Matrix.diagonal (fun i ↦ hM.eigenvalues i - c) * Uᴴ := by
            congr 2
            ext i j
            by_cases hij : i = j <;> simp [hij]
  rw [hdiag]
  exact (Matrix.PosSemidef.diagonal fun i ↦ sub_nonneg.mpr (hc i)).mul_mul_conjTranspose_same U

/-- Lower Rayleigh quotient bound: if every eigenvalue of a real Hermitian matrix $M$ is at least
$c$, then $c (x \cdot x) \le x \cdot (M x)$ for every vector $x$. -/
theorem dotProduct_mulVec_ge_of_le_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) {c : ℝ} (hc : ∀ i, c ≤ hM.eigenvalues i)
    (x : n → ℝ) : c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x) := by
  have hpsd := (posSemidef_sub_smul_one_of_le_eigenvalues hM hc).dotProduct_mulVec_nonneg x
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hpsd
  exact hpsd

/-- If every eigenvalue of a real Hermitian matrix $M$ is at most $C$, then $C I - M$ is
positive semidefinite. -/
theorem posSemidef_smul_one_sub_of_eigenvalues_le {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) {C : ℝ} (hC : ∀ i, hM.eigenvalues i ≤ C) :
    (C • (1 : Matrix n n ℝ) - M).PosSemidef := by
  let U : Matrix n n ℝ := hM.eigenvectorUnitary
  have hU : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hdiag :
      C • (1 : Matrix n n ℝ) - M =
        U * Matrix.diagonal (fun i ↦ C - hM.eigenvalues i) * Uᴴ := by
    calc
      C • (1 : Matrix n n ℝ) - M
          = C • (1 : Matrix n n ℝ) - U * Matrix.diagonal hM.eigenvalues * Uᴴ := by
            conv_lhs => rw [eq_eigenvectorUnitary_mul_diagonal hM]
      _ = U * (C • (1 : Matrix n n ℝ)) * Uᴴ - U * Matrix.diagonal hM.eigenvalues * Uᴴ := by
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU]
      _ = U * (C • (1 : Matrix n n ℝ) - Matrix.diagonal hM.eigenvalues) * Uᴴ := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = U * Matrix.diagonal (fun i ↦ C - hM.eigenvalues i) * Uᴴ := by
            congr 2
            ext i j
            by_cases hij : i = j <;> simp [hij]
  rw [hdiag]
  exact (Matrix.PosSemidef.diagonal fun i ↦ sub_nonneg.mpr (hC i)).mul_mul_conjTranspose_same U

/-- Upper Rayleigh quotient bound: if every eigenvalue of a real Hermitian matrix $M$ is at most
$C$, then $x \cdot (M x) \le C (x \cdot x)$ for every vector $x$. -/
theorem dotProduct_mulVec_le_of_eigenvalues_le {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) {C : ℝ} (hC : ∀ i, hM.eigenvalues i ≤ C)
    (x : n → ℝ) : x ⬝ᵥ (M *ᵥ x) ≤ C * (x ⬝ᵥ x) := by
  have hpsd := (posSemidef_smul_one_sub_of_eigenvalues_le hM hC).dotProduct_mulVec_nonneg x
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hpsd
  exact hpsd

/-- Minimum eigenvalue of a real positive-definite matrix on a nonempty finite index type. -/
noncomputable def posDefMinEigenvalue {n : Type*} [Fintype n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.PosDef) : ℝ := by
  classical
  exact Finset.univ.inf' Finset.univ_nonempty hM.isHermitian.eigenvalues

/-- Definitional equality for the positive-definite minimum eigenvalue. -/
theorem posDefMinEigenvalue_def {n : Type*} [Fintype n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.PosDef) :
    posDefMinEigenvalue hM =
      by classical exact Finset.univ.inf' Finset.univ_nonempty hM.isHermitian.eigenvalues :=
  rfl

/-- The minimum eigenvalue of a real positive-definite matrix is strictly positive. -/
theorem posDefMinEigenvalue_pos {n : Type*} [Fintype n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.PosDef) : 0 < posDefMinEigenvalue hM := by
  classical
  rw [posDefMinEigenvalue_def, Finset.lt_inf'_iff]
  intro i _
  exact hM.eigenvalues_pos i

/-- Coercive quadratic form lower bound by the minimum eigenvalue of a positive-definite
matrix. -/
theorem posDefMinEigenvalue_mul_dotProduct_le {n : Type*} [Fintype n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.PosDef) (x : n → ℝ) :
    posDefMinEigenvalue hM * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x) := by
  classical
  refine dotProduct_mulVec_ge_of_le_eigenvalues hM.isHermitian (fun i ↦ ?_) x
  exact Finset.inf'_le _ (Finset.mem_univ i)

/-- Loewner order characterization for real symmetric matrices: $B - A \succeq 0$ if and only if
$x \cdot (A x) \le x \cdot (B x)$ for all vectors $x$. -/
theorem posSemidef_sub_smul_one_iff_dotProduct {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    (B - A).PosSemidef ↔ ∀ x : n → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x) := by
  have hHerm : (B - A).IsHermitian :=
    (Matrix.isHermitian_iff_isSymm.mpr hB).sub (Matrix.isHermitian_iff_isSymm.mpr hA)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, h⟩ x ↦ ?_, fun h ↦ ⟨hHerm, fun x ↦ ?_⟩⟩
  · have hx := h x
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hx
    exact hx
  · simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
    exact h x

/-- Scalar-multiple specialization of the Loewner order characterization: $M - c I \succeq 0$ if
and only if $c (x \cdot x) \le x \cdot (M x)$ for all vectors $x$. -/
theorem posSemidef_sub_smul_one_iff {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsSymm) (c : ℝ) :
    (M - c • (1 : Matrix n n ℝ)).PosSemidef ↔ ∀ x : n → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x) := by
  have hc : (c • (1 : Matrix n n ℝ)).IsSymm := by
    rw [← Matrix.isHermitian_iff_isSymm]
    exact IsSelfAdjoint.smul (IsSelfAdjoint.all c) Matrix.isHermitian_one
  simpa only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] using
    posSemidef_sub_smul_one_iff_dotProduct hc hM

/-- Quadratic form inverse comparison: if $X \succ 0$ and $X - I \succeq 0$, then
$x \cdot (X^{-1} x) \le x \cdot x$ for every vector $x$. -/
theorem dotProduct_inv_mulVec_le_of_one_le {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.PosDef) (hX1 : (X - 1).PosSemidef) (x : n → ℝ) :
    x ⬝ᵥ (X⁻¹ *ᵥ x) ≤ x ⬝ᵥ x := by
  let _ := hX.isUnit.invertible
  let y : n → ℝ := X⁻¹ *ᵥ x
  have hXy : X *ᵥ y = x := by
    simp [y, Matrix.mulVec_mulVec]
  have hy_le : y ⬝ᵥ y ≤ x ⬝ᵥ y := by
    have h1 : (1 : Matrix n n ℝ).IsSymm := Matrix.isSymm_one
    have h2 : X.IsSymm := Matrix.isHermitian_iff_isSymm.mp hX.isHermitian
    have hle := (posSemidef_sub_smul_one_iff_dotProduct h1 h2).mp hX1 y
    rw [Matrix.one_mulVec, hXy, dotProduct_comm y x] at hle
    exact hle
  have hsq : 0 ≤ (x - y) ⬝ᵥ (x - y) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((x - y) i)
  have hexp : (x - y) ⬝ᵥ (x - y) = x ⬝ᵥ x - 2 * (x ⬝ᵥ y) + y ⬝ᵥ y := by
    simp only [dotProduct_sub, sub_dotProduct, dotProduct_comm y x]
    ring
  linarith

/-- Loewner inverse bound: if $X \succ 0$ and $X - I \succeq 0$, then $I - X^{-1} \succeq 0$. -/
theorem inv_posDef_le_one_of_one_le {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.PosDef) (hX1 : (X - 1).PosSemidef) :
    (1 - X⁻¹).PosSemidef := by
  have hXinv : X⁻¹.IsSymm := Matrix.isHermitian_iff_isSymm.mp hX.inv.isHermitian
  exact (posSemidef_sub_smul_one_iff_dotProduct hXinv Matrix.isSymm_one).mpr fun x ↦ by
    simpa only [Matrix.one_mulVec] using dotProduct_inv_mulVec_le_of_one_le hX hX1 x

end SpectralRayleigh

/-! ### 2. Schur complement and block congruence criteria -/

section SchurLMI

private lemma posDef_fromBlocks_diag {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℝ} {D : Matrix n n ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (Matrix.fromBlocks A (0 : Matrix m n ℝ) (0 : Matrix n m ℝ) D).PosDef := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · simp only [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hA.isHermitian.eq,
      hD.isHermitian.eq, Matrix.conjTranspose_zero]
  · rw [← Sum.elim_comp_inl_inr x, Matrix.fromBlocks_mulVec]
    simp only [Matrix.zero_mulVec, add_zero, zero_add, star_trivial, Matrix.dotProduct_block,
      Sum.elim_comp_inl, Sum.elim_comp_inr]
    have hnonnegA : 0 ≤ (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) := by
      simpa using hA.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
    have hnonnegD : 0 ≤ (x ∘ Sum.inr) ⬝ᵥ (D *ᵥ (x ∘ Sum.inr)) := by
      simpa using hD.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
    by_cases hl : x ∘ Sum.inl = 0
    · have hr : x ∘ Sum.inr ≠ 0 := by
        intro hr0
        apply hx
        ext (i | i)
        · exact congrFun hl i
        · exact congrFun hr0 i
      have hposD : 0 < (x ∘ Sum.inr) ⬝ᵥ (D *ᵥ (x ∘ Sum.inr)) := by
        simpa using hD.dotProduct_mulVec_pos hr
      linarith
    · have hposA : 0 < (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) := by
        simpa using hA.dotProduct_mulVec_pos hl
      linarith

/-- Schur complement scalar upper bound on a rank-one bordered positive-semidefinite block
matrix: if the block matrix with top-left positive-definite $X$, border $w$, and bottom-right
scalar $u_{\mathrm{sq}}$ is positive semidefinite, then $w \cdot (X^{-1} w) \le u_{\mathrm{sq}}$. -/
theorem dotProduct_inv_mulVec_le_of_posSemidef_fromBlocks {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} {w : n → ℝ} {uSq : ℝ}
    (hM : (Matrix.fromBlocks X (Matrix.replicateCol Unit w) (Matrix.replicateRow Unit w)
      (Matrix.of fun _ _ : Unit ↦ uSq)).PosSemidef)
    (hX : X.PosDef) : w ⬝ᵥ (X⁻¹ *ᵥ w) ≤ uSq := by
  let _ := hX.isUnit.invertible
  let B : Matrix n Unit ℝ := Matrix.replicateCol Unit w
  let D : Matrix Unit Unit ℝ := Matrix.of fun _ _ : Unit ↦ uSq
  have hB : Bᴴ = Matrix.replicateRow Unit w := by
    ext _ i
    simp [B]
  have hM' : (Matrix.fromBlocks X B Bᴴ D).PosSemidef := by
    simpa [B, D, hB] using hM
  have hschur : (D - Bᴴ * X⁻¹ * B).PosSemidef :=
    (Matrix.PosDef.fromBlocks₁₁ B D hX).mp hM'
  have hdiag := hschur.diag_nonneg (i := ())
  have hquad : (Bᴴ * X⁻¹ * B) () () = w ⬝ᵥ (X⁻¹ *ᵥ w) := by
    simp only [B, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.replicateCol_apply,
      star_trivial, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Finset.sum_mul, mul_assoc]
  simp only [Matrix.sub_apply, D, Matrix.of_apply, hquad, sub_nonneg] at hdiag
  exact hdiag

/-- Off-diagonal quadratic bound from a bordered positive-semidefinite block matrix: if the
block matrix with top-left positive-definite $X$, border $w$, and bottom-right scalar
$u_{\mathrm{sq}}$ is positive semidefinite, then
$(w \cdot v)^2 \le u_{\mathrm{sq}} (v \cdot (X v))$ for every vector $v$. -/
theorem posSemidef_fromBlocks_row_bound {n : Type*} [Fintype n]
    {X : Matrix n n ℝ} {w : n → ℝ} {uSq : ℝ}
    (hM : (Matrix.fromBlocks X (Matrix.replicateCol Unit w) (Matrix.replicateRow Unit w)
      (Matrix.of fun _ _ : Unit ↦ uSq)).PosSemidef)
    (hX : X.PosDef) (v : n → ℝ) :
    (w ⬝ᵥ v) ^ 2 ≤ uSq * (v ⬝ᵥ (X *ᵥ v)) := by
  classical
  let _ := hX.isUnit.invertible
  have hwX : w ⬝ᵥ (X⁻¹ *ᵥ w) ≤ uSq :=
    dotProduct_inv_mulVec_le_of_posSemidef_fromBlocks hM hX
  have hcs := hX.inv.star_dotProduct_mulVec_mul_le w (X *ᵥ v)
  have hcancel : X⁻¹ *ᵥ (X *ᵥ v) = v := by
    simp [Matrix.mulVec_mulVec]
  have hvX_nonneg : 0 ≤ v ⬝ᵥ (X *ᵥ v) := by
    simpa using hX.posSemidef.dotProduct_mulVec_nonneg v
  simp only [star_trivial, hcancel, dotProduct_comm (X *ᵥ v) v, ← sq] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right hwX hvX_nonneg)

/-- Absolute off-diagonal bound from a bordered positive-semidefinite block matrix when
$0 \le u_{\mathrm{sq}}$. -/
theorem abs_dotProduct_le_of_posSemidef_fromBlocks {n : Type*} [Fintype n]
    {X : Matrix n n ℝ} {w : n → ℝ} {uSq : ℝ}
    (hM : (Matrix.fromBlocks X (Matrix.replicateCol Unit w) (Matrix.replicateRow Unit w)
      (Matrix.of fun _ _ : Unit ↦ uSq)).PosSemidef)
    (hX : X.PosDef) (hu : 0 ≤ uSq) (v : n → ℝ) :
    |w ⬝ᵥ v| ≤ Real.sqrt uSq * Real.sqrt (v ⬝ᵥ (X *ᵥ v)) := by
  have hvX_nonneg : 0 ≤ v ⬝ᵥ (X *ᵥ v) := by
    simpa using hX.posSemidef.dotProduct_mulVec_nonneg v
  have hsq : |w ⬝ᵥ v| ^ 2 ≤ (Real.sqrt uSq * Real.sqrt (v ⬝ᵥ (X *ᵥ v))) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hvX_nonneg]
    exact posSemidef_fromBlocks_row_bound hM hX v
  exact (abs_le_of_sq_le_sq' hsq
    (mul_nonneg (Real.sqrt_nonneg uSq) (Real.sqrt_nonneg _))).2

/-- Inverse-block off-diagonal bound: if the block matrix with top-left $X^{-1}$ ($X \succ 0$),
border $w$, and bottom-right $u_{\mathrm{sq}}$ is positive semidefinite, then
$(w \cdot v)^2 \le u_{\mathrm{sq}} (v \cdot (X^{-1} v))$ for every vector $v$. -/
theorem posSemidef_fromBlocks_inv_row_bound {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} {w : n → ℝ} {uSq : ℝ}
    (hM : (Matrix.fromBlocks X⁻¹ (Matrix.replicateCol Unit w) (Matrix.replicateRow Unit w)
      (Matrix.of fun _ _ : Unit ↦ uSq)).PosSemidef)
    (hX : X.PosDef) (v : n → ℝ) :
    (w ⬝ᵥ v) ^ 2 ≤ uSq * (v ⬝ᵥ (X⁻¹ *ᵥ v)) :=
  posSemidef_fromBlocks_row_bound hM hX.inv v

/-- Absolute off-diagonal bound for an inverse-block bordered positive-semidefinite matrix when
$0 \le u_{\mathrm{sq}}$. -/
theorem abs_dotProduct_le_of_posSemidef_fromBlocks_inv {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} {w : n → ℝ} {uSq : ℝ}
    (hM : (Matrix.fromBlocks X⁻¹ (Matrix.replicateCol Unit w) (Matrix.replicateRow Unit w)
      (Matrix.of fun _ _ : Unit ↦ uSq)).PosSemidef)
    (hX : X.PosDef) (hu : 0 ≤ uSq) (v : n → ℝ) :
    |w ⬝ᵥ v| ≤ Real.sqrt uSq * Real.sqrt (v ⬝ᵥ (X⁻¹ *ᵥ v)) :=
  abs_dotProduct_le_of_posSemidef_fromBlocks hM hX.inv hu v

/-- Positive definiteness of a $2 \times 2$ symmetric block matrix from positive definiteness of
its bottom-right block $D$ and its Schur complement $A - B D^{-1} B^{\mathsf{T}}$. -/
theorem posDef_fromBlocks₂₂ {m n : Type*} [Finite m] [Fintype n] [DecidableEq n]
    {A : Matrix m m ℝ} {B : Matrix m n ℝ} {D : Matrix n n ℝ}
    (hD : D.PosDef) (hS : (A - B * D⁻¹ * Bᵀ).PosDef) :
    (Matrix.fromBlocks A B Bᵀ D).PosDef := by
  classical
  have := Fintype.ofFinite m
  let _ := hD.isUnit.invertible
  have hinv : ⅟D = D⁻¹ := invOf_eq_nonsing_inv D
  let U : Matrix (m ⊕ n) (m ⊕ n) ℝ := Matrix.fromBlocks 1 (B * D⁻¹) 0 1
  have hU_star : star U = Matrix.fromBlocks 1 0 (D⁻¹ * Bᵀ) 1 := by
    have hDinvSymm : D⁻¹ᵀ = D⁻¹ := Matrix.isHermitian_iff_isSymm.mp hD.inv.isHermitian
    dsimp only [U]
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.transpose_mul, hDinvSymm]
  have hdecomp :
      Matrix.fromBlocks A B Bᵀ D =
        U * Matrix.fromBlocks (A - B * D⁻¹ * Bᵀ) 0 0 D * star U := by
    rw [hU_star]
    simpa [U, hinv] using Matrix.fromBlocks_eq_of_invertible₂₂ A B Bᵀ D
  have hU_unit : IsUnit U := by
    rw [Matrix.isUnit_fromBlocks_zero₂₁]
    exact ⟨isUnit_one, isUnit_one⟩
  rw [hdecomp]
  exact (hU_unit.posDef_star_right_conjugate_iff).mpr (posDef_fromBlocks_diag hS hD)

/-- Converse Schur complement criterion: if a $2 \times 2$ symmetric block matrix
$\begin{bmatrix} A & B \\ B^{\mathsf{T}} & D \end{bmatrix}$ and $D$ are positive definite, then
the Schur complement $A - B D^{-1} B^{\mathsf{T}}$ is positive definite. -/
theorem posDef_schur_upperLeft_of_fromBlocks {m n : Type*} [Finite m] [Fintype n] [DecidableEq n]
    {A : Matrix m m ℝ} {B : Matrix m n ℝ} {D : Matrix n n ℝ}
    (hM : (Matrix.fromBlocks A B Bᵀ D).PosDef) (hD : D.PosDef) :
    (A - B * D⁻¹ * Bᵀ).PosDef := by
  have := Fintype.ofFinite m
  let _ := hD.isUnit.invertible
  have hHermA : A.IsHermitian := by
    have hM11 := congrArg Matrix.toBlocks₁₁ hM.isHermitian.eq
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.fromBlocks_transpose,
      Matrix.toBlocks_fromBlocks₁₁] at hM11
    exact Matrix.isHermitian_iff_isSymm.mpr hM11
  have hHermS : (A - B * D⁻¹ * Bᵀ).IsHermitian := by
    refine hHermA.sub ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hD.inv.isHermitian.eq, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose, Matrix.mul_assoc]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHermS fun v hv ↦ ?_
  let w : n → ℝ := -((D⁻¹ * Bᵀ) *ᵥ v)
  have hvw : v ⊕ᵥ w ≠ 0 := by
    intro h0
    apply hv
    ext i
    exact congrFun h0 (Sum.inl i)
  have hpos := hM.dotProduct_mulVec_pos hvw
  have hDw : Bᵀ *ᵥ v + D *ᵥ w = 0 := by
    simp [w, Matrix.mulVec_neg, Matrix.mulVec_mulVec]
  have hAv : A *ᵥ v + B *ᵥ w = (A - B * D⁻¹ * Bᵀ) *ᵥ v := by
    simp [w, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_assoc, sub_eq_add_neg,
      Matrix.add_mulVec, Matrix.neg_mulVec]
  rw [Matrix.fromBlocks_mulVec] at hpos
  simp only [star_trivial, Sum.elim_comp_inl, Sum.elim_comp_inr, hDw, hAv,
    Matrix.dotProduct_block, dotProduct_zero, add_zero] at hpos
  exact hpos

/-- Equivalence between positive definiteness of a $2 \times 2$ symmetric block matrix and its
upper-left Schur complement when the bottom-right block is positive definite. -/
theorem posDef_fromBlocks₂₂_iff {m n : Type*} [Finite m] [Fintype n] [DecidableEq n]
    {A : Matrix m m ℝ} {B : Matrix m n ℝ} {D : Matrix n n ℝ} (hD : D.PosDef) :
    (Matrix.fromBlocks A B Bᵀ D).PosDef ↔ (A - B * D⁻¹ * Bᵀ).PosDef :=
  ⟨fun hM ↦ posDef_schur_upperLeft_of_fromBlocks hM hD, fun hS ↦ posDef_fromBlocks₂₂ hD hS⟩

private lemma inv_fromBlocks_diag {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂]
    {D₁ : Matrix n₁ n₁ ℝ} {D₂ : Matrix n₂ n₂ ℝ} (hD₁ : D₁.PosDef) (hD₂ : D₂.PosDef) :
    (Matrix.fromBlocks D₁ (0 : Matrix n₁ n₂ ℝ) (0 : Matrix n₂ n₁ ℝ) D₂)⁻¹ =
      Matrix.fromBlocks D₁⁻¹ 0 0 D₂⁻¹ := by
  have hiff : IsUnit D₁ ↔ IsUnit D₂ := ⟨fun _ ↦ hD₂.isUnit, fun _ ↦ hD₁.isUnit⟩
  simpa using Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff D₁ 0 D₂ hiff

/-- Three-block Schur complement criterion: if a block matrix with upper-left $A$, column-stacked
off-diagonal $\begin{bmatrix} B_1 & B_2 \end{bmatrix}$, and block-diagonal positive-definite
$\mathrm{diag}(D_1, D_2)$ is positive definite, then
$A - B_1 D_1^{-1} B_1^{\mathsf{T}} - B_2 D_2^{-1} B_2^{\mathsf{T}} \succ 0$. -/
theorem posDef_schur_upperLeft_of_fromBlocks₃ {m n₁ n₂ : Type*}
    [Finite m] [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    {A : Matrix m m ℝ} {B₁ : Matrix m n₁ ℝ} {B₂ : Matrix m n₂ ℝ}
    {D₁ : Matrix n₁ n₁ ℝ} {D₂ : Matrix n₂ n₂ ℝ}
    (hM : (Matrix.fromBlocks A (Matrix.fromCols B₁ B₂) (Matrix.fromRows B₁ᵀ B₂ᵀ)
      (Matrix.fromBlocks D₁ 0 0 D₂)).PosDef)
    (hD₁ : D₁.PosDef) (hD₂ : D₂.PosDef) :
    (A - B₁ * D₁⁻¹ * B₁ᵀ - B₂ * D₂⁻¹ * B₂ᵀ).PosDef := by
  have := Fintype.ofFinite m
  have hD : (Matrix.fromBlocks D₁ (0 : Matrix n₁ n₂ ℝ) (0 : Matrix n₂ n₁ ℝ) D₂).PosDef :=
    posDef_fromBlocks_diag hD₁ hD₂
  have hM' :
      (Matrix.fromBlocks A (Matrix.fromCols B₁ B₂) (Matrix.fromCols B₁ B₂)ᵀ
        (Matrix.fromBlocks D₁ 0 0 D₂)).PosDef := by
    simpa only [Matrix.transpose_fromCols] using hM
  have hS := posDef_schur_upperLeft_of_fromBlocks hM' hD
  have hmul :
      Matrix.fromCols B₁ B₂ *
        (Matrix.fromBlocks D₁ (0 : Matrix n₁ n₂ ℝ) (0 : Matrix n₂ n₁ ℝ) D₂)⁻¹ *
        (Matrix.fromCols B₁ B₂)ᵀ =
        B₁ * D₁⁻¹ * B₁ᵀ + B₂ * D₂⁻¹ * B₂ᵀ := by
    rw [inv_fromBlocks_diag hD₁ hD₂, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromBlocks,
      Matrix.mul_zero, add_zero, Matrix.mul_zero, zero_add, Matrix.fromCols_mul_fromRows]
  rwa [hmul, ← sub_sub] at hS

/-- Converse three-block Schur complement criterion: if $D_1 \succ 0$, $D_2 \succ 0$, and
$A - B_1 D_1^{-1} B_1^{\mathsf{T}} - B_2 D_2^{-1} B_2^{\mathsf{T}} \succ 0$, then the $3 \times 3$
symmetric block matrix is positive definite. -/
theorem posDef_fromBlocks₃ {m n₁ n₂ : Type*}
    [Finite m] [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    {A : Matrix m m ℝ} {B₁ : Matrix m n₁ ℝ} {B₂ : Matrix m n₂ ℝ}
    {D₁ : Matrix n₁ n₁ ℝ} {D₂ : Matrix n₂ n₂ ℝ}
    (hD₁ : D₁.PosDef) (hD₂ : D₂.PosDef)
    (hS : (A - B₁ * D₁⁻¹ * B₁ᵀ - B₂ * D₂⁻¹ * B₂ᵀ).PosDef) :
    (Matrix.fromBlocks A (Matrix.fromCols B₁ B₂) (Matrix.fromRows B₁ᵀ B₂ᵀ)
      (Matrix.fromBlocks D₁ 0 0 D₂)).PosDef := by
  have := Fintype.ofFinite m
  have hD : (Matrix.fromBlocks D₁ (0 : Matrix n₁ n₂ ℝ) (0 : Matrix n₂ n₁ ℝ) D₂).PosDef :=
    posDef_fromBlocks_diag hD₁ hD₂
  have hmul :
      Matrix.fromCols B₁ B₂ *
        (Matrix.fromBlocks D₁ (0 : Matrix n₁ n₂ ℝ) (0 : Matrix n₂ n₁ ℝ) D₂)⁻¹ *
        (Matrix.fromCols B₁ B₂)ᵀ =
        B₁ * D₁⁻¹ * B₁ᵀ + B₂ * D₂⁻¹ * B₂ᵀ := by
    rw [inv_fromBlocks_diag hD₁ hD₂, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromBlocks,
      Matrix.mul_zero, add_zero, Matrix.mul_zero, zero_add, Matrix.fromCols_mul_fromRows]
  have hS' :
      (A - Matrix.fromCols B₁ B₂ *
        (Matrix.fromBlocks D₁ (0 : Matrix n₁ n₂ ℝ) (0 : Matrix n₂ n₁ ℝ) D₂)⁻¹ *
        (Matrix.fromCols B₁ B₂)ᵀ).PosDef := by
    rwa [hmul, ← sub_sub]
  simpa only [Matrix.transpose_fromCols] using posDef_fromBlocks₂₂ hD hS'

/-- Nested $2 \times 2$ block variant of the three-block Schur complement criterion. -/
theorem posDef_schur_upperLeft_of_nested_fromBlocks {m n₁ n₂ : Type*}
    [Finite m] [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    {A : Matrix m m ℝ} {B₁ : Matrix m n₁ ℝ} {B₂ : Matrix m n₂ ℝ}
    {D₁ : Matrix n₁ n₁ ℝ} {D₂ : Matrix n₂ n₂ ℝ}
    (hM : (Matrix.fromBlocks (Matrix.fromBlocks A B₁ B₁ᵀ D₁)
      (Matrix.fromRows B₂ (0 : Matrix n₁ n₂ ℝ))
      (Matrix.fromCols B₂ᵀ (0 : Matrix n₂ n₁ ℝ)) D₂).PosDef)
    (hD₁ : D₁.PosDef) (hD₂ : D₂.PosDef) :
    (A - B₁ * D₁⁻¹ * B₁ᵀ - B₂ * D₂⁻¹ * B₂ᵀ).PosDef := by
  have := Fintype.ofFinite m
  have hM' :
      (Matrix.fromBlocks (Matrix.fromBlocks A B₁ B₁ᵀ D₁)
        (Matrix.fromRows B₂ (0 : Matrix n₁ n₂ ℝ))
        (Matrix.fromRows B₂ (0 : Matrix n₁ n₂ ℝ))ᵀ D₂).PosDef := by
    simpa only [Matrix.transpose_fromRows, Matrix.transpose_zero] using hM
  have hS₂ := posDef_schur_upperLeft_of_fromBlocks hM' hD₂
  have hsub :
      Matrix.fromBlocks A B₁ B₁ᵀ D₁ -
        Matrix.fromRows B₂ (0 : Matrix n₁ n₂ ℝ) * D₂⁻¹ *
          (Matrix.fromRows B₂ (0 : Matrix n₁ n₂ ℝ))ᵀ =
        Matrix.fromBlocks (A - B₂ * D₂⁻¹ * B₂ᵀ) B₁ B₁ᵀ D₁ := by
    rw [Matrix.transpose_fromRows, Matrix.transpose_zero, Matrix.fromRows_mul,
      Matrix.fromRows_mul_fromCols]
    simp only [Matrix.zero_mul, Matrix.mul_zero, sub_eq_add_neg, Matrix.fromBlocks_neg,
      Matrix.fromBlocks_add, neg_zero, add_zero]
  rw [hsub] at hS₂
  have hS₁ := posDef_schur_upperLeft_of_fromBlocks hS₂ hD₁
  rwa [sub_right_comm] at hS₁

end SchurLMI

/-! ### 3. Unit-vector lifting and homogeneous quadratic Lyapunov calculus -/

section UnitVectorLyapunov

/-- Radial square-root inverse scaling $\|\sigma\|^{-1/2}$ (set to $0$ at $\sigma = 0$). -/
noncomputable def uvcScale {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if σ = 0 then 0 else (Real.sqrt ‖σ‖)⁻¹

/-- Definitional equality for the radial square-root inverse scaling. -/
theorem uvcScale_def {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) :
    uvcScale σ = if σ = 0 then 0 else (Real.sqrt ‖σ‖)⁻¹ :=
  rfl

/-- The radial square-root inverse scaling vanishes at the origin. -/
@[simp, grind =]
theorem uvcScale_zero {n : ℕ} : uvcScale (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [uvcScale]

/-- Evaluation of the radial square-root inverse scaling away from the origin. -/
@[simp, grind =]
theorem uvcScale_of_ne_zero {n : ℕ} {σ : EuclideanSpace ℝ (Fin n)} (hσ : σ ≠ 0) :
    uvcScale σ = (Real.sqrt ‖σ‖)⁻¹ :=
  ite_eq_right (fun h ↦ absurd h hσ)

/-- Unconditional formula $\mathrm{uvcScale}(\sigma) = \|\sigma\|^{-1/2}$ on all of Euclidean
space. -/
theorem uvcScale_eq_inv_sqrt {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) :
    uvcScale σ = (Real.sqrt ‖σ‖)⁻¹ := by
  by_cases hσ : σ = 0
  · subst hσ
    simp
  · exact uvcScale_of_ne_zero hσ

/-- The radial square-root inverse scaling is always nonnegative. -/
theorem uvcScale_nonneg {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) : 0 ≤ uvcScale σ := by
  rw [uvcScale_eq_inv_sqrt]
  exact inv_nonneg.mpr (Real.sqrt_nonneg _)

/-- The radial square-root inverse scaling is strictly positive away from the origin. -/
theorem uvcScale_pos {n : ℕ} {σ : EuclideanSpace ℝ (Fin n)} (hσ : σ ≠ 0) : 0 < uvcScale σ := by
  rw [uvcScale_of_ne_zero hσ]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (norm_pos_iff.mpr hσ))

/-- Square of the radial square-root inverse scaling equals $\|\sigma\|^{-1}$ away from the
origin. -/
theorem uvcScale_sq {n : ℕ} {σ : EuclideanSpace ℝ (Fin n)} (hσ : σ ≠ 0) :
    uvcScale σ ^ 2 = ‖σ‖⁻¹ := by
  rw [uvcScale_of_ne_zero hσ, inv_pow, Real.sq_sqrt (norm_nonneg σ)]

/-- Homogeneous unit-vector lift $\xi(\sigma) = \|\sigma\|^{-1/2} \sigma$. -/
noncomputable def uvcLift {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  uvcScale σ • σ

/-- Definitional equality for the homogeneous unit-vector lift. -/
theorem uvcLift_def {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) :
    uvcLift σ = uvcScale σ • σ :=
  rfl

/-- The homogeneous unit-vector lift vanishes at the origin. -/
@[simp, grind =]
theorem uvcLift_zero {n : ℕ} : uvcLift (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [uvcLift]

/-- Coordinate evaluation of the homogeneous unit-vector lift. -/
@[simp, grind =]
theorem uvcLift_apply {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    uvcLift σ i = uvcScale σ * σ i :=
  rfl

/-- Euclidean norm of the homogeneous unit-vector lift: $\|\xi(\sigma)\| = \sqrt{\|\sigma\|}$. -/
theorem norm_uvcLift {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) :
    ‖uvcLift σ‖ = Real.sqrt ‖σ‖ := by
  by_cases hσ : σ = 0
  · subst hσ
    simp
  · have hpos : 0 < ‖σ‖ := norm_pos_iff.mpr hσ
    rw [uvcLift_def, norm_smul, Real.norm_of_nonneg (uvcScale_nonneg σ), uvcScale_of_ne_zero hσ]
    calc
      (Real.sqrt ‖σ‖)⁻¹ * ‖σ‖
          = (Real.sqrt ‖σ‖)⁻¹ * (Real.sqrt ‖σ‖ * Real.sqrt ‖σ‖) := by
            rw [Real.mul_self_sqrt hpos.le]
      _ = Real.sqrt ‖σ‖ := by
            rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hpos), one_mul]

/-- Squared Euclidean norm of the homogeneous unit-vector lift:
$\|\xi(\sigma)\|^2 = \|\sigma\|$. -/
theorem norm_sq_uvcLift {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) :
    ‖uvcLift σ‖ ^ 2 = ‖σ‖ := by
  rw [norm_uvcLift, Real.sq_sqrt (norm_nonneg σ)]

/-- Rescaling the lifted state by the radial square-root inverse scaling recovers the unit
vector $\|\sigma\|^{-1} \sigma$ away from the origin. -/
theorem uvcScale_smul_uvcLift {n : ℕ} {σ : EuclideanSpace ℝ (Fin n)} (hσ : σ ≠ 0) :
    uvcScale σ • uvcLift σ = ‖σ‖⁻¹ • σ := by
  rw [uvcLift_def, smul_smul, ← sq, uvcScale_sq hσ]

/-- The homogeneous unit-vector lift vanishes if and only if $\sigma = 0$. -/
theorem uvcLift_eq_zero_iff {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) :
    uvcLift σ = 0 ↔ σ = 0 := by
  rw [← norm_eq_zero, norm_uvcLift, Real.sqrt_eq_zero (norm_nonneg σ), norm_eq_zero]

/-- The homogeneous unit-vector lift is continuous everywhere on Euclidean space. -/
theorem continuous_uvcLift {n : ℕ} : Continuous (uvcLift (n := n)) := by
  rw [continuous_iff_continuousAt]
  intro σ₀
  by_cases hσ₀ : σ₀ = 0
  · subst hσ₀
    rw [ContinuousAt, uvcLift_zero, tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_uvcLift]
    have hlim : ContinuousAt (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.sqrt ‖x‖) 0 :=
      continuous_norm.continuousAt.sqrt
    simpa using hlim.tendsto
  · have hev : (fun σ ↦ (Real.sqrt ‖σ‖)⁻¹ • σ) =ᶠ[𝓝 σ₀] uvcLift := by
      filter_upwards [isOpen_ne.mem_nhds hσ₀] with σ hσ
      rw [uvcLift_def, uvcScale_of_ne_zero hσ]
    refine ContinuousAt.congr ?_ hev
    have hsqrt_ne : Real.sqrt ‖σ₀‖ ≠ 0 := Real.sqrt_ne_zero'.mpr (norm_pos_iff.mpr hσ₀)
    exact ((continuous_norm.continuousAt.sqrt).inv₀ hsqrt_ne).smul continuousAt_id

/-- Rank-one orthogonal projection matrix
$(\|\sigma\|^{-1} \sigma)(\|\sigma\|^{-1} \sigma)^{\mathsf{T}}$ onto the line spanned by
$\sigma$. -/
noncomputable def uvcProj {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.vecMulVec (‖σ‖⁻¹ • σ.ofLp) (‖σ‖⁻¹ • σ.ofLp)

/-- Definitional equality for the rank-one unit-vector projection matrix. -/
theorem uvcProj_def {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) :
    uvcProj σ = Matrix.vecMulVec (‖σ‖⁻¹ • σ.ofLp) (‖σ‖⁻¹ • σ.ofLp) :=
  rfl

/-- The rank-one unit-vector projection matrix vanishes at the origin. -/
@[simp, grind =]
theorem uvcProj_zero {n : ℕ} : uvcProj (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  ext i j
  simp [uvcProj]

/-- Entrywise formula for the rank-one unit-vector projection matrix. -/
@[simp, grind =]
theorem uvcProj_apply {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    uvcProj σ i j = (‖σ‖⁻¹ * σ i) * (‖σ‖⁻¹ * σ j) :=
  rfl

/-- The rank-one unit-vector projection matrix is symmetric for every $\sigma$. -/
theorem uvcProj_isSymm {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) : (uvcProj σ).IsSymm := by
  ext i j
  simp [mul_comm]

/-- The rank-one unit-vector projection matrix is Hermitian for every $\sigma$. -/
theorem uvcProj_isHermitian {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) :
    (uvcProj σ).IsHermitian :=
  uvcProj_isSymm σ

private lemma norm_inv_smul_self {n : ℕ} {σ : EuclideanSpace ℝ (Fin n)} (hσ : σ ≠ 0) :
    ‖‖σ‖⁻¹ • σ‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hσ)]

/-- Action of the rank-one unit-vector projection as a Euclidean linear map on $v$:
$\mathrm{uvcProj}(\sigma) v = \langle \|\sigma\|^{-1} \sigma, v \rangle
(\|\sigma\|^{-1} \sigma)$. -/
theorem toEuclideanLin_uvcProj_apply {n : ℕ}
    (σ v : EuclideanSpace ℝ (Fin n)) :
    (uvcProj σ).toEuclideanLin v =
      (inner ℝ (‖σ‖⁻¹ • σ) v) • (‖σ‖⁻¹ • σ) := by
  ext i
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul,
    PiLp.inner_apply, Matrix.mulVec, dotProduct]
  simp only [uvcProj_apply, RCLike.inner_apply, conj_trivial, PiLp.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The rank-one unit-vector projection matrix is idempotent away from the origin. -/
theorem uvcProj_mul_self {n : ℕ} {σ : EuclideanSpace ℝ (Fin n)} (hσ : σ ≠ 0) :
    uvcProj σ * uvcProj σ = uvcProj σ := by
  have hu : ‖‖σ‖⁻¹ • σ‖ ^ 2 = 1 := by
    rw [norm_inv_smul_self hσ, one_pow]
  rw [EuclideanSpace.real_norm_sq_eq] at hu
  ext i k
  simp only [Matrix.mul_apply, uvcProj_apply]
  have hfac :
      (∑ j : Fin n, ((‖σ‖⁻¹ * σ i) * (‖σ‖⁻¹ * σ j)) * ((‖σ‖⁻¹ * σ j) * (‖σ‖⁻¹ * σ k))) =
        ((‖σ‖⁻¹ * σ i) * (‖σ‖⁻¹ * σ k)) * ∑ j : Fin n, (‖σ‖⁻¹ * σ j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hfac]
  have hsum1 : (∑ j : Fin n, (‖σ‖⁻¹ * σ j) ^ 2) = 1 := by
    simpa [PiLp.smul_apply, smul_eq_mul] using hu
  rw [hsum1, mul_one]

/-- Operator norm of the rank-one unit-vector projection as a continuous linear map on Euclidean
space is $1$ away from the origin. -/
theorem norm_toEuclideanLin_uvcProj {n : ℕ} {σ : EuclideanSpace ℝ (Fin n)} (hσ : σ ≠ 0) :
    ‖(uvcProj σ).toEuclideanLin.toContinuousLinearMap‖ = 1 := by
  let T := (uvcProj σ).toEuclideanLin.toContinuousLinearMap
  let u : EuclideanSpace ℝ (Fin n) := ‖σ‖⁻¹ • σ
  have hu : ‖u‖ = 1 := norm_inv_smul_self hσ
  have hT_apply : ∀ v, T v = (inner ℝ u v) • u := fun v ↦ by
    simpa [T, u] using toEuclideanLin_uvcProj_apply σ v
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound T zero_le_one fun v ↦ ?_
    rw [hT_apply v, norm_smul, Real.norm_eq_abs, hu, mul_one, one_mul]
    simpa [hu] using abs_real_inner_le_norm u v
  · have hTu : T u = u := by
      rw [hT_apply u, real_inner_self_eq_norm_sq, hu, one_pow, one_smul]
    have hle := ContinuousLinearMap.le_opNorm T u
    rwa [hTu, hu, mul_one] at hle

private lemma hasDerivAt_norm_of_ne_zero {n : ℕ} {σ : ℝ → EuclideanSpace ℝ (Fin n)}
    {σ' : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hσ : HasDerivAt σ σ' t) (hne : σ t ≠ 0) :
    HasDerivAt (fun s ↦ ‖σ s‖) (‖σ t‖⁻¹ * inner ℝ (σ t) σ') t := by
  have hsq : HasDerivAt (fun s ↦ ‖σ s‖ ^ 2) (2 * inner ℝ (σ t) σ') t :=
    hσ.norm_sq
  have hpos : 0 < ‖σ t‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hsqrt :
      HasDerivAt (fun s ↦ Real.sqrt (‖σ s‖ ^ 2))
        ((2 * inner ℝ (σ t) σ') / (2 * Real.sqrt (‖σ t‖ ^ 2))) t :=
    hsq.sqrt hpos.ne'
  have hcongr : (fun s ↦ Real.sqrt (‖σ s‖ ^ 2)) = fun s ↦ ‖σ s‖ := by
    ext s
    exact Real.sqrt_sq (norm_nonneg (σ s))
  rw [hcongr] at hsqrt
  refine hsqrt.congr_deriv ?_
  rw [Real.sqrt_sq (norm_nonneg (σ t))]
  ring

private lemma hasDerivAt_uvcScale {n : ℕ} {σ : ℝ → EuclideanSpace ℝ (Fin n)}
    {σ' : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hσ : HasDerivAt σ σ' t) (hne : σ t ≠ 0) :
    HasDerivAt (fun s ↦ uvcScale (σ s))
      (-(1 / 2 : ℝ) * uvcScale (σ t) * (‖σ t‖⁻¹ * ‖σ t‖⁻¹ * inner ℝ (σ t) σ')) t := by
  have hnorm := hasDerivAt_norm_of_ne_zero hσ hne
  have hpos : 0 < ‖σ t‖ := norm_pos_iff.mpr hne
  have hsqrt :
      HasDerivAt (fun s ↦ Real.sqrt ‖σ s‖)
        ((‖σ t‖⁻¹ * inner ℝ (σ t) σ') / (2 * Real.sqrt ‖σ t‖)) t :=
    hnorm.sqrt hpos.ne'
  have hsqrt_ne : Real.sqrt ‖σ t‖ ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have hinv := hsqrt.inv hsqrt_ne
  have hev : (fun s ↦ uvcScale (σ s)) =ᶠ[𝓝 t] fun s ↦ (Real.sqrt ‖σ s‖)⁻¹ := by
    filter_upwards [hσ.continuousAt.eventually_ne hne] with s hs
    exact uvcScale_of_ne_zero hs
  refine (hinv.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [uvcScale_of_ne_zero hne, Real.sq_sqrt hpos.le]
  ring

/-- Derivative of the lifted trajectory $s \mapsto \xi(\sigma(s))$ away from the origin:
$\frac{d}{ds}\xi(\sigma(t)) = \|\sigma(t)\|^{-1/2}
\bigl(\sigma'(t) - \tfrac{1}{2} \mathrm{uvcProj}(\sigma(t))\sigma'(t)\bigr)$. -/
theorem hasDerivAt_uvcLift {n : ℕ} {σ : ℝ → EuclideanSpace ℝ (Fin n)}
    {σ' : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hσ : HasDerivAt σ σ' t) (hne : σ t ≠ 0) :
    HasDerivAt (fun s ↦ uvcLift (σ s))
      (uvcScale (σ t) • (σ' - (1 / 2 : ℝ) • ((uvcProj (σ t)).toEuclideanLin σ'))) t := by
  have hscale := hasDerivAt_uvcScale hσ hne
  have hprod :
      HasDerivAt (fun s ↦ uvcScale (σ s) • σ s)
        (uvcScale (σ t) • σ' +
          (-(1 / 2 : ℝ) * uvcScale (σ t) * (‖σ t‖⁻¹ * ‖σ t‖⁻¹ * inner ℝ (σ t) σ')) • σ t) t :=
    hscale.smul hσ
  refine hprod.congr_deriv ?_
  rw [toEuclideanLin_uvcProj_apply (σ t) σ', real_inner_smul_left, smul_smul, smul_smul,
    smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 2
  ring

/-- Homogeneous unit-vector quadratic Lyapunov function
$V_P(\sigma) = (\sigma \cdot P \sigma) / \|\sigma\|$ for $\sigma \neq 0$, and $V_P(0) = 0$. -/
noncomputable def uvcLyapunov {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (σ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if σ = 0 then 0 else (σ.ofLp ⬝ᵥ (P *ᵥ σ.ofLp)) / ‖σ‖

/-- Definitional equality for the homogeneous unit-vector quadratic Lyapunov function. -/
theorem uvcLyapunov_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (σ : EuclideanSpace ℝ (Fin n)) :
    uvcLyapunov P σ = if σ = 0 then 0 else (σ.ofLp ⬝ᵥ (P *ᵥ σ.ofLp)) / ‖σ‖ :=
  rfl

/-- The homogeneous unit-vector quadratic Lyapunov function vanishes at the origin. -/
@[simp, grind =]
theorem uvcLyapunov_zero {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    uvcLyapunov P (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [uvcLyapunov]

/-- Evaluation of the homogeneous unit-vector quadratic Lyapunov function away from the
origin. -/
@[simp, grind =]
theorem uvcLyapunov_of_ne_zero {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    {σ : EuclideanSpace ℝ (Fin n)} (hσ : σ ≠ 0) :
    uvcLyapunov P σ = (σ.ofLp ⬝ᵥ (P *ᵥ σ.ofLp)) / ‖σ‖ :=
  ite_eq_right (fun h ↦ absurd h hσ)

/-- Quadratic lift identity: $V_P(\sigma) = \xi(\sigma) \cdot (P \xi(\sigma))$ for all
$\sigma \in \mathbb{R}^n$. -/
theorem uvcLyapunov_eq_quadratic {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (σ : EuclideanSpace ℝ (Fin n)) :
    uvcLyapunov P σ = (uvcLift σ).ofLp ⬝ᵥ (P *ᵥ (uvcLift σ).ofLp) := by
  by_cases hσ : σ = 0
  · subst hσ
    simp
  · rw [uvcLyapunov_of_ne_zero P hσ, uvcLift_def, WithLp.ofLp_smul, Matrix.mulVec_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
      uvcScale_sq hσ, inv_mul_eq_div]

/-- Lower bound $V_P(\sigma) \ge \lambda_{\min}(P) \|\sigma\|$ for positive-definite $P$. -/
theorem uvcLyapunov_ge_minEigenvalue_mul_norm {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (σ : EuclideanSpace ℝ (Fin n)) :
    posDefMinEigenvalue hP * ‖σ‖ ≤ uvcLyapunov P σ := by
  rw [uvcLyapunov_eq_quadratic]
  have hle := posDefMinEigenvalue_mul_dotProduct_le hP (uvcLift σ).ofLp
  have hdot : (uvcLift σ).ofLp ⬝ᵥ (uvcLift σ).ofLp = ‖σ‖ := by
    have hsq : (uvcLift σ).ofLp ⬝ᵥ (uvcLift σ).ofLp = ‖uvcLift σ‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [dotProduct, sq]
    rw [hsq, norm_sq_uvcLift]
  rwa [hdot] at hle

/-- Strict positivity $V_P(\sigma) > 0$ for $\sigma \neq 0$ when $P$ is positive definite. -/
theorem uvcLyapunov_pos_of_ne_zero {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {σ : EuclideanSpace ℝ (Fin n)} (hσ : σ ≠ 0) : 0 < uvcLyapunov P σ := by
  rw [uvcLyapunov_eq_quadratic]
  have hlift : (uvcLift σ).ofLp ≠ 0 := fun h ↦ hσ ((uvcLift_eq_zero_iff σ).mp (PiLp.ext fun i ↦
    congrFun h i))
  simpa using hP.dotProduct_mulVec_pos hlift

/-- Nonnegativity $0 \le V_P(\sigma)$ when $P$ is positive semidefinite. -/
theorem uvcLyapunov_nonneg {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    (σ : EuclideanSpace ℝ (Fin n)) : 0 ≤ uvcLyapunov P σ := by
  rw [uvcLyapunov_eq_quadratic]
  simpa using hP.dotProduct_mulVec_nonneg (uvcLift σ).ofLp

/-- Zero-level characterization $V_P(\sigma) = 0 \iff \sigma = 0$ for positive-definite $P$. -/
theorem uvcLyapunov_eq_zero_iff {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (σ : EuclideanSpace ℝ (Fin n)) : uvcLyapunov P σ = 0 ↔ σ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ uvcLyapunov_zero P⟩
  by_contra hne
  exact (uvcLyapunov_pos_of_ne_zero hP hne).ne' h

private lemma inner_toEuclideanLin_eq_dotProduct {n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x (P.toEuclideanLin y) = x.ofLp ⬝ᵥ (P *ᵥ y.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
    WithLp.ofLp_toLp, dotProduct_comm]

/-- Continuity of the homogeneous unit-vector quadratic Lyapunov function everywhere on
Euclidean space. -/
theorem continuous_uvcLyapunov {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (uvcLyapunov P) := by
  have hquad :
      uvcLyapunov P = fun σ ↦
        inner ℝ (uvcLift σ) (P.toEuclideanLin.toContinuousLinearMap (uvcLift σ)) := by
    ext σ
    rw [uvcLyapunov_eq_quadratic]
    exact (inner_toEuclideanLin_eq_dotProduct P (uvcLift σ) (uvcLift σ)).symm
  rw [hquad]
  exact continuous_uvcLift.inner
    (P.toEuclideanLin.toContinuousLinearMap.continuous.comp continuous_uvcLift)

/-- Derivative of $s \mapsto V_P(\sigma(s))$ along a differentiable curve $\sigma$ away from
the origin when $P$ is symmetric. -/
theorem hasDerivAt_uvcLyapunov {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    {σ : ℝ → EuclideanSpace ℝ (Fin n)} {σ' : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hσ : HasDerivAt σ σ' t) (hne : σ t ≠ 0) :
    HasDerivAt (fun s ↦ uvcLyapunov P (σ s))
      (2 * ((uvcLift (σ t)).ofLp ⬝ᵥ
        (P *ᵥ (uvcScale (σ t) •
          (σ' - (1 / 2 : ℝ) • ((uvcProj (σ t)).toEuclideanLin σ'))).ofLp))) t := by
  let T := P.toEuclideanLin.toContinuousLinearMap
  let z' : EuclideanSpace ℝ (Fin n) :=
    uvcScale (σ t) • (σ' - (1 / 2 : ℝ) • ((uvcProj (σ t)).toEuclideanLin σ'))
  have hz : HasDerivAt (fun s ↦ uvcLift (σ s)) z' t := hasDerivAt_uvcLift hσ hne
  have hTz : HasDerivAt (fun s ↦ T (uvcLift (σ s))) (T z') t :=
    T.hasFDerivAt.comp_hasDerivAt t hz
  have hinner := hz.inner ℝ hTz
  have hfn : (fun s ↦ inner ℝ (uvcLift (σ s)) (T (uvcLift (σ s)))) =
      fun s ↦ uvcLyapunov P (σ s) := by
    ext s
    rw [uvcLyapunov_eq_quadratic]
    exact inner_toEuclideanLin_eq_dotProduct P (uvcLift (σ s)) (uvcLift (σ s))
  rw [hfn] at hinner
  refine hinner.congr_deriv ?_
  have hsymm : inner ℝ z' (T (uvcLift (σ t))) = inner ℝ (uvcLift (σ t)) (T z') := by
    change inner ℝ z' (P.toEuclideanLin (uvcLift (σ t))) =
      inner ℝ (uvcLift (σ t)) (P.toEuclideanLin z')
    rw [inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct,
      dotProduct_mulVec, ← Matrix.mulVec_transpose, hP.eq, dotProduct_comm]
  rw [hsymm, ← two_mul]
  congr 1
  exact inner_toEuclideanLin_eq_dotProduct P (uvcLift (σ t)) z'

private lemma uvcLyapunov_sub_le_of_ne_zero_on_Ioo {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
    {σ : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ} (hab : a ≤ b)
    (hV_cont : ContinuousOn (fun s ↦ uvcLyapunov P (σ s)) (Set.Icc a b))
    (hV_dec : ∀ s ∈ Set.Ioo a b,
      ∃ dV ≤ -c, HasDerivAt (fun r ↦ uvcLyapunov P (σ r)) dV s) :
    uvcLyapunov P (σ b) ≤ uvcLyapunov P (σ a) - c * (b - a) := by
  classical
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  let V' : ℝ → ℝ := fun s ↦
    if hs : s ∈ Set.Ioo a b then (hV_dec s hs).choose else 0
  have hderiv : ∀ s ∈ Set.Ioo a b, HasDerivAt (fun r ↦ uvcLyapunov P (σ r)) (V' s) s := by
    intro s hs
    simpa only [V', hs, ↓reduceDIte] using (hV_dec s hs).choose_spec.2
  obtain ⟨ξ, hξ, hslope⟩ :=
    exists_hasDerivAt_eq_slope (fun s ↦ uvcLyapunov P (σ s)) V' hlt hV_cont hderiv
  have hle : V' ξ ≤ -c := by
    simpa only [V', hξ, ↓reduceDIte] using (hV_dec ξ hξ).choose_spec.1
  rw [hslope, div_le_iff₀ (sub_pos.mpr hlt)] at hle
  linarith

private lemma uvcLyapunov_le_one_of_sublevel {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} (hc : 0 < c)
    {σ : ℝ → EuclideanSpace ℝ (Fin n)} (hσ_cont : ContinuousOn σ (Set.Ici 0))
    (hσ0 : uvcLyapunov P (σ 0) ≤ 1)
    (hdec : ∀ t ≥ 0, σ t ≠ 0 → uvcLyapunov P (σ t) ≤ 1 →
      ∃ dV ≤ -c, HasDerivAt (fun s ↦ uvcLyapunov P (σ s)) dV t) :
    ∀ t ≥ 0, uvcLyapunov P (σ t) ≤ 1 := by
  intro t ht
  by_contra hgt
  push Not at hgt
  have ht_pos : 0 < t := lt_of_le_of_ne ht fun h ↦ by linarith [h ▸ hσ0]
  have hV_cont : ContinuousOn (fun s ↦ uvcLyapunov P (σ s)) (Set.Icc 0 t) :=
    (continuous_uvcLyapunov P).comp_continuousOn (hσ_cont.mono Set.Icc_subset_Ici_self)
  let C : Set ℝ := {s ∈ Set.Icc 0 t | uvcLyapunov P (σ s) ≤ 1}
  have hC_closed : IsClosed C :=
    hV_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hC_ne : C.Nonempty := ⟨0, ⟨le_rfl, ht⟩, hσ0⟩
  have hC_bdd : BddAbove C := ⟨t, fun _ hs ↦ hs.1.2⟩
  let tStar := sSup C
  have htStar_mem : tStar ∈ C := hC_closed.csSup_mem hC_ne hC_bdd
  have htStar_lt : tStar < t :=
    lt_of_le_of_ne htStar_mem.1.2 fun h ↦ by linarith [h ▸ htStar_mem.2]
  have hgt_after : ∀ s ∈ Set.Ioo tStar t, 1 < uvcLyapunov P (σ s) := fun s hs ↦ by
    by_contra hle
    push Not at hle
    exact not_le_of_gt hs.1 (le_csSup hC_bdd ⟨⟨htStar_mem.1.1.trans hs.1.le, hs.2.le⟩, hle⟩)
  have hge_one : 1 ≤ uvcLyapunov P (σ tStar) := by
    have hcwa : ContinuousWithinAt (fun s ↦ uvcLyapunov P (σ s)) (Set.Ioo tStar t) tStar :=
      (hV_cont tStar htStar_mem.1).mono fun _ hs ↦ ⟨htStar_mem.1.1.trans hs.1.le, hs.2.le⟩
    have hne : (𝓝[Set.Ioo tStar t] tStar).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsGT htStar_lt]
      infer_instance
    exact ge_of_tendsto hcwa
      (eventually_nhdsWithin_of_forall fun s hs ↦ (hgt_after s hs).le)
  have htStar_eq_one : uvcLyapunov P (σ tStar) = 1 := le_antisymm htStar_mem.2 hge_one
  have hne_zero : σ tStar ≠ 0 := fun h ↦ by
    rw [h, uvcLyapunov_zero] at htStar_eq_one
    norm_num at htStar_eq_one
  obtain ⟨dV, hdV_le, hdV⟩ := hdec tStar htStar_mem.1.1 hne_zero htStar_mem.2
  have hdV_neg : dV < 0 := lt_of_le_of_lt hdV_le (neg_neg_of_pos hc)
  have hslope :
      Tendsto (slope (fun s ↦ uvcLyapunov P (σ s)) tStar) (𝓝[>] tStar) (𝓝 dV) :=
    (hasDerivAt_iff_tendsto_slope.mp hdV).mono_left
      (nhdsWithin_mono tStar fun (_ : ℝ) (hs : _ ∈ Set.Ioi tStar) ↦ ne_of_gt hs)
  have hev_neg : ∀ᶠ s in 𝓝[>] tStar, slope (fun r ↦ uvcLyapunov P (σ r)) tStar s < 0 :=
    hslope (Iio_mem_nhds hdV_neg)
  obtain ⟨s, hs_neg, hs_Ioo⟩ := (hev_neg.and (Ioo_mem_nhdsGT htStar_lt)).exists
  rw [slope_def_field] at hs_neg
  have hs_sub_neg : uvcLyapunov P (σ s) - uvcLyapunov P (σ tStar) < 0 :=
    (div_neg_iff.mp hs_neg).elim
      (fun h ↦ (not_lt_of_gt (sub_pos.mpr hs_Ioo.1) h.2).elim)
      (fun h ↦ h.1)
  linarith [hgt_after s hs_Ioo]

/-- Finite-time reaching theorem on the unit sublevel set $\Omega = \{x \mid V_P(x) \le 1\}$:
if $P \succ 0$, $c > 0$, $\sigma$ is continuous on $[0, \infty)$ with $\sigma(0) \in \Omega$, and
along $\sigma$ away from $0$ inside $\Omega$ the derivative of $V_P \circ \sigma$ is at most $-c$,
then $\Omega$ is forward invariant, $V_P \circ \sigma$ is antitone on $[0, \infty)$, and there
exists $T \in [0, V_P(\sigma(0)) / c]$ such that $\sigma(t) = 0$ for all $t \ge T$. -/
theorem exists_eq_zero_of_uvcLyapunov_deriv_le {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) {c : ℝ} (hc : 0 < c)
    {σ : ℝ → EuclideanSpace ℝ (Fin n)} (hσ_cont : ContinuousOn σ (Set.Ici 0))
    (hσ0 : σ 0 ∈ {x : EuclideanSpace ℝ (Fin n) | uvcLyapunov P x ≤ 1})
    (hdec : ∀ t ≥ 0, σ t ≠ 0 →
      σ t ∈ {x : EuclideanSpace ℝ (Fin n) | uvcLyapunov P x ≤ 1} →
      ∃ dV ≤ -c, HasDerivAt (fun s ↦ uvcLyapunov P (σ s)) dV t) :
    (∀ t ≥ 0, σ t ∈ {x : EuclideanSpace ℝ (Fin n) | uvcLyapunov P x ≤ 1}) ∧
      AntitoneOn (fun t ↦ uvcLyapunov P (σ t)) (Set.Ici 0) ∧
      ∃ T ∈ Set.Icc 0 (uvcLyapunov P (σ 0) / c), ∀ t ≥ T, σ t = 0 := by
  have hΩ : ∀ t ≥ 0, uvcLyapunov P (σ t) ≤ 1 :=
    uvcLyapunov_le_one_of_sublevel hc hσ_cont hσ0 hdec
  have hdec_all : ∀ t ≥ 0, σ t ≠ 0 →
      ∃ dV ≤ -c, HasDerivAt (fun s ↦ uvcLyapunov P (σ s)) dV t :=
    fun t ht hne ↦ hdec t ht hne (hΩ t ht)
  have hseg : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → (∀ s ∈ Set.Ioo a b, σ s ≠ 0) →
      uvcLyapunov P (σ b) ≤ uvcLyapunov P (σ a) - c * (b - a) := by
    intro a b ha hab hne
    have hV_cont : ContinuousOn (fun s ↦ uvcLyapunov P (σ s)) (Set.Icc a b) :=
      (continuous_uvcLyapunov P).comp_continuousOn
        (hσ_cont.mono fun s hs ↦ ha.trans hs.1)
    exact uvcLyapunov_sub_le_of_ne_zero_on_Ioo hab hV_cont fun s hs ↦
      hdec_all s (ha.trans hs.1.le) (hne s hs)
  have hstay_zero : ∀ {t₀ t₁ : ℝ}, 0 ≤ t₀ → t₀ ≤ t₁ → σ t₀ = 0 → σ t₁ = 0 := by
    intro t₀ t₁ ht₀ ht₀₁ hzero
    by_contra hne₁
    have hlt : t₀ < t₁ := lt_of_le_of_ne ht₀₁ fun h ↦ hne₁ (h ▸ hzero)
    have hV_cont : ContinuousOn (fun s ↦ uvcLyapunov P (σ s)) (Set.Icc t₀ t₁) :=
      (continuous_uvcLyapunov P).comp_continuousOn
        (hσ_cont.mono fun s hs ↦ ht₀.trans hs.1)
    let Z : Set ℝ := {s ∈ Set.Icc t₀ t₁ | uvcLyapunov P (σ s) = 0}
    have hZ_closed : IsClosed Z :=
      hV_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hZ_ne : Z.Nonempty := ⟨t₀, ⟨le_rfl, ht₀₁⟩, by simp [hzero]⟩
    have hZ_bdd : BddAbove Z := ⟨t₁, fun _ hs ↦ hs.1.2⟩
    let sStar := sSup Z
    have hsStar_mem : sStar ∈ Z := hZ_closed.csSup_mem hZ_ne hZ_bdd
    have hpos₁ : 0 < uvcLyapunov P (σ t₁) := uvcLyapunov_pos_of_ne_zero hP hne₁
    have hsStar_lt : sStar < t₁ := lt_of_le_of_ne hsStar_mem.1.2 fun h ↦ by
      rw [h] at hsStar_mem
      linarith [hsStar_mem.2]
    have hne_after : ∀ s ∈ Set.Ioo sStar t₁, σ s ≠ 0 := fun s hs hzero_s ↦
      not_le_of_gt hs.1 (le_csSup hZ_bdd ⟨⟨hsStar_mem.1.1.trans hs.1.le, hs.2.le⟩,
        by simp [hzero_s]⟩)
    have hle := hseg (ht₀.trans hsStar_mem.1.1) hsStar_lt.le hne_after
    rw [hsStar_mem.2] at hle
    have hc_pos : 0 < c * (t₁ - sStar) := mul_pos hc (sub_pos.mpr hsStar_lt)
    linarith
  have hanti : AntitoneOn (fun t ↦ uvcLyapunov P (σ t)) (Set.Ici 0) := by
    intro a ha b hb hab
    by_cases hex : ∃ s ∈ Set.Icc a b, σ s = 0
    · obtain ⟨s, hs, hzero_s⟩ := hex
      have hb0 : σ b = 0 := hstay_zero (ha.trans hs.1) hs.2 hzero_s
      dsimp only
      rw [hb0, uvcLyapunov_zero]
      exact uvcLyapunov_nonneg hP.posSemidef (σ a)
    · push Not at hex
      have hle := hseg ha hab fun s hs ↦ hex s ⟨hs.1.le, hs.2.le⟩
      have hnonneg : 0 ≤ c * (b - a) := mul_nonneg hc.le (sub_nonneg.mpr hab)
      linarith
  refine ⟨hΩ, hanti, uvcLyapunov P (σ 0) / c, ⟨div_nonneg (uvcLyapunov_nonneg hP.posSemidef _)
    hc.le, le_rfl⟩, fun t ht ↦ ?_⟩
  by_contra hne
  have ht_nonneg : 0 ≤ t :=
    (div_nonneg (uvcLyapunov_nonneg hP.posSemidef _) hc.le).trans ht
  have hne_all : ∀ s ∈ Set.Ioo 0 t, σ s ≠ 0 := fun s hs hzero_s ↦
    hne (hstay_zero hs.1.le hs.2.le hzero_s)
  have hle := hseg le_rfl ht_nonneg hne_all
  have hct : uvcLyapunov P (σ 0) ≤ c * t := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp ht
  have hpos_t : 0 < uvcLyapunov P (σ t) := uvcLyapunov_pos_of_ne_zero hP hne
  linarith

end UnitVectorLyapunov

/-! ### 4. Active finite-time reaching and LMI witnesses -/

section Witnesses

/-- Active $2$-dimensional positive-definite benchmark witness for unit-vector finite-time
reaching: $P = I_2$ and radial linear decay $\sigma(t) = \max(0, 1 - t) e_1$ reach $0$ at
$T = 1 = V_P(\sigma(0)) / 1$. -/
theorem unitVector_radialDecay_witness :
    let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    let σ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      max (0 : ℝ) (1 - t) • EuclideanSpace.basisFun (Fin 2) ℝ 0
    (∀ t ≥ 0, σ t ∈ {x : EuclideanSpace ℝ (Fin 2) | uvcLyapunov P x ≤ 1}) ∧
      AntitoneOn (fun t ↦ uvcLyapunov P (σ t)) (Set.Ici 0) ∧
      ∃ T ∈ Set.Icc 0 (uvcLyapunov P (σ 0) / 1), ∀ t ≥ T, σ t = 0 := by
  intro P σ
  have hP : P.PosDef := Matrix.PosDef.one
  have hσ_cont : ContinuousOn σ (Set.Ici 0) :=
    ((continuous_const.max (continuous_const.sub continuous_id)).smul
      continuous_const).continuousOn
  have hσ0_norm : ‖σ 0‖ = 1 := by
    simp [σ]
  have hσ0 : σ 0 ∈ {x : EuclideanSpace ℝ (Fin 2) | uvcLyapunov P x ≤ 1} := by
    have hne0 : σ 0 ≠ 0 := by
      rw [← norm_pos_iff, hσ0_norm]
      exact zero_lt_one
    rw [Set.mem_ofPred_eq, uvcLyapunov_of_ne_zero P hne0]
    have hdot : (σ 0).ofLp ⬝ᵥ (P *ᵥ (σ 0).ofLp) = 1 := by
      simp [P, σ, dotProduct]
    rw [hdot, hσ0_norm, div_one]
  refine exists_eq_zero_of_uvcLyapunov_deriv_le hP zero_lt_one hσ_cont hσ0
    fun t _ hne _ ↦ ?_
  have hpos_coef : 0 < max (0 : ℝ) (1 - t) := by
    by_contra hle
    push Not at hle
    have hzero_coef : max (0 : ℝ) (1 - t) = 0 := le_antisymm hle (le_max_left _ _)
    exact hne (by simp [σ, hzero_coef])
  have hlt1 : t < 1 := by
    rcases lt_max_iff.mp hpos_coef with h | h
    · exact absurd h (lt_irrefl 0)
    · linarith
  have hev : (fun s ↦ uvcLyapunov P (σ s)) =ᶠ[𝓝 t] fun s ↦ 1 - s := by
    filter_upwards [Iio_mem_nhds hlt1] with s hs
    have hs_pos : 0 < 1 - s := sub_pos.mpr hs
    have hmax : max (0 : ℝ) (1 - s) = 1 - s := max_eq_right hs_pos.le
    have hnorm_s : ‖σ s‖ = 1 - s := by
      simp [σ, hmax, norm_smul, Real.norm_of_nonneg hs_pos.le]
    have hσs_ne : σ s ≠ 0 := by
      rw [← norm_pos_iff, hnorm_s]
      exact hs_pos
    rw [uvcLyapunov_of_ne_zero P hσs_ne]
    have hdot_s : (σ s).ofLp ⬝ᵥ (P *ᵥ (σ s).ofLp) = (1 - s) ^ 2 := by
      simp [P, σ, hmax, dotProduct, sq]
    rw [hdot_s, hnorm_s, sq, mul_div_cancel_right₀ _ hs_pos.ne']
  have hderiv : HasDerivAt (fun s ↦ uvcLyapunov P (σ s)) (-1) t := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    exact ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by norm_num)
  exact ⟨-1, le_rfl, hderiv⟩

/-- Active $2 \times 2$ plus $1 \times 1$ block Schur-complement witness: with $A = 2 I_2$,
off-diagonal coupling $B = e_1$, and $D = I_1$, the block matrix is positive definite with
strictly positive minimum eigenvalue. -/
theorem schurLMI_posDef_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun _ ↦ 2
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let D : Matrix (Fin 1) (Fin 1) ℝ := 1
    (Matrix.fromBlocks A B Bᵀ D).PosDef := by
  intro A B D
  have hD : D.PosDef := Matrix.PosDef.one
  have hschur_eq :
      A - B * D⁻¹ * Bᵀ = Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 1 else 2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, D, Matrix.mul_apply]
    norm_num
  have hS : (A - B * D⁻¹ * Bᵀ).PosDef := by
    rw [hschur_eq]
    refine Matrix.PosDef.diagonal fun i ↦ ?_
    fin_cases i <;> norm_num
  exact posDef_fromBlocks₂₂ hD hS

end Witnesses

end Dynamics
