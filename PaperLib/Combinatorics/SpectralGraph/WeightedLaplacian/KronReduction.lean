/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.WeightedLaplacian.AlgebraicConnectivity
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.RangeWoodburyPinv
public import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import PaperLib.LinearAlgebra.Matrix.AlbertSchur
import TauCeti.LinearAlgebra.Matrix.SchurComplement

/-!
# Kron Reduction for Weighted Graph Laplacians

Schur-complement (Kron) reduction of block matrices and weighted undirected graph Laplacians,
kernel and symmetry preservation, positive semidefiniteness via Schur complements, block
linear-system reduction, Sherman–Morrison rank-one perturbation formulas for interior and
boundary updates, and Moore–Penrose pseudoinverse projection identities for connected weighted
graphs.

## Main declarations

- **Block Kron reduction (`PaperLib.Matrix`)**: `PaperLib.Matrix.kronReducedLaplacian`,
  `PaperLib.Matrix.kronReducedLaplacian_def`, `PaperLib.Matrix.kronReducedLaplacian_apply`,
  `PaperLib.Matrix.kronReducedVector`, `PaperLib.Matrix.kronReducedVector_def`,
  `PaperLib.Matrix.kronReducedVector_apply`, `PaperLib.Matrix.kronReducedLaplacian_mulVec_one`,
  `PaperLib.Matrix.vecMul_one_kronReducedLaplacian`,
  `PaperLib.Matrix.IsSymm.kronReducedLaplacian`,
  `PaperLib.Matrix.PosSemidef.kronReducedLaplacian`,
  `PaperLib.Matrix.kronReduced_mulVec_eq_iff`.
- **Rank-one perturbation identities (`PaperLib.Matrix`)**:
  `PaperLib.Matrix.kronReducedLaplacian_sub_vecMulVec_rankOne_interior`,
  `PaperLib.Matrix.kronReducedVector_sub_rankOne_interior`,
  `PaperLib.Matrix.kronReducedLaplacian_add_vecMulVec_rankOne_boundary`,
  `PaperLib.Matrix.kronReducedVector_add_rankOne_boundary`.
- **Weighted graph Kron reduction (`PaperLib.SimpleGraph.WeightedGraph`)**:
  `PaperLib.SimpleGraph.WeightedGraph.posDef_submatrix_laplacian_inr`,
  `PaperLib.SimpleGraph.WeightedGraph.isUnit_submatrix_laplacian_inr`,
  `PaperLib.SimpleGraph.WeightedGraph.kronReducedLaplacian`,
  `PaperLib.SimpleGraph.WeightedGraph.kronReducedLaplacian_def`,
  `PaperLib.SimpleGraph.WeightedGraph.isSymm_kronReducedLaplacian`,
  `PaperLib.SimpleGraph.WeightedGraph.kronReducedLaplacian_mulVec_one`,
  `PaperLib.SimpleGraph.WeightedGraph.vecMul_one_kronReducedLaplacian`,
  `PaperLib.SimpleGraph.WeightedGraph.posSemidef_kronReducedLaplacian`,
  `PaperLib.SimpleGraph.WeightedGraph.kronReducedLaplacian_quad_eq_zero_iff_const`,
  `PaperLib.SimpleGraph.WeightedGraph.kronReducedLaplacian_mulVec_eq_zero_iff_const`,
  `PaperLib.SimpleGraph.WeightedGraph.kronReducedLaplacian_mul_pinv`.
-/

public section

open scoped Matrix

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Schur-Complement Kron Reduction and Algebraic Invariants -/

section Defs

variable {I_g I_c R : Type*} [Fintype I_c] [DecidableEq I_c] [CommRing R]

/-- The Kron-reduced matrix (Schur complement) `L_gg - L_gc * L_cc⁻¹ * L_cg` obtained by
eliminating the interior index block `I_c`. -/
noncomputable def kronReducedLaplacian
    (L_gg : Matrix I_g I_g R) (L_gc : Matrix I_g I_c R)
    (L_cg : Matrix I_c I_g R) (L_cc : Matrix I_c I_c R) : Matrix I_g I_g R :=
  L_gg - L_gc * L_cc⁻¹ * L_cg

/-- Definitional unfolding of `PaperLib.Matrix.kronReducedLaplacian`. -/
theorem kronReducedLaplacian_def
    (L_gg : Matrix I_g I_g R) (L_gc : Matrix I_g I_c R)
    (L_cg : Matrix I_c I_g R) (L_cc : Matrix I_c I_c R) :
    kronReducedLaplacian L_gg L_gc L_cg L_cc = L_gg - L_gc * L_cc⁻¹ * L_cg := by
  unfold kronReducedLaplacian; rfl

/-- Entrywise evaluation of `PaperLib.Matrix.kronReducedLaplacian`. -/
@[simp, grind =] theorem kronReducedLaplacian_apply
    (L_gg : Matrix I_g I_g R) (L_gc : Matrix I_g I_c R)
    (L_cg : Matrix I_c I_g R) (L_cc : Matrix I_c I_c R) (i j : I_g) :
    kronReducedLaplacian L_gg L_gc L_cg L_cc i j = L_gg i j - (L_gc * L_cc⁻¹ * L_cg) i j := by
  unfold kronReducedLaplacian; rfl

/-- The Kron-reduced right-hand-side vector `ω_g - L_gc *ᵥ (L_cc⁻¹ *ᵥ ω_c)` obtained by
eliminating the interior coordinates `I_c`. -/
noncomputable def kronReducedVector
    (L_gc : Matrix I_g I_c R) (L_cc : Matrix I_c I_c R)
    (ω_g : I_g → R) (ω_c : I_c → R) : I_g → R :=
  ω_g - L_gc *ᵥ (L_cc⁻¹ *ᵥ ω_c)

/-- Definitional unfolding of `PaperLib.Matrix.kronReducedVector`. -/
theorem kronReducedVector_def
    (L_gc : Matrix I_g I_c R) (L_cc : Matrix I_c I_c R)
    (ω_g : I_g → R) (ω_c : I_c → R) :
    kronReducedVector L_gc L_cc ω_g ω_c = ω_g - L_gc *ᵥ (L_cc⁻¹ *ᵥ ω_c) := by
  unfold kronReducedVector; rfl

/-- Coordinatewise evaluation of `PaperLib.Matrix.kronReducedVector`. -/
@[simp, grind =] theorem kronReducedVector_apply
    (L_gc : Matrix I_g I_c R) (L_cc : Matrix I_c I_c R)
    (ω_g : I_g → R) (ω_c : I_c → R) (i : I_g) :
    kronReducedVector L_gc L_cc ω_g ω_c i = ω_g i - (L_gc *ᵥ (L_cc⁻¹ *ᵥ ω_c)) i := by
  unfold kronReducedVector; rfl

end Defs

section Algebraic

variable {I_g I_c R : Type*} [Fintype I_c] [DecidableEq I_c] [CommRing R]

private lemma inv_mulVec_of_isUnit {A : Matrix I_c I_c R} (hA : IsUnit A) (x : I_c → R) :
    A⁻¹ *ᵥ (A *ᵥ x) = x := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]

private lemma mulVec_inv_of_isUnit {A : Matrix I_c I_c R} (hA : IsUnit A) (x : I_c → R) :
    A *ᵥ (A⁻¹ *ᵥ x) = x := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]

private lemma transpose_kronReducedLaplacian
    (L_gg : Matrix I_g I_g R) (L_gc : Matrix I_g I_c R)
    (L_cg : Matrix I_c I_g R) (L_cc : Matrix I_c I_c R) :
    (kronReducedLaplacian L_gg L_gc L_cg L_cc)ᵀ =
      kronReducedLaplacian L_ggᵀ L_cgᵀ L_gcᵀ L_ccᵀ := by
  simp only [kronReducedLaplacian_def, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv, Matrix.mul_assoc]

/-- If the all-ones vector lies in the right kernel of a block matrix with invertible `(2,2)`
block `L_cc`, then the all-ones vector lies in the right kernel of its Kron reduction. -/
theorem kronReducedLaplacian_mulVec_one [Fintype I_g]
    {L_gg : Matrix I_g I_g R} {L_gc : Matrix I_g I_c R}
    {L_cg : Matrix I_c I_g R} {L_cc : Matrix I_c I_c R}
    (hone : (Matrix.fromBlocks L_gg L_gc L_cg L_cc) *ᵥ (1 : I_g ⊕ I_c → R) = 0)
    (hcc : IsUnit L_cc) :
    kronReducedLaplacian L_gg L_gc L_cg L_cc *ᵥ (1 : I_g → R) = 0 := by
  have h1 : (1 : I_g ⊕ I_c → R) = Sum.elim (1 : I_g → R) (1 : I_c → R) := by
    ext i; cases i <;> rfl
  rw [h1, Matrix.fromBlocks_mulVec] at hone
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr] at hone
  have htop : L_gg *ᵥ (1 : I_g → R) + L_gc *ᵥ (1 : I_c → R) = 0 :=
    funext fun i ↦ congrFun hone (Sum.inl i)
  have hbot : L_cg *ᵥ (1 : I_g → R) + L_cc *ᵥ (1 : I_c → R) = 0 :=
    funext fun i ↦ congrFun hone (Sum.inr i)
  have hcc1 : L_cc *ᵥ (1 : I_c → R) = -(L_cg *ᵥ (1 : I_g → R)) := eq_neg_of_add_eq_zero_right hbot
  have hinv1 : (1 : I_c → R) = -(L_cc⁻¹ *ᵥ (L_cg *ᵥ (1 : I_g → R))) := by
    calc (1 : I_c → R) = L_cc⁻¹ *ᵥ (L_cc *ᵥ (1 : I_c → R)) := (inv_mulVec_of_isUnit hcc 1).symm
      _ = L_cc⁻¹ *ᵥ (-(L_cg *ᵥ (1 : I_g → R))) := by rw [hcc1]
      _ = -(L_cc⁻¹ *ᵥ (L_cg *ᵥ (1 : I_g → R))) := Matrix.mulVec_neg _ _
  rw [kronReducedLaplacian_def, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  calc L_gg *ᵥ (1 : I_g → R) - L_gc *ᵥ (L_cc⁻¹ *ᵥ (L_cg *ᵥ (1 : I_g → R)))
      = L_gg *ᵥ (1 : I_g → R) + L_gc *ᵥ (-(L_cc⁻¹ *ᵥ (L_cg *ᵥ (1 : I_g → R)))) := by
          rw [Matrix.mulVec_neg, sub_eq_add_neg]
    _ = L_gg *ᵥ (1 : I_g → R) + L_gc *ᵥ (1 : I_c → R) := by rw [← hinv1]
    _ = 0 := htop

/-- If the all-ones vector lies in the left kernel of a block matrix with invertible `(2,2)`
block `L_cc`, then the all-ones vector lies in the left kernel of its Kron reduction. -/
theorem vecMul_one_kronReducedLaplacian [Fintype I_g]
    {L_gg : Matrix I_g I_g R} {L_gc : Matrix I_g I_c R}
    {L_cg : Matrix I_c I_g R} {L_cc : Matrix I_c I_c R}
    (hone : (1 : I_g ⊕ I_c → R) ᵥ* (Matrix.fromBlocks L_gg L_gc L_cg L_cc) = 0)
    (hcc : IsUnit L_cc) :
    (1 : I_g → R) ᵥ* kronReducedLaplacian L_gg L_gc L_cg L_cc = 0 := by
  have honeT : (Matrix.fromBlocks L_ggᵀ L_cgᵀ L_gcᵀ L_ccᵀ) *ᵥ (1 : I_g ⊕ I_c → R) = 0 := by
    rw [← Matrix.fromBlocks_transpose, Matrix.mulVec_transpose, hone, Pi.zero_def]
  have hccT : IsUnit L_ccᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det L_cc).mp hcc
  have hres := kronReducedLaplacian_mulVec_one honeT hccT
  rw [← transpose_kronReducedLaplacian, Matrix.mulVec_transpose] at hres
  ext i
  exact congrFun hres i

/-- Symmetry of the diagonal blocks together with `L_gcᵀ = L_cg` implies symmetry of the
Kron-reduced matrix. -/
theorem IsSymm.kronReducedLaplacian
    {L_gg : Matrix I_g I_g R} {L_gc : Matrix I_g I_c R}
    {L_cg : Matrix I_c I_g R} {L_cc : Matrix I_c I_c R}
    (hgg : L_gg.IsSymm) (hcc : L_cc.IsSymm) (hgc : L_gcᵀ = L_cg) :
    (kronReducedLaplacian L_gg L_gc L_cg L_cc).IsSymm := by
  rw [Matrix.IsSymm, transpose_kronReducedLaplacian, hgg.eq, hcc.eq, hgc,
    ← hgc, Matrix.transpose_transpose]

/-- Block linear-system reduction: when `L_cc` is invertible, solving the block system
`fromBlocks L_gg L_gc L_cg L_cc *ᵥ Sum.elim x_g x_c = Sum.elim ω_g ω_c` is equivalent to solving
the Kron-reduced system `kronReducedLaplacian L_gg L_gc L_cg L_cc *ᵥ x_g =
kronReducedVector L_gc L_cc ω_g ω_c` together with back-substitution
`x_c = L_cc⁻¹ *ᵥ (ω_c - L_cg *ᵥ x_g)`. -/
theorem kronReduced_mulVec_eq_iff [Fintype I_g]
    {L_gg : Matrix I_g I_g R} {L_gc : Matrix I_g I_c R}
    {L_cg : Matrix I_c I_g R} {L_cc : Matrix I_c I_c R}
    (hcc : IsUnit L_cc) (x_g : I_g → R) (x_c : I_c → R) (ω_g : I_g → R) (ω_c : I_c → R) :
    (Matrix.fromBlocks L_gg L_gc L_cg L_cc) *ᵥ Sum.elim x_g x_c = Sum.elim ω_g ω_c ↔
      kronReducedLaplacian L_gg L_gc L_cg L_cc *ᵥ x_g = kronReducedVector L_gc L_cc ω_g ω_c ∧
        x_c = L_cc⁻¹ *ᵥ (ω_c - L_cg *ᵥ x_g) := by
  rw [Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hsplit : Sum.elim (L_gg *ᵥ x_g + L_gc *ᵥ x_c) (L_cg *ᵥ x_g + L_cc *ᵥ x_c) =
      Sum.elim ω_g ω_c ↔
      L_gg *ᵥ x_g + L_gc *ᵥ x_c = ω_g ∧ L_cg *ᵥ x_g + L_cc *ᵥ x_c = ω_c := by
    constructor
    · intro h
      exact ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun i ↦ congrFun h (Sum.inr i)⟩
    · rintro ⟨h1, h2⟩
      ext i
      cases i with
      | inl a => exact congrFun h1 a
      | inr b => exact congrFun h2 b
  rw [hsplit]
  have hbot_iff : L_cg *ᵥ x_g + L_cc *ᵥ x_c = ω_c ↔ x_c = L_cc⁻¹ *ᵥ (ω_c - L_cg *ᵥ x_g) := by
    constructor
    · intro h
      have h' : L_cc *ᵥ x_c = ω_c - L_cg *ᵥ x_g := eq_sub_of_add_eq' h
      calc x_c = L_cc⁻¹ *ᵥ (L_cc *ᵥ x_c) := (inv_mulVec_of_isUnit hcc x_c).symm
        _ = L_cc⁻¹ *ᵥ (ω_c - L_cg *ᵥ x_g) := by rw [h']
    · intro h
      rw [h, mulVec_inv_of_isUnit hcc, add_sub_cancel]
  constructor
  · rintro ⟨htop, hbot⟩
    have hxc := hbot_iff.mp hbot
    refine ⟨?_, hxc⟩
    rw [kronReducedLaplacian_def, kronReducedVector_def, Matrix.sub_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hsub : L_gc *ᵥ x_c = L_gc *ᵥ (L_cc⁻¹ *ᵥ ω_c) - L_gc *ᵥ (L_cc⁻¹ *ᵥ (L_cg *ᵥ x_g)) := by
      rw [hxc, Matrix.mulVec_sub, Matrix.mulVec_sub]
    calc L_gg *ᵥ x_g - L_gc *ᵥ (L_cc⁻¹ *ᵥ (L_cg *ᵥ x_g))
        = (L_gg *ᵥ x_g + L_gc *ᵥ x_c) - L_gc *ᵥ (L_cc⁻¹ *ᵥ ω_c) := by rw [hsub]; abel
      _ = ω_g - L_gc *ᵥ (L_cc⁻¹ *ᵥ ω_c) := by rw [htop]
  · rintro ⟨hred, hxc⟩
    refine ⟨?_, hbot_iff.mpr hxc⟩
    rw [kronReducedLaplacian_def, kronReducedVector_def, Matrix.sub_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hred
    have hsub : L_gc *ᵥ x_c = L_gc *ᵥ (L_cc⁻¹ *ᵥ ω_c) - L_gc *ᵥ (L_cc⁻¹ *ᵥ (L_cg *ᵥ x_g)) := by
      rw [hxc, Matrix.mulVec_sub, Matrix.mulVec_sub]
    calc L_gg *ᵥ x_g + L_gc *ᵥ x_c
        = (L_gg *ᵥ x_g - L_gc *ᵥ (L_cc⁻¹ *ᵥ (L_cg *ᵥ x_g))) + L_gc *ᵥ (L_cc⁻¹ *ᵥ ω_c) := by
            rw [hsub]; abel
      _ = (ω_g - L_gc *ᵥ (L_cc⁻¹ *ᵥ ω_c)) + L_gc *ᵥ (L_cc⁻¹ *ᵥ ω_c) := by rw [hred]
      _ = ω_g := sub_add_cancel _ _

end Algebraic

/-- Over `ℝ`, if a symmetric block matrix `fromBlocks L_gg L_gc L_gcᵀ L_cc` is positive
semidefinite and its `(2,2)` block `L_cc` is positive definite, then its Kron reduction is
positive semidefinite. -/
theorem PosSemidef.kronReducedLaplacian
    {I_g I_c : Type*} [Fintype I_c] [DecidableEq I_c]
    {L_gg : Matrix I_g I_g ℝ} {L_gc : Matrix I_g I_c ℝ} {L_cc : Matrix I_c I_c ℝ}
    (hpsd : (Matrix.fromBlocks L_gg L_gc L_gcᵀ L_cc).PosSemidef) (hcc : L_cc.PosDef) :
    (kronReducedLaplacian L_gg L_gc L_gcᵀ L_cc).PosSemidef := by
  have hpsd' : (Matrix.fromBlocks L_gg L_gc L_gcᴴ L_cc).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hpsd
  have hschur := (Matrix.PosSemidef.fromBlocks_iff_of_posDef₂₂ L_gg L_gc hcc).mp hpsd'
  simpa only [kronReducedLaplacian_def, Matrix.conjTranspose_eq_transpose_of_trivial] using hschur

/-! ### 2. Rank-One Edge Perturbation Identities under Kron Reduction -/

section RankOne

variable {I_g I_c R : Type*} [Fintype I_c] [DecidableEq I_c] [Field R]

private lemma smul_vecMulVec_left {m n : Type*} (c : R) (u : m → R) (v : n → R) :
    c • Matrix.vecMulVec u v = Matrix.vecMulVec (c • u) v := by
  ext i j; simp [Matrix.vecMulVec, mul_assoc]

private lemma vecMulVec_mul_matrix {m n p : Type*} [Fintype n]
    (a : m → R) (b : n → R) (M : Matrix n p R) :
    Matrix.vecMulVec a b * M = Matrix.vecMulVec a (b ᵥ* M) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec, Matrix.of_apply, Matrix.vecMul, dotProduct]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma matrix_mul_vecMulVec {m n p : Type*} [Fintype n]
    (M : Matrix m n R) (a : n → R) (b : p → R) :
    M * Matrix.vecMulVec a b = Matrix.vecMulVec (M *ᵥ a) b := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec, Matrix.of_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma inv_add_smul_vecMulVec_symm
    {L_cc : Matrix I_c I_c R} (hcc_symm : L_cc.IsSymm) (hcc_unit : IsUnit L_cc)
    (u_c : I_c → R) (ξ : R) (hden : 1 + ξ * (u_c ⬝ᵥ (L_cc⁻¹ *ᵥ u_c)) ≠ 0) :
    let w := L_cc⁻¹ *ᵥ u_c
    let β := ξ / (1 + ξ * (u_c ⬝ᵥ w))
    (L_cc + ξ • Matrix.vecMulVec u_c u_c)⁻¹ = L_cc⁻¹ - β • Matrix.vecMulVec w w := by
  intro w β
  have h1 : 1 + u_c ⬝ᵥ (L_cc⁻¹ *ᵥ (ξ • u_c)) = 1 + ξ * (u_c ⬝ᵥ w) := by
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  have hd : IsUnit (1 + u_c ⬝ᵥ (L_cc⁻¹ *ᵥ (ξ • u_c))) := by
    rw [h1]; exact IsUnit.mk0 _ hden
  have hsm := Matrix.inv_add_vecMulVec L_cc hcc_unit (ξ • u_c) u_c hd
  rw [← smul_vecMulVec_left] at hsm
  have hinvT : (L_cc⁻¹)ᵀ = L_cc⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hcc_symm.eq]
  have hvecMul : u_c ᵥ* L_cc⁻¹ = w := by
    rw [← Matrix.mulVec_transpose, hinvT]
  rw [hsm, h1, Ring.inverse_eq_inv', Matrix.mulVec_smul, ← smul_vecMulVec_left, hvecMul,
    smul_smul, inv_mul_eq_div]

/-- **Boundary rank-one perturbation of a Kron-reduced Laplacian**: adding
`ξ • vecMulVec (Sum.elim u_g (-u_c)) (Sum.elim u_g (-u_c))` to a symmetric block matrix with
invertible `(2,2)` block `L_cc` updates its Kron reduction by `+ β • vecMulVec v_tilde v_tilde`,
where `β = ξ / (1 + ξ * (u_c ⬝ᵥ (L_cc⁻¹ *ᵥ u_c)))` and
`v_tilde = u_g + L_gc *ᵥ (L_cc⁻¹ *ᵥ u_c)`. -/
theorem kronReducedLaplacian_add_vecMulVec_rankOne_boundary
    {L_gg : Matrix I_g I_g R} {L_gc : Matrix I_g I_c R} {L_cc : Matrix I_c I_c R}
    (hcc_symm : L_cc.IsSymm) (hcc_unit : IsUnit L_cc)
    (u_g : I_g → R) (u_c : I_c → R) (ξ : R)
    (hden : 1 + ξ * (u_c ⬝ᵥ (L_cc⁻¹ *ᵥ u_c)) ≠ 0) :
    let β := ξ / (1 + ξ * (u_c ⬝ᵥ (L_cc⁻¹ *ᵥ u_c)))
    let v_tilde := u_g + L_gc *ᵥ (L_cc⁻¹ *ᵥ u_c)
    kronReducedLaplacian
        (L_gg + ξ • Matrix.vecMulVec u_g u_g)
        (L_gc - ξ • Matrix.vecMulVec u_g u_c)
        (L_gcᵀ - ξ • Matrix.vecMulVec u_c u_g)
        (L_cc + ξ • Matrix.vecMulVec u_c u_c) =
      kronReducedLaplacian L_gg L_gc L_gcᵀ L_cc + β • Matrix.vecMulVec v_tilde v_tilde := by
  intro β v_tilde
  set w : I_c → R := L_cc⁻¹ *ᵥ u_c
  set α : R := u_c ⬝ᵥ w
  have hα_symm : w ⬝ᵥ u_c = α := dotProduct_comm w u_c
  have hβ_rel : ξ - ξ * β * α = β := by
    have hd : 1 + ξ * α ≠ 0 := hden
    change ξ - ξ * (ξ / (1 + ξ * α)) * α = ξ / (1 + ξ * α)
    field_simp [hd]
    ring
  have hinv := inv_add_smul_vecMulVec_symm hcc_symm hcc_unit u_c ξ hden
  change (L_cc + ξ • Matrix.vecMulVec u_c u_c)⁻¹ = L_cc⁻¹ - β • Matrix.vecMulVec w w at hinv
  have hinvT : (L_cc⁻¹)ᵀ = L_cc⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hcc_symm.eq]
  have hw_LgcT : w ᵥ* L_gcᵀ = L_gc *ᵥ w := by
    rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  have hw_ug : w ᵥ* Matrix.vecMulVec u_c u_g = α • u_g := by
    ext j
    simp only [Matrix.vecMul, Matrix.vecMulVec, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      dotProduct]
    have hsum : (∑ i, w i * (u_c i * u_g j)) = (∑ i, w i * u_c i) * u_g j := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsum]
    exact congrArg (· * u_g j) hα_symm
  have hstep1 :
      (L_cc + ξ • Matrix.vecMulVec u_c u_c)⁻¹ * (L_gcᵀ - ξ • Matrix.vecMulVec u_c u_g) =
        L_cc⁻¹ * L_gcᵀ - β • Matrix.vecMulVec w v_tilde := by
    rw [hinv]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
      matrix_mul_vecMulVec L_cc⁻¹ u_c u_g, vecMulVec_mul_matrix w w L_gcᵀ,
      vecMulVec_mul_matrix w w (Matrix.vecMulVec u_c u_g), hw_LgcT, hw_ug]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec, Matrix.of_apply,
      v_tilde, Pi.add_apply, Pi.smul_apply, smul_eq_mul, α, w]
    linear_combination -((L_cc⁻¹ *ᵥ u_c) i * u_g j) * hβ_rel
  have huc_LccLgcT : u_c ᵥ* (L_cc⁻¹ * L_gcᵀ) = L_gc *ᵥ w := by
    have huw : u_c ᵥ* L_cc⁻¹ = w := by
      rw [← Matrix.mulVec_transpose, hinvT]
    rw [← Matrix.vecMul_vecMul, huw, hw_LgcT]
  have huc_wvtilde : u_c ᵥ* Matrix.vecMulVec w v_tilde = α • v_tilde := by
    ext j
    simp only [Matrix.vecMul, Matrix.vecMulVec, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      dotProduct, α, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hstep2 :
      (L_gc - ξ • Matrix.vecMulVec u_g u_c) *
          ((L_cc + ξ • Matrix.vecMulVec u_c u_c)⁻¹ * (L_gcᵀ - ξ • Matrix.vecMulVec u_c u_g)) =
        L_gc * L_cc⁻¹ * L_gcᵀ - β • Matrix.vecMulVec v_tilde v_tilde +
          ξ • Matrix.vecMulVec u_g u_g := by
    rw [hstep1]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
      matrix_mul_vecMulVec L_gc w v_tilde, vecMulVec_mul_matrix u_g u_c (L_cc⁻¹ * L_gcᵀ),
      vecMulVec_mul_matrix u_g u_c (Matrix.vecMulVec w v_tilde), huc_LccLgcT, huc_wvtilde,
      Matrix.mul_assoc]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec,
      Matrix.of_apply, v_tilde, Pi.add_apply, Pi.smul_apply, smul_eq_mul, α, w]
    linear_combination -(u_g i * (u_g j + (L_gc *ᵥ (L_cc⁻¹ *ᵥ u_c)) j)) * hβ_rel
  rw [kronReducedLaplacian_def, kronReducedLaplacian_def]
  simp only [Matrix.mul_assoc] at hstep2 ⊢
  rw [hstep2]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Boundary rank-one perturbation of a Kron-reduced vector**: under the boundary rank-one
perturbation of `fromBlocks L_gg L_gc L_gcᵀ L_cc`, the Kron-reduced right-hand side vector
updates by `+ (β * (u_c ⬝ᵥ (L_cc⁻¹ *ᵥ ω_c))) • v_tilde`. -/
theorem kronReducedVector_add_rankOne_boundary
    {L_gc : Matrix I_g I_c R} {L_cc : Matrix I_c I_c R}
    (hcc_symm : L_cc.IsSymm) (hcc_unit : IsUnit L_cc)
    (u_g : I_g → R) (u_c : I_c → R) (ξ : R)
    (hden : 1 + ξ * (u_c ⬝ᵥ (L_cc⁻¹ *ᵥ u_c)) ≠ 0)
    (ω_g : I_g → R) (ω_c : I_c → R) :
    let β := ξ / (1 + ξ * (u_c ⬝ᵥ (L_cc⁻¹ *ᵥ u_c)))
    let v_tilde := u_g + L_gc *ᵥ (L_cc⁻¹ *ᵥ u_c)
    kronReducedVector
        (L_gc - ξ • Matrix.vecMulVec u_g u_c)
        (L_cc + ξ • Matrix.vecMulVec u_c u_c) ω_g ω_c =
      kronReducedVector L_gc L_cc ω_g ω_c + (β * (u_c ⬝ᵥ (L_cc⁻¹ *ᵥ ω_c))) • v_tilde := by
  intro β v_tilde
  set w : I_c → R := L_cc⁻¹ *ᵥ u_c
  set α : R := u_c ⬝ᵥ w
  set γ : R := u_c ⬝ᵥ (L_cc⁻¹ *ᵥ ω_c)
  have hinvT : (L_cc⁻¹)ᵀ = L_cc⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hcc_symm.eq]
  have hw_dot : w ⬝ᵥ ω_c = γ := by
    calc w ⬝ᵥ ω_c = (L_cc⁻¹ *ᵥ u_c) ⬝ᵥ ω_c := rfl
      _ = u_c ⬝ᵥ ((L_cc⁻¹)ᵀ *ᵥ ω_c) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      _ = u_c ⬝ᵥ (L_cc⁻¹ *ᵥ ω_c) := by rw [hinvT]
  have hβ_rel : ξ - ξ * β * α = β := by
    have hd : 1 + ξ * α ≠ 0 := hden
    change ξ - ξ * (ξ / (1 + ξ * α)) * α = ξ / (1 + ξ * α)
    field_simp [hd]
    ring
  have hinv := inv_add_smul_vecMulVec_symm hcc_symm hcc_unit u_c ξ hden
  change (L_cc + ξ • Matrix.vecMulVec u_c u_c)⁻¹ = L_cc⁻¹ - β • Matrix.vecMulVec w w at hinv
  have hstep1 :
      (L_cc + ξ • Matrix.vecMulVec u_c u_c)⁻¹ *ᵥ ω_c = L_cc⁻¹ *ᵥ ω_c - (β * γ) • w := by
    rw [hinv, Matrix.sub_mulVec, Matrix.smul_mulVec]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, Matrix.vecMulVec_mulVec, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, hw_dot, smul_eq_mul]
    ring
  have hstep2 :
      (L_gc - ξ • Matrix.vecMulVec u_g u_c) *ᵥ ((L_cc + ξ • Matrix.vecMulVec u_c u_c)⁻¹ *ᵥ ω_c) =
        L_gc *ᵥ (L_cc⁻¹ *ᵥ ω_c) - (β * γ) • v_tilde := by
    rw [hstep1, Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.smul_mulVec, Matrix.mulVec_smul]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, Matrix.vecMulVec_mulVec, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, v_tilde, Pi.add_apply, smul_eq_mul, dotProduct_sub, dotProduct_smul, γ]
    linear_combination -((u_c ⬝ᵥ (L_cc⁻¹ *ᵥ ω_c)) * u_g i) * hβ_rel
  rw [kronReducedVector_def, kronReducedVector_def, hstep2]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, γ]
  ring

/-- **Interior rank-one perturbation of a Kron-reduced Laplacian**: adding
`ξ • vecMulVec u_c u_c` to the interior `(2,2)` block `L_cc` updates the Kron-reduced matrix by
`+ β • vecMulVec v v`, where `β = ξ / (1 + ξ * (u_c ⬝ᵥ (L_cc⁻¹ *ᵥ u_c)))` and
`v = L_gc *ᵥ (L_cc⁻¹ *ᵥ u_c)`. The `_sub_` naming convention reflects the minus sign in the Schur
complement `L_gg - L_gc * L_cc⁻¹ * L_cg`, where Sherman–Morrison subtracts from `L_cc⁻¹` to
produce an additive update. -/
theorem kronReducedLaplacian_sub_vecMulVec_rankOne_interior
    {L_gg : Matrix I_g I_g R} {L_gc : Matrix I_g I_c R} {L_cc : Matrix I_c I_c R}
    (hcc_symm : L_cc.IsSymm) (hcc_unit : IsUnit L_cc)
    (u_c : I_c → R) (ξ : R)
    (hden : 1 + ξ * (u_c ⬝ᵥ (L_cc⁻¹ *ᵥ u_c)) ≠ 0) :
    let β := ξ / (1 + ξ * (u_c ⬝ᵥ (L_cc⁻¹ *ᵥ u_c)))
    let v := L_gc *ᵥ (L_cc⁻¹ *ᵥ u_c)
    kronReducedLaplacian L_gg L_gc L_gcᵀ (L_cc + ξ • Matrix.vecMulVec u_c u_c) =
      kronReducedLaplacian L_gg L_gc L_gcᵀ L_cc + β • Matrix.vecMulVec v v := by
  have h := kronReducedLaplacian_add_vecMulVec_rankOne_boundary
    (L_gg := L_gg) (L_gc := L_gc) hcc_symm hcc_unit (0 : I_g → R) u_c ξ hden
  have hz1 : Matrix.vecMulVec (0 : I_g → R) (0 : I_g → R) = 0 := by ext; simp [Matrix.vecMulVec]
  have hz2 : Matrix.vecMulVec (0 : I_g → R) u_c = 0 := by ext; simp [Matrix.vecMulVec]
  have hz3 : Matrix.vecMulVec u_c (0 : I_g → R) = 0 := by ext; simp [Matrix.vecMulVec]
  simpa only [hz1, hz2, hz3, smul_zero, add_zero, sub_zero, zero_add] using h

/-- **Interior rank-one perturbation of a Kron-reduced vector**: adding `ξ • vecMulVec u_c u_c`
to `L_cc` updates the Kron-reduced vector by `+ (β * (u_c ⬝ᵥ (L_cc⁻¹ *ᵥ ω_c))) • v`. The `_sub_`
naming convention reflects the minus sign in `ω_g - L_gc *ᵥ (L_cc⁻¹ *ᵥ ω_c)`, where
Sherman–Morrison subtracts from `L_cc⁻¹` to produce an additive update. -/
theorem kronReducedVector_sub_rankOne_interior
    {L_gc : Matrix I_g I_c R} {L_cc : Matrix I_c I_c R}
    (hcc_symm : L_cc.IsSymm) (hcc_unit : IsUnit L_cc)
    (u_c : I_c → R) (ξ : R)
    (hden : 1 + ξ * (u_c ⬝ᵥ (L_cc⁻¹ *ᵥ u_c)) ≠ 0)
    (ω_g : I_g → R) (ω_c : I_c → R) :
    let β := ξ / (1 + ξ * (u_c ⬝ᵥ (L_cc⁻¹ *ᵥ u_c)))
    let v := L_gc *ᵥ (L_cc⁻¹ *ᵥ u_c)
    kronReducedVector L_gc (L_cc + ξ • Matrix.vecMulVec u_c u_c) ω_g ω_c =
      kronReducedVector L_gc L_cc ω_g ω_c + (β * (u_c ⬝ᵥ (L_cc⁻¹ *ᵥ ω_c))) • v := by
  have h := kronReducedVector_add_rankOne_boundary
    (L_gc := L_gc) hcc_symm hcc_unit (0 : I_g → R) u_c ξ hden ω_g ω_c
  have hz2 : Matrix.vecMulVec (0 : I_g → R) u_c = 0 := by ext; simp [Matrix.vecMulVec]
  simpa only [hz2, smul_zero, sub_zero, zero_add] using h

end RankOne

end PaperLib.Matrix

/-! ### 3. Kron Reduction of Weighted Undirected Graph Laplacians -/

namespace PaperLib.SimpleGraph.WeightedGraph

open _root_.SimpleGraph
open PaperLib.Matrix

section Kron

variable {I_g I_c : Type*} [Fintype I_g] [Fintype I_c]

private lemma laplacian_eq_fromBlocks (X : WeightedGraph (I_g ⊕ I_c)) :
    X.laplacian =
      Matrix.fromBlocks
        (X.laplacian.submatrix Sum.inl Sum.inl)
        (X.laplacian.submatrix Sum.inl Sum.inr)
        (X.laplacian.submatrix Sum.inr Sum.inl)
        (X.laplacian.submatrix Sum.inr Sum.inr) := by
  ext i j
  cases i <;> cases j <;> rfl

private lemma submatrix_inr_inl_eq_transpose (X : WeightedGraph (I_g ⊕ I_c)) :
    X.laplacian.submatrix Sum.inr Sum.inl = (X.laplacian.submatrix Sum.inl Sum.inr)ᵀ := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.transpose_apply]
  exact congrFun (congrFun X.isSymm_laplacian.eq (Sum.inl j)) (Sum.inr i)

private lemma dotProduct_submatrix_inr_eq_elim_zero
    (X : WeightedGraph (I_g ⊕ I_c)) (x_c : I_c → ℝ) :
    x_c ⬝ᵥ ((X.laplacian.submatrix Sum.inr Sum.inr) *ᵥ x_c) =
      (Sum.elim 0 x_c) ⬝ᵥ (X.laplacian *ᵥ Sum.elim 0 x_c) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr]
  simp

/-- For a connected weighted graph `X` on `I_g ⊕ I_c` with nonempty boundary `I_g`, the
interior principal submatrix `X.laplacian.submatrix Sum.inr Sum.inr` is positive definite. -/
theorem posDef_submatrix_laplacian_inr
    (X : WeightedGraph (I_g ⊕ I_c)) (hconn : X.graph.Connected) [Nonempty I_g] :
    (X.laplacian.submatrix Sum.inr Sum.inr).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x_c hx_c ↦ ?_⟩
  · refine Matrix.isHermitian_iff_isSymm.mpr (Matrix.ext fun i j ↦ ?_)
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply]
    exact congrFun (congrFun X.isSymm_laplacian.eq (Sum.inr i)) (Sum.inr j)
  · simp only [star_trivial]
    rw [dotProduct_submatrix_inr_eq_elim_zero]
    have hnonneg := X.dotProduct_laplacian_mulVec_nonneg (Sum.elim 0 x_c)
    refine lt_of_le_of_ne hnonneg fun heq ↦ hx_c ?_
    have hconst := (X.laplacian_quad_eq_zero_iff_const hconn (Sum.elim 0 x_c)).mp heq.symm
    ext j
    obtain ⟨i₀⟩ := ‹Nonempty I_g›
    have h := hconst (Sum.inr j) (Sum.inl i₀)
    simpa only [Sum.elim_inr, Sum.elim_inl, Pi.zero_apply] using h

/-- For a connected weighted graph `X` on `I_g ⊕ I_c` with nonempty boundary `I_g`, the
interior principal submatrix `X.laplacian.submatrix Sum.inr Sum.inr` is invertible. -/
theorem isUnit_submatrix_laplacian_inr [DecidableEq I_c]
    (X : WeightedGraph (I_g ⊕ I_c)) (hconn : X.graph.Connected) [Nonempty I_g] :
    IsUnit (X.laplacian.submatrix Sum.inr Sum.inr) :=
  (X.posDef_submatrix_laplacian_inr hconn).isUnit

/-- The Kron-reduced Laplacian of a weighted graph `X` on `I_g ⊕ I_c` obtained by eliminating
the interior vertices `I_c` via Schur complementation. -/
noncomputable def kronReducedLaplacian [DecidableEq I_c]
    (X : WeightedGraph (I_g ⊕ I_c)) : Matrix I_g I_g ℝ :=
  PaperLib.Matrix.kronReducedLaplacian
    (X.laplacian.submatrix Sum.inl Sum.inl)
    (X.laplacian.submatrix Sum.inl Sum.inr)
    (X.laplacian.submatrix Sum.inr Sum.inl)
    (X.laplacian.submatrix Sum.inr Sum.inr)

/-- Definitional unfolding of `PaperLib.SimpleGraph.WeightedGraph.kronReducedLaplacian`. -/
theorem kronReducedLaplacian_def [DecidableEq I_c]
    (X : WeightedGraph (I_g ⊕ I_c)) :
    X.kronReducedLaplacian =
      PaperLib.Matrix.kronReducedLaplacian
        (X.laplacian.submatrix Sum.inl Sum.inl)
        (X.laplacian.submatrix Sum.inl Sum.inr)
        (X.laplacian.submatrix Sum.inr Sum.inl)
        (X.laplacian.submatrix Sum.inr Sum.inr) := by
  ext i j
  rfl

/-- `X.kronReducedLaplacian` is symmetric. -/
theorem isSymm_kronReducedLaplacian [DecidableEq I_c]
    (X : WeightedGraph (I_g ⊕ I_c)) : X.kronReducedLaplacian.IsSymm := by
  rw [X.kronReducedLaplacian_def]
  refine PaperLib.Matrix.IsSymm.kronReducedLaplacian ?_ ?_
    (X.submatrix_inr_inl_eq_transpose).symm
  · refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply]
    exact congrFun (congrFun X.isSymm_laplacian.eq (Sum.inl i)) (Sum.inl j)
  · refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply]
    exact congrFun (congrFun X.isSymm_laplacian.eq (Sum.inr i)) (Sum.inr j)

/-- For a connected weighted graph `X` on `I_g ⊕ I_c` with nonempty boundary `I_g`, the
all-ones vector lies in the right kernel of `X.kronReducedLaplacian`. -/
@[simp] theorem kronReducedLaplacian_mulVec_one [DecidableEq I_c]
    (X : WeightedGraph (I_g ⊕ I_c)) (hconn : X.graph.Connected) [Nonempty I_g] :
    X.kronReducedLaplacian *ᵥ (1 : I_g → ℝ) = 0 := by
  rw [X.kronReducedLaplacian_def]
  refine PaperLib.Matrix.kronReducedLaplacian_mulVec_one ?_
    (X.isUnit_submatrix_laplacian_inr hconn)
  rw [← X.laplacian_eq_fromBlocks]
  exact X.laplacian_mulVec_one

/-- For a connected weighted graph `X` on `I_g ⊕ I_c` with nonempty boundary `I_g`, the
all-ones vector lies in the left kernel of `X.kronReducedLaplacian`. -/
@[simp] theorem vecMul_one_kronReducedLaplacian [DecidableEq I_c]
    (X : WeightedGraph (I_g ⊕ I_c)) (hconn : X.graph.Connected) [Nonempty I_g] :
    (1 : I_g → ℝ) ᵥ* X.kronReducedLaplacian = 0 := by
  rw [← Matrix.mulVec_transpose, X.isSymm_kronReducedLaplacian.eq,
    X.kronReducedLaplacian_mulVec_one hconn]

/-- For a connected weighted graph `X` on `I_g ⊕ I_c` with nonempty boundary `I_g`, the
Kron-reduced Laplacian `X.kronReducedLaplacian` is positive semidefinite. -/
theorem posSemidef_kronReducedLaplacian [DecidableEq I_c]
    (X : WeightedGraph (I_g ⊕ I_c)) (hconn : X.graph.Connected) [Nonempty I_g] :
    X.kronReducedLaplacian.PosSemidef := by
  rw [X.kronReducedLaplacian_def, X.submatrix_inr_inl_eq_transpose]
  refine PaperLib.Matrix.PosSemidef.kronReducedLaplacian ?_
    (X.posDef_submatrix_laplacian_inr hconn)
  have hblocks :
      Matrix.fromBlocks
        (X.laplacian.submatrix Sum.inl Sum.inl)
        (X.laplacian.submatrix Sum.inl Sum.inr)
        (X.laplacian.submatrix Sum.inl Sum.inr)ᵀ
        (X.laplacian.submatrix Sum.inr Sum.inr) = X.laplacian := by
    rw [← X.submatrix_inr_inl_eq_transpose, ← X.laplacian_eq_fromBlocks]
  rw [hblocks]
  exact X.posSemidef_laplacian

private lemma quad_kronReducedLaplacian_eq_harmonic_extension [DecidableEq I_c]
    (X : WeightedGraph (I_g ⊕ I_c)) (hconn : X.graph.Connected) [Nonempty I_g]
    (x_g : I_g → ℝ) :
    let L_gc := X.laplacian.submatrix Sum.inl Sum.inr
    let L_cc := X.laplacian.submatrix Sum.inr Sum.inr
    let x_c := -(L_cc⁻¹ *ᵥ (L_gcᵀ *ᵥ x_g))
    x_g ⬝ᵥ (X.kronReducedLaplacian *ᵥ x_g) =
      (Sum.elim x_g x_c) ⬝ᵥ (X.laplacian *ᵥ Sum.elim x_g x_c) := by
  intro L_gc L_cc x_c
  have hunit : IsUnit L_cc := X.isUnit_submatrix_laplacian_inr hconn
  have hdet : IsUnit L_cc.det := (Matrix.isUnit_iff_isUnit_det L_cc).mp hunit
  have hbot : (X.laplacian.submatrix Sum.inr Sum.inl) *ᵥ x_g + L_cc *ᵥ x_c = 0 := by
    rw [X.submatrix_inr_inl_eq_transpose]
    dsimp only [x_c]
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv L_cc hdet,
      Matrix.one_mulVec, add_neg_cancel]
  have htop : (X.laplacian.submatrix Sum.inl Sum.inl) *ᵥ x_g + L_gc *ᵥ x_c =
      X.kronReducedLaplacian *ᵥ x_g := by
    rw [X.kronReducedLaplacian_def, PaperLib.Matrix.kronReducedLaplacian_def,
      X.submatrix_inr_inl_eq_transpose, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
    dsimp only [x_c]
    rw [Matrix.mulVec_neg, sub_eq_add_neg]
  have hmul : X.laplacian *ᵥ Sum.elim x_g x_c = Sum.elim (X.kronReducedLaplacian *ᵥ x_g) 0 := by
    rw [X.laplacian_eq_fromBlocks, Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
    change Sum.elim ((X.laplacian.submatrix Sum.inl Sum.inl) *ᵥ x_g + L_gc *ᵥ x_c)
      ((X.laplacian.submatrix Sum.inr Sum.inl) *ᵥ x_g + L_cc *ᵥ x_c) =
      Sum.elim (X.kronReducedLaplacian *ᵥ x_g) 0
    rw [htop, hbot]
  rw [hmul]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    mul_zero, Finset.sum_const_zero, add_zero]

/-- For a connected weighted graph `X` on `I_g ⊕ I_c` with nonempty boundary `I_g`, the
quadratic form `x_g ⬝ᵥ (X.kronReducedLaplacian *ᵥ x_g)` vanishes if and only if `x_g` is
constant across `I_g`. -/
theorem kronReducedLaplacian_quad_eq_zero_iff_const [DecidableEq I_c]
    (X : WeightedGraph (I_g ⊕ I_c)) (hconn : X.graph.Connected) [Nonempty I_g]
    (x_g : I_g → ℝ) :
    x_g ⬝ᵥ (X.kronReducedLaplacian *ᵥ x_g) = 0 ↔ ∀ i j, x_g i = x_g j := by
  constructor
  · intro h0
    rw [X.quad_kronReducedLaplacian_eq_harmonic_extension hconn x_g] at h0
    have hconst := (X.laplacian_quad_eq_zero_iff_const hconn _).mp h0
    intro i j
    exact hconst (Sum.inl i) (Sum.inl j)
  · intro hconst
    obtain ⟨i₀⟩ := ‹Nonempty I_g›
    have hxg : x_g = (x_g i₀) • (1 : I_g → ℝ) := by
      ext i; simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, hconst i i₀]
    rw [hxg, Matrix.mulVec_smul, X.kronReducedLaplacian_mulVec_one hconn, smul_zero,
      dotProduct_zero]

/-- For a connected weighted graph `X` on `I_g ⊕ I_c` with nonempty boundary `I_g`, the right
kernel of `X.kronReducedLaplacian` consists precisely of constant vectors on `I_g`. -/
theorem kronReducedLaplacian_mulVec_eq_zero_iff_const [DecidableEq I_c]
    (X : WeightedGraph (I_g ⊕ I_c)) (hconn : X.graph.Connected) [Nonempty I_g]
    (x_g : I_g → ℝ) :
    X.kronReducedLaplacian *ᵥ x_g = 0 ↔ ∀ i j, x_g i = x_g j := by
  constructor
  · intro h0
    apply (X.kronReducedLaplacian_quad_eq_zero_iff_const hconn x_g).mp
    rw [h0, dotProduct_zero]
  · intro hconst
    obtain ⟨i₀⟩ := ‹Nonempty I_g›
    have hxg : x_g = (x_g i₀) • (1 : I_g → ℝ) := by
      ext i; simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, hconst i i₀]
    rw [hxg, Matrix.mulVec_smul, X.kronReducedLaplacian_mulVec_one hconn, smul_zero]

/-- **Orthogonal projector identity for the Kron-reduced Laplacian**: for a connected weighted
graph `X` on `I_g ⊕ I_c` with nonempty boundary `I_g`,
`X.kronReducedLaplacian * X.kronReducedLaplacian.pinv =
1 - (Fintype.card I_g : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ (1 : ℝ))`. -/
theorem kronReducedLaplacian_mul_pinv [DecidableEq I_g] [DecidableEq I_c]
    (X : WeightedGraph (I_g ⊕ I_c)) (hconn : X.graph.Connected) [Nonempty I_g] :
    X.kronReducedLaplacian * X.kronReducedLaplacian.pinv =
      1 - (Fintype.card I_g : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ (1 : ℝ)) :=
  Matrix.isHermitian_mul_pinv_eq_one_sub_const_of_ker_eq_const
    (Matrix.isHermitian_iff_isSymm.mpr X.isSymm_kronReducedLaplacian)
    (X.kronReducedLaplacian_mulVec_eq_zero_iff_const hconn)

/-- **Concrete $P_3$ witness**: eliminating the middle vertex (`Sum.inr 0`) of the unweighted
path graph $P_3$ on `Fin 2 ⊕ Fin 1` yields the `2 × 2` Laplacian of $K_2$ with edge weight
`1 / 2`. -/
private theorem kronReduced_pathGraph3_witness :
    ∃ X : WeightedGraph (Fin 2 ⊕ Fin 1),
      X.graph.Connected ∧
      X.kronReducedLaplacian = Matrix.of ![![(1 / 2 : ℝ), -(1 / 2)], ![-(1 / 2), 1 / 2]] := by
  let adj : (Fin 2 ⊕ Fin 1) → (Fin 2 ⊕ Fin 1) → Prop
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | _, _ => False
  have hadj_symm : Std.Symm adj := ⟨by
    intro u v h
    cases u <;> cases v <;> simp [adj] at h ⊢⟩
  have hadj_loopless : Std.Irrefl adj := ⟨by
    intro u h
    cases u <;> simp [adj] at h⟩
  let G : SimpleGraph (Fin 2 ⊕ Fin 1) :=
    { Adj := adj, symm := hadj_symm, loopless := hadj_loopless }
  let X : WeightedGraph (Fin 2 ⊕ Fin 1) := WeightedGraph.ofSimpleGraph G
  have h_inl_inr : ∀ (i : Fin 2) (b : Fin 1), G.Adj (Sum.inl i) (Sum.inr b) := fun _ _ ↦ trivial
  have h_inr_inl : ∀ (a : Fin 1) (j : Fin 2), G.Adj (Sum.inr a) (Sum.inl j) := fun _ _ ↦ trivial
  refine ⟨X, ?_, ?_⟩
  · dsimp only [X]
    rw [WeightedGraph.ofSimpleGraph_graph]
    refine ⟨fun u v ↦ ?_⟩
    cases u with
    | inl i =>
      cases v with
      | inl j =>
        exact (h_inl_inr i 0).reachable.trans (h_inr_inl 0 j).reachable
      | inr b => exact (h_inl_inr i b).reachable
    | inr a =>
      cases v with
      | inl j => exact (h_inr_inl a j).reachable
      | inr b => fin_cases a; fin_cases b; exact SimpleGraph.Reachable.refl _
  · have hwt_inl_inr (i : Fin 2) (b : Fin 1) : X.weight (Sum.inl i) (Sum.inr b) = 1 :=
      WeightedGraph.ofSimpleGraph_weight_of_adj (h_inl_inr i b)
    have hwt_inr_inl (a : Fin 1) (j : Fin 2) : X.weight (Sum.inr a) (Sum.inl j) = 1 :=
      WeightedGraph.ofSimpleGraph_weight_of_adj (h_inr_inl a j)
    have hwt_inl_inl (i j : Fin 2) : X.weight (Sum.inl i) (Sum.inl j) = 0 :=
      WeightedGraph.ofSimpleGraph_weight_of_not_adj (G := G) (by simp [G, adj])
    have hwt_inr_inr (a b : Fin 1) : X.weight (Sum.inr a) (Sum.inr b) = 0 :=
      WeightedGraph.ofSimpleGraph_weight_of_not_adj (G := G) (by simp [G, adj])
    have hlap_apply : ∀ u v : Fin 2 ⊕ Fin 1,
        X.laplacian u v = if u = v then ∑ k : Fin 2 ⊕ Fin 1, X.weight u k else -X.weight u v := by
      intro u v
      rw [X.laplacian_def, Matrix.outLaplacian_def, Matrix.sub_apply, Matrix.diagonal_apply]
      by_cases huv : u = v
      · subst huv; simp [Matrix.outWeight_def, WeightedGraph.weight_self]
      · simp [huv]
    have hLcc : X.laplacian.submatrix Sum.inr Sum.inr = Matrix.of ![![(2 : ℝ)]] := by
      ext a b
      fin_cases a; fin_cases b
      simp [hlap_apply, Fintype.sum_sum_type, hwt_inr_inl, hwt_inr_inr]
    have hLcc_inv : (X.laplacian.submatrix Sum.inr Sum.inr)⁻¹ = Matrix.of ![![(1 / 2 : ℝ)]] := by
      rw [hLcc]
      refine Matrix.inv_eq_right_inv ?_
      ext a b
      fin_cases a; fin_cases b
      simp [Matrix.mul_apply]
    have hLgg : X.laplacian.submatrix Sum.inl Sum.inl = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [hlap_apply, Fintype.sum_sum_type, hwt_inl_inr, hwt_inl_inl]
    have hLgc : X.laplacian.submatrix Sum.inl Sum.inr = Matrix.of ![![(-1 : ℝ)], ![(-1 : ℝ)]] := by
      ext i b
      fin_cases i <;> fin_cases b <;> simp [hlap_apply, hwt_inl_inr]
    have hLcg : X.laplacian.submatrix Sum.inr Sum.inl = Matrix.of ![![(-1 : ℝ), (-1 : ℝ)]] := by
      ext a j
      fin_cases a; fin_cases j <;> simp [hlap_apply, hwt_inr_inl]
    rw [X.kronReducedLaplacian_def, PaperLib.Matrix.kronReducedLaplacian_def,
      hLgg, hLgc, hLcg, hLcc_inv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Matrix.sub_apply, Matrix.one_apply,
      Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply, Matrix.cons_val_fin_one] <;>
      norm_num

end Kron

end PaperLib.SimpleGraph.WeightedGraph
