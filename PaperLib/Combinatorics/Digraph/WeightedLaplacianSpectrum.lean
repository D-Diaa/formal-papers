/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection

import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum

/-!
# Spectral Properties of Symmetric Weighted Out-Laplacians

Spectral characterization of the out-Laplacian `A.outLaplacian` and negated Laplacian
`-A.outLaplacian` for symmetric nonnegative strongly connected weight matrices `A : Matrix V V ℝ`,
combining `WeightedLaplacian` and `ConsensusProjection`. All public declarations live in
`namespace PaperLib.Matrix`, and all results are proved unconditionally under standard Lean axioms.

## Main results

- `IsSymm.isHermitian_outLaplacian`, `IsSymm.isHermitian_neg_outLaplacian`,
  `IsSymm.posSemidef_outLaplacian`: Hermitianity and positive semidefiniteness of `A.outLaplacian`
  for symmetric nonnegative weight matrices `A`.
- `IsSymm.secondSmallestEigenvalue_outLaplacian_pos`,
  `IsSymm.outLaplacian_eigenvalues₀_last_eq_zero`,
  `IsSymm.outLaplacian_eigenvalues₀_pos_of_lt`: spectral ordering of `A.outLaplacian` with
  `λ_{|V|-1} = 0` and strictly positive remaining eigenvalues under strong connectivity.
- `IsSymm.neg_outLaplacian_eigenvalues₀_zero_eq_zero`,
  `IsSymm.neg_outLaplacian_eigenvalues₀_neg_of_pos`,
  `IsSymm.neg_outLaplacian_eigenvalues_nonpos`,
  `zero_isRoot_charpoly_neg_outLaplacian`,
  `IsSymm.not_X_sq_dvd_charpoly_neg_outLaplacian`,
  `IsSymm.vecMul_one_neg_outLaplacian`, `neg_outLaplacian_mulVec_one`: spectral ordering of
  `-A.outLaplacian`, left/right constant annihilation, and simplicity of the zero root of
  `(-A.outLaplacian).charpoly`.
- `IsSymm.outLaplacian_rayleigh_sandwich_of_sum_eq_zero`,
  `IsSymm.neg_outLaplacian_rayleigh_upper_of_sum_eq_zero`,
  `IsSymm.kronIdMap_outLaplacian_rayleigh_sandwich_of_sum_eq_zero`,
  `IsSymm.kronIdMap_outLaplacian_rayleigh_lower`,
  `IsSymm.norm_kronIdMap_outLaplacian_le`: zero-sum and consensus-projected Rayleigh bounds on
  `V → ℝ` and `PiLp 2 fun _ : V ↦ E`, plus the Kronecker operator-norm bound.
- `disconnected_symm_three_secondSmallestEigenvalue_eq_zero`,
  `not_isHermitian_directedCycle3_outLaplacian`: sharpness counterexamples on `Fin 3` showing
  necessity of strong connectivity and symmetry.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  doi:10.1017/cbo9781139020411.
* D. M. Cvetković, M. Doob, and H. Sachs, *Spectra of Graphs: Theory and Application*, 3rd ed.,
  Johann Ambrosius Barth, Heidelberg, 1995.
* C. Godsil and G. Royle, *Algebraic Graph Theory*, Springer, New York, 2001,
  doi:10.1007/978-1-4613-0163-9.
* M. Fiedler, *Algebraic connectivity of graphs*, Czechoslovak Mathematical Journal 23 (1973),
  298–305, doi:10.21136/cmj.1973.101168.
* C. W. Wu, *Algebraic connectivity of directed graphs*, Linear and Multilinear Algebra 53 (2005),
  203–223, doi:10.1080/03081080500054810.
* J. S. Caughman and J. J. P. Veerman, *Kernels of Directed Graph Laplacians*, The Electronic
  Journal of Combinatorics 13 (2006), R39, doi:10.37236/1065.
* I. Mirzaev and J. Gunawardena, *Laplacian Dynamics on General Graphs*, Bulletin of Mathematical
  Biology 75 (2013), 2118–2149, doi:10.1007/s11538-013-9884-8.

## Tags

weighted digraph, out-Laplacian, algebraic connectivity, Rayleigh quotient,
characteristic polynomial
-/

public section

open scoped InnerProductSpace Polynomial

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Hermitianity, Positivity, and Eigenvalue Ordering -/

section Eigenvalues

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma outLaplacian_det_eq_zero [Nonempty V] (A : Matrix V V ℝ) :
    A.outLaplacian.det = 0 :=
  Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h (Classical.arbitrary V)),
      outLaplacian_mulVec_const A 1⟩

/-- The out-Laplacian of a symmetric real matrix is Hermitian. -/
theorem IsSymm.isHermitian_outLaplacian {A : Matrix V V ℝ} (hA : A.IsSymm) :
    A.outLaplacian.IsHermitian :=
  isHermitian_iff_isSymm.mpr ((isSymm_outLaplacian_iff A).mpr hA)

/-- The negated out-Laplacian of a symmetric real matrix is Hermitian. -/
theorem IsSymm.isHermitian_neg_outLaplacian {A : Matrix V V ℝ} (hA : A.IsSymm) :
    (-A.outLaplacian).IsHermitian :=
  (IsSymm.isHermitian_outLaplacian hA).neg

/-- The out-Laplacian of a nonnegative symmetric real matrix is positive semidefinite. -/
theorem IsSymm.posSemidef_outLaplacian {A : Matrix V V ℝ} (hA : A.IsSymm)
    (hnn : A.IsNonnegWeightMatrix) : A.outLaplacian.PosSemidef := by
  rw [← symOutLaplacian_eq_of_isSymm hA]
  exact posSemidef_symOutLaplacian_of_isWeightBalanced hnn hA.isWeightBalanced

/-- On a symmetric nonnegative strongly connected matrix with `2 ≤ card V`, the algebraic
connectivity `secondSmallestEigenvalue` of `A.outLaplacian` is strictly positive. -/
theorem IsSymm.secondSmallestEigenvalue_outLaplacian_pos [Nonempty V] {A : Matrix V V ℝ}
    (hA : A.IsSymm) (hnn : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected)
    (hcard : 2 ≤ Fintype.card V) :
    0 < secondSmallestEigenvalue (IsSymm.isHermitian_outLaplacian hA) hcard :=
  secondSmallestEigenvalue_pos (IsSymm.posSemidef_outLaplacian hA hnn)
    (outLaplacian_mulVec_const A 1)
    (fun _ hx ↦ (outLaplacian_mulVec_eq_zero_iff_forall_eq hnn hconn).mp hx) hcard

/-- The smallest sorted eigenvalue of `A.outLaplacian` equals `0` for any nonempty symmetric
nonnegative weight matrix. -/
theorem IsSymm.outLaplacian_eigenvalues₀_last_eq_zero [Nonempty V] {A : Matrix V V ℝ}
    (hA : A.IsSymm) (hnn : A.IsNonnegWeightMatrix) :
    (IsSymm.isHermitian_outLaplacian hA).eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ = 0 := by
  have hpsd := IsSymm.posSemidef_outLaplacian hA hnn
  let hL := IsSymm.isHermitian_outLaplacian hA
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have hdet0 : A.outLaplacian.det = 0 := outLaplacian_det_eq_zero A
  have hprod : ∏ k : Fin (Fintype.card V), hL.eigenvalues₀ k = 0 := by
    have hdet_eq : A.outLaplacian.det = ∏ i : V, hL.eigenvalues i := hL.det_eq_prod_eigenvalues
    rw [hdet0] at hdet_eq
    have hreidx : ∏ k : Fin (Fintype.card V), hL.eigenvalues₀ k = ∏ i : V, hL.eigenvalues i :=
      Fintype.prod_equiv e _ _ fun k ↦ by simp [e, IsHermitian.eigenvalues]
    exact hreidx.trans hdet_eq.symm
  obtain ⟨k₀, _, hk₀⟩ := Finset.prod_eq_zero_iff.mp hprod
  have hnn_last : 0 ≤ hL.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos
      zero_lt_one⟩ := by
    simpa [e, IsHermitian.eigenvalues] using
      hpsd.eigenvalues_nonneg (e ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩)
  exact le_antisymm
    (hk₀ ▸ hL.eigenvalues₀_antitone (Nat.le_sub_one_of_lt k₀.isLt)) hnn_last

/-- Every sorted eigenvalue of `A.outLaplacian` strictly before the last index is strictly
positive when `A` is symmetric, nonnegative, and strongly connected. -/
theorem IsSymm.outLaplacian_eigenvalues₀_pos_of_lt [Nonempty V] {A : Matrix V V ℝ}
    (hA : A.IsSymm) (hnn : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected)
    {k : Fin (Fintype.card V)} (hk : k.val < Fintype.card V - 1) :
    0 < (IsSymm.isHermitian_outLaplacian hA).eigenvalues₀ k := by
  have hcard : 2 ≤ Fintype.card V := by omega
  have hpos := IsSymm.secondSmallestEigenvalue_outLaplacian_pos hA hnn hconn hcard
  have hle : k ≤ ⟨Fintype.card V - 2, by omega⟩ := Fin.le_def.mpr (by dsimp; omega)
  exact hpos.trans_le ((IsSymm.isHermitian_outLaplacian hA).eigenvalues₀_antitone hle)

/-- The largest sorted eigenvalue of `-A.outLaplacian` equals `0` for any nonempty symmetric
nonnegative weight matrix. -/
theorem IsSymm.neg_outLaplacian_eigenvalues₀_zero_eq_zero [Nonempty V] {A : Matrix V V ℝ}
    (hA : A.IsSymm) (hnn : A.IsNonnegWeightMatrix) :
    (IsSymm.isHermitian_neg_outLaplacian hA).eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 0 := by
  rw [show IsSymm.isHermitian_neg_outLaplacian hA =
      (IsSymm.isHermitian_outLaplacian hA).neg from rfl,
    (IsSymm.isHermitian_outLaplacian hA).eigenvalues₀_neg]
  have hrev : Fin.rev (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V)) =
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ := by
    ext; simp [Fin.rev]
  rw [hrev, IsSymm.outLaplacian_eigenvalues₀_last_eq_zero hA hnn, neg_zero]

/-- All sorted eigenvalues of `-A.outLaplacian` strictly after index `0` are strictly negative
when `A` is symmetric, nonnegative, and strongly connected. -/
theorem IsSymm.neg_outLaplacian_eigenvalues₀_neg_of_pos [Nonempty V] {A : Matrix V V ℝ}
    (hA : A.IsSymm) (hnn : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected)
    {k : Fin (Fintype.card V)} (hk : 0 < k.val) :
    (IsSymm.isHermitian_neg_outLaplacian hA).eigenvalues₀ k < 0 := by
  rw [show IsSymm.isHermitian_neg_outLaplacian hA =
      (IsSymm.isHermitian_outLaplacian hA).neg from rfl,
    (IsSymm.isHermitian_outLaplacian hA).eigenvalues₀_neg, neg_lt_zero]
  exact IsSymm.outLaplacian_eigenvalues₀_pos_of_lt hA hnn hconn
    (by have := Fin.val_rev k; omega)

/-- Every eigenvalue of `-A.outLaplacian` is nonpositive when `A` is symmetric and nonnegative. -/
theorem IsSymm.neg_outLaplacian_eigenvalues_nonpos {A : Matrix V V ℝ}
    (hA : A.IsSymm) (hnn : A.IsNonnegWeightMatrix) (v : V) :
    (IsSymm.isHermitian_neg_outLaplacian hA).eigenvalues v ≤ 0 := by
  cases isEmpty_or_nonempty V with
  | inl hE => exact hE.elim v
  | inr hN =>
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    rw [show (IsSymm.isHermitian_neg_outLaplacian hA).eigenvalues v =
      (IsSymm.isHermitian_neg_outLaplacian hA).eigenvalues₀ (e.symm v) from rfl]
    calc (IsSymm.isHermitian_neg_outLaplacian hA).eigenvalues₀ (e.symm v)
        ≤ (IsSymm.isHermitian_neg_outLaplacian hA).eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
          (IsSymm.isHermitian_neg_outLaplacian hA).eigenvalues₀_antitone (Fin.zero_le _)
      _ = 0 := IsSymm.neg_outLaplacian_eigenvalues₀_zero_eq_zero hA hnn

/-- `0` is a root of the characteristic polynomial of `-A.outLaplacian`. -/
theorem zero_isRoot_charpoly_neg_outLaplacian [Nonempty V] (A : Matrix V V ℝ) :
    (-A.outLaplacian).charpoly.IsRoot 0 := by
  rw [Polynomial.IsRoot, Matrix.eval_charpoly, map_zero, zero_sub, neg_neg]
  exact outLaplacian_det_eq_zero A

/-- For a nonempty symmetric nonnegative strongly connected weight matrix `A`, `0` is a simple
(isolated) root of `(-A.outLaplacian).charpoly`, i.e. `X ^ 2` does not divide the characteristic
polynomial. -/
theorem IsSymm.not_X_sq_dvd_charpoly_neg_outLaplacian [Nonempty V] {A : Matrix V V ℝ}
    (hA : A.IsSymm) (hnn : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected) :
    ¬ Polynomial.X ^ 2 ∣ (-A.outLaplacian).charpoly := by
  intro hdvd
  let hN := IsSymm.isHermitian_neg_outLaplacian hA
  let zIdx : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  have hchar : (-A.outLaplacian).charpoly =
      ∏ k : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (hN.eigenvalues₀ k)) := by
    rw [hN.charpoly_eq]
    exact Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _ fun _ ↦ rfl
  have hprod_split : (-A.outLaplacian).charpoly =
      Polynomial.X * ∏ k ∈ Finset.univ.erase zIdx,
        (Polynomial.X - Polynomial.C (hN.eigenvalues₀ k)) := by
    rw [hchar, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ zIdx),
      show hN.eigenvalues₀ zIdx = 0 from IsSymm.neg_outLaplacian_eigenvalues₀_zero_eq_zero hA hnn,
      map_zero, sub_zero]
  rw [sq, hprod_split] at hdvd
  have hdvd' :
      Polynomial.X ∣ ∏ k ∈ Finset.univ.erase zIdx,
        (Polynomial.X - Polynomial.C (hN.eigenvalues₀ k)) :=
    (mul_dvd_mul_iff_left Polynomial.X_ne_zero).mp hdvd
  have heval0 :
      (∏ k ∈ Finset.univ.erase zIdx,
        (Polynomial.X - Polynomial.C (hN.eigenvalues₀ k))).eval 0 = 0 :=
    Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd' Polynomial.eval_X
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    zero_sub] at heval0
  obtain ⟨k, hk_mem, hk_eq⟩ := Finset.prod_eq_zero_iff.mp heval0
  have hk_ne : k ≠ zIdx := (Finset.mem_erase.mp hk_mem).1
  have hk_pos : 0 < k.val := Nat.pos_of_ne_zero fun h ↦ hk_ne (Fin.ext h)
  have hneg := IsSymm.neg_outLaplacian_eigenvalues₀_neg_of_pos hA hnn hconn hk_pos
  linarith [neg_eq_zero.mp hk_eq]

/-- Constant left annihilation `(fun _ ↦ 1) ᵥ* (-A.outLaplacian) = 0` for a symmetric matrix. -/
theorem IsSymm.vecMul_one_neg_outLaplacian {A : Matrix V V ℝ} (hA : A.IsSymm) :
    (fun _ : V ↦ (1 : ℝ)) ᵥ* (-A.outLaplacian) = 0 := by
  rw [vecMul_neg, (isWeightBalanced_iff_vecMul_one_outLaplacian A).mp hA.isWeightBalanced,
    neg_zero]

/-- Constant right annihilation `(-A.outLaplacian) *ᵥ (fun _ ↦ 1) = 0`. -/
theorem neg_outLaplacian_mulVec_one (A : Matrix V V ℝ) :
    (-A.outLaplacian) *ᵥ (fun _ : V ↦ (1 : ℝ)) = 0 := by
  rw [neg_mulVec, outLaplacian_mulVec_const, neg_zero]

end Eigenvalues

/-! ### 2. Rayleigh Sandwiches and Kronecker Operator Bounds -/

section RayleighAndKronecker

variable {V E : Type*} [Fintype V]

private lemma sum_eq_zero_iff_dotProduct_consensusUnitVec [Nonempty V] (x : V → ℝ) :
    ∑ i, x i = 0 ↔ consensusUnitVec V ⬝ᵥ x = 0 := by
  rw [dotProduct_consensusUnitVec_eq_div, div_eq_zero_iff]
  have hsqrt : Real.sqrt (Fintype.card V) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
  simp [hsqrt]

variable [DecidableEq V]

/-- Two-sided Rayleigh sandwich for `A.outLaplacian` on zero-sum vectors `x : V → ℝ`. -/
theorem IsSymm.outLaplacian_rayleigh_sandwich_of_sum_eq_zero [Nonempty V] {A : Matrix V V ℝ}
    (hA : A.IsSymm) (hnn : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected)
    (hcard : 2 ≤ Fintype.card V) {x : V → ℝ} (hx : ∑ i, x i = 0) :
    secondSmallestEigenvalue (IsSymm.isHermitian_outLaplacian hA) hcard * (x ⬝ᵥ x) ≤
        x ⬝ᵥ (A.outLaplacian *ᵥ x) ∧
      x ⬝ᵥ (A.outLaplacian *ᵥ x) ≤
        largestEigenvalue (IsSymm.isHermitian_outLaplacian hA) * (x ⬝ᵥ x) := by
  obtain ⟨R, hR⟩ := exists_isDisagreementBasis (ι := V)
  let w := Rᵀ *ᵥ x
  have hxc : consensusUnitVec V ⬝ᵥ x = 0 :=
    (sum_eq_zero_iff_dotProduct_consensusUnitVec x).mp hx
  have hxR : x = R *ᵥ w := by
    have heq := hR.eq_consensus_add_mulVec x
    rw [hxc, zero_smul, zero_add] at heq; exact heq
  have hxx : x ⬝ᵥ x = w ⬝ᵥ w := by
    conv_lhs => rw [hxR]
    exact hR.dotProduct_mulVec_self w
  have hxLx : x ⬝ᵥ (A.outLaplacian *ᵥ x) = w ⬝ᵥ ((Rᵀ * A.outLaplacian * R) *ᵥ w) := by
    conv_lhs => rw [hxR]
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    calc (R *ᵥ w) ⬝ᵥ (A.outLaplacian *ᵥ (R *ᵥ w))
        = (A.outLaplacian *ᵥ (R *ᵥ w)) ⬝ᵥ (R *ᵥ w) := dotProduct_comm _ _
      _ = ((A.outLaplacian *ᵥ (R *ᵥ w)) ᵥ* R) ⬝ᵥ w := dotProduct_mulVec _ _ _
      _ = (Rᵀ *ᵥ (A.outLaplacian *ᵥ (R *ᵥ w))) ⬝ᵥ w := by rw [← mulVec_transpose]
      _ = w ⬝ᵥ (Rᵀ *ᵥ (A.outLaplacian *ᵥ (R *ᵥ w))) := dotProduct_comm _ _
  rw [hxx, hxLx]
  exact reducedMatrix_rayleigh_sandwich (IsSymm.posSemidef_outLaplacian hA hnn)
    (outLaplacian_mulVec_const A 1)
    (fun _ hy ↦ (outLaplacian_mulVec_eq_zero_iff_forall_eq hnn hconn).mp hy) hcard hR w

/-- Upper Rayleigh bound for `-A.outLaplacian` on zero-sum vectors `x : V → ℝ`. -/
theorem IsSymm.neg_outLaplacian_rayleigh_upper_of_sum_eq_zero [Nonempty V] {A : Matrix V V ℝ}
    (hA : A.IsSymm) (hnn : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected)
    (hcard : 2 ≤ Fintype.card V) {x : V → ℝ} (hx : ∑ i, x i = 0) :
    x ⬝ᵥ ((-A.outLaplacian) *ᵥ x) ≤
      -(secondSmallestEigenvalue (IsSymm.isHermitian_outLaplacian hA) hcard) * (x ⬝ᵥ x) := by
  have hlo := (IsSymm.outLaplacian_rayleigh_sandwich_of_sum_eq_zero hA hnn hconn hcard hx).1
  rw [neg_mulVec, dotProduct_neg, neg_mul]
  linarith

section InnerProductSpace

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [DecidableEq V] in
private lemma sum_eq_zero_iff_consensusCoord [Nonempty V] (x : PiLp 2 fun _ : V ↦ E) :
    ∑ i, x i = 0 ↔ consensusCoord x = 0 := by
  rw [consensusCoord_apply]
  simp_rw [consensusUnitVec_apply]
  rw [← Finset.smul_sum, smul_eq_zero]
  have hsqrt : (Real.sqrt (Fintype.card V))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
  simp [hsqrt]

/-- Two-sided Kronecker Rayleigh sandwich for `kronIdMap A.outLaplacian` on zero-sum vectors
`x : PiLp 2 fun _ : V ↦ E`. -/
theorem IsSymm.kronIdMap_outLaplacian_rayleigh_sandwich_of_sum_eq_zero [Nonempty V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (hnn : A.IsNonnegWeightMatrix)
    (hconn : A.IsStronglyConnected) (hcard : 2 ≤ Fintype.card V)
    {x : PiLp 2 fun _ : V ↦ E} (hx : ∑ i, x i = 0) :
    secondSmallestEigenvalue (IsSymm.isHermitian_outLaplacian hA) hcard * ‖x‖ ^ 2 ≤
        ⟪x, kronIdMap A.outLaplacian x⟫_ℝ ∧
      ⟪x, kronIdMap A.outLaplacian x⟫_ℝ ≤
        largestEigenvalue (IsSymm.isHermitian_outLaplacian hA) * ‖x‖ ^ 2 := by
  obtain ⟨R, hR⟩ := exists_isDisagreementBasis (ι := V)
  let w := disagreementCoord R x
  have hxc : consensusCoord x = 0 := (sum_eq_zero_iff_consensusCoord x).mp hx
  have hxR : x = kronIdMap R w := by
    have heq := hR.eq_consensusEmbed_add x
    rw [hxc, map_zero, zero_add] at heq; exact heq
  have hnorm : ‖x‖ ^ 2 = ‖w‖ ^ 2 := by
    conv_lhs => rw [hxR]
    rw [norm_kronIdMap_eq_of_isDisagreementBasis hR]
  have hxLx : ⟪x, kronIdMap A.outLaplacian x⟫_ℝ =
      ⟪w, kronIdMap (Rᵀ * A.outLaplacian * R) w⟫_ℝ := by
    conv_lhs => rw [hxR]
    rw [kronIdMap_mul, kronIdMap_mul, LinearMap.comp_apply, LinearMap.comp_apply,
      ← inner_kronIdMap_left]
  rw [hnorm, hxLx]
  exact kronIdMap_rayleigh_sandwich (IsSymm.posSemidef_outLaplacian hA hnn)
    (outLaplacian_mulVec_const A 1)
    (fun _ hy ↦ (outLaplacian_mulVec_eq_zero_iff_forall_eq hnn hconn).mp hy) hcard hR w

/-- Lower Rayleigh bound on arbitrary `x : PiLp 2 fun _ : V ↦ E` in terms of the consensus
projection `kronIdMap (consensusProjMatrix V) x`. -/
theorem IsSymm.kronIdMap_outLaplacian_rayleigh_lower [Nonempty V] {A : Matrix V V ℝ}
    (hA : A.IsSymm) (hnn : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected)
    (hcard : 2 ≤ Fintype.card V) (x : PiLp 2 fun _ : V ↦ E) :
    secondSmallestEigenvalue (IsSymm.isHermitian_outLaplacian hA) hcard *
        ‖kronIdMap (consensusProjMatrix V) x‖ ^ 2 ≤
      ⟪x, kronIdMap A.outLaplacian x⟫_ℝ := by
  let xPerp : PiLp 2 fun _ : V ↦ E := kronIdMap (consensusProjMatrix V) x
  have hsum : ∑ i, xPerp i = 0 := by
    simp only [xPerp, kronIdMap_apply, consensusProjMatrix_apply, sub_smul, ite_smul, one_smul,
      zero_smul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hcard0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hconst : ∑ _i : V, ∑ j : V, (Fintype.card V : ℝ)⁻¹ • x j = ∑ j : V, x j := by
      rw [Finset.sum_const, Finset.card_univ, ← Finset.smul_sum, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, mul_inv_cancel₀ hcard0, one_smul]
    rw [hconst, sub_self]
  have hL_pi : A.outLaplacian * consensusProjMatrix V = A.outLaplacian := by
    rw [consensusProjMatrix_eq_one_sub_vecMulVec, Matrix.mul_sub, Matrix.mul_one]
    have h0 : A.outLaplacian * vecMulVec (consensusUnitVec V) (consensusUnitVec V) = 0 := by
      ext i j
      rw [Matrix.mul_apply]
      simp_rw [vecMulVec_apply, ← mul_assoc, ← Finset.sum_mul]
      have hrow : ∑ k, A.outLaplacian i k * consensusUnitVec V k = 0 := by
        simpa [mulVec, dotProduct] using congrFun
          (outLaplacian_mulVec_eq_zero_of_const A (x := consensusUnitVec V) fun _ _ ↦ rfl) i
      rw [hrow, zero_mul]
      rfl
    rw [h0, sub_zero]
  have hpi_L : consensusProjMatrix V * A.outLaplacian = A.outLaplacian := by
    have htr := congrArg Matrix.transpose hL_pi
    rwa [Matrix.transpose_mul, transpose_consensusProjMatrix,
      (isSymm_outLaplacian_iff A).mpr hA] at htr
  have hquad : ⟪x, kronIdMap A.outLaplacian x⟫_ℝ = ⟪xPerp, kronIdMap A.outLaplacian xPerp⟫_ℝ := by
    calc ⟪x, kronIdMap A.outLaplacian x⟫_ℝ
        = ⟪x, kronIdMap (consensusProjMatrix V * A.outLaplacian * consensusProjMatrix V) x⟫_ℝ := by
          rw [hpi_L, hL_pi]
      _ = ⟪xPerp, kronIdMap A.outLaplacian xPerp⟫_ℝ := by
          rw [kronIdMap_mul, kronIdMap_mul, LinearMap.comp_apply, LinearMap.comp_apply,
            inner_kronIdMap_right, transpose_consensusProjMatrix]
  change secondSmallestEigenvalue (IsSymm.isHermitian_outLaplacian hA) hcard * ‖xPerp‖ ^ 2 ≤
    ⟪x, kronIdMap A.outLaplacian x⟫_ℝ
  rw [hquad]
  exact (IsSymm.kronIdMap_outLaplacian_rayleigh_sandwich_of_sum_eq_zero hA hnn hconn hcard hsum).1

/-- Operator norm bound `‖kronIdMap A.outLaplacian x‖ ≤ largestEigenvalue * ‖x‖` for symmetric
nonnegative weight matrices. -/
theorem IsSymm.norm_kronIdMap_outLaplacian_le [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsSymm)
    (hnn : A.IsNonnegWeightMatrix) (x : PiLp 2 fun _ : V ↦ E) :
    ‖kronIdMap A.outLaplacian x‖ ≤
      largestEigenvalue (IsSymm.posSemidef_outLaplacian hA hnn).isHermitian * ‖x‖ :=
  norm_kronIdMap_le_largestEigenvalue_mul_norm (IsSymm.posSemidef_outLaplacian hA hnn) x

end InnerProductSpace

end RayleighAndKronecker

/-! ### 3. Concrete `Fin 3` Spectral and Sharpness Examples -/

section Witnesses

private lemma neg_outLaplacian_charpoly_fin_three_eq (A : Matrix (Fin 3) (Fin 3) ℝ) (c₁ c₂ c₀ : ℝ)
    (htr : (-A.outLaplacian).trace = c₁)
    (hpm : ((-A.outLaplacian) 0 0 * (-A.outLaplacian) 1 1 -
        (-A.outLaplacian) 0 1 * (-A.outLaplacian) 1 0) +
      ((-A.outLaplacian) 0 0 * (-A.outLaplacian) 2 2 -
        (-A.outLaplacian) 0 2 * (-A.outLaplacian) 2 0) +
      ((-A.outLaplacian) 1 1 * (-A.outLaplacian) 2 2 -
        (-A.outLaplacian) 1 2 * (-A.outLaplacian) 2 1) = c₂)
    (hdet : (-A.outLaplacian).det = c₀) :
    (-A.outLaplacian).charpoly =
      Polynomial.X ^ 3 - Polynomial.C c₁ * Polynomial.X ^ 2 +
        Polynomial.C c₂ * Polynomial.X - Polynomial.C c₀ := by
  rw [charpoly_fin_three_eq, htr, hpm, hdet]

private lemma eigenvalues₀_fin_three_of_roots {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian)
    {a b c : ℝ} (hba : b ≤ a) (hcb : c ≤ b) (hroots : A.charpoly.roots = {a, b, c}) :
    hA.eigenvalues₀ 0 = a ∧ hA.eigenvalues₀ 1 = b ∧ hA.eigenvalues₀ 2 = c := by
  have hsort := hA.sort_roots_charpoly_eq_eigenvalues₀
  rw [hroots] at hsort
  have hs : ([a, b, c] : List ℝ).SortedGE := by
    simp [List.sortedGE_iff_pairwise, hba, hcb, hcb.trans hba]
  have hmerge : ((Multiset.map (RCLike.re (K := ℝ)) {a, b, c}).sort (· ≥ ·)) = [a, b, c] := by
    have hre : Multiset.map (RCLike.re (K := ℝ)) {a, b, c} = ([a, b, c] : Multiset ℝ) := by
      simp
      rfl
    rw [hre, Multiset.coe_sort]
    exact List.mergeSort_of_pairwise (by
      simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]; exact hs)
  have hlist : List.ofFn (![a, b, c] : Fin (Fintype.card (Fin 3)) → ℝ) =
      List.ofFn hA.eigenvalues₀ := by
    change [a, b, c] = List.ofFn hA.eigenvalues₀
    exact hmerge.symm.trans hsort
  have hfn := List.ofFn_inj.mp hlist
  exact ⟨(congrFun hfn 0).symm, (congrFun hfn 1).symm, (congrFun hfn 2).symm⟩

private theorem undirectedCycle3_spectral_witness :
    let hSymm := undirectedCycle3_properties.2.1
    let hNeg := IsSymm.isHermitian_neg_outLaplacian hSymm
    hNeg.eigenvalues₀ 0 = 0 ∧ hNeg.eigenvalues₀ 1 = -3 ∧ hNeg.eigenvalues₀ 2 = -3 ∧
      secondSmallestEigenvalue (IsSymm.isHermitian_outLaplacian hSymm) (by simp) = 3 ∧
      largestEigenvalue (IsSymm.isHermitian_outLaplacian hSymm) = 3 ∧
      ¬ Polynomial.X ^ 2 ∣ (-undirectedCycle3.outLaplacian).charpoly := by
  dsimp only
  have hprop := undirectedCycle3_properties
  have hSymm := hprop.2.1
  have hNeg := IsSymm.isHermitian_neg_outLaplacian hSymm
  have hchar : (-undirectedCycle3.outLaplacian).charpoly =
      Polynomial.X * (Polynomial.X + Polynomial.C 3) ^ 2 := by
    have heq := neg_outLaplacian_charpoly_fin_three_eq undirectedCycle3 (-6) 9 0
      (by simp [Matrix.trace_fin_three, outLaplacian_apply, outWeight_def, Fin.sum_univ_three]
          norm_num)
      (by simp [outLaplacian_apply, outWeight_def, Fin.sum_univ_three]; norm_num)
      (by simp [Matrix.det_fin_three, outLaplacian_apply, outWeight_def, Fin.sum_univ_three]
          norm_num)
    rw [heq]
    simp only [map_neg, map_ofNat, map_zero]
    ring
  have hroots : (-undirectedCycle3.outLaplacian).charpoly.roots = {0, -3, -3} := by
    have hfac : Polynomial.X + Polynomial.C (3 : ℝ) = Polynomial.X - Polynomial.C (-3 : ℝ) := by
      simp only [map_neg, sub_neg_eq_add]
    rw [hchar, Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 (by
      intro h; have h0 := congrArg (Polynomial.eval 0) h; simp at h0))),
      Polynomial.roots_X, Polynomial.roots_pow, hfac, Polynomial.roots_X_sub_C]
    rfl
  obtain ⟨h0, h1, h2⟩ := eigenvalues₀_fin_three_of_roots hNeg (by norm_num) (by norm_num) hroots
  have hrev1 : hNeg.eigenvalues₀ 1 =
      -((IsSymm.isHermitian_outLaplacian hSymm).eigenvalues₀ (Fin.rev 1)) :=
    (IsSymm.isHermitian_outLaplacian hSymm).eigenvalues₀_neg 1
  have hrev2 : hNeg.eigenvalues₀ 2 =
      -((IsSymm.isHermitian_outLaplacian hSymm).eigenvalues₀ (Fin.rev 2)) :=
    (IsSymm.isHermitian_outLaplacian hSymm).eigenvalues₀_neg 2
  have hl2 : secondSmallestEigenvalue (IsSymm.isHermitian_outLaplacian hSymm) (by simp) = 3 := by
    rw [secondSmallestEigenvalue_def]
    have hrev_eq : (IsSymm.isHermitian_outLaplacian hSymm).eigenvalues₀
        ⟨Fintype.card (Fin 3) - 2, by rw [Fintype.card_fin]; omega⟩ =
        (IsSymm.isHermitian_outLaplacian hSymm).eigenvalues₀ (Fin.rev 1) := rfl
    rw [hrev_eq]; linarith
  have hlmax : largestEigenvalue (IsSymm.isHermitian_outLaplacian hSymm) = 3 := by
    rw [largestEigenvalue_def]
    have hrev_eq : (IsSymm.isHermitian_outLaplacian hSymm).eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
        (IsSymm.isHermitian_outLaplacian hSymm).eigenvalues₀ (Fin.rev 2) := rfl
    rw [hrev_eq]; linarith
  exact ⟨h0, h1, h2, hl2, hlmax,
    IsSymm.not_X_sq_dvd_charpoly_neg_outLaplacian hSymm hprop.1 hprop.2.2.2.1⟩

/-- Sharpness of strong connectivity: on a disconnected symmetric nonnegative graph on `Fin 3`
with edge `0 ↔ 1` and isolated vertex `2`, `secondSmallestEigenvalue = 0` and `X ^ 2` divides
`(-A.outLaplacian).charpoly`. -/
theorem disconnected_symm_three_secondSmallestEigenvalue_eq_zero :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, ∃ (hA : A.IsSymm),
      A ≠ 0 ∧ A.IsNonnegWeightMatrix ∧ ¬ A.IsStronglyConnected ∧
      secondSmallestEigenvalue (IsSymm.isHermitian_outLaplacian hA) (by simp) = 0 ∧
      Polynomial.X ^ 2 ∣ (-A.outLaplacian).charpoly := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0
  have hA : A.IsSymm := ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A]
  have hnn : A.IsNonnegWeightMatrix := fun i j ↦ by
    simp only [A, of_apply]; split_ifs <;> norm_num
  have hne : A ≠ 0 := fun h ↦ by have h01 := congrFun₂ h 0 1; simp [A] at h01
  have hnc : ¬ A.IsStronglyConnected := fun hc ↦ by
    refine (isStronglyConnected_iff_no_cut fun i j _ ↦ hnn i j).mp hc {0, 1} ⟨0, by simp⟩
      (fun hu ↦ by have : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := hu.symm ▸ trivial; simp at this)
      fun i hi j hj ↦ ?_
    have hj2 : j = 2 := by fin_cases j <;> simp_all
    subst hj2; fin_cases i <;> simp [A]
  have hchar : (-A.outLaplacian).charpoly = Polynomial.X ^ 2 * (Polynomial.X + Polynomial.C 2) := by
    have heq := neg_outLaplacian_charpoly_fin_three_eq A (-2) 0 0
      (by simp [A, Matrix.trace_fin_three, outLaplacian_apply, outWeight_def]; norm_num)
      (by simp [A, outLaplacian_apply, outWeight_def])
      (by simp [A, Matrix.det_fin_three, outLaplacian_apply, outWeight_def])
    rw [heq]
    simp only [map_neg, map_ofNat, map_zero]
    ring
  have hroots : (-A.outLaplacian).charpoly.roots = {0, 0, -2} := by
    have hfac : Polynomial.X + Polynomial.C (2 : ℝ) = Polynomial.X - Polynomial.C (-2 : ℝ) := by
      simp only [map_neg, sub_neg_eq_add]
    rw [hchar, Polynomial.roots_mul (mul_ne_zero (pow_ne_zero 2 Polynomial.X_ne_zero) (by
      intro h; have h0 := congrArg (Polynomial.eval 0) h; simp at h0)),
      Polynomial.roots_pow, Polynomial.roots_X, hfac, Polynomial.roots_X_sub_C]
    rfl
  have hNeg := IsSymm.isHermitian_neg_outLaplacian hA
  obtain ⟨_, h1, _⟩ := eigenvalues₀_fin_three_of_roots hNeg (by norm_num) (by norm_num) hroots
  have hrev1 : hNeg.eigenvalues₀ 1 =
      -((IsSymm.isHermitian_outLaplacian hA).eigenvalues₀ (Fin.rev 1)) :=
    (IsSymm.isHermitian_outLaplacian hA).eigenvalues₀_neg 1
  have hl2 : secondSmallestEigenvalue (IsSymm.isHermitian_outLaplacian hA) (by simp) = 0 := by
    rw [secondSmallestEigenvalue_def]
    have hrev_eq : (IsSymm.isHermitian_outLaplacian hA).eigenvalues₀
        ⟨Fintype.card (Fin 3) - 2, by rw [Fintype.card_fin]; omega⟩ =
        (IsSymm.isHermitian_outLaplacian hA).eigenvalues₀ (Fin.rev 1) := rfl
    rw [hrev_eq]; linarith
  exact ⟨A, hA, hne, hnn, hnc, hl2, ⟨Polynomial.X + Polynomial.C 2, hchar⟩⟩

/-- Sharpness of symmetry: `directedCycle3` is nonnegative, weight-balanced, and strongly
connected, yet its out-Laplacian fails to be Hermitian (`IsSymm`) and admits non-real complex
eigenvalues. -/
theorem not_isHermitian_directedCycle3_outLaplacian :
    directedCycle3.IsNonnegWeightMatrix ∧ directedCycle3.IsWeightBalanced ∧
      directedCycle3.IsStronglyConnected ∧ ¬ (-directedCycle3.outLaplacian).IsHermitian ∧
      ∃ μ : ℂ, μ.im ≠ 0 ∧ Polynomial.aeval μ (-directedCycle3.outLaplacian).charpoly = 0 := by
  have hprop := directedCycle3_properties
  have hnh : ¬ (-directedCycle3.outLaplacian).IsHermitian := fun h ↦ by
    have hsym := (isSymm_outLaplacian_iff directedCycle3).mp
      (neg_inj.mp (isHermitian_iff_isSymm.mp h))
    exact hprop.2.2.2.1 hsym
  have hchar : (-directedCycle3.outLaplacian).charpoly =
      Polynomial.X * (Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X + Polynomial.C 3) := by
    have heq := neg_outLaplacian_charpoly_fin_three_eq directedCycle3 (-3) 3 0
      (by simp [Matrix.trace_fin_three, outLaplacian_apply, outWeight_def]; norm_num)
      (by simp [outLaplacian_apply, outWeight_def]; norm_num)
      (by simp [Matrix.det_fin_three, outLaplacian_apply, outWeight_def])
    rw [heq]
    simp only [map_neg, map_ofNat, map_zero]
    ring
  let μ : ℂ := ⟨-(3 / 2 : ℝ), Real.sqrt 3 / 2⟩
  refine ⟨hprop.1, hprop.2.1, hprop.2.2.1, hnh, μ, ?_, ?_⟩
  · simp [μ, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3) |>.ne']
  · rw [hchar, map_mul, map_add, map_add, map_pow, map_mul, Polynomial.aeval_X,
      Polynomial.aeval_C]
    simp only [Complex.coe_algebraMap, Complex.ofReal_ofNat]
    have hquad : μ ^ 2 + 3 * μ + 3 = 0 := by
      apply Complex.ext
      · simp only [μ, sq, Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
          Complex.zero_re]
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      · simp only [μ, sq, Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
          Complex.zero_im]
        ring
    rw [hquad, mul_zero]

end Witnesses

end PaperLib.Matrix
