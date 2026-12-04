module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Dimension-Free Two-Matrix Spectral Subsampling via Modified Barrier Functions

This module proves a dimension-free weighted spectral subsampling (BSS-type) theorem for pairs of
positive semidefinite matrix decompositions: given vectors $(u_i)_{i=1}^N \subset \mathbb{C}^m$
forming a Parseval frame $\sum_{i=1}^N u_i u_i^* = I_m$ and vectors
$(z_i)_{i=1}^N \subset \mathbb{C}^M$ satisfying $\sum_{i=1}^N z_i z_i^* \preceq I_M$ and
$\mathrm{tr}(\sum_{i=1}^N z_i z_i^*) \le m$, there exist $10 m$ indices $i_1, \dots, i_{10m}$ and
positive weights $w_1, \dots, w_{10m} > 0$ such that
$$\sum_{j=1}^{10m} w_j u_{i_j} u_{i_j}^* \succ 8 m I_m
  \qquad\text{and}\qquad
  \sum_{j=1}^{10m} w_j z_{i_j} z_{i_j}^* \prec 120 m I_M.$$

Crucially, neither the oversampling factor ($10$) nor the condition-number ratio ($120 / 8 = 15$)
depends on the ambient dimension $M$ or the sample count $N$. This is achieved by replacing the
standard Batson–Spielman–Srivastava upper barrier $\mathrm{tr}((u I_M - A)^{-1})$ with the
dimension-free barrier $\Psi_U(u, A) = \mathrm{tr}(A (u I_M - A)^{-1})$.

## Main definitions

* `PaperLib.Approximation.rankOneMat`: Hermitian rank-one outer product $v v^*$.

## Main results

* `PaperLib.Approximation.exists_weighted_subsampling_two_matrix`: dimension-free two-matrix
  weighted spectral subsampling theorem with $10 m$ weighted atoms and condition ratio $15$.
* `PaperLib.Approximation.exists_weighted_subsampling_of_gram_le`: Gram-matrix corollary for an
  arbitrary positive semidefinite matrix $W \in \mathbb{C}^{N \times N}$ with $0 \preceq W \preceq
  I_N$ and $\mathrm{tr}(W) \le m$.

## References

* J. Batson, D. A. Spielman, and N. Srivastava, *Twice-Ramanujan sparsifiers*, SIAM J. Comput.
  **41** (2012), no. 6, 1704–1721, `doi:10.1137/090772873`.
* M. Dolbeault, D. Krieg, and M. Ullrich, *A sharp upper bound for sampling numbers in $L_2$*,
  Appl. Comput. Harmon. Anal. **63** (2023), 113–134, `doi:10.1016/j.acha.2022.12.001`.
-/

public section

noncomputable section

open Matrix
open scoped ComplexConjugate ComplexOrder

namespace PaperLib.Approximation

/-! ### 1. Rank-one outer products and Hermitian spectral utilities -/

/-- Hermitian rank-one outer product $v v^* \in \mathbb{C}^{n \times n}$. -/
@[expose]
def rankOneMat {n : Type*} (v : n → ℂ) : Matrix n n ℂ :=
  Matrix.vecMulVec v (star v)

/-- Entrywise formula for the rank-one outer product `rankOneMat v`. -/
theorem rankOneMat_apply {n : Type*} (v : n → ℂ) (i j : n) :
    rankOneMat v i j = v i * conj (v j) := rfl

private lemma isHermitian_rankOneMat {n : Type*} (v : n → ℂ) :
    (rankOneMat v).IsHermitian := by
  ext i j
  simp [rankOneMat_apply, mul_comm]

private lemma ofReal_norm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z * z := by
  rw [Complex.ofReal_pow, RCLike.conj_mul]
  rfl

private lemma star_dotProduct_rankOneMat_mulVec {n : Type*} [Fintype n] (v x : n → ℂ) :
    star x ⬝ᵥ (rankOneMat v *ᵥ x) = ((‖star v ⬝ᵥ x‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : star x ⬝ᵥ (rankOneMat v *ᵥ x) = conj (star v ⬝ᵥ x) * (star v ⬝ᵥ x) := by
    simp only [dotProduct, mulVec, rankOneMat_apply, Pi.star_apply, RCLike.star_def,
      map_sum, map_mul, starRingEnd_self_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [h1, ofReal_norm_sq]

/-- Every rank-one outer product $v v^*$ is positive semidefinite. -/
theorem posSemidef_rankOneMat {n : Type*} [Finite n] (v : n → ℂ) :
    (rankOneMat v).PosSemidef := by
  have := Fintype.ofFinite n
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_rankOneMat v, fun x ↦ ?_⟩
  rw [star_dotProduct_rankOneMat_mulVec]
  exact Complex.zero_le_real.mpr (sq_nonneg _)

private lemma trace_rankOneMat_mul {n : Type*} [Fintype n] (v : n → ℂ) (Q : Matrix n n ℂ) :
    (rankOneMat v * Q).trace = star v ⬝ᵥ (Q *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, rankOneMat_apply,
    dotProduct, mulVec, Pi.star_apply, RCLike.star_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma trace_rankOneMat {n : Type*} [Fintype n] (v : n → ℂ) :
    (rankOneMat v).trace = ((∑ i : n, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, rankOneMat_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm, ← ofReal_norm_sq]

private lemma isHermitian_re_dotProduct {n : Type*} [Fintype n] {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (v : n → ℂ) :
    star v ⬝ᵥ (Q *ᵥ v) = (((star v ⬝ᵥ (Q *ᵥ v)).re : ℝ) : ℂ) := by
  have hconj : conj (star v ⬝ᵥ (Q *ᵥ v)) = star v ⬝ᵥ (Q *ᵥ v) := by
    simp only [dotProduct, mulVec, Pi.star_apply, RCLike.star_def, map_sum, map_mul,
      starRingEnd_self_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hji : conj (Q j i) = Q i j := by
      have := congrFun (congrFun hQ i) j
      simpa [Matrix.conjTranspose_apply] using this
    rw [hji]; ring
  exact (Complex.conj_eq_iff_re.mp hconj).symm

private lemma unitary_mul_star {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) : (U : Matrix n n ℂ) * star (U : Matrix n n ℂ) = 1 :=
  Matrix.mem_unitaryGroup_iff.mp U.2

private lemma star_mul_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) : star (U : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp U.2

private lemma unitary_conj_mul {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (A B : Matrix n n ℂ) :
    ((U : Matrix n n ℂ) * A * star (U : Matrix n n ℂ)) *
      ((U : Matrix n n ℂ) * B * star (U : Matrix n n ℂ)) =
      (U : Matrix n n ℂ) * (A * B) * star (U : Matrix n n ℂ) := by
  calc
    ((U : Matrix n n ℂ) * A * star (U : Matrix n n ℂ)) *
        ((U : Matrix n n ℂ) * B * star (U : Matrix n n ℂ))
        = (U : Matrix n n ℂ) * A * (star (U : Matrix n n ℂ) * (U : Matrix n n ℂ)) * B *
            star (U : Matrix n n ℂ) := by simp only [Matrix.mul_assoc]
    _ = (U : Matrix n n ℂ) * (A * B) * star (U : Matrix n n ℂ) := by
      rw [star_mul_unitary U, Matrix.mul_one]; simp only [Matrix.mul_assoc]

private lemma unitary_conj_one {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) :
    (U : Matrix n n ℂ) * (1 : Matrix n n ℂ) * star (U : Matrix n n ℂ) = 1 := by
  rw [Matrix.mul_one, unitary_mul_star]

private lemma unitary_conj_diagonal_inv {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ) (hd : ∀ i, d i ≠ 0) :
    ((U : Matrix n n ℂ) * Matrix.diagonal (fun i ↦ (d i : ℂ)) * star (U : Matrix n n ℂ))⁻¹ =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i ↦ (((d i)⁻¹ : ℝ) : ℂ)) *
        star (U : Matrix n n ℂ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [unitary_conj_mul, Matrix.diagonal_mul_diagonal]
  have h1 : (fun i ↦ (d i : ℂ) * (((d i)⁻¹ : ℝ) : ℂ)) = fun _ ↦ (1 : ℂ) := by
    ext i
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hd i), Complex.ofReal_one]
  rw [h1, Matrix.diagonal_one, unitary_conj_one]

private lemma unitary_conj_add_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (a b : n → ℂ) :
    (U : Matrix n n ℂ) * Matrix.diagonal a * star (U : Matrix n n ℂ) +
      (U : Matrix n n ℂ) * Matrix.diagonal b * star (U : Matrix n n ℂ) =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i ↦ a i + b i) * star (U : Matrix n n ℂ) := by
  rw [← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.diagonal_add]

private lemma unitary_conj_sub_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (a b : n → ℂ) :
    (U : Matrix n n ℂ) * Matrix.diagonal a * star (U : Matrix n n ℂ) -
      (U : Matrix n n ℂ) * Matrix.diagonal b * star (U : Matrix n n ℂ) =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i ↦ a i - b i) * star (U : Matrix n n ℂ) := by
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]

private lemma unitary_conj_smul_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (c : ℂ) (a : n → ℂ) :
    c • ((U : Matrix n n ℂ) * Matrix.diagonal a * star (U : Matrix n n ℂ)) =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i ↦ c * a i) * star (U : Matrix n n ℂ) := by
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  ext i j
  by_cases h : i = j <;> simp [h]

private lemma unitary_conj_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (c : ℂ) :
    c • (1 : Matrix n n ℂ) =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun _ ↦ c) * star (U : Matrix n n ℂ) := by
  conv_lhs => rw [← unitary_conj_one U, ← Matrix.diagonal_one]
  simpa using unitary_conj_smul_diagonal U c (fun _ ↦ (1 : ℂ))

private lemma trace_unitary_conj_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (d : n → ℂ) :
    ((U : Matrix n n ℂ) * Matrix.diagonal d * star (U : Matrix n n ℂ)).trace = ∑ i, d i := by
  rw [Matrix.trace_mul_cycle, star_mul_unitary, Matrix.one_mul, Matrix.trace_diagonal]

private lemma spectral_eq_unitary_conj {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) *
      star (hA.eigenvectorUnitary : Matrix n n ℂ) := by
  simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using hA.spectral_theorem

private lemma posSemidef_unitary_conj_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    ((U : Matrix n n ℂ) * Matrix.diagonal (fun i ↦ (d i : ℂ)) *
      star (U : Matrix n n ℂ)).PosSemidef := by
  have hd_psd : (Matrix.diagonal (fun i ↦ (d i : ℂ))).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ Complex.zero_le_real.mpr (hd i)
  simpa [Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using
    hd_psd.mul_mul_conjTranspose_same (U : Matrix n n ℂ)

private lemma posDef_unitary_conj_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) {d : n → ℝ} (hd : ∀ i, 0 < d i) :
    ((U : Matrix n n ℂ) * Matrix.diagonal (fun i ↦ (d i : ℂ)) *
      star (U : Matrix n n ℂ)).PosDef := by
  have hU_unit : IsUnit (U : Matrix n n ℂ) := by
    exact isUnit_iff_exists_inv.mpr ⟨star (U : Matrix n n ℂ), unitary_mul_star U⟩
  rw [Matrix.IsUnit.posDef_star_right_conjugate_iff hU_unit]
  rw [Matrix.posDef_diagonal_iff]
  intro i
  exact Complex.zero_lt_real.mpr (hd i)

private lemma trace_posSemidef_mul_re_nonneg {n : Type*} [Fintype n]
    {P W : Matrix n n ℂ} (hP : P.PosSemidef) (hW : W.PosSemidef) :
    0 ≤ ((P * W).trace).re := by
  classical
  let U := hP.1.eigenvectorUnitary
  let d := hP.1.eigenvalues
  have hspec : P = (U : Matrix n n ℂ) * Matrix.diagonal (fun i ↦ (d i : ℂ)) *
      star (U : Matrix n n ℂ) := spectral_eq_unitary_conj hP.1
  have htr : (P * W).trace =
      ∑ i : n, (d i : ℂ) * (star (U : Matrix n n ℂ) * W * (U : Matrix n n ℂ)) i i := by
    rw [hspec, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm (U : Matrix n n ℂ)]
    have hassoc : Matrix.diagonal (fun i ↦ (d i : ℂ)) * (star (U : Matrix n n ℂ) * W) *
        (U : Matrix n n ℂ) =
        Matrix.diagonal (fun i ↦ (d i : ℂ)) *
          (star (U : Matrix n n ℂ) * W * (U : Matrix n n ℂ)) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc]
    simp [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
  rw [htr, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hd_nn : 0 ≤ d i := hP.eigenvalues_nonneg i
  have hdiag_nn : 0 ≤ ((star (U : Matrix n n ℂ) * W * (U : Matrix n n ℂ)) i i).re := by
    have hcol : (star (U : Matrix n n ℂ) * W * (U : Matrix n n ℂ)) i i =
        star (fun r ↦ (U : Matrix n n ℂ) r i) ⬝ᵥ (W *ᵥ (fun r ↦ (U : Matrix n n ℂ) r i)) := by
      simp only [Matrix.mul_apply, dotProduct, mulVec, Matrix.star_apply, Pi.star_apply,
        RCLike.star_def, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      ring
    rw [hcol]
    exact hW.re_dotProduct_nonneg _
  rw [Complex.re_ofReal_mul]
  exact mul_nonneg hd_nn hdiag_nn

private lemma trace_mul_le_of_sub_posSemidef {n : Type*} [Fintype n]
    {P Q W : Matrix n n ℂ} (hPQ : (Q - P).PosSemidef) (hW : W.PosSemidef) :
    ((P * W).trace).re ≤ ((Q * W).trace).re := by
  have h := trace_posSemidef_mul_re_nonneg hPQ hW
  rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at h
  linarith

private lemma trace_posSemidef_mul_le_trace {n : Type*} [Fintype n] [DecidableEq n]
    {P W : Matrix n n ℂ} (hP : P.PosSemidef) (hW1 : (1 - W).PosSemidef) :
    ((P * W).trace).re ≤ (P.trace).re := by
  have h := trace_posSemidef_mul_re_nonneg hP hW1
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re] at h
  linarith

/-! ### 2. Sherman–Morrison rank-one inverse and positive-definiteness updates -/

private lemma rankOneMat_mul_rankOneMat {n : Type*} [Fintype n] (v w : n → ℂ) :
    rankOneMat v * rankOneMat w = (star v ⬝ᵥ w) • (Matrix.vecMulVec v (star w)) := by
  ext i j
  simp only [Matrix.mul_apply, rankOneMat_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    dotProduct, Pi.star_apply, RCLike.star_def, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma mat_mul_rankOneMat {n : Type*} [Fintype n] (A : Matrix n n ℂ) (v : n → ℂ) :
    A * rankOneMat v = Matrix.vecMulVec (A *ᵥ v) (star v) := by
  ext i j
  simp only [Matrix.mul_apply, rankOneMat_apply, Matrix.vecMulVec_apply, mulVec, dotProduct,
    Pi.star_apply, RCLike.star_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma rankOneMat_mul_hermitian {n : Type*} [Fintype n] {X : Matrix n n ℂ}
    (hX : X.IsHermitian) (v : n → ℂ) :
    rankOneMat v * X = Matrix.vecMulVec v (star (X *ᵥ v)) := by
  ext i j
  simp only [Matrix.mul_apply, rankOneMat_apply, Matrix.vecMulVec_apply, mulVec, dotProduct,
    Pi.star_apply, RCLike.star_def, map_sum, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hjk : conj (X j k) = X k j := by
    have := congrFun (congrFun hX k) j
    simpa [Matrix.conjTranspose_apply] using this
  rw [hjk]; ring

private lemma sherman_morrison_add {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosDef) (v : n → ℂ) {s : ℝ} (hs : 0 ≤ s) :
    let X := M⁻¹
    let α := (star v ⬝ᵥ (X *ᵥ v)).re
    (M + (s : ℂ) • rankOneMat v).PosDef ∧
    (M + (s : ℂ) • rankOneMat v)⁻¹ =
      X - ((s / (1 + s * α) : ℝ) : ℂ) • rankOneMat (X *ᵥ v) := by
  intro X α
  have hX_pd : X.PosDef := hM.inv
  have hα_nn : 0 ≤ α := hX_pd.posSemidef.re_dotProduct_nonneg v
  have hden_pos : 0 < 1 + s * α := by nlinarith
  have hM_pd_add : (M + (s : ℂ) • rankOneMat v).PosDef :=
    hM.add_posSemidef ((posSemidef_rankOneMat v).smul (Complex.zero_le_real.mpr hs))
  refine ⟨hM_pd_add, Matrix.inv_eq_right_inv ?_⟩
  have hMX : M * X = 1 := Matrix.mul_nonsing_inv M (Matrix.isUnit_iff_isUnit_det M |>.mp hM.isUnit)
  have hMXv : M *ᵥ (X *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, hMX, Matrix.one_mulVec]
  have hα_eq : star v ⬝ᵥ (X *ᵥ v) = (α : ℂ) := isHermitian_re_dotProduct hX_pd.1 v
  have h1 : M * rankOneMat (X *ᵥ v) = Matrix.vecMulVec v (star (X *ᵥ v)) := by
    rw [mat_mul_rankOneMat, hMXv]
  have h2 : rankOneMat v * X = Matrix.vecMulVec v (star (X *ᵥ v)) :=
    rankOneMat_mul_hermitian hX_pd.1 v
  have h3 : rankOneMat v * rankOneMat (X *ᵥ v) = (α : ℂ) • Matrix.vecMulVec v (star (X *ᵥ v)) := by
    rw [rankOneMat_mul_rankOneMat, hα_eq]
  have hc : (s : ℂ) - ((s / (1 + s * α) : ℝ) : ℂ) -
      (s : ℂ) * ((s / (1 + s * α) : ℝ) : ℂ) * (α : ℂ) = 0 := by
    norm_cast
    field_simp [hden_pos.ne']
    ring
  calc
    (M + (s : ℂ) • rankOneMat v) * (X - ((s / (1 + s * α) : ℝ) : ℂ) • rankOneMat (X *ᵥ v))
        = M * X - ((s / (1 + s * α) : ℝ) : ℂ) • (M * rankOneMat (X *ᵥ v)) +
            (s : ℂ) • (rankOneMat v * X) -
            ((s : ℂ) * ((s / (1 + s * α) : ℝ) : ℂ)) • (rankOneMat v * rankOneMat (X *ᵥ v)) := by
          simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_add,
            smul_smul, mul_comm ((s / (1 + s * α) : ℝ) : ℂ) (s : ℂ)]
          abel
    _ = 1 + ((s : ℂ) - ((s / (1 + s * α) : ℝ) : ℂ) -
          (s : ℂ) * ((s / (1 + s * α) : ℝ) : ℂ) * (α : ℂ)) •
          Matrix.vecMulVec v (star (X *ᵥ v)) := by
        rw [hMX, h1, h2, h3, smul_smul]
        simp only [sub_smul]
        abel
    _ = 1 := by rw [hc, zero_smul, add_zero]

private lemma sherman_morrison_sub {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosDef) (v : n → ℂ) {s : ℝ} (hs : 0 ≤ s)
    (hlt : s * (star v ⬝ᵥ (M⁻¹ *ᵥ v)).re < 1) :
    let X := M⁻¹
    let α := (star v ⬝ᵥ (X *ᵥ v)).re
    (M - (s : ℂ) • rankOneMat v).PosDef ∧
    (M - (s : ℂ) • rankOneMat v)⁻¹ =
      X + ((s / (1 - s * α) : ℝ) : ℂ) • rankOneMat (X *ᵥ v) := by
  intro X α
  have hX_pd : X.PosDef := hM.inv
  have hα_nn : 0 ≤ α := hX_pd.posSemidef.re_dotProduct_nonneg v
  have hden_pos : 0 < 1 - s * α := by linarith
  -- Prove `(M - s • rankOneMat v).PosDef` via square root factorization `M = R * R`
  let U := hM.1.eigenvectorUnitary
  let d := hM.1.eigenvalues
  have hd_pos : ∀ i, 0 < d i := hM.eigenvalues_pos
  let R : Matrix n n ℂ :=
    (U : Matrix n n ℂ) * Matrix.diagonal (fun i ↦ (Real.sqrt (d i) : ℂ)) *
      star (U : Matrix n n ℂ)
  let Rinv : Matrix n n ℂ :=
    (U : Matrix n n ℂ) * Matrix.diagonal (fun i ↦ (((Real.sqrt (d i))⁻¹ : ℝ) : ℂ)) *
      star (U : Matrix n n ℂ)
  have hR_herm : R.IsHermitian := by
    have hpd := posDef_unitary_conj_diagonal U (fun i ↦ Real.sqrt_pos.mpr (hd_pos i))
    exact hpd.1
  have hRinv_herm : Rinv.IsHermitian := by
    have hpd := posDef_unitary_conj_diagonal U
      (fun i ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hd_pos i)))
    exact hpd.1
  have hRR : R * R = M := by
    rw [unitary_conj_mul, Matrix.diagonal_mul_diagonal]
    have hsq : (fun i ↦ (Real.sqrt (d i) : ℂ) * (Real.sqrt (d i) : ℂ)) =
        fun i ↦ (d i : ℂ) := by
      ext i
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hd_pos i).le]
    rw [hsq, ← spectral_eq_unitary_conj hM.1]
  have hR_Rinv : R * Rinv = 1 := by
    rw [unitary_conj_mul, Matrix.diagonal_mul_diagonal]
    have h1 : (fun i ↦ (Real.sqrt (d i) : ℂ) * (((Real.sqrt (d i))⁻¹ : ℝ) : ℂ)) =
        fun _ ↦ (1 : ℂ) := by
      ext i
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hd_pos i)).ne',
        Complex.ofReal_one]
    rw [h1, Matrix.diagonal_one, unitary_conj_one]
  have hRinv_R : Rinv * R = 1 := by
    rw [unitary_conj_mul, Matrix.diagonal_mul_diagonal]
    have h1 : (fun i ↦ (((Real.sqrt (d i))⁻¹ : ℝ) : ℂ) * (Real.sqrt (d i) : ℂ)) =
        fun _ ↦ (1 : ℂ) := by
      ext i
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hd_pos i)).ne',
        Complex.ofReal_one]
    rw [h1, Matrix.diagonal_one, unitary_conj_one]
  have hRinv_sq : Rinv * Rinv = X := by
    rw [unitary_conj_mul, Matrix.diagonal_mul_diagonal]
    have hsq : (fun i ↦ (((Real.sqrt (d i))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (d i))⁻¹ : ℝ) : ℂ)) =
        fun i ↦ (((d i)⁻¹ : ℝ) : ℂ) := by
      ext i
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (hd_pos i).le]
    rw [hsq, ← unitary_conj_diagonal_inv U d (fun i ↦ (hd_pos i).ne'),
      ← spectral_eq_unitary_conj hM.1]
  let w : n → ℂ := Rinv *ᵥ v
  have hw_norm_sq : ∑ i : n, ‖w i‖ ^ 2 = α := by
    have h1 : star w ⬝ᵥ w = star v ⬝ᵥ (X *ᵥ v) := by
      have hRinv_star : Rinvᴴ = Rinv := hRinv_herm
      calc
        star w ⬝ᵥ w = (star v ᵥ* Rinvᴴ) ⬝ᵥ (Rinv *ᵥ v) := by
          dsimp only [w]; rw [Matrix.star_mulVec]
        _ = star v ⬝ᵥ (Rinvᴴ *ᵥ (Rinv *ᵥ v)) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = star v ⬝ᵥ ((Rinv * Rinv) *ᵥ v) := by rw [hRinv_star, Matrix.mulVec_mulVec]
        _ = star v ⬝ᵥ (X *ᵥ v) := by rw [hRinv_sq]
    have h2 : (star w ⬝ᵥ w).re = ∑ i : n, ‖w i‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← ofReal_norm_sq, Complex.ofReal_re]
    rw [← h2, h1]
  have hinner_pd : (1 - (s : ℂ) • rankOneMat w).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    have hherm_sw : ((s : ℂ) • rankOneMat w).IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, rankOneMat_apply, smul_eq_mul,
        RCLike.star_def, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
      ring
    refine ⟨Matrix.isHermitian_one.sub hherm_sw, fun y hy ↦ ?_⟩
    have hy_pos : 0 < ∑ i : n, ‖y i‖ ^ 2 := by
      have hex : ∃ i, y i ≠ 0 := Function.ne_iff.mp hy
      obtain ⟨i₀, hi₀⟩ := hex
      exact lt_of_lt_of_le (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hi₀))
        (Finset.single_le_sum (f := fun i ↦ ‖y i‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
    have hcs : ‖star w ⬝ᵥ y‖ ^ 2 ≤ α * (∑ i : n, ‖y i‖ ^ 2) := by
      rw [← hw_norm_sq]
      calc
        ‖star w ⬝ᵥ y‖ ^ 2 = ‖∑ i : n, conj (w i) * y i‖ ^ 2 := rfl
        _ ≤ (∑ i : n, ‖conj (w i) * y i‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ = (∑ i : n, ‖w i‖ * ‖y i‖) ^ 2 := by
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ by rw [norm_mul, RCLike.norm_conj]
        _ ≤ (∑ i : n, ‖w i‖ ^ 2) * (∑ i : n, ‖y i‖ ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hval : star y ⬝ᵥ ((1 - (s : ℂ) • rankOneMat w) *ᵥ y) =
        (((∑ i : n, ‖y i‖ ^ 2) - s * ‖star w ⬝ᵥ y‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
        dotProduct_smul, star_dotProduct_rankOneMat_mulVec, smul_eq_mul]
      have hy_eq : star y ⬝ᵥ y = ((∑ i : n, ‖y i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ ↦ (ofReal_norm_sq (y i)).symm
      rw [hy_eq]; push_cast; rfl
    rw [hval]
    refine Complex.zero_lt_real.mpr ?_
    nlinarith
  have hfact : M - (s : ℂ) • rankOneMat v = R * (1 - (s : ℂ) • rankOneMat w) * star R := by
    have hRstar : star R = R := by simpa [Matrix.star_eq_conjTranspose] using hR_herm.eq
    rw [hRstar, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hRR, Matrix.mul_smul,
      Matrix.smul_mul]
    congr 2
    ext i j
    simp only [Matrix.mul_apply, rankOneMat_apply, Finset.sum_mul]
    have hcol : ∑ k : n, R i k * w k = v i := by
      change (R *ᵥ w) i = v i
      dsimp only [w]; rw [Matrix.mulVec_mulVec, hR_Rinv, Matrix.one_mulVec]
    have hrow : ∑ l : n, conj (w l) * R l j = conj (v j) := by
      have h := congrArg conj (show ∑ l : n, R j l * w l = v j by
        change (R *ᵥ w) j = v j
        dsimp only [w]; rw [Matrix.mulVec_mulVec, hR_Rinv, Matrix.one_mulVec])
      rw [map_sum] at h
      rw [← h]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_mul]
      have hjl : conj (R j l) = R l j := by
        have := congrFun (congrFun hR_herm l) j
        simpa [Matrix.conjTranspose_apply] using this
      rw [hjl, mul_comm]
    symm
    calc
      ∑ l : n, ∑ k : n, R i k * (w k * conj (w l)) * R l j
          = (∑ k : n, R i k * w k) * (∑ l : n, conj (w l) * R l j) := by
        rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      _ = v i * conj (v j) := by rw [hcol, hrow]
  have hR_unit : IsUnit R := isUnit_iff_exists_inv.mpr ⟨Rinv, hR_Rinv⟩
  have hM_pd_sub : (M - (s : ℂ) • rankOneMat v).PosDef := by
    rw [hfact]
    exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hR_unit).mpr hinner_pd
  refine ⟨hM_pd_sub, Matrix.inv_eq_right_inv ?_⟩
  have hMX : M * X = 1 := Matrix.mul_nonsing_inv M (Matrix.isUnit_iff_isUnit_det M |>.mp hM.isUnit)
  have hMXv : M *ᵥ (X *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, hMX, Matrix.one_mulVec]
  have hα_eq : star v ⬝ᵥ (X *ᵥ v) = (α : ℂ) := isHermitian_re_dotProduct hX_pd.1 v
  have h1 : M * rankOneMat (X *ᵥ v) = Matrix.vecMulVec v (star (X *ᵥ v)) := by
    rw [mat_mul_rankOneMat, hMXv]
  have h2 : rankOneMat v * X = Matrix.vecMulVec v (star (X *ᵥ v)) :=
    rankOneMat_mul_hermitian hX_pd.1 v
  have h3 : rankOneMat v * rankOneMat (X *ᵥ v) = (α : ℂ) • Matrix.vecMulVec v (star (X *ᵥ v)) := by
    rw [rankOneMat_mul_rankOneMat, hα_eq]
  have hc : ((s / (1 - s * α) : ℝ) : ℂ) - (s : ℂ) -
      (s : ℂ) * ((s / (1 - s * α) : ℝ) : ℂ) * (α : ℂ) = 0 := by
    norm_cast
    field_simp [hden_pos.ne']
    ring
  calc
    (M - (s : ℂ) • rankOneMat v) * (X + ((s / (1 - s * α) : ℝ) : ℂ) • rankOneMat (X *ᵥ v))
        = M * X + ((s / (1 - s * α) : ℝ) : ℂ) • (M * rankOneMat (X *ᵥ v)) -
            (s : ℂ) • (rankOneMat v * X) -
            ((s : ℂ) * ((s / (1 - s * α) : ℝ) : ℂ)) • (rankOneMat v * rankOneMat (X *ᵥ v)) := by
          simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_sub,
            smul_smul, mul_comm ((s / (1 - s * α) : ℝ) : ℂ) (s : ℂ)]
          abel
    _ = 1 + (((s / (1 - s * α) : ℝ) : ℂ) - (s : ℂ) -
          (s : ℂ) * ((s / (1 - s * α) : ℝ) : ℂ) * (α : ℂ)) •
          Matrix.vecMulVec v (star (X *ᵥ v)) := by
        rw [hMX, h1, h2, h3, smul_smul]
        simp only [sub_smul]
        abel
    _ = 1 := by rw [hc, zero_smul, add_zero]

/-! ### 3. Barrier potential step lemmas -/

/-- Lower barrier step inequality: if `B - ℓ I ≻ 0` with `Φ_L(ℓ, B) = tr((B - ℓ I)⁻¹) ≤ 1 / 2`,
then `B - (ℓ + 1) I ≻ 0`, `Δ_L := Φ_L(ℓ + 1, B) - Φ_L(ℓ, B) > 0`, and
`tr((B - (ℓ + 1) I)⁻²) / Δ_L - tr((B - (ℓ + 1) I)⁻¹) ≥ 1 / 2`. -/
private lemma lower_barrier_step {m : ℕ} (hm : 0 < m) {B : Matrix (Fin m) (Fin m) ℂ} {ℓ : ℝ}
    (hB_pd : (B - (ℓ : ℂ) • 1).PosDef)
    (hΦ : (((B - (ℓ : ℂ) • 1)⁻¹).trace).re ≤ 1 / 2) :
    (B - ((ℓ + 1 : ℝ) : ℂ) • 1).PosDef ∧
    0 < (((B - ((ℓ + 1 : ℝ) : ℂ) • 1)⁻¹).trace).re - (((B - (ℓ : ℂ) • 1)⁻¹).trace).re ∧
    1 / 2 ≤
      ((((B - ((ℓ + 1 : ℝ) : ℂ) • 1)⁻¹ * (B - ((ℓ + 1 : ℝ) : ℂ) • 1)⁻¹).trace).re) /
        ((((B - ((ℓ + 1 : ℝ) : ℂ) • 1)⁻¹).trace).re - (((B - (ℓ : ℂ) • 1)⁻¹).trace).re) -
        (((B - ((ℓ + 1 : ℝ) : ℂ) • 1)⁻¹).trace).re := by
  set M := B - (ℓ : ℂ) • 1
  let U := hB_pd.1.eigenvectorUnitary
  let d := hB_pd.1.eigenvalues
  have hd_pos : ∀ i : Fin m, 0 < d i := hB_pd.eigenvalues_pos
  have hM_spec : M = (U : Matrix (Fin m) (Fin m) ℂ) * Matrix.diagonal (fun i ↦ (d i : ℂ)) *
      star (U : Matrix (Fin m) (Fin m) ℂ) := spectral_eq_unitary_conj hB_pd.1
  have hMinv_spec : M⁻¹ = (U : Matrix (Fin m) (Fin m) ℂ) *
      Matrix.diagonal (fun i ↦ (((d i)⁻¹ : ℝ) : ℂ)) * star (U : Matrix (Fin m) (Fin m) ℂ) := by
    rw [hM_spec]
    exact unitary_conj_diagonal_inv U d (fun i ↦ (hd_pos i).ne')
  have hΦ_eq : (M⁻¹.trace).re = ∑ i : Fin m, (d i)⁻¹ := by
    rw [hMinv_spec, trace_unitary_conj_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_re _
  -- Every eigenvalue of `M` satisfies `2 ≤ d i`, hence `0 < d i - 1`
  have hd_ge2 : ∀ i : Fin m, 2 ≤ d i := fun i ↦ by
    have hle : (d i)⁻¹ ≤ 1 / 2 := by
      calc
        (d i)⁻¹ ≤ ∑ j : Fin m, (d j)⁻¹ :=
          Finset.single_le_sum (fun j _ ↦ inv_nonneg.mpr (hd_pos j).le) (Finset.mem_univ i)
        _ = (M⁻¹.trace).re := hΦ_eq.symm
        _ ≤ 1 / 2 := hΦ
    have hmul := mul_le_mul_of_nonneg_left hle (hd_pos i).le
    rw [mul_inv_cancel₀ (hd_pos i).ne'] at hmul
    linarith
  have hμ_pos : ∀ i : Fin m, 0 < d i - 1 := fun i ↦ by linarith [hd_ge2 i]
  have hM'_eq : B - ((ℓ + 1 : ℝ) : ℂ) • 1 =
      (U : Matrix (Fin m) (Fin m) ℂ) * Matrix.diagonal (fun i ↦ ((d i - 1 : ℝ) : ℂ)) *
        star (U : Matrix (Fin m) (Fin m) ℂ) := by
    have hsub : B - ((ℓ + 1 : ℝ) : ℂ) • 1 = M - 1 := by
      dsimp only [M]; push_cast; rw [add_smul, one_smul, sub_add_eq_sub_sub]
    rw [hsub, hM_spec, ← unitary_conj_one U, ← Matrix.diagonal_one, unitary_conj_sub_diagonal]
    congr 2; ext i; simp
  have hM'_pd : (B - ((ℓ + 1 : ℝ) : ℂ) • 1).PosDef := by
    rw [hM'_eq]; exact posDef_unitary_conj_diagonal U hμ_pos
  have hM'inv_eq : (B - ((ℓ + 1 : ℝ) : ℂ) • 1)⁻¹ =
      (U : Matrix (Fin m) (Fin m) ℂ) * Matrix.diagonal (fun i ↦ (((d i - 1)⁻¹ : ℝ) : ℂ)) *
        star (U : Matrix (Fin m) (Fin m) ℂ) := by
    rw [hM'_eq]; exact unitary_conj_diagonal_inv U (fun i ↦ d i - 1) (fun i ↦ (hμ_pos i).ne')
  have hM'inv2_eq : (B - ((ℓ + 1 : ℝ) : ℂ) • 1)⁻¹ * (B - ((ℓ + 1 : ℝ) : ℂ) • 1)⁻¹ =
      (U : Matrix (Fin m) (Fin m) ℂ) * Matrix.diagonal (fun i ↦ (((d i - 1)⁻¹ ^ 2 : ℝ) : ℂ)) *
        star (U : Matrix (Fin m) (Fin m) ℂ) := by
    rw [hM'inv_eq, unitary_conj_mul, Matrix.diagonal_mul_diagonal]
    congr 2; apply congrArg Matrix.diagonal; funext i; rw [← Complex.ofReal_mul, sq]
  have htrX : (((B - ((ℓ + 1 : ℝ) : ℂ) • 1)⁻¹).trace).re = ∑ i : Fin m, (d i - 1)⁻¹ := by
    rw [hM'inv_eq, trace_unitary_conj_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_re _
  have htrX2 : (((B - ((ℓ + 1 : ℝ) : ℂ) • 1)⁻¹ *
      (B - ((ℓ + 1 : ℝ) : ℂ) • 1)⁻¹).trace).re = ∑ i : Fin m, (d i - 1)⁻¹ ^ 2 := by
    rw [hM'inv2_eq, trace_unitary_conj_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_re _
  have hΔ_eq : (((B - ((ℓ + 1 : ℝ) : ℂ) • 1)⁻¹).trace).re - (M⁻¹.trace).re =
      ∑ i : Fin m, ((d i - 1) * d i)⁻¹ := by
    rw [htrX, hΦ_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 := (hd_pos i).ne'
    have h2 := (hμ_pos i).ne'
    field_simp [h1, h2]; ring
  have hΔ_pos : 0 < (((B - ((ℓ + 1 : ℝ) : ℂ) • 1)⁻¹).trace).re - (M⁻¹.trace).re := by
    rw [hΔ_eq]
    have i₀ : Fin m := ⟨0, hm⟩
    exact lt_of_lt_of_le (inv_pos.mpr (mul_pos (hμ_pos i₀) (hd_pos i₀)))
      (Finset.single_le_sum (fun i _ ↦ inv_nonneg.mpr (mul_pos (hμ_pos i) (hd_pos i)).le)
        (Finset.mem_univ i₀))
  refine ⟨hM'_pd, hΔ_pos, ?_⟩
  -- Key Cauchy–Schwarz bound: `Δ_L ^ 2 ≤ (tr(X^2) - Δ_L) * Φ_L ≤ tr(X^2) - Δ_L`
  set Δ := ∑ i : Fin m, ((d i - 1) * d i)⁻¹
  have hΔ_gt : 0 < Δ := hΔ_eq ▸ hΔ_pos
  have hdiff_eq : (∑ i : Fin m, (d i - 1)⁻¹ ^ 2) - Δ =
      ∑ i : Fin m, ((d i - 1) ^ 2 * d i)⁻¹ := by
    dsimp only [Δ]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 := (hd_pos i).ne'
    have h2 := (hμ_pos i).ne'
    field_simp [h1, h2]; ring
  have hcs : Δ ^ 2 ≤ ((∑ i : Fin m, (d i - 1)⁻¹ ^ 2) - Δ) * (∑ i : Fin m, (d i)⁻¹) := by
    rw [hdiff_eq]
    have hfactor : Δ = ∑ i : Fin m,
        Real.sqrt (((d i - 1) ^ 2 * d i)⁻¹) * Real.sqrt ((d i)⁻¹) := by
      dsimp only [Δ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hd_i := hd_pos i
      have hμ_i := hμ_pos i
      rw [← Real.sqrt_mul (by positivity)]
      have heq : ((d i - 1) ^ 2 * d i)⁻¹ * (d i)⁻¹ = (((d i - 1) * d i)⁻¹) ^ 2 := by
        field_simp [hd_i.ne', hμ_i.ne']
      rw [heq, Real.sqrt_sq (by positivity)]
    rw [hfactor]
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin m ↦ Real.sqrt (((d i - 1) ^ 2 * d i)⁻¹))
      (fun i : Fin m ↦ Real.sqrt ((d i)⁻¹))
    refine h.trans_eq ?_
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by
      have hd_i := hd_pos i; have hμ_i := hμ_pos i; exact Real.sq_sqrt (by positivity)
  have hΦ_le1 : ∑ i : Fin m, (d i)⁻¹ ≤ 1 := by linarith [hΦ_eq]
  have hdiff_nn : 0 ≤ (∑ i : Fin m, (d i - 1)⁻¹ ^ 2) - Δ := by
    rw [hdiff_eq]; exact Finset.sum_nonneg fun i _ ↦ by
      have hd_i := hd_pos i; have hμ_i := hμ_pos i; positivity
  have hsq_le : Δ ^ 2 ≤ (∑ i : Fin m, (d i - 1)⁻¹ ^ 2) - Δ :=
    hcs.trans (mul_le_of_le_one_right hdiff_nn hΦ_le1)
  have hdiv_ge : 1 + Δ ≤ (∑ i : Fin m, (d i - 1)⁻¹ ^ 2) / Δ := by
    rw [le_div_iff₀ hΔ_gt]
    nlinarith
  rw [htrX2, hΔ_eq, htrX]
  have htrX_eq : ∑ i : Fin m, (d i - 1)⁻¹ = Δ + ∑ i : Fin m, (d i)⁻¹ := by
    linarith [hΔ_eq, htrX, hΦ_eq]
  linarith [hΦ_eq, hΦ]

/-- Dimension-free upper barrier step inequality: if `0 ⪯ A`, `u I - A ≻ 0`, `20 m ≤ u`,
`Ψ_U(u, A) = tr(A (u I - A)⁻¹) ≤ t`, `u' = u + 10`, `10 t ≤ u'`, and `0 ⪯ W ⪯ I`, `tr(W) ≤ m`,
then `u' I - A ≻ 0`, `Δ_U := Ψ_U(u, A) - Ψ_U(u', A) ≥ 0`, and
`u' tr(X_U^2 W) / (Δ_U + 1) + tr(X_U W) ≤ 2 / 5`. -/
private lemma upper_barrier_step {m M t : ℕ} (hm : 0 < m)
    {A W : Matrix (Fin M) (Fin M) ℂ} {u : ℝ}
    (hA_psd : A.PosSemidef) (hA_pd : ((u : ℂ) • 1 - A).PosDef)
    (hu_ge : 20 * (m : ℝ) ≤ u) (hu'_t : 10 * (t : ℝ) ≤ u + 10)
    (hΨ : ((A * ((u : ℂ) • 1 - A)⁻¹).trace).re ≤ (t : ℝ))
    (hW_psd : W.PosSemidef) (hW_le1 : (1 - W).PosSemidef) (hW_tr : (W.trace).re ≤ (m : ℝ)) :
    let u' : ℝ := u + 10
    let X := ((u' : ℂ) • 1 - A)⁻¹
    let Δ := ((A * ((u : ℂ) • 1 - A)⁻¹).trace).re - ((A * X).trace).re
    ((u' : ℂ) • 1 - A).PosDef ∧
    0 ≤ Δ ∧
    u' * ((X * X * W).trace).re / (Δ + 1) + ((X * W).trace).re ≤ 2 / 5 := by
  intro u' X Δ
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hu_pos : 0 < u := by linarith
  have hu'_pos : 0 < u' := by dsimp only [u']; linarith
  have hu'_ge20 : 20 * (m : ℝ) ≤ u' := by dsimp only [u']; linarith
  let U := hA_psd.1.eigenvectorUnitary
  let lam := hA_psd.1.eigenvalues
  have hlam_nn : ∀ i : Fin M, 0 ≤ lam i := hA_psd.eigenvalues_nonneg
  have hA_spec : A = (U : Matrix (Fin M) (Fin M) ℂ) * Matrix.diagonal (fun i ↦ (lam i : ℂ)) *
      star (U : Matrix (Fin M) (Fin M) ℂ) := spectral_eq_unitary_conj hA_psd.1
  have huA_spec : (u : ℂ) • 1 - A = (U : Matrix (Fin M) (Fin M) ℂ) *
      Matrix.diagonal (fun i ↦ ((u - lam i : ℝ) : ℂ)) * star (U : Matrix (Fin M) (Fin M) ℂ) := by
    rw [hA_spec, unitary_conj_smul_one U (u : ℂ), unitary_conj_sub_diagonal]
    congr 2; ext i; simp
  have hlam_lt : ∀ i : Fin M, lam i < u := fun i ↦ by
    have hU_unit : IsUnit (U : Matrix (Fin M) (Fin M) ℂ) :=
      isUnit_iff_exists_inv.mpr ⟨star (U : Matrix (Fin M) (Fin M) ℂ), unitary_mul_star U⟩
    have hdiag_pd : (Matrix.diagonal (fun i ↦ ((u - lam i : ℝ) : ℂ))).PosDef := by
      rw [← Matrix.IsUnit.posDef_star_right_conjugate_iff hU_unit, ← huA_spec]
      exact hA_pd
    have h := (Matrix.posDef_diagonal_iff.mp hdiag_pd) i
    have hpos : 0 < u - lam i := Complex.zero_lt_real.mp h
    linarith
  have hu'_sub_pos : ∀ i : Fin M, 0 < u' - lam i := fun i ↦ by
    dsimp only [u']; linarith [hlam_lt i]
  have hu'A_spec : (u' : ℂ) • 1 - A = (U : Matrix (Fin M) (Fin M) ℂ) *
      Matrix.diagonal (fun i ↦ ((u' - lam i : ℝ) : ℂ)) * star (U : Matrix (Fin M) (Fin M) ℂ) := by
    rw [hA_spec, unitary_conj_smul_one U (u' : ℂ), unitary_conj_sub_diagonal]
    congr 2; ext i; simp
  have hu'A_pd : ((u' : ℂ) • 1 - A).PosDef := by
    rw [hu'A_spec]; exact posDef_unitary_conj_diagonal U hu'_sub_pos
  have hX_spec : X = (U : Matrix (Fin M) (Fin M) ℂ) *
      Matrix.diagonal (fun i ↦ (((u' - lam i)⁻¹ : ℝ) : ℂ)) *
      star (U : Matrix (Fin M) (Fin M) ℂ) := by
    dsimp only [X]; rw [hu'A_spec]
    exact unitary_conj_diagonal_inv U (fun i ↦ u' - lam i) (fun i ↦ (hu'_sub_pos i).ne')
  have hX2_spec : X * X = (U : Matrix (Fin M) (Fin M) ℂ) *
      Matrix.diagonal (fun i ↦ (((u' - lam i)⁻¹ ^ 2 : ℝ) : ℂ)) *
      star (U : Matrix (Fin M) (Fin M) ℂ) := by
    rw [hX_spec, unitary_conj_mul, Matrix.diagonal_mul_diagonal]
    congr 2; apply congrArg Matrix.diagonal; funext i; rw [← Complex.ofReal_mul, sq]
  have hAX_spec : A * X = (U : Matrix (Fin M) (Fin M) ℂ) *
      Matrix.diagonal (fun i ↦ ((lam i / (u' - lam i) : ℝ) : ℂ)) *
      star (U : Matrix (Fin M) (Fin M) ℂ) := by
    rw [hA_spec, hX_spec, unitary_conj_mul, Matrix.diagonal_mul_diagonal]
    congr 2; apply congrArg Matrix.diagonal; funext i; rw [← Complex.ofReal_mul, div_eq_mul_inv]
  have hAuinv_spec : A * ((u : ℂ) • 1 - A)⁻¹ = (U : Matrix (Fin M) (Fin M) ℂ) *
      Matrix.diagonal (fun i ↦ ((lam i / (u - lam i) : ℝ) : ℂ)) *
      star (U : Matrix (Fin M) (Fin M) ℂ) := by
    have hinv : ((u : ℂ) • 1 - A)⁻¹ = (U : Matrix (Fin M) (Fin M) ℂ) *
        Matrix.diagonal (fun i ↦ (((u - lam i)⁻¹ : ℝ) : ℂ)) *
        star (U : Matrix (Fin M) (Fin M) ℂ) := by
      rw [huA_spec]
      exact unitary_conj_diagonal_inv U (fun i ↦ u - lam i) (fun i ↦ (sub_pos.mpr (hlam_lt i)).ne')
    rw [hinv, hA_spec, unitary_conj_mul, Matrix.diagonal_mul_diagonal]
    congr 2; apply congrArg Matrix.diagonal; funext i; rw [← Complex.ofReal_mul, div_eq_mul_inv]
  have hΨu_eq : ((A * ((u : ℂ) • 1 - A)⁻¹).trace).re = ∑ i : Fin M, lam i / (u - lam i) := by
    rw [hAuinv_spec, trace_unitary_conj_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_re _
  have hΨu'_eq : ((A * X).trace).re = ∑ i : Fin M, lam i / (u' - lam i) := by
    rw [hAX_spec, trace_unitary_conj_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_re _
  have hΔ_eq : Δ = ∑ i : Fin M, 10 * lam i / ((u - lam i) * (u' - lam i)) := by
    dsimp only [Δ]; rw [hΨu_eq, hΨu'_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : u - lam i ≠ 0 := (sub_pos.mpr (hlam_lt i)).ne'
    have h2 : u' - lam i ≠ 0 := (hu'_sub_pos i).ne'
    dsimp only [u'] at h2 ⊢; field_simp [h1, h2]; ring
  have hΔ_nn : 0 ≤ Δ := by
    rw [hΔ_eq]
    refine Finset.sum_nonneg fun i _ ↦ div_nonneg (mul_nonneg (by norm_num) (hlam_nn i))
      (mul_pos (sub_pos.mpr (hlam_lt i)) (hu'_sub_pos i)).le
  refine ⟨hu'A_pd, hΔ_nn, ?_⟩
  -- Part A: `u' * tr(X^2 W) ≤ m / u' + (1 / 5) * Δ`
  let Q1 : Matrix (Fin M) (Fin M) ℂ :=
    (U : Matrix (Fin M) (Fin M) ℂ) *
      Matrix.diagonal (fun i ↦ ((lam i / (u' - lam i) ^ 2 : ℝ) : ℂ)) *
      star (U : Matrix (Fin M) (Fin M) ℂ)
  have hQ1_psd : Q1.PosSemidef := posSemidef_unitary_conj_diagonal U
    (fun i ↦ div_nonneg (hlam_nn i) (sq_nonneg _))
  have hmajor1 : (((u'⁻¹ : ℝ) : ℂ) • 1 + (2 : ℂ) • Q1 - (u' : ℂ) • (X * X)).PosSemidef := by
    have heq : ((u'⁻¹ : ℝ) : ℂ) • 1 + (2 : ℂ) • Q1 - (u' : ℂ) • (X * X) =
        (U : Matrix (Fin M) (Fin M) ℂ) *
          Matrix.diagonal (fun i ↦ ((u'⁻¹ + 2 * (lam i / (u' - lam i) ^ 2) -
            u' * (u' - lam i)⁻¹ ^ 2 : ℝ) : ℂ)) *
          star (U : Matrix (Fin M) (Fin M) ℂ) := by
      dsimp only [Q1]
      rw [hX2_spec, unitary_conj_smul_one U ((u'⁻¹ : ℝ) : ℂ), unitary_conj_smul_diagonal,
        unitary_conj_smul_diagonal, unitary_conj_add_diagonal, unitary_conj_sub_diagonal]
      congr 2; ext i; push_cast; rfl
    rw [heq]
    refine posSemidef_unitary_conj_diagonal U fun i ↦ ?_
    have h2 := (hu'_sub_pos i).ne'
    have hident : u'⁻¹ + 2 * (lam i / (u' - lam i) ^ 2) - u' * (u' - lam i)⁻¹ ^ 2 =
        lam i ^ 2 / (u' * (u' - lam i) ^ 2) := by
      field_simp [hu'_pos.ne', h2]; ring
    rw [hident]; positivity
  have htrQ1_le : 10 * (Q1.trace).re ≤ Δ := by
    rw [hΔ_eq]
    have htrQ1 : (Q1.trace).re = ∑ i : Fin M, lam i / (u' - lam i) ^ 2 := by
      dsimp only [Q1]; rw [trace_unitary_conj_diagonal, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_re _
    rw [htrQ1, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hlt : u - lam i ≤ u' - lam i := by dsimp only [u']; linarith
    have h1 : 0 < u - lam i := sub_pos.mpr (hlam_lt i)
    have h2 : 0 < u' - lam i := hu'_sub_pos i
    rw [mul_div_assoc', div_le_div_iff₀ (sq_pos_of_pos h2) (mul_pos h1 h2)]
    nlinarith [hlam_nn i]
  have hterm1_num : u' * ((X * X * W).trace).re ≤ (m : ℝ) / u' + (2 / 10) * Δ := by
    have hle := trace_mul_le_of_sub_posSemidef hmajor1 hW_psd
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
      Complex.add_re, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hle
    have h2re : ((2 : ℂ) * (Q1 * W).trace).re = 2 * ((Q1 * W).trace).re := by
      simp
    rw [h2re] at hle
    have hQ1W : ((Q1 * W).trace).re ≤ (Q1.trace).re :=
      trace_posSemidef_mul_le_trace hQ1_psd hW_le1
    have hm1 : u'⁻¹ * (W.trace).re ≤ (m : ℝ) / u' := by
      rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hW_tr (inv_nonneg.mpr hu'_pos.le)
    linarith
  have hterm1 : u' * ((X * X * W).trace).re / (Δ + 1) ≤ 1 / 4 := by
    have hdiv1 : (m : ℝ) / u' ≤ 1 / 20 := by
      rw [div_le_div_iff₀ hu'_pos (by norm_num)]; linarith
    have hnum : u' * ((X * X * W).trace).re ≤ (1 / 20) * (Δ + 1) + (2 / 10) * (Δ + 1) := by
      linarith
    rw [div_le_iff₀ (by linarith)]
    linarith
  -- Part B: `tr(X W) ≤ m / u' + Ψ_U(u', A) / u' ≤ 1 / 20 + 1 / 10 = 3 / 20`
  have hAX_psd : (A * X).PosSemidef := by
    rw [hAX_spec]
    exact posSemidef_unitary_conj_diagonal U (fun i ↦ div_nonneg (hlam_nn i) (hu'_sub_pos i).le)
  have hX_split : X = ((u'⁻¹ : ℝ) : ℂ) • 1 + ((u'⁻¹ : ℝ) : ℂ) • (A * X) := by
    rw [hAX_spec, hX_spec, unitary_conj_smul_one U ((u'⁻¹ : ℝ) : ℂ), unitary_conj_smul_diagonal,
      unitary_conj_add_diagonal]
    congr 2; apply congrArg Matrix.diagonal; funext i
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add]
    congr 1
    have h2 := (hu'_sub_pos i).ne'
    have h1 := hu'_pos.ne'
    field_simp [h1, h2]; ring
  have hterm2 : ((X * W).trace).re ≤ 3 / 20 := by
    rw [hX_split, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Complex.add_re,
      smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    have hAXW : ((A * X * W).trace).re ≤ ((A * X).trace).re :=
      trace_posSemidef_mul_le_trace hAX_psd hW_le1
    have hΨ'_le : ((A * X).trace).re ≤ (t : ℝ) := by linarith
    have h1 : u'⁻¹ * (W.trace).re ≤ 1 / 20 := by
      have : u'⁻¹ * (W.trace).re ≤ u'⁻¹ * (m : ℝ) :=
        mul_le_mul_of_nonneg_left hW_tr (inv_nonneg.mpr hu'_pos.le)
      refine this.trans ?_
      rw [inv_mul_eq_div, div_le_div_iff₀ hu'_pos (by norm_num)]; linarith
    have h2 : u'⁻¹ * ((A * X * W).trace).re ≤ 1 / 10 := by
      have : u'⁻¹ * ((A * X * W).trace).re ≤ u'⁻¹ * (t : ℝ) :=
        mul_le_mul_of_nonneg_left (hAXW.trans hΨ'_le) (inv_nonneg.mpr hu'_pos.le)
      refine this.trans ?_
      rw [inv_mul_eq_div, div_le_div_iff₀ hu'_pos (by norm_num)]; linarith
    linarith
  linarith

/-! ### 4. Dimension-free two-matrix weighted BSS spectral subsampling theorem -/

/-- **Dimension-free two-matrix weighted spectral subsampling theorem**:
for any $m \ge 1$, $M, N \in \mathbb{N}$, frame vectors $u_1, \dots, u_N \in \mathbb{C}^m$ with
$\sum_{i=1}^N u_i u_i^* = I_m$, and vectors $z_1, \dots, z_N \in \mathbb{C}^M$ with
$\sum_{i=1}^N z_i z_i^* \preceq I_M$ and $\sum_{i=1}^N \|z_i\|_2^2 \le m$, there exist $10 m$
indices `idx : Fin (10 * m) → Fin N` and positive weights `w : Fin (10 * m) → ℝ` such that
$$\sum_{j=1}^{10m} w_j u_{i_j} u_{i_j}^* \succ 8 m I_m
  \qquad\text{and}\qquad
  \sum_{j=1}^{10m} w_j z_{i_j} z_{i_j}^* \prec 120 m I_M.$$ -/
theorem exists_weighted_subsampling_two_matrix {m M N : ℕ} (hm : 0 < m)
    (u : Fin N → (Fin m → ℂ)) (z : Fin N → (Fin M → ℂ))
    (hu : ∑ i : Fin N, rankOneMat (u i) = 1)
    (hz_le : (1 - ∑ i : Fin N, rankOneMat (z i)).PosSemidef)
    (hz_tr : (∑ i : Fin N, ∑ r : Fin M, ‖z i r‖ ^ 2) ≤ (m : ℝ)) :
    ∃ (idx : Fin (10 * m) → Fin N) (w : Fin (10 * m) → ℝ),
      (∀ j : Fin (10 * m), 0 < w j) ∧
      ((∑ j : Fin (10 * m), (w j : ℂ) • rankOneMat (u (idx j))) -
        ((8 * (m : ℝ) : ℝ) : ℂ) • 1).PosDef ∧
      (((120 * (m : ℝ) : ℝ) : ℂ) • 1 -
        ∑ j : Fin (10 * m), (w j : ℂ) • rankOneMat (z (idx j))).PosDef := by
  classical
  set W : Matrix (Fin M) (Fin M) ℂ := ∑ i : Fin N, rankOneMat (z i)
  have hW_psd : W.PosSemidef := by
    have hsum : ∀ s : Finset (Fin N), (∑ i ∈ s, rankOneMat (z i)).PosSemidef := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using Matrix.PosSemidef.zero
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (posSemidef_rankOneMat (z a)).add ih
    exact hsum Finset.univ
  have hW_tr : (W.trace).re ≤ (m : ℝ) := by
    have htr : (W.trace).re = ∑ i : Fin N, ∑ r : Fin M, ‖z i r‖ ^ 2 := by
      dsimp only [W]
      rw [Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [trace_rankOneMat, Complex.ofReal_re]
    rwa [htr]
  -- Induction on step count `t : ℕ`
  have hind : ∀ t : ℕ,
      ∃ (idx : Fin t → Fin N) (w : Fin t → ℝ),
        (∀ j : Fin t, 0 < w j) ∧
        let B := ∑ j : Fin t, (w j : ℂ) • rankOneMat (u (idx j))
        let A := ∑ j : Fin t, (w j : ℂ) • rankOneMat (z (idx j))
        let ℓ : ℝ := -(2 * (m : ℝ)) + (t : ℝ)
        let u_b : ℝ := 20 * (m : ℝ) + 10 * (t : ℝ)
        A.PosSemidef ∧
        (B - (ℓ : ℂ) • 1).PosDef ∧
        (((B - (ℓ : ℂ) • 1)⁻¹).trace).re ≤ 1 / 2 ∧
        ((u_b : ℂ) • 1 - A).PosDef ∧
        ((A * ((u_b : ℂ) • 1 - A)⁻¹).trace).re ≤ (t : ℝ) := by
    intro t
    induction t with
    | zero =>
      refine ⟨Fin.elim0, Fin.elim0, fun j ↦ j.elim0, ?_⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, add_zero, mul_zero,
        zero_sub, sub_zero, zero_mul, Matrix.trace_zero, Complex.zero_re, le_refl, and_true]
      have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
      have h20m_pos : (0 : ℝ) < 20 * (m : ℝ) := by positivity
      have hB0_eq : -(((-(2 * (m : ℝ)) : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) =
          ((2 * (m : ℝ) : ℝ) : ℂ) • 1 := by simp
      have hB0_pd : (-(((-(2 * (m : ℝ)) : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ))).PosDef := by
        rw [hB0_eq]
        exact Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr h2m_pos)
      have hB0_inv : (-(((-(2 * (m : ℝ)) : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)))⁻¹ =
          (((2 * (m : ℝ))⁻¹ : ℝ) : ℂ) • 1 := by
        rw [hB0_eq]
        refine Matrix.inv_eq_right_inv ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
        have h1 : ((2 * (m : ℝ) : ℝ) : ℂ) * (((2 * (m : ℝ))⁻¹ : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, mul_inv_cancel₀ h2m_pos.ne', Complex.ofReal_one]
        rw [h1, one_smul]
      have hΦ0 : (((-(((-(2 * (m : ℝ)) : ℝ) : ℂ) •
          (1 : Matrix (Fin m) (Fin m) ℂ)))⁻¹).trace).re ≤ 1 / 2 := by
        rw [hB0_inv, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
          Complex.re_ofReal_mul, Complex.natCast_re]
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
        field_simp [hm_ne]
        exact le_rfl
      have hA0_pd : (((20 * (m : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosDef :=
        Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr h20m_pos)
      exact ⟨Matrix.PosSemidef.zero, hB0_pd, hΦ0, hA0_pd⟩
    | succ t ih =>
      obtain ⟨idx, w, hw_pos, hA_psd, hB_pd, hΦ, hA_pd, hΨ⟩ := ih
      set B := ∑ j : Fin t, (w j : ℂ) • rankOneMat (u (idx j))
      set A := ∑ j : Fin t, (w j : ℂ) • rankOneMat (z (idx j))
      set ℓ : ℝ := -(2 * (m : ℝ)) + (t : ℝ)
      set u_b : ℝ := 20 * (m : ℝ) + 10 * (t : ℝ)
      set ℓ' : ℝ := ℓ + 1
      set u' : ℝ := u_b + 10
      obtain ⟨hB'_pd, hΔL_pos, hL_sum_ge⟩ := lower_barrier_step hm hB_pd hΦ
      obtain ⟨hA'_pd, hΔU_nn, hU_sum_le⟩ := upper_barrier_step hm hA_psd hA_pd
        (by dsimp only [u_b]; linarith) (by dsimp only [u_b]; linarith) hΨ hW_psd hz_le hW_tr
      set XL := (B - (ℓ' : ℂ) • 1)⁻¹
      set XU := ((u' : ℂ) • 1 - A)⁻¹
      set ΔL : ℝ := (XL.trace).re - (((B - (ℓ : ℂ) • 1)⁻¹).trace).re
      set ΔU : ℝ := ((A * ((u_b : ℂ) • 1 - A)⁻¹).trace).re - ((A * XU).trace).re
      have hXL_pd : XL.PosDef := hB'_pd.inv
      have hXU_pd : XU.PosDef := hA'_pd.inv
      let Lfun : Fin N → ℝ := fun i ↦
        (star (u i) ⬝ᵥ ((XL * XL) *ᵥ (u i))).re / ΔL - (star (u i) ⬝ᵥ (XL *ᵥ (u i))).re
      let Ufun : Fin N → ℝ := fun i ↦
        u' * (star (z i) ⬝ᵥ ((XU * XU) *ᵥ (z i))).re / (ΔU + 1) +
          (star (z i) ⬝ᵥ (XU *ᵥ (z i))).re
      have hsumL : ∑ i : Fin N, Lfun i = ((XL * XL).trace).re / ΔL - (XL.trace).re := by
        dsimp only [Lfun]
        rw [Finset.sum_sub_distrib, ← Finset.sum_div]
        have htr1 : ∑ i : Fin N, (star (u i) ⬝ᵥ ((XL * XL) *ᵥ (u i))).re =
            ((XL * XL).trace).re := by
          have : ∑ i : Fin N, (star (u i) ⬝ᵥ ((XL * XL) *ᵥ (u i))) = (XL * XL).trace := by
            simp_rw [← trace_rankOneMat_mul]
            rw [← Matrix.trace_sum, ← Finset.sum_mul, hu, Matrix.one_mul]
          rw [← Complex.re_sum, this]
        have htr2 : ∑ i : Fin N, (star (u i) ⬝ᵥ (XL *ᵥ (u i))).re = (XL.trace).re := by
          have : ∑ i : Fin N, (star (u i) ⬝ᵥ (XL *ᵥ (u i))) = XL.trace := by
            simp_rw [← trace_rankOneMat_mul]
            rw [← Matrix.trace_sum, ← Finset.sum_mul, hu, Matrix.one_mul]
          rw [← Complex.re_sum, this]
        rw [htr1, htr2]
      have hsumU : ∑ i : Fin N, Ufun i =
          u' * ((XU * XU * W).trace).re / (ΔU + 1) + ((XU * W).trace).re := by
        dsimp only [Ufun]
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
        have htr1 : ∑ i : Fin N, (star (z i) ⬝ᵥ ((XU * XU) *ᵥ (z i))).re =
            ((XU * XU * W).trace).re := by
          have : ∑ i : Fin N, (star (z i) ⬝ᵥ ((XU * XU) *ᵥ (z i))) = (XU * XU * W).trace := by
            simp_rw [← trace_rankOneMat_mul]
            rw [← Matrix.trace_sum, ← Finset.sum_mul, Matrix.trace_mul_comm]
          rw [← Complex.re_sum, this]
        have htr2 : ∑ i : Fin N, (star (z i) ⬝ᵥ (XU *ᵥ (z i))).re = ((XU * W).trace).re := by
          have : ∑ i : Fin N, (star (z i) ⬝ᵥ (XU *ᵥ (z i))) = (XU * W).trace := by
            simp_rw [← trace_rankOneMat_mul]
            rw [← Matrix.trace_sum, ← Finset.sum_mul, Matrix.trace_mul_comm]
          rw [← Complex.re_sum, this]
        rw [htr1, htr2]
      -- Since `∑ Ufun i ≤ 2/5 < 1/2 ≤ ∑ Lfun i`, pick `i₀ : Fin N` with `Ufun i₀ < Lfun i₀`
      have hsum_lt : ∑ i : Fin N, Ufun i < ∑ i : Fin N, Lfun i := by
        rw [hsumL, hsumU]; linarith
      have hex_i : ∃ i₀ : Fin N, Ufun i₀ < Lfun i₀ := by
        by_contra hall
        push Not at hall
        have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hall i
        linarith
      obtain ⟨i₀, hi₀⟩ := hex_i
      have hXU2_psd : (XU * XU).PosSemidef := by
        have h := Matrix.posSemidef_conjTranspose_mul_self XU
        simpa [hXU_pd.1.eq] using h
      have hU_nn : 0 ≤ Ufun i₀ := by
        dsimp only [Ufun]
        have h1 : 0 ≤ (star (z i₀) ⬝ᵥ ((XU * XU) *ᵥ (z i₀))).re :=
          hXU2_psd.re_dotProduct_nonneg (z i₀)
        have h2 : 0 ≤ (star (z i₀) ⬝ᵥ (XU *ᵥ (z i₀))).re :=
          hXU_pd.posSemidef.re_dotProduct_nonneg (z i₀)
        have hu'_pos : 0 < u' := by dsimp only [u', u_b]; positivity
        positivity
      have hL_pos : 0 < Lfun i₀ := lt_of_le_of_lt hU_nn hi₀
      set s : ℝ := (Lfun i₀)⁻¹
      have hs_pos : 0 < s := inv_pos.mpr hL_pos
      have hs_inv : s⁻¹ = Lfun i₀ := inv_inv _
      -- Check lower Sherman–Morrison update
      obtain ⟨hB_new_pd, hB_new_inv⟩ := sherman_morrison_add hB'_pd (u i₀) hs_pos.le
      have hB_new_eq : (B + (s : ℂ) • rankOneMat (u i₀)) - (ℓ' : ℂ) • 1 =
          (B - (ℓ' : ℂ) • 1) + (s : ℂ) • rankOneMat (u i₀) := by abel
      have hΦ_new : ((((B + (s : ℂ) • rankOneMat (u i₀)) - (ℓ' : ℂ) • 1)⁻¹).trace).re ≤ 1 / 2 := by
        rw [hB_new_eq, hB_new_inv, Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re,
          smul_eq_mul, Complex.re_ofReal_mul]
        have htr_r1 : ((rankOneMat (XL *ᵥ (u i₀))).trace).re =
            (star (u i₀) ⬝ᵥ ((XL * XL) *ᵥ (u i₀))).re := by
          have h1 : (rankOneMat (XL *ᵥ (u i₀))).trace = star (XL *ᵥ (u i₀)) ⬝ᵥ (XL *ᵥ (u i₀)) := by
            rw [trace_rankOneMat]
            simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ofReal_norm_sq _
          have h2 : star (XL *ᵥ (u i₀)) ⬝ᵥ (XL *ᵥ (u i₀)) =
              star (u i₀) ⬝ᵥ ((XL * XL) *ᵥ (u i₀)) := by
            rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hXL_pd.1.eq, Matrix.mulVec_mulVec]
          rw [h1, h2]
        rw [htr_r1]
        set αL := (star (u i₀) ⬝ᵥ (XL *ᵥ (u i₀))).re
        set βL := (star (u i₀) ⬝ᵥ ((XL * XL) *ᵥ (u i₀))).re
        have hαL_nn : 0 ≤ αL := hXL_pd.posSemidef.re_dotProduct_nonneg (u i₀)
        have hdenL_pos : 0 < 1 + s * αL := by nlinarith
        have hstepL : ΔL ≤ s / (1 + s * αL) * βL := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hdenL_pos]
          have hLs : ΔL * (s⁻¹ + αL) = βL := by
            rw [hs_inv]; dsimp only [Lfun, αL, βL]
            field_simp [hΔL_pos.ne']; ring
          have hmul := congrArg (s * ·) hLs
          have hcancel : s * (ΔL * (s⁻¹ + αL)) = ΔL * (1 + s * αL) := by
            field_simp [hs_pos.ne']
          linarith
        have hXL_tr : (XL.trace).re = (((B - (ℓ : ℂ) • 1)⁻¹).trace).re + ΔL := by
          dsimp only [ΔL]; ring
        linarith
      -- Check upper Sherman–Morrison update
      set αU := (star (z i₀) ⬝ᵥ (XU *ᵥ (z i₀))).re
      set βU := (star (z i₀) ⬝ᵥ ((XU * XU) *ᵥ (z i₀))).re
      have hαU_nn : 0 ≤ αU := hXU_pd.posSemidef.re_dotProduct_nonneg (z i₀)
      have hβU_nn : 0 ≤ βU := hXU2_psd.re_dotProduct_nonneg (z i₀)
      have hu'_pos : 0 < u' := by dsimp only [u', u_b]; positivity
      have hsαU_lt : s * αU < 1 := by
        have hαU_lt : αU < Lfun i₀ := by
          have : αU ≤ Ufun i₀ := by
            dsimp only [Ufun, αU]
            linarith [div_nonneg (mul_nonneg hu'_pos.le hβU_nn) (show 0 ≤ ΔU + 1 by linarith)]
          linarith
        have hmul := mul_lt_mul_of_pos_left hαU_lt hs_pos
        rwa [inv_mul_cancel₀ hL_pos.ne'] at hmul
      obtain ⟨hA_new_pd, hA_new_inv⟩ := sherman_morrison_sub hA'_pd (z i₀) hs_pos.le hsαU_lt
      have hA_new_eq : (u' : ℂ) • 1 - (A + (s : ℂ) • rankOneMat (z i₀)) =
          ((u' : ℂ) • 1 - A) - (s : ℂ) • rankOneMat (z i₀) := by abel
      have hA_new_psd : (A + (s : ℂ) • rankOneMat (z i₀)).PosSemidef :=
        hA_psd.add ((posSemidef_rankOneMat (z i₀)).smul (Complex.zero_le_real.mpr hs_pos.le))
      have hΨ_new : (((A + (s : ℂ) • rankOneMat (z i₀)) *
          ((u' : ℂ) • 1 - (A + (s : ℂ) • rankOneMat (z i₀)))⁻¹).trace).re ≤ ((t + 1 : ℕ) : ℝ) := by
        -- Use identity `Q * (u' I - Q)⁻¹ = u' * (u' I - Q)⁻¹ - I` for both `A` and `A + s z z*`
        have hid_old : A * XU = (u' : ℂ) • XU - 1 := by
          have h1 : ((u' : ℂ) • 1 - A) * XU = 1 :=
            Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hA'_pd.isUnit)
          rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] at h1
          exact eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp h1).symm
        have hid_new : (A + (s : ℂ) • rankOneMat (z i₀)) *
            ((u' : ℂ) • 1 - (A + (s : ℂ) • rankOneMat (z i₀)))⁻¹ =
            (u' : ℂ) • ((u' : ℂ) • 1 - (A + (s : ℂ) • rankOneMat (z i₀)))⁻¹ - 1 := by
          have hpd : ((u' : ℂ) • 1 - (A + (s : ℂ) • rankOneMat (z i₀))).PosDef := by
            rw [hA_new_eq]; exact hA_new_pd
          have h1 : ((u' : ℂ) • 1 - (A + (s : ℂ) • rankOneMat (z i₀))) *
              ((u' : ℂ) • 1 - (A + (s : ℂ) • rankOneMat (z i₀)))⁻¹ = 1 :=
            Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hpd.isUnit)
          rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] at h1
          exact eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp h1).symm
        have hA_new_inv' : ((u' : ℂ) • 1 - A - (s : ℂ) • rankOneMat (z i₀))⁻¹ =
            XU + ((s / (1 - s * αU) : ℝ) : ℂ) • rankOneMat (XU *ᵥ z i₀) := hA_new_inv
        have hdiff_new : (A + (s : ℂ) • rankOneMat (z i₀)) *
            ((u' : ℂ) • 1 - (A + (s : ℂ) • rankOneMat (z i₀)))⁻¹ =
            A * XU + ((u' * (s / (1 - s * αU)) : ℝ) : ℂ) • rankOneMat (XU *ᵥ (z i₀)) := by
          rw [hid_new, hA_new_eq, hA_new_inv', smul_add, smul_smul, add_sub_right_comm, ← hid_old,
            Complex.ofReal_mul]
        rw [hdiff_new, Matrix.trace_add, Matrix.trace_smul, Complex.add_re, smul_eq_mul,
          Complex.re_ofReal_mul]
        have htr_r1 : ((rankOneMat (XU *ᵥ (z i₀))).trace).re = βU := by
          have h1 : (rankOneMat (XU *ᵥ (z i₀))).trace = star (XU *ᵥ (z i₀)) ⬝ᵥ (XU *ᵥ (z i₀)) := by
            rw [trace_rankOneMat]
            simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ofReal_norm_sq _
          have h2 : star (XU *ᵥ (z i₀)) ⬝ᵥ (XU *ᵥ (z i₀)) =
              star (z i₀) ⬝ᵥ ((XU * XU) *ᵥ (z i₀)) := by
            rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hXU_pd.1.eq, Matrix.mulVec_mulVec]
          rw [h1, h2]
        rw [htr_r1]
        have hdenU_pos : 0 < 1 - s * αU := by linarith
        have hstepU : u' * (s / (1 - s * αU)) * βU ≤ ΔU + 1 := by
          rw [show u' * (s / (1 - s * αU)) * βU = (u' * s * βU) / (1 - s * αU) by ring,
            div_le_iff₀ hdenU_pos]
          have hUs : u' * βU / (ΔU + 1) ≤ s⁻¹ - αU := by
            rw [hs_inv]; dsimp only [Ufun, αU, βU] at hi₀; linarith
          have hmul := mul_le_mul_of_nonneg_left hUs (by linarith : 0 ≤ ΔU + 1)
          rw [mul_div_cancel₀ _ (by linarith : ΔU + 1 ≠ 0)] at hmul
          have hmul2 := mul_le_mul_of_nonneg_left hmul hs_pos.le
          have hs_simp : s * ((ΔU + 1) * (s⁻¹ - αU)) = (ΔU + 1) * (1 - s * αU) := by
            field_simp [hs_pos.ne']
          linarith
        have hAX_tr : ((A * XU).trace).re = ((A * ((u_b : ℂ) • 1 - A)⁻¹).trace).re - ΔU := by
          dsimp only [ΔU]; ring
        push_cast; linarith
      -- Assemble `Fin (t + 1)` tuple via `Fin.snoc`
      let idx' : Fin (t + 1) → Fin N := Fin.snoc (α := fun _ ↦ Fin N) idx i₀
      let w' : Fin (t + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) w s
      refine ⟨idx', w', fun j ↦ ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun k ↦ ?_) j
        · simpa [w'] using hs_pos
        · simpa [w'] using hw_pos k
      · have hB_sum : ∑ j : Fin (t + 1), (w' j : ℂ) • rankOneMat (u (idx' j)) =
            B + (s : ℂ) • rankOneMat (u i₀) := by
          rw [Fin.sum_univ_castSucc]; simp [B, idx', w']
        have hA_sum : ∑ j : Fin (t + 1), (w' j : ℂ) • rankOneMat (z (idx' j)) =
            A + (s : ℂ) • rankOneMat (z i₀) := by
          rw [Fin.sum_univ_castSucc]; simp [A, idx', w']
        have hℓ_eq : -(2 * (m : ℝ)) + ((t + 1 : ℕ) : ℝ) = ℓ' := by
          dsimp only [ℓ', ℓ]; push_cast; ring
        have hu_eq : 20 * (m : ℝ) + 10 * ((t + 1 : ℕ) : ℝ) = u' := by
          dsimp only [u', u_b]; push_cast; ring
        rw [hB_sum, hA_sum, hℓ_eq, hu_eq]
        refine ⟨hA_new_psd, ?_, hΦ_new, ?_, hΨ_new⟩
        · rwa [hB_new_eq]
        · rwa [hA_new_eq]
  obtain ⟨idx, w, hw_pos, _, hB_pd, _, hA_pd, _⟩ := hind (10 * m)
  refine ⟨idx, w, hw_pos, ?_, ?_⟩
  · have h8 : -(2 * (m : ℝ)) + ((10 * m : ℕ) : ℝ) = 8 * (m : ℝ) := by push_cast; ring
    rwa [h8] at hB_pd
  · have h120 : 20 * (m : ℝ) + 10 * ((10 * m : ℕ) : ℝ) = 120 * (m : ℝ) := by push_cast; ring
    rwa [h120] at hA_pd

/-- **Gram-matrix corollary of two-matrix weighted spectral subsampling**: given a Parseval frame
`u : Fin N → (Fin m → ℂ)` ($\sum_i u_i u_i^* = I_m$) and a positive semidefinite Gram matrix
$W \in \mathbb{C}^{N \times N}$ satisfying $0 \preceq W \preceq I_N$ and
$\mathrm{tr}(W) \le m$, there exist $10 m$ indices `idx : Fin (10 * m) → Fin N` and positive
weights `w : Fin (10 * m) → ℝ` such that
1. $\sum_{j=1}^{10m} w_j u_{i_j} u_{i_j}^* \succ 8 m I_m$, and
2. for every vector $y \in \mathbb{C}^N$ in the range of $W$ — in fact for every
   $c \in \mathbb{C}^N$, setting $v = W^{1/2} c$,
   $\sum_{j=1}^{10m} w_j |(W^{1/2} c)_{i_j}|^2 \le 120 m \|c\|_2^2$,
   and equivalently the weighted subsampled Gram matrix
   $D_w^{1/2} W D_w^{1/2}$ satisfies $\sum_{j=1}^{10m} w_j z_{i_j} z_{i_j}^* \prec 120 m I_N$
   for the spectral square root $Z = W^{1/2}$ ($z_i = Z(\cdot, i)$). -/
theorem exists_weighted_subsampling_of_gram_le {m N : ℕ} (hm : 0 < m)
    (u : Fin N → (Fin m → ℂ)) (hu : ∑ i : Fin N, rankOneMat (u i) = 1)
    {W : Matrix (Fin N) (Fin N) ℂ} (hW_psd : W.PosSemidef) (hW_le : (1 - W).PosSemidef)
    (hW_tr : (W.trace).re ≤ (m : ℝ)) :
    ∃ (idx : Fin (10 * m) → Fin N) (w : Fin (10 * m) → ℝ),
      (∀ j : Fin (10 * m), 0 < w j) ∧
      ((∑ j : Fin (10 * m), (w j : ℂ) • rankOneMat (u (idx j))) -
        ((8 * (m : ℝ) : ℝ) : ℂ) • 1).PosDef ∧
      ∀ a : Fin (10 * m) → ℂ,
        (∑ j : Fin (10 * m), ∑ k : Fin (10 * m),
          conj (a j) * a k * ((Real.sqrt (w j) * Real.sqrt (w k) : ℝ) : ℂ) *
            W (idx j) (idx k)).re ≤
          120 * (m : ℝ) * ∑ j : Fin (10 * m), ‖a j‖ ^ 2 := by
  let U := hW_psd.1.eigenvectorUnitary
  let d := hW_psd.1.eigenvalues
  have hd_nn : ∀ i : Fin N, 0 ≤ d i := hW_psd.eigenvalues_nonneg
  let Z : Matrix (Fin N) (Fin N) ℂ :=
    (U : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal (fun i ↦ (Real.sqrt (d i) : ℂ)) *
      star (U : Matrix (Fin N) (Fin N) ℂ)
  have hZ_herm : Z.IsHermitian :=
    (posSemidef_unitary_conj_diagonal U (fun i ↦ Real.sqrt_nonneg (d i))).1
  have hZZ : Z * Z = W := by
    rw [unitary_conj_mul, Matrix.diagonal_mul_diagonal]
    have hsq : (fun i ↦ (Real.sqrt (d i) : ℂ) * (Real.sqrt (d i) : ℂ)) = fun i ↦ (d i : ℂ) := by
      ext i; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hd_nn i)]
    rw [hsq, ← spectral_eq_unitary_conj hW_psd.1]
  let z : Fin N → (Fin N → ℂ) := fun i r ↦ Z r i
  have hsum_z : ∑ i : Fin N, rankOneMat (z i) = W := by
    rw [← hZZ]
    ext r s
    simp only [Matrix.sum_apply, rankOneMat_apply, z, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have his : conj (Z s i) = Z i s := by
      have := congrFun (congrFun hZ_herm i) s
      simpa [Matrix.conjTranspose_apply] using this
    rw [his]
  have hz_tr : (∑ i : Fin N, ∑ r : Fin N, ‖z i r‖ ^ 2) ≤ (m : ℝ) := by
    have htr : ∑ i : Fin N, ∑ r : Fin N, ‖z i r‖ ^ 2 = (W.trace).re := by
      rw [← hsum_z, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [trace_rankOneMat, Complex.ofReal_re]
    rwa [htr]
  obtain ⟨idx, w, hw_pos, hB_pd, hA_pd⟩ :=
    exists_weighted_subsampling_two_matrix hm u z hu (hsum_z ▸ hW_le) hz_tr
  refine ⟨idx, w, hw_pos, hB_pd, fun a ↦ ?_⟩
  -- Define `v = ∑ j, a j * √(w j) • z (idx j) ∈ ℂ^N`; then LHS = ‖v‖^2 = (v* v).re!
  -- Better: use operator norm symmetry `‖S‖ = ‖S*‖`: `‖∑ j, √(w j) a j z_{i_j}‖^2 ≤ 120 m ‖a‖^2`!
  let y : Fin N → ℂ := fun r ↦ ∑ j : Fin (10 * m), a j * (Real.sqrt (w j) : ℂ) * z (idx j) r
  have hlhs_eq : (∑ j : Fin (10 * m), ∑ k : Fin (10 * m),
      conj (a j) * a k * ((Real.sqrt (w j) * Real.sqrt (w k) : ℝ) : ℂ) *
        W (idx j) (idx k)).re = ∑ r : Fin N, ‖y r‖ ^ 2 := by
    have hW_entry : ∀ i₁ i₂ : Fin N, W i₁ i₂ = ∑ r : Fin N, conj (z i₁ r) * z i₂ r := fun i₁ i₂ ↦ by
      rw [← hZZ, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hir : conj (Z r i₁) = Z i₁ r := by
        have := congrFun (congrFun hZ_herm i₁) r
        simpa [Matrix.conjTranspose_apply] using this
      rw [hir]
    have hcomplex : (∑ j : Fin (10 * m), ∑ k : Fin (10 * m),
        conj (a j) * a k * ((Real.sqrt (w j) * Real.sqrt (w k) : ℝ) : ℂ) *
          W (idx j) (idx k)) = ((∑ r : Fin N, ‖y r‖ ^ 2 : ℝ) : ℂ) := by
      simp_rw [hW_entry, Finset.mul_sum]
      conv_lhs =>
        arg 2; ext j
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      simp only [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [ofReal_norm_sq (y r)]
      dsimp only [y]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
      ring
    rw [hcomplex, Complex.ofReal_re]
  rw [hlhs_eq]
  -- Bound `∑ r, ‖y r‖ ^ 2` via Cauchy–Schwarz against `A ≺ 120 m I`
  have hy_inner : ∑ r : Fin N, ‖y r‖ ^ 2 =
      (∑ j : Fin (10 * m), a j * ((Real.sqrt (w j) : ℝ) : ℂ) *
        (star y ⬝ᵥ z (idx j))).re := by
    have hc : ((∑ r : Fin N, ‖y r‖ ^ 2 : ℝ) : ℂ) =
        ∑ j : Fin (10 * m), a j * (Real.sqrt (w j) : ℂ) * (star y ⬝ᵥ z (idx j)) := by
      have h1 : ((∑ r : Fin N, ‖y r‖ ^ 2 : ℝ) : ℂ) = star y ⬝ᵥ y := by
        simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ofReal_norm_sq (y r)
      rw [h1]
      simp only [dotProduct, y, Pi.star_apply, RCLike.star_def, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [← hc, Complex.ofReal_re]
  set S_y : ℝ := ∑ r : Fin N, ‖y r‖ ^ 2
  by_cases hSy0 : S_y = 0
  · rw [hSy0]; positivity
  · have hSy_pos : 0 < S_y :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hSy0)
    have hA_bound : ∑ j : Fin (10 * m), w j * ‖star y ⬝ᵥ z (idx j)‖ ^ 2 ≤ 120 * (m : ℝ) * S_y := by
      have h : 0 ≤ (star y ⬝ᵥ (((120 * (m : ℝ) : ℝ) : ℂ) • 1 -
          ∑ j : Fin (10 * m), (w j : ℂ) • rankOneMat (z (idx j))) *ᵥ y).re :=
        hA_pd.posSemidef.re_dotProduct_nonneg y
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
        Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul] at h
      have hy_re : (star y ⬝ᵥ y).re = S_y := by
        simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum, S_y]
        refine Finset.sum_congr rfl fun r _ ↦ by
          rw [← ofReal_norm_sq, Complex.ofReal_re]
      have hAy_re : (star y ⬝ᵥ ((∑ j : Fin (10 * m),
          (w j : ℂ) • rankOneMat (z (idx j))) *ᵥ y)).re =
          ∑ j : Fin (10 * m), w j * ‖star y ⬝ᵥ z (idx j)‖ ^ 2 := by
        rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul,
          star_dotProduct_rankOneMat_mulVec, Complex.ofReal_re]
        congr 1
        have hsym : ‖star (z (idx j)) ⬝ᵥ y‖ = ‖star y ⬝ᵥ z (idx j)‖ := by
          have hc : conj (star (z (idx j)) ⬝ᵥ y) = star y ⬝ᵥ z (idx j) := by
            simp only [dotProduct, Pi.star_apply, RCLike.star_def, map_sum, map_mul,
              starRingEnd_self_apply]
            refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
          rw [← hc, RCLike.norm_conj]
        rw [hsym]
      rw [hy_re, hAy_re] at h
      linarith
    have hcs_sq : S_y ^ 2 ≤
        (∑ j : Fin (10 * m), ‖a j‖ ^ 2) *
          (∑ j : Fin (10 * m), w j * ‖star y ⬝ᵥ z (idx j)‖ ^ 2) := by
      have hle : S_y ≤ ∑ j : Fin (10 * m), ‖a j‖ * (Real.sqrt (w j) * ‖star y ⬝ᵥ z (idx j)‖) := by
        calc
          S_y = (∑ j : Fin (10 * m), a j * (Real.sqrt (w j) : ℂ) * (star y ⬝ᵥ z (idx j))).re :=
            hy_inner
          _ ≤ ‖∑ j : Fin (10 * m), a j * (Real.sqrt (w j) : ℂ) * (star y ⬝ᵥ z (idx j))‖ :=
            Complex.re_le_norm _
          _ ≤ ∑ j : Fin (10 * m), ‖a j * (Real.sqrt (w j) : ℂ) * (star y ⬝ᵥ z (idx j))‖ :=
            norm_sum_le _ _
          _ = ∑ j : Fin (10 * m), ‖a j‖ * (Real.sqrt (w j) * ‖star y ⬝ᵥ z (idx j)‖) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
      calc
        S_y ^ 2 ≤ (∑ j : Fin (10 * m), ‖a j‖ * (Real.sqrt (w j) * ‖star y ⬝ᵥ z (idx j)‖)) ^ 2 :=
          pow_le_pow_left₀ hSy_pos.le hle 2
        _ ≤ (∑ j : Fin (10 * m), ‖a j‖ ^ 2) *
              (∑ j : Fin (10 * m), (Real.sqrt (w j) * ‖star y ⬝ᵥ z (idx j)‖) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ = (∑ j : Fin (10 * m), ‖a j‖ ^ 2) *
              (∑ j : Fin (10 * m), w j * ‖star y ⬝ᵥ z (idx j)‖ ^ 2) := by
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_pow, Real.sq_sqrt (hw_pos j).le]
    have hS_sq : S_y * S_y ≤ (120 * (m : ℝ) * ∑ j : Fin (10 * m), ‖a j‖ ^ 2) * S_y := by
      have h1 := hcs_sq.trans (mul_le_mul_of_nonneg_left hA_bound
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      linarith [show S_y ^ 2 = S_y * S_y by ring]
    exact le_of_mul_le_mul_right hS_sq hSy_pos

end PaperLib.Approximation
