/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SeveralComplexVariables.ProperBallMap.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Topology.Maps.Proper.Basic

import PaperLib.Analysis.SeveralComplexVariables.ProperBallMap.InvariantPeak
import PaperLib.Analysis.SeveralComplexVariables.BallMapPolarization
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unitary Diagonalization, Finiteness, and Boundary Root Multiplicity

This module establishes the spectral, metric-packing, and one-variable boundary root-multiplicity
foundations for classifying the unitary invariant subgroup
`PaperLib.ProperBallMap.unitaryInvariantSubgroup f` of a rational proper holomorphic ball map:

1. **Unitary spectral diagonalization** (`exists_unitary_conj_diagonal`): every unitary matrix in
   `Matrix.unitaryGroup (Fin n) ℂ` is unitarily conjugate to a diagonal matrix with unit-norm
   diagonal entries.
2. **Finiteness** (`finite_unitaryInvariantSubgroup_of_isRationalProperBallMap`): restricting `f`
   to eigenlines bounds the orders of all non-trivial eigenvalues of elements of
   `unitaryInvariantSubgroup f`, separating group elements in Frobenius norm and forcing finiteness.
3. **Boundary root-multiplicity obstruction** (`not_norm_le_of_sq_sub_dvd_ball`): univariate
   polynomials `a ≠ b` with `a(1) = 1` and `(X - 1) ^ 2 ∣ (a - b)` cannot satisfy `‖b(w)‖ ≤ ‖a(w)‖`
   across the open unit disc.

## Main results

* `PaperLib.SeveralComplexVariables.exists_unitary_conj_diagonal`: unitary diagonalization over `ℂ`.
* `PaperLib.SeveralComplexVariables.finite_unitaryInvariantSubgroup_of_isRationalProperBallMap`:
  finiteness of `PaperLib.ProperBallMap.unitaryInvariantSubgroup f`.
* `PaperLib.SeveralComplexVariables.not_norm_le_of_sq_sub_dvd_ball`: univariate boundary
  root-multiplicity obstruction on the unit disc.

## References

* J. A. Cima and T. J. Suffridge, *Boundary behavior of rational proper maps*, Duke Math. J. **60**
  (1990), no. 1, 135–138.
* D. Lichtblau, *Invariant proper holomorphic maps between balls*, Indiana Univ. Math. J. **41**
  (1992), no. 1, 213–231.
* J. P. D'Angelo, *Several Complex Variables and the Geometry of Real Hypersurfaces*, CRC Press,
  Boca Raton, FL, 1992.
-/

public section

open Filter Function Metric Set Topology
open scoped ComplexConjugate InnerProductSpace Matrix Polynomial

namespace PaperLib.SeveralComplexVariables

open PaperLib.ProperBallMap

/-! ### 1. Unitary spectral diagonalization -/

section UnitaryDiagonalization

private lemma inv_val_eq_star {m : ℕ} (B : Matrix.unitaryGroup (Fin m) ℂ) :
    (B⁻¹ : Matrix.unitaryGroup (Fin m) ℂ).1 = star B.1 := by
  have h1 : B.1 * star B.1 = 1 := Matrix.mem_unitaryGroup_iff.mp B.2
  have h2 : (B⁻¹ : Matrix.unitaryGroup (Fin m) ℂ).1 * B.1 = 1 :=
    congrArg Subtype.val (inv_mul_cancel B)
  calc
    (B⁻¹ : Matrix.unitaryGroup (Fin m) ℂ).1
      = (B⁻¹ : Matrix.unitaryGroup (Fin m) ℂ).1 * (B.1 * star B.1) := by rw [h1, mul_one]
    _ = ((B⁻¹ : Matrix.unitaryGroup (Fin m) ℂ).1 * B.1) * star B.1 := by rw [Matrix.mul_assoc]
    _ = star B.1 := by rw [h2, one_mul]

/-- Every unitary matrix `U : Matrix.unitaryGroup (Fin n) ℂ` is unitarily conjugate to a diagonal
matrix whose diagonal entries have norm `1`. -/
theorem exists_unitary_conj_diagonal :
    ∀ {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ),
      ∃ (P : Matrix.unitaryGroup (Fin n) ℂ) (d : Fin n → ℂ),
        (∀ i, ‖d i‖ = 1) ∧ (MulAut.conj P U).1 = Matrix.diagonal d
  | 0, U => by
    refine ⟨1, Fin.elim0, fun i ↦ Fin.elim0 i, ?_⟩
    ext i j
    exact Fin.elim0 i
  | n + 1, U => by
    let e₀ : EuclideanSpace ℂ (Fin (n + 1)) := EuclideanSpace.single 0 1
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    have : Nontrivial (EuclideanSpace ℂ (Fin (n + 1))) :=
      ⟨e₀, 0, fun h0 ↦ by simp [h0] at he₀_norm⟩
    let T : Module.End ℂ (EuclideanSpace ℂ (Fin (n + 1))) :=
      (unitaryLinearIsometryEquiv U).toLinearEquiv.toLinearMap
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
    obtain ⟨v, hv_mem, hv_ne⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (Module.End.hasEigenvalue_iff.mp hμ)
    have hv_eig : unitaryLinearIsometryEquiv U v = μ • v :=
      Module.End.mem_eigenspace_iff.mp hv_mem
    have hv_norm_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv_ne
    let v₀ : EuclideanSpace ℂ (Fin (n + 1)) := ((‖v‖ : ℂ)⁻¹) • v
    have hv₀_norm : ‖v₀‖ = 1 := by
      dsimp only [v₀]
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v),
        inv_mul_cancel₀ hv_norm_ne]
    have hv₀_eig : unitaryLinearIsometryEquiv U v₀ = μ • v₀ := by
      dsimp only [v₀]
      rw [map_smul, hv_eig, smul_comm]
    have hμ_norm : ‖μ‖ = 1 := by
      have h1 : ‖v₀‖ = ‖μ • v₀‖ := by
        rw [← (unitaryLinearIsometryEquiv U).norm_map v₀, hv₀_eig]
      rwa [hv₀_norm, norm_smul, hv₀_norm, mul_one, eq_comm] at h1
    obtain ⟨ι, hι_orth⟩ := exists_linearIsometry_orthogonal_single n v₀
    let b : Fin (n + 1) → EuclideanSpace ℂ (Fin (n + 1)) :=
      Fin.cons v₀ (fun j ↦ ι (EuclideanSpace.single j 1))
    have hb_inner : ∀ i j : Fin (n + 1), ⟪b i, b j⟫_ℂ = if i = j then 1 else 0 := by
      intro i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · refine Fin.cases ?_ (fun j' ↦ ?_) j
        · simp [b, inner_self_eq_norm_sq_to_K, hv₀_norm]
        · simp [b, hι_orth, (Fin.succ_ne_zero j').symm]
      · refine Fin.cases ?_ (fun j' ↦ ?_) j
        · have horth := congrArg (starRingEnd ℂ) (hι_orth (EuclideanSpace.single i' 1))
          rw [inner_conj_symm, map_zero] at horth
          simp [b, horth]
        · simp only [b, Fin.cons_succ, ι.inner_map_map, Fin.succ_inj]
          rw [PiLp.inner_apply]
          simp only [PiLp.single_apply, RCLike.inner_apply]
          by_cases hij : i' = j'
          · subst hij; simp
          · simp [hij]
    let B_mat : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun r c ↦ b c r
    have hB_mem : B_mat ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff']
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply, ← hb_inner i j, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, RCLike.inner_apply]
      simp only [B_mat, Matrix.of_apply]
      exact mul_comm _ _
    let B : Matrix.unitaryGroup (Fin (n + 1)) ℂ := ⟨B_mat, hB_mem⟩
    let M : Matrix.unitaryGroup (Fin (n + 1)) ℂ := B⁻¹ * U * B
    have hM_col0 : ∀ i : Fin (n + 1), M.1 i 0 = if i = 0 then μ else 0 := by
      intro i
      have hM_val : M.1 = star B_mat * U.1 * B_mat := by
        change (B⁻¹ * U * B).1 = _
        change (B⁻¹ : Matrix.unitaryGroup (Fin (n + 1)) ℂ).1 * U.1 * B.1 = _
        rw [inv_val_eq_star B]
      rw [hM_val, Matrix.mul_assoc, Matrix.mul_apply]
      have hUb0 : ∀ k : Fin (n + 1), (U.1 * B_mat) k 0 = μ * v₀ k := fun k ↦ by
        rw [Matrix.mul_apply]
        have h1 : ∑ c : Fin (n + 1), U.1 k c * B_mat c 0 =
            unitaryLinearIsometryEquiv U v₀ k := by
          simp [unitaryLinearIsometryEquiv_apply, Matrix.mulVec, dotProduct, B_mat, b]
        rw [h1, hv₀_eig, PiLp.smul_apply, smul_eq_mul]
      have hsum : ∑ k : Fin (n + 1), (star B_mat) i k * (U.1 * B_mat) k 0 = μ * ⟪b i, b 0⟫_ℂ := by
        rw [PiLp.inner_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hb0 : b 0 = v₀ := rfl
        rw [hUb0 k, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, RCLike.inner_apply,
          hb0]
        simp only [B_mat, Matrix.of_apply]
        change star (b i k) * (μ * v₀ k) = μ * (v₀ k * star (b i k))
        ring
      rw [hsum, hb_inner i 0]
      split_ifs <;> ring
    have hM_row0 : ∀ j : Fin n, M.1 0 j.succ = 0 := by
      have hMM : (M.1 * star M.1) 0 0 = 1 := by
        rw [Matrix.mem_unitaryGroup_iff.mp M.2, Matrix.one_apply_eq]
      rw [Matrix.mul_apply, Fin.sum_univ_succ] at hMM
      have h00_re : (M.1 0 0 * (star M.1) 0 0).re = 1 := by
        rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, hM_col0 0]
        simp only [↓reduceIte]
        change (μ * (starRingEnd ℂ) μ).re = 1
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ_norm, one_pow, Complex.ofReal_re]
      have hre := congrArg Complex.re hMM
      rw [Complex.add_re, h00_re, Complex.one_re, Complex.re_sum] at hre
      have hterm_eq : ∀ k : Fin n, (M.1 0 k.succ * (star M.1) k.succ 0).re = ‖M.1 0 k.succ‖ ^ 2 :=
        fun k ↦ by
          rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
          change (M.1 0 k.succ * (starRingEnd ℂ) (M.1 0 k.succ)).re = _
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      simp_rw [hterm_eq] at hre
      have hsum_zero : ∑ k : Fin n, ‖M.1 0 k.succ‖ ^ 2 = 0 := by linarith
      intro j
      have hj0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg ‖M.1 0 k.succ‖)).mp
        hsum_zero j (Finset.mem_univ j)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj0)
    let U'_mat : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ M.1 i.succ j.succ
    have hU'_mem : U'_mat ∈ Matrix.unitaryGroup (Fin n) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff']
      ext i j
      have hMM : (star M.1 * M.1) i.succ j.succ =
          (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i.succ j.succ := by
        rw [Matrix.mem_unitaryGroup_iff'.mp M.2]
      rw [Matrix.mul_apply, Fin.sum_univ_succ] at hMM
      have h0 : (star M.1) i.succ 0 * M.1 0 j.succ = 0 := by rw [hM_row0 j, mul_zero]
      have h1_eq : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i.succ j.succ =
          (1 : Matrix (Fin n) (Fin n) ℂ) i j := by simp [Matrix.one_apply, Fin.succ_inj]
      rw [h0, zero_add, h1_eq] at hMM
      rw [Matrix.mul_apply, ← hMM]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
      simp [U'_mat]
    obtain ⟨P', d', hd'_norm, hP'_diag⟩ := exists_unitary_conj_diagonal ⟨U'_mat, hU'_mem⟩
    let P_lift_mat : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      Matrix.of fun i j ↦ Fin.cases (Fin.cases 1 (fun _ ↦ 0) j)
        (fun i' ↦ Fin.cases 0 (fun j' ↦ P'.1 i' j') j) i
    have hP_lift_mem : P_lift_mat ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [P_lift_mat]
      · simp [P_lift_mat, (Fin.succ_ne_zero j').symm]
      · simp [P_lift_mat, Fin.succ_ne_zero i']
      · simp only [P_lift_mat, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.cases_zero,
          Fin.cases_succ, star_zero, zero_mul, zero_add, Fin.succ_inj]
        have hP'u : (P'.1ᴴ * P'.1) i' j' = (1 : Matrix _ _ ℂ) i' j' := by
          rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp P'.2]
        simpa [Matrix.mul_apply, Matrix.one_apply] using hP'u
    let P_lift : Matrix.unitaryGroup (Fin (n + 1)) ℂ := ⟨P_lift_mat, hP_lift_mem⟩
    refine ⟨P_lift * B⁻¹, Fin.cons μ d', Fin.cases hμ_norm hd'_norm, ?_⟩
    have hconj_eq : MulAut.conj (P_lift * B⁻¹) U = MulAut.conj P_lift M := by
      change (P_lift * B⁻¹) * U * (P_lift * B⁻¹)⁻¹ = P_lift * (B⁻¹ * U * B) * P_lift⁻¹
      group
    rw [hconj_eq]
    have hPl_M_Pl : (MulAut.conj P_lift M).1 = P_lift_mat * M.1 * P_lift_matᴴ := by
      change (P_lift * M * P_lift⁻¹).1 = _
      change P_lift.1 * M.1 * (P_lift⁻¹ : Matrix.unitaryGroup (Fin (n + 1)) ℂ).1 = _
      rw [inv_val_eq_star P_lift, Matrix.star_eq_conjTranspose]
    rw [hPl_M_Pl]
    have hP'_eq : P'.1 * U'_mat * P'.1ᴴ = Matrix.diagonal d' := by
      have h1 : (MulAut.conj P' ⟨U'_mat, hU'_mem⟩).1 = P'.1 * U'_mat * P'.1ᴴ := by
        change P'.1 * U'_mat * (P'⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).1 = _
        rw [inv_val_eq_star P', Matrix.star_eq_conjTranspose]
      exact h1.symm.trans hP'_diag
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [Matrix.mul_apply, Fin.sum_univ_succ, P_lift_mat, hM_col0 0]
    · simp [Matrix.mul_apply, Fin.sum_univ_succ, P_lift_mat, hM_row0,
        Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero j').symm]
    · have hMc : ∀ k : Fin n, M.1 k.succ 0 = 0 := fun k ↦ by
        simp [hM_col0 k.succ, Fin.succ_ne_zero k]
      simp [Matrix.mul_apply, Fin.sum_univ_succ, P_lift_mat, hMc]
    · have hij := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ ↦ X i' j') hP'_eq
      simpa [Matrix.mul_apply, Fin.sum_univ_succ, P_lift_mat, Matrix.diagonal_apply,
        Fin.succ_inj, U'_mat] using hij

end UnitaryDiagonalization

/-! ### 2. Finiteness of rational unitary invariant subgroups -/

section Finiteness

private lemma norm_mulVec_le_frobenius {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin n)) (hv : ‖v‖ = 1) :
    ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ≤
      ‖WithLp.toLp 2
        (fun p : Fin (n * n) ↦ A (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)‖ := by
  let wA : EuclideanSpace ℂ (Fin (n * n)) :=
    WithLp.toLp 2 (fun p : Fin (n * n) ↦ A (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
  have hrow : ∀ i : Fin n, ‖(A *ᵥ v.ofLp) i‖ ^ 2 ≤ ∑ j : Fin n, ‖A i j‖ ^ 2 := fun i ↦ by
    let r_vec : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun j ↦ star (A i j))
    have hinner : ⟪r_vec, v⟫_ℂ = (A *ᵥ v.ofLp) i := by
      rw [PiLp.inner_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change v j * (starRingEnd ℂ) (star (A i j)) = A i j * v j
      have hss : (starRingEnd ℂ) (star (A i j)) = A i j := star_star (A i j)
      rw [hss, mul_comm]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) r_vec v
    rw [hinner, hv, mul_one] at hcs
    have hrsq : ‖r_vec‖ ^ 2 = ∑ j : Fin n, ‖A i j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ‖star (A i j)‖ ^ 2 = ‖A i j‖ ^ 2
      rw [norm_star]
    have hsq : ‖(A *ᵥ v.ofLp) i‖ ^ 2 ≤ ‖r_vec‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hcs 2
    exact hsq.trans_eq hrsq
  have hsum_A : ‖wA‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact (Fintype.sum_equiv finProdFinEquiv.symm _
      (fun ij : Fin n × Fin n ↦ ‖A ij.1 ij.2‖ ^ 2) (fun _ ↦ rfl)).trans
      (Fintype.sum_prod_type _)
  have hAv_sq : ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ^ 2 ≤ ‖wA‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, hsum_A]
    exact Finset.sum_le_sum fun i _ ↦ hrow i
  nlinarith [norm_nonneg (WithLp.toLp 2 (A *ᵥ v.ofLp)), norm_nonneg wA]

private lemma line_poly_natDegree_le {n : ℕ} (v : EuclideanSpace ℂ (Fin n))
    (p : MvPolynomial (Fin n) ℂ) :
    (MvPolynomial.aeval (fun i ↦ Polynomial.C (v i) * Polynomial.X) p).natDegree ≤
      p.totalDegree := by
  classical
  let φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ[X] :=
    MvPolynomial.aeval (fun i ↦ Polynomial.C (v i) * Polynomial.X)
  change (φ p).natDegree ≤ p.totalDegree
  conv_lhs => rw [p.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦ ?_
  have hprod : ∏ i : Fin n, (Polynomial.C (v i) * Polynomial.X) ^ s i =
      Polynomial.C (∏ i : Fin n, v i ^ s i) * Polynomial.X ^ (∑ i : Fin n, s i) := by
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_prod Polynomial.C]
    congr 1
    exact Finset.prod_congr rfl fun _ _ ↦ Polynomial.C_pow.symm
  have hmon : φ (MvPolynomial.monomial s (p.coeff s)) =
      Polynomial.C (p.coeff s * ∏ i : Fin n, v i ^ s i) *
        Polynomial.X ^ (∑ i : Fin n, s i) := by
    dsimp only [φ]
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Polynomial.algebraMap_eq,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod]
    simp_rw [map_pow, MvPolynomial.aeval_X]
    rw [hprod, ← mul_assoc, ← Polynomial.C_mul]
  rw [hmon]
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  have hdeg := MvPolynomial.le_totalDegree hs
  rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hdeg

/-- **Finiteness of rational unitary invariant subgroups**: if `f` maps `Metric.ball 0 1` properly
into `Metric.ball 0 1` and is rational without poles on `Metric.ball 0 1`, then
`unitaryInvariantSubgroup f` is finite. -/
theorem finite_unitaryInvariantSubgroup_of_isRationalProperBallMap {n N : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin N)}
    (_hf_holo : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    (hf_prop : IsProperMap (hf.restrict f (Metric.ball 0 1) (Metric.ball 0 1)))
    (hf_rat : IsRationalBallMapOn f (Metric.ball 0 1)) :
    (unitaryInvariantSubgroup f : Set (Matrix.unitaryGroup (Fin n) ℂ)).Finite := by
  classical
  cases n with
  | zero =>
    have : Subsingleton (Matrix.unitaryGroup (Fin 0) ℂ) :=
      ⟨fun A B ↦ Subtype.ext (Matrix.ext fun i ↦ Fin.elim0 i)⟩
    exact Set.toFinite _
  | succ n' =>
    let m_dim : ℕ := n' + 1
    have hm_pos : 1 ≤ m_dim := Nat.succ_pos n'
    obtain ⟨P, Q, _, _, hPQ, _, hinv_U, _, _⟩ :=
      exists_reduced_mvPolynomial_of_isRationalProperBallMap hf hf_prop hf_rat
    let D_max : ℕ := max Q.totalDegree (Finset.univ.sup fun j ↦ (P j).totalDegree) + 1
    have heig_root : ∀ W ∈ unitaryInvariantSubgroup f, W ≠ 1 →
        ∃ (v : EuclideanSpace ℂ (Fin m_dim)) (μ : ℂ) (d : ℕ),
          ‖v‖ = 1 ∧ μ ≠ 1 ∧ 1 ≤ d ∧ d ≤ D_max ∧
          unitaryLinearIsometryEquiv W v = μ • v ∧ μ ^ d = 1 := by
      intro W hW hW1
      obtain ⟨P_W, d_W, _, hP_diag⟩ := exists_unitary_conj_diagonal W
      have hex_i : ∃ i : Fin m_dim, d_W i ≠ 1 := by
        by_contra hall
        push Not at hall
        apply hW1
        apply (MulAut.conj P_W).injective
        apply Subtype.ext
        rw [hP_diag]
        ext i j
        simp [Matrix.diagonal_apply, Matrix.one_apply, hall]
      obtain ⟨i₀, _⟩ := hex_i
      let μ : ℂ := d_W i₀
      let v : EuclideanSpace ℂ (Fin m_dim) :=
        unitaryLinearIsometryEquiv P_W⁻¹ (EuclideanSpace.single i₀ 1)
      have hv_norm : ‖v‖ = 1 := by
        dsimp only [v]
        rw [(unitaryLinearIsometryEquiv P_W⁻¹).norm_map]
        simp
      have hWv : unitaryLinearIsometryEquiv W v = μ • v := by
        apply (unitaryLinearIsometryEquiv P_W).injective
        rw [map_smul]
        have h1 : unitaryLinearIsometryEquiv P_W
            (unitaryLinearIsometryEquiv W v) =
            unitaryLinearIsometryEquiv (MulAut.conj P_W W)
              (EuclideanSpace.single i₀ 1) := by
          dsimp only [v, MulAut.conj_apply]
          rw [← unitaryLinearIsometryEquiv_mul_apply,
            ← unitaryLinearIsometryEquiv_mul_apply]
        have h2 : unitaryLinearIsometryEquiv P_W v = EuclideanSpace.single i₀ 1 := by
          dsimp only [v]
          rw [← unitaryLinearIsometryEquiv_mul_apply, mul_inv_cancel,
            unitaryLinearIsometryEquiv_one]
          rfl
        rw [h1, h2]
        ext k
        rw [unitaryLinearIsometryEquiv_apply, hP_diag, Matrix.mulVec_diagonal]
        simp only [PiLp.single_apply, PiLp.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, μ]
        split_ifs with hk
        · subst hk; rfl
        · rfl
      let ι_v : EuclideanSpace ℂ (Fin 1) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m_dim) :=
        { toFun := fun w ↦ w 0 • v
          map_add' := fun x y ↦ by rw [PiLp.add_apply, add_smul]
          map_smul' := fun c x ↦ by rw [PiLp.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
          norm_map' := fun w ↦ by
            change ‖w 0 • v‖ = ‖w‖
            rw [norm_smul, hv_norm, mul_one]
            have hsq : ‖w‖ ^ 2 = ‖w 0‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
            nlinarith [norm_nonneg w, norm_nonneg (w 0)] }
      have hg_prop := isProperMap_ball_comp_linearIsometry hf hf_prop ι_v
      let sub_v : Fin m_dim → ℂ[X] := fun i ↦ Polynomial.C (v i) * Polynomial.X
      let q_v : ℂ[X] := MvPolynomial.aeval sub_v Q
      let p_v : Fin N → ℂ[X] := fun j ↦ MvPolynomial.aeval sub_v (P j)
      have hscale_inv : ∀ r : MvPolynomial (Fin m_dim) ℂ,
          MvPolynomial.aeval (unitaryMvPolySubst W) r = r →
          ∀ d : ℕ, (MvPolynomial.aeval sub_v r).coeff d * μ ^ d =
            (MvPolynomial.aeval sub_v r).coeff d := by
        intro r hr_inv d
        have hcomp : (MvPolynomial.aeval sub_v).comp
            (MvPolynomial.aeval (unitaryMvPolySubst W)) =
            (Polynomial.aeval (Polynomial.C μ * Polynomial.X)).comp
              (MvPolynomial.aeval sub_v) := by
          apply MvPolynomial.algHom_ext
          intro i
          simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, sub_v, unitaryMvPolySubst_apply,
            map_sum, map_mul, MvPolynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X,
            Polynomial.algebraMap_eq]
          have hWvi : ∑ k : Fin m_dim, W.1 i k * v k = μ * v i := by
            have hc := congrArg (fun x : EuclideanSpace ℂ (Fin m_dim) ↦ x i) hWv
            simpa [unitaryLinearIsometryEquiv_apply, Matrix.mulVec, dotProduct] using hc
          calc
            ∑ k : Fin m_dim, Polynomial.C (W.1 i k) * (Polynomial.C (v k) * Polynomial.X)
              = Polynomial.C (∑ k : Fin m_dim, W.1 i k * v k) * Polynomial.X := by
                rw [map_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [Polynomial.C_mul, mul_assoc]
            _ = Polynomial.C (v i) * (Polynomial.C μ * Polynomial.X) := by
                rw [hWvi, Polynomial.C_mul]; ring
        have heq_poly : Polynomial.aeval (Polynomial.C μ * Polynomial.X)
            (MvPolynomial.aeval sub_v r) = MvPolynomial.aeval sub_v r := by
          have h1 := AlgHom.congr_fun hcomp.symm r
          rw [AlgHom.comp_apply, AlgHom.comp_apply, hr_inv] at h1
          exact h1
        let pr : ℂ[X] := MvPolynomial.aeval sub_v r
        change pr.coeff d * μ ^ d = pr.coeff d
        have hpr_sum : Polynomial.aeval (Polynomial.C μ * Polynomial.X) pr =
            ∑ k ∈ pr.support, Polynomial.C (pr.coeff k * μ ^ k) * Polynomial.X ^ k := by
          conv_lhs => rw [pr.as_sum_support_C_mul_X_pow, map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.algebraMap_eq,
            mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul]
        have hc := congrArg (fun x : ℂ[X] ↦ x.coeff d) heq_poly
        change (Polynomial.aeval (Polynomial.C μ * Polynomial.X) pr).coeff d = pr.coeff d at hc
        rw [hpr_sum, Polynomial.finsetSum_coeff] at hc
        simp_rw [Polynomial.coeff_C_mul_X_pow] at hc
        rw [Finset.sum_ite_eq pr.support d (fun k ↦ pr.coeff k * μ ^ k)] at hc
        by_cases hd_mem : d ∈ pr.support
        · simpa [hd_mem] using hc
        · rw [Polynomial.notMem_support_iff.mp hd_mem, zero_mul]
      obtain ⟨hQ_W, hP_W⟩ := hinv_U W hW
      by_contra hno_root
      push Not at hno_root
      have hconst_poly : ∀ r : MvPolynomial (Fin m_dim) ℂ,
          r.totalDegree ≤ D_max →
          MvPolynomial.aeval (unitaryMvPolySubst W) r = r →
          MvPolynomial.aeval sub_v r = Polynomial.C ((MvPolynomial.aeval sub_v r).coeff 0) := by
        intro r hr_deg hr_inv
        ext d
        rcases Nat.eq_zero_or_pos d with rfl | hd_pos
        · simp
        · rw [Polynomial.coeff_C_of_ne_zero hd_pos.ne']
          by_cases hd_le : d ≤ D_max
          · have hmul := hscale_inv r hr_inv d
            have hne1 : μ ^ d - 1 ≠ 0 :=
              sub_ne_zero.mpr (hno_root v μ d hv_norm ‹_› hd_pos hd_le hWv)
            have hzero : (MvPolynomial.aeval sub_v r).coeff d * (μ ^ d - 1) = 0 := by
              linear_combination hmul
            exact (mul_eq_zero.mp hzero).resolve_right hne1
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt
              ((line_poly_natDegree_le v r).trans_lt (by omega))
      have hQ_deg : Q.totalDegree ≤ D_max := le_trans (le_max_left _ _) (Nat.le_succ _)
      have hq_const : q_v = Polynomial.C (q_v.coeff 0) := hconst_poly Q hQ_deg hQ_W
      have hp_const : ∀ j, p_v j = Polynomial.C ((p_v j).coeff 0) := fun j ↦
        hconst_poly (P j)
          (le_trans (Finset.le_sup (f := fun k ↦ (P k).totalDegree) (Finset.mem_univ j))
            (le_trans (le_max_right _ _) (Nat.le_succ _)))
          (hP_W j)
      have hg_const : ∀ w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1,
          (f ∘ ι_v) w = (f ∘ ι_v) 0 := by
        intro w hw
        have hev_line : ∀ (t : ℂ) (r : MvPolynomial (Fin m_dim) ℂ),
            MvPolynomial.eval (fun i ↦ (t • v) i) r = (MvPolynomial.aeval sub_v r).eval t := by
          intro t r
          rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply]
          have hcomp : (Polynomial.aeval t).comp (MvPolynomial.aeval sub_v) =
              MvPolynomial.aeval (fun i ↦ (t • v) i) := by
            apply MvPolynomial.algHom_ext
            intro i
            rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
            dsimp only [sub_v]
            rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, PiLp.smul_apply, smul_eq_mul]
            exact mul_comm (v i) t
          rw [hcomp]
          rfl
        have hw_ball : ι_v w ∈ Metric.ball 0 1 := by simpa [mem_ball_zero_iff] using hw
        have h0_ball : ι_v 0 ∈ Metric.ball 0 1 := by simp
        ext j
        simp only [Function.comp_apply]
        rw [hPQ (ι_v w) hw_ball j, hPQ (ι_v 0) h0_ball j]
        change MvPolynomial.eval (fun i ↦ (w 0 • v) i) (P j) /
            MvPolynomial.eval (fun i ↦ (w 0 • v) i) Q =
          MvPolynomial.eval (fun i ↦ ((0 : EuclideanSpace ℂ (Fin 1)) 0 • v) i) (P j) /
            MvPolynomial.eval (fun i ↦ ((0 : EuclideanSpace ℂ (Fin 1)) 0 • v) i) Q
        rw [hev_line (w 0) (P j), hev_line (w 0) Q, hev_line _ (P j), hev_line _ Q]
        change (p_v j).eval (w 0) / q_v.eval (w 0) = (p_v j).eval _ / q_v.eval _
        rw [hp_const j, hq_const, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_C,
          Polynomial.eval_C]
      let g_sub := (mapsTo_ball_comp_linearIsometry hf ι_v).restrict (f ∘ ι_v)
        (Metric.ball 0 1) (Metric.ball 0 1)
      have h0_b1 : (0 : EuclideanSpace ℂ (Fin 1)) ∈ Metric.ball 0 1 := mem_ball_self zero_lt_one
      let y₀ := g_sub ⟨0, h0_b1⟩
      have hpre_univ : g_sub ⁻¹' {y₀} = Set.univ := by
        ext x
        simp only [mem_preimage, mem_singleton_iff, mem_univ, iff_true]
        exact Subtype.ext (hg_const x.1 x.2)
      have huniv_comp :
          IsCompact (Set.univ : Set ↥(Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1)) :=
        hpre_univ ▸ hg_prop.isCompact_preimage isCompact_singleton
      have hball_comp : IsCompact (Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1) := by
        have himg : Subtype.val ''
            (Set.univ : Set ↥(Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1)) =
            Metric.ball 0 1 := by ext z; simp
        exact himg ▸ huniv_comp.image continuous_subtype_val
      let u₁ : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 1
      have hu₁_norm : ‖u₁‖ = 1 := by simp [u₁]
      have : Nontrivial (EuclideanSpace ℂ (Fin 1)) :=
        ⟨u₁, 0, fun h0 ↦ by simp [h0] at hu₁_norm⟩
      have hcl := hball_comp.isClosed.closure_eq
      rw [closure_ball (0 : EuclideanSpace ℂ (Fin 1)) one_ne_zero] at hcl
      have hu₁_cb : u₁ ∈ Metric.closedBall 0 1 := by simp [hu₁_norm]
      have hu₁_b : u₁ ∈ Metric.ball 0 1 := hcl ▸ hu₁_cb
      rw [mem_ball_zero_iff, hu₁_norm] at hu₁_b
      exact lt_irrefl _ hu₁_b
    let Λ : Finset ℂ := (Finset.Icc 1 D_max).biUnion fun d ↦
      ((Polynomial.X ^ d - 1 : ℂ[X]).roots.toFinset.erase 1)
    by_cases hΛ_ne : Λ.Nonempty
    · let δ : ℝ := Λ.inf' hΛ_ne fun μ ↦ ‖μ - 1‖
      have hδ_pos : 0 < δ := by
        rw [Finset.lt_inf'_iff]
        intro μ hμ
        obtain ⟨d, _, hmem_er⟩ := Finset.mem_biUnion.mp hμ
        exact norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hmem_er))
      let vecU : Matrix.unitaryGroup (Fin m_dim) ℂ → EuclideanSpace ℂ (Fin (m_dim * m_dim)) :=
        fun U ↦ WithLp.toLp 2 fun p ↦ U.1 (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
      have hvec_norm : ∀ U : Matrix.unitaryGroup (Fin m_dim) ℂ, ‖vecU U - 0‖ ≤ (m_dim : ℝ) := by
        intro U
        rw [sub_zero]
        have hsq : ‖vecU U‖ ^ 2 = (m_dim : ℝ) := by
          rw [EuclideanSpace.norm_sq_eq]
          have hbij : ∑ i : Fin (m_dim * m_dim), ‖(vecU U).ofLp i‖ ^ 2 =
              ∑ i : Fin m_dim, ∑ j : Fin m_dim, ‖U.1 i j‖ ^ 2 :=
            (Fintype.sum_equiv finProdFinEquiv.symm _
              (fun ij : Fin m_dim × Fin m_dim ↦ ‖U.1 ij.1 ij.2‖ ^ 2) (fun _ ↦ rfl)).trans
              (Fintype.sum_prod_type _)
          rw [hbij]
          have hcol : ∀ i : Fin m_dim, ∑ j : Fin m_dim, ‖U.1 i j‖ ^ 2 = 1 := fun i ↦ by
            have hUU : (U.1 * star U.1) i i = 1 := by
              rw [Matrix.mem_unitaryGroup_iff.mp U.2, Matrix.one_apply_eq]
            have hre := congrArg Complex.re hUU
            rw [Matrix.mul_apply, Complex.re_sum, Complex.one_re] at hre
            rw [← hre]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
            change ‖U.1 i j‖ ^ 2 = (U.1 i j * (starRingEnd ℂ) (U.1 i j)).re
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
          simp_rw [hcol]
          simp
        have hm_ge1 : (1 : ℝ) ≤ (m_dim : ℝ) := by exact_mod_cast hm_pos
        have hsq_le : ‖vecU U‖ ^ 2 ≤ (m_dim : ℝ) ^ 2 := by nlinarith
        nlinarith [norm_nonneg (vecU U)]
      have hvec_sep : ∀ U₁ ∈ unitaryInvariantSubgroup f,
          ∀ U₂ ∈ unitaryInvariantSubgroup f, U₁ ≠ U₂ → δ ≤ ‖vecU U₁ - vecU U₂‖ := by
        intro U₁ hU₁ U₂ hU₂ hne
        let W : Matrix.unitaryGroup (Fin m_dim) ℂ := U₂⁻¹ * U₁
        have hW_mem : W ∈ unitaryInvariantSubgroup f :=
          (unitaryInvariantSubgroup f).mul_mem
            ((unitaryInvariantSubgroup f).inv_mem hU₂) hU₁
        have hW_ne : W ≠ 1 := fun h1 ↦ hne (inv_mul_eq_one.mp h1).symm
        obtain ⟨v, μ, d, hv_norm, hμ_ne1, hd1, hd_le, hWv, hμ_pow⟩ := heig_root W hW_mem hW_ne
        have hμ_in_Λ : μ ∈ Λ := by
          refine Finset.mem_biUnion.mpr ⟨d, Finset.mem_Icc.mpr ⟨hd1, hd_le⟩,
            Finset.mem_erase.mpr ⟨hμ_ne1, Multiset.mem_toFinset.mpr ?_⟩⟩
          have hXd_ne : (Polynomial.X ^ d - 1 : ℂ[X]) ≠ 0 := by
            intro h0
            have hev := congrArg (Polynomial.eval 0) h0
            rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
              zero_pow (by omega), Polynomial.eval_one, zero_sub, Polynomial.eval_zero] at hev
            exact neg_ne_zero.mpr one_ne_zero hev
          rw [Polynomial.mem_roots hXd_ne, Polynomial.IsRoot.def, Polynomial.eval_sub,
            Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, hμ_pow, sub_self]
        have hδ_le : δ ≤ ‖μ - 1‖ := Finset.inf'_le (fun x ↦ ‖x - 1‖) hμ_in_Λ
        have hvec_diff : vecU U₁ - vecU U₂ =
            WithLp.toLp 2 (fun p ↦ (U₁.1 - U₂.1) (finProdFinEquiv.symm p).1
              (finProdFinEquiv.symm p).2) := by
          ext p
          rfl
        have hAv : WithLp.toLp 2 ((U₁.1 - U₂.1) *ᵥ v.ofLp) =
            unitaryLinearIsometryEquiv U₂ ((μ - 1) • v) := by
          have hU₁v : unitaryLinearIsometryEquiv U₁ v =
              unitaryLinearIsometryEquiv U₂ (μ • v) := by
            have hUW : U₂ * W = U₁ := mul_inv_cancel_left U₂ U₁
            rw [← hUW, unitaryLinearIsometryEquiv_mul_apply, hWv]
          have hrhs : unitaryLinearIsometryEquiv U₂ ((μ - 1) • v) =
              μ • unitaryLinearIsometryEquiv U₂ v -
                unitaryLinearIsometryEquiv U₂ v := by
            rw [map_smul, sub_smul, one_smul]
          rw [hrhs]
          ext i
          have hc := congrArg (fun x : EuclideanSpace ℂ (Fin m_dim) ↦ x i) hU₁v
          rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          change ((U₁.1 - U₂.1) *ᵥ v.ofLp) i = _
          rw [Matrix.sub_mulVec, Pi.sub_apply, ← unitaryLinearIsometryEquiv_apply,
            ← unitaryLinearIsometryEquiv_apply]
          rw [hc, map_smul, PiLp.smul_apply, smul_eq_mul]
        have hnorm_Av : ‖WithLp.toLp 2 ((U₁.1 - U₂.1) *ᵥ v.ofLp)‖ = ‖μ - 1‖ := by
          rw [hAv, (unitaryLinearIsometryEquiv U₂).norm_map, norm_smul, hv_norm, mul_one]
        calc
          δ ≤ ‖μ - 1‖ := hδ_le
          _ = ‖WithLp.toLp 2 ((U₁.1 - U₂.1) *ᵥ v.ofLp)‖ := hnorm_Av.symm
          _ ≤ ‖vecU U₁ - vecU U₂‖ := by
            rw [hvec_diff]
            exact norm_mulVec_le_frobenius (U₁.1 - U₂.1) v hv_norm
      have hm2_pos : 1 ≤ m_dim * m_dim := Nat.mul_pos hm_pos hm_pos
      let B_cap : ℕ :=
        (Nat.ceil (4 * ((m_dim * m_dim : ℕ) : ℝ) * (m_dim : ℝ) / δ) + 1) ^ (2 * (m_dim * m_dim))
      by_contra hinf
      have hinf' : (unitaryInvariantSubgroup f :
          Set (Matrix.unitaryGroup (Fin m_dim) ℂ)).Infinite := hinf
      obtain ⟨T, hT_sub, hT_card⟩ := hinf'.exists_subset_card_eq (B_cap + 1)
      have hle := card_le_of_norm_sub_le_of_separated hm2_pos hδ_pos
        (w := vecU) (c := 0) (R := (m_dim : ℝ))
        (fun U _ ↦ hvec_norm U)
        (fun U₁ h₁ U₂ h₂ hne ↦ hvec_sep U₁ (hT_sub h₁) U₂ (hT_sub h₂) hne)
      omega
    · have hΛ_empty : Λ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hΛ_ne
      refine (Set.finite_singleton (1 : Matrix.unitaryGroup (Fin m_dim) ℂ)).subset fun W hW ↦ ?_
      rw [Set.mem_singleton_iff]
      by_contra hW1
      obtain ⟨_, μ, d, _, hμ_ne1, hd1, hd_le, _, hμ_pow⟩ := heig_root W hW hW1
      have hXd_ne : (Polynomial.X ^ d - 1 : ℂ[X]) ≠ 0 := by
        intro h0
        have hev := congrArg (Polynomial.eval 0) h0
        rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          zero_pow (by omega), Polynomial.eval_one, zero_sub, Polynomial.eval_zero] at hev
        exact neg_ne_zero.mpr one_ne_zero hev
      have hmem : μ ∈ Λ := Finset.mem_biUnion.mpr ⟨d, Finset.mem_Icc.mpr ⟨hd1, hd_le⟩,
        Finset.mem_erase.mpr ⟨hμ_ne1, Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots hXd_ne).mpr (by simp [hμ_pow]))⟩⟩
      simp [hΛ_empty] at hmem

end Finiteness

/-! ### 3. Univariate boundary root-multiplicity obstruction -/

section BoundaryMultiplicity

private lemma exists_pow_sub_one_mul_eval_ne_zero :
    ∀ (d : ℕ) {c₀ : ℂ[X]}, c₀ ≠ 0 → c₀.natDegree ≤ d →
      ∃ (m : ℕ) (c : ℂ[X]), c₀ = (Polynomial.X - 1) ^ m * c ∧ c.eval 1 ≠ 0
  | 0, c₀, hc₀_ne, hdeg => by
    have hdeg0 : c₀.natDegree = 0 := by omega
    have hc_eq : c₀ = Polynomial.C (c₀.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    refine ⟨0, c₀, by simp, ?_⟩
    rw [hc_eq, Polynomial.eval_C]
    exact fun h0 ↦ hc₀_ne (by rw [hc_eq, h0, map_zero])
  | d + 1, c₀, hc₀_ne, hdeg => by
    by_cases h1 : c₀.eval 1 = 0
    · obtain ⟨c₁, hc₁⟩ := Polynomial.dvd_iff_isRoot.mpr h1
      rw [map_one] at hc₁
      have hX1_ne : (Polynomial.X - 1 : ℂ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
      have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ hc₀_ne (by simp [hc₁, h0])
      have hdeg_X1 : (Polynomial.X - 1 : ℂ[X]).natDegree = 1 := Polynomial.natDegree_X_sub_C 1
      have hdeg_c₁ : c₁.natDegree ≤ d := by
        have hmul := Polynomial.natDegree_mul hX1_ne hc₁_ne
        rw [← hc₁, hdeg_X1] at hmul
        omega
      obtain ⟨m, c, hc_eq, hc_ev⟩ := exists_pow_sub_one_mul_eval_ne_zero d hc₁_ne hdeg_c₁
      exact ⟨m + 1, c, by rw [hc₁, hc_eq, pow_succ']; ring, hc_ev⟩
    · exact ⟨0, c₀, by simp, h1⟩

/-- **Univariate boundary root-multiplicity obstruction**: there do not exist polynomials
`a, b : ℂ[X]` with `a(1) = 1`, `a ≠ b`, `(X - 1) ^ 2 ∣ (a - b)`, and `‖b(w)‖ ≤ ‖a(w)‖` for all
`w ∈ Metric.ball 0 1`. -/
theorem not_norm_le_of_sq_sub_dvd_ball {a b : ℂ[X]}
    (ha1 : a.eval 1 = 1) (hab : a ≠ b)
    (hdvd : (Polynomial.X - 1) ^ 2 ∣ a - b)
    (hball : ∀ w : ℂ, ‖w‖ < 1 → ‖b.eval w‖ ≤ ‖a.eval w‖) :
    False := by
  obtain ⟨c₀, hc₀⟩ := hdvd
  have hab_ne : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ hab_ne (by simp [hc₀, h0])
  obtain ⟨m, c, hc_eq, hc1_ne⟩ :=
    exists_pow_sub_one_mul_eval_ne_zero c₀.natDegree hc₀_ne le_rfl
  let k : ℕ := m + 2
  have hk2 : 2 ≤ k := Nat.le_add_left 2 m
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hfac : a - b = (Polynomial.X - 1) ^ k * c := by
    rw [hc₀, hc_eq]
    dsimp only [k]
    rw [pow_add]
    ring
  let z₀ : ℂ := (-1 : ℂ) ^ k * c.eval 1
  have hz₀_ne : z₀ ≠ 0 := mul_ne_zero (pow_ne_zero k (neg_ne_zero.mpr one_ne_zero)) hc1_ne
  have hex_θ : ∃ θ : ℝ, Real.cos θ < 0 ∧
      (Complex.exp (Complex.I * (θ : ℂ)) ^ k * c.eval 1).re < 0 := by
    have hexp_shift (δ : ℝ) :
        (Complex.exp (Complex.I * ((Real.pi + δ : ℝ) : ℂ)) ^ k * c.eval 1).re =
          Real.cos ((k : ℝ) * δ) * z₀.re - Real.sin ((k : ℝ) * δ) * z₀.im := by
      have hpow : Complex.exp (Complex.I * ((Real.pi + δ : ℝ) : ℂ)) ^ k =
          (-1 : ℂ) ^ k * Complex.exp ((((k : ℝ) * δ : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_nat_mul]
        have hsplit : (k : ℂ) * (Complex.I * ((Real.pi + δ : ℝ) : ℂ)) =
            (k : ℂ) * ((Real.pi : ℂ) * Complex.I) + (((k : ℝ) * δ : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [hsplit, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
      have hm : Complex.exp (Complex.I * ((Real.pi + δ : ℝ) : ℂ)) ^ k * c.eval 1 =
          Complex.exp ((((k : ℝ) * δ : ℝ) : ℂ) * Complex.I) * z₀ := by
        rw [hpow]; dsimp only [z₀]; ring
      rw [hm, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hcos_shift (δ : ℝ) (hδ : |δ| < Real.pi / 2) : Real.cos (Real.pi + δ) < 0 := by
      have hpi : Real.cos (Real.pi + δ) = -Real.cos δ := by
        rw [Real.cos_add, Real.cos_pi, Real.sin_pi]
        ring
      rw [hpi, neg_lt_zero]
      exact Real.cos_pos_of_mem_Ioo ⟨(abs_lt.mp hδ).1, (abs_lt.mp hδ).2⟩
    by_cases hre : z₀.re < 0
    · refine ⟨Real.pi + 0, hcos_shift 0 (by simp [Real.pi_pos]), ?_⟩
      rw [hexp_shift 0]
      simp [hre]
    · by_cases him_pos : 0 < z₀.im
      · let δ : ℝ := Real.pi / (2 * (k : ℝ))
        have hδ_abs : |δ| < Real.pi / 2 := by
          rw [abs_of_pos (by positivity)]
          dsimp only [δ]
          have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [Real.pi_pos]
        refine ⟨Real.pi + δ, hcos_shift δ hδ_abs, ?_⟩
        rw [hexp_shift δ]
        have hkδ : (k : ℝ) * δ = Real.pi / 2 := by
          dsimp only [δ]; field_simp [hk_pos.ne']
        rw [hkδ, Real.cos_pi_div_two, Real.sin_pi_div_two]
        linarith
      · by_cases him_neg : z₀.im < 0
        · let δ : ℝ := -(Real.pi / (2 * (k : ℝ)))
          have hδ_abs : |δ| < Real.pi / 2 := by
            dsimp only [δ]
            rw [abs_neg, abs_of_pos (by positivity)]
            have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
            rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [Real.pi_pos]
          refine ⟨Real.pi + δ, hcos_shift δ hδ_abs, ?_⟩
          rw [hexp_shift δ]
          have hkδ : (k : ℝ) * δ = -(Real.pi / 2) := by
            dsimp only [δ]; field_simp [hk_pos.ne']
          rw [hkδ, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
          linarith
        · have him0 : z₀.im = 0 := le_antisymm (not_lt.mp him_pos) (not_lt.mp him_neg)
          have hre_pos : 0 < z₀.re := by
            rcases lt_or_eq_of_le (not_lt.mp hre) with hp | h0
            · exact hp
            · exact False.elim (hz₀_ne (Complex.ext h0.symm him0))
          let δ : ℝ := 3 * Real.pi / (4 * (k : ℝ))
          have hδ_abs : |δ| < Real.pi / 2 := by
            rw [abs_of_pos (by positivity)]
            dsimp only [δ]
            have hk2_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
            rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [Real.pi_pos]
          refine ⟨Real.pi + δ, hcos_shift δ hδ_abs, ?_⟩
          rw [hexp_shift δ, him0]
          have hkδ : (k : ℝ) * δ = Real.pi - Real.pi / 4 := by
            dsimp only [δ]; field_simp [hk_pos.ne']; ring
          have hcos_neg : Real.cos (Real.pi - Real.pi / 4) < 0 := by
            have hc : Real.cos (Real.pi - Real.pi / 4) = -Real.cos (Real.pi / 4) := by
              rw [Real.cos_sub, Real.cos_pi, Real.sin_pi]; ring
            rw [hc, neg_lt_zero]
            exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          rw [hkδ, mul_zero, sub_zero]
          nlinarith
  obtain ⟨θ, hcos_neg, hre_neg⟩ := hex_θ
  let u_dir : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hu_norm : ‖u_dir‖ = 1 := by
    dsimp only [u_dir]
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hu_re : u_dir.re = Real.cos θ := by
    dsimp only [u_dir]
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  let w : ℝ → ℂ := fun t ↦ 1 + (t : ℂ) * u_dir
  have hw_cont : Continuous w :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  let G : ℝ → ℝ := fun t ↦ (u_dir ^ k * c.eval (w t) * star (a.eval (w t))).re
  have hG_cont : Continuous G := by
    refine Complex.continuous_re.comp ?_
    exact (continuous_const.mul (c.continuous.comp hw_cont)).mul
      (continuous_star.comp (a.continuous.comp hw_cont))
  have hG0 : G 0 < 0 := by
    dsimp only [G, w]
    simp only [Complex.ofReal_zero, zero_mul, add_zero, ha1, star_one, mul_one]
    exact hre_neg
  have ha_norm_cont : Continuous (fun t : ℝ ↦ ‖a.eval (w t)‖) :=
    (a.continuous.comp hw_cont).norm
  have ha_norm0 : (0 : ℝ) < ‖a.eval (w 0)‖ := by
    dsimp only [w]
    simp [ha1]
  have hev : ∀ᶠ t : ℝ in 𝓝 0, G t < 0 ∧ 0 < ‖a.eval (w t)‖ :=
    Filter.Eventually.and ((isOpen_lt hG_cont continuous_const).mem_nhds hG0)
      ((isOpen_lt continuous_const ha_norm_cont).mem_nhds ha_norm0)
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.mem_nhds_iff.mp hev
  let t₀ : ℝ := min (ε / 2) (-Real.cos θ / 2)
  have ht₀_pos : 0 < t₀ := lt_min (half_pos hε_pos) (by linarith)
  have ht₀_lt_ε : dist t₀ 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hε_pos)
  obtain ⟨hGt₀, _⟩ := hε_ball ht₀_lt_ε
  have hwt₀_lt1 : ‖w t₀‖ < 1 := by
    have ht₀_cos : t₀ < -Real.cos θ := by
      have hle : t₀ ≤ -Real.cos θ / 2 := min_le_right _ _
      linarith
    have hsq : ‖w t₀‖ ^ 2 < 1 := by
      dsimp only [w]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.one_im, Complex.mul_im,
        zero_add, add_zero, hu_re]
      have hu_im_sq : u_dir.re ^ 2 + u_dir.im ^ 2 = 1 := by
        have h1 : Complex.normSq u_dir = 1 := by
          rw [Complex.normSq_eq_norm_sq, hu_norm, one_pow]
        rw [Complex.normSq_apply] at h1
        linarith
      rw [hu_re] at hu_im_sq
      have hcalc : (1 + t₀ * Real.cos θ) * (1 + t₀ * Real.cos θ) +
          t₀ * u_dir.im * (t₀ * u_dir.im) =
          1 + t₀ * (2 * Real.cos θ + t₀ * (Real.cos θ ^ 2 + u_dir.im ^ 2)) := by ring
      rw [hcalc, hu_im_sq, mul_one]
      nlinarith
    nlinarith [norm_nonneg (w t₀)]
  have hb_eq : b.eval (w t₀) = a.eval (w t₀) - ((t₀ ^ k : ℝ) : ℂ) * u_dir ^ k * c.eval (w t₀) := by
    have hsub := congrArg (Polynomial.eval (w t₀)) hfac
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one] at hsub
    have hw_sub : w t₀ - 1 = (t₀ : ℂ) * u_dir := by dsimp [w]; ring
    rw [hw_sub, mul_pow, ← Complex.ofReal_pow] at hsub
    linear_combination -hsub
  have hre_gt : ‖a.eval (w t₀)‖ ^ 2 < (b.eval (w t₀) * star (a.eval (w t₀))).re := by
    rw [hb_eq, sub_mul, Complex.sub_re]
    have ha_mul : (a.eval (w t₀) * star (a.eval (w t₀))).re = ‖a.eval (w t₀)‖ ^ 2 := by
      change (a.eval (w t₀) * (starRingEnd ℂ) (a.eval (w t₀))).re = _
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hterm : (((t₀ ^ k : ℝ) : ℂ) * u_dir ^ k * c.eval (w t₀) * star (a.eval (w t₀))).re =
        t₀ ^ k * G t₀ := by
      rw [mul_assoc ((t₀ ^ k : ℝ) : ℂ), mul_assoc ((t₀ ^ k : ℝ) : ℂ),
        Complex.mul_re ((t₀ ^ k : ℝ) : ℂ), Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
    rw [ha_mul, hterm]
    have htk_pos : 0 < t₀ ^ k := pow_pos ht₀_pos k
    nlinarith
  have hre_le : (b.eval (w t₀) * star (a.eval (w t₀))).re ≤ ‖a.eval (w t₀)‖ ^ 2 := by
    calc
      (b.eval (w t₀) * star (a.eval (w t₀))).re
        ≤ ‖b.eval (w t₀) * star (a.eval (w t₀))‖ := Complex.re_le_norm _
      _ = ‖b.eval (w t₀)‖ * ‖a.eval (w t₀)‖ := by rw [norm_mul, norm_star]
      _ ≤ ‖a.eval (w t₀)‖ * ‖a.eval (w t₀)‖ :=
        mul_le_mul_of_nonneg_right (hball (w t₀) hwt₀_lt1) (norm_nonneg _)
      _ = ‖a.eval (w t₀)‖ ^ 2 := (sq _).symm
  linarith

end BoundaryMultiplicity

end PaperLib.SeveralComplexVariables
