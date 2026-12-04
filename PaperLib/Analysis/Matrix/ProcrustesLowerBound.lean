/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import PaperLib.Analysis.Matrix.VonNeumannTrace

/-!
# Procrustes Quadratic-Map Lower Bound (Tu–Boczar–Simchowitz–Soltanolkotabi–Recht Lemma 5.4)

Real finite-dimensional matrix lower bound relating the Procrustes factorization distance
`‖V * R - U‖_F` to the lifted rank-`r` quadratic-map distance `‖V * Vᵀ - U * Uᵀ‖_F`
(Tu–Boczar–Simchowitz–Soltanolkotabi–Recht, 2016, Lemma 5.4) under standard Lean axioms,
formalized in `namespace Matrix`:

1. `Matrix.sq_frobeniusNorm_mul_transpose_sub_ge_of_posSemidef_mul`: if `(Uᵀ * V).PosSemidef`,
   then
   `(2 * Real.sqrt 2 - 2) * U.singularValue (r - 1) ^ 2 * ‖V - U‖ ^ 2 ≤ ‖V * Vᵀ - U * Uᵀ‖ ^ 2`.
2. Optimal orthogonal Procrustes variants:
   - `Matrix.sq_frobeniusNorm_mul_transpose_sub_ge_of_isLeast_procrustes` (distance-minimizer
     form over `unitaryGroup (Fin r) ℝ`),
   - `Matrix.sq_frobeniusNorm_mul_transpose_sub_ge_of_isLeast_procrustes_sq` (squared-distance
     minimizer form over `unitaryGroup (Fin r) ℝ`),
   - `Matrix.sq_frobeniusNorm_mul_transpose_sub_ge_of_procrustes_min` (explicit `Rᵀ * R = 1`
     minimality form),
   - `Matrix.sq_frobeniusNorm_mul_transpose_sub_ge_of_procrustes_sq_min` (`Rᵀ * R = 1` squared
     minimality form),
   - `Matrix.exists_unitary_sq_frobeniusNorm_mul_transpose_sub_ge` (unconditional existence of an
     optimal orthogonal alignment attaining the bound).
3. Concrete `Fin 2` non-vacuity, sharpness, and non-trivial Procrustes-alignment witnesses.

## Main results

* `Matrix.sq_frobeniusNorm_mul_transpose_sub_ge_of_posSemidef_mul`
* `Matrix.sq_frobeniusNorm_mul_transpose_sub_ge_of_isLeast_procrustes`
* `Matrix.sq_frobeniusNorm_mul_transpose_sub_ge_of_isLeast_procrustes_sq`
* `Matrix.sq_frobeniusNorm_mul_transpose_sub_ge_of_procrustes_min`
* `Matrix.sq_frobeniusNorm_mul_transpose_sub_ge_of_procrustes_sq_min`
* `Matrix.exists_unitary_sq_frobeniusNorm_mul_transpose_sub_ge`
* `Matrix.procrustesLowerBound_sharp_witness_fin_two`
* `Matrix.procrustesLowerBound_diag_witness_fin_two`
* `Matrix.procrustesLowerBound_swap_witness_fin_two`

## References

* S. Tu, R. Boczar, M. Simchowitz, M. Soltanolkotabi, and B. Recht,
  *Low-rank solutions of linear matrix equations via Procrustes flow*,
  Proceedings of the 33rd International Conference on Machine Learning (ICML 2016),
  PMLR 48 (2016), pp. 964–973, Lemma 5.4.
-/

public section

namespace Matrix

open scoped InnerProductSpace Matrix.Norms.Frobenius MatrixOrder

/-! ### 1. Algebraic Trace Identities and Orthonormal-Basis Bounds -/

section AlgebraicAndBasisHelpers

private lemma transpose_mul_eq_of_posSemidef {n r : ℕ} {U V : Matrix (Fin n) (Fin r) ℝ}
    (hS : (Uᵀ * V).PosSemidef) : Vᵀ * U = Uᵀ * V := by
  have hh : (Uᵀ * V)ᵀ = Uᵀ * V := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hS.isHermitian.eq
  simpa only [transpose_mul, transpose_transpose] using hh

private lemma mul_transpose_sub_eq_midpoint_add {n r : ℕ} (U V : Matrix (Fin n) (Fin r) ℝ) :
    let M : Matrix (Fin n) (Fin r) ℝ := (1 / 2 : ℝ) • (U + V)
    let Δ : Matrix (Fin n) (Fin r) ℝ := V - U
    V * Vᵀ - U * Uᵀ = M * Δᵀ + Δ * Mᵀ := by
  intro M Δ
  dsimp only [M, Δ]
  rw [transpose_sub, transpose_smul, transpose_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.sub_mul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma midpoint_transpose_mul_sub_eq {n r : ℕ} {U V : Matrix (Fin n) (Fin r) ℝ}
    (hS : (Uᵀ * V).PosSemidef) :
    let M : Matrix (Fin n) (Fin r) ℝ := (1 / 2 : ℝ) • (U + V)
    let Δ : Matrix (Fin n) (Fin r) ℝ := V - U
    Mᵀ * Δ = (1 / 2 : ℝ) • (Vᵀ * V - Uᵀ * U) := by
  intro M Δ
  have hSt : Vᵀ * U = Uᵀ * V := transpose_mul_eq_of_posSemidef hS
  dsimp only [M, Δ]
  rw [transpose_smul, transpose_add, Matrix.smul_mul, Matrix.add_mul, Matrix.mul_sub,
    Matrix.mul_sub, hSt]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma frobenius_sq_mul_transpose_sub_eq {n r : ℕ} {U V : Matrix (Fin n) (Fin r) ℝ}
    (hS : (Uᵀ * V).PosSemidef) :
    let A := Uᵀ * U
    let B := Vᵀ * V
    let S := Uᵀ * V
    let P := (V - U)ᵀ * (V - U)
    ‖V * Vᵀ - U * Uᵀ‖ ^ 2 =
      (1 / 2 : ℝ) * ‖A - B‖ ^ 2 + (1 / 2 : ℝ) * ((A + B + (2 : ℝ) • S) * P).trace := by
  intro A B S P
  let M : Matrix (Fin n) (Fin r) ℝ := (1 / 2 : ℝ) • (U + V)
  let Δ : Matrix (Fin n) (Fin r) ℝ := V - U
  let K : Matrix (Fin r) (Fin r) ℝ := Mᵀ * Δ
  have hK_eq : K = (1 / 2 : ℝ) • (B - A) := midpoint_transpose_mul_sub_eq hS
  have hK_symm : Kᵀ = K := by
    rw [hK_eq, transpose_smul, transpose_sub]
    simp only [A, B, transpose_mul, transpose_transpose]
  have hsub : V * Vᵀ - U * Uᵀ = M * Δᵀ + Δ * Mᵀ := mul_transpose_sub_eq_midpoint_add U V
  have hsub_symm : (V * Vᵀ - U * Uᵀ)ᵀ = V * Vᵀ - U * Uᵀ := by
    simp only [transpose_sub, transpose_mul, transpose_transpose]
  have hK_norm : ‖K‖ ^ 2 = (1 / 4 : ℝ) * ‖A - B‖ ^ 2 := by
    rw [hK_eq, ← neg_sub A B, smul_neg, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num),
      mul_pow]
    norm_num
  have hMtM : Mᵀ * M = (1 / 4 : ℝ) • (A + B + (2 : ℝ) • S) := by
    have hSt : Vᵀ * U = S := transpose_mul_eq_of_posSemidef hS
    dsimp only [M, A, B, S]
    rw [transpose_smul, transpose_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_add, hSt]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  have htr1 : ((M * Δᵀ) * (M * Δᵀ)).trace = (K * K).trace := by
    calc ((M * Δᵀ) * (M * Δᵀ)).trace
        = (M * (Δᵀ * M * Δᵀ)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Δᵀ * M * Δᵀ) * M).trace := trace_mul_comm _ _
      _ = ((Δᵀ * M) * (Δᵀ * M)).trace := by simp only [Matrix.mul_assoc]
      _ = (Kᵀ * Kᵀ).trace := by simp only [K, transpose_mul, transpose_transpose]
      _ = (K * K).trace := by rw [hK_symm]
  have htr2 : ((Δ * Mᵀ) * (Δ * Mᵀ)).trace = (K * K).trace := by
    calc ((Δ * Mᵀ) * (Δ * Mᵀ)).trace
        = (Δ * (Mᵀ * Δ * Mᵀ)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Mᵀ * Δ * Mᵀ) * Δ).trace := trace_mul_comm _ _
      _ = (K * K).trace := by simp only [K, Matrix.mul_assoc]
  have htr3 : ((M * Δᵀ) * (Δ * Mᵀ)).trace = (Mᵀ * M * P).trace := by
    calc ((M * Δᵀ) * (Δ * Mᵀ)).trace
        = (M * ((Δᵀ * Δ) * Mᵀ)).trace := by simp only [Matrix.mul_assoc]
      _ = (((Δᵀ * Δ) * Mᵀ) * M).trace := trace_mul_comm _ _
      _ = (P * (Mᵀ * M)).trace := by dsimp only [P, Δ]; simp only [Matrix.mul_assoc]
      _ = (Mᵀ * M * P).trace := trace_mul_comm _ _
  have htr4 : ((Δ * Mᵀ) * (M * Δᵀ)).trace = (Mᵀ * M * P).trace := by
    calc ((Δ * Mᵀ) * (M * Δᵀ)).trace
        = (Δ * ((Mᵀ * M) * Δᵀ)).trace := by simp only [Matrix.mul_assoc]
      _ = (((Mᵀ * M) * Δᵀ) * Δ).trace := trace_mul_comm _ _
      _ = (Mᵀ * M * P).trace := by dsimp only [P, Δ]; simp only [Matrix.mul_assoc]
  have hKsq : (K * K).trace = ‖K‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self, hK_symm]
  have hMtr : (Mᵀ * M * P).trace = (1 / 4 : ℝ) * ((A + B + (2 : ℝ) • S) * P).trace := by
    rw [hMtM, Matrix.smul_mul, trace_smul, smul_eq_mul]
  rw [frobenius_norm_sq_eq_trace_transpose_mul_self, hsub_symm, hsub]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, trace_add, trace_add, trace_add,
    htr1, htr2, htr3, htr4, hKsq, hK_norm, hMtr]
  ring

private lemma trace_posSemidef_mul_transpose_sub_nonneg {n r : ℕ}
    {U V : Matrix (Fin n) (Fin r) ℝ} (hS : (Uᵀ * V).PosSemidef) :
    0 ≤ ((Uᵀ * V) * ((V - U)ᵀ * (V - U))).trace := by
  let Δ := V - U
  have htr : ((Uᵀ * V) * (Δᵀ * Δ)).trace = (Δ * (Uᵀ * V) * Δᵀ).trace := by
    calc ((Uᵀ * V) * (Δᵀ * Δ)).trace
        = ((Uᵀ * V) * Δᵀ * Δ).trace := by simp only [Matrix.mul_assoc]
      _ = (Δ * ((Uᵀ * V) * Δᵀ)).trace := trace_mul_comm _ _
      _ = (Δ * (Uᵀ * V) * Δᵀ).trace := by simp only [Matrix.mul_assoc]
  rw [htr]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (hS.mul_mul_conjTranspose_same Δ).trace_nonneg

private lemma trace_eq_linearMap_trace_toEuclideanLin {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) :
    M.trace = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin r)) M.toEuclideanLin := by
  rw [toEuclideanLin_eq_toLin_orthonormal]
  exact (Matrix.trace_toLin_eq M (EuclideanSpace.basisFun (Fin r) ℝ).toBasis).symm

private lemma sum_sq_inner_orthonormalBasis_le_frobenius_sq {r : ℕ}
    (b : OrthonormalBasis (Fin r) ℝ (EuclideanSpace ℝ (Fin r)))
    (X : Matrix (Fin r) (Fin r) ℝ) :
    ∑ i : Fin r, ⟪b i, X.toEuclideanLin (b i)⟫_ℝ ^ 2 ≤ ‖X‖ ^ 2 := by
  have hfrob : ‖X‖ ^ 2 = ∑ i : Fin r, ‖X.toEuclideanLin (b i)‖ ^ 2 := by
    rw [frobenius_norm_eq_tauCeti_frobenius,
      TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply b]
  rw [hfrob]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc ⟪b i, X.toEuclideanLin (b i)⟫_ℝ ^ 2
      ≤ (‖b i‖ * ‖X.toEuclideanLin (b i)‖) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    _ = ‖X.toEuclideanLin (b i)‖ ^ 2 := by rw [b.orthonormal.1 i, one_mul]

private lemma scalar_procrustes_term_ineq {α σ_sq t a b p : ℝ}
    (hα : α = 2 * Real.sqrt 2 - 2) (ha : σ_sq ≤ a)
    (ht : t = a + b) (hp_nn : 0 ≤ p) (hp_le : p ≤ t) :
    (α * σ_sq - t / 2) * p ≤ (1 / 2 : ℝ) * (a - b) ^ 2 := by
  by_cases hsign : α * σ_sq - t / 2 ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hsign hp_nn).trans (by positivity)
  · have hpos : 0 < α * σ_sq - t / 2 := lt_of_not_ge hsign
    have hσ_nn : 0 ≤ σ_sq := by
      have hα_pos : 0 < α := by
        rw [hα]
        have hsqrt : (1 : ℝ) < Real.sqrt 2 := by
          rw [Real.lt_sqrt (by norm_num)]; norm_num
        linarith
      nlinarith
    have hα_lt_one : α < 1 := by
      rw [hα]
      have hsqrt : Real.sqrt 2 < 3 / 2 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have ht_lt : t < 2 * σ_sq := by nlinarith
    have h1 : (α * σ_sq - t / 2) * p ≤ (α * σ_sq - t / 2) * t :=
      mul_le_mul_of_nonneg_left hp_le hpos.le
    have hdiff_ge : 2 * σ_sq - t ≤ a - b := by linarith
    have hdiff_pos : 0 ≤ 2 * σ_sq - t := by linarith
    have h2 : (2 * σ_sq - t) ^ 2 ≤ (a - b) ^ 2 :=
      pow_le_pow_left₀ hdiff_pos hdiff_ge 2
    have hid : (1 / 2 : ℝ) * (2 * σ_sq - t) ^ 2 - (α * σ_sq - t / 2) * t =
        (t - Real.sqrt 2 * σ_sq) ^ 2 := by
      rw [hα]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      linear_combination -σ_sq ^ 2 * hsq2
    have h3 : (α * σ_sq - t / 2) * t ≤ (1 / 2 : ℝ) * (2 * σ_sq - t) ^ 2 := by
      nlinarith [sq_nonneg (t - Real.sqrt 2 * σ_sq)]
    linarith

end AlgebraicAndBasisHelpers

/-! ### 2. Main Procrustes Quadratic-Map Lower Bound (PSD Case) -/

section MainPSDBound

/-- **Tu–Boczar–Simchowitz–Soltanolkotabi–Recht (2016) Lemma 5.4 (aligned PSD form)**:
for all `n r : ℕ` and `U V : Matrix (Fin n) (Fin r) ℝ` with `(Uᵀ * V).PosSemidef`,
`(2 * Real.sqrt 2 - 2) * U.singularValue (r - 1) ^ 2 * ‖V - U‖ ^ 2 ≤ ‖V * Vᵀ - U * Uᵀ‖ ^ 2`. -/
theorem sq_frobeniusNorm_mul_transpose_sub_ge_of_posSemidef_mul {n r : ℕ}
    {U V : Matrix (Fin n) (Fin r) ℝ} (hS : (Uᵀ * V).PosSemidef) :
    (2 * Real.sqrt 2 - 2) * U.singularValue (r - 1) ^ 2 * ‖V - U‖ ^ 2 ≤
      ‖V * Vᵀ - U * Uᵀ‖ ^ 2 := by
  by_cases hr : r = 0
  · subst hr
    have hVU : V - U = 0 := Subsingleton.elim (V - U) 0
    simp only [hVU, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sq_nonneg]
  · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr
    let σ : ℝ := U.singularValue (r - 1)
    let α : ℝ := 2 * Real.sqrt 2 - 2
    let Δ : Matrix (Fin n) (Fin r) ℝ := V - U
    let A : Matrix (Fin r) (Fin r) ℝ := Uᵀ * U
    let B : Matrix (Fin r) (Fin r) ℝ := Vᵀ * V
    let S : Matrix (Fin r) (Fin r) ℝ := Uᵀ * V
    let P : Matrix (Fin r) (Fin r) ℝ := Δᵀ * Δ
    let T : Matrix (Fin r) (Fin r) ℝ := A + B
    -- Step 1: Establish PSD properties of `A, B, P, T`, the identity `P = T - 2•S`,
    -- and the symmetrized lower bound on `‖V * Vᵀ - U * Uᵀ‖ ^ 2`.
    have hA_psd : A.PosSemidef := by
      simpa only [A, conjTranspose_eq_transpose_of_trivial] using
        posSemidef_conjTranspose_mul_self U
    have hB_psd : B.PosSemidef := by
      simpa only [B, conjTranspose_eq_transpose_of_trivial] using
        posSemidef_conjTranspose_mul_self V
    have hP_psd : P.PosSemidef := by
      simpa only [P, conjTranspose_eq_transpose_of_trivial] using
        posSemidef_conjTranspose_mul_self Δ
    have hT_psd : T.PosSemidef := hA_psd.add hB_psd
    have hT_herm : T.IsHermitian := hT_psd.isHermitian
    have hP_eq : P = T - (2 : ℝ) • S := by
      have hSt : Vᵀ * U = S := transpose_mul_eq_of_posSemidef hS
      dsimp only [P, Δ, T, A, B, S]
      rw [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hSt]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hSP_nn : 0 ≤ (S * P).trace := trace_posSemidef_mul_transpose_sub_nonneg hS
    have hnorm_ge : (1 / 2 : ℝ) * ‖A - B‖ ^ 2 + (1 / 2 : ℝ) * (T * P).trace ≤
        ‖V * Vᵀ - U * Uᵀ‖ ^ 2 := by
      rw [frobenius_sq_mul_transpose_sub_eq hS]
      have hadd : (A + B + (2 : ℝ) • S) * P = T * P + (2 : ℝ) • (S * P) := by
        rw [Matrix.add_mul, Matrix.smul_mul]
      rw [hadd, trace_add, trace_smul, smul_eq_mul]
      linarith
    -- Step 2: Diagonalize `T = A + B` in an orthonormal eigenbasis `b` and rewrite
    -- `(T * P).trace` and `‖Δ‖ ^ 2` in terms of `b`.
    let b : OrthonormalBasis (Fin r) ℝ (EuclideanSpace ℝ (Fin r)) := hT_herm.eigenvectorBasis
    let t : Fin r → ℝ := hT_herm.eigenvalues
    have hT_apply (i : Fin r) : T.toEuclideanLin (b i) = t i • b i := by
      ext j
      simpa [b, t, toEuclideanLin, toLpLin_apply] using
        congrFun (hT_herm.mulVec_eigenvectorBasis i) j
    have hinner_quad (M : Matrix (Fin r) (Fin r) ℝ) (x : EuclideanSpace ℝ (Fin r)) :
        ⟪x, M.toEuclideanLin x⟫_ℝ = star x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) := by
      rw [PiLp.inner_apply]
      simp only [toEuclideanLin, toLpLin_apply, RCLike.inner_apply, conj_trivial, dotProduct,
        star_trivial]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hA_quad (x : EuclideanSpace ℝ (Fin r)) :
        ⟪x, A.toEuclideanLin x⟫_ℝ = ‖U.toEuclideanLin x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, show A.toEuclideanLin x = Uᵀ.toEuclideanLin
          (U.toEuclideanLin x) by
        change (Uᵀ * U).toEuclideanLin x = _
        rw [toEuclideanLin, toLpLin_mul (q := 2) (r := 2), LinearMap.comp_apply]]
      rw [← conjTranspose_eq_transpose_of_trivial U, toEuclideanLin_conjTranspose_eq_adjoint,
        LinearMap.adjoint_inner_right]
    have hT_inner (i : Fin r) : ⟪b i, T.toEuclideanLin (b i)⟫_ℝ = t i := by
      rw [hT_apply, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i,
        one_pow, mul_one]
    have ht_eq (i : Fin r) :
        t i = ⟪b i, A.toEuclideanLin (b i)⟫_ℝ + ⟪b i, B.toEuclideanLin (b i)⟫_ℝ := by
      rw [← hT_inner i]
      simp only [T, map_add, LinearMap.add_apply, inner_add_right]
    have hTP_tr : (T * P).trace = ∑ i : Fin r, t i * ⟪b i, P.toEuclideanLin (b i)⟫_ℝ := by
      rw [trace_eq_linearMap_trace_toEuclideanLin, toEuclideanLin, toLpLin_mul_same (p := 2) T P,
        LinearMap.trace_eq_sum_inner _ b]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsym : (T.toEuclideanLin).IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hT_herm
      rw [LinearMap.comp_apply, ← hsym (b i) (P.toEuclideanLin (b i)), hT_apply i, inner_smul_left,
        conj_trivial]
    have hP_tr : ‖Δ‖ ^ 2 = ∑ i : Fin r, ⟪b i, P.toEuclideanLin (b i)⟫_ℝ := by
      rw [frobenius_norm_sq_eq_trace_transpose_mul_self, trace_eq_linearMap_trace_toEuclideanLin,
        LinearMap.trace_eq_sum_inner _ b]
    -- Step 3: Apply the scalar inequality coordinatewise along `b`.
    have hsum_term :
        α * σ ^ 2 * ‖Δ‖ ^ 2 - (1 / 2 : ℝ) * (T * P).trace ≤
          (1 / 2 : ℝ) * ∑ i : Fin r, ⟪b i, (A - B).toEuclideanLin (b i)⟫_ℝ ^ 2 := by
      rw [hP_tr, hTP_tr, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have ha_ge : σ ^ 2 ≤ ⟪b i, A.toEuclideanLin (b i)⟫_ℝ := by
        rw [hA_quad (b i)]
        have hlow := singularValue_min_mul_norm_le_norm_apply hr1 U (b i)
        rw [b.orthonormal.1 i, mul_one] at hlow
        exact pow_le_pow_left₀ (U.singularValue_nonneg _) hlow 2
      have hp_nn : 0 ≤ ⟪b i, P.toEuclideanLin (b i)⟫_ℝ := by
        rw [hinner_quad]; exact hP_psd.dotProduct_mulVec_nonneg _
      have hs_nn : 0 ≤ ⟪b i, S.toEuclideanLin (b i)⟫_ℝ := by
        rw [hinner_quad]; exact hS.dotProduct_mulVec_nonneg _
      have hp_eq : ⟪b i, P.toEuclideanLin (b i)⟫_ℝ =
          t i - 2 * ⟪b i, S.toEuclideanLin (b i)⟫_ℝ := by
        rw [← hT_inner i, hP_eq, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
          inner_sub_right, inner_smul_right]
      have hp_le : ⟪b i, P.toEuclideanLin (b i)⟫_ℝ ≤ t i := by linarith
      have hsub_eq : ⟪b i, (A - B).toEuclideanLin (b i)⟫_ℝ =
          ⟪b i, A.toEuclideanLin (b i)⟫_ℝ - ⟪b i, B.toEuclideanLin (b i)⟫_ℝ := by
        rw [map_sub, LinearMap.sub_apply, inner_sub_right]
      rw [hsub_eq]
      calc α * σ ^ 2 * ⟪b i, P.toEuclideanLin (b i)⟫_ℝ -
            (1 / 2 : ℝ) * (t i * ⟪b i, P.toEuclideanLin (b i)⟫_ℝ)
          = (α * σ ^ 2 - t i / 2) * ⟪b i, P.toEuclideanLin (b i)⟫_ℝ := by ring
        _ ≤ (1 / 2 : ℝ) *
              (⟪b i, A.toEuclideanLin (b i)⟫_ℝ - ⟪b i, B.toEuclideanLin (b i)⟫_ℝ) ^ 2 :=
            scalar_procrustes_term_ineq rfl ha_ge (ht_eq i) hp_nn hp_le
    -- Step 4: Bound the sum of squared diagonal entries by `‖A - B‖ ^ 2`.
    have hsum_frob :
        ∑ i : Fin r, ⟪b i, (A - B).toEuclideanLin (b i)⟫_ℝ ^ 2 ≤ ‖A - B‖ ^ 2 :=
      sum_sq_inner_orthonormalBasis_le_frobenius_sq b (A - B)
    linarith

end MainPSDBound

/-! ### 3. Optimal Orthogonal Procrustes Lower Bound -/

section ProcrustesMinimizers

private lemma mem_unitaryGroup_iff_transpose_mul_self {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℝ} :
    Q ∈ unitaryGroup (Fin r) ℝ ↔ Qᵀ * Q = 1 := by
  rw [mem_unitaryGroup_iff']
  simp only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]

private lemma mul_orthogonal_mul_transpose {n r : ℕ} (V : Matrix (Fin n) (Fin r) ℝ)
    {R : Matrix (Fin r) (Fin r) ℝ} (hR : Rᵀ * R = 1) :
    (V * R) * (V * R)ᵀ = V * Vᵀ := by
  have hRRt : R * Rᵀ = 1 := mul_eq_one_comm.mp hR
  calc (V * R) * (V * R)ᵀ = V * (R * Rᵀ) * Vᵀ := by
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = V * Vᵀ := by rw [hRRt, Matrix.mul_one]

private lemma posSemidef_transpose_mul_of_procrustes_min {n r : ℕ}
    {U V : Matrix (Fin n) (Fin r) ℝ} {R : Matrix (Fin r) (Fin r) ℝ}
    (hR : Rᵀ * R = 1)
    (hmin : ∀ Q : Matrix (Fin r) (Fin r) ℝ, Qᵀ * Q = 1 → ‖V * R - U‖ ≤ ‖V * Q - U‖) :
    (Uᵀ * (V * R)).PosSemidef := by
  obtain ⟨U₀, hU₀, hP⟩ := exists_orthogonal_posSemidef_mul (Uᵀ * V)
  have hge := (frobeniusNorm_sub_mul_ge_of_posSemidef_mul U V hU₀ hP hR).1
  have hle : ‖U - V * R‖ ≤ ‖U - V * U₀‖ := by
    simpa only [norm_sub_rev] using hmin U₀ hU₀
  have heq_norm : ‖U - V * U₀‖ = ‖U - V * R‖ := le_antisymm hge hle
  have heq_mul : Uᵀ * V * R = Uᵀ * V * U₀ :=
    (frobeniusNorm_sub_mul_ge_of_posSemidef_mul U V hU₀ hP hR).2.mp heq_norm
  rw [← Matrix.mul_assoc, heq_mul]
  exact hP

/-- **Tu–Boczar–Simchowitz–Soltanolkotabi–Recht (2016) Lemma 5.4 (explicit `Rᵀ * R = 1`
Procrustes-minimizer form)**: if `R` is orthogonal (`Rᵀ * R = 1`) and minimizes `Q ↦ ‖V * Q - U‖`
over all orthogonal matrices `Qᵀ * Q = 1`, then
`(2 * Real.sqrt 2 - 2) * U.singularValue (r - 1) ^ 2 * ‖V * R - U‖ ^ 2 ≤ ‖V * Vᵀ - U * Uᵀ‖ ^ 2`. -/
theorem sq_frobeniusNorm_mul_transpose_sub_ge_of_procrustes_min {n r : ℕ}
    {U V : Matrix (Fin n) (Fin r) ℝ} {R : Matrix (Fin r) (Fin r) ℝ}
    (hR_orth : Rᵀ * R = 1)
    (hR_min : ∀ Q : Matrix (Fin r) (Fin r) ℝ, Qᵀ * Q = 1 → ‖V * R - U‖ ≤ ‖V * Q - U‖) :
    (2 * Real.sqrt 2 - 2) * U.singularValue (r - 1) ^ 2 * ‖V * R - U‖ ^ 2 ≤
      ‖V * Vᵀ - U * Uᵀ‖ ^ 2 := by
  have hpsd := posSemidef_transpose_mul_of_procrustes_min hR_orth hR_min
  have hbound :=
    sq_frobeniusNorm_mul_transpose_sub_ge_of_posSemidef_mul (U := U) (V := V * R) hpsd
  rwa [mul_orthogonal_mul_transpose V hR_orth] at hbound

/-- **Tu–Boczar–Simchowitz–Soltanolkotabi–Recht (2016) Lemma 5.4 (squared `Rᵀ * R = 1`
Procrustes-minimizer form)**: if `R` is orthogonal (`Rᵀ * R = 1`) and minimizes
`Q ↦ ‖V * Q - U‖ ^ 2` over all orthogonal matrices `Qᵀ * Q = 1`, then
`(2 * Real.sqrt 2 - 2) * U.singularValue (r - 1) ^ 2 * ‖V * R - U‖ ^ 2 ≤ ‖V * Vᵀ - U * Uᵀ‖ ^ 2`. -/
theorem sq_frobeniusNorm_mul_transpose_sub_ge_of_procrustes_sq_min {n r : ℕ}
    {U V : Matrix (Fin n) (Fin r) ℝ} {R : Matrix (Fin r) (Fin r) ℝ}
    (hR_orth : Rᵀ * R = 1)
    (hR_min : ∀ Q : Matrix (Fin r) (Fin r) ℝ, Qᵀ * Q = 1 → ‖V * R - U‖ ^ 2 ≤ ‖V * Q - U‖ ^ 2) :
    (2 * Real.sqrt 2 - 2) * U.singularValue (r - 1) ^ 2 * ‖V * R - U‖ ^ 2 ≤
      ‖V * Vᵀ - U * Uᵀ‖ ^ 2 :=
  sq_frobeniusNorm_mul_transpose_sub_ge_of_procrustes_min hR_orth fun Q hQ ↦
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hR_min Q hQ)

/-- **Tu–Boczar–Simchowitz–Soltanolkotabi–Recht (2016) Lemma 5.4 (Procrustes `IsLeast`
unitary-group distance form)**: if `R ∈ unitaryGroup (Fin r) ℝ` minimizes `Q ↦ ‖V * Q - U‖` over
`unitaryGroup (Fin r) ℝ`, then
`(2 * Real.sqrt 2 - 2) * U.singularValue (r - 1) ^ 2 * ‖V * R - U‖ ^ 2 ≤ ‖V * Vᵀ - U * Uᵀ‖ ^ 2`. -/
theorem sq_frobeniusNorm_mul_transpose_sub_ge_of_isLeast_procrustes {n r : ℕ}
    {U V : Matrix (Fin n) (Fin r) ℝ} {R : Matrix (Fin r) (Fin r) ℝ}
    (hR_orth : R ∈ unitaryGroup (Fin r) ℝ)
    (hR_min : IsLeast ((fun Q : Matrix (Fin r) (Fin r) ℝ ↦ ‖V * Q - U‖) ''
      {Q : Matrix (Fin r) (Fin r) ℝ | Q ∈ unitaryGroup (Fin r) ℝ}) ‖V * R - U‖) :
    (2 * Real.sqrt 2 - 2) * U.singularValue (r - 1) ^ 2 * ‖V * R - U‖ ^ 2 ≤
      ‖V * Vᵀ - U * Uᵀ‖ ^ 2 :=
  sq_frobeniusNorm_mul_transpose_sub_ge_of_procrustes_min
    (mem_unitaryGroup_iff_transpose_mul_self.mp hR_orth) fun Q hQ ↦
      hR_min.2 ⟨Q, mem_unitaryGroup_iff_transpose_mul_self.mpr hQ, rfl⟩

/-- **Tu–Boczar–Simchowitz–Soltanolkotabi–Recht (2016) Lemma 5.4 (Procrustes `IsLeast`
unitary-group squared-distance form)**: if `R ∈ unitaryGroup (Fin r) ℝ` minimizes
`Q ↦ ‖V * Q - U‖ ^ 2` over `unitaryGroup (Fin r) ℝ`, then
`(2 * Real.sqrt 2 - 2) * U.singularValue (r - 1) ^ 2 * ‖V * R - U‖ ^ 2 ≤ ‖V * Vᵀ - U * Uᵀ‖ ^ 2`. -/
theorem sq_frobeniusNorm_mul_transpose_sub_ge_of_isLeast_procrustes_sq {n r : ℕ}
    {U V : Matrix (Fin n) (Fin r) ℝ} {R : Matrix (Fin r) (Fin r) ℝ}
    (hR_orth : R ∈ unitaryGroup (Fin r) ℝ)
    (hR_min : IsLeast ((fun Q : Matrix (Fin r) (Fin r) ℝ ↦ ‖V * Q - U‖ ^ 2) ''
      {Q : Matrix (Fin r) (Fin r) ℝ | Q ∈ unitaryGroup (Fin r) ℝ}) (‖V * R - U‖ ^ 2)) :
    (2 * Real.sqrt 2 - 2) * U.singularValue (r - 1) ^ 2 * ‖V * R - U‖ ^ 2 ≤
      ‖V * Vᵀ - U * Uᵀ‖ ^ 2 :=
  sq_frobeniusNorm_mul_transpose_sub_ge_of_procrustes_sq_min
    (mem_unitaryGroup_iff_transpose_mul_self.mp hR_orth) fun Q hQ ↦
      hR_min.2 ⟨Q, mem_unitaryGroup_iff_transpose_mul_self.mpr hQ, rfl⟩

/-- **Unconditional Procrustes alignment existence**: for any `U V : Matrix (Fin n) (Fin r) ℝ`,
there exists an orthogonal matrix `R ∈ unitaryGroup (Fin r) ℝ` minimizing `Q ↦ ‖V * Q - U‖ ^ 2`
over `unitaryGroup (Fin r) ℝ` and satisfying
`(2 * Real.sqrt 2 - 2) * U.singularValue (r - 1) ^ 2 * ‖V * R - U‖ ^ 2 ≤ ‖V * Vᵀ - U * Uᵀ‖ ^ 2`. -/
theorem exists_unitary_sq_frobeniusNorm_mul_transpose_sub_ge {n r : ℕ}
    (U V : Matrix (Fin n) (Fin r) ℝ) :
    ∃ R : Matrix (Fin r) (Fin r) ℝ, R ∈ unitaryGroup (Fin r) ℝ ∧
      (∀ Q ∈ unitaryGroup (Fin r) ℝ, ‖V * R - U‖ ^ 2 ≤ ‖V * Q - U‖ ^ 2) ∧
      (2 * Real.sqrt 2 - 2) * U.singularValue (r - 1) ^ 2 * ‖V * R - U‖ ^ 2 ≤
        ‖V * Vᵀ - U * Uᵀ‖ ^ 2 := by
  obtain ⟨R, hR, hP⟩ := exists_orthogonal_posSemidef_mul (Uᵀ * V)
  have hmin : ∀ Q : Matrix (Fin r) (Fin r) ℝ, Qᵀ * Q = 1 → ‖V * R - U‖ ^ 2 ≤ ‖V * Q - U‖ ^ 2 := by
    intro Q hQ
    have hle := (frobeniusNorm_sub_mul_ge_of_posSemidef_mul U V hR hP hQ).1
    have hle' : ‖V * R - U‖ ≤ ‖V * Q - U‖ := by
      simpa only [norm_sub_rev] using hle
    exact pow_le_pow_left₀ (norm_nonneg _) hle' 2
  refine ⟨R, mem_unitaryGroup_iff_transpose_mul_self.mpr hR,
    fun Q hQ ↦ hmin Q (mem_unitaryGroup_iff_transpose_mul_self.mp hQ),
    sq_frobeniusNorm_mul_transpose_sub_ge_of_procrustes_sq_min hR hmin⟩

end ProcrustesMinimizers

/-! ### 4. Concrete Non-Vacuity, Sharpness, and Alignment Witnesses on `Fin 2` -/

section FinTwoWitnesses

/-- **Sharpness witness (`Fin 2 × Fin 1`)**: taking `U = !![1; 0]` and
`V = !![0; √(√2 - 1)]`, we have `(Uᵀ * V).PosSemidef` (in fact `Uᵀ * V = 0`), `σ₀(U) = 1`, and
both sides of `sq_frobeniusNorm_mul_transpose_sub_ge_of_posSemidef_mul` equal `4 - 2 * √2 > 0`,
demonstrating that the constant `2 * √2 - 2` is sharp. -/
theorem procrustesLowerBound_sharp_witness_fin_two :
    let U : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let V : Matrix (Fin 2) (Fin 1) ℝ := !![0; Real.sqrt (Real.sqrt 2 - 1)]
    (Uᵀ * V).PosSemidef ∧
    U.singularValue 0 = 1 ∧
    0 < (2 * Real.sqrt 2 - 2) * U.singularValue 0 ^ 2 * ‖V - U‖ ^ 2 ∧
    (2 * Real.sqrt 2 - 2) * U.singularValue 0 ^ 2 * ‖V - U‖ ^ 2 = ‖V * Vᵀ - U * Uᵀ‖ ^ 2 := by
  let U : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
  let V : Matrix (Fin 2) (Fin 1) ℝ := !![0; Real.sqrt (Real.sqrt 2 - 1)]
  have hUV : Uᵀ * V = 0 := by
    ext i j; fin_cases i; fin_cases j
    simp [U, V, Matrix.mul_apply, Fin.sum_univ_two]
  have hU_orth : U.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [U, Matrix.mul_apply, Fin.sum_univ_two]
  have hsv : U.singularValue 0 = 1 := by
    have h1 := singularValue_min_mul_norm_le_norm_apply (le_refl 1) U (EuclideanSpace.single 0 1)
    have h2 : ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ = 1 := by simp
    have h3 : ‖U.toEuclideanLin (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ = 1 := by
      rw [hU_orth.norm_toEuclideanLin, h2]
    have hle : U.singularValue 0 ≤ 1 := by
      simpa only [Nat.sub_self, h2, h3, mul_one] using h1
    have hge : 1 ≤ U.singularValue 0 := by
      rw [singularValue_zero_eq_spectralNorm]
      have hspec := norm_toEuclideanLin_le_spectralNorm U (EuclideanSpace.single 0 1)
      simpa only [h2, h3, mul_one] using hspec
    exact le_antisymm hle hge
  have hsqrt_pos : 0 < Real.sqrt 2 - 1 := by
    have h1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hsq : Real.sqrt (Real.sqrt 2 - 1) ^ 2 = Real.sqrt 2 - 1 := Real.sq_sqrt hsqrt_pos.le
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hV_norm : ‖V - U‖ ^ 2 = Real.sqrt 2 := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self]
    have htr : ((V - U)ᵀ * (V - U)).trace = (-1 : ℝ) ^ 2 + Real.sqrt (Real.sqrt 2 - 1) ^ 2 := by
      simp [U, V, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, sq]
    rw [htr, hsq]; ring
  have hdiff_norm : ‖V * Vᵀ - U * Uᵀ‖ ^ 2 = 4 - 2 * Real.sqrt 2 := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self]
    have hVV : V * Vᵀ = !![0, 0; 0, Real.sqrt 2 - 1] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [V, Matrix.mul_apply, ← sq, hsq]
    have hUU : U * Uᵀ = !![1, 0; 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply]
    have hsub : V * Vᵀ - U * Uᵀ = !![-1, 0; 0, Real.sqrt 2 - 1] := by
      rw [hVV, hUU]; ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hsub]
    have h11 : ((!![-1, 0; 0, Real.sqrt 2 - 1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
        !![-1, 0; 0, Real.sqrt 2 - 1]).trace = (-1 : ℝ) ^ 2 + (Real.sqrt 2 - 1) ^ 2 := by
      simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, sq]
    rw [h11]
    linear_combination hsq2
  refine ⟨hUV.symm ▸ PosSemidef.zero, hsv, ?_, ?_⟩
  · rw [hsv, one_pow, mul_one, hV_norm]
    have hpos1 : 0 < 2 * Real.sqrt 2 - 2 := by linarith
    positivity
  · rw [hsv, one_pow, mul_one, hV_norm, hdiff_norm]
    linear_combination 2 * hsq2

/-- **Non-vacuity rank-2 diagonal witness (`Fin 2 × Fin 2`)**: for `U = diagonal ![2, 1]` and
`V = diagonal ![3, 2]`, `(Uᵀ * V).PosSemidef` holds, `U.singularValue 1 = 1`, both sides of the
lower bound are strictly positive, and `(2 * √2 - 2) * 2 < 34`. -/
theorem procrustesLowerBound_diag_witness_fin_two :
    let U : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
    let V : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![3, 2]
    (Uᵀ * V).PosSemidef ∧
    U.singularValue 1 = 1 ∧
    ‖V - U‖ ^ 2 = 2 ∧
    ‖V * Vᵀ - U * Uᵀ‖ ^ 2 = 34 ∧
    (2 * Real.sqrt 2 - 2) * U.singularValue 1 ^ 2 * ‖V - U‖ ^ 2 < ‖V * Vᵀ - U * Uᵀ‖ ^ 2 := by
  let U : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
  let V : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![3, 2]
  have hpsd : (Uᵀ * V).PosSemidef := by
    have heq : Uᵀ * V = diagonal ![6, 2] := by
      rw [diagonal_transpose, diagonal_mul_diagonal]
      congr 1; ext i; fin_cases i <;> norm_num
    rw [heq]
    exact PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hsv : U.singularValue 1 = 1 := by
    have hsvd : ({ U := 1, s := ![2, 1], V := 1 } :
        CompactSVD 2 2 2).IsOrderedThinSVD U := by
      refine ⟨⟨isOrthonormalCols_one, isOrthonormalCols_one,
        fun i ↦ by fin_cases i <;> norm_num, ?_⟩, ?_⟩
      · simp [U, CompactSVD.eval_def]
      · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    have h1 := hsvd.singularValues_eq ⟨1, by decide⟩
    rw [singularValue_def]
    simpa using h1.symm
  have hVU : ‖V - U‖ ^ 2 = 2 := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self]
    simp only [U, V, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.sub_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
    norm_num
  have hVV : ‖V * Vᵀ - U * Uᵀ‖ ^ 2 = 34 := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self]
    simp only [U, V, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.sub_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
    norm_num
  refine ⟨hpsd, hsv, hVU, hVV, ?_⟩
  rw [hsv, hVU, hVV]
  have hsqrt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- **Non-trivial Procrustes alignment witness (`Fin 2 × Fin 2`)**: for `U = diagonal ![2, 1]`,
`V = !![0, 3; 2, 0]`, and the reflection `R = !![0, 1; 1, 0] ∈ unitaryGroup (Fin 2) ℝ`, we have
`V * R = diagonal ![3, 2]` and `R` minimizes `Q ↦ ‖V * Q - U‖` over `unitaryGroup (Fin 2) ℝ`,
yielding `(2 * √2 - 2) * U.singularValue 1 ^ 2 * ‖V * R - U‖ ^ 2 < ‖V * Vᵀ - U * Uᵀ‖ ^ 2`
even though `Uᵀ * V` is not positive semidefinite. -/
theorem procrustesLowerBound_swap_witness_fin_two :
    let U : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
    let V : Matrix (Fin 2) (Fin 2) ℝ := !![0, 3; 2, 0]
    let R : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    R ∈ unitaryGroup (Fin 2) ℝ ∧
    ¬ (Uᵀ * V).PosSemidef ∧
    (∀ Q ∈ unitaryGroup (Fin 2) ℝ, ‖V * R - U‖ ≤ ‖V * Q - U‖) ∧
    (2 * Real.sqrt 2 - 2) * U.singularValue 1 ^ 2 * ‖V * R - U‖ ^ 2 <
      ‖V * Vᵀ - U * Uᵀ‖ ^ 2 := by
  let U : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
  let V : Matrix (Fin 2) (Fin 2) ℝ := !![0, 3; 2, 0]
  let R : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  have hRtR : Rᵀ * R = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, Fin.sum_univ_two]
  have hR_unit : R ∈ unitaryGroup (Fin 2) ℝ :=
    mem_unitaryGroup_iff_transpose_mul_self.mpr hRtR
  have hnot_psd : ¬ (Uᵀ * V).PosSemidef := by
    intro h
    have hsym := h.isHermitian.eq
    have h01 := congrFun (congrFun hsym 0) 1
    simp [U, V, Matrix.mul_apply, diagonal] at h01
  have hVR : V * R = diagonal ![3, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [V, R, Matrix.mul_apply, Fin.sum_univ_two, diagonal]
  obtain ⟨hpsd, _, _, _, hlt⟩ := procrustesLowerBound_diag_witness_fin_two
  have hP : (Uᵀ * V * R).PosSemidef := by
    rw [Matrix.mul_assoc, hVR]
    exact hpsd
  have hmin : ∀ Q ∈ unitaryGroup (Fin 2) ℝ, ‖V * R - U‖ ≤ ‖V * Q - U‖ := by
    intro Q hQ
    have hQtQ : Qᵀ * Q = 1 := mem_unitaryGroup_iff_transpose_mul_self.mp hQ
    simpa only [norm_sub_rev] using
      (frobeniusNorm_sub_mul_ge_of_posSemidef_mul U V hRtR hP hQtQ).1
  have hVVt : V * Vᵀ = (diagonal ![3, 2]) * (diagonal ![3, 2])ᵀ := by
    rw [← hVR, mul_orthogonal_mul_transpose V hRtR]
  refine ⟨hR_unit, hnot_psd, hmin, ?_⟩
  rw [hVR, hVVt]
  exact hlt

end FinTwoWitnesses

end Matrix
