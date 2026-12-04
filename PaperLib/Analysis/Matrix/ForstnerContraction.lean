/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.ForstnerDistance
public import PaperLib.Analysis.Matrix.MetricEquivalence
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.Divisibility

/-!
# Triangle Inequality, Additive Contraction, and Perturbation Bounds for Matrix Metrics

For positive definite matrices over an `RCLike` field `𝕜` (and real symmetric positive definite
matrices for the multiplicative Loewner / Thompson factor `Matrix.metricDist`), this module
establishes the metric triangle inequality, additive semidefinite contraction, and quantitative
Euclidean operator- and Frobenius-norm perturbation bounds for the Förstner–Moonen Riemannian
distance `Matrix.forstnerDist` and the Thompson metric `Real.log (Matrix.metricDist · ·)`:

1. **Triangle inequality (`Matrix.forstnerDist_triangle`)**: proved over any `[RCLike 𝕜]` via
   congruence reduction to `B = 1`, compound-matrix spectral-norm submultiplicativity
   (Horn's multiplicative log-majorization for `Mᴴ * M`), Karamata's convex majorization
   inequality for `x ↦ x ^ 2` by Abel summation, and the Euclidean triangle inequality.
2. **Additive contraction (`Matrix.forstnerDist_add_le`)**: proved over any `[RCLike 𝕜]` via
   congruence reduction to `B = 1` and a Courant–Fischer subspace-intersection comparison showing
   every sorted eigenvalue of `(1 + M)^{-1/2} (A + M) (1 + M)^{-1/2}` lies between `1` and the
   corresponding sorted eigenvalue of `A`.
3. **Spectral and Frobenius perturbation bounds for `forstnerDist`**:
   `Matrix.l2_opNorm_sub_le_forstnerDist` and `Matrix.forstnerDist_le_frobenius_div`.
4. **Loewner / Thompson metric contraction, congruence invariance, and perturbation bounds**:
   `Matrix.metricDist_add_le`, `Matrix.metricDist_conj_of_isUnit`,
   `Matrix.l2_opNorm_sub_le_log_metricDist`, and `Matrix.log_metricDist_le_l2_opNorm_div`.
5. **Non-degenerate `Fin 2` witness**:
   `Matrix.exists_forstnerDist_strict_triangle_and_contraction_fin_two`.

## Main declarations

- `Matrix.forstnerDist_triangle`: triangle inequality for `Matrix.forstnerDist`.
- `Matrix.forstnerDist_add_le`: additive contraction `d_F(A + M, B + M) ≤ d_F(A, B)`.
- `Matrix.l2_opNorm_sub_le_forstnerDist`: `‖U - V‖ ≤ ‖V‖ * exp(d_F(U, V)) * d_F(U, V)`.
- `Matrix.forstnerDist_le_frobenius_div`:
  `d_F(U, V) ≤ ‖V⁻¹‖_op * ‖U - V‖_F / (1 - ‖V⁻¹‖_op * ‖U - V‖_op)`.
- `Matrix.metricDist_add_le`: additive contraction `metricDist (M + S) (N + S) ≤ metricDist M N`.
- `Matrix.metricDist_conj_of_isUnit`: congruence invariance
  `metricDist (C * M * Cᵀ) (C * N * Cᵀ) = metricDist M N`.
- `Matrix.l2_opNorm_sub_le_log_metricDist`:
  `‖U - V‖ ≤ ‖V‖ * exp(log (metricDist U V)) * log (metricDist U V)`.
- `Matrix.log_metricDist_le_l2_opNorm_div`:
  `log (metricDist U V) ≤ ‖V⁻¹‖ * ‖U - V‖ / (1 - ‖V⁻¹‖ * ‖U - V‖)`.
- `Matrix.exists_forstnerDist_strict_triangle_and_contraction_fin_two`: concrete non-commuting
  `2 × 2` SPD witness exhibiting strict triangle inequality and strict additive contraction.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder MatrixOrder InnerProductSpace

namespace Matrix

open PaperLib.Matrix (IsPencilEigenbasis isPencilEigenbasis_iff)

/-! ### Private Scalar, Algebraic, and Norm Helpers -/

section Helpers

private lemma abs_exp_sub_one_le (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hx))]
    have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have h2 : (1 - x) * Real.exp x ≤ 1 := by
      calc (1 - x) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith
  · rw [abs_of_nonpos hx, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hx))]
    nlinarith [Real.add_one_le_exp x, Real.one_le_exp (neg_nonneg.mpr hx)]

private lemma abs_log_one_add_le {x : ℝ} (hx : |x| < 1) :
    |Real.log (1 + x)| ≤ |x| / (1 - |x|) := by
  have hx1 : -1 < x := (abs_lt.mp hx).1
  have hx2 : x < 1 := (abs_lt.mp hx).2
  have h1x : 0 < 1 + x := by linarith
  rcases le_total 0 x with h0 | h0
  · rw [abs_of_nonneg h0, abs_of_nonneg (Real.log_nonneg (by linarith))]
    calc Real.log (1 + x) ≤ x := by linarith [Real.log_le_sub_one_of_pos h1x]
      _ ≤ x / (1 - x) := by rw [le_div_iff₀ (by linarith : 0 < 1 - x)]; nlinarith
  · rw [abs_of_nonpos h0, abs_of_nonpos (Real.log_nonpos h1x.le (by linarith)),
      ← Real.log_inv (1 + x)]
    calc Real.log ((1 + x)⁻¹) ≤ (1 + x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x)
      _ = -x / (1 - -x) := by field_simp [h1x.ne']; ring

private lemma sum_sq_le_of_majorized {m : ℕ} {u v : Fin m → ℝ}
    (hu : Antitone u)
    (hpref : ∀ k : ℕ, k ≤ m →
      (∑ j : Fin m with j.val < k, u j) ≤ ∑ j : Fin m with j.val < k, v j)
    (htot : ∑ j : Fin m, u j = ∑ j : Fin m, v j) :
    ∑ j : Fin m, (u j) ^ 2 ≤ ∑ j : Fin m, (v j) ^ 2 := by
  let U : ℕ → ℝ := fun k ↦ if h : k < m then u ⟨k, h⟩ else 0
  let V : ℕ → ℝ := fun k ↦ if h : k < m then v ⟨k, h⟩ else 0
  let T : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.range k, (V i - U i)
  have hpref_range : ∀ k, k ≤ m →
      (∑ i ∈ Finset.range k, (V i - U i)) =
        (∑ j : Fin m with j.val < k, v j) - ∑ j : Fin m with j.val < k, u j := fun k hk ↦ by
    rw [Finset.sum_sub_distrib]; congr 1
    · refine Finset.sum_bij
        (fun i hi ↦ (⟨i, Nat.lt_of_lt_of_le (Finset.mem_range.mp hi) hk⟩ : Fin m))
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩)
        (fun _ _ _ _ h ↦ congrArg Fin.val h)
        (fun j hj ↦ ⟨j.val, Finset.mem_range.mpr (Finset.mem_filter.mp hj).2, rfl⟩)
        (fun i hi ↦ by
          dsimp only [V]
          exact dite_eq_left (Nat.lt_of_lt_of_le (Finset.mem_range.mp hi) hk))
    · refine Finset.sum_bij
        (fun i hi ↦ (⟨i, Nat.lt_of_lt_of_le (Finset.mem_range.mp hi) hk⟩ : Fin m))
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩)
        (fun _ _ _ _ h ↦ congrArg Fin.val h)
        (fun j hj ↦ ⟨j.val, Finset.mem_range.mpr (Finset.mem_filter.mp hj).2, rfl⟩)
        (fun i hi ↦ by
          dsimp only [U]
          exact dite_eq_left (Nat.lt_of_lt_of_le (Finset.mem_range.mp hi) hk))
  have hT_nn : ∀ k, k ≤ m → 0 ≤ T k := fun k hk ↦ by
    rw [show T k = _ from hpref_range k hk]; exact sub_nonneg.mpr (hpref k hk)
  have hT_m : T m = 0 := by
    rw [show T m = _ from hpref_range m le_rfl]
    have hfilt : Finset.univ.filter (fun j : Fin m ↦ j.val < m) = Finset.univ :=
      Finset.filter_true_of_mem fun j _ ↦ j.isLt
    rw [hfilt, htot, sub_self]
  have habel_id : ∀ n,
      (∑ i ∈ Finset.range n, U i * (V i - U i)) =
        (if 0 < n then U (n - 1) * T n else 0) +
          ∑ k ∈ Finset.range (n - 1), (U k - U (k + 1)) * T (k + 1) := by
    intro n; induction n with
    | zero => simp [T]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, show T (n + 1) = T n + (V n - U n) from
        Finset.sum_range_succ _ n]
      cases n with
      | zero => simp [T]
      | succ k =>
        simp only [Nat.succ_pos', ↓reduceIte, Nat.add_sub_cancel, Finset.sum_range_succ]
        ring
  have habel_fin : ∑ j : Fin m, u j * (v j - u j) =
      ∑ i ∈ Finset.range m, U i * (V i - U i) := by
    symm
    refine Finset.sum_bij (fun i hi ↦ ⟨i, Finset.mem_range.mp hi⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ by simpa only [Fin.mk.injEq] using h)
      (fun j _ ↦ ⟨j.val, Finset.mem_range.mpr j.isLt, rfl⟩)
      (fun i hi ↦ by simp [U, V, Finset.mem_range.mp hi])
  have habel : 0 ≤ ∑ j : Fin m, u j * (v j - u j) := by
    rw [habel_fin, habel_id m, hT_m]
    simp only [mul_zero, ite_self, zero_add]
    refine Finset.sum_nonneg fun k hk ↦ ?_
    have hkm : k + 1 < m := by simp only [Finset.mem_range] at hk; omega
    have hU_ge : U (k + 1) ≤ U k := by
      simp only [U, dite_eq_left (by omega : k < m), dite_eq_left hkm]
      exact hu (Fin.mk_le_mk.mpr (Nat.le_succ k))
    exact mul_nonneg (sub_nonneg.mpr hU_ge) (hT_nn (k + 1) (by omega))
  have hsum_le : ∑ j : Fin m, (u j) ^ 2 ≤
      ∑ j : Fin m, ((v j) ^ 2 - 2 * (u j * (v j - u j))) :=
    Finset.sum_le_sum fun j _ ↦ by nlinarith [sq_nonneg (v j - u j)]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_le
  linarith

private lemma sqrt_sum_add_sq_le {m : ℕ} (a b : Fin m → ℝ) :
    Real.sqrt (∑ j : Fin m, (a j + b j) ^ 2) ≤
      Real.sqrt (∑ j : Fin m, (a j) ^ 2) + Real.sqrt (∑ j : Fin m, (b j) ^ 2) := by
  have ha : 0 ≤ ∑ j : Fin m, (a j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hb : 0 ≤ ∑ j : Fin m, (b j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hab : 0 ≤ ∑ j : Fin m, (a j + b j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine (sq_le_sq₀ (Real.sqrt_nonneg _)
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp ?_
  rw [Real.sq_sqrt hab, add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  have hexp : ∑ j : Fin m, (a j + b j) ^ 2 =
      (∑ j : Fin m, (a j) ^ 2) + 2 * (∑ j : Fin m, a j * b j) + (∑ j : Fin m, (b j) ^ 2) := by
    calc ∑ j : Fin m, (a j + b j) ^ 2
        = ∑ j : Fin m, ((a j) ^ 2 + 2 * (a j * b j) + (b j) ^ 2) :=
          Finset.sum_congr rfl fun j _ ↦ by ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcs : ∑ j : Fin m, a j * b j ≤
      Real.sqrt (∑ j : Fin m, (a j) ^ 2) * Real.sqrt (∑ j : Fin m, (b j) ^ 2) := by
    have hle := Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b)
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul ha] at hle
    exact (le_abs_self _).trans hle
  linarith

private lemma submatrix_equiv_mul {𝕜 ι m' : Type*} [RCLike 𝕜] [Fintype ι] [Fintype m']
    (e : m' ≃ ι) (A B : Matrix ι ι 𝕜) :
    (A * B).submatrix e e = A.submatrix e e * B.submatrix e e :=
  submatrix_mul A B e e e e.bijective

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

private lemma isHermitian_inv_cfcSqrt (A : Matrix ι ι 𝕜) : ((CFC.sqrt A)⁻¹).IsHermitian := by
  have hsq : (CFC.sqrt A).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  rw [IsHermitian, conjTranspose_nonsing_inv, hsq.eq]

private lemma isUnit_inv_cfcSqrt {A : Matrix ι ι 𝕜} (hA : A.PosDef) :
    IsUnit ((CFC.sqrt A)⁻¹ : Matrix ι ι 𝕜) :=
  Matrix.isUnit_nonsing_inv_iff.mpr (hA.isStrictlyPositive.isUnit_cfcSqrt A)

private lemma cfcSqrt_mul_inv_cfcSqrt {A : Matrix ι ι 𝕜} (hA : A.PosDef) :
    CFC.sqrt A * (CFC.sqrt A)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (hA.isStrictlyPositive.isUnit_cfcSqrt A))

private lemma inv_cfcSqrt_mul_cfcSqrt {A : Matrix ι ι 𝕜} (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹ * CFC.sqrt A = 1 :=
  Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (hA.isStrictlyPositive.isUnit_cfcSqrt A))

private lemma inv_cfcSqrt_mul_inv_cfcSqrt {A : Matrix ι ι 𝕜} (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹ = A⁻¹ := by
  have h1 := forstnerMiddle_one_right hA
  rwa [forstnerMiddle_def, Matrix.mul_one] at h1

private lemma forstnerMiddle_eq_conjTranspose_mul_self {A C : Matrix ι ι 𝕜} (hC : C.PosDef) :
    forstnerMiddle A C = (CFC.sqrt C * (CFC.sqrt A)⁻¹)ᴴ * (CFC.sqrt C * (CFC.sqrt A)⁻¹) := by
  rw [forstnerMiddle_def, conjTranspose_mul, (isHermitian_inv_cfcSqrt A).eq,
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)).isHermitian.eq]
  calc (CFC.sqrt A)⁻¹ * C * (CFC.sqrt A)⁻¹
      = (CFC.sqrt A)⁻¹ * (CFC.sqrt C * CFC.sqrt C) * (CFC.sqrt A)⁻¹ := by
          rw [CFC.sqrt_mul_sqrt_self C hC.posSemidef.nonneg]
    _ = (CFC.sqrt A)⁻¹ * CFC.sqrt C * (CFC.sqrt C * (CFC.sqrt A)⁻¹) := by
          simp only [Matrix.mul_assoc]

private lemma submatrix_equiv_inv {m' : Type*} [Fintype m'] [DecidableEq m'] (e : m' ≃ ι)
    {A : Matrix ι ι 𝕜} (hA : IsUnit A) : A⁻¹.submatrix e e = (A.submatrix e e)⁻¹ :=
  (Matrix.inv_eq_right_inv (by rw [← submatrix_equiv_mul e,
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA), submatrix_one_equiv])).symm

private lemma forstnerDist_submatrix_equiv {m' : Type*} [Fintype m'] [DecidableEq m'] (e : m' ≃ ι)
    {A B : Matrix ι ι 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    forstnerDist (A.submatrix e e) (B.submatrix e e) = forstnerDist A B := by
  rw [forstnerDist_def, forstnerDist_def]; congr 1
  have hAe : (A.submatrix e e).PosDef := hA.submatrix e.injective
  have hBe : (B.submatrix e e).PosDef := hB.submatrix e.injective
  have hsqrt_sub : (CFC.sqrt A).submatrix e e = CFC.sqrt (A.submatrix e e) := by
    have hsqe : ((CFC.sqrt A).submatrix e e).PosSemidef :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).submatrix e
    symm
    refine (CFC.sqrt_eq_iff (A.submatrix e e) _ hAe.posSemidef.nonneg hsqe.nonneg).mpr ?_
    rw [← submatrix_equiv_mul e, CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
  have hmid : forstnerMiddle (A.submatrix e e) (B.submatrix e e) =
      (forstnerMiddle A B).submatrix e e := by
    rw [forstnerMiddle_def, forstnerMiddle_def, ← hsqrt_sub,
      ← submatrix_equiv_inv e (hA.isStrictlyPositive.isUnit_cfcSqrt A),
      ← submatrix_equiv_mul e, ← submatrix_equiv_mul e]
  have hchar : (forstnerMiddle (A.submatrix e e) (B.submatrix e e)).charpoly =
      Polynomial.X ^ 0 * (forstnerMiddle A B).charpoly := by
    rw [pow_zero, one_mul, hmid]
    simp only [Matrix.charpoly, Matrix.charmatrix]
    rw [← det_submatrix_equiv_self e]; congr 1; ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, show e i ≠ e j from fun h ↦ hij (e.injective h)]
  rw [forstnerDistSq_eq_sum_sq_log_eigenvalues hAe hBe,
    forstnerDistSq_eq_sum_sq_log_eigenvalues hA hB,
    (posDef_forstnerMiddle hAe hBe).isHermitian.sum_comp_eigenvalues_of_charpoly_eq_X_pow_mul
      (posDef_forstnerMiddle hA hB).isHermitian hchar (fun t : ℝ ↦ (Real.log t) ^ 2),
    zero_smul, zero_add]

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_cfcSqrt_sq {A : Matrix ι ι 𝕜} (hA : A.PosSemidef) :
    ‖CFC.sqrt A‖ ^ 2 = ‖A‖ := by
  rw [sq, ← l2_opNorm_conjTranspose_mul_self (CFC.sqrt A),
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq,
    CFC.sqrt_mul_sqrt_self A hA.nonneg]

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_inv_cfcSqrt_sq {A : Matrix ι ι 𝕜} (hA : A.PosDef) :
    ‖(CFC.sqrt A)⁻¹‖ ^ 2 = ‖A⁻¹‖ := by
  rw [sq, ← l2_opNorm_conjTranspose_mul_self (CFC.sqrt A)⁻¹, (isHermitian_inv_cfcSqrt A).eq,
    inv_cfcSqrt_mul_inv_cfcSqrt hA]

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_sub_le_of_abs_log_eigenvalues {U V : Matrix ι ι 𝕜}
    (hU : U.PosDef) (hV : V.PosDef) {d : ℝ} (hd : 0 ≤ d)
    (heig : ∀ i : ι, |Real.log ((posDef_forstnerMiddle hV hU).isHermitian.eigenvalues i)| ≤ d) :
    ‖U - V‖ ≤ ‖V‖ * Real.exp d * d := by
  let M : Matrix ι ι 𝕜 := forstnerMiddle V U
  have hM : M.PosDef := posDef_forstnerMiddle hV hU
  have hUV : U - V = CFC.sqrt V * (M - 1) * CFC.sqrt V := by
    have h1 : CFC.sqrt V * M * CFC.sqrt V = U := by
      simp only [M, forstnerMiddle_def]
      calc CFC.sqrt V * ((CFC.sqrt V)⁻¹ * U * (CFC.sqrt V)⁻¹) * CFC.sqrt V
          = (CFC.sqrt V * (CFC.sqrt V)⁻¹) * U * ((CFC.sqrt V)⁻¹ * CFC.sqrt V) := by
              simp only [Matrix.mul_assoc]
        _ = U := by
              rw [cfcSqrt_mul_inv_cfcSqrt hV, inv_cfcSqrt_mul_cfcSqrt hV,
                Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h1,
      CFC.sqrt_mul_sqrt_self V hV.posSemidef.nonneg]
  have hM1_norm : ‖M - 1‖ ≤ Real.exp d * d := by
    have hspec : M - 1 = (hM.isHermitian.eigenvectorUnitary : Matrix ι ι 𝕜) *
        diagonal (fun i ↦ ((hM.isHermitian.eigenvalues i - 1 : ℝ) : 𝕜)) *
        (hM.isHermitian.eigenvectorUnitary : Matrix ι ι 𝕜)ᴴ := by
      have h0 := hM.isHermitian.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] at h0
      have hUU : (hM.isHermitian.eigenvectorUnitary : Matrix ι ι 𝕜) *
          (hM.isHermitian.eigenvectorUnitary : Matrix ι ι 𝕜)ᴴ = 1 := by
        simpa only [Unitary.coe_star, star_eq_conjTranspose] using
          Unitary.coe_mul_star_self hM.isHermitian.eigenvectorUnitary
      have hdiag : diagonal (fun i ↦ ((hM.isHermitian.eigenvalues i - 1 : ℝ) : 𝕜)) =
          diagonal (RCLike.ofReal ∘ hM.isHermitian.eigenvalues) - 1 := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU, ← h0]
    rw [hspec, l2_opNorm_unitary_conj, l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Real.exp_pos _).le hd)).mpr fun i ↦ ?_
    rw [RCLike.norm_ofReal]
    set z : ℝ := Real.log (hM.isHermitian.eigenvalues i)
    have hlam : hM.isHermitian.eigenvalues i = Real.exp z :=
      (Real.exp_log (hM.eigenvalues_pos i)).symm
    calc |hM.isHermitian.eigenvalues i - 1|
        = |Real.exp z - 1| := by rw [hlam]
      _ ≤ |z| * Real.exp |z| := abs_exp_sub_one_le z
      _ ≤ d * Real.exp d :=
            mul_le_mul (heig i) (Real.exp_le_exp.mpr (heig i)) (Real.exp_pos _).le hd
      _ = Real.exp d * d := mul_comm _ _
  calc ‖U - V‖
      = ‖CFC.sqrt V * (M - 1) * CFC.sqrt V‖ := by rw [hUV]
    _ ≤ ‖CFC.sqrt V * (M - 1)‖ * ‖CFC.sqrt V‖ := l2_opNorm_mul _ _
    _ ≤ (‖CFC.sqrt V‖ * ‖M - 1‖) * ‖CFC.sqrt V‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
    _ = ‖CFC.sqrt V‖ ^ 2 * ‖M - 1‖ := by ring
    _ = ‖V‖ * ‖M - 1‖ := by rw [l2_opNorm_cfcSqrt_sq hV.posSemidef]
    _ ≤ ‖V‖ * (Real.exp d * d) := mul_le_mul_of_nonneg_left hM1_norm (norm_nonneg V)
    _ = ‖V‖ * Real.exp d * d := by ring

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_mul_le_l2_opNorm_mul_frobenius (A B : Matrix ι ι 𝕜) :
    ‖A * B‖ ≤
      @Norm.norm (Matrix ι ι 𝕜)
        (instL2OpNormedAddCommGroup (𝕜 := 𝕜) (m := ι) (n := ι)).toNorm A * ‖B‖ := by
  have hfrob_sq : ∀ M : Matrix ι ι 𝕜,
      ‖M‖ ^ 2 = ∑ j : ι, ‖(EuclideanSpace.equiv ι 𝕜).symm (fun i ↦ M i j)‖ ^ 2 := fun M ↦ by
    rw [norm_sq_eq_re_inner (𝕜 := 𝕜), frobenius_inner_eq_sum_conj_mul, Finset.sum_comm, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← RCLike.inner_apply', inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    rfl
  let instL2 := instL2OpNormedAddCommGroup (𝕜 := 𝕜) (m := ι) (n := ι)
  let opA : ℝ := @Norm.norm (Matrix ι ι 𝕜) instL2.toNorm A
  have hopA_nn : 0 ≤ opA :=
    @norm_nonneg (Matrix ι ι 𝕜) instL2.toSeminormedAddCommGroup.toSeminormedAddGroup A
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hopA_nn (norm_nonneg _))).mp ?_
  rw [mul_pow, hfrob_sq (A * B), hfrob_sq B, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let colB : EuclideanSpace 𝕜 ι := (EuclideanSpace.equiv ι 𝕜).symm (fun i ↦ B i j)
  have hcol : (EuclideanSpace.equiv ι 𝕜).symm (fun i ↦ (A * B) i j) =
      (EuclideanSpace.equiv ι 𝕜).symm (A *ᵥ colB.ofLp) := by
    apply WithLp.ofLp_injective 2; ext i
    simp [colB, Matrix.mul_apply, mulVec, dotProduct]
  rw [hcol]
  have hle : ‖(EuclideanSpace.equiv ι 𝕜).symm (A *ᵥ colB.ofLp)‖ ≤ opA * ‖colB‖ := by
    let _ := instL2OpNormedAddCommGroup (m := ι) (n := ι) (𝕜 := 𝕜)
    exact A.l2_opNorm_mulVec colB
  calc ‖(EuclideanSpace.equiv ι 𝕜).symm (A *ᵥ colB.ofLp)‖ ^ 2
      ≤ (opA * ‖colB‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = opA ^ 2 * ‖colB‖ ^ 2 := mul_pow _ _ 2

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_mul_le_frobenius_mul_l2_opNorm (A B : Matrix ι ι 𝕜) :
    ‖A * B‖ ≤
      ‖A‖ * @Norm.norm (Matrix ι ι 𝕜)
        (instL2OpNormedAddCommGroup (𝕜 := 𝕜) (m := ι) (n := ι)).toNorm B := by
  have hB :
      @Norm.norm (Matrix ι ι 𝕜)
          (instL2OpNormedAddCommGroup (𝕜 := 𝕜) (m := ι) (n := ι)).toNorm Bᴴ =
        @Norm.norm (Matrix ι ι 𝕜)
          (instL2OpNormedAddCommGroup (𝕜 := 𝕜) (m := ι) (n := ι)).toNorm B := by
    let _ := instL2OpNormedAddCommGroup (m := ι) (n := ι) (𝕜 := 𝕜)
    exact l2_opNorm_conjTranspose B
  calc ‖A * B‖ = ‖(A * B)ᴴ‖ := (frobenius_norm_conjTranspose (A * B)).symm
    _ = ‖Bᴴ * Aᴴ‖ := by rw [conjTranspose_mul]
    _ ≤ @Norm.norm (Matrix ι ι 𝕜)
          (instL2OpNormedAddCommGroup (𝕜 := 𝕜) (m := ι) (n := ι)).toNorm Bᴴ * ‖Aᴴ‖ :=
        frobenius_norm_mul_le_l2_opNorm_mul_frobenius Bᴴ Aᴴ
    _ = ‖A‖ * @Norm.norm (Matrix ι ι 𝕜)
          (instL2OpNormedAddCommGroup (𝕜 := 𝕜) (m := ι) (n := ι)).toNorm B := by
        rw [hB, frobenius_norm_conjTranspose, mul_comm]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_eq_sum_sq_eigenvalues {X : Matrix ι ι 𝕜} (hX : X.IsHermitian) :
    ‖X‖ ^ 2 = ∑ i : ι, (hX.eigenvalues i) ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := 𝕜), frobenius_inner_eq_trace_conjTranspose_mul, hX.eq, ← sq,
    hX.trace_pow_eq_sum_eigenvalues_pow 2, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← RCLike.ofReal_pow, RCLike.ofReal_re]

private lemma IsHermitian.eigenvalues₀_eq_of_charpoly_eq {A B : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hchar : A.charpoly = B.charpoly) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by
  apply List.ofFn_injective
  rw [← hA.sort_roots_charpoly_eq_eigenvalues₀, ← hB.sort_roots_charpoly_eq_eigenvalues₀, hchar]

end Helpers

/-! ### 1. Triangle Inequality for `Matrix.forstnerDist` -/

section TriangleInequality

open scoped Matrix.Norms.L2Operator

private def compoundMatrix {R : Type*} [CommRing R] {m : ℕ}
    (k : ℕ) (A : Matrix (Fin m) (Fin m) R) : Matrix (Fin k ↪o Fin m) (Fin k ↪o Fin m) R :=
  Matrix.of fun I J ↦ (A.submatrix I J).det

private lemma compoundMatrix_diagonal {R : Type*} [CommRing R] {m : ℕ}
    (k : ℕ) [DecidableEq (Fin k ↪o Fin m)] (d : Fin m → R) :
    compoundMatrix k (diagonal d) =
      diagonal (fun I : Fin k ↪o Fin m ↦ ∏ i : Fin k, d (I i)) := by
  ext I J; dsimp only [compoundMatrix, Matrix.of_apply]
  by_cases hIJ : I = J
  · subst hIJ; rw [diagonal_apply_eq, submatrix_diagonal _ _ I.injective, det_diagonal]; rfl
  · rw [diagonal_apply_ne _ hIJ]
    have hne : ∃ i : Fin k, I i ∉ Set.range J := by
      by_contra h; push Not at h
      have hcard : (Finset.univ.image I).card = (Finset.univ.image J).card := by
        rw [Finset.card_image_of_injective _ I.injective,
          Finset.card_image_of_injective _ J.injective]
      have hsub : Finset.univ.image I ⊆ Finset.univ.image J := fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        rcases h i with ⟨j, hj⟩; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
      have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
      exact hIJ (OrderEmbedding.eq_of_range_eq (by ext x; simpa using congrArg (x ∈ ·) heq))
    rcases hne with ⟨i, hi⟩
    exact det_eq_zero_of_row_eq_zero i fun j ↦ diagonal_apply_ne d fun heq ↦ hi ⟨j, heq.symm⟩

private lemma compoundMatrix_one {R : Type*} [CommRing R] {m : ℕ}
    (k : ℕ) [DecidableEq (Fin k ↪o Fin m)] :
    compoundMatrix k (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  rw [← diagonal_one, compoundMatrix_diagonal]
  ext I J; by_cases h : I = J
  · subst h; simp
  · simp [h]

private lemma compoundMatrix_conjTranspose {R : Type*} [CommRing R] [StarRing R] {m : ℕ}
    (k : ℕ) (A : Matrix (Fin m) (Fin m) R) :
    (compoundMatrix k A)ᴴ = compoundMatrix k Aᴴ := by
  ext I J
  rw [conjTranspose_apply, compoundMatrix, Matrix.of_apply, compoundMatrix, Matrix.of_apply,
    ← conjTranspose_submatrix, det_conjTranspose]

private lemma compoundMatrix_mul {R : Type*} [CommRing R] {m : ℕ}
    (k : ℕ) (A B : Matrix (Fin m) (Fin m) R) :
    compoundMatrix k (A * B) = compoundMatrix k A * compoundMatrix k B := by
  classical
  ext I J
  dsimp only [compoundMatrix, Matrix.of_apply]
  rw [Matrix.mul_apply, submatrix_mul A B I id J Function.bijective_id,
    det_mul_eq_sum_prod_mul_det_submatrix]
  have hzero : ∀ f : Fin k → Fin m, ¬ Function.Injective f →
      (∏ i, (A.submatrix I id) i (f i)) * ((B.submatrix id J).submatrix f id).det = 0 := by
    intro f hf; obtain ⟨i₁, i₂, hfeq, hne⟩ := Function.not_injective_iff.mp hf
    rw [det_zero_of_row_eq hne (by ext j; simp [hfeq]), mul_zero]
  rw [← Finset.sum_filter_of_ne (p := fun f : Fin k → Fin m ↦ Function.Injective f)
    (fun f _ hne ↦ by by_contra h; exact hne (hzero f h))]
  have hbij : ∑ p : (Fin k ↪o Fin m) × Equiv.Perm (Fin k),
        (∏ i, (A.submatrix I id) i ((p.1 : Fin k → Fin m) (p.2 i))) *
          ((B.submatrix id J).submatrix ((p.1 : Fin k → Fin m) ∘ p.2) id).det =
      ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin m ↦ Function.Injective f),
        (∏ i, (A.submatrix I id) i (f i)) * ((B.submatrix id J).submatrix f id).det := by
    refine Finset.sum_bij (fun p _ ↦ (p.1 : Fin k → Fin m) ∘ p.2)
      (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1.injective.comp p.2.injective⟩)
      ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨K₁, σ₁⟩ _ ⟨K₂, σ₂⟩ _ hfun
      have hrange : Set.range (K₁ : Fin k → Fin m) = Set.range (K₂ : Fin k → Fin m) := by
        have hr : ∀ (K : Fin k ↪o Fin m) (σ : Equiv.Perm (Fin k)),
            Set.range ((K : Fin k → Fin m) ∘ σ) = Set.range (K : Fin k → Fin m) := fun K σ ↦ by
          rw [Set.range_comp, σ.range_eq_univ, Set.image_univ]
        rw [← hr K₁ σ₁, ← hr K₂ σ₂, hfun]
      have hK : K₁ = K₂ := OrderEmbedding.eq_of_range_eq hrange
      subst hK
      exact Prod.ext rfl (Equiv.ext fun i ↦ K₁.injective (congrFun hfun i))
    · intro f hf
      have hfinj : Function.Injective f := (Finset.mem_filter.mp hf).2
      let s : Finset (Fin m) := Finset.univ.image f
      have hs : s.card = k := by rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin]
      let e : Fin k ≃o s := s.orderIsoOfFin hs
      let g : Fin k → Fin k := fun i ↦ e.symm ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
      have hg_inj : Function.Injective g := fun i j hij ↦ by
        have h1 := congrArg (fun x ↦ (e x : Fin m)) hij
        simp only [g, OrderIso.apply_symm_apply] at h1; exact hfinj h1
      refine ⟨(s.orderEmbOfFin hs, Equiv.ofBijective g ⟨hg_inj,
        Finite.injective_iff_surjective.mp hg_inj⟩), Finset.mem_univ _, ?_⟩
      ext i
      have hi : s.orderEmbOfFin hs (g i) = f i := by
        rw [← Finset.coe_orderIsoOfFin_apply s hs (g i)]
        exact congrArg Subtype.val
          (e.apply_symm_apply ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)
      exact congrArg Fin.val hi
  rw [← hbij, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  dsimp only [Matrix.of_apply]
  rw [← det_transpose (A.submatrix I K), det_apply', Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hsubB : (B.submatrix id J).submatrix (K ∘ σ) id = (B.submatrix K J).submatrix σ id := by
    ext i j; rfl
  rw [hsubB, det_permute]; simp only [submatrix_apply, transpose_apply, id_eq]; ring

private lemma exists_unitary_diag_eigenvalues₀ {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) 𝕜} (hA : A.IsHermitian) :
    ∃ U : Matrix (Fin m) (Fin m) 𝕜, U ∈ unitaryGroup (Fin m) 𝕜 ∧
      A = U * diagonal (fun i : Fin m ↦
        (hA.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm i) : 𝕜)) * Uᴴ := by
  let e : Fin m ≃ Fin m := (Fin.castOrderIso (Fintype.card_fin m).symm).toEquiv.trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m))))
  let P : Matrix (Fin m) (Fin m) 𝕜 := Matrix.of fun i j ↦ if i = e j then 1 else 0
  have hP_unit : P ∈ unitaryGroup (Fin m) 𝕜 := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    ext i j; simp only [Matrix.mul_apply, conjTranspose_apply, P, Matrix.of_apply]
    rw [Finset.sum_eq_single (e.symm j)]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · intro b _ hb; simp [show j ≠ e b from fun h ↦ hb (e.symm_apply_eq.mpr h).symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  let U₀ : Matrix (Fin m) (Fin m) 𝕜 := hA.eigenvectorUnitary
  refine ⟨U₀ * P, mul_mem hA.eigenvectorUnitary.2 hP_unit, ?_⟩
  have hP_diag : P * diagonal (fun i : Fin m ↦
        (hA.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm i) : 𝕜)) * Pᴴ =
      diagonal (fun i : Fin m ↦ (hA.eigenvalues i : 𝕜)) := by
    ext i j; simp only [Matrix.mul_apply, diagonal_apply, conjTranspose_apply, P, Matrix.of_apply]
    rw [Finset.sum_eq_single (e.symm j)]
    · rw [Finset.sum_eq_single (e.symm i)]
      · by_cases hij : i = j
        · subst hij; simp only [Equiv.apply_symm_apply, ↓reduceIte, mul_one, star_one]
          simpa [e] using (hA.eigenvalues_apply_equivOfCardEq
            (Fin.cast (Fintype.card_fin m).symm (e.symm i))).symm
        · simp [hij, show e.symm i ≠ e.symm j from fun h ↦ hij (e.symm.injective h)]
      · intro a _ ha; simp [show i ≠ e a from fun h ↦ ha (e.symm_apply_eq.mpr h).symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb; simp [show j ≠ e b from fun h ↦ hb (e.symm_apply_eq.mpr h).symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hspec : A = U₀ * diagonal (fun i ↦ (hA.eigenvalues i : 𝕜)) * U₀ᴴ := by
    have h0 := hA.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h0; exact h0
  conv_lhs => rw [hspec]
  rw [← hP_diag, conjTranspose_mul]; simp only [Matrix.mul_assoc]

private lemma compoundMatrix_mem_unitaryGroup {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (k : ℕ) [DecidableEq (Fin k ↪o Fin m)] {U : Matrix (Fin m) (Fin m) 𝕜}
    (hU : U ∈ unitaryGroup (Fin m) 𝕜) :
    compoundMatrix k U ∈ unitaryGroup (Fin k ↪o Fin m) 𝕜 := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, compoundMatrix_conjTranspose,
    ← compoundMatrix_mul,
    show U * Uᴴ = 1 by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU,
    compoundMatrix_one]

private lemma compoundMatrix_spectral_diag {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (k : ℕ) [DecidableEq (Fin k ↪o Fin m)] {A U : Matrix (Fin m) (Fin m) 𝕜} (d : Fin m → ℝ)
    (hspec : A = U * diagonal (fun i : Fin m ↦ (d i : 𝕜)) * Uᴴ) :
    compoundMatrix k A = compoundMatrix k U *
      diagonal (fun I : Fin k ↪o Fin m ↦ ((∏ i : Fin k, d (I i) : ℝ) : 𝕜)) *
      (compoundMatrix k U)ᴴ := by
  conv_lhs => rw [hspec]
  rw [compoundMatrix_mul, compoundMatrix_mul, ← compoundMatrix_conjTranspose,
    compoundMatrix_diagonal]
  have hdiag : diagonal (fun I : Fin k ↪o Fin m ↦ ∏ i : Fin k, (d (I i) : 𝕜)) =
      diagonal (fun I : Fin k ↪o Fin m ↦ ((∏ i : Fin k, d (I i) : ℝ) : 𝕜)) := by
    congr 1; ext I; exact (RCLike.ofReal_prod Finset.univ (fun i ↦ d (I i))).symm
  rw [hdiag]

private lemma PosSemidef.l2_opNorm_compoundMatrix {𝕜 : Type*} [RCLike 𝕜] {m k : ℕ}
    [DecidableEq (Fin k ↪o Fin m)] {A : Matrix (Fin m) (Fin m) 𝕜} (hA : A.PosSemidef)
    (hk : k ≤ m) :
    ‖compoundMatrix k A‖ =
      ∏ j : Fin k, hA.isHermitian.eigenvalues₀
        (Fin.castLE (by simpa [Fintype.card_fin] using hk) j) := by
  obtain ⟨U, hU, hspec⟩ := exists_unitary_diag_eigenvalues₀ hA.isHermitian
  set d : Fin m → ℝ := fun i ↦ hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm i)
  have hd_nonneg : ∀ i, 0 ≤ d i := fun i ↦ hA.eigenvalues₀_nonneg _
  let CU : unitaryGroup (Fin k ↪o Fin m) 𝕜 :=
    ⟨compoundMatrix k U, compoundMatrix_mem_unitaryGroup k hU⟩
  rw [compoundMatrix_spectral_diag k d hspec,
    show compoundMatrix k U = (CU : Matrix _ _ 𝕜) from rfl,
    ← star_eq_conjTranspose, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  change _ = ∏ j : Fin k, d (Fin.castLE hk j)
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (Finset.prod_nonneg fun i _ ↦ hd_nonneg _)).mpr
      fun I ↦ ?_
    rw [RCLike.norm_ofReal, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ hd_nonneg _)]
    refine Finset.prod_le_prod₀ (fun i _ ↦ hd_nonneg (I i)) fun i _ ↦
      hA.isHermitian.eigenvalues₀_antitone ?_
    change (i : ℕ) ≤ (I i : ℕ)
    have hle : ∀ n : ℕ, ∀ (h : n < k), n ≤ (I ⟨n, h⟩ : ℕ) := by
      intro n; induction n with
      | zero => intro _; exact Nat.zero_le _
      | succ n ih =>
          intro hn
          have hlt : (I ⟨n, Nat.lt_of_succ_lt hn⟩ : ℕ) < (I ⟨n + 1, hn⟩ : ℕ) :=
            I.lt_iff_lt.mpr (by simp)
          exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hn)) hlt)
    exact hle i.val i.isLt
  · have hle := norm_le_pi_norm (fun I : Fin k ↪o Fin m ↦ ((∏ i : Fin k, d (I i) : ℝ) : 𝕜))
      (Fin.castLEOrderEmb hk)
    rwa [RCLike.norm_ofReal, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ hd_nonneg _)] at hle

private lemma forstnerDist_triangle_one_fin {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {A C : Matrix (Fin m) (Fin m) 𝕜} (hA : A.PosDef) (hC : C.PosDef) :
    forstnerDist A C ≤ forstnerDist A 1 + forstnerDist 1 C := by
  classical
  have hM : (forstnerMiddle A C).PosDef := posDef_forstnerMiddle hA hC
  have hAinv : A⁻¹.PosDef := hA.inv
  let hcard : Fintype.card (Fin m) = m := Fintype.card_fin m
  let evM : Fin m → ℝ := fun j ↦ hM.isHermitian.eigenvalues₀ (Fin.cast hcard.symm j)
  let evAinv : Fin m → ℝ := fun j ↦ hAinv.isHermitian.eigenvalues₀ (Fin.cast hcard.symm j)
  let evC : Fin m → ℝ := fun j ↦ hC.isHermitian.eigenvalues₀ (Fin.cast hcard.symm j)
  have hpos : ∀ {P : Matrix (Fin m) (Fin m) 𝕜} (hP : P.PosDef) (j : Fin m),
      0 < hP.isHermitian.eigenvalues₀ (Fin.cast hcard.symm j) := fun hP j ↦ by
    rw [← hP.isHermitian.eigenvalues_apply_equivOfCardEq]; exact hP.eigenvalues_pos _
  let u : Fin m → ℝ := fun j ↦ Real.log (evM j)
  let a : Fin m → ℝ := fun j ↦ Real.log (evAinv j)
  let b : Fin m → ℝ := fun j ↦ Real.log (evC j)
  have hu_anti : Antitone u := fun i j hij ↦
    Real.log_le_log (hpos hM j) (hM.isHermitian.eigenvalues₀_antitone (by simpa using hij))
  have hprod_le : ∀ k, k ≤ m →
      (∏ j : Fin m with j.val < k, evM j) ≤
        (∏ j : Fin m with j.val < k, evC j) * (∏ j : Fin m with j.val < k, evAinv j) := by
    intro k hk
    have hfilt : ∀ (f : Fin m → ℝ),
        (∏ j : Fin m with j.val < k, f j) = ∏ j : Fin k, f (Fin.castLE hk j) := fun f ↦ by
      have hmap := Finset.prod_map Finset.univ (Fin.castLEEmb hk) f
      simp only [Fin.castLEEmb_apply] at hmap
      rw [← hmap]; congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
      exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
    have hcomp_eq : ∀ {P : Matrix (Fin m) (Fin m) 𝕜} (hP : P.PosSemidef),
        ∏ j : Fin k, hP.isHermitian.eigenvalues₀ (Fin.cast hcard.symm (Fin.castLE hk j)) =
          ‖compoundMatrix k P‖ := fun {P} hP ↦ by
      rw [hP.l2_opNorm_compoundMatrix hk]
      exact Finset.prod_congr rfl fun j _ ↦ congrArg _ (Fin.ext rfl)
    rw [hfilt evM, hfilt evC, hfilt evAinv, hcomp_eq hM.posSemidef, hcomp_eq hC.posSemidef,
      hcomp_eq hAinv.posSemidef]
    let X : Matrix (Fin m) (Fin m) 𝕜 := CFC.sqrt C * (CFC.sqrt A)⁻¹
    have hC_sq : ‖compoundMatrix k (CFC.sqrt C)‖ ^ 2 = ‖compoundMatrix k C‖ := by
      rw [sq, ← l2_opNorm_conjTranspose_mul_self, compoundMatrix_conjTranspose,
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)).isHermitian.eq,
        ← compoundMatrix_mul, CFC.sqrt_mul_sqrt_self C hC.posSemidef.nonneg]
    have hA_sq : ‖compoundMatrix k (CFC.sqrt A)⁻¹‖ ^ 2 = ‖compoundMatrix k A⁻¹‖ := by
      rw [sq, ← l2_opNorm_conjTranspose_mul_self, compoundMatrix_conjTranspose,
        (isHermitian_inv_cfcSqrt A).eq, ← compoundMatrix_mul, inv_cfcSqrt_mul_inv_cfcSqrt hA]
    calc ‖compoundMatrix k (forstnerMiddle A C)‖
        = ‖compoundMatrix k (Xᴴ * X)‖ := by rw [forstnerMiddle_eq_conjTranspose_mul_self hC]
      _ = ‖(compoundMatrix k X)ᴴ * compoundMatrix k X‖ := by
            rw [compoundMatrix_mul, compoundMatrix_conjTranspose]
      _ = ‖compoundMatrix k X‖ ^ 2 := by rw [l2_opNorm_conjTranspose_mul_self, sq]
      _ = ‖compoundMatrix k (CFC.sqrt C) * compoundMatrix k (CFC.sqrt A)⁻¹‖ ^ 2 := by
            rw [compoundMatrix_mul]
      _ ≤ (‖compoundMatrix k (CFC.sqrt C)‖ * ‖compoundMatrix k (CFC.sqrt A)⁻¹‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_mul _ _) 2
      _ = ‖compoundMatrix k C‖ * ‖compoundMatrix k A⁻¹‖ := by rw [mul_pow, hC_sq, hA_sq]
  have hpref : ∀ k, k ≤ m →
      (∑ j : Fin m with j.val < k, u j) ≤ ∑ j : Fin m with j.val < k, (a j + b j) := by
    intro k hk
    rw [Finset.sum_add_distrib, add_comm]
    have hposM : ∀ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < k), evM j ≠ 0 :=
      fun j _ ↦ (hpos hM j).ne'
    have hposC : ∀ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < k), evC j ≠ 0 :=
      fun j _ ↦ (hpos hC j).ne'
    have hposA : ∀ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < k), evAinv j ≠ 0 :=
      fun j _ ↦ (hpos hAinv j).ne'
    rw [← Real.log_prod hposM, ← Real.log_prod hposC, ← Real.log_prod hposA,
      ← Real.log_mul (Finset.prod_ne_zero_iff.mpr hposC) (Finset.prod_ne_zero_iff.mpr hposA)]
    exact Real.log_le_log (Finset.prod_pos fun j _ ↦ hpos hM j) (hprod_le k hk)
  have hfull_det : ∀ {P : Matrix (Fin m) (Fin m) 𝕜} (hP : P.PosDef),
      (∏ j : Fin m, hP.isHermitian.eigenvalues₀ (Fin.cast hcard.symm j)) = RCLike.re P.det := by
    intro P hP
    rw [hP.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod, RCLike.ofReal_re]
    let e := (Fin.castOrderIso hcard.symm).toEquiv.trans
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m))))
    exact Fintype.prod_equiv e _ _ fun j ↦ by
      simp only [e, Equiv.trans_apply, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply,
        hP.isHermitian.eigenvalues_apply_equivOfCardEq]
  have hdet_eq : (forstnerMiddle A C).det = A⁻¹.det * C.det := by
    rw [forstnerMiddle_def, Matrix.det_mul, Matrix.det_mul,
      show ((CFC.sqrt A)⁻¹).det * C.det * ((CFC.sqrt A)⁻¹).det =
        (((CFC.sqrt A)⁻¹).det * ((CFC.sqrt A)⁻¹).det) * C.det by ring,
      ← Matrix.det_mul, inv_cfcSqrt_mul_inv_cfcSqrt hA]
  have htot : ∑ j : Fin m, u j = ∑ j : Fin m, (a j + b j) := by
    rw [Finset.sum_add_distrib,
      ← Real.log_prod (fun j _ ↦ (hpos hM j).ne'),
      ← Real.log_prod (fun j _ ↦ (hpos hAinv j).ne'),
      ← Real.log_prod (fun j _ ↦ (hpos hC j).ne'),
      ← Real.log_mul (Finset.prod_pos fun j _ ↦ hpos hAinv j).ne'
        (Finset.prod_pos fun j _ ↦ hpos hC j).ne']
    congr 1
    rw [hfull_det hM, hfull_det hAinv, hfull_det hC, hdet_eq]
    have hre : ∀ {P : Matrix (Fin m) (Fin m) 𝕜}, P.IsHermitian →
        P.det = ((RCLike.re P.det : ℝ) : 𝕜) := fun {P} hP ↦ by
      have hconj : star P.det = P.det := by rw [← det_conjTranspose, hP.eq]
      exact (RCLike.conj_eq_iff_re.mp (by simpa [RCLike.star_def] using hconj)).symm
    conv_lhs =>
      rw [hre hAinv.isHermitian, hre hC.isHermitian, ← RCLike.ofReal_mul, RCLike.ofReal_re]
  have hkaramata : ∑ j : Fin m, (u j) ^ 2 ≤ ∑ j : Fin m, (a j + b j) ^ 2 :=
    sum_sq_le_of_majorized hu_anti hpref htot
  have hu_eq : forstnerDistSq A C = ∑ j : Fin m, (u j) ^ 2 := by
    rw [forstnerDistSq_eq_sum_sq_log_eigenvalues₀ hA hC]
    exact (Fintype.sum_equiv (Fin.castOrderIso hcard.symm).toEquiv _ _ fun _ ↦ rfl).symm
  have ha_eq : forstnerDistSq A 1 = ∑ j : Fin m, (a j) ^ 2 := by
    rw [forstnerDistSq_eq_sum_sq_log_eigenvalues₀ hA PosDef.one]
    have heig : (posDef_forstnerMiddle hA PosDef.one).isHermitian.eigenvalues₀ =
        hAinv.isHermitian.eigenvalues₀ :=
      IsHermitian.eigenvalues₀_eq_of_charpoly_eq _ _ (by rw [forstnerMiddle_one_right hA])
    simp_rw [heig]
    exact (Fintype.sum_equiv (Fin.castOrderIso hcard.symm).toEquiv _ _ fun _ ↦ rfl).symm
  have hb_eq : forstnerDistSq 1 C = ∑ j : Fin m, (b j) ^ 2 := by
    rw [forstnerDistSq_eq_sum_sq_log_eigenvalues₀ PosDef.one hC]
    have heig : (posDef_forstnerMiddle PosDef.one hC).isHermitian.eigenvalues₀ =
        hC.isHermitian.eigenvalues₀ :=
      IsHermitian.eigenvalues₀_eq_of_charpoly_eq _ _ (by rw [forstnerMiddle_one_left])
    simp_rw [heig]
    exact (Fintype.sum_equiv (Fin.castOrderIso hcard.symm).toEquiv _ _ fun _ ↦ rfl).symm
  rw [forstnerDist_def, forstnerDist_def, forstnerDist_def, hu_eq, ha_eq, hb_eq]
  exact (Real.sqrt_le_sqrt hkaramata).trans (sqrt_sum_add_sq_le a b)

/-- **Triangle inequality for the Förstner–Moonen Riemannian distance**: for positive definite
matrices `A, B, C : Matrix ι ι 𝕜` over `[RCLike 𝕜]`,
`forstnerDist A C ≤ forstnerDist A B + forstnerDist B C`. -/
theorem forstnerDist_triangle {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {A B C : Matrix ι ι 𝕜} (hA : A.PosDef) (hB : B.PosDef) (hC : C.PosDef) :
    forstnerDist A C ≤ forstnerDist A B + forstnerDist B C := by
  let N : Matrix ι ι 𝕜 := (CFC.sqrt B)⁻¹
  have hN : IsUnit N := isUnit_inv_cfcSqrt hB
  let A' : Matrix ι ι 𝕜 := N * A * Nᴴ
  let C' : Matrix ι ι 𝕜 := N * C * Nᴴ
  have hB' : N * B * Nᴴ = 1 := by rw [(isHermitian_inv_cfcSqrt B).eq]; exact forstnerMiddle_self hB
  have hA' : A'.PosDef := by
    simpa only [A', star_eq_conjTranspose] using
      (Matrix.IsUnit.posDef_star_right_conjugate_iff hN).mpr hA
  have hC' : C'.PosDef := by
    simpa only [C', star_eq_conjTranspose] using
      (Matrix.IsUnit.posDef_star_right_conjugate_iff hN).mpr hC
  rw [← forstnerDist_conj_of_isUnit hA hC hN, ← forstnerDist_conj_of_isUnit hA hB hN,
    ← forstnerDist_conj_of_isUnit hB hC hN, hB']
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  rw [← forstnerDist_submatrix_equiv e hA' hC',
    ← forstnerDist_submatrix_equiv e hA' PosDef.one,
    ← forstnerDist_submatrix_equiv e PosDef.one hC',
    submatrix_one_equiv]
  exact forstnerDist_triangle_one_fin (hA'.submatrix e.injective) (hC'.submatrix e.injective)

end TriangleInequality

/-! ### 2. Additive Contraction for `Matrix.forstnerDist` -/

section AdditiveContraction

private lemma exists_submodule_rayleigh_ge {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι 𝕜} (hP : P.IsHermitian) (j : Fin (Fintype.card ι)) :
    ∃ V : Submodule 𝕜 (EuclideanSpace 𝕜 ι),
      Module.finrank 𝕜 V = (j : ℕ) + 1 ∧
      ∀ v ∈ V, hP.eigenvalues₀ j * ‖v‖ ^ 2 ≤ RCLike.re ⟪P.toEuclideanLin v, v⟫_𝕜 := by
  have hTP := isSymmetric_toEuclideanLin_iff.mpr hP
  obtain ⟨V, hV, hge⟩ := hTP.exists_submodule_forall_unit_eigenvalue_le_re_inner
    finrank_euclideanSpace j
  refine ⟨V, hV, fun v hvV ↦ ?_⟩
  by_cases hv0 : v = 0
  · simp [hv0]
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    set w : EuclideanSpace 𝕜 ι := ((‖v‖⁻¹ : ℝ) : 𝕜) • v
    have hw1 : ‖w‖ = 1 := by
      rw [norm_smul, RCLike.norm_ofReal, abs_inv, abs_of_pos hnv, inv_mul_cancel₀ hnv.ne']
    have hw := hge w (V.smul_mem _ hvV) hw1
    have hscale : RCLike.re ⟪P.toEuclideanLin w, w⟫_𝕜 =
        (‖v‖ ^ 2)⁻¹ * RCLike.re ⟪P.toEuclideanLin v, v⟫_𝕜 := by
      simp only [w, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal, ← mul_assoc,
        ← RCLike.ofReal_mul, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul,
        sub_zero, sq, mul_inv]
    rw [hscale] at hw
    have hmul := mul_le_mul_of_nonneg_right hw (sq_nonneg ‖v‖)
    rwa [mul_assoc, mul_comm (RCLike.re _), ← mul_assoc,
      inv_mul_cancel₀ (sq_pos_of_pos hnv).ne', one_mul] at hmul

private lemma exists_rayleigh_le_of_finrank {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι 𝕜} (hP : P.IsHermitian) (j : Fin (Fintype.card ι))
    (W : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) (hW : Module.finrank 𝕜 W = (j : ℕ) + 1) :
    ∃ v ∈ W, v ≠ 0 ∧ RCLike.re ⟪P.toEuclideanLin v, v⟫_𝕜 ≤ hP.eigenvalues₀ j * ‖v‖ ^ 2 := by
  have hTP := isSymmetric_toEuclideanLin_iff.mpr hP
  obtain ⟨v, hvW, hv1, hle⟩ := hTP.exists_unit_vector_re_inner_le_eigenvalue
    finrank_euclideanSpace j W hW
  refine ⟨v, hvW, fun h0 ↦ by simp [h0] at hv1, ?_⟩
  simpa only [hv1, one_pow, mul_one, IsHermitian.eigenvalues₀] using hle

private lemma eigenvalues₀_add_sandwich_between {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] {A M : Matrix ι ι 𝕜} (hA : A.PosDef) (hM : M.PosSemidef)
    (j : Fin (Fintype.card ι)) :
    let h1M : ((1 : Matrix ι ι 𝕜) + M).PosDef := PosDef.one.add_posSemidef hM
    let hH : (forstnerMiddle (1 + M) (A + M)).PosDef :=
      posDef_forstnerMiddle h1M (hA.add_posSemidef hM)
    let eigA : ℝ := hA.isHermitian.eigenvalues₀ j
    let eigH : ℝ := hH.isHermitian.eigenvalues₀ j
    (1 ≤ eigA → 1 ≤ eigH ∧ eigH ≤ eigA) ∧ (eigA ≤ 1 → eigA ≤ eigH ∧ eigH ≤ 1) := by
  intro h1M hH eigA eigH
  let S : Matrix ι ι 𝕜 := CFC.sqrt (1 + M)
  have hS_herm : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (1 + M))).isHermitian
  have hS_sq : S * S = 1 + M := CFC.sqrt_mul_sqrt_self (1 + M) h1M.posSemidef.nonneg
  have hS_inv_mul : S⁻¹ * S = 1 := inv_cfcSqrt_mul_cfcSqrt h1M
  have hS_mul_inv : S * S⁻¹ = 1 := cfcSqrt_mul_inv_cfcSqrt h1M
  let eS : EuclideanSpace 𝕜 ι ≃ₗ[𝕜] EuclideanSpace 𝕜 ι :=
    LinearEquiv.ofLinearMap S.toEuclideanLin S⁻¹.toEuclideanLin
      (by ext1 v; simp only [LinearMap.comp_apply, LinearMap.id_apply,
        ← mul_toEuclideanLin_apply, hS_mul_inv, toEuclideanLin, toLpLin_one])
      (by ext1 v; simp only [LinearMap.comp_apply, LinearMap.id_apply,
        ← mul_toEuclideanLin_apply, hS_inv_mul, toEuclideanLin, toLpLin_one])
  have hquad : ∀ v : EuclideanSpace 𝕜 ι,
      RCLike.re ⟪(forstnerMiddle (1 + M) (A + M)).toEuclideanLin (S.toEuclideanLin v),
        S.toEuclideanLin v⟫_𝕜 =
        RCLike.re ⟪A.toEuclideanLin v, v⟫_𝕜 + RCLike.re ⟪M.toEuclideanLin v, v⟫_𝕜 ∧
      ‖S.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 + RCLike.re ⟪M.toEuclideanLin v, v⟫_𝕜 := by
    intro v
    have hre_symm : ∀ {P : Matrix ι ι 𝕜}, P.IsHermitian → ∀ x : EuclideanSpace 𝕜 ι,
        RCLike.re ⟪P.toEuclideanLin x, x⟫_𝕜 = RCLike.re ⟪x, P.toEuclideanLin x⟫_𝕜 := fun _ x ↦ by
      rw [← inner_conj_symm, RCLike.conj_re]
    have h1 : ⟪S.toEuclideanLin v,
        (forstnerMiddle (1 + M) (A + M)).toEuclideanLin (S.toEuclideanLin v)⟫_𝕜 =
        ⟪v, (A + M).toEuclideanLin v⟫_𝕜 := by
      have hSHS : Sᴴ * forstnerMiddle (1 + M) (A + M) * S = A + M := by
        rw [hS_herm.eq, forstnerMiddle_def]
        calc S * (S⁻¹ * (A + M) * S⁻¹) * S
            = (S * S⁻¹) * (A + M) * (S⁻¹ * S) := by simp only [Matrix.mul_assoc]
          _ = A + M := by rw [hS_mul_inv, hS_inv_mul, Matrix.one_mul, Matrix.mul_one]
      rw [inner_toEuclideanLin_toEuclideanLin, hSHS]
    have h2 : ⟪S.toEuclideanLin v, S.toEuclideanLin v⟫_𝕜 =
        ⟪v, ((1 : Matrix ι ι 𝕜) + M).toEuclideanLin v⟫_𝕜 := by
      have hSS : Sᴴ * 1 * S = 1 + M := by rw [Matrix.mul_one, hS_herm.eq, hS_sq]
      simpa only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, hSS] using
        S.inner_toEuclideanLin_toEuclideanLin (1 : Matrix ι ι 𝕜) v
    constructor
    · rw [hre_symm hH.isHermitian, h1, map_add, LinearMap.add_apply, inner_add_right, map_add,
        ← hre_symm hA.isHermitian, ← hre_symm hM.isHermitian]
    · have hre2 := congrArg RCLike.re h2
      rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re,
        map_add, LinearMap.add_apply, inner_add_right, map_add,
        show (1 : Matrix ι ι 𝕜).toEuclideanLin v = v by
          simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply],
        inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re,
        ← hre_symm hM.isHermitian] at hre2
      exact hre2
  have hM_nonneg : ∀ v : EuclideanSpace 𝕜 ι, 0 ≤ RCLike.re ⟪M.toEuclideanLin v, v⟫_𝕜 := fun v ↦ by
    rw [← inner_conj_symm, RCLike.conj_re]
    have hdot : ⟪v, M.toEuclideanLin v⟫_𝕜 = star v.ofLp ⬝ᵥ M *ᵥ v.ofLp := by
      simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply', dotProduct, RCLike.star_def,
        Pi.star_apply]
    rw [hdot]; exact (RCLike.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg v.ofLp)).1
  have hlo : ∃ v : EuclideanSpace 𝕜 ι, S.toEuclideanLin v ≠ 0 ∧
      (eigA - eigH) * ‖v‖ ^ 2 + (1 - eigH) * RCLike.re ⟪M.toEuclideanLin v, v⟫_𝕜 ≤ 0 := by
    obtain ⟨V, hVdim, hVge⟩ := exists_submodule_rayleigh_ge hA.isHermitian j
    obtain ⟨u, hu, hu0, hule⟩ := exists_rayleigh_le_of_finrank hH.isHermitian j
      (V.map S.toEuclideanLin) ((LinearEquiv.finrank_map_eq eS V).trans hVdim)
    obtain ⟨v, hvV, rfl⟩ := Submodule.mem_map.mp hu
    have hq := hquad v
    have hAv := hVge v hvV
    exact ⟨v, hu0, by
      dsimp only [eigA, eigH]
      rw [hq.1, hq.2, mul_add] at hule
      rw [sub_mul, sub_mul, one_mul]
      linarith⟩
  have hhi : ∃ v : EuclideanSpace 𝕜 ι, v ≠ 0 ∧
      (eigH - eigA) * ‖v‖ ^ 2 + (eigH - 1) * RCLike.re ⟪M.toEuclideanLin v, v⟫_𝕜 ≤ 0 := by
    obtain ⟨U, hUdim, hUge⟩ := exists_submodule_rayleigh_ge hH.isHermitian j
    obtain ⟨v, hv, hv0, hvle⟩ := exists_rayleigh_le_of_finrank hA.isHermitian j
      (U.map S⁻¹.toEuclideanLin) ((LinearEquiv.finrank_map_eq eS.symm U).trans hUdim)
    obtain ⟨u, huU, hvu⟩ := Submodule.mem_map.mp hv
    have hu_eq : S.toEuclideanLin v = u := by
      rw [← hvu, ← mul_toEuclideanLin_apply, hS_mul_inv]
      simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply]
    have hq := hquad v
    have hHu := hu_eq ▸ hUge u huU
    exact ⟨v, hv0, by
      dsimp only [eigA, eigH]
      rw [hq.1, hq.2, mul_add] at hHu
      rw [sub_mul, sub_mul, one_mul]
      linarith⟩
  obtain ⟨v₁, hv₁0, hv₁⟩ := hlo
  obtain ⟨v₂, hv₂0, hv₂⟩ := hhi
  have hq₁ := hquad v₁
  have hM₁ := hM_nonneg v₁
  have hM₂ := hM_nonneg v₂
  have hnv₁ : 0 < ‖S.toEuclideanLin v₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv₁0)
  have hnv₂ : 0 < ‖v₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv₂0)
  refine ⟨fun hge ↦ ⟨by nlinarith [sq_nonneg ‖v₁‖], by nlinarith⟩,
    fun hle ↦ ⟨by nlinarith [sq_nonneg ‖v₁‖], by nlinarith⟩⟩

/-- **Additive contraction for the Förstner–Moonen Riemannian distance**: adding a positive
semidefinite matrix `M` to positive definite matrices `A, B : Matrix ι ι 𝕜` contracts their
Förstner–Moonen distance: `forstnerDist (A + M) (B + M) ≤ forstnerDist A B`. -/
theorem forstnerDist_add_le {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {A B M : Matrix ι ι 𝕜} (hA : A.PosDef) (hB : B.PosDef) (hM : M.PosSemidef) :
    forstnerDist (A + M) (B + M) ≤ forstnerDist A B := by
  let N : Matrix ι ι 𝕜 := (CFC.sqrt B)⁻¹
  have hN : IsUnit N := isUnit_inv_cfcSqrt hB
  let A' : Matrix ι ι 𝕜 := N * A * Nᴴ
  let M' : Matrix ι ι 𝕜 := N * M * Nᴴ
  have hB' : N * B * Nᴴ = 1 := by rw [(isHermitian_inv_cfcSqrt B).eq]; exact forstnerMiddle_self hB
  have hA' : A'.PosDef := by
    simpa only [A', star_eq_conjTranspose] using
      (Matrix.IsUnit.posDef_star_right_conjugate_iff hN).mpr hA
  have hM' : M'.PosSemidef := hM.mul_mul_conjTranspose_same N
  have hAM' : N * (A + M) * Nᴴ = A' + M' := by simp only [A', M', Matrix.mul_add, Matrix.add_mul]
  have hBM' : N * (B + M) * Nᴴ = 1 + M' := by rw [Matrix.mul_add, Matrix.add_mul, hB']
  rw [← forstnerDist_conj_of_isUnit (hA.add_posSemidef hM) (hB.add_posSemidef hM) hN,
    ← forstnerDist_conj_of_isUnit hA hB hN, hAM', hBM', hB',
    forstnerDist_comm (hA'.add_posSemidef hM') (PosDef.one.add_posSemidef hM'),
    forstnerDist_comm hA' PosDef.one, forstnerDist_def, forstnerDist_def]
  refine Real.sqrt_le_sqrt ?_
  rw [forstnerDistSq_eq_sum_sq_log_eigenvalues₀ (PosDef.one.add_posSemidef hM')
      (hA'.add_posSemidef hM'),
    forstnerDistSq_eq_sum_sq_log_eigenvalues₀ PosDef.one hA']
  have heig1 : (posDef_forstnerMiddle PosDef.one hA').isHermitian.eigenvalues₀ =
      hA'.isHermitian.eigenvalues₀ :=
    IsHermitian.eigenvalues₀_eq_of_charpoly_eq _ _ (by rw [forstnerMiddle_one_left])
  simp_rw [heig1]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hbt := eigenvalues₀_add_sandwich_between hA' hM' j
  dsimp only at hbt
  set eigA := hA'.isHermitian.eigenvalues₀ j
  set hMid := posDef_forstnerMiddle (PosDef.one.add_posSemidef hM') (hA'.add_posSemidef hM')
  set eigH := hMid.isHermitian.eigenvalues₀ j
  have heigA_pos : 0 < eigA := by
    dsimp only [eigA]
    rw [← hA'.isHermitian.eigenvalues_apply_equivOfCardEq]
    exact hA'.eigenvalues_pos _
  have heigH_pos : 0 < eigH := by
    dsimp only [eigH]
    rw [← hMid.isHermitian.eigenvalues_apply_equivOfCardEq]
    exact hMid.eigenvalues_pos _
  rcases le_total 1 eigA with hge | hle
  · obtain ⟨h1μ, hμlam⟩ := hbt.1 hge
    exact pow_le_pow_left₀ (Real.log_nonneg h1μ) (Real.log_le_log heigH_pos hμlam) 2
  · obtain ⟨hlamμ, hμ1⟩ := hbt.2 hle
    have hlog_le : Real.log eigA ≤ Real.log eigH := Real.log_le_log heigA_pos hlamμ
    have hlog_np : Real.log eigH ≤ 0 := Real.log_nonpos heigH_pos.le hμ1
    simpa only [neg_sq] using pow_le_pow_left₀ (by linarith : 0 ≤ -Real.log eigH)
      (by linarith : -Real.log eigH ≤ -Real.log eigA) 2

end AdditiveContraction

/-! ### 3. Spectral and Frobenius Perturbation Bounds for `Matrix.forstnerDist` -/

section ForstnerPerturbation

open scoped Matrix.Norms.L2Operator

/-- **Euclidean operator-norm perturbation bound from `forstnerDist`**: for positive definite
`U, V : Matrix ι ι 𝕜` over `[RCLike 𝕜]`,
`‖U - V‖ ≤ ‖V‖ * Real.exp (forstnerDist U V) * forstnerDist U V`. -/
theorem l2_opNorm_sub_le_forstnerDist {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {U V : Matrix ι ι 𝕜} (hU : U.PosDef) (hV : V.PosDef) :
    ‖U - V‖ ≤ ‖V‖ * Real.exp (forstnerDist U V) * forstnerDist U V := by
  refine l2_opNorm_sub_le_of_abs_log_eigenvalues hU hV (forstnerDist_nonneg U V) fun i ↦ ?_
  have hsq : (Real.log ((posDef_forstnerMiddle hV hU).isHermitian.eigenvalues i)) ^ 2 ≤
      forstnerDistSq U V := by
    rw [forstnerDistSq_comm hU hV, forstnerDistSq_eq_sum_sq_log_eigenvalues hV hU]
    exact Finset.single_le_sum
      (f := fun j ↦ (Real.log ((posDef_forstnerMiddle hV hU).isHermitian.eigenvalues j)) ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hle := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, ← forstnerDist_def] at hle

/-- **Frobenius-norm upper perturbation bound on `forstnerDist`**: for positive definite
`U, V : Matrix ι ι 𝕜` over `[RCLike 𝕜]` satisfying `‖V⁻¹‖_op * ‖U - V‖_op < 1`,
`forstnerDist U V ≤ ‖V⁻¹‖_op * ‖U - V‖_F / (1 - ‖V⁻¹‖_op * ‖U - V‖_op)`. -/
theorem forstnerDist_le_frobenius_div {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {U V : Matrix ι ι 𝕜} (hU : U.PosDef) (hV : V.PosDef)
    (hsmall : ‖V⁻¹‖ * ‖U - V‖ < 1) :
    forstnerDist U V ≤
      ‖V⁻¹‖ *
        @Norm.norm (Matrix ι ι 𝕜)
          (frobeniusSeminormedAddCommGroup (m := ι) (n := ι) (α := 𝕜)).toNorm (U - V) /
        (1 - ‖V⁻¹‖ * ‖U - V‖) := by
  let X : Matrix ι ι 𝕜 := (CFC.sqrt V)⁻¹ * (U - V) * (CFC.sqrt V)⁻¹
  have hX_herm : X.IsHermitian := by
    simpa only [forstnerMiddle_def] using
      isHermitian_forstnerMiddle V (hU.isHermitian.sub hV.isHermitian)
  have hmid : forstnerMiddle V U = 1 + X := by
    rw [forstnerMiddle_def, show X = (CFC.sqrt V)⁻¹ * U * (CFC.sqrt V)⁻¹ -
      (CFC.sqrt V)⁻¹ * V * (CFC.sqrt V)⁻¹ by simp only [X, Matrix.mul_sub, Matrix.sub_mul],
      ← forstnerMiddle_def V V, forstnerMiddle_self hV, add_sub_cancel]
  have hX_op : ‖X‖ ≤ ‖V⁻¹‖ * ‖U - V‖ := by
    calc ‖X‖ ≤ ‖(CFC.sqrt V)⁻¹ * (U - V)‖ * ‖(CFC.sqrt V)⁻¹‖ := l2_opNorm_mul _ _
      _ ≤ (‖(CFC.sqrt V)⁻¹‖ * ‖U - V‖) * ‖(CFC.sqrt V)⁻¹‖ :=
            mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
      _ = ‖(CFC.sqrt V)⁻¹‖ ^ 2 * ‖U - V‖ := by ring
      _ = ‖V⁻¹‖ * ‖U - V‖ := by rw [l2_opNorm_inv_cfcSqrt_sq hV]
  have hX_lt : ‖X‖ < 1 := hX_op.trans_lt hsmall
  have h1r_pos : 0 < 1 - ‖V⁻¹‖ * ‖U - V‖ := sub_pos.mpr hsmall
  have h1X_pos : 0 < 1 - ‖X‖ := sub_pos.mpr hX_lt
  have hX_frob :
      @Norm.norm (Matrix ι ι 𝕜)
          (frobeniusSeminormedAddCommGroup (m := ι) (n := ι) (α := 𝕜)).toNorm X ≤
        ‖V⁻¹‖ *
          @Norm.norm (Matrix ι ι 𝕜)
            (frobeniusSeminormedAddCommGroup (m := ι) (n := ι) (α := 𝕜)).toNorm (U - V) := by
    calc @Norm.norm (Matrix ι ι 𝕜)
          (frobeniusSeminormedAddCommGroup (m := ι) (n := ι) (α := 𝕜)).toNorm X
        ≤ @Norm.norm (Matrix ι ι 𝕜)
            (frobeniusSeminormedAddCommGroup (m := ι) (n := ι) (α := 𝕜)).toNorm
            ((CFC.sqrt V)⁻¹ * (U - V)) * ‖(CFC.sqrt V)⁻¹‖ :=
          frobenius_norm_mul_le_frobenius_mul_l2_opNorm _ _
      _ ≤ (‖(CFC.sqrt V)⁻¹‖ *
            @Norm.norm (Matrix ι ι 𝕜)
              (frobeniusSeminormedAddCommGroup (m := ι) (n := ι) (α := 𝕜)).toNorm (U - V)) *
            ‖(CFC.sqrt V)⁻¹‖ :=
          mul_le_mul_of_nonneg_right (frobenius_norm_mul_le_l2_opNorm_mul_frobenius _ _)
            (norm_nonneg _)
      _ = ‖(CFC.sqrt V)⁻¹‖ ^ 2 *
            @Norm.norm (Matrix ι ι 𝕜)
              (frobeniusSeminormedAddCommGroup (m := ι) (n := ι) (α := 𝕜)).toNorm (U - V) := by
          ring
      _ = ‖V⁻¹‖ *
            @Norm.norm (Matrix ι ι 𝕜)
              (frobeniusSeminormedAddCommGroup (m := ι) (n := ι) (α := 𝕜)).toNorm (U - V) := by
          rw [l2_opNorm_inv_cfcSqrt_sq hV]
  have h1X_spec : forstnerMiddle V U = (hX_herm.eigenvectorUnitary : Matrix ι ι 𝕜) *
      diagonal (fun i ↦ ((1 + hX_herm.eigenvalues i : ℝ) : 𝕜)) *
      (hX_herm.eigenvectorUnitary : Matrix ι ι 𝕜)ᴴ := by
    have h0 := hX_herm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] at h0
    have hUU : (hX_herm.eigenvectorUnitary : Matrix ι ι 𝕜) *
        (hX_herm.eigenvectorUnitary : Matrix ι ι 𝕜)ᴴ = 1 := by
      simpa only [Unitary.coe_star, star_eq_conjTranspose] using
        Unitary.coe_mul_star_self hX_herm.eigenvectorUnitary
    have hdiag : diagonal (fun i ↦ ((1 + hX_herm.eigenvalues i : ℝ) : 𝕜)) =
        1 + diagonal (RCLike.ofReal ∘ hX_herm.eigenvalues) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hmid, hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUU, ← h0]
  have hchar : (forstnerMiddle V U).charpoly =
      (diagonal (fun i ↦ ((1 + hX_herm.eigenvalues i : ℝ) : 𝕜))).charpoly := by
    rw [h1X_spec, charpoly_mul_comm, ← Matrix.mul_assoc,
      show (hX_herm.eigenvectorUnitary : Matrix ι ι 𝕜)ᴴ *
        (hX_herm.eigenvectorUnitary : Matrix ι ι 𝕜) = 1 by
          simpa only [Unitary.coe_star, star_eq_conjTranspose] using
            Unitary.coe_star_mul_self hX_herm.eigenvectorUnitary,
      Matrix.one_mul]
  have hdist_sq : forstnerDistSq U V = ∑ i : ι, (Real.log (1 + hX_herm.eigenvalues i)) ^ 2 := by
    rw [forstnerDistSq_comm hU hV, forstnerDistSq_eq_sum_sq_log_eigenvalues hV hU]
    have hroots : Multiset.map (posDef_forstnerMiddle hV hU).isHermitian.eigenvalues
          Finset.univ.val =
        Multiset.map (fun i ↦ 1 + hX_herm.eigenvalues i) Finset.univ.val := by
      have h1 := (posDef_forstnerMiddle hV hU).isHermitian.roots_charpoly_eq_eigenvalues
      have h2 : (diagonal (fun i ↦ ((1 + hX_herm.eigenvalues i : ℝ) : 𝕜))).charpoly.roots =
          Multiset.map (RCLike.ofReal ∘ fun i ↦ 1 + hX_herm.eigenvalues i) Finset.univ.val := by
        rw [charpoly_diagonal, Polynomial.roots_prod]
        · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
          rfl
        · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _
      have h3 : Multiset.map (RCLike.ofReal (K := 𝕜) ∘
            (posDef_forstnerMiddle hV hU).isHermitian.eigenvalues) Finset.univ.val =
          Multiset.map (RCLike.ofReal (K := 𝕜) ∘
            fun i ↦ 1 + hX_herm.eigenvalues i) Finset.univ.val := by
        rw [← h1, hchar, h2]
      have h4 := congrArg (Multiset.map (RCLike.re (K := 𝕜))) h3
      simpa only [Multiset.map_map, Function.comp_def, RCLike.ofReal_re] using h4
    change (Multiset.map ((fun t : ℝ ↦ (Real.log t) ^ 2) ∘
        (posDef_forstnerMiddle hV hU).isHermitian.eigenvalues) Finset.univ.val).sum = _
    rw [← Multiset.map_map (fun t : ℝ ↦ (Real.log t) ^ 2), hroots, Multiset.map_map]
    rfl
  have hsum_le : forstnerDistSq U V ≤
      (@Norm.norm (Matrix ι ι 𝕜)
        (frobeniusSeminormedAddCommGroup (m := ι) (n := ι) (α := 𝕜)).toNorm X /
        (1 - ‖X‖)) ^ 2 := by
    rw [hdist_sq, div_pow, frobenius_norm_sq_eq_sum_sq_eigenvalues hX_herm, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hxi_le : |hX_herm.eigenvalues i| ≤ ‖X‖ := by
      rw [hX_herm.l2_opNorm_eq_norm_eigenvalues]
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm hX_herm.eigenvalues i
    have hlog_le : |Real.log (1 + hX_herm.eigenvalues i)| ≤
        |hX_herm.eigenvalues i| / (1 - ‖X‖) :=
      (abs_log_one_add_le (hxi_le.trans_lt hX_lt)).trans
        (div_le_div_of_nonneg_left (abs_nonneg _) h1X_pos (by linarith))
    simpa only [sq_abs, div_pow] using pow_le_pow_left₀ (abs_nonneg _) hlog_le 2
  have hfrob_nn : 0 ≤
      @Norm.norm (Matrix ι ι 𝕜)
        (frobeniusSeminormedAddCommGroup (m := ι) (n := ι) (α := 𝕜)).toNorm X :=
    @norm_nonneg (Matrix ι ι 𝕜)
      (frobeniusSeminormedAddCommGroup (m := ι) (n := ι) (α := 𝕜)).toSeminormedAddGroup X
  rw [forstnerDist_def]
  calc Real.sqrt (forstnerDistSq U V)
      ≤ @Norm.norm (Matrix ι ι 𝕜)
            (frobeniusSeminormedAddCommGroup (m := ι) (n := ι) (α := 𝕜)).toNorm X /
          (1 - ‖X‖) := by
          have h := Real.sqrt_le_sqrt hsum_le
          rwa [Real.sqrt_sq (div_nonneg hfrob_nn h1X_pos.le)] at h
    _ ≤ ‖V⁻¹‖ *
          @Norm.norm (Matrix ι ι 𝕜)
            (frobeniusSeminormedAddCommGroup (m := ι) (n := ι) (α := 𝕜)).toNorm (U - V) /
          (1 - ‖V⁻¹‖ * ‖U - V‖) :=
        div_le_div₀ (mul_nonneg (norm_nonneg _)
          (@norm_nonneg (Matrix ι ι 𝕜)
            (frobeniusSeminormedAddCommGroup (m := ι) (n := ι) (α := 𝕜)).toSeminormedAddGroup
            (U - V)))
          hX_frob h1r_pos (by linarith)

end ForstnerPerturbation

/-! ### 4. Loewner / Thompson Metric Contraction, Invariance, and Perturbation Bounds -/

section MetricDistContraction

open scoped Matrix.Norms.L2Operator

private lemma conjugate_le_conjugate_real {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℝ} (C : Matrix ι ι ℝ) (hle : A ≤ B) :
    C * A * Cᵀ ≤ C * B * Cᵀ := by
  rw [Matrix.le_iff] at hle ⊢
  have hsub : C * B * Cᵀ - C * A * Cᵀ = C * (B - A) * Cᵀ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  simpa only [hsub, conjTranspose_eq_transpose_of_trivial] using
    hle.mul_mul_conjTranspose_same C

/-- **Additive contraction for the multiplicative Loewner / Thompson factor**: adding a positive
semidefinite matrix `S` to positive definite `M, N : Matrix ι ι ℝ` contracts `metricDist`:
`metricDist (M + S) (N + S) ≤ metricDist M N`. -/
theorem metricDist_add_le {ι : Type*} [Finite ι]
    {M N S : Matrix ι ι ℝ} (hM : M.PosDef) (hN : N.PosDef) (hS : S.PosSemidef) :
    metricDist (M + S) (N + S) ≤ metricDist M N := by
  rw [metricDist_le_iff (hM.add_posSemidef hS) (hN.add_posSemidef hS)]
  have hd1 : 1 ≤ metricDist M N := one_le_metricDist hM hN
  refine ⟨hd1, ?_, ?_⟩
  · rw [smul_add]
    have hS_lo : (metricDist M N)⁻¹ • S ≤ S := by
      rw [Matrix.le_iff, show S - (metricDist M N)⁻¹ • S = (1 - (metricDist M N)⁻¹) • S by
        rw [sub_smul, one_smul]]
      exact hS.smul (sub_nonneg.mpr (inv_le_one_of_one_le₀ hd1))
    exact add_le_add (inv_metricDist_smul_le hM hN) hS_lo
  · rw [smul_add]
    have hS_hi : S ≤ metricDist M N • S := by
      rw [Matrix.le_iff, show metricDist M N • S - S = (metricDist M N - 1) • S by
        rw [sub_smul, one_smul]]
      exact hS.smul (sub_nonneg.mpr hd1)
    exact add_le_add (le_metricDist_smul hM hN) hS_hi

/-- **Congruence invariance for the multiplicative Loewner / Thompson factor**: for positive
definite `M, N : Matrix ι ι ℝ` and invertible `C`,
`metricDist (C * M * Cᵀ) (C * N * Cᵀ) = metricDist M N`. -/
theorem metricDist_conj_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M N C : Matrix ι ι ℝ} (hM : M.PosDef) (hN : N.PosDef) (hC : IsUnit C) :
    metricDist (C * M * Cᵀ) (C * N * Cᵀ) = metricDist M N := by
  have hCM : (C * M * Cᵀ).PosDef := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (Matrix.IsUnit.posDef_star_right_conjugate_iff hC).mpr hM
  have hCN : (C * N * Cᵀ).PosDef := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (Matrix.IsUnit.posDef_star_right_conjugate_iff hC).mpr hN
  have hle_dir : ∀ {A B P : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) (hP : IsUnit P),
      metricDist (P * A * Pᵀ) (P * B * Pᵀ) ≤ metricDist A B := fun {A B P} hA hB hP ↦ by
    have hPA : (P * A * Pᵀ).PosDef := by
      simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
        (Matrix.IsUnit.posDef_star_right_conjugate_iff hP).mpr hA
    have hPB : (P * B * Pᵀ).PosDef := by
      simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
        (Matrix.IsUnit.posDef_star_right_conjugate_iff hP).mpr hB
    rw [metricDist_le_iff hPA hPB]
    refine ⟨one_le_metricDist hA hB, ?_, ?_⟩
    · simpa only [Matrix.mul_smul, Matrix.smul_mul] using
        conjugate_le_conjugate_real P (inv_metricDist_smul_le hA hB)
    · simpa only [Matrix.mul_smul, Matrix.smul_mul] using
        conjugate_le_conjugate_real P (le_metricDist_smul hA hB)
  refine le_antisymm (hle_dir hM hN hC) ?_
  have hCinv : IsUnit C⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hC
  have hCdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC
  have hundo : ∀ X : Matrix ι ι ℝ, C⁻¹ * (C * X * Cᵀ) * (C⁻¹)ᵀ = X := fun X ↦ by
    have htr_inv : (C⁻¹)ᵀ = (Cᵀ)⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_ |>.symm
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul C hCdet, Matrix.transpose_one]
    rw [htr_inv]
    calc C⁻¹ * (C * X * Cᵀ) * (Cᵀ)⁻¹
        = (C⁻¹ * C) * X * (Cᵀ * (Cᵀ)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = X := by
          rw [Matrix.nonsing_inv_mul C hCdet,
            Matrix.mul_nonsing_inv Cᵀ (by rwa [Matrix.det_transpose]),
            Matrix.one_mul, Matrix.mul_one]
  simpa only [hundo M, hundo N] using hle_dir hCM hCN hCinv

/-- **Euclidean operator-norm perturbation bound from the Thompson metric `log (metricDist U V)`**:
for positive definite `U, V : Matrix ι ι ℝ`,
`‖U - V‖ ≤ ‖V‖ * Real.exp (Real.log (metricDist U V)) * Real.log (metricDist U V)`. -/
theorem l2_opNorm_sub_le_log_metricDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U V : Matrix ι ι ℝ} (hU : U.PosDef) (hV : V.PosDef) :
    ‖U - V‖ ≤ ‖V‖ * Real.exp (Real.log (metricDist U V)) * Real.log (metricDist U V) := by
  let M : Matrix ι ι ℝ := forstnerMiddle V U
  have hM : M.PosDef := posDef_forstnerMiddle hV hU
  let d : ℝ := metricDist U V
  have hd1 : 1 ≤ d := one_le_metricDist hU hV
  have hd_pos : 0 < d := zero_lt_one.trans_le hd1
  have htr : ((CFC.sqrt V)⁻¹)ᵀ = (CFC.sqrt V)⁻¹ := by
    rw [← conjTranspose_eq_transpose_of_trivial, (isHermitian_inv_cfcSqrt V).eq]
  have hlo_M : d⁻¹ • (1 : Matrix ι ι ℝ) ≤ M := by
    have hVU_lo : d⁻¹ • V ≤ U := by
      dsimp only [d]; rw [metricDist_comm U V]; exact inv_metricDist_smul_le hV hU
    have h := conjugate_le_conjugate_real (CFC.sqrt V)⁻¹ hVU_lo
    rw [htr, Matrix.mul_smul, Matrix.smul_mul, ← forstnerMiddle_def V V,
      forstnerMiddle_self hV] at h
    simpa only [M, forstnerMiddle_def] using h
  have hhi_M : M ≤ d • (1 : Matrix ι ι ℝ) := by
    have hVU_hi : U ≤ d • V := by
      dsimp only [d]; rw [metricDist_comm U V]; exact le_metricDist_smul hV hU
    have h := conjugate_le_conjugate_real (CFC.sqrt V)⁻¹ hVU_hi
    rw [htr, Matrix.mul_smul, Matrix.smul_mul, ← forstnerMiddle_def V V,
      forstnerMiddle_self hV] at h
    simpa only [M, forstnerMiddle_def] using h
  refine l2_opNorm_sub_le_of_abs_log_eigenvalues hU hV (Real.log_nonneg hd1) fun i ↦ ?_
  let v : EuclideanSpace ℝ ι := hM.isHermitian.eigenvectorBasis i
  have hv1 : ‖v‖ = 1 := hM.isHermitian.eigenvectorBasis.norm_eq_one i
  have hv_ray : ⟪v, M.toEuclideanLin v⟫_ℝ = hM.isHermitian.eigenvalues i := by
    have hev := hM.isHermitian.toEuclideanLin_eigenvectorBasis i
    rw [show M.toEuclideanLin v = (hM.isHermitian.eigenvalues i : ℝ) • v from hev,
      inner_smul_right, real_inner_self_eq_norm_sq, hv1, one_pow, mul_one]
  have hev_lo : d⁻¹ ≤ hM.isHermitian.eigenvalues i := by
    have h := (smul_one_le_iff_forall_le_weightedNorm_sq hM.posSemidef).mp hlo_M v
    rwa [weightedNorm_sq_of_posSemidef hM.posSemidef, hv_ray, hv1, one_pow, mul_one] at h
  have hev_hi : hM.isHermitian.eigenvalues i ≤ d := by
    have h := (le_smul_one_iff_forall_weightedNorm_sq_le hM.posSemidef).mp hhi_M v
    rwa [weightedNorm_sq_of_posSemidef hM.posSemidef, hv_ray, hv1, one_pow, mul_one] at h
  rw [abs_le]
  exact ⟨by rw [← Real.log_inv]; exact Real.log_le_log (inv_pos.mpr hd_pos) hev_lo,
    Real.log_le_log (hM.eigenvalues_pos i) hev_hi⟩

/-- **Euclidean operator-norm upper perturbation bound on the Thompson metric**:
for positive definite `U, V : Matrix ι ι ℝ` satisfying `‖V⁻¹‖ * ‖U - V‖ < 1`,
`Real.log (metricDist U V) ≤ ‖V⁻¹‖ * ‖U - V‖ / (1 - ‖V⁻¹‖ * ‖U - V‖)`. -/
theorem log_metricDist_le_l2_opNorm_div {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U V : Matrix ι ι ℝ} (hU : U.PosDef) (hV : V.PosDef) (hsmall : ‖V⁻¹‖ * ‖U - V‖ < 1) :
    Real.log (metricDist U V) ≤ ‖V⁻¹‖ * ‖U - V‖ / (1 - ‖V⁻¹‖ * ‖U - V‖) := by
  set r : ℝ := ‖V⁻¹‖ * ‖U - V‖
  have hr_nn : 0 ≤ r := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hsmall
  by_cases hne : Nonempty ι
  · have hη : ‖U - V‖ / minEig V = r := by
      rw [div_eq_mul_inv, ← l2_opNorm_inv_eq_inv_minEig hV, mul_comm]
    have hmd_le : metricDist U V ≤ (1 - r)⁻¹ := by
      rw [metricDist_comm]
      simpa only [hη] using
        (metricDist_le_inv_one_sub_of_l2_opNorm hV hU.isHermitian (hη ▸ hsmall)).2.2.2
    calc Real.log (metricDist U V)
        ≤ Real.log ((1 - r)⁻¹) := Real.log_le_log (metricDist_pos hU hV) hmd_le
      _ ≤ (1 - r)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1r_pos)
      _ = r / (1 - r) := by field_simp [h1r_pos.ne']; ring
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    rw [Subsingleton.elim U V, metricDist_self, Real.log_one]
    exact div_nonneg hr_nn h1r_pos.le

end MetricDistContraction

/-! ### 5. Non-Degenerate `Fin 2` Witness -/

section Witness

private lemma fin_two_posDef_of_diag_off {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2) :
    (Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then a else if i = 1 ∧ j = 1 then c else b).PosDef := by
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then a else if i = 1 ∧ j = 1 then c else b
  have hM_herm : M.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  refine PosDef.of_dotProduct_mulVec_pos hM_herm fun x hx ↦ ?_
  have hquad : a * (star x ⬝ᵥ M *ᵥ x) = (a * x 0 + b * x 1) ^ 2 + (a * c - b ^ 2) * x 1 ^ 2 := by
    simp [dotProduct, mulVec, Fin.sum_univ_two, M]; ring
  have hpos_rhs : 0 < (a * x 0 + b * x 1) ^ 2 + (a * c - b ^ 2) * x 1 ^ 2 := by
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h ↦ hx (by ext i; fin_cases i <;> assumption)
      rw [hx1, mul_zero, add_zero, zero_pow two_ne_zero, mul_zero, add_zero]
      exact sq_pos_of_ne_zero (mul_ne_zero ha.ne' hx0)
    · linarith [sq_nonneg (a * x 0 + b * x 1), mul_pos hdet (sq_pos_of_ne_zero hx1)]
  nlinarith

private lemma forstnerDistSq_fin_two_of_charpoly {P Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) {d : Fin 2 → ℝ}
    (hchar : (P⁻¹ * Q).charpoly = (diagonal d).charpoly) :
    forstnerDistSq P Q = (Real.log (d 0)) ^ 2 + (Real.log (d 1)) ^ 2 := by
  have hchar_mid : (forstnerMiddle P Q).charpoly = (diagonal d).charpoly := by
    rw [forstnerMiddle_def, charpoly_mul_comm, ← Matrix.mul_assoc,
      inv_cfcSqrt_mul_inv_cfcSqrt hP, hchar]
  rw [forstnerDistSq_eq_sum_sq_log_eigenvalues hP hQ]
  have hroots : Multiset.map (posDef_forstnerMiddle hP hQ).isHermitian.eigenvalues Finset.univ.val =
      Multiset.map d Finset.univ.val := by
    have h1 := (posDef_forstnerMiddle hP hQ).isHermitian.roots_charpoly_eq_eigenvalues
    have h2 : (diagonal d).charpoly.roots = Multiset.map d Finset.univ.val := by
      rw [charpoly_diagonal, Polynomial.roots_prod]
      · simp
      · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero (d i)
    simp only [RCLike.ofReal_real_eq_id, Function.comp_apply, id_eq] at h1
    rw [← h1, hchar_mid, h2]
  change (Multiset.map ((fun t : ℝ ↦ (Real.log t) ^ 2) ∘
      (posDef_forstnerMiddle hP hQ).isHermitian.eigenvalues) Finset.univ.val).sum = _
  rw [← Multiset.map_map (fun t : ℝ ↦ (Real.log t) ^ 2), hroots, Multiset.map_map]
  change ∑ i : Fin 2, (Real.log (d i)) ^ 2 = _
  rw [Fin.sum_univ_two]

/-- **Non-commuting `Fin 2` witness for strict triangle inequality and strict additive
contraction**: for `A = [[1, 1], [1, 2]]`, `B = [[2, 1], [1, 2]]`, `C = [[1, 1], [1, 5]]`, and
`M = I₂`, all four matrices are positive definite, `A * B ≠ B * A` and `B * C ≠ C * B`, the
triangle inequality is strict (`forstnerDist A C < forstnerDist A B + forstnerDist B C`), and
additive contraction is strict (`forstnerDist (A + M) (C + M) < forstnerDist A C`). -/
theorem exists_forstnerDist_strict_triangle_and_contraction_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 2 else 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 5 else 1
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1
    A.PosDef ∧ B.PosDef ∧ C.PosDef ∧ M.PosSemidef ∧
      A * B ≠ B * A ∧ B * C ≠ C * B ∧
      forstnerDist A C < forstnerDist A B + forstnerDist B C ∧
      forstnerDist (A + M) (C + M) < forstnerDist A C := by
  intro A B C M
  have hA : A.PosDef := by
    convert fin_two_posDef_of_diag_off (a := 1) (b := 1) (c := 2) zero_lt_one (by norm_num) using 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hB : B.PosDef := by
    convert fin_two_posDef_of_diag_off (a := 2) (b := 1) (c := 2)
      (by norm_num) (by norm_num) using 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hC : C.PosDef := by
    convert fin_two_posDef_of_diag_off (a := 1) (b := 1) (c := 5) zero_lt_one (by norm_num) using 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [C]
  have hM : M.PosSemidef := PosSemidef.one
  have hAB_nc : A * B ≠ B * A := fun h ↦ by
    have h01 := congr_fun₂ h 0 1
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hBC_nc : B * C ≠ C * B := fun h ↦ by
    have h01 := congr_fun₂ h 0 1
    simp [B, C, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  -- Exact value `forstnerDist A C = log 4` via pencil eigenbasis `V = [[1, -1], [0, 1]]`.
  let V : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then -1 else 0
  have hV_AC : IsPencilEigenbasis C A V ![1, (4 : ℝ)] := by
    rw [isPencilEigenbasis_iff]
    refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [V, A, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
      norm_num
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [V, C, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
      norm_num
  have hAC_eq : forstnerDist A C = Real.log 4 := by
    have hsq : forstnerDistSq A C = (Real.log 4) ^ 2 := by
      rw [forstnerDistSq_eq_sum_sq_log_of_isPencilEigenbasis hA hC hV_AC, Fin.sum_univ_two]
      simp [Real.log_one]
    rw [forstnerDist_def, hsq, Real.sqrt_sq (Real.log_nonneg (by norm_num))]
  -- Exact value `forstnerDist A B = log 3` from `A⁻¹ * B = [[3, 0], [-1, 1]]`.
  have hA_inv : A⁻¹ = Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then (2 : ℝ) else if i = j then 1 else -1 := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals norm_num
  have hB_inv : B⁻¹ = Matrix.of fun i j : Fin 2 ↦
      if i = j then (2 / 3 : ℝ) else -(1 / 3 : ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals norm_num
  have hAB_eq : forstnerDist A B = Real.log 3 := by
    have hchar : (A⁻¹ * B).charpoly = (diagonal ![(3 : ℝ), 1]).charpoly := by
      have hprod : A⁻¹ * B = Matrix.of fun i j : Fin 2 ↦
          if i = 0 ∧ j = 0 then (3 : ℝ) else if i = 1 ∧ j = 1 then 1
          else if i = 1 ∧ j = 0 then -1 else 0 := by
        rw [hA_inv]
        ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two]
        all_goals norm_num
      rw [hprod]; simp only [charpoly, charmatrix, det_fin_two]; simp [Matrix.of_apply, diagonal]
    have hsq := forstnerDistSq_fin_two_of_charpoly hA hB hchar
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.log_one,
      zero_pow two_ne_zero, add_zero] at hsq
    rw [forstnerDist_def, hsq, Real.sqrt_sq (Real.log_nonneg (by norm_num))]
  -- Lower bound `log (4 / 3) < forstnerDist B C` from `tr = 10 / 3` and `det = 4 / 3`.
  have hBC_gt : Real.log (4 / 3 : ℝ) < forstnerDist B C := by
    have hMBC : (forstnerMiddle B C).PosDef := posDef_forstnerMiddle hB hC
    set ev0 := hMBC.isHermitian.eigenvalues 0
    set ev1 := hMBC.isHermitian.eigenvalues 1
    have htr : (forstnerMiddle B C).trace = (10 : ℝ) / 3 := by
      rw [forstnerMiddle_def, trace_mul_cycle, inv_cfcSqrt_mul_inv_cfcSqrt hB, hB_inv, trace]
      simp [C, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have hsum_eig : ev0 + ev1 = 10 / 3 := by
      have ht := hMBC.isHermitian.trace_eq_sum_eigenvalues
      rw [htr, Fin.sum_univ_two] at ht
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using ht.symm
    have hdet : (forstnerMiddle B C).det = (4 : ℝ) / 3 := by
      rw [forstnerMiddle_def, Matrix.det_mul, Matrix.det_mul,
        show ((CFC.sqrt B)⁻¹).det * C.det * ((CFC.sqrt B)⁻¹).det =
          (((CFC.sqrt B)⁻¹).det * ((CFC.sqrt B)⁻¹).det) * C.det by ring,
        ← Matrix.det_mul, inv_cfcSqrt_mul_inv_cfcSqrt hB, hB_inv, det_fin_two, det_fin_two]
      simp [C]; norm_num
    have hprod_eig : ev0 * ev1 = 4 / 3 := by
      have hd := hMBC.isHermitian.det_eq_prod_eigenvalues
      rw [hdet, Fin.prod_univ_two] at hd
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using hd.symm
    have hmax_gt : 2 < ev0 ∨ 2 < ev1 := by
      by_contra h; push Not at h
      have h1 : (ev0 - 2) * (ev1 - 2) < 0 := by nlinarith
      have h2 : 0 ≤ (ev0 - 2) * (ev1 - 2) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      linarith
    have h43_lt : Real.log (4 / 3 : ℝ) < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
    have h43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
    have hsq_lt : (Real.log (4 / 3 : ℝ)) ^ 2 < forstnerDistSq B C := by
      rw [forstnerDistSq_eq_sum_sq_log_eigenvalues hB hC, Fin.sum_univ_two]
      rcases hmax_gt with h0 | h1
      · have hsq0 : (Real.log (4 / 3 : ℝ)) ^ 2 < (Real.log ev0) ^ 2 :=
          pow_lt_pow_left₀ (h43_lt.trans (Real.log_lt_log (by norm_num) h0)) h43_pos.le two_ne_zero
        linarith [sq_nonneg (Real.log ev1)]
      · have hsq1 : (Real.log (4 / 3 : ℝ)) ^ 2 < (Real.log ev1) ^ 2 :=
          pow_lt_pow_left₀ (h43_lt.trans (Real.log_lt_log (by norm_num) h1)) h43_pos.le two_ne_zero
        linarith [sq_nonneg (Real.log ev0)]
    rw [forstnerDist_def, ← Real.sqrt_sq h43_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  have hstrict_tri : forstnerDist A C < forstnerDist A B + forstnerDist B C := by
    rw [hAC_eq, hAB_eq]
    have hlog4 : Real.log 4 = Real.log 3 + Real.log (4 / 3 : ℝ) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    linarith
  -- Strict additive contraction: `(A + 1)⁻¹ * (C + 1)` has eigenvalues `1` and `11 / 5`.
  have hAM_inv : (A + M)⁻¹ = Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then (3 / 5 : ℝ)
      else if i = 1 ∧ j = 1 then (2 / 5 : ℝ) else -(1 / 5 : ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, M, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals norm_num
  have hstrict_add : forstnerDist (A + M) (C + M) < forstnerDist A C := by
    have hchar : ((A + M)⁻¹ * (C + M)).charpoly = (diagonal ![(1 : ℝ), (11 / 5 : ℝ)]).charpoly := by
      have hprod : (A + M)⁻¹ * (C + M) = Matrix.of fun i j : Fin 2 ↦
          if i = 0 ∧ j = 0 then (1 : ℝ) else if i = 0 ∧ j = 1 then -(3 / 5 : ℝ)
          else if i = 1 ∧ j = 1 then (11 / 5 : ℝ) else 0 := by
        rw [hAM_inv]
        ext i j; fin_cases i <;> fin_cases j <;> simp [C, M, Matrix.mul_apply, Fin.sum_univ_two]
        all_goals norm_num
      rw [hprod]; simp only [charpoly, charmatrix, det_fin_two]; simp [Matrix.of_apply, diagonal]
    have hsq := forstnerDistSq_fin_two_of_charpoly (hA.add_posSemidef hM)
      (hC.add_posSemidef hM) hchar
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.log_one,
      zero_pow two_ne_zero, zero_add] at hsq
    rw [forstnerDist_def, hsq, Real.sqrt_sq (Real.log_nonneg (by norm_num)), hAC_eq]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  exact ⟨hA, hB, hC, hM, hAB_nc, hBC_nc, hstrict_tri, hstrict_add⟩

end Witness

end Matrix
