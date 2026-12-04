module

public import PaperLib.Analysis.Interpolation.DampedHadamard
public import PaperLib.Analysis.Matrix.SchattenDuhamel
public import PaperLib.Analysis.Matrix.SchattenNorm
public import TauCeti.Analysis.InnerProductSpace.KyFan

import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Matrix Schatten–Hölder Trace Duality and Riesz–Thorin Complex Interpolation

This module develops trace–Schatten Hölder inequalities (for conjugate finite exponents and the
`(1, ∞)` / `(∞, 1)` operator-norm endpoints), variational trace duality and norm attainment for
`Matrix.schattenNorm`, the three-factor Schatten-`1` Hölder inequality, **Riesz–Thorin complex
interpolation** for linear maps between finite-dimensional complex matrix spaces across
`p ∈ [1, 2]`, and concrete sharpness witnesses on `Matrix (Fin 2) (Fin 2) ℂ`.

## Main declarations

- **Trace–Schatten Hölder inequalities**:
  `Matrix.norm_trace_conjTranspose_mul_le_schattenNorm`,
  `Matrix.norm_trace_mul_le_schattenNorm_of_conj`,
  `Matrix.norm_trace_conjTranspose_mul_le_l2_opNorm_mul_schattenNorm_one`,
  `Matrix.norm_trace_conjTranspose_mul_le_schattenNorm_one_mul_l2_opNorm`.
- **Variational trace duality and three-factor Schatten-`1` Hölder**:
  `Matrix.exists_schattenNorm_dual_trace`,
  `Matrix.schattenNorm_eq_sSup_norm_trace`,
  `Matrix.exists_schattenNorm_one_dual_trace`,
  `Matrix.schattenNorm_one_eq_sSup_norm_trace`,
  `Matrix.schattenNorm_mul_mul_one_le`.
- **Riesz–Thorin complex interpolation (`1 ≤ p ≤ 2`)**:
  `Matrix.schattenNorm_linearMap_interp_one_two_le`.
- **Sharpness and non-vacuity witnesses on `Matrix (Fin 2) (Fin 2) ℂ`**:
  `Matrix.schattenNorm_interp_sharp_fin_two`,
  `Matrix.schattenNorm_mul_mul_one_sharp_fin_two`,
  `Matrix.not_norm_trace_le_schattenNorm_of_sum_inv_lt_one_fin_two`.
-/

public section

noncomputable section

open Complex Filter Set Topology
open Complex.HadamardThreeLines (verticalStrip verticalClosedStrip)
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Matrix

/-! ### Private Rank-One and Singular-System Matrix Helpers -/

section SvdHelpers

variable {𝕜 m n : Type*} [RCLike 𝕜]

private def rankOneMat (u : EuclideanSpace 𝕜 m) (v : EuclideanSpace 𝕜 n) : Matrix m n 𝕜 :=
  Matrix.of fun i j ↦ u.ofLp i * star (v.ofLp j)

private lemma conjTranspose_rankOneMat (u : EuclideanSpace 𝕜 m) (v : EuclideanSpace 𝕜 n) :
    (rankOneMat u v)ᴴ = rankOneMat v u := by
  ext j i
  simp [rankOneMat, conjTranspose_apply, mul_comm]

variable [Fintype m] [Fintype n]

private lemma trace_sum_smul_mul {ι : Type*} [Fintype ι] (a : ι → 𝕜)
    (F : ι → Matrix n m 𝕜) (X : Matrix m n 𝕜) :
    ((∑ k, a k • F k) * X).trace = ∑ k, a k * (F k * X).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma trace_mul_sum_smul {ι : Type*} [Fintype ι] (Y : Matrix n m 𝕜)
    (a : ι → 𝕜) (F : ι → Matrix m n 𝕜) :
    (Y * ∑ k, a k • F k).trace = ∑ k, a k * (Y * F k).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

variable [DecidableEq n]

private lemma toEuclideanLin_rankOneMat (u : EuclideanSpace 𝕜 m) (v : EuclideanSpace 𝕜 n) :
    (rankOneMat u v).toEuclideanLin = (InnerProductSpace.rankOne 𝕜 u v).toLinearMap := by
  ext1 x
  refine WithLp.ofLp_injective 2 (funext fun i ↦ ?_)
  simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, rankOneMat, of_apply,
    ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma trace_rankOneMat_mul (v : EuclideanSpace 𝕜 n) (u : EuclideanSpace 𝕜 m)
    (X : Matrix m n 𝕜) :
    (rankOneMat v u * X).trace = ⟪u, X.toEuclideanLin v⟫_𝕜 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, rankOneMat, of_apply,
    toEuclideanLin, toLpLin_apply, mulVec, dotProduct, PiLp.inner_apply, RCLike.inner_apply,
    RCLike.star_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private def svdMat (A : Matrix m n 𝕜)
    (c : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)) → 𝕜) : Matrix m n 𝕜 :=
  ∑ i, c i • rankOneMat (A.toEuclideanLin.leftSingularVector i)
    (A.toEuclideanLin.rightSingularBasis i)

private lemma toEuclideanLin_svdMat (A : Matrix m n 𝕜)
    (c : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)) → 𝕜) :
    (svdMat A c).toEuclideanLin =
      ∑ i, c i • (InnerProductSpace.rankOne 𝕜 (A.toEuclideanLin.leftSingularVector i)
        (A.toEuclideanLin.rightSingularBasis i)).toLinearMap := by
  simp only [svdMat, map_sum, map_smul, toEuclideanLin_rankOneMat]

private lemma svdMat_singularValues (A : Matrix m n 𝕜) :
    svdMat A (fun i ↦ ((A.toEuclideanLin.singularValues i : ℝ) : 𝕜)) = A := by
  apply toEuclideanLin.injective
  rw [toEuclideanLin_svdMat, ← A.toEuclideanLin.eq_sum_singularValues_smul_rankOne]

private lemma toEuclideanLin_svdMat_apply_rightSingularBasis (A : Matrix m n 𝕜)
    (c : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)) → 𝕜)
    (k : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n))) :
    (svdMat A c).toEuclideanLin (A.toEuclideanLin.rightSingularBasis k) =
      c k • A.toEuclideanLin.leftSingularVector k := by
  rw [toEuclideanLin_svdMat, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
    orthonormal_iff_ite.mp A.toEuclideanLin.rightSingularBasis.orthonormal, ite_smul, one_smul,
    zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma adjoint_comp_self_toEuclideanLin_svdMat (A : Matrix m n 𝕜)
    {c : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)) → 𝕜}
    (hc0 : ∀ i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)),
      A.toEuclideanLin.singularValues i = 0 → c i = 0)
    (k : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n))) :
    (LinearMap.adjoint (svdMat A c).toEuclideanLin ∘ₗ (svdMat A c).toEuclideanLin)
        (A.toEuclideanLin.rightSingularBasis k) =
      ((‖c k‖ ^ 2 : ℝ) : 𝕜) • A.toEuclideanLin.rightSingularBasis k := by
  let v := A.toEuclideanLin.rightSingularBasis
  apply v.repr.injective
  refine WithLp.ofLp_injective 2 (funext fun j ↦ ?_)
  change v.repr _ j = v.repr _ j
  rw [v.repr_apply_apply, v.repr_apply_apply, LinearMap.comp_apply, LinearMap.adjoint_inner_right,
    toEuclideanLin_svdMat_apply_rightSingularBasis,
    toEuclideanLin_svdMat_apply_rightSingularBasis,
    inner_smul_left, inner_smul_right, inner_smul_right,
    A.toEuclideanLin.inner_leftSingularVector j k,
    orthonormal_iff_ite.mp v.orthonormal j k]
  by_cases hjk : j = k
  · subst hjk
    by_cases hσ : A.toEuclideanLin.singularValues j = 0
    · simp [hc0 j hσ]
    · simp [hσ, RCLike.conj_mul]
  · simp [hjk]

private lemma l2_opNorm_svdMat_le (A : Matrix m n 𝕜)
    {c : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)) → 𝕜} {B : ℝ}
    (hc0 : ∀ i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)),
      A.toEuclideanLin.singularValues i = 0 → c i = 0)
    (hB : 0 ≤ B) (hc : ∀ i, ‖c i‖ ≤ B) :
    ‖svdMat A c‖ ≤ B := by
  let T := (svdMat A c).toEuclideanLin
  let v := A.toEuclideanLin.rightSingularBasis
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun x ↦ ?_
  have hsq : ‖T x‖ ^ 2 ≤ (B * ‖x‖) ^ 2 := by
    have hnorm_sq : ‖T x‖ ^ 2 = RCLike.re ⟪(LinearMap.adjoint T ∘ₗ T) x, x⟫_𝕜 := by
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, inner_self_eq_norm_sq]
    rw [hnorm_sq, LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis _ v
      (adjoint_comp_self_toEuclideanLin_svdMat A hc0) x, mul_pow, ← v.sum_sq_norm_inner_right x,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [v.repr_apply_apply]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc i) 2) (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg _))).mp hsq

private lemma schattenNorm_svdMat_eq_of_antitone (A : Matrix m n 𝕜)
    {c : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)) → 𝕜}
    (hc0 : ∀ i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)),
      A.toEuclideanLin.singularValues i = 0 → c i = 0)
    (hanti : Antitone fun i ↦ ‖c i‖) (q : ℝ) :
    schattenNorm q (svdMat A c) = (∑ i, ‖c i‖ ^ q) ^ (1 / q) := by
  have hsing (k : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n))) :
      (svdMat A c).toEuclideanLin.singularValues k = ‖c k‖ := by
    have hsq := (svdMat A c).toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
      A.toEuclideanLin.rightSingularBasis
      (fun i j hij ↦ pow_le_pow_left₀ (norm_nonneg _) (hanti hij) 2)
      (adjoint_comp_self_toEuclideanLin_svdMat A hc0) k
    exact (sq_eq_sq₀ ((svdMat A c).toEuclideanLin.singularValues_nonneg _)
      (norm_nonneg _)).mp hsq
  rw [schattenNorm_def]
  congr 1
  exact Fintype.sum_equiv (finCongr finrank_euclideanSpace.symm) _ _ fun i ↦ by
    have hi := hsing (finCongr finrank_euclideanSpace.symm i)
    simp only [finCongr_apply, Fin.val_cast] at hi ⊢
    rw [hi]

private lemma trace_conjTranspose_svdMat_mul_self (A : Matrix m n 𝕜)
    (c : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)) → 𝕜) :
    ((svdMat A c)ᴴ * A).trace =
      ∑ i, star (c i) * ((A.toEuclideanLin.singularValues i : ℝ) : 𝕜) := by
  simp only [svdMat, conjTranspose_sum, conjTranspose_smul, conjTranspose_rankOneMat]
  rw [trace_sum_smul_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [trace_rankOneMat_mul, A.toEuclideanLin.apply_rightSingularBasis i, inner_smul_right,
    A.toEuclideanLin.inner_leftSingularVector i i]
  by_cases hσ : A.toEuclideanLin.singularValues i = 0
  · simp [hσ]
  · simp [hσ]

end SvdHelpers

/-! ### Trace–Schatten Hölder Inequalities and Variational Duality -/

section SchattenHolderDuality

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- **Trace–Schatten Hölder inequality (conjugate finite exponents).** For `0 < p`, `0 < q` with
`1 / p + 1 / q = 1` and rectangular matrices `A, B : Matrix m n 𝕜`,
`‖(Aᴴ * B).trace‖ ≤ schattenNorm p A * schattenNorm q B`. -/
theorem norm_trace_conjTranspose_mul_le_schattenNorm {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : 1 / p + 1 / q = 1) (A B : Matrix m n 𝕜) :
    ‖(Aᴴ * B).trace‖ ≤ schattenNorm p A * schattenNorm q B := by
  classical
  calc ‖(Aᴴ * B).trace‖ ≤ schattenNorm 1 (Aᴴ * B) := norm_trace_le_schattenNorm_one _
    _ ≤ schattenNorm p Aᴴ * schattenNorm q B :=
        schattenNorm_mul_le hp hq zero_lt_one (by simpa using hpq.symm) Aᴴ B
    _ = schattenNorm p A * schattenNorm q B := by rw [schattenNorm_conjTranspose hp]

/-- **Trace–Schatten Hölder inequality (product form).** For `0 < p`, `0 < q` with
`1 / p + 1 / q = 1`, `A : Matrix m n 𝕜`, and `B : Matrix n m 𝕜`,
`‖(A * B).trace‖ ≤ schattenNorm p A * schattenNorm q B`. -/
theorem norm_trace_mul_le_schattenNorm_of_conj [DecidableEq m] {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : 1 / p + 1 / q = 1) (A : Matrix m n 𝕜) (B : Matrix n m 𝕜) :
    ‖(A * B).trace‖ ≤ schattenNorm p A * schattenNorm q B :=
  (norm_trace_le_schattenNorm_one (A * B)).trans
    (schattenNorm_mul_le hp hq zero_lt_one (by simpa using hpq.symm) A B)

/-- **Endpoint `(∞, 1)` trace–Schatten Hölder inequality.** For rectangular matrices
`A, B : Matrix m n 𝕜`, `‖(Aᴴ * B).trace‖ ≤ ‖A‖ * schattenNorm 1 B`. -/
theorem norm_trace_conjTranspose_mul_le_l2_opNorm_mul_schattenNorm_one
    (A B : Matrix m n 𝕜) :
    ‖(Aᴴ * B).trace‖ ≤ ‖A‖ * schattenNorm 1 B := by
  classical
  calc ‖(Aᴴ * B).trace‖ ≤ schattenNorm 1 (Aᴴ * B) := norm_trace_le_schattenNorm_one _
    _ ≤ ‖Aᴴ‖ * schattenNorm 1 B := schattenNorm_mul_le_l2_opNorm_mul zero_lt_one Aᴴ B
    _ = ‖A‖ * schattenNorm 1 B := by rw [l2_opNorm_conjTranspose]

/-- **Endpoint `(1, ∞)` trace–Schatten Hölder inequality.** For rectangular matrices
`A, B : Matrix m n 𝕜`, `‖(Aᴴ * B).trace‖ ≤ schattenNorm 1 A * ‖B‖`. -/
theorem norm_trace_conjTranspose_mul_le_schattenNorm_one_mul_l2_opNorm
    (A B : Matrix m n 𝕜) :
    ‖(Aᴴ * B).trace‖ ≤ schattenNorm 1 A * ‖B‖ := by
  classical
  calc ‖(Aᴴ * B).trace‖ ≤ schattenNorm 1 (Aᴴ * B) := norm_trace_le_schattenNorm_one _
    _ ≤ schattenNorm 1 Aᴴ * ‖B‖ := schattenNorm_mul_le_mul_l2_opNorm zero_lt_one Aᴴ B
    _ = schattenNorm 1 A * ‖B‖ := by rw [schattenNorm_conjTranspose zero_lt_one]

/-- **Dual attainment for `Matrix.schattenNorm` (`1 < p, q < ∞`).** For conjugate exponents
`1 < p`, `1 < q` with `1 / p + 1 / q = 1` and any `A : Matrix m n 𝕜`, there exists a witness
`B : Matrix m n 𝕜` with `schattenNorm q B ≤ 1` and `(Bᴴ * A).trace = (schattenNorm p A : 𝕜)`. -/
theorem exists_schattenNorm_dual_trace {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hpq : 1 / p + 1 / q = 1) (A : Matrix m n 𝕜) :
    ∃ B : Matrix m n 𝕜, schattenNorm q B ≤ 1 ∧ (Bᴴ * A).trace = (schattenNorm p A : 𝕜) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rcases eq_or_ne A 0 with rfl | hA
  · exact ⟨0, by simp [hq0], by simp [hp0]⟩
  set S := schattenNorm p A
  have hS_pos : 0 < S :=
    lt_of_le_of_ne (schattenNorm_nonneg p A) (Ne.symm ((schattenNorm_eq_zero_iff hp0).not.mpr hA))
  have hsum_nonneg :
      0 ≤ ∑ i : Fin (Fintype.card n), (A.toEuclideanLin.singularValues i) ^ p :=
    Finset.sum_nonneg fun (i : Fin (Fintype.card n)) _ ↦
      Real.rpow_nonneg (A.toEuclideanLin.singularValues_nonneg i) p
  have hS_pow : ∑ i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)),
      (A.toEuclideanLin.singularValues i) ^ p = S ^ p := by
    have hfin : ∑ i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)),
        (A.toEuclideanLin.singularValues i) ^ p =
        ∑ i : Fin (Fintype.card n), (A.toEuclideanLin.singularValues i) ^ p :=
      Fintype.sum_equiv (finCongr finrank_euclideanSpace) _ _ fun i ↦ by simp
    rw [hfin]
    simp only [S, schattenNorm_def, ← Real.rpow_mul hsum_nonneg,
      one_div_mul_cancel hp0.ne', Real.rpow_one]
  let c : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)) → 𝕜 :=
    fun i ↦ (((A.toEuclideanLin.singularValues i) ^ (p - 1) / S ^ (p - 1) : ℝ) : 𝕜)
  have hc_real_nonneg (i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n))) :
      0 ≤ (A.toEuclideanLin.singularValues i) ^ (p - 1) / S ^ (p - 1) :=
    div_nonneg (Real.rpow_nonneg (A.toEuclideanLin.singularValues_nonneg i) _)
      (Real.rpow_nonneg hS_pos.le _)
  have hc_norm (i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n))) :
      ‖c i‖ = (A.toEuclideanLin.singularValues i) ^ (p - 1) / S ^ (p - 1) := by
    simp only [c, RCLike.norm_ofReal, abs_of_nonneg (hc_real_nonneg i)]
  have hc0 (i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)))
      (hσ : A.toEuclideanLin.singularValues i = 0) : c i = 0 := by
    simp [c, hσ, Real.zero_rpow hp1.ne']
  have hanti : Antitone fun i ↦ ‖c i‖ := fun i j hij ↦ by
    dsimp only
    rw [hc_norm, hc_norm]
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (A.toEuclideanLin.singularValues_nonneg j)
        (A.toEuclideanLin.singularValues_antitone hij) hp1.le)
      (Real.rpow_nonneg hS_pos.le _)
  have hpq_mul : (p - 1) * q = p := by
    have h1 : 1 / q = (p - 1) / p := by
      have : 1 / q = 1 - 1 / p := by linarith
      rw [this, one_sub_div hp0.ne']
    have h2 : q * (p - 1) = p := by
      have hmul := congrArg (fun x ↦ x * (p * q)) h1
      field_simp [hp0.ne', hq0.ne'] at hmul
      linarith
    linarith
  refine ⟨svdMat A c, ?_, ?_⟩
  · rw [schattenNorm_svdMat_eq_of_antitone A hc0 hanti q]
    have hsum_one : ∑ i, ‖c i‖ ^ q = 1 := by
      calc ∑ i, ‖c i‖ ^ q
          = ∑ i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)),
              (A.toEuclideanLin.singularValues i) ^ p / S ^ p := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hσ := A.toEuclideanLin.singularValues_nonneg i
            rw [hc_norm, Real.div_rpow (Real.rpow_nonneg hσ _) (Real.rpow_nonneg hS_pos.le _),
              ← Real.rpow_mul hσ, ← Real.rpow_mul hS_pos.le, hpq_mul]
        _ = (∑ i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)),
              (A.toEuclideanLin.singularValues i) ^ p) / S ^ p :=
            (Finset.sum_div _ _ _).symm
        _ = 1 := by rw [hS_pow, div_self (Real.rpow_pos_of_pos hS_pos p).ne']
    rw [hsum_one, Real.one_rpow]
  · rw [trace_conjTranspose_svdMat_mul_self]
    have hterm (i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n))) :
        star (c i) * ((A.toEuclideanLin.singularValues i : ℝ) : 𝕜) =
          algebraMap ℝ 𝕜 ((A.toEuclideanLin.singularValues i) ^ p / S ^ (p - 1)) := by
      change star (c i) * ((A.toEuclideanLin.singularValues i : ℝ) : 𝕜) =
        (((A.toEuclideanLin.singularValues i) ^ p / S ^ (p - 1) : ℝ) : 𝕜)
      simp only [c, RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul]
      congr 1
      rcases eq_or_lt_of_le (A.toEuclideanLin.singularValues_nonneg i) with h0 | hpos
      · rw [← h0, Real.zero_rpow hp1.ne', Real.zero_rpow hp0.ne', zero_div, zero_mul]
      · rw [div_mul_eq_mul_div, ← Real.rpow_add_one hpos.ne', sub_add_cancel]
    simp_rw [hterm, ← map_sum (algebraMap ℝ 𝕜)]
    change algebraMap ℝ 𝕜 _ = algebraMap ℝ 𝕜 S
    congr 1
    rw [← Finset.sum_div, hS_pow, ← Real.rpow_sub hS_pos]
    have hsub : p - (p - 1) = 1 := by ring
    rw [hsub, Real.rpow_one]

/-- **Variational trace-duality characterization of `Matrix.schattenNorm` (`1 < p, q < ∞`).**
For conjugate exponents `1 < p`, `1 < q` with `1 / p + 1 / q = 1` and `A : Matrix m n 𝕜`,
`schattenNorm p A` equals the supremum of `‖(Bᴴ * A).trace‖` over `schattenNorm q B ≤ 1`. -/
theorem schattenNorm_eq_sSup_norm_trace {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hpq : 1 / p + 1 / q = 1) (A : Matrix m n 𝕜) :
    schattenNorm p A =
      sSup { r : ℝ | ∃ B : Matrix m n 𝕜, schattenNorm q B ≤ 1 ∧ r = ‖(Bᴴ * A).trace‖ } := by
  let S_set := { r : ℝ | ∃ B : Matrix m n 𝕜, schattenNorm q B ≤ 1 ∧ r = ‖(Bᴴ * A).trace‖ }
  have hupper : ∀ r ∈ S_set, r ≤ schattenNorm p A := by
    rintro _ ⟨B, hB, rfl⟩
    calc ‖(Bᴴ * A).trace‖
        ≤ schattenNorm q B * schattenNorm p A :=
          norm_trace_conjTranspose_mul_le_schattenNorm (zero_lt_one.trans hq)
            (zero_lt_one.trans hp) (by linarith) B A
      _ ≤ 1 * schattenNorm p A := mul_le_mul_of_nonneg_right hB (schattenNorm_nonneg p A)
      _ = schattenNorm p A := one_mul _
  obtain ⟨B₀, hB₀, htr₀⟩ := exists_schattenNorm_dual_trace hp hq hpq A
  have hmem : schattenNorm p A ∈ S_set := by
    refine ⟨B₀, hB₀, ?_⟩
    rw [htr₀, RCLike.norm_ofReal, abs_of_nonneg (schattenNorm_nonneg p A)]
  exact le_antisymm (le_csSup ⟨schattenNorm p A, hupper⟩ hmem)
    (csSup_le ⟨schattenNorm p A, hmem⟩ hupper)

/-- **Dual attainment at the `p = 1` nuclear-norm endpoint.** For any `A : Matrix m n 𝕜`, there
exists a contraction `B : Matrix m n 𝕜` (`‖B‖ ≤ 1`) such that
`(Bᴴ * A).trace = (schattenNorm 1 A : 𝕜)`. -/
theorem exists_schattenNorm_one_dual_trace (A : Matrix m n 𝕜) :
    ∃ B : Matrix m n 𝕜, ‖B‖ ≤ 1 ∧ (Bᴴ * A).trace = (schattenNorm 1 A : 𝕜) := by
  classical
  let c : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)) → 𝕜 :=
    fun i ↦ if A.toEuclideanLin.singularValues i = 0 then 0 else 1
  have hc0 (i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)))
      (hσ : A.toEuclideanLin.singularValues i = 0) : c i = 0 := by simp [c, hσ]
  have hc_le (i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n))) : ‖c i‖ ≤ 1 := by
    by_cases hσ : A.toEuclideanLin.singularValues i = 0 <;> simp [c, hσ]
  refine ⟨svdMat A c, l2_opNorm_svdMat_le A hc0 zero_le_one hc_le, ?_⟩
  rw [trace_conjTranspose_svdMat_mul_self, schattenNorm_one]
  have hfin : ∑ i : Fin (Fintype.card n), A.toEuclideanLin.singularValues i =
      ∑ i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)), A.toEuclideanLin.singularValues i :=
    Fintype.sum_equiv (finCongr finrank_euclideanSpace.symm) _ _ fun i ↦ by simp
  rw [hfin]
  have hterm (i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n))) :
      star (c i) * ((A.toEuclideanLin.singularValues i : ℝ) : 𝕜) =
        algebraMap ℝ 𝕜 (A.toEuclideanLin.singularValues i) := by
    by_cases hσ : A.toEuclideanLin.singularValues i = 0
    · simp [c, hσ]
    · simp only [c, hσ, ↓reduceIte, star_one, one_mul]
  simp_rw [hterm]
  exact (map_sum (algebraMap ℝ 𝕜) _ _).symm

/-- **Variational trace-duality characterization of `schattenNorm 1` against `‖·‖`.** For any
`A : Matrix m n 𝕜`,
`schattenNorm 1 A = sSup { r : ℝ | ∃ B : Matrix m n 𝕜, ‖B‖ ≤ 1 ∧ r = ‖(Bᴴ * A).trace‖ }`. -/
theorem schattenNorm_one_eq_sSup_norm_trace (A : Matrix m n 𝕜) :
    schattenNorm 1 A =
      sSup { r : ℝ | ∃ B : Matrix m n 𝕜, ‖B‖ ≤ 1 ∧ r = ‖(Bᴴ * A).trace‖ } := by
  let S_set := { r : ℝ | ∃ B : Matrix m n 𝕜, ‖B‖ ≤ 1 ∧ r = ‖(Bᴴ * A).trace‖ }
  have hupper : ∀ r ∈ S_set, r ≤ schattenNorm 1 A := by
    rintro _ ⟨B, hB, rfl⟩
    calc ‖(Bᴴ * A).trace‖
        ≤ ‖B‖ * schattenNorm 1 A :=
          norm_trace_conjTranspose_mul_le_l2_opNorm_mul_schattenNorm_one B A
      _ ≤ 1 * schattenNorm 1 A := mul_le_mul_of_nonneg_right hB (schattenNorm_nonneg 1 A)
      _ = schattenNorm 1 A := one_mul _
  obtain ⟨B₀, hB₀, htr₀⟩ := exists_schattenNorm_one_dual_trace A
  have hmem : schattenNorm 1 A ∈ S_set := by
    refine ⟨B₀, hB₀, ?_⟩
    rw [htr₀, RCLike.norm_ofReal, abs_of_nonneg (schattenNorm_nonneg 1 A)]
  exact le_antisymm (le_csSup ⟨schattenNorm 1 A, hupper⟩ hmem)
    (csSup_le ⟨schattenNorm 1 A, hmem⟩ hupper)

end SchattenHolderDuality

/-! ### Three-Factor Schatten-`1` Hölder Inequality -/

section ThreeFactorHolder

/-- **Three-factor Schatten-`1` Hölder inequality.** For positive exponents `p₁, p₂, p₃ > 0`
satisfying `1 = 1 / p₁ + 1 / p₂ + 1 / p₃` and composable matrices `X, Y, Z`,
`schattenNorm 1 (X * Y * Z) ≤ schattenNorm p₁ X * schattenNorm p₂ Y * schattenNorm p₃ Z`. -/
theorem schattenNorm_mul_mul_one_le {𝕜 m k l n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]
    [Fintype n] [DecidableEq n] {p₁ p₂ p₃ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : 0 < p₃)
    (hp : 1 = 1 / p₁ + 1 / p₂ + 1 / p₃)
    (X : Matrix m k 𝕜) (Y : Matrix k l 𝕜) (Z : Matrix l n 𝕜) :
    schattenNorm 1 (X * Y * Z) ≤ schattenNorm p₁ X * schattenNorm p₂ Y * schattenNorm p₃ Z := by
  set q := (1 / p₁ + 1 / p₂)⁻¹
  have h12_pos : 0 < 1 / p₁ + 1 / p₂ := by positivity
  have hq : 0 < q := inv_pos.mpr h12_pos
  have hq_inv : 1 / q = 1 / p₁ + 1 / p₂ := by rw [one_div, inv_inv]
  have h1 : (1 : ℝ) / 1 = 1 := one_div_one
  calc schattenNorm 1 (X * Y * Z)
      ≤ schattenNorm q (X * Y) * schattenNorm p₃ Z :=
        schattenNorm_mul_le hq hp₃ zero_lt_one (by linarith) (X * Y) Z
    _ ≤ (schattenNorm p₁ X * schattenNorm p₂ Y) * schattenNorm p₃ Z :=
        mul_le_mul_of_nonneg_right (schattenNorm_mul_le hp₁ hp₂ hq hq_inv X Y)
          (schattenNorm_nonneg p₃ Z)

end ThreeFactorHolder

/-! ### Riesz–Thorin Complex Interpolation on Matrix Schatten Spaces (`1 ≤ p ≤ 2`) -/

section RieszThorin

private lemma differentiable_ofReal_cpow_affine {s : ℝ} (hs : 0 < s) (a b : ℂ) :
    Differentiable ℂ fun z : ℂ ↦ (s : ℂ) ^ (a * z + b) := by
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have heq : (fun z : ℂ ↦ (s : ℂ) ^ (a * z + b)) =
      fun z : ℂ ↦ Complex.exp (Complex.log (s : ℂ) * (a * z + b)) :=
    funext fun z ↦ Complex.cpow_def_of_ne_zero hs0 (a * z + b)
  rw [heq]
  fun_prop

private lemma norm_ofReal_cpow_of_pos {s : ℝ} (hs : 0 < s) (w : ℂ) :
    ‖(s : ℂ) ^ w‖ = s ^ w.re := by
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  rw [Complex.cpow_def_of_ne_zero hs0, Complex.norm_exp, ← Complex.ofReal_log hs.le,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Real.rpow_def_of_pos hs]

private lemma rpow_le_max_endpoints {s u v x : ℝ} (hs : 0 < s) (hux : u ≤ x) (hxv : x ≤ v) :
    s ^ x ≤ max (s ^ u) (s ^ v) := by
  rcases le_or_gt 1 s with hs1 | hs1
  · exact (Real.rpow_le_rpow_of_exponent_le hs1 hxv).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_exponent_ge hs hs1.le hux).trans (le_max_left _ _)

/-- **Riesz–Thorin complex interpolation between `S₁` and `S₂` on complex matrices.** Let
`T : Matrix m₁ n₁ ℂ →ₗ[ℂ] Matrix m₂ n₂ ℂ` satisfy `‖T X‖₁ ≤ M₁ * ‖X‖₁` and `‖T X‖₂ ≤ M₂ * ‖X‖₂`
for all `X`, with `0 ≤ M₁` and `0 ≤ M₂`. Then for every `p ∈ [1, 2]` and `X : Matrix m₁ n₁ ℂ`,
`schattenNorm p (T X) ≤ M₁ ^ (2 / p - 1) * M₂ ^ (2 - 2 / p) * schattenNorm p X`. -/
theorem schattenNorm_linearMap_interp_one_two_le
    {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [Fintype n₂] [DecidableEq n₂]
    (T : Matrix m₁ n₁ ℂ →ₗ[ℂ] Matrix m₂ n₂ ℂ) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (h₁ : ∀ X, schattenNorm 1 (T X) ≤ M₁ * schattenNorm 1 X)
    (h₂ : ∀ X, schattenNorm 2 (T X) ≤ M₂ * schattenNorm 2 X)
    {p : ℝ} (hp : p ∈ Set.Icc (1 : ℝ) 2) (X : Matrix m₁ n₁ ℂ) :
    schattenNorm p (T X) ≤ M₁ ^ (2 / p - 1) * M₂ ^ (2 - 2 / p) * schattenNorm p X := by
  rcases eq_or_lt_of_le hp.1 with rfl | hp1
  · have h11 : (2 : ℝ) / 1 - 1 = 1 := by norm_num
    have h12 : (2 : ℝ) - 2 / 1 = 0 := by norm_num
    rw [h11, h12, Real.rpow_one, Real.rpow_zero, mul_one]
    exact h₁ X
  rcases eq_or_lt_of_le hp.2 with rfl | hp2
  · have h21 : (2 : ℝ) / 2 - 1 = 0 := by norm_num
    have h22 : (2 : ℝ) - 2 / 2 = 1 := by norm_num
    rw [h21, h22, Real.rpow_zero, Real.rpow_one, one_mul]
    exact h₂ X
  have hp0 : 0 < p := zero_lt_one.trans hp1
  rcases eq_or_ne X 0 with rfl | hX
  · simp [hp0]
  classical
  set s := schattenNorm p X
  have hs_pos : 0 < s :=
    lt_of_le_of_ne (schattenNorm_nonneg p X) (Ne.symm ((schattenNorm_eq_zero_iff hp0).not.mpr hX))
  set X₀ : Matrix m₁ n₁ ℂ := ((s⁻¹ : ℝ) : ℂ) • X
  have hX₀_norm : schattenNorm p X₀ = 1 := by
    rw [schattenNorm_smul hp0, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le),
      inv_mul_cancel₀ hs_pos.ne']
  have hX_eq : X = (s : ℂ) • X₀ := by
    simp only [X₀, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hs_pos.ne',
      Complex.ofReal_one, one_smul]
  set θ : ℝ := 2 - 2 / p
  have hθ_pos : 0 < θ := by
    have : 2 / p < 2 := (div_lt_iff₀ hp0).mpr (by linarith)
    linarith
  have hθ_lt : θ < 1 := by
    have : 1 < 2 / p := (one_lt_div hp0).mpr hp2
    linarith
  have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ_pos.le, hθ_lt.le⟩
  have h1_sub_θ : 1 - θ = 2 / p - 1 := by dsimp [θ]; ring
  set q : ℝ := p / (p - 1)
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hq1 : 1 < q := by
    dsimp [q]
    rw [one_lt_div hp_sub]
    linarith
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hpq : 1 / p + 1 / q = 1 := by
    dsimp [q]
    field_simp [hp0.ne', hp_sub.ne']
    ring
  obtain ⟨B, hB_le, hB_tr⟩ := exists_schattenNorm_dual_trace hp1 hq1 hpq (T X₀)
  set Y : Matrix n₂ m₂ ℂ := Bᴴ
  have hY_le : schattenNorm q Y ≤ 1 := by
    rwa [schattenNorm_conjTranspose hq0]
  have hX₀_sum : ∑ i : Fin (Module.finrank ℂ (EuclideanSpace ℂ n₁)),
      (X₀.toEuclideanLin.singularValues i) ^ p = 1 := by
    have hfin : ∑ i : Fin (Module.finrank ℂ (EuclideanSpace ℂ n₁)),
        (X₀.toEuclideanLin.singularValues i) ^ p =
        ∑ i : Fin (Fintype.card n₁), (X₀.toEuclideanLin.singularValues i) ^ p :=
      Fintype.sum_equiv (finCongr finrank_euclideanSpace) _ _ fun i ↦ by simp
    have hnonneg : 0 ≤ ∑ i : Fin (Fintype.card n₁), (X₀.toEuclideanLin.singularValues i) ^ p :=
      Finset.sum_nonneg fun (i : Fin (Fintype.card n₁)) _ ↦
        Real.rpow_nonneg (X₀.toEuclideanLin.singularValues_nonneg i) p
    rw [hfin]
    have := congrArg (fun x : ℝ ↦ x ^ p) hX₀_norm
    simpa only [schattenNorm_def, ← Real.rpow_mul hnonneg, one_div_mul_cancel hp0.ne',
      Real.rpow_one, Real.one_rpow] using this
  have hY_sum : ∑ j : Fin (Module.finrank ℂ (EuclideanSpace ℂ m₂)),
      (Y.toEuclideanLin.singularValues j) ^ q ≤ 1 := by
    have hfin : ∑ j : Fin (Module.finrank ℂ (EuclideanSpace ℂ m₂)),
        (Y.toEuclideanLin.singularValues j) ^ q =
        ∑ j : Fin (Fintype.card m₂), (Y.toEuclideanLin.singularValues j) ^ q :=
      Fintype.sum_equiv (finCongr finrank_euclideanSpace) _ _ fun j ↦ by simp
    have hnonneg : 0 ≤ ∑ j : Fin (Fintype.card m₂), (Y.toEuclideanLin.singularValues j) ^ q :=
      Finset.sum_nonneg fun (j : Fin (Fintype.card m₂)) _ ↦
        Real.rpow_nonneg (Y.toEuclideanLin.singularValues_nonneg j) q
    rw [hfin]
    have hpow := Real.rpow_le_rpow (schattenNorm_nonneg q Y) hY_le hq0.le
    simpa only [schattenNorm_def, ← Real.rpow_mul hnonneg, one_div_mul_cancel hq0.ne',
      Real.rpow_one, Real.one_rpow] using hpow
  let cX : ℂ → Fin (Module.finrank ℂ (EuclideanSpace ℂ n₁)) → ℂ := fun z i ↦
    if X₀.toEuclideanLin.singularValues i = 0 then 0
    else ((X₀.toEuclideanLin.singularValues i : ℝ) : ℂ) ^
      ((-(p / 2 : ℝ) : ℂ) * z + (p : ℂ))
  let cY : ℂ → Fin (Module.finrank ℂ (EuclideanSpace ℂ m₂)) → ℂ := fun z j ↦
    if Y.toEuclideanLin.singularValues j = 0 then 0
    else ((Y.toEuclideanLin.singularValues j : ℝ) : ℂ) ^ (((q / 2 : ℝ) : ℂ) * z + 0)
  let Φ : ℂ → ℂ := fun z ↦ (svdMat Y (cY z) * T (svdMat X₀ (cX z))).trace
  have hΦ_expand (z : ℂ) :
      Φ z = ∑ j, ∑ i, cY z j * cX z i *
        (rankOneMat (Y.toEuclideanLin.leftSingularVector j)
          (Y.toEuclideanLin.rightSingularBasis j) *
          T (rankOneMat (X₀.toEuclideanLin.leftSingularVector i)
            (X₀.toEuclideanLin.rightSingularBasis i))).trace := by
    dsimp only [Φ, svdMat]
    rw [trace_sum_smul_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sum]
    simp only [map_smul]
    rw [trace_mul_sum_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hcX_diff (i : Fin (Module.finrank ℂ (EuclideanSpace ℂ n₁))) :
      Differentiable ℂ fun z ↦ cX z i := by
    rcases eq_or_lt_of_le (X₀.toEuclideanLin.singularValues_nonneg i) with h0 | hpos
    · simp [cX, ← h0]
    · simp only [cX, hpos.ne', ↓reduceIte]
      exact differentiable_ofReal_cpow_affine hpos _ _
  have hcY_diff (j : Fin (Module.finrank ℂ (EuclideanSpace ℂ m₂))) :
      Differentiable ℂ fun z ↦ cY z j := by
    rcases eq_or_lt_of_le (Y.toEuclideanLin.singularValues_nonneg j) with h0 | hpos
    · simp [cY, ← h0]
    · simp only [cY, hpos.ne', ↓reduceIte]
      exact differentiable_ofReal_cpow_affine hpos _ _
  have hΦ_diff : Differentiable ℂ Φ := by
    rw [funext hΦ_expand]
    refine Differentiable.fun_sum fun j _ ↦ Differentiable.fun_sum fun i _ ↦ ?_
    exact ((hcY_diff j).mul (hcX_diff i)).mul_const _
  have hcX0 (z : ℂ) (i : Fin (Module.finrank ℂ (EuclideanSpace ℂ n₁)))
      (hσ : X₀.toEuclideanLin.singularValues i = 0) : cX z i = 0 := by simp [cX, hσ]
  have hcY0 (z : ℂ) (j : Fin (Module.finrank ℂ (EuclideanSpace ℂ m₂)))
      (hσ : Y.toEuclideanLin.singularValues j = 0) : cY z j = 0 := by simp [cY, hσ]
  have hcX_norm (z : ℂ) (hz : -(p / 2) * z.re + p > 0)
      (i : Fin (Module.finrank ℂ (EuclideanSpace ℂ n₁))) :
      ‖cX z i‖ = (X₀.toEuclideanLin.singularValues i) ^ (-(p / 2) * z.re + p) := by
    rcases eq_or_lt_of_le (X₀.toEuclideanLin.singularValues_nonneg i) with h0 | hpos
    · simp only [cX, ← h0, ↓reduceIte, norm_zero]
      exact (Real.zero_rpow hz.ne').symm
    · simp only [cX, hpos.ne', ↓reduceIte, norm_ofReal_cpow_of_pos hpos, Complex.add_re,
        Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
        neg_zero, zero_mul, sub_zero]
  have hcY_norm (z : ℂ) (hz : (q / 2) * z.re > 0)
      (j : Fin (Module.finrank ℂ (EuclideanSpace ℂ m₂))) :
      ‖cY z j‖ = (Y.toEuclideanLin.singularValues j) ^ ((q / 2) * z.re) := by
    rcases eq_or_lt_of_le (Y.toEuclideanLin.singularValues_nonneg j) with h0 | hpos
    · simp only [cY, ← h0, ↓reduceIte, norm_zero]
      exact (Real.zero_rpow hz.ne').symm
    · simp only [cY, hpos.ne', ↓reduceIte, norm_ofReal_cpow_of_pos hpos, add_zero,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  let CX (i : Fin (Module.finrank ℂ (EuclideanSpace ℂ n₁))) : ℝ :=
    max ((X₀.toEuclideanLin.singularValues i) ^ (p / 2))
      ((X₀.toEuclideanLin.singularValues i) ^ p)
  let CY (j : Fin (Module.finrank ℂ (EuclideanSpace ℂ m₂))) : ℝ :=
    max 1 ((Y.toEuclideanLin.singularValues j) ^ (q / 2))
  let C_strip : ℝ := ∑ j, ∑ i, CY j * CX i *
    ‖(rankOneMat (Y.toEuclideanLin.leftSingularVector j)
        (Y.toEuclideanLin.rightSingularBasis j) *
      T (rankOneMat (X₀.toEuclideanLin.leftSingularVector i)
        (X₀.toEuclideanLin.rightSingularBasis i))).trace‖
  have hC_nonneg : 0 ≤ C_strip :=
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (zero_le_one.trans (le_max_left _ _))
        ((Real.rpow_nonneg (X₀.toEuclideanLin.singularValues_nonneg i) _).trans
          (le_max_left _ _))) (norm_nonneg _)
  have hgrow : ∃ C a : ℝ, 0 ≤ C ∧ 0 ≤ a ∧
      ∀ z ∈ verticalClosedStrip 0 1, ‖Φ z‖ ≤ C * Real.exp (a * |z.im|) := by
    refine ⟨C_strip, 0, hC_nonneg, le_rfl, fun z hz ↦ ?_⟩
    rw [zero_mul, Real.exp_zero, mul_one, hΦ_expand]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_))
    rw [norm_mul, norm_mul]
    have hY_bound : ‖cY z j‖ ≤ CY j := by
      rcases eq_or_lt_of_le (Y.toEuclideanLin.singularValues_nonneg j) with h0 | hpos
      · simp only [cY, ← h0, ↓reduceIte, norm_zero]
        exact zero_le_one.trans (le_max_left _ _)
      · simp only [cY, hpos.ne', ↓reduceIte, norm_ofReal_cpow_of_pos hpos, add_zero,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have h1 : 0 ≤ (q / 2) * z.re := mul_nonneg (by positivity) hz.1
        have h2 : (q / 2) * z.re ≤ q / 2 := by nlinarith [hz.2, hq0]
        simpa only [CY, Real.rpow_zero] using rpow_le_max_endpoints hpos h1 h2
    have hX_bound : ‖cX z i‖ ≤ CX i := by
      have hexp_pos : -(p / 2) * z.re + p > 0 := by nlinarith [hz.2, hp0]
      rw [hcX_norm z hexp_pos i]
      rcases eq_or_lt_of_le (X₀.toEuclideanLin.singularValues_nonneg i) with h0 | hpos
      · dsimp only [CX]
        rw [← h0, Real.zero_rpow hexp_pos.ne']
        exact (Real.rpow_nonneg le_rfl _).trans (le_max_left _ _)
      · exact rpow_le_max_endpoints hpos (by nlinarith [hz.2, hp0]) (by nlinarith [hz.1, hp0])
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hY_bound hX_bound (norm_nonneg _) (zero_le_one.trans (le_max_left _ _)))
      (norm_nonneg _)
  have hb₀ (t : ℝ) : ‖Φ (Complex.I * t)‖ ≤ M₁ := by
    set z := Complex.I * (t : ℂ)
    have hz_re : z.re = 0 := by simp [z]
    have hY_op : ‖svdMat Y (cY z)‖ ≤ 1 := by
      refine l2_opNorm_svdMat_le Y (hcY0 z) zero_le_one fun j ↦ ?_
      rcases eq_or_lt_of_le (Y.toEuclideanLin.singularValues_nonneg j) with h0 | hpos
      · simp [cY, ← h0]
      · simp [cY, hpos.ne', norm_ofReal_cpow_of_pos hpos, hz_re]
    have hX_s1 : schattenNorm 1 (svdMat X₀ (cX z)) = 1 := by
      have hexp : -(p / 2) * z.re + p = p := by rw [hz_re]; ring
      have hanti : Antitone fun i ↦ ‖cX z i‖ := fun i j hij ↦ by
        dsimp only
        rw [hcX_norm z (by linarith) i, hcX_norm z (by linarith) j, hexp]
        exact Real.rpow_le_rpow (X₀.toEuclideanLin.singularValues_nonneg j)
          (X₀.toEuclideanLin.singularValues_antitone hij) hp0.le
      rw [schattenNorm_svdMat_eq_of_antitone X₀ (hcX0 z) hanti 1, div_one, Real.rpow_one]
      simpa only [hcX_norm z (by linarith), hexp, Real.rpow_one] using hX₀_sum
    calc ‖Φ z‖
        ≤ ‖svdMat Y (cY z)‖ * schattenNorm 1 (T (svdMat X₀ (cX z))) :=
          (norm_trace_le_schattenNorm_one _).trans
            (schattenNorm_mul_le_l2_opNorm_mul zero_lt_one _ _)
      _ ≤ 1 * (M₁ * schattenNorm 1 (svdMat X₀ (cX z))) :=
          mul_le_mul hY_op (h₁ _) (schattenNorm_nonneg _ _) zero_le_one
      _ = M₁ := by rw [hX_s1, mul_one, one_mul]
  have hb₁ (t : ℝ) : ‖Φ (1 + Complex.I * t)‖ ≤ M₂ := by
    set z : ℂ := 1 + Complex.I * (t : ℂ)
    have hz_re : z.re = 1 := by simp [z]
    have hY_s2 : schattenNorm 2 (svdMat Y (cY z)) ≤ 1 := by
      have hexp : (q / 2) * z.re = q / 2 := by rw [hz_re, mul_one]
      have hanti : Antitone fun j ↦ ‖cY z j‖ := fun i j hij ↦ by
        dsimp only
        rw [hcY_norm z (by positivity) i, hcY_norm z (by positivity) j, hexp]
        exact Real.rpow_le_rpow (Y.toEuclideanLin.singularValues_nonneg j)
          (Y.toEuclideanLin.singularValues_antitone hij) (by positivity)
      rw [schattenNorm_svdMat_eq_of_antitone Y (hcY0 z) hanti 2]
      have hsum_eq : ∑ j, ‖cY z j‖ ^ (2 : ℝ) =
          ∑ j : Fin (Module.finrank ℂ (EuclideanSpace ℂ m₂)),
            (Y.toEuclideanLin.singularValues j) ^ q := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hσ := Y.toEuclideanLin.singularValues_nonneg j
        rw [hcY_norm z (by positivity) j, hexp, ← Real.rpow_mul hσ]
        congr 1; ring
      rw [hsum_eq]
      exact (Real.rpow_le_rpow
        (Finset.sum_nonneg fun (j : Fin (Module.finrank ℂ (EuclideanSpace ℂ m₂))) _ ↦
          Real.rpow_nonneg (Y.toEuclideanLin.singularValues_nonneg j) q)
        hY_sum (by positivity)).trans_eq (Real.one_rpow _)
    have hX_s2 : schattenNorm 2 (svdMat X₀ (cX z)) = 1 := by
      have hexp : -(p / 2) * z.re + p = p / 2 := by rw [hz_re]; ring
      have hanti : Antitone fun i ↦ ‖cX z i‖ := fun i j hij ↦ by
        dsimp only
        rw [hcX_norm z (by linarith) i, hcX_norm z (by linarith) j, hexp]
        exact Real.rpow_le_rpow (X₀.toEuclideanLin.singularValues_nonneg j)
          (X₀.toEuclideanLin.singularValues_antitone hij) (by positivity)
      rw [schattenNorm_svdMat_eq_of_antitone X₀ (hcX0 z) hanti 2]
      have hsum_eq : ∑ i, ‖cX z i‖ ^ (2 : ℝ) =
          ∑ i : Fin (Module.finrank ℂ (EuclideanSpace ℂ n₁)),
            (X₀.toEuclideanLin.singularValues i) ^ p := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hσ := X₀.toEuclideanLin.singularValues_nonneg i
        rw [hcX_norm z (by linarith) i, hexp, ← Real.rpow_mul hσ]
        congr 1; ring
      rw [hsum_eq, hX₀_sum, Real.one_rpow]
    calc ‖Φ z‖
        ≤ schattenNorm 2 (svdMat Y (cY z)) * schattenNorm 2 (T (svdMat X₀ (cX z))) :=
          norm_trace_mul_le_schattenNorm_of_conj two_pos two_pos (by norm_num) _ _
      _ ≤ 1 * (M₂ * schattenNorm 2 (svdMat X₀ (cX z))) :=
          mul_le_mul hY_s2 (h₂ _) (schattenNorm_nonneg _ _) zero_le_one
      _ = M₂ := by rw [hX_s2, mul_one, one_mul]
  have hΦ_θ : Φ (θ : ℂ) = (schattenNorm p (T X₀) : ℂ) := by
    have hX_θ : svdMat X₀ (cX (θ : ℂ)) = X₀ := by
      have hcX_θ : cX (θ : ℂ) = fun i : Fin (Module.finrank ℂ (EuclideanSpace ℂ n₁)) ↦
          ((X₀.toEuclideanLin.singularValues i : ℝ) : ℂ) := by
        ext i
        by_cases hσ : X₀.toEuclideanLin.singularValues i = 0
        · simp [cX, hσ]
        · have hexp : (-(p / 2 : ℝ) : ℂ) * (θ : ℂ) + (p : ℂ) = 1 := by
            norm_cast
            dsimp [θ]
            field_simp [hp0.ne']
            ring
          simp only [cX, hσ, ↓reduceIte, hexp, cpow_one]
      rw [hcX_θ]
      exact svdMat_singularValues X₀
    have hY_θ : svdMat Y (cY (θ : ℂ)) = Y := by
      have hcY_θ : cY (θ : ℂ) = fun j : Fin (Module.finrank ℂ (EuclideanSpace ℂ m₂)) ↦
          ((Y.toEuclideanLin.singularValues j : ℝ) : ℂ) := by
        ext j
        by_cases hσ : Y.toEuclideanLin.singularValues j = 0
        · simp [cY, hσ]
        · have hexp : (((q / 2 : ℝ) : ℂ) * (θ : ℂ) + 0) = 1 := by
            rw [add_zero]
            norm_cast
            dsimp [q, θ]
            field_simp [hp0.ne', hp_sub.ne']
          simp only [cY, hσ, ↓reduceIte, hexp, cpow_one]
      rw [hcY_θ]
      exact svdMat_singularValues Y
    dsimp only [Φ]
    rw [hY_θ, hX_θ]
    exact hB_tr
  have hinterp := TauCeti.norm_le_interp_of_constBoundary hθ_mem hM₁ hM₂
    hΦ_diff.continuous.continuousOn hΦ_diff.differentiableOn hgrow hb₀ hb₁
  rw [hΦ_θ, Complex.norm_real, Real.norm_of_nonneg (schattenNorm_nonneg p (T X₀)),
    h1_sub_θ] at hinterp
  calc schattenNorm p (T X)
      = s * schattenNorm p (T X₀) := by
        conv_lhs => rw [hX_eq, map_smul, schattenNorm_smul hp0, Complex.norm_real,
          Real.norm_of_nonneg hs_pos.le]
    _ ≤ s * (M₁ ^ (2 / p - 1) * M₂ ^ (2 - 2 / p)) :=
        mul_le_mul_of_nonneg_left hinterp hs_pos.le
    _ = M₁ ^ (2 / p - 1) * M₂ ^ (2 - 2 / p) * schattenNorm p X := by ring

end RieszThorin

/-! ### Concrete Non-Vacuity and Sharpness Witnesses on `Matrix (Fin 2) (Fin 2) ℂ` -/

section FinTwoWitnesses

private lemma schattenNorm_single_zero_zero_fin_two {p : ℝ} (hp : 0 < p) :
    schattenNorm p (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) = 1 := by
  let E00 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
  have hpsd : E00.PosSemidef := by
    have hdiag : E00 = diagonal ![1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E00]
    rw [hdiag]
    exact posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> simp
  have hrpow : E00 ^ p = E00 := by
    rw [CFC.rpow_eq_cfc_real hpsd.nonneg]
    have hdiag : E00 = diagonal (RCLike.ofReal ∘ (![1, 0] : Fin 2 → ℝ)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E00]
    have hcomm : cfc (fun x : ℝ ↦ x ^ p) E00 = cfc (fun x : ℝ ↦ x) E00 := by
      refine cfc_congr fun t ht ↦ ?_
      rw [hdiag, ← spectrum.algebraMap_mem_iff ℂ, spectrum_diagonal] at ht
      rcases ht with ⟨i, hi⟩; fin_cases i
      · have ht1 : t = 1 := by exact_mod_cast (show (t : ℂ) = 1 by simpa using hi.symm)
        rw [ht1, Real.one_rpow]
      · have ht0 : t = 0 := by exact_mod_cast (show (t : ℂ) = 0 by simpa using hi.symm)
        rw [ht0, Real.zero_rpow hp.ne']
    rw [hcomm, cfc_id' ℝ E00 hpsd.isHermitian.isSelfAdjoint]
  rw [schattenNorm_eq_re_trace_rpow, abs_of_posSemidef hpsd, hrpow]
  simp [E00, Matrix.trace]

/-- **Sharpness witness for Riesz–Thorin complex interpolation on `Matrix (Fin 2) (Fin 2) ℂ`.**
The linear map `T(X) = (X 0 0) • 1` has strictly distinct `(1 → 1)` and `(2 → 2)` operator norms
`M₁ = 2` and `M₂ = 2 ^ (1 / 2)`, satisfies both endpoint hypotheses of
`Matrix.schattenNorm_linearMap_interp_one_two_le`, and achieves exact equality
`schattenNorm p (T X₀) = M₁ ^ (2 / p - 1) * M₂ ^ (2 - 2 / p) * schattenNorm p X₀ = 2 ^ (1 / p)`
simultaneously for every `p ∈ [1, 2]` at `X₀ = Matrix.single 0 0 1`. -/
theorem schattenNorm_interp_sharp_fin_two :
    ∃ (T : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
      (X₀ : Matrix (Fin 2) (Fin 2) ℂ),
      X₀ ≠ 0 ∧
      (∀ X, schattenNorm 1 (T X) ≤ 2 * schattenNorm 1 X) ∧
      (∀ X, schattenNorm 2 (T X) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * schattenNorm 2 X) ∧
      ∀ p ∈ Set.Icc (1 : ℝ) 2,
        schattenNorm p (T X₀) =
          (2 : ℝ) ^ (2 / p - 1) * ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 - 2 / p) * schattenNorm p X₀ ∧
        schattenNorm p (T X₀) = (2 : ℝ) ^ (1 / p) := by
  let T : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun X ↦ X 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℂ)
      map_add' := fun X Y ↦ by simp [add_smul]
      map_smul' := fun c X ↦ by simp [mul_smul] }
  let X₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
  have hX₀_ne : X₀ ≠ 0 := by
    intro h
    have : X₀ 0 0 = 0 := by simp [h]
    simp [X₀] at this
  have hbound (q : ℝ) (hq : 0 < q) (X : Matrix (Fin 2) (Fin 2) ℂ) :
      schattenNorm q (T X) ≤ (2 : ℝ) ^ (1 / q) * schattenNorm q X := by
    dsimp [T]
    rw [schattenNorm_smul hq, schattenNorm_one_fin_two q, mul_comm]
    exact mul_le_mul_of_nonneg_left
      ((norm_apply_le_l2_opNorm X 0 0).trans (l2_opNorm_le_schattenNorm hq X)) (by positivity)
  refine ⟨T, X₀, hX₀_ne, ?_, ?_, fun p hp ↦ ?_⟩
  · intro X
    simpa using hbound 1 zero_lt_one X
  · exact hbound 2 two_pos
  · have hp0 : 0 < p := zero_lt_one.trans_le hp.1
    have hTX₀ : T X₀ = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by simp [T, X₀]
    rw [hTX₀, schattenNorm_one_fin_two p, schattenNorm_single_zero_zero_fin_two hp0, mul_one]
    refine ⟨?_, rfl⟩
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1
    ring

/-- **Non-commuting three-factor Schatten-`1` Hölder sharpness witness on
`Matrix (Fin 2) (Fin 2) ℂ`.** For the non-commuting shift matrices `X = E₀₁`, `Y = E₁₀`,
`Z = E₀₁` (`Z * X = 0`, `X * Y * Z = E₀₁ ≠ 0`), equality holds in
`Matrix.schattenNorm_mul_mul_one_le` for all `p₁, p₂, p₃ > 0` with
`1 = 1 / p₁ + 1 / p₂ + 1 / p₃`, and equality also holds on the rank-`2` identity matrix `1`. -/
theorem schattenNorm_mul_mul_one_sharp_fin_two {p₁ p₂ p₃ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : 0 < p₃)
    (hp : 1 = 1 / p₁ + 1 / p₂ + 1 / p₃) :
    (∃ X Y Z : Matrix (Fin 2) (Fin 2) ℂ,
      Z * X = 0 ∧ X * Y * Z ≠ 0 ∧
      schattenNorm 1 (X * Y * Z) =
        schattenNorm p₁ X * schattenNorm p₂ Y * schattenNorm p₃ Z) ∧
    schattenNorm 1 ((1 : Matrix (Fin 2) (Fin 2) ℂ) * 1 * 1) =
      schattenNorm p₁ (1 : Matrix (Fin 2) (Fin 2) ℂ) *
        schattenNorm p₂ (1 : Matrix (Fin 2) (Fin 2) ℂ) *
        schattenNorm p₃ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  let E01 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
  let E10 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 0 1
  have hprod : E01 * E10 * E01 = E01 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E01, E10, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨⟨E01, E10, E01, ?_, ?_, ?_⟩, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [E01, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hprod]
    intro h
    have h01 : E01 0 1 = 0 := by rw [h]; rfl
    simp [E01] at h01
  · have h10 : E10 = E01ᴴ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E01, E10]
    rw [hprod, h10, schattenNorm_conjTranspose hp₂,
      schattenNorm_single_zero_one_fin_two zero_lt_one,
      schattenNorm_single_zero_one_fin_two hp₁,
      schattenNorm_single_zero_one_fin_two hp₂,
      schattenNorm_single_zero_one_fin_two hp₃]
    ring
  · simp only [mul_one, schattenNorm_one_fin_two, div_one, Real.rpow_one]
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), ← hp, Real.rpow_one]

/-- **Sharpness of the conjugate-exponent hypothesis `1 / p + 1 / q = 1` on
`Matrix (Fin 2) (Fin 2) ℂ`.** Whenever `1 / p + 1 / q < 1`, the identity matrix `A = B = 1`
violates `‖(Aᴴ * B).trace‖ ≤ schattenNorm p A * schattenNorm q B`. -/
theorem not_norm_trace_le_schattenNorm_of_sum_inv_lt_one_fin_two {p q : ℝ}
    (hlt : 1 / p + 1 / q < 1) :
    ¬ ∀ A B : Matrix (Fin 2) (Fin 2) ℂ,
      ‖(Aᴴ * B).trace‖ ≤ schattenNorm p A * schattenNorm q B := by
  intro h
  have h1 := h 1 1
  simp only [conjTranspose_one, mul_one, trace_one, Fintype.card_fin, Nat.cast_ofNat,
    schattenNorm_one_fin_two] at h1
  have hnorm : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [hnorm, ← Real.rpow_add (by norm_num)] at h1
  have hstrict : (2 : ℝ) ^ (1 / p + 1 / q) < (2 : ℝ) ^ (1 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
  rw [Real.rpow_one] at hstrict
  linarith

end FinTwoWitnesses

end Matrix
