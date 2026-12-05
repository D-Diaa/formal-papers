/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Metric.Hadamard
public import PaperLib.Geometry.Riemannian.PositiveDefiniteHadamardExt
public import PaperLib.Geometry.Riemannian.PositiveDefiniteMetric

import PaperLib.Analysis.Matrix.LogMajorization
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Tactic.FinCases
import TauCeti.Algebra.Order.BigOperators.Sum.ByParts
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Rpow

/-!
# Exponential Metric Increasing Property and Hadamard Geometry of Positive Definite Matrices

This module establishes the global $\mathrm{CAT}(0)$ / Hadamard metric geometry and geodesic
convexity theory of `Matrix.PosDefMatrix n`, building on the canonical `TauCeti.IsGeodesicSpace`
and `TauCeti.IsCATZeroSpace` instances from
`PaperLib.Geometry.Riemannian.PositiveDefiniteHadamardExt`.

## Main declarations
* `Matrix.PosDefMatrix.expSymm`, `Matrix.PosDefMatrix.logSymm`,
  `Matrix.PosDefMatrix.expSymm_logSymm`, `Matrix.PosDefMatrix.logSymm_expSymm`.
* `Matrix.PosDefMatrix.frobNorm_sub_le_dist_expSymm`,
  `Matrix.PosDefMatrix.frobNorm_logSymm_sub_le_dist`.
* `Matrix.PosDefMatrix.dist_geodesic_eq_abs_sub_mul`,
  `Matrix.PosDefMatrix.geodesic_isGeodesicSegment`,
  `Matrix.PosDefMatrix.dist_geodesic_half_sq_le`,
  `Matrix.PosDefMatrix.catZeroGeodesic_eq_geodesic`,
  `Matrix.PosDefMatrix.dist_geodesic_sq_le`.
* `Matrix.PosDefMatrix.inv_geodesic`, `Matrix.PosDefMatrix.convexOn_trace_mul_geodesic`,
  `Matrix.PosDefMatrix.convexOn_trace_mul_inv_geodesic`,
  `Matrix.PosDefMatrix.log_det_geodesic_eq_affine`.
* `Matrix.PosDefMatrix.exists_frobNorm_sub_lt_dist_expSymm_fin_two`,
  `Matrix.PosDefMatrix.exists_dist_geodesic_half_sq_lt_fin_two`,
  `Matrix.PosDefMatrix.exists_not_convexOn_trace_mul_geodesic_fin_two`.
-/
public section
noncomputable section
open Filter Matrix Set
open scoped BigOperators MatrixOrder Topology
namespace Matrix
namespace PosDefMatrix
section General
variable {n : Type*} [Fintype n] [DecidableEq n]
/-! ### 1. Symmetric Exponential and Logarithm Bridges -/
/-- The matrix exponential maps a real symmetric (`IsHermitian`) matrix `X` to `PosDefMatrix n`. -/
def expSymm (X : Matrix n n ℝ) (hX : X.IsHermitian) : PosDefMatrix n :=
  ⟨NormedSpace.exp X, hX.posDef_exp⟩

@[simp] theorem coe_expSymm (X : Matrix n n ℝ) (hX : X.IsHermitian) :
    (expSymm X hX : Matrix n n ℝ) = NormedSpace.exp X := by rfl

@[simp] theorem expSymm_zero : expSymm (0 : Matrix n n ℝ) isHermitian_zero = 1 := by
  ext : 1; simp [NormedSpace.exp_zero]

/-- Negating a symmetric matrix inverts its exponential in `PosDefMatrix n`. -/
theorem expSymm_neg (X : Matrix n n ℝ) (hX : X.IsHermitian) :
    expSymm (-X) hX.neg = (expSymm X hX)⁻¹ := by
  ext : 1; rw [coe_expSymm, coe_inv, coe_expSymm]; refine (Matrix.inv_eq_right_inv ?_).symm
  have hcomm : Commute X (-X) := by change X * (-X) = (-X) * X; rw [Matrix.mul_neg, Matrix.neg_mul]
  rw [← Matrix.exp_add_of_commute X (-X) hcomm, add_neg_cancel, NormedSpace.exp_zero]

/-- The symmetric matrix logarithm `log P = cfc Real.log P` of `P : PosDefMatrix n`. -/
def logSymm (P : PosDefMatrix n) : Matrix n n ℝ := cfc Real.log (P : Matrix n n ℝ)

theorem logSymm_def (P : PosDefMatrix n) : logSymm P = cfc Real.log (P : Matrix n n ℝ) := by rfl

/-- For every `P : PosDefMatrix n`, `logSymm P` is real symmetric (`IsHermitian`). -/
theorem logSymm_isHermitian (P : PosDefMatrix n) : (logSymm P).IsHermitian :=
  isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log (P : Matrix n n ℝ))

@[simp] theorem logSymm_one : logSymm (1 : PosDefMatrix n) = 0 := by
  rw [logSymm_def, coe_one, ← NormedSpace.exp_zero (𝔸 := Matrix n n ℝ),
    IsHermitian.cfc_log_exp isHermitian_zero]

@[simp] theorem expSymm_logSymm (P : PosDefMatrix n) :
    expSymm (logSymm P) (logSymm_isHermitian P) = P := by ext : 1; exact P.prop.exp_cfc_log

@[simp] theorem logSymm_expSymm (X : Matrix n n ℝ) (hX : X.IsHermitian) :
    logSymm (expSymm X hX) = X := hX.cfc_log_exp

@[simp] theorem logSymm_inv (P : PosDefMatrix n) : logSymm P⁻¹ = -logSymm P := by
  conv_lhs => rw [← expSymm_logSymm P, ← expSymm_neg, logSymm_expSymm]

/-! ### 2. Exponential Metric Increasing Inequality -/

omit [DecidableEq n] in
private lemma frobNorm_smul_real (c : ℝ) (M : Matrix n n ℝ) :
    frobNorm (c • M) = |c| * frobNorm M := by
  rw [frobNorm_def, frobNorm_def, frobNormSq_def, frobNormSq_def]
  have hsum : (∑ i, ∑ j, (c • M) i j ^ 2) = c ^ 2 * ∑ i, ∑ j, M i j ^ 2 := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma frobNormSq_isHermitian_cfc_real {B : Matrix n n ℝ} (hB : B.IsHermitian)
    (f : ℝ → ℝ) : frobNormSq (cfc f B) = ∑ i, f (hB.eigenvalues i) ^ 2 := by
  have hc : (cfc f B).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate f B)
  have hsq : (cfc f B)ᵀ * cfc f B = cfc (fun x ↦ f x ^ 2) B := by
    rw [← conjTranspose_eq_transpose_of_trivial, hc.eq,
      ← cfc_mul f f B (B.finite_real_spectrum.continuousOn _)
        (B.finite_real_spectrum.continuousOn _)]
    exact cfc_congr fun x _ ↦ (sq (f x)).symm
  rw [frobNormSq_eq_trace_transpose_mul, hsq, hB.trace_cfc]; simp

omit [Fintype n] [DecidableEq n] in
private lemma isHermitian_smul_real {X : Matrix n n ℝ} (hX : X.IsHermitian) (c : ℝ) :
    (c • X).IsHermitian := by rw [IsHermitian, conjTranspose_smul, star_trivial, hX.eq]

omit [DecidableEq n] in
private lemma posDef_herm_conj_real {A C : Matrix n n ℝ} (hA : A.PosDef) (hC : C.PosDef) :
    (C * A * C).PosDef := by
  classical
  simpa only [← conjTranspose_eq_transpose_of_trivial, hC.isHermitian.eq] using
    hA.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hC.isUnit)

omit [DecidableEq n] in
private lemma conjugate_le_conjugate_symm {A B C : Matrix n n ℝ} (hC : C.IsHermitian)
    (hab : A ≤ B) : C * A * C ≤ C * B * C := by
  rw [Matrix.le_iff] at hab ⊢
  have hsub : C * B * C - C * A * C = C * (B - A) * Cᴴ := by
    rw [hC.eq, Matrix.mul_sub, Matrix.sub_mul]
  exact hsub ▸ hab.mul_mul_conjTranspose_same C

open scoped Matrix.Norms.L2Operator in
private lemma rpow_conj_cancel_real {A : Matrix n n ℝ} (hA : A.PosDef) (s : ℝ)
    (M : Matrix n n ℝ) : A ^ s * (A ^ (-s) * M * A ^ (-s)) * A ^ s = M := by
  have h1 : A ^ s * A ^ (-s) = 1 := by
    rw [← CFC.rpow_add hA.isUnit, add_neg_cancel, CFC.rpow_zero A hA.posSemidef.nonneg]
  have h2 : A ^ (-s) * A ^ s = 1 := by
    rw [← CFC.rpow_add hA.isUnit, neg_add_cancel, CFC.rpow_zero A hA.posSemidef.nonneg]
  calc A ^ s * (A ^ (-s) * M * A ^ (-s)) * A ^ s
      = (A ^ s * A ^ (-s)) * M * (A ^ (-s) * A ^ s) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]

open scoped Matrix.Norms.L2Operator in
private lemma loewner_heinz_conj_le_one {m : Type*} [Fintype m] [DecidableEq m]
    {A B : Matrix m m ℝ} (hA : A.PosDef) (hB : B.PosDef) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hle : A ^ ((1 : ℝ) / 2) * B * A ^ ((1 : ℝ) / 2) ≤ 1) :
    A ^ (s / 2) * B ^ s * A ^ (s / 2) ≤ 1 := by
  have hBA : B ≤ A ^ (-1 : ℝ) := by
    have hc := conjugate_le_conjugate_symm (hA.rpow_posDef (-((1 : ℝ) / 2))).isHermitian hle
    have hlhs : A ^ (-((1 : ℝ) / 2)) * (A ^ ((1 : ℝ) / 2) * B * A ^ ((1 : ℝ) / 2)) *
        A ^ (-((1 : ℝ) / 2)) = B := by simpa using rpow_conj_cancel_real hA (-((1 : ℝ) / 2)) B
    have hrhs : A ^ (-((1 : ℝ) / 2)) * 1 * A ^ (-((1 : ℝ) / 2)) = A ^ (-1 : ℝ) := by
      rw [Matrix.mul_one, ← CFC.rpow_add hA.isUnit]; norm_num
    rwa [hlhs, hrhs] at hc
  have hlh := Matrix.PosSemidef.rpow_le_rpow_of_mem_Icc_zero_one hs hB.posSemidef hBA
  rw [CFC.rpow_rpow A (-1 : ℝ) s hA.isStrictlyPositive, neg_one_mul] at hlh
  have hc2 := conjugate_le_conjugate_symm (hA.rpow_posDef (s / 2)).isHermitian hlh
  have hone : A ^ (s / 2) * A ^ (-s) * A ^ (s / 2) = 1 := by
    rw [← CFC.rpow_add hA.isUnit, ← CFC.rpow_add hA.isUnit,
      show s / 2 + -s + s / 2 = 0 by ring, CFC.rpow_zero A hA.posSemidef.nonneg]
  rwa [hone] at hc2

open scoped Matrix.Norms.L2Operator in
private lemma posDef_l2_opNorm_pos {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {A : Matrix m m ℝ} (hA : A.PosDef) : 0 < ‖A‖ := by
  rw [hA.posSemidef.l2_opNorm_eq_eigenvalues₀_zero]
  have h := hA.eigenvalues_pos (Fintype.equivOfCardEq (Fintype.card_fin _) ⟨0, Fintype.card_pos⟩)
  rwa [IsHermitian.eigenvalues_apply_equivOfCardEq hA.isHermitian] at h

open scoped Matrix.Norms.L2Operator in
private lemma inv_l2_opNorm_smul_le_one {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {M : Matrix m m ℝ} (hM : M.PosDef) : ‖M‖⁻¹ • M ≤ 1 := by
  have hpos : 0 < ‖M‖ := posDef_l2_opNorm_pos hM
  rw [← (hM.smul (inv_pos.mpr hpos)).posSemidef.l2_opNorm_le_one_iff,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_le_of_inv_smul_le_one {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} (hM : M.PosDef) {c : ℝ} (hc : 0 < c) (hle : c⁻¹ • M ≤ 1) : ‖M‖ ≤ c := by
  rw [← (hM.smul (inv_pos.mpr hc)).posSemidef.l2_opNorm_le_one_iff,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)] at hle
  exact (inv_mul_le_one₀ hc).mp hle

open scoped Matrix.Norms.L2Operator in
private lemma isLogMajorizedBy_rpow_conj_fin {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    IsLogMajorizedBy ((A ^ (s / 2) * B ^ s * A ^ (s / 2)) ^ (1 / s))
      (A ^ ((1 : ℝ) / 2) * B * A ^ ((1 : ℝ) / 2)) := by
  have hNs := posDef_herm_conj_real (hB.rpow_posDef s) (hA.rpow_posDef (s / 2))
  have hMs := hNs.rpow_posDef (1 / s)
  have hM := posDef_herm_conj_real hB (hA.rpow_posDef ((1 : ℝ) / 2))
  have hAdet : 0 < A.det := hA.det_pos; have hBdet : 0 < B.det := hB.det_pos
  have hdet : ((A ^ (s / 2) * B ^ s * A ^ (s / 2)) ^ (1 / s)).det =
      (A ^ ((1 : ℝ) / 2) * B * A ^ ((1 : ℝ) / 2)).det := by
    have hrpow_det : ∀ {Z : Matrix (Fin m) (Fin m) ℝ} (hZ : Z.PosDef) (r : ℝ),
        (Z ^ r).det = Z.det ^ r := fun hZ r ↦ by simpa using hZ.posSemidef.det_rpow r
    have hNs_det : (A ^ (s / 2) * B ^ s * A ^ (s / 2)).det = (A.det * B.det) ^ s := by
      rw [det_mul, det_mul, hrpow_det hA, hrpow_det hB, mul_right_comm,
        ← Real.rpow_add hAdet, add_halves, Real.mul_rpow hAdet.le hBdet.le]
    rw [hrpow_det hNs, hNs_det, ← Real.rpow_mul (mul_pos hAdet hBdet).le,
      mul_one_div_cancel hs.1.ne', Real.rpow_one, det_mul, det_mul, hrpow_det hA,
      mul_right_comm, ← Real.rpow_add hAdet, add_halves, Real.rpow_one]
  refine hMs.posSemidef.isLogMajorizedBy_of_l2_opNorm_compoundMatrix_le hM.posSemidef hdet
    fun k hk _ ↦ ?_
  let P := compoundMatrix k A; let Q := compoundMatrix k B
  have hP : P.PosDef := hA.compoundMatrix_posDef k
  have hQ : Q.PosDef := hB.compoundMatrix_posDef k
  rw [hNs.compoundMatrix_rpow k, compoundMatrix_mul, compoundMatrix_mul,
    hA.compoundMatrix_rpow k, hB.compoundMatrix_rpow k, compoundMatrix_mul, compoundMatrix_mul,
    hA.compoundMatrix_rpow k]
  set Nk := P ^ (s / 2) * Q ^ s * P ^ (s / 2)
  set Mk := P ^ ((1 : ℝ) / 2) * Q * P ^ ((1 : ℝ) / 2)
  have hNk_pd : Nk.PosDef := posDef_herm_conj_real (hQ.rpow_posDef s) (hP.rpow_posDef (s / 2))
  have hMk_pd : Mk.PosDef := posDef_herm_conj_real hQ (hP.rpow_posDef ((1 : ℝ) / 2))
  have hne : Nonempty (Fin k ↪o Fin m) := ⟨Fin.castLEOrderEmb hk⟩
  rw [hNk_pd.posSemidef.l2_opNorm_rpow (div_pos zero_lt_one hs.1)]
  set α : ℝ := ‖Mk‖; have hα_pos : 0 < α := posDef_l2_opNorm_pos hMk_pd
  have hscaled : P ^ ((1 : ℝ) / 2) * (α⁻¹ • Q) * P ^ ((1 : ℝ) / 2) ≤ 1 := by
    rw [Matrix.mul_smul, Matrix.smul_mul]; exact inv_l2_opNorm_smul_le_one hMk_pd
  have hstep := loewner_heinz_conj_le_one hP (hQ.smul (inv_pos.mpr hα_pos))
    ⟨hs.1.le, hs.2.le⟩ hscaled
  rw [hQ.smul_rpow (inv_pos.mpr hα_pos) s, Real.inv_rpow hα_pos.le,
    Matrix.mul_smul, Matrix.smul_mul] at hstep
  have hNk_le : ‖Nk‖ ≤ α ^ s :=
    l2_opNorm_le_of_inv_smul_le_one hNk_pd (Real.rpow_pos_of_pos hα_pos s) hstep
  calc ‖Nk‖ ^ (1 / s) ≤ (α ^ s) ^ (1 / s) :=
        Real.rpow_le_rpow (norm_nonneg _) hNk_le (div_nonneg zero_le_one hs.1.le)
    _ = α := by rw [← Real.rpow_mul hα_pos.le, mul_one_div_cancel hs.1.ne', Real.rpow_one]

private lemma frobNorm_cfc_log_le_of_isLogMajorizedBy {A B : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (h : IsLogMajorizedBy A B) :
    frobNorm (cfc Real.log A) ≤ frobNorm (cfc Real.log B) := by
  let N := Fintype.card n; by_cases hN : N = 0
  · have : IsEmpty n := Fintype.card_eq_zero_iff.mp hN; simp [frobNorm_def, frobNormSq_def]
  have hposA : ∀ i : Fin N, 0 < hA.isHermitian.eigenvalues₀ i := fun i ↦ by
    rw [← IsHermitian.eigenvalues_apply_equivOfCardEq hA.isHermitian]; exact hA.eigenvalues_pos _
  have hposB : ∀ i : Fin N, 0 < hB.isHermitian.eigenvalues₀ i := fun i ↦ by
    rw [← IsHermitian.eigenvalues_apply_equivOfCardEq hB.isHermitian]; exact hB.eigenvalues_pos _
  let u : ℕ → ℝ := fun i ↦ if hi : i < N then Real.log (hA.isHermitian.eigenvalues₀ ⟨i, hi⟩) else 0
  let v : ℕ → ℝ := fun i ↦ if hi : i < N then Real.log (hB.isHermitian.eigenvalues₀ ⟨i, hi⟩) else 0
  have hprod_log : ∀ (eig : Fin N → ℝ) (_ : ∀ j, 0 < eig j) (z : ℕ → ℝ)
      (_ : ∀ (i : ℕ) (hi : i < N), z i = Real.log (eig ⟨i, hi⟩)) {k : ℕ} (hk : k ≤ N),
      Real.log (∏ j : Fin N with j.val < k, eig j) = ∑ i ∈ Finset.range k, z i := by
    intro eig hpos z hz k hk
    have hbij : (∏ j : Fin N with j.val < k, eig j) =
        ∏ i ∈ Finset.range k, if hi : i < N then eig ⟨i, hi⟩ else 1 :=
      (Finset.prod_bij (fun (i : ℕ) (hi : i ∈ Finset.range k) ↦
          (⟨i, (Finset.mem_range.mp hi).trans_le hk⟩ : Fin N))
        (fun i hi ↦ by simp [Finset.mem_range.mp hi]) (fun _ _ _ _ heq ↦ by simpa using heq)
        (fun j hj ↦ ⟨j.val, Finset.mem_range.mpr (by simpa using hj), rfl⟩)
        (fun i hi ↦ dite_eq_left ((Finset.mem_range.mp hi).trans_le hk))).symm
    rw [hbij, Real.log_prod fun i hi ↦ by
      rw [dite_eq_left ((Finset.mem_range.mp hi).trans_le hk)]; exact (hpos _).ne']
    exact Finset.sum_congr rfl fun i hi ↦ by
      have hiN := (Finset.mem_range.mp hi).trans_le hk; rw [dite_eq_left hiN, hz i hiN]
  have hfg : ∀ k ≤ N, ∑ i ∈ Finset.range k, u i ≤ ∑ i ∈ Finset.range k, v i := fun k hk ↦ by
    rw [← hprod_log hA.isHermitian.eigenvalues₀ hposA u (fun _ hi ↦ dite_eq_left hi) hk,
      ← hprod_log hB.isHermitian.eigenvalues₀ hposB v (fun _ hi ↦ dite_eq_left hi) hk]
    exact Real.log_le_log (Finset.prod_pos fun j _ ↦ hposA j) (h.prod_eigenvalues₀_le k)
  have hfull : ∀ {M : Matrix n n ℝ} (hM : M.PosDef),
      (∏ j : Fin N with j.val < N, hM.isHermitian.eigenvalues₀ j) = M.det := fun hM ↦ by
    rw [Finset.filter_true_of_mem fun j _ ↦ j.isLt, hM.isHermitian.det_eq_prod_eigenvalues]
    exact Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin N)) _ _
      fun i ↦ (IsHermitian.eigenvalues_apply_equivOfCardEq hM.isHermitian i).symm
  have heq_N : ∑ i ∈ Finset.range N, u i = ∑ i ∈ Finset.range N, v i := by
    rw [← hprod_log hA.isHermitian.eigenvalues₀ hposA u (fun _ hi ↦ dite_eq_left hi) le_rfl,
      ← hprod_log hB.isHermitian.eigenvalues₀ hposB v (fun _ hi ↦ dite_eq_left hi) le_rfl,
      hfull hA, hfull hB, h.det_eq]
  let C : ℝ := u (N - 1) + v (N - 1); let w : ℕ → ℝ := fun i ↦ (u i + v i) - C
  have hw_anti : ∀ i, i + 1 < N → w (i + 1) ≤ w i := fun i hi ↦ by
    have hi' := Nat.lt_of_succ_lt hi; refine sub_le_sub_right (add_le_add ?_ ?_) C
    · simp only [u, dite_eq_left hi, dite_eq_left hi']
      exact Real.log_le_log (hposA _) (hA.isHermitian.eigenvalues₀_antitone (Nat.le_succ i))
    · simp only [v, dite_eq_left hi, dite_eq_left hi']
      exact Real.log_le_log (hposB _) (hB.isHermitian.eigenvalues₀_antitone (Nat.le_succ i))
  have habel := TauCeti.sum_range_smul_le_sum_range_smul hfg hw_anti (by simp [w, C])
  have hsq_sum : ∑ i ∈ Finset.range N, u i ^ 2 ≤ ∑ i ∈ Finset.range N, v i ^ 2 := by
    have hsplit (f : ℕ → ℝ) : ∑ i ∈ Finset.range N, w i • f i =
        ∑ i ∈ Finset.range N, u i * f i + ∑ i ∈ Finset.range N, v i * f i -
          C * ∑ i ∈ Finset.range N, f i := by
      simp only [smul_eq_mul, w, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    rw [hsplit u, hsplit v, heq_N] at habel
    have hcomm : ∑ i ∈ Finset.range N, v i * u i = ∑ i ∈ Finset.range N, u i * v i :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    simp only [← sq] at habel; linarith
  have hfrob_eq : ∀ {M : Matrix n n ℝ} (hM : M.PosDef) (z : ℕ → ℝ)
      (_ : ∀ (i : ℕ) (hi : i < N), z i = Real.log (hM.isHermitian.eigenvalues₀ ⟨i, hi⟩)),
      frobNormSq (cfc Real.log M) = ∑ i ∈ Finset.range N, z i ^ 2 := fun hM z hz ↦ by
    rw [frobNormSq_isHermitian_cfc_real hM.isHermitian Real.log, ← Fin.sum_univ_eq_sum_range,
      ← (Fintype.equivOfCardEq (Fintype.card_fin N)).sum_comp]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [hz i.val i.isLt, IsHermitian.eigenvalues_apply_equivOfCardEq hM.isHermitian i]
  rw [frobNorm_def, frobNorm_def, hfrob_eq hA u (fun _ hi ↦ dite_eq_left hi),
    hfrob_eq hB v (fun _ hi ↦ dite_eq_left hi)]; exact Real.sqrt_le_sqrt hsq_sum

private lemma abs_log_one_add_sub_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
  have hx_lo : -(1 / 2 : ℝ) ≤ x := neg_le_of_abs_le hx; have hpos0 : 0 < 1 + x := by linarith
  have h1 : Real.log (1 + x) ≤ x := by linarith [Real.log_le_sub_one_of_pos hpos0]
  have h2 : x - 2 * x ^ 2 ≤ Real.log (1 + x) := by
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos0); rw [Real.log_inv] at hinv
    have hfrac : (1 + x)⁻¹ - 1 + x = x ^ 2 / (1 + x) := by field_simp [hpos0.ne']; ring
    have hdiv : x ^ 2 / (1 + x) ≤ 2 * x ^ 2 := by rw [div_le_iff₀ hpos0]; nlinarith [sq_nonneg x]
    linarith
  rw [abs_le]; exact ⟨by linarith, by linarith [sq_nonneg x]⟩

private lemma frobNorm_cfc_log_one_add_sub_le {K : Matrix n n ℝ} (hK : K.IsHermitian)
    (hnorm : frobNorm K ≤ 1 / 2) : frobNorm (cfc Real.log (1 + K) - K) ≤ 2 * frobNormSq K := by
  have hK_sq : frobNormSq K = ∑ i, hK.eigenvalues i ^ 2 := by
    conv_lhs => rw [(cfc_id' ℝ K hK.isSelfAdjoint).symm]
    simpa using frobNormSq_isHermitian_cfc_real hK id
  have heig_le : ∀ i : n, |hK.eigenvalues i| ≤ 1 / 2 := fun i ↦ by
    have hsq : hK.eigenvalues i ^ 2 ≤ frobNormSq K :=
      hK_sq ▸ Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have habs : |hK.eigenvalues i| ≤ frobNorm K := by
      rw [frobNorm_def, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
    exact habs.trans hnorm
  have h1K : (1 : Matrix n n ℝ) + K = cfc (fun x : ℝ ↦ 1 + x) K := by
    rw [cfc_const_add (R := ℝ) (1 : ℝ) (fun x : ℝ ↦ x) K, cfc_id' ℝ K hK.isSelfAdjoint,
      Algebra.algebraMap_eq_smul_one, one_smul]
  have hlog_eq : cfc Real.log (1 + K) - K = cfc (fun x : ℝ ↦ Real.log (1 + x) - x) K := by
    have hfin := K.finite_real_spectrum
    rw [h1K, ← cfc_comp' Real.log (fun x : ℝ ↦ 1 + x) K
        ((hfin.image _).continuousOn _) (hfin.continuousOn _) hK.isSelfAdjoint]
    conv_lhs => rhs; rw [← cfc_id' ℝ K hK.isSelfAdjoint]
    exact (cfc_sub _ _ K (hfin.continuousOn _) (hfin.continuousOn _)).symm
  rw [frobNorm_def, hlog_eq, frobNormSq_isHermitian_cfc_real hK]
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg zero_le_two (frobNormSq_nonneg K), ?_⟩
  have hbound : ∑ i, (Real.log (1 + hK.eigenvalues i) - hK.eigenvalues i) ^ 2 ≤
      4 * frobNormSq K * ∑ i, hK.eigenvalues i ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := abs_log_one_add_sub_le (heig_le i)
    have hsq1 : (Real.log (1 + hK.eigenvalues i) - hK.eigenvalues i) ^ 2 ≤
        (2 * hK.eigenvalues i ^ 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hi 2
    have hsq2 : hK.eigenvalues i ^ 2 ≤ frobNormSq K :=
      hK_sq ▸ Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    nlinarith [sq_nonneg (hK.eigenvalues i)]
  rw [← hK_sq] at hbound; nlinarith

private lemma frobNorm_sub_le_dist_expSymm_fin {m : ℕ} {X Y : Matrix (Fin m) (Fin m) ℝ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    frobNorm (X - Y) ≤ dist (expSymm X hX) (expSymm Y hY) := by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℝ (Matrix (Fin m) (Fin m) ℝ) := Matrix.l2OpNormedAlgebraReal
  let A := NormedSpace.exp (-X); let B := NormedSpace.exp Y
  have hA : A.PosDef := hX.neg.posDef_exp; have hB : B.PosDef := hY.posDef_exp
  have hA_rpow : ∀ r : ℝ, A ^ r = NormedSpace.exp (-(r • X)) := fun r ↦ by
    rw [hA.rpow_eq_exp_smul_cfc_log r, hX.neg.cfc_log_exp, smul_neg]
  have hB_rpow : ∀ r : ℝ, B ^ r = NormedSpace.exp (r • Y) := fun r ↦ by
    rw [hB.rpow_eq_exp_smul_cfc_log r, hY.cfc_log_exp]
  have hexpX_neg_half : (NormedSpace.exp X) ^ (-(1 / 2 : ℝ)) = A ^ ((1 : ℝ) / 2) := by
    rw [hX.posDef_exp.rpow_eq_exp_smul_cfc_log, hX.cfc_log_exp, hA_rpow, neg_smul]
  have hdist_eq : dist (expSymm X hX) (expSymm Y hY) =
      frobNorm (cfc Real.log (A ^ ((1 : ℝ) / 2) * B * A ^ ((1 : ℝ) / 2))) := by
    rw [dist_def, coe_expSymm, coe_expSymm, hexpX_neg_half]
  let N : ℝ → Matrix (Fin m) (Fin m) ℝ := fun s ↦
    NormedSpace.exp (-((s / 2) • X)) * NormedSpace.exp (s • Y) * NormedSpace.exp (-((s / 2) • X))
  have hN_eq : ∀ s : ℝ, N s = A ^ (s / 2) * B ^ s * A ^ (s / 2) := fun s ↦ by rw [hA_rpow, hB_rpow]
  have hN_step : ∀ s ∈ Ioo (0 : ℝ) 1,
      frobNorm (s⁻¹ • cfc Real.log (N s)) ≤ dist (expSymm X hX) (expSymm Y hY) := fun s hs ↦ by
    have hNs : (N s).PosDef :=
      hN_eq s ▸ posDef_herm_conj_real (hB.rpow_posDef s) (hA.rpow_posDef (s / 2))
    have hlog_rpow : cfc Real.log ((N s) ^ (1 / s)) = s⁻¹ • cfc Real.log (N s) := by
      rw [hNs.rpow_eq_exp_smul_cfc_log, one_div,
        (isHermitian_smul_real (isHermitian_iff_isSelfAdjoint.mpr
          (cfc_predicate Real.log (N s))) s⁻¹).cfc_log_exp]
    rw [hdist_eq, ← hlog_rpow, hN_eq]
    exact frobNorm_cfc_log_le_of_isLogMajorizedBy
      ((posDef_herm_conj_real (hB.rpow_posDef s) (hA.rpow_posDef (s / 2))).rpow_posDef (1 / s))
      (posDef_herm_conj_real hB (hA.rpow_posDef ((1 : ℝ) / 2)))
      (isLogMajorizedBy_rpow_conj_fin hA hB hs)
  have hderiv_half : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (-((s / 2) • X)))
      (-((1 / 2 : ℝ) • X)) 0 := by
    have h1 := hasDerivAt_exp_smul_const (-((1 / 2 : ℝ) • X)) (0 : ℝ)
    rw [zero_smul, NormedSpace.exp_zero, one_mul] at h1
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    dsimp only; rw [smul_neg, smul_smul, show s * (1 / 2 : ℝ) = s / 2 by ring]
  have hderiv_Y : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • Y)) Y 0 := by
    simpa [zero_smul, NormedSpace.exp_zero] using hasDerivAt_exp_smul_const Y (0 : ℝ)
  have hderiv_N : HasDerivAt N (Y - X) 0 := by
    convert (hderiv_half.mul hderiv_Y).mul hderiv_half using 1
    simp only [Pi.mul_apply, zero_div, zero_smul, neg_zero, NormedSpace.exp_zero, Matrix.mul_one,
      Matrix.one_mul]; ext i j; simp [smul_eq_mul]; ring
  have hN0 : N 0 = 1 := by simp [N, NormedSpace.exp_zero]
  let K : ℝ → Matrix (Fin m) (Fin m) ℝ := fun s ↦ N s - 1
  have hK_herm : ∀ s : ℝ, (K s).IsHermitian := fun s ↦
    (hN_eq s ▸ posDef_herm_conj_real (hB.rpow_posDef s) (hA.rpow_posDef (s / 2))).isHermitian.sub
      isHermitian_one
  have hslope : Tendsto (fun s : ℝ ↦ s⁻¹ • K s) (𝓝[>] 0) (𝓝 (Y - X)) := by
    simpa only [zero_add, hN0] using (hasDerivAt_iff_tendsto_slope_zero.mp hderiv_N).mono_left
      (nhdsWithin_mono 0 fun s (hs : s ∈ Ioi (0 : ℝ)) ↦ ne_of_gt hs)
  have hcont_frob : Continuous (frobNorm : Matrix (Fin m) (Fin m) ℝ → ℝ) :=
    Real.continuous_sqrt.comp (by
      change Continuous fun M : Matrix (Fin m) (Fin m) ℝ ↦ ∑ i, ∑ j, M i j ^ 2; fun_prop)
  have hN_cont : Tendsto N (𝓝[>] 0) (𝓝 1) :=
    hN0 ▸ hderiv_N.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hK_tendsto : Tendsto K (𝓝[>] 0) (𝓝 0) := by
    simpa only [K, sub_self] using
      hN_cont.sub (tendsto_const_nhds (x := (1 : Matrix (Fin m) (Fin m) ℝ)))
  have hfrob_K_zero : Tendsto (fun s : ℝ ↦ frobNorm (K s)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, frobNorm_zero] using
      hcont_frob.continuousAt.tendsto.comp hK_tendsto
  have hrem_frob : Tendsto (fun s : ℝ ↦ frobNorm (s⁻¹ • (cfc Real.log (N s) - K s)))
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ frobNorm_nonneg _) ?_
      (g := fun s : ℝ ↦ 2 * frobNorm (s⁻¹ • K s) * frobNorm (K s)) ?_
    · filter_upwards [self_mem_nhdsWithin,
        hfrob_K_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
        s (hs : 0 < s) hKs
      have h1K : 1 + K s = N s := by simp [K]
      rw [frobNorm_smul_real, abs_of_pos (inv_pos.mpr hs), ← h1K]
      calc s⁻¹ * frobNorm (cfc Real.log (1 + K s) - K s)
          ≤ s⁻¹ * (2 * frobNormSq (K s)) :=
            mul_le_mul_of_nonneg_left (frobNorm_cfc_log_one_add_sub_le (hK_herm s) hKs)
              (inv_nonneg.mpr hs.le)
        _ = 2 * frobNorm (s⁻¹ • K s) * frobNorm (K s) := by
            rw [frobNorm_smul_real, abs_of_pos (inv_pos.mpr hs), ← frobNorm_sq]; ring
    · simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul
        (hcont_frob.continuousAt.tendsto.comp hslope)).mul hfrob_K_zero
  have hrem_mat : Tendsto (fun s : ℝ ↦ s⁻¹ • (cfc Real.log (N s) - K s)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
      squeeze_zero_norm (fun s ↦ by
        rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, frobNorm_def]
        refine Real.sqrt_le_sqrt ?_; rw [frobNormSq_def]
        exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (Finset.mem_univ i))) hrem_frob
  have hlog_tendsto : Tendsto (fun s : ℝ ↦ s⁻¹ • cfc Real.log (N s)) (𝓝[>] 0) (𝓝 (Y - X)) := by
    have hadd := hslope.add hrem_mat; rw [add_zero] at hadd
    exact hadd.congr fun s ↦ by simp [smul_sub]
  have hfrob_tendsto : Tendsto (fun s : ℝ ↦ frobNorm (s⁻¹ • cfc Real.log (N s)))
      (𝓝[>] 0) (𝓝 (frobNorm (X - Y))) := by
    rw [show frobNorm (X - Y) = frobNorm (Y - X) by rw [← neg_sub Y X, frobNorm_neg]]
    exact hcont_frob.continuousAt.tendsto.comp hlog_tendsto
  exact le_of_tendsto hfrob_tendsto
    (Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun s hs ↦ hN_step s hs)

private lemma submatrix_equiv_exp {m' : Type*} [Fintype m'] [DecidableEq m'] (e : m' ≃ n)
    (X : Matrix n n ℝ) : (NormedSpace.exp X).submatrix e e = NormedSpace.exp (X.submatrix e e) := by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℝ (Matrix m' m' ℝ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix n n ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
  let f : Matrix n n ℝ ≃ₐ[ℝ] Matrix m' m' ℝ := Matrix.reindexAlgEquiv ℝ ℝ e.symm
  simpa [f, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply] using
    NormedSpace.map_exp f.toRingHom f.toLinearEquiv.toContinuousLinearEquiv.continuous X

private lemma submatrix_equiv_posDefDist {m' : Type*} [Fintype m'] [DecidableEq m'] (e : m' ≃ n)
    (P Q : PosDefMatrix n) :
    dist (⟨(P : Matrix n n ℝ).submatrix e e, P.prop.submatrix e.injective⟩ : PosDefMatrix m')
      ⟨(Q : Matrix n n ℝ).submatrix e e, Q.prop.submatrix e.injective⟩ = dist P Q := by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℝ (Matrix m' m' ℝ) := Matrix.l2OpNormedAlgebraReal
  have hsub_cfc : ∀ (M : Matrix n n ℝ) (hM : M.IsHermitian) (f : ℝ → ℝ),
      (cfc f M).submatrix e e = cfc f (M.submatrix e e) := fun M hM f ↦ by
    let Pmat : Matrix m' n ℝ := Matrix.of fun i j ↦ if e i = j then 1 else 0
    have hPMP : ∀ Z : Matrix n n ℝ, Z.submatrix e e = Pmat * Z * Pmatᴴ := fun Z ↦ by
      ext i j; simp only [submatrix_apply, Matrix.mul_apply, conjTranspose_apply, star_trivial,
        Pmat, Matrix.of_apply]; rw [Finset.sum_eq_single (e j)]
      · rw [Finset.sum_eq_single (e i)]
        · simp
        · exact fun _ _ ha ↦ by simp [ha.symm]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      · exact fun _ _ hb ↦ by simp [hb.symm]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    have hPP' : Pmatᴴ * Pmat = 1 := by
      ext i j; simp only [Matrix.mul_apply, conjTranspose_apply, star_trivial, Pmat,
        Matrix.of_apply]; rw [Finset.sum_eq_single (e.symm i)]
      · by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
      · exact fun a _ ha ↦ by simp [show e a ≠ i from fun h ↦ ha (e.symm_apply_eq.mpr h.symm).symm]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    have hPP : Pmat * Pmatᴴ = 1 := by
      simpa only [Matrix.mul_one, submatrix_one_equiv] using (hPMP 1).symm
    have hcfc := (hM.submatrix e).cfc_mul_eq_mul_cfc hM
      (by rw [hPMP M, Matrix.mul_assoc, Matrix.mul_assoc, hPP', Matrix.mul_one]) f
    rw [hPMP (cfc f M), ← hcfc, Matrix.mul_assoc, hPP, Matrix.mul_one]
  have hsub_rpow : ∀ (M : Matrix n n ℝ) (hM : M.PosDef) (r : ℝ),
      (M ^ r).submatrix e e = (M.submatrix e e) ^ r := fun M hM r ↦ by
    rw [CFC.rpow_eq_cfc_real hM.posSemidef.nonneg,
      CFC.rpow_eq_cfc_real (hM.submatrix e.injective).posSemidef.nonneg, hsub_cfc M hM.isHermitian]
  have hsub_frob : ∀ M : Matrix n n ℝ, frobNorm (M.submatrix e e) = frobNorm M := fun M ↦ by
    rw [frobNorm_def, frobNorm_def, frobNormSq_def, frobNormSq_def]; congr 1; rw [← e.sum_comp]
    exact Finset.sum_congr rfl fun i _ ↦ e.sum_comp fun j ↦ M (e i) j ^ 2
  have hmid : (((P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * (Q : Matrix n n ℝ) *
      (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)))).IsHermitian :=
    (posDef_herm_conj_real Q.prop (P.prop.rpow_posDef (-(1 / 2 : ℝ)))).isHermitian
  rw [dist_def, dist_def, coe_mk, coe_mk, ← hsub_rpow _ P.prop,
    ← submatrix_mul _ _ e e e e.bijective, ← submatrix_mul _ _ e e e e.bijective,
    ← hsub_cfc _ hmid Real.log, hsub_frob]

/-- **Exponential Metric Increasing (EMI) inequality** (Bhatia 2007, Theorem 6.1.4): for any real
symmetric matrices `X, Y : Matrix n n ℝ`,
`frobNorm (X - Y) ≤ dist (expSymm X hX) (expSymm Y hY)`. -/
theorem frobNorm_sub_le_dist_expSymm {X Y : Matrix n n ℝ} (hX : X.IsHermitian)
    (hY : Y.IsHermitian) : frobNorm (X - Y) ≤ dist (expSymm X hX) (expSymm Y hY) := by
  let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  have hXe := hX.submatrix e; have hYe := hY.submatrix e
  have hfrob : frobNorm (X - Y) = frobNorm (X.submatrix e e - Y.submatrix e e) := by
    rw [frobNorm_def, frobNorm_def, frobNormSq_def, frobNormSq_def]; congr 1; rw [← e.sum_comp]
    exact Finset.sum_congr rfl fun i _ ↦ (e.sum_comp fun j ↦ (X (e i) j - Y (e i) j) ^ 2).symm
  have h1 : expSymm (X.submatrix e e) hXe =
      ⟨(expSymm X hX : Matrix n n ℝ).submatrix e e, (expSymm X hX).prop.submatrix e.injective⟩ :=
    PosDefMatrix.ext (submatrix_equiv_exp e X).symm
  have h2 : expSymm (Y.submatrix e e) hYe =
      ⟨(expSymm Y hY : Matrix n n ℝ).submatrix e e, (expSymm Y hY).prop.submatrix e.injective⟩ :=
    PosDefMatrix.ext (submatrix_equiv_exp e Y).symm
  rw [hfrob, ← submatrix_equiv_posDefDist e (expSymm X hX) (expSymm Y hY), ← h1, ← h2]
  exact frobNorm_sub_le_dist_expSymm_fin hXe hYe

/-- **Logarithmic non-expansiveness** (equivalent form of EMI): `logSymm` is `1`-Lipschitz from the
affine-invariant metric on `PosDefMatrix n` into the Frobenius metric. -/
theorem frobNorm_logSymm_sub_le_dist (P Q : PosDefMatrix n) :
    frobNorm (logSymm P - logSymm Q) ≤ dist P Q := by
  conv_rhs => rw [← expSymm_logSymm P, ← expSymm_logSymm Q]
  exact frobNorm_sub_le_dist_expSymm (logSymm_isHermitian P) (logSymm_isHermitian Q)

/-! ### 3. Geodesic Segments and Global `CAT(0)` Structure -/

private lemma congr_invSqrt_geodesic (P Q : PosDefMatrix n) (t : ℝ) :
    congr (P.invSqrt : Matrix n n ℝ) P.invSqrt.prop.isUnit (geodesic P Q t) =
      expSymm (t • cfc Real.log ((P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * (Q : Matrix n n ℝ) *
        (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))))
        (isHermitian_smul_real
          (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log _)) t) := by
  ext : 1
  have hPt : ((P.invSqrt : Matrix n n ℝ))ᵀ = (P.invSqrt : Matrix n n ℝ) := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact P.invSqrt.prop.isHermitian.eq
  rw [coe_congr, hPt, coe_geodesic, coe_expSymm, ← coe_sqrt P]
  set E := NormedSpace.exp (t • cfc Real.log ((P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) *
    (Q : Matrix n n ℝ) * (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))))
  calc (P.invSqrt : Matrix n n ℝ) * ((P.sqrt : Matrix n n ℝ) * E * (P.sqrt : Matrix n n ℝ)) *
        (P.invSqrt : Matrix n n ℝ)
      = ((P.invSqrt : Matrix n n ℝ) * (P.sqrt : Matrix n n ℝ)) * E *
          ((P.sqrt : Matrix n n ℝ) * (P.invSqrt : Matrix n n ℝ)) := by simp only [Matrix.mul_assoc]
    _ = E := by rw [invSqrt_mul_sqrt, sqrt_mul_invSqrt, Matrix.one_mul, Matrix.mul_one]

private lemma dist_expSymm_smul (H : Matrix n n ℝ) (hH : H.IsHermitian) (s t : ℝ) :
    dist (expSymm (s • H) (isHermitian_smul_real hH s))
      (expSymm (t • H) (isHermitian_smul_real hH t)) = |t - s| * frobNorm H := by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
  rw [dist_def, coe_expSymm, coe_expSymm,
    (isHermitian_smul_real hH s).posDef_exp.rpow_eq_exp_smul_cfc_log,
    (isHermitian_smul_real hH s).cfc_log_exp, smul_smul]
  have hcomm1 : Commute ((-(1 / 2 : ℝ) * s) • H) (t • H) :=
    (Commute.refl H).smul_left _ |>.smul_right _
  have hcomm2 : Commute (((-(1 / 2 : ℝ) * s) • H + t • H)) ((-(1 / 2 : ℝ) * s) • H) := by
    rw [← add_smul]; exact (Commute.refl H).smul_left _ |>.smul_right _
  rw [← Matrix.exp_add_of_commute _ _ hcomm1, ← Matrix.exp_add_of_commute _ _ hcomm2,
    ← add_smul, ← add_smul, show -(1 / 2 : ℝ) * s + t + -(1 / 2 : ℝ) * s = t - s by ring,
    (isHermitian_smul_real hH (t - s)).cfc_log_exp, frobNorm_smul_real]

/-- Exact affine arclength formula along `geodesic P Q` for all real parameters `s, t : ℝ`. -/
theorem dist_geodesic_eq_abs_sub_mul (P Q : PosDefMatrix n) (s t : ℝ) :
    dist (geodesic P Q s) (geodesic P Q t) = |t - s| * dist P Q := by
  have hH : (cfc Real.log ((P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * (Q : Matrix n n ℝ) *
      (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)))).IsHermitian :=
    isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log _)
  rw [← dist_congr (P.invSqrt : Matrix n n ℝ) P.invSqrt.prop.isUnit (geodesic P Q s)
      (geodesic P Q t),
    congr_invSqrt_geodesic P Q s, congr_invSqrt_geodesic P Q t, dist_expSymm_smul _ hH, dist_def]

/-- For every `P, Q : PosDefMatrix n`, `geodesic P Q` is a constant-speed geodesic segment. -/
theorem geodesic_isGeodesicSegment (P Q : PosDefMatrix n) :
    TauCeti.IsGeodesicSegment (geodesic P Q) P Q where
  source := geodesic_zero P Q
  target := geodesic_one P Q
  dist_eq _ _ _ _ := by rw [dist_geodesic_eq_abs_sub_mul, abs_sub_comm]

omit [DecidableEq n] in
private lemma frobNormSq_sub_add_frobNormSq_add (A B : Matrix n n ℝ) :
    frobNormSq (A - B) + frobNormSq (A + B) = 2 * frobNormSq A + 2 * frobNormSq B := by
  simp only [frobNormSq_def, ← Finset.sum_add_distrib, Finset.mul_sum, Matrix.sub_apply,
    Matrix.add_apply]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma midpoint_mul_inv_mul_midpoint (P Q : PosDefMatrix n) :
    (geodesic P Q (1 / 2) : Matrix n n ℝ) * (P : Matrix n n ℝ)⁻¹ *
      (geodesic P Q (1 / 2) : Matrix n n ℝ) = (Q : Matrix n n ℝ) := by
  open scoped Matrix.Norms.L2Operator in
  let H := cfc Real.log ((P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * (Q : Matrix n n ℝ) *
    (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)))
  have hPinv : (P : Matrix n n ℝ)⁻¹ = (P.invSqrt : Matrix n n ℝ) * (P.invSqrt : Matrix n n ℝ) :=
    Matrix.inv_eq_right_inv (by
      conv_lhs => lhs; rw [(sqrt_mul_sqrt P).symm]
      calc ((P.sqrt : Matrix n n ℝ) * (P.sqrt : Matrix n n ℝ)) *
            ((P.invSqrt : Matrix n n ℝ) * (P.invSqrt : Matrix n n ℝ))
          = (P.sqrt : Matrix n n ℝ) * ((P.sqrt : Matrix n n ℝ) * (P.invSqrt : Matrix n n ℝ)) *
              (P.invSqrt : Matrix n n ℝ) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [sqrt_mul_invSqrt, Matrix.mul_one, sqrt_mul_invSqrt])
  have hexp_sq : NormedSpace.exp ((1 / 2 : ℝ) • H) * NormedSpace.exp ((1 / 2 : ℝ) • H) =
      (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * (Q : Matrix n n ℝ) *
        (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul, add_halves, one_smul]
    exact (posDef_herm_conj_real Q.prop (P.prop.rpow_posDef (-(1 / 2 : ℝ)))).exp_cfc_log
  rw [coe_geodesic, hPinv, ← coe_sqrt P]
  calc ((P.sqrt : Matrix n n ℝ) * NormedSpace.exp ((1 / 2 : ℝ) • H) * (P.sqrt : Matrix n n ℝ)) *
        ((P.invSqrt : Matrix n n ℝ) * (P.invSqrt : Matrix n n ℝ)) *
        ((P.sqrt : Matrix n n ℝ) * NormedSpace.exp ((1 / 2 : ℝ) • H) * (P.sqrt : Matrix n n ℝ))
      = (P.sqrt : Matrix n n ℝ) * NormedSpace.exp ((1 / 2 : ℝ) • H) *
          ((P.sqrt : Matrix n n ℝ) * (P.invSqrt : Matrix n n ℝ)) *
          ((P.invSqrt : Matrix n n ℝ) * (P.sqrt : Matrix n n ℝ)) *
          NormedSpace.exp ((1 / 2 : ℝ) • H) * (P.sqrt : Matrix n n ℝ) := by simp only [mul_assoc]
    _ = (Q : Matrix n n ℝ) := by
            rw [sqrt_mul_invSqrt, invSqrt_mul_sqrt]; simp only [Matrix.mul_one, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (NormedSpace.exp _), hexp_sq, ← Matrix.mul_assoc, coe_sqrt]
            simpa using rpow_conj_cancel_real P.prop (1 / 2 : ℝ) (Q : Matrix n n ℝ)

/-- **Bruhat--Tits midpoint semiparallelogram inequality** (Bhatia 2007, Theorem 6.1.6). -/
theorem dist_geodesic_half_sq_le (P Q Z : PosDefMatrix n) :
    dist Z (geodesic P Q (1 / 2)) ^ 2 ≤
      (1 / 2 : ℝ) * dist Z P ^ 2 + (1 / 2 : ℝ) * dist Z Q ^ 2 - (1 / 4 : ℝ) * dist P Q ^ 2 := by
  let M := geodesic P Q (1 / 2); let A : Matrix n n ℝ := M.invSqrt
  have hA : IsUnit A := M.invSqrt.prop.isUnit
  have hAt : Aᵀ = A := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact M.invSqrt.prop.isHermitian.eq
  let P' := congr A hA P; let Q' := congr A hA Q; let Z' := congr A hA Z
  have hQ'_inv : Q' = P'⁻¹ := by
    ext : 1; rw [coe_inv]; refine (Matrix.inv_eq_right_inv ?_).symm
    have hMA : (M : Matrix n n ℝ) * A = (M.sqrt : Matrix n n ℝ) := by
      conv_lhs => lhs; rw [(sqrt_mul_sqrt M).symm]
      rw [Matrix.mul_assoc, sqrt_mul_invSqrt, Matrix.mul_one]
    have hAM : A * (M : Matrix n n ℝ) = (M.sqrt : Matrix n n ℝ) := by
      conv_lhs => rhs; rw [(sqrt_mul_sqrt M).symm]
      rw [← Matrix.mul_assoc, invSqrt_mul_sqrt, Matrix.one_mul]
    have hQ'eq : (Q' : Matrix n n ℝ) =
        (M.sqrt : Matrix n n ℝ) * (P : Matrix n n ℝ)⁻¹ * (M.sqrt : Matrix n n ℝ) := by
      change Aᵀ * (Q : Matrix n n ℝ) * A = _; rw [hAt, ← midpoint_mul_inv_mul_midpoint P Q]
      calc A * ((M : Matrix n n ℝ) * (P : Matrix n n ℝ)⁻¹ * (M : Matrix n n ℝ)) * A
          = (A * (M : Matrix n n ℝ)) * (P : Matrix n n ℝ)⁻¹ * ((M : Matrix n n ℝ) * A) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hAM, hMA]
    rw [coe_congr, hAt, hQ'eq]
    calc (A * (P : Matrix n n ℝ) * A) *
          ((M.sqrt : Matrix n n ℝ) * (P : Matrix n n ℝ)⁻¹ * (M.sqrt : Matrix n n ℝ))
        = A * (P : Matrix n n ℝ) * (A * (M.sqrt : Matrix n n ℝ)) *
            (P : Matrix n n ℝ)⁻¹ * (M.sqrt : Matrix n n ℝ) := by simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [invSqrt_mul_sqrt, Matrix.mul_one, Matrix.mul_assoc _ (P : Matrix n n ℝ),
              Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp P.prop.isUnit),
              Matrix.mul_one, invSqrt_mul_sqrt]
  let X := logSymm P'; have hX : X.IsHermitian := logSymm_isHermitian P'
  let Y := logSymm Z'; have hY : Y.IsHermitian := logSymm_isHermitian Z'
  have hP'_exp : P' = expSymm X hX := (expSymm_logSymm P').symm
  have hQ'_exp : Q' = expSymm (-X) hX.neg := by rw [hQ'_inv, hP'_exp, expSymm_neg]
  have hZ'_exp : Z' = expSymm Y hY := (expSymm_logSymm Z').symm
  have hZM : dist Z M ^ 2 = frobNormSq Y := by
    rw [← dist_congr A hA Z M, congr_invSqrt_self M, dist_one_right_eq_frobNorm, ← logSymm_def,
      frobNorm_sq]
  have hPQ : dist P Q ^ 2 = 4 * frobNormSq X := by
    rw [← dist_congr A hA P Q, show congr A hA P = P' from rfl, show congr A hA Q = Q' from rfl,
      hP'_exp, hQ'_exp]
    have hd := dist_expSymm_smul X hX 1 (-1); simp only [one_smul, neg_one_smul] at hd
    rw [hd, show |(-1 : ℝ) - 1| = 2 by norm_num, mul_pow, frobNorm_sq]; ring
  have hZP : frobNormSq (Y - X) ≤ dist Z P ^ 2 := by
    rw [← dist_congr A hA Z P, show congr A hA Z = Z' from rfl, show congr A hA P = P' from rfl,
      hZ'_exp, hP'_exp, ← frobNorm_sq]
    exact pow_le_pow_left₀ (frobNorm_nonneg _) (frobNorm_sub_le_dist_expSymm hY hX) 2
  have hZQ : frobNormSq (Y + X) ≤ dist Z Q ^ 2 := by
    rw [← dist_congr A hA Z Q, show congr A hA Z = Z' from rfl, show congr A hA Q = Q' from rfl,
      hZ'_exp, hQ'_exp, ← sub_neg_eq_add Y X, ← frobNorm_sq]
    exact pow_le_pow_left₀ (frobNorm_nonneg _) (frobNorm_sub_le_dist_expSymm hY hX.neg) 2
  linarith [frobNormSq_sub_add_frobNormSq_add Y X]

/-- On `[0, 1]`, `TauCeti.catZeroGeodesic` agrees with `geodesic P Q`. -/
theorem catZeroGeodesic_eq_geodesic (P Q : PosDefMatrix n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    TauCeti.catZeroGeodesic P Q t = geodesic P Q t :=
  ((geodesic_isGeodesicSegment P Q).eq_catZeroGeodesic ht).symm

/-- Quadratic `CAT(0)` comparison inequality along `geodesic P Q` for every `t ∈ [0, 1]`. -/
theorem dist_geodesic_sq_le (P Q Z : PosDefMatrix n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist Z (geodesic P Q t) ^ 2 ≤
      (1 - t) * dist Z P ^ 2 + t * dist Z Q ^ 2 - t * (1 - t) * dist P Q ^ 2 :=
  (geodesic_isGeodesicSegment P Q).dist_sq_le Z ht

/-! ### 4. Geodesic Convexity of Trace Functionals and Determinant Linearity -/

/-- Matrix inversion commutes with `geodesic` on `PosDefMatrix n`. -/
@[simp] theorem inv_geodesic (P Q : PosDefMatrix n) (t : ℝ) :
    (geodesic P Q t)⁻¹ = geodesic P⁻¹ Q⁻¹ t := by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
  ext : 1; rw [coe_inv, coe_geodesic, coe_geodesic, coe_inv, coe_inv]
  let M : Matrix n n ℝ :=
    (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * (Q : Matrix n n ℝ) * (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))
  have hM : M.PosDef := posDef_herm_conj_real Q.prop (P.prop.rpow_posDef (-(1 / 2 : ℝ)))
  have hPinv_rpow : ∀ r : ℝ, ((P : Matrix n n ℝ)⁻¹) ^ r = (P : Matrix n n ℝ) ^ (-r) := fun r ↦ by
    let u := P.prop.isUnit.unit; have huinv : ((↑u⁻¹ : Matrix n n ℝ)) = (P : Matrix n n ℝ)⁻¹ :=
      coe_units_inv u
    rw [← huinv, ← CFC.rpow_neg u r P.prop.posSemidef.nonneg]; simp [u]
  rw [hPinv_rpow (1 / 2 : ℝ), hPinv_rpow (-(1 / 2 : ℝ)), neg_neg]
  have hp1 : (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * (P : Matrix n n ℝ) ^ (1 / 2 : ℝ) = 1 :=
    CFC.rpow_neg_mul_rpow (1 / 2 : ℝ) P.prop.isStrictlyPositive
  have hp2 : (P : Matrix n n ℝ) ^ (1 / 2 : ℝ) * (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) = 1 :=
    CFC.rpow_mul_rpow_neg (1 / 2 : ℝ) P.prop.isStrictlyPositive
  have hMinv : (P : Matrix n n ℝ) ^ (1 / 2 : ℝ) * (Q : Matrix n n ℝ)⁻¹ *
      (P : Matrix n n ℝ) ^ (1 / 2 : ℝ) = M⁻¹ :=
    (Matrix.inv_eq_right_inv (by
      calc M * ((P : Matrix n n ℝ) ^ (1 / 2 : ℝ) * (Q : Matrix n n ℝ)⁻¹ *
            (P : Matrix n n ℝ) ^ (1 / 2 : ℝ))
          = (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * (Q : Matrix n n ℝ) *
              ((P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * (P : Matrix n n ℝ) ^ (1 / 2 : ℝ)) *
              (Q : Matrix n n ℝ)⁻¹ * (P : Matrix n n ℝ) ^ (1 / 2 : ℝ) := by simp only [M, mul_assoc]
        _ = 1 := by
            rw [hp1, Matrix.mul_one, Matrix.mul_assoc _ (Q : Matrix n n ℝ),
              Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp Q.prop.isUnit),
              Matrix.mul_one, hp1])).symm
  have hlog_inv : cfc Real.log M⁻¹ = -cfc Real.log M := by
    have hinv_rpow : M⁻¹ = M ^ (-1 : ℝ) := by
      rw [← hM.isUnit.unit_spec, CFC.rpow_neg_one_eq_inv hM.isUnit.unit, coe_units_inv]
    rw [hinv_rpow, hM.rpow_eq_exp_smul_cfc_log (-1 : ℝ), neg_one_smul]
    exact (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log M)).neg.cfc_log_exp
  rw [hMinv, hlog_inv, smul_neg, ← neg_smul]; refine Matrix.inv_eq_right_inv ?_
  have hexp : NormedSpace.exp (t • cfc Real.log M) *
      NormedSpace.exp ((-t) • cfc Real.log M) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl _).smul_left t |>.smul_right (-t)),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  calc ((P : Matrix n n ℝ) ^ (1 / 2 : ℝ) * NormedSpace.exp (t • cfc Real.log M) *
        (P : Matrix n n ℝ) ^ (1 / 2 : ℝ)) *
      ((P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * NormedSpace.exp ((-t) • cfc Real.log M) *
        (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)))
      = (P : Matrix n n ℝ) ^ (1 / 2 : ℝ) * NormedSpace.exp (t • cfc Real.log M) *
          ((P : Matrix n n ℝ) ^ (1 / 2 : ℝ) * (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))) *
          NormedSpace.exp ((-t) • cfc Real.log M) * (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [hp2, Matrix.mul_one, Matrix.mul_assoc ((P : Matrix n n ℝ) ^ (1 / 2 : ℝ)), hexp,
          Matrix.mul_one, hp2]

private lemma exp_smul_isHermitian_spectral {H : Matrix n n ℝ} (hH : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp (t • H) = (hH.eigenvectorUnitary : Matrix n n ℝ) *
      diagonal (fun i ↦ Real.exp (t * hH.eigenvalues i)) *
      (hH.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
  let U : Matrix n n ℝ := hH.eigenvectorUnitary
  have hUU' : U * Uᵀ = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU'U : Uᵀ * U = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  let u : (Matrix n n ℝ)ˣ := ⟨U, Uᵀ, hUU', hU'U⟩
  have hu_val : (u : Matrix n n ℝ) = U := rfl; have hu_inv : (↑u⁻¹ : Matrix n n ℝ) = Uᵀ := rfl
  have hspec : t • H =
      (u : Matrix n n ℝ) * diagonal (fun i ↦ t * hH.eigenvalues i) * (↑u⁻¹ : Matrix n n ℝ) := by
    have h0 := hH.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h0; conv_lhs => rw [h0]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul, hu_val, hu_inv]
    simp only [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, Function.comp_def,
      RCLike.ofReal_real_eq_id, id_eq, Pi.smul_def, smul_eq_mul]
  rw [hspec, Matrix.exp_units_conj, Matrix.exp_diagonal, Pi.exp_def, hu_val, hu_inv]
  simp only [U, ← Real.exp_eq_exp_ℝ]

/-- For any positive semidefinite `X`, `t ↦ (X * geodesic P Q t).trace` is convex on `ℝ`. -/
theorem convexOn_trace_mul_geodesic {X : Matrix n n ℝ} (hX : X.PosSemidef) (P Q : PosDefMatrix n) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ (X * (geodesic P Q t : Matrix n n ℝ)).trace) := by
  open scoped Matrix.Norms.L2Operator in
  let H := cfc Real.log ((P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * (Q : Matrix n n ℝ) *
    (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)))
  have hH : H.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log _)
  let U : Matrix n n ℝ := hH.eigenvectorUnitary; let Ph : Matrix n n ℝ :=
    (P : Matrix n n ℝ) ^ (1 / 2 : ℝ)
  have hPh_symm : Phᵀ = Ph := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (P.prop.rpow_posDef (1 / 2 : ℝ)).isHermitian.eq
  let W : Matrix n n ℝ := Uᵀ * (Ph * X * Ph) * U
  have hW_psd : W.PosSemidef := by
    have h1 : (Ph * X * Ph).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial, hPh_symm] using
        hX.mul_mul_conjTranspose_same Ph
    simpa only [W, conjTranspose_eq_transpose_of_trivial] using h1.conjTranspose_mul_mul_same U
  have hfn_eq : (fun t : ℝ ↦ (X * (geodesic P Q t : Matrix n n ℝ)).trace) =
      fun t : ℝ ↦ ∑ i : n, W i i * Real.exp (t * hH.eigenvalues i) := by
    funext t; rw [coe_geodesic, exp_smul_isHermitian_spectral hH t]
    set D := diagonal (fun i ↦ Real.exp (t * hH.eigenvalues i))
    have hcyc : (X * (Ph * (U * D * Uᵀ) * Ph)).trace = (W * D).trace := by
      calc (X * (Ph * (U * D * Uᵀ) * Ph)).trace
          = ((X * Ph * U * D) * (Uᵀ * Ph)).trace := by simp only [Matrix.mul_assoc]
        _ = ((Uᵀ * Ph) * (X * Ph * U * D)).trace := trace_mul_comm _ _
        _ = (W * D).trace := by simp only [W, Matrix.mul_assoc]
    rw [hcyc, trace]; exact Finset.sum_congr rfl fun i _ ↦ by simp [D, mul_diagonal]
  rw [hfn_eq]; refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hexp := convexOn_exp.2 (mem_univ (u * hH.eigenvalues i))
    (mem_univ (v * hH.eigenvalues i)) ha hb hab
  simp only [smul_eq_mul] at hexp; have hWi : 0 ≤ W i i := hW_psd.diag_nonneg
  rw [show (a * u + b * v) * hH.eigenvalues i =
    a * (u * hH.eigenvalues i) + b * (v * hH.eigenvalues i) by ring]; nlinarith

/-- For any positive semidefinite `X`, `t ↦ (X * (geodesic P Q t)⁻¹).trace` is convex on `ℝ`. -/
theorem convexOn_trace_mul_inv_geodesic {X : Matrix n n ℝ} (hX : X.PosSemidef)
    (P Q : PosDefMatrix n) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ (X * (geodesic P Q t : Matrix n n ℝ)⁻¹).trace) := by
  simpa only [← coe_inv, inv_geodesic] using convexOn_trace_mul_geodesic hX P⁻¹ Q⁻¹

/-- Along every geodesic `geodesic P Q`, `t ↦ Real.log (geodesic P Q t).det` is affine. -/
theorem log_det_geodesic_eq_affine (P Q : PosDefMatrix n) (t : ℝ) :
    Real.log (geodesic P Q t : Matrix n n ℝ).det =
      (1 - t) * Real.log (P : Matrix n n ℝ).det + t * Real.log (Q : Matrix n n ℝ).det := by
  let H := cfc Real.log ((P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * (Q : Matrix n n ℝ) *
    (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)))
  have hH : H.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log _)
  have hline : ∀ s : ℝ, Real.log (geodesic P Q s : Matrix n n ℝ).det =
      Real.log (P : Matrix n n ℝ).det + s * (∑ i : n, hH.eigenvalues i) := fun s ↦ by
    have hdet_exp : (NormedSpace.exp (s • H)).det = Real.exp (s * ∑ i : n, hH.eigenvalues i) := by
      rw [exp_smul_isHermitian_spectral hH s, det_mul, det_mul, mul_right_comm, ← det_mul,
        show (hH.eigenvectorUnitary : Matrix n n ℝ) * (hH.eigenvectorUnitary : Matrix n n ℝ)ᵀ = 1
          by simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
            Unitary.coe_mul_star_self hH.eigenvectorUnitary,
        det_one, one_mul, det_diagonal, ← Real.exp_sum, Finset.mul_sum]
    have hdet_P : ((P : Matrix n n ℝ) ^ (1 / 2 : ℝ)).det *
        ((P : Matrix n n ℝ) ^ (1 / 2 : ℝ)).det = (P : Matrix n n ℝ).det := by
      rw [← det_mul, ← coe_sqrt P, sqrt_mul_sqrt]
    rw [coe_geodesic, det_mul, det_mul, mul_right_comm, hdet_P, hdet_exp,
      Real.log_mul P.prop.det_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
  have h1 := hline 1; rw [geodesic_one, one_mul] at h1; rw [hline t, h1]; ring
end General
/-! ### 5. Non-Vacuity and Sharpness Witnesses on `PosDefMatrix (Fin 2)` -/
section Witnesses
private def witnessX : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(5 : ℝ), -5]

private def witnessY : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(-7 / 5 : ℝ), 24 / 5], ![24 / 5, 7 / 5]]

private lemma witnessX_isHermitian : witnessX.IsHermitian :=
  isHermitian_diagonal_of_self_adjoint _ (IsSelfAdjoint.all _)

private lemma witnessY_isHermitian : witnessY.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [witnessY]

private lemma strict_emi_fin_two_aux :
    witnessX * witnessY ≠ witnessY * witnessX ∧ frobNorm (witnessX - witnessY) <
      dist (expSymm witnessX witnessX_isHermitian) (expSymm witnessY witnessY_isHermitian) := by
  have hnoncomm : witnessX * witnessY ≠ witnessY * witnessX := fun h ↦ by
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h
    simp only [witnessX, witnessY, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.reduceEq, ↓reduceIte] at h01; norm_num at h01
  refine ⟨hnoncomm, lt_of_not_ge fun hle ↦ ?_⟩
  have hfrobSq : frobNormSq (witnessX - witnessY) = 128 := by
    rw [frobNormSq_def]; simp only [Fin.sum_univ_two, Matrix.sub_apply, witnessX, witnessY,
      diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.reduceEq, ↓reduceIte]; norm_num
  let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 / 5 : ℝ), -4 / 5], ![4 / 5, 3 / 5]]
  have hUU' : U * Uᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp only [U, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.reduceEq,
      ↓reduceIte] <;> norm_num
  have hU'U : Uᵀ * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp only [U, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.reduceEq,
      ↓reduceIte] <;> norm_num
  let u : (Matrix (Fin 2) (Fin 2) ℝ)ˣ := ⟨U, Uᵀ, hUU', hU'U⟩
  have hu_val : (u : Matrix (Fin 2) (Fin 2) ℝ) = U := rfl
  have hu_inv : (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) = Uᵀ := rfl
  have hY_conj : witnessY = (u : Matrix (Fin 2) (Fin 2) ℝ) * diagonal ![(5 : ℝ), -5] *
      (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hu_val, hu_inv]; ext i j; fin_cases i <;> fin_cases j <;>
      simp only [witnessY, U, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.transpose_apply, diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte] <;> norm_num
  have hexpY : NormedSpace.exp witnessY = U * diagonal ![Real.exp 5, Real.exp (-5)] * Uᵀ := by
    rw [hY_conj, Matrix.exp_units_conj, Matrix.exp_diagonal, Pi.exp_def, hu_val, hu_inv]
    congr 2; congr 1; ext i; fin_cases i <;> simp [Real.exp_eq_exp_ℝ]
  have hexpY11 : (NormedSpace.exp witnessY) 1 1 =
      (16 / 25 : ℝ) * Real.exp 5 + (9 / 25 : ℝ) * Real.exp (-5) := by
    rw [hexpY]; simp only [U, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.transpose_apply, diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.reduceEq, ↓reduceIte]; ring
  open scoped Matrix.Norms.L2Operator in
  set M : Matrix (Fin 2) (Fin 2) ℝ := (NormedSpace.exp witnessX) ^ (-(1 / 2 : ℝ)) *
    NormedSpace.exp witnessY * (NormedSpace.exp witnessX) ^ (-(1 / 2 : ℝ)) with hM_def
  have hM_pd : M.PosDef := posDef_herm_conj_real witnessY_isHermitian.posDef_exp
    (witnessX_isHermitian.posDef_exp.rpow_posDef (-(1 / 2 : ℝ)))
  have hexpX_neg_half : (NormedSpace.exp witnessX) ^ (-(1 / 2 : ℝ)) =
      diagonal ![Real.exp (-5 / 2), Real.exp (5 / 2)] := by
    rw [witnessX_isHermitian.posDef_exp.rpow_eq_exp_smul_cfc_log, witnessX_isHermitian.cfc_log_exp]
    have hsmul : (-(1 / 2 : ℝ)) • witnessX = diagonal ![-5 / 2, 5 / 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [witnessX] <;> ring
    rw [hsmul, Matrix.exp_diagonal, Pi.exp_def]; congr 1; ext i
    fin_cases i <;> simp [Real.exp_eq_exp_ℝ]
  have hM_det : M.det = 1 := by
    rw [hM_def, hexpX_neg_half, hexpY]; simp only [det_mul, det_diagonal, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hUdet : U.det * Uᵀ.det = 1 := by rw [← det_mul, hUU', det_one]
    calc Real.exp (-5 / 2) * Real.exp (5 / 2) *
          (U.det * (Real.exp 5 * Real.exp (-5)) * Uᵀ.det) * (Real.exp (-5 / 2) * Real.exp (5 / 2))
        = (Real.exp (-5 / 2 + 5 / 2)) * (Real.exp (5 + -5)) * (Real.exp (-5 / 2 + 5 / 2)) *
            (U.det * Uᵀ.det) := by simp only [Real.exp_add]; ring
      _ = 1 := by rw [hUdet]; norm_num
  have hM_tr : (16 / 25 : ℝ) * Real.exp 10 < M.trace := by
    have hM00 : 0 ≤ M 0 0 := hM_pd.posSemidef.diag_nonneg
    have hM11 : M 1 1 = Real.exp (5 / 2) * (NormedSpace.exp witnessY) 1 1 * Real.exp (5 / 2) := by
      rw [hM_def, hexpX_neg_half]; simp only [Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul,
        zero_add]
    have htr : M.trace = M 0 0 + M 1 1 := by rw [trace, Fin.sum_univ_two]; rfl
    have hexpand : Real.exp (5 / 2) *
        ((16 / 25 : ℝ) * Real.exp 5 + (9 / 25 : ℝ) * Real.exp (-5)) * Real.exp (5 / 2) =
        (16 / 25 : ℝ) * Real.exp 10 + (9 / 25 : ℝ) := by
      calc _ = (16 / 25 : ℝ) * (Real.exp (5 / 2) * Real.exp 5 * Real.exp (5 / 2)) +
               (9 / 25 : ℝ) * (Real.exp (5 / 2) * Real.exp (-5) * Real.exp (5 / 2)) := by ring
        _ = (16 / 25 : ℝ) * Real.exp 10 + (9 / 25 : ℝ) := by simp only [← Real.exp_add]; norm_num
    rw [htr, hM11, hexpY11, hexpand]; linarith
  let lam := hM_pd.isHermitian.eigenvalues; have hlam_pos : ∀ i, 0 < lam i := hM_pd.eigenvalues_pos
  have hlog_neg : Real.log (lam 1) = -Real.log (lam 0) := by
    have hd := hM_pd.isHermitian.det_eq_prod_eigenvalues
    simp only [hM_det, Fin.prod_univ_two, RCLike.ofReal_real_eq_id] at hd
    have hl := congrArg Real.log hd.symm; change Real.log (lam 0 * lam 1) = Real.log 1 at hl
    rw [Real.log_mul (hlam_pos 0).ne' (hlam_pos 1).ne', Real.log_one] at hl; linarith
  have hlog_le : |Real.log (lam 0)| ≤ 8 := by
    have hd_sq : dist (expSymm witnessX witnessX_isHermitian)
        (expSymm witnessY witnessY_isHermitian) ^ 2 ≤ 128 := by
      have hsq := pow_le_pow_left₀ dist_nonneg hle 2; rwa [frobNorm_sq, hfrobSq] at hsq
    rw [dist_def, coe_expSymm, coe_expSymm, ← hM_def, frobNorm_sq,
      frobNormSq_isHermitian_cfc_real hM_pd.isHermitian, Fin.sum_univ_two] at hd_sq
    change Real.log (lam 0) ^ 2 + Real.log (lam 1) ^ 2 ≤ 128 at hd_sq
    rw [hlog_neg, neg_sq] at hd_sq; rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num), sq_abs]; linarith
  have hlam0_le : lam 0 ≤ Real.exp 8 :=
    Real.exp_log (hlam_pos 0) ▸ Real.exp_le_exp.mpr ((le_abs_self _).trans hlog_le)
  have hlam1_le : lam 1 ≤ Real.exp 8 :=
    Real.exp_log (hlam_pos 1) ▸ hlog_neg ▸ Real.exp_le_exp.mpr ((neg_le_abs _).trans hlog_le)
  have htr_eq : M.trace = lam 0 + lam 1 := by
    simpa [lam, Fin.sum_univ_two] using hM_pd.isHermitian.trace_eq_sum_eigenvalues
  have hexp2 : 7 < Real.exp 2 := by
    have he1 : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hexp10 : 2 * Real.exp 8 < (16 / 25 : ℝ) * Real.exp 10 := by
    rw [show Real.exp 10 = Real.exp 2 * Real.exp 8 by rw [← Real.exp_add]; norm_num]
    nlinarith [Real.exp_pos 8]
  linarith

/-- Non-vacuity witness on `Fin 2`: non-commuting symmetric `X, Y` with strict EMI. -/
theorem exists_frobNorm_sub_lt_dist_expSymm_fin_two :
    ∃ (X Y : Matrix (Fin 2) (Fin 2) ℝ) (hX : X.IsHermitian) (hY : Y.IsHermitian),
      X * Y ≠ Y * X ∧ frobNorm (X - Y) < dist (expSymm X hX) (expSymm Y hY) :=
  ⟨witnessX, witnessY, witnessX_isHermitian, witnessY_isHermitian,
    strict_emi_fin_two_aux.1, strict_emi_fin_two_aux.2⟩

/-- Negative-curvature witness on `PosDefMatrix (Fin 2)` with strict Bruhat--Tits inequality. -/
theorem exists_dist_geodesic_half_sq_lt_fin_two :
    ∃ P Q Z : PosDefMatrix (Fin 2),
      dist Z (geodesic P Q (1 / 2)) ^ 2 <
        (1 / 2 : ℝ) * dist Z P ^ 2 + (1 / 2 : ℝ) * dist Z Q ^ 2 - (1 / 4 : ℝ) * dist P Q ^ 2 := by
  let P := expSymm witnessX witnessX_isHermitian
  let Q := expSymm (-witnessX) witnessX_isHermitian.neg
  let Z := expSymm witnessY witnessY_isHermitian; refine ⟨P, Q, Z, ?_⟩
  have hlt_emi : frobNorm (witnessY - witnessX) < dist Z P := by
    rw [← neg_sub witnessX witnessY, frobNorm_neg, dist_comm]; exact strict_emi_fin_two_aux.2
  have hZP_lt : frobNormSq (witnessY - witnessX) < dist Z P ^ 2 := by
    rw [← frobNorm_sq]; exact pow_lt_pow_left₀ hlt_emi (frobNorm_nonneg _) two_ne_zero
  have hZQ_le : frobNormSq (witnessY + witnessX) ≤ dist Z Q ^ 2 := by
    rw [← sub_neg_eq_add witnessY witnessX, ← frobNorm_sq]
    exact pow_le_pow_left₀ (frobNorm_nonneg _)
      (frobNorm_sub_le_dist_expSymm witnessY_isHermitian witnessX_isHermitian.neg) 2
  have hPQ_dist : dist P Q = 2 * frobNorm witnessX := by
    have hd := dist_expSymm_smul witnessX witnessX_isHermitian 1 (-1)
    simp only [one_smul, neg_one_smul] at hd
    rw [show P = expSymm witnessX witnessX_isHermitian from rfl,
      show Q = expSymm (-witnessX) witnessX_isHermitian.neg from rfl, hd]; norm_num
  have hmid_eq : geodesic P Q (1 / 2) = 1 := by
    have hd0 : dist (1 : PosDefMatrix (Fin 2)) (geodesic P Q (1 / 2)) ^ 2 ≤ 0 := by
      have h := dist_geodesic_half_sq_le P Q 1
      have h1P : dist (1 : PosDefMatrix (Fin 2)) P = frobNorm witnessX := by
        rw [dist_comm, dist_one_right_eq_frobNorm, ← logSymm_def, logSymm_expSymm]
      have h1Q : dist (1 : PosDefMatrix (Fin 2)) Q = frobNorm witnessX := by
        rw [dist_comm, dist_one_right_eq_frobNorm, ← logSymm_def, logSymm_expSymm, frobNorm_neg]
      rw [h1P, h1Q, hPQ_dist] at h; linarith
    exact (dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hd0 (sq_nonneg _)))).symm
  have hZ1 : dist Z 1 ^ 2 = frobNormSq witnessY := by
    rw [dist_one_right_eq_frobNorm, ← logSymm_def, logSymm_expSymm, frobNorm_sq]
  have hPQ : dist P Q ^ 2 = 4 * frobNormSq witnessX := by rw [hPQ_dist, mul_pow, frobNorm_sq]; ring
  rw [hmid_eq, hZ1, hPQ]; linarith [frobNormSq_sub_add_frobNormSq_add witnessY witnessX]

/-- Sharpness witness: for indefinite symmetric `X`, `t ↦ (X * geodesic P Q t).trace` can fail to
be convex on `ℝ`. -/
theorem exists_not_convexOn_trace_mul_geodesic_fin_two :
    ∃ (X : Matrix (Fin 2) (Fin 2) ℝ) (P Q : PosDefMatrix (Fin 2)),
      X.IsHermitian ∧ ¬ X.PosSemidef ∧ ¬ ConvexOn ℝ Set.univ
        (fun t : ℝ ↦ (X * (geodesic P Q t : Matrix (Fin 2) (Fin 2) ℝ)).trace) := by
  open scoped Matrix.Norms.L2Operator in
  let X : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, -1]
  have hX_herm : X.IsHermitian := isHermitian_diagonal_of_self_adjoint _ (IsSelfAdjoint.all _)
  have hX_npsd : ¬ X.PosSemidef := fun hpsd ↦ by
    have h : 0 ≤ X 1 1 := hpsd.diag_nonneg; simp [X] at h; linarith
  let H0 : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, 2]
  have hH0 : H0.IsHermitian := isHermitian_diagonal_of_self_adjoint _ (IsSelfAdjoint.all _)
  let P : PosDefMatrix (Fin 2) := 1; let Q : PosDefMatrix (Fin 2) := expSymm H0 hH0
  refine ⟨X, P, Q, hX_herm, hX_npsd, fun hconv ↦ ?_⟩
  have hgeo_tr : ∀ t : ℝ, (X * (geodesic P Q t : Matrix (Fin 2) (Fin 2) ℝ)).trace =
      1 - Real.exp (2 * t) := fun t ↦ by
    rw [coe_geodesic, show (P : Matrix (Fin 2) (Fin 2) ℝ) = 1 from rfl,
      (CFC.one_rpow : ((1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ (1 / 2 : ℝ) = 1),
      (CFC.one_rpow : ((1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ (-(1 / 2 : ℝ)) = 1),
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
      show (Q : Matrix (Fin 2) (Fin 2) ℝ) = NormedSpace.exp H0 from rfl, hH0.cfc_log_exp]
    have hsmul : t • H0 = diagonal ![0, 2 * t] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [H0, mul_comm]
    rw [hsmul, Matrix.exp_diagonal, Pi.exp_def, show X = diagonal ![1, -1] from rfl,
      diagonal_mul_diagonal, trace_diagonal, Fin.sum_univ_two]; simp [Real.exp_eq_exp_ℝ]; ring
  have hmid := hconv.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hlhs : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 1 / 2 := by norm_num
  dsimp only at hmid
  rw [hlhs, smul_eq_mul, smul_eq_mul, hgeo_tr (1 / 2), hgeo_tr 0, hgeo_tr 1,
    show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, mul_zero, mul_one, Real.exp_zero,
    show Real.exp 2 = Real.exp 1 ^ 2 by rw [sq, ← Real.exp_add]; norm_num] at hmid
  have he1 : (1 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  nlinarith [sq_pos_of_pos (sub_pos.mpr he1)]
end Witnesses
end PosDefMatrix
end Matrix
