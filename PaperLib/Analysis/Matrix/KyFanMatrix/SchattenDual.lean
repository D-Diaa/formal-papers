/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Normed.DualNorm.Basic
public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.LowRankTangent

import PaperLib.Analysis.Matrix.NuclearNorm
import PaperLib.Analysis.Matrix.VonNeumannTrace

/-!
# Schatten `p`-Norm Duality, Dual-Attaining Matrix, and Spectral/Polar Asymptotics

Schatten `p`-norm Hölder trace duality (`PaperLib.Matrix.abs_trace_transpose_mul_le_schattenNorm`,
`PaperLib.Matrix.dualNorm_schattenNorm`), the explicit dual-attaining matrix
`PaperLib.Matrix.schattenLmoMatrix` constructed from `Matrix.canonicalThinSVD`, its norm
attainment, inner-product attainment, rank preservation, Euclidean $p = 2$ specialization,
spectral-gap rank-one limit as $q \to \infty$, and polar limit as $q \to 1^+$.

## Main declarations

* `PaperLib.Matrix.isNormFun_schattenNorm`,
  `PaperLib.Matrix.abs_trace_transpose_mul_le_schattenNorm`,
  `PaperLib.Matrix.dualNorm_schattenNorm`.
* `PaperLib.Matrix.schattenLmoMatrix`, `PaperLib.Matrix.schattenLmoMatrix_def`,
  `PaperLib.Matrix.schattenLmoMatrix_zero`, `PaperLib.Matrix.schattenLmoMatrix_of_ne_zero`,
  `PaperLib.Matrix.schattenNorm_schattenLmoMatrix`,
  `PaperLib.Matrix.frobeniusInner_schattenLmoMatrix`,
  `PaperLib.Matrix.trace_transpose_mul_schattenLmoMatrix`,
  `PaperLib.Matrix.rank_schattenLmoMatrix_of_fullRank`, `PaperLib.Matrix.schattenLmoMatrix_two`,
  `PaperLib.Matrix.tendsto_schattenLmoMatrix_atTop`,
  `PaperLib.Matrix.tendsto_schattenLmoMatrix_nhdsWithin_one`,
  `PaperLib.Matrix.tendsto_schattenLmoMatrix_nhdsWithin_one_of_fullRank`.

## References

* K. Fan, *Maximum Properties and Inequalities for the Eigenvalues of Completely Continuous
  Operators*, Proc. Natl. Acad. Sci. **37** (1951), no. 11, 760–766, `doi:10.1073/pnas.37.11.760`.
* L. Mirsky, *Symmetric Gauge Functions and Unitarily Invariant Norms*, Quart. J. Math. **11**
  (1960), no. 1, 50–59, `doi:10.1093/qmath/11.1.50`.
* G. A. Watson, *Characterization of the subdifferential of some matrix norms*, Linear Algebra
  Appl. **170** (1992), 33–45, `doi:10.1016/0024-3795(92)90407-2`.
* R. Bhatia, *Matrix Analysis*, Springer, New York, 1997, `doi:10.1007/978-1-4612-0653-8`.
-/

public section

noncomputable section

open Filter Topology
open scoped Matrix.Norms.Frobenius InnerProductSpace RealInnerProductSpace

namespace PaperLib.Matrix

open _root_.Matrix
open PaperLib.NormedSpace

/-! ### 1. Schatten `p`-Norms, Hölder Trace Inequality, and Dual Norms -/

section SchattenDuality

private lemma schattenNorm_eq_sum_min_card {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {p : ℝ} (hp : 0 < p) (X : Matrix m n ℝ) :
    schattenNorm p X =
      (∑ i : Fin (min (Fintype.card m) (Fintype.card n)),
        (X.toEuclideanLin.singularValues i) ^ p) ^ (1 / p) := by
  have hsum : (∑ i : Fin (Fintype.card n), (X.toEuclideanLin.singularValues i) ^ p) =
      ∑ i : Fin (min (Fintype.card m) (Fintype.card n)),
        (X.toEuclideanLin.singularValues i) ^ p := by
    classical
    have hm_le : min (Fintype.card m) (Fintype.card n) ≤ Fintype.card n := min_le_right _ _
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hm_le)))]
    · exact Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective hm_le h
    · intro i _ hi
      have hle : min (Fintype.card m) (Fintype.card n) ≤ i.1 := by
        by_contra hlt
        exact hi (Finset.mem_image.mpr
          ⟨⟨i.1, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      have hm : Fintype.card m ≤ i.1 := by
        rcases le_or_gt (Fintype.card m) i.1 with h | h
        · exact h
        · exfalso; have := lt_min h i.isLt; omega
      rw [X.toEuclideanLin.singularValues_of_finrank_le_right
        (by simpa [finrank_euclideanSpace] using hm), Real.zero_rpow hp.ne']
  rw [schattenNorm_def, hsum]

private lemma schattenNorm_submatrix_equiv {m n m' n' : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Fintype m'] [Fintype n'] [DecidableEq n']
    (e₁ : m' ≃ m) (e₂ : n' ≃ n) (p : ℝ) (X : Matrix m n ℝ) :
    schattenNorm p (X.submatrix e₁ e₂) = schattenNorm p X := by
  classical
  let U := LinearIsometryEquiv.piLpCongrLeft (p := 2) ℝ ℝ e₁.symm
  let V := LinearIsometryEquiv.piLpCongrLeft (p := 2) ℝ ℝ e₂
  have hcomp : toEuclideanLin (X.submatrix e₁ e₂) =
      U.toLinearEquiv.toLinearMap ∘ₗ toEuclideanLin X ∘ₗ V.toLinearEquiv.toLinearMap := by
    ext x i
    simp only [U, V, LinearMap.comp_apply, toEuclideanLin, toLpLin_apply,
      LinearIsometryEquiv.coe_toLinearEquiv, LinearEquiv.coe_coe,
      LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
      Equiv.symm_symm, mulVec, dotProduct, submatrix_apply]
    exact (Finset.sum_congr rfl fun j _ ↦ by simp).trans
      (Equiv.sum_comp e₂ fun j ↦ X (e₁ i) j * x.ofLp (e₂.symm j))
  have hV_adj : V.symm.toLinearEquiv.toLinearMap =
      LinearMap.adjoint V.toLinearEquiv.toLinearMap :=
    (LinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ by
      change ⟪V.symm x, y⟫_ℝ = ⟪x, V y⟫_ℝ
      simpa only [LinearIsometryEquiv.apply_symm_apply] using (V.inner_map_map (V.symm x) y).symm
  have h1 : ∀ x, ‖(U.toLinearEquiv.toLinearMap ∘ₗ
      (toEuclideanLin X ∘ₗ V.toLinearEquiv.toLinearMap)) x‖ =
      ‖(toEuclideanLin X ∘ₗ V.toLinearEquiv.toLinearMap) x‖ := fun _ ↦ U.norm_map _
  have h2 : ∀ y, ‖(LinearMap.adjoint V.toLinearEquiv.toLinearMap ∘ₗ
      LinearMap.adjoint (toEuclideanLin X)) y‖ =
      ‖LinearMap.adjoint (toEuclideanLin X) y‖ := fun y ↦ by
    rw [LinearMap.comp_apply, ← hV_adj]; exact V.symm.norm_map _
  have hsv : (toEuclideanLin (X.submatrix e₁ e₂)).singularValues =
      (toEuclideanLin X).singularValues := by
    rw [hcomp, LinearMap.singularValues_eq_of_norm_apply_eq h1, ← LinearMap.singularValues_adjoint,
      LinearMap.adjoint_comp, LinearMap.singularValues_eq_of_norm_apply_eq h2,
      LinearMap.singularValues_adjoint]
  rw [schattenNorm_def, schattenNorm_def, hsv]
  congr 1
  exact Fintype.sum_equiv (finCongr (Fintype.card_congr e₂)) _ _ fun _ ↦ rfl

/-- For `1 ≤ p`, `Matrix.schattenNorm p` satisfies `NormedSpace.IsNormFun` on `Matrix m n ℝ`. -/
theorem isNormFun_schattenNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {p : ℝ} (hp : 1 ≤ p) :
    IsNormFun (schattenNorm p : Matrix m n ℝ → ℝ) :=
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  ⟨schattenNorm_nonneg p, fun _ ↦ schattenNorm_eq_zero_iff hp0,
    fun c A ↦ by simpa only [Real.norm_eq_abs] using schattenNorm_smul hp0 c A,
    schattenNorm_add_le hp⟩

/-- **Schatten Hölder trace inequality**: for conjugate exponents `p.HolderConjugate q`,
`|(Xᵀ * Y).trace| ≤ schattenNorm p X * schattenNorm q Y`. -/
theorem abs_trace_transpose_mul_le_schattenNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {p q : ℝ} (hpq : p.HolderConjugate q) (X Y : Matrix m n ℝ) :
    |(Xᵀ * Y).trace| ≤ schattenNorm p X * schattenNorm q Y := by
  refine (abs_trace_transpose_mul_le_sum_mul_singularValues X Y).trans ?_
  have hle := Real.inner_le_Lp_mul_Lq_of_nonneg
    (Finset.univ : Finset (Fin (min (Fintype.card m) (Fintype.card n))))
    hpq (fun i _ ↦ X.toEuclideanLin.singularValues_nonneg i)
    (fun i _ ↦ Y.toEuclideanLin.singularValues_nonneg i)
  rwa [← schattenNorm_eq_sum_min_card hpq.pos X,
    ← schattenNorm_eq_sum_min_card hpq.symm.pos Y] at hle

end SchattenDuality

/-! ### 2. Schatten Dual-Attaining Matrix, Attainment, Rank, and Spectral/Polar Limits -/

section SchattenLmoMatrix

/-- Explicit Schatten-$p$ dual-attaining matrix for `M : Matrix (Fin m) (Fin n) ℝ` at conjugate
exponent `q`, constructed from `canonicalThinSVD M`:
`D.U * diagonal (fun i ↦ D.s i ^ (q - 1) / schattenNorm q M ^ (q - 1)) * D.Vᵀ` for `M ≠ 0`,
and `0` when `M = 0`. -/
def schattenLmoMatrix {m n : ℕ} (q : ℝ) (M : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  if M = 0 then 0
  else
    let D := canonicalThinSVD M
    D.U * Matrix.diagonal (fun i ↦ D.s i ^ (q - 1) / schattenNorm q M ^ (q - 1)) * D.Vᵀ

/-- Definitional expansion of `PaperLib.Matrix.schattenLmoMatrix`. -/
theorem schattenLmoMatrix_def {m n : ℕ} (q : ℝ) (M : Matrix (Fin m) (Fin n) ℝ) :
    schattenLmoMatrix q M =
      if M = 0 then 0
      else
        let D := canonicalThinSVD M
        D.U * Matrix.diagonal (fun i ↦ D.s i ^ (q - 1) / schattenNorm q M ^ (q - 1)) * D.Vᵀ := by
  rw [schattenLmoMatrix]

/-- At `M = 0`, `schattenLmoMatrix q 0 = 0`. -/
@[simp, grind =] theorem schattenLmoMatrix_zero {m n : ℕ} (q : ℝ) :
    schattenLmoMatrix q (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  simp only [schattenLmoMatrix_def, ↓reduceIte]

/-- Explicit SVD diagonal formula for `schattenLmoMatrix q M` when `M ≠ 0`. -/
theorem schattenLmoMatrix_of_ne_zero {m n : ℕ} (q : ℝ) {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : M ≠ 0) :
    schattenLmoMatrix q M =
      (canonicalThinSVD M).U *
        Matrix.diagonal (fun i ↦ (canonicalThinSVD M).s i ^ (q - 1) /
          schattenNorm q M ^ (q - 1)) *
        (canonicalThinSVD M).Vᵀ := by
  simp only [schattenLmoMatrix_def, hM, ↓reduceIte]

private lemma isOrderedThinSVD_schattenLmo {m n : ℕ} {q : ℝ} (hq : 1 < q)
    {M : Matrix (Fin m) (Fin n) ℝ} (hM : M ≠ 0) :
    let D := canonicalThinSVD M
    let w : Fin (min m n) → ℝ := fun i ↦ D.s i ^ (q - 1) / schattenNorm q M ^ (q - 1)
    ({ U := D.U, s := w, V := D.V } : CompactSVD m n (min m n)).IsOrderedThinSVD
      (schattenLmoMatrix q M) := by
  intro D w
  have hD := isOrderedThinSVD_canonicalThinSVD M
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hnorm_pos : 0 < schattenNorm q M :=
    lt_of_le_of_ne (schattenNorm_nonneg q M) (Ne.symm ((schattenNorm_eq_zero_iff hq0).not.mpr hM))
  have hden_pos : 0 < schattenNorm q M ^ (q - 1) := Real.rpow_pos_of_pos hnorm_pos _
  refine ⟨⟨hD.1.1, hD.1.2.1, fun i ↦ ?_, ?_⟩, fun i j hij ↦ ?_⟩
  · exact div_nonneg (Real.rpow_nonneg (hD.1.2.2.1 i) _) hden_pos.le
  · rw [schattenLmoMatrix_of_ne_zero q hM, CompactSVD.eval_def]
  · refine div_le_div_of_nonneg_right ?_ hden_pos.le
    exact Real.rpow_le_rpow (hD.1.2.2.1 j) (hD.2 hij) hq1.le

private lemma singularValues_schattenLmo {m n : ℕ} {q : ℝ} (hq : 1 < q)
    {M : Matrix (Fin m) (Fin n) ℝ} (hM : M ≠ 0) (i : Fin (min m n)) :
    (schattenLmoMatrix q M).toEuclideanLin.singularValues i =
      (canonicalThinSVD M).s i ^ (q - 1) / schattenNorm q M ^ (q - 1) :=
  ((isOrderedThinSVD_schattenLmo hq hM).singularValues_eq i).symm

private lemma sum_canonicalThinSVD_s_rpow {m n : ℕ} {q : ℝ} (hq0 : 0 < q)
    (M : Matrix (Fin m) (Fin n) ℝ) :
    ∑ i : Fin (min m n), (canonicalThinSVD M).s i ^ q = schattenNorm q M ^ q := by
  have hD := isOrderedThinSVD_canonicalThinSVD M
  rw [schattenNorm_eq_sum_min_card hq0 M, Fintype.card_fin, Fintype.card_fin,
    ← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦
      Real.rpow_nonneg (M.toEuclideanLin.singularValues_nonneg _) _),
    one_div_mul_cancel hq0.ne', Real.rpow_one]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← hD.singularValues_eq i]

/-- For `M ≠ 0` and conjugate exponents `p.HolderConjugate q`, `schattenLmoMatrix q M` has unit
Schatten `p`-norm: `schattenNorm p (schattenLmoMatrix q M) = 1`. -/
theorem schattenNorm_schattenLmoMatrix {m n : ℕ} {p q : ℝ} (hpq : p.HolderConjugate q)
    {M : Matrix (Fin m) (Fin n) ℝ} (hM : M ≠ 0) :
    schattenNorm p (schattenLmoMatrix q M) = 1 := by
  let D := canonicalThinSVD M
  have hD := isOrderedThinSVD_canonicalThinSVD M
  have hq : 1 < q := hpq.symm.lt
  have hq0 : 0 < q := hpq.symm.pos
  have hp0 : 0 < p := hpq.pos
  have hnorm_pos : 0 < schattenNorm q M :=
    lt_of_le_of_ne (schattenNorm_nonneg q M) (Ne.symm ((schattenNorm_eq_zero_iff hq0).not.mpr hM))
  have hden_pos : 0 < schattenNorm q M ^ (q - 1) := Real.rpow_pos_of_pos hnorm_pos _
  have hpow : (q - 1) * p = q := hpq.symm.sub_one_mul_conj
  have hsum_q : ∑ i : Fin (min m n), D.s i ^ q = schattenNorm q M ^ q :=
    sum_canonicalThinSVD_s_rpow hq0 M
  rw [schattenNorm_eq_sum_min_card hp0, Fintype.card_fin, Fintype.card_fin]
  have hsum_p :
      ∑ i : Fin (min m n), ((schattenLmoMatrix q M).toEuclideanLin.singularValues i) ^ p = 1 := by
    calc ∑ i : Fin (min m n), ((schattenLmoMatrix q M).toEuclideanLin.singularValues i) ^ p
        = ∑ i : Fin (min m n), (D.s i ^ (q - 1) / schattenNorm q M ^ (q - 1)) ^ p :=
          Finset.sum_congr rfl fun i _ ↦ by rw [singularValues_schattenLmo hq hM i]
      _ = ∑ i : Fin (min m n), (D.s i ^ q / schattenNorm q M ^ q) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Real.div_rpow (Real.rpow_nonneg (hD.1.2.2.1 i) _) hden_pos.le,
              ← Real.rpow_mul (hD.1.2.2.1 i), ← Real.rpow_mul hnorm_pos.le, hpow]
      _ = (∑ i : Fin (min m n), D.s i ^ q) / schattenNorm q M ^ q := (Finset.sum_div ..).symm
      _ = 1 := by rw [hsum_q, div_self (Real.rpow_pos_of_pos hnorm_pos q).ne']
  rw [hsum_p, Real.one_rpow]

/-- For `M ≠ 0` and `1 < q`, `⟪M, schattenLmoMatrix q M⟫_ℝ = schattenNorm q M`. -/
theorem frobeniusInner_schattenLmoMatrix {m n : ℕ} {q : ℝ} (hq : 1 < q)
    {M : Matrix (Fin m) (Fin n) ℝ} (hM : M ≠ 0) :
    ⟪M, schattenLmoMatrix q M⟫_ℝ = schattenNorm q M := by
  let D := canonicalThinSVD M
  have hD := isOrderedThinSVD_canonicalThinSVD M
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hnorm_pos : 0 < schattenNorm q M :=
    lt_of_le_of_ne (schattenNorm_nonneg q M) (Ne.symm ((schattenNorm_eq_zero_iff hq0).not.mpr hM))
  have hsum_q : ∑ i : Fin (min m n), D.s i ^ q = schattenNorm q M ^ q :=
    sum_canonicalThinSVD_s_rpow hq0 M
  have htr : ⟪M, schattenLmoMatrix q M⟫_ℝ = (Mᵀ * schattenLmoMatrix q M).trace := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial]
  rw [htr, schattenLmoMatrix_of_ne_zero q hM]
  conv_lhs =>
    arg 1; arg 1; arg 1
    rw [hD.1.2.2.2, CompactSVD.eval_def]
  rw [trace_transpose_mul_eq_of_simultaneous_svd (isOrthonormalCols_iff.mp hD.1.1)
    (isOrthonormalCols_iff.mp hD.1.2.1)]
  calc ∑ i : Fin (min m n), D.s i * (D.s i ^ (q - 1) / schattenNorm q M ^ (q - 1))
      = ∑ i : Fin (min m n), (D.s i ^ q / schattenNorm q M ^ (q - 1)) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [mul_div_assoc']
          congr 1
          rcases eq_or_lt_of_le (hD.1.2.2.1 i) with h0 | hpos
          · rw [← h0, zero_mul, Real.zero_rpow hq0.ne']
          · rw [← Real.rpow_one_add' hpos.le (by linarith : 1 + (q - 1) ≠ 0),
              show 1 + (q - 1) = q by ring]
    _ = (∑ i : Fin (min m n), D.s i ^ q) / schattenNorm q M ^ (q - 1) := (Finset.sum_div ..).symm
    _ = schattenNorm q M ^ q / schattenNorm q M ^ (q - 1) := by rw [hsum_q]
    _ = schattenNorm q M := by
        rw [← Real.rpow_sub hnorm_pos, show q - (q - 1) = 1 by ring, Real.rpow_one]

/-- Trace formulation of `frobeniusInner_schattenLmoMatrix`:
`((schattenLmoMatrix q M)ᵀ * M).trace = schattenNorm q M`. -/
theorem trace_transpose_mul_schattenLmoMatrix {m n : ℕ} {q : ℝ} (hq : 1 < q)
    {M : Matrix (Fin m) (Fin n) ℝ} (hM : M ≠ 0) :
    ((schattenLmoMatrix q M)ᵀ * M).trace = schattenNorm q M := by
  rw [← trace_transpose ((schattenLmoMatrix q M)ᵀ * M), transpose_mul, transpose_transpose,
    ← conjTranspose_eq_transpose_of_trivial, ← frobenius_inner_eq_trace_conjTranspose_mul]
  exact frobeniusInner_schattenLmoMatrix hq hM

/-- **Schatten `p`-norm duality**: for `p.HolderConjugate q`,
`dualNorm (schattenNorm p) X = schattenNorm q X` on `Matrix m n ℝ`. -/
theorem dualNorm_schattenNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {p q : ℝ} (hpq : p.HolderConjugate q) (X : Matrix m n ℝ) :
    dualNorm (schattenNorm p : Matrix m n ℝ → ℝ) X = schattenNorm q X := by
  have hub : ∀ Y ∈ normUnitBall (schattenNorm p : Matrix m n ℝ → ℝ),
      ⟪X, Y⟫_ℝ ≤ schattenNorm q X := by
    intro Y hY
    have htr : ⟪X, Y⟫_ℝ = (Xᵀ * Y).trace := by
      rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial]
    rw [htr]
    calc (Xᵀ * Y).trace ≤ |(Xᵀ * Y).trace| := le_abs_self _
      _ ≤ schattenNorm p Y * schattenNorm q X := by
          rw [← trace_transpose (Xᵀ * Y), transpose_mul, transpose_transpose]
          exact abs_trace_transpose_mul_le_schattenNorm hpq Y X
      _ ≤ 1 * schattenNorm q X :=
          mul_le_mul_of_nonneg_right (mem_normUnitBall_iff.mp hY)
            (schattenNorm_nonneg q X)
      _ = schattenNorm q X := one_mul _
  have hne : ((fun Y : Matrix m n ℝ ↦ ⟪X, Y⟫_ℝ) ''
      normUnitBall (schattenNorm p : Matrix m n ℝ → ℝ)).Nonempty :=
    ⟨0, 0, by rw [mem_normUnitBall_iff, schattenNorm_zero hpq.pos]; exact zero_le_one,
      inner_zero_right X⟩
  have hbdd : BddAbove ((fun Y : Matrix m n ℝ ↦ ⟪X, Y⟫_ℝ) ''
      normUnitBall (schattenNorm p : Matrix m n ℝ → ℝ)) :=
    ⟨schattenNorm q X, by rintro _ ⟨Y, hY, rfl⟩; exact hub Y hY⟩
  refine le_antisymm ?_ ?_
  · rw [dualNorm_def]
    exact csSup_le hne (by rintro _ ⟨Y, hY, rfl⟩; exact hub Y hY)
  · by_cases hX : X = 0
    · subst hX; simp [schattenNorm_zero hpq.symm.pos]
    · let em := Fintype.equivFin m
      let en := Fintype.equivFin n
      let X' : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card n)) ℝ :=
        X.submatrix em.symm en.symm
      have hX' : X' ≠ 0 := fun h0 ↦ hX (by
        ext i j
        have hij := congrFun (congrFun h0 (em i)) (en j)
        simpa [X'] using hij)
      let W' := schattenLmoMatrix q X'
      let W : Matrix m n ℝ := W'.submatrix em en
      have hW_ball : W ∈ normUnitBall (schattenNorm p : Matrix m n ℝ → ℝ) := by
        rw [mem_normUnitBall_iff, schattenNorm_submatrix_equiv em en p W',
          schattenNorm_schattenLmoMatrix hpq hX']
      have hinner : ⟪X, W⟫_ℝ = ⟪X', W'⟫_ℝ := by
        rw [frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul]
        rw [← Fintype.sum_equiv em _ _ fun _ ↦ rfl]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Fintype.sum_equiv en _ _ fun _ ↦ rfl]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [X', W]
      have hnorm_q : schattenNorm q X = schattenNorm q X' :=
        (schattenNorm_submatrix_equiv em.symm en.symm q X).symm
      rw [hnorm_q, ← frobeniusInner_schattenLmoMatrix hpq.symm.lt hX', ← hinner,
        dualNorm_def]
      exact le_csSup hbdd ⟨W, hW_ball, rfl⟩

/-- For `1 < q`, `schattenLmoMatrix q M` preserves full rank (`M.rank = min m n`). -/
theorem rank_schattenLmoMatrix_of_fullRank {m n : ℕ} {q : ℝ} (hq : 1 < q)
    {M : Matrix (Fin m) (Fin n) ℝ} (hfull : M.rank = min m n) :
    (schattenLmoMatrix q M).rank = min m n := by
  rcases Nat.eq_zero_or_pos (min m n) with h0 | hpos
  · have hM0 : M = 0 := by
      have hmn : m = 0 ∨ n = 0 := by omega
      rcases hmn with rfl | rfl
      · ext i; exact Fin.elim0 i
      · ext i j; exact Fin.elim0 j
    subst hM0
    simp [h0]
  · have hM_ne : M ≠ 0 := by
      intro h0
      subst h0
      rw [Matrix.rank_zero] at hfull
      omega
    have hD := isOrderedThinSVD_canonicalThinSVD M
    have hLMO := isOrderedThinSVD_schattenLmo hq hM_ne
    have hq0 : 0 < q := zero_lt_one.trans hq
    have hnorm_pos : 0 < schattenNorm q M :=
      lt_of_le_of_ne (schattenNorm_nonneg q M)
        (Ne.symm ((schattenNorm_eq_zero_iff hq0).not.mpr hM_ne))
    have hall : ∀ i : Fin (min m n),
        0 < (canonicalThinSVD M).s i ^ (q - 1) / schattenNorm q M ^ (q - 1) := fun i ↦ by
      have hsi : 0 < (canonicalThinSVD M).s i := by
        rw [hD.singularValues_pos_iff_lt_rank, hfull]
        exact i.isLt
      exact div_pos (Real.rpow_pos_of_pos hsi _) (Real.rpow_pos_of_pos hnorm_pos _)
    rw [← hLMO.card_pos_eq_rank]
    have hfilt : (Finset.univ.filter fun i : Fin (min m n) ↦
        0 < (canonicalThinSVD M).s i ^ (q - 1) / schattenNorm q M ^ (q - 1)) = Finset.univ := by
      ext i
      simp [hall i]
    change (Finset.univ.filter fun i : Fin (min m n) ↦
        0 < (canonicalThinSVD M).s i ^ (q - 1) / schattenNorm q M ^ (q - 1)).card = min m n
    rw [hfilt, Finset.card_univ, Fintype.card_fin]

/-- At `q = 2`, `schattenLmoMatrix 2 M` equals `(matrixFrobNorm M)⁻¹ • M`. -/
theorem schattenLmoMatrix_two {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    schattenLmoMatrix 2 M = (matrixFrobNorm M)⁻¹ • M := by
  by_cases hM : M = 0
  · subst hM; simp
  · let D := canonicalThinSVD M
    have hD := isOrderedThinSVD_canonicalThinSVD M
    have h2 : schattenNorm 2 M = matrixFrobNorm M := (matrixFrobNorm_eq_schattenNorm_two M).symm
    rw [schattenLmoMatrix_of_ne_zero 2 hM, h2]
    have hdiag :
        Matrix.diagonal (fun i : Fin (min m n) ↦ D.s i ^ ((2 : ℝ) - 1) /
          matrixFrobNorm M ^ ((2 : ℝ) - 1)) =
          (matrixFrobNorm M)⁻¹ • Matrix.diagonal D.s := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul,
          show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, div_eq_inv_mul]
      · simp [Matrix.diagonal_apply_ne _ hij]
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul]
    conv_rhs => arg 2; rw [hD.1.2.2.2]
    rw [CompactSVD.eval_def]

private lemma tendsto_sum_finset {ι : Type*} {F : Filter ℝ} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) F (𝓝 (a i))) :
    Tendsto (fun q ↦ ∑ i ∈ s, f i q) F (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i t hit ih =>
    simp only [Finset.sum_insert hit]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_svd_diagonal {m n : ℕ} (D : CompactSVD m n (min m n))
    {F : Filter ℝ} {w : ℝ → Fin (min m n) → ℝ} {w₀ : Fin (min m n) → ℝ}
    (hw : ∀ i, Tendsto (fun q ↦ w q i) F (𝓝 (w₀ i))) :
    Tendsto (fun q ↦ D.U * Matrix.diagonal (w q) * D.Vᵀ) F
      (𝓝 (D.U * Matrix.diagonal w₀ * D.Vᵀ)) := by
  let L : (Fin (min m n) → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ :=
    { toFun := fun v ↦ D.U * Matrix.diagonal v * D.Vᵀ
      map_add' := fun u v ↦ by
        have hdiag : Matrix.diagonal (u + v) = Matrix.diagonal u + Matrix.diagonal v := by
          ext i j; by_cases h : i = j <;> simp [h]
        rw [hdiag, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c v ↦ by
        have hdiag : Matrix.diagonal (c • v) = c • Matrix.diagonal v := by
          ext i j; by_cases h : i = j <;> simp [h]
        rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  exact (L.continuous_of_finiteDimensional.tendsto w₀).comp (tendsto_pi_nhds.mpr hw)

/-- **Rank-1 spectral limit**: when the leading singular value `σ₀` of `M` is strictly
positive and simple (`∀ i ≠ 0, D.s i < D.s 0`), `schattenLmoMatrix q M` converges as `q → ∞`
to the rank-1 outer product `u₀ ⊗ v₀` of the leading singular pair. -/
theorem tendsto_schattenLmoMatrix_atTop {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (hm : 0 < min m n) (hσ₀ : 0 < (canonicalThinSVD M).s ⟨0, hm⟩)
    (hgap : ∀ i : Fin (min m n), i ≠ ⟨0, hm⟩ →
      (canonicalThinSVD M).s i < (canonicalThinSVD M).s ⟨0, hm⟩) :
    Tendsto (fun q : ℝ ↦ schattenLmoMatrix q M) atTop
      (𝓝 (Matrix.vecMulVec (fun r ↦ (canonicalThinSVD M).U r ⟨0, hm⟩)
        (fun c ↦ (canonicalThinSVD M).V c ⟨0, hm⟩))) := by
  let D := canonicalThinSVD M
  have hD := isOrderedThinSVD_canonicalThinSVD M
  let i₀ : Fin (min m n) := ⟨0, hm⟩
  let σ₀ := D.s i₀
  have hM : M ≠ 0 := by
    intro h0
    have hdiag0 : (0 : Matrix (Fin m) (Fin n) ℝ).toEuclideanLin.singularValues i₀ = 0 := by simp
    have hsi : D.s i₀ = 0 := by
      rw [hD.singularValues_eq i₀, h0, hdiag0]
    linarith
  let w : ℝ → Fin (min m n) → ℝ :=
    fun q i ↦ D.s i ^ (q - 1) / schattenNorm q M ^ (q - 1)
  let w₀ : Fin (min m n) → ℝ := fun i ↦ if i = i₀ then 1 else 0
  have hlim_eq : Matrix.vecMulVec (fun r ↦ D.U r i₀) (fun c ↦ D.V c i₀) =
      D.U * Matrix.diagonal w₀ * D.Vᵀ := by
    ext r c
    rw [Matrix.vecMulVec_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, w₀, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul]
    rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [hj])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  let S : ℝ → ℝ := fun q ↦ 1 + ∑ j ∈ Finset.univ.erase i₀, (D.s j / σ₀) ^ q
  have hS_ge_one (q : ℝ) : 1 ≤ S q := by
    dsimp only [S]
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ.erase i₀) ↦
      Real.rpow_nonneg (div_nonneg (hD.1.2.2.1 j) hσ₀.le) q]
  have hS_tendsto : Tendsto S atTop (𝓝 1) := by
    have hsum : Tendsto (fun q : ℝ ↦ ∑ j ∈ Finset.univ.erase i₀, (D.s j / σ₀) ^ q)
        atTop (𝓝 (∑ _j ∈ Finset.univ.erase i₀, (0 : ℝ))) := by
      refine tendsto_sum_finset _ fun j hj ↦ ?_
      have h0 : 0 ≤ D.s j / σ₀ := div_nonneg (hD.1.2.2.1 j) hσ₀.le
      have hlt : D.s j / σ₀ < 1 := (div_lt_one hσ₀).mpr (hgap j (Finset.ne_of_mem_erase hj))
      exact _root_.tendsto_rpow_atTop_of_base_lt_one _ (by linarith) hlt
    simpa only [S, Finset.sum_const_zero, add_zero] using tendsto_const_nhds.add hsum
  have hS_pow : Tendsto (fun q : ℝ ↦ S q ^ ((q - 1) / q)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hS_tendsto ?_ ?_
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with q hq
      exact Real.one_le_rpow (hS_ge_one q) (div_nonneg (by linarith) (by linarith))
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with q hq
      have hle1 : (q - 1) / q ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      calc S q ^ ((q - 1) / q) ≤ S q ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (hS_ge_one q) hle1
        _ = S q := Real.rpow_one (S q)
  have hw_tendsto : ∀ i : Fin (min m n), Tendsto (fun q ↦ w q i) atTop (𝓝 (w₀ i)) := fun i ↦ by
    have hev : ∀ᶠ q in atTop, w q i = (D.s i / σ₀) ^ (q - 1) / S q ^ ((q - 1) / q) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with q hq
      have hq0 : 0 < q := zero_lt_one.trans hq
      have hSpos : 0 < S q := lt_of_lt_of_le zero_lt_one (hS_ge_one q)
      have hsum_q : ∑ j : Fin (min m n), D.s j ^ q = σ₀ ^ q * S q := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have hterm : ∑ j ∈ Finset.univ.erase i₀, D.s j ^ q =
            σ₀ ^ q * ∑ j ∈ Finset.univ.erase i₀, (D.s j / σ₀) ^ q := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Real.div_rpow (hD.1.2.2.1 j) hσ₀.le,
            mul_div_cancel₀ _ (Real.rpow_pos_of_pos hσ₀ q).ne']
        rw [hterm, show D.s i₀ = σ₀ from rfl]
        dsimp only [S]
        ring
      have hnorm : schattenNorm q M = σ₀ * S q ^ (1 / q) := by
        rw [schattenNorm_eq_sum_min_card hq0 M, Fintype.card_fin, Fintype.card_fin]
        have hcon : ∑ j : Fin (min m n), (M.toEuclideanLin.singularValues j) ^ q =
            ∑ j : Fin (min m n), D.s j ^ q :=
          Finset.sum_congr rfl fun j _ ↦ by rw [← hD.singularValues_eq j]
        rw [hcon, hsum_q, Real.mul_rpow (Real.rpow_nonneg hσ₀.le q) hSpos.le,
          ← Real.rpow_mul hσ₀.le, mul_one_div_cancel hq0.ne', Real.rpow_one]
      have hden : schattenNorm q M ^ (q - 1) = σ₀ ^ (q - 1) * S q ^ ((q - 1) / q) := by
        rw [hnorm, Real.mul_rpow hσ₀.le (Real.rpow_nonneg hSpos.le _),
          ← Real.rpow_mul hSpos.le, one_div_mul_eq_div]
      rw [show w q i = D.s i ^ (q - 1) / schattenNorm q M ^ (q - 1) from rfl, hden,
        ← div_div, ← Real.div_rpow (hD.1.2.2.1 i) hσ₀.le]
    have hnum : Tendsto (fun q : ℝ ↦ (D.s i / σ₀) ^ (q - 1)) atTop (𝓝 (w₀ i)) := by
      by_cases hi : i = i₀
      · subst hi
        simp only [w₀, ↓reduceIte, show D.s i₀ / σ₀ = 1 from div_self hσ₀.ne', Real.one_rpow]
        exact tendsto_const_nhds
      · simp only [w₀, hi, ↓reduceIte]
        have h0 : 0 ≤ D.s i / σ₀ := div_nonneg (hD.1.2.2.1 i) hσ₀.le
        have hlt : D.s i / σ₀ < 1 := (div_lt_one hσ₀).mpr (hgap i hi)
        exact (_root_.tendsto_rpow_atTop_of_base_lt_one _ (by linarith) hlt).comp
          (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
    simpa only [div_one] using (hnum.div hS_pow one_ne_zero).congr' (hev.mono fun _ h ↦ h.symm)
  rw [hlim_eq]
  refine (tendsto_svd_diagonal D hw_tendsto).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with q _
  exact (schattenLmoMatrix_of_ne_zero q hM).symm

/-- **Polar limit (general rank)**: for any nonzero `M`, as `q → 1⁺`, `schattenLmoMatrix q M`
converges to the truncated polar factor
`D.U * diagonal (fun i ↦ if 0 < D.s i then 1 else 0) * D.Vᵀ`. -/
theorem tendsto_schattenLmoMatrix_nhdsWithin_one {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : M ≠ 0) :
    Tendsto (fun q : ℝ ↦ schattenLmoMatrix q M) (𝓝[>] 1)
      (𝓝 ((canonicalThinSVD M).U *
        Matrix.diagonal (fun i ↦ if 0 < (canonicalThinSVD M).s i then (1 : ℝ) else 0) *
        (canonicalThinSVD M).Vᵀ)) := by
  let D := canonicalThinSVD M
  have hD := isOrderedThinSVD_canonicalThinSVD M
  let w : ℝ → Fin (min m n) → ℝ :=
    fun q i ↦ D.s i ^ (q - 1) / schattenNorm q M ^ (q - 1)
  let w₀ : Fin (min m n) → ℝ := fun i ↦ if 0 < D.s i then 1 else 0
  have hnuc_pos : 0 < nuclearNorm M :=
    lt_of_le_of_ne (nuclearNorm_nonneg M) (Ne.symm (mt nuclearNorm_eq_zero_iff.mp hM))
  have hq1_tend : Tendsto (fun q : ℝ ↦ q - 1) (𝓝[>] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun q : ℝ ↦ q - 1) 1 := continuousAt_id.sub continuousAt_const
    simpa only [sub_self] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hsum_tendsto :
      Tendsto (fun q : ℝ ↦ ∑ i : Fin (min m n), D.s i ^ q) (𝓝[>] 1)
        (𝓝 (∑ i : Fin (min m n), D.s i)) := by
    have hterm : ∀ i : Fin (min m n),
        Tendsto (fun q : ℝ ↦ D.s i ^ q) (𝓝[>] 1) (𝓝 (D.s i)) := fun i ↦ by
      rcases eq_or_lt_of_le (hD.1.2.2.1 i) with h0 | hpos
      · rw [← h0]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with q (hq : 1 < q)
        rw [Real.zero_rpow (by linarith)]
      · have hc : ContinuousAt (fun q : ℝ ↦ D.s i ^ q) 1 :=
          Real.continuousAt_const_rpow hpos.ne'
        simpa only [Real.rpow_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_sum_finset _ fun i _ ↦ hterm i
  have hsum_eq_nuc : ∑ i : Fin (min m n), D.s i = nuclearNorm M := by
    rw [hD.1.nuclearNorm_eq]
  have hnorm_tendsto : Tendsto (fun q : ℝ ↦ schattenNorm q M) (𝓝[>] 1) (𝓝 (nuclearNorm M)) := by
    have hev : ∀ᶠ q in 𝓝[>] (1 : ℝ),
        schattenNorm q M = (∑ i : Fin (min m n), D.s i ^ q) ^ (1 / q) := by
      filter_upwards [self_mem_nhdsWithin] with q (hq : 1 < q)
      rw [schattenNorm_eq_sum_min_card (zero_lt_one.trans hq) M, Fintype.card_fin, Fintype.card_fin]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← hD.singularValues_eq i]
    have hinv : Tendsto (fun q : ℝ ↦ (1 : ℝ) / q) (𝓝[>] 1) (𝓝 (1 : ℝ)) := by
      have hc : ContinuousAt (fun q : ℝ ↦ (1 : ℝ) / q) 1 :=
        continuousAt_const.div continuousAt_id one_ne_zero
      simpa only [div_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hpow := (Real.continuousAt_rpow (nuclearNorm M, 1) (Or.inl hnuc_pos.ne')).tendsto.comp
      ((hsum_eq_nuc ▸ hsum_tendsto).prodMk_nhds hinv)
    simpa only [Function.comp_def, Real.rpow_one] using hpow.congr' (hev.mono fun _ h ↦ h.symm)
  have hden_tendsto :
      Tendsto (fun q : ℝ ↦ schattenNorm q M ^ (q - 1)) (𝓝[>] 1) (𝓝 1) := by
    have hpow := (Real.continuousAt_rpow (nuclearNorm M, 0) (Or.inl hnuc_pos.ne')).tendsto.comp
      (hnorm_tendsto.prodMk_nhds hq1_tend)
    simpa only [Function.comp_def, Real.rpow_zero] using hpow
  have hw_tendsto : ∀ i : Fin (min m n), Tendsto (fun q ↦ w q i) (𝓝[>] 1) (𝓝 (w₀ i)) := fun i ↦ by
    have hnum : Tendsto (fun q : ℝ ↦ D.s i ^ (q - 1)) (𝓝[>] 1) (𝓝 (w₀ i)) := by
      rcases eq_or_lt_of_le (hD.1.2.2.1 i) with h0 | hpos
      · have hw0 : w₀ i = 0 := by
          dsimp only [w₀]
          rw [← h0, ite_eq_right_iff]
          intro hlt
          exact False.elim ((lt_irrefl (0 : ℝ)) hlt)
        rw [hw0]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with q (hq : 1 < q)
        rw [← h0, Real.zero_rpow (sub_pos.mpr hq).ne']
      · have hw0 : w₀ i = 1 := by
          dsimp only [w₀]
          rw [ite_eq_left_iff]
          intro hnot
          exact False.elim (hnot hpos)
        rw [hw0]
        have hc : ContinuousAt (fun r : ℝ ↦ D.s i ^ r) 0 :=
          Real.continuousAt_const_rpow hpos.ne'
        simpa only [Function.comp_def, Real.rpow_zero] using hc.tendsto.comp hq1_tend
    have hdiv : Tendsto (fun q : ℝ ↦ D.s i ^ (q - 1) / schattenNorm q M ^ (q - 1))
        (𝓝[>] 1) (𝓝 (w₀ i / 1)) := hnum.div hden_tendsto one_ne_zero
    simpa only [w, div_one] using hdiv
  refine (tendsto_svd_diagonal D hw_tendsto).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q _
  exact (schattenLmoMatrix_of_ne_zero q hM).symm

/-- **Polar limit (full rank)**: when `0 < min m n` and `M.rank = min m n`,
`schattenLmoMatrix q M` converges as `q → 1⁺` to the polar factor `D.U * D.Vᵀ`. -/
theorem tendsto_schattenLmoMatrix_nhdsWithin_one_of_fullRank {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) ℝ} (hm : 0 < min m n) (hfull : M.rank = min m n) :
    Tendsto (fun q : ℝ ↦ schattenLmoMatrix q M) (𝓝[>] 1)
      (𝓝 ((canonicalThinSVD M).U * (canonicalThinSVD M).Vᵀ)) := by
  have hM : M ≠ 0 := by
    intro h0
    subst h0
    rw [Matrix.rank_zero] at hfull
    omega
  have hD := isOrderedThinSVD_canonicalThinSVD M
  have hdiag : Matrix.diagonal
      (fun i : Fin (min m n) ↦ if 0 < (canonicalThinSVD M).s i then (1 : ℝ) else 0) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hpos : 0 < (canonicalThinSVD M).s i := by
        rw [hD.singularValues_pos_iff_lt_rank, hfull]
        exact i.isLt
      simp [hpos]
    · simp [hij]
  simpa only [hdiag, Matrix.mul_one] using tendsto_schattenLmoMatrix_nhdsWithin_one hM

end SchattenLmoMatrix

end PaperLib.Matrix

end
