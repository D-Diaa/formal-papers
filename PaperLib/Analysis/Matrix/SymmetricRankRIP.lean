/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.RankRIP
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Optimization.Conic.SymmFrobenius

import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Symmetric Matrix Rank-Restricted Isometry Property and Rank-One Projections

Develops the rank-restricted isometry property (`Matrix.HasSymmRankRIP`) and canonical rank-$r$
isometry constant (`Matrix.symmRankIsometryConstant`) for real linear operators on the Frobenius
symmetric matrix Hilbert space `Matrix.SymmFrobenius n`, together with rank-one orthogonal
projections along `SymmFrobenius.outerSelf w` and adjoint column-block and spectral-norm bounds.

## Main declarations

- **SymmFrobenius bridge**: `Matrix.SymmFrobenius.toMatrixIsometry`, `norm_toMatrix`,
  `inner_toMatrix`.
- **Symmetric rank-RIP & constant**: `Matrix.HasSymmRankRIP`, `Matrix.symmRankIsometryConstant`,
  monotonicity, attainment, low-rank injectivity, and Candès–Plan bounds
  (`.abs_inner_sub_inner_le`, `.abs_inner_le_of_inner_eq_zero`,
  `.abs_inner_id_sub_adjoint_comp_le`).
- **Rank-one orthogonal projections**: `Matrix.SymmFrobenius.rankOneProj`,
  `Matrix.SymmFrobenius.rankOneProjCompl`, orthogonality, Pythagoras, contraction, rank,
  idempotence, symmetry, and self-adjointness lemmas.
- **Adjoint block & spectral bounds**:
  `HasSymmRankRIP.frobenius_norm_id_sub_adjoint_comp_mul_le`,
  `HasSymmRankRIP.spectralNorm_id_sub_adjoint_comp_le`, `.abs_inner_rankOneProjCompl_le`.
- **Concrete witnesses**: identity, zero on `Fin 2`, `Matrix.symmetrizeMap` separating
  `HasRankRIP` from `HasSymmRankRIP`, and `rankOneProjCompl` on `Fin 2`.
-/

public section

namespace Matrix

/-! ### Private Rank Helpers -/

section Helpers

private lemma rank_add_le_aux {m n : Type*} [Fintype n] (A B : Matrix m n ℝ) :
    (A + B).rank ≤ A.rank + B.rank :=
  (Submodule.finrank_mono (by rw [Matrix.mulVecLin_add]; exact LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

private lemma rank_smul_le_aux {m n : Type*} [Fintype n] (c : ℝ) (A : Matrix m n ℝ) :
    (c • A).rank ≤ A.rank := by
  rw [Matrix.rank, Matrix.rank]
  exact Submodule.finrank_mono fun y ⟨x, hx⟩ ↦ ⟨c • x, by simp [← hx]⟩

private lemma rank_sub_le_aux {m n : Type*} [Fintype n] (A B : Matrix m n ℝ) :
    (A - B).rank ≤ A.rank + B.rank := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ B]
  exact (rank_add_le_aux A _).trans (Nat.add_le_add_left (rank_smul_le_aux (-1) B) A.rank)

private lemma rank_eq_zero_iff_aux {m n : Type*} [Fintype n] (X : Matrix m n ℝ) :
    X.rank = 0 ↔ X = 0 := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hmv : X.mulVecLin = 0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h)
  ext i j
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using
    congrFun (LinearMap.congr_fun hmv (Pi.single j 1)) i

end Helpers

/-! ### 1. SymmFrobenius-to-Matrix Isometric Bridge -/

namespace SymmFrobenius

section Bridge

open scoped Matrix.Norms.Frobenius InnerProductSpace

variable {n : Type*} [Fintype n]

/-- Canonical linear isometry embedding `Matrix.SymmFrobenius n` into `Matrix n n ℝ`
equipped with the Frobenius norm. -/
noncomputable def toMatrixIsometry : SymmFrobenius n →ₗᵢ[ℝ] Matrix n n ℝ where
  toLinearMap := toMatrix
  norm_map' X := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul, inner_eq_sum]

/-- Definitional expansion of `Matrix.SymmFrobenius.toMatrixIsometry` as a map. -/
theorem toMatrixIsometry_def :
    (toMatrixIsometry (n := n) : SymmFrobenius n → Matrix n n ℝ) = toMatrix := by rfl

/-- Applying `Matrix.SymmFrobenius.toMatrixIsometry` yields `X.toMatrix`. -/
@[simp, grind =]
theorem toMatrixIsometry_apply (X : SymmFrobenius n) : toMatrixIsometry X = X.toMatrix := by rfl

/-- The underlying linear map of `Matrix.SymmFrobenius.toMatrixIsometry` is `toMatrix`. -/
@[simp]
theorem toMatrixIsometry_toLinearMap :
    (toMatrixIsometry (n := n)).toLinearMap = toMatrix := by rfl

/-- The Frobenius norm of `X.toMatrix` equals `‖X‖`. -/
@[simp]
theorem norm_toMatrix (X : SymmFrobenius n) : ‖X.toMatrix‖ = ‖X‖ := by
  rw [← toMatrixIsometry_apply, toMatrixIsometry.norm_map]

/-- The Frobenius inner product of `X.toMatrix` and `Y.toMatrix` equals `⟪X, Y⟫_ℝ`. -/
theorem inner_toMatrix (X Y : SymmFrobenius n) : ⟪X.toMatrix, Y.toMatrix⟫_ℝ = ⟪X, Y⟫_ℝ := by
  rw [inner_eq_sum, Matrix.frobenius_real_inner_eq_sum_mul]

end Bridge

end SymmFrobenius

/-! ### 2. Symmetric Rank-Restricted Isometry Property and Constants -/

section SymmRankRIP

variable {n E : Type*} [Fintype n] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Predicate asserting that `A : SymmFrobenius n →ₗ[ℝ] E` satisfies the symmetric rank-`r`
restricted isometry property with constant `δ`: `0 ≤ δ` and every symmetric matrix `X` with
`X.toMatrix.rank ≤ r` obeys `(1 - δ) * ‖X‖ ^ 2 ≤ ‖A X‖ ^ 2 ≤ (1 + δ) * ‖X‖ ^ 2`. -/
def HasSymmRankRIP (A : SymmFrobenius n →ₗ[ℝ] E) (r : ℕ) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ X : SymmFrobenius n, X.toMatrix.rank ≤ r →
    (1 - δ) * ‖X‖ ^ 2 ≤ ‖A X‖ ^ 2 ∧ ‖A X‖ ^ 2 ≤ (1 + δ) * ‖X‖ ^ 2

/-- Definitional expansion of `Matrix.HasSymmRankRIP`. -/
theorem hasSymmRankRIP_def (A : SymmFrobenius n →ₗ[ℝ] E) (r : ℕ) (δ : ℝ) :
    HasSymmRankRIP A r δ = (0 ≤ δ ∧ ∀ X : SymmFrobenius n, X.toMatrix.rank ≤ r →
      (1 - δ) * ‖X‖ ^ 2 ≤ ‖A X‖ ^ 2 ∧ ‖A X‖ ^ 2 ≤ (1 + δ) * ‖X‖ ^ 2) := by rfl

/-- Characterization of `Matrix.HasSymmRankRIP` as a conjunction of nonnegativity and squared
norm bounds. -/
@[simp, grind =]
theorem hasSymmRankRIP_iff {A : SymmFrobenius n →ₗ[ℝ] E} {r : ℕ} {δ : ℝ} :
    HasSymmRankRIP A r δ ↔ 0 ≤ δ ∧ ∀ X : SymmFrobenius n, X.toMatrix.rank ≤ r →
      (1 - δ) * ‖X‖ ^ 2 ≤ ‖A X‖ ^ 2 ∧ ‖A X‖ ^ 2 ≤ (1 + δ) * ‖X‖ ^ 2 := by rfl

/-- Equivalent absolute-deviation characterization of `Matrix.HasSymmRankRIP`. -/
theorem hasSymmRankRIP_iff_abs_sub_le {A : SymmFrobenius n →ₗ[ℝ] E} {r : ℕ} {δ : ℝ} :
    HasSymmRankRIP A r δ ↔ 0 ≤ δ ∧ ∀ X : SymmFrobenius n, X.toMatrix.rank ≤ r →
      |‖A X‖ ^ 2 - ‖X‖ ^ 2| ≤ δ * ‖X‖ ^ 2 :=
  and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ by
    rw [abs_le]; constructor <;> rintro ⟨hL, hU⟩ <;> constructor <;> linarith

/-- Nonnegativity `0 ≤ δ` of a symmetric rank-RIP witness `HasSymmRankRIP A r δ`. -/
theorem HasSymmRankRIP.nonneg {A : SymmFrobenius n →ₗ[ℝ] E} {r : ℕ} {δ : ℝ}
    (h : HasSymmRankRIP A r δ) : 0 ≤ δ := h.1

/-- Lower squared-norm bound `(1 - δ) * ‖X‖ ^ 2 ≤ ‖A X‖ ^ 2` for `X.toMatrix.rank ≤ r`. -/
theorem HasSymmRankRIP.le_norm_sq {A : SymmFrobenius n →ₗ[ℝ] E} {r : ℕ} {δ : ℝ}
    (h : HasSymmRankRIP A r δ) {X : SymmFrobenius n} (hX : X.toMatrix.rank ≤ r) :
    (1 - δ) * ‖X‖ ^ 2 ≤ ‖A X‖ ^ 2 := (h.2 X hX).1

/-- Upper squared-norm bound `‖A X‖ ^ 2 ≤ (1 + δ) * ‖X‖ ^ 2` for `X.toMatrix.rank ≤ r`. -/
theorem HasSymmRankRIP.norm_sq_le {A : SymmFrobenius n →ₗ[ℝ] E} {r : ℕ} {δ : ℝ}
    (h : HasSymmRankRIP A r δ) {X : SymmFrobenius n} (hX : X.toMatrix.rank ≤ r) :
    ‖A X‖ ^ 2 ≤ (1 + δ) * ‖X‖ ^ 2 := (h.2 X hX).2

/-- Absolute squared-norm distortion bound `|‖A X‖ ^ 2 - ‖X‖ ^ 2| ≤ δ * ‖X‖ ^ 2`. -/
theorem HasSymmRankRIP.abs_norm_sq_sub_le {A : SymmFrobenius n →ₗ[ℝ] E} {r : ℕ} {δ : ℝ}
    (h : HasSymmRankRIP A r δ) {X : SymmFrobenius n} (hX : X.toMatrix.rank ≤ r) :
    |‖A X‖ ^ 2 - ‖X‖ ^ 2| ≤ δ * ‖X‖ ^ 2 := (hasSymmRankRIP_iff_abs_sub_le.mp h).2 X hX

/-- Monotonicity of `Matrix.HasSymmRankRIP` in the rank bound and distortion constant. -/
theorem HasSymmRankRIP.mono {A : SymmFrobenius n →ₗ[ℝ] E} {r₁ r₂ : ℕ} {δ₁ δ₂ : ℝ}
    (h : HasSymmRankRIP A r₂ δ₁) (hr : r₁ ≤ r₂) (hδ : δ₁ ≤ δ₂) :
    HasSymmRankRIP A r₁ δ₂ :=
  ⟨h.1.trans hδ, fun X hX ↦
    let ⟨hL, hU⟩ := h.2 X (hX.trans hr)
    ⟨(mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans hL,
      hU.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))⟩⟩

/-- Every linear operator on `SymmFrobenius n` satisfies `HasSymmRankRIP` at rank `0`. -/
theorem HasSymmRankRIP.zero (A : SymmFrobenius n →ₗ[ℝ] E) {δ : ℝ} (hδ : 0 ≤ δ) :
    HasSymmRankRIP A 0 δ := ⟨hδ, fun X hX ↦ by
  simp [SymmFrobenius.toMatrix_eq_zero_iff.mp
    ((rank_eq_zero_iff_aux X.toMatrix).mp (Nat.eq_zero_of_le_zero hX))]⟩

/-- Every linear operator on `SymmFrobenius n` satisfies `HasSymmRankRIP` at rank `0` iff
`0 ≤ δ`. -/
theorem hasSymmRankRIP_zero_iff (A : SymmFrobenius n →ₗ[ℝ] E) {δ : ℝ} :
    HasSymmRankRIP A 0 δ ↔ 0 ≤ δ := ⟨fun h ↦ h.1, fun hδ ↦ HasSymmRankRIP.zero A hδ⟩

/-- Rank capping for `Matrix.HasSymmRankRIP`: `r` may be replaced by `min r (Fintype.card n)`. -/
theorem hasSymmRankRIP_min_iff (A : SymmFrobenius n →ₗ[ℝ] E) (r : ℕ) (δ : ℝ) :
    HasSymmRankRIP A r δ ↔ HasSymmRankRIP A (min r (Fintype.card n)) δ :=
  ⟨fun h ↦ h.mono (min_le_left _ _) le_rfl,
    fun h ↦ ⟨h.1, fun X hX ↦ h.2 X (le_min hX X.toMatrix.rank_le_card_height)⟩⟩

/-- Non-squared upper norm bound `‖A X‖ ≤ √(1 + δ) * ‖X‖` under `HasSymmRankRIP`. -/
theorem HasSymmRankRIP.norm_le {A : SymmFrobenius n →ₗ[ℝ] E} {r : ℕ} {δ : ℝ}
    (h : HasSymmRankRIP A r δ) {X : SymmFrobenius n} (hX : X.toMatrix.rank ≤ r) :
    ‖A X‖ ≤ √(1 + δ) * ‖X‖ :=
  (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp <| by
    rw [mul_pow, Real.sq_sqrt (by linarith [h.1])]; exact h.norm_sq_le hX

/-- Non-squared lower norm bound `√(1 - δ) * ‖X‖ ≤ ‖A X‖` under `HasSymmRankRIP`. -/
theorem HasSymmRankRIP.le_norm {A : SymmFrobenius n →ₗ[ℝ] E} {r : ℕ} {δ : ℝ}
    (h : HasSymmRankRIP A r δ) {X : SymmFrobenius n} (hX : X.toMatrix.rank ≤ r) :
    √(1 - δ) * ‖X‖ ≤ ‖A X‖ := by
  by_cases hδ : δ ≤ 1
  · refine (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp ?_
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hδ)]; exact h.le_norm_sq hX
  · rw [Real.sqrt_eq_zero'.mpr (by linarith), zero_mul]; exact norm_nonneg _

open scoped Matrix.Norms.Frobenius in
/-- Restriction of a full-matrix rank-RIP operator to `SymmFrobenius n` satisfies
`Matrix.HasSymmRankRIP` with the same rank and constant. -/
theorem HasSymmRankRIP.of_hasRankRIP {A : Matrix n n ℝ →ₗ[ℝ] E} {r : ℕ} {δ : ℝ}
    (h : HasRankRIP A r δ) : HasSymmRankRIP (A.comp SymmFrobenius.toMatrix) r δ :=
  ⟨h.1, fun X hX ↦ by simpa [SymmFrobenius.norm_toMatrix] using h.2 X.toMatrix hX⟩

/-- The canonical **symmetric rank-`r` restricted isometry constant** of
`A : SymmFrobenius n →ₗ[ℝ] E`, defined as `sInf {δ : ℝ | HasSymmRankRIP A r δ}`. -/
noncomputable def symmRankIsometryConstant (A : SymmFrobenius n →ₗ[ℝ] E) (r : ℕ) : ℝ :=
  sInf {δ : ℝ | HasSymmRankRIP A r δ}

/-- Definitional expansion of `Matrix.symmRankIsometryConstant`. -/
theorem symmRankIsometryConstant_def (A : SymmFrobenius n →ₗ[ℝ] E) (r : ℕ) :
    symmRankIsometryConstant A r = sInf {δ : ℝ | HasSymmRankRIP A r δ} := by rfl

/-- The admissible set `{δ | HasSymmRankRIP A r δ}` is closed in `ℝ`. -/
theorem isClosed_hasSymmRankRIP (A : SymmFrobenius n →ₗ[ℝ] E) (r : ℕ) :
    IsClosed {δ : ℝ | HasSymmRankRIP A r δ} := by
  rw [show {δ : ℝ | HasSymmRankRIP A r δ} =
      Set.Ici (0 : ℝ) ∩ ⋂ X : {X : SymmFrobenius n // X.toMatrix.rank ≤ r},
        ({δ : ℝ | (1 - δ) * ‖X.1‖ ^ 2 ≤ ‖A X.1‖ ^ 2} ∩
          {δ : ℝ | ‖A X.1‖ ^ 2 ≤ (1 + δ) * ‖X.1‖ ^ 2}) by
    ext δ; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ici, Set.mem_iInter,
      Subtype.forall, hasSymmRankRIP_iff]]
  exact isClosed_Ici.inter <| isClosed_iInter fun _ ↦
    (isClosed_le ((continuous_const.sub continuous_id).mul continuous_const) continuous_const).inter
      (isClosed_le continuous_const ((continuous_const.add continuous_id).mul continuous_const))

/-- The admissible set `{δ | HasSymmRankRIP A r δ}` is always nonempty. -/
theorem hasSymmRankRIP_set_nonempty (A : SymmFrobenius n →ₗ[ℝ] E) (r : ℕ) :
    {δ : ℝ | HasSymmRankRIP A r δ}.Nonempty :=
  let L := A.toContinuousLinearMap
  ⟨1 + ‖L‖ ^ 2, by positivity, fun X _ ↦
    ⟨(by nlinarith [sq_nonneg ‖L‖, sq_nonneg ‖X‖] :
        (1 - (1 + ‖L‖ ^ 2)) * ‖X‖ ^ 2 ≤ 0).trans (sq_nonneg _),
      ((pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm X) 2).trans_eq (mul_pow _ _ _)).trans
        (by nlinarith [sq_nonneg ‖X‖])⟩⟩

/-- `symmRankIsometryConstant A r` is the least element of `{δ | HasSymmRankRIP A r δ}`. -/
theorem isLeast_hasSymmRankRIP_symmRankIsometryConstant (A : SymmFrobenius n →ₗ[ℝ] E) (r : ℕ) :
    IsLeast {δ : ℝ | HasSymmRankRIP A r δ} (symmRankIsometryConstant A r) :=
  ⟨(isClosed_hasSymmRankRIP A r).csInf_mem (hasSymmRankRIP_set_nonempty A r) ⟨0, fun _ h ↦ h.1⟩,
    fun _ h ↦ csInf_le ⟨0, fun _ h ↦ h.1⟩ h⟩

/-- Attainment: `A` satisfies `HasSymmRankRIP A r (symmRankIsometryConstant A r)`. -/
theorem hasSymmRankRIP_symmRankIsometryConstant (A : SymmFrobenius n →ₗ[ℝ] E) (r : ℕ) :
    HasSymmRankRIP A r (symmRankIsometryConstant A r) :=
  (isLeast_hasSymmRankRIP_symmRankIsometryConstant A r).1

/-- Nonnegativity of `Matrix.symmRankIsometryConstant`. -/
theorem symmRankIsometryConstant_nonneg (A : SymmFrobenius n →ₗ[ℝ] E) (r : ℕ) :
    0 ≤ symmRankIsometryConstant A r := (hasSymmRankRIP_symmRankIsometryConstant A r).1

/-- Threshold equivalence: `symmRankIsometryConstant A r ≤ δ ↔ HasSymmRankRIP A r δ`. -/
theorem symmRankIsometryConstant_le_iff (A : SymmFrobenius n →ₗ[ℝ] E) (r : ℕ) {δ : ℝ} :
    symmRankIsometryConstant A r ≤ δ ↔ HasSymmRankRIP A r δ :=
  ⟨fun h ↦ (hasSymmRankRIP_symmRankIsometryConstant A r).mono le_rfl h,
    fun h ↦ (isLeast_hasSymmRankRIP_symmRankIsometryConstant A r).2 h⟩

/-- Monotonicity of `symmRankIsometryConstant A` in the rank bound `r`. -/
theorem monotone_symmRankIsometryConstant (A : SymmFrobenius n →ₗ[ℝ] E) :
    Monotone (symmRankIsometryConstant A) := fun _ _ hr ↦
  (symmRankIsometryConstant_le_iff A _).mpr
    ((hasSymmRankRIP_symmRankIsometryConstant A _).mono hr le_rfl)

/-- At `r = 0`, the symmetric rank-restricted isometry constant vanishes identically. -/
@[simp]
theorem symmRankIsometryConstant_zero (A : SymmFrobenius n →ₗ[ℝ] E) :
    symmRankIsometryConstant A 0 = 0 :=
  le_antisymm ((symmRankIsometryConstant_le_iff A 0).mpr (HasSymmRankRIP.zero A le_rfl))
    (symmRankIsometryConstant_nonneg A 0)

/-- Kernel triviality on low-rank symmetric matrices when `HasSymmRankRIP A r δ` (`δ < 1`). -/
theorem HasSymmRankRIP.eq_zero_of_apply_eq_zero {A : SymmFrobenius n →ₗ[ℝ] E} {r : ℕ} {δ : ℝ}
    (h : HasSymmRankRIP A r δ) (hδ : δ < 1) {X : SymmFrobenius n} (hr : X.toMatrix.rank ≤ r)
    (hAX : A X = 0) : X = 0 := by
  have hle := h.le_norm_sq hr; rw [hAX, norm_zero, zero_pow two_ne_zero] at hle
  by_contra hX0
  linarith [mul_pos (sub_pos.mpr hδ) (sq_pos_of_pos (norm_pos_iff.mpr hX0))]

/-- Injectivity on pairs `X, X'` with `X.toMatrix.rank + X'.toMatrix.rank ≤ r` when `δ < 1`. -/
theorem HasSymmRankRIP.eq_of_apply_eq {A : SymmFrobenius n →ₗ[ℝ] E} {r : ℕ} {δ : ℝ}
    (h : HasSymmRankRIP A r δ) (hδ : δ < 1) {X X' : SymmFrobenius n}
    (hr : X.toMatrix.rank + X'.toMatrix.rank ≤ r) (hA : A X = A X') : X = X' :=
  sub_eq_zero.mp <| h.eq_zero_of_apply_eq_zero hδ
    (by rw [map_sub]; exact (rank_sub_le_aux X.toMatrix X'.toMatrix).trans hr)
    (by rw [map_sub, hA, sub_self])

end SymmRankRIP

section SymmRankRIPInner

open scoped InnerProductSpace

variable {n E : Type*} [Fintype n] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Candès–Plan symmetric bilinear polarization bound**: if `HasSymmRankRIP A (r₁ + r₂) δ`,
`X.toMatrix.rank ≤ r₁`, and `X'.toMatrix.rank ≤ r₂`, then
`|⟪A X, A X'⟫_ℝ - ⟪X, X'⟫_ℝ| ≤ δ * ‖X‖ * ‖X'‖`. -/
theorem HasSymmRankRIP.abs_inner_sub_inner_le {A : SymmFrobenius n →ₗ[ℝ] E} {r₁ r₂ : ℕ} {δ : ℝ}
    (h : HasSymmRankRIP A (r₁ + r₂) δ) {X X' : SymmFrobenius n}
    (hr : X.toMatrix.rank ≤ r₁) (hr' : X'.toMatrix.rank ≤ r₂) :
    |⟪A X, A X'⟫_ℝ - ⟪X, X'⟫_ℝ| ≤ δ * ‖X‖ * ‖X'‖ := by
  by_cases hX : X = 0; · simp [hX]
  by_cases hX' : X' = 0; · simp [hX']
  have hn1 : 0 < ‖X‖ := norm_pos_iff.mpr hX
  have hn2 : 0 < ‖X'‖ := norm_pos_iff.mpr hX'
  let U : SymmFrobenius n := ‖X‖⁻¹ • X
  let V : SymmFrobenius n := ‖X'‖⁻¹ • X'
  have hU1 : ‖U‖ = 1 := by simp [U, norm_smul, inv_mul_cancel₀ hn1.ne']
  have hV1 : ‖V‖ = 1 := by simp [V, norm_smul, inv_mul_cancel₀ hn2.ne']
  have hrU : U.toMatrix.rank ≤ r₁ := by
    simpa [U, map_smul] using (rank_smul_le_aux ‖X‖⁻¹ X.toMatrix).trans hr
  have hrV : V.toMatrix.rank ≤ r₂ := by
    simpa [V, map_smul] using (rank_smul_le_aux ‖X'‖⁻¹ X'.toMatrix).trans hr'
  have hr_add : (U + V).toMatrix.rank ≤ r₁ + r₂ := by
    rw [map_add]; exact (rank_add_le_aux U.toMatrix V.toMatrix).trans (Nat.add_le_add hrU hrV)
  have hr_sub : (U - V).toMatrix.rank ≤ r₁ + r₂ := by
    rw [map_sub]; exact (rank_sub_le_aux U.toMatrix V.toMatrix).trans (Nat.add_le_add hrU hrV)
  have hpol : 4 * (⟪A U, A V⟫_ℝ - ⟪U, V⟫_ℝ) =
      (‖A (U + V)‖ ^ 2 - ‖U + V‖ ^ 2) - (‖A (U - V)‖ ^ 2 - ‖U - V‖ ^ 2) := by
    rw [map_add, map_sub, norm_add_sq_real, norm_sub_sq_real, norm_add_sq_real, norm_sub_sq_real]
    ring
  have hpar : ‖U + V‖ ^ 2 + ‖U - V‖ ^ 2 = 4 := by
    rw [norm_add_sq_real, norm_sub_sq_real, hU1, hV1]; ring
  have hUV : |⟪A U, A V⟫_ℝ - ⟪U, V⟫_ℝ| ≤ δ := by
    have h4 : (4 : ℝ) * |⟪A U, A V⟫_ℝ - ⟪U, V⟫_ℝ| ≤ 4 * δ := calc
      (4 : ℝ) * |⟪A U, A V⟫_ℝ - ⟪U, V⟫_ℝ|
          = |(4 : ℝ) * (⟪A U, A V⟫_ℝ - ⟪U, V⟫_ℝ)| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        _ = |(‖A (U + V)‖ ^ 2 - ‖U + V‖ ^ 2) - (‖A (U - V)‖ ^ 2 - ‖U - V‖ ^ 2)| := by rw [hpol]
        _ ≤ |‖A (U + V)‖ ^ 2 - ‖U + V‖ ^ 2| + |‖A (U - V)‖ ^ 2 - ‖U - V‖ ^ 2| := abs_sub _ _
        _ ≤ δ * ‖U + V‖ ^ 2 + δ * ‖U - V‖ ^ 2 :=
            add_le_add (h.abs_norm_sq_sub_le hr_add) (h.abs_norm_sq_sub_le hr_sub)
        _ = 4 * δ := by rw [← mul_add, hpar]; ring
    linarith
  have hscale : ⟪A X, A X'⟫_ℝ - ⟪X, X'⟫_ℝ = (‖X‖ * ‖X'‖) * (⟪A U, A V⟫_ℝ - ⟪U, V⟫_ℝ) := by
    dsimp only [U, V]; rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right]; field_simp [hn1.ne', hn2.ne']
  rw [hscale, abs_mul, abs_of_nonneg (mul_nonneg hn1.le hn2.le)]
  exact (mul_le_mul_of_nonneg_left hUV (mul_nonneg hn1.le hn2.le)).trans_eq (by ring)

/-- **Candès–Plan symmetric orthogonality bound**: if `HasSymmRankRIP A (r₁ + r₂) δ`,
`X.toMatrix.rank ≤ r₁`, `X'.toMatrix.rank ≤ r₂`, and `⟪X, X'⟫_ℝ = 0`, then
`|⟪A X, A X'⟫_ℝ| ≤ δ * ‖X‖ * ‖X'‖`. -/
theorem HasSymmRankRIP.abs_inner_le_of_inner_eq_zero {A : SymmFrobenius n →ₗ[ℝ] E}
    {r₁ r₂ : ℕ} {δ : ℝ} (h : HasSymmRankRIP A (r₁ + r₂) δ) {X X' : SymmFrobenius n}
    (hr : X.toMatrix.rank ≤ r₁) (hr' : X'.toMatrix.rank ≤ r₂) (h0 : ⟪X, X'⟫_ℝ = 0) :
    |⟪A X, A X'⟫_ℝ| ≤ δ * ‖X‖ * ‖X'‖ := by
  simpa only [h0, sub_zero] using h.abs_inner_sub_inner_le hr hr'

/-- Adjoint residual pairing bound: when `E` is finite-dimensional and
`HasSymmRankRIP A (r₁ + r₂) δ`, `Z₁.toMatrix.rank ≤ r₁`, and `Z₂.toMatrix.rank ≤ r₂`,
`|⟪Z₁ - A.adjoint (A Z₁), Z₂⟫_ℝ| ≤ δ * ‖Z₁‖ * ‖Z₂‖`. -/
theorem HasSymmRankRIP.abs_inner_id_sub_adjoint_comp_le [FiniteDimensional ℝ E]
    {A : SymmFrobenius n →ₗ[ℝ] E} {r₁ r₂ : ℕ} {δ : ℝ} (h : HasSymmRankRIP A (r₁ + r₂) δ)
    {Z₁ Z₂ : SymmFrobenius n} (hr₁ : Z₁.toMatrix.rank ≤ r₁) (hr₂ : Z₂.toMatrix.rank ≤ r₂) :
    |⟪Z₁ - A.adjoint (A Z₁), Z₂⟫_ℝ| ≤ δ * ‖Z₁‖ * ‖Z₂‖ := by
  rw [inner_sub_left, LinearMap.adjoint_inner_left, ← abs_neg, neg_sub]
  exact h.abs_inner_sub_inner_le hr₁ hr₂

end SymmRankRIPInner

/-! ### 3. Rank-One Symmetric Orthogonal Projections -/

namespace SymmFrobenius

section RankOneProj

open scoped InnerProductSpace

variable {n : Type*} [Fintype n]

/-- Orthogonal projection in `Matrix.SymmFrobenius n` onto the line spanned by `outerSelf w`. -/
noncomputable def rankOneProj (w : EuclideanSpace ℝ n) : SymmFrobenius n →ₗ[ℝ] SymmFrobenius n where
  toFun Z := ⟪outerSelf w, Z⟫_ℝ • outerSelf w
  map_add' X Y := by rw [inner_add_right, add_smul]
  map_smul' c X := by rw [real_inner_smul_right, smul_smul, RingHom.id_apply]

/-- Definitional expansion of `Matrix.SymmFrobenius.rankOneProj` as a map. -/
theorem rankOneProj_def (w : EuclideanSpace ℝ n) :
    (rankOneProj w : SymmFrobenius n → SymmFrobenius n) =
      fun Z ↦ ⟪outerSelf w, Z⟫_ℝ • outerSelf w := by rfl

/-- Applying `Matrix.SymmFrobenius.rankOneProj w` to `Z` yields
`⟪outerSelf w, Z⟫_ℝ • outerSelf w`. -/
@[simp, grind =]
theorem rankOneProj_apply (w : EuclideanSpace ℝ n) (Z : SymmFrobenius n) :
    rankOneProj w Z = ⟪outerSelf w, Z⟫_ℝ • outerSelf w := by rfl

/-- Complementary orthogonal projection `Z ↦ Z - rankOneProj w Z` in `Matrix.SymmFrobenius n`. -/
noncomputable def rankOneProjCompl (w : EuclideanSpace ℝ n) :
    SymmFrobenius n →ₗ[ℝ] SymmFrobenius n := LinearMap.id - rankOneProj w

/-- Definitional expansion of `Matrix.SymmFrobenius.rankOneProjCompl`. -/
theorem rankOneProjCompl_def (w : EuclideanSpace ℝ n) :
    rankOneProjCompl w = LinearMap.id - rankOneProj w := by rfl

/-- Applying `Matrix.SymmFrobenius.rankOneProjCompl w` to `Z` yields `Z - rankOneProj w Z`. -/
@[simp, grind =]
theorem rankOneProjCompl_apply (w : EuclideanSpace ℝ n) (Z : SymmFrobenius n) :
    rankOneProjCompl w Z = Z - rankOneProj w Z := by rfl

/-- Orthogonal decomposition `rankOneProj w Z + rankOneProjCompl w Z = Z`. -/
theorem rankOneProj_add_rankOneProjCompl (w : EuclideanSpace ℝ n) (Z : SymmFrobenius n) :
    rankOneProj w Z + rankOneProjCompl w Z = Z := by
  simp only [rankOneProjCompl_apply, add_sub_cancel]

/-- For unit `w` (`‖w‖ = 1`), `outerSelf w` is orthogonal to `rankOneProjCompl w Z`. -/
theorem inner_outerSelf_rankOneProjCompl {w : EuclideanSpace ℝ n} (hw : ‖w‖ = 1)
    (Z : SymmFrobenius n) : ⟪outerSelf w, rankOneProjCompl w Z⟫_ℝ = 0 := by
  rw [rankOneProjCompl_apply, rankOneProj_apply, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_outerSelf, hw]; simp

/-- For unit `w` (`‖w‖ = 1`), `rankOneProj w X` is orthogonal to `rankOneProjCompl w Z`. -/
theorem inner_rankOneProj_rankOneProjCompl {w : EuclideanSpace ℝ n} (hw : ‖w‖ = 1)
    (X Z : SymmFrobenius n) : ⟪rankOneProj w X, rankOneProjCompl w Z⟫_ℝ = 0 := by
  rw [rankOneProj_apply, real_inner_smul_left, inner_outerSelf_rankOneProjCompl hw Z, mul_zero]

/-- Pythagorean squared-norm identity for `rankOneProj` and `rankOneProjCompl` when `‖w‖ = 1`. -/
theorem norm_sq_eq_norm_sq_rankOneProj_add {w : EuclideanSpace ℝ n} (hw : ‖w‖ = 1)
    (Z : SymmFrobenius n) : ‖Z‖ ^ 2 = ‖rankOneProj w Z‖ ^ 2 + ‖rankOneProjCompl w Z‖ ^ 2 := by
  conv_lhs => rw [← rankOneProj_add_rankOneProjCompl w Z]
  rw [norm_add_sq_real, inner_rankOneProj_rankOneProjCompl hw Z Z]; ring

/-- `rankOneProjCompl w` is a contraction when `‖w‖ = 1`: `‖rankOneProjCompl w Z‖ ≤ ‖Z‖`. -/
theorem norm_rankOneProjCompl_le {w : EuclideanSpace ℝ n} (hw : ‖w‖ = 1) (Z : SymmFrobenius n) :
    ‖rankOneProjCompl w Z‖ ≤ ‖Z‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [norm_sq_eq_norm_sq_rankOneProj_add hw Z]; linarith [sq_nonneg ‖rankOneProj w Z‖]

/-- Every image of `rankOneProj w` has matrix rank at most `1`. -/
theorem rank_rankOneProj_le_one (w : EuclideanSpace ℝ n) (Z : SymmFrobenius n) :
    (rankOneProj w Z).toMatrix.rank ≤ 1 := by
  rw [rankOneProj_apply, map_smul, toMatrix_outerSelf]
  exact (rank_smul_le_aux _ _).trans (Matrix.rank_vecMulVec_le _ _)

/-- Rank bound for `rankOneProjCompl w`:
`(rankOneProjCompl w Z).toMatrix.rank ≤ Z.toMatrix.rank + 1`. -/
theorem rank_rankOneProjCompl_le (w : EuclideanSpace ℝ n) (Z : SymmFrobenius n) :
    (rankOneProjCompl w Z).toMatrix.rank ≤ Z.toMatrix.rank + 1 := by
  rw [rankOneProjCompl_apply, map_sub]
  exact (rank_sub_le_aux Z.toMatrix _).trans
    (Nat.add_le_add_left (rank_rankOneProj_le_one w Z) _)

/-- Idempotence of `rankOneProj w` when `‖w‖ = 1`. -/
theorem rankOneProj_idem {w : EuclideanSpace ℝ n} (hw : ‖w‖ = 1) (Z : SymmFrobenius n) :
    rankOneProj w (rankOneProj w Z) = rankOneProj w Z := by
  rw [rankOneProj_apply, rankOneProj_apply, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_outerSelf, hw]; simp

/-- Idempotence of `rankOneProjCompl w` when `‖w‖ = 1`. -/
theorem rankOneProjCompl_idem {w : EuclideanSpace ℝ n} (hw : ‖w‖ = 1) (Z : SymmFrobenius n) :
    rankOneProjCompl w (rankOneProjCompl w Z) = rankOneProjCompl w Z := by
  rw [rankOneProjCompl_apply, rankOneProj_apply, inner_outerSelf_rankOneProjCompl hw Z,
    zero_smul, sub_zero]

/-- Symmetry of `rankOneProj w` with respect to the Frobenius inner product. -/
theorem inner_rankOneProj_self (w : EuclideanSpace ℝ n) (X Y : SymmFrobenius n) :
    ⟪rankOneProj w X, Y⟫_ℝ = ⟪X, rankOneProj w Y⟫_ℝ := by
  rw [rankOneProj_apply, rankOneProj_apply, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm X (outerSelf w)]; ring

/-- Symmetry of `rankOneProjCompl w` with respect to the Frobenius inner product. -/
theorem inner_rankOneProjCompl_self (w : EuclideanSpace ℝ n) (X Y : SymmFrobenius n) :
    ⟪rankOneProjCompl w X, Y⟫_ℝ = ⟪X, rankOneProjCompl w Y⟫_ℝ := by
  simp only [rankOneProjCompl_apply, inner_sub_left, inner_sub_right, inner_rankOneProj_self]

/-- `rankOneProj w` is a symmetric linear operator on `Matrix.SymmFrobenius n`. -/
theorem isSymmetric_rankOneProj (w : EuclideanSpace ℝ n) : (rankOneProj w).IsSymmetric :=
  inner_rankOneProj_self w

/-- `rankOneProjCompl w` is a symmetric linear operator on `Matrix.SymmFrobenius n`. -/
theorem isSymmetric_rankOneProjCompl (w : EuclideanSpace ℝ n) : (rankOneProjCompl w).IsSymmetric :=
  inner_rankOneProjCompl_self w

/-- `rankOneProj w` is self-adjoint in `End ℝ (Matrix.SymmFrobenius n)`. -/
theorem isSelfAdjoint_rankOneProj (w : EuclideanSpace ℝ n) : IsSelfAdjoint (rankOneProj w) :=
  (LinearMap.isSymmetric_iff_isSelfAdjoint _).mp (isSymmetric_rankOneProj w)

/-- `rankOneProjCompl w` is self-adjoint in `End ℝ (Matrix.SymmFrobenius n)`. -/
theorem isSelfAdjoint_rankOneProjCompl (w : EuclideanSpace ℝ n) :
    IsSelfAdjoint (rankOneProjCompl w) :=
  (LinearMap.isSymmetric_iff_isSelfAdjoint _).mp (isSymmetric_rankOneProjCompl w)

end RankOneProj

end SymmFrobenius

/-! ### 4. Adjoint Column-Block, Spectral Norm, and Rank-1 Projection RIP Consequences -/

section AdjointAndSpectralConsequences

open scoped Matrix.Norms.Frobenius InnerProductSpace

/-- **Adjoint column-block Frobenius bound**: if `A` satisfies `HasSymmRankRIP A (r + 2 * |p|) δ`,
`V : Matrix n p ℝ` has orthonormal columns (`Vᵀ * V = 1`), and `Z.toMatrix.rank ≤ r`, then
`‖(Z - A.adjoint (A Z)).toMatrix * V‖ ≤ δ * ‖Z‖` in the Frobenius norm. -/
theorem HasSymmRankRIP.frobenius_norm_id_sub_adjoint_comp_mul_le {n E p : Type*}
    [Fintype n] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype p] [DecidableEq p] {A : SymmFrobenius n →ₗ[ℝ] E} {r : ℕ} {δ : ℝ}
    (hA : HasSymmRankRIP A (r + 2 * Fintype.card p) δ) {V : Matrix n p ℝ} (hV : Vᵀ * V = 1)
    {Z : SymmFrobenius n} (hr : Z.toMatrix.rank ≤ r) :
    ‖(Z - A.adjoint (A Z)).toMatrix * V‖ ≤ δ * ‖Z‖ := by
  let M : Matrix n n ℝ := (Z - A.adjoint (A Z)).toMatrix
  let W : Matrix n p ℝ := M * V
  let B : Matrix n n ℝ := W * Vᵀ
  have hYsymm : ((1 / 2 : ℝ) • (B + Bᵀ)).IsSymm := by
    ext i j; simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  let Y : SymmFrobenius n := SymmFrobenius.ofIsSymm ((1 / 2 : ℝ) • (B + Bᵀ)) hYsymm
  have hB_rank : B.rank ≤ Fintype.card p :=
    (Matrix.rank_mul_le_right W Vᵀ).trans Vᵀ.rank_le_card_height
  have hY_rank : Y.toMatrix.rank ≤ 2 * Fintype.card p := by
    rw [SymmFrobenius.toMatrix_ofIsSymm]
    refine (rank_smul_le_aux _ _).trans ((rank_add_le_aux B Bᵀ).trans ?_)
    rw [Matrix.rank_transpose]; omega
  have hY_norm : ‖Y‖ ≤ ‖W‖ := by
    rw [← SymmFrobenius.norm_toMatrix Y, SymmFrobenius.toMatrix_ofIsSymm, norm_smul,
      Real.norm_of_nonneg (by norm_num)]
    calc (1 / 2 : ℝ) * ‖B + Bᵀ‖ ≤ (1 / 2 : ℝ) * (‖B‖ + ‖Bᵀ‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le B Bᵀ) (by norm_num)
      _ = ‖W‖ := by
          rw [Matrix.frobenius_norm_transpose,
            frobenius_norm_mul_transpose_of_transpose_mul_self hV]
          ring
  have hM_symm : Mᵀ = M := (Z - A.adjoint (A Z)).transpose_toMatrix
  have htr_Bt : (M * Bᵀ).trace = (M * B).trace := calc
    (M * Bᵀ).trace = ((M * Bᵀ)ᵀ).trace := (Matrix.trace_transpose _).symm
    _ = (B * M).trace := by rw [Matrix.transpose_mul, Matrix.transpose_transpose, hM_symm]
    _ = (M * B).trace := Matrix.trace_mul_comm B M
  have hMB : (M * B).trace = ‖W‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    calc (M * B).trace = (Vᵀ * (M * W)).trace := by
          change (M * (W * Vᵀ)).trace = _; rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = (Wᵀ * W).trace := by simp only [W, Matrix.transpose_mul, hM_symm, Matrix.mul_assoc]
  have hinner_eq : ⟪Z - A.adjoint (A Z), Y⟫_ℝ = ‖W‖ ^ 2 := by
    rw [SymmFrobenius.inner_eq_trace_mul, SymmFrobenius.toMatrix_ofIsSymm]
    change (M * ((1 / 2 : ℝ) • (B + Bᵀ))).trace = ‖W‖ ^ 2
    rw [Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add, htr_Bt, smul_eq_mul,
      hMB]; ring
  have hbound : ‖W‖ ^ 2 ≤ δ * ‖Z‖ * ‖W‖ :=
    (calc ‖W‖ ^ 2 = ⟪Z - A.adjoint (A Z), Y⟫_ℝ := hinner_eq.symm
        _ ≤ |⟪Z - A.adjoint (A Z), Y⟫_ℝ| := le_abs_self _
        _ ≤ δ * ‖Z‖ * ‖Y‖ := hA.abs_inner_id_sub_adjoint_comp_le hr hY_rank).trans
      (mul_le_mul_of_nonneg_left hY_norm (mul_nonneg hA.nonneg (norm_nonneg Z)))
  by_cases hW : ‖W‖ = 0
  · rw [hW]; exact mul_nonneg hA.nonneg (norm_nonneg Z)
  · have hWpos : 0 < ‖W‖ := lt_of_le_of_ne (norm_nonneg W) (Ne.symm hW)
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : 0 ≤ ‖W‖) (inv_nonneg.mpr hWpos.le),
      mul_inv_cancel₀ hW]

/-- **Adjoint residual spectral-norm bound**: if `HasSymmRankRIP A (r + 2) δ` and
`Z.toMatrix.rank ≤ r`, then `spectralNorm (Z - A.adjoint (A Z)).toMatrix ≤ δ * ‖Z‖`. -/
theorem HasSymmRankRIP.spectralNorm_id_sub_adjoint_comp_le {n E : Type*}
    [Fintype n] [DecidableEq n] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {A : SymmFrobenius n →ₗ[ℝ] E} {r : ℕ} {δ : ℝ}
    (hA : HasSymmRankRIP A (r + 2) δ) {Z : SymmFrobenius n} (hr : Z.toMatrix.rank ≤ r) :
    spectralNorm (Z - A.adjoint (A Z)).toMatrix ≤ δ * ‖Z‖ := by
  let M : Matrix n n ℝ := (Z - A.adjoint (A Z)).toMatrix
  have hunit : ∀ v : EuclideanSpace ℝ n, ‖v‖ = 1 → ‖M.toEuclideanLin v‖ ≤ δ * ‖Z‖ := by
    intro v hv
    let V : Matrix n (Fin 1) ℝ := Matrix.replicateCol (Fin 1) v.ofLp
    have hV : Vᵀ * V = 1 := by
      ext i j; fin_cases i; fin_cases j
      simp only [V, Matrix.mul_apply, Matrix.transpose_apply, Matrix.replicateCol_apply,
        Matrix.one_apply_eq]
      rw [show (∑ k : n, v.ofLp k * v.ofLp k) = ‖v‖ ^ 2 by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Finset.sum_congr rfl fun k _ ↦ (sq (v.ofLp k)).symm, hv, one_pow]
    have hnorm : ‖M.toEuclideanLin v‖ = ‖M * V‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [EuclideanSpace.real_norm_sq_eq, ← real_inner_self_eq_norm_sq,
          Matrix.frobenius_real_inner_eq_sum_mul]
        simp only [Fin.sum_univ_one, V, Matrix.mul_apply, Matrix.replicateCol_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change ((M.toEuclideanLin v).ofLp i) ^ 2 = (∑ j : n, M i j * v.ofLp j) * _
        rw [show (M.toEuclideanLin v).ofLp i = ∑ j : n, M i j * v.ofLp j from rfl, sq]
    rw [hnorm]
    exact (by simpa using hA : HasSymmRankRIP A (r + 2 * Fintype.card (Fin 1))
      δ).frobenius_norm_id_sub_adjoint_comp_mul_le hV hr
  refine (spectralNorm_le_iff (mul_nonneg hA.nonneg (norm_nonneg Z))).mpr fun x ↦ ?_
  by_cases hx : x = 0; · simp [hx]
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hv := hunit (‖x‖⁻¹ • x) (by simp [norm_smul, inv_mul_cancel₀ hnx.ne'])
  rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx.le)] at hv
  calc ‖M.toEuclideanLin x‖ = ‖x‖ * (‖x‖⁻¹ * ‖M.toEuclideanLin x‖) := by field_simp [hnx.ne']
    _ ≤ ‖x‖ * (δ * ‖Z‖) := mul_le_mul_of_nonneg_left hv hnx.le
    _ = δ * ‖Z‖ * ‖x‖ := by ring

/-- **Rank-one complementary projection RIP bound**: if `HasSymmRankRIP A (r + 2) δ`,
`Z.toMatrix.rank ≤ r`, and `‖w‖ = 1`, then
`|⟪A (SymmFrobenius.outerSelf w), A (SymmFrobenius.rankOneProjCompl w Z)⟫_ℝ| ≤ δ * ‖Z‖`. -/
theorem HasSymmRankRIP.abs_inner_rankOneProjCompl_le {n E : Type*} [Fintype n]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A : SymmFrobenius n →ₗ[ℝ] E} {r : ℕ}
    {δ : ℝ} (hA : HasSymmRankRIP A (r + 2) δ) {w : EuclideanSpace ℝ n} (hw : ‖w‖ = 1)
    {Z : SymmFrobenius n} (hr : Z.toMatrix.rank ≤ r) :
    |⟪A (SymmFrobenius.outerSelf w), A (SymmFrobenius.rankOneProjCompl w Z)⟫_ℝ| ≤ δ * ‖Z‖ := by
  have hr1 : (SymmFrobenius.outerSelf w).toMatrix.rank ≤ 1 := by
    rw [SymmFrobenius.toMatrix_outerSelf]; exact Matrix.rank_vecMulVec_le _ _
  have hr2 : (SymmFrobenius.rankOneProjCompl w Z).toMatrix.rank ≤ r + 1 :=
    (SymmFrobenius.rank_rankOneProjCompl_le w Z).trans (Nat.add_le_add_right hr 1)
  have hle := (by rwa [show 1 + (r + 1) = r + 2 by omega] :
    HasSymmRankRIP A (1 + (r + 1)) δ).abs_inner_le_of_inner_eq_zero hr1 hr2
    (SymmFrobenius.inner_outerSelf_rankOneProjCompl hw Z)
  rw [SymmFrobenius.norm_outerSelf, hw, one_pow, mul_one] at hle
  exact hle.trans
    (mul_le_mul_of_nonneg_left (SymmFrobenius.norm_rankOneProjCompl_le hw Z) hA.nonneg)

end AdjointAndSpectralConsequences

/-! ### 5. Concrete Nontrivial Witnesses -/

section Witnesses

open scoped Matrix.Norms.Frobenius InnerProductSpace

private lemma norm_single_zero_fin_two :
    ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp

/-- The identity operator on `SymmFrobenius n` satisfies `HasSymmRankRIP` for every `r`, `δ ≥ 0`.
-/
theorem hasSymmRankRIP_id {n : Type*} [Fintype n] (r : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    HasSymmRankRIP (LinearMap.id : SymmFrobenius n →ₗ[ℝ] SymmFrobenius n) r δ :=
  ⟨hδ, fun X _ ↦ by
    simp only [LinearMap.id_apply]
    exact ⟨by nlinarith [sq_nonneg ‖X‖], by nlinarith [sq_nonneg ‖X‖]⟩⟩

/-- The identity operator on `SymmFrobenius n` has symmetric rank-RIP constant `0`. -/
@[simp]
theorem symmRankIsometryConstant_id {n : Type*} [Fintype n] (r : ℕ) :
    symmRankIsometryConstant (LinearMap.id : SymmFrobenius n →ₗ[ℝ] SymmFrobenius n) r = 0 :=
  le_antisymm ((symmRankIsometryConstant_le_iff _ r).mpr (hasSymmRankRIP_id r le_rfl))
    (symmRankIsometryConstant_nonneg _ r)

/-- On `SymmFrobenius (Fin 2)`, the zero linear map fails `HasSymmRankRIP` for `r ≥ 1`, `δ < 1`. -/
theorem not_hasSymmRankRIP_zero_fin_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} (hr : 1 ≤ r) {δ : ℝ} (hδ : δ < 1) :
    ¬ HasSymmRankRIP (0 : SymmFrobenius (Fin 2) →ₗ[ℝ] E) r δ := by
  intro hRIP
  let X₀ : SymmFrobenius (Fin 2) := SymmFrobenius.outerSelf (EuclideanSpace.single 0 1)
  have hle := hRIP.le_norm_sq (X := X₀) (by
    rw [SymmFrobenius.toMatrix_outerSelf]; exact (Matrix.rank_vecMulVec_le _ _).trans hr)
  simp only [LinearMap.zero_apply, norm_zero, zero_pow two_ne_zero, X₀,
    SymmFrobenius.norm_outerSelf, norm_single_zero_fin_two, one_pow, mul_one] at hle
  linarith

/-- On `SymmFrobenius (Fin 2)`, the zero linear map has `symmRankIsometryConstant = 1` (`r ≥ 1`).
-/
theorem symmRankIsometryConstant_zero_fin_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} (hr : 1 ≤ r) :
    symmRankIsometryConstant (0 : SymmFrobenius (Fin 2) →ₗ[ℝ] E) r = 1 :=
  le_antisymm ((symmRankIsometryConstant_le_iff _ r).mpr ⟨zero_le_one, fun X _ ↦ by
    simp only [LinearMap.zero_apply, norm_zero, zero_pow two_ne_zero, sub_self, zero_mul, le_refl,
      true_and]; positivity⟩)
    (by_contra fun hlt ↦ not_hasSymmRankRIP_zero_fin_two hr (not_le.mp hlt)
      (hasSymmRankRIP_symmRankIsometryConstant _ r))

/-- Symmetrization `(X + Xᵀ) / 2` always yields a symmetric matrix. -/
theorem isSymm_symmetrize {n : Type*} (X : Matrix n n ℝ) : ((2⁻¹ : ℝ) • (X + Xᵀ)).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring

/-- Orthogonal projection `X ↦ (X + Xᵀ) / 2` from `Matrix n n ℝ` onto `Matrix.SymmFrobenius n`. -/
noncomputable def symmetrizeMap {n : Type*} : Matrix n n ℝ →ₗ[ℝ] SymmFrobenius n where
  toFun X := SymmFrobenius.ofIsSymm ((2⁻¹ : ℝ) • (X + Xᵀ)) (isSymm_symmetrize X)
  map_add' X Y := by
    ext i j; simp only [SymmFrobenius.toMatrix_ofIsSymm, Matrix.add_apply, Matrix.smul_apply,
      Matrix.transpose_apply, smul_eq_mul, map_add]; ring
  map_smul' c X := by
    ext i j; simp only [SymmFrobenius.toMatrix_ofIsSymm, Matrix.smul_apply, Matrix.add_apply,
      Matrix.transpose_apply, smul_eq_mul, map_smul, RingHom.id_apply]; ring

/-- Definitional expansion of `Matrix.symmetrizeMap` as a map. -/
theorem symmetrizeMap_def {n : Type*} :
    (symmetrizeMap (n := n) : Matrix n n ℝ → SymmFrobenius n) =
      fun X ↦ SymmFrobenius.ofIsSymm ((2⁻¹ : ℝ) • (X + Xᵀ)) (isSymm_symmetrize X) := by rfl

/-- Applying `Matrix.symmetrizeMap` to `X` yields the symmetric part `(2⁻¹ : ℝ) • (X + Xᵀ)`. -/
@[simp, grind =]
theorem symmetrizeMap_apply {n : Type*} (X : Matrix n n ℝ) : symmetrizeMap X =
    SymmFrobenius.ofIsSymm ((2⁻¹ : ℝ) • (X + Xᵀ)) (isSymm_symmetrize X) := by rfl

/-- Restricting `symmetrizeMap` to `SymmFrobenius n` is the identity. -/
theorem symmetrizeMap_toMatrix {n : Type*} (X : SymmFrobenius n) :
    symmetrizeMap X.toMatrix = X := by
  ext i j; simp only [symmetrizeMap_apply, SymmFrobenius.toMatrix_ofIsSymm, Matrix.smul_apply,
    Matrix.add_apply, Matrix.transpose_apply, X.toMatrix_apply_comm j i, smul_eq_mul]; ring

/-- Separation witness (symmetric side): `symmetrizeMap.comp SymmFrobenius.toMatrix` satisfies
`HasSymmRankRIP` with constant `0` for every rank `r`. -/
theorem hasSymmRankRIP_symmetrizeMap_comp_toMatrix {n : Type*} [Fintype n] (r : ℕ) :
    HasSymmRankRIP (symmetrizeMap.comp SymmFrobenius.toMatrix :
      SymmFrobenius n →ₗ[ℝ] SymmFrobenius n) r 0 := by
  rw [show (symmetrizeMap.comp SymmFrobenius.toMatrix : SymmFrobenius n →ₗ[ℝ] SymmFrobenius n) =
    LinearMap.id from LinearMap.ext symmetrizeMap_toMatrix]
  exact hasSymmRankRIP_id r le_rfl

/-- Separation witness (symmetric side): `symmRankIsometryConstant` of
`symmetrizeMap.comp SymmFrobenius.toMatrix` is `0` for every `r`. -/
theorem symmRankIsometryConstant_symmetrizeMap_comp_toMatrix {n : Type*} [Fintype n] (r : ℕ) :
    symmRankIsometryConstant (symmetrizeMap.comp SymmFrobenius.toMatrix :
      SymmFrobenius n →ₗ[ℝ] SymmFrobenius n) r = 0 :=
  le_antisymm
    ((symmRankIsometryConstant_le_iff _ r).mpr (hasSymmRankRIP_symmetrizeMap_comp_toMatrix r))
    (symmRankIsometryConstant_nonneg _ r)

/-- Separation witness (full-matrix side): on `Matrix (Fin 2) (Fin 2) ℝ`, `symmetrizeMap` fails
`HasRankRIP` for every `r ≥ 2` and `δ < 1`. -/
theorem not_hasRankRIP_symmetrizeMap_fin_two {r : ℕ} (hr : 2 ≤ r) {δ : ℝ} (hδ : δ < 1) :
    ¬ HasRankRIP (symmetrizeMap : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] SymmFrobenius (Fin 2)) r δ := by
  intro hRIP
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 1 1 - Matrix.single 1 0 1
  have hS_skew : S + Sᵀ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.single, Function.swap]
  have hS_map : symmetrizeMap S = 0 := SymmFrobenius.toMatrix_injective <| by
    rw [symmetrizeMap_apply, SymmFrobenius.toMatrix_ofIsSymm, hS_skew, smul_zero, map_zero]
  have hS_norm : ‖S‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp [S, Fin.sum_univ_two, Matrix.single]; norm_num
  have hle := hRIP.le_norm_sq (S.rank_le_card_height.trans (by simp [hr]))
  rw [hS_map, norm_zero, zero_pow two_ne_zero, hS_norm] at hle; linarith

/-- Separation witness (full-matrix side): for `r ≥ 2`, `symmetrizeMap` on `Fin 2` has full
`rankIsometryConstant = 1`, contrasting with `symmRankIsometryConstant = 0` on symmetric inputs. -/
theorem rankIsometryConstant_symmetrizeMap_fin_two {r : ℕ} (hr : 2 ≤ r) :
    rankIsometryConstant
      (symmetrizeMap : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] SymmFrobenius (Fin 2)) r = 1 := by
  refine le_antisymm ((rankIsometryConstant_le_iff _ r).mpr ⟨zero_le_one, fun X _ ↦ ?_⟩)
    (by_contra fun hlt ↦ not_hasRankRIP_symmetrizeMap_fin_two hr (not_le.mp hlt)
      (hasRankRIP_rankIsometryConstant _ r))
  have hle : ‖symmetrizeMap X‖ ≤ ‖X‖ := by
    rw [← SymmFrobenius.norm_toMatrix, symmetrizeMap_apply, SymmFrobenius.toMatrix_ofIsSymm,
      norm_smul, Real.norm_of_nonneg (by positivity)]
    calc 2⁻¹ * ‖X + Xᵀ‖ ≤ 2⁻¹ * (‖X‖ + ‖Xᵀ‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ = ‖X‖ := by rw [Matrix.frobenius_norm_transpose]; ring
  have hsq : ‖symmetrizeMap X‖ ^ 2 ≤ ‖X‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
  exact ⟨by simp only [sub_self, zero_mul]; exact sq_nonneg _, by nlinarith [sq_nonneg ‖X‖]⟩

/-- Complementary rank-one projection on `e₀ ∈ ℝ²` fails `HasSymmRankRIP` for `r ≥ 1`, `δ < 1`. -/
theorem not_hasSymmRankRIP_rankOneProjCompl_fin_two {r : ℕ} (hr : 1 ≤ r) {δ : ℝ} (hδ : δ < 1) :
    ¬ HasSymmRankRIP (SymmFrobenius.rankOneProjCompl (EuclideanSpace.single (0 : Fin 2) 1)) r δ :=
  by
  intro hRIP
  let w : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let X₀ : SymmFrobenius (Fin 2) := SymmFrobenius.outerSelf w
  have hkill : SymmFrobenius.rankOneProjCompl w X₀ = 0 := by
    rw [SymmFrobenius.rankOneProjCompl_apply, SymmFrobenius.rankOneProj_apply,
      real_inner_self_eq_norm_sq, SymmFrobenius.norm_outerSelf, norm_single_zero_fin_two]; simp [X₀]
  have hle := hRIP.le_norm_sq (X := X₀) (by
    rw [SymmFrobenius.toMatrix_outerSelf]; exact (Matrix.rank_vecMulVec_le _ _).trans hr)
  rw [hkill, norm_zero, zero_pow two_ne_zero, SymmFrobenius.norm_outerSelf,
    norm_single_zero_fin_two, one_pow, one_pow, mul_one] at hle; linarith

/-- On `Fin 2`, `rankOneProjCompl e₀` has `symmRankIsometryConstant = 1` for every `r ≥ 1`. -/
theorem symmRankIsometryConstant_rankOneProjCompl_fin_two {r : ℕ} (hr : 1 ≤ r) :
    symmRankIsometryConstant
      (SymmFrobenius.rankOneProjCompl (EuclideanSpace.single (0 : Fin 2) 1)) r = 1 :=
  le_antisymm ((symmRankIsometryConstant_le_iff _ r).mpr ⟨zero_le_one, fun X _ ↦ by
    have hsq : ‖SymmFrobenius.rankOneProjCompl (EuclideanSpace.single (0 : Fin 2) 1) X‖ ^ 2 ≤
        ‖X‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
      (SymmFrobenius.norm_rankOneProjCompl_le norm_single_zero_fin_two X) 2
    exact ⟨by simp only [sub_self, zero_mul]; exact sq_nonneg _, by nlinarith [sq_nonneg ‖X‖]⟩⟩)
    (by_contra fun hlt ↦ not_hasSymmRankRIP_rankOneProjCompl_fin_two hr (not_le.mp hlt)
      (hasSymmRankRIP_symmRankIsometryConstant _ r))

end Witnesses

end Matrix
