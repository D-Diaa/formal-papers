/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Calculus, Strict Concavity, and Variational Barrier Theory of `log det`

This module develops the differential calculus, first-order tangent inequalities, strict concavity,
extended-real barrier theory, boundary blow-up, and constrained variational optimality of
`A ↦ Real.log A.det` on the positive-definite cone `{A : Matrix ι ι ℝ | A.PosDef}`, extending
`TauCeti.Analysis.Matrix.LogDet`, `TauCeti.Analysis.Matrix.MinkowskiDeterminant`,
`TauCeti.Analysis.Calculus.FDeriv.Det.Basic`, and `TauCeti.Analysis.Matrix.PosDef`.

## Main declarations

- **Derivatives (`LogDetDeriv`)**: `Matrix.trace_inv_mul_sub_self`,
  `Matrix.trace_inv_mul_eq_sum_dotProduct`, `Matrix.hasFDerivAt_log_det_of_det_ne_zero`,
  `Matrix.hasFDerivAt_log_det_of_posDef`, `Matrix.fderiv_log_det_apply_of_det_ne_zero`,
  `Matrix.fderiv_log_det_apply_of_posDef`,
  `Matrix.fderiv_log_det_apply_eq_sum_dotProduct_of_posDef`,
  `Matrix.fderiv_log_det_apply_vecMulVec_of_posDef`,
  `Matrix.hasDerivAt_log_det_add_smul_of_det_ne_zero`, `Matrix.hasDerivAt_log_det_add_smul_at`,
  `Matrix.hasDerivAt_log_det_add_smul`, `Matrix.hasDerivAt_log_det_add_smul_vecMulVec_at`,
  `Matrix.hasDerivAt_log_det_add_smul_vecMulVec`,
  `Matrix.hasDerivAt_log_det_add_sub_smul_vecMulVec`, `Matrix.hasDerivAt_log_det_segment_at`,
  `Matrix.hasDerivAt_log_det_segment`, `Matrix.hasDerivAt_log_det_add_sum_vecMulVec_update`.
- **Tangent bounds & strict concavity (`LogDetConcavity`)**: `Matrix.log_det_le_trace_sub_card`,
  `Matrix.log_det_lt_trace_sub_card`, `Matrix.log_det_eq_trace_sub_card_iff`,
  `Matrix.log_det_le_add_trace_mul_sub`, `Matrix.log_det_lt_add_trace_mul_sub`,
  `Matrix.log_det_eq_add_trace_mul_sub_iff`, `Matrix.strictConcaveOn_log_det_posDef`,
  `Matrix.concaveOn_log_det_posDef`, `Matrix.strictConvexOn_neg_log_det_posDef`,
  `Matrix.convexOn_neg_log_det_posDef`, `Matrix.log_det_convex_combination_ge`,
  `Matrix.log_det_convex_combination_gt`, `Matrix.neg_log_det_convex_combination_le`,
  `Matrix.neg_log_det_convex_combination_lt`.
- **Extended-real barrier & minimization (`NegLogDetBarrier`)**: `Matrix.negLogDetEReal`,
  `Matrix.negLogDetEReal_def`, `Matrix.negLogDetEReal_of_posDef`,
  `Matrix.negLogDetEReal_of_not_posDef`, `Matrix.negLogDetEReal_ne_bot`,
  `Matrix.negLogDetEReal_lt_top_iff`, `Matrix.negLogDetEReal_eq_top_iff`,
  `Matrix.negLogDetEReal_one`, `Matrix.negLogDetEReal_le_coe_iff`,
  `Matrix.negLogDetEReal_le_negLogDetEReal_iff`, `Matrix.lowerSemicontinuous_negLogDetEReal`,
  `Matrix.tendsto_neg_log_det_atTop_of_det_nonpos`,
  `Matrix.tendsto_neg_log_det_atTop_of_not_posDef`,
  `Matrix.tendsto_negLogDetEReal_top_of_not_posDef`, `Matrix.isMinOn_negLogDetEReal_iff`,
  `Matrix.isMinOn_negLogDetEReal_iff_log_det_le`, `Matrix.exists_isMinOn_negLogDetEReal`,
  `Matrix.exists_isMinOn_neg_log_det_posDef`, `Matrix.eq_of_isMinOn_neg_log_det`,
  `Matrix.eq_of_isMinOn_negLogDetEReal`, `Matrix.existsUnique_isMinOn_neg_log_det_posDef`,
  `Matrix.trace_inv_mul_sub_nonpos_of_isMinOn_neg_log_det`,
  `Matrix.trace_inv_mul_le_card_of_isMinOn_neg_log_det`,
  `Matrix.isMinOn_neg_log_det_iff_trace_inv_mul_sub_nonpos`,
  `Matrix.isMinOn_neg_log_det_iff_trace_inv_mul_le_card`.
- **Witnesses (`LogDetWitnesses`)**: `Matrix.negLogDetEReal_one_finTwo`,
  `Matrix.negLogDetEReal_diagonal_one_zero_finTwo`, `Matrix.strictConcave_log_det_witness_finTwo`,
  `Matrix.not_log_det_le_add_trace_mul_sub_of_zero_finTwo`.
-/

public section

noncomputable section

open Filter Topology

namespace Matrix

/-! ### Differential Calculus of `log det` -/

section LogDetDeriv

variable {ι : Type*} [Fintype ι]

private lemma trace_mul_vecMulVec_real (M : Matrix ι ι ℝ) (u v : ι → ℝ) :
    (M * vecMulVec u v).trace = v ⬝ᵥ (M *ᵥ u) := by
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

variable [DecidableEq ι]

/-- For an invertible real matrix `A`, `trace (A⁻¹ * (B - A)) = trace (A⁻¹ * B) - card ι`. -/
theorem trace_inv_mul_sub_self {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) (B : Matrix ι ι ℝ) :
    (A⁻¹ * (B - A)).trace = (A⁻¹ * B).trace - Fintype.card ι := by
  rw [mul_sub, nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA), trace_sub, trace_one]

/-- For a real symmetric matrix `A`, `trace (A⁻¹ * H)` equals the Frobenius inner product
`∑ i, A⁻¹ i ⬝ᵥ H i`. -/
theorem trace_inv_mul_eq_sum_dotProduct {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (H : Matrix ι ι ℝ) :
    (A⁻¹ * H).trace = ∑ i, A⁻¹ i ⬝ᵥ H i := by
  have hsym : A⁻¹ᵀ = A⁻¹ := by
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hA.inv
  simp only [trace, diag_apply, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show A⁻¹ i j = A⁻¹ j i by simpa [transpose_apply] using congrFun (congrFun hsym j) i]

section OperatorNorm

open scoped Matrix.Norms.Operator

/-- The Fréchet derivative of `M ↦ Real.log M.det` at an invertible real matrix `A` is
`H ↦ trace (A⁻¹ * H)`. -/
theorem hasFDerivAt_log_det_of_det_ne_zero {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) :
    HasFDerivAt (fun M : Matrix ι ι ℝ ↦ Real.log M.det)
      ((⟨traceLinearMap ι ℝ ℝ, continuous_id.matrix_trace⟩ : Matrix ι ι ℝ →L[ℝ] ℝ).comp
        (ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ) A⁻¹)) A := by
  have h := (hasFDerivAt_det (isUnit_iff_ne_zero.mpr hA)).log hA
  rwa [smul_smul, inv_mul_cancel₀ hA, one_smul] at h

/-- The Fréchet derivative of `M ↦ Real.log M.det` at a positive-definite real matrix `A` is
`H ↦ trace (A⁻¹ * H)`. -/
theorem hasFDerivAt_log_det_of_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    HasFDerivAt (fun M : Matrix ι ι ℝ ↦ Real.log M.det)
      ((⟨traceLinearMap ι ℝ ℝ, continuous_id.matrix_trace⟩ : Matrix ι ι ℝ →L[ℝ] ℝ).comp
        (ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ) A⁻¹)) A :=
  hasFDerivAt_log_det_of_det_ne_zero hA.det_pos.ne'

/-- Explicit evaluation of `fderiv ℝ (fun M ↦ Real.log M.det) A` at an invertible real matrix. -/
theorem fderiv_log_det_apply_of_det_ne_zero {A : Matrix ι ι ℝ} (hA : A.det ≠ 0)
    (H : Matrix ι ι ℝ) :
    fderiv ℝ (fun M : Matrix ι ι ℝ ↦ Real.log M.det) A H = (A⁻¹ * H).trace :=
  DFunLike.congr_fun (hasFDerivAt_log_det_of_det_ne_zero hA).fderiv H

/-- Explicit evaluation of `fderiv ℝ (fun M ↦ Real.log M.det) A` at a positive-definite matrix. -/
theorem fderiv_log_det_apply_of_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef) (H : Matrix ι ι ℝ) :
    fderiv ℝ (fun M : Matrix ι ι ℝ ↦ Real.log M.det) A H = (A⁻¹ * H).trace :=
  fderiv_log_det_apply_of_det_ne_zero hA.det_pos.ne' H

/-- Frobenius inner-product form of the Fréchet derivative of `log det` at a positive-definite
real matrix `A`. -/
theorem fderiv_log_det_apply_eq_sum_dotProduct_of_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (H : Matrix ι ι ℝ) :
    fderiv ℝ (fun M : Matrix ι ι ℝ ↦ Real.log M.det) A H = ∑ i, A⁻¹ i ⬝ᵥ H i := by
  rw [fderiv_log_det_apply_of_posDef hA H, trace_inv_mul_eq_sum_dotProduct hA.isHermitian H]

/-- Evaluation of the Fréchet derivative of `log det` on a rank-one matrix `vecMulVec u v`. -/
theorem fderiv_log_det_apply_vecMulVec_of_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (u v : ι → ℝ) :
    fderiv ℝ (fun M : Matrix ι ι ℝ ↦ Real.log M.det) A (vecMulVec u v) = v ⬝ᵥ (A⁻¹ *ᵥ u) := by
  rw [fderiv_log_det_apply_of_posDef hA, trace_mul_vecMulVec_real]

private lemma hasDerivAt_log_det_add_smul_aux {A B : Matrix ι ι ℝ} {t : ℝ}
    (ht : (A + t • B).det ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ Real.log (A + s • B).det) (((A + t • B)⁻¹ * B).trace) t := by
  have hpath : HasDerivAt (fun s : ℝ ↦ A + s • B) B t :=
    HasDerivAt.const_add A
      (by simpa only [one_smul, id_eq] using (hasDerivAt_id t).smul_const B)
  exact ((hasFDerivAt_log_det_of_det_ne_zero ht).comp_hasDerivAt t hpath).congr_deriv rfl

end OperatorNorm

/-- Directional derivative of `t ↦ Real.log (A + t • B).det` at any `t` where
`(A + t • B).det ≠ 0`. -/
theorem hasDerivAt_log_det_add_smul_of_det_ne_zero {A B : Matrix ι ι ℝ} {t : ℝ}
    (ht : (A + t • B).det ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ Real.log (A + s • B).det) (((A + t • B)⁻¹ * B).trace) t :=
  hasDerivAt_log_det_add_smul_aux ht

/-- Directional derivative of `t ↦ Real.log (A + t • B).det` where `(A + t • B).PosDef`. -/
theorem hasDerivAt_log_det_add_smul_at {A B : Matrix ι ι ℝ} {t : ℝ} (ht : (A + t • B).PosDef) :
    HasDerivAt (fun s : ℝ ↦ Real.log (A + s • B).det) (((A + t • B)⁻¹ * B).trace) t :=
  hasDerivAt_log_det_add_smul_of_det_ne_zero ht.det_pos.ne'

/-- Directional derivative of `t ↦ Real.log (A + t • B).det` at `t = 0` for `A.PosDef`. -/
theorem hasDerivAt_log_det_add_smul {A : Matrix ι ι ℝ} (hA : A.PosDef) (B : Matrix ι ι ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.log (A + t • B).det) ((A⁻¹ * B).trace) 0 := by
  simpa only [zero_smul, add_zero] using
    hasDerivAt_log_det_add_smul_at (A := A) (B := B) (t := 0) (by simpa using hA)

/-- Rank-one update derivative of `log det` along `s ↦ A + s • vecMulVec v v` at any `t` where
`(A + t • vecMulVec v v).PosDef`. -/
theorem hasDerivAt_log_det_add_smul_vecMulVec_at {A : Matrix ι ι ℝ} {v : ι → ℝ} {t : ℝ}
    (ht : (A + t • vecMulVec v v).PosDef) :
    HasDerivAt (fun s : ℝ ↦ Real.log (A + s • vecMulVec v v).det)
      (v ⬝ᵥ (A + t • vecMulVec v v)⁻¹ *ᵥ v) t := by
  simpa only [trace_mul_vecMulVec_real] using hasDerivAt_log_det_add_smul_at ht

/-- Rank-one update derivative of `log det` at `t = 0` for `A.PosDef`. -/
theorem hasDerivAt_log_det_add_smul_vecMulVec {A : Matrix ι ι ℝ} (hA : A.PosDef) (v : ι → ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.log (A + t • vecMulVec v v).det) (v ⬝ᵥ A⁻¹.mulVec v) 0 := by
  simpa only [trace_mul_vecMulVec_real] using hasDerivAt_log_det_add_smul hA (vecMulVec v v)

/-- Shifted rank-one update derivative of `log det` at `t₀` for `A.PosDef`. -/
theorem hasDerivAt_log_det_add_sub_smul_vecMulVec {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (v : ι → ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.log (A + (t - t₀) • vecMulVec v v).det)
      (v ⬝ᵥ A⁻¹.mulVec v) t₀ := by
  have h := (hasDerivAt_log_det_add_smul_vecMulVec hA v).comp_of_eq t₀
    ((hasDerivAt_id t₀).sub_const t₀) (sub_self t₀).symm
  simpa only [Function.comp_def, id_eq, mul_one] using h

/-- Directional derivative of `s ↦ Real.log ((1 - s) • A + s • B).det` at any `t` where
`((1 - t) • A + t • B).PosDef`. -/
theorem hasDerivAt_log_det_segment_at {A B : Matrix ι ι ℝ} {t : ℝ}
    (ht : ((1 - t) • A + t • B).PosDef) :
    HasDerivAt (fun s : ℝ ↦ Real.log ((1 - s) • A + s • B).det)
      ((((1 - t) • A + t • B)⁻¹ * (B - A)).trace) t := by
  have hseg : ∀ s : ℝ, A + s • (B - A) = (1 - s) • A + s • B := fun s ↦ by module
  simpa only [hseg] using
    hasDerivAt_log_det_add_smul_at (A := A) (B := B - A) (t := t) (by rwa [hseg t])

/-- Directional derivative of `t ↦ Real.log ((1 - t) • A + t • B).det` at `t = 0` for `A.PosDef`. -/
theorem hasDerivAt_log_det_segment {A : Matrix ι ι ℝ} (hA : A.PosDef) (B : Matrix ι ι ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.log ((1 - t) • A + t • B).det) ((A⁻¹ * (B - A)).trace) 0 := by
  simpa only [sub_zero, one_smul, zero_smul, add_zero] using
    hasDerivAt_log_det_segment_at (A := A) (B := B) (t := 0) (by simpa using hA)

/-- Coordinate derivative of `log det` for an affine sum of rank-one outer products
`A₀ + ∑ k, c k • vecMulVec (u k) (u k)` when updating a single coordinate `k₀`. -/
theorem hasDerivAt_log_det_add_sum_vecMulVec_update {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A₀ : Matrix ι ι ℝ) (u : κ → ι → ℝ) (c : κ → ℝ) (k₀ : κ)
    (hpd : (A₀ + ∑ k, c k • vecMulVec (u k) (u k)).PosDef) :
    HasDerivAt
      (fun t : ℝ ↦ Real.log (A₀ + ∑ k, Function.update c k₀ t k • vecMulVec (u k) (u k)).det)
      (u k₀ ⬝ᵥ (A₀ + ∑ k, c k • vecMulVec (u k) (u k))⁻¹.mulVec (u k₀)) (c k₀) := by
  set A := A₀ + ∑ k, c k • vecMulVec (u k) (u k)
  have heq : (fun t : ℝ ↦ Real.log
        (A₀ + ∑ k, Function.update c k₀ t k • vecMulVec (u k) (u k)).det) =
      fun t : ℝ ↦ Real.log (A + (t - c k₀) • vecMulVec (u k₀) (u k₀)).det := by
    funext t
    congr 2
    have hsum : (∑ k, Function.update c k₀ t k • vecMulVec (u k) (u k)) =
        (∑ k, c k • vecMulVec (u k) (u k)) + (t - c k₀) • vecMulVec (u k₀) (u k₀) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀),
        ← Finset.add_sum_erase _ (fun k ↦ c k • vecMulVec (u k) (u k)) (Finset.mem_univ k₀)]
      have herase :
          ∑ k ∈ Finset.univ.erase k₀, Function.update c k₀ t k • vecMulVec (u k) (u k) =
            ∑ k ∈ Finset.univ.erase k₀, c k • vecMulVec (u k) (u k) :=
        Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [herase, Function.update_self]; module
    rw [hsum, add_assoc]
  rw [heq]
  exact hasDerivAt_log_det_add_sub_smul_vecMulVec hpd (u k₀) (c k₀)

end LogDetDeriv

/-! ### Tangent Inequalities and Strict Concavity of `log det` -/

section LogDetConcavity

private lemma convex_combo_ne_left {ι : Type*} {A B : Matrix ι ι ℝ} (hne : A ≠ B)
    {a b : ℝ} (hb : 0 < b) (hab : a + b = 1) : a • A + b • B ≠ A := by
  intro h
  have hdiff : b • (B - A) = 0 := by
    have h1 : a • A + b • B - (a + b) • A = 0 := by rw [hab, one_smul]; exact sub_eq_zero.mpr h
    calc b • (B - A) = a • A + b • B - (a + b) • A := by module
      _ = 0 := h1
  rcases smul_eq_zero.mp hdiff with hb0 | hBA
  · exact hb.ne' hb0
  · exact hne (sub_eq_zero.mp hBA).symm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma eq_one_of_eigenvalues_eq_one {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (heig : ∀ i, hM.eigenvalues i = 1) : M = 1 := by
  conv_lhs => rw [hM.spectral_theorem]
  have hdiag : diagonal (RCLike.ofReal ∘ hM.eigenvalues) = (1 : Matrix ι ι ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [heig i]
    · simp [hij]
  rw [Unitary.conjStarAlgAut_apply, hdiag, mul_one]
  exact Unitary.coe_mul_star_self hM.eigenvectorUnitary

private lemma log_det_eq_sum_log_eigenvalues {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    Real.log M.det = ∑ i : ι, Real.log (hM.isHermitian.eigenvalues i) := by
  have hdet : M.det = ∏ i, hM.isHermitian.eigenvalues i := by
    simpa using hM.isHermitian.det_eq_prod_eigenvalues
  rw [hdet, Real.log_prod fun i _ ↦ (hM.eigenvalues_pos i).ne']

/-- First-order tangent inequality at the identity: `Real.log M.det ≤ M.trace - Fintype.card ι`
for every positive-definite real matrix `M`. -/
theorem log_det_le_trace_sub_card {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    Real.log M.det ≤ M.trace - Fintype.card ι := by
  have htr : M.trace = ∑ i, hM.isHermitian.eigenvalues i := by
    simpa using hM.isHermitian.trace_eq_sum_eigenvalues
  rw [log_det_eq_sum_log_eigenvalues hM, htr]
  calc ∑ i : ι, Real.log (hM.isHermitian.eigenvalues i)
      ≤ ∑ i : ι, (hM.isHermitian.eigenvalues i - 1) :=
        Finset.sum_le_sum fun i _ ↦ Real.log_le_sub_one_of_pos (hM.eigenvalues_pos i)
    _ = (∑ i : ι, hM.isHermitian.eigenvalues i) - Fintype.card ι := by
        simp [Finset.sum_sub_distrib]

/-- Strict tangent inequality at the identity: if `M.PosDef` and `M ≠ 1`, then
`Real.log M.det < M.trace - Fintype.card ι`. -/
theorem log_det_lt_trace_sub_card {M : Matrix ι ι ℝ} (hM : M.PosDef) (hne : M ≠ 1) :
    Real.log M.det < M.trace - Fintype.card ι := by
  have htr : M.trace = ∑ i, hM.isHermitian.eigenvalues i := by
    simpa using hM.isHermitian.trace_eq_sum_eigenvalues
  have hex : ∃ i : ι, hM.isHermitian.eigenvalues i ≠ 1 := by
    by_contra hall; push Not at hall
    exact hne (eq_one_of_eigenvalues_eq_one hM.isHermitian hall)
  obtain ⟨i₀, hi₀⟩ := hex
  rw [log_det_eq_sum_log_eigenvalues hM, htr]
  calc ∑ i : ι, Real.log (hM.isHermitian.eigenvalues i)
      < ∑ i : ι, (hM.isHermitian.eigenvalues i - 1) :=
        Finset.sum_lt_sum (fun i _ ↦ Real.log_le_sub_one_of_pos (hM.eigenvalues_pos i))
          ⟨i₀, Finset.mem_univ i₀, Real.log_lt_sub_one_of_pos (hM.eigenvalues_pos i₀) hi₀⟩
    _ = (∑ i : ι, hM.isHermitian.eigenvalues i) - Fintype.card ι := by
        simp [Finset.sum_sub_distrib]

/-- Equality in `Real.log M.det ≤ M.trace - Fintype.card ι` holds if and only if `M = 1`. -/
theorem log_det_eq_trace_sub_card_iff {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    Real.log M.det = M.trace - Fintype.card ι ↔ M = 1 :=
  ⟨fun heq ↦ by by_contra hne; exact (log_det_lt_trace_sub_card hM hne).ne heq,
   by rintro rfl; simp [trace_one]⟩

private lemma exists_congruence_posDef {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    ∃ M : Matrix ι ι ℝ, M.PosDef ∧
      Real.log B.det - Real.log A.det = Real.log M.det ∧
      (A⁻¹ * (B - A)).trace = M.trace - Fintype.card ι ∧
      (M = 1 ↔ A = B) := by
  obtain ⟨C, hC⟩ := hA.exists_generalLinearGroup_mul_transpose_eq
  set D : Matrix ι ι ℝ := ((C⁻¹ : GL ι ℝ) : Matrix ι ι ℝ)
  set M : Matrix ι ι ℝ := D * B * Dᵀ
  have hCD : (C : Matrix ι ι ℝ) * D = 1 := by simp [D]
  have hDC : D * (C : Matrix ι ι ℝ) = 1 := by simp [D]
  have hD_inj : Function.Injective (fun v ↦ v ᵥ* D) := by
    intro x y hxy
    dsimp only at hxy
    calc x = x ᵥ* (D * (C : Matrix ι ι ℝ)) := by rw [hDC, vecMul_one]
      _ = (x ᵥ* D) ᵥ* (C : Matrix ι ι ℝ) := by rw [vecMul_vecMul]
      _ = (y ᵥ* D) ᵥ* (C : Matrix ι ι ℝ) := by rw [hxy]
      _ = y ᵥ* (D * (C : Matrix ι ι ℝ)) := by rw [← vecMul_vecMul]
      _ = y := by rw [hDC, vecMul_one]
  have hM : M.PosDef := by
    simpa [M, conjTranspose_eq_transpose_of_trivial] using
      hB.mul_mul_conjTranspose_same (B := D) hD_inj
  have hBM : (C : Matrix ι ι ℝ) * M * (C : Matrix ι ι ℝ)ᵀ = B := by
    calc (C : Matrix ι ι ℝ) * M * (C : Matrix ι ι ℝ)ᵀ
        = ((C : Matrix ι ι ℝ) * D) * B * ((C : Matrix ι ι ℝ) * D)ᵀ := by
          simp only [M, transpose_mul, mul_assoc]
      _ = B := by rw [hCD, transpose_one, one_mul, mul_one]
  have hdetB : B.det = A.det * M.det := by
    rw [← hBM, ← hC]; simp only [det_mul]; ring
  have hlog : Real.log B.det - Real.log A.det = Real.log M.det := by
    rw [hdetB, Real.log_mul hA.det_pos.ne' hM.det_pos.ne']; ring
  have hAinv : A⁻¹ = Dᵀ * D := by
    refine inv_eq_right_inv ?_
    calc A * (Dᵀ * D)
        = (C : Matrix ι ι ℝ) * ((C : Matrix ι ι ℝ)ᵀ * Dᵀ) * D := by
          simp only [← hC, mul_assoc]
      _ = (C : Matrix ι ι ℝ) * (D * (C : Matrix ι ι ℝ))ᵀ * D := by rw [transpose_mul]
      _ = (C : Matrix ι ι ℝ) * D := by rw [hDC, transpose_one, mul_one]
      _ = 1 := hCD
  have htr : (A⁻¹ * (B - A)).trace = M.trace - Fintype.card ι := by
    rw [trace_inv_mul_sub_self hA.det_pos.ne', hAinv]
    congr 1
    calc (Dᵀ * D * B).trace = (Dᵀ * (D * B)).trace := by rw [mul_assoc]
      _ = (D * B * Dᵀ).trace := Matrix.trace_mul_comm Dᵀ (D * B)
  have heq_iff : M = 1 ↔ A = B := by
    refine ⟨fun hM1 ↦ by rw [← hBM, hM1, mul_one, hC], fun hAB ↦ ?_⟩
    subst hAB
    calc M = (D * (C : Matrix ι ι ℝ)) * (D * (C : Matrix ι ι ℝ))ᵀ := by
          simp only [M, ← hC, transpose_mul, mul_assoc]
      _ = 1 := by rw [hDC, transpose_one, one_mul]
  exact ⟨M, hM, hlog, htr, heq_iff⟩

/-- **First-order tangent inequality for `log det`**: for all positive-definite real matrices
`A` and `B`, `Real.log B.det ≤ Real.log A.det + (A⁻¹ * (B - A)).trace`.
The positive-definiteness assumption on `B` is essential because `Real.log 0 = 0` by totalization
(see `not_log_det_le_add_trace_mul_sub_of_zero_finTwo`). -/
theorem log_det_le_add_trace_mul_sub {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    Real.log B.det ≤ Real.log A.det + (A⁻¹ * (B - A)).trace := by
  obtain ⟨M, hM, hlog, htr, _⟩ := exists_congruence_posDef hA hB
  linarith [log_det_le_trace_sub_card hM]

/-- **Strict first-order tangent inequality for `log det`**: for distinct positive-definite real
matrices `A ≠ B`, `Real.log B.det < Real.log A.det + (A⁻¹ * (B - A)).trace`. -/
theorem log_det_lt_add_trace_mul_sub {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hne : A ≠ B) :
    Real.log B.det < Real.log A.det + (A⁻¹ * (B - A)).trace := by
  obtain ⟨M, hM, hlog, htr, heq_iff⟩ := exists_congruence_posDef hA hB
  linarith [log_det_lt_trace_sub_card hM fun h1 ↦ hne (heq_iff.mp h1)]

/-- Equality in `Real.log B.det ≤ Real.log A.det + (A⁻¹ * (B - A)).trace` holds iff `A = B`. -/
theorem log_det_eq_add_trace_mul_sub_iff {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    Real.log B.det = Real.log A.det + (A⁻¹ * (B - A)).trace ↔ A = B :=
  ⟨fun heq ↦ by by_contra hne; exact (log_det_lt_add_trace_mul_sub hA hB hne).ne heq,
   by rintro rfl; simp⟩

/-- `A ↦ Real.log A.det` is strictly concave on the positive-definite cone `{A | A.PosDef}` for
every finite index type `ι` (including empty `ι`, where the cone is a singleton). -/
theorem strictConcaveOn_log_det_posDef :
    StrictConcaveOn ℝ {A : Matrix ι ι ℝ | A.PosDef} (fun A ↦ Real.log A.det) := by
  refine ⟨TauCeti.convex_setOfPred_posDef, ?_⟩
  intro A hA B hB hne a b ha hb hab
  set M := a • A + b • B
  have hM : M.PosDef := (hA.smul ha).add (hB.smul hb)
  have hMA : M ≠ A := convex_combo_ne_left hne hb hab
  have hMB : M ≠ B := by
    change a • A + b • B ≠ B
    rw [add_comm]
    exact convex_combo_ne_left hne.symm ha (add_comm a b ▸ hab)
  have hltA := mul_lt_mul_of_pos_left (log_det_lt_add_trace_mul_sub hM hA hMA) ha
  have hltB := mul_lt_mul_of_pos_left (log_det_lt_add_trace_mul_sub hM hB hMB) hb
  have hzero : a * (M⁻¹ * (A - M)).trace + b * (M⁻¹ * (B - M)).trace = 0 := by
    have hlin : a • (A - M) + b • (B - M) = 0 := by
      calc a • (A - M) + b • (B - M) = (a • A + b • B) - (a + b) • M := by module
        _ = 0 := by rw [hab, one_smul, sub_self]
    calc a * (M⁻¹ * (A - M)).trace + b * (M⁻¹ * (B - M)).trace
        = (M⁻¹ * (a • (A - M) + b • (B - M))).trace := by
          simp only [mul_add, mul_smul_comm, trace_add, trace_smul, smul_eq_mul]
      _ = 0 := by rw [hlin, mul_zero, trace_zero]
  have hsum : a * Real.log M.det + b * Real.log M.det = Real.log M.det := by
    rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul]
  linarith

/-- `A ↦ Real.log A.det` is concave on the positive-definite cone `{A | A.PosDef}`. -/
theorem concaveOn_log_det_posDef :
    ConcaveOn ℝ {A : Matrix ι ι ℝ | A.PosDef} (fun A ↦ Real.log A.det) :=
  strictConcaveOn_log_det_posDef.concaveOn

/-- `A ↦ -Real.log A.det` is strictly convex on the positive-definite cone `{A | A.PosDef}`. -/
theorem strictConvexOn_neg_log_det_posDef :
    StrictConvexOn ℝ {A : Matrix ι ι ℝ | A.PosDef} (fun A ↦ -Real.log A.det) :=
  strictConcaveOn_log_det_posDef.neg

/-- `A ↦ -Real.log A.det` is convex on the positive-definite cone `{A | A.PosDef}`. -/
theorem convexOn_neg_log_det_posDef :
    ConvexOn ℝ {A : Matrix ι ι ℝ | A.PosDef} (fun A ↦ -Real.log A.det) :=
  strictConvexOn_neg_log_det_posDef.convexOn

/-- Explicit convex-combination concavity inequality for `log det` on positive-definite matrices. -/
theorem log_det_convex_combination_ge {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * Real.log A.det + b * Real.log B.det ≤ Real.log (a • A + b • B).det :=
  concaveOn_log_det_posDef.2 hA hB ha hb hab

/-- Strict convex-combination concavity inequality for `log det` on distinct positive-definite
matrices. -/
theorem log_det_convex_combination_gt {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hne : A ≠ B) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    a * Real.log A.det + b * Real.log B.det < Real.log (a • A + b • B).det :=
  strictConcaveOn_log_det_posDef.2 hA hB hne ha hb hab

/-- Explicit convex-combination convexity inequality for `-log det` on positive-definite
matrices. -/
theorem neg_log_det_convex_combination_le {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    -Real.log (a • A + b • B).det ≤ a * (-Real.log A.det) + b * (-Real.log B.det) :=
  convexOn_neg_log_det_posDef.2 hA hB ha hb hab

/-- Strict convex-combination convexity inequality for `-log det` on distinct positive-definite
matrices. -/
theorem neg_log_det_convex_combination_lt {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hne : A ≠ B) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    -Real.log (a • A + b • B).det < a * (-Real.log A.det) + b * (-Real.log B.det) :=
  strictConvexOn_neg_log_det_posDef.2 hA hB hne ha hb hab

end LogDetConcavity

/-! ### Extended-Real Barrier, Blow-up, and Variational Minimization -/

section NegLogDetBarrier

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Extended-real negative log-determinant barrier: `(-Real.log A.det : ℝ)` when `A.PosDef`,
and `⊤` (`+∞`) otherwise. -/
noncomputable def negLogDetEReal (A : Matrix ι ι ℝ) : EReal := by
  classical
  exact if A.PosDef then ((-Real.log A.det : ℝ) : EReal) else ⊤

/-- Definitional unfolding of `negLogDetEReal` using any `Decidable` instance on `A.PosDef`. -/
lemma negLogDetEReal_def (A : Matrix ι ι ℝ) [Decidable A.PosDef] :
    negLogDetEReal A = if A.PosDef then ((-Real.log A.det : ℝ) : EReal) else ⊤ := by
  dsimp [negLogDetEReal]; congr!

@[simp, grind =]
lemma negLogDetEReal_of_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    negLogDetEReal A = ((-Real.log A.det : ℝ) : EReal) := by
  classical simp [negLogDetEReal, hA]

@[simp, grind =]
lemma negLogDetEReal_of_not_posDef {A : Matrix ι ι ℝ} (hA : ¬ A.PosDef) :
    negLogDetEReal A = ⊤ := by
  classical simp [negLogDetEReal, hA]

@[simp]
lemma negLogDetEReal_ne_bot (A : Matrix ι ι ℝ) : negLogDetEReal A ≠ ⊥ := by
  by_cases hA : A.PosDef
  · rw [negLogDetEReal_of_posDef hA]; exact EReal.coe_ne_bot _
  · rw [negLogDetEReal_of_not_posDef hA]; exact top_ne_bot

lemma negLogDetEReal_lt_top_iff (A : Matrix ι ι ℝ) : negLogDetEReal A < ⊤ ↔ A.PosDef := by
  by_cases hA : A.PosDef
  · rw [negLogDetEReal_of_posDef hA]; exact ⟨fun _ ↦ hA, fun _ ↦ EReal.coe_lt_top _⟩
  · simp [hA]

lemma negLogDetEReal_eq_top_iff (A : Matrix ι ι ℝ) : negLogDetEReal A = ⊤ ↔ ¬ A.PosDef := by
  by_cases hA : A.PosDef
  · rw [negLogDetEReal_of_posDef hA]
    exact ⟨fun h ↦ absurd h (EReal.coe_ne_top _), fun h ↦ absurd hA h⟩
  · simp [hA]

@[simp]
lemma negLogDetEReal_one : negLogDetEReal (1 : Matrix ι ι ℝ) = 0 := by
  rw [negLogDetEReal_of_posDef PosDef.one, det_one, Real.log_one, neg_zero]; rfl

/-- Characterization of real sublevel sets of `negLogDetEReal`:
`negLogDetEReal A ≤ r ↔ A.PosSemidef ∧ Real.exp (-r) ≤ A.det`. -/
theorem negLogDetEReal_le_coe_iff (A : Matrix ι ι ℝ) (r : ℝ) :
    negLogDetEReal A ≤ (r : EReal) ↔ A.PosSemidef ∧ Real.exp (-r) ≤ A.det := by
  constructor
  · intro h
    have hA : A.PosDef := (negLogDetEReal_lt_top_iff A).mp (lt_of_le_of_lt h (EReal.coe_lt_top r))
    rw [negLogDetEReal_of_posDef hA, EReal.coe_le_coe_iff] at h
    refine ⟨hA.posSemidef, ?_⟩
    simpa only [Real.exp_log hA.det_pos] using
      Real.exp_le_exp.mpr (by linarith : -r ≤ Real.log A.det)
  · rintro ⟨hpsd, hexp⟩
    have hA : A.PosDef :=
      hpsd.posDef_iff_det_ne_zero.mpr (lt_of_lt_of_le (Real.exp_pos (-r)) hexp).ne'
    rw [negLogDetEReal_of_posDef hA, EReal.coe_le_coe_iff]
    have hlog := Real.log_le_log (Real.exp_pos (-r)) hexp
    rw [Real.log_exp] at hlog; linarith

lemma negLogDetEReal_le_negLogDetEReal_iff {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    negLogDetEReal A ≤ negLogDetEReal B ↔ B.det ≤ A.det := by
  rw [negLogDetEReal_of_posDef hA, negLogDetEReal_of_posDef hB, EReal.coe_le_coe_iff,
    neg_le_neg_iff, Real.log_le_log_iff hB.det_pos hA.det_pos]

/-- `negLogDetEReal` is globally lower semicontinuous on `Matrix ι ι ℝ` because all its sublevel
sets are closed. -/
theorem lowerSemicontinuous_negLogDetEReal :
    LowerSemicontinuous (negLogDetEReal : Matrix ι ι ℝ → EReal) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  induction y using EReal.rec with
  | bot => convert isClosed_empty; ext A; simp [negLogDetEReal_ne_bot]
  | top => convert isClosed_univ; ext A; simp
  | coe r =>
    have hpre : (negLogDetEReal ⁻¹' Set.Iic (r : EReal)) =
        {A : Matrix ι ι ℝ | A.PosSemidef} ∩ {A : Matrix ι ι ℝ | Real.exp (-r) ≤ A.det} := by
      ext A; exact negLogDetEReal_le_coe_iff A r
    rw [hpre]
    exact isClosed_setOfPred_posSemidef.inter
      (isClosed_le continuous_const continuous_id.matrix_det)

/-- **Barrier blow-up (determinant form)**: along any filter converging to a matrix `A` with
`A.det ≤ 0` through matrices with strictly positive determinant, `-Real.log (f x).det → +∞`. -/
theorem tendsto_neg_log_det_atTop_of_det_nonpos {α : Type*} {l : Filter α}
    {f : α → Matrix ι ι ℝ} {A : Matrix ι ι ℝ}
    (hf : Tendsto f l (𝓝 A)) (hpos : ∀ᶠ x in l, 0 < (f x).det) (hA : A.det ≤ 0) :
    Tendsto (fun x ↦ -Real.log (f x).det) l atTop := by
  rcases eq_or_neBot l with rfl | _
  · exact tendsto_bot
  · have hdet_tend : Tendsto (fun x ↦ (f x).det) l (𝓝 A.det) :=
      (continuous_id.matrix_det.tendsto A).comp hf
    have hA_zero : A.det = 0 :=
      le_antisymm hA (ge_of_tendsto hdet_tend (hpos.mono fun _ hx ↦ hx.le))
    have hnhds : Tendsto (fun x ↦ (f x).det) l (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hA_zero ▸ hdet_tend) hpos
    exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hnhds)

/-- **Barrier blow-up on the boundary of `PosDef`**: along any filter converging to a
non-positive-definite matrix `A` through positive-definite matrices,
`-Real.log (f x).det → +∞`. (`A.PosSemidef` follows automatically from closedness of the
positive semidefinite cone when `l ≠ ⊥`.) -/
theorem tendsto_neg_log_det_atTop_of_not_posDef {α : Type*} {l : Filter α}
    {f : α → Matrix ι ι ℝ} {A : Matrix ι ι ℝ}
    (hf : Tendsto f l (𝓝 A)) (hpd : ∀ᶠ x in l, (f x).PosDef) (hA : ¬ A.PosDef) :
    Tendsto (fun x ↦ -Real.log (f x).det) l atTop := by
  rcases eq_or_neBot l with rfl | _
  · exact tendsto_bot
  · have hA_psd : A.PosSemidef :=
      isClosed_setOfPred_posSemidef.mem_of_tendsto hf (hpd.mono fun _ hx ↦ hx.posSemidef)
    have hA_det : A.det = 0 := by
      by_contra hne; exact hA (hA_psd.posDef_iff_det_ne_zero.mpr hne)
    exact tendsto_neg_log_det_atTop_of_det_nonpos hf
      (hpd.mono fun _ hx ↦ hx.det_pos) hA_det.le

/-- **Extended-real barrier blow-up**: along any filter converging to a non-positive-definite matrix
`A` through positive-definite matrices, `negLogDetEReal (f x) → ⊤`. -/
theorem tendsto_negLogDetEReal_top_of_not_posDef {α : Type*} {l : Filter α}
    {f : α → Matrix ι ι ℝ} {A : Matrix ι ι ℝ}
    (hf : Tendsto f l (𝓝 A)) (hpd : ∀ᶠ x in l, (f x).PosDef) (hA : ¬ A.PosDef) :
    Tendsto (fun x ↦ negLogDetEReal (f x)) l (𝓝 ⊤) := by
  have hreal : Tendsto (fun x ↦ ((-Real.log (f x).det : ℝ) : EReal)) l (𝓝 ⊤) :=
    EReal.tendsto_coe_atTop.comp (tendsto_neg_log_det_atTop_of_not_posDef hf hpd hA)
  exact hreal.congr' (hpd.mono fun _ hx ↦ (negLogDetEReal_of_posDef hx).symm)

/-- Equivalence between `IsMinOn negLogDetEReal K A` and minimizing `-Real.log det` over
positive-definite elements of `K`, at any `A` with `A.PosDef`. -/
theorem isMinOn_negLogDetEReal_iff {K : Set (Matrix ι ι ℝ)} {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    IsMinOn negLogDetEReal K A ↔ ∀ B ∈ K, B.PosDef → -Real.log A.det ≤ -Real.log B.det := by
  constructor
  · intro hmin B hB hBpd
    simpa only [Set.mem_ofPred_eq, negLogDetEReal_of_posDef hA, negLogDetEReal_of_posDef hBpd,
      EReal.coe_le_coe_iff] using hmin hB
  · intro hmin B hB
    simp only [Set.mem_ofPred_eq]
    by_cases hBpd : B.PosDef
    · rw [negLogDetEReal_of_posDef hA, negLogDetEReal_of_posDef hBpd, EReal.coe_le_coe_iff]
      exact hmin B hB hBpd
    · rw [negLogDetEReal_of_not_posDef hBpd]; exact le_top

/-- Equivalence between `IsMinOn negLogDetEReal K A` and maximizing `Real.log det` over
positive-definite elements of `K`, at any `A` with `A.PosDef`. -/
theorem isMinOn_negLogDetEReal_iff_log_det_le {K : Set (Matrix ι ι ℝ)} {A : Matrix ι ι ℝ}
    (hA : A.PosDef) :
    IsMinOn negLogDetEReal K A ↔ ∀ B ∈ K, B.PosDef → Real.log B.det ≤ Real.log A.det := by
  rw [isMinOn_negLogDetEReal_iff hA]; simp only [neg_le_neg_iff]

/-- **Existence of a barrier minimizer**: on any compact set `K ⊆ Matrix ι ι ℝ` meeting `PosDef`,
`negLogDetEReal` attains its minimum at a positive-definite matrix `M ∈ K`. -/
theorem exists_isMinOn_negLogDetEReal {K : Set (Matrix ι ι ℝ)} (hK : IsCompact K)
    (hpos : ∃ A₀ ∈ K, A₀.PosDef) :
    ∃ M ∈ K, M.PosDef ∧ IsMinOn negLogDetEReal K M := by
  obtain ⟨A₀, hA₀_mem, hA₀_pd⟩ := hpos
  let K₀ : Set (Matrix ι ι ℝ) :=
    K ∩ ({A : Matrix ι ι ℝ | A.PosSemidef} ∩ {A : Matrix ι ι ℝ | A₀.det ≤ A.det})
  have hK₀_comp : IsCompact K₀ :=
    hK.inter_right (isClosed_setOfPred_posSemidef.inter
      (isClosed_le continuous_const continuous_id.matrix_det))
  obtain ⟨M, ⟨hM_mem, hM_psd, hA₀_le⟩, hM_max⟩ := hK₀_comp.exists_isMaxOn
    ⟨A₀, hA₀_mem, hA₀_pd.posSemidef, le_refl A₀.det⟩ continuous_id.matrix_det.continuousOn
  have hM_pd : M.PosDef :=
    hM_psd.posDef_iff_det_ne_zero.mpr (lt_of_lt_of_le hA₀_pd.det_pos hA₀_le).ne'
  refine ⟨M, hM_mem, hM_pd, (isMinOn_negLogDetEReal_iff_log_det_le hM_pd).mpr fun B hB hBpd ↦ ?_⟩
  refine Real.log_le_log hBpd.det_pos ?_
  by_cases hcmp : A₀.det ≤ B.det
  · exact hM_max ⟨hB, hBpd.posSemidef, hcmp⟩
  · exact (not_le.mp hcmp).le.trans hA₀_le

/-- On any compact `K ⊆ Matrix ι ι ℝ` meeting `PosDef`, there exists `M ∈ K` with `M.PosDef`
minimizing `-Real.log det` (and maximizing `Real.log det`) over `{B ∈ K | B.PosDef}`. -/
theorem exists_isMinOn_neg_log_det_posDef {K : Set (Matrix ι ι ℝ)} (hK : IsCompact K)
    (hpos : ∃ A₀ ∈ K, A₀.PosDef) :
    ∃ M ∈ K, M.PosDef ∧ (∀ B ∈ K, B.PosDef → -Real.log M.det ≤ -Real.log B.det) ∧
      (∀ B ∈ K, B.PosDef → Real.log B.det ≤ Real.log M.det) := by
  obtain ⟨M, hM_mem, hM_pd, hmin⟩ := exists_isMinOn_negLogDetEReal hK hpos
  exact ⟨M, hM_mem, hM_pd, (isMinOn_negLogDetEReal_iff hM_pd).mp hmin,
    (isMinOn_negLogDetEReal_iff_log_det_le hM_pd).mp hmin⟩

/-- Uniqueness of `-log det` minimizers on a convex set `K ⊆ Matrix ι ι ℝ`. -/
theorem eq_of_isMinOn_neg_log_det {K : Set (Matrix ι ι ℝ)} (hK : Convex ℝ K)
    {A₁ A₂ : Matrix ι ι ℝ} (hA₁ : A₁ ∈ K) (hA₂ : A₂ ∈ K) (hpd₁ : A₁.PosDef) (hpd₂ : A₂.PosDef)
    (hmin₁ : ∀ B ∈ K, B.PosDef → -Real.log A₁.det ≤ -Real.log B.det)
    (hmin₂ : ∀ B ∈ K, B.PosDef → -Real.log A₂.det ≤ -Real.log B.det) :
    A₁ = A₂ := by
  by_contra hne
  set M := (1 / 2 : ℝ) • A₁ + (1 / 2 : ℝ) • A₂
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  have hs : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hlt := neg_log_det_convex_combination_lt hpd₁ hpd₂ hne hh hh hs
  linarith [hmin₁ M (hK hA₁ hA₂ hh.le hh.le hs) ((hpd₁.smul hh).add (hpd₂.smul hh)),
    hmin₂ A₁ hA₁ hpd₁, hmin₁ A₂ hA₂ hpd₂]

/-- Uniqueness of positive-definite minimizers of `negLogDetEReal` on a convex set `K`. -/
theorem eq_of_isMinOn_negLogDetEReal {K : Set (Matrix ι ι ℝ)} (hK : Convex ℝ K)
    {A₁ A₂ : Matrix ι ι ℝ} (hA₁ : A₁ ∈ K) (hA₂ : A₂ ∈ K) (hpd₁ : A₁.PosDef) (hpd₂ : A₂.PosDef)
    (hmin₁ : IsMinOn negLogDetEReal K A₁) (hmin₂ : IsMinOn negLogDetEReal K A₂) :
    A₁ = A₂ :=
  eq_of_isMinOn_neg_log_det hK hA₁ hA₂ hpd₁ hpd₂
    ((isMinOn_negLogDetEReal_iff hpd₁).mp hmin₁) ((isMinOn_negLogDetEReal_iff hpd₂).mp hmin₂)

/-- On any compact convex set `K ⊆ Matrix ι ι ℝ` meeting `PosDef`, `negLogDetEReal` has a unique
positive-definite minimizer in `K`. -/
theorem existsUnique_isMinOn_neg_log_det_posDef {K : Set (Matrix ι ι ℝ)}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hpos : ∃ A₀ ∈ K, A₀.PosDef) :
    ∃! M, M ∈ K ∧ M.PosDef ∧ IsMinOn negLogDetEReal K M := by
  obtain ⟨M, hM_mem, hM_pd, hM_min⟩ := exists_isMinOn_negLogDetEReal hK_comp hpos
  exact ⟨M, ⟨hM_mem, hM_pd, hM_min⟩, fun B ⟨hB_mem, hB_pd, hB_min⟩ ↦
    eq_of_isMinOn_negLogDetEReal hK_conv hB_mem hM_mem hB_pd hM_pd hB_min hM_min⟩

/-- **First-order necessary optimality condition**: at a positive-definite maximizer `A ∈ K` of
`Real.log det` over convex `K`, `(A⁻¹ * (B - A)).trace ≤ 0` for every Hermitian `B ∈ K`. -/
theorem trace_inv_mul_sub_nonpos_of_isMinOn_neg_log_det {K : Set (Matrix ι ι ℝ)}
    (hK : Convex ℝ K) {A B : Matrix ι ι ℝ} (hA : A ∈ K) (hApd : A.PosDef)
    (hmin : ∀ C ∈ K, C.PosDef → Real.log C.det ≤ Real.log A.det)
    (hB : B ∈ K) (hBherm : B.IsHermitian) :
    (A⁻¹ * (B - A)).trace ≤ 0 := by
  let As : selfAdjoint (Matrix ι ι ℝ) := ⟨A, isHermitian_iff_isSelfAdjoint.mp hApd.isHermitian⟩
  let Bs : selfAdjoint (Matrix ι ι ℝ) := ⟨B, isHermitian_iff_isSelfAdjoint.mp hBherm⟩
  let seg : ℝ → selfAdjoint (Matrix ι ι ℝ) := fun t ↦ (1 - t) • As + t • Bs
  have hseg_cont : Continuous seg :=
    continuous_induced_rng.mpr (show Continuous (fun t : ℝ ↦ (1 - t) • A + t • B) by fun_prop)
  have hev_pd : ∀ᶠ t : ℝ in 𝓝 0, ((1 - t) • A + t • B).PosDef :=
    ((Matrix.isOpen_setOfPred_posDef_selfAdjoint (n := ι) (𝕜 := ℝ)).preimage hseg_cont).mem_nhds
      (by simpa [seg, As] using hApd)
  refine le_of_tendsto (hasDerivAt_log_det_segment hApd B).tendsto_slope_zero_right ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, nhdsWithin_le_nhds hev_pd] with t ht hpd_t
  have hmem : (1 - t) • A + t • B ∈ K :=
    hK hA hB (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
  simp only [zero_add, sub_zero, one_smul, zero_smul, add_zero, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le)
    (sub_nonpos.mpr (hmin _ hmem hpd_t))

/-- Trace form of first-order optimality: `(A⁻¹ * B).trace ≤ Fintype.card ι` for Hermitian
`B ∈ K`. -/
theorem trace_inv_mul_le_card_of_isMinOn_neg_log_det {K : Set (Matrix ι ι ℝ)}
    (hK : Convex ℝ K) {A B : Matrix ι ι ℝ} (hA : A ∈ K) (hApd : A.PosDef)
    (hmin : ∀ C ∈ K, C.PosDef → Real.log C.det ≤ Real.log A.det)
    (hB : B ∈ K) (hBherm : B.IsHermitian) :
    (A⁻¹ * B).trace ≤ Fintype.card ι := by
  have h := trace_inv_mul_sub_nonpos_of_isMinOn_neg_log_det hK hA hApd hmin hB hBherm
  rw [trace_inv_mul_sub_self hApd.det_pos.ne'] at h; linarith

/-- **First-order optimality characterization**: on a convex set `K` of Hermitian matrices,
`A ∈ K` (`A.PosDef`) minimizes `-Real.log det` iff `(A⁻¹ * (B - A)).trace ≤ 0` for all `B ∈ K`. -/
theorem isMinOn_neg_log_det_iff_trace_inv_mul_sub_nonpos {K : Set (Matrix ι ι ℝ)}
    (hK : Convex ℝ K) (hKherm : ∀ B ∈ K, B.IsHermitian)
    {A : Matrix ι ι ℝ} (hA : A ∈ K) (hApd : A.PosDef) :
    (∀ B ∈ K, B.PosDef → -Real.log A.det ≤ -Real.log B.det) ↔
      ∀ B ∈ K, (A⁻¹ * (B - A)).trace ≤ 0 :=
  ⟨fun hmin B hB ↦ trace_inv_mul_sub_nonpos_of_isMinOn_neg_log_det hK hA hApd
      (fun C hC hCpd ↦ neg_le_neg_iff.mp (hmin C hC hCpd)) hB (hKherm B hB),
   fun htr B hB hBpd ↦ by linarith [log_det_le_add_trace_mul_sub hApd hBpd, htr B hB]⟩

/-- Trace-bound form of the first-order optimality characterization: `A ∈ K` (`A.PosDef`)
minimizes `-Real.log det` over convex Hermitian `K` iff `(A⁻¹ * B).trace ≤ Fintype.card ι`. -/
theorem isMinOn_neg_log_det_iff_trace_inv_mul_le_card {K : Set (Matrix ι ι ℝ)}
    (hK : Convex ℝ K) (hKherm : ∀ B ∈ K, B.IsHermitian)
    {A : Matrix ι ι ℝ} (hA : A ∈ K) (hApd : A.PosDef) :
    (∀ B ∈ K, B.PosDef → -Real.log A.det ≤ -Real.log B.det) ↔
      ∀ B ∈ K, (A⁻¹ * B).trace ≤ Fintype.card ι := by
  rw [isMinOn_neg_log_det_iff_trace_inv_mul_sub_nonpos hK hKherm hA hApd]
  refine forall₂_congr fun B _ ↦ ?_
  rw [trace_inv_mul_sub_self hApd.det_pos.ne', sub_nonpos]

end NegLogDetBarrier

/-! ### Concrete Two-Dimensional Non-Vacuity and Sharpness Witnesses -/

section LogDetWitnesses

/-- Positive-definite `Fin 2` witness: `1` is positive definite with `negLogDetEReal 1 = 0`. -/
theorem negLogDetEReal_one_finTwo :
    (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧ negLogDetEReal (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 :=
  ⟨PosDef.one, negLogDetEReal_one⟩

/-- Negative `Fin 2` barrier witness: `diag(1, 0)` is PSD, not positive definite, with barrier
value `⊤`. -/
theorem negLogDetEReal_diagonal_one_zero_finTwo :
    let E : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
    E.PosSemidef ∧ ¬ E.PosDef ∧ negLogDetEReal E = ⊤ := by
  intro E
  have hpsd : E.PosSemidef := by rw [posSemidef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hnpd : ¬ E.PosDef := by rw [posDef_diagonal_iff]; push Not; exact ⟨1, by norm_num⟩
  exact ⟨hpsd, hnpd, negLogDetEReal_of_not_posDef hnpd⟩

/-- Concrete `Fin 2` strict concavity witness: `D₁ = diag(1, 4)` and `D₂ = diag(4, 1)` satisfy
`(log det D₁ + log det D₂) / 2 < log det ((D₁ + D₂) / 2)`. -/
theorem strictConcave_log_det_witness_finTwo :
    let D₁ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 4]
    let D₂ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 1]
    D₁.PosDef ∧ D₂.PosDef ∧ D₁ ≠ D₂ ∧
      (1 / 2 : ℝ) * Real.log D₁.det + (1 / 2 : ℝ) * Real.log D₂.det <
        Real.log ((1 / 2 : ℝ) • D₁ + (1 / 2 : ℝ) • D₂).det := by
  intro D₁ D₂
  have hD₁ : D₁.PosDef := by rw [posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hD₂ : D₂.PosDef := by rw [posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hne : D₁ ≠ D₂ := fun h ↦ by
    have h00 : D₁ 0 0 = D₂ 0 0 := congrFun (congrFun h 0) 0
    norm_num [D₁, D₂] at h00
  exact ⟨hD₁, hD₂, hne,
    log_det_convex_combination_gt hD₁ hD₂ hne (by norm_num) (by norm_num) (by norm_num)⟩

/-- Sharpness witness for `B.PosDef` in `log_det_le_add_trace_mul_sub`: at `A = 1` and `B = 0`
(`PosSemidef`), totalized `Real.log 0 = 0` exceeds `Real.log 1 + trace (-1) = -2`. -/
theorem not_log_det_le_add_trace_mul_sub_of_zero_finTwo :
    (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧ (0 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ∧
      ¬ (Real.log (0 : Matrix (Fin 2) (Fin 2) ℝ).det ≤
          Real.log (1 : Matrix (Fin 2) (Fin 2) ℝ).det +
            ((1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * (0 - 1)).trace) :=
  ⟨PosDef.one, PosSemidef.zero, by simp [trace_one]⟩

end LogDetWitnesses

end Matrix
