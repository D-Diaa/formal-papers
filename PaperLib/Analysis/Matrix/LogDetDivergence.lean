/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Analysis.Matrix.LogDet
import PaperLib.Optimization.Conic.SymmFrobenius
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.PosDef

/-!
# Matrix Log-Determinant Divergence, Support Duality, and LogDet Balls

Burg / log-determinant divergence `Matrix.burgDiv`, SPD cone support bounds, spectral and
topological compactness of `Matrix.logDetBall`, and exact 1D duality via `Matrix.logDetDualObj`.

## Main declarations

- **Log-determinant divergence**: `Matrix.burgDiv`, `Matrix.burgDiv_congr`,
  `Matrix.burgDiv_conj`, `Matrix.burgDiv_conj_orthogonal`, `Matrix.burgDiv_nonneg`,
  `Matrix.burgDiv_eq_zero_iff`, `Matrix.burgDiv_eq_two_mul_toReal_klDiv`,
  `Matrix.strictConvexOn_burgDiv_left`, `Matrix.convexOn_burgDiv_left`,
  `Matrix.exists_burgDiv_ne_symm`, `Matrix.exists_burgDiv_ne_symm_finOne`.
- **SPD cone support**: `Matrix.IsHermitian.neg_posSemidef_iff_eigenvalues_nonpos`,
  `Matrix.trace_mul_le_maxEig_mul_trace_of_posSemidef`, `Matrix.trace_mul_le_maxEig_mul_trace`,
  `Matrix.trace_mul_le_zero_of_negSemidef_of_posSemidef`,
  `Matrix.trace_mul_neg_of_negSemidef_of_posDef`, `Matrix.tendsto_trace_mul_rankOne_atTop`,
  `Matrix.not_bddAbove_trace_mul_posDef`, `Matrix.iSup_trace_mul_posDef_eq_top`,
  `Matrix.isLUB_trace_mul_posDef_zero`, `Matrix.iSup_trace_mul_posDef_eq_zero`.
- **LogDet balls & duality**: `Matrix.logDetBall`, `Matrix.logDetBall_zero`,
  `Matrix.convex_logDetBall`, `Matrix.det_ge_and_trace_le_of_mem_logDetBall`,
  `Matrix.isCompact_logDetBall`, `Matrix.logDetDualObj`, `Matrix.logDetDualObj_sub_trace_mul_eq`,
  `Matrix.trace_mul_le_logDetDualObj`, `Matrix.eq_of_trace_mul_eq_logDetDualObj`,
  `Matrix.hasDerivAt_logDetDualObj`, `Matrix.existsUnique_logDet_primal_dual_attainment`,
  `Matrix.sSup_trace_mul_logDetBall_eq_sInf_logDetDualObj`, `Matrix.burgDiv_witness_finTwo`.
-/

public section

noncomputable section

open Filter Topology
open scoped MatrixOrder Matrix.Norms.Elementwise

namespace Matrix

/-! ### 1. Log-Determinant Divergence (`Matrix.burgDiv`) -/

section BurgDiv

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Log-determinant (Burg) divergence `D_ld(Ω₁ ‖ Ω₂) = tr(Ω₁ Ω₂⁻¹) - log det(Ω₁ Ω₂⁻¹) - |ι|`. -/
def burgDiv (Ω₁ Ω₂ : Matrix ι ι ℝ) : ℝ :=
  (Ω₁ * Ω₂⁻¹).trace - Real.log (Ω₁ * Ω₂⁻¹).det - Fintype.card ι

/-- Definitional unfolding of `Matrix.burgDiv`. -/
theorem burgDiv_def (Ω₁ Ω₂ : Matrix ι ι ℝ) :
    burgDiv Ω₁ Ω₂ = (Ω₁ * Ω₂⁻¹).trace - Real.log (Ω₁ * Ω₂⁻¹).det - Fintype.card ι := by rfl

/-- Log-determinant divergence relative to the identity matrix `1`. -/
@[simp, grind =]
theorem burgDiv_one_right (M : Matrix ι ι ℝ) :
    burgDiv M 1 = M.trace - Real.log M.det - Fintype.card ι := by simp [burgDiv]

/-- Explicit trace-and-log-determinant expansion of `burgDiv` for positive-definite matrices. -/
theorem burgDiv_eq_trace_sub_log_div {Ω₁ Ω₂ : Matrix ι ι ℝ} (h₁ : Ω₁.PosDef) (h₂ : Ω₂.PosDef) :
    burgDiv Ω₁ Ω₂ =
      (Ω₁ * Ω₂⁻¹).trace - (Real.log Ω₁.det - Real.log Ω₂.det) - Fintype.card ι := by
  rw [burgDiv_def, det_mul, det_nonsing_inv, Ring.inverse_eq_inv,
    Real.log_mul h₁.det_pos.ne' (inv_ne_zero h₂.det_pos.ne'), Real.log_inv]; ring

/-- Congruence reduction to `1` via `Ω₂⁻¹/²` for `h₂ : Ω₂.PosDef`. -/
theorem burgDiv_eq_trace_sub_log_det_invSqrt (Ω₁ : Matrix ι ι ℝ) {Ω₂ : Matrix ι ι ℝ}
    (h₂ : Ω₂.PosDef) :
    burgDiv Ω₁ Ω₂ = burgDiv (PosDef.invSqrt h₂ * Ω₁ * PosDef.invSqrt h₂) 1 := by
  set R := PosDef.invSqrt h₂; have hRR : R * R = Ω₂⁻¹ := PosDef.invSqrt_mul_invSqrt h₂
  rw [burgDiv_def, burgDiv_one_right,
    show (R * Ω₁ * R).trace = (Ω₁ * Ω₂⁻¹).trace by
      rw [trace_mul_comm, ← Matrix.mul_assoc, hRR, trace_mul_comm],
    show (R * Ω₁ * R).det = (Ω₁ * Ω₂⁻¹).det by
      rw [det_mul, det_mul, mul_comm R.det Ω₁.det, mul_assoc, ← det_mul R R, hRR, det_mul]]

private lemma burgDiv_eq_of_conj_inv {A₁ A₂ B₁ B₂ C : Matrix ι ι ℝ} (hC : IsUnit C)
    (hprod : A₁ * A₂⁻¹ = C * (B₁ * B₂⁻¹) * C⁻¹) : burgDiv A₁ A₂ = burgDiv B₁ B₂ := by
  have hCdet : C.det ≠ 0 := ((isUnit_iff_isUnit_det C).mp hC).ne_zero
  have hCinv := nonsing_inv_mul C (isUnit_iff_ne_zero.mpr hCdet)
  rw [burgDiv_def, burgDiv_def,
    show (A₁ * A₂⁻¹).trace = (B₁ * B₂⁻¹).trace by
      rw [hprod, trace_mul_comm, ← Matrix.mul_assoc, hCinv, Matrix.one_mul],
    show (A₁ * A₂⁻¹).det = (B₁ * B₂⁻¹).det by
      rw [hprod, det_mul, det_mul, det_nonsing_inv, Ring.inverse_eq_inv]; field_simp [hCdet]]

/-- Congruence invariance: `burgDiv (C * Ω₁ * Cᵀ) (C * Ω₂ * Cᵀ) = burgDiv Ω₁ Ω₂`. -/
theorem burgDiv_congr {C : Matrix ι ι ℝ} (hC : IsUnit C) (Ω₁ Ω₂ : Matrix ι ι ℝ) :
    burgDiv (C * Ω₁ * Cᵀ) (C * Ω₂ * Cᵀ) = burgDiv Ω₁ Ω₂ := by
  have hCTmul := mul_nonsing_inv Cᵀ
    (isUnit_iff_ne_zero.mpr (det_transpose C ▸ ((isUnit_iff_isUnit_det C).mp hC).ne_zero))
  refine burgDiv_eq_of_conj_inv hC ?_; rw [mul_inv_rev, mul_inv_rev]
  simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Cᵀ (Cᵀ)⁻¹, hCTmul, Matrix.one_mul]

/-- Similarity invariance: `burgDiv (C * Ω₁ * C⁻¹) (C * Ω₂ * C⁻¹) = burgDiv Ω₁ Ω₂`. -/
theorem burgDiv_conj {C : Matrix ι ι ℝ} (hC : IsUnit C) (Ω₁ Ω₂ : Matrix ι ι ℝ) :
    burgDiv (C * Ω₁ * C⁻¹) (C * Ω₂ * C⁻¹) = burgDiv Ω₁ Ω₂ := by
  have hCinv :=
    nonsing_inv_mul C (isUnit_iff_ne_zero.mpr ((isUnit_iff_isUnit_det C).mp hC).ne_zero)
  refine burgDiv_eq_of_conj_inv hC ?_; rw [mul_inv_rev, mul_inv_rev, inv_eq_right_inv hCinv]
  simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc C⁻¹ C, hCinv, Matrix.one_mul]

/-- Orthogonal congruence invariance: for `U ∈ orthogonalGroup ι ℝ`,
`burgDiv (U * Ω₁ * Uᵀ) (U * Ω₂ * Uᵀ) = burgDiv Ω₁ Ω₂`. -/
theorem burgDiv_conj_orthogonal {U : Matrix ι ι ℝ} (hU : U ∈ orthogonalGroup ι ℝ)
    (Ω₁ Ω₂ : Matrix ι ι ℝ) : burgDiv (U * Ω₁ * Uᵀ) (U * Ω₂ * Uᵀ) = burgDiv Ω₁ Ω₂ :=
  burgDiv_congr
    ⟨⟨U, Uᵀ, (mem_orthogonalGroup_iff _ _).mp hU, (mem_orthogonalGroup_iff' _ _).mp hU⟩, rfl⟩
    Ω₁ Ω₂

/-- Nonnegativity of `Matrix.burgDiv` on positive-definite matrices. -/
theorem burgDiv_nonneg {Ω₁ Ω₂ : Matrix ι ι ℝ} (h₁ : Ω₁.PosDef) (h₂ : Ω₂.PosDef) :
    0 ≤ burgDiv Ω₁ Ω₂ := by
  rw [burgDiv_eq_trace_sub_log_det_invSqrt Ω₁ h₂, burgDiv_one_right]
  linarith [log_det_le_trace_sub_card (PosDef.posDef_invSqrt_mul_mul_invSqrt h₂ h₁)]

private lemma sqrt_mul_invSqrt_conj {Ω₀ Ω : Matrix ι ι ℝ} (h₀ : Ω₀.PosDef) :
    CFC.sqrt Ω₀ * (PosDef.invSqrt h₀ * Ω * PosDef.invSqrt h₀) * CFC.sqrt Ω₀ = Ω := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (CFC.sqrt Ω₀) (PosDef.invSqrt h₀), PosDef.sqrt_mul_invSqrt h₀,
    Matrix.one_mul, PosDef.invSqrt_mul_sqrt h₀, Matrix.mul_one]

/-- Indiscernibility: for positive-definite `Ω₁, Ω₂`, `burgDiv Ω₁ Ω₂ = 0 ↔ Ω₁ = Ω₂`. -/
theorem burgDiv_eq_zero_iff {Ω₁ Ω₂ : Matrix ι ι ℝ} (h₁ : Ω₁.PosDef) (h₂ : Ω₂.PosDef) :
    burgDiv Ω₁ Ω₂ = 0 ↔ Ω₁ = Ω₂ := by
  set M := PosDef.invSqrt h₂ * Ω₁ * PosDef.invSqrt h₂
  have hM : M.PosDef := PosDef.posDef_invSqrt_mul_mul_invSqrt h₂ h₁
  rw [burgDiv_eq_trace_sub_log_det_invSqrt Ω₁ h₂, burgDiv_one_right,
    show M.trace - Real.log M.det - Fintype.card ι = 0 ↔
      Real.log M.det = M.trace - Fintype.card ι from ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    log_det_eq_trace_sub_card_iff hM]
  refine ⟨fun heq ↦ ?_, by rintro rfl; exact PosDef.invSqrt_mul_self_mul_invSqrt h₂⟩
  have hconj : CFC.sqrt Ω₂ * M * CFC.sqrt Ω₂ = Ω₁ := sqrt_mul_invSqrt_conj h₂
  rw [← hconj, heq, Matrix.mul_one, CFC.sqrt_mul_sqrt_self Ω₂ h₂.posSemidef.nonneg]

/-- `Matrix.burgDiv Ω Ω = 0` for any positive-definite matrix `Ω`. -/
theorem burgDiv_self {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) : burgDiv Ω Ω = 0 :=
  (burgDiv_eq_zero_iff hΩ hΩ).mpr rfl

/-- Bridge to multivariate Gaussian KL divergence: for positive-definite `Ω₁, Ω₂` and mean `m`,
`burgDiv Ω₁ Ω₂ = 2 * (klDiv (multivariateGaussian m Ω₁) (multivariateGaussian m Ω₂)).toReal`. -/
theorem burgDiv_eq_two_mul_toReal_klDiv {Ω₁ Ω₂ : Matrix ι ι ℝ}
    (h₁ : Ω₁.PosDef) (h₂ : Ω₂.PosDef) (m : EuclideanSpace ℝ ι) :
    burgDiv Ω₁ Ω₂ =
      2 * (InformationTheory.klDiv (ProbabilityTheory.multivariateGaussian m Ω₁)
        (ProbabilityTheory.multivariateGaussian m Ω₂)).toReal := by
  rw [InformationTheory.toReal_klDiv_multivariateGaussian_same_mean m h₁ h₂,
    burgDiv_eq_trace_sub_log_div h₁ h₂, Real.log_div h₂.det_pos.ne' h₁.det_pos.ne',
    trace_mul_comm]; ring

/-- `Ω ↦ burgDiv Ω Ω₀` is strictly convex on `{Ω | Ω.PosDef}` whenever `Ω₀.det ≠ 0`. -/
theorem strictConvexOn_burgDiv_left {Ω₀ : Matrix ι ι ℝ} (h₀ : Ω₀.det ≠ 0) :
    StrictConvexOn ℝ {Ω : Matrix ι ι ℝ | Ω.PosDef} (fun Ω ↦ burgDiv Ω Ω₀) := by
  have hinv : (Ω₀⁻¹).det ≠ 0 := by rw [det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero h₀
  have hg : ConvexOn ℝ {Ω : Matrix ι ι ℝ | Ω.PosDef} (fun Ω ↦ (Ω * Ω₀⁻¹).trace) :=
    ⟨TauCeti.convex_setOfPred_posDef, fun x _ y _ a b _ _ _ ↦ by
      simp only [add_mul, smul_mul, trace_add, trace_smul, smul_eq_mul, le_refl]⟩
  have hsc := (strictConvexOn_neg_log_det_posDef (ι := ι)).add_convexOn hg
  refine ⟨TauCeti.convex_setOfPred_posDef, fun x hx y hy hne a b ha hb hab ↦ ?_⟩
  set C : ℝ := Real.log (Ω₀⁻¹).det + Fintype.card ι
  have heq (Ω : Matrix ι ι ℝ) (hΩ : Ω.PosDef) :
      burgDiv Ω Ω₀ = (-Real.log Ω.det + (Ω * Ω₀⁻¹).trace) - C := by
    rw [burgDiv_def, det_mul, Real.log_mul hΩ.det_pos.ne' hinv]; ring
  dsimp only
  rw [heq _ (TauCeti.convex_setOfPred_posDef hx hy ha.le hb.le hab), heq x hx, heq y hy,
    show a • ((-Real.log x.det + (x * Ω₀⁻¹).trace) - C) +
        b • ((-Real.log y.det + (y * Ω₀⁻¹).trace) - C) =
      (a • (-Real.log x.det + (x * Ω₀⁻¹).trace) +
        b • (-Real.log y.det + (y * Ω₀⁻¹).trace)) - C by
      simp only [smul_eq_mul]; linear_combination -C * hab]
  exact sub_lt_sub_right (hsc.2 hx hy hne ha hb hab) C

/-- `Ω ↦ burgDiv Ω Ω₀` is convex on `{Ω | Ω.PosDef}` for every reference matrix `Ω₀`. -/
theorem convexOn_burgDiv_left (Ω₀ : Matrix ι ι ℝ) :
    ConvexOn ℝ {Ω : Matrix ι ι ℝ | Ω.PosDef} (fun Ω ↦ burgDiv Ω Ω₀) := by
  by_cases h₀ : Ω₀.det = 0
  · have hinv : (Ω₀⁻¹).det = 0 := by rw [det_nonsing_inv, h₀, Ring.inverse_zero]
    rw [show (fun Ω : Matrix ι ι ℝ ↦ burgDiv Ω Ω₀) =
        fun Ω ↦ (Ω * Ω₀⁻¹).trace - (Fintype.card ι : ℝ) by
      ext Ω; rw [burgDiv_def, det_mul, hinv, mul_zero, Real.log_zero, sub_zero]]
    refine ⟨TauCeti.convex_setOfPred_posDef, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [add_mul, smul_mul, trace_add, trace_smul, smul_eq_mul, sub_le_iff_le_add]
    nlinarith
  · exact (strictConvexOn_burgDiv_left h₀).convexOn

/-- Non-symmetry witness on `Fin 1`: `burgDiv` is asymmetric on positive-definite matrices. -/
theorem exists_burgDiv_ne_symm_finOne :
    ∃ Ω₁ Ω₂ : Matrix (Fin 1) (Fin 1) ℝ, Ω₁.PosDef ∧ Ω₂.PosDef ∧
      burgDiv Ω₁ Ω₂ ≠ burgDiv Ω₂ Ω₁ := by
  let Ω₁ : Matrix (Fin 1) (Fin 1) ℝ := 1; have h₁ : Ω₁.PosDef := PosDef.one
  let Ω₂ : Matrix (Fin 1) (Fin 1) ℝ := diagonal ![Real.exp 3]
  have h₂ : Ω₂.PosDef := PosDef.diagonal fun i ↦ by fin_cases i; exact Real.exp_pos 3
  have hinv₂ : Ω₂⁻¹ = diagonal ![Real.exp (-3)] := inv_eq_right_inv <| by
    ext i j; fin_cases i; fin_cases j; simp [Ω₂, Real.exp_neg]
  have h12 : burgDiv Ω₁ Ω₂ = Real.exp (-3) + 2 := by
    rw [burgDiv_eq_trace_sub_log_div h₁ h₂, hinv₂]; simp [Ω₁, Ω₂, trace_diagonal]; ring
  have h21 : burgDiv Ω₂ Ω₁ = Real.exp 3 - 4 := by
    rw [burgDiv_eq_trace_sub_log_div h₂ h₁]; simp [Ω₁, Ω₂, trace_diagonal]; ring
  have hlt1 : Real.exp (-3) + 2 < 3 := by
    linarith [Real.exp_lt_one_iff.mpr (show (-3 : ℝ) < 0 by norm_num)]
  have hpow : (2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := by
    gcongr; linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  rw [← Real.exp_nat_mul] at hpow; norm_num at hpow
  exact ⟨Ω₁, Ω₂, h₁, h₂, by linarith⟩

end BurgDiv

/-! ### 2. Support Function of the Positive-Definite Cone -/

section SPDConeSupport

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma spectral_smul_one_sub_smul {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (c γ : ℝ) :
    c • (1 : Matrix ι ι ℝ) - γ • M = (hM.eigenvectorUnitary : Matrix ι ι ℝ) *
      diagonal (fun i ↦ c - γ * hM.eigenvalues i) *
      star (hM.eigenvectorUnitary : Matrix ι ι ℝ) := by
  let U : Matrix ι ι ℝ := hM.eigenvectorUnitary
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
  have hspec : M = U * diagonal hM.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hM.spectral_theorem
  rw [show c • (1 : Matrix ι ι ℝ) = U * (c • 1) * star U by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU],
    show γ • M = U * diagonal (fun i ↦ γ * hM.eigenvalues i) * star U by
      conv_lhs => rw [hspec]; rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext i j; by_cases h : i = j <;> simp [h],
    ← sub_mul, ← mul_sub]
  congr 2; ext i j; by_cases h : i = j <;> simp [h]

private lemma spectral_diag_sub_posSemidef_iff {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (c : ℝ) :
    (c • (1 : Matrix ι ι ℝ) - A).PosSemidef ↔ ∀ i, hA.eigenvalues i ≤ c := by
  let U : Matrix ι ι ℝ := hA.eigenvectorUnitary
  have hU : IsUnit U :=
    ⟨⟨U, star U, Unitary.coe_mul_star_self _, Unitary.coe_star_mul_self _⟩, rfl⟩
  have hspec := spectral_smul_one_sub_smul hA c 1; rw [one_smul] at hspec; rw [hspec]
  rw [show (U * diagonal (fun i ↦ c - 1 * hA.eigenvalues i) * star U).PosSemidef ↔
      (diagonal (fun i ↦ c - 1 * hA.eigenvalues i)).PosSemidef by
      simpa only [star_star U] using IsUnit.posSemidef_star_right_conjugate_iff
        (x := diagonal (fun i ↦ c - 1 * hA.eigenvalues i)) hU,
    posSemidef_diagonal_iff]
  simp only [one_mul, sub_nonneg]

/-- A real Hermitian matrix `A` has `-A` positive semidefinite iff all eigenvalues are `≤ 0`. -/
theorem IsHermitian.neg_posSemidef_iff_eigenvalues_nonpos {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) : (-A).PosSemidef ↔ ∀ i, hA.eigenvalues i ≤ 0 := by
  simpa using spectral_diag_sub_posSemidef_iff hA 0

/-- Trace bound `(A * Ω).trace ≤ λ_max(A) * Ω.trace` for Hermitian `A` and `Ω.PosSemidef`. -/
theorem trace_mul_le_maxEig_mul_trace_of_posSemidef {A Ω : Matrix ι ι ℝ} [Nonempty ι]
    (hA : A.IsHermitian) (hΩ : Ω.PosSemidef) :
    (A * Ω).trace ≤ (Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues) * Ω.trace := by
  let c := Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues
  have htr := ((spectral_diag_sub_posSemidef_iff hA c).mpr fun i ↦
    Finset.le_sup' hA.eigenvalues (Finset.mem_univ i)).trace_mul_nonneg hΩ
  rw [sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul, smul_eq_mul] at htr
  linarith

/-- Trace bound `(A * Ω).trace ≤ λ_max(A) * Ω.trace` for Hermitian `A` and `Ω.PosDef`. -/
theorem trace_mul_le_maxEig_mul_trace {A Ω : Matrix ι ι ℝ} [Nonempty ι]
    (hA : A.IsHermitian) (hΩ : Ω.PosDef) :
    (A * Ω).trace ≤ (Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues) * Ω.trace :=
  trace_mul_le_maxEig_mul_trace_of_posSemidef hA hΩ.posSemidef

omit [DecidableEq ι] in
/-- If `-A` and `Ω` are positive semidefinite, then `(A * Ω).trace ≤ 0`. -/
theorem trace_mul_le_zero_of_negSemidef_of_posSemidef {A Ω : Matrix ι ι ℝ}
    (hA : (-A).PosSemidef) (hΩ : Ω.PosSemidef) : (A * Ω).trace ≤ 0 := by
  have h := hA.trace_mul_nonneg hΩ; rw [neg_mul, trace_neg] at h; linarith

omit [DecidableEq ι] in
/-- If `-A` is positive semidefinite with `A ≠ 0` and `Ω` is positive definite, then
`(A * Ω).trace < 0`. -/
theorem trace_mul_neg_of_negSemidef_of_posDef {A Ω : Matrix ι ι ℝ}
    (hA : (-A).PosSemidef) (hAne : A ≠ 0) (hΩ : Ω.PosDef) : (A * Ω).trace < 0 := by
  classical
  refine lt_of_le_of_ne
    (trace_mul_le_zero_of_negSemidef_of_posSemidef hA hΩ.posSemidef) fun h ↦ ?_
  have hmul := (hA.trace_mul_eq_zero_iff hΩ.posSemidef).mp
    (by rw [neg_mul, trace_neg, h, neg_zero])
  exact hAne <| neg_eq_zero.mp <| by
    rw [← Matrix.mul_one (-A),
      ← mul_nonsing_inv Ω (isUnit_iff_ne_zero.mpr hΩ.det_pos.ne'),
      ← Matrix.mul_assoc, hmul, Matrix.zero_mul]

/-- Along `t ↦ 1 + t • vecMulVec v v` for an eigenvector `v` with `hA.eigenvalues i > 0`,
`1 + t • vecMulVec v v` stays positive definite (`t ≥ 0`) and its trace against `A` diverges. -/
theorem tendsto_trace_mul_rankOne_atTop {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {i : ι} (hi : 0 < hA.eigenvalues i) :
    ∃ v : ι → ℝ, (∀ t ≥ (0 : ℝ), (1 + t • vecMulVec v v).PosDef) ∧
      Tendsto (fun t : ℝ ↦ (A * (1 + t • vecMulVec v v)).trace) atTop atTop := by
  let U : Matrix ι ι ℝ := hA.eigenvectorUnitary; let v : ι → ℝ := fun j ↦ U j i
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hstar_v : star U *ᵥ v = Pi.single i 1 := by
    ext k; simpa [U, v, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply,
      Pi.single_apply, eq_comm] using congrFun (congrFun hUU k) i
  have hspec : A = U * diagonal hA.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hAv : A *ᵥ v = hA.eigenvalues i • v := by
    conv_lhs => rw [hspec]
    rw [← mulVec_mulVec, ← mulVec_mulVec, hstar_v,
      show diagonal hA.eigenvalues *ᵥ Pi.single i 1 = hA.eigenvalues i • Pi.single i 1 by
        ext k; by_cases hk : k = i <;> simp [mulVec_diagonal, hk], mulVec_smul]
    congr 1; ext k; simp [v, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hvv : v ⬝ᵥ v = 1 := by
    simpa [U, v, Matrix.mul_apply, dotProduct] using congrFun (congrFun hUU i) i
  refine ⟨v, fun t ht ↦ PosDef.one.add_posSemidef ?_, ?_⟩
  · simpa only [star_trivial] using (posSemidef_vecMulVec_self_star v).smul ht
  · rw [show (fun t : ℝ ↦ (A * (1 + t • vecMulVec v v)).trace) =
        fun t : ℝ ↦ A.trace + t * hA.eigenvalues i by
      ext t; rw [mul_add, Matrix.mul_one, trace_add, Matrix.mul_smul, trace_smul, smul_eq_mul,
        mul_vecMulVec, trace_vecMulVec, dotProduct_comm, hAv, dotProduct_smul, smul_eq_mul,
        hvv, mul_one]]
    exact tendsto_const_nhds.add_atTop (tendsto_id.atTop_mul_const hi)

/-- If Hermitian `A` has a positive eigenvalue, `Ω ↦ (A * Ω).trace` is unbounded above on
`{Ω | Ω.PosDef}`. -/
theorem not_bddAbove_trace_mul_posDef {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hex : ∃ i, 0 < hA.eigenvalues i) :
    ¬ BddAbove ((fun Ω : Matrix ι ι ℝ ↦ (A * Ω).trace) '' {Ω | Ω.PosDef}) := by
  obtain ⟨i, hi⟩ := hex; obtain ⟨v, hpd, htend⟩ := tendsto_trace_mul_rankOne_atTop hA hi
  rintro ⟨M, hM⟩; obtain ⟨t, hgt, ht0⟩ :=
    ((htend.eventually_gt_atTop M).and (eventually_ge_atTop (0 : ℝ))).exists
  exact not_lt_of_ge (hM ⟨1 + t • vecMulVec v v, hpd t ht0, rfl⟩) hgt

/-- Support function in `EReal`: if Hermitian `A` has a positive eigenvalue,
`⨆ Ω : {Ω // Ω.PosDef}, ((A * Ω.1).trace : EReal) = ⊤`. -/
theorem iSup_trace_mul_posDef_eq_top {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hex : ∃ i, 0 < hA.eigenvalues i) :
    (⨆ Ω : {Ω : Matrix ι ι ℝ // Ω.PosDef}, ((A * Ω.1).trace : EReal)) = ⊤ := by
  rw [iSup_eq_top]; intro b hb
  obtain ⟨r, hbr⟩ : ∃ r : ℝ, b < (r : EReal) := by
    induction b using EReal.rec with
    | bot => exact ⟨0, EReal.bot_lt_coe 0⟩
    | top => exact absurd rfl hb.ne
    | coe c => exact ⟨c + 1, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  have hnb := not_bddAbove_trace_mul_posDef hA hex; rw [bddAbove_def] at hnb; push Not at hnb
  obtain ⟨_, ⟨Ω, hΩ, rfl⟩, hy⟩ := hnb r
  exact ⟨⟨Ω, hΩ⟩, hbr.trans (EReal.coe_lt_coe_iff.mpr hy)⟩

omit [DecidableEq ι] in
private lemma exists_posDef_trace_gt {A : Matrix ι ι ℝ} {u : ℝ} (hu : u < 0) :
    ∃ Ω : Matrix ι ι ℝ, Ω.PosDef ∧ u < (A * Ω).trace := by
  classical
  let c : ℝ := (-u) / (2 * (|A.trace| + 1))
  have hc : 0 < c := div_pos (neg_pos.mpr hu) (by positivity)
  refine ⟨c • 1, PosDef.one.smul hc, ?_⟩
  rw [mul_smul_comm, Matrix.mul_one, trace_smul, smul_eq_mul]
  have h1 : |c * A.trace| ≤ -u / 2 := by
    rw [abs_mul, abs_of_pos hc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg A.trace]
  linarith [neg_abs_le (c * A.trace)]

omit [DecidableEq ι] in
/-- If `-A` is positive semidefinite, `0` is the least upper bound of
`(fun Ω ↦ (A * Ω).trace) '' {Ω | Ω.PosDef}`. -/
theorem isLUB_trace_mul_posDef_zero {A : Matrix ι ι ℝ} (hA : (-A).PosSemidef) :
    IsLUB ((fun Ω : Matrix ι ι ℝ ↦ (A * Ω).trace) '' {Ω | Ω.PosDef}) 0 :=
  ⟨by rintro _ ⟨Ω, hΩ, rfl⟩; exact trace_mul_le_zero_of_negSemidef_of_posSemidef hA hΩ.posSemidef,
    fun _ hu ↦ le_of_not_gt fun hlt ↦ let ⟨Ω, hΩ, hgt⟩ := exists_posDef_trace_gt (A := A) hlt
      not_lt_of_ge (hu ⟨Ω, hΩ, rfl⟩) hgt⟩

omit [DecidableEq ι] in
/-- Support function in `EReal`: if `-A` is positive semidefinite,
`⨆ Ω : {Ω // Ω.PosDef}, ((A * Ω.1).trace : EReal) = 0`. -/
theorem iSup_trace_mul_posDef_eq_zero {A : Matrix ι ι ℝ} (hA : (-A).PosSemidef) :
    (⨆ Ω : {Ω : Matrix ι ι ℝ // Ω.PosDef}, ((A * Ω.1).trace : EReal)) = 0 := by
  classical
  refine le_antisymm (iSup_le fun Ω ↦ EReal.coe_nonpos.mpr
    (trace_mul_le_zero_of_negSemidef_of_posSemidef hA Ω.2.posSemidef)) ?_
  by_contra hlt; rw [not_le] at hlt
  let f : {Ω : Matrix ι ι ℝ // Ω.PosDef} → EReal := fun Ω ↦ ((A * Ω.1).trace : EReal)
  have hS_ne_bot : ⨆ Ω, f Ω ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) (le_iSup f ⟨1, PosDef.one⟩))
  have hcoe : ⨆ Ω, f Ω = (((⨆ Ω, f Ω).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal hlt.ne_top hS_ne_bot).symm
  obtain ⟨Ω, hΩ, hgt⟩ := exists_posDef_trace_gt (A := A) (EReal.coe_lt_coe_iff.mp (hcoe ▸ hlt))
  have hle : f ⟨Ω, hΩ⟩ ≤ ⨆ Ω', f Ω' := le_iSup f ⟨Ω, hΩ⟩; rw [hcoe, EReal.coe_le_coe_iff] at hle
  linarith

end SPDConeSupport

/-! ### 3. Log-Determinant Balls: Convexity, Spectral Bounds, and Compactness -/

section LogDetBall

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Closed log-determinant ball `{Ω : Matrix ι ι ℝ | Ω.PosDef ∧ burgDiv Ω Ω₀ ≤ ρ}`. -/
def logDetBall (Ω₀ : Matrix ι ι ℝ) (ρ : ℝ) : Set (Matrix ι ι ℝ) :=
  {Ω | Ω.PosDef ∧ burgDiv Ω Ω₀ ≤ ρ}

/-- Definitional unfolding of `Matrix.logDetBall`. -/
theorem logDetBall_def (Ω₀ : Matrix ι ι ℝ) (ρ : ℝ) :
    logDetBall Ω₀ ρ = {Ω | Ω.PosDef ∧ burgDiv Ω Ω₀ ≤ ρ} := by rfl

/-- Membership characterization for `Matrix.logDetBall`. -/
@[simp, grind =]
theorem mem_logDetBall_iff {Ω₀ Ω : Matrix ι ι ℝ} {ρ : ℝ} :
    Ω ∈ logDetBall Ω₀ ρ ↔ Ω.PosDef ∧ burgDiv Ω Ω₀ ≤ ρ := by rfl

/-- `Ω₀ ∈ logDetBall Ω₀ ρ` whenever `Ω₀.PosDef` and `0 ≤ ρ`. -/
theorem self_mem_logDetBall {Ω₀ : Matrix ι ι ℝ} {ρ : ℝ} (h₀ : Ω₀.PosDef) (hρ : 0 ≤ ρ) :
    Ω₀ ∈ logDetBall Ω₀ ρ := ⟨h₀, by rw [burgDiv_self h₀]; exact hρ⟩

/-- For `Ω₀.PosDef` and `ρ < 0`, `logDetBall Ω₀ ρ = ∅`. -/
theorem logDetBall_eq_empty_of_neg {Ω₀ : Matrix ι ι ℝ} {ρ : ℝ} (h₀ : Ω₀.PosDef) (hρ : ρ < 0) :
    logDetBall Ω₀ ρ = ∅ := by
  ext Ω; simp only [mem_logDetBall_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hΩ; linarith [burgDiv_nonneg hΩ h₀]

/-- For `Ω₀.PosDef`, `logDetBall Ω₀ 0 = {Ω₀}`. -/
theorem logDetBall_zero {Ω₀ : Matrix ι ι ℝ} (h₀ : Ω₀.PosDef) : logDetBall Ω₀ 0 = {Ω₀} := by
  ext Ω; simp only [mem_logDetBall_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hΩ, hle⟩ ↦ (burgDiv_eq_zero_iff hΩ h₀).mp
      (le_antisymm hle (burgDiv_nonneg hΩ h₀)),
    fun heq ↦ by subst heq; exact self_mem_logDetBall h₀ le_rfl⟩

/-- Every log-determinant ball `logDetBall Ω₀ ρ` is convex. -/
theorem convex_logDetBall (Ω₀ : Matrix ι ι ℝ) (ρ : ℝ) : Convex ℝ (logDetBall Ω₀ ρ) := by
  simpa only [logDetBall_def, Set.mem_ofPred_eq] using (convexOn_burgDiv_left Ω₀).convex_le ρ

private lemma scalar_logDet_bounds {x ρ : ℝ} (hx : 0 < x) (hle : x - Real.log x - 1 ≤ ρ) :
    Real.exp (-(ρ + 1)) ≤ x ∧ x ≤ 2 * (ρ + Real.log 2) := by
  have hlo : Real.exp (-(ρ + 1)) ≤ x := by
    simpa only [Real.exp_log hx] using
      Real.exp_le_exp.mpr (show -(ρ + 1) ≤ Real.log x by linarith)
  have hh := Real.log_le_sub_one_of_pos (show 0 < x / 2 by positivity)
  rw [Real.log_div hx.ne' two_ne_zero] at hh; exact ⟨hlo, by linarith⟩

omit [DecidableEq ι] in
private lemma abs_apply_le_trace_of_posSemidef {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (i j : ι) : |M i j| ≤ M.trace := by
  classical
  by_cases hij : i = j
  · subst hij; rw [abs_of_nonneg hM.diag_nonneg]
    exact Finset.single_le_sum (f := fun k ↦ M k k) (fun _ _ ↦ hM.diag_nonneg) (Finset.mem_univ i)
  · have hsum : M i i + M j j ≤ M.trace := by
      have hpair := Finset.sum_le_sum_of_subset_of_nonneg (s := ({i, j} : Finset ι))
        (t := Finset.univ) (f := fun k ↦ M k k) (Finset.subset_univ _) fun _ _ _ ↦ hM.diag_nonneg
      rwa [Finset.sum_pair hij] at hpair
    have hquad (s : ℝ) (hs : s ^ 2 = 1) : 0 ≤ M i i + 2 * s * M i j + M j j := by
      let v : ι → ℝ := fun k ↦ (if k = i then 1 else 0) + (if k = j then s else 0)
      have h0 := hM.dotProduct_mulVec_nonneg v
      have hji : M j i = M i j := by
        simpa only [star_trivial] using (hM.isHermitian.apply j i).symm
      have hexp : star v ⬝ᵥ M *ᵥ v = M i i + 2 * s * M i j + s ^ 2 * M j j := by
        simp only [v, dotProduct, mulVec, star_trivial, add_mul, mul_add, mul_ite, ite_mul,
          zero_mul, mul_zero, one_mul, mul_one, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, hji]; ring
      rw [hexp, hs, one_mul] at h0; exact h0
    have hp := hquad 1 (by norm_num); have hm := hquad (-1) (by norm_num)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma invSqrt_conj_eigenvalues_bounds {Ω₀ Ω : Matrix ι ι ℝ} {ρ : ℝ}
    (h₀ : Ω₀.PosDef) (hmem : Ω ∈ logDetBall Ω₀ ρ) :
    let hM := PosDef.posDef_invSqrt_mul_mul_invSqrt h₀ hmem.1
    ∀ i : ι, Real.exp (-(ρ + 1)) ≤ hM.isHermitian.eigenvalues i ∧
      hM.isHermitian.eigenvalues i ≤ 2 * (ρ + Real.log 2) := by
  intro hM i; set M := PosDef.invSqrt h₀ * Ω * PosDef.invSqrt h₀
  have htr : M.trace = ∑ k, hM.isHermitian.eigenvalues k := by
    simpa using hM.isHermitian.trace_eq_sum_eigenvalues
  have hdet : M.det = ∏ k, hM.isHermitian.eigenvalues k := by
    simpa using hM.isHermitian.det_eq_prod_eigenvalues
  have hsum : ∑ k : ι, (hM.isHermitian.eigenvalues k -
      Real.log (hM.isHermitian.eigenvalues k) - 1) ≤ ρ := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← htr,
      ← Real.log_prod fun k _ ↦ (hM.eigenvalues_pos k).ne', ← hdet,
      show ∑ _k : ι, (1 : ℝ) = Fintype.card ι by simp, ← burgDiv_one_right M,
      ← burgDiv_eq_trace_sub_log_det_invSqrt Ω h₀]
    exact hmem.2
  exact scalar_logDet_bounds (hM.eigenvalues_pos i) <| le_trans (Finset.single_le_sum
    (f := fun k ↦ hM.isHermitian.eigenvalues k - Real.log (hM.isHermitian.eigenvalues k) - 1)
    (fun k _ ↦ by linarith [Real.log_le_sub_one_of_pos (hM.eigenvalues_pos k)])
    (Finset.mem_univ i)) hsum

/-- Uniform determinant lower bound and trace upper bound on `logDetBall Ω₀ ρ` (`Ω₀.PosDef`). -/
theorem det_ge_and_trace_le_of_mem_logDetBall {Ω₀ Ω : Matrix ι ι ℝ} {ρ : ℝ}
    (h₀ : Ω₀.PosDef) (hmem : Ω ∈ logDetBall Ω₀ ρ) :
    Ω₀.det * (Real.exp (-(ρ + 1))) ^ Fintype.card ι ≤ Ω.det ∧
      Ω.trace ≤ 2 * (ρ + Real.log 2) * Ω₀.trace := by
  set M := PosDef.invSqrt h₀ * Ω * PosDef.invSqrt h₀
  have hM : M.PosDef := PosDef.posDef_invSqrt_mul_mul_invSqrt h₀ hmem.1
  have heig := invSqrt_conj_eigenvalues_bounds h₀ hmem
  have hM_det : (Real.exp (-(ρ + 1))) ^ Fintype.card ι ≤ M.det := by
    rw [show M.det = ∏ i, hM.isHermitian.eigenvalues i by
        simpa using hM.isHermitian.det_eq_prod_eigenvalues,
      show (Real.exp (-(ρ + 1))) ^ Fintype.card ι = ∏ _i : ι, Real.exp (-(ρ + 1)) by simp]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun i _ ↦ (heig i).1
  have hΩ_eq : Ω = CFC.sqrt Ω₀ * M * CFC.sqrt Ω₀ := (sqrt_mul_invSqrt_conj h₀).symm
  constructor
  · rw [show Ω.det = Ω₀.det * M.det by
      conv_lhs => rw [hΩ_eq]
      rw [det_mul, det_mul, mul_comm (CFC.sqrt Ω₀).det M.det, mul_assoc,
        ← det_mul (CFC.sqrt Ω₀) (CFC.sqrt Ω₀),
        CFC.sqrt_mul_sqrt_self Ω₀ h₀.posSemidef.nonneg, mul_comm]]
    exact mul_le_mul_of_nonneg_left hM_det h₀.det_pos.le
  · have htr_eq : Ω.trace = (M * Ω₀).trace := by
      conv_lhs => rw [hΩ_eq]; rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc,
        CFC.sqrt_mul_sqrt_self Ω₀ h₀.posSemidef.nonneg]
    by_cases hne : Nonempty ι
    · have htr_nn := ((spectral_diag_sub_posSemidef_iff hM.isHermitian
        (2 * (ρ + Real.log 2))).mpr fun i ↦ (heig i).2).trace_mul_nonneg h₀.posSemidef
      rw [sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul, smul_eq_mul,
        ← htr_eq] at htr_nn
      linarith
    · have : IsEmpty ι := not_nonempty_iff.mp hne; simp [Matrix.trace]

/-- Every log-determinant ball `logDetBall Ω₀ ρ` around a positive-definite `Ω₀` is bounded. -/
theorem isBounded_logDetBall (Ω₀ : Matrix ι ι ℝ) (ρ : ℝ) (h₀ : Ω₀.PosDef) :
    Bornology.IsBounded (logDetBall Ω₀ ρ) := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨max 0 (2 * (ρ + Real.log 2) * Ω₀.trace), fun Ω hΩ ↦ ?_⟩
  rw [Matrix.norm_le_iff (le_max_left _ _)]; intro i j; rw [Real.norm_eq_abs]
  exact (abs_apply_le_trace_of_posSemidef hΩ.1.posSemidef i j).trans
    ((det_ge_and_trace_le_of_mem_logDetBall h₀ hΩ).2.trans (le_max_right _ _))

/-- Every log-determinant ball `logDetBall Ω₀ ρ` around a positive-definite `Ω₀` is closed. -/
theorem isClosed_logDetBall (Ω₀ : Matrix ι ι ℝ) (ρ : ℝ) (h₀ : Ω₀.PosDef) :
    IsClosed (logDetBall Ω₀ ρ) := by
  by_cases hρ : ρ < 0
  · rw [logDetBall_eq_empty_of_neg h₀ hρ]; exact isClosed_empty
  let δ : ℝ := Ω₀.det * (Real.exp (-(ρ + 1))) ^ Fintype.card ι
  have hδ : 0 < δ := mul_pos h₀.det_pos (pow_pos (Real.exp_pos _) _)
  let S : Set (Matrix ι ι ℝ) := {Ω | Ω.PosSemidef} ∩ {Ω | δ ≤ Ω.det}
  let f : Matrix ι ι ℝ → ℝ := fun Ω ↦
    (Ω * Ω₀⁻¹).trace - (Real.log Ω.det - Real.log Ω₀.det) - Fintype.card ι
  have hlog : ContinuousOn (fun Ω : Matrix ι ι ℝ ↦ Real.log Ω.det) S := fun _ hΩ ↦
    (continuous_id.matrix_det.continuousAt.log (lt_of_lt_of_le hδ hΩ.2).ne').continuousWithinAt
  have hf : ContinuousOn f S :=
    ((continuous_id.mul continuous_const).matrix_trace.continuousOn.sub
      (hlog.sub continuousOn_const)).sub continuousOn_const
  rw [show logDetBall Ω₀ ρ = S ∩ f ⁻¹' Set.Iic ρ by
    ext Ω; simp only [mem_logDetBall_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
      Set.mem_Iic, S]
    refine ⟨fun ⟨hpd, hle⟩ ↦ ⟨⟨hpd.posSemidef,
        (det_ge_and_trace_le_of_mem_logDetBall h₀ ⟨hpd, hle⟩).1⟩,
        by dsimp only [f]; rw [← burgDiv_eq_trace_sub_log_div hpd h₀]; exact hle⟩, ?_⟩
    rintro ⟨⟨hpsd, hdet⟩, hfle⟩
    have hpd := hpsd.posDef_iff_det_ne_zero.mpr (lt_of_lt_of_le hδ hdet).ne'
    exact ⟨hpd, by dsimp only [f] at hfle; rwa [← burgDiv_eq_trace_sub_log_div hpd h₀] at hfle⟩]
  exact hf.preimage_isClosed_of_isClosed
    (isClosed_setOfPred_posSemidef.inter (isClosed_le continuous_const continuous_id.matrix_det))
    isClosed_Iic

/-- Every log-determinant ball `logDetBall Ω₀ ρ` around a positive-definite `Ω₀` is compact. -/
theorem isCompact_logDetBall (Ω₀ : Matrix ι ι ℝ) (ρ : ℝ) (h₀ : Ω₀.PosDef) :
    IsCompact (logDetBall Ω₀ ρ) :=
  Metric.isCompact_of_isClosed_isBounded
    (isClosed_logDetBall Ω₀ ρ h₀) (isBounded_logDetBall Ω₀ ρ h₀)

end LogDetBall

/-! ### 4. Support Function Duality for `Matrix.logDetBall` -/

section LogDetDuality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Dual objective `g(γ) = γ ρ - γ log det(I - γ⁻¹ Ω₀^{1/2} T Ω₀^{1/2})`. -/
def logDetDualObj (Ω₀ T : Matrix ι ι ℝ) (ρ γ : ℝ) : ℝ :=
  γ * ρ - γ * Real.log (1 - γ⁻¹ • (CFC.sqrt Ω₀ * T * CFC.sqrt Ω₀)).det

/-- Definitional unfolding of `Matrix.logDetDualObj`. -/
theorem logDetDualObj_def (Ω₀ T : Matrix ι ι ℝ) (ρ γ : ℝ) :
    logDetDualObj Ω₀ T ρ γ =
      γ * ρ - γ * Real.log (1 - γ⁻¹ • (CFC.sqrt Ω₀ * T * CFC.sqrt Ω₀)).det := by rfl

/-- Similarity form of `logDetDualObj` for `Ω₀.PosSemidef`. -/
theorem logDetDualObj_eq_det_one_sub_smul_mul {Ω₀ : Matrix ι ι ℝ} (h₀ : Ω₀.PosSemidef)
    (T : Matrix ι ι ℝ) (ρ γ : ℝ) :
    logDetDualObj Ω₀ T ρ γ = γ * ρ - γ * Real.log (1 - γ⁻¹ • (T * Ω₀)).det := by
  rw [logDetDualObj_def, h₀.det_one_sub_smul_sqrt_mul_mul_sqrt_eq_det_one_sub_smul_mul]

/-- Dual feasibility equivalence
`(1 - γ⁻¹ • (Ω₀^{1/2} T Ω₀^{1/2})).PosDef ↔ (γ • Ω₀⁻¹ - T).PosDef`. -/
theorem posDef_one_sub_inv_smul_sqrt_iff {Ω₀ : Matrix ι ι ℝ} (h₀ : Ω₀.PosDef)
    (T : Matrix ι ι ℝ) {γ : ℝ} (hγ : 0 < γ) :
    (1 - γ⁻¹ • (CFC.sqrt Ω₀ * T * CFC.sqrt Ω₀)).PosDef ↔ (γ • Ω₀⁻¹ - T).PosDef := by
  rw [← h₀.posDef_inv_sub_smul_iff T γ⁻¹, show γ • Ω₀⁻¹ - T = γ • (Ω₀⁻¹ - γ⁻¹ • T) by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hγ.ne', one_smul]]
  exact ⟨fun h ↦ h.smul hγ, fun h ↦ by
    simpa [smul_smul, inv_mul_cancel₀ hγ.ne'] using h.smul (inv_pos.mpr hγ)⟩

private lemma posDef_hermitian_conj {A M : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hAu : IsUnit A) (hM : M.PosDef) : (A * M * A).PosDef := by
  simpa only [Matrix.star_eq_conjTranspose, hA.eq] using
    (IsUnit.posDef_star_left_conjugate_iff (x := M) hAu).mpr hM

private lemma invSqrt_mul_sqrt_conj {Ω₀ M : Matrix ι ι ℝ} (h₀ : Ω₀.PosDef) :
    PosDef.invSqrt h₀ * (CFC.sqrt Ω₀ * M * CFC.sqrt Ω₀) * PosDef.invSqrt h₀ = M := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (PosDef.invSqrt h₀) (CFC.sqrt Ω₀), PosDef.invSqrt_mul_sqrt h₀,
    Matrix.one_mul, PosDef.sqrt_mul_invSqrt h₀, Matrix.mul_one]

private lemma trace_mul_invSqrt_sandwich {Ω₀ Ω T : Matrix ι ι ℝ} (h₀ : Ω₀.PosDef) :
    (Ω * T).trace = ((PosDef.invSqrt h₀ * Ω * PosDef.invSqrt h₀) *
      (CFC.sqrt Ω₀ * T * CFC.sqrt Ω₀)).trace := by
  conv_lhs => rw [← sqrt_mul_invSqrt_conj (Ω := Ω) h₀]
  simp only [Matrix.mul_assoc]; rw [trace_mul_comm (CFC.sqrt Ω₀)]; simp only [Matrix.mul_assoc]

private lemma cfcSqrt_inv_identities {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    (CFC.sqrt P)⁻¹ * (CFC.sqrt P)⁻¹ = P⁻¹ ∧ CFC.sqrt P * P⁻¹ * CFC.sqrt P = 1 := by
  have hu := isUnit_iff_ne_zero.mpr
    ((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).posDef_iff_isUnit.mpr
      (hP.isStrictlyPositive.isUnit_cfcSqrt P)).det_pos.ne'
  have hinv := nonsing_inv_mul (CFC.sqrt P) hu
  have h1 : (CFC.sqrt P)⁻¹ * (CFC.sqrt P)⁻¹ = P⁻¹ := by
    symm; refine inv_eq_left_inv ?_
    calc ((CFC.sqrt P)⁻¹ * (CFC.sqrt P)⁻¹) * P
        = ((CFC.sqrt P)⁻¹ * (CFC.sqrt P)⁻¹) * (CFC.sqrt P * CFC.sqrt P) := by
          conv_lhs => rhs; rw [← CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg]
      _ = 1 := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (CFC.sqrt P)⁻¹ (CFC.sqrt P), hinv, Matrix.one_mul, hinv]
  exact ⟨h1, by
    rw [← h1]; simp only [Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one, hinv]⟩

/-- **Exact primal-dual gap identity**: for `Ω₀, Ω` positive definite, `γ > 0`, and
`P := 1 - γ⁻¹ • (CFC.sqrt Ω₀ * T * CFC.sqrt Ω₀)` positive definite,
`logDetDualObj Ω₀ T ρ γ - (Ω * T).trace` equals
`γ * (ρ - burgDiv Ω Ω₀) + γ * burgDiv (CFC.sqrt P * (Ω₀⁻¹/² * Ω * Ω₀⁻¹/²) * CFC.sqrt P) 1`. -/
theorem logDetDualObj_sub_trace_mul_eq {Ω₀ Ω T : Matrix ι ι ℝ} (h₀ : Ω₀.PosDef) (hΩ : Ω.PosDef)
    (ρ : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hP : (1 - γ⁻¹ • (CFC.sqrt Ω₀ * T * CFC.sqrt Ω₀)).PosDef) :
    logDetDualObj Ω₀ T ρ γ - (Ω * T).trace =
      γ * (ρ - burgDiv Ω Ω₀) +
        γ * burgDiv (CFC.sqrt (1 - γ⁻¹ • (CFC.sqrt Ω₀ * T * CFC.sqrt Ω₀)) *
          (PosDef.invSqrt h₀ * Ω * PosDef.invSqrt h₀) *
          CFC.sqrt (1 - γ⁻¹ • (CFC.sqrt Ω₀ * T * CFC.sqrt Ω₀))) 1 := by
  set P := 1 - γ⁻¹ • (CFC.sqrt Ω₀ * T * CFC.sqrt Ω₀)
  set M := PosDef.invSqrt h₀ * Ω * PosDef.invSqrt h₀; set SP := CFC.sqrt P
  have hSP_sq : SP * SP = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  have hM_pd : M.PosDef := PosDef.posDef_invSqrt_mul_mul_invSqrt h₀ hΩ
  rw [logDetDualObj_def, burgDiv_one_right,
    show (SP * M * SP).trace = M.trace - γ⁻¹ * (Ω * T).trace by
      rw [trace_mul_comm, ← Matrix.mul_assoc SP SP M, hSP_sq, trace_mul_comm, mul_sub,
        Matrix.mul_one, mul_smul_comm, trace_sub, trace_smul, smul_eq_mul,
        ← trace_mul_invSqrt_sandwich h₀],
    show Real.log (SP * M * SP).det = Real.log P.det + Real.log M.det by
      rw [det_mul, det_mul, mul_comm SP.det M.det, mul_assoc, ← det_mul SP SP, hSP_sq, mul_comm,
        Real.log_mul hP.det_pos.ne' hM_pd.det_pos.ne'],
    ← show M.trace - Real.log M.det - Fintype.card ι = burgDiv Ω Ω₀ by
      rw [burgDiv_eq_trace_sub_log_det_invSqrt Ω h₀, burgDiv_one_right]]
  have hmul : (γ * γ⁻¹) * (Ω * T).trace = (Ω * T).trace := by rw [mul_inv_cancel₀ hγ.ne', one_mul]
  linarith

/-- **Weak duality**: for `Ω ∈ logDetBall Ω₀ ρ` and dual-feasible `γ > 0`,
`(Ω * T).trace ≤ logDetDualObj Ω₀ T ρ γ`. -/
theorem trace_mul_le_logDetDualObj {Ω₀ Ω T : Matrix ι ι ℝ} {ρ γ : ℝ}
    (h₀ : Ω₀.PosDef) (hΩ : Ω ∈ logDetBall Ω₀ ρ) (hγ : 0 < γ)
    (hP : (1 - γ⁻¹ • (CFC.sqrt Ω₀ * T * CFC.sqrt Ω₀)).PosDef) :
    (Ω * T).trace ≤ logDetDualObj Ω₀ T ρ γ := by
  set P := 1 - γ⁻¹ • (CFC.sqrt Ω₀ * T * CFC.sqrt Ω₀)
  have hgap := logDetDualObj_sub_trace_mul_eq h₀ hΩ.1 ρ hγ hP
  have hN_pd := posDef_hermitian_conj
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
    (hP.isStrictlyPositive.isUnit_cfcSqrt P) (PosDef.posDef_invSqrt_mul_mul_invSqrt h₀ hΩ.1)
  linarith [mul_nonneg hγ.le (sub_nonneg.mpr hΩ.2),
    mul_nonneg hγ.le (burgDiv_nonneg hN_pd PosDef.one)]

/-- **Primal-dual equality characterization** on `logDetBall Ω₀ ρ` for dual-feasible `γ > 0`. -/
theorem eq_of_trace_mul_eq_logDetDualObj {Ω₀ Ω T : Matrix ι ι ℝ} {ρ γ : ℝ}
    (h₀ : Ω₀.PosDef) (hΩ : Ω ∈ logDetBall Ω₀ ρ) (hγ : 0 < γ)
    (hP : (1 - γ⁻¹ • (CFC.sqrt Ω₀ * T * CFC.sqrt Ω₀)).PosDef) :
    (Ω * T).trace = logDetDualObj Ω₀ T ρ γ ↔
      Ω = CFC.sqrt Ω₀ * (1 - γ⁻¹ • (CFC.sqrt Ω₀ * T * CFC.sqrt Ω₀))⁻¹ * CFC.sqrt Ω₀ ∧
        burgDiv Ω Ω₀ = ρ := by
  set P := 1 - γ⁻¹ • (CFC.sqrt Ω₀ * T * CFC.sqrt Ω₀)
  set N := CFC.sqrt P * (PosDef.invSqrt h₀ * Ω * PosDef.invSqrt h₀) * CFC.sqrt P
  have hN_pd : N.PosDef := posDef_hermitian_conj
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
    (hP.isStrictlyPositive.isUnit_cfcSqrt P) (PosDef.posDef_invSqrt_mul_mul_invSqrt h₀ hΩ.1)
  have hgap := logDetDualObj_sub_trace_mul_eq h₀ hΩ.1 ρ hγ hP
  have h1 : 0 ≤ γ * (ρ - burgDiv Ω Ω₀) := mul_nonneg hγ.le (sub_nonneg.mpr hΩ.2)
  have h2 : 0 ≤ γ * burgDiv N 1 := mul_nonneg hγ.le (burgDiv_nonneg hN_pd PosDef.one)
  refine ⟨fun heq ↦ ?_, fun ⟨hΩ_eq, hdiv_eq⟩ ↦ ?_⟩
  · have hdiv_eq : burgDiv Ω Ω₀ = ρ :=
      (sub_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_left hγ.ne')).symm
    have hN1 : N = 1 := (burgDiv_eq_zero_iff hN_pd PosDef.one).mp
      ((mul_eq_zero.mp (by linarith)).resolve_left hγ.ne')
    have hu := isUnit_iff_ne_zero.mpr
      ((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).posDef_iff_isUnit.mpr
        (hP.isStrictlyPositive.isUnit_cfcSqrt P)).det_pos.ne'
    have hM_eq : PosDef.invSqrt h₀ * Ω * PosDef.invSqrt h₀ = P⁻¹ := by
      calc PosDef.invSqrt h₀ * Ω * PosDef.invSqrt h₀
          = ((CFC.sqrt P)⁻¹ * CFC.sqrt P) * (PosDef.invSqrt h₀ * Ω * PosDef.invSqrt h₀) *
              (CFC.sqrt P * (CFC.sqrt P)⁻¹) := by
            rw [nonsing_inv_mul _ hu, mul_nonsing_inv _ hu, Matrix.one_mul, Matrix.mul_one]
        _ = (CFC.sqrt P)⁻¹ * N * (CFC.sqrt P)⁻¹ := by simp only [N, Matrix.mul_assoc]
        _ = P⁻¹ := by rw [hN1, Matrix.mul_one, (cfcSqrt_inv_identities hP).1]
    exact ⟨by rw [← hM_eq, sqrt_mul_invSqrt_conj h₀], hdiv_eq⟩
  · have hN1 : N = 1 := by
      dsimp only [N]; rw [hΩ_eq, invSqrt_mul_sqrt_conj h₀, (cfcSqrt_inv_identities hP).2]
    rw [show burgDiv N 1 = 0 from by rw [hN1, burgDiv_self PosDef.one], hdiv_eq, sub_self,
      mul_zero] at hgap; linarith

private lemma posDef_one_sub_inv_smul_iff_forall_lt {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    {γ : ℝ} (hγ : 0 < γ) : (1 - γ⁻¹ • M).PosDef ↔ ∀ i, hM.eigenvalues i < γ := by
  let U : Matrix ι ι ℝ := hM.eigenvectorUnitary
  have hU : IsUnit U :=
    ⟨⟨U, star U, Unitary.coe_mul_star_self _, Unitary.coe_star_mul_self _⟩, rfl⟩
  have hspec := spectral_smul_one_sub_smul hM 1 γ⁻¹; rw [one_smul] at hspec; rw [hspec]
  rw [show (U * diagonal (fun i ↦ 1 - γ⁻¹ * hM.eigenvalues i) * star U).PosDef ↔
      (diagonal (fun i ↦ 1 - γ⁻¹ * hM.eigenvalues i)).PosDef by
      simpa only [star_star U] using IsUnit.posDef_star_right_conjugate_iff
        (x := diagonal (fun i ↦ 1 - γ⁻¹ * hM.eigenvalues i)) hU,
    posDef_diagonal_iff]
  exact forall_congr' fun i ↦ by rw [sub_pos, inv_mul_lt_one₀ hγ]

private lemma spectral_det_one_sub_inv_smul {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (γ : ℝ) :
    (1 - γ⁻¹ • M).det = ∏ i : ι, (1 - hM.eigenvalues i / γ) := by
  let U : Matrix ι ι ℝ := hM.eigenvectorUnitary
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
  have hspec : 1 - γ⁻¹ • M = U * diagonal (fun i ↦ 1 - γ⁻¹ * hM.eigenvalues i) * star U := by
    simpa only [one_smul] using spectral_smul_one_sub_smul hM 1 γ⁻¹
  rw [hspec, det_mul, det_mul, mul_comm U.det, mul_assoc, ← det_mul, hUU, det_one, mul_one,
    det_diagonal]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [div_eq_inv_mul]

private lemma spectral_inv_one_sub_inv_smul {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {γ : ℝ}
    (hγ : 0 < γ) (hlt : ∀ i, hM.eigenvalues i < γ) :
    (1 - γ⁻¹ • M)⁻¹ = (hM.eigenvectorUnitary : Matrix ι ι ℝ) *
      diagonal (fun i ↦ (1 - hM.eigenvalues i / γ)⁻¹) *
      star (hM.eigenvectorUnitary : Matrix ι ι ℝ) := by
  let U : Matrix ι ι ℝ := hM.eigenvectorUnitary
  have hUstar : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
  have hspec : 1 - γ⁻¹ • M = U * diagonal (fun i ↦ 1 - γ⁻¹ * hM.eigenvalues i) * star U := by
    simpa only [one_smul] using spectral_smul_one_sub_smul hM 1 γ⁻¹
  change (1 - γ⁻¹ • M)⁻¹ = U * diagonal (fun i ↦ (1 - hM.eigenvalues i / γ)⁻¹) * star U
  refine inv_eq_right_inv ?_; rw [hspec]
  have hne : ∀ i, 1 - γ⁻¹ * hM.eigenvalues i ≠ 0 := fun i ↦ by
    have : γ⁻¹ * hM.eigenvalues i < 1 := (inv_mul_lt_one₀ hγ).mpr (hlt i); linarith
  simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (star U) U, hUstar, Matrix.one_mul,
    ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal,
    show diagonal (fun i ↦ (1 - γ⁻¹ * hM.eigenvalues i) * (1 - hM.eigenvalues i / γ)⁻¹) = 1 by
      ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply, div_eq_inv_mul,
        mul_inv_cancel₀ (hne j)], Matrix.one_mul, hUU]

private lemma burgDiv_dualPoint_eq_sum {Ω₀ T : Matrix ι ι ℝ} (h₀ : Ω₀.PosDef)
    (hT : T.IsHermitian) {γ : ℝ} (hγ : 0 < γ)
    (hP : (1 - γ⁻¹ • (CFC.sqrt Ω₀ * T * CFC.sqrt Ω₀)).PosDef) :
    let Ttilde := CFC.sqrt Ω₀ * T * CFC.sqrt Ω₀
    let hTtilde := isHermitian_sqrt_mul_mul_sqrt Ω₀ hT
    burgDiv (CFC.sqrt Ω₀ * (1 - γ⁻¹ • Ttilde)⁻¹ * CFC.sqrt Ω₀) Ω₀ =
      ∑ i : ι, ((1 - hTtilde.eigenvalues i / γ)⁻¹ +
        Real.log (1 - hTtilde.eigenvalues i / γ) - 1) := by
  intro Ttilde hTtilde; have hlt := (posDef_one_sub_inv_smul_iff_forall_lt hTtilde hγ).mp hP
  have hpos : ∀ i, 0 < 1 - hTtilde.eigenvalues i / γ := fun i ↦
    sub_pos.mpr ((div_lt_one hγ).mpr (hlt i))
  rw [burgDiv_eq_trace_sub_log_det_invSqrt _ h₀, invSqrt_mul_sqrt_conj h₀, burgDiv_one_right,
    show ((1 - γ⁻¹ • Ttilde)⁻¹).trace = ∑ i : ι, (1 - hTtilde.eigenvalues i / γ)⁻¹ by
      rw [spectral_inv_one_sub_inv_smul hTtilde hγ hlt, Matrix.mul_assoc, trace_mul_comm,
        Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.mul_one, trace_diagonal],
    show Real.log ((1 - γ⁻¹ • Ttilde)⁻¹).det =
        -∑ i : ι, Real.log (1 - hTtilde.eigenvalues i / γ) by
      rw [det_nonsing_inv, Ring.inverse_eq_inv, Real.log_inv,
        spectral_det_one_sub_inv_smul hTtilde γ, Real.log_prod fun i _ ↦ (hpos i).ne'],
    show (Fintype.card ι : ℝ) = ∑ _i : ι, (1 : ℝ) by simp]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring

private lemma hasDerivAt_one_sub_div {m γ : ℝ} (hγ : γ ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ 1 - m / t) (m / γ ^ 2) γ := by
  simpa [div_eq_mul_inv, neg_div] using ((hasDerivAt_inv hγ).const_mul m).const_sub 1

private lemma hasDerivAt_dualTerm {m γ : ℝ} (hγ : 0 < γ) (hm : m < γ) :
    HasDerivAt (fun t : ℝ ↦ t * Real.log (1 - m / t))
      ((1 - m / γ)⁻¹ + Real.log (1 - m / γ) - 1) γ := by
  have hpos : 0 < 1 - m / γ := sub_pos.mpr ((div_lt_one hγ).mpr hm)
  refine ((hasDerivAt_id' γ).mul ((hasDerivAt_one_sub_div hγ.ne').log hpos.ne')).congr_deriv ?_
  field_simp [hγ.ne', hpos.ne']; ring

/-- Derivative of `γ ↦ logDetDualObj Ω₀ T ρ γ` on the open dual-feasible domain:
`d/dγ logDetDualObj Ω₀ T ρ γ = ρ - burgDiv Ω_γ Ω₀`. -/
theorem hasDerivAt_logDetDualObj {Ω₀ T : Matrix ι ι ℝ} (h₀ : Ω₀.PosDef) (hT : T.IsHermitian)
    (ρ : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hP : (1 - γ⁻¹ • (CFC.sqrt Ω₀ * T * CFC.sqrt Ω₀)).PosDef) :
    HasDerivAt (logDetDualObj Ω₀ T ρ)
      (ρ - burgDiv
        (CFC.sqrt Ω₀ * (1 - γ⁻¹ • (CFC.sqrt Ω₀ * T * CFC.sqrt Ω₀))⁻¹ * CFC.sqrt Ω₀) Ω₀) γ := by
  let Ttilde := CFC.sqrt Ω₀ * T * CFC.sqrt Ω₀
  have hTtilde : Ttilde.IsHermitian := isHermitian_sqrt_mul_mul_sqrt Ω₀ hT
  have hlt := (posDef_one_sub_inv_smul_iff_forall_lt hTtilde hγ).mp hP
  have hnhds : ∀ᶠ t in 𝓝 γ, 0 < t ∧ ∀ i, hTtilde.eigenvalues i < t := by
    have hopen := (isOpen_Ioi : IsOpen (Set.Ioi (0 : ℝ))).inter
      (isOpen_iInter_of_finite fun i ↦ (isOpen_Ioi : IsOpen (Set.Ioi (hTtilde.eigenvalues i))))
    filter_upwards [hopen.mem_nhds (by simp [hγ, hlt])] with t ht using
      ⟨ht.1, Set.mem_iInter.mp ht.2⟩
  have hev : logDetDualObj Ω₀ T ρ =ᶠ[𝓝 γ]
      fun t ↦ t * ρ - ∑ i : ι, t * Real.log (1 - hTtilde.eigenvalues i / t) := by
    filter_upwards [hnhds] with t ⟨ht0, htlt⟩
    rw [logDetDualObj_def, spectral_det_one_sub_inv_smul hTtilde t,
      Real.log_prod fun i _ ↦ (sub_pos.mpr ((div_lt_one ht0).mpr (htlt i))).ne', Finset.mul_sum]
  have hd1 : HasDerivAt (fun t : ℝ ↦ t * ρ) ρ γ := by simpa using (hasDerivAt_id' γ).mul_const ρ
  rw [burgDiv_dualPoint_eq_sum h₀ hT hγ hP]
  exact (hd1.sub
    (HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_dualTerm hγ (hlt i))).congr_of_eventuallyEq hev

private lemma hasDerivAt_phi_term {m γ : ℝ} (hγ : 0 < γ) (hm : m < γ) :
    HasDerivAt (fun t : ℝ ↦ (1 - m / t)⁻¹ + Real.log (1 - m / t) - 1)
      (-(m ^ 2 / (γ ^ 3 * (1 - m / γ) ^ 2))) γ := by
  have hu : 0 < 1 - m / γ := sub_pos.mpr ((div_lt_one hγ).mpr hm)
  have hdu := hasDerivAt_one_sub_div (m := m) hγ.ne'
  refine ((hdu.inv hu.ne').add (hdu.log hu.ne')).sub_const 1 |>.congr_deriv ?_
  field_simp [hγ.ne', hu.ne']; ring

private lemma strictAntiOn_phi_sum {κ : Type*} [Fintype κ] (μ : κ → ℝ)
    (hne : ∃ i, μ i ≠ 0) {γ₀ : ℝ} (hγ₀ : 0 ≤ γ₀) (hbound : ∀ i, μ i ≤ γ₀) :
    StrictAntiOn (fun γ : ℝ ↦ ∑ i : κ, ((1 - μ i / γ)⁻¹ + Real.log (1 - μ i / γ) - 1))
      (Set.Ioi γ₀) := by
  have hderiv : ∀ γ ∈ Set.Ioi γ₀,
      HasDerivAt (fun t : ℝ ↦ ∑ i : κ, ((1 - μ i / t)⁻¹ + Real.log (1 - μ i / t) - 1))
        (∑ i : κ, -(μ i ^ 2 / (γ ^ 3 * (1 - μ i / γ) ^ 2))) γ := fun γ hγ ↦
    HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_phi_term (hγ₀.trans_lt hγ) ((hbound i).trans_lt hγ)
  refine strictAntiOn_of_deriv_neg (convex_Ioi γ₀)
    (fun γ hγ ↦ (hderiv γ hγ).continuousAt.continuousWithinAt) fun γ hγ ↦ ?_
  rw [interior_Ioi] at hγ; rw [(hderiv γ hγ).deriv]
  have hγpos : 0 < γ := hγ₀.trans_lt hγ; obtain ⟨i₀, hi₀⟩ := hne
  have hu : ∀ i, 0 < 1 - μ i / γ := fun i ↦
    sub_pos.mpr ((div_lt_one hγpos).mpr ((hbound i).trans_lt hγ))
  simpa using Finset.sum_lt_sum
    (f := fun i ↦ -(μ i ^ 2 / (γ ^ 3 * (1 - μ i / γ) ^ 2))) (g := fun _ ↦ (0 : ℝ))
    (fun i _ ↦ neg_nonpos.mpr (div_nonneg (sq_nonneg (μ i))
      (mul_pos (pow_pos hγpos 3) (sq_pos_of_pos (hu i))).le))
    ⟨i₀, Finset.mem_univ i₀, neg_neg_of_pos
      (div_pos (sq_pos_of_ne_zero hi₀) (mul_pos (pow_pos hγpos 3) (sq_pos_of_pos (hu i₀))))⟩

private lemma tendsto_phi_sum_atTop {κ : Type*} [Fintype κ] (μ : κ → ℝ) :
    Tendsto (fun γ : ℝ ↦ ∑ i : κ, ((1 - μ i / γ)⁻¹ + Real.log (1 - μ i / γ) - 1))
      atTop (𝓝 0) := by
  rw [show (0 : ℝ) = ∑ _i : κ, ((1 - (0 : ℝ))⁻¹ + Real.log (1 - 0) - 1) by simp]
  refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
  have hu : Tendsto (fun γ : ℝ ↦ 1 - μ i / γ) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 1)).sub
      (tendsto_id.const_div_atTop (μ i))
  simpa using
    ((hu.inv₀ one_ne_zero).add ((Real.continuousAt_log one_ne_zero).tendsto.comp hu)).sub
      (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 1))

private lemma tendsto_phi_term_nhdsGT_pos {m : ℝ} (hm : 0 < m) :
    Tendsto (fun γ : ℝ ↦ (1 - m / γ)⁻¹ + Real.log (1 - m / γ) - 1) (𝓝[>] m) atTop := by
  have hu0 : Tendsto (fun γ : ℝ ↦ 1 - m / γ) (𝓝[>] m) (𝓝 0) := by
    have hsub : Tendsto (fun γ : ℝ ↦ 1 - m / γ) (𝓝 m) (𝓝 (1 - m / m)) :=
      (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) (𝓝 m) (𝓝 1)).sub
        ((tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ m) (𝓝 m) (𝓝 m)).div tendsto_id hm.ne')
    rw [div_self hm.ne', sub_self] at hsub; exact hsub.mono_left nhdsWithin_le_nhds
  have hu : Tendsto (fun γ : ℝ ↦ 1 - m / γ) (𝓝[>] m) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu0 (by
      filter_upwards [self_mem_nhdsWithin] with γ hγ
      exact sub_pos.mpr ((div_lt_one (hm.trans hγ)).mpr hγ))
  have h2_0 : Tendsto (fun γ : ℝ ↦ 2 * (1 - m / γ)) (𝓝[>] m) (𝓝 0) := by
    simpa only [mul_zero] using hu0.const_mul (2 : ℝ)
  have h2 : Tendsto (fun γ : ℝ ↦ 2 * (1 - m / γ)) (𝓝[>] m) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h2_0 (by
      filter_upwards [hu.eventually_mem self_mem_nhdsWithin] with γ hγ; exact mul_pos two_pos hγ)
  refine tendsto_atTop_mono' _ ?_ ((tendsto_inv_nhdsGT_zero.comp h2).atTop_add
    (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ -Real.log 2) (𝓝[>] m) (𝓝 (-Real.log 2))))
  filter_upwards [hu.eventually_mem self_mem_nhdsWithin] with γ hγ; dsimp only [Function.comp_def]
  have hγ0 : 0 < 1 - m / γ := hγ
  have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos two_pos hγ0))
  rw [Real.log_inv, Real.log_mul two_ne_zero hγ0.ne'] at h1
  have hsplit : (1 - m / γ)⁻¹ = 2 * (2 * (1 - m / γ))⁻¹ := by field_simp [hγ0.ne']
  linarith

private lemma tendsto_phi_term_nhdsGT_neg {m : ℝ} (hm : m < 0) :
    Tendsto (fun γ : ℝ ↦ (1 - m / γ)⁻¹ + Real.log (1 - m / γ) - 1) (𝓝[>] 0) atTop := by
  have hu : Tendsto (fun γ : ℝ ↦ 1 - m / γ) (𝓝[>] 0) atTop := by
    simpa [sub_eq_add_neg, div_eq_mul_inv, neg_mul] using
      tendsto_const_nhds.add_atTop (tendsto_inv_nhdsGT_zero.const_mul_atTop (neg_pos.mpr hm))
  refine tendsto_atTop_mono' _ ?_ ((Real.tendsto_log_atTop.comp hu).atTop_add
    (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (-1 : ℝ)) (𝓝[>] 0) (𝓝 (-1))))
  filter_upwards [self_mem_nhdsWithin] with γ hγ; dsimp only [Function.comp_def]
  have hneg : m / γ < 0 := div_neg_of_neg_of_pos hm hγ
  linarith [inv_nonneg.mpr (show (0 : ℝ) ≤ 1 - m / γ by linarith)]

private lemma exists_eig_ne_zero_of_sandwich_ne_zero {Ω₀ T : Matrix ι ι ℝ} (h₀ : Ω₀.PosDef)
    (hT : T.IsHermitian) (hTne : T ≠ 0) :
    ∃ i, (isHermitian_sqrt_mul_mul_sqrt Ω₀ hT).eigenvalues i ≠ 0 := by
  have hne : CFC.sqrt Ω₀ * T * CFC.sqrt Ω₀ ≠ 0 := fun h0 ↦ hTne <| by
    rw [← invSqrt_mul_sqrt_conj (M := T) h₀, h0, Matrix.mul_zero, Matrix.zero_mul]
  by_contra h0; push Not at h0
  exact hne ((isHermitian_sqrt_mul_mul_sqrt Ω₀ hT).eigenvalues_eq_zero_iff.mp (funext h0))

/-- **Unique primal-dual attainment**: for `h₀ : Ω₀.PosDef`, `hT : T.IsHermitian`, `hTne : T ≠ 0`,
and `hρ : 0 < ρ`, there exist a unique dual-feasible `γStar > 0` minimizing `logDetDualObj Ω₀ T ρ`
and a unique primal maximizer `ΩStar := Ω₀^{1/2} (1 - γStar⁻¹ • Ω₀^{1/2} T Ω₀^{1/2})⁻¹ Ω₀^{1/2}`
on `logDetBall Ω₀ ρ`, satisfying `burgDiv ΩStar Ω₀ = ρ` and zero duality gap. -/
theorem existsUnique_logDet_primal_dual_attainment {Ω₀ T : Matrix ι ι ℝ}
    (h₀ : Ω₀.PosDef) (hT : T.IsHermitian) (hTne : T ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) :
    let Ttilde := CFC.sqrt Ω₀ * T * CFC.sqrt Ω₀
    let feasible : Set ℝ := {γ | 0 < γ ∧ (1 - γ⁻¹ • Ttilde).PosDef}
    ∃ γStar ∈ feasible,
      IsMinOn (logDetDualObj Ω₀ T ρ) feasible γStar ∧
      (∀ γ ∈ feasible, γ ≠ γStar → logDetDualObj Ω₀ T ρ γStar < logDetDualObj Ω₀ T ρ γ) ∧
      let ΩStar := CFC.sqrt Ω₀ * (1 - γStar⁻¹ • Ttilde)⁻¹ * CFC.sqrt Ω₀
      ΩStar ∈ logDetBall Ω₀ ρ ∧
      burgDiv ΩStar Ω₀ = ρ ∧
      IsMaxOn (fun Ω ↦ (Ω * T).trace) (logDetBall Ω₀ ρ) ΩStar ∧
      (∀ Ω ∈ logDetBall Ω₀ ρ, Ω ≠ ΩStar → (Ω * T).trace < (ΩStar * T).trace) ∧
      (ΩStar * T).trace = logDetDualObj Ω₀ T ρ γStar := by
  intro Ttilde feasible
  have hTtilde : Ttilde.IsHermitian := isHermitian_sqrt_mul_mul_sqrt Ω₀ hT
  have heig_ne := exists_eig_ne_zero_of_sandwich_ne_zero h₀ hT hTne
  have : Nonempty ι := ⟨heig_ne.choose⟩
  let μ := hTtilde.eigenvalues
  let γ₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ max 0 (μ i))
  have hγ₀_nn : 0 ≤ γ₀ := (le_max_left 0 (μ heig_ne.choose)).trans
    (Finset.le_sup' (fun i ↦ max 0 (μ i)) (Finset.mem_univ heig_ne.choose))
  have hμ_le : ∀ i, μ i ≤ γ₀ := fun i ↦
    (le_max_right 0 (μ i)).trans (Finset.le_sup' (fun j ↦ max 0 (μ j)) (Finset.mem_univ i))
  have hfeas_eq : feasible = Set.Ioi γ₀ := by
    ext γ; simp only [feasible, Set.mem_ofPred_eq, Set.mem_Ioi]
    exact ⟨fun ⟨hγ0, hP⟩ ↦ (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦
        max_lt hγ0 ((posDef_one_sub_inv_smul_iff_forall_lt hTtilde hγ0).mp hP i),
      fun hγ ↦ ⟨hγ₀_nn.trans_lt hγ, (posDef_one_sub_inv_smul_iff_forall_lt hTtilde
        (hγ₀_nn.trans_lt hγ)).mpr fun i ↦ (hμ_le i).trans_lt hγ⟩⟩
  let ψ : ℝ → ℝ := fun γ ↦ ∑ i : ι, ((1 - μ i / γ)⁻¹ + Real.log (1 - μ i / γ) - 1)
  have hψ_anti := strictAntiOn_phi_sum μ heig_ne hγ₀_nn hμ_le
  have hψ_cont : ContinuousOn ψ (Set.Ioi γ₀) :=
    continuousOn_finsetSum Finset.univ fun i _ γ hγ ↦ (hasDerivAt_phi_term (hγ₀_nn.trans_lt hγ)
      ((hμ_le i).trans_lt hγ)).continuousAt.continuousWithinAt
  have hψ_gt : Tendsto ψ (𝓝[>] γ₀) atTop := by
    have hterm : ∀ (i₀ : ι) {γ : ℝ}, γ ∈ Set.Ioi γ₀ →
        (1 - μ i₀ / γ)⁻¹ + Real.log (1 - μ i₀ / γ) - 1 ≤ ψ γ := fun i₀ γ hγ ↦
      Finset.single_le_sum (f := fun i ↦ (1 - μ i / γ)⁻¹ + Real.log (1 - μ i / γ) - 1)
        (fun i _ ↦ by
          have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr
            (sub_pos.mpr ((div_lt_one (hγ₀_nn.trans_lt hγ)).mpr ((hμ_le i).trans_lt hγ))))
          rw [Real.log_inv] at hlog; linarith) (Finset.mem_univ i₀)
    by_cases hpos : 0 < γ₀
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ max 0 (μ i))
      have hμ : μ i₀ = γ₀ := by
        rcases le_total 0 (μ i₀) with h | h
        · simpa [max_eq_right h] using hi₀.symm
        · rw [max_eq_left h] at hi₀; exact absurd hi₀ hpos.ne'
      refine tendsto_atTop_mono' _
        (by filter_upwards [self_mem_nhdsWithin] with γ hγ; exact hterm i₀ hγ) ?_
      rw [hμ]; exact tendsto_phi_term_nhdsGT_pos hpos
    · have hz : γ₀ = 0 := le_antisymm (not_lt.mp hpos) hγ₀_nn
      obtain ⟨i₀, hi₀⟩ := heig_ne; rw [hz]
      exact tendsto_atTop_mono' _
        (by filter_upwards [self_mem_nhdsWithin] with γ hγ; exact hterm i₀ (hz ▸ hγ))
        (tendsto_phi_term_nhdsGT_neg (lt_of_le_of_ne (hz ▸ hμ_le i₀) hi₀))
  obtain ⟨b, hb_lt, hb_gt⟩ :=
    (((tendsto_phi_sum_atTop μ).eventually_lt_const hρ).and (eventually_gt_atTop γ₀)).exists
  obtain ⟨a, ha_ρ, ha_gt, ha_lt⟩ :=
    ((hψ_gt.eventually_gt_atTop ρ).and (Ioo_mem_nhdsGT hb_gt)).exists
  have hsub : Set.Icc a b ⊆ Set.Ioi γ₀ := fun _ hx ↦ ha_gt.trans_le hx.1
  obtain ⟨γStar, hγStar_ab, hψ_eq⟩ :=
    intermediate_value_Icc' ha_lt.le (hψ_cont.mono hsub) ⟨hb_lt.le, ha_ρ.le⟩
  have hγStar_ioi : γStar ∈ Set.Ioi γ₀ := hsub hγStar_ab
  have hγStar_feas : γStar ∈ feasible := by rwa [hfeas_eq]
  have hg_deriv : ∀ γ ∈ Set.Ioi γ₀, HasDerivAt (logDetDualObj Ω₀ T ρ) (ρ - ψ γ) γ := fun γ hγ ↦ by
    have hf : γ ∈ feasible := by rwa [hfeas_eq]
    simpa only [burgDiv_dualPoint_eq_sum h₀ hT hf.1 hf.2] using
      hasDerivAt_logDetDualObj h₀ hT ρ hf.1 hf.2
  have hg_cont : ContinuousOn (logDetDualObj Ω₀ T ρ) (Set.Ioi γ₀) :=
    fun γ hγ ↦ (hg_deriv γ hγ).continuousAt.continuousWithinAt
  have hdual_strict : ∀ γ ∈ feasible, γ ≠ γStar →
      logDetDualObj Ω₀ T ρ γStar < logDetDualObj Ω₀ T ρ γ := by
    have hg_anti : StrictAntiOn (logDetDualObj Ω₀ T ρ) (Set.Ioc γ₀ γStar) :=
      strictAntiOn_of_deriv_neg (convex_Ioc γ₀ γStar) (hg_cont.mono Set.Ioc_subset_Ioi_self)
        fun γ hγ ↦ by
          rw [interior_Ioc] at hγ; rw [(hg_deriv γ hγ.1).deriv]
          linarith [hψ_anti hγ.1 hγStar_ioi hγ.2]
    have hg_mono : StrictMonoOn (logDetDualObj Ω₀ T ρ) (Set.Ici γStar) :=
      strictMonoOn_of_deriv_pos (convex_Ici γStar)
        (hg_cont.mono fun _ hx ↦ hγStar_ioi.trans_le hx) fun γ hγ ↦ by
          rw [interior_Ici] at hγ; rw [(hg_deriv γ (hγStar_ioi.trans hγ)).deriv]
          linarith [hψ_anti hγStar_ioi (hγStar_ioi.trans hγ) hγ]
    intro γ hγ hne; rw [hfeas_eq] at hγ
    rcases lt_or_gt_of_ne hne with h | h
    · exact hg_anti ⟨hγ, h.le⟩ ⟨hγStar_ioi, le_rfl⟩ h
    · exact hg_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h.le) h
  set ΩStar := CFC.sqrt Ω₀ * (1 - γStar⁻¹ • Ttilde)⁻¹ * CFC.sqrt Ω₀
  have hdivStar : burgDiv ΩStar Ω₀ = ρ :=
    (burgDiv_dualPoint_eq_sum h₀ hT hγStar_feas.1 hγStar_feas.2).trans hψ_eq
  have hΩStar_mem : ΩStar ∈ logDetBall Ω₀ ρ :=
    ⟨posDef_hermitian_conj (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Ω₀)).isHermitian
      (h₀.isStrictlyPositive.isUnit_cfcSqrt Ω₀) hγStar_feas.2.inv, hdivStar.le⟩
  have hgap0 : (ΩStar * T).trace = logDetDualObj Ω₀ T ρ γStar :=
    (eq_of_trace_mul_eq_logDetDualObj h₀ hΩStar_mem hγStar_feas.1 hγStar_feas.2).mpr
      ⟨rfl, hdivStar⟩
  have hprimal_max : IsMaxOn (fun Ω ↦ (Ω * T).trace) (logDetBall Ω₀ ρ) ΩStar := fun Ω hΩ ↦
    (trace_mul_le_logDetDualObj h₀ hΩ hγStar_feas.1 hγStar_feas.2).trans_eq hgap0.symm
  exact ⟨γStar, hγStar_feas,
    fun γ hγ ↦ if hne : γ = γStar then hne ▸ le_rfl else (hdual_strict γ hγ hne).le,
    hdual_strict, hΩStar_mem, hdivStar, hprimal_max,
    fun Ω hΩ hne ↦ lt_of_le_of_ne (hprimal_max hΩ) fun heq ↦ hne
      ((eq_of_trace_mul_eq_logDetDualObj h₀ hΩ hγStar_feas.1 hγStar_feas.2).mp
        (heq.trans hgap0)).1,
    hgap0⟩

/-- **Strong duality for `logDetBall`**: for `h₀ : Ω₀.PosDef`, `hT : T.IsHermitian`, `0 ≤ ρ`,
`sSup ((fun Ω ↦ (Ω * T).trace) '' logDetBall Ω₀ ρ) = sInf (logDetDualObj Ω₀ T ρ '' feasible)`.
-/
theorem sSup_trace_mul_logDetBall_eq_sInf_logDetDualObj {Ω₀ T : Matrix ι ι ℝ}
    (h₀ : Ω₀.PosDef) (hT : T.IsHermitian) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    sSup ((fun Ω ↦ (Ω * T).trace) '' logDetBall Ω₀ ρ) =
      sInf (logDetDualObj Ω₀ T ρ ''
        {γ : ℝ | 0 < γ ∧ (1 - γ⁻¹ • (CFC.sqrt Ω₀ * T * CFC.sqrt Ω₀)).PosDef}) := by
  let Ttilde := CFC.sqrt Ω₀ * T * CFC.sqrt Ω₀
  let feasible : Set ℝ := {γ : ℝ | 0 < γ ∧ (1 - γ⁻¹ • Ttilde).PosDef}
  by_cases hT0 : T = 0
  · subst hT0
    have hprim : (fun Ω ↦ (Ω * (0 : Matrix ι ι ℝ)).trace) '' logDetBall Ω₀ ρ = {0} := by
      ext y; simp only [Set.mem_image, Matrix.mul_zero, trace_zero, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun hy ↦ ⟨Ω₀, self_mem_logDetBall h₀ hρ, hy.symm⟩⟩
    have hfeas : feasible = Set.Ioi 0 := by
      ext γ; simp only [feasible, Ttilde, Set.mem_ofPred_eq, Set.mem_Ioi, Matrix.mul_zero,
        Matrix.zero_mul, smul_zero, sub_zero]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, PosDef.one⟩⟩
    have hdual : logDetDualObj Ω₀ 0 ρ '' feasible = (fun γ ↦ γ * ρ) '' Set.Ioi 0 := by
      rw [hfeas]; exact Set.image_congr fun γ _ ↦ by simp [logDetDualObj_def]
    rw [hprim, csSup_singleton, hdual]
    have hbdd : BddBelow ((fun γ : ℝ ↦ γ * ρ) '' Set.Ioi 0) :=
      ⟨0, by rintro _ ⟨γ, hγ, rfl⟩; exact mul_nonneg hγ.le hρ⟩
    symm; refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (le_csInf
      ⟨1 * ρ, 1, zero_lt_one, rfl⟩ (by rintro _ ⟨γ, hγ, rfl⟩; exact mul_nonneg hγ.le hρ))
    let γ : ℝ := ε / (2 * (ρ + 1))
    have hlt : γ * ρ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    exact ((csInf_le hbdd ⟨γ, div_pos hε (by positivity), rfl⟩).trans hlt.le).trans (by linarith)
  · have hTtilde : Ttilde.IsHermitian := isHermitian_sqrt_mul_mul_sqrt Ω₀ hT
    rcases eq_or_lt_of_le hρ with rfl | hρpos
    · rw [show (fun Ω ↦ (Ω * T).trace) '' logDetBall Ω₀ 0 = {(Ω₀ * T).trace} by
        rw [logDetBall_zero h₀, Set.image_singleton], csSup_singleton]
      let i₀ := (exists_eig_ne_zero_of_sandwich_ne_zero h₀ hT hT0).choose
      have : Nonempty ι := ⟨i₀⟩; let μ := hTtilde.eigenvalues
      let B : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ max 0 (μ i)) + 1
      have hB_pos : 0 < B := add_pos_of_nonneg_of_pos
        ((le_max_left 0 _).trans (Finset.le_sup' (fun i ↦ max 0 (μ i)) (Finset.mem_univ i₀)))
        zero_lt_one
      have hlt_B : ∀ γ ≥ B, ∀ i, μ i < γ := fun γ hγ i ↦ lt_of_le_of_lt
        ((le_max_right 0 (μ i)).trans (Finset.le_sup' (fun j ↦ max 0 (μ j)) (Finset.mem_univ i)))
        (by dsimp only [B] at hγ; linarith)
      have hfeas_ge : ∀ γ ≥ B, γ ∈ feasible := fun γ hγ ↦ ⟨hB_pos.trans_le hγ,
        (posDef_one_sub_inv_smul_iff_forall_lt hTtilde (hB_pos.trans_le hγ)).mpr (hlt_B γ hγ)⟩
      have hbdd : BddBelow (logDetDualObj Ω₀ T 0 '' feasible) :=
        ⟨(Ω₀ * T).trace, by rintro _ ⟨γ, hγ, rfl⟩; exact
          trace_mul_le_logDetDualObj h₀ (self_mem_logDetBall h₀ le_rfl) hγ.1 hγ.2⟩
      symm; refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
        (le_csInf ⟨_, B, hfeas_ge B le_rfl, rfl⟩ fun _ ⟨γ, hγ, heq⟩ ↦ heq ▸
          trace_mul_le_logDetDualObj h₀ (self_mem_logDetBall h₀ le_rfl) hγ.1 hγ.2)
      have htend_term : ∀ i : ι, Tendsto (fun γ : ℝ ↦ -γ * Real.log (1 - μ i / γ))
          atTop (𝓝 (μ i)) := fun i ↦ by
        have hf : HasDerivAt (fun h : ℝ ↦ -Real.log (1 - μ i * h)) (μ i) 0 := by
          simpa using (((by simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (μ i)).const_sub 1) :
            HasDerivAt (fun h : ℝ ↦ 1 - μ i * h) (-μ i) 0).log (by norm_num)).fun_neg
        refine (hf.tendsto_slope_zero_right.comp tendsto_inv_atTop_nhdsGT_zero).congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ _
        simp only [Function.comp_def, smul_eq_mul, zero_add, mul_zero, sub_zero,
          Real.log_one, neg_zero, inv_inv, div_eq_mul_inv]; ring
      have htend_obj : Tendsto (logDetDualObj Ω₀ T 0) atTop (𝓝 (Ω₀ * T).trace) := by
        rw [show (Ω₀ * T).trace = ∑ i : ι, μ i by
          rw [← CFC.sqrt_mul_sqrt_self Ω₀ h₀.posSemidef.nonneg, Matrix.mul_assoc, trace_mul_comm]
          simpa [μ] using hTtilde.trace_eq_sum_eigenvalues]
        refine (tendsto_finsetSum Finset.univ fun i _ ↦ htend_term i).congr' ?_
        filter_upwards [eventually_ge_atTop B] with γ hγ
        have hpos : ∀ i, 0 < 1 - μ i / γ := fun i ↦
          sub_pos.mpr ((div_lt_one (hB_pos.trans_le hγ)).mpr (hlt_B γ hγ i))
        rw [logDetDualObj_def, mul_zero, zero_sub, spectral_det_one_sub_inv_smul hTtilde γ,
          Real.log_prod fun i _ ↦ (hpos i).ne', Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      obtain ⟨γ, hγ_lt, hγ_feas⟩ :=
        ((htend_obj.eventually_lt_const (lt_add_of_pos_right _ hε)).and
          ((eventually_ge_atTop B).mono fun γ hγ ↦ hfeas_ge γ hγ)).exists
      exact (csInf_le hbdd ⟨γ, hγ_feas, rfl⟩).trans hγ_lt.le
    · obtain ⟨γStar, hγStar_feas, hdual_min, _, hΩStar_mem, _, hprimal_max, _, hgap⟩ :=
        existsUnique_logDet_primal_dual_attainment h₀ hT hT0 hρpos
      set ΩStar := CFC.sqrt Ω₀ * (1 - γStar⁻¹ • Ttilde)⁻¹ * CFC.sqrt Ω₀
      have hmax : IsGreatest ((fun Ω ↦ (Ω * T).trace) '' logDetBall Ω₀ ρ) (ΩStar * T).trace :=
        ⟨⟨ΩStar, hΩStar_mem, rfl⟩, by rintro _ ⟨Ω, hΩ, rfl⟩; exact hprimal_max hΩ⟩
      have hmin : IsLeast (logDetDualObj Ω₀ T ρ '' feasible) (logDetDualObj Ω₀ T ρ γStar) :=
        ⟨⟨γStar, hγStar_feas, rfl⟩, by rintro _ ⟨γ, hγ, rfl⟩; exact hdual_min hγ⟩
      rw [hmax.csSup_eq, hmin.csInf_eq, hgap]

/-- Non-vacuity and sharpness witness on `Fin 2` with common optimal value `e - 1`. -/
theorem burgDiv_witness_finTwo :
    let Ω₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let T : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1 - Real.exp (-1), 0]
    let ρ : ℝ := Real.exp 1 - 2
    let ΩStar : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![Real.exp 1, 1]
    Ω₀.PosDef ∧ T.IsHermitian ∧ T ≠ 0 ∧ 0 < ρ ∧
      ΩStar ∈ logDetBall Ω₀ ρ ∧
      IsMaxOn (fun Ω ↦ (Ω * T).trace) (logDetBall Ω₀ ρ) ΩStar ∧
      IsMinOn (logDetDualObj Ω₀ T ρ)
        {γ | 0 < γ ∧ (1 - γ⁻¹ • (CFC.sqrt Ω₀ * T * CFC.sqrt Ω₀)).PosDef} 1 ∧
      (ΩStar * T).trace = Real.exp 1 - 1 ∧
      logDetDualObj Ω₀ T ρ 1 = Real.exp 1 - 1 := by
  intro Ω₀ T ρ ΩStar
  have h₀ : Ω₀.PosDef := PosDef.one; have hT : T.IsHermitian := isHermitian_diagonal _
  have hρ : 0 < ρ := by dsimp [ρ]; linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hTne : T ≠ 0 := fun h0 ↦ by
    have h00 : T 0 0 = 0 := congrFun (congrFun h0 0) 0; simp [T] at h00
    linarith [Real.exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num), sub_eq_zero.mp h00]
  have hmem : ΩStar ∈ logDetBall Ω₀ ρ :=
    ⟨PosDef.diagonal fun i ↦ by fin_cases i <;> [exact Real.exp_pos 1; norm_num], by
      rw [show Ω₀ = 1 from rfl, burgDiv_one_right]; simp [ΩStar, trace_diagonal, ρ]⟩
  have hdiag : (1 : Matrix (Fin 2) (Fin 2) ℝ) - T = diagonal ![Real.exp (-1), 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [T]
  have hP1 : (1 - (1 : ℝ)⁻¹ • (CFC.sqrt Ω₀ * T * CFC.sqrt Ω₀)).PosDef := by
    rw [show Ω₀ = 1 from rfl, CFC.sqrt_one, Matrix.one_mul, Matrix.mul_one, inv_one, one_smul,
      hdiag]
    exact PosDef.diagonal fun i ↦ by fin_cases i <;> [exact Real.exp_pos (-1); norm_num]
  have htr : (ΩStar * T).trace = Real.exp 1 - 1 := by
    rw [show ΩStar * T = diagonal ![Real.exp 1 * (1 - Real.exp (-1)), 0] by
        ext i j; fin_cases i <;> fin_cases j <;> simp [ΩStar, T], trace_diagonal]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, mul_sub,
      mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hdual1 : logDetDualObj Ω₀ T ρ 1 = Real.exp 1 - 1 := by
    rw [logDetDualObj_def, show Ω₀ = 1 from rfl, CFC.sqrt_one, Matrix.one_mul, Matrix.mul_one,
      inv_one, one_smul, one_mul, one_mul, hdiag, det_diagonal]; simp [ρ]; ring
  exact ⟨h₀, hT, hTne, hρ, hmem,
    fun Ω hΩ ↦ (trace_mul_le_logDetDualObj h₀ hΩ zero_lt_one hP1).trans_eq
      (hdual1.trans htr.symm),
    fun γ hγ ↦ (hdual1.trans htr.symm).trans_le
      (trace_mul_le_logDetDualObj h₀ hmem hγ.1 hγ.2), htr, hdual1⟩

end LogDetDuality

end Matrix
