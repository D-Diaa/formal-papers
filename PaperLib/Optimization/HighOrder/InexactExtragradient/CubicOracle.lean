/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
public import PaperLib.Optimization.HighOrder.AHPE

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.NormPow

/-!
# β-Inexact Monteiro–Svaiter Oracle and Cubic-Regularized Newton Subproblem

Formalization of the $\beta$-inexact Monteiro–Svaiter proximal oracle
`Optimization.IsInexactMSOracle` on real Hilbert spaces, the cubic-regularized Newton (CRN)
subproblem model `Optimization.crnModel` with symmetric $\beta$-inexact Hessian approximation,
existence and uniqueness of CRN subproblem minimizers in finite dimension, Chen–Liu–Luo–Lui–Zhang's
realization of the $\beta$-inexact Monteiro–Svaiter oracle via CRN minimization, and non-vacuity
witnesses on `ℝ`.

## Main declarations

* $\beta$-inexact Monteiro–Svaiter oracle: `Optimization.IsInexactMSOracle`,
  `Optimization.isInexactMSOracle_def`, `Optimization.isInexactMSOracle_iff`,
  `Optimization.IsInexactMSOracle.grad_norm_le`, `Optimization.IsInexactMSOracle.lam_pos`,
  `Optimization.IsInexactMSOracle.lam_le`.
* CRN model and oracle parameters: `Optimization.crnOracleLam`, `Optimization.crnOracleLam_def`,
  `Optimization.crnOracleLam_self`, `Optimization.crnOracleLam_nonneg`, `Optimization.crnModel`,
  `Optimization.crnModel_def`, `Optimization.crnModel_self`.
* CRN gradient, convexity, existence/uniqueness, and oracle realization:
  `Optimization.hasGradientAt_crnModel`, `Optimization.gradient_crnModel`,
  `Optimization.crnModel_convexOn`, `Optimization.existsUnique_isMinOn_crnModel`,
  `Optimization.isInexactMSOracle_of_isMinOn_crnModel`.
* Positive and negative CRN oracle witnesses on `ℝ`:
  `Optimization.crn_positive_witness_real`, `Optimization.not_isInexactMSOracle_self_real`.
-/

@[expose] public section

open Filter Set Topology
open PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace

namespace Optimization

/-! ### β-inexact Monteiro–Svaiter proximal oracle -/

section InexactMSOracle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A pair `(y, lam)` satisfies the `β`-inexact Monteiro–Svaiter proximal oracle condition at query
point `z` with Lipschitz parameter `L` and oracle constant `c` if
`‖gradient F y + lam • (y - z)‖ ≤ (lam / 2) * ‖y - z‖`, `0 < lam`, and
`lam ≤ c * (β + L * ‖y - z‖)`. -/
def IsInexactMSOracle (F : E → ℝ) (β L c : ℝ) (z y : E) (lam : ℝ) : Prop :=
  ‖gradient F y + lam • (y - z)‖ ≤ (lam / 2) * ‖y - z‖ ∧ 0 < lam ∧ lam ≤ c * (β + L * ‖y - z‖)

/-- Definitional formula for `Optimization.IsInexactMSOracle`. -/
theorem isInexactMSOracle_def (F : E → ℝ) (β L c : ℝ) (z y : E) (lam : ℝ) :
    IsInexactMSOracle F β L c z y lam =
      (‖gradient F y + lam • (y - z)‖ ≤ (lam / 2) * ‖y - z‖ ∧
        0 < lam ∧ lam ≤ c * (β + L * ‖y - z‖)) := rfl

/-- Characterization of `Optimization.IsInexactMSOracle`. -/
@[simp, grind =]
theorem isInexactMSOracle_iff {F : E → ℝ} {β L c : ℝ} {z y : E} {lam : ℝ} :
    IsInexactMSOracle F β L c z y lam ↔
      ‖gradient F y + lam • (y - z)‖ ≤ (lam / 2) * ‖y - z‖ ∧
        0 < lam ∧ lam ≤ c * (β + L * ‖y - z‖) := Iff.rfl

namespace IsInexactMSOracle

/-- The inexact proximal stationarity residual bound of `IsInexactMSOracle`. -/
theorem grad_norm_le {F : E → ℝ} {β L c : ℝ} {z y : E} {lam : ℝ}
    (h : IsInexactMSOracle F β L c z y lam) :
    ‖gradient F y + lam • (y - z)‖ ≤ (lam / 2) * ‖y - z‖ := h.1

/-- Strict positivity of the proximal regularization parameter `lam`. -/
theorem lam_pos {F : E → ℝ} {β L c : ℝ} {z y : E} {lam : ℝ}
    (h : IsInexactMSOracle F β L c z y lam) : 0 < lam := h.2.1

/-- Upper bound on the proximal regularization parameter `lam` in terms of `β` and `L * ‖y - z‖`. -/
theorem lam_le {F : E → ℝ} {β L c : ℝ} {z y : E} {lam : ℝ}
    (h : IsInexactMSOracle F β L c z y lam) : lam ≤ c * (β + L * ‖y - z‖) := h.2.2

end IsInexactMSOracle

end InexactMSOracle

/-! ### Cubic-regularized Newton (CRN) model and oracle realization -/

section CRNOracleLam

variable {E : Type*} [NormedAddCommGroup E]

/-- Regularization parameter `2 * β + L * ‖y - z‖` returned by the CRN oracle. -/
noncomputable def crnOracleLam (β L : ℝ) (z y : E) : ℝ :=
  2 * β + L * ‖y - z‖

/-- Definitional formula for `Optimization.crnOracleLam`. -/
theorem crnOracleLam_def (β L : ℝ) (z y : E) :
    crnOracleLam β L z y = 2 * β + L * ‖y - z‖ := rfl

/-- Evaluation of `Optimization.crnOracleLam` at `y = z`. -/
@[simp, grind =]
theorem crnOracleLam_self (β L : ℝ) (z : E) :
    crnOracleLam β L z z = 2 * β := by
  simp [crnOracleLam_def]

/-- Nonnegativity of `crnOracleLam` when `0 ≤ β` and `0 ≤ L`. -/
theorem crnOracleLam_nonneg {β L : ℝ} (hβ : 0 ≤ β) (hL : 0 ≤ L) (z y : E) :
    0 ≤ crnOracleLam β L z y := by
  rw [crnOracleLam_def]
  positivity

end CRNOracleLam

section CRNInnerHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma inner_norm_smul_sub_nonneg (a b : E) :
    0 ≤ ⟪‖a‖ • a - ‖b‖ • b, a - b⟫_ℝ := by
  have hexp : ⟪‖a‖ • a - ‖b‖ • b, a - b⟫_ℝ =
      ‖a‖ ^ 3 + ‖b‖ ^ 3 - (‖a‖ + ‖b‖) * ⟪a, b⟫_ℝ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [real_inner_comm b a]
    ring
  have hcs : (‖a‖ + ‖b‖) * ⟪a, b⟫_ℝ ≤ (‖a‖ + ‖b‖) * (‖a‖ * ‖b‖) :=
    mul_le_mul_of_nonneg_left (real_inner_le_norm a b) (by positivity)
  have hfac : ‖a‖ ^ 3 + ‖b‖ ^ 3 - (‖a‖ + ‖b‖) * (‖a‖ * ‖b‖) =
      (‖a‖ - ‖b‖) ^ 2 * (‖a‖ + ‖b‖) := by ring
  have hnn : 0 ≤ (‖a‖ - ‖b‖) ^ 2 * (‖a‖ + ‖b‖) := by positivity
  linarith

private lemma inner_norm_smul_sub_pos {a b : E} (hab : a ≠ b) :
    0 < ⟪‖a‖ • a - ‖b‖ • b, a - b⟫_ℝ := by
  have hexp : ⟪‖a‖ • a - ‖b‖ • b, a - b⟫_ℝ =
      ‖a‖ ^ 3 + ‖b‖ ^ 3 - (‖a‖ + ‖b‖) * ⟪a, b⟫_ℝ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [real_inner_comm b a]
    ring
  by_cases hnorm : ‖a‖ = ‖b‖
  · have hdiff_pos : 0 < ‖a - b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab))
    have ha_pos : 0 < ‖a‖ := by
      by_contra hle
      have ha0 : a = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg _))
      have hb0 : b = 0 := norm_eq_zero.mp (by rw [← hnorm, ha0, norm_zero])
      exact hab (ha0.trans hb0.symm)
    have hsq : ‖a - b‖ ^ 2 = 2 * ‖a‖ ^ 2 - 2 * ⟪a, b⟫_ℝ := by
      rw [norm_sub_sq_real, ← hnorm]; ring
    have heq : ⟪‖a‖ • a - ‖b‖ • b, a - b⟫_ℝ = ‖a‖ * ‖a - b‖ ^ 2 := by
      rw [hexp, ← hnorm, hsq]; ring
    rw [heq]
    exact mul_pos ha_pos hdiff_pos
  · have hcs : (‖a‖ + ‖b‖) * ⟪a, b⟫_ℝ ≤ (‖a‖ + ‖b‖) * (‖a‖ * ‖b‖) :=
      mul_le_mul_of_nonneg_left (real_inner_le_norm a b) (by positivity)
    have hfac : ‖a‖ ^ 3 + ‖b‖ ^ 3 - (‖a‖ + ‖b‖) * (‖a‖ * ‖b‖) =
        (‖a‖ - ‖b‖) ^ 2 * (‖a‖ + ‖b‖) := by ring
    have hsum_pos : 0 < ‖a‖ + ‖b‖ := by
      by_contra hle
      have h0 : ‖a‖ + ‖b‖ = 0 := le_antisymm (not_lt.mp hle) (by positivity)
      have ha0 : ‖a‖ = 0 := by linarith [norm_nonneg a, norm_nonneg b]
      have hb0 : ‖b‖ = 0 := by linarith [norm_nonneg a, norm_nonneg b]
      exact hnorm (ha0.trans hb0.symm)
    have hpos : 0 < (‖a‖ - ‖b‖) ^ 2 * (‖a‖ + ‖b‖) :=
      mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hnorm)) hsum_pos
    linarith

end CRNInnerHelpers

section CRNModel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Cubic-regularized Newton (CRN) subproblem model at anchor `z` using symmetric Hessian
approximation `H`, inexactness radius `β`, and Hessian Lipschitz constant `L`. -/
noncomputable def crnModel (F : E → ℝ) (H : E →L[ℝ] E) (β L : ℝ) (z u : E) : ℝ :=
  F z + ⟪gradient F z, u - z⟫_ℝ +
    (1 / 2) * ⟪H (u - z) + (2 * β) • (u - z), u - z⟫_ℝ + (L / 3) * ‖u - z‖ ^ 3

/-- Definitional formula for `Optimization.crnModel`. -/
theorem crnModel_def (F : E → ℝ) (H : E →L[ℝ] E) (β L : ℝ) (z u : E) :
    crnModel F H β L z u =
      F z + ⟪gradient F z, u - z⟫_ℝ +
        (1 / 2) * ⟪H (u - z) + (2 * β) • (u - z), u - z⟫_ℝ + (L / 3) * ‖u - z‖ ^ 3 := rfl

/-- Evaluation of `Optimization.crnModel` at the anchor `z` equals `F z`. -/
@[simp, grind =]
theorem crnModel_self (F : E → ℝ) (H : E →L[ℝ] E) (β L : ℝ) (z : E) :
    crnModel F H β L z z = F z := by
  simp [crnModel_def]

/-- Exact gradient of the cubic-regularized Newton subproblem model `crnModel F H β L z` when
`H` is symmetric. -/
theorem hasGradientAt_crnModel {F : E → ℝ} {H : E →L[ℝ] E}
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (β L : ℝ) (z u : E) :
    HasGradientAt (crnModel F H β L z)
      (gradient F z + H (u - z) + (2 * β + L * ‖u - z‖) • (u - z)) u := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  let B : E →L[ℝ] E := H + (2 * β) • ContinuousLinearMap.id ℝ E
  have hB_sym : (B : E →ₗ[ℝ] E).IsSymmetric := by
    intro v w
    change ⟪H v + (2 * β) • v, w⟫_ℝ = ⟪v, H w + (2 * β) • w⟫_ℝ
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    have hHv := hH v w
    change ⟪H v, w⟫_ℝ = ⟪v, H w⟫_ℝ at hHv
    rw [hHv]
  have hsub : HasFDerivAt (fun y : E ↦ y - z) (ContinuousLinearMap.id ℝ E) u :=
    (hasFDerivAt_id u).sub_const z
  have hlin : HasFDerivAt (fun y : E ↦ F z + ⟪gradient F z, y - z⟫_ℝ)
      (innerSL ℝ (gradient F z)) u := by
    have hg := ((innerSL ℝ (gradient F z)).hasFDerivAt.comp u hsub).const_add (F z)
    simpa only [Function.comp_def, innerSL_apply_apply, ContinuousLinearMap.comp_id] using hg
  have hB : HasFDerivAt (fun y : E ↦ B (y - z)) B u := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using B.hasFDerivAt.comp u hsub
  have hquad : HasFDerivAt
      (fun y : E ↦ (1 / 2 : ℝ) * ⟪H (y - z) + (2 * β) • (y - z), y - z⟫_ℝ)
      (innerSL ℝ (B (u - z))) u := by
    have hin := (hB.inner ℝ hsub).const_mul (1 / 2 : ℝ)
    refine hin.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]
    have hsym_vw : ⟪H v + (2 * β) • v, u - z⟫_ℝ = ⟪H (u - z) + (2 * β) • (u - z), v⟫_ℝ := by
      have hb := hB_sym v (u - z)
      change ⟪B v, u - z⟫_ℝ = ⟪v, B (u - z)⟫_ℝ at hb
      simpa [B, real_inner_comm] using hb
    change (1 / 2 : ℝ) * (⟪H (u - z) + (2 * β) • (u - z), v⟫_ℝ +
        ⟪H v + (2 * β) • v, u - z⟫_ℝ) = ⟪B (u - z), v⟫_ℝ
    rw [hsym_vw]
    simp only [B, add_apply, smul_apply, ContinuousLinearMap.id_apply]
    ring
  have hcub : HasFDerivAt (fun y : E ↦ (L / 3) * ‖y - z‖ ^ 3)
      (innerSL ℝ ((L * ‖u - z‖) • (u - z))) u := by
    have hpow : HasFDerivAt (fun w : E ↦ ‖w‖ ^ (3 : ℝ))
        ((3 * ‖u - z‖ ^ ((3 : ℝ) - 2)) • innerSL ℝ (u - z)) (u - z) :=
      hasFDerivAt_norm_rpow (u - z) (by norm_num)
    have hcomp := (hpow.comp u hsub).const_mul (L / 3)
    have heq : (fun y : E ↦ (L / 3) * ‖y - z‖ ^ 3) =
        fun y : E ↦ (L / 3) * ‖y - z‖ ^ (3 : ℝ) := by
      ext y; norm_cast
    rw [heq]
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, smul_eq_mul, real_inner_smul_left]
    rw [show (3 : ℝ) - 2 = 1 by norm_num, Real.rpow_one]
    ring
  have htot := (hlin.add hquad).add hcub
  refine htot.congr_fderiv ?_
  ext v
  simp only [add_apply, innerSL_apply_apply, B, smul_apply, ContinuousLinearMap.id_apply,
    inner_add_left, real_inner_smul_left]
  ring

/-- Value of `gradient (crnModel F H β L z) u` when `H` is symmetric. -/
theorem gradient_crnModel {F : E → ℝ} {H : E →L[ℝ] E}
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (β L : ℝ) (z u : E) :
    gradient (crnModel F H β L z) u =
      gradient F z + H (u - z) + (2 * β + L * ‖u - z‖) • (u - z) :=
  (hasGradientAt_crnModel hH β L z u).gradient

private lemma hessianOperator_inner_nonneg_of_convexOn {F : E → ℝ}
    (hF : ConvexOn ℝ univ F) (hdF : Differentiable ℝ F) (hdG : Differentiable ℝ (gradient F))
    (z v : E) : 0 ≤ ⟪TauCeti.hessianOperator F z v, v⟫_ℝ := by
  let φ : ℝ → ℝ := fun t ↦ ⟪gradient F (z + t • v), v⟫_ℝ
  have hpath : HasDerivAt (fun t : ℝ ↦ z + t • v) v (0 : ℝ) := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z
  have hg : HasFDerivAt (gradient F) (TauCeti.hessianOperator F z) (z + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero, ← TauCeti.fderiv_gradient] using (hdG z).hasFDerivAt
  have hφ : HasDerivAt φ ⟪TauCeti.hessianOperator F z v, v⟫_ℝ (0 : ℝ) := by
    have hcomp := hg.comp_hasDerivAt (0 : ℝ) hpath
    have hinner := hcomp.inner ℝ (hasDerivAt_const (0 : ℝ) v)
    simpa [φ] using hinner
  have hslope_tendsto := (hasDerivAt_iff_tendsto_slope.mp hφ).mono_left
    (nhdsWithin_mono _ fun t ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
  have hmono := (convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
    (fun x _ ↦ (hdF x).hasGradientAt)).mp hF
  have hslope_nn : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ slope φ 0 t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    have hinner_nn := hmono z (mem_univ z) (z + t • v) (mem_univ _)
    rw [add_sub_cancel_left, real_inner_smul_right, inner_sub_left] at hinner_nn
    have hdiff_nn : 0 ≤ φ t - φ 0 := by
      have hmul : 0 ≤ t * (φ t - φ 0) := by simpa [φ] using hinner_nn
      exact nonneg_of_mul_nonneg_right hmul ht_pos
    rw [slope_def_field, sub_zero]
    exact div_nonneg hdiff_nn ht_pos.le
  exact ge_of_tendsto hslope_tendsto hslope_nn

private lemma beta_norm_sq_le_inner_crnQuad {F : E → ℝ} {H : E →L[ℝ] E} {β : ℝ} {z : E}
    (hF : ConvexOn ℝ univ F) (hdF : Differentiable ℝ F) (hdG : Differentiable ℝ (gradient F))
    (hHz : ‖H - TauCeti.hessianOperator F z‖ ≤ β) (v : E) :
    β * ‖v‖ ^ 2 ≤ ⟪H v + (2 * β) • v, v⟫_ℝ := by
  have hhess : 0 ≤ ⟪TauCeti.hessianOperator F z v, v⟫_ℝ :=
    hessianOperator_inner_nonneg_of_convexOn hF hdF hdG z v
  have herr : ⟪(TauCeti.hessianOperator F z - H) v, v⟫_ℝ ≤ β * ‖v‖ ^ 2 := by
    calc ⟪(TauCeti.hessianOperator F z - H) v, v⟫_ℝ
        ≤ ‖(TauCeti.hessianOperator F z - H) v‖ * ‖v‖ := real_inner_le_norm _ _
      _ ≤ (‖TauCeti.hessianOperator F z - H‖ * ‖v‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖H - TauCeti.hessianOperator F z‖ * ‖v‖ ^ 2 := by rw [norm_sub_rev]; ring
      _ ≤ β * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hHz (sq_nonneg _)
  have hsplit : ⟪H v + (2 * β) • v, v⟫_ℝ =
      ⟪TauCeti.hessianOperator F z v, v⟫_ℝ - ⟪(TauCeti.hessianOperator F z - H) v, v⟫_ℝ +
        2 * β * ‖v‖ ^ 2 := by
    simp only [sub_apply, inner_add_left, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  linarith

private lemma crnModel_grad_sub_eq (F : E → ℝ) (H : E →L[ℝ] E) (β L : ℝ) (z u v : E) :
    (gradient F z + H (v - z) + (2 * β + L * ‖v - z‖) • (v - z)) -
        (gradient F z + H (u - z) + (2 * β + L * ‖u - z‖) • (u - z)) =
      (H (v - u) + (2 * β) • (v - u)) + L • (‖v - z‖ • (v - z) - ‖u - z‖ • (u - z)) := by
  have hmap : H (v - z) - H (u - z) = H (v - u) := by
    rw [← map_sub, sub_sub_sub_cancel_right]
  calc (gradient F z + H (v - z) + (2 * β + L * ‖v - z‖) • (v - z)) -
          (gradient F z + H (u - z) + (2 * β + L * ‖u - z‖) • (u - z))
      = (H (v - z) - H (u - z)) +
          ((2 * β) • (v - z) - (2 * β) • (u - z)) +
          ((L * ‖v - z‖) • (v - z) - (L * ‖u - z‖) • (u - z)) := by
          simp only [add_smul]; module
    _ = (H (v - u) + (2 * β) • (v - u)) +
          L • (‖v - z‖ • (v - z) - ‖u - z‖ • (u - z)) := by
          rw [hmap]
          simp only [smul_sub, smul_smul]
          module

private lemma strongConvexOn_crnModel {F : E → ℝ} {H : E →L[ℝ] E} {β L : ℝ} {z : E}
    (hF : ConvexOn ℝ univ F) (hdF : Differentiable ℝ F) (hdG : Differentiable ℝ (gradient F))
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hHz : ‖H - TauCeti.hessianOperator F z‖ ≤ β)
    (hL : 0 ≤ L) : StrongConvexOn univ β (crnModel F H β L z) := by
  rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun u _ ↦ hasGradientAt_crnModel hH β L z u)]
  intro u _ v _
  rw [crnModel_grad_sub_eq, inner_add_left, real_inner_smul_left]
  have h1 := beta_norm_sq_le_inner_crnQuad hF hdF hdG hHz (v - u)
  have h2 := mul_nonneg hL (inner_norm_smul_sub_nonneg (v - z) (u - z))
  rw [show (v - z) - (u - z) = v - u by abel] at h2
  linarith

/-- The cubic-regularized Newton model `crnModel F H β L z` is globally convex on `E` when
`F` is convex and twice differentiable, `H` is symmetric with `‖H - hessianOperator F z‖ ≤ β`,
`0 ≤ β`, and `0 ≤ L`. -/
theorem crnModel_convexOn {F : E → ℝ} {H : E →L[ℝ] E} {β L : ℝ} {z : E}
    (hF : ConvexOn ℝ univ F) (hdF : Differentiable ℝ F) (hdG : Differentiable ℝ (gradient F))
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hHz : ‖H - TauCeti.hessianOperator F z‖ ≤ β)
    (hβ : 0 ≤ β) (hL : 0 ≤ L) :
    ConvexOn ℝ univ (crnModel F H β L z) :=
  strongConvexOn_zero.mp ((strongConvexOn_crnModel hF hdF hdG hH hHz hL).mono hβ)

private lemma strictConvexOn_crnModel {F : E → ℝ} {H : E →L[ℝ] E} {β L : ℝ} {z : E}
    (hF : ConvexOn ℝ univ F) (hdF : Differentiable ℝ F) (hdG : Differentiable ℝ (gradient F))
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hHz : ‖H - TauCeti.hessianOperator F z‖ ≤ β)
    (hβ : 0 ≤ β) (hL : 0 ≤ L) (hβL : 0 < β ∨ 0 < L) :
    StrictConvexOn ℝ univ (crnModel F H β L z) := by
  rw [strictConvexOn_iff_inner_sub_pos_of_hasGradientAt convex_univ
    (fun u _ ↦ hasGradientAt_crnModel hH β L z u)]
  intro u _ v _ huv
  rw [crnModel_grad_sub_eq, inner_add_left, real_inner_smul_left]
  have h1 := beta_norm_sq_le_inner_crnQuad hF hdF hdG hHz (v - u)
  have hne : v - z ≠ u - z := fun heq ↦ huv (sub_left_inj.mp heq).symm
  have h2_pos := inner_norm_smul_sub_pos hne
  rw [show (v - z) - (u - z) = v - u by abel] at h2_pos
  have hnorm_pos : 0 < ‖v - u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huv.symm))
  rcases hβL with hβ_pos | hL_pos
  · have h1_pos : 0 < ⟪H (v - u) + (2 * β) • (v - u), v - u⟫_ℝ :=
      lt_of_lt_of_le (mul_pos hβ_pos hnorm_pos) h1
    have h2_nn : 0 ≤ L * ⟪‖v - z‖ • (v - z) - ‖u - z‖ • (u - z), v - u⟫_ℝ :=
      mul_nonneg hL h2_pos.le
    linarith
  · have h1_nn : 0 ≤ ⟪H (v - u) + (2 * β) • (v - u), v - u⟫_ℝ :=
      le_trans (mul_nonneg hβ (sq_nonneg _)) h1
    have h2_strict : 0 < L * ⟪‖v - z‖ • (v - z) - ‖u - z‖ • (u - z), v - u⟫_ℝ :=
      mul_pos hL_pos h2_pos
    linarith

/-- **Chen–Liu–Luo–Lui–Zhang cubic-regularized Newton oracle lemma**: on an arbitrary real Hilbert
space `E`, any global minimizer `y` of `crnModel F H β L z` with `0 < crnOracleLam β L z y`
satisfies `IsInexactMSOracle F β L 2 z y (crnOracleLam β L z y)`. -/
theorem isInexactMSOracle_of_isMinOn_crnModel {F : E → ℝ} {H : E →L[ℝ] E} {β L : ℝ} {z y : E}
    (hLip : PaperLib.Optimization.HasLipschitzHessian L F) (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (hHz : ‖H - TauCeti.hessianOperator F z‖ ≤ β)
    (hmin : IsMinOn (crnModel F H β L z) univ y) (hlam : 0 < crnOracleLam β L z y) :
    IsInexactMSOracle F β L 2 z y (crnOracleLam β L z y) := by
  have hloc : IsLocalMin (crnModel F H β L z) y := hmin.isLocalMin Filter.univ_mem
  have hf0 : fderiv ℝ (crnModel F H β L z) y = 0 := IsLocalMin.fderiv_eq_zero hloc
  rw [(hasGradientAt_iff_hasFDerivAt_innerSL.mp (hasGradientAt_crnModel hH β L z y)).fderiv] at hf0
  have hstat : gradient F z + H (y - z) + crnOracleLam β L z y • (y - z) = 0 := by
    rw [crnOracleLam_def]
    exact innerSL_inj.mp (hf0.trans (map_zero (innerSL ℝ)).symm)
  have hdiff : gradient F y + crnOracleLam β L z y • (y - z) =
      (gradient F y - gradient F z - TauCeti.hessianOperator F z (y - z)) +
        (TauCeti.hessianOperator F z - H) (y - z) := by
    calc gradient F y + crnOracleLam β L z y • (y - z)
        = (gradient F y + crnOracleLam β L z y • (y - z)) -
            (gradient F z + H (y - z) + crnOracleLam β L z y • (y - z)) := by rw [hstat, sub_zero]
      _ = (gradient F y - gradient F z - TauCeti.hessianOperator F z (y - z)) +
            (TauCeti.hessianOperator F z - H) (y - z) := by
          simp only [sub_apply]
          abel
  have hgrad_le : ‖gradient F y + crnOracleLam β L z y • (y - z)‖ ≤
      (crnOracleLam β L z y / 2) * ‖y - z‖ := by
    rw [hdiff]
    calc ‖(gradient F y - gradient F z - TauCeti.hessianOperator F z (y - z)) +
            (TauCeti.hessianOperator F z - H) (y - z)‖
        ≤ ‖gradient F y - gradient F z - TauCeti.hessianOperator F z (y - z)‖ +
            ‖(TauCeti.hessianOperator F z - H) (y - z)‖ := norm_add_le _ _
      _ ≤ (L / 2 * ‖y - z‖ ^ 2) + ‖TauCeti.hessianOperator F z - H‖ * ‖y - z‖ :=
          add_le_add (hLip.norm_gradient_sub_sub_hessian_le z y) (ContinuousLinearMap.le_opNorm _ _)
      _ ≤ (L / 2 * ‖y - z‖ ^ 2) + β * ‖y - z‖ := by
          gcongr
          simpa [norm_sub_rev] using hHz
      _ = (crnOracleLam β L z y / 2) * ‖y - z‖ := by
          rw [crnOracleLam_def]; ring
  refine ⟨hgrad_le, hlam, ?_⟩
  rw [crnOracleLam_def]
  have hLnn : 0 ≤ L * ‖y - z‖ := mul_nonneg hLip.nonneg (norm_nonneg _)
  linarith

end CRNModel

section CRNFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma crnModel_self_lt_of_gt {F : E → ℝ} {H : E →L[ℝ] E} {β L : ℝ} {z u : E}
    (hF : ConvexOn ℝ univ F) (hdF : Differentiable ℝ F) (hdG : Differentiable ℝ (gradient F))
    (hHz : ‖H - TauCeti.hessianOperator F z‖ ≤ β) (hβ : 0 ≤ β) (hL_pos : 0 < L)
    (hu : 1 + 3 * ‖gradient F z‖ / L < ‖u - z‖) :
    F z < crnModel F H β L z u := by
  have hu1 : 1 < ‖u - z‖ :=
    lt_of_le_of_lt (by linarith [show 0 ≤ 3 * ‖gradient F z‖ / L by positivity]) hu
  have h3 : ‖gradient F z‖ < (L / 3) * ‖u - z‖ ^ 2 := by
    have h1 : 3 * ‖gradient F z‖ / L < ‖u - z‖ := lt_of_le_of_lt (by linarith) hu
    have h2 : 3 * ‖gradient F z‖ < L * ‖u - z‖ := by
      simpa [mul_comm] using (div_lt_iff₀ hL_pos).mp h1
    have hsq : ‖u - z‖ < ‖u - z‖ ^ 2 := by nlinarith
    nlinarith
  have hcub : ‖gradient F z‖ * ‖u - z‖ < (L / 3) * ‖u - z‖ ^ 3 := by
    have hmul := mul_lt_mul_of_pos_right h3 (zero_lt_one.trans hu1)
    linarith [show (L / 3) * ‖u - z‖ ^ 2 * ‖u - z‖ = (L / 3) * ‖u - z‖ ^ 3 by ring]
  have hquad : 0 ≤ (1 / 2 : ℝ) * ⟪H (u - z) + (2 * β) • (u - z), u - z⟫_ℝ :=
    mul_nonneg (by norm_num) (le_trans (mul_nonneg hβ (sq_nonneg _))
      (beta_norm_sq_le_inner_crnQuad hF hdF hdG hHz (u - z)))
  have hcs : -⟪gradient F z, u - z⟫_ℝ ≤ ‖gradient F z‖ * ‖u - z‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  rw [crnModel_def]
  linarith

/-- Existence and uniqueness of the global minimizer of `crnModel F H β L z` on a finite-dimensional
real inner product space when `0 < β ∨ 0 < L`. -/
theorem existsUnique_isMinOn_crnModel {F : E → ℝ} {H : E →L[ℝ] E} {β L : ℝ} {z : E}
    (hF : ConvexOn ℝ univ F) (hdF : Differentiable ℝ F) (hdG : Differentiable ℝ (gradient F))
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hHz : ‖H - TauCeti.hessianOperator F z‖ ≤ β)
    (hβ : 0 ≤ β) (hL : 0 ≤ L) (hβL : 0 < β ∨ 0 < L) :
    ∃! y : E, IsMinOn (crnModel F H β L z) univ y := by
  have hsc := strongConvexOn_crnModel hF hdF hdG hH hHz hL
  have hstrict := strictConvexOn_crnModel hF hdF hdG hH hHz hβ hL hβL
  have huniq : ∀ y₁ y₂ : E,
      IsMinOn (crnModel F H β L z) univ y₁ → IsMinOn (crnModel F H β L z) univ y₂ → y₁ = y₂ := by
    intro y₁ y₂ hy₁ hy₂
    by_contra hne
    have hm := hstrict.2 (mem_univ y₁) (mem_univ y₂) hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hmid : crnModel F H β L z y₁ ≤ crnModel F H β L z ((1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂) :=
      hy₁ (mem_univ _)
    have heq : crnModel F H β L z y₁ = crnModel F H β L z y₂ :=
      le_antisymm (hy₁ (mem_univ y₂)) (hy₂ (mem_univ y₁))
    simp only [smul_eq_mul] at hm
    linarith
  rcases hβL with hβ_pos | hL_pos
  · exact existsUnique_isMinOn_of_strongConvexOn hβ_pos hsc
  · let R : ℝ := 1 + 3 * ‖gradient F z‖ / L
    have hR_pos : 0 < R := by positivity
    have hcont : Continuous (crnModel F H β L z) :=
      continuous_iff_continuousAt.mpr fun u ↦ (hasGradientAt_crnModel hH β L z u).continuousAt
    obtain ⟨y, _, hy_min⟩ := (isCompact_closedBall z R).exists_isMinOn
      ⟨z, Metric.mem_closedBall_self hR_pos.le⟩ hcont.continuousOn
    have hy_glob : IsMinOn (crnModel F H β L z) univ y := fun u _ ↦ by
      by_cases hu : u ∈ Metric.closedBall z R
      · exact hy_min hu
      · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hu
        have hfz_lt := crnModel_self_lt_of_gt hF hdF hdG hHz hβ hL_pos hu
        exact (hy_min (Metric.mem_closedBall_self hR_pos.le)).trans
          (by simpa [crnModel_self] using hfz_lt.le)
    exact ⟨y, hy_glob, fun y' hy' ↦ huniq y' y hy' hy_glob⟩

end CRNFiniteDim

/-! ### Positive and negative CRN witnesses on `ℝ` -/

section CRNWitnesses

/-- **Positive CRN oracle witness on `ℝ`**: for `F x = x ^ 2 / 2`, `H = id`, `β = 1 / 2`, and
`L = 0`, the CRN model around any `z : ℝ` is uniquely minimized at `y = z / 2` and satisfies
`IsInexactMSOracle F (1 / 2) 0 2 z (z / 2) (crnOracleLam (1 / 2) 0 z (z / 2))`. -/
theorem crn_positive_witness_real (z : ℝ) :
    let F : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    let H : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    PaperLib.Optimization.HasLipschitzHessian 0 F ∧
      ‖H - TauCeti.hessianOperator F z‖ ≤ (1 / 2 : ℝ) ∧
      IsMinOn (crnModel F H (1 / 2) 0 z) univ (z / 2) ∧
      crnOracleLam (1 / 2) 0 z (z / 2) = 1 ∧
      IsInexactMSOracle F (1 / 2) 0 2 z (z / 2) (crnOracleLam (1 / 2) 0 z (z / 2)) := by
  dsimp only
  have hFeq : (fun x : ℝ ↦ x ^ 2 / 2) = (fun x : ℝ ↦ ‖x‖ ^ 2 / 2) := by
    ext x; simp [Real.norm_eq_abs, sq_abs]
  have hLip : PaperLib.Optimization.HasLipschitzHessian 0 (fun x : ℝ ↦ x ^ 2 / 2) := by
    rw [hFeq]; exact PaperLib.Optimization.hasLipschitzHessian_half_norm_sq
  have hH_eq : ContinuousLinearMap.id ℝ ℝ -
      TauCeti.hessianOperator (fun x : ℝ ↦ x ^ 2 / 2) z = 0 := by
    rw [hFeq, PaperLib.Optimization.hessianOperator_half_norm_sq, sub_self]
  have hHz : ‖ContinuousLinearMap.id ℝ ℝ -
      TauCeti.hessianOperator (fun x : ℝ ↦ x ^ 2 / 2) z‖ ≤ (1 / 2 : ℝ) := by
    rw [hH_eq, norm_zero]; norm_num
  have hgrad : ∀ x : ℝ, gradient (fun y : ℝ ↦ y ^ 2 / 2) x = x := fun x ↦ by
    rw [hFeq]; exact PaperLib.Optimization.gradient_half_norm_sq x
  have hmin : IsMinOn (crnModel (fun x : ℝ ↦ x ^ 2 / 2) (ContinuousLinearMap.id ℝ ℝ) (1 / 2) 0 z)
      univ (z / 2) := by
    intro u _
    simp only [crnModel_def, hgrad z, ContinuousLinearMap.id_apply, smul_eq_mul, Real.inner_apply]
    norm_num
    nlinarith [sq_nonneg (u - z / 2)]
  have hlam : crnOracleLam (1 / 2) 0 z (z / 2) = 1 := by
    rw [crnOracleLam_def]; norm_num
  have hsym : (ContinuousLinearMap.id ℝ ℝ : ℝ →ₗ[ℝ] ℝ).IsSymmetric := fun _ _ ↦ by
    simp [mul_comm]
  have hms := isInexactMSOracle_of_isMinOn_crnModel hLip hsym hHz hmin
    (by rw [hlam]; exact zero_lt_one)
  exact ⟨hLip, hHz, hmin, hlam, hms⟩

/-- **Negative CRN oracle witness on `ℝ`**: for `F x = x ^ 2 / 2`, any nonzero query point `z ≠ 0`
fails `IsInexactMSOracle F (1 / 2) 0 2 z z 1`. -/
theorem not_isInexactMSOracle_self_real {z : ℝ} (hz : z ≠ 0) :
    ¬ IsInexactMSOracle (fun x : ℝ ↦ x ^ 2 / 2) (1 / 2) 0 2 z z 1 := by
  intro h
  have hgrad : gradient (fun y : ℝ ↦ y ^ 2 / 2) z = z := by
    rw [show (fun y : ℝ ↦ y ^ 2 / 2) = (fun y : ℝ ↦ ‖y‖ ^ 2 / 2) from
      funext fun y ↦ by simp [Real.norm_eq_abs, sq_abs]]
    exact PaperLib.Optimization.gradient_half_norm_sq z
  have h1 := h.grad_norm_le
  rw [hgrad, sub_self, smul_zero, add_zero, norm_zero, mul_zero] at h1
  exact hz (norm_eq_zero.mp (le_antisymm h1 (norm_nonneg z)))

end CRNWitnesses

end Optimization
