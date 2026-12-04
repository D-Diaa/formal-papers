/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.MinEigenvalueViscosity
public import PaperLib.Optimization.TrustRegion.MoreSorensen
public import PaperLib.Optimization.TrustRegion.QuadraticModel
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# General Indefinite Trust-Region Subproblem KKT and Rayleigh Eigenvalue Bounds

Hilbert-space and Euclidean matrix theory of the general (possibly indefinite) trust-region ball
subproblem `min_{‖d‖ ≤ Δ} ⟪g, d⟫ + (1 / 2) ⟪d, H d⟫` on real inner product spaces and Euclidean
coordinates, extending `PaperLib.Optimization.TrustRegion.MoreSorensen` beyond positive definite
curvatures:

- **Hilbert-space symmetric KKT (`Optimization.IsSymmTrBallKKT`)**: full KKT characterization
  `0 ≤ lam`, `(H + lam • id) d = -g`, `‖d‖ ≤ Δ`, complementarity `lam * (‖d‖ - Δ) = 0`, and
  positive semidefiniteness `∀ v, 0 ≤ ⟪(H + lam • id) v, v⟫_ℝ`.
- **Excess identity, sufficiency, necessity, and existence**: algebraic excess expansion
  (`quadraticModel_sub_eq_of_isSymmTrBallKKT`), KKT sufficiency
  (`quadraticModel_le_of_isSymmTrBallKKT`), predicted-decrease identity
  (`quadraticModel_neg_eq_of_isSymmTrBallKKT`), lower-curvature step bound
  (`norm_le_div_of_isSymmTrBallKKT`), full necessity-and-sufficiency equivalence on arbitrary
  real inner product spaces (`isMinOn_quadraticModel_iff_exists_isSymmTrBallKKT`), and compact-ball
  existence in finite dimensions (`exists_isSymmTrBallKKT`).
- **Indefinite matrix KKT (`Optimization.IsGeneralTrBallKKT`)**: matrix KKT condition
  `IsTrBallKKT B c Δ z lam ∧ (B + lam • 1).PosSemidef`, Euclidean operator bridge, and full
  existence/equivalence for symmetric matrices.
- **Variational smallest Rayleigh eigenvalue (`Optimization.minRayleigh`)**: Rayleigh lower bounds,
  additive shift invariance, Lipschitz stability in operator norm, finite-dimensional unit
  eigenvector attainment, and exact identification with `Matrix.minEigenvalue`.

## Main declarations

- `Optimization.IsSymmTrBallKKT`, `Optimization.isSymmTrBallKKT_def`,
  `Optimization.isSymmTrBallKKT_iff`, `Optimization.quadraticModel_sub_eq_of_isSymmTrBallKKT`,
  `Optimization.quadraticModel_le_of_isSymmTrBallKKT`,
  `Optimization.quadraticModel_neg_eq_of_isSymmTrBallKKT`,
  `Optimization.norm_le_div_of_isSymmTrBallKKT`,
  `Optimization.isMinOn_quadraticModel_iff_exists_isSymmTrBallKKT`,
  `Optimization.exists_isMinOn_quadraticModel_closedBall`, `Optimization.exists_isSymmTrBallKKT`.
- `Optimization.IsGeneralTrBallKKT`, `Optimization.isGeneralTrBallKKT_def`,
  `Optimization.isGeneralTrBallKKT_iff`, `Optimization.isGeneralTrBallKKT_iff_isSymmTrBallKKT`,
  `Optimization.trQuadModel_le_of_isGeneralTrBallKKT`,
  `Optimization.trPredDec_eq_of_isGeneralTrBallKKT`,
  `Optimization.trPredDec_nonneg_of_isGeneralTrBallKKT`,
  `Optimization.isMinOn_trQuadModel_iff_exists_isGeneralTrBallKKT`,
  `Optimization.exists_isGeneralTrBallKKT`.
- `Optimization.minRayleigh`, `Optimization.minRayleigh_def`, `Optimization.minRayleigh_le_inner`,
  `Optimization.minRayleigh_mul_norm_sq_le`, `Optimization.le_minRayleigh_iff`,
  `Optimization.minRayleigh_nonneg_iff`, `Optimization.minRayleigh_add_smul_id`,
  `Optimization.abs_minRayleigh_sub_le`, `Optimization.exists_unit_eigenvector_eq_minRayleigh`,
  `Optimization.minRayleigh_toEuclideanCLM`.
-/

open Filter Matrix Metric Set
open scoped InnerProductSpace Topology

namespace Optimization

/-! ### Private Helpers -/

section PrivateHelpers

private lemma half_lam_sq_sub_norm_sq_nonneg {E : Type*} [NormedAddCommGroup E]
    {lam Δ : ℝ} {w : E} (hlam : 0 ≤ lam) (hw : ‖w‖ ≤ Δ) :
    0 ≤ (lam / 2) * (Δ ^ 2 - ‖w‖ ^ 2) :=
  mul_nonneg (div_nonneg hlam (by norm_num)) (by nlinarith [norm_nonneg w])

private lemma eq_zero_of_quadratic_nonneg_aux (a b : ℝ)
    (hquad : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ b * t + a * t ^ 2)
    (hquad_neg : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ -b * t + a * t ^ 2) :
    b = 0 := by
  by_contra hb
  set C : ℝ := |a| + 1
  have hC : 0 < C := by positivity
  set t : ℝ := min 1 (|b| / (2 * C))
  have ht_pos : 0 < t := lt_min one_pos (div_pos (abs_pos.mpr hb) (by positivity))
  have ht_le_one : t ≤ 1 := min_le_left _ _
  have ht_le_div : t ≤ |b| / (2 * C) := min_le_right _ _
  have hC_ge : |a| < C := lt_add_one |a|
  have ha_t : |a| * t ≤ |b| / 2 := by
    calc |a| * t ≤ C * t := mul_le_mul_of_nonneg_right hC_ge.le ht_pos.le
      _ ≤ C * (|b| / (2 * C)) := mul_le_mul_of_nonneg_left ht_le_div hC.le
      _ = |b| / 2 := by field_simp [hC.ne']
  rcases lt_or_gt_of_ne hb with hneg | hpos
  · have hq := hquad t ht_pos ht_le_one
    have hdiv : 0 ≤ b + a * t := by nlinarith
    have hba : -b ≤ |a| * t := by
      have : -b ≤ a * t := by linarith
      exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self a) ht_pos.le)
    rw [abs_of_neg hneg] at ha_t
    linarith
  · have hq := hquad_neg t ht_pos ht_le_one
    have hdiv : 0 ≤ -b + a * t := by nlinarith
    have hba : b ≤ |a| * t := by
      have : b ≤ a * t := by linarith
      exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self a) ht_pos.le)
    rw [abs_of_pos hpos] at ha_t
    linarith

private lemma nonneg_of_sphere_projection_quad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {H : E →L[ℝ] E} {b d u : E} {Δ : ℝ}
    (hΔ : 0 < Δ) (hd : ‖d‖ = Δ) (hdu : ⟪d, u⟫_ℝ = 0)
    (hmin : ∀ w : E, ‖w‖ ≤ Δ → 0 ≤ ⟪b, w - d⟫_ℝ + (1 / 2 : ℝ) * ⟪w - d, H (w - d)⟫_ℝ) :
    ⟪b, u⟫_ℝ = 0 := by
  let A : ℝ := ‖u‖ ^ 2 * (‖b‖ / (2 * Δ) + ‖H‖ * (1 / 2) * (1 + ‖u‖ / (2 * Δ)) ^ 2) +
    |⟪b, u⟫_ℝ| * ‖u‖ ^ 2 / (2 * Δ ^ 2)
  have key : ∀ t : ℝ, |t| ≤ 1 → 0 ≤ t * ⟪b, u⟫_ℝ + A * t ^ 2 := by
    intro t ht
    set r : ℝ := ‖d + t • u‖
    have hr_sq : r ^ 2 = Δ ^ 2 + t ^ 2 * ‖u‖ ^ 2 := by
      dsimp [r]
      rw [norm_add_sq_real, hd, real_inner_smul_right, hdu, mul_zero, mul_zero, add_zero,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hr_ge : Δ ≤ r := by
      have : Δ ^ 2 ≤ r ^ 2 := by linarith [mul_nonneg (sq_nonneg t) (sq_nonneg ‖u‖)]
      nlinarith [norm_nonneg (d + t • u)]
    have hr_pos : 0 < r := lt_of_lt_of_le hΔ hr_ge
    set s : ℝ := Δ / r
    have hs_pos : 0 < s := div_pos hΔ hr_pos
    have hs_le : s ≤ 1 := (div_le_one hr_pos).mpr hr_ge
    set w : E := s • (d + t • u)
    have hw_norm : ‖w‖ = Δ := by
      dsimp [w]
      rw [norm_smul, Real.norm_of_nonneg hs_pos.le, div_mul_cancel₀ _ hr_pos.ne']
    have hq := hmin w hw_norm.le
    have hdiff : w - d = (s * t) • u - (1 - s) • d := by
      dsimp [w]
      rw [smul_add, smul_smul, sub_smul, one_smul]
      abel
    have hone_sub : 0 ≤ 1 - s := sub_nonneg.mpr hs_le
    have hone_sub_le : 1 - s ≤ t ^ 2 * ‖u‖ ^ 2 / (2 * Δ ^ 2) := by
      have hr_add_pos : 0 < r * (r + Δ) := by positivity
      have heq : 1 - s = t ^ 2 * ‖u‖ ^ 2 / (r * (r + Δ)) := by
        dsimp [s]
        have hnum : (r - Δ) * (r + Δ) = t ^ 2 * ‖u‖ ^ 2 := by linarith [hr_sq]
        field_simp [hr_pos.ne', (show r + Δ ≠ 0 by positivity)]
        linarith
      rw [heq]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    have hnorm_diff : ‖w - d‖ ≤ |t| * (‖u‖ * (1 + ‖u‖ / (2 * Δ))) := by
      calc ‖w - d‖ = ‖(s * t) • u - (1 - s) • d‖ := by rw [hdiff]
        _ ≤ ‖(s * t) • u‖ + ‖(1 - s) • d‖ := norm_sub_le _ _
        _ = |s * t| * ‖u‖ + (1 - s) * Δ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hone_sub, hd]
        _ ≤ 1 * |t| * ‖u‖ + (t ^ 2 * ‖u‖ ^ 2 / (2 * Δ ^ 2)) * Δ := by
            rw [abs_mul, abs_of_pos hs_pos]
            gcongr
        _ = |t| * ‖u‖ + |t| * |t| * ‖u‖ ^ 2 / (2 * Δ) := by
            rw [one_mul, ← sq_abs]; field_simp [hΔ.ne']
        _ ≤ |t| * ‖u‖ + |t| * 1 * ‖u‖ ^ 2 / (2 * Δ) := by
            gcongr
        _ = |t| * (‖u‖ * (1 + ‖u‖ / (2 * Δ))) := by ring
    have hquad_term : (1 / 2 : ℝ) * ⟪w - d, H (w - d)⟫_ℝ ≤
        ‖H‖ * (1 / 2) * (1 + ‖u‖ / (2 * Δ)) ^ 2 * ‖u‖ ^ 2 * t ^ 2 := by
      calc (1 / 2 : ℝ) * ⟪w - d, H (w - d)⟫_ℝ
          ≤ (1 / 2 : ℝ) * (‖w - d‖ * ‖H (w - d)‖) := by
            gcongr; exact real_inner_le_norm _ _
        _ ≤ (1 / 2 : ℝ) * (‖w - d‖ * (‖H‖ * ‖w - d‖)) := by
            gcongr; exact H.le_opNorm _
        _ = (1 / 2 : ℝ) * ‖H‖ * ‖w - d‖ ^ 2 := by ring
        _ ≤ (1 / 2 : ℝ) * ‖H‖ * (|t| * (‖u‖ * (1 + ‖u‖ / (2 * Δ)))) ^ 2 := by
            gcongr
        _ = ‖H‖ * (1 / 2) * (1 + ‖u‖ / (2 * Δ)) ^ 2 * ‖u‖ ^ 2 * t ^ 2 := by
            rw [mul_pow, sq_abs]; ring
    have hlin_term : ⟪b, w - d⟫_ℝ = s * t * ⟪b, u⟫_ℝ - (1 - s) * ⟪b, d⟫_ℝ := by
      rw [hdiff, inner_sub_right, inner_smul_right, inner_smul_right]
    have hbd_sub : -(1 - s) * ⟪b, d⟫_ℝ ≤ ‖u‖ ^ 2 * (‖b‖ / (2 * Δ)) * t ^ 2 := by
      calc -(1 - s) * ⟪b, d⟫_ℝ ≤ (1 - s) * |⟪b, d⟫_ℝ| := by
            nlinarith [neg_le_abs (⟪b, d⟫_ℝ)]
        _ ≤ (1 - s) * (‖b‖ * Δ) := by
            gcongr; simpa [hd] using abs_real_inner_le_norm b d
        _ ≤ (t ^ 2 * ‖u‖ ^ 2 / (2 * Δ ^ 2)) * (‖b‖ * Δ) := by gcongr
        _ = ‖u‖ ^ 2 * (‖b‖ / (2 * Δ)) * t ^ 2 := by field_simp [hΔ.ne']
    have hst_term : s * t * ⟪b, u⟫_ℝ ≤
        t * ⟪b, u⟫_ℝ + |⟪b, u⟫_ℝ| * ‖u‖ ^ 2 / (2 * Δ ^ 2) * t ^ 2 := by
      have hdiff_s : s * t * ⟪b, u⟫_ℝ - t * ⟪b, u⟫_ℝ = -(1 - s) * (t * ⟪b, u⟫_ℝ) := by ring
      have hle_abs : -(1 - s) * (t * ⟪b, u⟫_ℝ) ≤ (1 - s) * (|t| * |⟪b, u⟫_ℝ|) := by
        rw [← abs_mul]; nlinarith [neg_le_abs (t * ⟪b, u⟫_ℝ)]
      have h1 : (1 - s) * (|t| * |⟪b, u⟫_ℝ|) ≤ (1 - s) * (1 * |⟪b, u⟫_ℝ|) := by
        gcongr
      have h2 : (1 - s) * |⟪b, u⟫_ℝ| ≤ (t ^ 2 * ‖u‖ ^ 2 / (2 * Δ ^ 2)) * |⟪b, u⟫_ℝ| := by
        gcongr
      linarith [show (t ^ 2 * ‖u‖ ^ 2 / (2 * Δ ^ 2)) * |⟪b, u⟫_ℝ| =
        |⟪b, u⟫_ℝ| * ‖u‖ ^ 2 / (2 * Δ ^ 2) * t ^ 2 by ring]
    have hA : 0 ≤ t * ⟪b, u⟫_ℝ +
        (‖u‖ ^ 2 * (‖b‖ / (2 * Δ) + ‖H‖ * (1 / 2) * (1 + ‖u‖ / (2 * Δ)) ^ 2) +
          |⟪b, u⟫_ℝ| * ‖u‖ ^ 2 / (2 * Δ ^ 2)) * t ^ 2 := by
      linarith
    simpa only [A] using hA
  refine eq_zero_of_quadratic_nonneg_aux A ⟪b, u⟫_ℝ ?_ ?_
  · intro t htpos htle
    have hk := key t (by rwa [abs_of_pos htpos])
    linarith [show t * ⟪b, u⟫_ℝ = ⟪b, u⟫_ℝ * t by ring]
  · intro t htpos htle
    have hk := key (-t) (by rw [abs_neg, abs_of_pos htpos]; exact htle)
    have hneg_sq : (-t) ^ 2 = t ^ 2 := by ring
    rw [hneg_sq] at hk
    linarith [show -t * ⟪b, u⟫_ℝ = -⟪b, u⟫_ℝ * t by ring]

end PrivateHelpers

public section

/-! ### Hilbert-Space Symmetric Operator Trust-Region Ball KKT -/

section SymmTrBallKKT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Karush–Kuhn–Tucker optimality conditions for minimizing the quadratic model
`d ↦ ⟪g, d⟫_ℝ + (1 / 2) * ⟪d, H d⟫_ℝ` of a symmetric continuous linear operator `H : E →L[ℝ] E`
over the closed trust-region ball `‖d‖ ≤ Δ` with Lagrange multiplier `lam : ℝ`. -/
@[expose]
def IsSymmTrBallKKT (H : E →L[ℝ] E) (g : E) (Δ : ℝ) (d : E) (lam : ℝ) : Prop :=
  0 ≤ lam ∧ (H + lam • ContinuousLinearMap.id ℝ E) d = -g ∧ ‖d‖ ≤ Δ ∧
    lam * (‖d‖ - Δ) = 0 ∧ ∀ v : E, 0 ≤ ⟪(H + lam • ContinuousLinearMap.id ℝ E) v, v⟫_ℝ

lemma isSymmTrBallKKT_def (H : E →L[ℝ] E) (g : E) (Δ : ℝ) (d : E) (lam : ℝ) :
    IsSymmTrBallKKT H g Δ d lam =
      (0 ≤ lam ∧ (H + lam • ContinuousLinearMap.id ℝ E) d = -g ∧ ‖d‖ ≤ Δ ∧
        lam * (‖d‖ - Δ) = 0 ∧
        ∀ v : E, 0 ≤ ⟪(H + lam • ContinuousLinearMap.id ℝ E) v, v⟫_ℝ) := rfl

lemma isSymmTrBallKKT_iff (H : E →L[ℝ] E) (g : E) (Δ : ℝ) (d : E) (lam : ℝ) :
    IsSymmTrBallKKT H g Δ d lam ↔
      0 ≤ lam ∧ (H + lam • ContinuousLinearMap.id ℝ E) d = -g ∧ ‖d‖ ≤ Δ ∧
        lam * (‖d‖ - Δ) = 0 ∧
        ∀ v : E, 0 ≤ ⟪(H + lam • ContinuousLinearMap.id ℝ E) v, v⟫_ℝ := Iff.rfl

lemma IsSymmTrBallKKT.lam_nonneg {H : E →L[ℝ] E} {g : E} {Δ : ℝ} {d : E} {lam : ℝ}
    (h : IsSymmTrBallKKT H g Δ d lam) : 0 ≤ lam := h.1

lemma IsSymmTrBallKKT.stationarity {H : E →L[ℝ] E} {g : E} {Δ : ℝ} {d : E} {lam : ℝ}
    (h : IsSymmTrBallKKT H g Δ d lam) :
    (H + lam • ContinuousLinearMap.id ℝ E) d = -g := h.2.1

lemma IsSymmTrBallKKT.norm_le {H : E →L[ℝ] E} {g : E} {Δ : ℝ} {d : E} {lam : ℝ}
    (h : IsSymmTrBallKKT H g Δ d lam) : ‖d‖ ≤ Δ := h.2.2.1

lemma IsSymmTrBallKKT.compl {H : E →L[ℝ] E} {g : E} {Δ : ℝ} {d : E} {lam : ℝ}
    (h : IsSymmTrBallKKT H g Δ d lam) : lam * (‖d‖ - Δ) = 0 := h.2.2.2.1

lemma IsSymmTrBallKKT.psd {H : E →L[ℝ] E} {g : E} {Δ : ℝ} {d : E} {lam : ℝ}
    (h : IsSymmTrBallKKT H g Δ d lam) (v : E) :
    0 ≤ ⟪(H + lam • ContinuousLinearMap.id ℝ E) v, v⟫_ℝ := h.2.2.2.2 v

/-- Complementarity forces a KKT step with strictly positive multiplier onto `‖d‖ = Δ`. -/
lemma IsSymmTrBallKKT.norm_eq_of_pos {H : E →L[ℝ] E} {g : E} {Δ : ℝ} {d : E} {lam : ℝ}
    (h : IsSymmTrBallKKT H g Δ d lam) (hlam : 0 < lam) : ‖d‖ = Δ := by
  have hsub : ‖d‖ - Δ = 0 := (mul_eq_zero.mp h.compl).resolve_left hlam.ne'
  linarith

/-- Squared complementarity identity `lam * ‖d‖ ^ 2 = lam * Δ ^ 2` for any symmetric KKT pair. -/
lemma IsSymmTrBallKKT.lam_mul_norm_sq_eq {H : E →L[ℝ] E} {g : E} {Δ : ℝ} {d : E} {lam : ℝ}
    (h : IsSymmTrBallKKT H g Δ d lam) : lam * ‖d‖ ^ 2 = lam * Δ ^ 2 := by
  have h0 : lam * (‖d‖ - Δ) * (‖d‖ + Δ) = 0 := by rw [h.compl, zero_mul]
  linarith

/-- Exact KKT excess identity for `quadraticModel 0 g H 0` when `H` is symmetric. -/
theorem quadraticModel_sub_eq_of_isSymmTrBallKKT {H : E →L[ℝ] E}
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {g : E} {Δ : ℝ} {d : E} {lam : ℝ}
    (hKKT : IsSymmTrBallKKT H g Δ d lam) (w : E) :
    quadraticModel 0 g H 0 w - quadraticModel 0 g H 0 d =
      (1 / 2 : ℝ) * ⟪(H + lam • ContinuousLinearMap.id ℝ E) (w - d), w - d⟫_ℝ +
        (lam / 2) * (Δ ^ 2 - ‖w‖ ^ 2) := by
  rw [quadraticModel_diff_eq 0 g hH 0 w d, sub_zero]
  have hstat : g + H d = -lam • d := by
    have h0 : H d + lam • d = -g := by
      simpa only [add_apply, smul_apply, ContinuousLinearMap.id_apply] using hKKT.stationarity
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left (by rw [add_assoc, h0, add_neg_cancel])
  have hquad_shift : ⟪(H + lam • ContinuousLinearMap.id ℝ E) (w - d), w - d⟫_ℝ =
      ⟪w - d, H (w - d)⟫_ℝ + lam * ‖w - d‖ ^ 2 := by
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm _ (w - d)]
  have hnorm_sq : ‖w - d‖ ^ 2 = ‖w‖ ^ 2 - 2 * ⟪d, w⟫_ℝ + ‖d‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  have hlin : ⟪g + H d, w - d⟫_ℝ = -lam * ⟪d, w⟫_ℝ + lam * ‖d‖ ^ 2 := by
    rw [hstat, neg_smul, inner_neg_left, real_inner_smul_left, inner_sub_right,
      real_inner_self_eq_norm_sq]
    ring
  rw [hquad_shift, hnorm_sq, hlin]
  linarith [hKKT.lam_mul_norm_sq_eq]

/-- KKT sufficiency for arbitrary symmetric operators `H`: any KKT pair `(d, lam)` minimizes
`quadraticModel 0 g H 0` over `Metric.closedBall 0 Δ`. -/
theorem quadraticModel_le_of_isSymmTrBallKKT {H : E →L[ℝ] E}
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {g : E} {Δ : ℝ} {d w : E} {lam : ℝ}
    (hKKT : IsSymmTrBallKKT H g Δ d lam) (hw : ‖w‖ ≤ Δ) :
    quadraticModel 0 g H 0 d ≤ quadraticModel 0 g H 0 w := by
  have hdiff := quadraticModel_sub_eq_of_isSymmTrBallKKT hH hKKT w
  have hpsd := hKKT.psd (w - d)
  have hball := half_lam_sq_sub_norm_sq_nonneg hKKT.lam_nonneg hw
  linarith

/-- Exact quadratic-model value at a KKT point `(d, lam)`:
`quadraticModel 0 g H 0 d = -(1 / 2) ⟪(H + lam • id) d, d⟫ - (lam / 2) ‖d‖ ^ 2 ≤ 0`. -/
theorem quadraticModel_neg_eq_of_isSymmTrBallKKT {H : E →L[ℝ] E}
    {g : E} {Δ : ℝ} {d : E} {lam : ℝ} (hKKT : IsSymmTrBallKKT H g Δ d lam) :
    quadraticModel 0 g H 0 d =
      -(1 / 2 : ℝ) * ⟪(H + lam • ContinuousLinearMap.id ℝ E) d, d⟫_ℝ - (lam / 2) * ‖d‖ ^ 2 := by
  have hg : g = -(H + lam • ContinuousLinearMap.id ℝ E) d := by
    rw [hKKT.stationarity, neg_neg]
  rw [quadraticModel_def, zero_add, sub_zero, hg, inner_neg_left,
    add_apply, smul_apply, ContinuousLinearMap.id_apply,
    inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm d (H d)]
  ring

/-- Nonpositivity of the quadratic model at any symmetric KKT point `(d, lam)`. -/
theorem quadraticModel_nonpos_of_isSymmTrBallKKT {H : E →L[ℝ] E}
    {g : E} {Δ : ℝ} {d : E} {lam : ℝ} (hKKT : IsSymmTrBallKKT H g Δ d lam) :
    quadraticModel 0 g H 0 d ≤ 0 := by
  rw [quadraticModel_neg_eq_of_isSymmTrBallKKT hKKT]
  linarith [hKKT.psd d, mul_nonneg (div_nonneg hKKT.lam_nonneg (by norm_num : (0 : ℝ) ≤ 2))
    (sq_nonneg ‖d‖)]

/-- Lower-curvature step-norm bound: if `(H + lam • id) d = -g` and `c * ‖v‖^2 ≤ ⟪H v, v⟫` with
`0 < c + lam`, then `‖d‖ ≤ ‖g‖ / (c + lam)` (valid in arbitrary real inner product spaces without
matrix inversion). -/
theorem norm_le_div_of_isSymmTrBallKKT {H : E →L[ℝ] E} {g : E} {Δ : ℝ} {d : E} {lam c : ℝ}
    (hKKT : IsSymmTrBallKKT H g Δ d lam) (hlow : ∀ v : E, c * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ)
    (hc : 0 < c + lam) :
    ‖d‖ ≤ ‖g‖ / (c + lam) := by
  have hcurv : (c + lam) * ‖d‖ ^ 2 ≤ ⟪(H + lam • ContinuousLinearMap.id ℝ E) d, d⟫_ℝ := by
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith [hlow d]
  have hrhs : ⟪(H + lam • ContinuousLinearMap.id ℝ E) d, d⟫_ℝ ≤ ‖g‖ * ‖d‖ := by
    rw [hKKT.stationarity, inner_neg_left]
    exact (neg_le_abs _).trans (abs_real_inner_le_norm g d)
  rcases eq_or_lt_of_le (norm_nonneg d) with hzero | hpos
  · rw [← hzero]; positivity
  · rw [le_div_iff₀' hc]
    nlinarith [show (c + lam) * ‖d‖ ^ 2 ≤ ‖g‖ * ‖d‖ from hcurv.trans hrhs]

/-- Full necessity-and-sufficiency characterization of trust-region ball minimizers for an arbitrary
symmetric bounded operator `H` on a real inner product space (without finite dimensionality): for
`0 < Δ` and `‖d‖ ≤ Δ`, `d` minimizes `quadraticModel 0 g H 0` on `Metric.closedBall 0 Δ` if and
only if there exists `lam` satisfying `IsSymmTrBallKKT H g Δ d lam`. -/
theorem isMinOn_quadraticModel_iff_exists_isSymmTrBallKKT {H : E →L[ℝ] E}
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (g : E) {Δ : ℝ} (hΔ : 0 < Δ) {d : E}
    (hd : ‖d‖ ≤ Δ) :
    IsMinOn (quadraticModel 0 g H 0) (Metric.closedBall 0 Δ) d ↔
      ∃ lam : ℝ, IsSymmTrBallKKT H g Δ d lam := by
  refine ⟨fun hmin ↦ ?_, fun ⟨lam, hKKT⟩ w hw ↦
    quadraticModel_le_of_isSymmTrBallKKT hH hKKT (mem_closedBall_zero_iff.mp hw)⟩
  have hvar : ∀ w : E, ‖w‖ ≤ Δ →
      0 ≤ ⟪g + H d, w - d⟫_ℝ + (1 / 2 : ℝ) * ⟪w - d, H (w - d)⟫_ℝ := by
    intro w hw
    have hle : quadraticModel 0 g H 0 d ≤ quadraticModel 0 g H 0 w :=
      hmin (mem_closedBall_zero_iff.mpr hw)
    have hdiff := quadraticModel_diff_eq 0 g hH 0 w d
    rw [sub_zero] at hdiff
    linarith
  rcases lt_or_eq_of_le hd with hlt | heq
  · have hstat : H d + g = 0 := by
      have horth : ∀ v : E, ⟪g + H d, v⟫_ℝ = 0 := by
        intro v
        by_cases hv : v = 0
        · simp [hv]
        have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
        set δ : ℝ := (Δ - ‖d‖) / (2 * ‖v‖)
        have hδ : 0 < δ := by positivity
        let A : ℝ := (1 / 2 : ℝ) * δ * ⟪v, H v⟫_ℝ
        refine eq_zero_of_quadratic_nonneg_aux A ⟪g + H d, v⟫_ℝ ?_ ?_
        · intro t htpos htle
          have hv1 := hvar (d + (t * δ) • v) (by
            calc ‖d + (t * δ) • v‖ ≤ ‖d‖ + ‖(t * δ) • v‖ := norm_add_le _ _
              _ = ‖d‖ + t * δ * ‖v‖ := by
                rw [norm_smul, Real.norm_of_nonneg (mul_nonneg htpos.le hδ.le)]
              _ ≤ ‖d‖ + 1 * δ * ‖v‖ := by gcongr
              _ = ‖d‖ + (Δ - ‖d‖) / 2 := by dsimp [δ]; field_simp [hvn.ne']
              _ ≤ Δ := by linarith)
          rw [add_sub_cancel_left, real_inner_smul_right, map_smul, real_inner_smul_left,
            real_inner_smul_right] at hv1
          have hlin_scaled : δ * (⟪g + H d, v⟫_ℝ * t + A * t ^ 2) =
              t * δ * ⟪g + H d, v⟫_ℝ + (1 / 2 : ℝ) * (t * δ * (t * δ * ⟪v, H v⟫_ℝ)) := by
            dsimp [A]; ring
          exact nonneg_of_mul_nonneg_right (hlin_scaled.symm ▸ hv1) hδ
        · intro t htpos htle
          have hv1 := hvar (d + (-(t * δ)) • v) (by
            calc ‖d + (-(t * δ)) • v‖ ≤ ‖d‖ + ‖(-(t * δ)) • v‖ := norm_add_le _ _
              _ = ‖d‖ + t * δ * ‖v‖ := by
                rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (mul_pos htpos hδ)]
              _ ≤ ‖d‖ + 1 * δ * ‖v‖ := by gcongr
              _ = ‖d‖ + (Δ - ‖d‖) / 2 := by dsimp [δ]; field_simp [hvn.ne']
              _ ≤ Δ := by linarith)
          rw [add_sub_cancel_left, real_inner_smul_right, map_smul, real_inner_smul_left,
            real_inner_smul_right] at hv1
          have hlin_scaled : δ * (-⟪g + H d, v⟫_ℝ * t + A * t ^ 2) =
              -(t * δ) * ⟪g + H d, v⟫_ℝ +
                (1 / 2 : ℝ) * (-(t * δ) * (-(t * δ) * ⟪v, H v⟫_ℝ)) := by
            dsimp [A]; ring
          exact nonneg_of_mul_nonneg_right (hlin_scaled.symm ▸ hv1) hδ
      have h0 : g + H d = 0 := ext_inner_right ℝ fun v ↦ by simpa using horth v
      simpa only [add_comm] using h0
    have hpsd : ∀ v : E, 0 ≤ ⟪(H + (0 : ℝ) • ContinuousLinearMap.id ℝ E) v, v⟫_ℝ := by
      intro v
      simp only [zero_smul, add_zero]
      by_cases hv : v = 0
      · simp [hv]
      have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      set t : ℝ := (Δ - ‖d‖) / (2 * ‖v‖)
      have ht : 0 < t := by positivity
      have hv1 := hvar (d + t • v) (by
        calc ‖d + t • v‖ ≤ ‖d‖ + ‖t • v‖ := norm_add_le _ _
          _ = ‖d‖ + t * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
          _ = ‖d‖ + (Δ - ‖d‖) / 2 := by dsimp [t]; field_simp [hvn.ne']
          _ ≤ Δ := by linarith)
      rw [add_sub_cancel_left, show g + H d = 0 by simpa [add_comm] using hstat, inner_zero_left,
        zero_add, map_smul, real_inner_smul_left, real_inner_smul_right] at hv1
      have hquad_nn : 0 ≤ ⟪v, H v⟫_ℝ := by
        nlinarith [show 0 < (1 / 2 : ℝ) * (t * t) by positivity]
      rwa [real_inner_comm] at hquad_nn
    refine ⟨0, le_rfl, ?_, hd, by simp, hpsd⟩
    simp only [zero_smul, add_zero]
    exact eq_neg_of_add_eq_zero_left hstat
  · set b : E := H d + g
    have hb_var : ∀ w : E, ‖w‖ ≤ Δ →
        0 ≤ ⟪b, w - d⟫_ℝ + (1 / 2 : ℝ) * ⟪w - d, H (w - d)⟫_ℝ := by
      simpa only [b, add_comm] using hvar
    have horth : ∀ u : E, ⟪d, u⟫_ℝ = 0 → ⟪b, u⟫_ℝ = 0 :=
      fun u hu ↦ nonneg_of_sphere_projection_quad hΔ heq hu hb_var
    set lam : ℝ := -⟪b, d⟫_ℝ / Δ ^ 2
    have hstat_add : b + lam • d = 0 := by
      set u : E := b - (⟪b, d⟫_ℝ / Δ ^ 2) • d
      have hdu : ⟪d, u⟫_ℝ = 0 := by
        dsimp [u]
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, heq,
          real_inner_comm d b]
        field_simp [hΔ.ne']
        ring
      have hbu := horth u hdu
      have hu_norm : ‖u‖ ^ 2 = 0 := by
        have hsplit : b = u + (⟪b, d⟫_ℝ / Δ ^ 2) • d := by dsimp [u]; abel
        rw [hsplit, inner_add_left, real_inner_smul_left, hdu,
          mul_zero, add_zero, real_inner_self_eq_norm_sq] at hbu
        exact hbu
      have hu0 : u = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hu_norm)
      dsimp [u, lam] at hu0 ⊢
      rw [neg_div, neg_smul, ← sub_eq_add_neg]
      exact hu0
    have hstat : (H + lam • ContinuousLinearMap.id ℝ E) d = -g := by
      simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply]
      have h0 : H d + lam • d + g = 0 := by
        simpa [b, add_comm, add_left_comm, add_assoc] using hstat_add
      exact eq_neg_of_add_eq_zero_left h0
    have hlam : 0 ≤ lam := by
      by_contra hlt_lam
      push Not at hlt_lam
      set C : ℝ := |⟪d, H d⟫_ℝ| + 1
      have hC : 0 < C := by positivity
      have hneg_lam : 0 < -lam := neg_pos.mpr hlt_lam
      set t : ℝ := min (1 / 2) ((-lam * Δ ^ 2) / C)
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (mul_pos hneg_lam (sq_pos_of_pos hΔ)) hC)
      have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
      have ht_le_div : t ≤ (-lam * Δ ^ 2) / C := min_le_right _ _
      have hw : ‖(1 - t) • d‖ ≤ Δ := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith), heq]
        nlinarith
      have hq := hb_var ((1 - t) • d) hw
      have hwd : (1 - t) • d - d = -t • d := by
        rw [sub_smul, one_smul, neg_smul]; abel
      have hb_eq : b = -lam • d := by
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_left hstat_add
      rw [hwd, hb_eq, neg_smul, neg_smul, inner_neg_left, inner_neg_right, neg_neg,
        real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, heq,
        map_neg, map_smul, inner_neg_left, inner_neg_right, neg_neg,
        real_inner_smul_left, real_inner_smul_right] at hq
      have hlin_t : 0 ≤ lam * Δ ^ 2 + (t / 2) * ⟪d, H d⟫_ℝ := by nlinarith
      have hbound : (t / 2) * ⟪d, H d⟫_ℝ ≤ (t / 2) * C := by
        gcongr
        exact (le_abs_self _).trans (by linarith)
      have htC : t * C ≤ -lam * Δ ^ 2 := (le_div_iff₀ hC).mp ht_le_div
      have ht_half : (t / 2) * C < t * C := by
        have htC_pos : 0 < t * C := mul_pos ht_pos hC
        linarith
      linarith
    have hpsd : ∀ v : E, 0 ≤ ⟪(H + lam • ContinuousLinearMap.id ℝ E) v, v⟫_ℝ := by
      intro v
      set σ : ℝ := if 0 ≤ ⟪d, v⟫_ℝ then 1 else -1
      have hstep : ∀ t : ℝ, 0 < t →
          0 ≤ ⟪(H + lam • ContinuousLinearMap.id ℝ E) (v + (σ * t) • d),
            v + (σ * t) • d⟫_ℝ := by
        intro t ht
        set u : E := v + (σ * t) • d
        have hdu_abs : |⟪d, u⟫_ℝ| = |⟪d, v⟫_ℝ| + t * Δ ^ 2 := by
          dsimp [u]
          rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, heq]
          dsimp [σ]
          split_ifs with hdv
          · rw [one_mul, abs_of_nonneg hdv, abs_of_nonneg (by positivity)]
          · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hdv),
              abs_of_neg (by nlinarith [lt_of_not_ge hdv, ht, sq_pos_of_pos hΔ])]
            ring
        have hdu_ne : ⟪d, u⟫_ℝ ≠ 0 := by
          intro h0
          rw [h0, abs_zero] at hdu_abs
          nlinarith [abs_nonneg ⟪d, v⟫_ℝ, ht, sq_pos_of_pos hΔ]
        have hu_ne : u ≠ 0 := fun hu0 ↦ by simp [hu0] at hdu_ne
        set α : ℝ := -2 * ⟪d, u⟫_ℝ / ‖u‖ ^ 2
        have hα_ne : α ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hdu_ne)
          (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu_ne))
        set w : E := d + α • u
        have hw_sq : ‖w‖ ^ 2 = Δ ^ 2 := by
          dsimp [w]
          rw [norm_add_sq_real, heq, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
            mul_pow, sq_abs]
          dsimp [α]
          field_simp [norm_ne_zero_iff.mpr hu_ne]
          ring
        have hw_norm : ‖w‖ = Δ := by nlinarith [norm_nonneg w]
        have hmin_w : 0 ≤ quadraticModel 0 g H 0 w - quadraticModel 0 g H 0 d :=
          sub_nonneg.mpr (hmin (mem_closedBall_zero_iff.mpr hw_norm.le))
        have h_excess : quadraticModel 0 g H 0 w - quadraticModel 0 g H 0 d =
            (1 / 2 : ℝ) * ⟪(H + lam • ContinuousLinearMap.id ℝ E) (w - d), w - d⟫_ℝ +
              (lam / 2) * (Δ ^ 2 - ‖w‖ ^ 2) := by
          have hsub : quadraticModel 0 g H 0 w - quadraticModel 0 g H 0 d =
              ⟪g + H d, w - d⟫_ℝ + (1 / 2 : ℝ) * ⟪w - d, H (w - d)⟫_ℝ := by
            simpa only [sub_zero] using quadraticModel_diff_eq 0 g hH 0 w d
          have hgh : g + H d = -lam • d := by
            rw [show g + H d = b by dsimp [b]; rw [add_comm], neg_smul]
            exact eq_neg_of_add_eq_zero_left hstat_add
          have hnorm_sq : ‖w - d‖ ^ 2 = ‖w‖ ^ 2 - 2 * ⟪d, w⟫_ℝ + ‖d‖ ^ 2 := by
            rw [norm_sub_sq_real, real_inner_comm]
          have hcompl : lam * ‖d‖ ^ 2 = lam * Δ ^ 2 := by rw [heq]
          have hquad_shift : ⟪(H + lam • ContinuousLinearMap.id ℝ E) (w - d), w - d⟫_ℝ =
              ⟪w - d, H (w - d)⟫_ℝ + lam * ‖w - d‖ ^ 2 := by
            simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
              real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm _ (w - d)]
          have hlin : ⟪g + H d, w - d⟫_ℝ = -lam * ⟪d, w⟫_ℝ + lam * ‖d‖ ^ 2 := by
            rw [hgh, neg_smul, inner_neg_left, real_inner_smul_left, inner_sub_right,
              real_inner_self_eq_norm_sq]
            ring
          rw [hsub, hquad_shift, hnorm_sq, hlin]
          linarith
        rw [h_excess, hw_sq, sub_self, mul_zero, add_zero, show w - d = α • u by dsimp [w]; abel,
          map_smul, real_inner_smul_left, real_inner_smul_right] at hmin_w
        have hpos_α : 0 < (1 / 2 : ℝ) * (α * α) := by
          nlinarith [sq_pos_of_ne_zero hα_ne]
        nlinarith
      have htend : Tendsto (fun t : ℝ ↦
          ⟪(H + lam • ContinuousLinearMap.id ℝ E) (v + (σ * t) • d), v + (σ * t) • d⟫_ℝ)
          (𝓝[>] 0) (𝓝 ⟪(H + lam • ContinuousLinearMap.id ℝ E) v, v⟫_ℝ) := by
        have hcont : Continuous fun t : ℝ ↦
            ⟪(H + lam • ContinuousLinearMap.id ℝ E) (v + (σ * t) • d),
              v + (σ * t) • d⟫_ℝ := by
          fun_prop
        have ht0 : ContinuousAt (fun t : ℝ ↦
            ⟪(H + lam • ContinuousLinearMap.id ℝ E) (v + (σ * t) • d),
              v + (σ * t) • d⟫_ℝ) 0 := hcont.continuousAt
        have htend' := ht0.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        simpa using htend'
      exact ge_of_tendsto htend (eventually_nhdsWithin_iff.mpr (Eventually.of_forall hstep))
    exact ⟨lam, hlam, hstat, hd, by rw [heq, sub_self, mul_zero], hpsd⟩

/-- Existence of a minimizer of `quadraticModel 0 g H 0` over `Metric.closedBall 0 Δ` in any
finite-dimensional real inner product space for `0 ≤ Δ`. -/
theorem exists_isMinOn_quadraticModel_closedBall [FiniteDimensional ℝ E] (H : E →L[ℝ] E)
    (g : E) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∃ d ∈ Metric.closedBall (0 : E) Δ,
      IsMinOn (quadraticModel 0 g H 0) (Metric.closedBall 0 Δ) d := by
  have hcomp : IsCompact (Metric.closedBall (0 : E) Δ) := isCompact_closedBall 0 Δ
  have hne : (Metric.closedBall (0 : E) Δ).Nonempty := ⟨0, Metric.mem_closedBall_self hΔ⟩
  have hcont : Continuous (quadraticModel 0 g H 0) := by
    change Continuous fun y : E ↦ 0 + ⟪g, y - 0⟫_ℝ + (1 / 2 : ℝ) * ⟪y - 0, H (y - 0)⟫_ℝ
    fun_prop
  exact hcomp.exists_isMinOn hne hcont.continuousOn

/-- Existence of a symmetric trust-region KKT pair `(d, lam)` on any finite-dimensional real inner
product space when `H` is symmetric and `0 < Δ`. -/
theorem exists_isSymmTrBallKKT [FiniteDimensional ℝ E] {H : E →L[ℝ] E}
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (g : E) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ d lam, IsSymmTrBallKKT H g Δ d lam := by
  obtain ⟨d, hd, hmin⟩ := exists_isMinOn_quadraticModel_closedBall H g hΔ.le
  obtain ⟨lam, hKKT⟩ := (isMinOn_quadraticModel_iff_exists_isSymmTrBallKKT hH g hΔ
    (mem_closedBall_zero_iff.mp hd)).mp hmin
  exact ⟨d, lam, hKKT⟩

end SymmTrBallKKT

/-! ### Indefinite Matrix Trust-Region KKT and Euclidean Bridge -/

section MatrixGeneralKKT

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- General (possibly indefinite) finite-dimensional matrix trust-region KKT condition:
`IsTrBallKKT B c Δ z lam` together with second-order positive semidefiniteness
`(B + lam • 1).PosSemidef`. -/
@[expose]
def IsGeneralTrBallKKT (B : Matrix m m ℝ) (c : m → ℝ) (Δ : ℝ) (z : m → ℝ) (lam : ℝ) : Prop :=
  IsTrBallKKT B c Δ z lam ∧ (B + lam • 1).PosSemidef

lemma isGeneralTrBallKKT_def (B : Matrix m m ℝ) (c : m → ℝ) (Δ : ℝ) (z : m → ℝ) (lam : ℝ) :
    IsGeneralTrBallKKT B c Δ z lam = (IsTrBallKKT B c Δ z lam ∧ (B + lam • 1).PosSemidef) := rfl

@[simp, grind =]
lemma isGeneralTrBallKKT_iff (B : Matrix m m ℝ) (c : m → ℝ) (Δ : ℝ) (z : m → ℝ) (lam : ℝ) :
    IsGeneralTrBallKKT B c Δ z lam ↔ IsTrBallKKT B c Δ z lam ∧ (B + lam • 1).PosSemidef :=
  Iff.rfl

private lemma quadraticModel_toLp_eq_trQuadModel (B : Matrix m m ℝ) (c z : m → ℝ) :
    quadraticModel 0 (WithLp.toLp 2 c) (Matrix.toEuclideanCLM (𝕜 := ℝ) B) 0
        (WithLp.toLp 2 z) =
      trQuadModel B c z := by
  simp only [quadraticModel_def, trQuadModel_def, zero_add, sub_zero,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanCLM_toLp]
  rw [dotProduct_comm z c, dotProduct_comm (B.mulVec z) z]

private lemma isSymmetric_toEuclideanCLM {B : Matrix m m ℝ} (hB : B.IsSymm) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) B :
      EuclideanSpace ℝ m →ₗ[ℝ] EuclideanSpace ℝ m).IsSymmetric := by
  intro u v
  simp only [ContinuousLinearMap.coe_coe, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    Matrix.ofLp_toEuclideanCLM]
  symm
  rw [dotProduct_comm (B.mulVec v.ofLp) u.ofLp]
  calc
    dotProduct u.ofLp (B.mulVec v.ofLp) = dotProduct (B.mulVec v.ofLp) u.ofLp := dotProduct_comm _ _
    _ = dotProduct (v.ofLp ᵥ* Bᵀ) u.ofLp := by rw [← mulVec_transpose, transpose_transpose]
    _ = dotProduct (v.ofLp ᵥ* B) u.ofLp := by rw [hB.eq]
    _ = dotProduct v.ofLp (B.mulVec u.ofLp) := (dotProduct_mulVec v.ofLp B u.ofLp).symm

/-- Equivalence between matrix `IsGeneralTrBallKKT` and Hilbert-space `IsSymmTrBallKKT` via
`Matrix.toEuclideanCLM` for symmetric matrices `B`. -/
theorem isGeneralTrBallKKT_iff_isSymmTrBallKKT {B : Matrix m m ℝ} (hB : B.IsSymm)
    (c : m → ℝ) (Δ : ℝ) (z : m → ℝ) (lam : ℝ) :
    IsGeneralTrBallKKT B c Δ z lam ↔
      IsSymmTrBallKKT (Matrix.toEuclideanCLM (𝕜 := ℝ) B)
        (WithLp.toLp 2 c) Δ (WithLp.toLp 2 z) lam := by
  have hB_shift : (B + lam • (1 : Matrix m m ℝ)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    simpa [Matrix.IsSymm] using hB.add (Matrix.isSymm_one.smul lam)
  constructor
  · rintro ⟨⟨hlam, hstat, hnorm, hcompl⟩, hpsd⟩
    refine ⟨hlam, ?_, hnorm, hcompl, fun v ↦ ?_⟩
    · apply PiLp.ext
      intro i
      have hi := congrFun hstat i
      simpa [add_apply, smul_apply, Matrix.toEuclideanCLM_apply_apply,
        Matrix.add_mulVec, Matrix.smul_mulVec] using hi
    · have h0 := hpsd.dotProduct_mulVec_nonneg v.ofLp
      simpa [add_apply, smul_apply, EuclideanSpace.inner_eq_star_dotProduct,
        Matrix.ofLp_toEuclideanCLM, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_comm] using h0
  · rintro ⟨hlam, hstat, hnorm, hcompl, hpsd⟩
    refine ⟨⟨hlam, ?_, hnorm, hcompl⟩, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hB_shift
      fun v ↦ ?_⟩
    · ext i
      have hi := congrArg (fun w : EuclideanSpace ℝ m ↦ w i) hstat
      simpa [add_apply, smul_apply, Matrix.toEuclideanCLM_apply_apply,
        Matrix.add_mulVec, Matrix.smul_mulVec] using hi
    · have h0 := hpsd (WithLp.toLp 2 v)
      simpa [add_apply, smul_apply, EuclideanSpace.inner_eq_star_dotProduct,
        Matrix.toEuclideanCLM_toLp, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_comm] using h0

/-- KKT sufficiency for indefinite symmetric matrices: any `IsGeneralTrBallKKT` pair minimizes
`trQuadModel B c` on `{w | ‖WithLp.toLp 2 w‖ ≤ Δ}`. -/
theorem trQuadModel_le_of_isGeneralTrBallKKT {B : Matrix m m ℝ} (hB : B.IsSymm)
    {c : m → ℝ} {Δ : ℝ} {z w : m → ℝ} {lam : ℝ} (hKKT : IsGeneralTrBallKKT B c Δ z lam)
    (hw : ‖WithLp.toLp 2 w‖ ≤ Δ) :
    trQuadModel B c z ≤ trQuadModel B c w := by
  rw [← quadraticModel_toLp_eq_trQuadModel B c z, ← quadraticModel_toLp_eq_trQuadModel B c w]
  exact quadraticModel_le_of_isSymmTrBallKKT (isSymmetric_toEuclideanCLM hB)
    ((isGeneralTrBallKKT_iff_isSymmTrBallKKT hB c Δ z lam).mp hKKT) hw

/-- Predicted decrease formula at any general matrix KKT point `(z, lam)`. -/
theorem trPredDec_eq_of_isGeneralTrBallKKT {B : Matrix m m ℝ} {c : m → ℝ} {Δ : ℝ}
    {z : m → ℝ} {lam : ℝ} (hKKT : IsGeneralTrBallKKT B c Δ z lam) :
    trPredDec B c z =
      (1 / 2) * dotProduct z ((B + lam • 1).mulVec z) + (lam / 2) * ‖WithLp.toLp 2 z‖ ^ 2 := by
  rw [trPredDec_eq_of_isTrBallKKT hKKT.1, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul, PiLp.norm_sq_eq_of_L2]
  simp only [dotProduct, Real.norm_eq_abs, sq_abs, ← pow_two]
  ring

/-- Nonnegativity of predicted decrease at any general matrix KKT point `(z, lam)`. -/
theorem trPredDec_nonneg_of_isGeneralTrBallKKT {B : Matrix m m ℝ} {c : m → ℝ} {Δ : ℝ}
    {z : m → ℝ} {lam : ℝ} (hKKT : IsGeneralTrBallKKT B c Δ z lam) :
    0 ≤ trPredDec B c z := by
  rw [trPredDec_eq_of_isGeneralTrBallKKT hKKT]
  have h1 : 0 ≤ dotProduct z ((B + lam • 1).mulVec z) := by
    simpa using hKKT.2.dotProduct_mulVec_nonneg z
  have h2 : 0 ≤ (lam / 2) * ‖WithLp.toLp 2 z‖ ^ 2 :=
    mul_nonneg (div_nonneg hKKT.1.lam_nonneg (by norm_num)) (sq_nonneg _)
  linarith

/-- Full Moré–Sorensen–Gay equivalence for arbitrary symmetric (possibly indefinite) matrices `B`:
a feasible vector `z` minimizes `trQuadModel B c` on `{w | ‖WithLp.toLp 2 w‖ ≤ Δ}` (`0 < Δ`) if
and only if there exists `lam` satisfying `IsGeneralTrBallKKT B c Δ z lam`. -/
theorem isMinOn_trQuadModel_iff_exists_isGeneralTrBallKKT {B : Matrix m m ℝ} (hB : B.IsSymm)
    (c : m → ℝ) {Δ : ℝ} (hΔ : 0 < Δ) {z : m → ℝ} (hz : ‖WithLp.toLp 2 z‖ ≤ Δ) :
    IsMinOn (trQuadModel B c) {w | ‖WithLp.toLp 2 w‖ ≤ Δ} z ↔
      ∃ lam, IsGeneralTrBallKKT B c Δ z lam := by
  have hmin_iff : IsMinOn (trQuadModel B c) {w | ‖WithLp.toLp 2 w‖ ≤ Δ} z ↔
      IsMinOn (quadraticModel 0 (WithLp.toLp 2 c) (Matrix.toEuclideanCLM (𝕜 := ℝ) B) 0)
        (Metric.closedBall 0 Δ) (WithLp.toLp 2 z) := by
    constructor
    · intro hmin w hw
      have hw' : ‖WithLp.toLp 2 w.ofLp‖ ≤ Δ := by
        simpa [mem_closedBall_zero_iff] using hw
      have hle : trQuadModel B c z ≤ trQuadModel B c w.ofLp := hmin hw'
      rw [← quadraticModel_toLp_eq_trQuadModel B c z,
        ← quadraticModel_toLp_eq_trQuadModel B c w.ofLp, WithLp.toLp_ofLp] at hle
      exact hle
    · intro hmin w hw
      have hle : quadraticModel 0 (WithLp.toLp 2 c) (Matrix.toEuclideanCLM (𝕜 := ℝ) B) 0
            (WithLp.toLp 2 z) ≤
          quadraticModel 0 (WithLp.toLp 2 c) (Matrix.toEuclideanCLM (𝕜 := ℝ) B) 0
            (WithLp.toLp 2 w) := hmin (mem_closedBall_zero_iff.mpr hw)
      rwa [quadraticModel_toLp_eq_trQuadModel, quadraticModel_toLp_eq_trQuadModel] at hle
  rw [hmin_iff, isMinOn_quadraticModel_iff_exists_isSymmTrBallKKT
    (isSymmetric_toEuclideanCLM hB) _ hΔ hz]
  exact exists_congr fun lam ↦ (isGeneralTrBallKKT_iff_isSymmTrBallKKT hB c Δ z lam).symm

/-- Existence of a general matrix trust-region KKT pair `(z, lam)` for every symmetric matrix `B`
and `0 < Δ`. -/
theorem exists_isGeneralTrBallKKT {B : Matrix m m ℝ} (hB : B.IsSymm) (c : m → ℝ)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ z lam, IsGeneralTrBallKKT B c Δ z lam := by
  obtain ⟨d, lam, hKKT⟩ :=
    exists_isSymmTrBallKKT (isSymmetric_toEuclideanCLM hB) (WithLp.toLp 2 c) hΔ
  exact ⟨d.ofLp, lam, (isGeneralTrBallKKT_iff_isSymmTrBallKKT hB c Δ d.ofLp lam).mpr hKKT⟩

end MatrixGeneralKKT

/-! ### Variational Minimum Rayleigh Eigenvalue on Inner Product Spaces -/

section MinRayleigh

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Variational minimum Rayleigh quotient of a continuous linear operator `H : E →L[ℝ] E` on the
unit sphere `Metric.sphere 0 1`. Defaults to `0` on the zero-dimensional space `Subsingleton E`. -/
@[expose]
noncomputable def minRayleigh (H : E →L[ℝ] E) : ℝ :=
  sInf ((fun v : E ↦ ⟪H v, v⟫_ℝ) '' Metric.sphere 0 1)

lemma minRayleigh_def (H : E →L[ℝ] E) :
    minRayleigh H = sInf ((fun v : E ↦ ⟪H v, v⟫_ℝ) '' Metric.sphere 0 1) := rfl

private lemma bddBelow_rayleigh_sphere (H : E →L[ℝ] E) :
    BddBelow ((fun v : E ↦ ⟪H v, v⟫_ℝ) '' Metric.sphere 0 1) := by
  refine ⟨-‖H‖, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  rw [mem_sphere_zero_iff_norm] at hv
  have habs : |⟪H v, v⟫_ℝ| ≤ ‖H‖ := by
    calc |⟪H v, v⟫_ℝ| ≤ ‖H v‖ * ‖v‖ := abs_real_inner_le_norm (H v) v
      _ ≤ ‖H‖ * ‖v‖ * ‖v‖ := mul_le_mul_of_nonneg_right (H.le_opNorm v) (norm_nonneg v)
      _ = ‖H‖ := by rw [hv, mul_one, mul_one]
  exact (abs_le.mp habs).1

/-- For any unit vector `v` (`‖v‖ = 1`), `minRayleigh H ≤ ⟪H v, v⟫_ℝ`. -/
theorem minRayleigh_le_inner (H : E →L[ℝ] E) {v : E} (hv : ‖v‖ = 1) :
    minRayleigh H ≤ ⟪H v, v⟫_ℝ :=
  csInf_le (bddBelow_rayleigh_sphere H) ⟨v, mem_sphere_zero_iff_norm.mpr hv, rfl⟩

/-- Quadratic-form lower bound `minRayleigh H * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ` for all `v : E`. -/
theorem minRayleigh_mul_norm_sq_le (H : E →L[ℝ] E) (v : E) :
    minRayleigh H * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ := by
  by_cases hv : v = 0
  · simp [hv]
  · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set u : E := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by
      simp [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le), inv_mul_cancel₀ hvn.ne']
    have hle := minRayleigh_le_inner H hu
    rw [show ⟪H u, u⟫_ℝ = ‖v‖⁻¹ * (‖v‖⁻¹ * ⟪H v, v⟫_ℝ) by
      simp [u, map_smul, real_inner_smul_left, real_inner_smul_right]] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖v‖)
    calc minRayleigh H * ‖v‖ ^ 2 = ‖v‖ ^ 2 * minRayleigh H := mul_comm _ _
      _ ≤ ‖v‖ ^ 2 * (‖v‖⁻¹ * (‖v‖⁻¹ * ⟪H v, v⟫_ℝ)) := hmul
      _ = ⟪H v, v⟫_ℝ := by field_simp [hvn.ne']

section Nontrivial

variable [Nontrivial E]

private lemma unit_sphere_nonempty : (Metric.sphere (0 : E) 1).Nonempty := by
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  refine ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.mpr ?_⟩
  simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwn.le), inv_mul_cancel₀ hwn.ne']

/-- Lower-bound characterization on any nontrivial real inner product space:
`c ≤ minRayleigh H ↔ ∀ v : E, c * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ`. -/
theorem le_minRayleigh_iff {H : E →L[ℝ] E} {c : ℝ} :
    c ≤ minRayleigh H ↔ ∀ v : E, c * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ := by
  refine ⟨fun h v ↦ (mul_le_mul_of_nonneg_right h (sq_nonneg ‖v‖)).trans
    (minRayleigh_mul_norm_sq_le H v), fun h ↦ ?_⟩
  refine le_csInf (unit_sphere_nonempty.image _) ?_
  rintro _ ⟨v, hv, rfl⟩
  rw [mem_sphere_zero_iff_norm] at hv
  simpa [hv] using h v

/-- Nonnegativity equivalence: `0 ≤ minRayleigh H ↔ ∀ v : E, 0 ≤ ⟪H v, v⟫_ℝ`. -/
theorem minRayleigh_nonneg_iff {H : E →L[ℝ] E} :
    0 ≤ minRayleigh H ↔ ∀ v : E, 0 ≤ ⟪H v, v⟫_ℝ := by
  simpa using (le_minRayleigh_iff (H := H) (c := 0))

/-- Shift invariance: `minRayleigh (H + c • id) = minRayleigh H + c`. -/
theorem minRayleigh_add_smul_id (H : E →L[ℝ] E) (c : ℝ) :
    minRayleigh (H + c • ContinuousLinearMap.id ℝ E) = minRayleigh H + c := by
  have hshift : ∀ (T : E →L[ℝ] E) (s : ℝ),
      minRayleigh T + s ≤ minRayleigh (T + s • ContinuousLinearMap.id ℝ E) := by
    intro T s
    refine le_minRayleigh_iff.mpr fun v ↦ ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith [minRayleigh_mul_norm_sq_le T v]
  refine le_antisymm ?_ (hshift H c)
  have hback := hshift (H + c • ContinuousLinearMap.id ℝ E) (-c)
  rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero] at hback
  linarith

/-- Operator-norm `1`-Lipschitz continuity: `|minRayleigh H₁ - minRayleigh H₂| ≤ ‖H₁ - H₂‖`. -/
theorem abs_minRayleigh_sub_le (H₁ H₂ : E →L[ℝ] E) :
    |minRayleigh H₁ - minRayleigh H₂| ≤ ‖H₁ - H₂‖ := by
  have hhalf : ∀ T₁ T₂ : E →L[ℝ] E, minRayleigh T₂ - ‖T₁ - T₂‖ ≤ minRayleigh T₁ := by
    intro T₁ T₂
    refine le_minRayleigh_iff.mpr fun v ↦ ?_
    have hdiff : ⟪(T₂ - T₁) v, v⟫_ℝ ≤ ‖T₁ - T₂‖ * ‖v‖ ^ 2 := by
      calc ⟪(T₂ - T₁) v, v⟫_ℝ ≤ ‖(T₂ - T₁) v‖ * ‖v‖ := real_inner_le_norm _ _
        _ ≤ (‖T₂ - T₁‖ * ‖v‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right ((T₂ - T₁).le_opNorm v) (norm_nonneg v)
        _ = ‖T₁ - T₂‖ * ‖v‖ ^ 2 := by rw [norm_sub_rev]; ring
    simp only [sub_apply, inner_sub_left] at hdiff
    linarith [minRayleigh_mul_norm_sq_le T₂ v]
  exact abs_sub_le_iff.mpr ⟨by linarith [hhalf H₂ H₁, norm_sub_rev H₁ H₂],
    by linarith [hhalf H₁ H₂]⟩

end Nontrivial

/-- Finite-dimensional unit eigenvector attainment: for any symmetric operator `H : E →L[ℝ] E` on
a nontrivial finite-dimensional real inner product space, there exists a unit vector `v` with
`H v = (minRayleigh H) • v`. -/
theorem exists_unit_eigenvector_eq_minRayleigh [FiniteDimensional ℝ E] [Nontrivial E]
    {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric) :
    ∃ v : E, ‖v‖ = 1 ∧ H v = (minRayleigh H) • v := by
  have hcomp : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere 0 1
  have hne : (Metric.sphere (0 : E) 1).Nonempty := unit_sphere_nonempty
  obtain ⟨v, hv_sph, hv_min⟩ := hcomp.exists_isMinOn hne H.reApplyInnerSelf_continuous.continuousOn
  have hv_norm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv_sph
  have hSA : IsSelfAdjoint H := hH.toSelfAdjoint.prop
  have hextr : IsMinOn H.reApplyInnerSelf (Metric.sphere (0 : E) ‖v‖) v := by
    simpa [hv_norm] using hv_min
  have heig : H v = H.rayleighQuotient v • v :=
    hSA.eq_smul_self_of_isLocalExtrOn (Or.inl hextr.isLocalMinOn)
  have hray : H.rayleighQuotient v = minRayleigh H := by
    rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply, hv_norm,
      one_pow, div_one]
    refine le_antisymm (le_csInf (unit_sphere_nonempty.image _) ?_) (minRayleigh_le_inner H hv_norm)
    rintro _ ⟨w, hw, rfl⟩
    simpa [ContinuousLinearMap.reApplyInnerSelf_apply] using hv_min hw
  exact ⟨v, hv_norm, hray ▸ heig⟩

/-- Exact bridge equating `Optimization.minRayleigh (Matrix.toEuclideanCLM (𝕜 := ℝ) A)` with
`Matrix.minEigenvalue A` for every `d × d` real matrix `A`. -/
theorem minRayleigh_toEuclideanCLM {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    minRayleigh (Matrix.toEuclideanCLM (𝕜 := ℝ) A) = Matrix.minEigenvalue A := by
  rw [minRayleigh_def, Matrix.minEigenvalue_def]
  congr 1
  ext r
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
      have hsq := EuclideanSpace.real_norm_sq_eq v
      rw [mem_sphere_zero_iff_norm.mp hv, one_pow] at hsq
      simpa [dotProduct, pow_two] using hsq.symm
    refine ⟨⟨v.ofLp, hv_dot⟩, ?_⟩
    simp [EuclideanSpace.inner_eq_star_dotProduct]
  · rintro ⟨⟨v, hv⟩, rfl⟩
    refine ⟨WithLp.toLp 2 v, mem_sphere_zero_iff_norm.mpr ?_, ?_⟩
    · have hsq : ‖WithLp.toLp 2 v‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simpa [dotProduct, pow_two] using hv
      nlinarith [norm_nonneg (WithLp.toLp 2 v)]
    · simp [EuclideanSpace.inner_eq_star_dotProduct]

end MinRayleigh

end

end Optimization
