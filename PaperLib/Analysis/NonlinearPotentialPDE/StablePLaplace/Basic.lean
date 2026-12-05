/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Vector
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# DFSV Critical Exponents, Weak/Stable `p`-Laplace Solutions, and Radial Cutoffs

Foundational definitions and analytic tools for the Damascelli–Farina–Sciunzi–Valdinoci (2009)
Liouville theory of `C¹` sign-changing weak solutions of `-Δ_p u = c |u| ^ (lam - 1) * u`
(`p > 2`, `c > 0`) on `EuclideanSpace ℝ (Fin N)`:

## Main declarations

* `TauCeti.PDE.dfsvCriticalExponent`, `TauCeti.PDE.IsDFSVSubcritical`,
  `TauCeti.PDE.IsSobolevSubcriticalP`, `TauCeti.PDE.dfsvCriticalExponent_eq`,
  `TauCeti.PDE.dim_lt_of_isSobolevSubcriticalP`,
  `TauCeti.PDE.isDFSVSubcritical_of_isSobolevSubcriticalP`,
  `TauCeti.PDE.exists_dfsv_gamma_of_isDFSVSubcritical`.
* `TauCeti.PDE.IsWeakLaneEmdenPLaplaceSolOn`, `TauCeti.PDE.laneEmdenPLaplaceSecondVar`,
  `TauCeti.PDE.IsStableLaneEmdenPLaplaceOutsideOn`, `TauCeti.PDE.IsStableLaneEmdenPLaplaceOn`,
  `TauCeti.PDE.isWeakLaneEmdenPLaplaceSolOn_iff_testFunction`,
  `TauCeti.PDE.isStableLaneEmdenPLaplaceOutsideOn_of_tendstoUniformlyOn`.
* `TauCeti.PDE.continuous_abs_rpow_mul`, `TauCeti.PDE.hasDerivAt_abs_rpow_mul`,
  `TauCeti.PDE.abs_rpow_succ_hasDerivAt`, `TauCeti.PDE.dfsvRadialBump`,
  `TauCeti.PDE.dfsvRadialBump_rescaled_props`,
  `TauCeti.PDE.norm_gradient_dfsvRadialBump_rescaled_le`,
  `TauCeti.PDE.integral_norm_gradient_dfsvRadialBump_rescaled_le`,
  `TauCeti.PDE.eq_zero_of_isWeakLaneEmdenPLaplaceSolOn_fin_zero`,
  `TauCeti.PDE.eq_zero_of_ball_rpow_integral_eq_zero`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff Distributions Gradient InnerProductSpace

/-! ### 1. DFSV and Sobolev Critical Exponents -/

section CriticalExponent

/-- The DFSV critical exponent `Λ_c(N, p)` for `C¹` stable weak solutions of
`-Δ_p u = c |u| ^ (lam - 1) * u` on `ℝ^N` (`p > 2`). -/
def dfsvCriticalExponent (N : ℕ) (p : ℝ) : ℝ :=
  (((p - 1) * (N : ℝ) - p) ^ 2 + p ^ 2 * (p - 2) - p ^ 2 * (p - 1) * (N : ℝ) +
      2 * p ^ 2 * Real.sqrt ((p - 1) * ((N : ℝ) - 1))) /
    (((N : ℝ) - p) * ((p - 1) * (N : ℝ) - p * (p + 3)))

/-- Definitional unfolding of `dfsvCriticalExponent`. -/
theorem dfsvCriticalExponent_def (N : ℕ) (p : ℝ) : dfsvCriticalExponent N p =
    (((p - 1) * (N : ℝ) - p) ^ 2 + p ^ 2 * (p - 2) - p ^ 2 * (p - 1) * (N : ℝ) +
        2 * p ^ 2 * Real.sqrt ((p - 1) * ((N : ℝ) - 1))) /
      (((N : ℝ) - p) * ((p - 1) * (N : ℝ) - p * (p + 3))) := by rfl

/-- An exponent `lam` is **DFSV-subcritical** in dimension `N` for `p`. -/
def IsDFSVSubcritical (N : ℕ) (p lam : ℝ) : Prop :=
  p - 1 < lam ∧ (p * (p + 3) / (p - 1) < (N : ℝ) → lam < dfsvCriticalExponent N p)

/-- Definitional unfolding of `IsDFSVSubcritical`. -/
theorem isDFSVSubcritical_def (N : ℕ) (p lam : ℝ) : IsDFSVSubcritical N p lam =
    (p - 1 < lam ∧ (p * (p + 3) / (p - 1) < (N : ℝ) → lam < dfsvCriticalExponent N p)) := by rfl

/-- Characterization of `IsDFSVSubcritical`. -/
@[simp, grind =]
theorem isDFSVSubcritical_iff (N : ℕ) (p lam : ℝ) : IsDFSVSubcritical N p lam ↔
    p - 1 < lam ∧ (p * (p + 3) / (p - 1) < (N : ℝ) → lam < dfsvCriticalExponent N p) := by rfl

/-- An exponent `lam` is **Sobolev-subcritical** in dimension `N` for `p`. -/
def IsSobolevSubcriticalP (N : ℕ) (p lam : ℝ) : Prop :=
  p - 1 < lam ∧ (p < (N : ℝ) → lam < ((N : ℝ) * (p - 1) + p) / ((N : ℝ) - p))

/-- Definitional unfolding of `IsSobolevSubcriticalP`. -/
theorem isSobolevSubcriticalP_def (N : ℕ) (p lam : ℝ) : IsSobolevSubcriticalP N p lam =
    (p - 1 < lam ∧ (p < (N : ℝ) → lam < ((N : ℝ) * (p - 1) + p) / ((N : ℝ) - p))) := by rfl

/-- Characterization of `IsSobolevSubcriticalP`. -/
@[simp, grind =]
theorem isSobolevSubcriticalP_iff (N : ℕ) (p lam : ℝ) : IsSobolevSubcriticalP N p lam ↔
    p - 1 < lam ∧ (p < (N : ℝ) → lam < ((N : ℝ) * (p - 1) + p) / ((N : ℝ) - p)) := by rfl

/-- Simplified algebraic form of `dfsvCriticalExponent N p` for `2 < p` and
`p * (p + 3) / (p - 1) < N`. -/
theorem dfsvCriticalExponent_eq {N : ℕ} {p : ℝ} (hp : 2 < p)
    (hN : p * (p + 3) / (p - 1) < (N : ℝ)) :
    let t : ℝ := Real.sqrt ((p - 1) * ((N : ℝ) - 1))
    p + 1 < t ∧ dfsvCriticalExponent N p = (p - 1) * (1 + p ^ 2 / ((t + p - 1) * (t - p - 1))) := by
  intro t; have hp1 : 0 < p - 1 := by linarith
  have hpN_mul : p * (p + 3) < (p - 1) * (N : ℝ) := by linarith [(div_lt_iff₀ hp1).mp hN]
  have ht_sq : t ^ 2 = (p - 1) * ((N : ℝ) - 1) := Real.sq_sqrt (by nlinarith)
  have ht_gt : p + 1 < t := by nlinarith [Real.sqrt_nonneg ((p - 1) * ((N : ℝ) - 1))]
  have hN_mul : (p - 1) * (N : ℝ) = t ^ 2 + p - 1 := by linarith
  refine ⟨ht_gt, ?_⟩
  rw [dfsvCriticalExponent_def,
    show (((p - 1) * (N : ℝ) - p) ^ 2 + p ^ 2 * (p - 2) - p ^ 2 * (p - 1) * (N : ℝ) +
        2 * p ^ 2 * t) = (t - p + 1) * (t + p + 1) * ((t + p - 1) * (t - p - 1) + p ^ 2) by
      rw [show p ^ 2 * (p - 1) * (N : ℝ) = p ^ 2 * ((p - 1) * (N : ℝ)) by ring, hN_mul]; ring,
    show ((N : ℝ) - p) * ((p - 1) * (N : ℝ) - p * (p + 3)) =
        ((t - p + 1) * (t + p - 1) / (p - 1)) * ((t - p - 1) * (t + p + 1)) by
      rw [show (N : ℝ) - p = (t - p + 1) * (t + p - 1) / (p - 1) by
          rw [eq_div_iff hp1.ne']; nlinarith [hN_mul],
        show (p - 1) * (N : ℝ) - p * (p + 3) = (t - p - 1) * (t + p + 1) by nlinarith [hN_mul]]]
  field_simp [hp1.ne', (by linarith : t - p + 1 ≠ 0), (by linarith : t + p - 1 ≠ 0),
    (by linarith : t - p - 1 ≠ 0), (by linarith : t + p + 1 ≠ 0)]

/-- `IsSobolevSubcriticalP` implies `N < p * (lam + 1) / (lam + 1 - p)` whenever `2 < p`. -/
theorem dim_lt_of_isSobolevSubcriticalP {N : ℕ} {p lam : ℝ} (hp : 2 < p)
    (hsob : IsSobolevSubcriticalP N p lam) : (N : ℝ) < p * (lam + 1) / (lam + 1 - p) := by
  have hlam : p - 1 < lam := ((isSobolevSubcriticalP_iff N p lam).mp hsob).1
  have hden : 0 < lam + 1 - p := by linarith
  rw [lt_div_iff₀ hden]; rcases le_or_gt (N : ℝ) p with hNp | hpN
  · exact (mul_le_mul_of_nonneg_right hNp hden.le).trans_lt (by nlinarith)
  · linarith [(lt_div_iff₀ (sub_pos.mpr hpN)).mp
      (((isSobolevSubcriticalP_iff N p lam).mp hsob).2 hpN)]

/-- Every Sobolev-subcritical exponent (`2 < p`) is DFSV-subcritical. -/
theorem isDFSVSubcritical_of_isSobolevSubcriticalP {N : ℕ} {p lam : ℝ} (hp : 2 < p)
    (hsob : IsSobolevSubcriticalP N p lam) : IsDFSVSubcritical N p lam := by
  rw [isSobolevSubcriticalP_iff] at hsob; rw [isDFSVSubcritical_iff]
  refine ⟨hsob.1, fun hN ↦ ?_⟩; have hp1 : 0 < p - 1 := by linarith
  have hpN_mul : p * (p + 3) < (p - 1) * (N : ℝ) := by linarith [(div_lt_iff₀ hp1).mp hN]
  have hpN : p < (N : ℝ) := by nlinarith
  obtain ⟨_, hcrit_eq⟩ := dfsvCriticalExponent_eq hp hN
  set t : ℝ := Real.sqrt ((p - 1) * ((N : ℝ) - 1))
  have ht_sq : t ^ 2 = (p - 1) * ((N : ℝ) - 1) := Real.sq_sqrt (by nlinarith)
  have hsob_rw : ((N : ℝ) * (p - 1) + p) / ((N : ℝ) - p) =
      (p - 1) * (1 + p ^ 2 / (t ^ 2 - (p - 1) ^ 2)) := by
    rw [show (N : ℝ) * (p - 1) + p = t ^ 2 + 2 * p - 1 by linarith [ht_sq],
      show (N : ℝ) - p = (t ^ 2 - (p - 1) ^ 2) / (p - 1) by
        rw [eq_div_iff hp1.ne']; nlinarith [ht_sq]]
    field_simp [hp1.ne', (sub_pos.mpr hpN).ne', (by nlinarith [ht_sq] : t ^ 2 - (p - 1) ^ 2 ≠ 0)]
    ring
  rw [hcrit_eq]; refine (hsob.2 hpN).trans ?_; rw [hsob_rw]
  have hdiv_lt : p ^ 2 / (t ^ 2 - (p - 1) ^ 2) < p ^ 2 / ((t + p - 1) * (t - p - 1)) :=
    div_lt_div_of_pos_left (by positivity) (by nlinarith) (by nlinarith)
  nlinarith

/-- **DFSV exponent lemma**: whenever `2 < p` and `IsDFSVSubcritical N p lam`, there exists
`γ ≥ 1` with `((γ + 1) / 2) ^ 2 < (lam / (p - 1)) * γ` and
`N < p * (lam + γ) / (lam + 1 - p)`. -/
theorem exists_dfsv_gamma_of_isDFSVSubcritical {N : ℕ} {p lam : ℝ} (hp : 2 < p)
    (hsub : IsDFSVSubcritical N p lam) : ∃ γ : ℝ, 1 ≤ γ ∧
      ((γ + 1) / 2) ^ 2 < (lam / (p - 1)) * γ ∧ (N : ℝ) < p * (lam + γ) / (lam + 1 - p) := by
  rw [isDFSVSubcritical_iff] at hsub; have hp1 : 0 < p - 1 := by linarith
  have hlam : p - 1 < lam := hsub.1; have hden : 0 < lam + 1 - p := by linarith
  set q := lam / (p - 1); have hq : 1 < q := (one_lt_div hp1).mpr hlam
  have hq1 : 0 < q - 1 := sub_pos.mpr hq; set s := Real.sqrt (lam / (lam + 1 - p))
  have hs_sq : s ^ 2 = lam / (lam + 1 - p) := Real.sq_sqrt (div_nonneg (by linarith) hden.le)
  have hs_sq_q : s ^ 2 = q / (q - 1) := by
    rw [hs_sq]; dsimp [q]; field_simp [hp1.ne', hden.ne']; ring
  have hs_gt : 1 < s := by
    have h1 : (1 : ℝ) ^ 2 < s ^ 2 := by rw [one_pow, hs_sq, one_lt_div hden]; linarith
    nlinarith [Real.sqrt_nonneg (lam / (lam + 1 - p))]
  have hs2 : 1 < s ^ 2 := by nlinarith
  have hs1 : 0 < s - 1 := sub_pos.mpr hs_gt
  set γ_plus := (s + 1) / (s - 1); set γ_minus := (s - 1) / (s + 1)
  have hγp_gt : 1 < γ_plus := by dsimp [γ_plus]; rw [one_lt_div hs1]; linarith
  have hM_eq : p * (lam + γ_plus) / (lam + 1 - p) = p * (p * s ^ 2 + 2 * s + 1) / (p - 1) := by
    have h1 : s ^ 2 * (lam + 1 - p) = lam := by rw [hs_sq]; field_simp [hden.ne']
    have hne : s ^ 2 - 1 ≠ 0 := by linarith
    rw [show lam + 1 - p = (p - 1) / (s ^ 2 - 1) by rw [eq_div_iff hne]; linarith,
      show lam = (p - 1) * s ^ 2 / (s ^ 2 - 1) by rw [eq_div_iff hne]; linarith,
      show s ^ 2 - 1 = (s - 1) * (s + 1) by ring]
    dsimp [γ_plus]; field_simp [hp1.ne', hs1.ne', (by linarith : s + 1 ≠ 0)]; ring
  have hN_lt : (N : ℝ) < p * (lam + γ_plus) / (lam + 1 - p) := by
    rw [hM_eq]; rcases le_or_gt (N : ℝ) (p * (p + 3) / (p - 1)) with hNle | hNgt
    · exact hNle.trans_lt (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by nlinarith)
        (by linarith)) hp1)
    · have hpN_mul : p * (p + 3) < (p - 1) * (N : ℝ) := by linarith [(div_lt_iff₀ hp1).mp hNgt]
      obtain ⟨_, hcrit_eq⟩ := dfsvCriticalExponent_eq hp hNgt
      have hlam_lt := hsub.2 hNgt; rw [hcrit_eq] at hlam_lt
      set t := Real.sqrt ((p - 1) * ((N : ℝ) - 1))
      have ht_sq : t ^ 2 = (p - 1) * ((N : ℝ) - 1) := Real.sq_sqrt (by nlinarith)
      have hq_sub : q - 1 < p ^ 2 / ((t + p - 1) * (t - p - 1)) := by
        have hlt1 : q < 1 + p ^ 2 / ((t + p - 1) * (t - p - 1)) := by
          dsimp [q]; rw [div_lt_iff₀ hp1]; linarith
        linarith
      have hinv : (t + p - 1) * (t - p - 1) / p ^ 2 < 1 / (q - 1) := by
        rw [div_lt_div_iff₀ (by positivity) hq1]
        linarith [(lt_div_iff₀ (by nlinarith : 0 < (t + p - 1) * (t - p - 1))).mp hq_sub]
      have hs_t : ((t - 1) / p) ^ 2 < s ^ 2 := by
        rw [show s ^ 2 = 1 + 1 / (q - 1) by rw [hs_sq_q]; field_simp [hq1.ne']; ring,
          show ((t - 1) / p) ^ 2 = 1 + (t + p - 1) * (t - p - 1) / p ^ 2 by
            field_simp [(by linarith : p ≠ 0)]; ring]; linarith
      have ht_lt_ps : t < p * s + 1 := by
        have h1 : (t - 1) / p < s := by nlinarith
        rw [div_lt_iff₀ (by linarith)] at h1; linarith
      rw [lt_div_iff₀ hp1]; nlinarith [ht_sq]
  set lo := max 1 ((N : ℝ) * (lam + 1 - p) / p - lam)
  have hlo_lt : lo < γ_plus := max_lt hγp_gt (by
    have hmul := (lt_div_iff₀ hden).mp hN_lt
    rw [sub_lt_iff_lt_add, div_lt_iff₀ (by linarith : 0 < p)]; linarith)
  refine ⟨(lo + γ_plus) / 2,
    by linarith [le_max_left 1 ((N : ℝ) * (lam + 1 - p) / p - lam)], ?_, ?_⟩
  · have hprod : γ_minus * γ_plus = 1 := by
      dsimp [γ_minus, γ_plus]; field_simp [hs1.ne', (by linarith : s + 1 ≠ 0)]
    have hsum : γ_minus + γ_plus = 4 * q - 2 := by
      have hs2_q : s ^ 2 * (q - 1) = q := by rw [hs_sq_q]; field_simp [hq1.ne']
      have h4q : (4 * q - 2) * (s ^ 2 - 1) = 2 * (s ^ 2 + 1) := by linarith
      dsimp [γ_minus, γ_plus]; rw [div_add_div _ _ (by linarith) hs1.ne',
        show (s - 1) * (s - 1) + (s + 1) * (s + 1) = 2 * (s ^ 2 + 1) by ring, ← h4q,
        show (s + 1) * (s - 1) = s ^ 2 - 1 by ring, mul_div_cancel_right₀ _ (by linarith)]
    have hγm_lt1 : γ_minus < 1 := by dsimp [γ_minus]; rw [div_lt_one (by linarith)]; linarith
    have hlo1 : 1 ≤ lo := le_max_left _ _
    nlinarith [mul_neg_of_pos_of_neg (by linarith : 0 < (lo + γ_plus) / 2 - γ_minus)
      (by linarith : (lo + γ_plus) / 2 - γ_plus < 0)]
  · rw [lt_div_iff₀ hden]
    have hmul := (div_le_iff₀ (by linarith : 0 < p)).mp
      (by linarith [le_max_right 1 ((N : ℝ) * (lam + 1 - p) / p - lam)] :
        (N : ℝ) * (lam + 1 - p) / p ≤ lam + lo)
    nlinarith

end CriticalExponent

/-! ### 2. Weak Solutions, Second Variation, Stability, and `C¹_loc` Limit Stability -/

section WeakAndStable

section Defs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasureSpace E]

/-- `C¹` weak solution of `-Δ_p u = c |u| ^ (lam - 1) * u` on `Ω`. -/
def IsWeakLaneEmdenPLaplaceSolOn (p lam c : ℝ) (Ω : Set E) (u : E → ℝ) : Prop :=
  ContDiffOn ℝ 1 u Ω ∧ ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x in Ω, ⟪pLaplaceVec p (∇ u x), ∇ φ x⟫_ℝ = ∫ x in Ω, (c * |u x| ^ (lam - 1) * u x) * φ x

/-- Definitional unfolding of `IsWeakLaneEmdenPLaplaceSolOn`. -/
theorem isWeakLaneEmdenPLaplaceSolOn_def (p lam c : ℝ) (Ω : Set E) (u : E → ℝ) :
    IsWeakLaneEmdenPLaplaceSolOn p lam c Ω u =
      (ContDiffOn ℝ 1 u Ω ∧ ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        ∫ x in Ω, ⟪pLaplaceVec p (∇ u x), ∇ φ x⟫_ℝ =
          ∫ x in Ω, (c * |u x| ^ (lam - 1) * u x) * φ x) := by rfl

/-- Characterization of `IsWeakLaneEmdenPLaplaceSolOn`. -/
@[simp, grind =] theorem isWeakLaneEmdenPLaplaceSolOn_iff (p lam c : ℝ) (Ω : Set E) (u : E → ℝ) :
    IsWeakLaneEmdenPLaplaceSolOn p lam c Ω u ↔
      ContDiffOn ℝ 1 u Ω ∧ ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        ∫ x in Ω, ⟪pLaplaceVec p (∇ u x), ∇ φ x⟫_ℝ =
          ∫ x in Ω, (c * |u x| ^ (lam - 1) * u x) * φ x := by rfl

/-- Second variation quadratic form `L_u(φ, φ)` of `-Δ_p u = c |u| ^ (lam - 1) * u` on `Ω`. -/
def laneEmdenPLaplaceSecondVar (p lam c : ℝ) (Ω : Set E) (u φ : E → ℝ) : ℝ :=
  ∫ x in Ω, (‖∇ u x‖ ^ (p - 2) * ‖∇ φ x‖ ^ 2 +
    (p - 2) * ‖∇ u x‖ ^ (p - 4) * (⟪∇ u x, ∇ φ x⟫_ℝ) ^ 2 - c * lam * |u x| ^ (lam - 1) * φ x ^ 2)

/-- Definitional unfolding of `laneEmdenPLaplaceSecondVar`. -/
theorem laneEmdenPLaplaceSecondVar_def (p lam c : ℝ) (Ω : Set E) (u φ : E → ℝ) :
    laneEmdenPLaplaceSecondVar p lam c Ω u φ = ∫ x in Ω, (‖∇ u x‖ ^ (p - 2) * ‖∇ φ x‖ ^ 2 +
      (p - 2) * ‖∇ u x‖ ^ (p - 4) * (⟪∇ u x, ∇ φ x⟫_ℝ) ^ 2 -
      c * lam * |u x| ^ (lam - 1) * φ x ^ 2) := by rfl

/-- The second variation vanishes at `φ = 0`. -/
@[simp, grind =]
theorem laneEmdenPLaplaceSecondVar_zero_right (p lam c : ℝ) (Ω : Set E) (u : E → ℝ) :
    laneEmdenPLaplaceSecondVar p lam c Ω u 0 = 0 := by simp [laneEmdenPLaplaceSecondVar]

/-- The second variation is even in `φ`. -/
@[simp, grind =] theorem laneEmdenPLaplaceSecondVar_neg_right (p lam c : ℝ) (Ω : Set E)
    (u φ : E → ℝ) :
    laneEmdenPLaplaceSecondVar p lam c Ω u (-φ) = laneEmdenPLaplaceSecondVar p lam c Ω u φ := by
  rw [laneEmdenPLaplaceSecondVar_def, laneEmdenPLaplaceSecondVar_def]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    simp only [Pi.neg_apply, TauCeti.gradient_neg, norm_neg, inner_neg_right, neg_sq])

/-- `C¹` weak solution on `Ω` that is **stable outside `K`**. -/
def IsStableLaneEmdenPLaplaceOutsideOn (p lam c : ℝ) (Ω K : Set E) (u : E → ℝ) : Prop :=
  IsWeakLaneEmdenPLaplaceSolOn p lam c Ω u ∧
    ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω \ K →
      0 ≤ laneEmdenPLaplaceSecondVar p lam c Ω u φ

/-- Definitional unfolding of `IsStableLaneEmdenPLaplaceOutsideOn`. -/
theorem isStableLaneEmdenPLaplaceOutsideOn_def (p lam c : ℝ) (Ω K : Set E) (u : E → ℝ) :
    IsStableLaneEmdenPLaplaceOutsideOn p lam c Ω K u =
      (IsWeakLaneEmdenPLaplaceSolOn p lam c Ω u ∧ ∀ φ : E → ℝ, ContDiff ℝ 1 φ →
        HasCompactSupport φ → tsupport φ ⊆ Ω \ K →
        0 ≤ laneEmdenPLaplaceSecondVar p lam c Ω u φ) := by rfl

/-- Characterization of `IsStableLaneEmdenPLaplaceOutsideOn`. -/
@[simp, grind =]
theorem isStableLaneEmdenPLaplaceOutsideOn_iff (p lam c : ℝ) (Ω K : Set E) (u : E → ℝ) :
    IsStableLaneEmdenPLaplaceOutsideOn p lam c Ω K u ↔
      IsWeakLaneEmdenPLaplaceSolOn p lam c Ω u ∧ ∀ φ : E → ℝ, ContDiff ℝ 1 φ →
        HasCompactSupport φ → tsupport φ ⊆ Ω \ K →
        0 ≤ laneEmdenPLaplaceSecondVar p lam c Ω u φ := by rfl

/-- **Stable `C¹` weak solution** on `Ω` (stable outside `∅`). -/
def IsStableLaneEmdenPLaplaceOn (p lam c : ℝ) (Ω : Set E) (u : E → ℝ) : Prop :=
  IsStableLaneEmdenPLaplaceOutsideOn p lam c Ω ∅ u

/-- Definitional unfolding of `IsStableLaneEmdenPLaplaceOn`. -/
theorem isStableLaneEmdenPLaplaceOn_def (p lam c : ℝ) (Ω : Set E) (u : E → ℝ) :
    IsStableLaneEmdenPLaplaceOn p lam c Ω u =
      IsStableLaneEmdenPLaplaceOutsideOn p lam c Ω ∅ u := by rfl

/-- Characterization of `IsStableLaneEmdenPLaplaceOn`. -/
@[simp, grind =]
theorem isStableLaneEmdenPLaplaceOn_iff (p lam c : ℝ) (Ω : Set E) (u : E → ℝ) :
    IsStableLaneEmdenPLaplaceOn p lam c Ω u ↔
      IsWeakLaneEmdenPLaplaceSolOn p lam c Ω u ∧ ∀ φ : E → ℝ, ContDiff ℝ 1 φ →
        HasCompactSupport φ → tsupport φ ⊆ Ω →
        0 ≤ laneEmdenPLaplaceSecondVar p lam c Ω u φ := by
  simp only [isStableLaneEmdenPLaplaceOn_def, isStableLaneEmdenPLaplaceOutsideOn_iff, sdiff_empty]

end Defs

section EquivalenceAndLimit

private lemma contOn_abs_rpow {E : Type*} [TopologicalSpace E] {Ω : Set E} {u : E → ℝ} {α : ℝ}
    (hα : 0 ≤ α) (hu : ContinuousOn u Ω) : ContinuousOn (fun x ↦ |u x| ^ α) Ω :=
  (continuous_abs.rpow_const fun _ ↦ Or.inr hα).comp_continuousOn hu

private lemma contOn_norm_rpow {E F : Type*} [TopologicalSpace E] [NormedAddCommGroup F]
    {Ω : Set E} {g : E → F} {α : ℝ} (hα : 0 ≤ α) (hg : ContinuousOn g Ω) :
    ContinuousOn (fun x ↦ ‖g x‖ ^ α) Ω := hg.norm.rpow_const fun _ _ ↦ Or.inr hα

/-- Continuity of `t ↦ |t| ^ (α - 1) * t` for `0 < α`. -/
lemma continuous_abs_rpow_mul {α : ℝ} (hα : 0 < α) :
    Continuous (fun t : ℝ ↦ |t| ^ (α - 1) * t) := by
  rw [continuous_iff_continuousAt]; intro t; rcases eq_or_ne t 0 with rfl | ht
  · rw [ContinuousAt, abs_zero, mul_zero]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun s ↦ ?_) (by simpa [Real.zero_rpow hα.ne'] using
        ((continuousAt_id.abs.rpow_const (Or.inr hα.le) :
          ContinuousAt (fun s : ℝ ↦ |s| ^ α) 0).tendsto)))
    rw [Real.norm_eq_abs, abs_mul]; rcases eq_or_ne s 0 with rfl | hs
    · simp [Real.zero_rpow hα.ne']
    · rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_add_one (abs_pos.mpr hs).ne', sub_add_cancel]
  · exact (continuousAt_id.abs.rpow_const (Or.inl (abs_ne_zero.mpr ht))).mul continuousAt_id

private lemma contOn_grad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ} (hu : ContDiffOn ℝ 1 u Ω) :
    ContinuousOn (∇ u) Ω := fun _ hx ↦
  ((hu.contDiffAt (hΩ.mem_nhds hx)).gradient_right (m := 0) le_rfl).continuousAt.continuousWithinAt

/-- Domination of `‖ξ‖ ^ (p - 4) * ⟪ξ, η⟫_ℝ ^ 2` by `‖ξ‖ ^ (p - 2) * ‖η‖ ^ 2` for `2 < p`. -/
lemma norm_rpow_mul_inner_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : ℝ} (hp : 2 < p) (ξ η : E) :
    ‖ξ‖ ^ (p - 4) * ⟪ξ, η⟫_ℝ ^ 2 ≤ ‖ξ‖ ^ (p - 2) * ‖η‖ ^ 2 := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [Real.zero_rpow (sub_pos.mpr hp).ne']
  · have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hcs : ⟪ξ, η⟫_ℝ ^ 2 ≤ ‖ξ‖ ^ 2 * ‖η‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm ξ η) 2
      rwa [sq_abs, mul_pow] at h1
    exact (mul_le_mul_of_nonneg_left hcs (Real.rpow_nonneg hpos.le _)).trans_eq
      (by rw [← Real.rpow_two ‖ξ‖, ← mul_assoc, ← Real.rpow_add hpos]; congr 2; ring)

/-- Continuity of `(ξ, η) ↦ ‖ξ‖ ^ (p - 4) * ⟪ξ, η⟫_ℝ ^ 2` across `ξ = 0` for `2 < p`. -/
lemma continuous_rpow_mul_inner_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : ℝ} (hp : 2 < p) :
    Continuous (fun q : E × E ↦ ‖q.1‖ ^ (p - 4) * ⟪q.1, q.2⟫_ℝ ^ 2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨ξ, η⟩; rcases eq_or_ne ξ 0 with rfl | hξ0
  · rw [ContinuousAt, inner_zero_left, zero_pow two_ne_zero, mul_zero]
    have h0 : Tendsto (fun q : E × E ↦ ‖q.1‖ ^ (p - 2)) (𝓝 (0, η)) (𝓝 0) := by
      simpa [Real.zero_rpow (sub_pos.mpr hp).ne'] using ((continuousAt_fst.norm.rpow_const
        (Or.inr (sub_pos.mpr hp).le) :
          ContinuousAt (fun q : E × E ↦ ‖q.1‖ ^ (p - 2)) (0, η)).tendsto)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h0.mul (continuousAt_snd.norm.pow 2).tendsto)
      (fun q ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))
      (fun q ↦ norm_rpow_mul_inner_sq_le hp q.1 q.2)
  · exact (continuousAt_fst.norm.rpow_const (Or.inl (norm_ne_zero_iff.mpr hξ0))).mul
      ((continuous_inner.continuousAt (x := (ξ, η))).pow 2)

private lemma intOn_cs {E : Type*} [NormedAddCommGroup E] [MeasureSpace E] [BorelSpace E]
    [IsFiniteMeasureOnCompacts (volume : Measure E)] {Ω L : Set E} (hΩ : IsOpen Ω)
    (hL : IsCompact L) (hLΩ : L ⊆ Ω) {g : E → ℝ} (hg : ContinuousOn g Ω)
    (hzero : ∀ x ∉ L, g x = 0) : IntegrableOn g Ω volume := by
  obtain ⟨M₀, hM₀⟩ := hL.exists_bound_of_continuousOn (hg.mono hLΩ)
  refine ((integrable_indicator_iff hL.measurableSet).mpr
    (integrableOn_const hL.measure_lt_top.ne :
      IntegrableOn (fun _ ↦ max M₀ 0) L volume)).integrableOn.mono'
    (hg.aestronglyMeasurable hΩ.measurableSet) ((ae_restrict_iff' hΩ.measurableSet).mpr
      (ae_of_all _ fun x _ ↦ by
        by_cases hx : x ∈ L
        · rw [indicator_of_mem hx]; exact (hM₀ x hx).trans (le_max_left _ _)
        · rw [indicator_of_notMem hx, hzero x hx, norm_zero]))

private lemma tendsto_dct_ball_supp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [IsFiniteMeasureOnCompacts (volume : Measure E)] {R B : ℝ} {r : ℕ → ℝ}
    (hcb : ∀ᶠ k in atTop, closedBall (0 : E) R ⊆ ball 0 (r k)) {F : ℕ → E → ℝ} {F₀ : E → ℝ}
    (hcont : ∀ᶠ k in atTop, ContinuousOn (F k) (ball 0 (r k)))
    (hbd : ∀ᶠ k in atTop, ∀ x ∈ closedBall (0 : E) R, |F k x| ≤ B)
    (hzero : ∀ k, ∀ x ∉ closedBall (0 : E) R, F k x = 0)
    (hlim : ∀ x ∈ closedBall (0 : E) R, Tendsto (fun k ↦ F k x) atTop (𝓝 (F₀ x)))
    (hlim0 : ∀ x ∉ closedBall (0 : E) R, F₀ x = 0) :
    Tendsto (fun k ↦ ∫ x, F k x) atTop (𝓝 (∫ x, F₀ x)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    ((closedBall (0 : E) R).indicator fun _ ↦ B) ?_ ?_ ((integrable_indicator_iff
      measurableSet_closedBall).mpr (integrableOn_const measure_closedBall_lt_top.ne))
    (ae_of_all _ fun x ↦ by
      by_cases hx : x ∈ closedBall (0 : E) R
      · exact hlim x hx
      · simp [hzero _ x hx, hlim0 x hx])
  · filter_upwards [hcb, hcont] with k hsub hc
    have hind : (ball (0 : E) (r k)).indicator (F k) = F k := funext fun x ↦ by
      by_cases hx : x ∈ ball (0 : E) (r k)
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, (hzero k x fun h ↦ hx (hsub h)).symm]
    exact (hind ▸ ((integrable_indicator_iff measurableSet_ball).mpr
      (intOn_cs isOpen_ball (isCompact_closedBall 0 R) hsub hc (hzero k)))).aestronglyMeasurable
  · exact hbd.mono fun k hk ↦ ae_of_all _ fun x ↦ by
      by_cases hx : x ∈ closedBall (0 : E) R
      · rw [indicator_of_mem hx, Real.norm_eq_abs]; exact hk x hx
      · rw [indicator_of_notMem hx, hzero k x hx, norm_zero]

/-- Equivalence between `C_c^1(Ω)` weak solvability and testing against `𝓓(⟨Ω, hΩ⟩, ℝ)`. -/
theorem isWeakLaneEmdenPLaplaceSolOn_iff_testFunction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [IsFiniteMeasureOnCompacts (volume : Measure E)]
    {p lam c : ℝ} (hp : 1 < p) (hlam : 0 < lam) {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ} :
    IsWeakLaneEmdenPLaplaceSolOn p lam c Ω u ↔
      ContDiffOn ℝ 1 u Ω ∧ ∀ φ : 𝓓(⟨Ω, hΩ⟩, ℝ),
        ∫ x in Ω, ⟪pLaplaceVec p (∇ u x), ∇ (φ : E → ℝ) x⟫_ℝ =
          ∫ x in Ω, (c * |u x| ^ (lam - 1) * u x) * φ x := by
  rw [isWeakLaneEmdenPLaplaceSolOn_iff]
  refine ⟨fun ⟨hu, hw⟩ ↦ ⟨hu, fun φ ↦ hw φ (φ.contDiff.of_le (by simp))
    φ.hasCompactSupport φ.tsupport_subset⟩, fun ⟨hu, htest⟩ ↦ ⟨hu, fun φ hφ hφc hφs ↦ ?_⟩⟩
  set K := tsupport φ; have hK : IsCompact K := hφc.isCompact
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open hΩ hφs
  set L : Set E := cthickening δ K; have hL : IsCompact L := hK.cthickening
  have hKL : K ⊆ L := self_subset_cthickening K
  have hJp := (continuous_pLaplaceVec hp).comp_continuousOn (contOn_grad hΩ hu)
  have hrhs : ContinuousOn (fun x ↦ c * |u x| ^ (lam - 1) * u x) Ω :=
    ((continuous_const.mul (continuous_abs_rpow_mul hlam)).comp_continuousOn
      hu.continuousOn).congr fun _ _ ↦ by dsimp; ring
  obtain ⟨M₁, hM₁⟩ := hL.exists_bound_of_continuousOn (hJp.mono hδΩ)
  obtain ⟨M₂, hM₂⟩ := hL.exists_bound_of_continuousOn (hrhs.mono hδΩ)
  let app : ℕ → 𝓓(⟨Ω, hΩ⟩, ℝ) := fun k ↦
    (hφ.exists_testFunction_dist_le_and_dist_fderiv_le (Ω := ⟨Ω, hΩ⟩) hK Subset.rfl hδ hδΩ
      (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))).choose
  have happ : ∀ k : ℕ, tsupport (app k : E → ℝ) ⊆ L ∧ ∀ x,
      dist (app k x) (φ x) ≤ 1 / ((k : ℝ) + 1) ∧
      dist (fderiv ℝ (app k : E → ℝ) x) (fderiv ℝ φ x) ≤ 1 / ((k : ℝ) + 1) := fun k ↦
    (hφ.exists_testFunction_dist_le_and_dist_fderiv_le (Ω := ⟨Ω, hΩ⟩) hK Subset.rfl hδ hδΩ
      (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))).choose_spec
  have h_tend : ∀ {F : ℕ → E → ℝ} {F₀ : E → ℝ} (C : ℝ), (∀ k, IntegrableOn (F k) Ω volume) →
      IntegrableOn F₀ Ω volume → (∀ k, ∀ x ∉ L, F k x = 0) → (∀ x ∉ L, F₀ x = 0) →
      (∀ k, ∀ x ∈ L, |F k x - F₀ x| ≤ C * (1 / ((k : ℝ) + 1))) →
      Tendsto (fun k ↦ ∫ x in Ω, F k x) atTop (𝓝 (∫ x in Ω, F₀ x)) :=
    fun {F F₀} C hF hF₀ hz hz₀ hbd ↦ by
    have h0 : Tendsto (fun k : ℕ ↦ C * volume.real L * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) _ _)
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) h0)
    rw [← integral_sub (hF k) hF₀, setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
        simp [hz k x fun h ↦ hx (hδΩ h), hz₀ x fun h ↦ hx (hδΩ h)]),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := L) fun x hx ↦ by
        simp [hz k x hx, hz₀ x hx]]
    exact (norm_setIntegral_le_of_norm_le_const hL.measure_lt_top (C := C * (1 / ((k : ℝ) + 1)))
      fun x hxL ↦ by simpa [Real.norm_eq_abs] using hbd k x hxL).trans_eq (by ring)
  have hlhs_tend := h_tend (max M₁ 0)
    (fun k ↦ intOn_cs hΩ hL hδΩ (hJp.inner ((app k).contDiff.continuous_gradient
      (by simp)).continuousOn) fun x hx ↦ by
        rw [TauCeti.gradient_of_notMem_tsupport fun h ↦ hx ((happ k).1 h), inner_zero_right])
    (intOn_cs hΩ hL hδΩ (hJp.inner (hφ.continuous_gradient one_ne_zero).continuousOn)
      fun x hx ↦ by rw [TauCeti.gradient_of_notMem_tsupport fun h ↦ hx (hKL h), inner_zero_right])
    (fun k x hx ↦ by
      rw [TauCeti.gradient_of_notMem_tsupport fun h ↦ hx ((happ k).1 h), inner_zero_right])
    (fun x hx ↦ by rw [TauCeti.gradient_of_notMem_tsupport fun h ↦ hx (hKL h), inner_zero_right])
    fun k x hxL ↦ by
      rw [← inner_sub_right]
      have hd : ‖∇ (app k : E → ℝ) x - ∇ φ x‖ ≤ 1 / ((k : ℝ) + 1) := by
        rw [TauCeti.norm_gradient_sub_gradient_eq_norm_fderiv_sub, ← dist_eq_norm]
        exact ((happ k).2 x).2
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul ((hM₁ x hxL).trans (le_max_left _ _))
        hd (norm_nonneg _) (le_max_right _ _))
  have hrhs_tend := h_tend (F := fun k x ↦ (c * |u x| ^ (lam - 1) * u x) * app k x)
    (F₀ := fun x ↦ (c * |u x| ^ (lam - 1) * u x) * φ x) (max M₂ 0)
    (fun k ↦ intOn_cs hΩ hL hδΩ ((hrhs.mul (app k).continuous.continuousOn).congr fun _ _ ↦ rfl)
      fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx ((happ k).1 h), mul_zero])
    (intOn_cs hΩ hL hδΩ ((hrhs.mul hφ.continuous.continuousOn).congr fun _ _ ↦ rfl)
      fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hKL h), mul_zero])
    (fun k x hx ↦ by rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx ((happ k).1 h), mul_zero])
    (fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hKL h), mul_zero])
    fun k x hxL ↦ by
      rw [← mul_sub, abs_mul]; exact mul_le_mul ((hM₂ x hxL).trans (le_max_left _ _))
        (by simpa [Real.dist_eq] using ((happ k).2 x).1) (abs_nonneg _) (le_max_right _ _)
  exact tendsto_nhds_unique (hlhs_tend.congr fun k ↦ htest (app k)) hrhs_tend

private lemma contDiffOn_univ_of_tendstoUniformlyOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E]
    {p lam c : ℝ} {K : Set E} {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {uSeq : ℕ → E → ℝ} {u : E → ℝ} {g : E → E}
    (hsol : ∀ᶠ k in atTop, IsStableLaneEmdenPLaplaceOutsideOn p lam c (ball 0 (r k)) K (uSeq k))
    (hu_unif : ∀ R : ℝ, TendstoUniformlyOn uSeq u atTop (closedBall 0 R))
    (hg_unif : ∀ R : ℝ, TendstoUniformlyOn (fun k ↦ ∇ (uSeq k)) g atTop (closedBall 0 R)) :
    ContDiffOn ℝ 1 u univ ∧ ∇ u = g ∧ Continuous g := by
  have hgrad_u : ∀ x : E, HasFDerivAt u ((InnerProductSpace.toDual ℝ E) (g x)) x := fun x ↦ by
    set R : ℝ := ‖x‖ + 1
    have hball_mem : ball (0 : E) R ∈ 𝓝 x :=
      isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; linarith [norm_nonneg x])
    have hfd_filt : ∀ᶠ q : ℕ × E in atTop ×ˢ 𝓝 x,
        HasFDerivAt (uSeq q.1) ((InnerProductSpace.toDual ℝ E) (∇ (uSeq q.1) q.2)) q.2 :=
      eventually_prod_iff.mpr ⟨_, hsol.and (hr.eventually_gt_atTop R), (· ∈ ball (0 : E) R),
        hball_mem, fun {k} ⟨hk_sol, hk_R⟩ {y} hy ↦ by
          rw [← hasGradientAt_iff_hasFDerivAt]
          exact ((((isStableLaneEmdenPLaplaceOutsideOn_iff _ _ _ _ _ _).mp hk_sol).1.1.contDiffAt
            (isOpen_ball.mem_nhds (ball_subset_ball hk_R.le hy))).differentiableAt
              one_ne_zero).hasGradientAt⟩
    exact hasFDerivAt_of_tendstoUniformlyOnFilter
      ((((InnerProductSpace.toDual ℝ E).isometry.uniformContinuous.comp_tendstoUniformlyOn
        (hg_unif R)).mono ball_subset_closedBall).tendstoUniformlyOnFilter.mono_right
        (le_principal_iff.mpr hball_mem)) hfd_filt
      (Filter.eventually_of_mem hball_mem fun y hy ↦
        (hu_unif R).tendsto_at (ball_subset_closedBall hy))
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun x ↦ by
    set R : ℝ := ‖x‖ + 1
    have hk_cont : ∀ᶠ k in atTop, ContinuousOn (fun y ↦ ∇ (uSeq k) y) (ball (0 : E) R) :=
      (hsol.and (hr.eventually_gt_atTop R)).mono fun k ⟨hk_sol, hk_R⟩ ↦ (contOn_grad isOpen_ball
        ((isStableLaneEmdenPLaplaceOutsideOn_iff _ _ _ _ _ _).mp hk_sol).1.1).mono
        (ball_subset_ball hk_R.le)
    exact (((hg_unif R).mono ball_subset_closedBall).continuousOn hk_cont.frequently).continuousAt
      (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; linarith [norm_nonneg x]))
  refine ⟨?_, funext fun x ↦ ?_, hg_cont⟩
  · rw [contDiffOn_univ, contDiff_one_iff_hasFDerivAt]
    exact ⟨fun x ↦ (InnerProductSpace.toDual ℝ E) (g x),
      (InnerProductSpace.toDual ℝ E).continuous.comp hg_cont, hgrad_u⟩
  · rw [gradient, (hgrad_u x).fderiv, LinearIsometryEquiv.symm_apply_apply]

/-- **`C¹_loc` limit stability**: if `uSeq k` are weak solutions on `ball 0 (r k)` (`r k → ∞`)
that are eventually stable outside `K`, and `uSeq k → u` in `C¹_loc`, then `u` is an entire
weak solution stable outside `K`. -/
theorem isStableLaneEmdenPLaplaceOutsideOn_of_tendstoUniformlyOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [IsFiniteMeasureOnCompacts (volume : Measure E)]
    {p lam c : ℝ} (hp : 2 < p) (hlam : 1 ≤ lam) {K : Set E}
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {uSeq : ℕ → E → ℝ} {u : E → ℝ} {g : E → E}
    (hsol : ∀ᶠ k in atTop, IsStableLaneEmdenPLaplaceOutsideOn p lam c (ball 0 (r k)) K (uSeq k))
    (hu_unif : ∀ R : ℝ, TendstoUniformlyOn uSeq u atTop (closedBall 0 R))
    (hg_unif : ∀ R : ℝ, TendstoUniformlyOn (fun k ↦ ∇ (uSeq k)) g atTop (closedBall 0 R)) :
    IsStableLaneEmdenPLaplaceOutsideOn p lam c univ K u := by
  have hp1 : 1 < p := one_lt_two.trans hp; have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
  obtain ⟨hu_cd1, hgrad_eq, hg_cont⟩ :=
    contDiffOn_univ_of_tendstoUniformlyOn hr hsol hu_unif hg_unif
  have hu_cont : Continuous u := continuousOn_univ.mp hu_cd1.continuousOn
  have hbounds : ∀ {φ : E → ℝ}, HasCompactSupport φ → ∃ R Mu Mg : ℝ, 0 ≤ Mu ∧ 0 ≤ Mg ∧
      tsupport φ ⊆ closedBall 0 R ∧ (∀ᶠ k in atTop, closedBall (0 : E) R ⊆ ball (0 : E) (r k)) ∧
      (∀ᶠ k in atTop, ∀ x ∈ closedBall (0 : E) R, |uSeq k x| ≤ Mu + 1) ∧
      (∀ᶠ k in atTop, ∀ x ∈ closedBall (0 : E) R, ‖∇ (uSeq k) x‖ ≤ Mg + 1) := by
    intro φ hφc; obtain ⟨R₀, hR₀⟩ := hφc.isCompact.isBounded.subset_closedBall (0 : E)
    set R := max R₀ 1
    obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
      hu_cont.continuousOn
    obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
      hg_cont.continuousOn
    refine ⟨R, max M₁ 0, max M₂ 0, le_max_right _ _, le_max_right _ _,
      hR₀.trans (closedBall_subset_closedBall (le_max_left _ _)),
      (hr.eventually_ge_atTop (R + 1)).mono fun k hk ↦ closedBall_subset_ball (by linarith),
      (Metric.tendstoUniformlyOn_iff.mp (hu_unif R) 1 zero_lt_one).mono fun k hk x hx ↦ ?_,
      (Metric.tendstoUniformlyOn_iff.mp (hg_unif R) 1 zero_lt_one).mono fun k hk x hx ↦ ?_⟩
    · have h1 : |u x - uSeq k x| < 1 := by simpa [Real.dist_eq] using hk x hx
      have hMu : |u x| ≤ max M₁ 0 := by simpa using (hM₁ x hx).trans (le_max_left M₁ 0)
      linarith [abs_sub_abs_le_abs_sub (uSeq k x) (u x), abs_sub_comm (u x) (uSeq k x)]
    · have h1 : ‖g x - ∇ (uSeq k) x‖ < 1 := by simpa [dist_eq_norm] using hk x hx
      have htri : ‖∇ (uSeq k) x‖ ≤ ‖g x‖ + ‖g x - ∇ (uSeq k) x‖ := by
        simpa [sub_eq_add_neg] using norm_sub_le (g x) (g x - ∇ (uSeq k) x)
      linarith [(hM₂ x hx).trans (le_max_left M₂ 0)]
  refine (isStableLaneEmdenPLaplaceOutsideOn_iff _ _ _ _ _ _).mpr ⟨⟨hu_cd1, ?_⟩, ?_⟩
  · intro φ hφ hφc _; obtain ⟨R, Mu, Mg, _, _, hsupp_R, hcb_sub, hk_u_bd, hk_g_bd⟩ := hbounds hφc
    obtain ⟨Mφ, _, hMφ, hMgφ⟩ := hφ.exists_abs_le_and_norm_gradient_le hφc
    have hlhs := tendsto_dct_ball_supp hcb_sub (B := (Mg + 1) ^ (p - 1) * Mφ)
      (F := fun k x ↦ ⟪pLaplaceVec p (∇ (uSeq k) x), ∇ φ x⟫_ℝ)
      (F₀ := fun x ↦ ⟪pLaplaceVec p (∇ u x), ∇ φ x⟫_ℝ)
      (hsol.mono fun k hk ↦ ((continuous_pLaplaceVec hp1).comp_continuousOn (contOn_grad isOpen_ball
        ((isStableLaneEmdenPLaplaceOutsideOn_iff _ _ _ _ _ _).mp hk).1.1)).inner
        (hφ.continuous_gradient one_ne_zero).continuousOn)
      (hk_g_bd.mono fun k hkg x hx ↦ (abs_inner_pLaplaceVec_le hp1 _ _).trans (mul_le_mul
        (Real.rpow_le_rpow (norm_nonneg _) (hkg x hx) (by linarith)) (hMgφ x) (norm_nonneg _)
        (Real.rpow_nonneg (by linarith) _)))
      (fun k x hx ↦ by
        rw [TauCeti.gradient_of_notMem_tsupport fun h ↦ hx (hsupp_R h), inner_zero_right])
      (fun x hx ↦ ((continuous_pLaplaceVec hp1).continuousAt.tendsto.comp
        (by rw [hgrad_eq]; exact (hg_unif R).tendsto_at hx)).inner tendsto_const_nhds)
      fun x hx ↦ by
        rw [TauCeti.gradient_of_notMem_tsupport fun h ↦ hx (hsupp_R h), inner_zero_right]
    have hrhs := tendsto_dct_ball_supp hcb_sub (B := |c| * (Mu + 1) ^ lam * Mφ)
      (F := fun k x ↦ (c * |uSeq k x| ^ (lam - 1) * uSeq k x) * φ x)
      (F₀ := fun x ↦ (c * |u x| ^ (lam - 1) * u x) * φ x)
      (hsol.mono fun k hk ↦ (((continuousOn_const (c := c)).mul ((continuous_abs_rpow_mul
        hlam_pos).comp_continuousOn ((isStableLaneEmdenPLaplaceOutsideOn_iff _ _ _ _ _ _).mp
          hk).1.1.continuousOn)).mul hφ.continuous.continuousOn).congr fun _ _ ↦ by
            dsimp only [Pi.mul_apply, Function.comp_apply]; ring)
      (hk_u_bd.mono fun k hku x hx ↦ by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          mul_assoc |c|]
        have hpow : |uSeq k x| ^ (lam - 1) * |uSeq k x| = |uSeq k x| ^ lam := by
          rcases eq_or_ne (uSeq k x) 0 with h0 | h0
          · simp [h0, Real.zero_rpow hlam_pos.ne']
          · rw [← Real.rpow_add_one (abs_pos.mpr h0).ne', sub_add_cancel]
        rw [hpow]; exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _)
          (hku x hx) hlam_pos.le) (abs_nonneg _)) (hMφ x) (abs_nonneg _)
          (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith) _)))
      (fun k x hx ↦ by rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp_R h), mul_zero])
      (fun x hx ↦ by
        have h1 : Tendsto (fun k ↦ c * (|uSeq k x| ^ (lam - 1) * uSeq k x)) atTop
            (𝓝 (c * (|u x| ^ (lam - 1) * u x))) := ((continuous_abs_rpow_mul
          hlam_pos).continuousAt.tendsto.comp ((hu_unif R).tendsto_at hx)).const_mul c
        simpa only [mul_assoc] using h1.mul_const (φ x))
      fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp_R h), mul_zero]
    have hev_eq : (fun k ↦ ∫ x, ⟪pLaplaceVec p (∇ (uSeq k) x), ∇ φ x⟫_ℝ) =ᶠ[atTop]
        fun k ↦ ∫ x, (c * |uSeq k x| ^ (lam - 1) * uSeq k x) * φ x :=
      (hsol.and hcb_sub).mono fun k ⟨hk_sol, hk_sub⟩ ↦ by
        have hweak_k := ((isStableLaneEmdenPLaplaceOutsideOn_iff _ _ _ _ _ _).mp hk_sol).1.2
          φ hφ hφc (hsupp_R.trans hk_sub)
        rwa [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
            rw [TauCeti.gradient_of_notMem_tsupport fun h ↦ hx (hk_sub (hsupp_R h)),
              inner_zero_right]),
          setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
            rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hk_sub (hsupp_R h)), mul_zero])]
          at hweak_k
    rw [setIntegral_univ, setIntegral_univ]; exact tendsto_nhds_unique (hlhs.congr' hev_eq) hrhs
  · intro φ hφ hφc hφs
    obtain ⟨R, Mu, Mg, _, _, hsupp_R, hcb_sub, hk_u_bd, hk_g_bd⟩ := hbounds hφc
    obtain ⟨Mφ, _, hMφ, hMgφ⟩ := hφ.exists_abs_le_and_norm_gradient_le hφc
    let B3 := (1 + (p - 2)) * (Mg + 1) ^ (p - 2) * Mφ ^ 2 +
      |c * lam| * (Mu + 1) ^ (lam - 1) * Mφ ^ 2
    have hsec_tend : Tendsto (fun k ↦ laneEmdenPLaplaceSecondVar p lam c univ (uSeq k) φ) atTop
        (𝓝 (laneEmdenPLaplaceSecondVar p lam c univ u φ)) := by
      simp_rw [laneEmdenPLaplaceSecondVar_def, setIntegral_univ]
      refine tendsto_dct_ball_supp hcb_sub (B := B3) ?_ ?_ ?_ ?_ ?_
      · filter_upwards [hsol] with k hk_sol
        have hcd := ((isStableLaneEmdenPLaplaceOutsideOn_iff _ _ _ _ _ _).mp hk_sol).1.1
        have hgrad_k := contOn_grad isOpen_ball hcd
        have hgrad_φ := hφ.continuous_gradient one_ne_zero
        exact (((contOn_norm_rpow (by linarith) hgrad_k).mul (hgrad_φ.norm.pow 2).continuousOn).add
          (((continuousOn_const (c := p - 2)).mul ((continuous_rpow_mul_inner_sq
            hp).comp_continuousOn (hgrad_k.prodMk hgrad_φ.continuousOn))).congr fun _ _ ↦ by
              dsimp only [Pi.mul_apply, Function.comp_apply]; ring)).sub
          ((((continuousOn_const (c := c * lam)).mul (contOn_abs_rpow (sub_nonneg.mpr hlam)
            hcd.continuousOn)).mul (hφ.continuous.pow 2).continuousOn).congr fun _ _ ↦ by
              dsimp only [Pi.mul_apply, Pi.pow_apply])
      · filter_upwards [hk_u_bd, hk_g_bd] with k hku hkg x hx
        have ht1 : ‖∇ (uSeq k) x‖ ^ (p - 2) * ‖∇ φ x‖ ^ 2 ≤ (Mg + 1) ^ (p - 2) * Mφ ^ 2 :=
          mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) (hkg x hx) (by linarith))
            (pow_le_pow_left₀ (norm_nonneg _) (hMgφ x) 2) (sq_nonneg _)
            (Real.rpow_nonneg (by linarith) _)
        have ht2 := mul_le_mul_of_nonneg_left ((norm_rpow_mul_inner_sq_le hp (∇ (uSeq k) x)
          (∇ φ x)).trans ht1) (by linarith : 0 ≤ p - 2)
        have ht3 : |c * lam * |uSeq k x| ^ (lam - 1) * φ x ^ 2| ≤
            |c * lam| * (Mu + 1) ^ (lam - 1) * Mφ ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_sq,
            ← sq_abs (φ x)]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (hku x hx)
            (sub_nonneg.mpr hlam)) (abs_nonneg _)) (pow_le_pow_left₀ (abs_nonneg _) (hMφ x) 2)
            (sq_nonneg _) (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith) _))
        have hnn12 : 0 ≤ ‖∇ (uSeq k) x‖ ^ (p - 2) * ‖∇ φ x‖ ^ 2 +
            (p - 2) * ‖∇ (uSeq k) x‖ ^ (p - 4) * (⟪∇ (uSeq k) x, ∇ φ x⟫_ℝ) ^ 2 := by positivity
        exact (abs_sub _ _).trans (by rw [abs_of_nonneg hnn12]; dsimp [B3]; linarith)
      · intro k x hx; simp [TauCeti.gradient_of_notMem_tsupport fun h ↦ hx (hsupp_R h),
          image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp_R h)]
      · intro x hx
        have hlim_g : Tendsto (fun k ↦ ∇ (uSeq k) x) atTop (𝓝 (∇ u x)) := by
          rw [hgrad_eq]; exact (hg_unif R).tendsto_at hx
        have hpair : Tendsto (fun k ↦ (∇ (uSeq k) x, ∇ φ x)) atTop (𝓝 (∇ u x, ∇ φ x)) := by
          rw [nhds_prod_eq]; exact hlim_g.prodMk tendsto_const_nhds
        have h2 := ((continuous_rpow_mul_inner_sq hp).continuousAt.tendsto.comp
          hpair).const_mul (p - 2)
        have h3 := (((continuous_abs.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr
          hlam)).continuousAt.tendsto.comp ((hu_unif R).tendsto_at hx)).const_mul
          (c * lam)).mul_const (φ x ^ 2)
        exact ((((continuousAt_id.norm.rpow_const (Or.inr (sub_pos.mpr hp).le)).tendsto.comp
          hlim_g).mul_const (‖∇ φ x‖ ^ 2)).add (by simpa [mul_assoc] using h2)).sub
          (by simpa [mul_assoc] using h3)
      · intro x hx; simp [TauCeti.gradient_of_notMem_tsupport fun h ↦ hx (hsupp_R h),
          image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp_R h)]
    refine ge_of_tendsto hsec_tend ((hsol.and hcb_sub).mono fun k ⟨hk_sol, hk_sub⟩ ↦ ?_)
    have hstab_k := ((isStableLaneEmdenPLaplaceOutsideOn_iff _ _ _ _ _ _).mp hk_sol).2 φ hφ hφc
      (fun x hx ↦ ⟨hk_sub (hsupp_R hx), (hφs hx).2⟩)
    rwa [laneEmdenPLaplaceSecondVar_def,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [TauCeti.gradient_of_notMem_tsupport fun h ↦ hx (hk_sub (hsupp_R h)),
          image_eq_zero_of_notMem_tsupport fun h ↦ hx (hk_sub (hsupp_R h))],
      ← setIntegral_univ, ← laneEmdenPLaplaceSecondVar_def] at hstab_k

end EquivalenceAndLimit

end WeakAndStable


/-! ### 3. Signed Power Calculus, Radial Cutoffs, and Zero-Integral Lemmas -/

section SharedAux

/-- Derivative of `y ↦ |y| ^ (α - 1) * y` away from `0`. -/
lemma hasDerivAt_abs_rpow_mul_of_ne {α s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ |y| ^ (α - 1) * y) (α * |s| ^ (α - 1)) s := by
  rcases lt_or_gt_of_ne hs with h | h
  · have hev : (fun y : ℝ ↦ |y| ^ (α - 1) * y) =ᶠ[𝓝 s] fun y ↦ -((-y) ^ α) :=
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds h) fun y hy ↦ by
        dsimp only; rw [abs_of_neg hy, show (-y) ^ (α - 1) * y = -((-y) ^ (α - 1) * (-y)) by ring,
          ← Real.rpow_add_one (neg_pos.mpr hy).ne', sub_add_cancel]
    exact (((Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr h).ne')).comp s
      (hasDerivAt_neg s)).neg).congr_of_eventuallyEq hev |>.congr_deriv (by rw [abs_of_neg h]; ring)
  · have hev : (fun y : ℝ ↦ |y| ^ (α - 1) * y) =ᶠ[𝓝 s] fun y ↦ y ^ α :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds h) fun y hy ↦ by
        dsimp only; rw [abs_of_pos hy, ← Real.rpow_add_one hy.ne', sub_add_cancel]
    exact (Real.hasDerivAt_rpow_const (Or.inl h.ne')).congr_of_eventuallyEq hev |>.congr_deriv
      (by rw [abs_of_pos h])

/-- Global derivative of `s ↦ |s| ^ (α - 1) * s` for `1 ≤ α`. -/
lemma hasDerivAt_abs_rpow_mul {α : ℝ} (hα : 1 ≤ α) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ (α - 1) * s) (α * |t| ^ (α - 1)) t := by
  rcases eq_or_lt_of_le hα with rfl | hα_gt
  · simpa using (hasDerivAt_id t).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp)
  · rcases ne_or_eq t 0 with ht | rfl
    · exact hasDerivAt_abs_rpow_mul_of_ne ht
    · rw [abs_zero, Real.zero_rpow (sub_pos.mpr hα_gt).ne', mul_zero,
        hasDerivAt_iff_tendsto_slope_zero]
      have h0 : Tendsto (fun s : ℝ ↦ |s| ^ (α - 1)) (𝓝[≠] 0) (𝓝 0) := by
        simpa [Real.zero_rpow (sub_pos.mpr hα_gt).ne'] using ((continuous_abs.rpow_const fun _ ↦
          Or.inr (sub_nonneg.mpr hα)).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      refine h0.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
      dsimp only; rw [zero_add, abs_zero, Real.zero_rpow (sub_pos.mpr hα_gt).ne', mul_zero,
        sub_zero, smul_eq_mul, mul_comm (|s| ^ _), ← mul_assoc, inv_mul_cancel₀ hs, one_mul]



/-- Global derivative of `s ↦ |s| ^ (lam + 1)` for `0 < lam`. -/
lemma abs_rpow_succ_hasDerivAt {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ (lam + 1)) ((lam + 1) * (|t| ^ (lam - 1) * t)) t := by
  have heq : (fun s : ℝ ↦ |s| ^ (lam + 1)) = fun s ↦ s * (|s| ^ (lam - 1) * s) := funext fun s ↦ by
    rcases eq_or_ne s 0 with rfl | hs
    · simp [Real.zero_rpow (by linarith : lam + 1 ≠ 0)]
    · calc |s| ^ (lam + 1) = |s| ^ (lam - 1 + 2) := by congr 1; ring
        _ = |s| ^ (lam - 1) * |s| ^ (2 : ℝ) := Real.rpow_add (abs_pos.mpr hs) _ _
        _ = |s| ^ (lam - 1) * s ^ 2 := by rw [Real.rpow_two, sq_abs]
        _ = s * (|s| ^ (lam - 1) * s) := by ring
  rw [heq]; rcases le_or_gt 1 lam with h1 | h1
  · exact ((hasDerivAt_id t).mul (hasDerivAt_abs_rpow_mul h1 t)).congr_deriv
      (by rw [id_eq]; ring)
  · rcases ne_or_eq t 0 with ht | rfl
    · exact ((hasDerivAt_id t).mul (hasDerivAt_abs_rpow_mul_of_ne ht)).congr_deriv
        (by rw [id_eq]; ring)
    · rw [abs_zero, mul_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero,
        tendsto_zero_iff_norm_tendsto_zero]
      have h0 : Tendsto (fun s : ℝ ↦ |s| ^ lam) (𝓝[≠] 0) (𝓝 0) := by
        simpa [Real.zero_rpow hlam.ne'] using ((continuous_abs.rpow_const fun _ ↦
          Or.inr hlam.le).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      refine h0.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
      have hne : s ≠ 0 := hs
      have heq_s : s * (|s| ^ (lam - 1) * s) = |s| ^ (lam + 1) := (congrFun heq s).symm
      simp only [zero_add, smul_eq_mul, heq_s, mul_zero, sub_zero, Real.norm_eq_abs, abs_mul,
        abs_inv]
      rw [show lam + 1 = 1 + lam by ring, Real.rpow_add (abs_pos.mpr hne), Real.rpow_one,
        abs_of_nonneg (mul_nonneg (abs_nonneg s) (Real.rpow_nonneg (abs_nonneg s) lam))]
      field_simp [(abs_pos.mpr hne).ne']


/-- Smooth radial cutoff equal to `1` on `closedBall 0 1` and `0` outside `ball 0 2`. -/
def dfsvRadialBump {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Real.smoothTransition ((4 - ‖x‖ ^ 2) / 3)

/-- Definitional unfolding of `dfsvRadialBump`. -/
theorem dfsvRadialBump_def {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    dfsvRadialBump x = Real.smoothTransition ((4 - ‖x‖ ^ 2) / 3) := by rfl

/-- Smoothness of `dfsvRadialBump`. -/
lemma contDiff_dfsvRadialBump {N : ℕ} : ContDiff ℝ ∞ (dfsvRadialBump (N := N)) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const 3)

/-- Nonnegativity of `dfsvRadialBump`. -/
@[simp]
lemma dfsvRadialBump_nonneg {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : 0 ≤ dfsvRadialBump x :=
  Real.smoothTransition.nonneg _

/-- Upper bound `≤ 1` for `dfsvRadialBump`. -/
@[simp]
lemma dfsvRadialBump_le_one {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : dfsvRadialBump x ≤ 1 :=
  Real.smoothTransition.le_one _

/-- Value `1` of `dfsvRadialBump` on the unit closed ball. -/
lemma dfsvRadialBump_one_of_norm_le {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} (hx : ‖x‖ ≤ 1) :
    dfsvRadialBump x = 1 := Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg x])

/-- Vanishing of `dfsvRadialBump` outside the radius-`2` open ball. -/
lemma dfsvRadialBump_zero_of_le_norm {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} (hx : 2 ≤ ‖x‖) :
    dfsvRadialBump x = 0 := Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg x])

/-- Radial monotonicity of `dfsvRadialBump`. -/
lemma dfsvRadialBump_antitone_norm {N : ℕ} {x y : EuclideanSpace ℝ (Fin N)} (hxy : ‖x‖ ≤ ‖y‖) :
    dfsvRadialBump y ≤ dfsvRadialBump x :=
  Real.smoothTransition.monotone (by nlinarith [norm_nonneg x, norm_nonneg y])

/-- Regularity and support of the `R`-rescaled cutoff `dfsvRadialBump (R⁻¹ • ·)`. -/
lemma dfsvRadialBump_rescaled_props {N : ℕ} {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin N) ↦ dfsvRadialBump (R⁻¹ • y)) ∧
      HasCompactSupport (fun y : EuclideanSpace ℝ (Fin N) ↦ dfsvRadialBump (R⁻¹ • y)) ∧
      tsupport (fun y : EuclideanSpace ℝ (Fin N) ↦ dfsvRadialBump (R⁻¹ • y)) ⊆
        closedBall 0 (2 * R) := by
  have hsupp : tsupport (fun y : EuclideanSpace ℝ (Fin N) ↦ dfsvRadialBump (R⁻¹ • y)) ⊆
      closedBall 0 (2 * R) := closure_minimal (fun x hx ↦ mem_closedBall_zero_iff.mpr <| by
    by_contra h2R; exact hx (dfsvRadialBump_zero_of_le_norm <| by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_eq_div, le_div_iff₀ hR]
      linarith [not_le.mp h2R])) isClosed_closedBall
  exact ⟨(contDiff_dfsvRadialBump.of_le (by simp)).comp (contDiff_id.const_smul R⁻¹),
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R))
      ((subset_tsupport _).trans hsupp), hsupp⟩

/-- Gradient bound `≤ R⁻¹ * M` for `dfsvRadialBump (R⁻¹ • ·)`. -/
lemma norm_gradient_dfsvRadialBump_rescaled_le {N : ℕ} :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {R : ℝ}, 0 < R → ∀ x : EuclideanSpace ℝ (Fin N),
      ‖∇ (fun y ↦ dfsvRadialBump (R⁻¹ • y)) x‖ ≤ R⁻¹ * M := by
  have hcs : HasCompactSupport (dfsvRadialBump (N := N)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2) fun x hx ↦
      mem_closedBall_zero_iff.mpr <| by
        by_contra hlt; exact hx (dfsvRadialBump_zero_of_le_norm (not_le.mp hlt).le)
  obtain ⟨M₀, hM₀⟩ := (contDiff_dfsvRadialBump (N := N).continuous_gradient
    (by simp)).bounded_above_of_compact_support hcs.gradient
  refine ⟨max M₀ 0, le_max_right _ _, fun {R} hR x ↦ ?_⟩
  have hfd : fderiv ℝ (fun y ↦ dfsvRadialBump (R⁻¹ • y)) x =
      R⁻¹ • fderiv ℝ (dfsvRadialBump (N := N)) (R⁻¹ • x) := by
    have hc := ((contDiff_dfsvRadialBump.differentiable (by simp) (R⁻¹ • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul R⁻¹)).fderiv
    change fderiv ℝ (fun y ↦ dfsvRadialBump (R⁻¹ • y)) x = _ at hc; rw [hc]; ext v; simp
  rw [TauCeti.norm_gradient_eq_norm_fderiv, hfd, norm_smul, Real.norm_of_nonneg
    (inv_nonneg.mpr hR.le), ← TauCeti.norm_gradient_eq_norm_fderiv]
  exact mul_le_mul_of_nonneg_left ((hM₀ _).trans (le_max_left _ _)) (inv_nonneg.mpr hR.le)

/-- `L^q` gradient scaling bound for `dfsvRadialBump (R⁻¹ • ·)`. -/
lemma integral_norm_gradient_dfsvRadialBump_rescaled_le {N : ℕ} {q : ℝ} (hq : 0 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
      ∫ x : EuclideanSpace ℝ (Fin N), ‖∇ (fun y ↦ dfsvRadialBump (R⁻¹ • y)) x‖ ^ q ≤
        C * R ^ ((N : ℝ) - q) := by
  obtain ⟨M, hM0, hgrad⟩ := norm_gradient_dfsvRadialBump_rescaled_le (N := N)
  refine ⟨M ^ q * (3 : ℝ) ^ N * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1),
    by positivity, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := by linarith
  obtain ⟨hψ_cd, _, hsupp⟩ := dfsvRadialBump_rescaled_props (N := N) hR_pos
  let ψ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ dfsvRadialBump (R⁻¹ • y)
  have hint : Integrable (fun x ↦ ‖∇ ψ x‖ ^ q) volume :=
    ((hψ_cd.continuous_gradient one_ne_zero).norm.rpow_const fun _ ↦
      Or.inr hq.le).integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall 0 (2 * R)) fun x hx ↦ hsupp (by
          by_contra hm; simp [TauCeti.gradient_of_notMem_tsupport hm, Real.zero_rpow hq.ne'] at hx))
  rw [(setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := ball (0 : EuclideanSpace ℝ (Fin N)) (3 * R)) fun x hx ↦ by
    have hn : x ∉ tsupport ψ := fun hm ↦ hx (closedBall_subset_ball (by linarith) (hsupp hm))
    rw [TauCeti.gradient_of_notMem_tsupport hn, norm_zero, Real.zero_rpow hq.ne']).symm]
  refine (setIntegral_mono_on hint.integrableOn (integrableOn_const measure_ball_lt_top.ne)
    measurableSet_ball fun x _ ↦
      Real.rpow_le_rpow (norm_nonneg _) (hgrad hR_pos x) hq.le).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Measure.real_def,
    Measure.addHaar_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin N)) (by positivity),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin,
    Real.mul_rpow (inv_nonneg.mpr hR_pos.le) hM0, Real.inv_rpow hR_pos.le, mul_pow,
    ← Real.rpow_natCast R N, Real.rpow_sub hR_pos]
  field_simp [(Real.rpow_pos_of_pos hR_pos _).ne']

/-- Vanishing of entire `C¹` weak solutions in dimension `0`. -/
lemma eq_zero_of_isWeakLaneEmdenPLaplaceSolOn_fin_zero {p lam c : ℝ}
    (hc : 0 < c) (hlam : 1 < lam) {u : EuclideanSpace ℝ (Fin 0) → ℝ}
    (hu : IsWeakLaneEmdenPLaplaceSolOn p lam c univ u) : ∀ x, u x = 0 := by
  have hweak := hu.2 (fun _ ↦ 1) contDiff_const
    (HasCompactSupport.of_support_subset_isCompact isCompact_univ fun _ _ ↦ mem_univ _)
    (subset_univ _)
  have hgrad0 : ∀ x : EuclideanSpace ℝ (Fin 0), ∇ u x = 0 := fun x ↦ by
    apply (InnerProductSpace.toDual ℝ _).injective; ext v; rw [Subsingleton.elim v 0]; simp
  rw [show ∫ x in (univ : Set (EuclideanSpace ℝ (Fin 0))),
      ⟪pLaplaceVec p (∇ u x), ∇ (fun _ : EuclideanSpace ℝ (Fin 0) ↦ (1 : ℝ)) x⟫_ℝ = 0 by
    simp [hgrad0, pLaplaceVec_zero], setIntegral_univ,
    show (fun x : EuclideanSpace ℝ (Fin 0) ↦ (c * |u x| ^ (lam - 1) * u x) * 1) =
      fun _ ↦ c * |u 0| ^ (lam - 1) * u 0 from funext fun x ↦ by
        rw [Subsingleton.elim x 0, mul_one], integral_const, smul_eq_mul] at hweak
  have hvol_pos : 0 < volume.real (univ : Set (EuclideanSpace ℝ (Fin 0))) := by
    rw [Measure.real_def]; exact ENNReal.toReal_pos
      (isOpen_univ.measure_pos volume univ_nonempty).ne' isCompact_univ.measure_lt_top.ne
  have hu0 : u 0 = 0 := by
    rcases mul_eq_zero.mp hweak.symm with h | h
    · linarith
    · rcases mul_eq_zero.mp h with h1 | h0
      · rcases mul_eq_zero.mp h1 with _ | hpow
        · linarith
        · exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) (by linarith)).mp hpow)
      · exact h0
  intro x; rw [Subsingleton.elim x 0, hu0]

/-- Pointwise vanishing of continuous functions with zero `|u|^α` ball integrals. -/
lemma eq_zero_of_ball_rpow_integral_eq_zero {N : ℕ} {α : ℝ} (hα : 0 < α)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : Continuous u)
    (hzero : ∀ R₀ : ℝ, 0 < R₀ → ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) R₀, |u x| ^ α = 0) :
    ∀ x, u x = 0 := by
  intro x; by_contra hx; have hx_pos : 0 < |u x| ^ α := Real.rpow_pos_of_pos (abs_pos.mpr hx) α
  have hcont : Continuous (fun y ↦ |u y| ^ α) := hu.abs.rpow_const fun _ ↦ Or.inr hα.le
  obtain ⟨δ, hδ, hball_pos⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := x))
    (|u x| ^ α / 2) (half_pos hx_pos)
  set R₀ := ‖x‖ + δ + 1
  have hsub : ball x δ ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) R₀ := fun y hy ↦ by
    rw [mem_ball, dist_zero_right]
    have h1 := mem_ball.mp hy; rw [dist_eq_norm] at h1; linarith [norm_sub_norm_le y x]
  have hint_R₀ : IntegrableOn (fun y ↦ |u y| ^ α) (ball (0 : EuclideanSpace ℝ (Fin N)) R₀) volume :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R₀)).mono_set
      ball_subset_closedBall
  have hge : (|u x| ^ α / 2) * volume.real (ball x δ) ≤
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin N)) R₀, |u y| ^ α :=
    ((setIntegral_mono_on (integrableOn_const (C := |u x| ^ α / 2) measure_ball_lt_top.ne)
      (hint_R₀.mono_set hsub) measurableSet_ball fun y hy ↦ by
        have hd := hball_pos hy; rw [Real.dist_eq, abs_lt] at hd; linarith).trans
      (setIntegral_mono_set hint_R₀ (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        hsub.eventuallySubset)).trans_eq' (by rw [setIntegral_const, smul_eq_mul, mul_comm])
  have hvol_pos : 0 < volume.real (ball x δ) := by
    rw [Measure.real_def]; exact ENNReal.toReal_pos (measure_ball_pos volume x hδ).ne'
      measure_ball_lt_top.ne
  linarith [hzero R₀ (by positivity), mul_pos (half_pos hx_pos) hvol_pos]

end SharedAux

end TauCeti.PDE

end
