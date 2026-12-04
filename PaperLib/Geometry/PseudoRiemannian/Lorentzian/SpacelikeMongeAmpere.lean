/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Convex.MongeAmpere.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Subdifferential

/-!
# Hyperbolic Monge–Ampère Comparison Principle on the Unit Disk

This module establishes the abstract hyperbolic Monge–Ampère comparison principle for lower
semicontinuous proper convex functions `uPlus, uMinus : EuclideanSpace ℝ (Fin 2) → EReal` on the
unit disk in `ℝ²` (`EuclideanSpace ℝ (Fin 2)`), arising from Legendre duality of spacelike graphs
in three-dimensional Minkowski space `ℝ^{2,1}`.

## Main results

* `PaperLib.Lorentzian.exists_mem_ball_mem_subdifferential_of_sphere_gt` — subgradient transfer on
  a closed ball: if an affine hyperplane lies strictly above a proper lower semicontinuous convex
  function `u` at an interior point and strictly below `u` on the boundary sphere, then its slope
  belongs to the subdifferential of `u` at an interior point where `u` lies strictly below the
  hyperplane.
* `PaperLib.Lorentzian.le_add_hyperboloidDual_of_subgradientImage_le` and
  `PaperLib.Lorentzian.le_add_hyperboloidDual_of_sphere_le` — hyperboloid dual barrier (Step 1):
  if the subgradient image measure (or Aleksandrov Monge–Ampère measure with no boundary
  subgradients) of `uMinus` on the open unit disk is bounded above by
  `(C * (1 - ‖y‖ ^ 2) ^ 2)⁻¹ dy` and `uMinus` dominates an affine function on the unit circle,
  then `uMinus` dominates the corresponding dual hyperboloid barrier on the closed unit disk.
* `PaperLib.Lorentzian.le_of_hyperbolic_mongeAmpere_comparison_of_subgradientImage` and
  `PaperLib.Lorentzian.le_of_hyperbolic_mongeAmpere_comparison` — full hyperbolic Monge–Ampère
  comparison principle (Steps 2 and 3): combining the hyperboloid barrier bound with upper and
  perturbed lower Monge–Ampère density bounds forces `uPlus ≤ uMinus` everywhere on `ℝ²`.

## References

* F. Bonsante, A. Seppi, and P. Smillie (2019), "Entire surfaces of constant curvature in
  Minkowski 3-space", *Math. Ann.* 374(3–4), 1261–1309, Proposition 3.11.
* A. Figalli (2017), *The Monge–Ampère Equation and Its Applications*, European Mathematical
  Society, ISBN `978-3-03719-170-5`.
-/

public section

noncomputable section

namespace PaperLib.Lorentzian

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-! ### Private auxiliary lemmas -/

private theorem lsc_add_coe {u : E2 → EReal} {φ : E2 → ℝ}
    (hu : LowerSemicontinuous u) (hφ : Continuous φ) :
    LowerSemicontinuous (fun z ↦ u z + (φ z : EReal)) := by
  intro x y hy
  dsimp only at hy
  have h1 : ∃ a b : EReal, a < u x ∧ b < (φ x : EReal) ∧ y < a + b := by
    by_cases hux : u x = ⊤
    · cases y using EReal.rec with
      | bot =>
        refine ⟨(0 : ℝ), ((φ x - 1 : ℝ) : EReal), ?_, ?_, ?_⟩
        · rw [hux]; exact EReal.coe_lt_top _
        · exact_mod_cast (by linarith : φ x - 1 < φ x)
        · rw [← EReal.coe_add]; exact EReal.bot_lt_coe _
      | top =>
        rw [hux, EReal.top_add_coe] at hy
        exact (lt_irrefl _ hy).elim
      | coe r =>
        refine ⟨((r - φ x + 2 : ℝ) : EReal), ((φ x - 1 : ℝ) : EReal), ?_, ?_, ?_⟩
        · rw [hux]; exact EReal.coe_lt_top _
        · exact_mod_cast (by linarith : φ x - 1 < φ x)
        · rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith
    · by_cases huxb : u x = ⊥
      · rw [huxb, EReal.bot_add] at hy
        exact (not_lt_bot hy).elim
      · set r₀ : ℝ := (u x).toReal
        have hcoe : (r₀ : EReal) = u x := EReal.coe_toReal hux huxb
        have hsum : u x + (φ x : EReal) = ((r₀ + φ x : ℝ) : EReal) := by
          rw [← hcoe, ← EReal.coe_add]
        rw [hsum] at hy
        cases y using EReal.rec with
        | bot =>
          refine ⟨((r₀ - 1 : ℝ) : EReal), ((φ x - 1 : ℝ) : EReal), ?_, ?_, ?_⟩
          · rw [← hcoe, EReal.coe_lt_coe_iff]; linarith
          · rw [EReal.coe_lt_coe_iff]; linarith
          · rw [← EReal.coe_add]; exact EReal.bot_lt_coe _
        | top => exact (not_top_lt hy).elim
        | coe r =>
          rw [gt_iff_lt, EReal.coe_lt_coe_iff] at hy
          set δ := (r₀ + φ x - r) / 3
          have hδ : 0 < δ := by positivity
          refine ⟨((r₀ - δ : ℝ) : EReal), ((φ x - δ : ℝ) : EReal), ?_, ?_, ?_⟩
          · rw [← hcoe, EReal.coe_lt_coe_iff]; linarith
          · rw [EReal.coe_lt_coe_iff]; linarith
          · rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; dsimp [δ]; linarith
  rcases h1 with ⟨a, b, ha, hb, hyab⟩
  have hfa : ∀ᶠ z in 𝓝 x, a < u z := hu x a ha
  have hfb : ∀ᶠ z in 𝓝 x, b < (φ z : EReal) :=
    (EReal.continuous_coe_iff.mpr hφ).lowerSemicontinuous x b hb
  filter_upwards [hfa, hfb] with z hza hzb
  exact lt_of_lt_of_le hyab (add_le_add hza.le hzb.le)

private theorem ereal_add_neg_lt_zero_iff {a : EReal} {b : ℝ} :
    a + ((-b : ℝ) : EReal) < 0 ↔ a < (b : EReal) := by
  cases a using EReal.rec with
  | bot => simp [EReal.bot_add]
  | top => simp
  | coe r =>
    rw [← EReal.coe_add, ← EReal.coe_zero, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
    constructor <;> intro h <;> linarith

private theorem ereal_zero_lt_add_neg_iff {a : EReal} {b : ℝ} :
    (0 : EReal) < a + ((-b : ℝ) : EReal) ↔ (b : EReal) < a := by
  cases a using EReal.rec with
  | bot => simp [EReal.bot_add]
  | top => simp
  | coe r =>
    rw [← EReal.coe_add, ← EReal.coe_zero, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
    constructor <;> intro h <;> linarith

private theorem ereal_add_neg_le_zero_iff {a : EReal} {b : ℝ} :
    a + ((-b : ℝ) : EReal) ≤ 0 ↔ a ≤ (b : EReal) := by
  cases a using EReal.rec with
  | bot => simp [EReal.bot_add]
  | top => simp
  | coe r =>
    rw [← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    constructor <;> intro h <;> linarith

private theorem convex_epigraph_add_coe {u : E2 → EReal} {φ : E2 → ℝ}
    (hu : Convex ℝ {p : E2 × ℝ | u p.1 ≤ (p.2 : EReal)})
    (hφ : ConvexOn ℝ Set.univ φ) :
    Convex ℝ {p : E2 × ℝ | u p.1 + (φ p.1 : EReal) ≤ (p.2 : EReal)} := by
  rintro ⟨x, s⟩ hx ⟨y, t⟩ hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  have hx' : u x ≤ ((s - φ x : ℝ) : EReal) := by
    cases h : u x using EReal.rec with
    | bot => exact bot_le
    | top =>
      rw [h] at hx
      exact (not_lt_of_ge hx (EReal.coe_lt_top s)).elim
    | coe r =>
      rw [h, ← EReal.coe_add, EReal.coe_le_coe_iff] at hx
      rw [EReal.coe_le_coe_iff]; linarith
  have hy' : u y ≤ ((t - φ y : ℝ) : EReal) := by
    cases h : u y using EReal.rec with
    | bot => exact bot_le
    | top =>
      rw [h] at hy
      exact (not_lt_of_ge hy (EReal.coe_lt_top t)).elim
    | coe r =>
      rw [h, ← EReal.coe_add, EReal.coe_le_coe_iff] at hy
      rw [EReal.coe_le_coe_iff]; linarith
  have hcomb : u (a • x + b • y) ≤ ((a * (s - φ x) + b * (t - φ y) : ℝ) : EReal) := by
    simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using
      hu (x := (x, s - φ x)) (y := (y, t - φ y)) hx' hy' ha hb hab
  have hφ_comb : φ (a • x + b • y) ≤ a * φ x + b * φ y :=
    hφ.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  calc u (a • x + b • y) + (φ (a • x + b • y) : EReal)
      ≤ ((a * (s - φ x) + b * (t - φ y) : ℝ) : EReal) + (φ (a • x + b • y) : EReal) :=
        add_le_add hcomb le_rfl
    _ = ((a * (s - φ x) + b * (t - φ y) + φ (a • x + b • y) : ℝ) : EReal) := by
        rw [← EReal.coe_add]
    _ ≤ ((a * s + b * t : ℝ) : EReal) := by
        rw [EReal.coe_le_coe_iff]; linarith

private theorem volume_subgradientImage_eq_mongeAmpereMeasure
    {u : E2 → EReal}
    (hconv : Convex ℝ {p : E2 × ℝ | u p.1 ≤ (p.2 : EReal)})
    (hbot : ∀ z, u z ≠ ⊥)
    (hsub_int : ∀ z q, q ∈ TauCeti.subdifferential (innerₗ E2) u z →
      z ∈ interior {y | u y ≠ ⊤})
    {S : Set E2} (hS : MeasurableSet S) :
    MeasureTheory.volume (TauCeti.subgradientImage (innerₗ E2) u S) =
      TauCeti.mongeAmpereMeasure MeasureTheory.volume u S := by
  rw [TauCeti.mongeAmpereMeasure_apply MeasureTheory.volume hconv hbot
    (Measure.AbsolutelyContinuous.rfl (μ := MeasureTheory.volume)) hS]
  congr 1
  ext q
  simp only [TauCeti.mem_subgradientImage_iff, Set.mem_inter_iff]
  constructor
  · rintro ⟨z, hzS, hqz⟩
    exact ⟨z, ⟨hzS, hsub_int z q hqz⟩, hqz⟩
  · rintro ⟨z, ⟨hzS, -⟩, hqz⟩
    exact ⟨z, hzS, hqz⟩

private theorem norm_sq_eq_coords (z : E2) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private theorem inner_eq_coords (p z : E2) : inner ℝ p z = p 0 * z 0 + p 1 * z 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private theorem setLIntegral_inv_one_sub_norm_sq_lt_top {C R : ℝ} (hC : 0 < C) (hR : R < 1)
    {G : Set E2} (hGR : G ⊆ Metric.closedBall 0 R) :
    ∫⁻ z in G, ENNReal.ofReal ((C * (1 - ‖z‖ ^ 2) ^ 2)⁻¹) ∂MeasureTheory.volume < ⊤ := by
  by_cases hR0 : R < 0
  · rw [Metric.closedBall_eq_empty.mpr hR0] at hGR
    have hGe : G = ∅ := Set.subset_empty_iff.mp hGR
    simp [hGe]
  push Not at hR0
  have h1mR : 0 < 1 - R ^ 2 := by nlinarith
  have hden_pos : 0 < C * (1 - R ^ 2) ^ 2 := by positivity
  set M0 : ℝ := (C * (1 - R ^ 2) ^ 2)⁻¹
  have hle : ∫⁻ z in G, ENNReal.ofReal ((C * (1 - ‖z‖ ^ 2) ^ 2)⁻¹) ∂MeasureTheory.volume ≤
      ∫⁻ _ in Metric.closedBall (0 : E2) R, ENNReal.ofReal M0 ∂MeasureTheory.volume := by
    refine (lintegral_mono_set hGR).trans ?_
    refine setLIntegral_mono' Metric.isClosed_closedBall.measurableSet (fun z hz ↦ ?_)
    have hzR : ‖z‖ ≤ R := by rwa [Metric.mem_closedBall, dist_zero_right] at hz
    have hsq : 1 - R ^ 2 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hsq2 : (1 - R ^ 2) ^ 2 ≤ (1 - ‖z‖ ^ 2) ^ 2 := by nlinarith
    have hden_le : C * (1 - R ^ 2) ^ 2 ≤ C * (1 - ‖z‖ ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq2 hC.le
    exact ENNReal.ofReal_le_ofReal (inv_anti₀ hden_pos hden_le)
  refine lt_of_le_of_lt hle ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top

/-! ### 1. Subgradient transfer on a closed ball -/

/-- **Subgradient transfer on a closed ball.** Let `u : ℝ² → EReal` be lower semicontinuous and
convex, never taking the value `⊥`. If an affine function `z ↦ v_p + ⟪q, z - p⟫` lies strictly
above `u` at an interior point `p ∈ ball 0 r` and strictly below `u` on the boundary sphere
`sphere 0 r`, then there exists an interior point `z₁ ∈ ball 0 r` where `u z₁` lies strictly below
the affine function and `q` belongs to the subdifferential `∂u(z₁)`. -/
theorem exists_mem_ball_mem_subdifferential_of_sphere_gt
    {u : EuclideanSpace ℝ (Fin 2) → EReal}
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | u p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous u) (hbot : ∀ z, u z ≠ ⊥)
    {r : ℝ} (hr : 0 < r)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ Metric.ball 0 r)
    {v_p : ℝ} {q : EuclideanSpace ℝ (Fin 2)}
    (hpt : u p < (v_p : EReal))
    (hsph : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r,
      ((v_p + inner ℝ q (z - p) : ℝ) : EReal) < u z) :
    ∃ z₁ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r,
      u z₁ < ((v_p + inner ℝ q (z₁ - p) : ℝ) : EReal) ∧
      q ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) u z₁ := by
  let φ : E2 → ℝ := fun z ↦ v_p + inner ℝ q (z - p)
  have hφcont : Continuous φ := by
    refine continuous_const.add ?_
    exact continuous_const.inner (continuous_id.sub continuous_const)
  let h : E2 → EReal := fun z ↦ u z + ((-φ z : ℝ) : EReal)
  have hlsc_h : LowerSemicontinuous h := lsc_add_coe hlsc hφcont.neg
  have hne : (Metric.closedBall (0 : E2) r).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hr.le⟩
  have hcomp : IsCompact (Metric.closedBall (0 : E2) r) := isCompact_closedBall 0 r
  obtain ⟨z₁, hz₁_cb, hz₁_min⟩ :=
    (hlsc_h.lowerSemicontinuousOn _).exists_isMinOn hne hcomp
  have hp_cb : p ∈ Metric.closedBall (0 : E2) r := Metric.ball_subset_closedBall hp
  have hhp_lt : h p < 0 := by
    rw [ereal_add_neg_lt_zero_iff]
    simpa [φ] using hpt
  have hh₁_lt : h z₁ < 0 := lt_of_le_of_lt (hz₁_min hp_cb) hhp_lt
  have hz₁_lt : u z₁ < (φ z₁ : EReal) := ereal_add_neg_lt_zero_iff.mp hh₁_lt
  have hz₁_not_sph : z₁ ∉ Metric.sphere (0 : E2) r := by
    intro hs
    have hpos : (0 : EReal) < h z₁ := ereal_zero_lt_add_neg_iff.mpr (hsph z₁ hs)
    exact lt_asymm hh₁_lt hpos
  have hz₁_ball : z₁ ∈ Metric.ball (0 : E2) r := by
    rw [Metric.mem_closedBall] at hz₁_cb
    rw [Metric.mem_sphere] at hz₁_not_sph
    rw [Metric.mem_ball]
    exact lt_of_le_of_ne hz₁_cb hz₁_not_sph
  have hz₁_ne_top : u z₁ ≠ ⊤ := ne_top_of_lt hz₁_lt
  refine ⟨z₁, hz₁_ball, hz₁_lt, ?_⟩
  rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ E2) hbot hz₁_ne_top]
  intro z' hz'_ne_top
  by_cases hzz : z' = z₁
  · subst hzz; simp
  have hdist_pos : 0 < ‖z' - z₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzz)
  have hrad_pos : 0 < r - ‖z₁‖ := by
    rw [Metric.mem_ball, dist_zero_right] at hz₁_ball
    linarith
  set t : ℝ := min 1 ((r - ‖z₁‖) / ‖z' - z₁‖)
  have ht_pos : 0 < t := lt_min one_pos (div_pos hrad_pos hdist_pos)
  have ht_le_one : t ≤ 1 := min_le_left _ _
  have ht_le_div : t ≤ (r - ‖z₁‖) / ‖z' - z₁‖ := min_le_right _ _
  let zt : E2 := (1 - t) • z₁ + t • z'
  have hzt_eq : zt = z₁ + t • (z' - z₁) := by
    dsimp [zt]; module
  have hzt_cb : zt ∈ Metric.closedBall (0 : E2) r := by
    rw [Metric.mem_closedBall, dist_zero_right, hzt_eq]
    have hmul : t * ‖z' - z₁‖ ≤ r - ‖z₁‖ := (le_div_iff₀ hdist_pos).mp ht_le_div
    calc ‖z₁ + t • (z' - z₁)‖ ≤ ‖z₁‖ + ‖t • (z' - z₁)‖ := norm_add_le _ _
      _ = ‖z₁‖ + t * ‖z' - z₁‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      _ ≤ r := by linarith
  have hconv_zt : u zt ≤ (((1 - t) * (u z₁).toReal + t * (u z').toReal : ℝ) : EReal) :=
    TauCeti.le_coe_of_convex_epigraph hconv hz₁_ne_top hz'_ne_top
      (sub_nonneg.mpr ht_le_one) ht_pos.le (sub_add_cancel 1 t)
  have hzt_ne_top : u zt ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hconv_zt
  have hmin_zt : h z₁ ≤ h zt := hz₁_min hzt_cb
  have hmin_real : (u z₁).toReal - φ z₁ ≤ (u zt).toReal - φ zt := by
    set r₁ : ℝ := (u z₁).toReal
    set rt : ℝ := (u zt).toReal
    have hr₁ : (r₁ : EReal) = u z₁ := EReal.coe_toReal hz₁_ne_top (hbot z₁)
    have hrt : (rt : EReal) = u zt := EReal.coe_toReal hzt_ne_top (hbot zt)
    have h1 : h z₁ = ((r₁ - φ z₁ : ℝ) : EReal) := by
      dsimp [h]
      rw [← hr₁]; rfl
    have h2 : h zt = ((rt - φ zt : ℝ) : EReal) := by
      dsimp [h]
      rw [← hrt]; rfl
    rw [h1, h2, EReal.coe_le_coe_iff] at hmin_zt
    exact hmin_zt
  have hzt_real : (u zt).toReal ≤ (1 - t) * (u z₁).toReal + t * (u z').toReal := by
    simpa only [EReal.toReal_coe] using
      EReal.toReal_le_toReal hconv_zt (hbot zt) (EReal.coe_ne_top _)
  have hφ_diff : φ zt - φ z₁ = t * inner ℝ (z' - z₁) q := by
    dsimp [φ]
    have : zt - p = (z₁ - p) + t • (z' - z₁) := by rw [hzt_eq]; abel
    rw [this, inner_add_right, inner_smul_right, real_inner_comm q (z' - z₁)]
    ring
  have hcomb : t * ((u z₁).toReal + inner ℝ (z' - z₁) q) ≤ t * (u z').toReal := by
    linarith
  have hfinal := le_of_mul_le_mul_left hcomb ht_pos
  simpa only [innerₗ_apply_apply] using hfinal

/-! ### 2. Hyperboloid dual barrier (Step 1) -/

private theorem hyperboloidDual_supporting_le (x : E2) (z₀ M δ : ℝ) (hM : 0 < M)
    {p z : E2} (hp : p ∈ Metric.ball (0 : E2) 1) (hz : z ∈ Metric.closedBall (0 : E2) 1) :
    (inner ℝ x p - z₀ - M * (1 - ‖p‖ ^ 2).sqrt - δ) +
      inner ℝ (x + (M / (1 - ‖p‖ ^ 2).sqrt) • p) (z - p) ≤
      inner ℝ x z - z₀ - M * (1 - ‖z‖ ^ 2).sqrt - δ := by
  have hp_norm : ‖p‖ < 1 := by rwa [Metric.mem_ball, dist_zero_right] at hp
  have hz_norm : ‖z‖ ≤ 1 := by rwa [Metric.mem_closedBall, dist_zero_right] at hz
  have h1p : 0 < 1 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
  have h1z : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  set s : ℝ := (1 - ‖p‖ ^ 2).sqrt
  set t : ℝ := (1 - ‖z‖ ^ 2).sqrt
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1p
  have hs_sq : s ^ 2 = 1 - ‖p‖ ^ 2 := Real.sq_sqrt h1p.le
  have ht_sq : t ^ 2 = 1 - ‖z‖ ^ 2 := Real.sq_sqrt h1z
  have hcs : inner ℝ p z + s * t ≤ 1 := by
    have hp2 := norm_sq_eq_coords p
    have hz2 := norm_sq_eq_coords z
    have hip := inner_eq_coords p z
    nlinarith [sq_nonneg (p 0 - z 0), sq_nonneg (p 1 - z 1), sq_nonneg (s - t)]
  have hinner_exp : inner ℝ (x + (M / s) • p) (z - p) =
      inner ℝ x z - inner ℝ x p + (M / s) * (inner ℝ p z - ‖p‖ ^ 2) := by
    rw [inner_add_left, inner_sub_right, inner_smul_left, inner_sub_right,
      real_inner_self_eq_norm_sq]
    simp only [RCLike.conj_to_real]
  rw [hinner_exp]
  have hkey : (M / s) * (inner ℝ p z - ‖p‖ ^ 2) ≤ M * (s - t) := by
    have hmul : M * (inner ℝ p z - ‖p‖ ^ 2) ≤ M * (s - t) * s := by
      have : inner ℝ p z - ‖p‖ ^ 2 ≤ (s - t) * s := by nlinarith
      nlinarith
    exact (div_mul_eq_mul_div M s _).symm ▸ (div_le_iff₀ hs_pos).mpr (by linarith)
  linarith

private theorem hyperboloidDual_grad_injOn (x : E2) {M : ℝ} (hM : 0 < M) :
    Set.InjOn (fun z : E2 ↦ x + (M / (1 - ‖z‖ ^ 2).sqrt) • z) (Metric.ball 0 1) := by
  intro z₁ hz₁ z₂ hz₂ hEq
  have h1 : ‖z₁‖ < 1 := by rwa [Metric.mem_ball, dist_zero_right] at hz₁
  have h2 : ‖z₂‖ < 1 := by rwa [Metric.mem_ball, dist_zero_right] at hz₂
  have h1p : 0 < 1 - ‖z₁‖ ^ 2 := by nlinarith [norm_nonneg z₁]
  have h2p : 0 < 1 - ‖z₂‖ ^ 2 := by nlinarith [norm_nonneg z₂]
  set s₁ : ℝ := (1 - ‖z₁‖ ^ 2).sqrt
  set s₂ : ℝ := (1 - ‖z₂‖ ^ 2).sqrt
  have hs₁ : 0 < s₁ := Real.sqrt_pos.mpr h1p
  have hs₂ : 0 < s₂ := Real.sqrt_pos.mpr h2p
  have hsmul : (M / s₁) • z₁ = (M / s₂) • z₂ := add_left_cancel hEq
  have hnorm : ‖(M / s₁) • z₁‖ ^ 2 = ‖(M / s₂) • z₂‖ ^ 2 := by rw [hsmul]
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_pos hM hs₁).le,
    Real.norm_of_nonneg (div_pos hM hs₂).le, mul_pow, mul_pow, div_pow, div_pow,
    Real.sq_sqrt h1p.le, Real.sq_sqrt h2p.le] at hnorm
  have hsq : ‖z₁‖ ^ 2 = ‖z₂‖ ^ 2 := by
    have hcross : M ^ 2 * ‖z₁‖ ^ 2 * (1 - ‖z₂‖ ^ 2) = M ^ 2 * ‖z₂‖ ^ 2 * (1 - ‖z₁‖ ^ 2) := by
      have h' : M ^ 2 * ‖z₁‖ ^ 2 / (1 - ‖z₁‖ ^ 2) = M ^ 2 * ‖z₂‖ ^ 2 / (1 - ‖z₂‖ ^ 2) := by
        simpa [div_mul_eq_mul_div] using hnorm
      exact (div_eq_div_iff h1p.ne' h2p.ne').mp h'
    nlinarith [sq_pos_of_pos hM]
  have hs_eq : s₁ = s₂ := by dsimp [s₁, s₂]; rw [hsq]
  rw [hs_eq] at hsmul
  exact smul_right_injective E2 (div_pos hM hs₂).ne' hsmul

private noncomputable def hyperboloidDualGradDeriv (M : ℝ) (z : E2) : E2 →L[ℝ] E2 :=
  let s : ℝ := (1 - ‖z‖ ^ 2).sqrt
  (M / s) • ContinuousLinearMap.id ℝ E2 +
    ((M / s ^ 3) • innerSL ℝ z).smulRight z

private theorem hyperboloidDual_grad_hasFDerivAt (x : E2) (M : ℝ) {z : E2}
    (hz : z ∈ Metric.ball (0 : E2) 1) :
    HasFDerivAt (fun y : E2 ↦ x + (M / (1 - ‖y‖ ^ 2).sqrt) • y)
      (hyperboloidDualGradDeriv M z) z := by
  have hz_norm : ‖z‖ < 1 := by rwa [Metric.mem_ball, dist_zero_right] at hz
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  set s : ℝ := (1 - ‖z‖ ^ 2).sqrt
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1z
  have h_nsq : HasFDerivAt (fun y : E2 ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) z := by
    have hinner := (hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)
    have heq : (fun t : E2 ↦ inner ℝ (id t) (id t)) = fun y : E2 ↦ ‖y‖ ^ 2 := by
      ext y; exact real_inner_self_eq_norm_sq y
    rw [heq] at hinner
    convert hinner using 1
    ext h
    simp only [smul_apply, innerSL_apply_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, fderivInnerCLM_apply,
      ContinuousLinearMap.prod_apply, id_eq, real_inner_comm h z]
    ring
  have h_one_sub : HasFDerivAt (fun y : E2 ↦ 1 - ‖y‖ ^ 2) ((-2 : ℝ) • innerSL ℝ z) z := by
    have hsub := (hasFDerivAt_const (1 : ℝ) z).sub h_nsq
    convert hsub using 1
    ext h
    simp
  have h_sqrt : HasFDerivAt (fun y : E2 ↦ (1 - ‖y‖ ^ 2).sqrt)
      ((-(1 / s)) • innerSL ℝ z) z := by
    have hcomp := (Real.hasDerivAt_sqrt h1z.ne').comp_hasFDerivAt z h_one_sub
    have heq_f : ((fun t : ℝ ↦ t.sqrt) ∘ fun y : E2 ↦ 1 - ‖y‖ ^ 2) =
        fun y : E2 ↦ (1 - ‖y‖ ^ 2).sqrt := rfl
    rw [heq_f] at hcomp
    refine hcomp.congr_fderiv ?_
    rw [smul_smul]
    congr 1
    field_simp [hs_pos.ne']
    ring
  have h_coeff : HasFDerivAt (fun y : E2 ↦ M / (1 - ‖y‖ ^ 2).sqrt)
      ((M / s ^ 3) • innerSL ℝ z) z := by
    have hinv := (hasDerivAt_inv hs_pos.ne').comp_hasFDerivAt z h_sqrt
    have hmul := hinv.const_mul M
    have heq : (fun y : E2 ↦ M * ((fun t : ℝ ↦ t⁻¹) ∘ fun y : E2 ↦ (1 - ‖y‖ ^ 2).sqrt) y) =
        fun y : E2 ↦ M / (1 - ‖y‖ ^ 2).sqrt := by
      ext y; exact (div_eq_mul_inv _ _).symm
    rw [heq] at hmul
    refine hmul.congr_fderiv ?_
    rw [smul_smul, smul_smul]
    congr 1
    field_simp [hs_pos.ne']
  have h_prod := h_coeff.smul (hasFDerivAt_id z)
  have h_add := (hasFDerivAt_const x z).add h_prod
  have h_add' : HasFDerivAt (fun y : E2 ↦ x + (M / (1 - ‖y‖ ^ 2).sqrt) • y)
      (0 + ((M / s) • ContinuousLinearMap.id ℝ E2 + ((M / s ^ 3) • innerSL ℝ z).smulRight z)) z :=
    h_add
  refine h_add'.congr_fderiv ?_
  rw [zero_add]
  rfl

private theorem hyperboloidDual_grad_det (M : ℝ) {z : E2} (hz : z ∈ Metric.ball (0 : E2) 1) :
    (hyperboloidDualGradDeriv M z).det = M ^ 2 / (1 - ‖z‖ ^ 2) ^ 2 := by
  have hz_norm : ‖z‖ < 1 := by rwa [Metric.mem_ball, dist_zero_right] at hz
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  set s : ℝ := (1 - ‖z‖ ^ 2).sqrt
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1z
  have hs_sq : s ^ 2 = 1 - ‖z‖ ^ 2 := Real.sq_sqrt h1z.le
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hdet : (hyperboloidDualGradDeriv M z).det =
      (LinearMap.toMatrix b b (hyperboloidDualGradDeriv M z).toLinearMap).det :=
    (LinearMap.det_toMatrix b (hyperboloidDualGradDeriv M z).toLinearMap).symm
  rw [hdet, Matrix.det_fin_two]
  have hentry (i j : Fin 2) :
      LinearMap.toMatrix b b (hyperboloidDualGradDeriv M z).toLinearMap i j =
        (if i = j then M / s else 0) + (M / s ^ 3) * z j * z i := by
    rw [LinearMap.toMatrix_apply]
    simp only [b, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe, hyperboloidDualGradDeriv,
      add_apply, smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.basisFun_apply]
    have hinner_ej : inner ℝ z (EuclideanSpace.single j (1 : ℝ)) = z j := by
      rw [EuclideanSpace.inner_single_right]; simp
    have hsingle_ij : (EuclideanSpace.single j (1 : ℝ) : E2) i = if i = j then 1 else 0 := by
      by_cases hij : i = j
      · subst hij; simp [EuclideanSpace.single]
      · simp [EuclideanSpace.single, hij]
    rw [hinner_ej, hsingle_ij]
    split_ifs <;> ring
  rw [hentry 0 0, hentry 1 1, hentry 0 1, hentry 1 0]
  simp only [↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, zero_add]
  have hcoords : z 0 ^ 2 + z 1 ^ 2 = ‖z‖ ^ 2 := (norm_sq_eq_coords z).symm
  have hs4 : s ^ 4 = (1 - ‖z‖ ^ 2) ^ 2 := by
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = (1 - ‖z‖ ^ 2) ^ 2 := by rw [hs_sq]
  rw [← hs4]
  have hpoly : (s ^ 2 + z 0 ^ 2) * (s ^ 2 + z 1 ^ 2) - z 0 ^ 2 * z 1 ^ 2 = s ^ 2 := by
    linear_combination s ^ 2 * (hs_sq + hcoords)
  field_simp [hs_pos.ne']
  linear_combination M ^ 2 * hpoly

/-- **Hyperboloid dual barrier (subgradient-image form, Step 1).** If the volume of the subgradient
image of a proper lower semicontinuous convex function `uMinus : ℝ² → EReal` on measurable subsets
of the open unit disk is bounded above by `(C * (1 - ‖y‖ ^ 2) ^ 2)⁻¹ dy`, and `uMinus` dominates
the affine function `y ↦ ⟪x, y⟫ - z₀` on the unit circle, then `uMinus` dominates the dual
hyperboloid barrier `y ↦ ⟪x, y⟫ - z₀ - C⁻¹.sqrt * (1 - ‖y‖ ^ 2).sqrt` on the closed unit disk. -/
theorem le_add_hyperboloidDual_of_subgradientImage_le
    {uMinus : EuclideanSpace ℝ (Fin 2) → EReal} {C : ℝ}
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | uMinus p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous uMinus) (hbot : ∀ z, uMinus z ≠ ⊥)
    (hC : 0 < C)
    (hMA : ∀ S : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet S → S ⊆ Metric.ball 0 1 →
      MeasureTheory.volume
          (TauCeti.subgradientImage (innerₗ (EuclideanSpace ℝ (Fin 2))) uMinus S) ≤
        ∫⁻ y in S, ENNReal.ofReal ((C * (1 - ‖y‖ ^ 2) ^ 2)⁻¹) ∂MeasureTheory.volume)
    (x : EuclideanSpace ℝ (Fin 2)) (z₀ : ℝ)
    (hsph : ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ((inner ℝ x y - z₀ : ℝ) : EReal) ≤ uMinus y)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ Metric.closedBall 0 1) :
    ((inner ℝ x y - z₀ - C⁻¹.sqrt * (1 - ‖y‖ ^ 2).sqrt : ℝ) : EReal) ≤ uMinus y := by
  by_cases hysph : y ∈ Metric.sphere (0 : E2) 1
  · have hyn : ‖y‖ = 1 := by rwa [Metric.mem_sphere, dist_zero_right] at hysph
    have h1 : 1 - ‖y‖ ^ 2 = 0 := by rw [hyn]; norm_num
    simpa [h1] using hsph y hysph
  have hy_ball : y ∈ Metric.ball (0 : E2) 1 := by
    rw [Metric.mem_closedBall] at hy
    rw [Metric.mem_sphere] at hysph
    rw [Metric.mem_ball]
    exact lt_of_le_of_ne hy hysph
  have hpert : ∀ ε > 0, ∀ δ > 0, ∀ z ∈ Metric.ball (0 : E2) 1,
      ((inner ℝ x z - z₀ - ((1 + ε) * C⁻¹.sqrt) * (1 - ‖z‖ ^ 2).sqrt - δ : ℝ) : EReal) ≤
        uMinus z := by
    intro ε hε δ hδ
    set M : ℝ := (1 + ε) * C⁻¹.sqrt
    have hM_pos : 0 < M := mul_pos (by linarith) (Real.sqrt_pos.mpr (inv_pos.mpr hC))
    let w : E2 → ℝ := fun z ↦ inner ℝ x z - z₀ - M * (1 - ‖z‖ ^ 2).sqrt - δ
    let g : E2 → E2 := fun z ↦ x + (M / (1 - ‖z‖ ^ 2).sqrt) • z
    have hw_cont : Continuous w := by
      refine (((continuous_const.inner continuous_id).sub continuous_const).sub ?_).sub
        continuous_const
      exact continuous_const.mul (Real.continuous_sqrt.comp
        (continuous_const.sub (continuous_norm.pow 2)))
    let G : Set E2 := Metric.ball (0 : E2) 1 ∩ {z | uMinus z < (w z : EReal)}
    have hG_sub_ball : G ⊆ Metric.ball (0 : E2) 1 := Set.inter_subset_left
    have hG_meas : MeasurableSet G :=
      Metric.isOpen_ball.measurableSet.inter
        (measurableSet_lt hlsc.measurable (EReal.continuous_coe_iff.mpr hw_cont).measurable)
    intro y₀ hy₀
    by_contra hnot
    push Not at hnot
    have hy₀G : y₀ ∈ G := ⟨hy₀, hnot⟩
    let H : Set E2 := Metric.closedBall (0 : E2) 1 ∩
      {z | uMinus z + ((-w z : ℝ) : EReal) ≤ 0}
    have hH_closed : IsClosed H :=
      Metric.isClosed_closedBall.inter
        ((lsc_add_coe hlsc hw_cont.neg).isClosed_preimage 0)
    have hH_comp : IsCompact H :=
      (isCompact_closedBall (0 : E2) 1).of_isClosed_subset hH_closed Set.inter_subset_left
    have hy₀H : y₀ ∈ H :=
      ⟨Metric.ball_subset_closedBall hy₀, ereal_add_neg_le_zero_iff.mpr hnot.le⟩
    obtain ⟨zmax, hzmaxH, hzmax_max⟩ :=
      hH_comp.exists_isMaxOn ⟨y₀, hy₀H⟩ continuous_norm.continuousOn
    have hzmax_norm_lt : ‖zmax‖ < 1 := by
      have hzcb : ‖zmax‖ ≤ 1 := by
        have := hzmaxH.1; rwa [Metric.mem_closedBall, dist_zero_right] at this
      refine lt_of_le_of_ne hzcb (fun heq ↦ ?_)
      have hzsph : zmax ∈ Metric.sphere (0 : E2) 1 := by
        rw [Metric.mem_sphere, dist_zero_right]; exact heq
      have hle : uMinus zmax ≤ (w zmax : EReal) := ereal_add_neg_le_zero_iff.mp hzmaxH.2
      have hwsph : w zmax = inner ℝ x zmax - z₀ - δ := by
        dsimp [w]; rw [heq]; norm_num
      have hlt : (w zmax : EReal) < ((inner ℝ x zmax - z₀ : ℝ) : EReal) := by
        rw [hwsph, EReal.coe_lt_coe_iff]; linarith
      exact not_lt_of_ge (hsph zmax hzsph) (hle.trans_lt hlt)
    have hG_sub_R : G ⊆ Metric.closedBall (0 : E2) ‖zmax‖ := fun z hz ↦ by
      have hzH : z ∈ H :=
        ⟨Metric.ball_subset_closedBall hz.1, ereal_add_neg_le_zero_iff.mpr hz.2.le⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hzmax_max hzH
    have hI_lt_top :
        ∫⁻ z in G, ENNReal.ofReal ((C * (1 - ‖z‖ ^ 2) ^ 2)⁻¹) ∂MeasureTheory.volume < ⊤ :=
      setLIntegral_inv_one_sub_norm_sq_lt_top hC hzmax_norm_lt hG_sub_R
    have hgG_sub : g '' G ⊆ TauCeti.subgradientImage (innerₗ E2) uMinus G := by
      rintro _ ⟨p, hpG, rfl⟩
      have hsph_p : ∀ z ∈ Metric.sphere (0 : E2) 1,
          ((w p + inner ℝ (g p) (z - p) : ℝ) : EReal) < uMinus z := by
        intro z hzs
        have hle_w : w p + inner ℝ (g p) (z - p) ≤ w z :=
          hyperboloidDual_supporting_le x z₀ M δ hM_pos hpG.1
            (Metric.sphere_subset_closedBall hzs)
        have hzn : ‖z‖ = 1 := by rwa [Metric.mem_sphere, dist_zero_right] at hzs
        have hwz : w z = inner ℝ x z - z₀ - δ := by dsimp [w]; rw [hzn]; norm_num
        have hlt_aff : ((w p + inner ℝ (g p) (z - p) : ℝ) : EReal) <
            ((inner ℝ x z - z₀ : ℝ) : EReal) := by
          rw [EReal.coe_lt_coe_iff]; linarith
        exact lt_of_lt_of_le hlt_aff (hsph z hzs)
      obtain ⟨z₁, hz₁_ball, hz₁_lt, hz₁_sub⟩ :=
        exists_mem_ball_mem_subdifferential_of_sphere_gt hconv hlsc hbot one_pos hpG.1
          hpG.2 hsph_p
      have hle_w₁ : w p + inner ℝ (g p) (z₁ - p) ≤ w z₁ :=
        hyperboloidDual_supporting_le x z₀ M δ hM_pos hpG.1
          (Metric.ball_subset_closedBall hz₁_ball)
      have hz₁G : z₁ ∈ G := ⟨hz₁_ball, lt_of_lt_of_le hz₁_lt (EReal.coe_le_coe_iff.mpr hle_w₁)⟩
      exact (TauCeti.mem_subgradientImage_iff (innerₗ E2)).mpr ⟨z₁, hz₁G, hz₁_sub⟩
    have hvol_gG : MeasureTheory.volume (g '' G) =
        ENNReal.ofReal ((1 + ε) ^ 2) *
          ∫⁻ z in G, ENNReal.ofReal ((C * (1 - ‖z‖ ^ 2) ^ 2)⁻¹) ∂MeasureTheory.volume := by
      have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
        MeasureTheory.volume hG_meas
        (fun z hz ↦ (hyperboloidDual_grad_hasFDerivAt x M (hG_sub_ball hz)).hasFDerivWithinAt)
        ((hyperboloidDual_grad_injOn x hM_pos).mono hG_sub_ball)
        (fun _ ↦ (1 : ℝ≥0∞))
      simp only [MeasureTheory.setLIntegral_one, mul_one] at hjac
      rw [hjac, ← MeasureTheory.lintegral_const_mul _ (by fun_prop)]
      refine MeasureTheory.setLIntegral_congr_fun hG_meas (fun z hz ↦ ?_)
      have hz_norm : ‖z‖ < 1 := by
        have := hG_sub_ball hz; rwa [Metric.mem_ball, dist_zero_right] at this
      have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      rw [hyperboloidDual_grad_det M (hG_sub_ball hz)]
      have hdet_eq : M ^ 2 / (1 - ‖z‖ ^ 2) ^ 2 =
          (1 + ε) ^ 2 * (C * (1 - ‖z‖ ^ 2) ^ 2)⁻¹ := by
        dsimp [M]
        rw [mul_pow, Real.sq_sqrt (inv_pos.mpr hC).le, mul_inv, div_eq_mul_inv]
        ring
      rw [hdet_eq, abs_of_nonneg (by positivity), ENNReal.ofReal_mul (by positivity)]
    set I := ∫⁻ z in G, ENNReal.ofReal ((C * (1 - ‖z‖ ^ 2) ^ 2)⁻¹) ∂MeasureTheory.volume
    have hI_le : ENNReal.ofReal ((1 + ε) ^ 2) * I ≤ I := by
      calc ENNReal.ofReal ((1 + ε) ^ 2) * I
          = MeasureTheory.volume (g '' G) := hvol_gG.symm
        _ ≤ MeasureTheory.volume (TauCeti.subgradientImage (innerₗ E2) uMinus G) :=
            measure_mono hgG_sub
        _ ≤ I := hMA G hG_meas hG_sub_ball
    have hI_zero : I = 0 := by
      by_contra hIne
      have h1lt : (1 : ℝ≥0∞) < ENNReal.ofReal ((1 + ε) ^ 2) := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by nlinarith)
      have hlt : I < ENNReal.ofReal ((1 + ε) ^ 2) * I := by
        rw [mul_comm]
        simpa only [mul_one] using ENNReal.mul_lt_mul_right hIne hI_lt_top.ne h1lt
      exact not_lt_of_ge hI_le hlt
    have hMA_G_zero :
        MeasureTheory.volume (TauCeti.subgradientImage (innerₗ E2) uMinus G) = 0 :=
      le_antisymm ((hMA G hG_meas hG_sub_ball).trans_eq hI_zero) bot_le
    have hy₀_ne_top : uMinus y₀ ≠ ⊤ := ne_top_of_lt hnot
    have hlt_real : (uMinus y₀).toReal < w y₀ := by
      have hcoe : ((uMinus y₀).toReal : EReal) = uMinus y₀ :=
        EReal.coe_toReal hy₀_ne_top (hbot y₀)
      rw [← hcoe, EReal.coe_lt_coe_iff] at hnot
      exact hnot
    set δ₀ : ℝ := w y₀ - (uMinus y₀).toReal
    have hδ₀ : 0 < δ₀ := sub_pos.mpr hlt_real
    set ρ : ℝ := δ₀ / 5
    have hρ : 0 < ρ := by positivity
    have hball_sub : Metric.ball (g y₀) ρ ⊆ TauCeti.subgradientImage (innerₗ E2) uMinus G := by
      intro q hq
      set ξ : E2 := q - g y₀
      have hξ_norm : ‖ξ‖ < ρ := by
        simpa [ξ, Metric.mem_ball, dist_eq_norm] using hq
      have hq_eq : q = g y₀ + ξ := by dsimp [ξ]; abel
      have hbound : ∀ z ∈ Metric.closedBall (0 : E2) 1,
          (w y₀ - δ₀ / 2) + inner ℝ q (z - y₀) < w z := by
        intro z hz
        have hsup := hyperboloidDual_supporting_le x z₀ M δ hM_pos hy₀ hz
        have hzn : ‖z‖ ≤ 1 := by rwa [Metric.mem_closedBall, dist_zero_right] at hz
        have hy₀n : ‖y₀‖ < 1 := by rwa [Metric.mem_ball, dist_zero_right] at hy₀
        have hdiff_le : ‖z - y₀‖ ≤ 2 := by
          calc ‖z - y₀‖ ≤ ‖z‖ + ‖y₀‖ := norm_sub_le z y₀
            _ ≤ 2 := by linarith
        have hξ_inner : inner ℝ ξ (z - y₀) ≤ ‖ξ‖ * 2 :=
          (real_inner_le_norm ξ (z - y₀)).trans
            (mul_le_mul_of_nonneg_left hdiff_le (norm_nonneg ξ))
        have hsup' : w y₀ + inner ℝ (g y₀) (z - y₀) ≤ w z := hsup
        have hρ_def : ρ = δ₀ / 5 := rfl
        rw [hq_eq, inner_add_left]
        linarith
      have hpt' : uMinus y₀ < ((w y₀ - δ₀ / 2 : ℝ) : EReal) := by
        rw [← EReal.coe_toReal hy₀_ne_top (hbot y₀), EReal.coe_lt_coe_iff]
        dsimp [δ₀]; linarith
      have hsph' : ∀ z ∈ Metric.sphere (0 : E2) 1,
          (((w y₀ - δ₀ / 2) + inner ℝ q (z - y₀) : ℝ) : EReal) < uMinus z := by
        intro z hzs
        have hlt_w := hbound z (Metric.sphere_subset_closedBall hzs)
        have hzn : ‖z‖ = 1 := by rwa [Metric.mem_sphere, dist_zero_right] at hzs
        have hwz : w z = inner ℝ x z - z₀ - δ := by dsimp [w]; rw [hzn]; norm_num
        have hlt_aff : (((w y₀ - δ₀ / 2) + inner ℝ q (z - y₀) : ℝ) : EReal) <
            ((inner ℝ x z - z₀ : ℝ) : EReal) := by
          rw [EReal.coe_lt_coe_iff]; linarith
        exact lt_of_lt_of_le hlt_aff (hsph z hzs)
      obtain ⟨z₁, hz₁_ball, hz₁_lt, hz₁_sub⟩ :=
        exists_mem_ball_mem_subdifferential_of_sphere_gt hconv hlsc hbot one_pos hy₀ hpt' hsph'
      have hz₁_lt_w : uMinus z₁ < (w z₁ : EReal) :=
        lt_trans hz₁_lt (EReal.coe_lt_coe_iff.mpr
          (hbound z₁ (Metric.ball_subset_closedBall hz₁_ball)))
      exact (TauCeti.mem_subgradientImage_iff (innerₗ E2)).mpr ⟨z₁, ⟨hz₁_ball, hz₁_lt_w⟩, hz₁_sub⟩
    have hvol_pos : 0 < MeasureTheory.volume (Metric.ball (g y₀) ρ) :=
      Metric.measure_ball_pos MeasureTheory.volume (g y₀) hρ
    exact not_lt_of_ge (hMA_G_zero ▸ measure_mono hball_sub) hvol_pos
  by_cases hy_top : uMinus y = ⊤
  · rw [hy_top]; exact le_top
  rw [← EReal.coe_toReal hy_top (hbot y), EReal.coe_le_coe_iff]
  by_contra hlt
  push Not at hlt
  set s0 : ℝ := C⁻¹.sqrt * (1 - ‖y‖ ^ 2).sqrt
  set gap : ℝ := (inner ℝ x y - z₀ - s0) - (uMinus y).toReal
  have hgap : 0 < gap := sub_pos.mpr hlt
  have hs0 : 0 ≤ s0 := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  set δ : ℝ := gap / 3
  set ε : ℝ := gap / (3 * (s0 + 1))
  have hδ : 0 < δ := by positivity
  have hε : 0 < ε := by positivity
  have hstep := hpert ε hε δ hδ y hy_ball
  rw [← EReal.coe_toReal hy_top (hbot y), EReal.coe_le_coe_iff] at hstep
  have hεs0 : ε * s0 < gap / 3 := by
    dsimp [ε]
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
    nlinarith
  have hstep' : inner ℝ x y - z₀ - s0 - ε * s0 - δ ≤ (uMinus y).toReal := by
    have : ((1 + ε) * C⁻¹.sqrt) * (1 - ‖y‖ ^ 2).sqrt = s0 + ε * s0 := by dsimp [s0]; ring
    linarith
  have hgap_def : gap = inner ℝ x y - z₀ - s0 - (uMinus y).toReal := rfl
  have hδ_def : δ = gap / 3 := rfl
  linarith

/-- **Hyperboloid dual barrier (Aleksandrov Monge–Ampère form, Step 1).** Under the same hypotheses
as `le_add_hyperboloidDual_of_subgradientImage_le`, stated in terms of `TauCeti.mongeAmpereMeasure`
together with the essential-smoothness hypothesis `hsub_int` that `uMinus` has no subgradients on
the boundary of its effective domain. -/
theorem le_add_hyperboloidDual_of_sphere_le
    {uMinus : EuclideanSpace ℝ (Fin 2) → EReal} {C : ℝ}
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | uMinus p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous uMinus) (hbot : ∀ z, uMinus z ≠ ⊥)
    (hsub_int : ∀ z q,
      q ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) uMinus z →
      z ∈ interior {y | uMinus y ≠ ⊤})
    (hC : 0 < C)
    (hMA : ∀ S : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet S → S ⊆ Metric.ball 0 1 →
      TauCeti.mongeAmpereMeasure MeasureTheory.volume uMinus S ≤
        ∫⁻ y in S, ENNReal.ofReal ((C * (1 - ‖y‖ ^ 2) ^ 2)⁻¹) ∂MeasureTheory.volume)
    (x : EuclideanSpace ℝ (Fin 2)) (z₀ : ℝ)
    (hsph : ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ((inner ℝ x y - z₀ : ℝ) : EReal) ≤ uMinus y)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ Metric.closedBall 0 1) :
    ((inner ℝ x y - z₀ - C⁻¹.sqrt * (1 - ‖y‖ ^ 2).sqrt : ℝ) : EReal) ≤ uMinus y :=
  le_add_hyperboloidDual_of_subgradientImage_le hconv hlsc hbot hC
    (fun S hS hSball ↦ by
      rw [volume_subgradientImage_eq_mongeAmpereMeasure hconv hbot hsub_int hS]
      exact hMA S hS hSball)
    x z₀ hsph hy

/-! ### 3. Full hyperbolic Monge–Ampère comparison (Steps 2 and 3) -/

private theorem convexOn_quad_shift {ε : ℝ} (hε : 0 < ε) (η : ℝ) :
    ConvexOn ℝ Set.univ (fun z : E2 ↦ ε * (‖z‖ ^ 2 - 1) - η) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hnorm : ‖a • x + b • y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    have hexp : ‖a • x + b • y‖ ^ 2 =
        a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * inner ℝ x y + b ^ 2 * ‖y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
        inner_smul_left, inner_smul_right]
      simp only [RCLike.conj_to_real]
      ring
    have hdiff : 0 ≤ a * b * ‖x - y‖ ^ 2 := by positivity
    rw [norm_sub_sq_real] at hdiff
    nlinarith [hexp, hab]
  have hmul : ε * ‖a • x + b • y‖ ^ 2 ≤ ε * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hnorm hε.le
  have hrhs : a * (ε * (‖x‖ ^ 2 - 1) - η) + b * (ε * (‖y‖ ^ 2 - 1) - η) =
      ε * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - (a + b) * (ε + η) := by ring
  rw [hrhs, hab]
  linarith

private theorem mem_interior_segment_of_mem_interior {S : Set E2} (hS : Convex ℝ S)
    {y y_in : E2} (hy : y ∈ S) (hy_in : y_in ∈ interior S) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (1 - t) • y + t • y_in ∈ interior S := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y_in hy_in
  have hballS : Metric.ball y_in ρ ⊆ S := hball.trans interior_subset
  refine mem_interior.mpr ⟨Metric.ball ((1 - t) • y + t • y_in) (t * ρ), ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (mul_pos ht0 hρ)⟩
  intro w hw
  set w' : E2 := y_in + t⁻¹ • (w - ((1 - t) • y + t • y_in))
  have hw'_ball : w' ∈ Metric.ball y_in ρ := by
    rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
    have hsub : w' - y_in = t⁻¹ • (w - ((1 - t) • y + t • y_in)) := by dsimp [w']; abel
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_pos.mpr ht0).le]
    calc t⁻¹ * ‖w - ((1 - t) • y + t • y_in)‖ < t⁻¹ * (t * ρ) :=
          mul_lt_mul_of_pos_left hw (inv_pos.mpr ht0)
      _ = ρ := by field_simp [ht0.ne']
  have hw_eq : (1 - t) • y + t • w' = w := by
    dsimp [w']
    rw [smul_add, smul_inv_smul₀ ht0.ne']
    abel
  rw [← hw_eq]
  exact hS hy (hballS hw'_ball) (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)

private theorem le_on_interior_of_hyperbolic_mongeAmpere_comparison
    {uPlus uMinus : E2 → EReal} {C : ℝ}
    (hconvPlus : Convex ℝ {p : E2 × ℝ | uPlus p.1 ≤ (p.2 : EReal)})
    (hlscPlus : LowerSemicontinuous uPlus) (hbotPlus : ∀ z, uPlus z ≠ ⊥)
    (hconvMinus : Convex ℝ {p : E2 × ℝ | uMinus p.1 ≤ (p.2 : EReal)})
    (hlscMinus : LowerSemicontinuous uMinus) (hbotMinus : ∀ z, uMinus z ≠ ⊥)
    (htopMinus : ∀ y, 1 < ‖y‖ → uMinus y = ⊤)
    (hC : 0 < C)
    (hstep1 : ∀ y ∈ Metric.closedBall (0 : E2) 1,
      uPlus y ≤ uMinus y + ((C⁻¹.sqrt * (1 - ‖y‖ ^ 2).sqrt : ℝ) : EReal))
    (hMA_minus : ∀ S : Set E2, MeasurableSet S → S ⊆ Metric.ball 0 1 →
      MeasureTheory.volume (TauCeti.subgradientImage (innerₗ E2) uMinus S) ≤
        ∫⁻ y in S, ENNReal.ofReal ((C * (1 - ‖y‖ ^ 2) ^ 2)⁻¹) ∂MeasureTheory.volume)
    (hMA_plus : ∀ ε > 0, ∀ η : ℝ, ∀ S : Set E2,
      MeasurableSet S → S ⊆ interior {y | uPlus y ≠ ⊤} →
        ∫⁻ y in S, ENNReal.ofReal ((C * (1 - ‖y‖ ^ 2) ^ 2)⁻¹ + 4 * ε ^ 2)
            ∂MeasureTheory.volume ≤
          TauCeti.mongeAmpereMeasure MeasureTheory.volume
            (fun y ↦ uPlus y + ((ε * (‖y‖ ^ 2 - 1) - η : ℝ) : EReal)) S)
    {y₀ : E2} (hy₀ : y₀ ∈ interior {y | uMinus y ≠ ⊤}) :
    uPlus y₀ ≤ uMinus y₀ := by
  have hdom_sub_cb : {y | uMinus y ≠ ⊤} ⊆ Metric.closedBall (0 : E2) 1 := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt
    push Not at hlt
    exact hy (htopMinus y hlt)
  have hint_sub_ball : interior {y | uMinus y ≠ ⊤} ⊆ Metric.ball (0 : E2) 1 := by
    calc interior {y | uMinus y ≠ ⊤} ⊆ interior (Metric.closedBall (0 : E2) 1) :=
          interior_mono hdom_sub_cb
      _ = Metric.ball (0 : E2) 1 := interior_closedBall (0 : E2) one_ne_zero
  have hdom_sub_plus : {y | uMinus y ≠ ⊤} ⊆ {y | uPlus y ≠ ⊤} := by
    intro y hy
    have hle := hstep1 y (hdom_sub_cb hy)
    have hrhs_ne_top : uMinus y + ((C⁻¹.sqrt * (1 - ‖y‖ ^ 2).sqrt : ℝ) : EReal) ≠ ⊤ := by
      rw [← EReal.coe_toReal hy (hbotMinus y), ← EReal.coe_add]
      exact EReal.coe_ne_top _
    exact ne_top_of_le_ne_top hrhs_ne_top hle
  have hint_sub_plus : interior {y | uMinus y ≠ ⊤} ⊆ interior {y | uPlus y ≠ ⊤} :=
    interior_mono hdom_sub_plus
  by_contra hlt_not
  push Not at hlt_not
  have hy₀_ball : y₀ ∈ Metric.ball (0 : E2) 1 := hint_sub_ball hy₀
  have hy₀_norm : ‖y₀‖ < 1 := by rwa [Metric.mem_ball, dist_zero_right] at hy₀_ball
  have hy₀_minus_ne_top : uMinus y₀ ≠ ⊤ := interior_subset hy₀
  have hy₀_plus_ne_top : uPlus y₀ ≠ ⊤ := hdom_sub_plus hy₀_minus_ne_top
  set a : ℝ := (uMinus y₀).toReal
  set b : ℝ := (uPlus y₀).toReal
  have ha_lt_b : a < b := by
    have h1 : (a : EReal) = uMinus y₀ := EReal.coe_toReal hy₀_minus_ne_top (hbotMinus y₀)
    have h2 : (b : EReal) = uPlus y₀ := EReal.coe_toReal hy₀_plus_ne_top (hbotPlus y₀)
    rw [← h1, ← h2, EReal.coe_lt_coe_iff] at hlt_not
    exact hlt_not
  set η : ℝ := (b - a) / 2
  set ε : ℝ := η / 2
  have hη : 0 < η := by positivity
  have hε : 0 < ε := by positivity
  set d : ℝ := min (1 / 2) (C * η ^ 2 / 16)
  have hd_pos : 0 < d := lt_min (by norm_num) (by positivity)
  set r : ℝ := max ((‖y₀‖ + 1) / 2) (1 - d)
  have hy₀_lt_r : ‖y₀‖ < r := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg y₀) hy₀_lt_r
  have hr_lt_one : r < 1 := max_lt (by linarith) (by linarith)
  have hbar_r : C⁻¹.sqrt * (1 - r ^ 2).sqrt < η / 2 := by
    have h1mr : 1 - r ≤ d := by
      have : 1 - d ≤ r := le_max_right _ _
      linarith
    have h1mr2 : 1 - r ^ 2 < C * η ^ 2 / 8 := by
      have hd_le : d ≤ C * η ^ 2 / 16 := min_le_right _ _
      have hfac : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
      nlinarith
    have hprod : C⁻¹ * (1 - r ^ 2) < (η / 2) ^ 2 := by
      have h1 : C⁻¹ * (1 - r ^ 2) < C⁻¹ * (C * η ^ 2 / 8) :=
        mul_lt_mul_of_pos_left h1mr2 (inv_pos.mpr hC)
      have h2 : C⁻¹ * (C * η ^ 2 / 8) = η ^ 2 / 8 := by field_simp [hC.ne']
      nlinarith [sq_pos_of_pos hη]
    rw [← Real.sqrt_mul (inv_pos.mpr hC).le]
    calc (C⁻¹ * (1 - r ^ 2)).sqrt < ((η / 2) ^ 2).sqrt :=
          Real.sqrt_lt_sqrt (mul_nonneg (inv_pos.mpr hC).le (by nlinarith)) hprod
      _ = η / 2 := Real.sqrt_sq (by positivity)
  let φ : E2 → ℝ := fun z ↦ ε * (‖z‖ ^ 2 - 1) - η
  let v : E2 → EReal := fun z ↦ uPlus z + (φ z : EReal)
  have hφ_cont : Continuous φ :=
    (continuous_const.mul ((continuous_norm.pow 2).sub continuous_const)).sub continuous_const
  have hv_lsc : LowerSemicontinuous v := lsc_add_coe hlscPlus hφ_cont
  have hv_conv : Convex ℝ {p : E2 × ℝ | v p.1 ≤ (p.2 : EReal)} :=
    convex_epigraph_add_coe hconvPlus (convexOn_quad_shift hε η)
  have hv_bot : ∀ z, v z ≠ ⊥ := fun z ↦ by
    dsimp [v]
    cases h : uPlus z using EReal.rec with
    | bot => exact (hbotPlus z h).elim
    | top => simp
    | coe c => rw [← EReal.coe_add]; exact EReal.coe_ne_bot _
  have hv_dom : {z | v z ≠ ⊤} = {z | uPlus z ≠ ⊤} := by
    ext z
    dsimp [v]
    cases h : uPlus z using EReal.rec with
    | bot => simp
    | top => simp
    | coe c => rw [← EReal.coe_add]; simp
  let G : Set E2 := Metric.ball (0 : E2) 1 ∩ {z | uMinus z < v z}
  let G₁ : Set E2 := G ∩ interior {z | uPlus z ≠ ⊤}
  have hG_meas : MeasurableSet G :=
    Metric.isOpen_ball.measurableSet.inter (measurableSet_lt hlscMinus.measurable hv_lsc.measurable)
  have hG₁_meas : MeasurableSet G₁ := hG_meas.inter isOpen_interior.measurableSet
  have hv_lt_annulus : ∀ z ∈ Metric.closedBall (0 : E2) 1, r ≤ ‖z‖ → uMinus z ≠ ⊤ →
      v z < uMinus z := by
    intro z hz hzr hzm
    have hzp : uPlus z ≠ ⊤ := hdom_sub_plus hzm
    have hzn : ‖z‖ ≤ 1 := by rwa [Metric.mem_closedBall, dist_zero_right] at hz
    have h1mz : 1 - ‖z‖ ^ 2 ≤ 1 - r ^ 2 := by nlinarith
    have hbar_z : C⁻¹.sqrt * (1 - ‖z‖ ^ 2).sqrt < η / 2 :=
      lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1mz) (Real.sqrt_nonneg _)) hbar_r
    have hstep_z := hstep1 z hz
    rw [← EReal.coe_toReal hzp (hbotPlus z), ← EReal.coe_toReal hzm (hbotMinus z),
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hstep_z
    have hφ_le : φ z ≤ -η := by
      dsimp [φ]
      have hsq : ‖z‖ ^ 2 - 1 ≤ 0 := by nlinarith [norm_nonneg z]
      nlinarith
    dsimp [v]
    rw [← EReal.coe_toReal hzp (hbotPlus z), ← EReal.coe_toReal hzm (hbotMinus z),
      ← EReal.coe_add, EReal.coe_lt_coe_iff]
    linarith
  have hG_sub_r : G ⊆ Metric.ball (0 : E2) r := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right]
    by_contra hge
    push Not at hge
    have hzm : uMinus z ≠ ⊤ := ne_top_of_lt hz.2
    exact not_lt_of_ge (hv_lt_annulus z (Metric.ball_subset_closedBall hz.1) hge hzm).le hz.2
  have hG_diff_null : MeasureTheory.volume (G \ G₁) = 0 := by
    have hsub_fr : G \ G₁ ⊆ frontier {z | uPlus z ≠ ⊤} := by
      rintro z ⟨hzG, hznot⟩
      have hzm : uMinus z ≠ ⊤ := ne_top_of_lt hzG.2
      have hzp : z ∈ {z | uPlus z ≠ ⊤} := hdom_sub_plus hzm
      have hnot_int : z ∉ interior {z | uPlus z ≠ ⊤} := fun hi ↦ hznot ⟨hzG, hi⟩
      exact ⟨subset_closure hzp, hnot_int⟩
    exact measure_mono_null hsub_fr
      ((TauCeti.convex_setOf_ne_top hconvPlus).addHaar_frontier MeasureTheory.volume)
  have hG_ae_eq : (G : Set E2) =ᵐ[MeasureTheory.volume] G₁ := by
    refine MeasureTheory.ae_eq_set.mpr ⟨hG_diff_null, ?_⟩
    rw [Set.sdiff_eq_empty.mpr Set.inter_subset_left, measure_empty]
  have hsub_img : TauCeti.subgradientImage (innerₗ E2) v G₁ ⊆
      TauCeti.subgradientImage (innerₗ E2) uMinus G := by
    intro q hq
    obtain ⟨p, hpG₁, hqp⟩ := (TauCeti.mem_subgradientImage_iff (innerₗ E2)).mp hq
    have hp_ball_r : p ∈ Metric.ball (0 : E2) r := hG_sub_r hpG₁.1
    have hvp_ne_top : v p ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ E2) hqp
    set vp : ℝ := (v p).toReal
    have hvp_eq : (vp : EReal) = v p := EReal.coe_toReal hvp_ne_top (hv_bot p)
    have hpt : uMinus p < (vp : EReal) := hvp_eq.symm ▸ hpG₁.1.2
    have haff_le_v : ∀ z : E2, ((vp + inner ℝ q (z - p) : ℝ) : EReal) ≤ v z := by
      intro z
      have hsub := TauCeti.add_le_of_mem_subdifferential (innerₗ E2) hqp z
      rw [← hvp_eq, ← EReal.coe_add] at hsub
      simpa only [innerₗ_apply_apply, real_inner_comm (z - p) q] using hsub
    have hsph_r : ∀ z ∈ Metric.sphere (0 : E2) r,
        ((vp + inner ℝ q (z - p) : ℝ) : EReal) < uMinus z := by
      intro z hzs
      by_cases hzm : uMinus z = ⊤
      · rw [hzm]; exact EReal.coe_lt_top _
      · have hzn : ‖z‖ = r := by rwa [Metric.mem_sphere, dist_zero_right] at hzs
        have hzcb : z ∈ Metric.closedBall (0 : E2) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right, hzn]; exact hr_lt_one.le
        exact lt_of_le_of_lt (haff_le_v z) (hv_lt_annulus z hzcb hzn.ge hzm)
    obtain ⟨z₁, hz₁_r, hz₁_lt, hz₁_sub⟩ :=
      exists_mem_ball_mem_subdifferential_of_sphere_gt hconvMinus hlscMinus hbotMinus
        hr_pos hp_ball_r hpt hsph_r
    have hz₁_ball : z₁ ∈ Metric.ball (0 : E2) 1 :=
      Metric.ball_subset_ball hr_lt_one.le hz₁_r
    have hz₁G : z₁ ∈ G := ⟨hz₁_ball, lt_of_lt_of_le hz₁_lt (haff_le_v z₁)⟩
    exact (TauCeti.mem_subgradientImage_iff (innerₗ E2)).mpr ⟨z₁, hz₁G, hz₁_sub⟩
  set I := ∫⁻ z in G₁, ENNReal.ofReal ((C * (1 - ‖z‖ ^ 2) ^ 2)⁻¹) ∂MeasureTheory.volume
  have hI_lt_top : I < ⊤ :=
    setLIntegral_inv_one_sub_norm_sq_lt_top hC hr_lt_one
      (Set.inter_subset_left.trans (hG_sub_r.trans Metric.ball_subset_closedBall))
  have hchain : I + ENNReal.ofReal (4 * ε ^ 2) * MeasureTheory.volume G₁ ≤ I := by
    have hsplit : I + ENNReal.ofReal (4 * ε ^ 2) * MeasureTheory.volume G₁ =
        ∫⁻ z in G₁, ENNReal.ofReal ((C * (1 - ‖z‖ ^ 2) ^ 2)⁻¹ + 4 * ε ^ 2)
          ∂MeasureTheory.volume := by
      rw [← MeasureTheory.setLIntegral_const G₁ (ENNReal.ofReal (4 * ε ^ 2)),
        ← MeasureTheory.lintegral_add_right _ measurable_const]
      refine MeasureTheory.setLIntegral_congr_fun hG₁_meas (fun z hz ↦ ?_)
      have hz_norm : ‖z‖ < 1 := by
        have := hz.1.1; rwa [Metric.mem_ball, dist_zero_right] at this
      have hden_pos : 0 < C * (1 - ‖z‖ ^ 2) ^ 2 := by
        have : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
        positivity
      rw [ENNReal.ofReal_add (inv_pos.mpr hden_pos).le (by positivity)]
    have hMA_v : TauCeti.mongeAmpereMeasure MeasureTheory.volume v G₁ =
        MeasureTheory.volume (TauCeti.subgradientImage (innerₗ E2) v G₁) := by
      rw [TauCeti.mongeAmpereMeasure_apply MeasureTheory.volume hv_conv hv_bot
        (Measure.AbsolutelyContinuous.rfl (μ := MeasureTheory.volume)) hG₁_meas, hv_dom,
        Set.inter_eq_left.mpr Set.inter_subset_right]
    calc I + ENNReal.ofReal (4 * ε ^ 2) * MeasureTheory.volume G₁
        = ∫⁻ z in G₁, ENNReal.ofReal ((C * (1 - ‖z‖ ^ 2) ^ 2)⁻¹ + 4 * ε ^ 2)
            ∂MeasureTheory.volume := hsplit
      _ ≤ TauCeti.mongeAmpereMeasure MeasureTheory.volume v G₁ :=
          hMA_plus ε hε η G₁ hG₁_meas Set.inter_subset_right
      _ = MeasureTheory.volume (TauCeti.subgradientImage (innerₗ E2) v G₁) := hMA_v
      _ ≤ MeasureTheory.volume (TauCeti.subgradientImage (innerₗ E2) uMinus G) :=
          measure_mono hsub_img
      _ ≤ ∫⁻ z in G, ENNReal.ofReal ((C * (1 - ‖z‖ ^ 2) ^ 2)⁻¹) ∂MeasureTheory.volume :=
          hMA_minus G hG_meas Set.inter_subset_left
      _ = I := MeasureTheory.setLIntegral_congr hG_ae_eq
  have hvol_G₁_zero : MeasureTheory.volume G₁ = 0 := by
    have hmul_zero : ENNReal.ofReal (4 * ε ^ 2) * MeasureTheory.volume G₁ = 0 := by
      by_contra hne
      have hlt : I < I + ENNReal.ofReal (4 * ε ^ 2) * MeasureTheory.volume G₁ :=
        ENNReal.lt_add_right hI_lt_top.ne hne
      exact not_lt_of_ge hchain hlt
    have hcoef_ne : ENNReal.ofReal (4 * ε ^ 2) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    exact (mul_eq_zero.mp hmul_zero).resolve_left hcoef_ne
  have hcont_minus : ContinuousAt (fun z ↦ (uMinus z).toReal) y₀ := by
    have hconv_int : ConvexOn ℝ (interior {z | uMinus z ≠ ⊤}) (fun z ↦ (uMinus z).toReal) :=
      (TauCeti.convexOn_toReal hconvMinus hbotMinus).subset interior_subset
        (TauCeti.convex_setOf_ne_top hconvMinus).interior
    exact (hconv_int.continuousOn isOpen_interior).continuousAt (isOpen_interior.mem_nhds hy₀)
  have hcont_plus : ContinuousAt (fun z ↦ (uPlus z).toReal) y₀ := by
    have hconv_int : ConvexOn ℝ (interior {z | uPlus z ≠ ⊤}) (fun z ↦ (uPlus z).toReal) :=
      (TauCeti.convexOn_toReal hconvPlus hbotPlus).subset interior_subset
        (TauCeti.convex_setOf_ne_top hconvPlus).interior
    exact (hconv_int.continuousOn isOpen_interior).continuousAt
      (isOpen_interior.mem_nhds (hint_sub_plus hy₀))
  have hdiff_cont : ContinuousAt (fun z ↦ (uPlus z).toReal + φ z - (uMinus z).toReal) y₀ :=
    (hcont_plus.add hφ_cont.continuousAt).sub hcont_minus
  have hdiff_pos : 0 < (uPlus y₀).toReal + φ y₀ - (uMinus y₀).toReal := by
    dsimp [φ]
    have hnorm_sq : 0 ≤ ‖y₀‖ ^ 2 := sq_nonneg ‖y₀‖
    have ha_def : a = (uMinus y₀).toReal := rfl
    have hb_def : b = (uPlus y₀).toReal := rfl
    have hη_def : η = (b - a) / 2 := rfl
    have hε_def : ε = η / 2 := rfl
    nlinarith
  have hev_pos : ∀ᶠ z in 𝓝 y₀, 0 < (uPlus z).toReal + φ z - (uMinus z).toReal :=
    hdiff_cont.eventually (Ioi_mem_nhds hdiff_pos)
  have hev_G₁ : ∀ᶠ z in 𝓝 y₀, z ∈ G₁ := by
    filter_upwards [isOpen_interior.mem_nhds hy₀, hev_pos] with z hz_int hz_pos
    have hzm : uMinus z ≠ ⊤ := interior_subset hz_int
    have hzp : uPlus z ≠ ⊤ := hdom_sub_plus hzm
    refine ⟨⟨hint_sub_ball hz_int, ?_⟩, hint_sub_plus hz_int⟩
    dsimp [v]
    rw [← EReal.coe_toReal hzm (hbotMinus z), ← EReal.coe_toReal hzp (hbotPlus z),
      ← EReal.coe_add, EReal.coe_lt_coe_iff]
    linarith
  obtain ⟨ρ, hρ, hball_G₁⟩ := Metric.eventually_nhds_iff_ball.mp hev_G₁
  have hvol_pos : 0 < MeasureTheory.volume (Metric.ball y₀ ρ) :=
    Metric.measure_ball_pos MeasureTheory.volume y₀ hρ
  exact not_lt_of_ge (hvol_G₁_zero ▸ measure_mono hball_G₁) hvol_pos

/-- **Full hyperbolic Monge–Ampère comparison principle (subgradient-image form, Steps 2 and 3).**
Given lower semicontinuous proper convex functions `uPlus, uMinus : ℝ² → EReal` with `uMinus = ⊤`
outside the closed unit disk and nonempty interior of its effective domain, if the hyperboloid
barrier bound `hstep1`, the upper subgradient-image density bound `hMA_minus`, and the perturbed
lower Aleksandrov Monge–Ampère bound `hMA_plus` hold, then `uPlus y ≤ uMinus y` for all `y : ℝ²`.
-/
theorem le_of_hyperbolic_mongeAmpere_comparison_of_subgradientImage
    {uPlus uMinus : EuclideanSpace ℝ (Fin 2) → EReal} {C : ℝ}
    (hconvPlus : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | uPlus p.1 ≤ (p.2 : EReal)})
    (hlscPlus : LowerSemicontinuous uPlus) (hbotPlus : ∀ z, uPlus z ≠ ⊥)
    (hconvMinus : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | uMinus p.1 ≤ (p.2 : EReal)})
    (hlscMinus : LowerSemicontinuous uMinus) (hbotMinus : ∀ z, uMinus z ≠ ⊥)
    (htopMinus : ∀ y, 1 < ‖y‖ → uMinus y = ⊤)
    (hC : 0 < C)
    (hintMinus : (interior {y | uMinus y ≠ ⊤}).Nonempty)
    (hstep1 : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      uPlus y ≤ uMinus y + ((C⁻¹.sqrt * (1 - ‖y‖ ^ 2).sqrt : ℝ) : EReal))
    (hMA_minus : ∀ S : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet S → S ⊆ Metric.ball 0 1 →
      MeasureTheory.volume
          (TauCeti.subgradientImage (innerₗ (EuclideanSpace ℝ (Fin 2))) uMinus S) ≤
        ∫⁻ y in S, ENNReal.ofReal ((C * (1 - ‖y‖ ^ 2) ^ 2)⁻¹) ∂MeasureTheory.volume)
    (hMA_plus : ∀ ε > 0, ∀ η : ℝ, ∀ S : Set (EuclideanSpace ℝ (Fin 2)),
      MeasurableSet S → S ⊆ interior {y | uPlus y ≠ ⊤} →
        ∫⁻ y in S, ENNReal.ofReal ((C * (1 - ‖y‖ ^ 2) ^ 2)⁻¹ + 4 * ε ^ 2)
            ∂MeasureTheory.volume ≤
          TauCeti.mongeAmpereMeasure MeasureTheory.volume
            (fun y ↦ uPlus y + ((ε * (‖y‖ ^ 2 - 1) - η : ℝ) : EReal)) S)
    (y : EuclideanSpace ℝ (Fin 2)) :
    uPlus y ≤ uMinus y := by
  by_cases hym : uMinus y = ⊤
  · rw [hym]; exact le_top
  obtain ⟨y_in, hy_in⟩ := hintMinus
  have hy_in_ne_top : uMinus y_in ≠ ⊤ := interior_subset hy_in
  have hseg_le : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      uPlus ((1 - t) • y + t • y_in) ≤
        (((1 - t) * (uMinus y).toReal + t * (uMinus y_in).toReal : ℝ) : EReal) := by
    intro t ht
    have hmem_int : (1 - t) • y + t • y_in ∈ interior {z | uMinus z ≠ ⊤} :=
      mem_interior_segment_of_mem_interior (TauCeti.convex_setOf_ne_top hconvMinus)
        hym hy_in ht.1 ht.2
    have hle_int := le_on_interior_of_hyperbolic_mongeAmpere_comparison
      hconvPlus hlscPlus hbotPlus hconvMinus hlscMinus hbotMinus htopMinus hC hstep1
      hMA_minus hMA_plus hmem_int
    exact hle_int.trans (TauCeti.le_coe_of_convex_epigraph hconvMinus hym hy_in_ne_top
      (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t))
  by_contra hlt
  push Not at hlt
  set a : ℝ := (uMinus y).toReal
  have ha_eq : (a : EReal) = uMinus y := EReal.coe_toReal hym (hbotMinus y)
  have hbetween : ∃ c : ℝ, a < c ∧ (c : EReal) < uPlus y := by
    cases h : uPlus y using EReal.rec with
    | bot => rw [h] at hlt; exact (not_lt_bot hlt).elim
    | top => exact ⟨a + 1, by linarith, EReal.coe_lt_top _⟩
    | coe b =>
      rw [h, ← ha_eq, EReal.coe_lt_coe_iff] at hlt
      exact ⟨(a + b) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  obtain ⟨c, hac, hcu⟩ := hbetween
  let γ : ℝ → E2 := fun t ↦ (1 - t) • y + t • y_in
  have hγ_tend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 y) := by
    have hcont : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have h0 : γ 0 = y := by simp [γ]
    exact (hcont.tendsto' 0 y h0).mono_left nhdsWithin_le_nhds
  let ψ : ℝ → ℝ := fun t ↦ (1 - t) * a + t * (uMinus y_in).toReal
  have hψ_tend : Tendsto ψ (𝓝[>] (0 : ℝ)) (𝓝 a) := by
    have hcont : Continuous ψ :=
      ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
    have h0 : ψ 0 = a := by simp [ψ]
    exact (hcont.tendsto' 0 a h0).mono_left nhdsWithin_le_nhds
  have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), (c : EReal) < uPlus (γ t) :=
    hγ_tend.eventually (hlscPlus y (c : EReal) hcu)
  have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ψ t < c :=
    hψ_tend.eventually (Iio_mem_nhds hac)
  have hev3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT one_pos
  obtain ⟨t, ht1, ht2, ht3⟩ := (hev1.and (hev2.and hev3)).exists
  have hle := hseg_le t ht3
  have hlt_c : uPlus (γ t) < (c : EReal) := lt_of_le_of_lt hle (EReal.coe_lt_coe_iff.mpr ht2)
  exact lt_asymm ht1 hlt_c

/-- **Full hyperbolic Monge–Ampère comparison principle (Aleksandrov Monge–Ampère form, Steps 2
and 3).** Under the same hypotheses as
`le_of_hyperbolic_mongeAmpere_comparison_of_subgradientImage`, stated in terms of
`TauCeti.mongeAmpereMeasure` together with the essential-smoothness hypothesis `hsub_int` that
`uMinus` has no subgradients on the boundary of its effective domain. -/
theorem le_of_hyperbolic_mongeAmpere_comparison
    {uPlus uMinus : EuclideanSpace ℝ (Fin 2) → EReal} {C : ℝ}
    (hconvPlus : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | uPlus p.1 ≤ (p.2 : EReal)})
    (hlscPlus : LowerSemicontinuous uPlus) (hbotPlus : ∀ z, uPlus z ≠ ⊥)
    (hconvMinus : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | uMinus p.1 ≤ (p.2 : EReal)})
    (hlscMinus : LowerSemicontinuous uMinus) (hbotMinus : ∀ z, uMinus z ≠ ⊥)
    (hsub_int : ∀ z q,
      q ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) uMinus z →
      z ∈ interior {y | uMinus y ≠ ⊤})
    (htopMinus : ∀ y, 1 < ‖y‖ → uMinus y = ⊤)
    (hC : 0 < C)
    (hintMinus : (interior {y | uMinus y ≠ ⊤}).Nonempty)
    (hstep1 : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      uPlus y ≤ uMinus y + ((C⁻¹.sqrt * (1 - ‖y‖ ^ 2).sqrt : ℝ) : EReal))
    (hMA_minus : ∀ S : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet S → S ⊆ Metric.ball 0 1 →
      TauCeti.mongeAmpereMeasure MeasureTheory.volume uMinus S ≤
        ∫⁻ y in S, ENNReal.ofReal ((C * (1 - ‖y‖ ^ 2) ^ 2)⁻¹) ∂MeasureTheory.volume)
    (hMA_plus : ∀ ε > 0, ∀ η : ℝ, ∀ S : Set (EuclideanSpace ℝ (Fin 2)),
      MeasurableSet S → S ⊆ interior {y | uPlus y ≠ ⊤} →
        ∫⁻ y in S, ENNReal.ofReal ((C * (1 - ‖y‖ ^ 2) ^ 2)⁻¹ + 4 * ε ^ 2)
            ∂MeasureTheory.volume ≤
          TauCeti.mongeAmpereMeasure MeasureTheory.volume
            (fun y ↦ uPlus y + ((ε * (‖y‖ ^ 2 - 1) - η : ℝ) : EReal)) S)
    (y : EuclideanSpace ℝ (Fin 2)) :
    uPlus y ≤ uMinus y :=
  le_of_hyperbolic_mongeAmpere_comparison_of_subgradientImage
    hconvPlus hlscPlus hbotPlus hconvMinus hlscMinus hbotMinus htopMinus hC hintMinus hstep1
    (fun S hS hSball ↦ by
      rw [volume_subgradientImage_eq_mongeAmpereMeasure hconvMinus hbotMinus hsub_int hS]
      exact hMA_minus S hS hSball)
    hMA_plus y

end PaperLib.Lorentzian
