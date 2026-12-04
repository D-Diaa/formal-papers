/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Convex.PerspectiveRecession
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Analysis.Variational.Ekeland
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Extended-Real Ekeland Principles, Linear-Growth Recession, and μ-Elliptic Integrands

This module provides reusable Layer 3 calculus-of-variations infrastructure for linear-growth
variational problems and degenerate elliptic integrands:

- **Extended-real `[0, ∞]` Ekeland variational principles (`TauCeti.ekeland_ennreal_two_param`,
  `TauCeti.ekeland_ennreal_sqrt`)**: two-parameter and balanced `√ε` localization principles for
  lower semicontinuous functionals `F : X → ℝ≥0∞` on complete metric spaces with `(⨅ z, F z) ≠ ⊤`,
  proved by restricting to the closed finite-valued sublevel set `{z | F z ≤ F x}` and invoking
  `TauCeti.ekeland_on_isClosed`.
- **Linear-growth convex integrands and real-valued recession functions (`TauCeti.HasLinearGrowth`,
  `TauCeti.realRecessionFun`)**: two-sided linear growth bounds `c₁ * ‖Z‖ ≤ f Z ≤ c₂ * (1 + ‖Z‖)`
  on arbitrary real normed spaces `V`, automatic continuity of convex linear-growth integrands,
  exact finiteness bridge to `TauCeti.recessionFun` (`HasLinearGrowth.recessionFun_eq_coe`),
  two-sided norm bounds (`HasLinearGrowth.realRecessionFun_bounds`), perspective ray limit
  `t * f (t⁻¹ • Z) → realRecessionFun f Z` as `t → 0⁺`
  (`HasLinearGrowth.tendsto_mul_inv_smul_realRecessionFun`), positive `1`-homogeneity,
  subadditivity, convexity, and failure of strict convexity on nontrivial spaces.
- **`μ`-elliptic integrands and area-type integrands (`TauCeti.IsMuEllipticWith`,
  `TauCeti.IsMuElliptic`, `TauCeti.areaTypeIntegrand`)**: `C²` nonnegative integrands on real inner
  product spaces satisfying two-sided degenerate Hessian bounds
  `lam * ‖A‖² / (1 + ‖B‖²)^(μ/2) ≤ D²f(B)(A, A) ≤ Lam * ‖A‖² / √(1 + ‖B‖²)` with `1 < μ`,
  monotonicity in `μ`, positive-definite Hessians, strict convexity, linear growth of
  `areaTypeIntegrand p Z = (1 + ‖Z‖^p)^(1/p)` for `1 ≤ p`, sharp `3`-ellipticity of the minimal
  surface integrand `areaTypeIntegrand 2` (`lam = Lam = 1`), and exact `C²` orthogonal-decomposition
  Hessian bounds of `areaTypeIntegrand p` outside the unit ball (`1 ≤ ‖B‖`) for every `1 < p`.

## Main declarations

* `TauCeti.ekeland_ennreal_two_param`, `TauCeti.ekeland_ennreal_sqrt`,
  `TauCeti.exists_ekeland_ennreal_sqrt_with_top`: extended-real `[0, ∞]` Ekeland variational
  principles and a nontrivial witness attaining `⊤`.
* `TauCeti.HasLinearGrowth`, `TauCeti.realRecessionFun`,
  `TauCeti.HasLinearGrowth.continuous_of_convexOn`,
  `TauCeti.HasLinearGrowth.recessionFun_eq_coe`,
  `TauCeti.HasLinearGrowth.realRecessionFun_bounds`,
  `TauCeti.HasLinearGrowth.tendsto_mul_inv_smul_realRecessionFun`,
  `TauCeti.HasLinearGrowth.realRecessionFun_zero`,
  `TauCeti.HasLinearGrowth.realRecessionFun_smul`,
  `TauCeti.HasLinearGrowth.realRecessionFun_add_le`,
  `TauCeti.HasLinearGrowth.convexOn_realRecessionFun`,
  `TauCeti.HasLinearGrowth.not_strictConvexOn_realRecessionFun`: linear-growth convex integrands
  and real-valued recession calculus bridged to `TauCeti.recessionFun`.
* `TauCeti.IsMuEllipticWith`, `TauCeti.IsMuElliptic`, `TauCeti.IsMuEllipticWith.mono_mu`,
  `TauCeti.IsMuEllipticWith.hessian_pos_of_ne_zero`, `TauCeti.IsMuEllipticWith.strictConvexOn`,
  `TauCeti.IsMuEllipticWith.convexOn`, `TauCeti.not_isMuElliptic_of_le_one`,
  `TauCeti.not_isMuElliptic_const`, `TauCeti.not_isMuElliptic_norm`: `μ`-ellipticity API and
  strict convexity.
* `TauCeti.areaTypeIntegrand`, `TauCeti.hasLinearGrowth_areaTypeIntegrand`,
  `TauCeti.isMuEllipticWith_areaTypeIntegrand_two`, `TauCeti.isMuElliptic_areaTypeIntegrand_two`,
  `TauCeti.areaTypeIntegrand_hessian_bounds_outside_unitBall`,
  `TauCeti.exists_muElliptic_and_non_muElliptic_euclidean_fin_two`: area-type integrands $m_p$
  and `[Nontrivial]` positive and negative witnesses.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal RealInnerProductSpace

namespace TauCeti

/-! ### Extended-real `[0, ∞]` Ekeland variational principles -/

section ENNRealEkeland

/-- **Two-parameter extended-real Ekeland variational principle.** Let `F : X → ℝ≥0∞` be lower
semicontinuous on a complete metric space `X` with finite infimum `(⨅ z, F z) ≠ ⊤`. Given `ε > 0`,
`lam > 0`, and `x : X` with `F x ≤ (⨅ z, F z) + ENNReal.ofReal ε`, there exists `v : X` satisfying
`F v + ENNReal.ofReal (ε / lam) * ENNReal.ofReal (dist x v) ≤ F x`, `dist x v ≤ lam`, and
strict/non-strict perturbed minimality at `v` over all `w : X`. -/
theorem ekeland_ennreal_two_param {X : Type*} [MetricSpace X] [CompleteSpace X] {F : X → ℝ≥0∞}
    (hF : LowerSemicontinuous F) (hinf : (⨅ z, F z) ≠ ⊤) {ε lam : ℝ} (hε : 0 < ε)
    (hlam : 0 < lam) {x : X} (hx : F x ≤ (⨅ z, F z) + ENNReal.ofReal ε) :
    ∃ v : X,
      F v + ENNReal.ofReal (ε / lam) * ENNReal.ofReal (dist x v) ≤ F x ∧
      dist x v ≤ lam ∧
      (∀ w : X, w ≠ v → F v < F w + ENNReal.ofReal (ε / lam) * ENNReal.ofReal (dist v w)) ∧
      (∀ w : X, F v ≤ F w + ENNReal.ofReal (ε / lam) * ENNReal.ofReal (dist v w)) := by
  have hx_top : F x ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hinf, ENNReal.ofReal_ne_top⟩) hx
  let C : Set X := {z | F z ≤ F x}
  have hC_closed : IsClosed C := hF.isClosed_preimage (F x)
  have hC_top : ∀ z ∈ C, F z ≠ ⊤ := fun z hz ↦ ne_top_of_le_ne_top hx_top hz
  let φ : X → ℝ := fun z ↦ (F z).toReal
  have hφ_lsc : LowerSemicontinuousOn φ C := by
    intro z hz y hy
    by_cases hy0 : 0 ≤ y
    · have hyF : ENNReal.ofReal y < F z :=
        (ENNReal.ofReal_lt_iff_lt_toReal hy0 (hC_top z hz)).2 hy
      filter_upwards [nhdsWithin_le_nhds (hF z (ENNReal.ofReal y) hyF),
        self_mem_nhdsWithin] with w hw hwC
      exact (ENNReal.ofReal_lt_iff_lt_toReal hy0 (hC_top w hwC)).1 hw
    · push Not at hy0
      exact Filter.Eventually.of_forall fun w ↦ hy0.trans_le ENNReal.toReal_nonneg
  have hφ_bdd : BddBelow (φ '' C) := ⟨0, by rintro _ ⟨z, -, rfl⟩; exact ENNReal.toReal_nonneg⟩
  have hxC : x ∈ C := show F x ≤ F x from le_rfl
  have hinf_le_sInf : (⨅ z, F z).toReal ≤ sInf (φ '' C) := by
    refine le_csInf ⟨φ x, mem_image_of_mem φ hxC⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ENNReal.toReal_mono (hC_top z hz) (iInf_le F z)
  have hmin : φ x ≤ sInf (φ '' C) + ε := by
    have h1 : (F x).toReal ≤ ((⨅ z, F z) + ENNReal.ofReal ε).toReal :=
      ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hinf, ENNReal.ofReal_ne_top⟩) hx
    rw [ENNReal.toReal_add hinf ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le] at h1
    linarith
  obtain ⟨v, hvC, hle_real, hdist, hstrict_real⟩ :=
    ekeland_on_isClosed hC_closed hφ_lsc hφ_bdd hε hlam hxC hmin
  have hslope_nn : 0 ≤ ε / lam := (div_pos hε hlam).le
  have hle : F v + ENNReal.ofReal (ε / lam) * ENNReal.ofReal (dist x v) ≤ F x := by
    rw [← ENNReal.ofReal_toReal (hC_top v hvC), ← ENNReal.ofReal_toReal hx_top,
      ← ENNReal.ofReal_mul hslope_nn,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg hslope_nn dist_nonneg)]
    exact ENNReal.ofReal_le_ofReal (by simpa only [φ, dist_comm] using hle_real)
  have hstrict : ∀ w : X, w ≠ v →
      F v < F w + ENNReal.ofReal (ε / lam) * ENNReal.ofReal (dist v w) := by
    intro w hw
    by_cases hwC : w ∈ C
    · have hreal := hstrict_real w hwC hw
      rw [← ENNReal.ofReal_toReal (hC_top v hvC), ← ENNReal.ofReal_toReal (hC_top w hwC),
        ← ENNReal.ofReal_mul hslope_nn,
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg hslope_nn dist_nonneg)]
      have hrhs_pos : 0 < φ w + ε / lam * dist v w := by
        have h0 : (0 : ℝ) ≤ φ v := ENNReal.toReal_nonneg
        rw [dist_comm] at hreal; linarith
      exact (ENNReal.ofReal_lt_ofReal_iff hrhs_pos).2 (by simpa only [φ, dist_comm] using hreal)
    · exact lt_of_le_of_lt hvC (lt_of_lt_of_le (lt_of_not_ge hwC) le_self_add)
  refine ⟨v, hle, by rwa [dist_comm], hstrict, fun w ↦ ?_⟩
  rcases eq_or_ne w v with rfl | hw
  · exact le_self_add
  · exact (hstrict w hw).le

/-- **Balanced `√ε` extended-real Ekeland variational principle.** Specializing
`TauCeti.ekeland_ennreal_two_param` to `lam = √ε` yields `v : X` with `F v ≤ F x`,
`dist x v ≤ √ε`, and perturbed minimality with slope `ENNReal.ofReal (√ε)`. -/
theorem ekeland_ennreal_sqrt {X : Type*} [MetricSpace X] [CompleteSpace X] {F : X → ℝ≥0∞}
    (hF : LowerSemicontinuous F) (hinf : (⨅ z, F z) ≠ ⊤) {ε : ℝ} (hε : 0 < ε) {x : X}
    (hx : F x ≤ (⨅ z, F z) + ENNReal.ofReal ε) :
    ∃ v : X,
      F v ≤ F x ∧
      dist x v ≤ √ε ∧
      (∀ w : X, w ≠ v → F v < F w + ENNReal.ofReal (√ε) * ENNReal.ofReal (dist v w)) ∧
      (∀ w : X, F v ≤ F w + ENNReal.ofReal (√ε) * ENNReal.ofReal (dist v w)) := by
  have hsqrt : 0 < √ε := Real.sqrt_pos.2 hε
  obtain ⟨v, hle, hdist, hstrict, hweak⟩ := ekeland_ennreal_two_param hF hinf hε hsqrt hx
  rw [Real.div_sqrt] at hle hstrict hweak
  exact ⟨v, le_self_add.trans hle, hdist, hstrict, hweak⟩

/-- **Non-vacuity witness for `TauCeti.ekeland_ennreal_sqrt` with genuine `⊤` values.** The
extended-real functional `F t = ENNReal.ofReal (t ^ 2)` on `t ≥ 0` and `⊤` on `t < 0` is lower
semicontinuous on `ℝ`, attains `⊤` at `-1`, has finite infimum `0`, and admits an Ekeland point
from `x = 1` at tolerance `ε = 1`. -/
theorem exists_ekeland_ennreal_sqrt_with_top :
    ∃ F : ℝ → ℝ≥0∞, LowerSemicontinuous F ∧ F (-1) = ⊤ ∧ (⨅ z, F z) = 0 ∧ (⨅ z, F z) ≠ ⊤ ∧
      ∃ v : ℝ, F v ≤ F 1 ∧ dist (1 : ℝ) v ≤ √1 ∧
        (∀ w : ℝ, w ≠ v → F v < F w + ENNReal.ofReal (√1) * ENNReal.ofReal (dist v w)) ∧
        (∀ w : ℝ, F v ≤ F w + ENNReal.ofReal (√1) * ENNReal.ofReal (dist v w)) := by
  let F : ℝ → ℝ≥0∞ := fun t ↦ if 0 ≤ t then ENNReal.ofReal (t ^ 2) else ⊤
  have hF_lsc : LowerSemicontinuous F := by
    have hsplit : F = fun t ↦ ENNReal.ofReal (t ^ 2) + (if 0 ≤ t then (0 : ℝ≥0∞) else ⊤) := by
      ext t; by_cases ht : 0 ≤ t <;> simp [F, ht]
    rw [hsplit]
    have h1 : LowerSemicontinuous (fun t : ℝ ↦ ENNReal.ofReal (t ^ 2)) :=
      (ENNReal.continuous_ofReal.comp (continuous_pow 2)).lowerSemicontinuous
    have h2 : LowerSemicontinuous (fun t : ℝ ↦ if 0 ≤ t then (0 : ℝ≥0∞) else ⊤) := by
      rw [lowerSemicontinuous_iff_isOpen_preimage]
      intro y
      by_cases hy : y = ⊤
      · subst hy
        have hemp : ((fun t : ℝ ↦ if 0 ≤ t then (0 : ℝ≥0∞) else ⊤) ⁻¹' Ioi ⊤) = ∅ := by
          ext t; simp only [mem_preimage, mem_Ioi, mem_empty_iff_false, iff_false]
          by_cases ht : 0 ≤ t <;> simp
        rw [hemp]; exact isOpen_empty
      · have heq : ((fun t : ℝ ↦ if 0 ≤ t then (0 : ℝ≥0∞) else ⊤) ⁻¹' Ioi y) = Iio (0 : ℝ) := by
          ext t; simp only [mem_preimage, mem_Ioi, mem_Iio]
          by_cases ht : 0 ≤ t
          · simp [ht, not_lt.2 ht]
          · simp [ht, lt_top_iff_ne_top.2 hy, lt_of_not_ge ht]
        rw [heq]; exact isOpen_Iio
    exact h1.add h2
  have hF_neg : F (-1) = ⊤ := by simp [F]
  have hF_zero : F 0 = 0 := by simp [F]
  have hinf : (⨅ z, F z) = 0 := le_antisymm ((iInf_le F 0).trans_eq hF_zero) bot_le
  have hinf_top : (⨅ z, F z) ≠ ⊤ := by rw [hinf]; exact ENNReal.zero_ne_top
  have hx : F 1 ≤ (⨅ z, F z) + ENNReal.ofReal 1 := by simp [F, hinf]
  exact ⟨F, hF_lsc, hF_neg, hinf, hinf_top, ekeland_ennreal_sqrt hF_lsc hinf_top zero_lt_one hx⟩

end ENNRealEkeland

/-! ### Linear-growth convex integrands and real-valued recession functions -/

section LinearGrowthDefs

variable {V : Type*} [NormedAddCommGroup V]

/-- An integrand `f : V → ℝ` has *linear growth* with constants `0 < c₁, c₂` if
`c₁ * ‖Z‖ ≤ f Z ≤ c₂ * (1 + ‖Z‖)` for every `Z : V`. -/
def HasLinearGrowth (f : V → ℝ) (c₁ c₂ : ℝ) : Prop :=
  0 < c₁ ∧ 0 < c₂ ∧ ∀ Z : V, c₁ * ‖Z‖ ≤ f Z ∧ f Z ≤ c₂ * (1 + ‖Z‖)

/-- Definitional equality expanding `HasLinearGrowth f c₁ c₂`. -/
theorem hasLinearGrowth_def (f : V → ℝ) (c₁ c₂ : ℝ) :
    HasLinearGrowth f c₁ c₂ =
      (0 < c₁ ∧ 0 < c₂ ∧ ∀ Z : V, c₁ * ‖Z‖ ≤ f Z ∧ f Z ≤ c₂ * (1 + ‖Z‖)) := rfl

/-- Simp characterization of `HasLinearGrowth f c₁ c₂`. -/
@[simp, grind =] theorem hasLinearGrowth_iff {f : V → ℝ} {c₁ c₂ : ℝ} :
    HasLinearGrowth f c₁ c₂ ↔
      0 < c₁ ∧ 0 < c₂ ∧ ∀ Z : V, c₁ * ‖Z‖ ≤ f Z ∧ f Z ≤ c₂ * (1 + ‖Z‖) := Iff.rfl

/-- Lower growth constant positivity for `TauCeti.HasLinearGrowth`. -/
theorem HasLinearGrowth.pos_c₁ {f : V → ℝ} {c₁ c₂ : ℝ} (h : HasLinearGrowth f c₁ c₂) : 0 < c₁ :=
  h.1

/-- Upper growth constant positivity for `TauCeti.HasLinearGrowth`. -/
theorem HasLinearGrowth.pos_c₂ {f : V → ℝ} {c₁ c₂ : ℝ} (h : HasLinearGrowth f c₁ c₂) : 0 < c₂ :=
  h.2.1

/-- Coercive linear lower bound `c₁ * ‖Z‖ ≤ f Z` from `TauCeti.HasLinearGrowth`. -/
theorem HasLinearGrowth.lower_bound {f : V → ℝ} {c₁ c₂ : ℝ} (h : HasLinearGrowth f c₁ c₂) (Z : V) :
    c₁ * ‖Z‖ ≤ f Z := (h.2.2 Z).1

/-- Linear upper bound `f Z ≤ c₂ * (1 + ‖Z‖)` from `TauCeti.HasLinearGrowth`. -/
theorem HasLinearGrowth.upper_bound {f : V → ℝ} {c₁ c₂ : ℝ} (h : HasLinearGrowth f c₁ c₂) (Z : V) :
    f Z ≤ c₂ * (1 + ‖Z‖) := (h.2.2 Z).2

/-- Pointwise nonnegativity `0 ≤ f Z` from `TauCeti.HasLinearGrowth`. -/
theorem HasLinearGrowth.nonneg {f : V → ℝ} {c₁ c₂ : ℝ} (h : HasLinearGrowth f c₁ c₂) (Z : V) :
    0 ≤ f Z := (mul_nonneg h.pos_c₁.le (norm_nonneg Z)).trans (h.lower_bound Z)

/-- The norm `Z ↦ ‖Z‖` has linear growth with constants `c₁ = 1` and `c₂ = 1`. -/
theorem hasLinearGrowth_norm : HasLinearGrowth (fun Z : V ↦ ‖Z‖) 1 1 :=
  ⟨zero_lt_one, zero_lt_one, fun Z ↦ ⟨by rw [one_mul], by linarith⟩⟩

/-- On a nontrivial normed group, the zero function does not have linear growth. -/
theorem not_hasLinearGrowth_zero [Nontrivial V] (c₁ c₂ : ℝ) :
    ¬ HasLinearGrowth (fun _ : V ↦ (0 : ℝ)) c₁ c₂ := by
  rintro ⟨hc₁, -, h⟩
  obtain ⟨Z, hZ⟩ := exists_ne (0 : V)
  have hpos : 0 < c₁ * ‖Z‖ := mul_pos hc₁ (norm_pos_iff.2 hZ)
  linarith [(h Z).1]

end LinearGrowthDefs

section LinearGrowthRecession

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- On a nontrivial real normed space, `Z ↦ ‖Z‖ ^ 2` does not have linear growth. -/
theorem not_hasLinearGrowth_norm_sq [Nontrivial V] (c₁ c₂ : ℝ) :
    ¬ HasLinearGrowth (fun Z : V ↦ ‖Z‖ ^ 2) c₁ c₂ := by
  rintro ⟨-, hc₂, h⟩
  obtain ⟨Z, hZ⟩ := exists_ne (0 : V)
  have hZpos : 0 < ‖Z‖ := norm_pos_iff.2 hZ
  let t : ℝ := (2 * c₂ + 1) / ‖Z‖
  have htpos : 0 < t := div_pos (by linarith) hZpos
  have hnorm : ‖t • Z‖ = 2 * c₂ + 1 := by
    rw [norm_smul, Real.norm_of_nonneg htpos.le]
    exact div_mul_cancel₀ _ hZpos.ne'
  have hub := (h (t • Z)).2
  rw [hnorm] at hub
  nlinarith

/-- Any globally convex integrand with linear growth on a real normed space `V` is continuous
(without finite-dimensionality), via uniform boundedness on balls and
`ConvexOn.lipschitzOnWith_of_abs_le`. -/
theorem HasLinearGrowth.continuous_of_convexOn {f : V → ℝ} {c₁ c₂ : ℝ}
    (hg : HasLinearGrowth f c₁ c₂) (hconv : ConvexOn ℝ univ f) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x₀
  have hball_conv : ConvexOn ℝ (Metric.ball x₀ 2) f :=
    hconv.subset (subset_univ _) (convex_ball x₀ 2)
  have hM : ∀ a, dist a x₀ < 2 → |f a| ≤ c₂ * (3 + ‖x₀‖) := by
    intro a ha
    rw [abs_of_nonneg (hg.nonneg a)]
    have ha_norm : ‖a‖ ≤ 2 + ‖x₀‖ := by
      have h1 : ‖a - x₀‖ < 2 := by rwa [← dist_eq_norm]
      have h2 := norm_add_le (a - x₀) x₀
      rw [sub_add_cancel] at h2; linarith
    exact (hg.upper_bound a).trans (mul_le_mul_of_nonneg_left (by linarith) hg.pos_c₂.le)
  have hcont : ContinuousOn f (Metric.ball x₀ 1) := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
      (hball_conv.lipschitzOnWith_of_abs_le zero_lt_one hM).continuousOn
  exact hcont.continuousAt (Metric.ball_mem_nhds x₀ zero_lt_one)

/-- The *real-valued recession function* of `f : V → ℝ`, defined as the `.toReal` projection of
`TauCeti.recessionFun (fun x ↦ (f x : EReal))`. Under convexity and `TauCeti.HasLinearGrowth`,
the extended-real recession function is finite everywhere (`HasLinearGrowth.recessionFun_eq_coe`),
so no totalization at `±∞` occurs. -/
noncomputable def realRecessionFun (f : V → ℝ) (Z : V) : ℝ :=
  (TauCeti.recessionFun (fun x ↦ (f x : EReal)) Z).toReal

/-- Definitional equality expanding `realRecessionFun f Z`. -/
theorem realRecessionFun_def (f : V → ℝ) (Z : V) :
    realRecessionFun f Z = (TauCeti.recessionFun (fun x ↦ (f x : EReal)) Z).toReal := rfl

private lemma convex_epigraph_coe_of_convexOn {f : V → ℝ} (hconv : ConvexOn ℝ univ f) :
    Convex ℝ {p : V × ℝ | (f p.1 : EReal) ≤ (p.2 : EReal)} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
    Prod.smul_snd, smul_eq_mul] at hp₁ hp₂ ⊢
  have h := hconv.2 (mem_univ p₁.1) (mem_univ p₂.1) ha hb hab
  simp only [smul_eq_mul] at h
  exact h.trans (by nlinarith)

private lemma hasLinearGrowth_recessionFun_ereal_bounds {f : V → ℝ} {c₁ c₂ : ℝ}
    (hg : HasLinearGrowth f c₁ c₂) (hconv : ConvexOn ℝ univ f) (Z : V) :
    ((c₁ * ‖Z‖ : ℝ) : EReal) ≤ TauCeti.recessionFun (fun x ↦ (f x : EReal)) Z ∧
      TauCeti.recessionFun (fun x ↦ (f x : EReal)) Z ≤ ((c₂ * ‖Z‖ : ℝ) : EReal) := by
  let φ : V → EReal := fun x ↦ (f x : EReal)
  have hφ_prop : IsProper φ := isProper_coe f
  have hφ_conv : Convex ℝ {p : V × ℝ | φ p.1 ≤ p.2} := convex_epigraph_coe_of_convexOn hconv
  have hφ_lsc : LowerSemicontinuous φ :=
    (continuous_coe_real_ereal.comp (hg.continuous_of_convexOn hconv)).lowerSemicontinuous
  have hlim := tendsto_recessionQuotient_atTop_recessionFun hφ_prop hφ_conv hφ_lsc
    (x₀ := (0 : V)) (EReal.coe_ne_top (f 0)) Z
  have hlow_tend : Tendsto (fun t : ℝ ↦ ((c₁ * ‖Z‖ - f 0 / t : ℝ) : EReal)) atTop
      (𝓝 ((c₁ * ‖Z‖ : ℝ) : EReal)) := by
    refine EReal.tendsto_coe.2 ?_
    have hdiv : Tendsto (fun t : ℝ ↦ f 0 / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [sub_zero] using (tendsto_const_nhds (x := c₁ * ‖Z‖)).sub hdiv
  have hup_tend : Tendsto (fun t : ℝ ↦ ((c₂ / t + c₂ * ‖Z‖ : ℝ) : EReal)) atTop
      (𝓝 ((c₂ * ‖Z‖ : ℝ) : EReal)) := by
    refine EReal.tendsto_coe.2 ?_
    have hdiv : Tendsto (fun t : ℝ ↦ c₂ / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [zero_add] using hdiv.add (tendsto_const_nhds (x := c₂ * ‖Z‖))
  have hlow_ev : ∀ᶠ t : ℝ in atTop,
      ((c₁ * ‖Z‖ - f 0 / t : ℝ) : EReal) ≤
        ((t⁻¹ : ℝ) : EReal) * (φ (0 + t • Z) - (φ 0).toReal) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [φ, zero_add, EReal.toReal_coe, ← EReal.coe_sub, ← EReal.coe_mul,
      EReal.coe_le_coe_iff]
    have hlb := hg.lower_bound (t • Z)
    rw [norm_smul, Real.norm_of_nonneg ht.le] at hlb
    have h1 : t⁻¹ * (c₁ * (t * ‖Z‖) - f 0) ≤ t⁻¹ * (f (t • Z) - f 0) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_pos.2 ht).le
    have h2 : c₁ * ‖Z‖ - f 0 / t = t⁻¹ * (c₁ * (t * ‖Z‖) - f 0) := by field_simp [ht.ne']
    linarith
  have hup_ev : ∀ᶠ t : ℝ in atTop,
      ((t⁻¹ : ℝ) : EReal) * (φ (0 + t • Z) - (φ 0).toReal) ≤
        ((c₂ / t + c₂ * ‖Z‖ : ℝ) : EReal) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [φ, zero_add, EReal.toReal_coe, ← EReal.coe_sub, ← EReal.coe_mul,
      EReal.coe_le_coe_iff]
    have hub := hg.upper_bound (t • Z)
    rw [norm_smul, Real.norm_of_nonneg ht.le] at hub
    have hf0 : 0 ≤ f 0 := hg.nonneg 0
    have h1 : t⁻¹ * (f (t • Z) - f 0) ≤ t⁻¹ * (c₂ * (1 + t * ‖Z‖)) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_pos.2 ht).le
    have h2 : t⁻¹ * (c₂ * (1 + t * ‖Z‖)) = c₂ / t + c₂ * ‖Z‖ := by field_simp [ht.ne']
    linarith
  exact ⟨le_of_tendsto_of_tendsto hlow_tend hlim hlow_ev,
    le_of_tendsto_of_tendsto hlim hup_tend hup_ev⟩

/-- For a globally convex linear-growth integrand `f : V → ℝ`, `TauCeti.recessionFun` is finite
everywhere and coincides with the coercion of `TauCeti.realRecessionFun f`. -/
theorem HasLinearGrowth.recessionFun_eq_coe {f : V → ℝ} {c₁ c₂ : ℝ}
    (hg : HasLinearGrowth f c₁ c₂) (hconv : ConvexOn ℝ univ f) (Z : V) :
    TauCeti.recessionFun (fun x ↦ (f x : EReal)) Z = (realRecessionFun f Z : EReal) := by
  have ⟨hlb, hub⟩ := hasLinearGrowth_recessionFun_ereal_bounds hg hconv Z
  have htop : TauCeti.recessionFun (fun x ↦ (f x : EReal)) Z ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) hub
  have hbot : TauCeti.recessionFun (fun x ↦ (f x : EReal)) Z ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hlb
  exact (EReal.coe_toReal htop hbot).symm

/-- Two-sided linear norm bounds `c₁ * ‖Z‖ ≤ realRecessionFun f Z ≤ c₂ * ‖Z‖` for a convex
linear-growth integrand `f : V → ℝ`. -/
theorem HasLinearGrowth.realRecessionFun_bounds {f : V → ℝ} {c₁ c₂ : ℝ}
    (hg : HasLinearGrowth f c₁ c₂) (hconv : ConvexOn ℝ univ f) (Z : V) :
    c₁ * ‖Z‖ ≤ realRecessionFun f Z ∧ realRecessionFun f Z ≤ c₂ * ‖Z‖ := by
  have ⟨hlb, hub⟩ := hasLinearGrowth_recessionFun_ereal_bounds hg hconv Z
  rw [hg.recessionFun_eq_coe hconv Z, EReal.coe_le_coe_iff] at hlb hub
  exact ⟨hlb, hub⟩

/-- **Perspective ray limit for the recession function.** For a convex linear-growth integrand
`f : V → ℝ`, `t * f (t⁻¹ • Z)` converges to `realRecessionFun f Z` as `t → 0⁺`. -/
theorem HasLinearGrowth.tendsto_mul_inv_smul_realRecessionFun {f : V → ℝ} {c₁ c₂ : ℝ}
    (hg : HasLinearGrowth f c₁ c₂) (hconv : ConvexOn ℝ univ f) (Z : V) :
    Tendsto (fun t : ℝ ↦ t * f (t⁻¹ • Z)) (𝓝[>] 0) (𝓝 (realRecessionFun f Z)) := by
  let φ : V → EReal := fun x ↦ (f x : EReal)
  have hφ_prop : IsProper φ := isProper_coe f
  have hφ_conv : Convex ℝ {p : V × ℝ | φ p.1 ≤ p.2} := convex_epigraph_coe_of_convexOn hconv
  have hφ_lsc : LowerSemicontinuous φ :=
    (continuous_coe_real_ereal.comp (hg.continuous_of_convexOn hconv)).lowerSemicontinuous
  have hlim_ereal := tendsto_recessionQuotient_atTop_recessionFun hφ_prop hφ_conv hφ_lsc
    (x₀ := (0 : V)) (EReal.coe_ne_top (f 0)) Z
  rw [hg.recessionFun_eq_coe hconv Z] at hlim_ereal
  have hlim_real : Tendsto (fun s : ℝ ↦ s⁻¹ * (f (s • Z) - f 0)) atTop
      (𝓝 (realRecessionFun f Z)) := by
    refine EReal.tendsto_coe.1 ?_
    refine hlim_ereal.congr fun s ↦ ?_
    simp [φ, EReal.coe_mul, EReal.coe_sub]
  have hadd : Tendsto (fun s : ℝ ↦ s⁻¹ * (f (s • Z) - f 0) + f 0 / s) atTop
      (𝓝 (realRecessionFun f Z + 0)) :=
    hlim_real.add (tendsto_const_nhds.div_atTop tendsto_id)
  rw [add_zero] at hadd
  have hdiv : Tendsto (fun s : ℝ ↦ s⁻¹ * f (s • Z)) atTop (𝓝 (realRecessionFun f Z)) := by
    refine hadd.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    field_simp [hs.ne']; ring
  refine (hdiv.comp tendsto_inv_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
  simp only [Function.comp_apply, inv_inv]

/-- At `0`, the real-valued recession function of a convex linear-growth integrand vanishes. -/
theorem HasLinearGrowth.realRecessionFun_zero {f : V → ℝ} {c₁ c₂ : ℝ}
    (hg : HasLinearGrowth f c₁ c₂) (hconv : ConvexOn ℝ univ f) :
    realRecessionFun f 0 = 0 := by
  have ⟨hlb, hub⟩ := hg.realRecessionFun_bounds hconv 0
  rw [norm_zero, mul_zero] at hlb hub
  exact le_antisymm hub hlb

/-- Positive `1`-homogeneity of `TauCeti.realRecessionFun` for a convex linear-growth integrand. -/
theorem HasLinearGrowth.realRecessionFun_smul {f : V → ℝ} {c₁ c₂ : ℝ}
    (hg : HasLinearGrowth f c₁ c₂) (hconv : ConvexOn ℝ univ f) {t : ℝ} (ht : 0 ≤ t) (Z : V) :
    realRecessionFun f (t • Z) = t * realRecessionFun f Z := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [zero_smul, zero_mul]; exact hg.realRecessionFun_zero hconv
  · rw [← EReal.coe_eq_coe_iff, ← hg.recessionFun_eq_coe hconv (t • Z),
      recessionFun_smul_of_pos ht_pos Z, hg.recessionFun_eq_coe hconv Z, EReal.coe_mul]

/-- Subadditivity of `TauCeti.realRecessionFun` for a convex linear-growth integrand. -/
theorem HasLinearGrowth.realRecessionFun_add_le {f : V → ℝ} {c₁ c₂ : ℝ}
    (hg : HasLinearGrowth f c₁ c₂) (hconv : ConvexOn ℝ univ f) (Z₁ Z₂ : V) :
    realRecessionFun f (Z₁ + Z₂) ≤ realRecessionFun f Z₁ + realRecessionFun f Z₂ := by
  have hsub := recessionFun_add_le_of_isProper (isProper_coe f) Z₁ Z₂
  rw [hg.recessionFun_eq_coe hconv (Z₁ + Z₂), hg.recessionFun_eq_coe hconv Z₁,
    hg.recessionFun_eq_coe hconv Z₂, ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub
  exact hsub

/-- Global convexity of `TauCeti.realRecessionFun` for a convex linear-growth integrand. -/
theorem HasLinearGrowth.convexOn_realRecessionFun {f : V → ℝ} {c₁ c₂ : ℝ}
    (hg : HasLinearGrowth f c₁ c₂) (hconv : ConvexOn ℝ univ f) :
    ConvexOn ℝ univ (realRecessionFun f) := by
  refine ⟨convex_univ, fun Z₁ _ Z₂ _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul]
  calc
    realRecessionFun f (a • Z₁ + b • Z₂)
      ≤ realRecessionFun f (a • Z₁) + realRecessionFun f (b • Z₂) :=
        hg.realRecessionFun_add_le hconv _ _
    _ = a * realRecessionFun f Z₁ + b * realRecessionFun f Z₂ := by
        rw [hg.realRecessionFun_smul hconv ha Z₁, hg.realRecessionFun_smul hconv hb Z₂]

private lemma not_strictConvexOn_of_pos_homog [Nontrivial V] {g : V → ℝ}
    (hhom : ∀ {t : ℝ}, 0 ≤ t → ∀ Z : V, g (t • Z) = t * g Z) :
    ¬ StrictConvexOn ℝ univ g := by
  intro hsc
  obtain ⟨Z, hZ⟩ := exists_ne (0 : V)
  have hne : Z ≠ (2 : ℝ) • Z := by
    intro h
    have h1 : (1 : ℝ) • Z = (2 : ℝ) • Z := by rwa [one_smul]
    have h2 : ((2 : ℝ) - 1) • Z = 0 := by rw [sub_smul, ← h1, sub_self]
    rw [show (2 : ℝ) - 1 = 1 by norm_num, one_smul] at h2
    exact hZ h2
  have hlt := hsc.2 (mem_univ Z) (mem_univ ((2 : ℝ) • Z)) hne (by norm_num : (0 : ℝ) < 2⁻¹)
    (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)
  have hcomb : (2⁻¹ : ℝ) • Z + (2⁻¹ : ℝ) • ((2 : ℝ) • Z) = ((3 / 2 : ℝ)) • Z := by
    rw [smul_smul, ← add_smul]; congr 1; norm_num
  rw [hcomb, hhom (by norm_num) Z, hhom (by norm_num) Z] at hlt
  simp only [smul_eq_mul] at hlt
  linarith

/-- On any nontrivial real normed space, the positively `1`-homogeneous real recession function of
a convex linear-growth integrand is never strictly convex. -/
theorem HasLinearGrowth.not_strictConvexOn_realRecessionFun [Nontrivial V] {f : V → ℝ} {c₁ c₂ : ℝ}
    (hg : HasLinearGrowth f c₁ c₂) (hconv : ConvexOn ℝ univ f) :
    ¬ StrictConvexOn ℝ univ (realRecessionFun f) :=
  not_strictConvexOn_of_pos_homog fun ht Z ↦ hg.realRecessionFun_smul hconv ht Z

end LinearGrowthRecession

/-! ### `μ`-elliptic integrands and area-type integrands -/

section MuEllipticDefs

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- An integrand `f : V → ℝ` on a real inner product space `V` is *`μ`-elliptic with ellipticity
constants `0 < lam ≤ Lam`* if `1 < μ`, `f` is `C²` and nonnegative, and its second Fréchet
derivative satisfies two-sided degenerate ellipticity bounds:
`lam * ‖A‖ ^ 2 / (1 + ‖B‖ ^ 2) ^ (μ / 2) ≤ D²f(B)(A, A) ≤ Lam * ‖A‖ ^ 2 / (1 + ‖B‖ ^ 2) ^ (1 / 2)`
for all `B, A : V`. -/
def IsMuEllipticWith (f : V → ℝ) (μ lam Lam : ℝ) : Prop :=
  1 < μ ∧ 0 < lam ∧ lam ≤ Lam ∧ ContDiff ℝ 2 f ∧ (∀ B, 0 ≤ f B) ∧
    ∀ B A : V,
      lam * ‖A‖ ^ 2 / (1 + ‖B‖ ^ 2) ^ (μ / 2) ≤ fderiv ℝ (fderiv ℝ f) B A A ∧
      fderiv ℝ (fderiv ℝ f) B A A ≤ Lam * ‖A‖ ^ 2 / (1 + ‖B‖ ^ 2) ^ ((1 : ℝ) / 2)

/-- Definitional equality expanding `IsMuEllipticWith f μ lam Lam`. -/
theorem isMuEllipticWith_def (f : V → ℝ) (μ lam Lam : ℝ) :
    IsMuEllipticWith f μ lam Lam =
      (1 < μ ∧ 0 < lam ∧ lam ≤ Lam ∧ ContDiff ℝ 2 f ∧ (∀ B, 0 ≤ f B) ∧
        ∀ B A : V,
          lam * ‖A‖ ^ 2 / (1 + ‖B‖ ^ 2) ^ (μ / 2) ≤ fderiv ℝ (fderiv ℝ f) B A A ∧
          fderiv ℝ (fderiv ℝ f) B A A ≤ Lam * ‖A‖ ^ 2 / (1 + ‖B‖ ^ 2) ^ ((1 : ℝ) / 2)) := rfl

/-- Simp characterization of `IsMuEllipticWith f μ lam Lam`. -/
@[simp, grind =] theorem isMuEllipticWith_iff {f : V → ℝ} {μ lam Lam : ℝ} :
    IsMuEllipticWith f μ lam Lam ↔
      1 < μ ∧ 0 < lam ∧ lam ≤ Lam ∧ ContDiff ℝ 2 f ∧ (∀ B, 0 ≤ f B) ∧
        ∀ B A : V,
          lam * ‖A‖ ^ 2 / (1 + ‖B‖ ^ 2) ^ (μ / 2) ≤ fderiv ℝ (fderiv ℝ f) B A A ∧
          fderiv ℝ (fderiv ℝ f) B A A ≤ Lam * ‖A‖ ^ 2 / (1 + ‖B‖ ^ 2) ^ ((1 : ℝ) / 2) := Iff.rfl

/-- An integrand `f : V → ℝ` is *`μ`-elliptic* if there exist constants `0 < lam ≤ Lam` such that
`IsMuEllipticWith f μ lam Lam`. -/
def IsMuElliptic (f : V → ℝ) (μ : ℝ) : Prop :=
  ∃ lam Lam, IsMuEllipticWith f μ lam Lam

/-- Definitional equality expanding `IsMuElliptic f μ`. -/
theorem isMuElliptic_def (f : V → ℝ) (μ : ℝ) :
    IsMuElliptic f μ = ∃ lam Lam, IsMuEllipticWith f μ lam Lam := rfl

/-- Simp characterization of `IsMuElliptic f μ`. -/
@[simp, grind =] theorem isMuElliptic_iff {f : V → ℝ} {μ : ℝ} :
    IsMuElliptic f μ ↔ ∃ lam Lam, IsMuEllipticWith f μ lam Lam := Iff.rfl

/-- Strict lower bound `1 < μ` from `TauCeti.IsMuEllipticWith`. -/
theorem IsMuEllipticWith.one_lt_mu {f : V → ℝ} {μ lam Lam : ℝ} (h : IsMuEllipticWith f μ lam Lam) :
    1 < μ := h.1

/-- Lower ellipticity constant positivity from `TauCeti.IsMuEllipticWith`. -/
theorem IsMuEllipticWith.pos_lam {f : V → ℝ} {μ lam Lam : ℝ} (h : IsMuEllipticWith f μ lam Lam) :
    0 < lam := h.2.1

/-- Ordering `lam ≤ Lam` between ellipticity constants from `TauCeti.IsMuEllipticWith`. -/
theorem IsMuEllipticWith.lam_le_Lam {f : V → ℝ} {μ lam Lam : ℝ}
    (h : IsMuEllipticWith f μ lam Lam) : lam ≤ Lam := h.2.2.1

/-- Upper ellipticity constant positivity from `TauCeti.IsMuEllipticWith`. -/
theorem IsMuEllipticWith.pos_Lam {f : V → ℝ} {μ lam Lam : ℝ} (h : IsMuEllipticWith f μ lam Lam) :
    0 < Lam := lt_of_lt_of_le h.pos_lam h.lam_le_Lam

/-- `C²` regularity from `TauCeti.IsMuEllipticWith`. -/
theorem IsMuEllipticWith.contDiff {f : V → ℝ} {μ lam Lam : ℝ} (h : IsMuEllipticWith f μ lam Lam) :
    ContDiff ℝ 2 f := h.2.2.2.1

/-- Nonnegativity `0 ≤ f B` from `TauCeti.IsMuEllipticWith`. -/
theorem IsMuEllipticWith.nonneg {f : V → ℝ} {μ lam Lam : ℝ} (h : IsMuEllipticWith f μ lam Lam)
    (B : V) : 0 ≤ f B := h.2.2.2.2.1 B

/-- Degenerate Hessian lower bound from `TauCeti.IsMuEllipticWith`. -/
theorem IsMuEllipticWith.hessian_lower {f : V → ℝ} {μ lam Lam : ℝ}
    (h : IsMuEllipticWith f μ lam Lam) (B A : V) :
    lam * ‖A‖ ^ 2 / (1 + ‖B‖ ^ 2) ^ (μ / 2) ≤ fderiv ℝ (fderiv ℝ f) B A A :=
  (h.2.2.2.2.2 B A).1

/-- Hessian upper bound from `TauCeti.IsMuEllipticWith`. -/
theorem IsMuEllipticWith.hessian_upper {f : V → ℝ} {μ lam Lam : ℝ}
    (h : IsMuEllipticWith f μ lam Lam) (B A : V) :
    fderiv ℝ (fderiv ℝ f) B A A ≤ Lam * ‖A‖ ^ 2 / (1 + ‖B‖ ^ 2) ^ ((1 : ℝ) / 2) :=
  (h.2.2.2.2.2 B A).2

/-- Existential packaging from `TauCeti.IsMuEllipticWith` to `TauCeti.IsMuElliptic`. -/
theorem IsMuEllipticWith.isMuElliptic {f : V → ℝ} {μ lam Lam : ℝ}
    (h : IsMuEllipticWith f μ lam Lam) : IsMuElliptic f μ := ⟨lam, Lam, h⟩

/-- Monotonicity of `TauCeti.IsMuEllipticWith` in the ellipticity exponent `μ`: if `μ₁ ≤ μ₂`,
every `μ₁`-elliptic integrand is also `μ₂`-elliptic with the same constants `lam, Lam`. -/
theorem IsMuEllipticWith.mono_mu {f : V → ℝ} {μ₁ μ₂ lam Lam : ℝ}
    (h : IsMuEllipticWith f μ₁ lam Lam) (hμ : μ₁ ≤ μ₂) : IsMuEllipticWith f μ₂ lam Lam := by
  refine ⟨lt_of_lt_of_le h.one_lt_mu hμ, h.pos_lam, h.lam_le_Lam, h.contDiff, h.nonneg,
    fun B A ↦ ⟨?_, h.hessian_upper B A⟩⟩
  have hbase : (1 : ℝ) ≤ 1 + ‖B‖ ^ 2 := by linarith [sq_nonneg ‖B‖]
  have hden_pos : 0 < (1 + ‖B‖ ^ 2) ^ (μ₁ / 2) := Real.rpow_pos_of_pos (by linarith) _
  have hpow : (1 + ‖B‖ ^ 2) ^ (μ₁ / 2) ≤ (1 + ‖B‖ ^ 2) ^ (μ₂ / 2) :=
    Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
  exact (div_le_div_of_nonneg_left (mul_nonneg h.pos_lam.le (sq_nonneg ‖A‖)) hden_pos hpow).trans
    (h.hessian_lower B A)

/-- Monotonicity of `TauCeti.IsMuElliptic` in the ellipticity exponent `μ`. -/
theorem IsMuElliptic.mono_mu {f : V → ℝ} {μ₁ μ₂ : ℝ} (h : IsMuElliptic f μ₁) (hμ : μ₁ ≤ μ₂) :
    IsMuElliptic f μ₂ := let ⟨lam, Lam, hw⟩ := h; ⟨lam, Lam, hw.mono_mu hμ⟩

/-- Strict positive-definiteness of the Hessian of a `μ`-elliptic integrand in every nonzero
direction `A ≠ 0`. -/
theorem IsMuEllipticWith.hessian_pos_of_ne_zero {f : V → ℝ} {μ lam Lam : ℝ}
    (h : IsMuEllipticWith f μ lam Lam) (B : V) {A : V} (hA : A ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ f) B A A := by
  have hnum : 0 < lam * ‖A‖ ^ 2 := mul_pos h.pos_lam (sq_pos_of_pos (norm_pos_iff.2 hA))
  have hden : 0 < (1 + ‖B‖ ^ 2) ^ (μ / 2) := Real.rpow_pos_of_pos (by positivity) _
  exact (div_pos hnum hden).trans_le (h.hessian_lower B A)

/-- Strict positive-definiteness of the Hessian of `TauCeti.IsMuElliptic` for `A ≠ 0`. -/
theorem IsMuElliptic.hessian_pos_of_ne_zero {f : V → ℝ} {μ : ℝ} (h : IsMuElliptic f μ) (B : V)
    {A : V} (hA : A ≠ 0) : 0 < fderiv ℝ (fderiv ℝ f) B A A :=
  let ⟨_, _, hw⟩ := h; hw.hessian_pos_of_ne_zero B hA

private lemma hasDerivAt_line_first {f : V → ℝ} (hf : ContDiff ℝ 2 f) (x d : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • d)) (fderiv ℝ f (x + t • d) d) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add x
  have hf_diff : DifferentiableAt ℝ f (x + t • d) :=
    (hf.differentiable (by norm_num)).differentiableAt
  exact hf_diff.hasFDerivAt.comp_hasDerivAt t hline

private lemma hasDerivAt_line_second {f : V → ℝ} (hf : ContDiff ℝ 2 f) (x d : V) (t : ℝ) :
    HasDerivAt (deriv (fun s : ℝ ↦ f (x + s • d))) (fderiv ℝ (fderiv ℝ f) (x + t • d) d d) t := by
  have hderiv_eq : deriv (fun s : ℝ ↦ f (x + s • d)) = fun s : ℝ ↦ fderiv ℝ f (x + s • d) d :=
    funext fun s ↦ (hasDerivAt_line_first hf x d s).deriv
  rw [hderiv_eq]
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add x
  have hfd_contDiff : ContDiff ℝ 1 (fderiv ℝ f) := ((contDiff_succ_iff_fderiv (n := 1)).1 hf).2.2
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) (x + t • d) :=
    (hfd_contDiff.differentiable (by norm_num)).differentiableAt
  have hcomp := hfd_diff.hasFDerivAt.comp_hasDerivAt t hline
  have heval : HasFDerivAt (fun L : V →L[ℝ] ℝ ↦ L d) (ContinuousLinearMap.apply ℝ ℝ d)
      (fderiv ℝ f (x + t • d)) := (ContinuousLinearMap.apply ℝ ℝ d).hasFDerivAt
  have hres := heval.comp_hasDerivAt t hcomp
  exact hres

/-- Every `μ`-elliptic integrand is strictly convex on `Set.univ`. -/
theorem IsMuEllipticWith.strictConvexOn {f : V → ℝ} {μ lam Lam : ℝ}
    (h : IsMuEllipticWith f μ lam Lam) : StrictConvexOn ℝ univ f := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  let d : V := y - x
  have hd : d ≠ 0 := sub_ne_zero.2 hxy.symm
  let g : ℝ → ℝ := fun t ↦ f (x + t • d)
  have hg_cont : Continuous g :=
    h.contDiff.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hg_d2 : ∀ t : ℝ, 0 < (deriv^[2] g) t := fun t ↦ by
    change 0 < deriv (deriv g) t
    rw [(hasDerivAt_line_second h.contDiff x d t).deriv]
    exact h.hessian_pos_of_ne_zero (x + t • d) hd
  have hsc := strictConvexOn_univ_of_deriv2_pos hg_cont hg_d2
  have hlt := hsc.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) zero_ne_one ha hb hab
  simp only [g, smul_eq_mul, mul_zero, mul_one, zero_add, zero_smul, add_zero, one_smul] at hlt
  have hpt : x + b • d = a • x + b • y := by
    have ha' : a = 1 - b := by linarith
    rw [ha', sub_smul, one_smul, smul_sub]; abel
  have hend : x + d = y := by simp only [d, add_sub_cancel]
  simpa only [hpt, hend, smul_eq_mul] using hlt

/-- Every `μ`-elliptic integrand is convex on `Set.univ`. -/
theorem IsMuEllipticWith.convexOn {f : V → ℝ} {μ lam Lam : ℝ}
    (h : IsMuEllipticWith f μ lam Lam) : ConvexOn ℝ univ f := h.strictConvexOn.convexOn

/-- Every `TauCeti.IsMuElliptic` integrand is strictly convex on `Set.univ`. -/
theorem IsMuElliptic.strictConvexOn {f : V → ℝ} {μ : ℝ} (h : IsMuElliptic f μ) :
    StrictConvexOn ℝ univ f := let ⟨_, _, hw⟩ := h; hw.strictConvexOn

/-- Every `TauCeti.IsMuElliptic` integrand is convex on `Set.univ`. -/
theorem IsMuElliptic.convexOn {f : V → ℝ} {μ : ℝ} (h : IsMuElliptic f μ) :
    ConvexOn ℝ univ f := h.strictConvexOn.convexOn

/-- No integrand is `μ`-elliptic when `μ ≤ 1`. -/
theorem not_isMuElliptic_of_le_one {f : V → ℝ} {μ : ℝ} (hμ : μ ≤ 1) : ¬ IsMuElliptic f μ := by
  rintro ⟨_, _, hw⟩; linarith [hw.one_lt_mu]

/-- On any nontrivial real inner product space, no constant function is `μ`-elliptic. -/
theorem not_isMuElliptic_const [Nontrivial V] (c μ : ℝ) :
    ¬ IsMuElliptic (fun _ : V ↦ c) μ := by
  intro h
  obtain ⟨A, hA⟩ := exists_ne (0 : V)
  have hpos := h.hessian_pos_of_ne_zero 0 hA
  have hf1 : fderiv ℝ (fun _ : V ↦ c) = fun _ ↦ (0 : V →L[ℝ] ℝ) :=
    funext fun _ ↦ fderiv_const_apply c
  rw [hf1, fderiv_const_apply (0 : V →L[ℝ] ℝ)] at hpos
  simp at hpos

/-- On any nontrivial real inner product space, the norm `Z ↦ ‖Z‖` is not `μ`-elliptic for any `μ`
(since it fails strict convexity along rays). -/
theorem not_isMuElliptic_norm [Nontrivial V] (μ : ℝ) :
    ¬ IsMuElliptic (fun Z : V ↦ ‖Z‖) μ := fun h ↦
  not_strictConvexOn_of_pos_homog (g := fun Z : V ↦ ‖Z‖)
    (fun ht Z ↦ by rw [norm_smul, Real.norm_of_nonneg ht]) h.strictConvexOn

end MuEllipticDefs

/-! ### Area-type integrands `m_p(Z) = (1 + ‖Z‖ ^ p) ^ (1 / p)` -/

section AreaTypeBasic

variable {V : Type*} [SeminormedAddCommGroup V]

/-- The *area-type integrand* `m_p(Z) = (1 + ‖Z‖ ^ p) ^ (1 / p)` on a seminormed group `V`.
For `p = 2` this is the minimal-surface integrand `√(1 + ‖Z‖ ^ 2)`. -/
noncomputable def areaTypeIntegrand (p : ℝ) (Z : V) : ℝ :=
  (1 + ‖Z‖ ^ p) ^ (1 / p)

/-- Definitional equality expanding `areaTypeIntegrand p Z`. -/
theorem areaTypeIntegrand_def (p : ℝ) (Z : V) :
    areaTypeIntegrand p Z = (1 + ‖Z‖ ^ p) ^ (1 / p) := rfl

/-- At `0`, the area-type integrand evaluates to `1` whenever `0 < p`. -/
@[simp, grind =] theorem areaTypeIntegrand_zero {p : ℝ} (hp : 0 < p) :
    areaTypeIntegrand (V := V) p 0 = 1 := by
  rw [areaTypeIntegrand_def, norm_zero, Real.zero_rpow hp.ne', add_zero, Real.one_rpow]

/-- Pointwise nonnegativity of `TauCeti.areaTypeIntegrand`. -/
theorem areaTypeIntegrand_nonneg (p : ℝ) (Z : V) : 0 ≤ areaTypeIntegrand p Z :=
  Real.rpow_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg (norm_nonneg Z) p)) _

private lemma areaTypeIntegrand_eq_comp_norm_sq {p : ℝ} (B : V) :
    areaTypeIntegrand p B = (1 + (‖B‖ ^ 2) ^ (p / 2)) ^ (1 / p) := by
  rw [areaTypeIntegrand_def]
  have hr : (‖B‖ ^ 2) ^ (p / 2) = ‖B‖ ^ p := by
    rw [← Real.rpow_natCast ‖B‖ 2, ← Real.rpow_mul (norm_nonneg B)]
    congr 1; push_cast; ring
  rw [hr]

private lemma areaTypeIntegrand_two_eq (B : V) :
    areaTypeIntegrand 2 B = (1 + ‖B‖ ^ 2) ^ ((1 : ℝ) / 2) := by
  rw [areaTypeIntegrand_def, Real.rpow_two]

end AreaTypeBasic

section AreaTypeLinearGrowth

variable {V : Type*} [NormedAddCommGroup V]

/-- For every `1 ≤ p`, the area-type integrand `m_p(Z) = (1 + ‖Z‖ ^ p) ^ (1 / p)` has linear growth
with constants `c₁ = 1` and `c₂ = 1`: `‖Z‖ ≤ m_p(Z) ≤ 1 + ‖Z‖`. -/
theorem hasLinearGrowth_areaTypeIntegrand {p : ℝ} (hp : 1 ≤ p) :
    HasLinearGrowth (areaTypeIntegrand (V := V) p) 1 1 := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  refine ⟨zero_lt_one, zero_lt_one, fun Z ↦ ⟨?_, ?_⟩⟩
  · rw [one_mul, areaTypeIntegrand_def]
    have h1 : (‖Z‖ ^ p) ^ (1 / p) ≤ (1 + ‖Z‖ ^ p) ^ (1 / p) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg Z) p) (by linarith)
        (div_nonneg zero_le_one hp_pos.le)
    have hinv : (‖Z‖ ^ p) ^ (1 / p) = ‖Z‖ := by
      rw [one_div]; exact Real.rpow_rpow_inv (norm_nonneg Z) hp_pos.ne'
    rwa [hinv] at h1
  · rw [one_mul, areaTypeIntegrand_def]
    have hr : 0 ≤ ‖Z‖ := norm_nonneg Z
    have hsum_pos : 0 < 1 + ‖Z‖ := by linarith
    have hpow1 : (1 / (1 + ‖Z‖)) ^ p ≤ 1 / (1 + ‖Z‖) :=
      Real.rpow_le_self_of_le_one (by positivity) ((div_le_one hsum_pos).2 (by linarith)) hp
    have hpow2 : (‖Z‖ / (1 + ‖Z‖)) ^ p ≤ ‖Z‖ / (1 + ‖Z‖) :=
      Real.rpow_le_self_of_le_one (by positivity) ((div_le_one hsum_pos).2 (by linarith)) hp
    have hcomb : (1 / (1 + ‖Z‖)) ^ p + (‖Z‖ / (1 + ‖Z‖)) ^ p ≤ 1 := by
      have hadd : 1 / (1 + ‖Z‖) + ‖Z‖ / (1 + ‖Z‖) = 1 := by
        rw [← add_div, div_self hsum_pos.ne']
      linarith
    have hmul : 1 + ‖Z‖ ^ p ≤ (1 + ‖Z‖) ^ p := by
      rw [Real.div_rpow zero_le_one hsum_pos.le, Real.one_rpow,
        Real.div_rpow hr hsum_pos.le, ← add_div] at hcomb
      exact (div_le_one (Real.rpow_pos_of_pos hsum_pos p)).1 hcomb
    have h2 : (1 + ‖Z‖ ^ p) ^ (1 / p) ≤ ((1 + ‖Z‖) ^ p) ^ (1 / p) :=
      Real.rpow_le_rpow (by positivity) hmul (div_nonneg zero_le_one hp_pos.le)
    have hinv : ((1 + ‖Z‖) ^ p) ^ (1 / p) = 1 + ‖Z‖ := by
      rw [one_div]; exact Real.rpow_rpow_inv hsum_pos.le hp_pos.ne'
    rwa [hinv] at h2

end AreaTypeLinearGrowth

section AreaTypeEllipticity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private noncomputable def innerCLM : V →L[ℝ] V →L[ℝ] ℝ :=
  { toFun := innerSL ℝ
    map_add' := map_add (innerSL ℝ)
    map_smul' := fun _ _ ↦ by simp
    cont := (innerSL ℝ).continuous }

private lemma innerCLM_apply (x y : V) : innerCLM x y = ⟪x, y⟫ := rfl

private lemma hasFDerivAt_norm_sq' (B : V) :
    HasFDerivAt (fun x : V ↦ ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ B) B := by
  simpa only [Nat.cast_ofNat, ← Nat.cast_smul_eq_nsmul ℝ 2] using
    (hasStrictFDerivAt_norm_sq B).hasFDerivAt

private lemma hasFDerivAt_areaTypeIntegrand_two (B : V) :
    HasFDerivAt (areaTypeIntegrand (V := V) 2)
      ((1 + ‖B‖ ^ 2) ^ (-(1 : ℝ) / 2) • innerCLM B) B := by
  have h1 := (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 2)
    (Or.inl (by positivity))).comp_hasFDerivAt B ((hasFDerivAt_norm_sq' B).const_add (1 : ℝ))
  have hfun : ((fun t : ℝ ↦ t ^ ((1 : ℝ) / 2)) ∘ fun x : V ↦ 1 + ‖x‖ ^ 2) =
      areaTypeIntegrand (V := V) 2 := funext fun x ↦ (areaTypeIntegrand_two_eq x).symm
  have hder : (((1 : ℝ) / 2 * (1 + ‖B‖ ^ 2) ^ ((1 : ℝ) / 2 - 1)) • ((2 : ℝ) • innerSL ℝ B)) =
      (1 + ‖B‖ ^ 2) ^ (-(1 : ℝ) / 2) • innerCLM B := by
    rw [smul_smul, show ((1 : ℝ) / 2 - 1) = -(1 : ℝ) / 2 by norm_num]; congr 1; ring
  rwa [hfun, hder] at h1

private lemma hasFDerivAt_fderiv_areaTypeIntegrand_two (B : V) :
    HasFDerivAt (fderiv ℝ (areaTypeIntegrand (V := V) 2))
      ((1 + ‖B‖ ^ 2) ^ (-(1 : ℝ) / 2) • innerCLM +
        ((-(1 + ‖B‖ ^ 2) ^ (-(3 : ℝ) / 2)) • innerSL ℝ B).smulRight (innerCLM B)) B := by
  rw [show fderiv ℝ (areaTypeIntegrand (V := V) 2) =
      fun x : V ↦ (1 + ‖x‖ ^ 2) ^ (-(1 : ℝ) / 2) • innerCLM x from
    funext fun x ↦ (hasFDerivAt_areaTypeIntegrand_two x).fderiv]
  have hcoeff : HasFDerivAt (fun x : V ↦ (1 + ‖x‖ ^ 2) ^ (-(1 : ℝ) / 2))
      ((-(1 + ‖B‖ ^ 2) ^ (-(3 : ℝ) / 2)) • innerSL ℝ B) B := by
    have h1 := (Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 2)
      (Or.inl (by positivity))).comp_hasFDerivAt B ((hasFDerivAt_norm_sq' B).const_add (1 : ℝ))
    have hder : ((-(1 : ℝ) / 2 * (1 + ‖B‖ ^ 2) ^ (-(1 : ℝ) / 2 - 1)) • ((2 : ℝ) • innerSL ℝ B)) =
        (-(1 + ‖B‖ ^ 2) ^ (-(3 : ℝ) / 2)) • innerSL ℝ B := by
      rw [smul_smul, show (-(1 : ℝ) / 2 - 1) = -(3 : ℝ) / 2 by norm_num]; congr 1; ring
    rwa [hder] at h1
  exact hcoeff.smul (innerCLM (V := V)).hasFDerivAt

private lemma contDiff_areaTypeIntegrand_two : ContDiff ℝ 2 (areaTypeIntegrand (V := V) 2) := by
  rw [show areaTypeIntegrand (V := V) 2 = fun x : V ↦ ((1 : ℝ) + ⟪x, x⟫) ^ ((1 : ℝ) / 2) by
    ext x; rw [areaTypeIntegrand_two_eq, real_inner_self_eq_norm_sq]]
  exact (contDiff_const.add (contDiff_id.inner ℝ contDiff_id)).rpow_const_of_ne fun x ↦ by
    rw [real_inner_self_eq_norm_sq]; positivity

/-- **Sharp `3`-ellipticity of the minimal-surface integrand `m_2(Z) = √(1 + ‖Z‖ ^ 2)`.** On any
real inner product space `V`, `areaTypeIntegrand 2` satisfies `IsMuEllipticWith ... 3 1 1` with
exact unit ellipticity constants `lam = Lam = 1`. -/
theorem isMuEllipticWith_areaTypeIntegrand_two :
    IsMuEllipticWith (areaTypeIntegrand (V := V) 2) 3 1 1 := by
  refine ⟨by norm_num, zero_lt_one, le_rfl, contDiff_areaTypeIntegrand_two,
    areaTypeIntegrand_nonneg 2, fun B A ↦ ?_⟩
  rw [(hasFDerivAt_fderiv_areaTypeIntegrand_two B).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerCLM_apply,
    innerSL_apply_apply, smul_eq_mul, real_inner_self_eq_norm_sq]
  set s : ℝ := 1 + ‖B‖ ^ 2
  have hs_pos : 0 < s := by positivity
  have hcs : ⟪B, A⟫ ^ 2 ≤ ‖B‖ ^ 2 * ‖A‖ ^ 2 := by
    have h1 := abs_real_inner_le_norm B A
    nlinarith [sq_abs ⟪B, A⟫, abs_nonneg ⟪B, A⟫, norm_nonneg B, norm_nonneg A]
  have hpow1 : s ^ (-(1 : ℝ) / 2) = 1 / s ^ ((1 : ℝ) / 2) := by
    rw [neg_div, Real.rpow_neg hs_pos.le, ← one_div]
  have hpow3 : s ^ (-(3 : ℝ) / 2) = 1 / s ^ ((3 : ℝ) / 2) := by
    rw [neg_div, Real.rpow_neg hs_pos.le, one_div]
  have hpow_rel : s ^ ((3 : ℝ) / 2) = s * s ^ ((1 : ℝ) / 2) := by
    rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hs_pos, Real.rpow_one]
  have hs12_pos : 0 < s ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hs_pos _
  have hs32_pos : 0 < s ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hs_pos _
  constructor
  · rw [one_mul, hpow1, hpow3]
    have hcomb : 1 / s ^ ((1 : ℝ) / 2) * ‖A‖ ^ 2 + -(1 / s ^ ((3 : ℝ) / 2)) * ⟪B, A⟫ * ⟪B, A⟫ =
        (s * ‖A‖ ^ 2 - ⟪B, A⟫ ^ 2) / s ^ ((3 : ℝ) / 2) := by
      rw [hpow_rel]; field_simp [hs_pos.ne', hs12_pos.ne']; ring
    rw [hcomb]
    exact div_le_div_of_nonneg_right (by dsimp only [s]; linarith) hs32_pos.le
  · rw [one_mul, hpow1, hpow3]
    have hneg : -(1 / s ^ ((3 : ℝ) / 2)) * ⟪B, A⟫ * ⟪B, A⟫ ≤ 0 := by
      have : 0 ≤ 1 / s ^ ((3 : ℝ) / 2) := by positivity
      nlinarith [sq_nonneg ⟪B, A⟫]
    linarith [show 1 / s ^ ((1 : ℝ) / 2) * ‖A‖ ^ 2 = ‖A‖ ^ 2 / s ^ ((1 : ℝ) / 2) by ring]

/-- The minimal-surface integrand `areaTypeIntegrand 2` is `3`-elliptic on any real inner product
space `V`. -/
theorem isMuElliptic_areaTypeIntegrand_two : IsMuElliptic (areaTypeIntegrand (V := V) 2) 3 :=
  isMuEllipticWith_areaTypeIntegrand_two.isMuElliptic

private lemma hasDerivAt_areaProfile_first {p s : ℝ} (hp : 1 < p) (hs : 0 < s) :
    HasDerivAt (fun t : ℝ ↦ (1 + t ^ (p / 2)) ^ (1 / p))
      ((1 / 2) * (1 + s ^ (p / 2)) ^ (1 / p - 1) * s ^ (p / 2 - 1)) s := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hu_pos : 0 < 1 + s ^ (p / 2) := by positivity
  have hinner : HasDerivAt (fun t : ℝ ↦ 1 + t ^ (p / 2)) ((p / 2) * s ^ (p / 2 - 1)) s := by
    simpa only [mul_one] using
      (Real.hasDerivAt_rpow_const (p := p / 2) (Or.inl hs.ne')).const_add (1 : ℝ)
  have hcomp := (Real.hasDerivAt_rpow_const (x := 1 + s ^ (p / 2)) (p := 1 / p)
    (Or.inl hu_pos.ne')).comp s hinner
  rwa [show 1 / p * (1 + s ^ (p / 2)) ^ (1 / p - 1) * (p / 2 * s ^ (p / 2 - 1)) =
      1 / 2 * (1 + s ^ (p / 2)) ^ (1 / p - 1) * s ^ (p / 2 - 1) by field_simp [hp_pos.ne']]
    at hcomp

private lemma hasDerivAt_areaProfile_second {p s : ℝ} (hp : 1 < p) (hs : 0 < s) :
    HasDerivAt (fun t : ℝ ↦ (1 + t ^ (p / 2)) ^ (1 / p - 1) * t ^ (p / 2 - 1))
      ((1 / 2) * (1 + s ^ (p / 2)) ^ (1 / p - 2) * s ^ (p / 2 - 2) *
        ((p - 1) - (1 + s ^ (p / 2)))) s := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hu_pos : 0 < 1 + s ^ (p / 2) := by positivity
  have hinner : HasDerivAt (fun t : ℝ ↦ 1 + t ^ (p / 2)) ((p / 2) * s ^ (p / 2 - 1)) s := by
    simpa only [mul_one] using
      (Real.hasDerivAt_rpow_const (p := p / 2) (Or.inl hs.ne')).const_add (1 : ℝ)
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 + t ^ (p / 2)) ^ (1 / p - 1))
      ((1 / p - 1) * (1 + s ^ (p / 2)) ^ (1 / p - 1 - 1) * ((p / 2) * s ^ (p / 2 - 1))) s := by
    have hc := (Real.hasDerivAt_rpow_const (x := 1 + s ^ (p / 2)) (p := 1 / p - 1)
      (Or.inl hu_pos.ne')).comp s hinner
    exact hc
  have hmul := h1.mul (Real.hasDerivAt_rpow_const (p := p / 2 - 1) (Or.inl hs.ne'))
  have hpow_u : (1 + s ^ (p / 2)) ^ (1 / p - 1) =
      (1 + s ^ (p / 2)) ^ (1 / p - 2) * (1 + s ^ (p / 2)) := by
    rw [← Real.rpow_add_one hu_pos.ne']; congr 1; ring
  have hpow_s : s ^ (p / 2 - 1) * s ^ (p / 2 - 1) = s ^ (p / 2 - 2) * s ^ (p / 2) := by
    rw [← Real.rpow_add hs, ← Real.rpow_add hs]; congr 1; ring
  have hder :
      (1 / p - 1) * (1 + s ^ (p / 2)) ^ (1 / p - 1 - 1) * (p / 2 * s ^ (p / 2 - 1)) *
          s ^ (p / 2 - 1) +
        (1 + s ^ (p / 2)) ^ (1 / p - 1) * ((p / 2 - 1) * s ^ (p / 2 - 1 - 1)) =
      1 / 2 * (1 + s ^ (p / 2)) ^ (1 / p - 2) * s ^ (p / 2 - 2) *
        ((p - 1) - (1 + s ^ (p / 2))) := by
    rw [show (1 / p - 1 - 1 : ℝ) = 1 / p - 2 by ring, show (p / 2 - 1 - 1 : ℝ) = p / 2 - 2 by ring,
      hpow_u]
    have hrearr :
        (1 / p - 1) * (1 + s ^ (p / 2)) ^ (1 / p - 2) * (p / 2 * s ^ (p / 2 - 1)) *
            s ^ (p / 2 - 1) =
        (1 / p - 1) * (p / 2) * (1 + s ^ (p / 2)) ^ (1 / p - 2) *
          (s ^ (p / 2 - 1) * s ^ (p / 2 - 1)) := by ring
    rw [hrearr, hpow_s]; field_simp [hp_pos.ne']; ring
  rwa [hder] at hmul

private lemma areaTypeIntegrand_hessian_formula {p : ℝ} (hp : 1 < p) {B : V} (hB : B ≠ 0) (A : V) :
    fderiv ℝ (fderiv ℝ (areaTypeIntegrand (V := V) p)) B A A =
      (1 + ‖B‖ ^ p) ^ (1 / p - 1) * ‖B‖ ^ (p - 2) * (‖A‖ ^ 2 - ⟪B, A⟫ ^ 2 / ‖B‖ ^ 2) +
        (p - 1) * (1 + ‖B‖ ^ p) ^ (1 / p - 2) * ‖B‖ ^ (p - 2) * (⟪B, A⟫ ^ 2 / ‖B‖ ^ 2) := by
  have hr_pos : 0 < ‖B‖ := norm_pos_iff.2 hB
  let c : ℝ → ℝ := fun t ↦ (1 + t ^ (p / 2)) ^ (1 / p - 1) * t ^ (p / 2 - 1)
  let c' : ℝ → ℝ := fun t ↦
    (1 + t ^ (p / 2)) ^ (1 / p - 2) * t ^ (p / 2 - 2) * ((p - 1) - (1 + t ^ (p / 2)))
  let g : V → V →L[ℝ] ℝ := fun x ↦ c (‖x‖ ^ 2) • innerCLM x
  have hev : fderiv ℝ (areaTypeIntegrand (V := V) p) =ᶠ[𝓝 B] g := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hB] with x hx
    have hcomp := (hasDerivAt_areaProfile_first hp
      (sq_pos_of_pos (norm_pos_iff.2 hx))).comp_hasFDerivAt x (hasFDerivAt_norm_sq' x)
    rw [show ((fun t : ℝ ↦ (1 + t ^ (p / 2)) ^ (1 / p)) ∘ fun y : V ↦ ‖y‖ ^ 2) =
        areaTypeIntegrand (V := V) p from funext fun y ↦ (areaTypeIntegrand_eq_comp_norm_sq y).symm]
      at hcomp
    rw [hcomp.fderiv, smul_smul]; change _ = c (‖x‖ ^ 2) • innerSL ℝ x; congr 1; dsimp [c]; ring
  have hg_coeff : HasFDerivAt (fun x : V ↦ c (‖x‖ ^ 2)) (c' (‖B‖ ^ 2) • innerSL ℝ B) B := by
    have h1 := (hasDerivAt_areaProfile_second hp (sq_pos_of_pos hr_pos)).comp_hasFDerivAt
      B (hasFDerivAt_norm_sq' B)
    rwa [show ((1 / 2 * (1 + (‖B‖ ^ 2) ^ (p / 2)) ^ (1 / p - 2) * (‖B‖ ^ 2) ^ (p / 2 - 2) *
        ((p - 1) - (1 + (‖B‖ ^ 2) ^ (p / 2)))) • ((2 : ℝ) • innerSL ℝ B)) =
        c' (‖B‖ ^ 2) • innerSL ℝ B by rw [smul_smul]; congr 1; dsimp [c']; ring] at h1
  rw [((hg_coeff.smul (innerCLM (V := V)).hasFDerivAt).congr_of_eventuallyEq hev).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerCLM_apply,
    innerSL_apply_apply, smul_eq_mul, real_inner_self_eq_norm_sq, c, c']
  have hrp : (‖B‖ ^ 2) ^ (p / 2) = ‖B‖ ^ p := by
    rw [← Real.rpow_natCast ‖B‖ 2, ← Real.rpow_mul (norm_nonneg B)]; congr 1; push_cast; ring
  have hrp2 : (‖B‖ ^ 2) ^ (p / 2 - 1) = ‖B‖ ^ (p - 2) := by
    rw [← Real.rpow_natCast ‖B‖ 2, ← Real.rpow_mul (norm_nonneg B)]; congr 1; push_cast; ring
  have hrp4 : (‖B‖ ^ 2) ^ (p / 2 - 2) = ‖B‖ ^ (p - 2) / ‖B‖ ^ 2 := by
    rw [← Real.rpow_natCast ‖B‖ 2, ← Real.rpow_mul (norm_nonneg B), ← Real.rpow_sub hr_pos]
    congr 1; push_cast; ring
  have hu_pos : 0 < 1 + ‖B‖ ^ p := by positivity
  have hu_rel : (1 + ‖B‖ ^ p) ^ (1 / p - 1) = (1 + ‖B‖ ^ p) ^ (1 / p - 2) * (1 + ‖B‖ ^ p) := by
    rw [← Real.rpow_add_one hu_pos.ne']; congr 1; ring
  rw [hrp, hrp2, hrp4, hu_rel]; field_simp [hr_pos.ne']; ring

private lemma areaTypeIntegrand_eigenvalue_bounds {p r : ℝ} (hp : 1 < p) (hr1 : 1 ≤ r) :
    let lam : ℝ := min 1 (p - 1) * (2 : ℝ) ^ (1 / p - 2)
    let Lam : ℝ := max 1 (p - 1) * (2 : ℝ) ^ ((1 : ℝ) / 2)
    let u : ℝ := 1 + r ^ p
    lam / (1 + r ^ 2) ^ ((p + 1) / 2) ≤ u ^ (1 / p - 1) * r ^ (p - 2) ∧
    lam / (1 + r ^ 2) ^ ((p + 1) / 2) ≤ (p - 1) * u ^ (1 / p - 2) * r ^ (p - 2) ∧
    u ^ (1 / p - 1) * r ^ (p - 2) ≤ Lam / (1 + r ^ 2) ^ ((1 : ℝ) / 2) ∧
    (p - 1) * u ^ (1 / p - 2) * r ^ (p - 2) ≤ Lam / (1 + r ^ 2) ^ ((1 : ℝ) / 2) := by
  intro lam Lam u
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hrp_pos : 0 < r ^ p := Real.rpow_pos_of_pos hr_pos p
  have hu_pos : 0 < u := by positivity
  have hu_ge : r ^ p ≤ u := by dsimp [u]; linarith
  have hu_le : u ≤ 2 * r ^ p := by have := Real.one_le_rpow hr1 hp_pos.le; dsimp [u]; linarith
  have hexp1 : 1 / p - 1 ≤ 0 := by have := (div_le_one hp_pos).2 hp.le; linarith
  have hexp2 : 1 / p - 2 ≤ 0 := by linarith
  have hden_p1_ge : r ^ (p + 1) ≤ (1 + r ^ 2) ^ ((p + 1) / 2) := by
    have h1 := Real.rpow_le_rpow (sq_nonneg r) (by linarith : r ^ 2 ≤ 1 + r ^ 2)
      (by linarith : 0 ≤ (p + 1) / 2)
    have h2 : (r ^ 2) ^ ((p + 1) / 2) = r ^ (p + 1) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr_pos.le]; congr 1; push_cast; ring
    rwa [h2] at h1
  have hr_up : r ^ (-1 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) / (1 + r ^ 2) ^ ((1 : ℝ) / 2) := by
    have hr2_ge : (1 : ℝ) ≤ r ^ 2 := by nlinarith
    have h1 := Real.rpow_le_rpow (by positivity) (by linarith : 1 + r ^ 2 ≤ 2 * r ^ 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [Real.mul_rpow (by norm_num) (sq_nonneg r)] at h1
    have h2 : (r ^ 2) ^ ((1 : ℝ) / 2) = r := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr_pos.le]; norm_num
    rw [h2] at h1
    rw [Real.rpow_neg hr_pos.le, Real.rpow_one, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left h1 (inv_pos.2 hr_pos).le).trans_eq (by field_simp [hr_pos.ne'])
  have hpow_m1 : r ^ (p * (1 / p - 1)) * r ^ (p - 2) = r ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hr_pos]; congr 1; field_simp [hp_pos.ne']; ring
  have hpow_mp1 : r ^ (p * (1 / p - 2)) * r ^ (p - 2) = r ^ (-(p + 1)) := by
    rw [← Real.rpow_add hr_pos]; congr 1; field_simp [hp_pos.ne']; ring
  have hu1_lo := Real.rpow_le_rpow_of_nonpos hu_pos hu_le hexp1
  have hu2_lo := Real.rpow_le_rpow_of_nonpos hu_pos hu_le hexp2
  have hu1_hi := Real.rpow_le_rpow_of_nonpos hrp_pos hu_ge hexp1
  have hu2_hi := Real.rpow_le_rpow_of_nonpos hrp_pos hu_ge hexp2
  rw [Real.mul_rpow (by norm_num) hrp_pos.le, ← Real.rpow_mul hr_pos.le] at hu1_lo hu2_lo
  rw [← Real.rpow_mul hr_pos.le] at hu1_hi hu2_hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hlam_le : lam ≤ (2 : ℝ) ^ (1 / p - 1) :=
      (mul_le_mul (min_le_left _ _) (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
        (by positivity) zero_le_one).trans_eq (one_mul _)
    have hr_le : r ≤ r ^ (p + 1) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hr1 (by linarith : 1 ≤ p + 1)
    have hr_inv : 1 / (1 + r ^ 2) ^ ((p + 1) / 2) ≤ r ^ (-1 : ℝ) := by
      rw [Real.rpow_neg hr_pos.le, Real.rpow_one, one_div]
      exact inv_anti₀ hr_pos (hr_le.trans hden_p1_ge)
    exact (show lam / (1 + r ^ 2) ^ ((p + 1) / 2) = lam * (1 / (1 + r ^ 2) ^ ((p + 1) / 2)) by ring
      ).trans_le ((mul_le_mul hlam_le hr_inv (by positivity) (by positivity)).trans
      ((show (2 : ℝ) ^ (1 / p - 1) * r ^ (-1 : ℝ) =
        (2 : ℝ) ^ (1 / p - 1) * r ^ (p * (1 / p - 1)) * r ^ (p - 2) by rw [← hpow_m1]; ring
      ).trans_le (mul_le_mul_of_nonneg_right hu1_lo (Real.rpow_nonneg hr_pos.le _))))
  · have hr_inv : 1 / (1 + r ^ 2) ^ ((p + 1) / 2) ≤ r ^ (-(p + 1)) := by
      rw [Real.rpow_neg hr_pos.le, one_div]
      exact inv_anti₀ (Real.rpow_pos_of_pos hr_pos _) hden_p1_ge
    calc
      lam / (1 + r ^ 2) ^ ((p + 1) / 2) = lam * (1 / (1 + r ^ 2) ^ ((p + 1) / 2)) := by ring
      _ ≤ (p - 1) * (2 : ℝ) ^ (1 / p - 2) * r ^ (-(p + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) hr_inv
            (by positivity) (mul_nonneg (sub_pos.2 hp).le (by positivity))
      _ = (p - 1) * ((2 : ℝ) ^ (1 / p - 2) * r ^ (p * (1 / p - 2)) * r ^ (p - 2)) := by
          rw [← hpow_mp1]; ring
      _ ≤ (p - 1) * (u ^ (1 / p - 2) * r ^ (p - 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hu2_lo (Real.rpow_nonneg hr_pos.le _)) (sub_pos.2 hp).le
      _ = (p - 1) * u ^ (1 / p - 2) * r ^ (p - 2) := by ring
  · have h2_le : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ Lam :=
      (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    exact ((mul_le_mul_of_nonneg_right hu1_hi
      (Real.rpow_nonneg hr_pos.le _)).trans_eq hpow_m1).trans
      (hr_up.trans (div_le_div_of_nonneg_right h2_le (by positivity)))
  · have hr_pow : r ^ (-(p + 1)) ≤ r ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
    calc
      (p - 1) * u ^ (1 / p - 2) * r ^ (p - 2) = (p - 1) * (u ^ (1 / p - 2) * r ^ (p - 2)) := by ring
      _ ≤ (p - 1) * r ^ (-(p + 1)) :=
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hu2_hi (Real.rpow_nonneg hr_pos.le _)) (sub_pos.2 hp).le
          ).trans_eq (by rw [hpow_mp1])
      _ ≤ (p - 1) * ((2 : ℝ) ^ ((1 : ℝ) / 2) / (1 + r ^ 2) ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (hr_pow.trans hr_up) (sub_pos.2 hp).le
      _ = ((p - 1) * (2 : ℝ) ^ ((1 : ℝ) / 2)) / (1 + r ^ 2) ^ ((1 : ℝ) / 2) := by ring
      _ ≤ Lam / (1 + r ^ 2) ^ ((1 : ℝ) / 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
            (by positivity)

/-- **`C²` regularity and outside-unit-ball Hessian bounds for area-type integrands `m_p`.**
For `1 < p` on any real inner product space `V`, `areaTypeIntegrand p` is `C²` on `{0}ᶜ` and
satisfies uniform two-sided `(p + 1)`-elliptic Hessian bounds for all `B` with `1 ≤ ‖B‖` and
all `A : V`. -/
theorem areaTypeIntegrand_hessian_bounds_outside_unitBall {p : ℝ} (hp : 1 < p) :
    ContDiffOn ℝ 2 (areaTypeIntegrand (V := V) p) ({0}ᶜ : Set V) ∧
      ∃ lam Lam, 0 < lam ∧ lam ≤ Lam ∧
        ∀ B A : V, 1 ≤ ‖B‖ →
          lam * ‖A‖ ^ 2 / (1 + ‖B‖ ^ 2) ^ ((p + 1) / 2) ≤
            fderiv ℝ (fderiv ℝ (areaTypeIntegrand (V := V) p)) B A A ∧
          fderiv ℝ (fderiv ℝ (areaTypeIntegrand (V := V) p)) B A A ≤
            Lam * ‖A‖ ^ 2 / (1 + ‖B‖ ^ 2) ^ ((1 : ℝ) / 2) := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  constructor
  · rw [show areaTypeIntegrand (V := V) p = fun x : V ↦ (1 + (‖x‖ ^ 2) ^ (p / 2)) ^ (1 / p) from
      funext areaTypeIntegrand_eq_comp_norm_sq]
    have hsq : ContDiffOn ℝ 2 (fun x : V ↦ ‖x‖ ^ 2) ({0}ᶜ : Set V) := by
      rw [show (fun x : V ↦ ‖x‖ ^ 2) = fun x : V ↦ ⟪x, x⟫ by
        ext x; rw [real_inner_self_eq_norm_sq]]
      exact (contDiff_id.inner ℝ contDiff_id).contDiffOn
    exact (contDiffOn_const.add (hsq.rpow_const_of_ne fun x hx ↦
      pow_ne_zero 2 (norm_ne_zero_iff.2 hx))).rpow_const_of_ne fun x _ ↦ by positivity
  · let lam : ℝ := min 1 (p - 1) * (2 : ℝ) ^ (1 / p - 2)
    let Lam : ℝ := max 1 (p - 1) * (2 : ℝ) ^ ((1 : ℝ) / 2)
    have hle : lam ≤ Lam :=
      mul_le_mul min_le_max (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have := (div_lt_one hp_pos).2 hp; linarith)) (by positivity) (le_max_of_le_left zero_le_one)
    refine ⟨lam, Lam, mul_pos (lt_min zero_lt_one (sub_pos.2 hp)) (by positivity), hle,
      fun B A hB1 ↦ ?_⟩
    have hr_pos : 0 < ‖B‖ := lt_of_lt_of_le zero_lt_one hB1
    rw [areaTypeIntegrand_hessian_formula hp (norm_pos_iff.1 hr_pos) A]
    set r : ℝ := ‖B‖
    have hcs : ⟪B, A⟫ ^ 2 / r ^ 2 ≤ ‖A‖ ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hr_pos)]
      have h1 : |⟪B, A⟫| ≤ r * ‖A‖ := abs_real_inner_le_norm B A
      nlinarith [sq_abs ⟪B, A⟫, abs_nonneg ⟪B, A⟫, mul_nonneg hr_pos.le (norm_nonneg A)]
    have hperp_nn : 0 ≤ ‖A‖ ^ 2 - ⟪B, A⟫ ^ 2 / r ^ 2 := sub_nonneg.2 hcs
    have hpar_nn : 0 ≤ ⟪B, A⟫ ^ 2 / r ^ 2 := by positivity
    obtain ⟨h1, h2, h3, h4⟩ := areaTypeIntegrand_eigenvalue_bounds hp hB1
    have hlow : lam * ‖A‖ ^ 2 / (1 + r ^ 2) ^ ((p + 1) / 2) =
        lam / (1 + r ^ 2) ^ ((p + 1) / 2) * (‖A‖ ^ 2 - ⟪B, A⟫ ^ 2 / r ^ 2) +
          lam / (1 + r ^ 2) ^ ((p + 1) / 2) * (⟪B, A⟫ ^ 2 / r ^ 2) := by ring
    exact ⟨hlow.trans_le (add_le_add (mul_le_mul_of_nonneg_right h1 hperp_nn)
        (mul_le_mul_of_nonneg_right h2 hpar_nn)),
      (add_le_add (mul_le_mul_of_nonneg_right h3 hperp_nn) (mul_le_mul_of_nonneg_right h4 hpar_nn)
        ).trans_eq (by ring)⟩

end AreaTypeEllipticity

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- **Nontrivial positive and negative witness suite on `EuclideanSpace ℝ (Fin 2)`.** The
minimal-surface integrand `areaTypeIntegrand 2` is `3`-elliptic (`lam = Lam = 1`), strictly convex,
and has linear growth (`c₁ = c₂ = 1`), while its real recession function fails strict convexity;
meanwhile `fun _ ↦ 0` and `norm` fail `μ`-ellipticity, `areaTypeIntegrand 2` is not `1`-elliptic,
and `fun _ ↦ 0` and `‖·‖²` fail `HasLinearGrowth`. -/
theorem exists_muElliptic_and_non_muElliptic_euclidean_fin_two :
    let V := EuclideanSpace ℝ (Fin 2)
    IsMuEllipticWith (areaTypeIntegrand (V := V) 2) 3 1 1 ∧
      HasLinearGrowth (areaTypeIntegrand (V := V) 2) 1 1 ∧
      StrictConvexOn ℝ univ (areaTypeIntegrand (V := V) 2) ∧
      ¬ StrictConvexOn ℝ univ (realRecessionFun (areaTypeIntegrand (V := V) 2)) ∧
      ¬ IsMuElliptic (areaTypeIntegrand (V := V) 2) 1 ∧
      ¬ IsMuElliptic (fun _ : V ↦ (0 : ℝ)) 3 ∧
      ¬ IsMuElliptic (fun Z : V ↦ ‖Z‖) 3 ∧
      (∀ c₁ c₂, ¬ HasLinearGrowth (fun _ : V ↦ (0 : ℝ)) c₁ c₂) ∧
      (∀ c₁ c₂, ¬ HasLinearGrowth (fun Z : V ↦ ‖Z‖ ^ 2) c₁ c₂) := by
  intro V
  have hm2 : IsMuEllipticWith (areaTypeIntegrand (V := V) 2) 3 1 1 :=
    isMuEllipticWith_areaTypeIntegrand_two
  have hlg : HasLinearGrowth (areaTypeIntegrand (V := V) 2) 1 1 :=
    hasLinearGrowth_areaTypeIntegrand (by norm_num)
  exact ⟨hm2, hlg, hm2.strictConvexOn, hlg.not_strictConvexOn_realRecessionFun hm2.convexOn,
    not_isMuElliptic_of_le_one le_rfl, not_isMuElliptic_const 0 3, not_isMuElliptic_norm 3,
    not_hasLinearGrowth_zero, not_hasLinearGrowth_norm_sq⟩

end Witnesses

end TauCeti
