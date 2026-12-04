/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ConservationLaw.BarotropicWave

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Multi-Pressure Contact Coupling and Wave-Type Classification

This module develops global continuous monotone inverses of the barotropic 1-wave and 3-wave
curves (`ConservationLaw.backWaveInv`, `ConservationLaw.frontWaveInv`), multi-pressure contact
coupling across a linearly degenerate contact discontinuity, ordering relative to the
single-pressure wave-curve intersection density, and complete wave-type classification
biconditionals.

## Main declarations

* `ConservationLaw.backWaveInv`, `ConservationLaw.frontWaveInv`: global continuous strictly
  monotone inverses of `ConservationLaw.backWaveCurve` and `ConservationLaw.frontWaveCurve` on
  $(0, \infty)$, with positivity, left/right inverse, monotonicity, continuity, and asymptotic
  boundary-limit lemmas.
* `ConservationLaw.totalPressure`, `ConservationLaw.contactCurveLeft`,
  `ConservationLaw.contactCurveRight`: total effective pressure $P(\rho) + q$ and its pullbacks
  along the left and right wave-curve inverses.
* `ConservationLaw.existsUnique_contactCoupledStates`,
  `ConservationLaw.existsUnique_contactCoupledPair`: existence and uniqueness of the intermediate
  velocity and contact-coupled density pair $(\rho_1, \rho_2)$.
* `ConservationLaw.contactCoupled_order_of_gt`, `ConservationLaw.contactCoupled_order_of_lt`,
  `ConservationLaw.contactCoupled_order_of_eq`: strict bracketing of the contact-coupled densities
  around the single-pressure wave-curve intersection density $\rho_k$.
* `ConservationLaw.contactCoupled_left_shock_iff`,
  `ConservationLaw.contactCoupled_left_rarefaction_iff`,
  `ConservationLaw.contactCoupled_left_const_iff`,
  `ConservationLaw.contactCoupled_right_shock_iff`,
  `ConservationLaw.contactCoupled_right_rarefaction_iff`,
  `ConservationLaw.contactCoupled_right_const_iff`: complete wave-type classification
  biconditionals for the left 1-wave and right 3-wave.
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace ConservationLaw

private lemma tendsto_add_atTop {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hf : Tendsto f l atTop) (hg : Tendsto g l atTop) : Tendsto (fun x ↦ f x + g x) l atTop := by
  rw [tendsto_atTop] at hf hg ⊢; intro b
  filter_upwards [hf (b / 2), hg (b / 2)] with x hx hy; linarith

private lemma tendsto_add_atBot {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hf : Tendsto f l atBot) (hg : Tendsto g l atBot) : Tendsto (fun x ↦ f x + g x) l atBot := by
  rw [tendsto_atBot] at hf hg ⊢; intro b
  filter_upwards [hf (b / 2), hg (b / 2)] with x hx hy; linarith

section WaveInverses

/-- Global inverse of the 1-wave curve through $(\rho_l, u_l)$ on $(0, \infty)$. -/
def backWaveInv (P P' : ℝ → ℝ) (ρₗ uₗ u : ℝ) : ℝ :=
  Function.invFunOn (backWaveCurve P P' ρₗ uₗ) (Ioi 0) u

theorem backWaveInv_def (P P' : ℝ → ℝ) (ρₗ uₗ u : ℝ) :
    backWaveInv P P' ρₗ uₗ u = Function.invFunOn (backWaveCurve P P' ρₗ uₗ) (Ioi 0) u := rfl

/-- Global inverse of the 3-wave curve through $(\rho_r, u_r)$ on $(0, \infty)$. -/
def frontWaveInv (P P' : ℝ → ℝ) (ρᵣ uᵣ u : ℝ) : ℝ :=
  Function.invFunOn (frontWaveCurve P P' ρᵣ uᵣ) (Ioi 0) u

theorem frontWaveInv_def (P P' : ℝ → ℝ) (ρᵣ uᵣ u : ℝ) :
    frontWaveInv P P' ρᵣ uᵣ u = Function.invFunOn (frontWaveCurve P P' ρᵣ uᵣ) (Ioi 0) u := rfl

private lemma continuous_of_strictAnti_inv_Ioi {f g : ℝ → ℝ}
    (hg_pos : ∀ u, 0 < g u) (hg_anti : StrictAnti g)
    (hgf : ∀ ρ > 0, g (f ρ) = ρ) : Continuous g := by
  rw [Metric.continuous_iff]; intro u₀ ε hε
  let ρ₀ := g u₀; have hρ₀ : 0 < ρ₀ := hg_pos u₀
  let ρ_lo := max (ρ₀ / 2) (ρ₀ - ε / 2); let ρ_hi := ρ₀ + ε / 2
  have hρ_lo_pos : 0 < ρ_lo := lt_of_lt_of_le (half_pos hρ₀) (le_max_left _ _)
  have hρ_lo_lt : ρ_lo < ρ₀ := max_lt (half_lt_self hρ₀) (by linarith)
  have hρ_hi_gt : ρ₀ < ρ_hi := by dsimp [ρ_hi]; linarith
  have hρ_hi_pos : 0 < ρ_hi := hρ₀.trans hρ_hi_gt
  have hu_lo : f ρ_hi < u₀ := by
    by_contra h; push Not at h; have h1 := hg_anti.antitone h
    rw [hgf ρ_hi hρ_hi_pos] at h1; linarith
  have hu_hi : u₀ < f ρ_lo := by
    by_contra h; push Not at h; have h1 := hg_anti.antitone h
    rw [hgf ρ_lo hρ_lo_pos] at h1; linarith
  refine ⟨min (u₀ - f ρ_hi) (f ρ_lo - u₀),
    lt_min (sub_pos.2 hu_lo) (sub_pos.2 hu_hi), fun u hu ↦ ?_⟩
  rw [Real.dist_eq] at hu ⊢
  have hu1 : f ρ_hi < u := by
    linarith [(abs_lt.1 (lt_of_lt_of_le hu (min_le_left _ _))).1]
  have hu2 : u < f ρ_lo := by
    linarith [(abs_lt.1 (lt_of_lt_of_le hu (min_le_right _ _))).2]
  have h1 : g u < ρ_hi := by simpa [hgf ρ_hi hρ_hi_pos] using hg_anti hu1
  have h2 : ρ_lo < g u := by simpa [hgf ρ_lo hρ_lo_pos] using hg_anti hu2
  have h3 : ρ₀ - ε / 2 ≤ ρ_lo := le_max_right _ _
  rw [abs_lt]; constructor <;> (dsimp [ρ_hi, ρ₀] at *; linarith)

private lemma continuous_of_strictMono_inv_Ioi {f g : ℝ → ℝ}
    (hg_pos : ∀ u, 0 < g u) (hg_mono : StrictMono g)
    (hgf : ∀ ρ > 0, g (f ρ) = ρ) : Continuous g := by
  have h := continuous_of_strictAnti_inv_Ioi (f := fun ρ ↦ -f ρ) (g := fun u ↦ g (-u))
    (fun u ↦ hg_pos (-u)) (fun _ _ hab ↦ hg_mono (neg_lt_neg hab))
    (fun ρ hρ ↦ by simp [hgf ρ hρ])
  have hc : Continuous (fun a ↦ g (- -a)) := h.comp continuous_neg
  simpa only [neg_neg] using hc

section WaveInvAPI

variable {P P' : ℝ → ℝ}
  (hP_mono : StrictMonoOn P (Ioi 0)) (hP_cont : ContinuousOn P (Ioi 0))
  (hP'_cont : ContinuousOn P' (Ioi 0)) (hP'_pos : ∀ ρ > 0, 0 < P' ρ)
  (hP_top : Tendsto P atTop atTop)
  (hR_bot : ∀ ρ₀ > 0, Tendsto (fun ρ ↦ rarefactionIntegral P' ρ ρ₀) (𝓝[>] 0) atTop)

include hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot in
theorem backWaveInv_pos {ρₗ uₗ : ℝ} (hρₗ : 0 < ρₗ) (u : ℝ) :
    0 < backWaveInv P P' ρₗ uₗ u := by
  obtain ⟨ρ, ⟨hρ, heq⟩, _⟩ :=
    existsUnique_backWaveCurve_eq hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρₗ u
  exact Function.invFunOn_mem ⟨ρ, Set.mem_Ioi.2 hρ, heq⟩

include hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot in
theorem backWaveCurve_backWaveInv {ρₗ uₗ : ℝ} (hρₗ : 0 < ρₗ) (u : ℝ) :
    backWaveCurve P P' ρₗ uₗ (backWaveInv P P' ρₗ uₗ u) = u := by
  obtain ⟨ρ, ⟨hρ, heq⟩, _⟩ :=
    existsUnique_backWaveCurve_eq hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρₗ u
  exact Function.invFunOn_eq ⟨ρ, Set.mem_Ioi.2 hρ, heq⟩

include hP_mono hP'_cont hP'_pos in
theorem backWaveInv_backWaveCurve {ρₗ uₗ : ℝ} (hρₗ : 0 < ρₗ) {ρ : ℝ} (hρ : 0 < ρ) :
    backWaveInv P P' ρₗ uₗ (backWaveCurve P P' ρₗ uₗ ρ) = ρ :=
  (strictAntiOn_backWaveCurve hP_mono hP'_cont hP'_pos hρₗ).injOn.leftInvOn_invFunOn hρ

include hP_mono hP'_cont hP'_pos in
theorem backWaveInv_self {ρₗ uₗ : ℝ} (hρₗ : 0 < ρₗ) :
    backWaveInv P P' ρₗ uₗ uₗ = ρₗ := by
  simpa using backWaveInv_backWaveCurve hP_mono hP'_cont hP'_pos hρₗ hρₗ (uₗ := uₗ)

include hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot in
/-- Strict antitonicity of the global 1-wave inverse $g_1^{-1} : \mathbb{R} \to (0, \infty)$. -/
theorem strictAnti_backWaveInv {ρₗ uₗ : ℝ} (hρₗ : 0 < ρₗ) :
    StrictAnti (backWaveInv P P' ρₗ uₗ) := by
  intro u₁ u₂ hlt
  have h1 := backWaveInv_pos hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρₗ (uₗ := uₗ) u₁
  have h2 := backWaveInv_pos hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρₗ (uₗ := uₗ) u₂
  by_contra hle; push Not at hle
  have hanti := (strictAntiOn_backWaveCurve hP_mono hP'_cont hP'_pos hρₗ (uₗ := uₗ)).antitoneOn
    h1 h2 hle
  rw [backWaveCurve_backWaveInv hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρₗ u₁,
    backWaveCurve_backWaveInv hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρₗ u₂] at hanti
  linarith

include hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot in
/-- Continuity of the global 1-wave inverse $g_1^{-1} : \mathbb{R} \to (0, \infty)$. -/
theorem continuous_backWaveInv {ρₗ uₗ : ℝ} (hρₗ : 0 < ρₗ) :
    Continuous (backWaveInv P P' ρₗ uₗ) :=
  continuous_of_strictAnti_inv_Ioi
    (backWaveInv_pos hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρₗ)
    (strictAnti_backWaveInv hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρₗ)
    (fun _ hρ ↦ backWaveInv_backWaveCurve hP_mono hP'_cont hP'_pos hρₗ hρ)

include hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot in
theorem tendsto_backWaveInv_atBot_atTop {ρₗ uₗ : ℝ} (hρₗ : 0 < ρₗ) :
    Tendsto (backWaveInv P P' ρₗ uₗ) atBot atTop := by
  rw [tendsto_atBot_atTop]; intro M
  set ρ := max M 1
  have hρ : 0 < ρ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  refine ⟨backWaveCurve P P' ρₗ uₗ ρ, fun u hu ↦ ?_⟩
  have hanti := (strictAnti_backWaveInv hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρₗ
    (uₗ := uₗ)).antitone hu
  rw [backWaveInv_backWaveCurve hP_mono hP'_cont hP'_pos hρₗ hρ] at hanti
  exact (le_max_left M 1).trans hanti

include hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot in
theorem tendsto_backWaveInv_atTop_zero {ρₗ uₗ : ℝ} (hρₗ : 0 < ρₗ) :
    Tendsto (backWaveInv P P' ρₗ uₗ) atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall
    (backWaveInv_pos hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρₗ)⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  refine ⟨backWaveCurve P P' ρₗ uₗ (ε / 2), fun u hu ↦ ?_⟩
  have hpos := backWaveInv_pos hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρₗ (uₗ := uₗ) u
  have hle := (strictAnti_backWaveInv hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρₗ
    (uₗ := uₗ)).antitone hu
  rw [backWaveInv_backWaveCurve hP_mono hP'_cont hP'_pos hρₗ (half_pos hε)] at hle
  rw [Real.dist_eq, sub_zero, abs_of_pos hpos]; linarith

include hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot in
theorem frontWaveInv_pos {ρᵣ uᵣ : ℝ} (hρᵣ : 0 < ρᵣ) (u : ℝ) :
    0 < frontWaveInv P P' ρᵣ uᵣ u := by
  obtain ⟨ρ, ⟨hρ, heq⟩, _⟩ :=
    existsUnique_frontWaveCurve_eq hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρᵣ u
  exact Function.invFunOn_mem ⟨ρ, Set.mem_Ioi.2 hρ, heq⟩

include hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot in
theorem frontWaveCurve_frontWaveInv {ρᵣ uᵣ : ℝ} (hρᵣ : 0 < ρᵣ) (u : ℝ) :
    frontWaveCurve P P' ρᵣ uᵣ (frontWaveInv P P' ρᵣ uᵣ u) = u := by
  obtain ⟨ρ, ⟨hρ, heq⟩, _⟩ :=
    existsUnique_frontWaveCurve_eq hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρᵣ u
  exact Function.invFunOn_eq ⟨ρ, Set.mem_Ioi.2 hρ, heq⟩

include hP_mono hP'_cont hP'_pos in
theorem frontWaveInv_frontWaveCurve {ρᵣ uᵣ : ℝ} (hρᵣ : 0 < ρᵣ) {ρ : ℝ} (hρ : 0 < ρ) :
    frontWaveInv P P' ρᵣ uᵣ (frontWaveCurve P P' ρᵣ uᵣ ρ) = ρ :=
  (strictMonoOn_frontWaveCurve hP_mono hP'_cont hP'_pos hρᵣ).injOn.leftInvOn_invFunOn hρ

include hP_mono hP'_cont hP'_pos in
theorem frontWaveInv_self {ρᵣ uᵣ : ℝ} (hρᵣ : 0 < ρᵣ) :
    frontWaveInv P P' ρᵣ uᵣ uᵣ = ρᵣ := by
  simpa using frontWaveInv_frontWaveCurve hP_mono hP'_cont hP'_pos hρᵣ hρᵣ (uᵣ := uᵣ)

include hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot in
/-- Strict monotonicity of the global 3-wave inverse $g_2^{-1} : \mathbb{R} \to (0, \infty)$. -/
theorem strictMono_frontWaveInv {ρᵣ uᵣ : ℝ} (hρᵣ : 0 < ρᵣ) :
    StrictMono (frontWaveInv P P' ρᵣ uᵣ) := by
  intro u₁ u₂ hlt
  have h1 := frontWaveInv_pos hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρᵣ (uᵣ := uᵣ) u₁
  have h2 := frontWaveInv_pos hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρᵣ (uᵣ := uᵣ) u₂
  by_contra hle; push Not at hle
  have hmon := (strictMonoOn_frontWaveCurve hP_mono hP'_cont hP'_pos hρᵣ (uᵣ := uᵣ)).monotoneOn
    h2 h1 hle
  rw [frontWaveCurve_frontWaveInv hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρᵣ u₁,
    frontWaveCurve_frontWaveInv hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρᵣ u₂] at hmon
  linarith

include hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot in
/-- Continuity of the global 3-wave inverse $g_2^{-1} : \mathbb{R} \to (0, \infty)$. -/
theorem continuous_frontWaveInv {ρᵣ uᵣ : ℝ} (hρᵣ : 0 < ρᵣ) :
    Continuous (frontWaveInv P P' ρᵣ uᵣ) :=
  continuous_of_strictMono_inv_Ioi
    (frontWaveInv_pos hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρᵣ)
    (strictMono_frontWaveInv hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρᵣ)
    (fun _ hρ ↦ frontWaveInv_frontWaveCurve hP_mono hP'_cont hP'_pos hρᵣ hρ)

include hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot in
theorem tendsto_frontWaveInv_atTop_atTop {ρᵣ uᵣ : ℝ} (hρᵣ : 0 < ρᵣ) :
    Tendsto (frontWaveInv P P' ρᵣ uᵣ) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro M
  set ρ := max M 1
  have hρ : 0 < ρ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  refine ⟨frontWaveCurve P P' ρᵣ uᵣ ρ, fun u hu ↦ ?_⟩
  have hmon := (strictMono_frontWaveInv hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρᵣ
    (uᵣ := uᵣ)).monotone hu
  rw [frontWaveInv_frontWaveCurve hP_mono hP'_cont hP'_pos hρᵣ hρ] at hmon
  exact (le_max_left M 1).trans hmon

include hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot in
theorem tendsto_frontWaveInv_atBot_zero {ρᵣ uᵣ : ℝ} (hρᵣ : 0 < ρᵣ) :
    Tendsto (frontWaveInv P P' ρᵣ uᵣ) atBot (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall
    (frontWaveInv_pos hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρᵣ)⟩
  rw [Metric.tendsto_nhds]; intro ε hε; rw [eventually_atBot]
  refine ⟨frontWaveCurve P P' ρᵣ uᵣ (ε / 2), fun u hu ↦ ?_⟩
  have hpos := frontWaveInv_pos hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρᵣ (uᵣ := uᵣ) u
  have hle := (strictMono_frontWaveInv hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρᵣ
    (uᵣ := uᵣ)).monotone hu
  rw [frontWaveInv_frontWaveCurve hP_mono hP'_cont hP'_pos hρᵣ (half_pos hε)] at hle
  rw [Real.dist_eq, sub_zero, abs_of_pos hpos]; linarith

end WaveInvAPI

end WaveInverses

/-! ### Multi-pressure contact coupling and wave-type classification -/

section ContactCoupling

/-- Total effective pressure $P(\rho) + q$ combining the barotropic pressure law $P$ and auxiliary
pressure offset $q$. -/
def totalPressure (P : ℝ → ℝ) (q ρ : ℝ) : ℝ := P ρ + q

theorem totalPressure_def (P : ℝ → ℝ) (q ρ : ℝ) : totalPressure P q ρ = P ρ + q := rfl

@[simp, grind =]
theorem totalPressure_zero (P : ℝ → ℝ) (ρ : ℝ) : totalPressure P 0 ρ = P ρ := by
  simp [totalPressure_def]

/-- Total pressure along the 1-wave curve parameterized by velocity $u$. -/
def contactCurveLeft (P P' : ℝ → ℝ) (ρₗ qₗ uₗ u : ℝ) : ℝ :=
  totalPressure P qₗ (backWaveInv P P' ρₗ uₗ u)

theorem contactCurveLeft_def (P P' : ℝ → ℝ) (ρₗ qₗ uₗ u : ℝ) :
    contactCurveLeft P P' ρₗ qₗ uₗ u = totalPressure P qₗ (backWaveInv P P' ρₗ uₗ u) := rfl

/-- Total pressure along the 3-wave curve parameterized by velocity $u$. -/
def contactCurveRight (P P' : ℝ → ℝ) (ρᵣ qᵣ uᵣ u : ℝ) : ℝ :=
  totalPressure P qᵣ (frontWaveInv P P' ρᵣ uᵣ u)

theorem contactCurveRight_def (P P' : ℝ → ℝ) (ρᵣ qᵣ uᵣ u : ℝ) :
    contactCurveRight P P' ρᵣ qᵣ uᵣ u = totalPressure P qᵣ (frontWaveInv P P' ρᵣ uᵣ u) := rfl

section ContactAPI

variable {P P' : ℝ → ℝ}
  (hP_mono : StrictMonoOn P (Ioi 0)) (hP_cont : ContinuousOn P (Ioi 0))
  (hP'_cont : ContinuousOn P' (Ioi 0)) (hP'_pos : ∀ ρ > 0, 0 < P' ρ)
  (hP_top : Tendsto P atTop atTop)
  (hR_bot : ∀ ρ₀ > 0, Tendsto (fun ρ ↦ rarefactionIntegral P' ρ ρ₀) (𝓝[>] 0) atTop)

include hP_mono hP'_cont hP'_pos in
theorem contactCurveLeft_self {ρₗ qₗ uₗ : ℝ} (hρₗ : 0 < ρₗ) :
    contactCurveLeft P P' ρₗ qₗ uₗ uₗ = totalPressure P qₗ ρₗ := by
  rw [contactCurveLeft_def, backWaveInv_self hP_mono hP'_cont hP'_pos hρₗ]

include hP_mono hP'_cont hP'_pos in
theorem contactCurveRight_self {ρᵣ qᵣ uᵣ : ℝ} (hρᵣ : 0 < ρᵣ) :
    contactCurveRight P P' ρᵣ qᵣ uᵣ uᵣ = totalPressure P qᵣ ρᵣ := by
  rw [contactCurveRight_def, frontWaveInv_self hP_mono hP'_cont hP'_pos hρᵣ]

include hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot in
/-- Strict antitonicity of the left total-pressure contact curve
$f_1(u) = P(g_1^{-1}(u)) + q_\ell$. -/
theorem strictAnti_contactCurveLeft {ρₗ qₗ uₗ : ℝ} (hρₗ : 0 < ρₗ) :
    StrictAnti (contactCurveLeft P P' ρₗ qₗ uₗ) := fun u₁ u₂ hlt ↦ by
  have h1 := backWaveInv_pos hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρₗ (uₗ := uₗ) u₁
  have h2 := backWaveInv_pos hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρₗ (uₗ := uₗ) u₂
  have hinv := strictAnti_backWaveInv hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρₗ
    (uₗ := uₗ) hlt
  simpa [contactCurveLeft_def, totalPressure_def] using hP_mono h2 h1 hinv

include hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot in
/-- Continuity of the left total-pressure contact curve $f_1(u) = P(g_1^{-1}(u)) + q_\ell$. -/
theorem continuous_contactCurveLeft {ρₗ qₗ uₗ : ℝ} (hρₗ : 0 < ρₗ) :
    Continuous (contactCurveLeft P P' ρₗ qₗ uₗ) :=
  (hP_cont.comp_continuous
    (continuous_backWaveInv hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρₗ)
    (backWaveInv_pos hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρₗ)).add continuous_const

include hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot in
theorem tendsto_contactCurveLeft_atBot_atTop {ρₗ qₗ uₗ : ℝ} (hρₗ : 0 < ρₗ) :
    Tendsto (contactCurveLeft P P' ρₗ qₗ uₗ) atBot atTop :=
  tendsto_atTop_add_const_right atBot qₗ
    (hP_top.comp (tendsto_backWaveInv_atBot_atTop hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot
      hρₗ))

include hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot in
theorem tendsto_contactCurveLeft_atTop_atBot (hP_bot : Tendsto P (𝓝[>] 0) atBot)
    {ρₗ qₗ uₗ : ℝ} (hρₗ : 0 < ρₗ) :
    Tendsto (contactCurveLeft P P' ρₗ qₗ uₗ) atTop atBot :=
  tendsto_atBot_add_const_right atTop qₗ
    (hP_bot.comp (tendsto_backWaveInv_atTop_zero hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot
      hρₗ))

include hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot in
/-- Strict monotonicity of the right total-pressure contact curve
$f_2(u) = P(g_2^{-1}(u)) + q_r$. -/
theorem strictMono_contactCurveRight {ρᵣ qᵣ uᵣ : ℝ} (hρᵣ : 0 < ρᵣ) :
    StrictMono (contactCurveRight P P' ρᵣ qᵣ uᵣ) := fun u₁ u₂ hlt ↦ by
  have h1 := frontWaveInv_pos hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρᵣ (uᵣ := uᵣ) u₁
  have h2 := frontWaveInv_pos hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρᵣ (uᵣ := uᵣ) u₂
  have hinv := strictMono_frontWaveInv hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρᵣ
    (uᵣ := uᵣ) hlt
  simpa [contactCurveRight_def, totalPressure_def] using hP_mono h1 h2 hinv

include hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot in
/-- Continuity of the right total-pressure contact curve $f_2(u) = P(g_2^{-1}(u)) + q_r$. -/
theorem continuous_contactCurveRight {ρᵣ qᵣ uᵣ : ℝ} (hρᵣ : 0 < ρᵣ) :
    Continuous (contactCurveRight P P' ρᵣ qᵣ uᵣ) :=
  (hP_cont.comp_continuous
    (continuous_frontWaveInv hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρᵣ)
    (frontWaveInv_pos hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρᵣ)).add continuous_const

include hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot in
theorem tendsto_contactCurveRight_atBot_atBot (hP_bot : Tendsto P (𝓝[>] 0) atBot)
    {ρᵣ qᵣ uᵣ : ℝ} (hρᵣ : 0 < ρᵣ) :
    Tendsto (contactCurveRight P P' ρᵣ qᵣ uᵣ) atBot atBot :=
  tendsto_atBot_add_const_right atBot qᵣ
    (hP_bot.comp (tendsto_frontWaveInv_atBot_zero hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot
      hρᵣ))

include hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot in
theorem tendsto_contactCurveRight_atTop_atTop {ρᵣ qᵣ uᵣ : ℝ} (hρᵣ : 0 < ρᵣ) :
    Tendsto (contactCurveRight P P' ρᵣ qᵣ uᵣ) atTop atTop :=
  tendsto_atTop_add_const_right atTop qᵣ
    (hP_top.comp (tendsto_frontWaveInv_atTop_atTop hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot
      hρᵣ))

include hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot in
/-- Existence and uniqueness of the intermediate velocity $u \in \mathbb{R}$ equalizing the left
and right total pressures across the contact discontinuity. -/
theorem existsUnique_contactCoupledStates (hP_bot : Tendsto P (𝓝[>] 0) atBot)
    {ρₗ qₗ uₗ ρᵣ qᵣ uᵣ : ℝ} (hρₗ : 0 < ρₗ) (hρᵣ : 0 < ρᵣ) :
    ∃! u : ℝ, contactCurveLeft P P' ρₗ qₗ uₗ u = contactCurveRight P P' ρᵣ qᵣ uᵣ u := by
  set g : ℝ → ℝ := fun u ↦ contactCurveLeft P P' ρₗ qₗ uₗ u - contactCurveRight P P' ρᵣ qᵣ uᵣ u
  have hg_cont : Continuous g :=
    (continuous_contactCurveLeft hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρₗ).sub
      (continuous_contactCurveRight hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρᵣ)
  have hg_anti : StrictAnti g := fun _ _ hlt ↦ sub_lt_sub
    (strictAnti_contactCurveLeft hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρₗ hlt)
    (strictMono_contactCurveRight hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρᵣ hlt)
  have hg_bot : Tendsto g atBot atTop := by
    have h1 := tendsto_contactCurveLeft_atBot_atTop hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot
      hρₗ (qₗ := qₗ) (uₗ := uₗ)
    have h2 : Tendsto (fun u ↦ -contactCurveRight P P' ρᵣ qᵣ uᵣ u) atBot atTop :=
      tendsto_neg_atBot_atTop.comp (tendsto_contactCurveRight_atBot_atBot hP_mono hP_cont hP'_cont
        hP'_pos hP_top hR_bot hP_bot hρᵣ)
    simpa only [g, sub_eq_add_neg] using tendsto_add_atTop h1 h2
  have hg_top : Tendsto g atTop atBot := by
    have h1 := tendsto_contactCurveLeft_atTop_atBot hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot
      hP_bot hρₗ (qₗ := qₗ) (uₗ := uₗ)
    have h2 : Tendsto (fun u ↦ -contactCurveRight P P' ρᵣ qᵣ uᵣ u) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_contactCurveRight_atTop_atTop hP_mono hP_cont hP'_cont
        hP'_pos hP_top hR_bot hρᵣ)
    simpa only [g, sub_eq_add_neg] using tendsto_add_atBot h1 h2
  obtain ⟨a, ha_gt⟩ := (hg_bot.eventually_gt_atTop 0).exists
  obtain ⟨b, hb_lt, hab⟩ := ((hg_top.eventually_lt_atBot 0).and (eventually_gt_atTop a)).exists
  obtain ⟨u, _, hu⟩ :=
    intermediate_value_Icc' hab.le hg_cont.continuousOn ⟨hb_lt.le, ha_gt.le⟩
  exact ⟨u, sub_eq_zero.1 hu, fun u' hu' ↦ hg_anti.injective ((sub_eq_zero.2 hu').trans hu.symm)⟩

include hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot in
/-- Existence and uniqueness of the contact-coupled positive density pair $(\rho_1, \rho_2)$
matching both wave-curve velocities and total pressures across the contact discontinuity. -/
theorem existsUnique_contactCoupledPair (hP_bot : Tendsto P (𝓝[>] 0) atBot)
    {ρₗ qₗ uₗ ρᵣ qᵣ uᵣ : ℝ} (hρₗ : 0 < ρₗ) (hρᵣ : 0 < ρᵣ) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧
      backWaveCurve P P' ρₗ uₗ p.1 = frontWaveCurve P P' ρᵣ uᵣ p.2 ∧
      totalPressure P qₗ p.1 = totalPressure P qᵣ p.2 := by
  obtain ⟨u, hu, hu_uniq⟩ := existsUnique_contactCoupledStates
    hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hP_bot hρₗ hρᵣ
  refine ⟨(backWaveInv P P' ρₗ uₗ u, frontWaveInv P P' ρᵣ uᵣ u), ?_, ?_⟩
  · refine ⟨backWaveInv_pos hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρₗ u,
      frontWaveInv_pos hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρᵣ u, ?_, hu⟩
    rw [backWaveCurve_backWaveInv hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρₗ u,
      frontWaveCurve_frontWaveInv hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρᵣ u]
  · rintro ⟨ρ₁, ρ₂⟩ ⟨hρ₁, hρ₂, hvel, hpres⟩
    set v := backWaveCurve P P' ρₗ uₗ ρ₁
    have h1 : backWaveInv P P' ρₗ uₗ v = ρ₁ :=
      backWaveInv_backWaveCurve hP_mono hP'_cont hP'_pos hρₗ hρ₁ (uₗ := uₗ)
    have h2 : frontWaveInv P P' ρᵣ uᵣ v = ρ₂ := by
      simpa [v, hvel] using frontWaveInv_frontWaveCurve hP_mono hP'_cont hP'_pos hρᵣ hρ₂ (uᵣ := uᵣ)
    have hv_eq : v = u := hu_uniq v <| by
      dsimp only; rw [contactCurveLeft_def, contactCurveRight_def, h1, h2]; exact hpres
    exact Prod.ext (by dsimp only; rw [← h1, hv_eq]) (by dsimp only; rw [← h2, hv_eq])

include hP_mono hP'_cont hP'_pos in
/-- When $q_l > q_r$, the contact-coupled densities strictly bracket the single-pressure wave-curve
intersection density $\rho_k$: $\rho_1 < \rho_k < \rho_2$. -/
theorem contactCoupled_order_of_gt {ρₗ qₗ uₗ ρᵣ qᵣ uᵣ ρ₁ ρ₂ ρk : ℝ}
    (hρₗ : 0 < ρₗ) (hρᵣ : 0 < ρᵣ) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hρk : 0 < ρk)
    (hvel : backWaveCurve P P' ρₗ uₗ ρ₁ = frontWaveCurve P P' ρᵣ uᵣ ρ₂)
    (hpres : totalPressure P qₗ ρ₁ = totalPressure P qᵣ ρ₂)
    (hinter : backWaveCurve P P' ρₗ uₗ ρk = frontWaveCurve P P' ρᵣ uᵣ ρk) (hq : qᵣ < qₗ) :
    ρ₁ < ρk ∧ ρk < ρ₂ := by
  have hP12 : P ρ₁ < P ρ₂ := by rw [totalPressure_def, totalPressure_def] at hpres; linarith
  have h12 : ρ₁ < ρ₂ := by
    by_contra h; push Not at h; linarith [hP_mono.monotoneOn hρ₂ hρ₁ h]
  have hanti := strictAntiOn_backWaveCurve hP_mono hP'_cont hP'_pos hρₗ (uₗ := uₗ)
  have hmono := strictMonoOn_frontWaveCurve hP_mono hP'_cont hP'_pos hρᵣ (uᵣ := uᵣ)
  constructor <;> (by_contra h; push Not at h)
  · linarith [hanti.antitoneOn hρk hρ₁ h, hmono hρk hρ₂ (h.trans_lt h12)]
  · linarith [hmono.monotoneOn hρ₂ hρk h, hanti hρ₁ hρk (h12.trans_le h)]

include hP_mono hP'_cont hP'_pos in
/-- When $q_l < q_r$, the contact-coupled densities strictly bracket the single-pressure wave-curve
intersection density $\rho_k$ in reverse order: $\rho_2 < \rho_k < \rho_1$. -/
theorem contactCoupled_order_of_lt {ρₗ qₗ uₗ ρᵣ qᵣ uᵣ ρ₁ ρ₂ ρk : ℝ}
    (hρₗ : 0 < ρₗ) (hρᵣ : 0 < ρᵣ) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hρk : 0 < ρk)
    (hvel : backWaveCurve P P' ρₗ uₗ ρ₁ = frontWaveCurve P P' ρᵣ uᵣ ρ₂)
    (hpres : totalPressure P qₗ ρ₁ = totalPressure P qᵣ ρ₂)
    (hinter : backWaveCurve P P' ρₗ uₗ ρk = frontWaveCurve P P' ρᵣ uᵣ ρk) (hq : qₗ < qᵣ) :
    ρ₂ < ρk ∧ ρk < ρ₁ := by
  have hP21 : P ρ₂ < P ρ₁ := by rw [totalPressure_def, totalPressure_def] at hpres; linarith
  have h21 : ρ₂ < ρ₁ := by
    by_contra h; push Not at h; linarith [hP_mono.monotoneOn hρ₁ hρ₂ h]
  have hanti := strictAntiOn_backWaveCurve hP_mono hP'_cont hP'_pos hρₗ (uₗ := uₗ)
  have hmono := strictMonoOn_frontWaveCurve hP_mono hP'_cont hP'_pos hρᵣ (uᵣ := uᵣ)
  constructor <;> (by_contra h; push Not at h)
  · linarith [hmono.monotoneOn hρk hρ₂ h, hanti hρk hρ₁ (h.trans_lt h21)]
  · linarith [hanti.antitoneOn hρ₁ hρk h, hmono hρ₂ hρk (h21.trans_le h)]

include hP_mono hP'_cont hP'_pos in
/-- When $q_l = q_r$, both contact-coupled densities coincide with the single-pressure wave-curve
intersection density $\rho_k$. -/
theorem contactCoupled_order_of_eq {ρₗ qₗ uₗ ρᵣ qᵣ uᵣ ρ₁ ρ₂ ρk : ℝ}
    (hρₗ : 0 < ρₗ) (hρᵣ : 0 < ρᵣ) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hρk : 0 < ρk)
    (hvel : backWaveCurve P P' ρₗ uₗ ρ₁ = frontWaveCurve P P' ρᵣ uᵣ ρ₂)
    (hpres : totalPressure P qₗ ρ₁ = totalPressure P qᵣ ρ₂)
    (hinter : backWaveCurve P P' ρₗ uₗ ρk = frontWaveCurve P P' ρᵣ uᵣ ρk) (hq : qₗ = qᵣ) :
    ρ₁ = ρk ∧ ρ₂ = ρk := by
  have h12 : ρ₁ = ρ₂ := by
    rw [totalPressure_def, totalPressure_def, hq] at hpres
    exact hP_mono.injOn hρ₁ hρ₂ (by linarith)
  subst h12
  have hdiff : StrictAntiOn (fun ρ ↦ backWaveCurve P P' ρₗ uₗ ρ - frontWaveCurve P P' ρᵣ uᵣ ρ)
      (Ioi 0) := fun _ ha _ hb hlt ↦ sub_lt_sub
    (strictAntiOn_backWaveCurve hP_mono hP'_cont hP'_pos hρₗ ha hb hlt)
    (strictMonoOn_frontWaveCurve hP_mono hP'_cont hP'_pos hρᵣ ha hb hlt)
  have heq : ρ₁ = ρk := hdiff.injOn hρ₁ hρk (by linarith)
  exact ⟨heq, heq⟩

include hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot in
private lemma contactGap_lt_iff_gt {ρₗ qₗ uₗ ρᵣ qᵣ uᵣ u₀ u : ℝ} (hρₗ : 0 < ρₗ) (hρᵣ : 0 < ρᵣ)
    (heq : contactCurveLeft P P' ρₗ qₗ uₗ u₀ = contactCurveRight P P' ρᵣ qᵣ uᵣ u₀) :
    u < u₀ ↔ contactCurveRight P P' ρᵣ qᵣ uᵣ u < contactCurveLeft P P' ρₗ qₗ uₗ u := by
  have hanti : StrictAnti (fun v ↦ contactCurveLeft P P' ρₗ qₗ uₗ v -
      contactCurveRight P P' ρᵣ qᵣ uᵣ v) := fun _ _ hlt ↦ sub_lt_sub
    (strictAnti_contactCurveLeft hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρₗ hlt)
    (strictMono_contactCurveRight hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρᵣ hlt)
  have h0 : contactCurveLeft P P' ρₗ qₗ uₗ u₀ - contactCurveRight P P' ρᵣ qᵣ uᵣ u₀ = 0 :=
    sub_eq_zero.2 heq
  simpa only [h0, sub_pos] using (hanti.lt_iff_gt (a := u₀) (b := u)).symm

include hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot in
private lemma contactGap_gt_iff_lt {ρₗ qₗ uₗ ρᵣ qᵣ uᵣ u₀ u : ℝ} (hρₗ : 0 < ρₗ) (hρᵣ : 0 < ρᵣ)
    (heq : contactCurveLeft P P' ρₗ qₗ uₗ u₀ = contactCurveRight P P' ρᵣ qᵣ uᵣ u₀) :
    u₀ < u ↔ contactCurveLeft P P' ρₗ qₗ uₗ u < contactCurveRight P P' ρᵣ qᵣ uᵣ u := by
  have hanti : StrictAnti (fun v ↦ contactCurveLeft P P' ρₗ qₗ uₗ v -
      contactCurveRight P P' ρᵣ qᵣ uᵣ v) := fun _ _ hlt ↦ sub_lt_sub
    (strictAnti_contactCurveLeft hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρₗ hlt)
    (strictMono_contactCurveRight hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρᵣ hlt)
  have h0 : contactCurveLeft P P' ρₗ qₗ uₗ u₀ - contactCurveRight P P' ρᵣ qᵣ uᵣ u₀ = 0 :=
    sub_eq_zero.2 heq
  simpa only [h0, sub_neg] using (hanti.lt_iff_gt (a := u) (b := u₀)).symm

include hP_mono hP'_cont hP'_pos in
private lemma contactCoupled_eq_at_wave {ρₗ qₗ uₗ ρᵣ qᵣ uᵣ ρ₁ ρ₂ : ℝ}
    (hρₗ : 0 < ρₗ) (hρᵣ : 0 < ρᵣ) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hvel : backWaveCurve P P' ρₗ uₗ ρ₁ = frontWaveCurve P P' ρᵣ uᵣ ρ₂)
    (hpres : totalPressure P qₗ ρ₁ = totalPressure P qᵣ ρ₂) :
    let u₀ := backWaveCurve P P' ρₗ uₗ ρ₁
    backWaveInv P P' ρₗ uₗ u₀ = ρ₁ ∧ frontWaveInv P P' ρᵣ uᵣ u₀ = ρ₂ ∧
      contactCurveLeft P P' ρₗ qₗ uₗ u₀ = contactCurveRight P P' ρᵣ qᵣ uᵣ u₀ := by
  intro u₀
  have h1 := backWaveInv_backWaveCurve hP_mono hP'_cont hP'_pos hρₗ hρ₁ (uₗ := uₗ)
  have h2 : frontWaveInv P P' ρᵣ uᵣ u₀ = ρ₂ := by
    simpa [u₀, hvel] using frontWaveInv_frontWaveCurve hP_mono hP'_cont hP'_pos hρᵣ hρ₂ (uᵣ := uᵣ)
  refine ⟨h1, h2, ?_⟩
  rw [contactCurveLeft_def, contactCurveRight_def, h1, h2]; exact hpres

private lemma eq_iff_eq_of_lt_gt {a b c d : ℝ} (hlt : a < b ↔ c < d) (hgt : b < a ↔ d < c) :
    a = b ↔ c = d := by
  constructor <;> intro h
  · rcases lt_trichotomy c d with hcd | heq | hdc
    · exact absurd (hlt.2 hcd) (by linarith)
    · exact heq
    · exact absurd (hgt.2 hdc) (by linarith)
  · rcases lt_trichotomy a b with hab | heq | hba
    · exact absurd (hlt.1 hab) (by linarith)
    · exact heq
    · exact absurd (hgt.1 hba) (by linarith)

include hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot in
/-- Left 1-wave shock criterion: $\rho_l < \rho_1$ if and only if
$\mathrm{contactCurveLeft}(u_l) < \mathrm{contactCurveRight}(u_l)$. -/
theorem contactCoupled_left_shock_iff {ρₗ qₗ uₗ ρᵣ qᵣ uᵣ ρ₁ ρ₂ : ℝ}
    (hρₗ : 0 < ρₗ) (hρᵣ : 0 < ρᵣ) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hvel : backWaveCurve P P' ρₗ uₗ ρ₁ = frontWaveCurve P P' ρᵣ uᵣ ρ₂)
    (hpres : totalPressure P qₗ ρ₁ = totalPressure P qᵣ ρ₂) :
    ρₗ < ρ₁ ↔ contactCurveLeft P P' ρₗ qₗ uₗ uₗ < contactCurveRight P P' ρᵣ qᵣ uᵣ uₗ := by
  obtain ⟨h1, _, heq⟩ := contactCoupled_eq_at_wave
    hP_mono hP'_cont hP'_pos hρₗ hρᵣ hρ₁ hρ₂ hvel hpres
  set u₀ := backWaveCurve P P' ρₗ uₗ ρ₁
  have hlt := (strictAnti_backWaveInv hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρₗ
    (uₗ := uₗ)).lt_iff_gt (a := uₗ) (b := u₀)
  rw [h1, backWaveInv_self hP_mono hP'_cont hP'_pos hρₗ] at hlt
  exact hlt.trans
    (contactGap_gt_iff_lt hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρₗ hρᵣ (u := uₗ) heq)

include hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot in
/-- Left 1-wave rarefaction criterion: $\rho_1 < \rho_l$ if and only if
$\mathrm{contactCurveLeft}(u_l) > \mathrm{contactCurveRight}(u_l)$. -/
theorem contactCoupled_left_rarefaction_iff {ρₗ qₗ uₗ ρᵣ qᵣ uᵣ ρ₁ ρ₂ : ℝ}
    (hρₗ : 0 < ρₗ) (hρᵣ : 0 < ρᵣ) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hvel : backWaveCurve P P' ρₗ uₗ ρ₁ = frontWaveCurve P P' ρᵣ uᵣ ρ₂)
    (hpres : totalPressure P qₗ ρ₁ = totalPressure P qᵣ ρ₂) :
    ρ₁ < ρₗ ↔ contactCurveLeft P P' ρₗ qₗ uₗ uₗ > contactCurveRight P P' ρᵣ qᵣ uᵣ uₗ := by
  obtain ⟨h1, _, heq⟩ := contactCoupled_eq_at_wave
    hP_mono hP'_cont hP'_pos hρₗ hρᵣ hρ₁ hρ₂ hvel hpres
  set u₀ := backWaveCurve P P' ρₗ uₗ ρ₁
  have hlt := (strictAnti_backWaveInv hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρₗ
    (uₗ := uₗ)).lt_iff_gt (a := u₀) (b := uₗ)
  rw [h1, backWaveInv_self hP_mono hP'_cont hP'_pos hρₗ] at hlt
  exact hlt.trans
    (contactGap_lt_iff_gt hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρₗ hρᵣ (u := uₗ) heq)

include hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot in
/-- Left 1-wave constant-state criterion: $\rho_1 = \rho_l$ if and only if
$\mathrm{contactCurveLeft}(u_l) = \mathrm{contactCurveRight}(u_l)$. -/
theorem contactCoupled_left_const_iff {ρₗ qₗ uₗ ρᵣ qᵣ uᵣ ρ₁ ρ₂ : ℝ}
    (hρₗ : 0 < ρₗ) (hρᵣ : 0 < ρᵣ) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hvel : backWaveCurve P P' ρₗ uₗ ρ₁ = frontWaveCurve P P' ρᵣ uᵣ ρ₂)
    (hpres : totalPressure P qₗ ρ₁ = totalPressure P qᵣ ρ₂) :
    ρ₁ = ρₗ ↔ contactCurveLeft P P' ρₗ qₗ uₗ uₗ = contactCurveRight P P' ρᵣ qᵣ uᵣ uₗ :=
  eq_comm.trans <| eq_iff_eq_of_lt_gt
    (contactCoupled_left_shock_iff hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot
      hρₗ hρᵣ hρ₁ hρ₂ hvel hpres)
    (contactCoupled_left_rarefaction_iff hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot
      hρₗ hρᵣ hρ₁ hρ₂ hvel hpres)

include hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot in
/-- Right 3-wave shock criterion: $\rho_r < \rho_2$ if and only if
$\mathrm{contactCurveLeft}(u_r) > \mathrm{contactCurveRight}(u_r)$. -/
theorem contactCoupled_right_shock_iff {ρₗ qₗ uₗ ρᵣ qᵣ uᵣ ρ₁ ρ₂ : ℝ}
    (hρₗ : 0 < ρₗ) (hρᵣ : 0 < ρᵣ) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hvel : backWaveCurve P P' ρₗ uₗ ρ₁ = frontWaveCurve P P' ρᵣ uᵣ ρ₂)
    (hpres : totalPressure P qₗ ρ₁ = totalPressure P qᵣ ρ₂) :
    ρᵣ < ρ₂ ↔ contactCurveLeft P P' ρₗ qₗ uₗ uᵣ > contactCurveRight P P' ρᵣ qᵣ uᵣ uᵣ := by
  obtain ⟨_, h2, heq⟩ := contactCoupled_eq_at_wave
    hP_mono hP'_cont hP'_pos hρₗ hρᵣ hρ₁ hρ₂ hvel hpres
  set u₀ := backWaveCurve P P' ρₗ uₗ ρ₁
  have hlt := (strictMono_frontWaveInv hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρᵣ
    (uᵣ := uᵣ)).lt_iff_lt (a := uᵣ) (b := u₀)
  rw [h2, frontWaveInv_self hP_mono hP'_cont hP'_pos hρᵣ] at hlt
  exact hlt.trans
    (contactGap_lt_iff_gt hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρₗ hρᵣ (u := uᵣ) heq)

include hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot in
/-- Right 3-wave rarefaction criterion: $\rho_2 < \rho_r$ if and only if
$\mathrm{contactCurveLeft}(u_r) < \mathrm{contactCurveRight}(u_r)$. -/
theorem contactCoupled_right_rarefaction_iff {ρₗ qₗ uₗ ρᵣ qᵣ uᵣ ρ₁ ρ₂ : ℝ}
    (hρₗ : 0 < ρₗ) (hρᵣ : 0 < ρᵣ) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hvel : backWaveCurve P P' ρₗ uₗ ρ₁ = frontWaveCurve P P' ρᵣ uᵣ ρ₂)
    (hpres : totalPressure P qₗ ρ₁ = totalPressure P qᵣ ρ₂) :
    ρ₂ < ρᵣ ↔ contactCurveLeft P P' ρₗ qₗ uₗ uᵣ < contactCurveRight P P' ρᵣ qᵣ uᵣ uᵣ := by
  obtain ⟨_, h2, heq⟩ := contactCoupled_eq_at_wave
    hP_mono hP'_cont hP'_pos hρₗ hρᵣ hρ₁ hρ₂ hvel hpres
  set u₀ := backWaveCurve P P' ρₗ uₗ ρ₁
  have hlt := (strictMono_frontWaveInv hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρᵣ
    (uᵣ := uᵣ)).lt_iff_lt (a := u₀) (b := uᵣ)
  rw [h2, frontWaveInv_self hP_mono hP'_cont hP'_pos hρᵣ] at hlt
  exact hlt.trans
    (contactGap_gt_iff_lt hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot hρₗ hρᵣ (u := uᵣ) heq)

include hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot in
/-- Right 3-wave constant-state criterion: $\rho_2 = \rho_r$ if and only if
$\mathrm{contactCurveLeft}(u_r) = \mathrm{contactCurveRight}(u_r)$. -/
theorem contactCoupled_right_const_iff {ρₗ qₗ uₗ ρᵣ qᵣ uᵣ ρ₁ ρ₂ : ℝ}
    (hρₗ : 0 < ρₗ) (hρᵣ : 0 < ρᵣ) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hvel : backWaveCurve P P' ρₗ uₗ ρ₁ = frontWaveCurve P P' ρᵣ uᵣ ρ₂)
    (hpres : totalPressure P qₗ ρ₁ = totalPressure P qᵣ ρ₂) :
    ρ₂ = ρᵣ ↔ contactCurveLeft P P' ρₗ qₗ uₗ uᵣ = contactCurveRight P P' ρᵣ qᵣ uᵣ uᵣ :=
  eq_iff_eq_of_lt_gt
    (contactCoupled_right_rarefaction_iff hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot
      hρₗ hρᵣ hρ₁ hρ₂ hvel hpres)
    (contactCoupled_right_shock_iff hP_mono hP_cont hP'_cont hP'_pos hP_top hR_bot
      hρₗ hρᵣ hρ₁ hρ₂ hvel hpres)

end ContactAPI

end ContactCoupling

end ConservationLaw

end
