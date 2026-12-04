/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.IssLyapunov

import Mathlib.Analysis.InnerProductSpace.Calculus
import PaperLib.Analysis.ODE.LyapunovComparison

/-!
# Adaptive Interval Parameter Projection, Comparison Max Algebra, and Strong Forward Completeness

This module develops reusable adaptive and nonlinear control primitives on normed and inner product
spaces:

1. **Pointwise maximum and subadditivity closure for comparison functions**:
   closure of `ODE.IsClassK`, `ODE.IsClassKInf`, and `ODE.IsClassKL` under pointwise `Max.max`,
   doubling dilation `r ↦ γ (2 * r)`, and the subadditive splitting inequality
   `γ (a + b) ≤ γ (2 * a) + γ (2 * b)` on `[0, ∞)`.
2. **Interval parameter projection operator (`ODE.intervalProj`)**:
   the adaptive control boundary projection on `[θ_min, θ_max]`, its contraction bound
   `|intervalProj θ_min θ_max θ τ| ≤ |τ|`, the adaptive cross-term variational inequality
   `(θ_true - θ) * (τ - intervalProj θ_min θ_max θ τ) ≤ 0`, and forward invariance of
   `[θ_min, θ_max]` along right-differentiable parameter trajectories.
3. **Strong forward completeness (`ODE.IsStronglyForwardComplete`)**:
   the Angeli–Sontag differential Lyapunov characterization `α₁ ‖x‖ ≤ R x ≤ α₂ ‖x‖` with
   `fderiv ℝ R x (f x u) ≤ c * R x + α₃ ‖u‖`, finite-horizon a priori state bounds preventing
   finite-time escape under bounded inputs, sufficiency of global linear growth
   `‖f x u‖ ≤ M₁ * (‖x‖ + ‖u‖)` on real inner product spaces, and failure for superlinear quadratic
   blow-up `f(x, u) = x ^ 2`.

## Main definitions

* `ODE.intervalProj`: adaptive parameter projection operator on `[θ_min, θ_max]`.
* `ODE.IsStronglyForwardComplete`: Angeli–Sontag differential Lyapunov characterization of strong
  forward completeness for controlled vector fields.

## Main results

* `ODE.IsClassK.max`, `ODE.IsClassKInf.max`, `ODE.IsClassKL.max`,
  `ODE.IsClassK.apply_add_le`, `ODE.IsClassKInf.comp_mul_left`: pointwise maximum, argument
  splitting, and positive linear dilation closure for comparison functions.
* `ODE.abs_intervalProj_le`, `ODE.mul_sub_intervalProj_nonpos`,
  `ODE.adaptive_error_proj_cross_nonpos`, `ODE.mem_Icc_of_hasDerivWithinAt_intervalProj`,
  `ODE.abs_sub_le_of_hasDerivWithinAt_intervalProj`: contraction, variational inequality, forward
  interval invariance, and uniform error bound for `ODE.intervalProj`.
* `ODE.IsStronglyForwardComplete.norm_le_of_hasDerivWithinAt`,
  `ODE.isStronglyForwardComplete_of_linear_growth`, `ODE.not_isStronglyForwardComplete_sq`:
  finite-horizon escape prevention, linear-growth sufficiency, and quadratic blow-up sharpness.

## References

* M. Krstic and A. Smyshlyaev, *Boundary Control of PDEs*, SIAM, 2008,
  `doi:10.1137/1.9780898718607`, `ISBN 9780898716504`.
* N. Bekiaris-Liberis and M. Krstic, *Robustness of nonlinear predictor feedback laws to time- and
  state-dependent delay perturbations*, Automatica **49** (2013), no. 6, 1576–1590,
  `doi:10.1016/j.automatica.2013.02.050`.
* I. Karafyllis and M. Krstic, *Delay-robustness of linear predictor feedback without restriction on
  delay rate*, Automatica **49** (2013), no. 6, 1761–1767,
  `doi:10.1016/j.automatica.2013.02.019`.

## Tags

adaptive control, parameter projection, comparison functions, forward completeness, Lyapunov
-/

public section

open Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace ODE

/-! ### 1. Pointwise Maximum and Subadditivity Algebra for Comparison Functions -/

section ComparisonMaxAlgebra

/-- Class $\mathcal{K}$ is closed under pointwise maximum. -/
theorem IsClassK.max {γ₁ γ₂ : ℝ → ℝ} (h₁ : IsClassK γ₁) (h₂ : IsClassK γ₂) :
    IsClassK (fun r ↦ Max.max (γ₁ r) (γ₂ r)) :=
  ⟨ContinuousOn.sup h₁.continuousOn h₂.continuousOn,
    by change Max.max (γ₁ 0) (γ₂ 0) = 0; rw [h₁.map_zero, h₂.map_zero, max_self],
    fun _ ha _ hb hab ↦ max_lt
      ((h₁.strictMonoOn ha hb hab).trans_le (le_max_left _ _))
      ((h₂.strictMonoOn ha hb hab).trans_le (le_max_right _ _))⟩

/-- Class $\mathcal{K}_\infty$ is closed under pointwise maximum. -/
theorem IsClassKInf.max {γ₁ γ₂ : ℝ → ℝ} (h₁ : IsClassKInf γ₁) (h₂ : IsClassKInf γ₂) :
    IsClassKInf (fun r ↦ Max.max (γ₁ r) (γ₂ r)) :=
  ⟨h₁.isClassK.max h₂.isClassK, Filter.tendsto_atTop.mpr fun B ↦ by
    filter_upwards [h₁.tendsto_atTop.eventually_ge_atTop B] with r hr
    exact hr.trans (le_max_left _ _)⟩

/-- Class $\mathcal{KL}$ is closed under pointwise maximum. -/
theorem IsClassKL.max {β₁ β₂ : ℝ → ℝ → ℝ} (h₁ : IsClassKL β₁) (h₂ : IsClassKL β₂) :
    IsClassKL (fun r t ↦ Max.max (β₁ r t) (β₂ r t)) :=
  ⟨fun _ ht ↦ (h₁.isClassK_left ht).max (h₂.isClassK_left ht),
    fun r hr ↦ ⟨fun _ ht₁ _ ht₂ hle ↦ max_le
      ((h₁.antitoneOn_right hr ht₁ ht₂ hle).trans (le_max_left _ _))
      ((h₂.antitoneOn_right hr ht₁ ht₂ hle).trans (le_max_right _ _)),
      by simpa only [max_self] using (h₁.tendsto_right hr).sup_nhds (h₂.tendsto_right hr)⟩⟩

/-- Subadditive argument-splitting bound for class $\mathcal{K}$: for `0 ≤ a` and `0 ≤ b`,
`γ (a + b) ≤ γ (2 * a) + γ (2 * b)`. -/
theorem IsClassK.apply_add_le {γ : ℝ → ℝ} (h : IsClassK γ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    γ (a + b) ≤ γ (2 * a) + γ (2 * b) := by
  have h2a_mem : (0 : ℝ) ≤ 2 * a := by positivity
  have h2b_mem : (0 : ℝ) ≤ 2 * b := by positivity
  have h2a : 0 ≤ γ (2 * a) := h.nonneg h2a_mem
  have h2b : 0 ≤ γ (2 * b) := h.nonneg h2b_mem
  rcases le_total a b with hab | hba
  · have hle : γ (a + b) ≤ γ (2 * b) :=
      h.monotoneOn (add_nonneg ha hb) h2b_mem (by linarith)
    linarith
  · have hle : γ (a + b) ≤ γ (2 * a) :=
      h.monotoneOn (add_nonneg ha hb) h2a_mem (by linarith)
    linarith

/-- Precomposition with a positive linear scale `r ↦ c * r` (`0 < c`) preserves class
$\mathcal{K}_\infty$. -/
theorem IsClassKInf.comp_mul_left {γ : ℝ → ℝ} (h : IsClassKInf γ) {c : ℝ} (hc : 0 < c) :
    IsClassKInf (fun r ↦ γ (c * r)) :=
  h.comp (isClassKInf_mul_left hc)

end ComparisonMaxAlgebra

/-! ### 2. Adaptive Interval Parameter Projection Operator -/

section IntervalProjection

/-- Standard adaptive parameter projection operator `Proj_{[θ_min, θ_max]}(θ, τ)` stopping outward
drift at the interval endpoints `θ ≤ θ_min` (`τ < 0`) and `θ ≥ θ_max` (`0 < τ`). -/
@[expose] noncomputable def intervalProj (θ_min θ_max θ τ : ℝ) : ℝ :=
  if (θ ≤ θ_min ∧ τ < 0) ∨ (θ_max ≤ θ ∧ 0 < τ) then 0 else τ

/-- Definitional unfolding lemma for `ODE.intervalProj`. -/
theorem intervalProj_def (θ_min θ_max θ τ : ℝ) :
    intervalProj θ_min θ_max θ τ =
      if (θ ≤ θ_min ∧ τ < 0) ∨ (θ_max ≤ θ ∧ 0 < τ) then 0 else τ := rfl

/-- Zero update rate is fixed by `ODE.intervalProj`. -/
@[simp, grind =]
theorem intervalProj_zero_right (θ_min θ_max θ : ℝ) :
    intervalProj θ_min θ_max θ 0 = 0 := by
  simp [intervalProj]

/-- Inside the open interval `(θ_min, θ_max)`, `ODE.intervalProj` acts as the identity in `τ`. -/
theorem intervalProj_of_mem_Ioo {θ_min θ_max θ : ℝ} (h : θ ∈ Ioo θ_min θ_max) (τ : ℝ) :
    intervalProj θ_min θ_max θ τ = τ := by
  rw [intervalProj_def, ite_eq_right_iff]
  rintro (⟨hle, _⟩ | ⟨hge, _⟩)
  · linarith [h.1]
  · linarith [h.2]

/-- Magnitude contraction of `ODE.intervalProj`: `|intervalProj θ_min θ_max θ τ| ≤ |τ|`. -/
theorem abs_intervalProj_le (θ_min θ_max θ τ : ℝ) :
    |intervalProj θ_min θ_max θ τ| ≤ |τ| := by
  rw [intervalProj_def]
  split_ifs
  · simpa only [abs_zero] using abs_nonneg τ
  · exact le_rfl

/-- **Adaptive Projection Variational Inequality**: for any true parameter
`θ_true ∈ [θ_min, θ_max]` and estimate `θ ∈ [θ_min, θ_max]`,
`(θ_true - θ) * (τ - intervalProj θ_min θ_max θ τ) ≤ 0`. -/
theorem mul_sub_intervalProj_nonpos {θ_min θ_max θ_true θ : ℝ}
    (htrue : θ_true ∈ Icc θ_min θ_max) (hθ : θ ∈ Icc θ_min θ_max) (τ : ℝ) :
    (θ_true - θ) * (τ - intervalProj θ_min θ_max θ τ) ≤ 0 := by
  rw [intervalProj_def]
  split_ifs with h
  · rw [sub_zero]
    rcases h with ⟨hle, hτ⟩ | ⟨hge, hτ⟩
    · have hθ_sub : θ_min ≤ θ := hθ.1
      have hθ_eq : θ = θ_min := le_antisymm hle hθ_sub
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith [htrue.1, hθ_eq]) hτ.le
    · have hθ_le : θ ≤ θ_max := hθ.2
      have hθ_eq : θ = θ_max := le_antisymm hθ_le hge
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [htrue.2, hθ_eq]) hτ.le
  · simp

/-- Gain-scaled adaptive cross-term nonpositivity: for `0 ≤ γ`, `θ_true ∈ [θ_min, θ_max]`, and
`θ ∈ [θ_min, θ_max]`, `(θ_true - θ) * (γ * τ - γ * intervalProj θ_min θ_max θ τ) ≤ 0`. -/
theorem adaptive_error_proj_cross_nonpos {θ_min θ_max θ_true θ γ : ℝ} (hγ : 0 ≤ γ)
    (htrue : θ_true ∈ Icc θ_min θ_max) (hθ : θ ∈ Icc θ_min θ_max) (τ : ℝ) :
    (θ_true - θ) * (γ * τ - γ * intervalProj θ_min θ_max θ τ) ≤ 0 := by
  have hfac : (θ_true - θ) * (γ * τ - γ * intervalProj θ_min θ_max θ τ) =
      γ * ((θ_true - θ) * (τ - intervalProj θ_min θ_max θ τ)) := by ring
  rw [hfac]
  exact mul_nonpos_of_nonneg_of_nonpos hγ (mul_sub_intervalProj_nonpos htrue hθ τ)

private lemma nonpos_of_hasDerivWithinAt_neg_at_last_zero {g : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) (hg_cont : ContinuousOn g (Icc 0 t)) (hg0 : g 0 ≤ 0) (hgt : 0 < g t) :
    ∃ s ∈ Ico 0 t, 0 ≤ g s ∧ ∀ d : ℝ, HasDerivWithinAt g d (Ici s) s → 0 ≤ d := by
  -- Step 1: Locate the last zero `s₀ = sSup {s ∈ [0, t] | g s ≤ 0}` before `t`.
  let S : Set ℝ := {s ∈ Icc 0 t | g s ≤ 0}
  have hS_closed : IsClosed S := hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let s₀ := sSup S
  have hmem : s₀ ∈ S := hS_closed.csSup_mem ⟨0, ⟨le_rfl, ht.le⟩, hg0⟩ ⟨t, fun _ hs ↦ hs.1.2⟩
  have hlt : s₀ < t := lt_of_le_of_ne hmem.1.2 (fun h ↦ by linarith [h ▸ hmem.2])
  have hpos : ∀ u ∈ Ioc s₀ t, 0 < g u := fun u hu ↦ by
    by_contra hnot
    exact (not_le_of_gt hu.1)
      (le_csSup ⟨t, fun _ hs ↦ hs.1.2⟩ ⟨⟨hmem.1.1.trans hu.1.le, hu.2⟩, not_lt.mp hnot⟩)
  -- Step 2: Deduce `g s₀ = 0` from right-continuity on `(s₀, t]`.
  have hge0 : 0 ≤ g s₀ := by
    have hcw : ContinuousWithinAt g (Ioc s₀ t) s₀ :=
      (hg_cont s₀ hmem.1).mono (fun u hu ↦ ⟨hmem.1.1.trans hu.1.le, hu.2⟩)
    have hne : (𝓝[Ioc s₀ t] s₀).NeBot := by rw [nhdsWithin_Ioc_eq_nhdsGT hlt]; infer_instance
    exact ge_of_tendsto hcw (eventually_nhdsWithin_of_forall fun u hu ↦ (hpos u hu).le)
  have heq0 : g s₀ = 0 := le_antisymm hmem.2 hge0
  -- Step 3: Rule out a strictly negative right-hand derivative at `s₀`.
  refine ⟨s₀, ⟨hmem.1.1, hlt⟩, heq0.ge, fun d hd ↦ ?_⟩
  by_contra hd_neg
  push Not at hd_neg
  have hd' : HasDerivWithinAt g d (Ioi s₀) s₀ := hd.mono Ioi_subset_Ici_self
  have hlo := Asymptotics.isLittleO_iff.mp (hasDerivWithinAt_iff_isLittleO.mp hd')
    (show 0 < -d / 2 by linarith)
  obtain ⟨u, hu_bd, hu_ioc⟩ := (hlo.and (Ioc_mem_nhdsGT hlt)).exists
  have hg_pos : 0 < g u := hpos u hu_ioc
  have hus_pos : 0 < u - s₀ := sub_pos.mpr hu_ioc.1
  rw [heq0, sub_zero, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hus_pos] at hu_bd
  have hright : g u - (u - s₀) * d ≤ -d / 2 * (u - s₀) := (abs_le.mp hu_bd).2
  nlinarith

private lemma barrier_nonpos_of_hasDerivWithinAt {h h' : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) (hh_cont : ContinuousOn h (Icc 0 t)) (hh0 : h 0 ≤ 0)
    (hh_deriv : ∀ s ∈ Ico 0 t, HasDerivWithinAt h (h' s) (Ici s) s)
    (hnonpos : ∀ s ∈ Ico 0 t, 0 ≤ h s → h' s ≤ 0) : h t ≤ 0 := by
  by_contra hgt
  push Not at hgt
  let δ : ℝ := h t / (2 * t)
  have hδ_pos : 0 < δ := div_pos hgt (by positivity)
  let g : ℝ → ℝ := fun s ↦ h s - δ * s
  have hg_cont : ContinuousOn g (Icc 0 t) := hh_cont.sub (continuousOn_const.mul continuousOn_id)
  have hg0 : g 0 ≤ 0 := by dsimp [g]; linarith
  have hgt_g : 0 < g t := by
    dsimp [g, δ]
    have hdt : h t / (2 * t) * t = h t / 2 := by field_simp
    linarith
  obtain ⟨s, hs, hgs, hd_nonneg⟩ :=
    nonpos_of_hasDerivWithinAt_neg_at_last_zero ht hg_cont hg0 hgt_g
  have hhs : 0 ≤ h s := by dsimp [g] at hgs; nlinarith [hs.1, hδ_pos.le]
  have hgd := (hh_deriv s hs).sub ((hasDerivAt_id s).const_mul δ).hasDerivWithinAt
  have hd0 := hd_nonneg _ hgd
  have hhp := hnonpos s hs hhs
  linarith

/-- **Forward Invariance of `[θ_min, θ_max]` under Adaptive Parameter Projection**:
any continuous parameter trajectory `θ : ℝ → ℝ` on `[0, T]` starting in `[θ_min, θ_max]` with
right-hand derivative `γ * intervalProj θ_min θ_max (θ t) (φ t)` (`0 ≤ γ`) stays in
`[θ_min, θ_max]` for all `t ∈ [0, T]`. -/
theorem mem_Icc_of_hasDerivWithinAt_intervalProj {θ φ : ℝ → ℝ} {θ_min θ_max γ T : ℝ}
    (hγ : 0 ≤ γ) (hcont : ContinuousOn θ (Icc 0 T)) (h0 : θ 0 ∈ Icc θ_min θ_max)
    (hderiv : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt θ (γ * intervalProj θ_min θ_max (θ t) (φ t)) (Ici t) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) : θ t ∈ Icc θ_min θ_max := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · exact h0
  have hθ_sub : ContinuousOn θ (Icc 0 t) := hcont.mono (Icc_subset_Icc_right ht.2)
  have hsub_le_zero : θ_min - θ t ≤ 0 := by
    refine barrier_nonpos_of_hasDerivWithinAt (h := fun s ↦ θ_min - θ s)
      (h' := fun s ↦ -(γ * intervalProj θ_min θ_max (θ s) (φ s)))
      ht_pos (continuousOn_const.sub hθ_sub)
      (by linarith [h0.1]) (fun s hs ↦ (hderiv s ⟨hs.1, hs.2.trans_le ht.2⟩).const_sub θ_min)
      fun s _ hhs ↦ ?_
    have hproj_nn : 0 ≤ intervalProj θ_min θ_max (θ s) (φ s) := by
      rw [intervalProj_def]
      split_ifs with hp
      · exact le_rfl
      · push Not at hp
        exact hp.1 (by linarith)
    nlinarith [mul_nonneg hγ hproj_nn]
  have hsub_max_le_zero : θ t - θ_max ≤ 0 := by
    refine barrier_nonpos_of_hasDerivWithinAt (h := fun s ↦ θ s - θ_max)
      (h' := fun s ↦ γ * intervalProj θ_min θ_max (θ s) (φ s))
      ht_pos (hθ_sub.sub continuousOn_const)
      (by linarith [h0.2]) (fun s hs ↦ (hderiv s ⟨hs.1, hs.2.trans_le ht.2⟩).sub_const θ_max)
      fun s _ hhs ↦ ?_
    have hproj_np : intervalProj θ_min θ_max (θ s) (φ s) ≤ 0 := by
      rw [intervalProj_def]
      split_ifs with hp
      · exact le_rfl
      · push Not at hp
        exact hp.2 (by linarith)
    exact mul_nonpos_of_nonneg_of_nonpos hγ hproj_np
  exact ⟨by linarith, by linarith⟩

/-- Uniform parameter estimation error bound `|θ_true - θ t| ≤ θ_max - θ_min` along projected
adaptation trajectories. -/
theorem abs_sub_le_of_hasDerivWithinAt_intervalProj {θ φ : ℝ → ℝ} {θ_min θ_max θ_true γ T : ℝ}
    (hγ : 0 ≤ γ) (htrue : θ_true ∈ Icc θ_min θ_max) (hcont : ContinuousOn θ (Icc 0 T))
    (h0 : θ 0 ∈ Icc θ_min θ_max)
    (hderiv : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt θ (γ * intervalProj θ_min θ_max (θ t) (φ t)) (Ici t) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) : |θ_true - θ t| ≤ θ_max - θ_min := by
  have hmem := mem_Icc_of_hasDerivWithinAt_intervalProj hγ hcont h0 hderiv ht
  exact abs_le.mpr ⟨by linarith [htrue.1, hmem.2], by linarith [htrue.2, hmem.1]⟩

end IntervalProjection

/-! ### 3. Strong Forward Completeness (Angeli–Sontag Differential Characterization) -/

section StrongForwardCompleteness

/-- **Strong Forward Completeness** (Angeli–Sontag differential characterization):
a controlled vector field `f : E → F → E` is strongly forward complete if it admits a `C¹`
storage function `R : E → ℝ`, comparison functions `α₁, α₂, α₃ ∈ K_∞`, and a growth rate `0 < c`
such that `α₁ ‖x‖ ≤ R x ≤ α₂ ‖x‖` and `fderiv ℝ R x (f x u) ≤ c * R x + α₃ ‖u‖` for all `x, u`. -/
@[expose] def IsStronglyForwardComplete {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (f : E → F → E) : Prop :=
  ∃ (R : E → ℝ) (α₁ α₂ α₃ : ℝ → ℝ) (c : ℝ),
    ContDiff ℝ 1 R ∧ IsClassKInf α₁ ∧ IsClassKInf α₂ ∧ IsClassKInf α₃ ∧ 0 < c ∧
    (∀ x, α₁ ‖x‖ ≤ R x ∧ R x ≤ α₂ ‖x‖) ∧
    (∀ x u, fderiv ℝ R x (f x u) ≤ c * R x + α₃ ‖u‖)

/-- Definitional unfolding lemma for `ODE.IsStronglyForwardComplete`. -/
theorem isStronglyForwardComplete_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (f : E → F → E) :
    IsStronglyForwardComplete f =
      ∃ (R : E → ℝ) (α₁ α₂ α₃ : ℝ → ℝ) (c : ℝ),
        ContDiff ℝ 1 R ∧ IsClassKInf α₁ ∧ IsClassKInf α₂ ∧ IsClassKInf α₃ ∧ 0 < c ∧
        (∀ x, α₁ ‖x‖ ≤ R x ∧ R x ≤ α₂ ‖x‖) ∧
        (∀ x u, fderiv ℝ R x (f x u) ≤ c * R x + α₃ ‖u‖) := rfl

/-- Explicit existential characterization of `ODE.IsStronglyForwardComplete`. -/
theorem isStronglyForwardComplete_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {f : E → F → E} :
    IsStronglyForwardComplete f ↔
      ∃ (R : E → ℝ) (α₁ α₂ α₃ : ℝ → ℝ) (c : ℝ),
        ContDiff ℝ 1 R ∧ IsClassKInf α₁ ∧ IsClassKInf α₂ ∧ IsClassKInf α₃ ∧ 0 < c ∧
        (∀ x, α₁ ‖x‖ ≤ R x ∧ R x ≤ α₂ ‖x‖) ∧
        (∀ x u, fderiv ℝ R x (f x u) ≤ c * R x + α₃ ‖u‖) := Iff.rfl

/-- **Finite-Horizon Escape Prevention**: if `f` is strongly forward complete, then every
trajectory `x : ℝ → E` on `[0, T]` solving `x'(t) = f (x t) (u t)` under a bounded input
`‖u t‖ ≤ U_bar` satisfies an explicit finite a priori norm bound for all `t ∈ [0, T]`. -/
theorem IsStronglyForwardComplete.norm_le_of_hasDerivWithinAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] {f : E → F → E}
    (hsfc : IsStronglyForwardComplete f) :
    ∃ (α₁ α₂ α₃ : ℝ → ℝ) (c : ℝ),
      IsClassKInf α₁ ∧ IsClassKInf α₂ ∧ IsClassKInf α₃ ∧ 0 < c ∧
      ∀ {T U_bar : ℝ} {x : ℝ → E} {u : ℝ → F},
        0 ≤ U_bar →
        ContinuousOn x (Icc 0 T) →
        (∀ s ∈ Ico 0 T, ‖u s‖ ≤ U_bar) →
        (∀ s ∈ Ico 0 T, HasDerivWithinAt x (f (x s) (u s)) (Ici s) s) →
        ∀ t ∈ Icc 0 T,
          ‖x t‖ ≤ classKInfInv α₁
            ((α₂ ‖x 0‖ + α₃ U_bar / c) * Real.exp (c * t)) := by
  obtain ⟨R, α₁, α₂, α₃, c, hR_smooth, hα₁, hα₂, hα₃, hc, hR_sand, hR_growth⟩ := hsfc
  refine ⟨α₁, α₂, α₃, c, hα₁, hα₂, hα₃, hc, ?_⟩
  intro T U_bar x u hU hx_cont hu_bdd hx_deriv t ht
  -- Step 1: Shift the storage function by `α₃ U_bar / c` to absorb the bounded input term.
  let W : ℝ → ℝ := fun s ↦ R (x s) + α₃ U_bar / c
  have hW_cont : ContinuousOn W (Icc 0 t) :=
    (hR_smooth.continuous.comp_continuousOn (hx_cont.mono (Icc_subset_Icc_right ht.2))).add
      continuousOn_const
  have hW_deriv : ∀ s ∈ Ico 0 t,
      HasDerivWithinAt W (fderiv ℝ R (x s) (f (x s) (u s))) (Ici s) s := fun s hs ↦ by
    have hsT : s ∈ Ico 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
    have hRx := (hR_smooth.differentiable one_ne_zero (x s)).hasFDerivAt.comp_hasDerivWithinAt s
      (hx_deriv s hsT)
    exact hRx.add_const (α₃ U_bar / c)
  have hW_le_rate : ∀ s ∈ Ico 0 t,
      fderiv ℝ R (x s) (f (x s) (u s)) ≤ -(-c) * W s := fun s hs ↦ by
    have hsT : s ∈ Ico 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
    have hu_le : α₃ ‖u s‖ ≤ α₃ U_bar :=
      hα₃.isClassK.monotoneOn (norm_nonneg _) hU (hu_bdd s hsT)
    have hstep := hR_growth (x s) (u s)
    dsimp [W]
    have halg : -(-c) * (R (x s) + α₃ U_bar / c) = c * R (x s) + α₃ U_bar := by
      field_simp [hc.ne']
    linarith
  -- Step 2: Apply Grönwall exponential comparison on `[0, t]` and invert `α₁`.
  have hcomp := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := -c)
    hW_cont hW_deriv hW_le_rate ⟨ht.1, le_rfl⟩
  simp only [sub_zero] at hcomp
  have hcexp : -(-c * t) = c * t := by ring
  rw [hcexp] at hcomp
  have hα₃_nn : 0 ≤ α₃ U_bar / c := div_nonneg (hα₃.isClassK.nonneg hU) hc.le
  have hR_t : α₁ ‖x t‖ ≤ (α₂ ‖x 0‖ + α₃ U_bar / c) * Real.exp (c * t) := by
    have h1 : α₁ ‖x t‖ ≤ W t := by dsimp [W]; linarith [(hR_sand (x t)).1]
    have h2 : W 0 ≤ α₂ ‖x 0‖ + α₃ U_bar / c := by dsimp [W]; linarith [(hR_sand (x 0)).2]
    exact h1.trans (hcomp.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le))
  exact (le_classKInfInv_iff hα₁ (norm_nonneg _)
    (mul_nonneg (add_nonneg (hα₂.isClassK.nonneg (norm_nonneg _)) hα₃_nn)
      (Real.exp_pos _).le)).mpr hR_t

/-- **Global Linear Growth Implies Strong Forward Completeness**: on any real inner product space
`E`, if `‖f x u‖ ≤ M₁ * (‖x‖ + ‖u‖)` with `0 < M₁`, then `f` is strongly forward complete
(witnessed by `R x = ‖x‖ ^ 2`, `α₁ r = α₂ r = r ^ 2`, `α₃ r = M₁ * r ^ 2`, `c = 3 * M₁`). -/
theorem isStronglyForwardComplete_of_linear_growth {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
    {f : E → F → E} {M₁ : ℝ} (hM₁ : 0 < M₁)
    (hgrowth : ∀ x u, ‖f x u‖ ≤ M₁ * (‖x‖ + ‖u‖)) :
    IsStronglyForwardComplete f := by
  refine ⟨fun x ↦ ‖x‖ ^ 2, fun r ↦ r ^ 2, fun r ↦ r ^ 2, fun r ↦ M₁ * r ^ 2, 3 * M₁,
    contDiff_norm_sq ℝ, isClassKInf_pow two_ne_zero, isClassKInf_pow two_ne_zero,
    (isClassKInf_pow two_ne_zero).const_mul hM₁, by positivity,
    fun x ↦ ⟨le_rfl, le_rfl⟩, fun x u ↦ ?_⟩
  have hfd : HasFDerivAt (fun z : E ↦ ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    have hinner := HasFDerivAt.inner ℝ (hasFDerivAt_id x) (hasFDerivAt_id x)
    refine (hinner.congr_of_eventuallyEq (Eventually.of_forall fun z ↦
      (real_inner_self_eq_norm_sq z).symm)).congr_fderiv ?_
    ext v
    simp [real_inner_comm, two_mul]
  rw [hfd.fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  have hin : ⟪x, f x u⟫ ≤ ‖x‖ * ‖f x u‖ := real_inner_le_norm x (f x u)
  have hfx := hgrowth x u
  have hprod : ‖x‖ * ‖f x u‖ ≤ M₁ * ‖x‖ ^ 2 + M₁ * (‖x‖ * ‖u‖) := by
    calc ‖x‖ * ‖f x u‖ ≤ ‖x‖ * (M₁ * (‖x‖ + ‖u‖)) :=
          mul_le_mul_of_nonneg_left hfx (norm_nonneg x)
      _ = M₁ * ‖x‖ ^ 2 + M₁ * (‖x‖ * ‖u‖) := by ring
  have hyoung : 2 * (‖x‖ * ‖u‖) ≤ ‖x‖ ^ 2 + ‖u‖ ^ 2 := by
    nlinarith [sq_nonneg (‖x‖ - ‖u‖)]
  nlinarith

/-- **Superlinear Quadratic Blow-Up Counterexample**: the scalar quadratic field `f(x, u) = x ^ 2`
on `ℝ` is not strongly forward complete, because `x(t) = (1 - t)⁻¹` blows up at `t = 1` under zero
input (`u = 0`), violating the finite-horizon escape bound on `[0, T]` as `T → 1⁻`. -/
theorem not_isStronglyForwardComplete_sq :
    ¬ IsStronglyForwardComplete (fun (x : ℝ) (_ : ℝ) ↦ x ^ 2) := by
  intro hsfc
  obtain ⟨α₁, α₂, α₃, c, hα₁, hα₂, hα₃, hc, hbound⟩ := hsfc.norm_le_of_hasDerivWithinAt
  -- Step 1: Choose a target height `M > max B 1` exceeding the uniform `t = 1` escape bound `B`.
  let B : ℝ := classKInfInv α₁ ((α₂ ‖(1 : ℝ)‖ + α₃ 0 / c) * Real.exp (c * 1))
  let M : ℝ := max B 1 + 1
  have hM_gt : 1 < M := by dsimp [M]; linarith [le_max_right B 1]
  have hM_pos : 0 < M := zero_lt_one.trans hM_gt
  have hMinv_lt : M⁻¹ < 1 := inv_lt_one_of_one_lt₀ hM_gt
  have hMinv_pos : 0 < M⁻¹ := inv_pos.mpr hM_pos
  let T : ℝ := 1 - M⁻¹
  have hT_pos : 0 ≤ T := by dsimp [T]; linarith
  -- Step 2: Verify `x(t) = (1 - t)⁻¹` solves `x'(t) = x(t)²` on `[0, T]` with `x(T) = M`.
  let x : ℝ → ℝ := fun t ↦ (1 - t)⁻¹
  have h1_pos : ∀ s ∈ Icc 0 T, 0 < 1 - s := fun s hs ↦ by dsimp [T] at hs; linarith [hs.2]
  have hx_deriv_at : ∀ s ∈ Icc 0 T, HasDerivAt x ((x s) ^ 2) s := fun s hs ↦ by
    have hpos : 0 < 1 - s := h1_pos s hs
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s := (hasDerivAt_id s).const_sub 1
    refine (hlin.inv hpos.ne').congr_deriv ?_
    dsimp [x]
    field_simp [hpos.ne']
  have hx_cont : ContinuousOn x (Icc 0 T) :=
    fun s hs ↦ (hx_deriv_at s hs).continuousAt.continuousWithinAt
  have hx0 : x 0 = 1 := by dsimp [x]; norm_num
  have hxT : x T = M := by dsimp [x, T]; simp
  -- Step 3: Compare the escape bound at `t = T < 1` against `B` to reach a contradiction.
  have hb := hbound le_rfl hx_cont (u := fun _ ↦ (0 : ℝ)) (fun _ _ ↦ by simp)
    (fun s hs ↦ (hx_deriv_at s (Ico_subset_Icc_self hs)).hasDerivWithinAt) T ⟨hT_pos, le_rfl⟩
  rw [hx0, hxT, Real.norm_of_nonneg hM_pos.le] at hb
  have hmon : classKInfInv α₁ ((α₂ ‖(1 : ℝ)‖ + α₃ 0 / c) * Real.exp (c * T)) ≤ B := by
    dsimp [B]
    have h0_nn : 0 ≤ α₂ ‖(1 : ℝ)‖ + α₃ 0 / c := by
      rw [hα₃.isClassK.map_zero, zero_div, add_zero]
      exact hα₂.isClassK.nonneg (norm_nonneg _)
    refine (isClassKInf_classKInfInv hα₁).isClassK.monotoneOn
      (mul_nonneg h0_nn (Real.exp_pos _).le)
      (mul_nonneg h0_nn (Real.exp_pos _).le) ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) h0_nn
  have hMB : M ≤ B := hb.trans hmon
  dsimp [M] at hMB
  linarith [le_max_left B 1]

end StrongForwardCompleteness

end ODE
