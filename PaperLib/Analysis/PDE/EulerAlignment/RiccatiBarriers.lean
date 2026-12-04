module

public import PaperLib.Analysis.PDE.EulerAlignment.Characteristics

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Logistic Comparison Barriers, Nonlocal Riccati Dynamics, and Finite-Time Blow-Up

Logistic ordinary differential inequality barriers, constancy of the effective-flux-to-density
ratio `G / ρ`, nonlocal Riccati equations for the density along Lagrangian characteristics,
pointwise and uniform density and effective-flux upper bounds, and finite-time Riccati blow-up for
negative initial effective flux in both the periodic (`UnitAddCircle`) and whole-line (`ℝ`)
one-dimensional Euler-alignment formulations under standard Lean axioms.

## Main declarations

* `PDE.EulerAlignment.logistic_subsolution_le_max`,
  `PDE.EulerAlignment.logistic_subsolution_le_max_of_hasDerivWithinAt`
* `PDE.EulerAlignment.flux_eq_div_mul_density_along_alignCharFlow_periodic`,
  `PDE.EulerAlignment.flux_eq_div_mul_density_along_alignCharFlow_line`,
  `PDE.EulerAlignment.hasDerivWithinAt_flux_div_density_along_alignCharFlow_periodic`,
  `PDE.EulerAlignment.hasDerivWithinAt_flux_div_density_along_alignCharFlow_line`,
  `PDE.EulerAlignment.hasDerivWithinAt_density_riccati_along_alignCharFlow_periodic`,
  `PDE.EulerAlignment.hasDerivWithinAt_density_riccati_along_alignCharFlow_line`
* `PDE.EulerAlignment.density_le_max_div_of_conv_le_periodic`,
  `PDE.EulerAlignment.density_le_max_div_of_conv_le_line`,
  `PDE.EulerAlignment.flux_le_max_of_conv_le_periodic`,
  `PDE.EulerAlignment.flux_le_max_of_conv_le_line`,
  `PDE.EulerAlignment.density_le_mul_exp_of_conv_le_periodic`,
  `PDE.EulerAlignment.density_le_mul_exp_of_conv_le_line`
* `PDE.EulerAlignment.lt_inv_abs_of_isClassicalPeriodicEffectiveSolOn_of_G0_neg`,
  `PDE.EulerAlignment.not_exists_classicalPeriodicEffectiveSolOn_of_G0_neg`,
  `PDE.EulerAlignment.lt_inv_abs_of_isClassicalLineEffectiveSolOn_of_G0_neg`,
  `PDE.EulerAlignment.not_exists_classicalLineEffectiveSolOn_of_G0_neg`
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Real Topology

namespace PDE.EulerAlignment

section LogisticBarrier

private lemma nonneg_deriv_of_strict_max_before {y : ℝ → ℝ} {t₁ y' M : ℝ}
    (ht₁ : 0 < t₁) (hy_eq : y t₁ = M) (hy_lt : ∀ s ∈ Ico 0 t₁, y s < M)
    (hderiv : HasDerivWithinAt y y' (Icc 0 t₁) t₁) : 0 ≤ y' := by
  have hslope : Tendsto (slope y t₁) (𝓝[<] t₁) (𝓝 y') := by
    refine (hasDerivWithinAt_iff_tendsto_slope.mp hderiv).mono_left ?_
    rw [nhdsWithin_le_iff]
    exact Filter.eventually_of_mem (Ioo_mem_nhdsLT ht₁) fun s hs ↦
      ⟨⟨hs.1.le, hs.2.le⟩, hs.2.ne⟩
  refine ge_of_tendsto hslope ?_
  filter_upwards [Ioo_mem_nhdsLT ht₁] with s hs
  have hnum : y s - y t₁ ≤ 0 := by linarith [hy_lt s ⟨hs.1.le, hs.2⟩]
  have hden : s - t₁ < 0 := sub_neg.mpr hs.2
  simpa only [slope_def_field] using div_nonneg_of_nonpos hnum hden.le

/-- Logistic differential inequality barrier: if `y` is continuous on `[0, T]`, `0 < c`, `0 ≤ μ`,
and whenever `t ∈ [0, T]` satisfies `μ < y t`, `y` admits a within-`[0, T]` derivative
`y' ≤ -c * y t * (y t - μ)`, then `y t ≤ max (y 0) μ` for all `t ∈ [0, T]`. -/
theorem logistic_subsolution_le_max {T c μ : ℝ} {y : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Icc 0 T)) (hc : 0 < c) (hμ : 0 ≤ μ)
    (hderiv : ∀ t ∈ Icc 0 T, μ < y t →
      ∃ y', HasDerivWithinAt y y' (Icc 0 T) t ∧ y' ≤ -c * y t * (y t - μ)) :
    ∀ t ∈ Icc 0 T, y t ≤ max (y 0) μ := by
  intro t ht
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  by_contra! hgt
  let M : ℝ := max (y 0) μ + ε
  let S : Set ℝ := Icc 0 T ∩ y ⁻¹' Ici M
  have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
  let t₁ : ℝ := sInf S
  have ht₁_mem : t₁ ∈ S :=
    (hy_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem ⟨t, ht, hgt.le⟩
      hS_bdd
  have hM_gt0 : y 0 < M := lt_of_le_of_lt (le_max_left _ _) (lt_add_of_pos_right _ hε)
  have hM_gt_μ : μ < M := lt_of_le_of_lt (le_max_right _ _) (lt_add_of_pos_right _ hε)
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h0 ↦ by
    have : M ≤ y 0 := h0 ▸ ht₁_mem.2; linarith
  have hy_lt : ∀ s ∈ Ico 0 t₁, y s < M := fun s hs ↦ by
    by_contra! hle
    exact (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, hle⟩).not_gt hs.2
  have hy_t₁_eq : y t₁ = M := by
    refine le_antisymm (le_of_tendsto ((hy_cont t₁ ht₁_mem.1).mono_left <| nhdsWithin_le_iff.mpr
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT ht₁_pos) fun s hs ↦
        ⟨hs.1.le, hs.2.le.trans ht₁_mem.1.2⟩)) ?_) ht₁_mem.2
    filter_upwards [Ioo_mem_nhdsLT ht₁_pos] with s hs using (hy_lt s ⟨hs.1.le, hs.2⟩).le
  obtain ⟨y', hy'_deriv, hy'_le⟩ := hderiv t₁ ht₁_mem.1 (hy_t₁_eq ▸ hM_gt_μ)
  have hy'_nn := nonneg_deriv_of_strict_max_before ht₁_pos hy_t₁_eq hy_lt
    (hy'_deriv.mono (Icc_subset_Icc_right ht₁_mem.1.2))
  have hprod : 0 < c * y t₁ * (y t₁ - μ) := by
    rw [hy_t₁_eq]; exact mul_pos (mul_pos hc (hμ.trans_lt hM_gt_μ)) (sub_pos.mpr hM_gt_μ)
  linarith

/-- Quadratic logistic differential inequality barrier: if `y` is continuous on `[0, T]`, `0 < c`,
`0 ≤ b`, and `HasDerivWithinAt y (y' t) (Icc 0 T) t` with `y' t ≤ -c * y t ^ 2 + b * y t` for all
`t ∈ [0, T]`, then `y t ≤ max (y 0) (b / c)` for all `t ∈ [0, T]`. -/
theorem logistic_subsolution_le_max_of_hasDerivWithinAt {T c b : ℝ} {y y' : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Icc 0 T)) (hc : 0 < c) (hb : 0 ≤ b)
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (y' t) (Icc 0 T) t)
    (hineq : ∀ t ∈ Icc 0 T, y' t ≤ -c * y t ^ 2 + b * y t) :
    ∀ t ∈ Icc 0 T, y t ≤ max (y 0) (b / c) := by
  refine logistic_subsolution_le_max hy_cont hc (div_nonneg hb hc.le) fun t ht _ ↦
    ⟨y' t, hderiv t ht, (hineq t ht).trans_eq ?_⟩
  have hc0 : c ≠ 0 := hc.ne'; field_simp [hc0]; ring

end LogisticBarrier

section RatioAndRiccati

/-- Constancy of the ratio `G / ρ` along periodic characteristics when `ρ₀ x₀ > 0`. -/
theorem flux_eq_div_mul_density_along_alignCharFlow_periodic {ψ : UnitAddCircle → ℝ}
    {ρ₀ G₀ : ℝ → ℝ} {T : ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (hsol : IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G) {x₀ : ℝ} (hx₀ : 0 < ρ₀ x₀)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    G (t, alignCharFlow u T x₀ t) = (G₀ x₀ / ρ₀ x₀) * ρ (t, alignCharFlow u T x₀ t) := by
  rw [flux_along_alignCharFlow_eq_mul_exp_periodic hsol x₀ ht,
    density_along_alignCharFlow_eq_mul_exp_periodic hsol x₀ ht]
  have hρ₀ : ρ₀ x₀ ≠ 0 := hx₀.ne'; field_simp [hρ₀]

/-- Constancy of the ratio `G / ρ` along whole-line characteristics when `ρ₀ x₀ > 0`. -/
theorem flux_eq_div_mul_density_along_alignCharFlow_line {ψ ρ₀ G₀ : ℝ → ℝ} {T : ℝ}
    {ρ u G : ℝ × ℝ → ℝ} (hsol : IsClassicalLineEffectiveSolOn ψ ρ₀ G₀ T ρ u G) {x₀ : ℝ}
    (hx₀ : 0 < ρ₀ x₀) {t : ℝ} (ht : t ∈ Icc 0 T) :
    G (t, alignCharFlow u T x₀ t) = (G₀ x₀ / ρ₀ x₀) * ρ (t, alignCharFlow u T x₀ t) := by
  rw [flux_along_alignCharFlow_eq_mul_exp_line hsol x₀ ht,
    density_along_alignCharFlow_eq_mul_exp_line hsol x₀ ht]
  have hρ₀ : ρ₀ x₀ ≠ 0 := hx₀.ne'; field_simp [hρ₀]

/-- Zero time derivative of `G / ρ` along periodic characteristics whenever `ρ₀ x₀ > 0`. -/
theorem hasDerivWithinAt_flux_div_density_along_alignCharFlow_periodic {ψ : UnitAddCircle → ℝ}
    {ρ₀ G₀ : ℝ → ℝ} {T : ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (hsol : IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G) {x₀ : ℝ} (hx₀ : 0 < ρ₀ x₀)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt
      (fun τ ↦ G (τ, alignCharFlow u T x₀ τ) / ρ (τ, alignCharFlow u T x₀ τ)) 0 (Icc 0 T) t :=
  (hasDerivWithinAt_const t (Icc 0 T) (G₀ x₀ / ρ₀ x₀)).congr
    (fun τ hτ ↦ by
      rw [flux_eq_div_mul_density_along_alignCharFlow_periodic hsol hx₀ hτ]
      have hρτ := (density_along_alignCharFlow_pos_periodic hsol hx₀ hτ).ne'; field_simp [hρτ])
    (by
      rw [flux_eq_div_mul_density_along_alignCharFlow_periodic hsol hx₀ ht]
      have hρt := (density_along_alignCharFlow_pos_periodic hsol hx₀ ht).ne'; field_simp [hρt])

/-- Zero time derivative of `G / ρ` along whole-line characteristics whenever `ρ₀ x₀ > 0`. -/
theorem hasDerivWithinAt_flux_div_density_along_alignCharFlow_line {ψ ρ₀ G₀ : ℝ → ℝ} {T : ℝ}
    {ρ u G : ℝ × ℝ → ℝ} (hsol : IsClassicalLineEffectiveSolOn ψ ρ₀ G₀ T ρ u G) {x₀ : ℝ}
    (hx₀ : 0 < ρ₀ x₀) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt
      (fun τ ↦ G (τ, alignCharFlow u T x₀ τ) / ρ (τ, alignCharFlow u T x₀ τ)) 0 (Icc 0 T) t :=
  (hasDerivWithinAt_const t (Icc 0 T) (G₀ x₀ / ρ₀ x₀)).congr
    (fun τ hτ ↦ by
      rw [flux_eq_div_mul_density_along_alignCharFlow_line hsol hx₀ hτ]
      have hρτ := (density_along_alignCharFlow_pos_line hsol hx₀ hτ).ne'; field_simp [hρτ])
    (by
      rw [flux_eq_div_mul_density_along_alignCharFlow_line hsol hx₀ ht]
      have hρt := (density_along_alignCharFlow_pos_line hsol hx₀ ht).ne'; field_simp [hρt])

/-- Nonlocal Riccati ODE for density along periodic characteristics whenever `ρ₀ x₀ > 0`. -/
theorem hasDerivWithinAt_density_riccati_along_alignCharFlow_periodic {ψ : UnitAddCircle → ℝ}
    {ρ₀ G₀ : ℝ → ℝ} {T : ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (hsol : IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G) {x₀ : ℝ} (hx₀ : 0 < ρ₀ x₀)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun τ ↦ ρ (τ, alignCharFlow u T x₀ τ))
      (-(G₀ x₀ / ρ₀ x₀) * ρ (t, alignCharFlow u T x₀ t) ^ 2 +
        ρ (t, alignCharFlow u T x₀ t) *
          torusConv ψ (fun y ↦ ρ (t, y)) (alignCharFlow u T x₀ t)) (Icc 0 T) t := by
  refine (hasDerivWithinAt_density_along_alignCharFlow_periodic hsol x₀ ht).congr_deriv ?_
  rw [flux_eq_div_mul_density_along_alignCharFlow_periodic hsol hx₀ ht]; ring

/-- Nonlocal Riccati ODE for density along whole-line characteristics whenever `ρ₀ x₀ > 0`. -/
theorem hasDerivWithinAt_density_riccati_along_alignCharFlow_line {ψ ρ₀ G₀ : ℝ → ℝ} {T : ℝ}
    {ρ u G : ℝ × ℝ → ℝ} (hsol : IsClassicalLineEffectiveSolOn ψ ρ₀ G₀ T ρ u G) {x₀ : ℝ}
    (hx₀ : 0 < ρ₀ x₀) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun τ ↦ ρ (τ, alignCharFlow u T x₀ τ))
      (-(G₀ x₀ / ρ₀ x₀) * ρ (t, alignCharFlow u T x₀ t) ^ 2 +
        ρ (t, alignCharFlow u T x₀ t) *
          MeasureTheory.scalarConv (volume : Measure ℝ) ψ (fun y ↦ ρ (t, y))
            (alignCharFlow u T x₀ t)) (Icc 0 T) t := by
  refine (hasDerivWithinAt_density_along_alignCharFlow_line hsol x₀ ht).congr_deriv ?_
  rw [flux_eq_div_mul_density_along_alignCharFlow_line hsol hx₀ ht]; ring

end RatioAndRiccati

section DensityAndFluxBarriers

private lemma density_le_max_div_of_transport {T C₀ b R₀ : ℝ} (hT : 0 < T)
    (hC₀ : 0 < C₀) (hb : 0 ≤ b)
    {ρ₀ G₀ : ℝ → ℝ} {ρ u : ℝ × ℝ → ℝ} (q : ℝ × ℝ → ℝ)
    (hρ_cd : ContDiffOn ℝ 1 ρ (Icc 0 T ×ˢ univ))
    (hχ_cont : ∀ x₀ : ℝ, ContinuousOn (alignCharFlow u T x₀) (Icc 0 T))
    (hχ_bij : ∀ t ∈ Icc 0 T, Function.Bijective (fun x₀ : ℝ ↦ alignCharFlow u T x₀ t))
    (hρ_init : ∀ x : ℝ, ρ (0, x) = ρ₀ x)
    (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x) (hρ₀_le : ∀ x : ℝ, ρ₀ x ≤ R₀)
    (hratio : ∀ x : ℝ, 0 < ρ₀ x → C₀ ≤ G₀ x / ρ₀ x)
    (hρ_nn : ∀ t ∈ Icc 0 T, ∀ x : ℝ, 0 ≤ ρ (t, x))
    (hρ_zero : ∀ t ∈ Icc 0 T, ∀ x₀ : ℝ, ρ₀ x₀ = 0 → ρ (t, alignCharFlow u T x₀ t) = 0)
    (hriccati : ∀ x₀ : ℝ, 0 < ρ₀ x₀ → ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun τ ↦ ρ (τ, alignCharFlow u T x₀ τ))
        (-(G₀ x₀ / ρ₀ x₀) * ρ (t, alignCharFlow u T x₀ t) ^ 2 +
          ρ (t, alignCharFlow u T x₀ t) * q (t, alignCharFlow u T x₀ t)) (Icc 0 T) t)
    (hq_le : ∀ t ∈ Icc 0 T, ∀ x : ℝ, q (t, x) ≤ b) :
    (∀ t ∈ Icc 0 T, ∀ x₀ : ℝ, 0 ≤ ρ (t, alignCharFlow u T x₀ t) ∧
      ρ (t, alignCharFlow u T x₀ t) ≤ max (ρ₀ x₀) (b / C₀)) ∧
    (∀ t ∈ Icc 0 T, ∀ x : ℝ, |ρ (t, x)| ≤ max R₀ (b / C₀)) := by
  have hchar : ∀ t ∈ Icc 0 T, ∀ x₀ : ℝ,
      0 ≤ ρ (t, alignCharFlow u T x₀ t) ∧
      ρ (t, alignCharFlow u T x₀ t) ≤ max (ρ₀ x₀) (b / C₀) := by
    intro t ht x₀
    refine ⟨hρ_nn t ht _, ?_⟩
    rcases (hρ₀_nn x₀).eq_or_lt with hx₀_zero | hx₀_pos
    · rw [hρ_zero t ht x₀ hx₀_zero.symm]
      exact le_max_of_le_right (div_nonneg hb hC₀.le)
    · let y : ℝ → ℝ := fun τ ↦ ρ (τ, alignCharFlow u T x₀ τ)
      have hy_cont : ContinuousOn y (Icc 0 T) :=
        hρ_cd.continuousOn.comp (continuousOn_id.prodMk (hχ_cont x₀)) fun s hs ↦ ⟨hs, mem_univ _⟩
      have hc : 0 < G₀ x₀ / ρ₀ x₀ := lt_of_lt_of_le hC₀ (hratio x₀ hx₀_pos)
      have hbar := logistic_subsolution_le_max_of_hasDerivWithinAt hy_cont hc hb
        (fun τ hτ ↦ hriccati x₀ hx₀_pos τ hτ)
        (fun τ hτ ↦ by
          dsimp only [y]
          linarith [mul_le_mul_of_nonneg_left
            (hq_le τ hτ (alignCharFlow u T x₀ τ)) (hρ_nn τ hτ (alignCharFlow u T x₀ τ))]) t ht
      have hdiv_le : b / (G₀ x₀ / ρ₀ x₀) ≤ b / C₀ :=
        div_le_div_of_nonneg_left hb hC₀ (hratio x₀ hx₀_pos)
      have hy0_eq : y 0 = ρ₀ x₀ := by dsimp only [y]; rw [alignCharFlow_zero hT.le x₀, hρ_init x₀]
      rw [hy0_eq] at hbar
      exact hbar.trans (max_le_max_left _ hdiv_le)
  refine ⟨hchar, fun t ht x ↦ ?_⟩
  obtain ⟨x₀, rfl⟩ := (hχ_bij t ht).2 x
  obtain ⟨hnn, hle⟩ := hchar t ht x₀
  rw [abs_of_nonneg hnn]
  exact hle.trans (max_le_max (hρ₀_le x₀) le_rfl)

private lemma flux_le_max_of_transport {T γ K₀ : ℝ} (hT : 0 < T) (hγ : 0 ≤ γ)
    {G₀ : ℝ → ℝ} {u G : ℝ × ℝ → ℝ} (q : ℝ × ℝ → ℝ)
    (hG_cd : ContDiffOn ℝ 1 G (Icc 0 T ×ˢ univ))
    (hχ_cont : ∀ x₀ : ℝ, ContinuousOn (alignCharFlow u T x₀) (Icc 0 T))
    (hχ_bij : ∀ t ∈ Icc 0 T, Function.Bijective (fun x₀ : ℝ ↦ alignCharFlow u T x₀ t))
    (hG_init : ∀ x : ℝ, G (0, x) = G₀ x)
    (hG₀_le : ∀ x : ℝ, G₀ x ≤ K₀)
    (hG_nn : ∀ t ∈ Icc 0 T, ∀ x : ℝ, 0 ≤ G (t, x))
    (hflux_ode : ∀ x₀ : ℝ, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun τ ↦ G (τ, alignCharFlow u T x₀ τ))
        (-(G (t, alignCharFlow u T x₀ t) *
          (G (t, alignCharFlow u T x₀ t) - q (t, alignCharFlow u T x₀ t)))) (Icc 0 T) t)
    (hq_le : ∀ t ∈ Icc 0 T, ∀ x : ℝ, q (t, x) ≤ γ) :
    (∀ t ∈ Icc 0 T, ∀ x₀ : ℝ, 0 ≤ G (t, alignCharFlow u T x₀ t) ∧
      G (t, alignCharFlow u T x₀ t) ≤ max (G₀ x₀) γ) ∧
    (∀ t ∈ Icc 0 T, ∀ x : ℝ, |G (t, x)| ≤ max K₀ γ) := by
  have hchar : ∀ t ∈ Icc 0 T, ∀ x₀ : ℝ,
      0 ≤ G (t, alignCharFlow u T x₀ t) ∧ G (t, alignCharFlow u T x₀ t) ≤ max (G₀ x₀) γ := by
    intro t ht x₀
    refine ⟨hG_nn t ht _, ?_⟩
    let y : ℝ → ℝ := fun τ ↦ G (τ, alignCharFlow u T x₀ τ)
    have hy_cont : ContinuousOn y (Icc 0 T) :=
      hG_cd.continuousOn.comp (continuousOn_id.prodMk (hχ_cont x₀)) fun s hs ↦ ⟨hs, mem_univ _⟩
    have hbar := logistic_subsolution_le_max_of_hasDerivWithinAt hy_cont one_pos hγ
      (fun τ hτ ↦ hflux_ode x₀ τ hτ)
      (fun τ hτ ↦ by
        dsimp only [y]
        have hmul := mul_le_mul_of_nonneg_left
          (hq_le τ hτ (alignCharFlow u T x₀ τ)) (hG_nn τ hτ (alignCharFlow u T x₀ τ))
        linarith) t ht
    have hy0_eq : y 0 = G₀ x₀ := by dsimp only [y]; rw [alignCharFlow_zero hT.le x₀, hG_init x₀]
    simpa only [hy0_eq, div_one] using hbar
  refine ⟨hchar, fun t ht x ↦ ?_⟩
  obtain ⟨x₀, rfl⟩ := (hχ_bij t ht).2 x
  obtain ⟨hnn, hle⟩ := hchar t ht x₀
  rw [abs_of_nonneg hnn]
  exact hle.trans (max_le_max (hG₀_le x₀) le_rfl)

private lemma density_le_mul_exp_of_transport {T γ R₀ : ℝ} (hT : 0 < T)
    {ρ₀ : ℝ → ℝ} {ρ u G : ℝ × ℝ → ℝ} (q : ℝ × ℝ → ℝ)
    (hρ_cd : ContDiffOn ℝ 1 ρ (Icc 0 T ×ˢ univ))
    (hχ_cont : ∀ x₀ : ℝ, ContinuousOn (alignCharFlow u T x₀) (Icc 0 T))
    (hχ_bij : ∀ t ∈ Icc 0 T, Function.Bijective (fun x₀ : ℝ ↦ alignCharFlow u T x₀ t))
    (hρ_init : ∀ x : ℝ, ρ (0, x) = ρ₀ x)
    (hρ₀_le : ∀ x : ℝ, ρ₀ x ≤ R₀)
    (hρ_nn : ∀ t ∈ Icc 0 T, ∀ x : ℝ, 0 ≤ ρ (t, x))
    (hG_nn : ∀ t ∈ Icc 0 T, ∀ x : ℝ, 0 ≤ G (t, x))
    (hρ_ode : ∀ x₀ : ℝ, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun τ ↦ ρ (τ, alignCharFlow u T x₀ τ))
        (-(ρ (t, alignCharFlow u T x₀ t) *
          (G (t, alignCharFlow u T x₀ t) - q (t, alignCharFlow u T x₀ t)))) (Icc 0 T) t)
    (hq_le : ∀ t ∈ Icc 0 T, ∀ x : ℝ, q (t, x) ≤ γ) :
    ∀ t ∈ Icc 0 T, ∀ x : ℝ, |ρ (t, x)| ≤ Real.exp (γ * t) * R₀ := by
  intro t ht x
  obtain ⟨x₀, rfl⟩ := (hχ_bij t ht).2 x
  rw [abs_of_nonneg (hρ_nn t ht _)]
  let χ := alignCharFlow u T x₀
  let Φ : ℝ → ℝ := fun τ ↦ Real.exp (-γ * τ) * ρ (τ, χ τ)
  let Φ' : ℝ → ℝ := fun τ ↦
    Real.exp (-γ * τ) * ρ (τ, χ τ) * (q (τ, χ τ) - γ - G (τ, χ τ))
  have hΦ_cont : ContinuousOn Φ (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hρ_cd.continuousOn.comp (continuousOn_id.prodMk (hχ_cont x₀)) fun s hs ↦ ⟨hs, mem_univ _⟩)
  have hΦ_le : Φ t ≤ Φ 0 := by
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · exact le_rfl
    · have hΦ_deriv : ∀ τ ∈ Ioo 0 t, HasDerivAt Φ (Φ' τ) τ := fun τ hτ ↦ by
        have hτ_icc : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2.le.trans ht.2⟩
        have hexp_d : HasDerivAt (fun s ↦ Real.exp (-γ * s))
            (Real.exp (-γ * τ) * (-γ)) τ := by
          simpa using ((hasDerivAt_id τ).const_mul (-γ)).exp
        have hρ_d := (hρ_ode x₀ τ hτ_icc).hasDerivAt
          (Icc_mem_nhds hτ.1 (hτ.2.trans_le ht.2))
        exact (hexp_d.mul hρ_d).congr_deriv (by dsimp only [Φ', χ]; ring)
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope Φ Φ' ht_pos
        (hΦ_cont.mono (Icc_subset_Icc_right ht.2)) hΦ_deriv
      have hc_icc : c ∈ Icc 0 T := ⟨hc_mem.1.le, hc_mem.2.le.trans ht.2⟩
      have hΦ'c_nonpos : Φ' c ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (Real.exp_pos _).le (hρ_nn c hc_icc _))
          (by linarith [hq_le c hc_icc (χ c), hG_nn c hc_icc (χ c)])
      have hdiv_nonpos : (Φ t - Φ 0) / (t - 0) ≤ 0 := hc_eq ▸ hΦ'c_nonpos
      have hsub_nonpos : Φ t - Φ 0 ≤ 0 := by
        by_contra! hpos
        exact not_lt_of_ge hdiv_nonpos (div_pos hpos (sub_pos.mpr ht_pos))
      linarith
  have hΦ0 : Φ 0 ≤ R₀ := by
    dsimp only [Φ, χ]
    rw [mul_zero, Real.exp_zero, one_mul, alignCharFlow_zero hT.le x₀, hρ_init x₀]
    exact hρ₀_le x₀
  have hmul := mul_le_mul_of_nonneg_left (hΦ_le.trans hΦ0) (Real.exp_pos (γ * t)).le
  have hcancel : Real.exp (γ * t) * Φ t = ρ (t, χ t) := by
    dsimp only [Φ]
    rw [← mul_assoc, ← Real.exp_add]
    have hadd : γ * t + -γ * t = 0 := by ring
    rw [hadd, Real.exp_zero, one_mul]
  rwa [hcancel] at hmul

/-- Pointwise and uniform density upper bound from a uniform convolution bound `ψ * ρ ≤ b` in the
periodic effective-flux setting when `0 < C₀ ≤ G₀ / ρ₀` on `{ρ₀ > 0}`. -/
theorem density_le_max_div_of_conv_le_periodic {ψ : UnitAddCircle → ℝ}
    {ρ₀ G₀ : ℝ → ℝ} {T C₀ b R₀ : ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (hsol : IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G)
    (hC₀ : 0 < C₀) (hb : 0 ≤ b)
    (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x) (hρ₀_le : ∀ x : ℝ, ρ₀ x ≤ R₀)
    (hratio : ∀ x : ℝ, 0 < ρ₀ x → C₀ ≤ G₀ x / ρ₀ x)
    (hconv : ∀ t ∈ Icc 0 T, ∀ x : ℝ, torusConv ψ (fun y ↦ ρ (t, y)) x ≤ b) :
    (∀ t ∈ Icc 0 T, ∀ x₀ : ℝ, 0 ≤ ρ (t, alignCharFlow u T x₀ t) ∧
      ρ (t, alignCharFlow u T x₀ t) ≤ max (ρ₀ x₀) (b / C₀)) ∧
    (∀ t ∈ Icc 0 T, ∀ x : ℝ, |ρ (t, x)| ≤ max R₀ (b / C₀)) := by
  rcases isClassicalPeriodicEffectiveSolOn_iff.mp hsol with ⟨hT, hρ_cd, _, _, _, hinit, _⟩
  exact density_le_max_div_of_transport hT hC₀ hb
    (fun q ↦ torusConv ψ (fun y ↦ ρ (q.1, y)) q.2) hρ_cd
    (continuousOn_alignCharFlow_of_periodic hsol)
    (fun _ ht ↦ bijective_alignCharFlow_of_periodic hsol ht)
    (fun x ↦ (hinit x).1) hρ₀_nn hρ₀_le hratio
    (density_nonneg_of_isClassicalPeriodicEffectiveSolOn hsol hρ₀_nn)
    (fun _ ht _ hx₀ ↦ density_along_alignCharFlow_eq_zero_periodic hsol hx₀ ht)
    (fun _ hx₀ _ ht ↦ hasDerivWithinAt_density_riccati_along_alignCharFlow_periodic hsol hx₀ ht)
    hconv

/-- Pointwise and uniform density upper bound from a uniform convolution bound `ψ * ρ ≤ b` in the
whole-line effective-flux setting when `0 < C₀ ≤ G₀ / ρ₀` on `{ρ₀ > 0}`. -/
theorem density_le_max_div_of_conv_le_line {ψ ρ₀ G₀ : ℝ → ℝ} {T C₀ b R₀ : ℝ}
    {ρ u G : ℝ × ℝ → ℝ} (hsol : IsClassicalLineEffectiveSolOn ψ ρ₀ G₀ T ρ u G)
    (hC₀ : 0 < C₀) (hb : 0 ≤ b)
    (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x) (hρ₀_le : ∀ x : ℝ, ρ₀ x ≤ R₀)
    (hratio : ∀ x : ℝ, 0 < ρ₀ x → C₀ ≤ G₀ x / ρ₀ x)
    (hconv : ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      MeasureTheory.scalarConv (volume : Measure ℝ) ψ (fun y ↦ ρ (t, y)) x ≤ b) :
    (∀ t ∈ Icc 0 T, ∀ x₀ : ℝ, 0 ≤ ρ (t, alignCharFlow u T x₀ t) ∧
      ρ (t, alignCharFlow u T x₀ t) ≤ max (ρ₀ x₀) (b / C₀)) ∧
    (∀ t ∈ Icc 0 T, ∀ x : ℝ, |ρ (t, x)| ≤ max R₀ (b / C₀)) := by
  rcases isClassicalLineEffectiveSolOn_iff.mp hsol with ⟨hT, hρ_cd, _, _, hinit, _, _, _⟩
  exact density_le_max_div_of_transport hT hC₀ hb
    (fun q ↦ MeasureTheory.scalarConv (volume : Measure ℝ) ψ (fun y ↦ ρ (q.1, y)) q.2)
    hρ_cd (continuousOn_alignCharFlow_of_line hsol)
    (fun _ ht ↦ bijective_alignCharFlow_of_line hsol ht)
    (fun x ↦ (hinit x).1) hρ₀_nn hρ₀_le hratio
    (density_nonneg_of_isClassicalLineEffectiveSolOn hsol hρ₀_nn)
    (fun _ ht _ hx₀ ↦ density_along_alignCharFlow_eq_zero_line hsol hx₀ ht)
    (fun _ hx₀ _ ht ↦ hasDerivWithinAt_density_riccati_along_alignCharFlow_line hsol hx₀ ht)
    hconv

/-- Pointwise and uniform effective-flux `G` upper bound from `ψ * ρ ≤ γ` in the periodic
setting when `0 ≤ G₀ ≤ K₀`. -/
theorem flux_le_max_of_conv_le_periodic {ψ : UnitAddCircle → ℝ}
    {ρ₀ G₀ : ℝ → ℝ} {T γ K₀ : ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (hsol : IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G)
    (hγ : 0 ≤ γ) (hG₀_nn : ∀ x : ℝ, 0 ≤ G₀ x) (hG₀_le : ∀ x : ℝ, G₀ x ≤ K₀)
    (hconv : ∀ t ∈ Icc 0 T, ∀ x : ℝ, torusConv ψ (fun y ↦ ρ (t, y)) x ≤ γ) :
    (∀ t ∈ Icc 0 T, ∀ x₀ : ℝ, 0 ≤ G (t, alignCharFlow u T x₀ t) ∧
      G (t, alignCharFlow u T x₀ t) ≤ max (G₀ x₀) γ) ∧
    (∀ t ∈ Icc 0 T, ∀ x : ℝ, |G (t, x)| ≤ max K₀ γ) := by
  rcases isClassicalPeriodicEffectiveSolOn_iff.mp hsol with ⟨hT, _, _, hG_cd, _, hinit, _⟩
  exact flux_le_max_of_transport hT hγ
    (fun q ↦ torusConv ψ (fun y ↦ ρ (q.1, y)) q.2) hG_cd
    (continuousOn_alignCharFlow_of_periodic hsol)
    (fun _ ht ↦ bijective_alignCharFlow_of_periodic hsol ht)
    (fun x ↦ (hinit x).2) hG₀_le
    (flux_nonneg_of_isClassicalPeriodicEffectiveSolOn hsol hG₀_nn)
    (fun x₀ _ ht ↦ hasDerivWithinAt_flux_along_alignCharFlow_periodic hsol x₀ ht) hconv

/-- Pointwise and uniform effective-flux `G` upper bound from `ψ * ρ ≤ γ` in the whole-line
setting when `0 ≤ G₀ ≤ K₀`. -/
theorem flux_le_max_of_conv_le_line {ψ ρ₀ G₀ : ℝ → ℝ} {T γ K₀ : ℝ}
    {ρ u G : ℝ × ℝ → ℝ} (hsol : IsClassicalLineEffectiveSolOn ψ ρ₀ G₀ T ρ u G)
    (hγ : 0 ≤ γ) (hG₀_nn : ∀ x : ℝ, 0 ≤ G₀ x) (hG₀_le : ∀ x : ℝ, G₀ x ≤ K₀)
    (hconv : ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      MeasureTheory.scalarConv (volume : Measure ℝ) ψ (fun y ↦ ρ (t, y)) x ≤ γ) :
    (∀ t ∈ Icc 0 T, ∀ x₀ : ℝ, 0 ≤ G (t, alignCharFlow u T x₀ t) ∧
      G (t, alignCharFlow u T x₀ t) ≤ max (G₀ x₀) γ) ∧
    (∀ t ∈ Icc 0 T, ∀ x : ℝ, |G (t, x)| ≤ max K₀ γ) := by
  rcases isClassicalLineEffectiveSolOn_iff.mp hsol with ⟨hT, _, _, hG_cd, hinit, _, _, _⟩
  exact flux_le_max_of_transport hT hγ
    (fun q ↦ MeasureTheory.scalarConv (volume : Measure ℝ) ψ (fun y ↦ ρ (q.1, y)) q.2)
    hG_cd (continuousOn_alignCharFlow_of_line hsol)
    (fun _ ht ↦ bijective_alignCharFlow_of_line hsol ht)
    (fun x ↦ (hinit x).2) hG₀_le
    (flux_nonneg_of_isClassicalLineEffectiveSolOn hsol hG₀_nn)
    (fun x₀ _ ht ↦ hasDerivWithinAt_flux_along_alignCharFlow_line hsol x₀ ht) hconv

/-- Exponential density growth bound in the critical/subcritical periodic regime `G₀ ≥ 0`: if
`0 ≤ ρ₀ ≤ R₀`, `0 ≤ G₀`, and `torusConv ψ (ρ(t, ·)) ≤ γ` on `[0, T] × ℝ`, then
`|ρ (t, x)| ≤ exp (γ * t) * R₀` for all `(t, x) ∈ [0, T] × ℝ`. -/
theorem density_le_mul_exp_of_conv_le_periodic {ψ : UnitAddCircle → ℝ}
    {ρ₀ G₀ : ℝ → ℝ} {T γ R₀ : ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (hsol : IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G)
    (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x) (hρ₀_le : ∀ x : ℝ, ρ₀ x ≤ R₀)
    (hG₀_nn : ∀ x : ℝ, 0 ≤ G₀ x)
    (hconv : ∀ t ∈ Icc 0 T, ∀ x : ℝ, torusConv ψ (fun y ↦ ρ (t, y)) x ≤ γ) :
    ∀ t ∈ Icc 0 T, ∀ x : ℝ, |ρ (t, x)| ≤ Real.exp (γ * t) * R₀ := by
  rcases isClassicalPeriodicEffectiveSolOn_iff.mp hsol with ⟨hT, hρ_cd, _, _, _, hinit, _⟩
  exact density_le_mul_exp_of_transport hT
    (fun q ↦ torusConv ψ (fun y ↦ ρ (q.1, y)) q.2) hρ_cd
    (continuousOn_alignCharFlow_of_periodic hsol)
    (fun _ ht ↦ bijective_alignCharFlow_of_periodic hsol ht)
    (fun x ↦ (hinit x).1) hρ₀_le
    (density_nonneg_of_isClassicalPeriodicEffectiveSolOn hsol hρ₀_nn)
    (flux_nonneg_of_isClassicalPeriodicEffectiveSolOn hsol hG₀_nn)
    (fun x₀ _ ht ↦ hasDerivWithinAt_density_along_alignCharFlow_periodic hsol x₀ ht) hconv

/-- Exponential density growth bound in the critical/subcritical whole-line regime `G₀ ≥ 0`: if
`0 ≤ ρ₀ ≤ R₀`, `0 ≤ G₀`, and `ψ * ρ(t, ·) ≤ γ` on `[0, T] × ℝ`, then
`|ρ (t, x)| ≤ exp (γ * t) * R₀` for all `(t, x) ∈ [0, T] × ℝ`. -/
theorem density_le_mul_exp_of_conv_le_line {ψ ρ₀ G₀ : ℝ → ℝ} {T γ R₀ : ℝ}
    {ρ u G : ℝ × ℝ → ℝ} (hsol : IsClassicalLineEffectiveSolOn ψ ρ₀ G₀ T ρ u G)
    (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x) (hρ₀_le : ∀ x : ℝ, ρ₀ x ≤ R₀)
    (hG₀_nn : ∀ x : ℝ, 0 ≤ G₀ x)
    (hconv : ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      MeasureTheory.scalarConv (volume : Measure ℝ) ψ (fun y ↦ ρ (t, y)) x ≤ γ) :
    ∀ t ∈ Icc 0 T, ∀ x : ℝ, |ρ (t, x)| ≤ Real.exp (γ * t) * R₀ := by
  rcases isClassicalLineEffectiveSolOn_iff.mp hsol with ⟨hT, hρ_cd, _, _, hinit, _, _, _⟩
  exact density_le_mul_exp_of_transport hT
    (fun q ↦ MeasureTheory.scalarConv (volume : Measure ℝ) ψ (fun y ↦ ρ (q.1, y)) q.2) hρ_cd
    (continuousOn_alignCharFlow_of_line hsol)
    (fun _ ht ↦ bijective_alignCharFlow_of_line hsol ht)
    (fun x ↦ (hinit x).1) hρ₀_le
    (density_nonneg_of_isClassicalLineEffectiveSolOn hsol hρ₀_nn)
    (flux_nonneg_of_isClassicalLineEffectiveSolOn hsol hG₀_nn)
    (fun x₀ _ ht ↦ hasDerivWithinAt_density_along_alignCharFlow_line hsol x₀ ht) hconv

end DensityAndFluxBarriers

section FiniteTimeBlowUp

private lemma lt_inv_abs_of_flux_riccati_neg {T : ℝ} (hT : 0 < T)
    {G₀ : ℝ → ℝ} {u G : ℝ × ℝ → ℝ} (q : ℝ × ℝ → ℝ)
    (hG_cd : ContDiffOn ℝ 1 G (Icc 0 T ×ˢ univ))
    (hχ_cont : ∀ x₀ : ℝ, ContinuousOn (alignCharFlow u T x₀) (Icc 0 T))
    (hG_init : ∀ x : ℝ, G (0, x) = G₀ x)
    (hG_neg : ∀ x₀ : ℝ, G₀ x₀ < 0 → ∀ τ ∈ Icc 0 T, G (τ, alignCharFlow u T x₀ τ) < 0)
    (hflux_ode : ∀ x₀ : ℝ, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun τ ↦ G (τ, alignCharFlow u T x₀ τ))
        (-(G (t, alignCharFlow u T x₀ t) *
          (G (t, alignCharFlow u T x₀ t) - q (t, alignCharFlow u T x₀ t)))) (Icc 0 T) t)
    (hq_nn : ∀ τ ∈ Icc 0 T, ∀ x : ℝ, 0 ≤ q (τ, x))
    {x₀ : ℝ} (hx₀ : G₀ x₀ < 0) :
    T < 1 / |G₀ x₀| := by
  let g : ℝ → ℝ := fun τ ↦ G (τ, alignCharFlow u T x₀ τ)
  have hg_neg : ∀ τ ∈ Icc 0 T, g τ < 0 := hG_neg x₀ hx₀
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    hG_cd.continuousOn.comp (continuousOn_id.prodMk (hχ_cont x₀)) fun s hs ↦ ⟨hs, mem_univ _⟩
  let h : ℝ → ℝ := fun τ ↦ (g τ)⁻¹
  have hh_deriv : ∀ τ ∈ Ioo 0 T, HasDerivAt h
      (-(-(g τ * (g τ - q (τ, alignCharFlow u T x₀ τ)))) / (g τ) ^ 2) τ := fun τ hτ ↦ by
    have hd : HasDerivAt g (-(g τ * (g τ - q (τ, alignCharFlow u T x₀ τ)))) τ :=
      (hflux_ode x₀ τ (Ioo_subset_Icc_self hτ)).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
    exact ((hasDerivAt_inv (hg_neg τ (Ioo_subset_Icc_self hτ)).ne).comp τ hd).congr_deriv (by ring)
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope h _ hT
    (hg_cont.inv₀ fun τ hτ ↦ (hg_neg τ hτ).ne) hh_deriv
  have h1_le : (1 : ℝ) ≤ (h T - h 0) / (T - 0) := by
    rw [← hc_eq]
    have hg_n := hg_neg c (Ioo_subset_Icc_self hc_mem)
    rw [le_div_iff₀ (sq_pos_of_ne_zero hg_n.ne)]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hg_n.le
      (hq_nn c (Ioo_subset_Icc_self hc_mem) (alignCharFlow u T x₀ c))]
  have hT_le : T ≤ h T - h 0 := by linarith [(le_div_iff₀ (sub_pos.mpr hT)).mp h1_le]
  have hhT_neg : h T < 0 := inv_lt_zero.mpr (hg_neg T (right_mem_Icc.mpr hT.le))
  have hh0_eq : -h 0 = 1 / |G₀ x₀| := by
    dsimp only [h, g]
    rw [alignCharFlow_zero hT.le x₀, hG_init x₀, abs_of_neg hx₀, one_div, inv_neg]
  linarith

/-- Finite-time Riccati blow-up bound in the periodic setting: if `ψ ≥ 0` a.e. on
`UnitAddCircle`, `ρ₀ ≥ 0`, and `(ρ, u, G)` is a classical `C¹` `1`-periodic effective-flux
solution on `[0, T]` with `G₀ x₀ < 0`, then `T < 1 / |G₀ x₀|`. -/
theorem lt_inv_abs_of_isClassicalPeriodicEffectiveSolOn_of_G0_neg {ψ : UnitAddCircle → ℝ}
    (hψ_nn : 0 ≤ᵐ[volume] ψ) {ρ₀ G₀ : ℝ → ℝ} {T : ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (hsol : IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G)
    (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x) {x₀ : ℝ} (hx₀ : G₀ x₀ < 0) :
    T < 1 / |G₀ x₀| := by
  rcases isClassicalPeriodicEffectiveSolOn_iff.mp hsol with ⟨hT, _, _, hG_cd, hper, hinit, _⟩
  refine lt_inv_abs_of_flux_riccati_neg hT (fun q ↦ torusConv ψ (fun y ↦ ρ (q.1, y)) q.2)
    hG_cd (continuousOn_alignCharFlow_of_periodic hsol) (fun x ↦ (hinit x).2)
    (fun z hz τ hτ ↦ ?_)
    (fun z _ ht ↦ hasDerivWithinAt_flux_along_alignCharFlow_periodic hsol z ht)
    (fun τ hτ x ↦ ?_) hx₀
  · rw [flux_along_alignCharFlow_eq_mul_exp_periodic hsol z hτ]
    exact mul_neg_of_neg_of_pos hz (Real.exp_pos _)
  · rw [torusConv_eq_scalarConv_lift ψ (hper τ hτ).1 x]
    exact MeasureTheory.scalarConv_nonneg_of_nonneg_right hψ_nn (fun z ↦ by
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
      rw [(hper τ hτ).1.lift_coe y]
      exact density_nonneg_of_isClassicalPeriodicEffectiveSolOn hsol hρ₀_nn τ hτ y) _

/-- Nonexistence of classical `C¹` `1`-periodic effective-flux solutions past the Riccati blow-up
horizon `1 / |G₀ x₀| ≤ T` when `ψ ≥ 0` a.e., `ρ₀ ≥ 0`, and `G₀ x₀ < 0`. -/
theorem not_exists_classicalPeriodicEffectiveSolOn_of_G0_neg {ψ : UnitAddCircle → ℝ}
    (hψ_nn : 0 ≤ᵐ[volume] ψ) {ρ₀ G₀ : ℝ → ℝ} {T : ℝ} (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x)
    {x₀ : ℝ} (hx₀ : G₀ x₀ < 0) (hT_ge : 1 / |G₀ x₀| ≤ T) :
    ¬ ∃ ρ u G : ℝ × ℝ → ℝ, IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G := by
  rintro ⟨ρ, u, G, hsol⟩
  linarith [lt_inv_abs_of_isClassicalPeriodicEffectiveSolOn_of_G0_neg hψ_nn hsol hρ₀_nn hx₀]

/-- Finite-time Riccati blow-up bound in the whole-line setting: if `ψ ≥ 0` a.e. on `ℝ`, `ρ₀ ≥ 0`,
and `(ρ, u, G)` is a classical `C¹` whole-line effective-flux solution on `[0, T]` with
`G₀ x₀ < 0`, then `T < 1 / |G₀ x₀|`. -/
theorem lt_inv_abs_of_isClassicalLineEffectiveSolOn_of_G0_neg {ψ : ℝ → ℝ}
    (hψ_nn : 0 ≤ᵐ[volume] ψ) {ρ₀ G₀ : ℝ → ℝ} {T : ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (hsol : IsClassicalLineEffectiveSolOn ψ ρ₀ G₀ T ρ u G)
    (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x) {x₀ : ℝ} (hx₀ : G₀ x₀ < 0) :
    T < 1 / |G₀ x₀| := by
  rcases isClassicalLineEffectiveSolOn_iff.mp hsol with ⟨hT, _, _, hG_cd, hinit, _, _, _⟩
  refine lt_inv_abs_of_flux_riccati_neg hT
    (fun q ↦ MeasureTheory.scalarConv (volume : Measure ℝ) ψ (fun y ↦ ρ (q.1, y)) q.2)
    hG_cd (continuousOn_alignCharFlow_of_line hsol) (fun x ↦ (hinit x).2)
    (fun z hz τ hτ ↦ ?_)
    (fun z _ ht ↦ hasDerivWithinAt_flux_along_alignCharFlow_line hsol z ht)
    (fun τ hτ x ↦ MeasureTheory.scalarConv_nonneg_of_nonneg_right hψ_nn
      (density_nonneg_of_isClassicalLineEffectiveSolOn hsol hρ₀_nn τ hτ) x) hx₀
  rw [flux_along_alignCharFlow_eq_mul_exp_line hsol z hτ]
  exact mul_neg_of_neg_of_pos hz (Real.exp_pos _)

/-- Nonexistence of classical `C¹` whole-line effective-flux solutions past the Riccati blow-up
horizon `1 / |G₀ x₀| ≤ T` when `ψ ≥ 0` a.e. on `ℝ`, `ρ₀ ≥ 0`, and `G₀ x₀ < 0`. -/
theorem not_exists_classicalLineEffectiveSolOn_of_G0_neg {ψ : ℝ → ℝ}
    (hψ_nn : 0 ≤ᵐ[volume] ψ) {ρ₀ G₀ : ℝ → ℝ} {T : ℝ} (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x)
    {x₀ : ℝ} (hx₀ : G₀ x₀ < 0) (hT_ge : 1 / |G₀ x₀| ≤ T) :
    ¬ ∃ ρ u G : ℝ × ℝ → ℝ, IsClassicalLineEffectiveSolOn ψ ρ₀ G₀ T ρ u G := by
  rintro ⟨ρ, u, G, hsol⟩
  linarith [lt_inv_abs_of_isClassicalLineEffectiveSolOn_of_G0_neg hψ_nn hsol hρ₀_nn hx₀]

end FiniteTimeBlowUp

end PDE.EulerAlignment
