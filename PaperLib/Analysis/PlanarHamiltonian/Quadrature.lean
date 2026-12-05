/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quadrature Inversion and Periodic Orbits

Constructive quadrature inversion and unconditional phase-shift uniqueness (without assuming `Q` is
Lipschitz) for periodic orbits of scalar conservative Newton equations `w'' = Q (w)` with potential
`U` satisfying `HasDerivAt U (-2 * Q x) x` (conserving `E = (w') ^ 2 + U (w)`). Divergent
quadrature time and heteroclinic orbits are developed in the sibling module
`PaperLib.Analysis.PlanarHamiltonian.Heteroclinic`.

## Main declarations

* `ODE.energy_const_of_newton`: conservation of `(v' t) ^ 2 + U (v t)` for `v'' = Q (v)`.
* `ODE.quadratureTime`, `ODE.intervalIntegrable_inv_sqrt_right_turning`,
  `ODE.intervalIntegrable_inv_sqrt_two_turning`, `ODE.continuousOn_quadratureTime`,
  `ODE.hasDerivAt_quadratureTime`, `ODE.strictMonoOn_quadratureTime`, `ODE.quadratureTime_pos`,
  `ODE.quadratureTime_eq_add_of_pos_vel`.
* `ODE.quadratureInv`, `ODE.quadratureInv_quadratureTime`, `ODE.quadratureTime_quadratureInv`,
  `ODE.strictMonoOn_quadratureInv`, `ODE.continuousOn_quadratureInv`,
  `ODE.hasDerivAt_quadratureInv`.
* `ODE.asymmPeriodicSol`, `ODE.asymmPeriodicSolDeriv`, `ODE.asymmPeriodicSol_periodic`,
  `ODE.asymmPeriodicSol_least_period`, `ODE.asymmPeriodicSol_hasDerivAt`,
  `ODE.asymmPeriodicSol_unique_shift`.
* `ODE.symmPeriodicSol`, `ODE.symmPeriodicSolDeriv`, `ODE.symmPeriodicSol_add_half`,
  `ODE.symmPeriodicSol_periodic`, `ODE.symmPeriodicSol_neg`, `ODE.symmPeriodicSol_reflect`,
  `ODE.symmPeriodicSol_eq_zero_iff`, `ODE.symmPeriodicSol_least_period`,
  `ODE.symmPeriodicSol_hasDerivAt`, `ODE.symmPeriodicSol_unique_shift`.
* Witnesses: `ODE.harmonicOscillator_symm_witness`, `ODE.shiftedHarmonic_asymm_witness`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace ODE

/-! ### Section 1: Calculus helpers and energy conservation -/

private lemma hasDerivAt_comp_neg {f : ℝ → ℝ} {f' t : ℝ} (h : HasDerivAt f f' (-t)) :
    HasDerivAt (fun u ↦ f (-u)) (-f') t := by
  have h1 := h.comp t (hasDerivAt_neg t); rwa [show f' * (-1) = -f' by ring] at h1

private lemma hasDerivAt_comp_add_const {f : ℝ → ℝ} {f' c t : ℝ} (h : HasDerivAt f f' (t + c)) :
    HasDerivAt (fun u ↦ f (u + c)) f' t := by
  have h1 := h.comp t ((hasDerivAt_id t).add_const c); rwa [mul_one] at h1

private lemma hasDerivAt_comp_sub_const {f : ℝ → ℝ} {f' c t : ℝ} (h : HasDerivAt f f' (t - c)) :
    HasDerivAt (fun u ↦ f (u - c)) f' t := by
  have h1 := h.comp t ((hasDerivAt_id t).sub_const c); rwa [mul_one] at h1

private lemma hasDerivAt_comp_const_sub {f : ℝ → ℝ} {f' c t : ℝ} (h : HasDerivAt f f' (c - t)) :
    HasDerivAt (fun u ↦ f (c - u)) (-f') t := by
  have h1 := h.comp t ((hasDerivAt_const t c).sub (hasDerivAt_id t))
  rwa [show f' * (0 - 1) = -f' by ring] at h1

private lemma hasDerivAt_fun_neg {f : ℝ → ℝ} {f' t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun u ↦ -f u) (-f') t := by
  have h1 := (hasDerivAt_neg (f t)).comp t h; rwa [show (-1 : ℝ) * f' = -f' by ring] at h1

private lemma hasDerivAt_neg_pot {Q U : ℝ → ℝ} (hU : ∀ x, HasDerivAt U (-2 * Q x) x) (x : ℝ) :
    HasDerivAt (fun u ↦ U (-u)) (-2 * (-Q (-x))) x := by
  have h := hasDerivAt_comp_neg (hU (-x))
  rwa [show -(-2 * Q (-x)) = -2 * (-Q (-x)) by ring] at h

private lemma odd_force_of_even_potential {Q U : ℝ → ℝ}
    (hU : ∀ x, HasDerivAt U (-2 * Q x) x) (hUeven : ∀ x, U (-x) = U x) (x : ℝ) : Q (-x) = -Q x := by
  have h1 := hasDerivAt_comp_neg (hU (-x))
  rw [show (fun u ↦ U (-u)) = U from funext hUeven] at h1; linarith [h1.unique (hU x)]

private lemma continuous_of_hasDerivAt_potential {Q U : ℝ → ℝ}
    (hU : ∀ x, HasDerivAt U (-2 * Q x) x) : Continuous U :=
  continuous_iff_continuousAt.mpr fun x ↦ (hU x).continuousAt

private lemma continuousOn_inv_sqrt {U : ℝ → ℝ} {E : ℝ} {s : Set ℝ}
    (hU : Continuous U) (hlt : ∀ x ∈ s, U x < E) :
    ContinuousOn (fun u ↦ (Real.sqrt (E - U u))⁻¹) s :=
  ContinuousOn.inv₀ (continuous_const.sub hU).sqrt.continuousOn fun u hu ↦
    ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr (hlt u hu)))

private lemma hasDerivAt_of_hasDerivAt_ne {f g : ℝ → ℝ} {c r : ℝ} (hr : 0 < r)
    (hcont : ContinuousOn f (Ioo (c - r) (c + r)))
    (hderiv : ∀ x ∈ Ioo (c - r) (c + r), x ≠ c → HasDerivAt f (g x) x)
    (htend : Tendsto g (𝓝[≠] c) (𝓝 (g c))) : HasDerivAt f (g c) c := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]; intro ε hε
  rcases Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
      ((Metric.tendsto_nhds.mp htend) ε hε)) with ⟨δ₁, hδ₁, hclose⟩
  refine eventually_nhdsWithin_iff.mpr
    (Metric.eventually_nhds_iff.mpr ⟨min r δ₁, lt_min hr hδ₁, fun x hx hne ↦ ?_⟩)
  have hne' : x ≠ c := hne
  have hdist : |x - c| < min r δ₁ := by simpa [Real.dist_eq] using hx
  have hxr := abs_lt.mp (lt_of_lt_of_le hdist (min_le_left _ _))
  have hxδ : |x - c| < δ₁ := lt_of_lt_of_le hdist (min_le_right _ _)
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · have hsub : Icc x c ⊆ Ioo (c - r) (c + r) :=
      fun u hu ↦ ⟨by linarith [hxr.1, hu.1], by linarith [hu.2]⟩
    rcases exists_hasDerivAt_eq_slope f g hlt (hcont.mono hsub)
      (fun u hu ↦ hderiv u (hsub (Ioo_subset_Icc_self hu)) (ne_of_lt hu.2)) with ⟨ξ, hξ, hξeq⟩
    rw [show slope f c x = g ξ by
      rw [slope_def_field, hξeq]
      field_simp [sub_ne_zero.mpr hne', sub_ne_zero.mpr hne'.symm]; ring]
    refine hclose ?_ (ne_of_lt hξ.2)
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hξ.2)]
    rw [abs_of_neg (sub_neg.mpr hlt)] at hxδ; linarith [hξ.1]
  · have hsub : Icc c x ⊆ Ioo (c - r) (c + r) :=
      fun u hu ↦ ⟨by linarith [hu.1], by linarith [hxr.2, hu.2]⟩
    rcases exists_hasDerivAt_eq_slope f g hgt (hcont.mono hsub)
      (fun u hu ↦ hderiv u (hsub (Ioo_subset_Icc_self hu)) (ne_of_gt hu.1)) with ⟨ξ, hξ, hξeq⟩
    rw [slope_def_field, ← hξeq]; refine hclose ?_ (ne_of_gt hξ.1)
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1)]
    rw [abs_of_pos (sub_pos.mpr hgt)] at hxδ; linarith [hξ.2]

/-- Conservation of the Hamiltonian energy `(v' t) ^ 2 + U (v t)` along any global solution of
the conservative Newton equation `v'' = Q (v)` with `U' = -2 * Q`. -/
theorem energy_const_of_newton {Q U v v' : ℝ → ℝ}
    (hU : ∀ x, HasDerivAt U (-2 * Q x) x)
    (hv : ∀ t, HasDerivAt v (v' t) t) (hv' : ∀ t, HasDerivAt v' (Q (v t)) t) (t₀ t : ℝ) :
    (v' t) ^ 2 + U (v t) = (v' t₀) ^ 2 + U (v t₀) := by
  have hzero : ∀ s : ℝ, HasDerivAt (fun u ↦ (v' u) ^ 2 + U (v u)) 0 s := fun s ↦ by
    have h1 : HasDerivAt (fun u ↦ (v' u) ^ 2) (2 * v' s * Q (v s)) s := by
      simpa using (hv' s).fun_pow 2
    have h3 := h1.add ((hU (v s)).comp s (hv s))
    rwa [show 2 * v' s * Q (v s) + -2 * Q (v s) * v' s = 0 by ring] at h3
  exact is_const_of_deriv_eq_zero (fun s ↦ (hzero s).differentiableAt)
    (fun s ↦ (hzero s).deriv) t t₀

private lemma eventually_pos_right_of_hasDerivAt_pos {f : ℝ → ℝ} {c d : ℝ}
    (hfc : f c = 0) (hd : HasDerivAt f d c) (hdpos : 0 < d) :
    ∃ δ > 0, ∀ t ∈ Ioc c (c + δ), 0 < f t := by
  have hev := (tendsto_order.mp (hasDerivAt_iff_tendsto_slope.mp hd)).1 (d / 2) (by linarith)
  rcases Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev) with ⟨δ, hδ, h⟩
  refine ⟨δ / 2, by linarith, fun t ht ↦ ?_⟩
  have hsl : d / 2 < (f t - f c) / (t - c) := by
    simpa [slope_def_field] using h (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]; linarith [ht.2]) (ne_of_gt ht.1)
  have hpos : 0 < (f t - f c) / (t - c) := lt_trans (by linarith) hsl
  rwa [hfc, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr ht.1)] at hpos

private lemma strictMono_inv_lower {f g : ℝ → ℝ} {S T : Set ℝ}
    (hS : StrictMonoOn f S) (hg_mem : ∀ t ∈ T, g t ∈ S)
    (hfg : ∀ t ∈ T, f (g t) = t) (hS_conv : Convex ℝ S) {t ε : ℝ} (ht : t ∈ T) (hε : 0 < ε) :
    ∃ δ > 0, ∀ t' ∈ T, t - δ < t' → g t - ε < g t' := by
  by_cases h : ∃ u ∈ S, u < g t
  · rcases h with ⟨u, huS, hux⟩; let x₁ := max u (g t - ε / 2)
    have hx₁S : x₁ ∈ S := by
      rcases le_total u (g t - ε / 2) with hle | hle
      · rw [show x₁ = g t - ε / 2 from max_eq_right hle]
        exact hS_conv.ordConnected.out huS (hg_mem t ht) ⟨hle, by linarith⟩
      · rwa [show x₁ = u from max_eq_left hle]
    refine ⟨t - f x₁, ?_, fun t' ht' h' ↦ ?_⟩
    · rw [← hfg t ht]
      exact sub_pos.mpr (hS hx₁S (hg_mem t ht) (max_lt hux (by linarith)))
    · have hlt := (hS.lt_iff_lt hx₁S (hg_mem t' ht')).mp (by rw [hfg t' ht']; linarith)
      linarith [le_max_right u (g t - ε / 2)]
  · exact ⟨1, zero_lt_one, fun t' ht' _ ↦ by
      by_contra hlt; exact h ⟨g t', hg_mem t' ht', by linarith⟩⟩

/-- Continuity of any right-inverse `g` of a strictly increasing function `f` on a convex real
interval `S`. -/
theorem strictMono_inv_continuousOn {f g : ℝ → ℝ} {S T : Set ℝ}
    (hS : StrictMonoOn f S) (hg_mem : ∀ t ∈ T, g t ∈ S)
    (hfg : ∀ t ∈ T, f (g t) = t) (hS_conv : Convex ℝ S) : ContinuousOn g T := by
  rw [Metric.continuousOn_iff]; intro t ht ε hε
  obtain ⟨δ₁, hδ₁, hlo⟩ := strictMono_inv_lower hS hg_mem hfg hS_conv ht hε
  let L : ℝ →ₗ[ℝ] ℝ := -LinearMap.id
  obtain ⟨δ₂, hδ₂, hhi⟩ := strictMono_inv_lower
    (f := fun x ↦ -f (-x)) (g := fun s ↦ -g (-s)) (S := L '' S) (T := L '' T)
    (fun _ ⟨a, ha, ha'⟩ _ ⟨b, hb, hb'⟩ h ↦ by
      subst ha' hb'; simp only [L, LinearMap.neg_apply, LinearMap.id_apply, neg_neg,
        neg_lt_neg_iff] at h ⊢; exact hS hb ha (by linarith))
    (fun _ ⟨s, hs, hs'⟩ ↦ ⟨g s, hg_mem s hs, by subst hs'; simp [L]⟩)
    (fun _ ⟨s, hs, hs'⟩ ↦ by subst hs'; simp [L, hfg s hs])
    (hS_conv.linear_image L) (t := -t) ⟨t, ht, by simp [L]⟩ hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t' ht' hd ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hd ⊢
  have h1 := hlo t' ht' (by linarith [min_le_left δ₁ δ₂])
  have h2 := hhi (-t') ⟨t', ht', by simp [L]⟩ (by linarith [min_le_right δ₁ δ₂])
  simp only [neg_neg] at h2; exact ⟨by linarith, by linarith⟩

/-! ### Section 2: Quadrature time and integrability -/

/-- The quadrature time integral from `a` to `x` at energy level `E` for potential `U`:
`∫ u in a..x, (Real.sqrt (E - U u))⁻¹`. -/
noncomputable def quadratureTime (U : ℝ → ℝ) (E a x : ℝ) : ℝ :=
  ∫ u in a..x, (Real.sqrt (E - U u))⁻¹

theorem quadratureTime_def (U : ℝ → ℝ) (E a x : ℝ) :
    quadratureTime U E a x = ∫ u in a..x, (Real.sqrt (E - U u))⁻¹ := rfl

@[simp] theorem quadratureTime_self (U : ℝ → ℝ) (E a : ℝ) : quadratureTime U E a a = 0 := by
  simp [quadratureTime]

theorem quadratureTime_swap (U : ℝ → ℝ) (E a b : ℝ) :
    quadratureTime U E a b = -quadratureTime U E b a := by
  simpa [quadratureTime] using
    intervalIntegral.integral_symm (f := fun u ↦ (Real.sqrt (E - U u))⁻¹) (μ := volume) b a

theorem quadratureTime_add {U : ℝ → ℝ} {E a b c : ℝ}
    (hab : IntervalIntegrable (fun u ↦ (Real.sqrt (E - U u))⁻¹) volume a b)
    (hbc : IntervalIntegrable (fun u ↦ (Real.sqrt (E - U u))⁻¹) volume b c) :
    quadratureTime U E a b + quadratureTime U E b c = quadratureTime U E a c :=
  intervalIntegral.integral_add_adjacent_intervals hab hbc

theorem quadratureTime_comp_neg (U : ℝ → ℝ) (E a b : ℝ) :
    quadratureTime (fun u ↦ U (-u)) E (-b) (-a) = quadratureTime U E a b := by
  simpa [quadratureTime] using intervalIntegral.integral_comp_neg
    (f := fun u ↦ (Real.sqrt (E - U u))⁻¹) (a := -b) (b := -a)

theorem quadratureTime_even_neg {U : ℝ → ℝ} (hUeven : ∀ x, U (-x) = U x) (E x : ℝ) :
    quadratureTime U E 0 (-x) = -quadratureTime U E 0 x := by
  have h := quadratureTime_comp_neg U E 0 x; simp only [hUeven, neg_zero] at h
  rw [quadratureTime_swap U E 0 (-x), h]

theorem quadratureTime_even_symm {U : ℝ → ℝ} {E b : ℝ} (hUeven : ∀ x, U (-x) = U x)
    (hint : IntervalIntegrable (fun u ↦ (Real.sqrt (E - U u))⁻¹) volume 0 b) :
    quadratureTime U E (-b) b = 2 * quadratureTime U E 0 b := by
  have hint' : IntervalIntegrable (fun u ↦ (Real.sqrt (E - U u))⁻¹) volume (-b) 0 := by
    simpa [hUeven] using (hint.comp_sub_left 0).symm
  rw [← quadratureTime_add hint' hint, quadratureTime_swap U E (-b) 0,
    quadratureTime_even_neg hUeven E b]; ring

/-- Integrability of `(Real.sqrt (E - U u))⁻¹` up to a simple right turning point `b`
where `U b = E` and `U' b = -2 * Q b > 0` (equivalently `Q b < 0`). -/
theorem intervalIntegrable_inv_sqrt_right_turning {Q U : ℝ → ℝ} {E a b : ℝ}
    (hab : a < b) (hU : ∀ x, HasDerivAt U (-2 * Q x) x)
    (hlt : ∀ x ∈ Ico a b, U x < E) (hb : U b = E) (hQb : Q b < 0) :
    IntervalIntegrable (fun u ↦ (Real.sqrt (E - U u))⁻¹) volume a b := by
  have hUcont := continuous_of_hasDerivAt_potential hU
  have hev := (tendsto_order.mp (hasDerivAt_iff_tendsto_slope.mp (hU b))).1 (-Q b) (by linarith)
  rcases Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev) with ⟨δ, hδ, hclose⟩
  let a₀ := max a (b - δ / 2); have ha₀b : a₀ < b := max_lt hab (by linarith)
  have hint1 : IntervalIntegrable (fun u ↦ (Real.sqrt (E - U u))⁻¹) volume a a₀ :=
    (continuousOn_inv_sqrt (s := Icc a a₀) hUcont
      fun x hx ↦ hlt x ⟨hx.1, lt_of_le_of_lt hx.2 ha₀b⟩).intervalIntegrable_of_Icc
        (le_max_left _ _)
  have hdom : IntervalIntegrable (fun u ↦ (Real.sqrt (-Q b))⁻¹ * (b - u) ^ (-(1 / 2 : ℝ)))
      volume a₀ b := by
    have hrpow : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) volume (b - b) (b - a₀) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    exact (show IntervalIntegrable (fun u : ℝ ↦ (b - u) ^ (-(1 / 2 : ℝ))) volume a₀ b from by
      simpa using (hrpow.comp_sub_left b).symm).const_mul _
  refine hint1.trans ?_
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt ha₀b)] at hdom ⊢
  refine hdom.mono' (continuous_const.sub hUcont).sqrt.measurable.inv.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    (by rw [ae_iff]; simp : ∀ᵐ u ∂(volume.restrict (Ioc a₀ b)), u ≠ b)] with u hu hne
  have hub : u < b := lt_of_le_of_ne hu.2 hne; have hbu : 0 < b - u := sub_pos.mpr hub
  have hbd : dist u b < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hub)]; linarith [le_max_right a (b - δ / 2), hu.1]
  have hsl : -Q b < (U u - U b) / (u - b) := by simpa [slope_def_field] using hclose hbd hne
  have hdiff : (-Q b) * (b - u) < E - U u := by
    have hmul := mul_lt_mul_of_pos_right hsl hbu
    rwa [show (U u - U b) / (u - b) * (b - u) = U b - U u by
      rw [show u - b = -(b - u) by ring]; field_simp [ne_of_gt hbu]; ring, hb] at hmul
  have hsq : Real.sqrt (-Q b) * Real.sqrt (b - u) ≤ Real.sqrt (E - U u) := by
    rw [← Real.sqrt_mul (by linarith)]; exact Real.sqrt_le_sqrt (le_of_lt hdiff)
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  calc (Real.sqrt (E - U u))⁻¹ ≤ (Real.sqrt (-Q b) * Real.sqrt (b - u))⁻¹ :=
        inv_anti₀ (mul_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr hbu)) hsq
    _ = (Real.sqrt (-Q b))⁻¹ * (Real.sqrt (b - u))⁻¹ := (mul_inv_rev _ _).trans (mul_comm _ _)
    _ = (Real.sqrt (-Q b))⁻¹ * (b - u) ^ (-(1 / 2 : ℝ)) := by
        congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (le_of_lt hbu)]

/-- Integrability of `(Real.sqrt (E - U u))⁻¹` between two simple turning points `y < z`
with `U y = U z = E`, `Q y > 0`, and `Q z < 0`. -/
theorem intervalIntegrable_inv_sqrt_two_turning {Q U : ℝ → ℝ} {E y z : ℝ}
    (hyz : y < z) (hU : ∀ x, HasDerivAt U (-2 * Q x) x)
    (hlt : ∀ x ∈ Ioo y z, U x < E) (hy : U y = E) (hz : U z = E)
    (hQy : 0 < Q y) (hQz : Q z < 0) :
    IntervalIntegrable (fun u ↦ (Real.sqrt (E - U u))⁻¹) volume y z := by
  have hright := intervalIntegrable_inv_sqrt_right_turning (by linarith : (y + z) / 2 < z) hU
    (fun x hx ↦ hlt x ⟨by linarith [hx.1], hx.2⟩) hz hQz
  have hleft_neg := intervalIntegrable_inv_sqrt_right_turning
    (Q := fun x ↦ -Q (-x)) (U := fun x ↦ U (-x)) (a := -((y + z) / 2)) (b := -y) (by linarith)
    (hasDerivAt_neg_pot hU) (fun x hx ↦ hlt (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    (by simpa using hy) (by simpa using hQy)
  exact (show IntervalIntegrable (fun u ↦ (Real.sqrt (E - U u))⁻¹) volume y ((y + z) / 2) from by
    simpa [neg_neg] using (hleft_neg.comp_sub_left 0).symm).trans hright

theorem continuousOn_quadratureTime {U : ℝ → ℝ} {E a b : ℝ} (hab : a ≤ b)
    (hint : IntervalIntegrable (fun u ↦ (Real.sqrt (E - U u))⁻¹) volume a b) :
    ContinuousOn (quadratureTime U E a) (Icc a b) := by
  have h := intervalIntegral.continuousOn_primitive_interval (show IntegrableOn
    (fun u ↦ (Real.sqrt (E - U u))⁻¹) (uIcc a b) volume from by
      rw [uIcc_of_le hab]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hint)
  rwa [uIcc_of_le hab] at h

theorem hasDerivAt_quadratureTime {U : ℝ → ℝ} {E a b x : ℝ} (hab : a ≤ b) (hUcont : Continuous U)
    (hint : IntervalIntegrable (fun u ↦ (Real.sqrt (E - U u))⁻¹) volume a b)
    (hx : x ∈ Ioo a b) (hlt : U x < E) :
    HasDerivAt (quadratureTime U E a) (Real.sqrt (E - U x))⁻¹ x :=
  intervalIntegral.integral_hasDerivAt_right
    (hint.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self hx)))
    ((continuous_const.sub hUcont).sqrt.measurable.inv.stronglyMeasurable
      |>.stronglyMeasurableAtFilter)
    (((continuous_const.sub hUcont).sqrt.continuousAt).inv₀
      (ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr hlt))))

theorem strictMonoOn_quadratureTime {U : ℝ → ℝ} {E a b : ℝ} (hab : a ≤ b) (hUcont : Continuous U)
    (hint : IntervalIntegrable (fun u ↦ (Real.sqrt (E - U u))⁻¹) volume a b)
    (hlt : ∀ x ∈ Ioo a b, U x < E) : StrictMonoOn (quadratureTime U E a) (Icc a b) :=
  strictMonoOn_of_deriv_pos (convex_Icc a b) (continuousOn_quadratureTime hab hint) fun x hx ↦ by
    rw [interior_Icc] at hx; rw [(hasDerivAt_quadratureTime hab hUcont hint hx (hlt x hx)).deriv]
    exact inv_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr (hlt x hx)))

theorem quadratureTime_pos {U : ℝ → ℝ} {E a b : ℝ} (hab : a < b) (hUcont : Continuous U)
    (hint : IntervalIntegrable (fun u ↦ (Real.sqrt (E - U u))⁻¹) volume a b)
    (hlt : ∀ x ∈ Ioo a b, U x < E) : 0 < quadratureTime U E a b := by
  simpa using strictMonoOn_quadratureTime (le_of_lt hab) hUcont hint hlt
    ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hab, le_rfl⟩ hab

/-- Along any trajectory `(v, v')` conserving `(v') ^ 2 + U (v) = E` with strictly positive velocity
on `Ioo t₀ u`, the quadrature time advances linearly: `quadratureTime U E a (v u) =
quadratureTime U E a (v t₀) + (u - t₀)`. -/
theorem quadratureTime_eq_add_of_pos_vel {U v v' : ℝ → ℝ} {E a R₁ R₂ t₀ u : ℝ}
    (hR : R₁ ≤ R₂) (ha : a ∈ Icc R₁ R₂) (hUcont : Continuous U)
    (hint : IntervalIntegrable (fun x ↦ (Real.sqrt (E - U x))⁻¹) volume R₁ R₂)
    (hv : ∀ s, HasDerivAt v (v' s) s) (hE : ∀ s, (v' s) ^ 2 + U (v s) = E)
    (ht₀u : t₀ ≤ u) (hmem : ∀ s ∈ Icc t₀ u, v s ∈ Icc R₁ R₂)
    (hIoo : ∀ s ∈ Ioo t₀ u, v s ∈ Ioo R₁ R₂ ∧ U (v s) < E ∧ 0 < v' s) :
    quadratureTime U E a (v u) = quadratureTime U E a (v t₀) + (u - t₀) := by
  have hv_cont : Continuous v := continuous_iff_continuousAt.mpr fun s ↦ (hv s).continuousAt
  have hhint_a := hint.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hR]; exact ha))
  have hshift : ∀ x ∈ Icc R₁ R₂,
      quadratureTime U E a x = quadratureTime U E R₁ x - quadratureTime U E R₁ a := fun x hx ↦ by
    have h2 : IntervalIntegrable (fun y ↦ (Real.sqrt (E - U y))⁻¹) volume a x :=
      hint.mono_set (by rw [uIcc_of_le hR]; exact uIcc_subset_Icc ha hx)
    linarith [quadratureTime_add hhint_a h2]
  let g : ℝ → ℝ := fun s ↦ quadratureTime U E R₁ (v s) - (s - t₀)
  have hg_cont : ContinuousOn g (Icc t₀ u) :=
    ((continuousOn_quadratureTime hR hint).comp hv_cont.continuousOn hmem).sub
      (continuousOn_id.sub continuousOn_const)
  have hg_deriv : ∀ s ∈ Ioo t₀ u, HasDerivAt g 0 s := fun s hs ↦ by
    obtain ⟨hvs, hUvs, hv's⟩ := hIoo s hs
    have hsq : v' s = Real.sqrt (E - U (v s)) := by
      rw [show E - U (v s) = (v' s) ^ 2 by linarith [hE s], Real.sqrt_sq (le_of_lt hv's)]
    have hd := ((hasDerivAt_quadratureTime hR hUcont hint hvs hUvs).comp s (hv s)).sub
      ((hasDerivAt_id s).sub_const t₀)
    rwa [show (Real.sqrt (E - U (v s)))⁻¹ * v' s - 1 = 0 by
      rw [hsq, inv_mul_cancel₀ (by rw [← hsq]; exact ne_of_gt hv's), sub_self]] at hd
  rw [hshift (v u) (hmem u ⟨ht₀u, le_rfl⟩), hshift (v t₀) (hmem t₀ ⟨le_rfl, ht₀u⟩)]
  rcases eq_or_lt_of_le ht₀u with rfl | hgt
  · ring
  · rcases exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hgt hg_cont hg_deriv with ⟨_, _, hξ⟩
    have hsub : g u - g t₀ = 0 := by
      simpa using (div_eq_iff (sub_ne_zero.mpr (ne_of_gt hgt))).mp hξ.symm
    dsimp [g] at hsub; linarith

/-! ### Section 3: Finite-interval quadrature inverse -/

/-- Inverse of `x ↦ quadratureTime U E a x` on `Icc a b`, defined canonically via `sSup`. -/
noncomputable def quadratureInv (U : ℝ → ℝ) (E a b t : ℝ) : ℝ :=
  sSup {x ∈ Icc a b | quadratureTime U E a x ≤ t}

theorem quadratureInv_def (U : ℝ → ℝ) (E a b t : ℝ) :
    quadratureInv U E a b t = sSup {x ∈ Icc a b | quadratureTime U E a x ≤ t} := rfl

section QuadratureInv
variable {U : ℝ → ℝ} {E a b : ℝ} (hab : a ≤ b) (hUcont : Continuous U)
  (hint : IntervalIntegrable (fun u ↦ (Real.sqrt (E - U u))⁻¹) volume a b)
  (hlt : ∀ x ∈ Ioo a b, U x < E)
include hab hUcont hint hlt

theorem quadratureInv_quadratureTime {x : ℝ} (hx : x ∈ Icc a b) :
    quadratureInv U E a b (quadratureTime U E a x) = x :=
  IsGreatest.csSup_eq ⟨⟨hx, le_rfl⟩, fun _ hu ↦ by
    by_contra hlt'; push Not at hlt'
    exact not_le_of_gt (strictMonoOn_quadratureTime hab hUcont hint hlt hx hu.1 hlt') hu.2⟩

theorem quadratureInv_zero : quadratureInv U E a b 0 = a := by
  simpa using quadratureInv_quadratureTime hab hUcont hint hlt ⟨le_rfl, hab⟩

theorem quadratureInv_end : quadratureInv U E a b (quadratureTime U E a b) = b :=
  quadratureInv_quadratureTime hab hUcont hint hlt ⟨hab, le_rfl⟩

theorem quadratureTime_quadratureInv {t : ℝ} (ht : t ∈ Icc 0 (quadratureTime U E a b)) :
    quadratureTime U E a (quadratureInv U E a b t) = t := by
  have himg := intermediate_value_Icc hab (continuousOn_quadratureTime hab hint)
  rw [quadratureTime_self] at himg
  rcases himg ht with ⟨x, hx, rfl⟩; rw [quadratureInv_quadratureTime hab hUcont hint hlt hx]

theorem quadratureInv_mem_Icc {t : ℝ} (ht : t ∈ Icc 0 (quadratureTime U E a b)) :
    quadratureInv U E a b t ∈ Icc a b := by
  have himg := intermediate_value_Icc hab (continuousOn_quadratureTime hab hint)
  rw [quadratureTime_self] at himg
  rcases himg ht with ⟨x, hx, rfl⟩; rwa [quadratureInv_quadratureTime hab hUcont hint hlt hx]

theorem strictMonoOn_quadratureInv :
    StrictMonoOn (quadratureInv U E a b) (Icc 0 (quadratureTime U E a b)) := fun _ ht₁ _ ht₂ ht ↦ by
  refine ((strictMonoOn_quadratureTime hab hUcont hint hlt).lt_iff_lt
    (quadratureInv_mem_Icc hab hUcont hint hlt ht₁)
    (quadratureInv_mem_Icc hab hUcont hint hlt ht₂)).mp ?_
  rwa [quadratureTime_quadratureInv hab hUcont hint hlt ht₁,
    quadratureTime_quadratureInv hab hUcont hint hlt ht₂]

theorem quadratureInv_mem_Ioo {t : ℝ} (ht : t ∈ Ioo 0 (quadratureTime U E a b)) :
    quadratureInv U E a b t ∈ Ioo a b := by
  have hsm := strictMonoOn_quadratureInv hab hUcont hint hlt
  exact ⟨lt_of_eq_of_lt (quadratureInv_zero hab hUcont hint hlt).symm
      (hsm ⟨le_rfl, le_of_lt (ht.1.trans ht.2)⟩ (Ioo_subset_Icc_self ht) ht.1),
    lt_of_lt_of_eq (hsm (Ioo_subset_Icc_self ht) ⟨le_of_lt (ht.1.trans ht.2), le_rfl⟩ ht.2)
      (quadratureInv_end hab hUcont hint hlt)⟩

theorem continuousOn_quadratureInv :
    ContinuousOn (quadratureInv U E a b) (Icc 0 (quadratureTime U E a b)) :=
  strictMono_inv_continuousOn (strictMonoOn_quadratureTime hab hUcont hint hlt)
    (fun _ ht ↦ quadratureInv_mem_Icc hab hUcont hint hlt ht)
    (fun _ ht ↦ quadratureTime_quadratureInv hab hUcont hint hlt ht) (convex_Icc a b)

end QuadratureInv

/-- Local second-order ODE verification for a continuous local right-inverse `ψ` of a quadrature
map `τ` satisfying `τ'(ψ t) = (Real.sqrt (E - U (ψ t)))⁻¹`. -/
theorem hasDerivAt_inv_and_sqrt_of_local {Q U τ ψ : ℝ → ℝ} {E t : ℝ}
    (hU : ∀ x, HasDerivAt U (-2 * Q x) x) (hψ_cont : ContinuousAt ψ t) (hlt : U (ψ t) < E)
    (hτ_deriv : HasDerivAt τ (Real.sqrt (E - U (ψ t)))⁻¹ (ψ t))
    (hleft : ∀ᶠ s in 𝓝 t, τ (ψ s) = s) :
    HasDerivAt ψ (Real.sqrt (E - U (ψ t))) t ∧
      HasDerivAt (fun s ↦ Real.sqrt (E - U (ψ s))) (Q (ψ t)) t := by
  have hEpos : 0 < E - U (ψ t) := sub_pos.mpr hlt
  have hsqpos : 0 < Real.sqrt (E - U (ψ t)) := Real.sqrt_pos.mpr hEpos
  have hψ : HasDerivAt ψ (Real.sqrt (E - U (ψ t))) t := by
    simpa [inv_inv] using
      hτ_deriv.of_local_left_inverse hψ_cont (inv_ne_zero (ne_of_gt hsqpos)) hleft
  have hsub : HasDerivAt (fun s ↦ E - U (ψ s)) (2 * Q (ψ t) * Real.sqrt (E - U (ψ t))) t := by
    have h := (hasDerivAt_const t E).sub ((hU (ψ t)).comp t hψ)
    rwa [show 0 - (-2 * Q (ψ t)) * Real.sqrt (E - U (ψ t)) =
      2 * Q (ψ t) * Real.sqrt (E - U (ψ t)) by ring] at h
  refine ⟨hψ, ?_⟩
  have hsqrt := (Real.hasDerivAt_sqrt (ne_of_gt hEpos)).comp t hsub
  rwa [show 1 / (2 * Real.sqrt (E - U (ψ t))) *
    (2 * Q (ψ t) * Real.sqrt (E - U (ψ t))) = Q (ψ t) by field_simp [ne_of_gt hsqpos]] at hsqrt

/-- Derivative and second-order ODE identity for `quadratureInv U E a b` on the interior
`Ioo 0 (quadratureTime U E a b)`. -/
theorem hasDerivAt_quadratureInv {Q U : ℝ → ℝ} {E a b : ℝ} (hab : a ≤ b)
    (hU : ∀ x, HasDerivAt U (-2 * Q x) x)
    (hint : IntervalIntegrable (fun u ↦ (Real.sqrt (E - U u))⁻¹) volume a b)
    (hlt : ∀ x ∈ Ioo a b, U x < E) {t : ℝ} (ht : t ∈ Ioo 0 (quadratureTime U E a b)) :
    HasDerivAt (quadratureInv U E a b) (Real.sqrt (E - U (quadratureInv U E a b t))) t ∧
      HasDerivAt (fun s ↦ Real.sqrt (E - U (quadratureInv U E a b s)))
        (Q (quadratureInv U E a b t)) t := by
  have hUcont := continuous_of_hasDerivAt_potential hU
  have hmem := quadratureInv_mem_Ioo hab hUcont hint hlt ht
  exact hasDerivAt_inv_and_sqrt_of_local hU
    ((continuousOn_quadratureInv hab hUcont hint hlt).continuousAt (Icc_mem_nhds ht.1 ht.2))
    (hlt _ hmem) (hasDerivAt_quadratureTime hab hUcont hint hmem (hlt _ hmem))
    (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun _ hs ↦
      quadratureTime_quadratureInv hab hUcont hint hlt hs)

/-! ### Section 4: Periodic folding and asymmetric periodic orbits -/

private noncomputable def foldIdx (T t : ℝ) : ℤ := ⌊t / (2 * T)⌋

private noncomputable def foldRem (T t : ℝ) : ℝ := t - (2 * T) * (foldIdx T t : ℝ)

private noncomputable def foldArg (T t : ℝ) : ℝ := T - |foldRem T t - T|

private lemma foldRem_eq_fract {T : ℝ} (hT : 0 < T) (t : ℝ) :
    foldRem T t = (2 * T) * Int.fract (t / (2 * T)) := by
  rw [Int.fract, foldRem, foldIdx, mul_sub, mul_div_cancel₀ _ (by linarith)]

private lemma foldRem_mem_Ico {T : ℝ} (hT : 0 < T) (t : ℝ) : foldRem T t ∈ Ico 0 (2 * T) := by
  rw [foldRem_eq_fract hT]
  exact ⟨mul_nonneg (by linarith) (Int.fract_nonneg _),
    by nlinarith [Int.fract_lt_one (t / (2 * T))]⟩

private lemma foldArg_mem_Icc {T : ℝ} (hT : 0 < T) (t : ℝ) : foldArg T t ∈ Icc 0 T := by
  obtain ⟨h0, h2⟩ := foldRem_mem_Ico hT t; dsimp [foldArg]
  have : |foldRem T t - T| ≤ T := abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨by linarith, by linarith [abs_nonneg (foldRem T t - T)]⟩

private lemma foldRem_eq_self {T t : ℝ} (hT : 0 < T) (h0 : 0 ≤ t) (h2 : t < 2 * T) :
    foldRem T t = t := by
  rw [foldRem_eq_fract hT, Int.fract_eq_self.mpr ⟨div_nonneg h0 (by linarith),
    (div_lt_one (by linarith)).mpr h2⟩, mul_div_cancel₀ _ (by linarith)]

private lemma foldArg_eq_self {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T) : foldArg T t = t := by
  dsimp [foldArg]
  rw [foldRem_eq_self hT ht.1 (by linarith [ht.2]), abs_of_nonpos (by linarith [ht.2])]; ring

private lemma foldRem_add_period {T : ℝ} (hT : 0 < T) (t : ℝ) :
    foldRem T (t + 2 * T) = foldRem T t := by
  rw [foldRem_eq_fract hT, foldRem_eq_fract hT,
    show (t + 2 * T) / (2 * T) = t / (2 * T) + 1 by field_simp [show 2 * T ≠ 0 by linarith],
    Int.fract_add_one]

private lemma foldArg_add_period {T : ℝ} (hT : 0 < T) (t : ℝ) :
    foldArg T (t + 2 * T) = foldArg T t := by dsimp [foldArg]; rw [foldRem_add_period hT t]

private lemma foldArg_eq_sub {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc T (2 * T)) :
    foldArg T t = 2 * T - t := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [show (2 * T) = 0 + 2 * T by ring, foldArg_add_period hT,
      foldArg_eq_self hT ⟨le_rfl, le_of_lt hT⟩]; ring
  · dsimp [foldArg]
    rw [foldRem_eq_self hT (by linarith [ht.1]) hlt, abs_of_nonneg (by linarith [ht.1])]; ring

private lemma foldRem_neg_of_eq_zero {T t : ℝ} (hT : 0 < T) (hr : foldRem T t = 0) :
    foldRem T (-t) = 0 := by
  rw [foldRem_eq_fract hT] at hr ⊢
  rw [neg_div, Int.fract_neg_eq_zero.mpr ((mul_eq_zero.mp hr).resolve_left (by linarith)), mul_zero]

private lemma foldRem_neg_of_pos {T t : ℝ} (hT : 0 < T) (hr : 0 < foldRem T t) :
    foldRem T (-t) = 2 * T - foldRem T t := by
  rw [foldRem_eq_fract hT] at hr
  have hf : Int.fract (t / (2 * T)) ≠ 0 := fun h ↦ by rw [h, mul_zero] at hr; exact lt_irrefl 0 hr
  rw [foldRem_eq_fract hT, foldRem_eq_fract hT, neg_div, Int.fract_neg hf]; ring

private lemma foldArg_neg {T : ℝ} (hT : 0 < T) (t : ℝ) : foldArg T (-t) = foldArg T t := by
  rcases eq_or_lt_of_le (foldRem_mem_Ico hT t).1 with hr0 | hrpos
  · dsimp [foldArg]; rw [foldRem_neg_of_eq_zero hT hr0.symm, ← hr0]
  · dsimp [foldArg]; rw [foldRem_neg_of_pos hT hrpos,
      show 2 * T - foldRem T t - T = -(foldRem T t - T) by ring, abs_neg]

private lemma foldArg_eq_neg {T t : ℝ} (hT : 0 < T) (ht : t ∈ Ico (-T) 0) : foldArg T t = -t := by
  rw [← foldArg_neg hT, foldArg_eq_self hT ⟨by linarith [ht.2], by linarith [ht.1]⟩]

private lemma foldArg_add_half {T : ℝ} (hT : 0 < T) (t : ℝ) :
    foldArg T (t + T) = T - foldArg T t := by
  have hr := foldRem_mem_Ico hT t; let r := foldRem T t
  have hsh : foldRem T (t + T) = foldRem T (r + T) := by
    rw [foldRem_eq_fract hT, foldRem_eq_fract hT]; congr 1
    rw [show (t + T) / (2 * T) = (r + T) / (2 * T) + (foldIdx T t : ℝ) by
      dsimp [r, foldRem]; field_simp [show 2 * T ≠ 0 by linarith]; ring, Int.fract_add_intCast]
  dsimp [foldArg]; rw [hsh]
  rcases lt_or_ge r T with hlt | hge
  · rw [foldRem_eq_self hT (by linarith [hr.1]) (by linarith), show r + T - T = r by ring,
      abs_of_nonneg hr.1, abs_of_nonpos (by linarith)]; ring
  · rw [show r + T = (r - T) + 2 * T by ring, foldRem_add_period hT,
      foldRem_eq_self hT (by linarith) (by linarith [hr.2]),
      abs_of_nonpos (by linarith [hr.2]), abs_of_nonneg (by linarith)]; ring

private lemma foldArg_eq_zero_iff {T : ℝ} (hT : 0 < T) (t : ℝ) :
    foldArg T t = 0 ↔ ∃ n : ℤ, t = n * (2 * T) := by
  have h0 : foldArg T t = 0 ↔ foldRem T t = 0 := by
    refine ⟨fun h ↦ ?_,
      fun h ↦ by dsimp [foldArg]; rw [h, zero_sub, abs_neg, abs_of_pos hT, sub_self]⟩
    rcases eq_or_eq_neg_of_abs_eq (show |foldRem T t - T| = T by dsimp [foldArg] at h; linarith)
      with h1 | h2
    · linarith [(foldRem_mem_Ico hT t).2]
    · linarith
  rw [h0, foldRem_eq_fract hT, mul_eq_zero, or_iff_right (by linarith : (2 * T) ≠ 0),
    Int.fract_eq_zero_iff]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, (div_eq_iff (by linarith)).mp hn.symm⟩,
    fun ⟨n, hn⟩ ↦ ⟨n, by rw [hn, mul_div_cancel_right₀ _ (by linarith)]⟩⟩

private lemma foldArg_eq_T_iff {T : ℝ} (hT : 0 < T) (t : ℝ) :
    foldArg T t = T ↔ ∃ n : ℤ, t = (2 * n + 1) * T := by
  have h := foldArg_eq_zero_iff hT (t + T); rw [foldArg_add_half hT] at h
  rw [show (foldArg T t = T) ↔ (T - foldArg T t = 0) from
    ⟨fun a ↦ by linarith, fun a ↦ by linarith⟩, h]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨n - 1, by push_cast; linarith⟩,
    fun ⟨n, hn⟩ ↦ ⟨n + 1, by push_cast; linarith⟩⟩

/-- The canonical `2 * T`-periodic even solution of `w'' = Q (w)` oscillating between
`y < z`, where `T = quadratureTime U E y z`. Satisfies `w 0 = y` and `w T = z`. -/
noncomputable def asymmPeriodicSol (U : ℝ → ℝ) (E y z t : ℝ) : ℝ :=
  let T := quadratureTime U E y z; let r := t - (2 * T) * (⌊t / (2 * T)⌋ : ℝ)
  quadratureInv U E y z (T - |r - T|)

/-- The explicit velocity `w'` of `asymmPeriodicSol U E y z`. -/
noncomputable def asymmPeriodicSolDeriv (U : ℝ → ℝ) (E y z t : ℝ) : ℝ :=
  let T := quadratureTime U E y z; let r := t - (2 * T) * (⌊t / (2 * T)⌋ : ℝ)
  let g := Real.sqrt (E - U (quadratureInv U E y z (T - |r - T|)))
  if r ≤ T then g else -g

theorem asymmPeriodicSol_def (U : ℝ → ℝ) (E y z t : ℝ) :
    asymmPeriodicSol U E y z t = quadratureInv U E y z (quadratureTime U E y z -
      |(t - (2 * quadratureTime U E y z) * (⌊t / (2 * quadratureTime U E y z)⌋ : ℝ)) -
        quadratureTime U E y z|) := rfl

theorem asymmPeriodicSolDeriv_def (U : ℝ → ℝ) (E y z t : ℝ) :
    asymmPeriodicSolDeriv U E y z t =
      let T := quadratureTime U E y z; let r := t - (2 * T) * (⌊t / (2 * T)⌋ : ℝ)
      let g := Real.sqrt (E - U (quadratureInv U E y z (T - |r - T|)))
      if r ≤ T then g else -g := rfl

private lemma asymmSol_fold (U : ℝ → ℝ) (E y z t : ℝ) :
    asymmPeriodicSol U E y z t = quadratureInv U E y z (foldArg (quadratureTime U E y z) t) := rfl

private lemma asymmDeriv_fold (U : ℝ → ℝ) (E y z t : ℝ) :
    asymmPeriodicSolDeriv U E y z t =
      if foldRem (quadratureTime U E y z) t ≤ quadratureTime U E y z then
        Real.sqrt (E - U (quadratureInv U E y z (foldArg (quadratureTime U E y z) t)))
      else -Real.sqrt (E - U (quadratureInv U E y z (foldArg (quadratureTime U E y z) t))) := rfl

theorem asymmPeriodicSol_periodic {U : ℝ → ℝ} {E y z : ℝ} (hT : 0 < quadratureTime U E y z) :
    Function.Periodic (asymmPeriodicSol U E y z) (2 * quadratureTime U E y z) := fun t ↦ by
  simp only [asymmSol_fold, foldArg_add_period hT]

theorem asymmPeriodicSolDeriv_periodic {U : ℝ → ℝ} {E y z : ℝ} (hT : 0 < quadratureTime U E y z) :
    Function.Periodic (asymmPeriodicSolDeriv U E y z) (2 * quadratureTime U E y z) := fun t ↦ by
  simp only [asymmDeriv_fold, foldRem_add_period hT, foldArg_add_period hT]

theorem asymmPeriodicSol_neg {U : ℝ → ℝ} {E y z : ℝ} (hT : 0 < quadratureTime U E y z) (t : ℝ) :
    asymmPeriodicSol U E y z (-t) = asymmPeriodicSol U E y z t := by
  simp only [asymmSol_fold, foldArg_neg hT]

theorem asymmPeriodicSol_eq_inv_of_mem_Icc {U : ℝ → ℝ} {E y z : ℝ}
    (hT : 0 < quadratureTime U E y z) {t : ℝ} (ht : t ∈ Icc 0 (quadratureTime U E y z)) :
    asymmPeriodicSol U E y z t = quadratureInv U E y z t := by
  simp only [asymmSol_fold, foldArg_eq_self hT ht]

theorem asymmPeriodicSol_eq_inv_of_mem_Icc_right {U : ℝ → ℝ} {E y z : ℝ}
    (hT : 0 < quadratureTime U E y z) {t : ℝ}
    (ht : t ∈ Icc (quadratureTime U E y z) (2 * quadratureTime U E y z)) :
    asymmPeriodicSol U E y z t = quadratureInv U E y z (2 * quadratureTime U E y z - t) := by
  simp only [asymmSol_fold, foldArg_eq_sub hT ht]

section AsymmBasic
variable {U : ℝ → ℝ} {E y z : ℝ} (hyz : y < z) (hUcont : Continuous U)
  (hint : IntervalIntegrable (fun u ↦ (Real.sqrt (E - U u))⁻¹) volume y z)
  (hlt : ∀ x ∈ Ioo y z, U x < E)
include hyz hUcont hint hlt

theorem asymmPeriodicSol_zero : asymmPeriodicSol U E y z 0 = y := by
  have hT := quadratureTime_pos hyz hUcont hint hlt
  rw [asymmPeriodicSol_eq_inv_of_mem_Icc hT ⟨le_rfl, le_of_lt hT⟩,
    quadratureInv_zero (le_of_lt hyz) hUcont hint hlt]

theorem asymmPeriodicSol_half : asymmPeriodicSol U E y z (quadratureTime U E y z) = z := by
  have hT := quadratureTime_pos hyz hUcont hint hlt
  rw [asymmPeriodicSol_eq_inv_of_mem_Icc hT ⟨le_of_lt hT, le_rfl⟩,
    quadratureInv_end (le_of_lt hyz) hUcont hint hlt]

theorem asymmPeriodicSol_mem_Icc (t : ℝ) : asymmPeriodicSol U E y z t ∈ Icc y z :=
  quadratureInv_mem_Icc (le_of_lt hyz) hUcont hint hlt
    (foldArg_mem_Icc (quadratureTime_pos hyz hUcont hint hlt) t)

theorem asymmPeriodicSolDeriv_pos_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo 0 (quadratureTime U E y z)) :
    0 < asymmPeriodicSolDeriv U E y z t := by
  have hT := quadratureTime_pos hyz hUcont hint hlt
  rw [asymmDeriv_fold, foldRem_eq_self hT (le_of_lt ht.1) (by linarith [ht.2]),
    foldArg_eq_self hT (Ioo_subset_Icc_self ht)]
  split_ifs <;> [exact Real.sqrt_pos.mpr (sub_pos.mpr
    (hlt _ (quadratureInv_mem_Ioo (le_of_lt hyz) hUcont hint hlt ht))); linarith [ht.2]]

theorem asymmPeriodicSolDeriv_neg_of_mem_Ioo
    {t : ℝ} (ht : t ∈ Ioo (quadratureTime U E y z) (2 * quadratureTime U E y z)) :
    asymmPeriodicSolDeriv U E y z t < 0 := by
  have hT := quadratureTime_pos hyz hUcont hint hlt
  rw [asymmDeriv_fold, foldRem_eq_self hT (by linarith [ht.1]) ht.2,
    foldArg_eq_sub hT (Ioo_subset_Icc_self ht)]
  split_ifs
  · linarith [ht.1]
  · exact neg_neg_of_pos (Real.sqrt_pos.mpr (sub_pos.mpr (hlt _ (quadratureInv_mem_Ioo
      (le_of_lt hyz) hUcont hint hlt ⟨by linarith [ht.2], by linarith [ht.1]⟩))))

theorem asymmPeriodicSol_eq_left_iff (t : ℝ) :
    asymmPeriodicSol U E y z t = y ↔ ∃ n : ℤ, t = n * (2 * quadratureTime U E y z) := by
  have hT := quadratureTime_pos hyz hUcont hint hlt
  rw [← foldArg_eq_zero_iff hT t, asymmSol_fold]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, quadratureInv_zero (le_of_lt hyz) hUcont hint hlt]⟩
  have hτ := congrArg (quadratureTime U E y) h
  rwa [quadratureTime_quadratureInv (le_of_lt hyz) hUcont hint hlt (foldArg_mem_Icc hT t),
    quadratureTime_self] at hτ

theorem asymmPeriodicSol_eq_right_iff (t : ℝ) :
    asymmPeriodicSol U E y z t = z ↔ ∃ n : ℤ, t = (2 * n + 1) * quadratureTime U E y z := by
  have hT := quadratureTime_pos hyz hUcont hint hlt
  rw [← foldArg_eq_T_iff hT t, asymmSol_fold]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, quadratureInv_end (le_of_lt hyz) hUcont hint hlt]⟩
  have hτ := congrArg (quadratureTime U E y) h
  rwa [quadratureTime_quadratureInv (le_of_lt hyz) hUcont hint hlt (foldArg_mem_Icc hT t)] at hτ

/-- `2 * quadratureTime U E y z` is the least positive period of `asymmPeriodicSol U E y z`,
and every positive period is a positive integer multiple of `2 * quadratureTime U E y z`. -/
theorem asymmPeriodicSol_least_period {P : ℝ} (hP : 0 < P)
    (hper : Function.Periodic (asymmPeriodicSol U E y z) P) :
    2 * quadratureTime U E y z ≤ P ∧
      ∃ n : ℕ, 0 < n ∧ P = (n : ℝ) * (2 * quadratureTime U E y z) := by
  have hT := quadratureTime_pos hyz hUcont hint hlt
  rcases (asymmPeriodicSol_eq_left_iff hyz hUcont hint hlt P).mp
    (by simpa [asymmPeriodicSol_zero hyz hUcont hint hlt] using hper 0) with ⟨k, hk⟩
  have hkpos : 0 < k := by
    by_contra hle; push Not at hle; have : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr hle; nlinarith
  have hk_cast : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
  have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
  exact ⟨by rw [hk]; nlinarith, k.toNat, by omega, by rw [hk, hk_cast]⟩

section Endpoints
variable (hy : U y = E) (hz : U z = E)
include hy hz

theorem asymmPeriodicSol_energy (t : ℝ) :
    (asymmPeriodicSolDeriv U E y z t) ^ 2 + U (asymmPeriodicSol U E y z t) = E := by
  have hmem := asymmPeriodicSol_mem_Icc hyz hUcont hint hlt t
  have hle : U (asymmPeriodicSol U E y z t) ≤ E := by
    rcases eq_or_lt_of_le hmem.1 with h1 | h1
    · rw [← h1, hy]
    · rcases eq_or_lt_of_le hmem.2 with h2 | h2
      · rw [h2, hz]
      · exact le_of_lt (hlt _ ⟨h1, h2⟩)
  rw [asymmSol_fold] at hle; rw [asymmDeriv_fold, asymmSol_fold]
  split_ifs <;> simp [Real.sq_sqrt (sub_nonneg.mpr hle)]

theorem asymmPeriodicSolDeriv_neg (t : ℝ) :
    asymmPeriodicSolDeriv U E y z (-t) = -asymmPeriodicSolDeriv U E y z t := by
  set T := quadratureTime U E y z; have hT := quadratureTime_pos hyz hUcont hint hlt
  rw [asymmDeriv_fold, asymmDeriv_fold, foldArg_neg hT t]
  rcases eq_or_lt_of_le (foldRem_mem_Ico hT t).1 with hr0 | hrpos
  · have harg : foldArg T t = 0 := by
      dsimp [foldArg]; rw [← hr0, zero_sub, abs_neg, abs_of_pos hT, sub_self]
    rw [foldRem_neg_of_eq_zero hT hr0.symm, ← hr0, harg,
      quadratureInv_zero (le_of_lt hyz) hUcont hint hlt, hy, sub_self, Real.sqrt_zero]
    split_ifs <;> ring
  · have hneg := foldRem_neg_of_pos hT hrpos
    rcases lt_trichotomy (foldRem T t) T with hlt' | heq | hgt
    · rw [hneg]; split_ifs <;> [linarith; linarith; rfl; linarith]
    · have harg : foldArg T t = T := by dsimp [foldArg]; rw [heq, sub_self, abs_zero, sub_zero]
      rw [hneg, heq, harg, quadratureInv_end (le_of_lt hyz) hUcont hint hlt, hz, sub_self,
        Real.sqrt_zero]; split_ifs <;> ring
    · rw [hneg]; split_ifs <;> [linarith; ring; linarith; linarith]

theorem asymmPeriodicSolDeriv_zero : asymmPeriodicSolDeriv U E y z 0 = 0 := by
  have h := asymmPeriodicSol_energy hyz hUcont hint hlt hy hz 0
  rw [asymmPeriodicSol_zero hyz hUcont hint hlt, hy] at h; exact sq_eq_zero_iff.mp (by linarith)

theorem asymmPeriodicSolDeriv_half :
    asymmPeriodicSolDeriv U E y z (quadratureTime U E y z) = 0 := by
  have h := asymmPeriodicSol_energy hyz hUcont hint hlt hy hz (quadratureTime U E y z)
  rw [asymmPeriodicSol_half hyz hUcont hint hlt, hz] at h; exact sq_eq_zero_iff.mp (by linarith)

end Endpoints
end AsymmBasic

private lemma pos_vel_open_nbhd {U v v' : ℝ → ℝ} {E a b t₀ m : ℝ}
    (hv_cont : Continuous v) (hv'_cont : Continuous v') (hE : ∀ t, (v' t) ^ 2 + U (v t) = E)
    (hlt : ∀ x ∈ Ioo a b, U x < E) (htm : t₀ < m) (hIoo : ∀ u ∈ Ioo t₀ m, 0 < v' u)
    (hvm : v m ∈ Ioo a b) : ∃ η > 0, ∀ u, |u - m| < η → v u ∈ Ioo a b ∧ 0 < v' u := by
  have hnn : 0 ≤ v' m := ge_of_tendsto (hv'_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT htm) fun u hu ↦ le_of_lt (hIoo u hu))
  have hpos : 0 < v' m := lt_of_le_of_ne hnn fun h ↦ by
    have := hlt _ hvm; have := hE m; rw [← h] at this; norm_num at this; linarith
  have hopen : IsOpen {s : ℝ | v s ∈ Ioo a b ∧ 0 < v' s} :=
    (isOpen_Ioo.preimage hv_cont).inter (isOpen_Ioi.preimage hv'_cont)
  rcases Metric.isOpen_iff.mp hopen m ⟨hvm, hpos⟩ with ⟨η, hη, hb⟩
  exact ⟨η, hη, fun u hu ↦ hb (by simpa [Metric.mem_ball, Real.dist_eq] using hu)⟩

private lemma hasDerivAt_turning_pt {Q U w w' : ℝ → ℝ} {E c r : ℝ} (hr : 0 < r) (hQ : Continuous Q)
    (hUcont : Continuous U) (hw_cont : ContinuousOn w (Ioo (c - r) (c + r)))
    (hdiff : ∀ u ∈ Ioo (c - r) (c + r), u ≠ c →
      HasDerivAt w (w' u) u ∧ HasDerivAt w' (Q (w u)) u)
    (hE : ∀ u, (w' u) ^ 2 + U (w u) = E) (hUc : U (w c) = E) :
    HasDerivAt w (w' c) c ∧ HasDerivAt w' (Q (w c)) c := by
  have hw'c : w' c = 0 := sq_eq_zero_iff.mp (by linarith [hE c, hUc])
  have hwc : ContinuousAt w c := hw_cont.continuousAt (Ioo_mem_nhds (by linarith) (by linarith))
  have hsq : Tendsto (fun u ↦ Real.sqrt (E - U (w u))) (𝓝 c) (𝓝 0) := by
    simpa [Function.comp_def, hUc] using
      (((continuous_const (y := E)).sub hUcont).sqrt.continuousAt (x := w c)).tendsto.comp
        hwc.tendsto
  have hnorm : Tendsto (fun u ↦ ‖w' u‖) (𝓝 c) (𝓝 0) := hsq.congr fun u ↦ by
    rw [show E - U (w u) = (w' u) ^ 2 by linarith [hE u], Real.sqrt_sq_eq_abs, Real.norm_eq_abs]
  have hw'_tend : Tendsto w' (𝓝[≠] c) (𝓝 (w' c)) := by
    rw [hw'c]; exact (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm).mono_left nhdsWithin_le_nhds
  have hw'_cont : ContinuousOn w' (Ioo (c - r) (c + r)) := fun u hu ↦ by
    rcases eq_or_ne u c with rfl | hne
    · refine ContinuousAt.continuousWithinAt ?_
      rw [ContinuousAt, ← nhdsWithin_univ, ← compl_union_self {u}, nhdsWithin_union, tendsto_sup,
        nhdsWithin_singleton]; exact ⟨hw'_tend, tendsto_pure_nhds w' u⟩
    · exact (hdiff u hu hne).2.continuousAt.continuousWithinAt
  exact ⟨hasDerivAt_of_hasDerivAt_ne hr hw_cont (fun u hu hne ↦ (hdiff u hu hne).1) hw'_tend,
    hasDerivAt_of_hasDerivAt_ne hr hw'_cont (fun u hu hne ↦ (hdiff u hu hne).2)
      ((hQ.continuousAt.comp hwc).tendsto.mono_left nhdsWithin_le_nhds)⟩

private lemma orbit_le_right_turning {Q U v v' : ℝ → ℝ} {E z : ℝ}
    (hU : ∀ x, HasDerivAt U (-2 * Q x) x) (hz : U z = E) (hQz : Q z < 0)
    (hv : ∀ t, HasDerivAt v (v' t) t) (hE : ∀ t, (v' t) ^ 2 + U (v t) = E)
    {t₀ : ℝ} (ht₀ : v t₀ ≤ z) (t : ℝ) : v t ≤ z := by
  have hv_cont : Continuous v := continuous_iff_continuousAt.mpr fun s ↦ (hv s).continuousAt
  rcases eventually_pos_right_of_hasDerivAt_pos (f := fun x ↦ U x - E) (by linarith [hz])
    ((hU z).sub_const E) (by linarith) with ⟨δ, hδ, hgt⟩
  by_contra hlt; push Not at hlt
  rcases (isConnected_univ.image v hv_cont.continuousOn).Icc_subset
    ⟨t₀, mem_univ _, rfl⟩ ⟨t, mem_univ _, rfl⟩
    (show z + min δ (v t - z) / 2 ∈ Icc (v t₀) (v t) from
      ⟨by linarith [lt_min hδ (sub_pos.mpr hlt)], by linarith [min_le_right δ (v t - z)]⟩)
    with ⟨s, _, hs⟩
  have hpos := hgt (v s) ⟨by rw [hs]; linarith [lt_min hδ (sub_pos.mpr hlt)],
    by rw [hs]; linarith [min_le_left δ (v t - z)]⟩
  nlinarith [hE s]

section AsymmODE
variable {Q U : ℝ → ℝ} {E y z : ℝ} (hyz : y < z) (hU : ∀ x, HasDerivAt U (-2 * Q x) x)
  (hlt : ∀ x ∈ Ioo y z, U x < E) (hy : U y = E) (hz : U z = E) (hQy : 0 < Q y) (hQz : Q z < 0)
include hyz hU hlt hy hz hQy hQz

/-- Every `asymmPeriodicSol` is `C²` on all of `ℝ` (including at the turning points `0` and `T`)
and solves `w'' = Q (w)` globally. -/
theorem asymmPeriodicSol_hasDerivAt (hQ : Continuous Q) (t : ℝ) :
    HasDerivAt (asymmPeriodicSol U E y z) (asymmPeriodicSolDeriv U E y z t) t ∧
      HasDerivAt (asymmPeriodicSolDeriv U E y z) (Q (asymmPeriodicSol U E y z t)) t := by
  have hUcont := continuous_of_hasDerivAt_potential hU
  have hint := intervalIntegrable_inv_sqrt_two_turning hyz hU hlt hy hz hQy hQz
  let T := quadratureTime U E y z; have hT : 0 < T := quadratureTime_pos hyz hUcont hint hlt
  have hψ_cont := continuousOn_quadratureInv (le_of_lt hyz) hUcont hint hlt
  have hE := asymmPeriodicSol_energy hyz hUcont hint hlt hy hz
  let w := asymmPeriodicSol U E y z; let w' := asymmPeriodicSolDeriv U E y z
  have hw_neg : ∀ u, w (-u) = w u := asymmPeriodicSol_neg hT
  have hw'_neg : ∀ u, w' (-u) = -w' u := asymmPeriodicSolDeriv_neg hyz hUcont hint hlt hy hz
  have hIoo : ∀ s ∈ Ioo 0 T, HasDerivAt w (w' s) s ∧ HasDerivAt w' (Q (w s)) s := fun s hs ↦ by
    have hw_eq : w =ᶠ[𝓝 s] quadratureInv U E y z := Filter.eventually_of_mem
      (Ioo_mem_nhds hs.1 hs.2) fun u hu ↦
        asymmPeriodicSol_eq_inv_of_mem_Icc hT (Ioo_subset_Icc_self hu)
    have hw'_eq : w' =ᶠ[𝓝 s] (fun u ↦ Real.sqrt (E - U (quadratureInv U E y z u))) :=
      Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun u hu ↦ by
        change asymmPeriodicSolDeriv U E y z u = _
        rw [asymmDeriv_fold, foldRem_eq_self hT (le_of_lt hu.1) (by linarith [hu.2]),
          foldArg_eq_self hT (Ioo_subset_Icc_self hu)]; split_ifs <;> [rfl; linarith [hu.2]]
    obtain ⟨hd1, hd2⟩ := hasDerivAt_quadratureInv (le_of_lt hyz) hU hint hlt hs
    exact ⟨(hd1.congr_of_eventuallyEq hw_eq).congr_deriv (hw'_eq.eq_of_nhds).symm,
      (hd2.congr_of_eventuallyEq hw'_eq).congr_deriv (congrArg Q (hw_eq.eq_of_nhds).symm)⟩
  have hper_step : ∀ {s : ℝ} (k : ℤ), (HasDerivAt w (w' s) s ∧ HasDerivAt w' (Q (w s)) s) →
      HasDerivAt w (w' (s + k * (2 * T))) (s + k * (2 * T)) ∧
        HasDerivAt w' (Q (w (s + k * (2 * T)))) (s + k * (2 * T)) := fun {s} k ⟨hd1, hd2⟩ ↦ by
    have hwp : ∀ u, w (u - k * (2 * T)) = w u := fun u ↦ by
      simpa [w, T, sub_eq_add_neg, neg_mul] using (asymmPeriodicSol_periodic hT).int_mul (-k) u
    have hw'p : ∀ u, w' (u - k * (2 * T)) = w' u := fun u ↦ by
      simpa [w', T, sub_eq_add_neg, neg_mul] using
        (asymmPeriodicSolDeriv_periodic hT).int_mul (-k) u
    have h1 := hasDerivAt_comp_sub_const (c := k * (2 * T)) (t := s + k * (2 * T))
      (show HasDerivAt w (w' s) (s + k * (2 * T) - k * (2 * T)) by rwa [add_sub_cancel_right])
    have h2 := hasDerivAt_comp_sub_const (c := k * (2 * T)) (t := s + k * (2 * T))
      (show HasDerivAt w' (Q (w s)) (s + k * (2 * T) - k * (2 * T)) by rwa [add_sub_cancel_right])
    rw [show (fun u ↦ w (u - k * (2 * T))) = w from funext hwp] at h1
    rw [show (fun u ↦ w' (u - k * (2 * T))) = w' from funext hw'p] at h2
    rw [show w (s + k * (2 * T)) = w s by simpa using (hwp (s + k * (2 * T))).symm,
      show w' (s + k * (2 * T)) = w' s by simpa using (hw'p (s + k * (2 * T))).symm]
    exact ⟨h1, h2⟩
  have hIoo_neg : ∀ s ∈ Ioo (-T) 0, HasDerivAt w (w' s) s ∧ HasDerivAt w' (Q (w s)) s :=
    fun s hs ↦ by
      obtain ⟨hd1, hd2⟩ := hIoo (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have h1 := hasDerivAt_comp_neg hd1; have h2 := hasDerivAt_fun_neg (hasDerivAt_comp_neg hd2)
      rw [show (fun u ↦ w (-u)) = w from funext hw_neg, hw'_neg, neg_neg] at h1
      rw [show (fun u ↦ -w' (-u)) = w' from funext fun u ↦ by rw [hw'_neg, neg_neg],
        neg_neg, hw_neg] at h2; exact ⟨h1, h2⟩
  have hIoo_right : ∀ s ∈ Ioo T (2 * T), HasDerivAt w (w' s) s ∧ HasDerivAt w' (Q (w s)) s :=
    fun s hs ↦ by
      simpa using hper_step 1 (hIoo_neg (s - 2 * T) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have h0 : HasDerivAt w (w' 0) 0 ∧ HasDerivAt w' (Q (w 0)) 0 := by
    have hw_c : ContinuousOn w (Ioo (0 - T) (0 + T)) :=
      (hψ_cont.comp continuous_abs.continuousOn fun u hu ↦
        ⟨abs_nonneg u, abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩).congr fun u hu ↦ by
        rcases le_or_gt 0 u with hge | hlt'
        · simp [w, abs_of_nonneg hge,
            asymmPeriodicSol_eq_inv_of_mem_Icc hT ⟨hge, by linarith [hu.2]⟩]
        · simp only [Function.comp_apply, abs_of_neg hlt', w, asymmSol_fold]
          exact congrArg (quadratureInv U E y z) (foldArg_eq_neg hT ⟨by linarith [hu.1], hlt'⟩)
    exact hasDerivAt_turning_pt hT hQ hUcont hw_c (fun u hu hne ↦ by
      rcases lt_or_gt_of_ne hne with h1 | h2
      · exact hIoo_neg u ⟨by linarith [hu.1], h1⟩
      · exact hIoo u ⟨h2, by linarith [hu.2]⟩) hE
      (by rw [show w 0 = y from asymmPeriodicSol_zero hyz hUcont hint hlt, hy])
  have hT_pt : HasDerivAt w (w' T) T ∧ HasDerivAt w' (Q (w T)) T := by
    have hf : Continuous (fun u : ℝ ↦ T - |u - T|) :=
      continuous_const.sub (continuous_id.sub continuous_const).abs
    have hw_c : ContinuousOn w (Ioo (T - T) (T + T)) :=
      (hψ_cont.comp hf.continuousOn fun u hu ↦ by
        have hle : |u - T| ≤ T := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
        exact ⟨by linarith, by linarith [abs_nonneg (u - T)]⟩).congr fun u hu ↦ by
        simp only [w, Function.comp_def, asymmSol_fold]; dsimp [foldArg]
        rw [foldRem_eq_self hT (by linarith [hu.1]) (by linarith [hu.2])]
    exact hasDerivAt_turning_pt hT hQ hUcont hw_c (fun u hu hne ↦ by
      rcases lt_or_gt_of_ne hne with h1 | h2
      · exact hIoo u ⟨by linarith [hu.1], h1⟩
      · exact hIoo_right u ⟨h2, by linarith [hu.2]⟩) hE
      (by rw [show w T = z from asymmPeriodicSol_half hyz hUcont hint hlt, hz])
  let r := foldRem T t; let k := foldIdx T t; have hrm := foldRem_mem_Ico hT t
  have hbase : HasDerivAt w (w' r) r ∧ HasDerivAt w' (Q (w r)) r := by
    rcases eq_or_lt_of_le hrm.1 with hr0 | hrpos
    · rw [show r = 0 from hr0.symm]; exact h0
    · rcases lt_trichotomy r T with h1 | h2 | h3
      · exact hIoo r ⟨hrpos, h1⟩
      · rw [h2]; exact hT_pt
      · exact hIoo_right r ⟨h3, hrm.2⟩
  simpa [show r + k * (2 * T) = t by dsimp [r, k, foldRem]; ring] using hper_step k hbase

private lemma asymm_forward_match {v v' : ℝ → ℝ} (hv : ∀ t, HasDerivAt v (v' t) t)
    (hv' : ∀ t, HasDerivAt v' (Q (v t)) t) (hE : ∀ t, (v' t) ^ 2 + U (v t) = E)
    (hmem : ∀ t, v t ∈ Icc y z) {t₀ : ℝ} (hvt₀ : v t₀ < z) (hv'₀ : 0 ≤ v' t₀) :
    ∀ u ∈ Icc t₀ (t₀ + (quadratureTime U E y z - quadratureTime U E y (v t₀))),
      quadratureTime U E y (v u) = quadratureTime U E y (v t₀) + (u - t₀) := by
  have hUcont := continuous_of_hasDerivAt_potential hU
  have hv_cont : Continuous v := continuous_iff_continuousAt.mpr fun s ↦ (hv s).continuousAt
  have hv'_cont : Continuous v' := continuous_iff_continuousAt.mpr fun s ↦ (hv' s).continuousAt
  have hint := intervalIntegrable_inv_sqrt_two_turning hyz hU hlt hy hz hQy hQz
  have hτ_mono := strictMonoOn_quadratureTime (le_of_lt hyz) hUcont hint hlt
  set T := quadratureTime U E y z; set τ₀ := quadratureTime U E y (v t₀); set t₁ := t₀ + (T - τ₀)
  have ht₀lt : t₀ < t₁ := by linarith [hτ_mono (hmem t₀) ⟨le_of_lt hyz, le_rfl⟩ hvt₀]
  have hstart : ∃ δ > 0, ∀ u ∈ Ioc t₀ (t₀ + δ), v u ∈ Ioo y z ∧ 0 < v' u := by
    rcases eq_or_lt_of_le (hmem t₀).1 with hyl | hygt
    · have hv'0 : v' t₀ = 0 :=
        sq_eq_zero_iff.mp (by have := hE t₀; rw [← hyl, hy] at this; linarith)
      rcases eventually_pos_right_of_hasDerivAt_pos hv'0 (by simpa [← hyl] using hv' t₀) hQy
        with ⟨δ₁, hδ₁, hpos⟩
      rcases (Metric.continuousAt_iff.mp hv_cont.continuousAt) (z - y) (by linarith)
        with ⟨δ₂, hδ₂, hc⟩
      refine ⟨min δ₁ (δ₂ / 2), lt_min hδ₁ (by linarith), fun u hu ↦ ?_⟩
      have hu1 : u ∈ Ioc t₀ (t₀ + δ₁) :=
        ⟨hu.1, le_trans hu.2 (by linarith [min_le_left δ₁ (δ₂ / 2)])⟩
      have hsm : StrictMonoOn v (Icc t₀ u) := strictMonoOn_of_deriv_pos (convex_Icc t₀ u)
        hv_cont.continuousOn fun s hs ↦ by
          rw [interior_Icc] at hs; rw [(hv s).deriv]
          exact hpos s ⟨hs.1, le_trans (le_of_lt hs.2) hu1.2⟩
      have hdu := hc (show dist u t₀ < δ₂ by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu.1)]; linarith [hu.2, min_le_right δ₁ (δ₂ / 2)])
      rw [Real.dist_eq, ← hyl] at hdu
      exact ⟨⟨by rw [hyl]; exact hsm ⟨le_rfl, le_of_lt hu.1⟩ ⟨le_of_lt hu.1, le_rfl⟩ hu.1,
        by linarith [(abs_lt.mp hdu).2]⟩, hpos u hu1⟩
    · have hv'pos : 0 < v' t₀ := lt_of_le_of_ne hv'₀ fun h ↦ by
        have := hlt _ ⟨hygt, hvt₀⟩; have := hE t₀; rw [← h] at this; norm_num at this; linarith
      have hopen : IsOpen {s : ℝ | v s ∈ Ioo y z ∧ 0 < v' s} :=
        (isOpen_Ioo.preimage hv_cont).inter (isOpen_Ioi.preimage hv'_cont)
      rcases Metric.isOpen_iff.mp hopen t₀ ⟨⟨hygt, hvt₀⟩, hv'pos⟩ with ⟨δ, hδ, hball⟩
      exact ⟨δ / 2, by linarith, fun u hu ↦ hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hu.1)]; linarith [hu.2])⟩
  set B := {t ∈ Icc t₀ t₁ | ∀ u ∈ Ioc t₀ t, v u ∈ Ioo y z ∧ 0 < v' u}
  rcases hstart with ⟨δ, hδ, hδp⟩
  have hmemB : min (t₀ + δ) t₁ ∈ B := ⟨⟨le_min (by linarith) (le_of_lt ht₀lt), min_le_right _ _⟩,
    fun u hu ↦ hδp u ⟨hu.1, le_trans hu.2 (min_le_left _ _)⟩⟩
  have hBne : B.Nonempty := ⟨_, hmemB⟩; have hBbd : BddAbove B := ⟨t₁, fun _ ht ↦ ht.1.2⟩
  set m := sSup B
  have htm_gt : t₀ < m := lt_of_lt_of_le (lt_min (by linarith) ht₀lt) (le_csSup hBbd hmemB)
  have hm_le : m ≤ t₁ := csSup_le hBne fun _ ht ↦ ht.1.2
  have hIoo_m : ∀ u ∈ Ioo t₀ m, v u ∈ Ioo y z ∧ 0 < v' u := fun u hu ↦ by
    rcases (lt_csSup_iff hBbd hBne).mp hu.2 with ⟨t, htB, hut⟩; exact htB.2 u ⟨hu.1, le_of_lt hut⟩
  have hmatch_m : ∀ u ∈ Icc t₀ m, quadratureTime U E y (v u) = τ₀ + (u - t₀) := fun u hu ↦
    quadratureTime_eq_add_of_pos_vel (le_of_lt hyz) ⟨le_rfl, le_of_lt hyz⟩ hUcont hint hv hE hu.1
      (fun s _ ↦ hmem s) fun s hs ↦ by
        obtain ⟨h1, h2⟩ := hIoo_m s ⟨hs.1, lt_of_lt_of_le hs.2 hu.2⟩; exact ⟨h1, hlt _ h1, h2⟩
  have hm_eq : m = t₁ := by
    by_contra hne; have hmlt : m < t₁ := lt_of_le_of_ne hm_le hne
    have hτm := hmatch_m m ⟨le_of_lt htm_gt, le_rfl⟩
    have hτ_nn : 0 ≤ τ₀ := by
      simpa [τ₀, quadratureTime_self] using hτ_mono.monotoneOn ⟨le_rfl, le_of_lt hyz⟩
        (hmem t₀) (hmem t₀).1
    have hvm_Ioo : v m ∈ Ioo y z := ⟨by
      by_contra hle; push Not at hle
      rw [le_antisymm hle (hmem m).1, quadratureTime_self] at hτm; linarith, by
      by_contra hle; push Not at hle; rw [le_antisymm (hmem m).2 hle] at hτm; linarith⟩
    rcases pos_vel_open_nbhd hv_cont hv'_cont hE hlt htm_gt (fun u hu ↦ (hIoo_m u hu).2) hvm_Ioo
      with ⟨η, hη, hnb⟩
    have hm'B : min (m + η / 2) t₁ ∈ B :=
      ⟨⟨le_of_lt (htm_gt.trans (lt_min (by linarith) hmlt)), min_le_right _ _⟩, fun u hu ↦ by
        rcases lt_or_ge u m with h1 | h2
        · exact hIoo_m u ⟨hu.1, h1⟩
        · exact hnb u (by
            rw [abs_of_nonneg (by linarith)]; linarith [hu.2, min_le_left (m + η / 2) t₁])⟩
    exact not_le_of_gt (lt_min (by linarith) hmlt) (le_csSup hBbd hm'B)
  rwa [hm_eq] at hmatch_m

private lemma asymm_backward_match {v v' : ℝ → ℝ} (hv : ∀ t, HasDerivAt v (v' t) t)
    (hv' : ∀ t, HasDerivAt v' (Q (v t)) t) (hE : ∀ t, (v' t) ^ 2 + U (v t) = E)
    (hmem : ∀ t, v t ∈ Icc y z) {t₀ : ℝ} (hvt₀ : y < v t₀) (hv'₀ : v' t₀ ≤ 0) :
    ∀ u ∈ Icc t₀ (t₀ + quadratureTime U E y (v t₀)),
      quadratureTime U E y (v u) = quadratureTime U E y (v t₀) - (u - t₀) := by
  have hint := intervalIntegrable_inv_sqrt_two_turning hyz hU hlt hy hz hQy hQz
  have hτ_neg : ∀ x ∈ Icc y z, quadratureTime (fun u ↦ U (-u)) E (-z) (-x) =
      quadratureTime U E y z - quadratureTime U E y x := fun x hx ↦ by
    rw [quadratureTime_comp_neg U E x z]
    linarith [quadratureTime_add
      (hint.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le (le_of_lt hyz)]; exact hx)))
      (hint.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le (le_of_lt hyz)]; exact hx)))]
  have hm := asymm_forward_match (Q := fun x ↦ -Q (-x)) (U := fun x ↦ U (-x))
    (by linarith : -z < -y) (hasDerivAt_neg_pot hU)
    (fun x hx ↦ hlt (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    (by simpa using hz) (by simpa using hy) (by simpa using hQz) (by simpa using hQy)
    (v := fun t ↦ -v t) (v' := fun t ↦ -v' t) (fun t ↦ hasDerivAt_fun_neg (hv t))
    (fun t ↦ by simpa [neg_neg] using hasDerivAt_fun_neg (hv' t))
    (fun t ↦ by simpa [neg_sq, neg_neg] using hE t)
    (fun t ↦ ⟨by linarith [(hmem t).2], by linarith [(hmem t).1]⟩) (by linarith) (by linarith)
  have hT_neg : quadratureTime (fun u ↦ U (-u)) E (-z) (-y) = quadratureTime U E y z := by
    simpa [quadratureTime_self] using hτ_neg y ⟨le_rfl, le_of_lt hyz⟩
  intro u hu
  have h := hm u (by rw [hT_neg, hτ_neg (v t₀) (hmem t₀), sub_sub_cancel]; exact hu)
  rw [hτ_neg (v u) (hmem u), hτ_neg (v t₀) (hmem t₀)] at h; linarith

/-- Unconditional phase-shift uniqueness for asymmetric periodic wells (without assuming `Q` is
Lipschitz): every global solution of `v'' = Q (v)` with energy `E` entering `Icc y z` stays in
`Icc y z` for all time and equals a time-shift of `asymmPeriodicSol U E y z`. -/
theorem asymmPeriodicSol_unique_shift {v v' : ℝ → ℝ} (hv : ∀ t, HasDerivAt v (v' t) t)
    (hv' : ∀ t, HasDerivAt v' (Q (v t)) t)
    {t₀ : ℝ} (hE₀ : (v' t₀) ^ 2 + U (v t₀) = E) (ht₀ : v t₀ ∈ Icc y z) :
    (∀ t, v t ∈ Icc y z) ∧ ∃ s : ℝ, ∀ t, v t = asymmPeriodicSol U E y z (t - s) := by
  have hUcont := continuous_of_hasDerivAt_potential hU
  have hint := intervalIntegrable_inv_sqrt_two_turning hyz hU hlt hy hz hQy hQz
  let T := quadratureTime U E y z; have hT : 0 < T := quadratureTime_pos hyz hUcont hint hlt
  have hE : ∀ t, (v' t) ^ 2 + U (v t) = E := fun t ↦ by
    rw [energy_const_of_newton hU hv hv' t₀ t, hE₀]
  have hmem : ∀ t, v t ∈ Icc y z := fun t ↦ ⟨by
    have := orbit_le_right_turning (Q := fun x ↦ -Q (-x)) (U := fun x ↦ U (-x))
      (hasDerivAt_neg_pot hU) (z := -y) (by simpa using hy) (by simpa using hQy)
      (v := fun s ↦ -v s) (v' := fun s ↦ -v' s) (fun s ↦ hasDerivAt_fun_neg (hv s))
      (fun s ↦ by simpa [neg_sq, neg_neg] using hE s) (by linarith [ht₀.1]) t
    linarith, orbit_le_right_turning hU hz hQz hv hE ht₀.2 t⟩
  have hinv_eq : ∀ {x : ℝ} (τ : ℝ), x ∈ Icc y z → quadratureTime U E y x = τ →
      x = quadratureInv U E y z τ := fun τ hx hτ ↦ by
    rw [← hτ, quadratureInv_quadratureTime (le_of_lt hyz) hUcont hint hlt hx]
  refine ⟨hmem, ?_⟩
  have hge_of_hit : ∀ (s : ℝ) {w w' : ℝ → ℝ}, (∀ t, HasDerivAt w (w' t) t) →
      (∀ t, HasDerivAt w' (Q (w t)) t) → (∀ t, (w' t) ^ 2 + U (w t) = E) →
      (∀ t, w t ∈ Icc y z) → w s = y → ∀ t ≥ s, w t = asymmPeriodicSol U E y z (t - s) := by
    intro s w w' hw hw' hEw hmw hsy
    have hcycle : ∀ (s₀ : ℝ), w s₀ = y → ∀ u ∈ Icc s₀ (s₀ + 2 * T),
        w u = asymmPeriodicSol U E y z (u - s₀) := fun s₀ hs₀ u hu ↦ by
      have hw's : w' s₀ = 0 :=
        sq_eq_zero_iff.mp (by have := hEw s₀; rw [hs₀, hy] at this; linarith)
      have hfwd := asymm_forward_match hyz hU hlt hy hz hQy hQz hw hw' hEw hmw
        (by linarith [hs₀]) (le_of_eq hw's.symm)
      rw [hs₀, quadratureTime_self, sub_zero] at hfwd
      rcases le_total u (s₀ + T) with h1 | h2
      · rw [hinv_eq (u - s₀) (hmw u) (by linarith [hfwd u ⟨hu.1, h1⟩]),
          asymmPeriodicSol_eq_inv_of_mem_Icc hT ⟨by linarith [hu.1], by linarith⟩]
      · have hz1 : w (s₀ + T) = z := by
          rw [hinv_eq T (hmw _) (by linarith [hfwd (s₀ + T) ⟨by linarith, le_rfl⟩]),
            quadratureInv_end (le_of_lt hyz) hUcont hint hlt]
        have hw'z : w' (s₀ + T) = 0 :=
          sq_eq_zero_iff.mp (by have := hEw (s₀ + T); rw [hz1, hz] at this; linarith)
        have hbwd := asymm_backward_match hyz hU hlt hy hz hQy hQz hw hw' hEw hmw
          (by linarith [hz1]) (le_of_eq hw'z)
        rw [hz1] at hbwd
        rw [hinv_eq (2 * T - (u - s₀)) (hmw u) (by linarith [hbwd u ⟨h2, by linarith [hu.2]⟩]),
          asymmPeriodicSol_eq_inv_of_mem_Icc_right hT ⟨by linarith, by linarith [hu.2]⟩]
    have hind : ∀ n : ℕ, w (s + n * (2 * T)) = y := fun n ↦ by
      induction n with
      | zero => simpa using hsy
      | succ n ih =>
        rw [hcycle (s + n * (2 * T)) ih (s + (n + 1 : ℕ) * (2 * T))
          ⟨by push_cast; linarith, by push_cast; linarith⟩,
          show s + (n + 1 : ℕ) * (2 * T) - (s + n * (2 * T)) = 0 + 2 * T by push_cast; ring,
          asymmPeriodicSol_periodic hT 0, asymmPeriodicSol_zero hyz hUcont hint hlt]
    intro t ht; let k := Nat.floor ((t - s) / (2 * T))
    have hk1 : (k : ℝ) * (2 * T) ≤ t - s :=
      (le_div_iff₀ (by linarith)).mp (Nat.floor_le (div_nonneg (by linarith) (by linarith)))
    have hk2 : t - s < ((k + 1 : ℕ) : ℝ) * (2 * T) := by
      have := (div_lt_iff₀ (by linarith)).mp (Nat.lt_floor_add_one ((t - s) / (2 * T)))
      push_cast; linarith
    rw [hcycle (s + k * (2 * T)) (hind k) t ⟨by linarith, by push_cast at hk2; linarith⟩,
      show t - (s + k * (2 * T)) = t - s + ((-(k : ℤ) : ℤ) : ℝ) * (2 * T) by push_cast; ring]
    exact (asymmPeriodicSol_periodic hT).int_mul (-(k : ℤ)) (t - s)
  have hex_hit : ∃ s : ℝ, v s = y := by
    rcases le_or_gt 0 (v' t₀) with hge | hlt'
    · have hex_z : ∃ t₁ : ℝ, v t₁ = z := by
        rcases eq_or_lt_of_le (hmem t₀).2 with htz | htzlt
        · exact ⟨t₀, htz⟩
        · have hm := asymm_forward_match hyz hU hlt hy hz hQy hQz hv hv' hE hmem htzlt hge
          have hτlt := strictMonoOn_quadratureTime (le_of_lt hyz) hUcont hint hlt
            (hmem t₀) ⟨le_of_lt hyz, le_rfl⟩ htzlt
          exact ⟨t₀ + (T - quadratureTime U E y (v t₀)), by
            rw [hinv_eq T (hmem _) (by linarith [hm _ ⟨by linarith, le_rfl⟩]),
              quadratureInv_end (le_of_lt hyz) hUcont hint hlt]⟩
      rcases hex_z with ⟨t₁, hv1⟩
      have hv'1 : v' t₁ = 0 := sq_eq_zero_iff.mp (by have := hE t₁; rw [hv1, hz] at this; linarith)
      have hb := asymm_backward_match hyz hU hlt hy hz hQy hQz hv hv' hE hmem
        (by linarith [hv1]) (le_of_eq hv'1)
      rw [hv1] at hb
      exact ⟨t₁ + T, by rw [hinv_eq 0 (hmem _) (by linarith [hb (t₁ + T) ⟨by linarith, le_rfl⟩]),
        quadratureInv_zero (le_of_lt hyz) hUcont hint hlt]⟩
    · have htygt : y < v t₀ := lt_of_le_of_ne (hmem t₀).1 fun h ↦ by
        have := hE t₀; rw [← h, hy] at this; nlinarith
      have hb := asymm_backward_match hyz hU hlt hy hz hQy hQz hv hv' hE hmem htygt (le_of_lt hlt')
      have hpos : 0 < quadratureTime U E y (v t₀) := by
        simpa [quadratureTime_self] using strictMonoOn_quadratureTime (le_of_lt hyz) hUcont hint hlt
          ⟨le_rfl, le_of_lt hyz⟩ (hmem t₀) htygt
      exact ⟨t₀ + quadratureTime U E y (v t₀), by
        rw [hinv_eq 0 (hmem _) (by linarith [hb _ ⟨by linarith, le_rfl⟩]),
          quadratureInv_zero (le_of_lt hyz) hUcont hint hlt]⟩
  rcases hex_hit with ⟨s, hs⟩
  refine ⟨s, fun t ↦ ?_⟩
  rcases le_or_gt s t with hge | hlt'
  · exact hge_of_hit s hv hv' hE hmem hs t hge
  · have hrev := hge_of_hit s (w := fun u ↦ v (2 * s - u)) (w' := fun u ↦ -v' (2 * s - u))
      (fun u ↦ hasDerivAt_comp_const_sub (hv (2 * s - u)))
      (fun u ↦ by
        simpa [neg_neg] using hasDerivAt_fun_neg (hasDerivAt_comp_const_sub (hv' (2 * s - u))))
      (fun u ↦ by simpa [neg_sq] using hE (2 * s - u)) (fun u ↦ hmem (2 * s - u))
      (by simpa [show 2 * s - s = s by ring] using hs) (2 * s - t) (by linarith)
    rwa [show 2 * s - (2 * s - t) = t by ring, show 2 * s - t - s = -(t - s) by ring,
      asymmPeriodicSol_neg hT] at hrev

end AsymmODE

/-! ### Section 5: Symmetric periodic orbits -/

/-- The canonical `4 * T`-periodic odd-around-`0`, even-around-`T` solution of `w'' = Q (w)`
for an even potential `U` with simple turning point `b > 0`, where `T = quadratureTime U E 0 b`. -/
noncomputable def symmPeriodicSol (U : ℝ → ℝ) (E b t : ℝ) : ℝ :=
  asymmPeriodicSol U E (-b) b (t + quadratureTime U E 0 b)

/-- The explicit velocity `w'` of `symmPeriodicSol U E b`. -/
noncomputable def symmPeriodicSolDeriv (U : ℝ → ℝ) (E b t : ℝ) : ℝ :=
  asymmPeriodicSolDeriv U E (-b) b (t + quadratureTime U E 0 b)

theorem symmPeriodicSol_def (U : ℝ → ℝ) (E b t : ℝ) :
    symmPeriodicSol U E b t = asymmPeriodicSol U E (-b) b (t + quadratureTime U E 0 b) := rfl

theorem symmPeriodicSolDeriv_def (U : ℝ → ℝ) (E b t : ℝ) :
    symmPeriodicSolDeriv U E b t =
      asymmPeriodicSolDeriv U E (-b) b (t + quadratureTime U E 0 b) := rfl

private lemma symm_hint_all {U : ℝ → ℝ} {E b : ℝ} (hUeven : ∀ x, U (-x) = U x)
    (hint0 : IntervalIntegrable (fun u ↦ (Real.sqrt (E - U u))⁻¹) volume 0 b) :
    IntervalIntegrable (fun u ↦ (Real.sqrt (E - U u))⁻¹) volume (-b) b :=
  (show IntervalIntegrable (fun u ↦ (Real.sqrt (E - U u))⁻¹) volume (-b) 0 from by
    simpa [hUeven] using (hint0.comp_sub_left 0).symm).trans hint0

private lemma symm_hlt_Ioo {U : ℝ → ℝ} {E b : ℝ} (hUeven : ∀ x, U (-x) = U x)
    (hlt : ∀ x ∈ Ico 0 b, U x < E) : ∀ x ∈ Ioo (-b) b, U x < E := fun x hx ↦ by
  rcases le_or_gt 0 x with h | h
  · exact hlt x ⟨h, hx.2⟩
  · rw [← hUeven]; exact hlt (-x) ⟨by linarith, by linarith [hx.1]⟩

section SymmBasic
variable {U : ℝ → ℝ} {E b : ℝ} (hb : 0 < b) (hUcont : Continuous U)
  (hUeven : ∀ x, U (-x) = U x) (hlt : ∀ x ∈ Ico 0 b, U x < E)
  (hint0 : IntervalIntegrable (fun u ↦ (Real.sqrt (E - U u))⁻¹) volume 0 b)
include hb hUcont hUeven hlt hint0

private lemma quadratureInv_symm_neg {u : ℝ} (hu : u ∈ Icc 0 (2 * quadratureTime U E 0 b)) :
    quadratureInv U E (-b) b (2 * quadratureTime U E 0 b - u) =
      -quadratureInv U E (-b) b u := by
  have hint := symm_hint_all hUeven hint0; have hlt' := symm_hlt_Ioo hUeven hlt
  have hT2 := quadratureTime_even_symm hUeven hint0; set x := quadratureInv U E (-b) b u
  have hx : x ∈ Icc (-b) b := quadratureInv_mem_Icc (by linarith) hUcont hint hlt' (by rwa [hT2])
  have hτx := quadratureTime_quadratureInv (by linarith) hUcont hint hlt' (by rwa [hT2])
  have hτ_neg : quadratureTime U E (-b) (-x) = 2 * quadratureTime U E 0 b - u := by
    have hcomp := quadratureTime_comp_neg U E x b; simp only [hUeven] at hcomp
    have hadd := quadratureTime_add
      (hint.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le (by linarith)]; exact hx)))
      (hint.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le (by linarith)]; exact hx)))
    rw [hτx, hT2] at hadd; linarith
  rw [← hτ_neg]
  exact quadratureInv_quadratureTime (by linarith) hUcont hint hlt'
    ⟨by linarith [hx.2], by linarith [hx.1]⟩

theorem symmPeriodicSol_add_half (t : ℝ) :
    symmPeriodicSol U E b (t + 2 * quadratureTime U E 0 b) = -symmPeriodicSol U E b t := by
  have hT0 := quadratureTime_pos hb hUcont hint0 (fun x hx ↦ hlt x ⟨le_of_lt hx.1, hx.2⟩)
  simp only [symmPeriodicSol, asymmSol_fold, quadratureTime_even_symm hUeven hint0]
  rw [show t + 2 * quadratureTime U E 0 b + quadratureTime U E 0 b =
    (t + quadratureTime U E 0 b) + 2 * quadratureTime U E 0 b by ring,
    foldArg_add_half (by linarith : 0 < 2 * quadratureTime U E 0 b)]
  exact quadratureInv_symm_neg hb hUcont hUeven hlt hint0
    (foldArg_mem_Icc (by linarith : 0 < 2 * quadratureTime U E 0 b) _)

theorem symmPeriodicSol_periodic :
    Function.Periodic (symmPeriodicSol U E b) (4 * quadratureTime U E 0 b) := fun t ↦ by
  rw [show t + 4 * quadratureTime U E 0 b =
    (t + 2 * quadratureTime U E 0 b) + 2 * quadratureTime U E 0 b by ring,
    symmPeriodicSol_add_half hb hUcont hUeven hlt hint0,
    symmPeriodicSol_add_half hb hUcont hUeven hlt hint0, neg_neg]

theorem symmPeriodicSol_neg (t : ℝ) :
    symmPeriodicSol U E b (-t) = -symmPeriodicSol U E b t := by
  have hT0 := quadratureTime_pos hb hUcont hint0 (fun x hx ↦ hlt x ⟨le_of_lt hx.1, hx.2⟩)
  have hT2 := quadratureTime_even_symm hUeven hint0
  have h := symmPeriodicSol_add_half hb hUcont hUeven hlt hint0 (t - 2 * quadratureTime U E 0 b)
  rw [sub_add_cancel] at h
  have hsym : asymmPeriodicSol U E (-b) b (-t + quadratureTime U E 0 b) =
      asymmPeriodicSol U E (-b) b (t - quadratureTime U E 0 b) := by
    simpa [neg_sub, sub_eq_add_neg, add_comm] using
      asymmPeriodicSol_neg (by linarith : 0 < quadratureTime U E (-b) b)
        (t - quadratureTime U E 0 b)
  dsimp only [symmPeriodicSol] at h ⊢
  rw [show t - 2 * quadratureTime U E 0 b + quadratureTime U E 0 b =
    t - quadratureTime U E 0 b by ring] at h; rw [hsym]; linarith

theorem symmPeriodicSol_reflect (t : ℝ) :
    symmPeriodicSol U E b (2 * quadratureTime U E 0 b - t) = symmPeriodicSol U E b t := by
  rw [show 2 * quadratureTime U E 0 b - t = -t + 2 * quadratureTime U E 0 b by ring,
    symmPeriodicSol_add_half hb hUcont hUeven hlt hint0,
    symmPeriodicSol_neg hb hUcont hUeven hlt hint0, neg_neg]

theorem symmPeriodicSol_eq_inv_of_mem_Icc {t : ℝ} (ht : t ∈ Icc 0 (quadratureTime U E 0 b)) :
    symmPeriodicSol U E b t = quadratureInv U E 0 b t := by
  have hint_neg : IntervalIntegrable (fun u ↦ (Real.sqrt (E - U u))⁻¹) volume (-b) 0 := by
    simpa [hUeven] using (hint0.comp_sub_left 0).symm
  have hT0 := quadratureTime_pos hb hUcont hint0 (fun x hx ↦ hlt x ⟨le_of_lt hx.1, hx.2⟩)
  have hT2 := quadratureTime_even_symm hUeven hint0
  dsimp only [symmPeriodicSol]
  rw [asymmPeriodicSol_eq_inv_of_mem_Icc (by linarith)
    ⟨by linarith [ht.1], by linarith [ht.2, hT2]⟩]
  set x := quadratureInv U E 0 b t
  have hx0 := quadratureInv_mem_Icc (le_of_lt hb) hUcont hint0
    (fun u hu ↦ hlt u ⟨le_of_lt hu.1, hu.2⟩) ht
  have hτ0 := quadratureTime_quadratureInv (le_of_lt hb) hUcont hint0
    (fun u hu ↦ hlt u ⟨le_of_lt hu.1, hu.2⟩) ht
  have hτ_all : quadratureTime U E (-b) x = t + quadratureTime U E 0 b := by
    have h0 : quadratureTime U E (-b) 0 = quadratureTime U E 0 b := by
      rw [quadratureTime_swap, quadratureTime_even_neg hUeven, neg_neg]
    linarith [quadratureTime_add hint_neg
      (hint0.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le (le_of_lt hb)]; exact hx0)))]
  rw [← hτ_all]
  exact quadratureInv_quadratureTime (by linarith) hUcont (symm_hint_all hUeven hint0)
    (symm_hlt_Ioo hUeven hlt) ⟨by linarith [hx0.1], hx0.2⟩

theorem symmPeriodicSol_zero : symmPeriodicSol U E b 0 = 0 := by
  have hT0 := quadratureTime_pos hb hUcont hint0 (fun x hx ↦ hlt x ⟨le_of_lt hx.1, hx.2⟩)
  rw [symmPeriodicSol_eq_inv_of_mem_Icc hb hUcont hUeven hlt hint0 ⟨le_rfl, le_of_lt hT0⟩,
    quadratureInv_zero (le_of_lt hb) hUcont hint0 (fun x hx ↦ hlt x ⟨le_of_lt hx.1, hx.2⟩)]

theorem symmPeriodicSol_quarter : symmPeriodicSol U E b (quadratureTime U E 0 b) = b := by
  have hT0 := quadratureTime_pos hb hUcont hint0 (fun x hx ↦ hlt x ⟨le_of_lt hx.1, hx.2⟩)
  rw [symmPeriodicSol_eq_inv_of_mem_Icc hb hUcont hUeven hlt hint0 ⟨le_of_lt hT0, le_rfl⟩,
    quadratureInv_end (le_of_lt hb) hUcont hint0 (fun x hx ↦ hlt x ⟨le_of_lt hx.1, hx.2⟩)]

theorem symmPeriodicSolDeriv_zero : symmPeriodicSolDeriv U E b 0 = Real.sqrt (E - U 0) := by
  have hT0 := quadratureTime_pos hb hUcont hint0 (fun x hx ↦ hlt x ⟨le_of_lt hx.1, hx.2⟩)
  have hT2 := quadratureTime_even_symm hUeven hint0
  rw [symmPeriodicSolDeriv, zero_add, asymmDeriv_fold, hT2,
    foldRem_eq_self (by linarith) (le_of_lt hT0) (by linarith),
    foldArg_eq_self (by linarith) ⟨le_of_lt hT0, by linarith⟩]
  have h0 : quadratureInv U E (-b) b (quadratureTime U E 0 b) = 0 := by
    have h := symmPeriodicSol_zero hb hUcont hUeven hlt hint0
    rwa [symmPeriodicSol, zero_add, asymmPeriodicSol_eq_inv_of_mem_Icc (by linarith)
      ⟨le_of_lt hT0, by linarith⟩] at h
  split_ifs <;> [rw [h0]; linarith]

theorem symmPeriodicSol_pos_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo 0 (2 * quadratureTime U E 0 b)) :
    0 < symmPeriodicSol U E b t := by
  let T := quadratureTime U E 0 b
  have hT : 0 < T := quadratureTime_pos hb hUcont hint0 (fun x hx ↦ hlt x ⟨le_of_lt hx.1, hx.2⟩)
  have hsm := strictMonoOn_quadratureInv (le_of_lt hb) hUcont hint0
    (fun x hx ↦ hlt x ⟨le_of_lt hx.1, hx.2⟩)
  have h0 := quadratureInv_zero (le_of_lt hb) hUcont hint0 (fun x hx ↦ hlt x ⟨le_of_lt hx.1, hx.2⟩)
  rcases le_total t T with h1 | h2
  · rw [symmPeriodicSol_eq_inv_of_mem_Icc hb hUcont hUeven hlt hint0 ⟨le_of_lt ht.1, h1⟩]
    exact lt_of_eq_of_lt h0.symm (hsm ⟨le_rfl, le_of_lt hT⟩ ⟨le_of_lt ht.1, h1⟩ ht.1)
  · rw [← symmPeriodicSol_reflect hb hUcont hUeven hlt hint0 t,
      symmPeriodicSol_eq_inv_of_mem_Icc hb hUcont hUeven hlt hint0
        ⟨by linarith [ht.2], by linarith⟩]
    exact lt_of_eq_of_lt h0.symm (hsm (a := 0) (b := 2 * T - t) ⟨le_rfl, le_of_lt hT⟩
      ⟨by linarith [ht.2], by linarith⟩ (by linarith [ht.2]))

theorem symmPeriodicSol_neg_of_mem_Ioo
    {t : ℝ} (ht : t ∈ Ioo (2 * quadratureTime U E 0 b) (4 * quadratureTime U E 0 b)) :
    symmPeriodicSol U E b t < 0 := by
  have h := symmPeriodicSol_add_half hb hUcont hUeven hlt hint0 (t - 2 * quadratureTime U E 0 b)
  rw [sub_add_cancel] at h; rw [h]
  exact neg_neg_of_pos (symmPeriodicSol_pos_of_mem_Ioo hb hUcont hUeven hlt hint0
    ⟨by linarith [ht.1], by linarith [ht.2]⟩)

theorem symmPeriodicSol_eq_zero_iff (t : ℝ) :
    symmPeriodicSol U E b t = 0 ↔ ∃ n : ℤ, t = n * (2 * quadratureTime U E 0 b) := by
  let T := quadratureTime U E 0 b
  have hT : 0 < T := quadratureTime_pos hb hUcont hint0 (fun x hx ↦ hlt x ⟨le_of_lt hx.1, hx.2⟩)
  have hper := symmPeriodicSol_periodic hb hUcont hUeven hlt hint0
  have hhalf := symmPeriodicSol_add_half hb hUcont hUeven hlt hint0
  have hzero := symmPeriodicSol_zero hb hUcont hUeven hlt hint0
  refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
  · let m := foldIdx (2 * T) t; let r := foldRem (2 * T) t
    have hrm := foldRem_mem_Ico (by linarith : 0 < 2 * T) t
    have hwr : symmPeriodicSol U E b r = 0 := by
      have hp := hper.int_mul m r
      rw [show r + m * (4 * T) = t by dsimp [r, m, foldRem]; ring] at hp; linarith
    rcases eq_or_lt_of_le hrm.1 with hr0 | hrpos
    · exact ⟨2 * m, by dsimp [r, m, foldRem] at hr0; push_cast; linarith⟩
    · rcases lt_trichotomy r (2 * T) with h1 | h2 | h3
      · exfalso; exact ne_of_gt
          (symmPeriodicSol_pos_of_mem_Ioo hb hUcont hUeven hlt hint0 ⟨hrpos, h1⟩) hwr
      · exact ⟨2 * m + 1, by dsimp [r, m, foldRem] at h2; push_cast; linarith⟩
      · exfalso; exact ne_of_lt
          (symmPeriodicSol_neg_of_mem_Ioo hb hUcont hUeven hlt hint0 ⟨h3, by linarith [hrm.2]⟩) hwr
  · subst hn; obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' n
    · rw [show ((2 * m : ℤ) : ℝ) * (2 * T) = 0 + (m : ℝ) * (4 * T) by push_cast; ring,
        hper.int_mul m 0, hzero]
    · have h2 := hhalf 0; rw [zero_add, hzero, neg_zero] at h2
      rw [show ((2 * m + 1 : ℤ) : ℝ) * (2 * T) = 2 * T + (m : ℝ) * (4 * T) by push_cast; ring,
        hper.int_mul m (2 * T), h2]

/-- `4 * quadratureTime U E 0 b` is the least positive period of `symmPeriodicSol U E b`. -/
theorem symmPeriodicSol_least_period {P : ℝ} (hP : 0 < P)
    (hper : Function.Periodic (symmPeriodicSol U E b) P) :
    4 * quadratureTime U E 0 b ≤ P ∧
      ∃ n : ℕ, 0 < n ∧ P = (n : ℝ) * (4 * quadratureTime U E 0 b) := by
  have hperB : Function.Periodic (asymmPeriodicSol U E (-b) b) P := fun s ↦ by
    have := hper (s - quadratureTime U E 0 b); dsimp [symmPeriodicSol] at this
    rwa [show s - quadratureTime U E 0 b + P + quadratureTime U E 0 b = s + P by ring,
      show s - quadratureTime U E 0 b + quadratureTime U E 0 b = s by ring] at this
  have h := asymmPeriodicSol_least_period (by linarith) hUcont
    (symm_hint_all hUeven hint0) (symm_hlt_Ioo hUeven hlt) hP hperB
  rw [quadratureTime_even_symm hUeven hint0] at h
  rcases h with ⟨hle, n, hn, hPeq⟩; exact ⟨by linarith, n, hn, by linarith⟩

end SymmBasic

section SymmODE
variable {Q U : ℝ → ℝ} {E b : ℝ} (hb : 0 < b) (hU : ∀ x, HasDerivAt U (-2 * Q x) x)
  (hUeven : ∀ x, U (-x) = U x) (hlt : ∀ x ∈ Ico 0 b, U x < E) (hUb : U b = E) (hQb : Q b < 0)
include hb hU hUeven hlt hUb hQb

private lemma symm_well_hyp :
    (-b < b) ∧ (∀ x ∈ Ioo (-b) b, U x < E) ∧ U (-b) = E ∧ 0 < Q (-b) :=
  ⟨by linarith, symm_hlt_Ioo hUeven hlt, by rw [hUeven, hUb],
    by rw [odd_force_of_even_potential hU hUeven]; linarith⟩

/-- Every `symmPeriodicSol` is `C²` on all of `ℝ` and solves `w'' = Q (w)` globally. -/
theorem symmPeriodicSol_hasDerivAt (hQ : Continuous Q) (t : ℝ) :
    HasDerivAt (symmPeriodicSol U E b) (symmPeriodicSolDeriv U E b t) t ∧
      HasDerivAt (symmPeriodicSolDeriv U E b) (Q (symmPeriodicSol U E b t)) t := by
  obtain ⟨hyz, hlt', hUneg, hQneg⟩ := symm_well_hyp hb hU hUeven hlt hUb hQb
  obtain ⟨hd1, hd2⟩ := asymmPeriodicSol_hasDerivAt hyz hU hlt' hUneg hUb hQneg hQb hQ
    (t + quadratureTime U E 0 b)
  exact ⟨hasDerivAt_comp_add_const hd1, hasDerivAt_comp_add_const hd2⟩

/-- Unconditional phase-shift uniqueness for symmetric periodic wells (without assuming `Q` is
Lipschitz): every global solution of `v'' = Q (v)` with energy `E` entering `Icc (-b) b` stays
in `Icc (-b) b` for all time and equals a time-shift of `symmPeriodicSol U E b`. -/
theorem symmPeriodicSol_unique_shift {v v' : ℝ → ℝ} (hv : ∀ t, HasDerivAt v (v' t) t)
    (hv' : ∀ t, HasDerivAt v' (Q (v t)) t)
    {t₀ : ℝ} (hE₀ : (v' t₀) ^ 2 + U (v t₀) = E) (ht₀ : v t₀ ∈ Icc (-b) b) :
    (∀ t, v t ∈ Icc (-b) b) ∧ ∃ s : ℝ, ∀ t, v t = symmPeriodicSol U E b (t - s) := by
  obtain ⟨hyz, hlt', hUneg, hQneg⟩ := symm_well_hyp hb hU hUeven hlt hUb hQb
  obtain ⟨hmem, s, hs⟩ := asymmPeriodicSol_unique_shift hyz hU hlt' hUneg hUb hQneg hQb
    hv hv' hE₀ ht₀
  exact ⟨hmem, s + quadratureTime U E 0 b, fun t ↦ by
    rw [hs t, symmPeriodicSol, show t - (s + quadratureTime U E 0 b) + quadratureTime U E 0 b =
      t - s by ring]⟩

end SymmODE

/-! ### Section 6: Concrete non-vacuity witnesses -/

/-- Non-vacuity witness for `symmPeriodicSol`: harmonic oscillator `w'' = -w`, `U x = x ^ 2`. -/
theorem harmonicOscillator_symm_witness :
    let U : ℝ → ℝ := fun x ↦ x ^ 2; let Q : ℝ → ℝ := fun x ↦ -x
    (∀ t, HasDerivAt (symmPeriodicSol U 1 1) (symmPeriodicSolDeriv U 1 1 t) t ∧
      HasDerivAt (symmPeriodicSolDeriv U 1 1) (Q (symmPeriodicSol U 1 1 t)) t) ∧
      symmPeriodicSol U 1 1 0 = 0 := by
  have hU : ∀ x : ℝ, HasDerivAt (fun x : ℝ ↦ x ^ 2) (-2 * (-x)) x := fun x ↦ by
    simpa [mul_comm, neg_mul] using hasDerivAt_pow 2 x
  have hlt : ∀ x ∈ Ico (0 : ℝ) 1, x ^ 2 < 1 := fun x hx ↦ by nlinarith [hx.1, hx.2]
  have hint := intervalIntegrable_inv_sqrt_right_turning (by norm_num : (0 : ℝ) < 1) hU hlt
    (by norm_num) (by norm_num)
  exact ⟨symmPeriodicSol_hasDerivAt (by norm_num) hU (fun x ↦ neg_sq x)
      hlt (by norm_num) (by norm_num) continuous_neg,
    symmPeriodicSol_zero (by norm_num) (continuous_pow 2) (fun x ↦ neg_sq x) hlt hint⟩

/-- Non-vacuity witness for `asymmPeriodicSol`: shifted harmonic `w'' = -(w - 1)`. -/
theorem shiftedHarmonic_asymm_witness :
    let U : ℝ → ℝ := fun x ↦ (x - 1) ^ 2; let Q : ℝ → ℝ := fun x ↦ -(x - 1)
    (∀ t, HasDerivAt (asymmPeriodicSol U 1 0 2) (asymmPeriodicSolDeriv U 1 0 2 t) t ∧
      HasDerivAt (asymmPeriodicSolDeriv U 1 0 2) (Q (asymmPeriodicSol U 1 0 2 t)) t) ∧
      asymmPeriodicSol U 1 0 2 0 = 0 := by
  have hU : ∀ x : ℝ, HasDerivAt (fun x : ℝ ↦ (x - 1) ^ 2) (-2 * (-(x - 1))) x := fun x ↦ by
    have h := hasDerivAt_comp_sub_const (hasDerivAt_pow 2 (x - 1))
    rwa [show ((2 : ℕ) : ℝ) * (x - 1) ^ (2 - 1) = -2 * (-(x - 1)) by norm_num; ring] at h
  have hlt : ∀ x ∈ Ioo (0 : ℝ) 2, (x - 1) ^ 2 < 1 := fun x hx ↦ by nlinarith [hx.1, hx.2]
  have hint := intervalIntegrable_inv_sqrt_two_turning (by norm_num : (0 : ℝ) < 2) hU hlt
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨asymmPeriodicSol_hasDerivAt (by norm_num) hU hlt
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (continuous_id.sub continuous_const).neg,
    asymmPeriodicSol_zero (by norm_num) ((continuous_id.sub continuous_const).pow 2) hint hlt⟩

end ODE
