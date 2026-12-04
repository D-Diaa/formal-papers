/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedSolProps

import Mathlib.Analysis.MeanInequalities

/-!
# Moser Iteration and Negative-Power Caccioppoli Estimates

This module develops the Moser iteration engine and negative-power Caccioppoli inequalities for
clean nonnegative renormalized `p`-Laplace solutions (`CleanRenormalizedSol`).

## Main declarations

* `TauCeti.PDE.young_p_absorb`, `TauCeti.PDE.rpow_add_le_two_rpow`,
  `TauCeti.PDE.setLAverage_ball_mono_radius`, `TauCeti.PDE.tsupport_pow_le`,
  `TauCeti.PDE.hasCompactSupport_pow_of_ne_zero`, `TauCeti.PDE.sobolev_ball_mul_comp`,
  `TauCeti.PDE.integrableOn_inner_pLaplace_wdg`, `TauCeti.PDE.rpow_nat_pred_le_ceil_div`:
  elementary analytic, cutoff-support, and localized Sobolev helpers.
* `TauCeti.PDE.hasDerivAt_piecewise_lt`, `TauCeti.PDE.contDiff_piecewise_lt`: gluing lemmas for
  piecewise `C^1` scalar test functions.
* `TauCeti.PDE.subPosPow`, `TauCeti.PDE.negPowTest`, `TauCeti.PDE.logTest`,
  `TauCeti.PDE.posPowClamp` (and their `C^1` derivative and bound APIs): globally `C^1` scalar
  test primitives with globally bounded derivatives.
* `TauCeti.PDE.moser_iteration`: abstract `L^{γ₀} → L^∞` Moser iteration in `ℝ≥0∞` on concentric
  balls.
* `TauCeti.PDE.negPow_caccioppoli`: master negative-power Caccioppoli inequality for
  `v = T_k(u) - a + ε` against `η ^ Nat.ceil p` on balls `B(y, r₂) ⊆ Ω`.
-/

public section
noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

/-! ### 1. Elementary Analytic and Localized Sobolev Helpers -/

section ElementaryHelpers

variable {N : ℕ}

/-- Quantitative Young absorption inequality for `1 < p`:
`p * A^(p - 1) * B ≤ (c / 2) * A^p + (2 * (p - 1) / c)^(p - 1) * B^p`. -/
theorem young_p_absorb {p A B c : ℝ} (hp1 : 1 < p) (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c) :
    p * A ^ (p - 1) * B ≤ (c / 2) * A ^ p + (2 * (p - 1) / c) ^ (p - 1) * B ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp1' : 0 < p - 1 := sub_pos.mpr hp1
  have hr : (p / (p - 1)).HolderConjugate p := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [one_lt_div hp1']; linarith, ?_⟩
    field_simp [hp0.ne', hp1'.ne']
    ring
  set t : ℝ := (c / (2 * (p - 1))) ^ ((p - 1) / p)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  have hY := Real.young_inequality_of_nonneg (a := t * A ^ (p - 1)) (b := t⁻¹ * B)
    (mul_nonneg ht_pos.le (Real.rpow_nonneg hA _)) (mul_nonneg (inv_nonneg.mpr ht_pos.le) hB) hr
  have hLHS : (t * A ^ (p - 1)) * (t⁻¹ * B) = A ^ (p - 1) * B := by
    field_simp [ht_pos.ne']
  have h1 : (t * A ^ (p - 1)) ^ (p / (p - 1)) = (c / (2 * (p - 1))) * A ^ p := by
    rw [Real.mul_rpow ht_pos.le (Real.rpow_nonneg hA _),
      ← Real.rpow_mul (by positivity : 0 ≤ c / (2 * (p - 1))),
      ← Real.rpow_mul hA]
    have he1 : (p - 1) / p * (p / (p - 1)) = 1 := by field_simp [hp0.ne', hp1'.ne']
    have he2 : (p - 1) * (p / (p - 1)) = p := by field_simp [hp1'.ne']
    rw [he1, he2, Real.rpow_one]
  have h2 : (t⁻¹ * B) ^ p = (2 * (p - 1) / c) ^ (p - 1) * B ^ p := by
    rw [Real.mul_rpow (inv_nonneg.mpr ht_pos.le) hB, Real.inv_rpow ht_pos.le,
      ← Real.rpow_mul (by positivity : 0 ≤ c / (2 * (p - 1)))]
    have he3 : (p - 1) / p * p = p - 1 := by field_simp [hp0.ne']
    rw [he3, ← Real.inv_rpow (by positivity), inv_div]
  rw [hLHS, h1, h2] at hY
  have hmul := mul_le_mul_of_nonneg_left hY hp0.le
  have hc1 : p * ((c / (2 * (p - 1))) * A ^ p / (p / (p - 1))) = (c / 2) * A ^ p := by
    field_simp [hp0.ne', hp1'.ne']
  have hc2 : p * ((2 * (p - 1) / c) ^ (p - 1) * B ^ p / p) =
      (2 * (p - 1) / c) ^ (p - 1) * B ^ p := by
    field_simp [hp0.ne']
  calc p * A ^ (p - 1) * B = p * (A ^ (p - 1) * B) := by ring
    _ ≤ p * ((c / (2 * (p - 1))) * A ^ p / (p / (p - 1)) +
          (2 * (p - 1) / c) ^ (p - 1) * B ^ p / p) := hmul
    _ = (c / 2) * A ^ p + (2 * (p - 1) / c) ^ (p - 1) * B ^ p := by
        rw [mul_add, hc1, hc2]

/-- Elementary `p`-th power subadditivity `(a + b)^p ≤ 2^p * (a^p + b^p)` for `a, b ≥ 0`, `p ≥ 0`.
-/
theorem rpow_add_le_two_rpow {p a b : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have h1 : a + b ≤ 2 * max a b := by
    linarith [le_max_left a b, le_max_right a b]
  have hm : 0 ≤ max a b := ha.trans (le_max_left a b)
  calc (a + b) ^ p ≤ (2 * max a b) ^ p := Real.rpow_le_rpow (add_nonneg ha hb) h1 hp
    _ = 2 ^ p * (max a b) ^ p := Real.mul_rpow zero_le_two hm
    _ ≤ 2 ^ p * (a ^ p + b ^ p) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two p)
        rcases le_total a b with hab | hba
        · rw [max_eq_right hab]; linarith [Real.rpow_nonneg ha p]
        · rw [max_eq_left hba]; linarith [Real.rpow_nonneg hb p]

/-- Concentric-ball average monotonicity in `ℝ≥0∞`. -/
theorem setLAverage_ball_mono_radius {x₀ : EuclideanSpace ℝ (Fin N)} {ρ₁ ρ₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (h12 : ρ₁ ≤ ρ₂) (g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞) :
    ⨍⁻ x in Metric.ball x₀ ρ₁, g x ∂volume ≤
      ENNReal.ofReal ((ρ₂ / ρ₁) ^ N) * ⨍⁻ x in Metric.ball x₀ ρ₂, g x ∂volume := by
  have hρ₂ : 0 < ρ₂ := hρ₁.trans_le h12
  rw [setLAverage_eq, setLAverage_eq, volume_ball_eq_ofReal_pow x₀ hρ₁,
    volume_ball_eq_ofReal_pow x₀ hρ₂]
  have hpow1_ne0 : ENNReal.ofReal (ρ₁ ^ N) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hρ₁ N)).ne'
  have hpow2_ne0 : ENNReal.ofReal (ρ₂ ^ N) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hρ₂ N)).ne'
  have hratio : ENNReal.ofReal ((ρ₂ / ρ₁) ^ N) *
      (ENNReal.ofReal (ρ₂ ^ N) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹ =
      (ENNReal.ofReal (ρ₁ ^ N) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹ := by
    rw [ENNReal.mul_inv (Or.inl hpow2_ne0) (Or.inl ENNReal.ofReal_ne_top),
      ENNReal.mul_inv (Or.inl hpow1_ne0) (Or.inl ENNReal.ofReal_ne_top), ← mul_assoc]
    congr 1
    rw [← ENNReal.ofReal_inv_of_pos (pow_pos hρ₂ N), ← ENNReal.ofReal_inv_of_pos (pow_pos hρ₁ N),
      ← ENNReal.ofReal_mul (pow_nonneg (div_nonneg hρ₂.le hρ₁.le) N)]
    congr 1
    rw [div_pow]
    field_simp [(pow_pos hρ₁ N).ne', (pow_pos hρ₂ N).ne']
  rw [div_eq_mul_inv, div_eq_mul_inv]
  calc (∫⁻ x in Metric.ball x₀ ρ₁, g x ∂volume) *
        (ENNReal.ofReal (ρ₁ ^ N) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹
      ≤ (∫⁻ x in Metric.ball x₀ ρ₂, g x ∂volume) *
        (ENNReal.ofReal (ρ₁ ^ N) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹ :=
        mul_le_mul' (lintegral_mono_set (Metric.ball_subset_ball h12)) le_rfl
    _ = ENNReal.ofReal ((ρ₂ / ρ₁) ^ N) *
        ((∫⁻ x in Metric.ball x₀ ρ₂, g x ∂volume) *
          (ENNReal.ofReal (ρ₂ ^ N) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹) := by
        rw [← hratio]; ring

/-- For any nonzero natural exponent `n`, the topological support of `fun x ↦ η x ^ n` is
contained in `tsupport η`. -/
theorem tsupport_pow_le {α : Type*} [TopologicalSpace α] {η : α → ℝ} {n : ℕ} (hn : n ≠ 0) :
    tsupport (fun x ↦ η x ^ n) ⊆ tsupport η :=
  closure_mono <| Function.support_subset_iff'.mpr fun x hx ↦ by
    simp [Function.notMem_support.mp hx, zero_pow hn]

/-- Any nonzero natural power of a compactly supported real-valued function has compact support. -/
theorem hasCompactSupport_pow_of_ne_zero {α : Type*} [TopologicalSpace α] {η : α → ℝ}
    (hηc : HasCompactSupport η) {n : ℕ} (hn : n ≠ 0) :
    HasCompactSupport (fun x ↦ η x ^ n) :=
  hηc.comp_left (g := fun t : ℝ ↦ t ^ n) (zero_pow hn)

/-- Scale-invariant ball Sobolev inequality for `η * (Φ ∘ w)` where `Φ` is `C^1` with globally
bounded derivative (WITHOUT requiring `Φ 0 = 0`) and `tsupport η ⊆ Metric.ball x₀ r ∩ Ω`. -/
theorem sobolev_ball_mul_comp [NeZero N] {p : ℝ} (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin N))}, MeasurableSet Ω →
        ∀ {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ}, 0 < r →
          ∀ {w : EuclideanSpace ℝ (Fin N) → ℝ}
            {gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)},
            HasWeakDirichletGrad p Ω w gw →
            ∀ {η : EuclideanSpace ℝ (Fin N) → ℝ},
              ContDiff ℝ 1 η → HasCompactSupport η →
              tsupport η ⊆ Metric.ball x₀ r → tsupport η ⊆ Ω →
              ∀ {Φ : ℝ → ℝ}, ContDiff ℝ 1 Φ → ∀ {L : ℝ}, 0 ≤ L → (∀ t, |deriv Φ t| ≤ L) →
                (⨍⁻ x in Metric.ball x₀ r,
                    ‖η x * Φ (w x)‖ₑ ^ (sobolevGain N p * p) ∂volume) ^
                    (1 / (sobolevGain N p * p)) ≤
                  ENNReal.ofReal (C * r) *
                    (⨍⁻ x in Metric.ball x₀ r,
                      ‖Ω.indicator (fun x ↦
                        (η x * deriv Φ (w x)) • gw x + Φ (w x) • gradient η x) x‖ₑ ^ p
                        ∂volume) ^ (1 / p) := by
  obtain ⟨C, hC, hsob⟩ := sobolev_ball_mul_cutoff (N := N) hp1 hpN
  obtain ⟨_, _, hcut⟩ := exists_smooth_radial_cutoff N
  refine ⟨C, hC, fun {Ω} hΩm {x₀} {r} hr {w} {gw} hw {η} hη hηc hηB hηΩ {Φ} hΦ {L} hL hΦ' ↦ ?_⟩
  set u₁ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ η x * Φ (w x)
  set gu₁ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    Ω.indicator fun x ↦ (η x * deriv Φ (w x)) • gw x + Φ (w x) • gradient η x
  have hu₁_wdg : HasWeakDirichletGrad p Ω u₁ gu₁ := by
    simpa only [gu₁, smul_smul] using
      hw.mul_comp_contDiff_of_tsupport hp1.le hΩm hη hηc hηΩ hΦ hL hΦ'
  -- Find `r' < r` with `tsupport η ⊆ ball x₀ r'` so a smooth cutoff `ζ = 1` on `closedBall x₀ r'`
  -- satisfies `ζ * u₁ = u₁` and `∇ζ = 0` on `tsupport η`.
  have hr'_ex : ∃ r' : ℝ, 0 ≤ r' ∧ r' < r ∧ tsupport η ⊆ Metric.ball x₀ r' := by
    rcases (tsupport η).eq_empty_or_nonempty with hemp | hne
    · exact ⟨0, le_rfl, hr, by simp [hemp]⟩
    · have hcont : ContinuousOn (fun x ↦ dist x x₀) (tsupport η) :=
        (continuous_id.dist continuous_const).continuousOn
      obtain ⟨xmax, hxmax_mem, hxmax_max⟩ := hηc.exists_isMaxOn hne hcont
      have hdist_lt : dist xmax x₀ < r := Metric.mem_ball.mp (hηB hxmax_mem)
      refine ⟨(dist xmax x₀ + r) / 2, by linarith [dist_nonneg (x := xmax) (y := x₀)],
        by linarith, fun x hx ↦ Metric.mem_ball.mpr ?_⟩
      have hle : dist x x₀ ≤ dist xmax x₀ := hxmax_max hx
      linarith
  obtain ⟨r', hr'0, hr'lt, hη_r'⟩ := hr'_ex
  obtain ⟨ζ, hζ_sm, hζc, _, hζ_one, hζB, _⟩ := hcut x₀ hr'0 hr'lt
  have hζ_cd : ContDiff ℝ 1 ζ := hζ_sm.of_le (by simp)
  have hbound := hsob hΩm hr hu₁_wdg hζ_cd hζc hζB
  have hLHS : ∀ x, ζ x * u₁ x = η x * Φ (w x) := fun x ↦ by
    by_cases hx : x ∈ tsupport η
    · rw [hζ_one x (Metric.ball_subset_closedBall (hη_r' hx)), one_mul]
    · have h0 : η x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [u₁, h0]
  have hRHS : ∀ x, Ω.indicator (fun y ↦ ζ y • gu₁ y + u₁ y • gradient ζ y) x = gu₁ x := fun x ↦ by
    by_cases hxΩ : x ∈ Ω
    · simp only [indicator_of_mem hxΩ, gu₁]
      by_cases hx : x ∈ tsupport η
      · have hmem_open : x ∈ Metric.ball x₀ r' := hη_r' hx
        have hζ1 : ζ x = 1 := hζ_one x (Metric.ball_subset_closedBall hmem_open)
        have hgζ0 : gradient ζ x = 0 := by
          have hev : ζ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
            eventually_of_mem (Metric.isOpen_ball.mem_nhds hmem_open)
              fun y hy ↦ hζ_one y (Metric.ball_subset_closedBall hy)
          rw [gradient, hev.fderiv_eq, (hasFDerivAt_const (1 : ℝ) x).fderiv, map_zero]
        simp [hζ1, hgζ0]
      · have hη0 : η x = 0 := image_eq_zero_of_notMem_tsupport hx
        have hgη0 : gradient η x = 0 := by
          rw [gradient, image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_fderiv_subset ℝ h),
            map_zero]
        simp [u₁, hη0, hgη0]
    · simp [indicator_of_notMem hxΩ, gu₁]
  simpa [hLHS, hRHS] using hbound

end ElementaryHelpers

/-! ### 2. Piecewise `C^1` Test Function Primitives -/

section TestPrimitives

/-- Gluing lemma for `HasDerivAt` of a piecewise function `if t < c then f₁ t else f₂ t` whose
pieces match in value and derivative at `c`. -/
theorem hasDerivAt_piecewise_lt {c : ℝ} {f₁ f₂ d₁ d₂ : ℝ → ℝ}
    (hf1 : ∀ t ≤ c, HasDerivAt f₁ (d₁ t) t) (hf2 : ∀ t ≥ c, HasDerivAt f₂ (d₂ t) t)
    (hfeq : f₁ c = f₂ c) (hdeq : d₁ c = d₂ c) (t : ℝ) :
    HasDerivAt (fun s ↦ if s < c then f₁ s else f₂ s) (if t < c then d₁ t else d₂ t) t := by
  rcases lt_trichotomy t c with hlt | heq | hgt
  · simp only [hlt, ↓reduceIte]
    exact (hf1 t hlt.le).congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ by simp only [mem_Iio.mp hs, ↓reduceIte])
  · subst t
    simp only [lt_irrefl, ↓reduceIte]
    have hL : HasDerivWithinAt (fun s ↦ if s < c then f₁ s else f₂ s) (d₂ c) (Iic c) c := by
      have h1 := (hf1 c le_rfl).hasDerivWithinAt (s := Iic c)
      rw [hdeq] at h1
      exact h1.congr (fun s hs ↦ by
        rcases lt_or_eq_of_le (mem_Iic.mp hs) with h | rfl
        · simp only [h, ↓reduceIte]
        · simp only [lt_irrefl, ↓reduceIte, hfeq]) (by simp only [lt_irrefl, ↓reduceIte, hfeq])
    have hR : HasDerivWithinAt (fun s ↦ if s < c then f₁ s else f₂ s) (d₂ c) (Ici c) c :=
      ((hf2 c le_rfl).hasDerivWithinAt (s := Ici c)).congr (fun s hs ↦ by
        simp only [not_lt.mpr (mem_Ici.mp hs), ↓reduceIte]) (by simp only [lt_irrefl, ↓reduceIte])
    exact (hL.union hR).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · simp only [not_lt.mpr hgt.le, ↓reduceIte]
    exact (hf2 t hgt.le).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ by
        simp only [not_lt.mpr (mem_Ioi.mp hs).le, ↓reduceIte])

/-- Gluing lemma for `ContDiff ℝ 1` of a piecewise function `if t < c then f₁ t else f₂ t`. -/
theorem contDiff_piecewise_lt {c : ℝ} {f₁ f₂ d₁ d₂ : ℝ → ℝ}
    (hf1 : ∀ t ≤ c, HasDerivAt f₁ (d₁ t) t) (hf2 : ∀ t ≥ c, HasDerivAt f₂ (d₂ t) t)
    (hc1 : ContinuousOn d₁ (Iic c)) (hc2 : ContinuousOn d₂ (Ici c))
    (hfeq : f₁ c = f₂ c) (hdeq : d₁ c = d₂ c) :
    ContDiff ℝ 1 (fun s ↦ if s < c then f₁ s else f₂ s) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_piecewise_lt hf1 hf2 hfeq hdeq t).differentiableAt, ?_⟩
  have hderiv : deriv (fun s ↦ if s < c then f₁ s else f₂ s) =
      fun t ↦ if t < c then d₁ t else d₂ t :=
    funext fun t ↦ (hasDerivAt_piecewise_lt hf1 hf2 hfeq hdeq t).deriv
  rw [hderiv, continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t c with hlt | heq | hgt
  · exact ((hc1 t hlt.le).continuousAt (Iic_mem_nhds hlt)).congr
      (eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ by simp only [mem_Iio.mp hs, ↓reduceIte])
  · subst t
    have hL : ContinuousWithinAt (fun s ↦ if s < c then d₁ s else d₂ s) (Iic c) c :=
      (hc1 c (mem_Iic.mpr le_rfl)).congr (fun s hs ↦ by
        rcases lt_or_eq_of_le (mem_Iic.mp hs) with h | rfl
        · simp only [h, ↓reduceIte]
        · simp only [lt_irrefl, ↓reduceIte, hdeq]) (by simp only [lt_irrefl, ↓reduceIte, hdeq])
    have hR : ContinuousWithinAt (fun s ↦ if s < c then d₁ s else d₂ s) (Ici c) c :=
      (hc2 c (mem_Ici.mpr le_rfl)).congr (fun s hs ↦ by
        simp only [not_lt.mpr (mem_Ici.mp hs), ↓reduceIte]) (by simp only [lt_irrefl, ↓reduceIte])
    exact (hL.union hR).continuousAt (by rw [Iic_union_Ici]; exact univ_mem)
  · exact ((hc2 t hgt.le).continuousAt (Ici_mem_nhds hgt)).congr
      (eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ by
        simp only [not_lt.mpr (mem_Ioi.mp hs).le, ↓reduceIte])

/-- Global `C^1` subsolution test function equal to `(max (M - t) 0)^α` on `[0, ∞)` and extended
linearly for `t < 0`. -/
@[expose] def subPosPow (M α t : ℝ) : ℝ :=
  if t < 0 then M ^ α - α * M ^ (α - 1) * t
  else if t < M then (M - t) ^ α else 0

/-- Derivative of `subPosPow M α`. -/
@[expose] def subPosPowDeriv (M α t : ℝ) : ℝ :=
  if t < 0 then -(α * M ^ (α - 1))
  else if t < M then -(α * (M - t) ^ (α - 1)) else 0

/-- The subsolution test function `subPosPow M α` is everywhere nonnegative for `0 < M` and
`1 < α`. -/
theorem subPosPow_nonneg {M α : ℝ} (hM : 0 < M) (hα : 1 < α) (t : ℝ) :
    0 ≤ subPosPow M α t := by
  unfold subPosPow; split_ifs with h1 h2
  · have hα0 : 0 < α := zero_lt_one.trans hα
    have hMp : 0 ≤ M ^ α := Real.rpow_nonneg hM.le α
    have hMd : 0 ≤ α * M ^ (α - 1) * (-t) :=
      mul_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg hM.le _)) (by linarith)
    linarith
  · exact Real.rpow_nonneg (by linarith) α
  · exact le_rfl

/-- On `[0, ∞)`, `subPosPow M α t` agrees with `(max (M - t) 0) ^ α` for `1 < α`. -/
theorem subPosPow_eq_of_nonneg {M α t : ℝ} (hα : 1 < α) (ht : 0 ≤ t) :
    subPosPow M α t = (max (M - t) 0) ^ α := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  unfold subPosPow
  simp only [not_lt.mpr ht, ↓reduceIte]
  split_ifs with hM
  · rw [max_eq_left (by linarith)]
  · rw [max_eq_right (by linarith), Real.zero_rpow hα0.ne']

/-- Value of `subPosPow M α` at `0`: `subPosPow M α 0 = M ^ α` for `0 ≤ M` and `1 < α`. -/
@[simp]
theorem subPosPow_zero {M α : ℝ} (hM : 0 ≤ M) (hα : 1 < α) :
    subPosPow M α 0 = M ^ α := by
  rw [subPosPow_eq_of_nonneg hα le_rfl, sub_zero, max_eq_left hM]

/-- Pointwise upper bound on `subPosPow M α t` when `|t| ≤ m` (`0 < M`, `1 < α`, `0 ≤ m`). -/
theorem subPosPow_le_of_abs_le {M α m t : ℝ} (hM : 0 < M) (hα : 1 < α)
    (hm : 0 ≤ m) (ht : |t| ≤ m) :
    subPosPow M α t ≤ M ^ α + α * M ^ (α - 1) * m := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  unfold subPosPow; split_ifs with h1 h2
  · have hneg : -t ≤ m := (neg_le_abs _).trans ht
    have hpos : 0 ≤ α * M ^ (α - 1) := by positivity
    nlinarith
  · have : (M - t) ^ α ≤ M ^ α :=
      Real.rpow_le_rpow (by linarith) (by linarith) hα0.le
    have : 0 ≤ α * M ^ (α - 1) * m := by positivity
    linarith
  · positivity

/-- On `[0, ∞)`, `subPosPowDeriv M α t` equals `-(α * (max (M - t) 0) ^ (α - 1))` for
`1 < α`. -/
theorem subPosPowDeriv_eq_of_nonneg {M α t : ℝ} (hα : 1 < α) (ht : 0 ≤ t) :
    subPosPowDeriv M α t = -(α * (max (M - t) 0) ^ (α - 1)) := by
  unfold subPosPowDeriv
  simp only [not_lt.mpr ht, ↓reduceIte]
  split_ifs with hlt
  · rw [max_eq_left (by linarith)]
  · rw [max_eq_right (by linarith), Real.zero_rpow (sub_pos.mpr hα).ne', mul_zero, neg_zero]

private theorem hasDerivAt_subPosPowTail {M α : ℝ} (hα : 1 < α) (t : ℝ) :
    HasDerivAt (fun s ↦ if s < M then (M - s) ^ α else 0)
      (if t < M then -(α * (M - t) ^ (α - 1)) else 0) t := by
  refine hasDerivAt_piecewise_lt (c := M)
    (f₁ := fun s ↦ (M - s) ^ α) (f₂ := fun _ ↦ 0)
    (d₁ := fun s ↦ -(α * (M - s) ^ (α - 1))) (d₂ := fun _ ↦ 0)
    (fun s _ ↦ ?_) (fun s _ ↦ hasDerivAt_const s 0) ?_ ?_ t
  · have h1 : HasDerivAt (fun r : ℝ ↦ M - r) (-1) s := (hasDerivAt_id' s).const_sub M
    have h2 : HasDerivAt (fun y : ℝ ↦ y ^ α) (α * (M - s) ^ (α - 1)) (M - s) :=
      Real.hasDerivAt_rpow_const (Or.inr hα.le)
    have hcomp := h2.comp s h1
    rw [mul_neg_one] at hcomp
    exact hcomp
  · rw [sub_self, Real.zero_rpow (zero_lt_one.trans hα).ne']
  · rw [sub_self, Real.zero_rpow (sub_pos.mpr hα).ne', mul_zero, neg_zero]

private theorem contDiff_subPosPowTail {M α : ℝ} (hα : 1 < α) :
    ContDiff ℝ 1 (fun s ↦ if s < M then (M - s) ^ α else 0) := by
  refine contDiff_piecewise_lt (c := M)
    (f₁ := fun s ↦ (M - s) ^ α) (f₂ := fun _ ↦ 0)
    (d₁ := fun s ↦ -(α * (M - s) ^ (α - 1))) (d₂ := fun _ ↦ 0)
    (fun s _ ↦ ?_) (fun s _ ↦ hasDerivAt_const s 0) ?_ continuousOn_const ?_ ?_
  · have h1 : HasDerivAt (fun r : ℝ ↦ M - r) (-1) s := (hasDerivAt_id' s).const_sub M
    have h2 : HasDerivAt (fun y : ℝ ↦ y ^ α) (α * (M - s) ^ (α - 1)) (M - s) :=
      Real.hasDerivAt_rpow_const (Or.inr hα.le)
    have hcomp := h2.comp s h1
    rw [mul_neg_one] at hcomp
    exact hcomp
  · exact (continuous_const.mul ((continuous_const.sub continuous_id).rpow_const
      fun _ ↦ Or.inr (sub_pos.mpr hα).le)).neg.continuousOn
  · rw [sub_self, Real.zero_rpow (zero_lt_one.trans hα).ne']
  · rw [sub_self, Real.zero_rpow (sub_pos.mpr hα).ne', mul_zero, neg_zero]

/-- For `0 < M` and `1 < α`, `subPosPow M α` has derivative `subPosPowDeriv M α t` at every
`t : ℝ`. -/
theorem hasDerivAt_subPosPow {M α : ℝ} (hM : 0 < M) (hα : 1 < α) (t : ℝ) :
    HasDerivAt (subPosPow M α) (subPosPowDeriv M α t) t := by
  unfold subPosPow subPosPowDeriv
  have h1 : ∀ s ≤ (0 : ℝ), HasDerivAt (fun r ↦ M ^ α - α * M ^ (α - 1) * r)
      (-(α * M ^ (α - 1))) s := fun s _ ↦ by
    have hd := ((hasDerivAt_id' s).const_mul (α * M ^ (α - 1))).const_sub (M ^ α)
    rwa [mul_one] at hd
  exact hasDerivAt_piecewise_lt (c := 0) h1 (fun s _ ↦ hasDerivAt_subPosPowTail hα s)
    (by simp [hM]) (by simp [hM]) t

/-- For `0 < M` and `1 < α`, `subPosPow M α` is globally `C^1` on `ℝ`. -/
theorem contDiff_subPosPow {M α : ℝ} (hM : 0 < M) (hα : 1 < α) :
    ContDiff ℝ 1 (subPosPow M α) := by
  unfold subPosPow
  have h1 : ∀ s ≤ (0 : ℝ), HasDerivAt (fun r ↦ M ^ α - α * M ^ (α - 1) * r)
      (-(α * M ^ (α - 1))) s := fun s _ ↦ by
    have hd := ((hasDerivAt_id' s).const_mul (α * M ^ (α - 1))).const_sub (M ^ α)
    rwa [mul_one] at hd
  have hcont_tail : Continuous (fun s ↦ if s < M then -(α * (M - s) ^ (α - 1)) else 0) := by
    have heq : deriv (fun s ↦ if s < M then (M - s) ^ α else 0) =
        fun s ↦ if s < M then -(α * (M - s) ^ (α - 1)) else 0 :=
      funext fun s ↦ (hasDerivAt_subPosPowTail hα s).deriv
    rw [← heq]
    exact (contDiff_subPosPowTail hα).continuous_deriv le_rfl
  exact contDiff_piecewise_lt (c := 0) h1 (fun s _ ↦ hasDerivAt_subPosPowTail hα s)
    continuousOn_const hcont_tail.continuousOn (by simp [hM]) (by simp [hM])

/-- Global Lipschitz derivative bound `|deriv (subPosPow M α) t| ≤ α * M ^ (α - 1)` for `0 < M`
and `1 < α`. -/
theorem abs_deriv_subPosPow_le {M α : ℝ} (hM : 0 < M) (hα : 1 < α) (t : ℝ) :
    |deriv (subPosPow M α) t| ≤ α * M ^ (α - 1) := by
  rw [(hasDerivAt_subPosPow hM hα t).deriv]
  have hα0 : 0 < α := zero_lt_one.trans hα
  unfold subPosPowDeriv; split_ifs with h1 h2
  · rw [abs_neg, abs_of_nonneg (by positivity)]
  · rw [abs_neg, abs_of_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg (by linarith) _))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith) (by linarith) (sub_pos.mpr hα).le) hα0.le
  · rw [abs_zero]; positivity

/-- Global `C^1` negative-power test function equal to `(t - a + ε)^(-β)` for `t ≥ a` and extended
linearly for `t < a`. -/
@[expose] def negPowTest (a ε β t : ℝ) : ℝ :=
  if t < a then ε ^ (-β) - β * ε ^ (-β - 1) * (t - a) else (t - a + ε) ^ (-β)

/-- Derivative of `negPowTest a ε β`. -/
@[expose] def negPowTestDeriv (a ε β t : ℝ) : ℝ :=
  if t < a then -(β * ε ^ (-β - 1)) else -(β * (t - a + ε) ^ (-β - 1))

/-- The negative-power test function `negPowTest a ε β` is everywhere strictly positive for
`0 < ε` and `0 < β`. -/
theorem negPowTest_pos {a ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β) (t : ℝ) :
    0 < negPowTest a ε β t := by
  unfold negPowTest; split_ifs with h
  · have h1 : 0 < ε ^ (-β) := Real.rpow_pos_of_pos hε (-β)
    have h2 : 0 ≤ β * ε ^ (-β - 1) * (a - t) :=
      mul_nonneg (mul_nonneg hβ.le (Real.rpow_nonneg hε.le _)) (by linarith)
    linarith
  · exact Real.rpow_pos_of_pos (by linarith) (-β)

/-- For `a ≤ t`, `negPowTest a ε β t` agrees with `(t - a + ε) ^ (-β)`. -/
theorem negPowTest_eq_of_ge {a ε β t : ℝ} (ht : a ≤ t) :
    negPowTest a ε β t = (t - a + ε) ^ (-β) := by
  unfold negPowTest; simp only [not_lt.mpr ht, ↓reduceIte]

/-- For `0 < ε`, `negPowTest a ε β` has derivative `negPowTestDeriv a ε β t` at every
`t : ℝ`. -/
theorem hasDerivAt_negPowTest {a ε β : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (negPowTest a ε β) (negPowTestDeriv a ε β t) t := by
  refine hasDerivAt_piecewise_lt (c := a)
    (f₁ := fun s ↦ ε ^ (-β) - β * ε ^ (-β - 1) * (s - a)) (f₂ := fun s ↦ (s - a + ε) ^ (-β))
    (d₁ := fun _ ↦ -(β * ε ^ (-β - 1))) (d₂ := fun s ↦ -(β * (s - a + ε) ^ (-β - 1)))
    (fun s _ ↦ ?_) (fun s hs ↦ ?_) (by simp) (by simp) t
  · have hd := (((hasDerivAt_id' s).sub_const a).const_mul (β * ε ^ (-β - 1))).const_sub (ε ^ (-β))
    rwa [mul_one] at hd
  · have hpos : 0 < s - a + ε := by linarith
    have h1 : HasDerivAt (fun r : ℝ ↦ r - a + ε) 1 s := ((hasDerivAt_id' s).sub_const a).add_const ε
    have h2 : HasDerivAt (fun y : ℝ ↦ y ^ (-β)) ((-β) * (s - a + ε) ^ (-β - 1)) (s - a + ε) :=
      Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
    have hcomp := h2.comp s h1
    rw [mul_one, neg_mul] at hcomp
    exact hcomp

/-- For `0 < ε` and `a ≤ t`, `deriv (negPowTest a ε β) t = -(β * (t - a + ε) ^ (-β - 1))`. -/
theorem deriv_negPowTest_eq_of_ge {a ε β t : ℝ} (hε : 0 < ε) (ht : a ≤ t) :
    deriv (negPowTest a ε β) t = -(β * (t - a + ε) ^ (-β - 1)) := by
  rw [(hasDerivAt_negPowTest hε t).deriv]
  unfold negPowTestDeriv
  simp only [not_lt.mpr ht, ↓reduceIte]

/-- For `0 < ε`, `negPowTest a ε β` is globally `C^1` on `ℝ`. -/
theorem contDiff_negPowTest {a ε β : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (negPowTest a ε β) := by
  refine contDiff_piecewise_lt (c := a)
    (f₁ := fun s ↦ ε ^ (-β) - β * ε ^ (-β - 1) * (s - a)) (f₂ := fun s ↦ (s - a + ε) ^ (-β))
    (d₁ := fun _ ↦ -(β * ε ^ (-β - 1))) (d₂ := fun s ↦ -(β * (s - a + ε) ^ (-β - 1)))
    (fun s _ ↦ ?_) (fun s hs ↦ ?_) continuousOn_const ?_ (by simp) (by simp)
  · have hd := (((hasDerivAt_id' s).sub_const a).const_mul (β * ε ^ (-β - 1))).const_sub (ε ^ (-β))
    rwa [mul_one] at hd
  · have hpos : 0 < s - a + ε := by linarith
    have h1 : HasDerivAt (fun r : ℝ ↦ r - a + ε) 1 s := ((hasDerivAt_id' s).sub_const a).add_const ε
    have h2 : HasDerivAt (fun y : ℝ ↦ y ^ (-β)) ((-β) * (s - a + ε) ^ (-β - 1)) (s - a + ε) :=
      Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
    have hcomp := h2.comp s h1
    rw [mul_one, neg_mul] at hcomp
    exact hcomp
  · intro s hs
    have hpos : 0 < s - a + ε := by linarith [mem_Ici.mp hs]
    exact ((continuousAt_const.mul
      ((((continuousAt_id.sub continuousAt_const).add continuousAt_const)).rpow_const
        (Or.inl hpos.ne'))).neg).continuousWithinAt

/-- Global derivative bound `|deriv (negPowTest a ε β) t| ≤ β * ε ^ (-β - 1)` for `0 < ε` and
`0 < β`. -/
theorem abs_deriv_negPowTest_le {a ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β) (t : ℝ) :
    |deriv (negPowTest a ε β) t| ≤ β * ε ^ (-β - 1) := by
  rw [(hasDerivAt_negPowTest hε t).deriv]
  unfold negPowTestDeriv; split_ifs with h
  · rw [abs_neg, abs_of_nonneg (mul_nonneg hβ.le (Real.rpow_nonneg hε.le _))]
  · have hge : ε ≤ t - a + ε := by linarith
    rw [abs_neg, abs_of_nonneg (mul_nonneg hβ.le (Real.rpow_nonneg (hε.le.trans hge) _))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hε hge (by linarith)) hβ.le

/-- Global `C^1` logarithm test function equal to `Real.log (t - a + ε)` for `t ≥ a`. -/
@[expose] def logTest (a ε t : ℝ) : ℝ :=
  if t < a then Real.log ε + ε⁻¹ * (t - a) else Real.log (t - a + ε)

/-- Derivative of `logTest a ε`. -/
@[expose] def logTestDeriv (a ε t : ℝ) : ℝ :=
  if t < a then ε⁻¹ else (t - a + ε)⁻¹

/-- For `a ≤ t`, `logTest a ε t` agrees with `Real.log (t - a + ε)`. -/
theorem logTest_eq_of_ge {a ε t : ℝ} (ht : a ≤ t) :
    logTest a ε t = Real.log (t - a + ε) := by
  unfold logTest; simp only [not_lt.mpr ht, ↓reduceIte]

/-- For `0 < ε`, `logTest a ε` has derivative `logTestDeriv a ε t` at every `t : ℝ`. -/
theorem hasDerivAt_logTest {a ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (logTest a ε) (logTestDeriv a ε t) t := by
  refine hasDerivAt_piecewise_lt (c := a)
    (f₁ := fun s ↦ Real.log ε + ε⁻¹ * (s - a)) (f₂ := fun s ↦ Real.log (s - a + ε))
    (d₁ := fun _ ↦ ε⁻¹) (d₂ := fun s ↦ (s - a + ε)⁻¹)
    (fun s _ ↦ ?_) (fun s hs ↦ ?_) (by simp) (by simp) t
  · have hd := (((hasDerivAt_id' s).sub_const a).const_mul ε⁻¹).const_add (Real.log ε)
    rwa [mul_one] at hd
  · have hpos : 0 < s - a + ε := by linarith
    have h1 : HasDerivAt (fun r : ℝ ↦ r - a + ε) 1 s := ((hasDerivAt_id' s).sub_const a).add_const ε
    have hcomp := (Real.hasDerivAt_log hpos.ne').comp s h1
    rwa [mul_one] at hcomp

/-- For `0 < ε` and `a ≤ t`, `deriv (logTest a ε) t = (t - a + ε)⁻¹`. -/
theorem deriv_logTest_eq_of_ge {a ε t : ℝ} (hε : 0 < ε) (ht : a ≤ t) :
    deriv (logTest a ε) t = (t - a + ε)⁻¹ := by
  rw [(hasDerivAt_logTest hε t).deriv]
  unfold logTestDeriv
  simp only [not_lt.mpr ht, ↓reduceIte]

/-- For `0 < ε`, `logTest a ε` is globally `C^1` on `ℝ`. -/
theorem contDiff_logTest {a ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (logTest a ε) := by
  refine contDiff_piecewise_lt (c := a)
    (f₁ := fun s ↦ Real.log ε + ε⁻¹ * (s - a)) (f₂ := fun s ↦ Real.log (s - a + ε))
    (d₁ := fun _ ↦ ε⁻¹) (d₂ := fun s ↦ (s - a + ε)⁻¹)
    (fun s _ ↦ ?_) (fun s hs ↦ ?_) continuousOn_const ?_ (by simp) (by simp)
  · have hd := (((hasDerivAt_id' s).sub_const a).const_mul ε⁻¹).const_add (Real.log ε)
    rwa [mul_one] at hd
  · have hpos : 0 < s - a + ε := by linarith
    have h1 : HasDerivAt (fun r : ℝ ↦ r - a + ε) 1 s := ((hasDerivAt_id' s).sub_const a).add_const ε
    have hcomp := (Real.hasDerivAt_log hpos.ne').comp s h1
    rwa [mul_one] at hcomp
  · intro s hs
    have hpos : 0 < s - a + ε := by linarith [mem_Ici.mp hs]
    exact (((continuousAt_id.sub continuousAt_const).add continuousAt_const).inv₀
      hpos.ne').continuousWithinAt

/-- Global derivative bound `|deriv (logTest a ε) t| ≤ ε⁻¹` for `0 < ε`. -/
theorem abs_deriv_logTest_le {a ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    |deriv (logTest a ε) t| ≤ ε⁻¹ := by
  rw [(hasDerivAt_logTest hε t).deriv]
  unfold logTestDeriv; split_ifs with h
  · rw [abs_of_pos (inv_pos.mpr hε)]
  · have hge : ε ≤ t - a + ε := by linarith
    rw [abs_of_pos (inv_pos.mpr (hε.trans_le hge))]
    exact inv_anti₀ hε hge

/-- Global `C^1` positive-power function equal to `(t - a + ε)^γ` on `[a, k]` and extended
linearly outside `[a, k]` so its derivative is globally bounded on `ℝ` for every `γ > 0`. -/
@[expose] def posPowClamp (a k ε γ t : ℝ) : ℝ :=
  if t < a then ε ^ γ + γ * ε ^ (γ - 1) * (t - a)
  else if t < k then (t - a + ε) ^ γ
  else (k - a + ε) ^ γ + γ * (k - a + ε) ^ (γ - 1) * (t - k)

/-- Derivative of `posPowClamp a k ε γ`. -/
@[expose] def posPowClampDeriv (a k ε γ t : ℝ) : ℝ :=
  if t < a then γ * ε ^ (γ - 1)
  else if t < k then γ * (t - a + ε) ^ (γ - 1)
  else γ * (k - a + ε) ^ (γ - 1)

/-- On `[a, k]`, `posPowClamp a k ε γ t` agrees with `(t - a + ε) ^ γ`. -/
theorem posPowClamp_eq_of_mem {a k ε γ t : ℝ} (ha : a ≤ t) (hk : t ≤ k) :
    posPowClamp a k ε γ t = (t - a + ε) ^ γ := by
  unfold posPowClamp
  simp only [not_lt.mpr ha, ↓reduceIte]
  rcases lt_or_eq_of_le hk with hlt | rfl
  · simp only [hlt, ↓reduceIte]
  · simp only [lt_irrefl, ↓reduceIte, sub_self, mul_zero, add_zero]

private theorem hasDerivAt_posPowClampRight {a k ε γ : ℝ} (hak : a < k) (hε : 0 < ε)
    {t : ℝ} (ht : a ≤ t) :
    HasDerivAt (fun s ↦ if s < k then (s - a + ε) ^ γ
        else (k - a + ε) ^ γ + γ * (k - a + ε) ^ (γ - 1) * (s - k))
      (if t < k then γ * (t - a + ε) ^ (γ - 1) else γ * (k - a + ε) ^ (γ - 1)) t := by
  rcases lt_trichotomy t k with hlt | heq | hgt
  · simp only [hlt, ↓reduceIte]
    have hpos : 0 < t - a + ε := by linarith
    have h1 : HasDerivAt (fun r : ℝ ↦ r - a + ε) 1 t := ((hasDerivAt_id' t).sub_const a).add_const ε
    have h2 : HasDerivAt (fun y : ℝ ↦ y ^ γ) (γ * (t - a + ε) ^ (γ - 1)) (t - a + ε) :=
      Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
    have hcomp := h2.comp t h1
    rw [mul_one] at hcomp
    exact hcomp.congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ by
        simp only [mem_Iio.mp hs, ↓reduceIte, Function.comp_apply])
  · subst t
    simp only [lt_irrefl, ↓reduceIte]
    have hpos : 0 < k - a + ε := by linarith
    have h1 : HasDerivAt (fun r : ℝ ↦ r - a + ε) 1 k := ((hasDerivAt_id' k).sub_const a).add_const ε
    have h2 : HasDerivAt (fun y : ℝ ↦ y ^ γ) (γ * (k - a + ε) ^ (γ - 1)) (k - a + ε) :=
      Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
    have hcomp := h2.comp k h1
    rw [mul_one] at hcomp
    have hL : HasDerivWithinAt (fun s ↦ if s < k then (s - a + ε) ^ γ
        else (k - a + ε) ^ γ + γ * (k - a + ε) ^ (γ - 1) * (s - k))
        (γ * (k - a + ε) ^ (γ - 1)) (Iic k) k :=
      (hcomp.hasDerivWithinAt (s := Iic k)).congr (fun s hs ↦ by
        rcases lt_or_eq_of_le (mem_Iic.mp hs) with h | rfl
        · simp only [h, ↓reduceIte, Function.comp_apply]
        · simp only [lt_irrefl, ↓reduceIte, sub_self, mul_zero, add_zero, Function.comp_apply])
        (by simp)
    have h3 : HasDerivAt (fun s : ℝ ↦ (k - a + ε) ^ γ + γ * (k - a + ε) ^ (γ - 1) * (s - k))
        (γ * (k - a + ε) ^ (γ - 1)) k := by
      have hd := (((hasDerivAt_id' k).sub_const k).const_mul
        (γ * (k - a + ε) ^ (γ - 1))).const_add ((k - a + ε) ^ γ)
      rwa [mul_one] at hd
    have hR : HasDerivWithinAt (fun s ↦ if s < k then (s - a + ε) ^ γ
        else (k - a + ε) ^ γ + γ * (k - a + ε) ^ (γ - 1) * (s - k))
        (γ * (k - a + ε) ^ (γ - 1)) (Ici k) k :=
      (h3.hasDerivWithinAt (s := Ici k)).congr (fun s hs ↦ by
        simp only [not_lt.mpr (mem_Ici.mp hs), ↓reduceIte]) (by simp)
    exact (hL.union hR).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · simp only [not_lt.mpr hgt.le, ↓reduceIte]
    have h3 : HasDerivAt (fun s : ℝ ↦ (k - a + ε) ^ γ + γ * (k - a + ε) ^ (γ - 1) * (s - k))
        (γ * (k - a + ε) ^ (γ - 1)) t := by
      have hd := (((hasDerivAt_id' t).sub_const k).const_mul
        (γ * (k - a + ε) ^ (γ - 1))).const_add ((k - a + ε) ^ γ)
      rwa [mul_one] at hd
    exact h3.congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ by
        simp only [not_lt.mpr (mem_Ioi.mp hs).le, ↓reduceIte])

/-- For `a < k` and `0 < ε`, `posPowClamp a k ε γ` has derivative `posPowClampDeriv a k ε γ t`
at every `t : ℝ`. -/
theorem hasDerivAt_posPowClamp {a k ε γ : ℝ} (hak : a < k) (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (posPowClamp a k ε γ) (posPowClampDeriv a k ε γ t) t := by
  refine hasDerivAt_piecewise_lt (c := a)
    (f₁ := fun s ↦ ε ^ γ + γ * ε ^ (γ - 1) * (s - a))
    (f₂ := fun s ↦ if s < k then (s - a + ε) ^ γ
      else (k - a + ε) ^ γ + γ * (k - a + ε) ^ (γ - 1) * (s - k))
    (d₁ := fun _ ↦ γ * ε ^ (γ - 1))
    (d₂ := fun s ↦ if s < k then γ * (s - a + ε) ^ (γ - 1) else γ * (k - a + ε) ^ (γ - 1))
    (fun s _ ↦ ?_) (fun s hs ↦ hasDerivAt_posPowClampRight hak hε hs)
    (by simp [hak]) (by simp [hak]) t
  have hd := (((hasDerivAt_id' s).sub_const a).const_mul (γ * ε ^ (γ - 1))).const_add (ε ^ γ)
  rwa [mul_one] at hd

/-- For `a < k`, `0 < ε`, and `t ∈ [a, k]`,
`deriv (posPowClamp a k ε γ) t = γ * (t - a + ε) ^ (γ - 1)`. -/
theorem deriv_posPowClamp_eq_of_mem {a k ε γ t : ℝ} (hak : a < k) (hε : 0 < ε)
    (ha : a ≤ t) (hk : t ≤ k) :
    deriv (posPowClamp a k ε γ) t = γ * (t - a + ε) ^ (γ - 1) := by
  rw [(hasDerivAt_posPowClamp hak hε t).deriv]
  unfold posPowClampDeriv
  simp only [not_lt.mpr ha, ↓reduceIte]
  rcases lt_or_eq_of_le hk with hlt | rfl
  · simp only [hlt, ↓reduceIte]
  · simp only [lt_irrefl, ↓reduceIte]

/-- For `a < k` and `0 < ε`, `posPowClamp a k ε γ` is globally `C^1` on `ℝ`. -/
theorem contDiff_posPowClamp {a k ε γ : ℝ} (hak : a < k) (hε : 0 < ε) :
    ContDiff ℝ 1 (posPowClamp a k ε γ) := by
  refine contDiff_piecewise_lt (c := a)
    (f₁ := fun s ↦ ε ^ γ + γ * ε ^ (γ - 1) * (s - a))
    (f₂ := fun s ↦ if s < k then (s - a + ε) ^ γ
      else (k - a + ε) ^ γ + γ * (k - a + ε) ^ (γ - 1) * (s - k))
    (d₁ := fun _ ↦ γ * ε ^ (γ - 1))
    (d₂ := fun s ↦ if s < k then γ * (s - a + ε) ^ (γ - 1) else γ * (k - a + ε) ^ (γ - 1))
    (fun s _ ↦ ?_) (fun s hs ↦ hasDerivAt_posPowClampRight hak hε hs) continuousOn_const ?_
    (by simp [hak]) (by simp [hak])
  · have hd := (((hasDerivAt_id' s).sub_const a).const_mul (γ * ε ^ (γ - 1))).const_add (ε ^ γ)
    rwa [mul_one] at hd
  · intro t ht
    have hta : a ≤ t := mem_Ici.mp ht
    rcases lt_trichotomy t k with hlt | heq | hgt
    · have hpos : 0 < t - a + ε := by linarith
      have hc : ContinuousAt (fun s : ℝ ↦ γ * (s - a + ε) ^ (γ - 1)) t :=
        continuousAt_const.mul
          (((continuousAt_id.sub continuousAt_const).add continuousAt_const).rpow_const
            (Or.inl hpos.ne'))
      exact (hc.congr (eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ by
        simp only [mem_Iio.mp hs, ↓reduceIte])).continuousWithinAt
    · subst t
      have hpos : 0 < k - a + ε := by linarith
      have hc : ContinuousAt (fun s : ℝ ↦ γ * (s - a + ε) ^ (γ - 1)) k :=
        continuousAt_const.mul
          (((continuousAt_id.sub continuousAt_const).add continuousAt_const).rpow_const
            (Or.inl hpos.ne'))
      have hL : ContinuousWithinAt
          (fun s ↦ if s < k then γ * (s - a + ε) ^ (γ - 1) else γ * (k - a + ε) ^ (γ - 1))
          (Iic k) k :=
        hc.continuousWithinAt.congr (fun s hs ↦ by
          rcases lt_or_eq_of_le (mem_Iic.mp hs) with h | rfl
          · simp only [h, ↓reduceIte]
          · simp only [lt_irrefl, ↓reduceIte]) (by simp)
      have hR : ContinuousWithinAt
          (fun s ↦ if s < k then γ * (s - a + ε) ^ (γ - 1) else γ * (k - a + ε) ^ (γ - 1))
          (Ici k) k :=
        (continuousWithinAt_const (b := γ * (k - a + ε) ^ (γ - 1))).congr (fun s hs ↦ by
          simp only [not_lt.mpr (mem_Ici.mp hs), ↓reduceIte]) (by simp)
      exact ((hL.union hR).continuousAt (by rw [Iic_union_Ici]; exact univ_mem)).continuousWithinAt
    · exact ((continuousAt_const (y := γ * (k - a + ε) ^ (γ - 1))).congr
        (eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ by
          simp only [not_lt.mpr (mem_Ioi.mp hs).le, ↓reduceIte])).continuousWithinAt

/-- Global derivative bound
`|deriv (posPowClamp a k ε γ) t| ≤ γ * max (ε ^ (γ - 1)) ((k - a + ε) ^ (γ - 1))` for `a < k`,
`0 < ε`, and `0 < γ`. -/
theorem abs_deriv_posPowClamp_le {a k ε γ : ℝ} (hak : a < k) (hε : 0 < ε) (hγ : 0 < γ) (t : ℝ) :
    |deriv (posPowClamp a k ε γ) t| ≤ γ * max (ε ^ (γ - 1)) ((k - a + ε) ^ (γ - 1)) := by
  rw [(hasDerivAt_posPowClamp hak hε t).deriv]
  unfold posPowClampDeriv; split_ifs with h1 h2
  · rw [abs_of_nonneg (mul_nonneg hγ.le (Real.rpow_nonneg hε.le _))]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hγ.le
  · have hlo : ε ≤ t - a + ε := by linarith
    have hhi : t - a + ε ≤ k - a + ε := by linarith
    rw [abs_of_nonneg (mul_nonneg hγ.le (Real.rpow_nonneg (hε.le.trans hlo) _))]
    refine mul_le_mul_of_nonneg_left ?_ hγ.le
    rcases le_or_gt 0 (γ - 1) with hg | hg
    · exact (Real.rpow_le_rpow (hε.le.trans hlo) hhi hg).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hε hlo hg.le).trans (le_max_left _ _)
  · rw [abs_of_nonneg (mul_nonneg hγ.le (Real.rpow_nonneg (by linarith) _))]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hγ.le

end TestPrimitives

/-! ### 3. Abstract Moser `L^γ → L^∞` Iteration -/

section MoserIteration

variable {N : ℕ}

private lemma geom_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, r ^ j ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rw [le_div_iff₀ h1r]
  have hmul : (∑ j ∈ Finset.range n, r ^ j) * (1 - r) = 1 - r ^ n := by
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
  rw [hmul]; linarith [pow_nonneg hr0 n]

private lemma weighted_geom_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, (j : ℝ) * r ^ j ≤ r / (1 - r) ^ 2 := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hident : ∀ m : ℕ, (1 - r) * ∑ j ∈ Finset.range m, (j : ℝ) * r ^ j +
      (m : ℝ) * r ^ m = ∑ j ∈ Finset.range m, r ^ (j + 1) := fun m ↦ by
    induction m with
    | zero => simp
    | succ l ihl =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
      push_cast
      rw [pow_succ r l]
      linarith
  have hsum_eq : ∑ j ∈ Finset.range n, r ^ (j + 1) = r * ∑ j ∈ Finset.range n, r ^ j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [pow_succ']
  have hstep : (1 - r) * ∑ j ∈ Finset.range n, (j : ℝ) * r ^ j ≤
      r * ∑ j ∈ Finset.range n, r ^ j := by
    have hnn : 0 ≤ (n : ℝ) * r ^ n := by positivity
    linarith [hident n, hsum_eq]
  calc ∑ j ∈ Finset.range n, (j : ℝ) * r ^ j
      ≤ (r * ∑ j ∈ Finset.range n, r ^ j) / (1 - r) := (le_div_iff₀' h1r).mpr hstep
    _ ≤ (r * (1 / (1 - r))) / (1 - r) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (geom_sum_le hr0 hr1 n) hr0) h1r.le
    _ = r / (1 - r) ^ 2 := by field_simp [h1r.ne']

/-- Abstract Moser `L^{γ₀} → L^∞` iteration on concentric balls in `ℝ≥0∞`. -/
theorem moser_iteration {κ p γ₀ A : ℝ}
    (hκ : 1 < κ) (hp : 0 < p) (hγ₀ : 0 < γ₀) (hA : 1 ≤ A)
    {x₀ : EuclideanSpace ℝ (Fin N)} {R : ℝ} (hR : 0 < R)
    {f : EuclideanSpace ℝ (Fin N) → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Metric.ball x₀ R)))
    (hstep : ∀ {ρ₁ ρ₂ γ : ℝ}, R / 2 ≤ ρ₁ → ρ₁ < ρ₂ → ρ₂ ≤ R → γ₀ ≤ γ →
      (⨍⁻ x in Metric.ball x₀ ρ₁, f x ^ (κ * γ) ∂volume) ^ (1 / (κ * γ)) ≤
        ENNReal.ofReal ((A * (ρ₂ / (ρ₂ - ρ₁))) ^ (p / γ)) *
          (⨍⁻ x in Metric.ball x₀ ρ₂, f x ^ γ ∂volume) ^ (1 / γ)) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ (R / 2))),
      f x ≤ ENNReal.ofReal ((A * 4) ^ (p * κ / (γ₀ * (κ - 1))) *
          2 ^ (p * κ / (γ₀ * (κ - 1) ^ 2))) *
        (⨍⁻ y in Metric.ball x₀ R, f y ^ γ₀ ∂volume) ^ (1 / γ₀) := by
  have hκ0 : 0 < κ := zero_lt_one.trans hκ
  have hκ1 : 0 < κ - 1 := sub_pos.mpr hκ
  have hA4 : 1 ≤ A * 4 := by linarith
  set C_M : ℝ := (A * 4) ^ (p * κ / (γ₀ * (κ - 1))) * 2 ^ (p * κ / (γ₀ * (κ - 1) ^ 2))
  set I₀ : ℝ≥0∞ := (⨍⁻ y in Metric.ball x₀ R, f y ^ γ₀ ∂volume) ^ (1 / γ₀)
  set L : ℝ≥0∞ := ENNReal.ofReal C_M * I₀
  rcases eq_or_ne L ⊤ with hLtop | hLtop
  · exact Eventually.of_forall fun x ↦ hLtop ▸ le_top
  set ρ : ℕ → ℝ := fun j ↦ (R / 2) * (1 + (2⁻¹ : ℝ) ^ j)
  set γ : ℕ → ℝ := fun j ↦ κ ^ j * γ₀
  have hρ_lo : ∀ j, R / 2 < ρ j := fun j ↦ by
    dsimp only [ρ]
    have : 0 < (2⁻¹ : ℝ) ^ j := by positivity
    nlinarith
  have hρ_hi : ∀ j, ρ j ≤ R := fun j ↦ by
    dsimp only [ρ]
    have h1 : (2⁻¹ : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hρ_dec : ∀ j, ρ (j + 1) < ρ j := fun j ↦ by
    dsimp only [ρ]
    have h1 : (2⁻¹ : ℝ) ^ (j + 1) < (2⁻¹ : ℝ) ^ j := by
      rw [pow_succ]
      have : 0 < (2⁻¹ : ℝ) ^ j := by positivity
      linarith
    nlinarith
  have hγ_pos : ∀ j, 0 < γ j := fun j ↦ by dsimp only [γ]; positivity
  have hγ_ge : ∀ j, γ₀ ≤ γ j := fun j ↦ by
    dsimp only [γ]; exact le_mul_of_one_le_left hγ₀.le (one_le_pow₀ hκ.le)
  have hiter : ∀ n : ℕ,
      (⨍⁻ x in Metric.ball x₀ (ρ n), f x ^ (γ n) ∂volume) ^ (1 / γ n) ≤
        ENNReal.ofReal ((A * 4) ^ ((p / γ₀) * ∑ j ∈ Finset.range n, (κ⁻¹) ^ j) *
            2 ^ ((p / γ₀) * ∑ j ∈ Finset.range n, (j : ℝ) * (κ⁻¹) ^ j)) * I₀ := fun n ↦ by
    induction n with
    | zero =>
      have hρ0 : ρ 0 = R := by dsimp only [ρ]; ring
      have hγ0 : γ 0 = γ₀ := by dsimp only [γ]; ring
      simp [hρ0, hγ0, I₀]
    | succ k ih =>
      have hγ_next : γ (k + 1) = κ * γ k := by dsimp only [γ]; rw [pow_succ']; ring
      have hstep_k := hstep (hρ_lo (k + 1)).le (hρ_dec k) (hρ_hi k) (hγ_ge k)
      rw [← hγ_next] at hstep_k
      have hdiff : ρ k - ρ (k + 1) = R / (4 * 2 ^ k) := by
        dsimp only [ρ]; rw [pow_succ, inv_pow]; field_simp; ring
      have hquot : ρ k / (ρ k - ρ (k + 1)) ≤ 4 * (2 : ℝ) ^ k := by
        rw [hdiff, div_div_eq_mul_div, div_le_iff₀ hR]
        nlinarith [hρ_hi k, pow_nonneg (zero_le_two (α := ℝ)) k]
      have hpk : p / γ k = (p / γ₀) * (κ⁻¹) ^ k := by
        dsimp only [γ]; rw [inv_pow]; field_simp [hγ₀.ne', (pow_pos hκ0 k).ne']
      have hfac : (A * (ρ k / (ρ k - ρ (k + 1)))) ^ (p / γ k) ≤
          (A * 4) ^ ((p / γ₀) * (κ⁻¹) ^ k) * 2 ^ ((p / γ₀) * ((k : ℝ) * (κ⁻¹) ^ k)) := by
        have hρk_pos : 0 < ρ k := (half_pos hR).trans (hρ_lo k)
        have hdiff_pos : 0 < ρ k - ρ (k + 1) := sub_pos.mpr (hρ_dec k)
        calc (A * (ρ k / (ρ k - ρ (k + 1)))) ^ (p / γ k)
            ≤ (A * (4 * (2 : ℝ) ^ k)) ^ (p / γ k) :=
              Real.rpow_le_rpow (mul_nonneg (zero_le_one.trans hA)
                (div_nonneg hρk_pos.le hdiff_pos.le))
                (mul_le_mul_of_nonneg_left hquot (zero_le_one.trans hA))
                (div_nonneg hp.le (hγ_pos k).le)
          _ = ((A * 4) * (2 : ℝ) ^ k) ^ (p / γ k) := by ring_nf
          _ = (A * 4) ^ (p / γ k) * ((2 : ℝ) ^ k) ^ (p / γ k) :=
              Real.mul_rpow (by positivity) (by positivity)
          _ = (A * 4) ^ ((p / γ₀) * (κ⁻¹) ^ k) * 2 ^ ((p / γ₀) * ((k : ℝ) * (κ⁻¹) ^ k)) := by
              rw [hpk, ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two]
              congr 2; ring
      calc (⨍⁻ x in Metric.ball x₀ (ρ (k + 1)), f x ^ γ (k + 1) ∂volume) ^ (1 / γ (k + 1))
          ≤ ENNReal.ofReal ((A * (ρ k / (ρ k - ρ (k + 1)))) ^ (p / γ k)) *
              (⨍⁻ x in Metric.ball x₀ (ρ k), f x ^ γ k ∂volume) ^ (1 / γ k) := hstep_k
        _ ≤ ENNReal.ofReal ((A * 4) ^ ((p / γ₀) * (κ⁻¹) ^ k) *
                2 ^ ((p / γ₀) * ((k : ℝ) * (κ⁻¹) ^ k))) *
              (ENNReal.ofReal ((A * 4) ^ ((p / γ₀) * ∑ j ∈ Finset.range k, (κ⁻¹) ^ j) *
                  2 ^ ((p / γ₀) * ∑ j ∈ Finset.range k, (j : ℝ) * (κ⁻¹) ^ j)) * I₀) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal hfac) ih
        _ = ENNReal.ofReal ((A * 4) ^ ((p / γ₀) * ∑ j ∈ Finset.range (k + 1), (κ⁻¹) ^ j) *
                2 ^ ((p / γ₀) * ∑ j ∈ Finset.range (k + 1), (j : ℝ) * (κ⁻¹) ^ j)) * I₀ := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add,
              Real.rpow_add (by positivity : 0 < A * 4), Real.rpow_add two_pos]
            ring
  have hbound_n : ∀ n : ℕ,
      (⨍⁻ x in Metric.ball x₀ (R / 2), f x ^ (γ n) ∂volume) ^ (1 / γ n) ≤
        ENNReal.ofReal ((2 : ℝ) ^ N) ^ (1 / γ n) * L := fun n ↦ by
    have hmono := setLAverage_ball_mono_radius (x₀ := x₀) (half_pos hR) (hρ_lo n).le
      (fun x ↦ f x ^ (γ n))
    have hrat : (ρ n / (R / 2)) ^ N ≤ (2 : ℝ) ^ N := by
      refine pow_le_pow_left₀ (by positivity) ?_ N
      rw [div_le_iff₀ (half_pos hR)]; linarith [hρ_hi n]
    have hS1 : (p / γ₀) * ∑ j ∈ Finset.range n, (κ⁻¹) ^ j ≤ p * κ / (γ₀ * (κ - 1)) := by
      have hg := geom_sum_le (inv_nonneg.mpr hκ0.le) (inv_lt_one_of_one_lt₀ hκ) n
      calc (p / γ₀) * ∑ j ∈ Finset.range n, (κ⁻¹) ^ j
          ≤ (p / γ₀) * (1 / (1 - κ⁻¹)) := mul_le_mul_of_nonneg_left hg (by positivity)
        _ = p * κ / (γ₀ * (κ - 1)) := by field_simp [hγ₀.ne', hκ0.ne', hκ1.ne']
    have hS2 : (p / γ₀) * ∑ j ∈ Finset.range n, (j : ℝ) * (κ⁻¹) ^ j ≤
        p * κ / (γ₀ * (κ - 1) ^ 2) := by
      have hg := weighted_geom_sum_le (inv_nonneg.mpr hκ0.le) (inv_lt_one_of_one_lt₀ hκ) n
      calc (p / γ₀) * ∑ j ∈ Finset.range n, (j : ℝ) * (κ⁻¹) ^ j
          ≤ (p / γ₀) * (κ⁻¹ / (1 - κ⁻¹) ^ 2) := mul_le_mul_of_nonneg_left hg (by positivity)
        _ = p * κ / (γ₀ * (κ - 1) ^ 2) := by field_simp [hγ₀.ne', hκ0.ne', hκ1.ne']
    have hCM : (A * 4) ^ ((p / γ₀) * ∑ j ∈ Finset.range n, (κ⁻¹) ^ j) *
        2 ^ ((p / γ₀) * ∑ j ∈ Finset.range n, (j : ℝ) * (κ⁻¹) ^ j) ≤ C_M :=
      mul_le_mul (Real.rpow_le_rpow_of_exponent_le hA4 hS1)
        (Real.rpow_le_rpow_of_exponent_le one_le_two hS2) (by positivity) (by positivity)
    calc (⨍⁻ x in Metric.ball x₀ (R / 2), f x ^ (γ n) ∂volume) ^ (1 / γ n)
        ≤ (ENNReal.ofReal ((ρ n / (R / 2)) ^ N) *
            ⨍⁻ x in Metric.ball x₀ (ρ n), f x ^ (γ n) ∂volume) ^ (1 / γ n) :=
          ENNReal.rpow_le_rpow hmono (one_div_nonneg.mpr (hγ_pos n).le)
      _ = ENNReal.ofReal ((ρ n / (R / 2)) ^ N) ^ (1 / γ n) *
            (⨍⁻ x in Metric.ball x₀ (ρ n), f x ^ (γ n) ∂volume) ^ (1 / γ n) :=
          ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr (hγ_pos n).le)
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ N) ^ (1 / γ n) * L :=
          mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hrat)
            (one_div_nonneg.mpr (hγ_pos n).le))
            ((hiter n).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hCM) le_rfl))
  have hnull_gt : ∀ t : ℝ≥0∞, L < t → t ≠ ⊤ →
      (volume.restrict (Metric.ball x₀ (R / 2))) {x | t ≤ f x} = 0 := fun t hLt ht_top ↦ by
    by_contra hne0
    have hpos : 0 < (volume.restrict (Metric.ball x₀ (R / 2))) {x | t ≤ f x} :=
      pos_iff_ne_zero.mpr hne0
    set μB := volume.restrict (Metric.ball x₀ (R / 2))
    have hB_pos : 0 < volume (Metric.ball x₀ (R / 2)) := measure_ball_pos volume x₀ (half_pos hR)
    have hB_top : volume (Metric.ball x₀ (R / 2)) ≠ ⊤ := measure_ball_lt_top.ne
    have hratio_pos : 0 < μB {x | t ≤ f x} / volume (Metric.ball x₀ (R / 2)) :=
      ENNReal.div_pos hpos.ne' hB_top
    have hratio_top : μB {x | t ≤ f x} / volume (Metric.ball x₀ (R / 2)) ≠ ⊤ := by
      refine ENNReal.div_ne_top ?_ hB_pos.ne'
      exact ne_of_lt ((measure_mono (subset_univ _)).trans_lt (by
        rw [Measure.restrict_apply_univ]; exact hB_top.lt_top))
    have hf_sub : AEMeasurable f μB :=
      hf.mono_measure (Measure.restrict_mono (Metric.ball_subset_ball (by linarith)) le_rfl)
    have hmarkov : ∀ n : ℕ,
        t * (μB {x | t ≤ f x} / volume (Metric.ball x₀ (R / 2))) ^ (1 / γ n) ≤
          ENNReal.ofReal ((2 : ℝ) ^ N) ^ (1 / γ n) * L := fun n ↦ by
      have h1 : t ^ (γ n) * μB {x | t ^ (γ n) ≤ f x ^ (γ n)} ≤
          ∫⁻ x in Metric.ball x₀ (R / 2), f x ^ (γ n) ∂volume :=
        mul_meas_ge_le_lintegral₀ (hf_sub.pow_const (γ n)) (t ^ (γ n))
      have hsub : {x | t ≤ f x} ⊆ {x | t ^ (γ n) ≤ f x ^ (γ n)} := fun x hx ↦
        ENNReal.rpow_le_rpow hx (hγ_pos n).le
      have h2 : t ^ (γ n) * (μB {x | t ≤ f x} / volume (Metric.ball x₀ (R / 2))) ≤
          ⨍⁻ x in Metric.ball x₀ (R / 2), f x ^ (γ n) ∂volume := by
        rw [setLAverage_eq, div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]
        exact mul_le_mul' ((mul_le_mul' le_rfl (measure_mono hsub)).trans h1) le_rfl
      calc t * (μB {x | t ≤ f x} / volume (Metric.ball x₀ (R / 2))) ^ (1 / γ n)
          = (t ^ (γ n)) ^ (1 / γ n) *
              (μB {x | t ≤ f x} / volume (Metric.ball x₀ (R / 2))) ^ (1 / γ n) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel (hγ_pos n).ne', ENNReal.rpow_one]
        _ = (t ^ (γ n) * (μB {x | t ≤ f x} / volume (Metric.ball x₀ (R / 2)))) ^ (1 / γ n) :=
            (ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr (hγ_pos n).le)).symm
        _ ≤ (⨍⁻ x in Metric.ball x₀ (R / 2), f x ^ (γ n) ∂volume) ^ (1 / γ n) :=
            ENNReal.rpow_le_rpow h2 (one_div_nonneg.mpr (hγ_pos n).le)
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ N) ^ (1 / γ n) * L := hbound_n n
    have hγ_top : Tendsto γ atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hκ).atTop_mul_const hγ₀
    have hinv_zero : Tendsto (fun n ↦ 1 / γ n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hγ_top
    have htend_rpow : ∀ a : ℝ≥0∞, a ≠ 0 → a ≠ ⊤ →
        Tendsto (fun n ↦ a ^ (1 / γ n)) atTop (𝓝 1) := fun a ha0 hatop ↦ by
      have ha_pos : 0 < a.toReal := ENNReal.toReal_pos ha0 hatop
      have hmul : Tendsto (fun n ↦ Real.log a.toReal * (1 / γ n)) atTop (𝓝 0) := by
        simpa [mul_zero] using hinv_zero.const_mul (Real.log a.toReal)
      have hreal : Tendsto (fun n ↦ Real.exp (Real.log a.toReal * (1 / γ n))) atTop (𝓝 1) := by
        simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hmul
      have heq : (fun n ↦ a ^ (1 / γ n)) =
          fun n ↦ ENNReal.ofReal (Real.exp (Real.log a.toReal * (1 / γ n))) := by
        funext n
        rw [← Real.rpow_def_of_pos ha_pos, ← ENNReal.ofReal_rpow_of_pos ha_pos,
          ENNReal.ofReal_toReal hatop]
      rw [heq]
      simpa [Function.comp_def, ENNReal.ofReal_one] using
        (ENNReal.continuous_ofReal.tendsto 1).comp hreal
    have hL_tend : Tendsto (fun n ↦
        t * (μB {x | t ≤ f x} / volume (Metric.ball x₀ (R / 2))) ^ (1 / γ n)) atTop (𝓝 t) := by
      have h1 := htend_rpow _ hratio_pos.ne' hratio_top
      simpa [mul_one] using ENNReal.Tendsto.const_mul h1 (Or.inr ht_top)
    have hR_tend : Tendsto (fun n ↦ ENNReal.ofReal ((2 : ℝ) ^ N) ^ (1 / γ n) * L) atTop (𝓝 L) := by
      have h1 := htend_rpow (ENNReal.ofReal ((2 : ℝ) ^ N))
        (ENNReal.ofReal_pos.mpr (pow_pos two_pos N)).ne' ENNReal.ofReal_ne_top
      simpa [one_mul] using ENNReal.Tendsto.mul_const h1 (Or.inr hLtop)
    exact hLt.not_ge (le_of_tendsto_of_tendsto hL_tend hR_tend (Eventually.of_forall hmarkov))
  rw [ae_iff]
  have hsub : {x | ¬ f x ≤ L} ⊆ ⋃ m : ℕ, {x | L + ((m : ℝ≥0∞) + 1)⁻¹ ≤ f x} := fun x hx ↦ by
    have hlt : L < f x := not_le.mp hx
    have hlt' : L.toReal < (f x).toReal ∨ f x = ⊤ := by
      rcases eq_or_ne (f x) ⊤ with htop | hne
      · exact Or.inr htop
      · exact Or.inl ((ENNReal.toReal_lt_toReal hLtop hne).mpr hlt)
    rcases hlt' with hreal | htop
    · obtain ⟨m, hm⟩ := exists_nat_gt ((f x).toReal - L.toReal)⁻¹
      refine mem_iUnion.mpr ⟨m, ?_⟩
      have hinv : ((m : ℝ) + 1)⁻¹ ≤ (f x).toReal - L.toReal := by
        rw [inv_le_comm₀ (by positivity) (sub_pos.mpr hreal)]; linarith
      have h1 : L.toReal + ((m : ℝ) + 1)⁻¹ ≤ (f x).toReal := by linarith
      have h2 := ENNReal.ofReal_le_ofReal h1
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_toReal hLtop,
        ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_add (Nat.cast_nonneg m) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one] at h2
      exact h2.trans ENNReal.ofReal_toReal_le
    · exact mem_iUnion.mpr ⟨0, by simp [htop]⟩
  refine measure_mono_null hsub (measure_iUnion_null fun m ↦ ?_)
  have hpos_m : (0 : ℝ≥0∞) < ((m : ℝ≥0∞) + 1)⁻¹ :=
    ENNReal.inv_pos.mpr (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top m, ENNReal.one_ne_top⟩)
  have htop_m : ((m : ℝ≥0∞) + 1)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by simp)
  exact hnull_gt (L + ((m : ℝ≥0∞) + 1)⁻¹) (ENNReal.lt_add_right hLtop hpos_m.ne')
    (ENNReal.add_ne_top.mpr ⟨hLtop, htop_m⟩)

end MoserIteration


/-! ### 4. Master Negative-Power Caccioppoli Inequality -/

section MasterCaccioppoli

variable {N : ℕ}

/-- For `1 < p`, the `p`-Laplace pairing `⟪pLaplaceVec p (g₁ x), g₂ x⟫_ℝ` of two weak Dirichlet
gradients on `Ω` is integrable on `Ω`. -/
theorem integrableOn_inner_pLaplace_wdg {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {w₁ w₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (h1 : HasWeakDirichletGrad p Ω w₁ g₁) (h2 : HasWeakDirichletGrad p Ω w₂ g₂) :
    IntegrableOn (fun x ↦ ⟪pLaplaceVec p (g₁ x), g₂ x⟫_ℝ) Ω volume := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hlp1 := (hasWeakDirichletGrad_iff.mp h1).2.2.1
  have hlp2 := (hasWeakDirichletGrad_iff.mp h2).2.2.1
  have hi1 : IntegrableOn (fun x ↦ ‖g₁ x‖ ^ p) Ω volume := by
    change Integrable _ (volume.restrict Ω)
    simpa [ENNReal.toReal_ofReal hp0.le] using
      hlp1.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  have hi2 : IntegrableOn (fun x ↦ ‖g₂ x‖ ^ p) Ω volume := by
    change Integrable _ (volume.restrict Ω)
    simpa [ENNReal.toReal_ofReal hp0.le] using
      hlp2.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  have hdom : IntegrableOn (fun x ↦
      p⁻¹ * ((1 / 2) * ‖g₁ x‖ ^ p + (2 * (p - 1) / 1) ^ (p - 1) * ‖g₂ x‖ ^ p)) Ω volume :=
    ((hi1.const_mul (1 / 2)).add (hi2.const_mul ((2 * (p - 1) / 1) ^ (p - 1)))).const_mul p⁻¹
  have hmeas : AEStronglyMeasurable (fun x ↦ ⟪pLaplaceVec p (g₁ x), g₂ x⟫_ℝ)
      (volume.restrict Ω) :=
    ((continuous_pLaplaceVec hp1).comp_aestronglyMeasurable hlp1.aestronglyMeasurable).inner
      hlp2.aestronglyMeasurable
  refine hdom.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  have hY := young_p_absorb hp1 (norm_nonneg (g₁ x)) (norm_nonneg (g₂ x)) one_pos
  rw [Real.norm_eq_abs]
  calc |⟪pLaplaceVec p (g₁ x), g₂ x⟫_ℝ|
      ≤ ‖pLaplaceVec p (g₁ x)‖ * ‖g₂ x‖ := abs_real_inner_le_norm _ _
    _ = ‖g₁ x‖ ^ (p - 1) * ‖g₂ x‖ := by rw [norm_pLaplaceVec hp1]
    _ = p⁻¹ * (p * ‖g₁ x‖ ^ (p - 1) * ‖g₂ x‖) := by field_simp [hp0.ne']
    _ ≤ p⁻¹ * ((1 / 2) * ‖g₁ x‖ ^ p + (2 * (p - 1) / 1) ^ (p - 1) * ‖g₂ x‖ ^ p) :=
        mul_le_mul_of_nonneg_left hY (inv_nonneg.mpr hp0.le)

/-- Cutoff-exponent comparison `t ^ (Nat.ceil p - 1) ≤ (t ^ ((Nat.ceil p : ℝ) / p)) ^ (p - 1)`
for `1 < p` and `t ∈ [0, 1]`. -/
theorem rpow_nat_pred_le_ceil_div {p t : ℝ} (hp1 : 1 < p) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t ^ (Nat.ceil p - 1) ≤ (t ^ ((Nat.ceil p : ℝ) / p)) ^ (p - 1) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  set n : ℕ := Nat.ceil p
  have hnp : p ≤ (n : ℝ) := Nat.le_ceil p
  have hn2 : 2 ≤ n := by
    have : (1 : ℝ) < (n : ℝ) := hp1.trans_le hnp
    have : 1 < n := by exact_mod_cast this
    omega
  have hn1 : 1 ≤ n := by omega
  rw [← Real.rpow_mul ht0, ← Real.rpow_natCast t (n - 1)]
  rcases eq_or_lt_of_le ht0 with rfl | hpos
  · have hsub : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      rw [Nat.cast_sub hn1, Nat.cast_one]; linarith
    rw [Real.zero_rpow hsub.ne', Real.zero_rpow (by positivity)]
  · refine Real.rpow_le_rpow_of_exponent_ge hpos ht1 ?_
    rw [Nat.cast_sub hn1, Nat.cast_one]
    have h1 : (1 : ℝ) ≤ (n : ℝ) / p := (one_le_div hp0).mpr hnp
    have h2 : (n : ℝ) / p * (p - 1) = (n : ℝ) - (n : ℝ) / p := by field_simp [hp0.ne']
    linarith


/-- Master negative-power Caccioppoli inequality for `v = T_k(u) - a + ε` on `B(y, r₂) ⊆ Ω` where
`a ≤ u` a.e. on `B(y, r₂)`. Holds for every `β > 0`, driving logarithmic BMO (`β = p - 1`),
negative Moser (`β = γ + p - 1`), positive Moser (`0 < β < p - 1`), and gradient `L^{p - 1}`
bounds (`β = β_*`). -/
theorem negPow_caccioppoli {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {μ μ₀ μs : Measure (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → EReal}
    {gradU : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {gradTrunc : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {lamPos : ℝ → Measure (EuclideanSpace ℝ (Fin N))}
    (hsol : CleanRenormalizedSol p Ω μ μ₀ μs u gradU gradTrunc lamPos)
    {a k ε β : ℝ} (ha : 0 ≤ a) (hak : a < k) (hε : 0 < ε) (hβ : 0 < β)
    {y : EuclideanSpace ℝ (Fin N)} {r₂ : ℝ} (hBΩ : Metric.ball y r₂ ⊆ Ω)
    (ha_le : ∀ᵐ x ∂(volume.restrict (Metric.ball y r₂)), (a : EReal) ≤ u x)
    {η : EuclideanSpace ℝ (Fin N) → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (hηB : tsupport η ⊆ Metric.ball y r₂) :
    let n := Nat.ceil p
    ∫ x in Metric.ball y r₂,
        η x ^ n * (symmTruncEReal k (u x) - a + ε) ^ (-β - 1) * ‖gradTrunc k x‖ ^ p ∂volume ≤
      (2 ^ p * (p - 1) ^ (p - 1) * ((n : ℝ) / p) ^ p / β ^ p) *
        ∫ x in Metric.ball y r₂,
          (symmTruncEReal k (u x) - a + ε) ^ (p - 1 - β) * ‖gradient η x‖ ^ p ∂volume := by
  intro n
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hk0 : 0 < k := ha.trans_lt hak
  have hnp : p ≤ (n : ℝ) := Nat.le_ceil p
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) < (n : ℝ) := hp1.trans_le hnp
    have : 1 < n := by exact_mod_cast this
    omega
  set w : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ symmTruncEReal k (u x)
  set gw := gradTrunc k
  set v : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ w x - a + ε
  set ηn : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ η x ^ n
  have hηn_cd : ContDiff ℝ 1 ηn := hη.pow n
  have hn_ne : n ≠ 0 := by omega
  have hηn_supp : HasCompactSupport ηn := hasCompactSupport_pow_of_ne_zero hηc hn_ne
  have hηn_B : tsupport ηn ⊆ Metric.ball y r₂ := (tsupport_pow_le hn_ne).trans hηB
  have hηn_Ω : tsupport ηn ⊆ Ω := hηn_B.trans hBΩ
  set Φ := negPowTest a ε β
  set φ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ ηn x * Φ (w x)
  set gφ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    Ω.indicator fun x ↦ (ηn x * deriv Φ (w x)) • gw x + Φ (w x) • gradient ηn x
  have hφ_wdg : HasWeakDirichletGrad p Ω φ gφ := by
    simpa only [gφ, smul_smul] using
      (hsol.gradTrunc_wdg k hk0).mul_comp_contDiff_of_tsupport hp1.le hΩ.measurableSet
        hηn_cd hηn_supp hηn_Ω (contDiff_negPowTest hε) (by positivity)
        (abs_deriv_negPowTest_le hε hβ)
  have hφ_bdd : ∃ C : ℝ, ∀ x, |φ x| ≤ C := by
    refine ⟨ε ^ (-β) + β * ε ^ (-β - 1) * (k + a), fun x ↦ ?_⟩
    have hηn_le1 : |ηn x| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg (hη01 x).1 n)]
      exact pow_le_one₀ (hη01 x).1 (hη01 x).2
    have hΦ_le : |Φ (w x)| ≤ ε ^ (-β) + β * ε ^ (-β - 1) * (k + a) := by
      rw [abs_of_pos (negPowTest_pos hε hβ _)]
      have hw_le : |w x| ≤ k := abs_symmTruncEReal_le hk0.le (u x)
      unfold negPowTest; split_ifs with hlt
      · have ha_sub : a - w x ≤ k + a := by linarith [(abs_le.mp hw_le).1]
        have hpos : 0 ≤ β * ε ^ (-β - 1) := by positivity
        nlinarith
      · have hge : ε ≤ w x - a + ε := by linarith
        have h1 : (w x - a + ε) ^ (-β) ≤ ε ^ (-β) :=
          Real.rpow_le_rpow_of_nonpos hε hge (by linarith)
        have h2 : 0 ≤ β * ε ^ (-β - 1) * (k + a) := by positivity
        linarith
    calc |φ x| = |ηn x| * |Φ (w x)| := abs_mul _ _
      _ ≤ 1 * (ε ^ (-β) + β * ε ^ (-β - 1) * (k + a)) :=
          mul_le_mul hηn_le1 hΦ_le (abs_nonneg _) zero_le_one
      _ = ε ^ (-β) + β * ε ^ (-β - 1) * (k + a) := one_mul _
  have hsup := hsol.supersol k hk0 φ gφ hφ_wdg hφ_bdd fun x _ ↦
    mul_nonneg (pow_nonneg (hη01 x).1 n) (negPowTest_pos hε hβ (w x)).le
  have hB_m : MeasurableSet (Metric.ball y r₂) := measurableSet_ball
  have hsup_B : 0 ≤ ∫ x in Metric.ball y r₂, ⟪pLaplaceVec p (gw x), gφ x⟫_ℝ ∂volume := by
    have heq : ∫ x in Ω, ⟪pLaplaceVec p (gw x), gφ x⟫_ℝ ∂volume =
        ∫ x in Metric.ball y r₂, ⟪pLaplaceVec p (gw x), gφ x⟫_ℝ ∂volume := by
      rw [← inter_eq_right.mpr hBΩ, ← setIntegral_indicator hB_m]
      refine setIntegral_congr_fun hΩ.measurableSet fun x hxΩ ↦ ?_
      by_cases hxB : x ∈ Metric.ball y r₂
      · rw [indicator_of_mem hxB]
      · rw [indicator_of_notMem hxB]
        have hnot : x ∉ tsupport ηn := fun h ↦ hxB (hηn_B h)
        have h1 : ηn x = 0 := image_eq_zero_of_notMem_tsupport hnot
        have h2 : gradient ηn x = 0 := by
          rw [gradient, image_eq_zero_of_notMem_tsupport fun h ↦ hnot (tsupport_fderiv_subset ℝ h),
            map_zero]
        simp [gφ, indicator_of_mem hxΩ, h1, h2]
    linarith
  have hv_bounds_ae : ∀ᵐ x ∂(volume.restrict (Metric.ball y r₂)),
      a ≤ w x ∧ ε ≤ v x ∧ v x ≤ k - a + ε := by
    filter_upwards [ha_le] with x hxa
    have hwa : a ≤ w x := by
      cases hux : u x with
      | bot => rw [hux] at hxa; exact absurd hxa (not_le.mpr (EReal.bot_lt_coe a))
      | top => simp [w, hux, hak.le]
      | coe s =>
        rw [hux] at hxa
        have hs : a ≤ s := EReal.coe_le_coe_iff.mp hxa
        simp only [w, hux, symmTruncEReal_coe, symmTrunc_def]
        exact (le_min hak.le hs).trans (le_max_right _ _)
    have hwk : w x ≤ k := (le_abs_self _).trans (abs_symmTruncEReal_le hk0.le (u x))
    exact ⟨hwa, by dsimp only [v]; linarith, by dsimp only [v]; linarith⟩
  have hgw_int : IntegrableOn (fun x ↦ ‖gw x‖ ^ p) (Metric.ball y r₂) volume := by
    have hlp := (hasWeakDirichletGrad_iff.mp (hsol.gradTrunc_wdg k hk0)).2.2.1
    have hi : IntegrableOn (fun x ↦ ‖gw x‖ ^ p) Ω volume := by
      change Integrable _ (volume.restrict Ω)
      simpa [ENNReal.toReal_ofReal hp0.le] using
        hlp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    exact hi.mono_set hBΩ
  have hw_m : Measurable w := (continuous_symmTruncEReal hk0.le).measurable.comp hsol.u_meas
  have hv_m : Measurable v := (hw_m.sub measurable_const).add measurable_const
  have hgη_cont : Continuous (gradient η) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hη.continuous_fderiv one_ne_zero)
  have hLHS_int : IntegrableOn (fun x ↦ η x ^ n * v x ^ (-β - 1) * ‖gw x‖ ^ p)
      (Metric.ball y r₂) volume := by
    have hmeas : AEStronglyMeasurable (fun x ↦ η x ^ n * v x ^ (-β - 1) * ‖gw x‖ ^ p)
        (volume.restrict (Metric.ball y r₂)) :=
      (((hη.continuous.pow n).measurable.mul (hv_m.pow_const (-β - 1))).aestronglyMeasurable
        |>.restrict).mul hgw_int.aestronglyMeasurable
    refine (hgw_int.const_mul (ε ^ (-β - 1))).mono' hmeas ?_
    filter_upwards [hv_bounds_ae] with x ⟨_, hv_lo, _⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (hη01 x).1 n)
      (Real.rpow_nonneg (hε.le.trans hv_lo) _)) (Real.rpow_nonneg (norm_nonneg _) p))]
    have h1 : η x ^ n ≤ 1 := pow_le_one₀ (hη01 x).1 (hη01 x).2
    have h2 : v x ^ (-β - 1) ≤ ε ^ (-β - 1) :=
      Real.rpow_le_rpow_of_nonpos hε hv_lo (by linarith)
    calc η x ^ n * v x ^ (-β - 1) * ‖gw x‖ ^ p
        ≤ 1 * ε ^ (-β - 1) * ‖gw x‖ ^ p :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (Real.rpow_nonneg (hε.le.trans hv_lo) _)
            zero_le_one) (Real.rpow_nonneg (norm_nonneg _) p)
      _ = ε ^ (-β - 1) * ‖gw x‖ ^ p := by ring
  have hRHS_int : IntegrableOn (fun x ↦ v x ^ (p - 1 - β) * ‖gradient η x‖ ^ p)
      (Metric.ball y r₂) volume := by
    obtain ⟨M₁, hM₁⟩ := ((hηc.fderiv ℝ).comp_left (map_zero _)).exists_bound_of_continuous hgη_cont
    have hmeas : AEStronglyMeasurable (fun x ↦ v x ^ (p - 1 - β) * ‖gradient η x‖ ^ p)
        (volume.restrict (Metric.ball y r₂)) :=
      ((hv_m.pow_const (p - 1 - β)).mul (hgη_cont.norm.measurable.pow_const p)).aestronglyMeasurable
        |>.restrict
    set Mv : ℝ := max (ε ^ (p - 1 - β)) ((k - a + ε) ^ (p - 1 - β))
    have hMv_nn : 0 ≤ Mv := (Real.rpow_nonneg hε.le _).trans (le_max_left _ _)
    refine (integrableOn_const (C := Mv * (max M₁ 0) ^ p) measure_ball_lt_top.ne).mono'
      hmeas ?_
    filter_upwards [hv_bounds_ae] with x ⟨_, hv_lo, hv_hi⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hε.le.trans hv_lo) _)
      (Real.rpow_nonneg (norm_nonneg _) p))]
    have hv_le : v x ^ (p - 1 - β) ≤ Mv := by
      rcases le_or_gt 0 (p - 1 - β) with h | h
      · exact (Real.rpow_le_rpow (hε.le.trans hv_lo) hv_hi h).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos hε hv_lo h.le).trans (le_max_left _ _)
    exact mul_le_mul hv_le (Real.rpow_le_rpow (norm_nonneg _) ((hM₁ x).trans (le_max_left M₁ 0))
      hp0.le) (Real.rpow_nonneg (norm_nonneg _) p) hMv_nn
  have hpt : ∀ᵐ x ∂(volume.restrict (Metric.ball y r₂)),
      ⟪pLaplaceVec p (gw x), gφ x⟫_ℝ ≤
        -((β / 2) * (η x ^ n * v x ^ (-β - 1) * ‖gw x‖ ^ p)) +
          (2 * (p - 1) / β) ^ (p - 1) * ((n : ℝ) / p) ^ p *
            (v x ^ (p - 1 - β) * ‖gradient η x‖ ^ p) := by
    filter_upwards [hv_bounds_ae, ae_restrict_mem hB_m] with x ⟨hwa, hv_lo, _⟩ hxB
    have hxΩ : x ∈ Ω := hBΩ hxB
    have hv_pos : 0 < v x := hε.trans_le hv_lo
    have hΦ_eq : Φ (w x) = v x ^ (-β) := negPowTest_eq_of_ge hwa
    have hdΦ_eq : deriv Φ (w x) = -(β * v x ^ (-β - 1)) := by
      rw [(hasDerivAt_negPowTest hε (w x)).deriv]
      unfold negPowTestDeriv
      simp only [not_lt.mpr hwa, ↓reduceIte, v]
    have hgradηn : gradient ηn x = ((n : ℝ) * η x ^ (n - 1)) • gradient η x :=
      gradient_pow_apply hη n x
    have hsplit : ⟪pLaplaceVec p (gw x), gφ x⟫_ℝ =
        -(β * (η x ^ n * v x ^ (-β - 1) * ‖gw x‖ ^ p)) +
          ((n : ℝ) * η x ^ (n - 1) * v x ^ (-β)) * ⟪pLaplaceVec p (gw x), gradient η x⟫_ℝ := by
      simp only [gφ, indicator_of_mem hxΩ, inner_add_right, real_inner_smul_right,
        inner_pLaplaceVec_self hp1, hΦ_eq, hdΦ_eq, hgradηn, smul_smul, ηn]
      ring
    have hcs : ((n : ℝ) * η x ^ (n - 1) * v x ^ (-β)) * ⟪pLaplaceVec p (gw x), gradient η x⟫_ℝ ≤
        ((n : ℝ) * η x ^ (n - 1) * v x ^ (-β)) * (‖gw x‖ ^ (p - 1) * ‖gradient η x‖) := by
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (Nat.cast_nonneg n)
        (pow_nonneg (hη01 x).1 (n - 1))) (Real.rpow_nonneg hv_pos.le _))
      exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
        (by rw [norm_pLaplaceVec hp1]))
    have hη_pow := rpow_nat_pred_le_ceil_div hp1 (hη01 x).1 (hη01 x).2
    set A := η x ^ ((n : ℝ) / p) * v x ^ ((-β - 1) / p) * ‖gw x‖
    set B := ((n : ℝ) / p) * v x ^ ((p - 1 - β) / p) * ‖gradient η x‖
    have hA_nn : 0 ≤ A :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (hη01 x).1 _) (Real.rpow_nonneg hv_pos.le _))
        (norm_nonneg _)
    have hB_nn : 0 ≤ B :=
      mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hv_pos.le _)) (norm_nonneg _)
    have hY := young_p_absorb hp1 hA_nn hB_nn hβ (A := A) (B := B)
    have hAB : ((n : ℝ) * η x ^ (n - 1) * v x ^ (-β)) * (‖gw x‖ ^ (p - 1) * ‖gradient η x‖) ≤
        p * A ^ (p - 1) * B := by
      have hAp : A ^ (p - 1) = (η x ^ ((n : ℝ) / p)) ^ (p - 1) *
          v x ^ ((-β - 1) * (p - 1) / p) * ‖gw x‖ ^ (p - 1) := by
        dsimp only [A]
        rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (hη01 x).1 _)
            (Real.rpow_nonneg hv_pos.le _)) (norm_nonneg _),
          Real.mul_rpow (Real.rpow_nonneg (hη01 x).1 _) (Real.rpow_nonneg hv_pos.le _),
          ← Real.rpow_mul hv_pos.le]
        congr 3; ring
      have hv_eq : v x ^ ((-β - 1) * (p - 1) / p) * v x ^ ((p - 1 - β) / p) = v x ^ (-β) := by
        rw [← Real.rpow_add hv_pos]; congr 1; field_simp [hp0.ne']; ring
      have hprod : p * A ^ (p - 1) * B =
          ((n : ℝ) * (η x ^ ((n : ℝ) / p)) ^ (p - 1) * v x ^ (-β)) *
            (‖gw x‖ ^ (p - 1) * ‖gradient η x‖) := by
        rw [hAp]; dsimp only [B]
        calc p * ((η x ^ ((n : ℝ) / p)) ^ (p - 1) * v x ^ ((-β - 1) * (p - 1) / p) *
                ‖gw x‖ ^ (p - 1)) * (((n : ℝ) / p) * v x ^ ((p - 1 - β) / p) * ‖gradient η x‖)
            = (n : ℝ) * (η x ^ ((n : ℝ) / p)) ^ (p - 1) *
                (v x ^ ((-β - 1) * (p - 1) / p) * v x ^ ((p - 1 - β) / p)) *
                (‖gw x‖ ^ (p - 1) * ‖gradient η x‖) := by field_simp [hp0.ne']
          _ = ((n : ℝ) * (η x ^ ((n : ℝ) / p)) ^ (p - 1) * v x ^ (-β)) *
                (‖gw x‖ ^ (p - 1) * ‖gradient η x‖) := by rw [hv_eq]
      rw [hprod]
      gcongr
    have hApow : A ^ p = η x ^ n * v x ^ (-β - 1) * ‖gw x‖ ^ p := by
      dsimp only [A]
      rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (hη01 x).1 _)
          (Real.rpow_nonneg hv_pos.le _)) (norm_nonneg _),
        Real.mul_rpow (Real.rpow_nonneg (hη01 x).1 _) (Real.rpow_nonneg hv_pos.le _),
        ← Real.rpow_mul (hη01 x).1, ← Real.rpow_mul hv_pos.le,
        div_mul_cancel₀ _ hp0.ne', div_mul_cancel₀ _ hp0.ne', Real.rpow_natCast]
    have hBpow : B ^ p = ((n : ℝ) / p) ^ p * (v x ^ (p - 1 - β) * ‖gradient η x‖ ^ p) := by
      dsimp only [B]
      rw [Real.mul_rpow (mul_nonneg (by positivity) (Real.rpow_nonneg hv_pos.le _)) (norm_nonneg _),
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hv_pos.le _),
        ← Real.rpow_mul hv_pos.le, div_mul_cancel₀ _ hp0.ne']
      ring
    rw [hApow, hBpow] at hY
    linarith
  have hgφ_int : IntegrableOn (fun x ↦ ⟪pLaplaceVec p (gw x), gφ x⟫_ℝ)
      (Metric.ball y r₂) volume :=
    (integrableOn_inner_pLaplace_wdg hp1 (hsol.gradTrunc_wdg k hk0) hφ_wdg).mono_set hBΩ
  have hA_int : IntegrableOn (fun x ↦ -((β / 2) * (η x ^ n * v x ^ (-β - 1) * ‖gw x‖ ^ p)))
      (Metric.ball y r₂) volume := (hLHS_int.const_mul (β / 2)).neg
  have hB_int : IntegrableOn (fun x ↦
      (2 * (p - 1) / β) ^ (p - 1) * ((n : ℝ) / p) ^ p *
        (v x ^ (p - 1 - β) * ‖gradient η x‖ ^ p)) (Metric.ball y r₂) volume :=
    hRHS_int.const_mul _
  have hint_le : ∫ x in Metric.ball y r₂, ⟪pLaplaceVec p (gw x), gφ x⟫_ℝ ∂volume ≤
      ∫ x in Metric.ball y r₂,
        (-((β / 2) * (η x ^ n * v x ^ (-β - 1) * ‖gw x‖ ^ p)) +
          (2 * (p - 1) / β) ^ (p - 1) * ((n : ℝ) / p) ^ p *
            (v x ^ (p - 1 - β) * ‖gradient η x‖ ^ p)) ∂volume :=
    integral_mono_ae hgφ_int (hA_int.add hB_int) hpt
  rw [integral_add hA_int hB_int, integral_neg, integral_const_mul, integral_const_mul] at hint_le
  have hfinal : (β / 2) * ∫ x in Metric.ball y r₂, η x ^ n * v x ^ (-β - 1) * ‖gw x‖ ^ p ∂volume ≤
      (2 * (p - 1) / β) ^ (p - 1) * ((n : ℝ) / p) ^ p *
        ∫ x in Metric.ball y r₂, v x ^ (p - 1 - β) * ‖gradient η x‖ ^ p ∂volume := by
    linarith
  have hconst : (2 * (p - 1) / β) ^ (p - 1) * ((n : ℝ) / p) ^ p / (β / 2) =
      2 ^ p * (p - 1) ^ (p - 1) * ((n : ℝ) / p) ^ p / β ^ p := by
    rw [Real.div_rpow (by positivity) hβ.le, Real.mul_rpow zero_le_two (sub_pos.mpr hp1).le]
    have h2p : (2 : ℝ) ^ (p - 1) * 2 = 2 ^ p := by
      rw [← Real.rpow_add_one two_pos.ne']; congr 1; ring
    have hβp : β ^ (p - 1) * β = β ^ p := by
      rw [← Real.rpow_add_one hβ.ne']; congr 1; ring
    field_simp [hβ.ne', (Real.rpow_pos_of_pos hβ (p - 1)).ne']
    rw [← h2p, ← hβp]; ring
  calc ∫ x in Metric.ball y r₂, η x ^ n * v x ^ (-β - 1) * ‖gw x‖ ^ p ∂volume
      ≤ ((2 * (p - 1) / β) ^ (p - 1) * ((n : ℝ) / p) ^ p *
          ∫ x in Metric.ball y r₂, v x ^ (p - 1 - β) * ‖gradient η x‖ ^ p ∂volume) / (β / 2) :=
        (le_div_iff₀' (half_pos hβ)).mpr hfinal
    _ = (2 ^ p * (p - 1) ^ (p - 1) * ((n : ℝ) / p) ^ p / β ^ p) *
          ∫ x in Metric.ball y r₂, v x ^ (p - 1 - β) * ‖gradient η x‖ ^ p ∂volume := by
        rw [← hconst]; ring

end MasterCaccioppoli

end TauCeti.PDE
