/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.SemilinearHeat.Barriers

/-!
# Lifting, Trapping, Invasion, and Extinction for 1D Bistable Semilinear Heat Equations

Building on `PaperLib.Analysis.PDE.SemilinearHeat.Barriers`, this module establishes explicit
Huxley-ramp lifting and lowering barriers, finite-time trapping between two shifted traveling waves
for separated initial data, unharvested invasion and extinction cone asymptotics, and the
small-harvesting perturbation invasion theorem for one-dimensional bistable semilinear heat
equations
$$\partial_t u - \partial_{xx} u = f(u) - m(t, x)\, u$$
on $[0, \infty) \times \mathbb{R}$. All declarations live in `TauCeti.PDE`.

## Main declarations

* `exists_lift_tail_ge_of_harvest`, `exists_lower_tail_le_autonomous`,
  `exists_trapped_between_waves_of_separated`: explicit Huxley-ramp lifting and lowering barriers
  trapping separated initial data between two shifted traveling waves in finite time.
* `invasion_of_vanishing_harvest`, `tendsto_one_of_vanishing_harvest`,
  `invasion_of_travelingWave_neg_speed`, `extinction_of_travelingWave_pos_speed`:
  invasion and extinction cone asymptotics for unharvested and asymptotically vanishing-harvest
  bistable dynamics.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open MeasureTheory Real Set Filter Topology ODE
open scoped NNReal Interval

/-! ### Section 1: Huxley-Ramp Lifting/Lowering Barriers and Separated-Data Trapping -/

section LiftingAndTrapping

private lemma eventually_const_mul_exp_lt {C β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    ∃ T : ℝ, ∀ t ≥ T, C * Real.exp (-β * t) < ε := by
  have htend : Tendsto (fun t ↦ C * Real.exp (-β * t)) atTop (𝓝 0) := by
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hβ))).const_mul C
  exact Filter.eventually_atTop.mp (htend.eventually (Iio_mem_nhds hε))

private def huxleyRamp (A B μ M x₀ t x : ℝ) : ℝ :=
  A + B * Real.exp (-μ * t) + huxleyWave (x - M * t - x₀)

private lemma huxleyRamp_eq_waveSubsol (A B μ M x₀ : ℝ) :
    huxleyRamp A B μ M x₀ = waveSubsol huxleyWave M x₀ 0 μ (-B) (-A) := by
  ext t x; simp only [huxleyRamp, waveSubsol_apply, zero_mul, sub_zero]; ring

private lemma huxleyRamp_regularity (A B μ M x₀ : ℝ) (hμ : 0 ≤ μ) :
    let w := huxleyRamp A B μ M x₀
    ContinuousOn (Function.uncurry w) (Ici 0 ×ˢ univ) ∧
    StronglyMeasurable (Function.uncurry w) ∧
    (∀ T > 0, ∃ C : ℝ, ∀ t ∈ Icc 0 T, ∀ x : ℝ, |w t x| ≤ C) ∧
    (∀ t x : ℝ,
      HasDerivAt (fun s ↦ w s x)
        (-μ * B * Real.exp (-μ * t) - M * deriv huxleyWave (x - M * t - x₀)) t ∧
      ContDiffAt ℝ 2 (w t) x ∧
      deriv (deriv (w t)) x = deriv (deriv huxleyWave) (x - M * t - x₀)) ∧
    (∀ a b : ℝ, 0 < a → a ≤ b →
      ∃ C : ℝ, ∀ s ∈ Icc a b, ∀ y : ℝ, |deriv (fun r ↦ w r y) s| ≤ C) ∧
    StronglyMeasurable
      (Function.uncurry fun t x ↦ deriv (fun s ↦ w s x) t - deriv (deriv (w t)) x) ∧
    (∀ T > 0, ∃ C : ℝ, ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      |deriv (fun s ↦ w s x) t - deriv (deriv (w t)) x| ≤ C) := by
  have hreg := waveSubsol_regularity (c_b := M) (ξ₀ := x₀) (σ := 0) (β := μ) (q₀ := -B) (δ := -A)
    (contDiff_alleeCubic (1 / 2) (n := 1)).continuous.continuousOn
    (isUnitIntervalTravelingWave_huxleyWave (1 / 2)) hμ
  rw [huxleyRamp_eq_waveSubsol]
  refine ⟨hreg.1, hreg.2.1, hreg.2.2.1, fun t x ↦ ?_, hreg.2.2.2.2.1, hreg.2.2.2.2.2.1,
    hreg.2.2.2.2.2.2⟩
  have hd := hreg.2.2.2.1 t x
  simp only [zero_mul, sub_zero] at hd
  exact ⟨hd.1.congr_deriv (by ring), hd.2.1, hd.2.2⟩

private lemma abs_deriv_deriv_huxleyWave_le_deriv (z : ℝ) :
    |deriv (deriv huxleyWave) z| ≤ deriv huxleyWave z := by
  rw [(hasDerivAt_deriv_huxleyWave z).deriv, deriv_huxleyWave]
  have hm := huxleyWave_mem_Ioo z
  have hprod_pos : 0 < huxleyWave z * (1 - huxleyWave z) := mul_pos hm.1 (sub_pos.mpr hm.2)
  have h12 : |1 - 2 * huxleyWave z| ≤ 1 := abs_le.mpr ⟨by linarith [hm.2], by linarith [hm.1]⟩
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_of_pos hprod_pos]
  have hle : huxleyWave z * (1 - huxleyWave z) * |1 - 2 * huxleyWave z| / 2 ≤
      huxleyWave z * (1 - huxleyWave z) / 2 :=
    div_le_div_of_nonneg_right (mul_le_of_le_one_right hprod_pos.le h12) zero_le_two
  have h2 : Real.sqrt 2 ≤ 2 := by
    rw [← Real.sqrt_sq zero_le_two]
    exact Real.sqrt_le_sqrt (by norm_num)
  exact hle.trans (div_le_div_of_nonneg_left hprod_pos.le (Real.sqrt_pos.mpr two_pos) h2)

/-- **Huxley-ramp lifting barrier with optional decaying/compactly-supported harvesting.**
Given a compact-interval bistable nonlinearity `f`, any right-tail threshold `b > η`, target level
`b_tgt < 1`, and a `[0, 1]`-valued global Duhamel solution `u` of
`∂_t u - ∂_{xx} u = f(u) - m(t, x) u` with `u₀(x) ≥ b` for `x ≥ R` and `0 ≤ m` slab-bounded:
there exists a positive threshold `ε_lift > 0` (depending only on `f, η, b, b_tgt`) such that
whenever `m(t, x) ≤ ε_lift` outside a rectangle `[0, T₁) × (-∞, X_m)`, the solution lifts above
`b_tgt` on a right half-line at some time `T_lift ≥ T₁` (and for all later times along a moving
half-line). -/
theorem exists_lift_tail_ge_of_harvest {f : ℝ → ℝ} {η b b_tgt : ℝ}
    (hf : IsCompactIntervalBistable f η) (hb : η < b) (hb_le : b ≤ 1) (hbt_lt : b_tgt < 1) :
    ∃ ε_lift > 0, ∀ {u₀ : ℝ → ℝ} {m u : ℝ → ℝ → ℝ} {R T₁ X_m : ℝ},
      0 ≤ T₁ →
      (∀ t ≥ 0, ∀ x : ℝ, 0 ≤ m t x) →
      (∀ T > 0, ∃ B : ℝ, ∀ t ∈ Icc 0 T, ∀ x : ℝ, m t x ≤ B) →
      (∀ t ≥ T₁, ∀ x : ℝ, m t x ≤ ε_lift) →
      (∀ t ∈ Icc 0 T₁, ∀ x ≥ X_m, m t x ≤ ε_lift) →
      IsGlobalDuhamelSolution (fun t x z ↦ f z - m t x * z) u₀ u →
      (∀ t ≥ 0, ∀ x : ℝ, u t x ∈ Icc (0 : ℝ) 1) →
      (∀ x ≥ R, b ≤ u₀ x) →
      ∃ T_lift M_lift X_lift : ℝ, T₁ ≤ T_lift ∧ 0 < M_lift ∧
        ∀ t ≥ T_lift, ∀ x ≥ X_lift + M_lift * t, b_tgt ≤ u t x := by
  set b₁ : ℝ := (η + b) / 2
  set b₂ : ℝ := max ((b_tgt + 1) / 2) ((b₁ + 1) / 2)
  have hb₁_gt : η < b₁ := by dsimp only [b₁]; linarith
  have hb₁_lt : b₁ < b := by dsimp only [b₁]; linarith
  have hb₂_gt_tgt : b_tgt < b₂ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hb₂_gt_b₁ : b₁ < b₂ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hb₂_lt : b₂ < 1 := max_lt (by linarith) (by linarith)
  set γ : ℝ := (b₁ - η) / 2
  have hγ_pos : 0 < γ := half_pos (sub_pos.mpr hb₁_gt)
  have hne_seg : (Icc (b₁ - γ) b₂).Nonempty := ⟨b₁, by linarith, hb₂_gt_b₁.le⟩
  obtain ⟨u_min, hu_min_mem, hu_min⟩ := isCompact_Icc.exists_isMinOn hne_seg
    (hf.continuousOn.mono fun z hz ↦ ⟨by dsimp only [γ] at hz; linarith [hz.1, hf.eta_pos],
      hz.2.trans hb₂_lt.le⟩)
  set m₀ : ℝ := f u_min
  have hm₀_pos : 0 < m₀ := hf.pos_of_mem_Ioo_right
    ⟨by dsimp only [γ] at hu_min_mem; linarith [hu_min_mem.1], lt_of_le_of_lt hu_min_mem.2 hb₂_lt⟩
  set ρ : ℝ := 1 - b₂
  have hρ_pos : 0 < ρ := sub_pos.mpr hb₂_lt
  set m₁ : ℝ := (-derivWithin f (Icc 0 1) 0) * (ρ / 2)
  have hm₁_pos : 0 < m₁ := mul_pos (neg_pos.mpr hf.deriv_neg_at_zero) (half_pos hρ_pos)
  set ε_lift : ℝ := min (m₀ / 2) (m₁ / 2)
  have hε_pos : 0 < ε_lift := lt_min (half_pos hm₀_pos) (half_pos hm₁_pos)
  refine ⟨ε_lift, hε_pos, fun {u₀ m u R T₁ X_m} hT₁ hm_nn hm_bdd hm_t hm_x hu hu_mem hR ↦ ?_⟩
  set μ : ℝ := min (m₀ / 2) (m₁ / 2)
  have hμ_pos : 0 < μ := hε_pos
  obtain ⟨K₀, hK₀⟩ := exists_lipschitzWith_compactBistableExt hf.contDiffOn
  have hLip_f : ∀ z₁ z₂ : ℝ, |compactBistableExt f z₁ - compactBistableExt f z₂| ≤
      (K₀ : ℝ) * |z₁ - z₂| := fun z₁ z₂ ↦ by simpa [Real.dist_eq] using hK₀.dist_le_mul z₁ z₂
  obtain ⟨Bf₀, hBf₀⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (contDiff_compactBistableExt hf.contDiffOn).continuous.continuousOn
  set Bf : ℝ := max Bf₀ 0
  set κ₁ : ℝ := (ρ / 2) * γ / Real.sqrt 2
  have hκ₁_pos : 0 < κ₁ := div_pos (mul_pos (half_pos hρ_pos) hγ_pos) (Real.sqrt_pos.mpr two_pos)
  set M_lift : ℝ := 1 + (μ + Bf + ε_lift) / κ₁
  have hM_ge1 : 1 ≤ M_lift := le_add_of_nonneg_right (by positivity)
  have hM_pos : 0 < M_lift := lt_of_lt_of_le one_pos hM_ge1
  obtain ⟨z₀, hz₀⟩ := Filter.eventually_atBot.mp
    (tendsto_huxleyWave_atBot.eventually (Iio_mem_nhds hρ_pos))
  set xStar : ℝ := max R X_m - z₀
  have hphi_cut : ∀ x ≤ max R X_m, huxleyWave (x - xStar) ≤ ρ := fun x hx ↦
    (hz₀ (x - xStar) (by dsimp only [xStar]; linarith)).le
  set w : ℝ → ℝ → ℝ := huxleyRamp (b₂ - 1) (-(b₂ - b₁)) μ M_lift xStar
  have hw_le_u : ∀ t ≥ 0, ∀ x : ℝ, w t x ≤ u t x := by
    have hreg := huxleyRamp_regularity (b₂ - 1) (-(b₂ - b₁)) μ M_lift xStar hμ_pos.le
    refine le_of_classical_subsolution_isGlobalDuhamelSolution hreg.1 hreg.2.1 hreg.2.2.1
      (fun t _ x ↦ ⟨(hreg.2.2.2.1 t x).1.differentiableAt, (hreg.2.2.2.1 t x).2.1⟩)
      hreg.2.2.2.2.1 hreg.2.2.2.2.2.1 hreg.2.2.2.2.2.2 ?_
      (hu.congr_compactBistableExt_harvest hu_mem) ?_
      (compactBistableExt_harvest_lipschitz hLip_f hm_nn hm_bdd w u)
    · intro t ht x
      set z : ℝ := x - M_lift * t - xStar
      set yt : ℝ := b₂ - (b₂ - b₁) * Real.exp (-μ * t)
      have he_pos : 0 < Real.exp (-μ * t) := Real.exp_pos _
      have he_le : Real.exp (-μ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hyt_mem : yt ∈ Icc b₁ b₂ := ⟨by nlinarith, by nlinarith⟩
      have hw_eq : w t x = yt - (1 - huxleyWave z) := by
        simp only [w, huxleyRamp, yt, z]; ring
      have hw_mem : w t x ∈ Icc (-1 : ℝ) 1 := by
        have hm := huxleyWave_mem_Ioo z
        exact ⟨by linarith [hm.1, hyt_mem.1, hf.eta_pos], by linarith [hm.2, hyt_mem.2]⟩
      have hm_term : m t x * max (w t x) 0 ≤ ε_lift := by
        have hmax_le : max (w t x) 0 ≤ 1 := max_le hw_mem.2 zero_le_one
        by_cases ht1 : T₁ ≤ t
        · exact (mul_le_mul_of_nonneg_right (hm_t t ht1 x) (le_max_right _ _)).trans
            (mul_le_of_le_one_right hε_pos.le hmax_le)
        · by_cases hx1 : X_m ≤ x
          · exact (mul_le_mul_of_nonneg_right (hm_x t ⟨ht.le, le_of_not_ge ht1⟩ x hx1)
              (le_max_right _ _)).trans (mul_le_of_le_one_right hε_pos.le hmax_le)
          · have hz_le : huxleyWave z ≤ ρ :=
              (strictMono_huxleyWave.monotone (by dsimp only [z]; nlinarith)).trans
                (hphi_cut x ((le_of_not_ge hx1).trans (le_max_right R X_m)))
            have hw_np : w t x ≤ 0 := by linarith [hw_eq, hyt_mem.2]
            rw [max_eq_right hw_np, mul_zero]; exact hε_pos.le
      have hres_le : deriv (fun s ↦ w s x) t - deriv (deriv (w t)) x ≤
          μ - (M_lift - 1) * deriv huxleyWave z := by
        rw [(hreg.2.2.2.1 t x).1.deriv, (hreg.2.2.2.1 t x).2.2]
        have hd2 := (neg_le.mp (abs_le.mp (abs_deriv_deriv_huxleyWave_le_deriv z)).1)
        have hprod_le : (b₂ - b₁) * Real.exp (-μ * t) ≤ 1 :=
          (mul_le_of_le_one_right (by linarith) he_le).trans (by linarith [hf.eta_pos])
        have hyt' : -μ * (-(b₂ - b₁)) * Real.exp (-μ * t) ≤ μ := by
          have : μ * ((b₂ - b₁) * Real.exp (-μ * t)) ≤ μ * 1 :=
            mul_le_mul_of_nonneg_left hprod_le hμ_pos.le
          linarith
        dsimp only [z] at hd2 ⊢; linarith
      simp only [ht.le, ↓reduceIte]
      by_cases h1 : 1 - huxleyWave z ≤ γ
      · have hw_seg : w t x ∈ Icc (b₁ - γ) b₂ := by
          have hm := huxleyWave_mem_Ioo z
          exact ⟨by linarith [hyt_mem.1], by linarith [hyt_mem.2, hm.2]⟩
        have hf_ge : m₀ ≤ compactBistableExt f (w t x) := by
          rw [compactBistableExt_eq_of_mem_Icc f
            ⟨by dsimp only [γ] at hw_seg; linarith [hw_seg.1, hf.eta_pos],
              hw_seg.2.trans hb₂_lt.le⟩]
          exact hu_min hw_seg
        have hpos_d : 0 ≤ (M_lift - 1) * deriv huxleyWave z :=
          mul_nonneg (by linarith) (deriv_huxleyWave_pos z).le
        have hμ_le : μ ≤ m₀ / 2 := min_le_left _ _
        have hε_le : ε_lift ≤ m₀ / 2 := min_le_left _ _
        linarith
      · by_cases h2 : huxleyWave z ≤ ρ / 2
        · have hw_neg : w t x ≤ -(ρ / 2) := by linarith [hw_eq, hyt_mem.2]
          have hf_ge : m₁ ≤ compactBistableExt f (w t x) := by
            rw [compactBistableExt_of_neg f (by linarith), hf.zero_eq_zero, zero_add]
            dsimp only [m₁]; nlinarith [hf.deriv_neg_at_zero]
          have hpos_d : 0 ≤ (M_lift - 1) * deriv huxleyWave z :=
            mul_nonneg (by linarith) (deriv_huxleyWave_pos z).le
          have hμ_le : μ ≤ m₁ / 2 := min_le_right _ _
          have hε_le : ε_lift ≤ m₁ / 2 := min_le_right _ _
          linarith
        · push Not at h1 h2
          have hd_ge : κ₁ ≤ deriv huxleyWave z := by
            rw [deriv_huxleyWave]
            exact div_le_div_of_nonneg_right
              (mul_le_mul h2.le h1.le hγ_pos.le (huxleyWave_mem_Ioo z).1.le)
              (Real.sqrt_pos.mpr two_pos).le
          have hf_bd : -Bf ≤ compactBistableExt f (w t x) := by
            have hbd : |compactBistableExt f (w t x)| ≤ Bf :=
              (by simpa [Real.norm_eq_abs] using hBf₀ (w t x) hw_mem :
                |compactBistableExt f (w t x)| ≤ Bf₀).trans (le_max_left Bf₀ 0)
            linarith [(abs_le.mp hbd).1]
          have hM_mul : μ + Bf + ε_lift ≤ (M_lift - 1) * deriv huxleyWave z := by
            have hstep : μ + Bf + ε_lift = (M_lift - 1) * κ₁ := by
              dsimp only [M_lift]; field_simp [hκ₁_pos.ne']; ring
            rw [hstep]; exact mul_le_mul_of_nonneg_left hd_ge (by linarith)
          linarith
    · intro x
      have hw0 : w 0 x = b₁ - (1 - huxleyWave (x - xStar)) := by
        simp only [w, huxleyRamp, mul_zero, Real.exp_zero, sub_zero]; ring
      by_cases hxR : R ≤ x
      · linarith [hR x hxR, hw0, (huxleyWave_mem_Ioo (x - xStar)).2]
      · have hle : huxleyWave (x - xStar) ≤ ρ :=
          hphi_cut x ((le_of_not_ge hxR).trans (le_max_left R X_m))
        have hu0_nn : 0 ≤ u₀ x := by
          rw [← hu.initial_eq x]; exact (hu_mem 0 le_rfl x).1
        linarith [hw0, hle, hb₂_gt_b₁]
  set gap : ℝ := (b₂ - b_tgt) / 2
  have hgap_pos : 0 < gap := half_pos (sub_pos.mpr hb₂_gt_tgt)
  obtain ⟨T_exp, hT_exp⟩ := eventually_const_mul_exp_lt (C := b₂ - b₁) hμ_pos hgap_pos
  obtain ⟨Z_top, hZ_top⟩ := Filter.eventually_atTop.mp
    (tendsto_huxleyWave_atTop.eventually (Ioi_mem_nhds (by linarith : 1 - gap < 1)))
  refine ⟨max T₁ (max T_exp 0), M_lift, xStar + Z_top, le_max_left _ _, hM_pos, fun t ht x hx ↦ ?_⟩
  have ht_nn : 0 ≤ t := hT₁.trans ((le_max_left _ _).trans ht)
  have hexp_lt : (b₂ - b₁) * Real.exp (-μ * t) < gap :=
    hT_exp t (((le_max_left _ _).trans (le_max_right _ _)).trans ht)
  have hphi_gt : 1 - gap < huxleyWave (x - M_lift * t - xStar) := hZ_top _ (by linarith)
  have hw_val : w t x =
      b₂ - (b₂ - b₁) * Real.exp (-μ * t) - (1 - huxleyWave (x - M_lift * t - xStar)) := by
    simp only [w, huxleyRamp]; ring
  dsimp only [gap] at hexp_lt hphi_gt
  linarith [hw_le_u t ht_nn x]

/-- **Huxley-ramp lowering barrier** for the autonomous bistable equation `∂_t u - ∂_{xx} u = f(u)`:
if `u₀(x) ≤ a < η` for `x ≤ -R`, then for any target `a_tgt > 0`, there exist `T_low ≥ 0`,
`M_low > 0`, and `X_low ∈ ℝ` such that `u(t, x) ≤ a_tgt` for all `t ≥ T_low` and
`x ≤ X_low - M_low * t`. -/
theorem exists_lower_tail_le_autonomous {f u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {η a a_tgt R : ℝ}
    (hf : IsCompactIntervalBistable f η) (ha : a < η) (hat0 : 0 < a_tgt)
    (hu : IsGlobalDuhamelSolution (fun _ _ z ↦ f z) u₀ u)
    (hu_mem : ∀ t ≥ 0, ∀ x : ℝ, u t x ∈ Icc (0 : ℝ) 1)
    (hR : ∀ x ≤ -R, u₀ x ≤ a) :
    ∃ T_low M_low X_low : ℝ, 0 ≤ T_low ∧ 0 < M_low ∧
      ∀ t ≥ T_low, ∀ x ≤ X_low - M_low * t, u t x ≤ a_tgt := by
  set a₁ : ℝ := (a + η) / 2
  set a₂ : ℝ := min (a_tgt / 2) (a₁ / 2)
  have ha₁_gt : a < a₁ := by dsimp only [a₁]; linarith
  have ha₁_lt : a₁ < η := by dsimp only [a₁]; linarith
  have ha₀_le_a : 0 ≤ a := by
    have h0 := (hu_mem 0 le_rfl (-R)).1; rw [hu.initial_eq] at h0; exact h0.trans (hR (-R) le_rfl)
  have ha₂_pos : 0 < a₂ := lt_min (half_pos hat0) (half_pos (by linarith))
  have ha₂_lt_tgt : a₂ < a_tgt := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hat0)
  have ha₂_lt_a₁ : a₂ < a₁ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self (by linarith))
  set γ : ℝ := (η - a₁) / 2
  have hγ_pos : 0 < γ := half_pos (sub_pos.mpr ha₁_lt)
  have hne_seg : (Icc a₂ (a₁ + γ)).Nonempty := ⟨a₁, ha₂_lt_a₁.le, by linarith⟩
  obtain ⟨u_max, hu_max_mem, hu_max⟩ := isCompact_Icc.exists_isMaxOn hne_seg
    (hf.continuousOn.mono fun z hz ↦ ⟨ha₂_pos.le.trans hz.1,
      by dsimp only [γ] at hz; linarith [hz.2, hf.eta_lt_one]⟩)
  set m₀ : ℝ := -f u_max
  have hm₀_pos : 0 < m₀ := neg_pos.mpr (hf.neg_of_mem_Ioo_left
    ⟨lt_of_lt_of_le ha₂_pos hu_max_mem.1, by dsimp only [γ] at hu_max_mem; linarith [hu_max_mem.2]⟩)
  set m₁ : ℝ := (-derivWithin f (Icc 0 1) 1) * (a₂ / 2)
  have hm₁_pos : 0 < m₁ := mul_pos (neg_pos.mpr hf.deriv_neg_at_one) (half_pos ha₂_pos)
  set μ : ℝ := min m₀ m₁
  have hμ_pos : 0 < μ := lt_min hm₀_pos hm₁_pos
  obtain ⟨K₀, hK₀⟩ := exists_lipschitzWith_compactBistableExt hf.contDiffOn
  obtain ⟨Bf₀, hBf₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (contDiff_compactBistableExt hf.contDiffOn).continuous.continuousOn
  set Bf : ℝ := max Bf₀ 0
  set κ₁ : ℝ := γ * (a₂ / 2) / Real.sqrt 2
  have hκ₁_pos : 0 < κ₁ := div_pos (mul_pos hγ_pos (half_pos ha₂_pos)) (Real.sqrt_pos.mpr two_pos)
  set M_low : ℝ := 1 + (μ + Bf) / κ₁
  have hM_ge1 : 1 ≤ M_low := le_add_of_nonneg_right (by positivity)
  have hM_pos : 0 < M_low := lt_of_lt_of_le one_pos hM_ge1
  obtain ⟨z₀, hz₀⟩ := Filter.eventually_atTop.mp
    (tendsto_huxleyWave_atTop.eventually (Ioi_mem_nhds (by linarith : 1 - a₁ < 1)))
  set xStar : ℝ := -R - z₀
  set W : ℝ → ℝ → ℝ := huxleyRamp a₂ (a₁ - a₂) μ (-M_low) xStar
  have hu_le_W : ∀ t ≥ 0, ∀ x : ℝ, u t x ≤ W t x := by
    have hreg := huxleyRamp_regularity a₂ (a₁ - a₂) μ (-M_low) xStar hμ_pos.le
    refine le_of_classical_supersolution_isGlobalDuhamelSolution hreg.1 hreg.2.1 hreg.2.2.1
      (fun t _ x ↦ ⟨(hreg.2.2.2.1 t x).1.differentiableAt, (hreg.2.2.2.1 t x).2.1⟩)
      hreg.2.2.2.2.1 hreg.2.2.2.2.2.1 hreg.2.2.2.2.2.2 ?_
      (hu.congr_compactBistableExt hf.contDiffOn hu_mem) ?_
      (fun _ _ ↦ ⟨(K₀ : ℝ), K₀.coe_nonneg, fun t _ x ↦
        (le_abs_self _).trans (by simpa [Real.dist_eq] using hK₀.dist_le_mul (u t x) (W t x))⟩)
    · intro t ht x
      set z : ℝ := x - (-M_low) * t - xStar
      set yt : ℝ := a₂ + (a₁ - a₂) * Real.exp (-μ * t)
      have he_pos : 0 < Real.exp (-μ * t) := Real.exp_pos _
      have he_le : Real.exp (-μ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hyt_mem : yt ∈ Icc a₂ a₁ := ⟨by nlinarith, by nlinarith⟩
      have hW_eq : W t x = yt + huxleyWave z := by simp only [W, huxleyRamp, yt, z]
      have hW_mem : W t x ∈ Icc (0 : ℝ) 2 := by
        have hm := huxleyWave_mem_Ioo z
        exact ⟨by linarith [hm.1, hyt_mem.1], by linarith [hm.2, hyt_mem.2, hf.eta_lt_one]⟩
      have hres_ge : -μ + (M_low - 1) * deriv huxleyWave z ≤
          deriv (fun s ↦ W s x) t - deriv (deriv (W t)) x := by
        rw [(hreg.2.2.2.1 t x).1.deriv, (hreg.2.2.2.1 t x).2.2]
        have hd2 := (abs_le.mp (abs_deriv_deriv_huxleyWave_le_deriv z)).2
        have hprod_le : (a₁ - a₂) * Real.exp (-μ * t) ≤ 1 :=
          (mul_le_of_le_one_right (by linarith) he_le).trans (by linarith [hf.eta_lt_one])
        have hyt' : -μ ≤ -μ * (a₁ - a₂) * Real.exp (-μ * t) := by
          have : μ * ((a₁ - a₂) * Real.exp (-μ * t)) ≤ μ * 1 :=
            mul_le_mul_of_nonneg_left hprod_le hμ_pos.le
          linarith
        dsimp only [z] at hd2 ⊢; linarith
      change compactBistableExt f (W t x) ≤ _
      by_cases h1 : huxleyWave z ≤ γ
      · have hW_seg : W t x ∈ Icc a₂ (a₁ + γ) := by
          have hm := huxleyWave_mem_Ioo z
          exact ⟨by linarith [hyt_mem.1, hm.1], by linarith [hyt_mem.2]⟩
        have hf_le : compactBistableExt f (W t x) ≤ -m₀ := by
          rw [compactBistableExt_eq_of_mem_Icc f ⟨ha₂_pos.le.trans hW_seg.1,
            by dsimp only [γ] at hW_seg; linarith [hW_seg.2, hf.eta_lt_one]⟩]
          have hle_max : f (W t x) ≤ f u_max := hu_max hW_seg
          dsimp only [m₀]; linarith
        have hpos_d : 0 ≤ (M_low - 1) * deriv huxleyWave z :=
          mul_nonneg (by linarith) (deriv_huxleyWave_pos z).le
        have hμ_le : μ ≤ m₀ := min_le_left _ _
        linarith
      · by_cases h2 : 1 - huxleyWave z ≤ a₂ / 2
        · have hW_gt : 1 + a₂ / 2 ≤ W t x := by linarith [hW_eq, hyt_mem.1]
          have hf_le : compactBistableExt f (W t x) ≤ -m₁ := by
            rw [compactBistableExt_of_gt_one f (by linarith), hf.one_eq_zero, zero_add]
            dsimp only [m₁]; nlinarith [hf.deriv_neg_at_one]
          have hpos_d : 0 ≤ (M_low - 1) * deriv huxleyWave z :=
            mul_nonneg (by linarith) (deriv_huxleyWave_pos z).le
          have hμ_le : μ ≤ m₁ := min_le_right _ _
          linarith
        · push Not at h1 h2
          have hd_ge : κ₁ ≤ deriv huxleyWave z := by
            rw [deriv_huxleyWave]
            exact div_le_div_of_nonneg_right
              (mul_le_mul h1.le h2.le (half_pos ha₂_pos).le (huxleyWave_mem_Ioo z).1.le)
              (Real.sqrt_pos.mpr two_pos).le
          have hf_bd : compactBistableExt f (W t x) ≤ Bf :=
            (le_abs_self _).trans ((by simpa [Real.norm_eq_abs] using hBf₀ (W t x) hW_mem :
              |compactBistableExt f (W t x)| ≤ Bf₀).trans (le_max_left _ _))
          have hM_mul : μ + Bf ≤ (M_low - 1) * deriv huxleyWave z := by
            have hstep : μ + Bf = (M_low - 1) * κ₁ := by
              dsimp only [M_low]; field_simp [hκ₁_pos.ne']; ring
            rw [hstep]; exact mul_le_mul_of_nonneg_left hd_ge (by linarith)
          linarith
    · intro x
      have hW0 : W 0 x = a₁ + huxleyWave (x - xStar) := by
        simp only [W, huxleyRamp, mul_zero, Real.exp_zero, sub_zero]; ring
      by_cases hxR : x ≤ -R
      · linarith [hR x hxR, hW0, (huxleyWave_mem_Ioo (x - xStar)).1]
      · have hge : 1 - a₁ < huxleyWave (x - xStar) :=
          hz₀ (x - xStar) (by dsimp only [xStar]; linarith)
        have hu0_le : u₀ x ≤ 1 := by
          rw [← hu.initial_eq x]; exact (hu_mem 0 le_rfl x).2
        linarith [hW0, hge]
  set gap : ℝ := (a_tgt - a₂) / 2
  have hgap_pos : 0 < gap := half_pos (sub_pos.mpr ha₂_lt_tgt)
  obtain ⟨T_exp, hT_exp⟩ := eventually_const_mul_exp_lt (C := a₁ - a₂) hμ_pos hgap_pos
  obtain ⟨Z_bot, hZ_bot⟩ := Filter.eventually_atBot.mp
    (tendsto_huxleyWave_atBot.eventually (Iio_mem_nhds hgap_pos))
  refine ⟨max T_exp 0, M_low, xStar + Z_bot, le_max_right _ _, hM_pos, fun t ht x hx ↦ ?_⟩
  have ht_nn : 0 ≤ t := (le_max_right _ _).trans ht
  have hexp_lt : (a₁ - a₂) * Real.exp (-μ * t) < gap := hT_exp t ((le_max_left _ _).trans ht)
  have hphi_lt : huxleyWave (x - (-M_low) * t - xStar) < gap := hZ_bot _ (by linarith)
  have hW_val : W t x = a₂ + (a₁ - a₂) * Real.exp (-μ * t) +
      huxleyWave (x - (-M_low) * t - xStar) := rfl
  dsimp only [gap] at hexp_lt hphi_lt
  linarith [hu_le_W t ht_nn x]

/-- **Finite-time trapping between two shifted traveling waves.** For any `[0, 1]`-valued global
Duhamel solution `u` of `∂_t u - ∂_{xx} u = f(u)` with separated initial data
(`u₀(x) ≤ a < η` for `x ≤ -R` and `u₀(x) ≥ b > η` for `x ≥ R`) and any margin `δ₀ > 0`,
there exist a finite time `T₀ ≥ 0` and shifts `ξ₁ ≤ ξ₂` such that
`U(x - ξ₂) - δ₀ ≤ u(T₀, x) ≤ U(x - ξ₁) + δ₀` for all `x ∈ ℝ`. -/
theorem exists_trapped_between_waves_of_separated {f U u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {η c a b R δ₀ : ℝ}
    (hf : IsCompactIntervalBistable f η) (hU : IsUnitIntervalTravelingWave f c U)
    (ha : a < η) (hb : η < b) (hδ₀ : 0 < δ₀)
    (hu : IsGlobalDuhamelSolution (fun _ _ z ↦ f z) u₀ u)
    (hu_mem : ∀ t ≥ 0, ∀ x : ℝ, u t x ∈ Icc (0 : ℝ) 1)
    (hL : ∀ x ≤ -R, u₀ x ≤ a) (hR : ∀ x ≥ R, b ≤ u₀ x) :
    ∃ T₀ ξ₁ ξ₂ : ℝ, 0 ≤ T₀ ∧ ξ₁ ≤ ξ₂ ∧
      ∀ x : ℝ, U (x - ξ₂) - δ₀ ≤ u T₀ x ∧ u T₀ x ≤ U (x - ξ₁) + δ₀ := by
  have hb_le : b ≤ 1 := by
    have h1 := (hu_mem 0 le_rfl R).2; rw [hu.initial_eq] at h1; exact (hR R le_rfl).trans h1
  set b_tgt : ℝ := max ((η + 1) / 2) (1 - δ₀ / 2)
  have hbt_lt : b_tgt < 1 := max_lt (by linarith [hf.eta_lt_one]) (by linarith)
  set a_tgt : ℝ := min (η / 2) (δ₀ / 2)
  have hat0 : 0 < a_tgt := lt_min (half_pos hf.eta_pos) (half_pos hδ₀)
  obtain ⟨ε_lift, hε_lift, hlift⟩ := exists_lift_tail_ge_of_harvest hf hb hb_le hbt_lt
  have hu0 : IsGlobalDuhamelSolution (fun _ _ z ↦ f z - 0 * z) u₀ u := by simpa using hu
  obtain ⟨T_lift, M_lift, X_lift, hTl_nn, _, hTl⟩ :=
    hlift (m := fun _ _ ↦ 0) (R := R) (T₁ := 0) (X_m := 0) le_rfl (fun _ _ _ ↦ le_rfl)
      (fun _ _ ↦ ⟨0, fun _ _ _ ↦ le_rfl⟩) (fun _ _ _ ↦ hε_lift.le) (fun _ _ _ _ ↦ hε_lift.le)
      hu0 hu_mem hR
  obtain ⟨T_low, M_low, X_low, _, _, hTlo⟩ :=
    exists_lower_tail_le_autonomous hf ha hat0 hu hu_mem hL
  set T₀ : ℝ := max T_lift T_low
  have hT₀_nn : 0 ≤ T₀ := hTl_nn.trans (le_max_left _ _)
  set X_pos : ℝ := X_lift + M_lift * T₀
  set X_neg : ℝ := X_low - M_low * T₀
  have hge_pos : ∀ x ≥ X_pos, 1 - δ₀ / 2 ≤ u T₀ x := fun x hx ↦
    (le_max_right _ _).trans (hTl T₀ (le_max_left _ _) x hx)
  have hle_neg : ∀ x ≤ X_neg, u T₀ x ≤ δ₀ / 2 := fun x hx ↦
    (hTlo T₀ (le_max_right _ _) x hx).trans (min_le_right _ _)
  obtain ⟨z_bot, hz_bot⟩ := Filter.eventually_atBot.mp (hU.2.2.1.eventually (Iio_mem_nhds hδ₀))
  obtain ⟨z_top, hz_top⟩ := Filter.eventually_atTop.mp
    (hU.2.2.2.eventually (Ioi_mem_nhds (by linarith : 1 - δ₀ < 1)))
  set ξ₁ : ℝ := X_neg - z_top
  set ξ₂ : ℝ := max ξ₁ (X_pos - z_bot)
  refine ⟨T₀, ξ₁, ξ₂, hT₀_nn, le_max_left _ _, fun x ↦ ⟨?_, ?_⟩⟩
  · by_cases hx : X_pos ≤ x
    · linarith [(hU.2.1 (x - ξ₂)).2, hge_pos x hx]
    · have hz : x - ξ₂ ≤ z_bot := by
        have : X_pos - z_bot ≤ ξ₂ := le_max_right _ _
        linarith
      linarith [hz_bot (x - ξ₂) hz, (hu_mem T₀ hT₀_nn x).1]
  · by_cases hx : x ≤ X_neg
    · linarith [(hU.2.1 (x - ξ₁)).1, hle_neg x hx]
    · have hz : z_top ≤ x - ξ₁ := by dsimp only [ξ₁]; linarith
      linarith [hz_top (x - ξ₁) hz, (hu_mem T₀ hT₀_nn x).2]

end LiftingAndTrapping

/-! ### Section 2: Invasion, Extinction, and Small-Harvesting Perturbation Invasion -/

section InvasionAndExtinction

/-- **Small-harvesting perturbation invasion theorem.** Let `f` be a compact-interval bistable
nonlinearity with an invading monotone traveling wave `(c, U)` (`c < 0`). Let `θ` be a
`[0, 1]`-valued global Duhamel solution of `∂_t θ - ∂_{xx} θ = f(θ) - m(t, x) θ` with nonnegative
slab-bounded harvesting `m` that decays uniformly to `0` as `t → ∞` and vanishes as `x → +∞`
uniformly on finite time slabs `[0, T]`. If the initial datum satisfies `b ≤ u₀(x)` for `x ≥ R`
with `η < b`, then for every cone speed `v > c` and every `δ > 0`, there exists `T₂ > 0` such that
`1 - δ ≤ θ(t, x)` for all `t ≥ T₂` and all `x ≥ v * t`. -/
theorem invasion_of_vanishing_harvest {f U u₀ : ℝ → ℝ} {m θ : ℝ → ℝ → ℝ} {η c b R v δ : ℝ}
    (hf : IsCompactIntervalBistable f η) (hU : IsUnitIntervalTravelingWave f c U)
    (hU_pos : ∀ s : ℝ, 0 < deriv U s) (hb : η < b) (hv : c < v) (hδ : 0 < δ)
    (hm_nn : ∀ t ≥ 0, ∀ x : ℝ, 0 ≤ m t x)
    (hm_bdd : ∀ T > 0, ∃ B : ℝ, ∀ t ∈ Icc 0 T, ∀ x : ℝ, m t x ≤ B)
    (hm_time : ∀ ε > 0, ∃ T₁ ≥ 0, ∀ t ≥ T₁, ∀ x : ℝ, m t x ≤ ε)
    (hm_space : ∀ T > 0, ∀ ε > 0, ∃ X : ℝ, ∀ t ∈ Icc 0 T, ∀ x ≥ X, m t x ≤ ε)
    (hθ : IsGlobalDuhamelSolution (fun t x z ↦ f z - m t x * z) u₀ θ)
    (hθ_mem : ∀ t ≥ 0, ∀ x : ℝ, θ t x ∈ Icc (0 : ℝ) 1)
    (hR : ∀ x ≥ R, b ≤ u₀ x) :
    ∃ T₂ > 0, ∀ t ≥ T₂, ∀ x ≥ v * t, 1 - δ ≤ θ t x := by
  have hb_le : b ≤ 1 := by
    have h1 := (hθ_mem 0 le_rfl R).2; rw [hθ.initial_eq] at h1; exact (hR R le_rfl).trans h1
  obtain ⟨δ₀, β, σ, K_f, κ₀, hδ₀_pos, hδ₀_lt, hβ, hσ, hKf, hκ₀_pos, hLip_f, hd_f, hκ₀, hσ_cond⟩ :=
    exists_bistable_barrier_constants hf hU hU_pos
  set γ_c : ℝ := (v - c) / 2
  have hγc_pos : 0 < γ_c := half_pos (sub_pos.mpr hv)
  set δ' : ℝ := min (min (δ / 3) (δ₀ / 2)) (γ_c * κ₀ / (K_f + β))
  have hδ'_pos : 0 < δ' := lt_min (lt_min (by positivity) (half_pos hδ₀_pos)) (by positivity)
  have hδ'_le_δ : δ' ≤ δ / 3 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ'_le_δ₀ : δ' ≤ δ₀ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ'_le_cap : δ' ≤ γ_c * κ₀ / (K_f + β) := min_le_right _ _
  set b_tgt : ℝ := max ((η + 1) / 2) (1 - δ₀ / 2)
  have hbt_lt : b_tgt < 1 := max_lt (by linarith [hf.eta_lt_one]) (by linarith)
  obtain ⟨ε_lift, hε_lift, hlift⟩ := exists_lift_tail_ge_of_harvest hf hb hb_le hbt_lt
  set ε : ℝ := min ε_lift (β * δ')
  have hε_pos : 0 < ε := lt_min hε_lift (mul_pos hβ hδ'_pos)
  obtain ⟨T₁, hT₁_nn, hT₁_m⟩ := hm_time ε hε_pos
  obtain ⟨X_m, hXm⟩ := hm_space (T₁ + 1) (by linarith) ε hε_pos
  obtain ⟨T_lift, M_lift, X_lift, hTl_ge, _, hTl⟩ :=
    hlift hT₁_nn hm_nn hm_bdd
      (fun t ht x ↦ (hT₁_m t ht x).trans (min_le_left _ _))
      (fun t ht x hx ↦ (hXm t ⟨ht.1, by linarith [ht.2]⟩ x hx).trans (min_le_left _ _))
      hθ hθ_mem hR
  have hTl_nn : 0 ≤ T_lift := hT₁_nn.trans hTl_ge
  set X_pos : ℝ := X_lift + M_lift * T_lift
  have hge_pos : ∀ x ≥ X_pos, 1 - δ₀ / 2 ≤ θ T_lift x := fun x hx ↦
    (le_max_right _ _).trans (hTl T_lift le_rfl x hx)
  set q₀ : ℝ := δ₀ - δ'
  have hq₀_pos : 0 < q₀ := by dsimp only [q₀]; linarith
  obtain ⟨z_bot, hz_bot⟩ := Filter.eventually_atBot.mp
    (hU.2.2.1.eventually (Iio_mem_nhds hδ₀_pos))
  set ξ₀ : ℝ := X_pos - z_bot
  have hinit_sh : ∀ x : ℝ, waveSubsol U (c + γ_c) ξ₀ σ β q₀ δ' 0 x ≤ θ T_lift x := fun x ↦ by
    rw [waveSubsol_zero, show δ' + q₀ = δ₀ by dsimp only [q₀]; ring]
    by_cases hx : X_pos ≤ x
    · linarith [(hU.2.1 (x - ξ₀)).2, hge_pos x hx]
    · have hz : x - ξ₀ ≤ z_bot := by dsimp only [ξ₀]; linarith
      linarith [hz_bot (x - ξ₀) hz, (hθ_mem T_lift hTl_nn x).1]
  have hbar := waveSubsol_le_of_harvest_isGlobalDuhamelSolution (m := fun τ x ↦ m (T_lift + τ) x)
    (c := c) (γ_c := γ_c) (ξ₀ := ξ₀) (q₀ := q₀) (δ := δ') (ε := ε)
    hf hU hU_pos hβ hσ hLip_f hd_f hκ₀ hσ_cond hγc_pos.le hq₀_pos.le hδ'_pos.le
    (by dsimp only [q₀]; linarith) (min_le_right _ _)
    (by
      have h1 : δ' * (K_f + β) ≤ γ_c * κ₀ := (le_div_iff₀ (by positivity)).mp hδ'_le_cap
      have h2 : ε ≤ β * δ' := min_le_right _ _
      linarith)
    (fun τ hτ x ↦ hm_nn (T_lift + τ) (by linarith) x)
    (fun τ hτ x ↦ hT₁_m (T_lift + τ) (by linarith) x)
    (hθ.timeShift hTl_nn) (fun τ hτ x ↦ hθ_mem (T_lift + τ) (by linarith) x) hinit_sh
  obtain ⟨Z_top, hZ_top⟩ := Filter.eventually_atTop.mp
    (hU.2.2.2.eventually (Ioi_mem_nhds (by linarith : 1 - δ' < 1)))
  obtain ⟨τ₁, hτ₁⟩ := eventually_const_mul_exp_lt (C := q₀) hβ hδ'_pos
  set τ_z : ℝ := (Z_top + ξ₀ + σ * q₀ - v * T_lift) / γ_c
  set τ₀ : ℝ := max 1 (max τ₁ τ_z)
  have hτ₀_pos : 0 < τ₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨T_lift + τ₀, by linarith, fun t ht x hx ↦ ?_⟩
  set τ : ℝ := t - T_lift
  have hτ_ge : τ₀ ≤ τ := by dsimp only [τ]; linarith
  have hτ_nn : 0 ≤ τ := hτ₀_pos.le.trans hτ_ge
  have hτ_τ₁ : τ₁ ≤ τ := ((le_max_left _ _).trans (le_max_right _ _)).trans hτ_ge
  have hτ_z : τ_z ≤ τ := ((le_max_right _ _).trans (le_max_right _ _)).trans hτ_ge
  have hz_ge : Z_top ≤ x - (c + γ_c) * τ - ξ₀ - σ * q₀ * (1 - Real.exp (-β * τ)) := by
    have hmul : Z_top + ξ₀ + σ * q₀ - v * T_lift ≤ τ * γ_c := (div_le_iff₀ hγc_pos).mp hτ_z
    have hvt : v * t = v * T_lift + (c + 2 * γ_c) * τ := by dsimp only [τ, γ_c]; ring
    have hexp_pos : 0 < Real.exp (-β * τ) := Real.exp_pos _
    have hσq : σ * q₀ * (1 - Real.exp (-β * τ)) ≤ σ * q₀ := by nlinarith [mul_pos hσ hq₀_pos]
    linarith
  have hU_gt : 1 - δ' < U (x - (c + γ_c) * τ - ξ₀ - σ * q₀ * (1 - Real.exp (-β * τ))) :=
    hZ_top _ hz_ge
  have hq_lt : q₀ * Real.exp (-β * τ) < δ' := hτ₁ τ hτ_τ₁
  have hstep := hbar τ hτ_nn x
  rw [show T_lift + τ = t by dsimp only [τ]; ring, waveSubsol_apply] at hstep
  linarith

/-- Under the hypotheses of `invasion_of_vanishing_harvest` with an invading wave (`c < 0`),
the solution converges pointwise to `1` everywhere on `ℝ` as `t → ∞`. -/
theorem tendsto_one_of_vanishing_harvest {f U u₀ : ℝ → ℝ} {m θ : ℝ → ℝ → ℝ} {η c b R : ℝ}
    (hf : IsCompactIntervalBistable f η) (hU : IsUnitIntervalTravelingWave f c U)
    (hU_pos : ∀ s : ℝ, 0 < deriv U s) (hc : c < 0) (hb : η < b)
    (hm_nn : ∀ t ≥ 0, ∀ x : ℝ, 0 ≤ m t x)
    (hm_bdd : ∀ T > 0, ∃ B : ℝ, ∀ t ∈ Icc 0 T, ∀ x : ℝ, m t x ≤ B)
    (hm_time : ∀ ε > 0, ∃ T₁ ≥ 0, ∀ t ≥ T₁, ∀ x : ℝ, m t x ≤ ε)
    (hm_space : ∀ T > 0, ∀ ε > 0, ∃ X : ℝ, ∀ t ∈ Icc 0 T, ∀ x ≥ X, m t x ≤ ε)
    (hθ : IsGlobalDuhamelSolution (fun t x z ↦ f z - m t x * z) u₀ θ)
    (hθ_mem : ∀ t ≥ 0, ∀ x : ℝ, θ t x ∈ Icc (0 : ℝ) 1)
    (hR : ∀ x ≥ R, b ≤ u₀ x) (x : ℝ) :
    Tendsto (fun t ↦ θ t x) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨T₂, hT₂, hinv⟩ := invasion_of_vanishing_harvest (v := c / 2) (δ := δ / 2)
    hf hU hU_pos hb (by linarith) (half_pos hδ) hm_nn hm_bdd hm_time hm_space hθ hθ_mem hR
  refine Filter.eventually_atTop.mpr ⟨max T₂ (2 * |x| / (-c)), fun t ht ↦ ?_⟩
  have ht_T₂ : T₂ ≤ t := (le_max_left _ _).trans ht
  have hx_ge : (c / 2) * t ≤ x := by
    have hmul : 2 * |x| ≤ t * (-c) :=
      (div_le_iff₀ (neg_pos.mpr hc)).mp ((le_max_right _ _).trans ht)
    linarith [neg_le_abs x]
  have hge := hinv t ht_T₂ x hx_ge
  have hle := (hθ_mem t (hT₂.le.trans ht_T₂) x).2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Unharvested invasion cone asymptotics** (`c < 0`): for a `[0, 1]`-valued global Duhamel
solution of `∂_t u - ∂_{xx} u = f(u)` with `u₀(x) ≥ b > η` on `[R, ∞)`, every cone `x ≥ v * t`
with `v > c` invades uniformly to `1`, and `u(t, x) → 1` pointwise everywhere on `ℝ`. -/
theorem invasion_of_travelingWave_neg_speed {f U u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {η c b R : ℝ}
    (hf : IsCompactIntervalBistable f η) (hU : IsUnitIntervalTravelingWave f c U)
    (hU_pos : ∀ s : ℝ, 0 < deriv U s) (hc : c < 0) (hb : η < b)
    (hu : IsGlobalDuhamelSolution (fun _ _ z ↦ f z) u₀ u)
    (hu_mem : ∀ t ≥ 0, ∀ x : ℝ, u t x ∈ Icc (0 : ℝ) 1)
    (hR : ∀ x ≥ R, b ≤ u₀ x) :
    (∀ v > c, ∀ δ > 0, ∃ T₂ > 0, ∀ t ≥ T₂, ∀ x ≥ v * t, 1 - δ ≤ u t x) ∧
      ∀ x : ℝ, Tendsto (fun t ↦ u t x) atTop (𝓝 1) := by
  have hu0 : IsGlobalDuhamelSolution (fun _ _ z ↦ f z - 0 * z) u₀ u := by simpa using hu
  exact ⟨fun v hv δ hδ ↦ invasion_of_vanishing_harvest (m := fun _ _ ↦ 0) hf hU hU_pos hb hv hδ
      (fun _ _ _ ↦ le_rfl) (fun _ _ ↦ ⟨0, fun _ _ _ ↦ le_rfl⟩)
      (fun _ hε ↦ ⟨0, le_rfl, fun _ _ _ ↦ hε.le⟩) (fun _ _ _ hε ↦ ⟨0, fun _ _ _ _ ↦ hε.le⟩)
      hu0 hu_mem hR,
    fun x ↦ tendsto_one_of_vanishing_harvest (m := fun _ _ ↦ 0) hf hU hU_pos hc hb
      (fun _ _ _ ↦ le_rfl) (fun _ _ ↦ ⟨0, fun _ _ _ ↦ le_rfl⟩)
      (fun _ hε ↦ ⟨0, le_rfl, fun _ _ _ ↦ hε.le⟩) (fun _ _ _ hε ↦ ⟨0, fun _ _ _ _ ↦ hε.le⟩)
      hu0 hu_mem hR x⟩

/-- **Unharvested extinction cone asymptotics** (`0 < c`): for a `[0, 1]`-valued global Duhamel
solution of `∂_t u - ∂_{xx} u = f(u)` with `u₀(x) ≤ a < η` on `(-∞, -R]`, every cone `x ≤ v * t`
with `v < c` goes uniformly extinct to `0`, and `u(t, x) → 0` pointwise everywhere on `ℝ`. -/
theorem extinction_of_travelingWave_pos_speed {f U u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {η c a R : ℝ}
    (hf : IsCompactIntervalBistable f η) (hU : IsUnitIntervalTravelingWave f c U)
    (hU_pos : ∀ s : ℝ, 0 < deriv U s) (hc : 0 < c) (ha : a < η)
    (hu : IsGlobalDuhamelSolution (fun _ _ z ↦ f z) u₀ u)
    (hu_mem : ∀ t ≥ 0, ∀ x : ℝ, u t x ∈ Icc (0 : ℝ) 1)
    (hL : ∀ x ≤ -R, u₀ x ≤ a) :
    (∀ v < c, ∀ δ > 0, ∃ T₂ > 0, ∀ t ≥ T₂, ∀ x ≤ v * t, u t x ≤ δ) ∧
      ∀ x : ℝ, Tendsto (fun t ↦ u t x) atTop (𝓝 0) := by
  obtain ⟨δ₀, β, σ, K_f, κ₀, hδ₀_pos, hδ₀_lt, hβ, hσ, _, _, hLip_f, hd_f, hκ₀, hσ_cond⟩ :=
    exists_bistable_barrier_constants hf hU hU_pos
  set a_tgt : ℝ := min (η / 2) (δ₀ / 2)
  have hat0 : 0 < a_tgt := lt_min (half_pos hf.eta_pos) (half_pos hδ₀_pos)
  obtain ⟨T_low, M_low, X_low, hTlo_nn, _, hTlo⟩ :=
    exists_lower_tail_le_autonomous hf ha hat0 hu hu_mem hL
  set X_neg : ℝ := X_low - M_low * T_low
  have hle_neg : ∀ x ≤ X_neg, u T_low x ≤ δ₀ / 2 := fun x hx ↦
    (hTlo T_low le_rfl x hx).trans (min_le_right _ _)
  obtain ⟨z_top, hz_top⟩ := Filter.eventually_atTop.mp
    (hU.2.2.2.eventually (Ioi_mem_nhds (by linarith : 1 - δ₀ < 1)))
  set ξ₀ : ℝ := X_neg - z_top
  have hinit_sh : ∀ x : ℝ, u T_low x ≤ U (x - ξ₀) + δ₀ := fun x ↦ by
    by_cases hx : x ≤ X_neg
    · linarith [(hU.2.1 (x - ξ₀)).1, hle_neg x hx]
    · have hz : z_top ≤ x - ξ₀ := by dsimp only [ξ₀]; linarith
      linarith [hz_top (x - ξ₀) hz, (hu_mem T_low hTlo_nn x).2]
  have hsup := le_waveSupersol_autonomous (ξ₀ := ξ₀) (q₀ := δ₀)
    hf hU hU_pos hβ hσ hLip_f hd_f hκ₀ hσ_cond hδ₀_pos.le le_rfl (hu.timeShift hTlo_nn)
    (fun τ hτ x ↦ hu_mem (T_low + τ) (by linarith) x) hinit_sh
  have hcone : ∀ v < c, ∀ δ > 0, ∃ T₂ > 0, ∀ t ≥ T₂, ∀ x ≤ v * t, u t x ≤ δ := by
    intro v hv δ hδ
    obtain ⟨Z_bot, hZ_bot⟩ := Filter.eventually_atBot.mp
      (hU.2.2.1.eventually (Iio_mem_nhds (half_pos hδ)))
    obtain ⟨τ₁, hτ₁⟩ := eventually_const_mul_exp_lt (C := δ₀) hβ (half_pos hδ)
    have hgap : 0 < c - v := sub_pos.mpr hv
    set τ_z : ℝ := (v * T_low - ξ₀ + σ * δ₀ - Z_bot) / (c - v)
    set τ₀ : ℝ := max 1 (max τ₁ τ_z)
    have hτ₀_pos : 0 < τ₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
    refine ⟨T_low + τ₀, by linarith, fun t ht x hx ↦ ?_⟩
    set τ : ℝ := t - T_low
    have hτ_ge : τ₀ ≤ τ := by dsimp only [τ]; linarith
    have hτ_nn : 0 ≤ τ := hτ₀_pos.le.trans hτ_ge
    have hτ_τ₁ : τ₁ ≤ τ := ((le_max_left _ _).trans (le_max_right _ _)).trans hτ_ge
    have hτ_z : τ_z ≤ τ := ((le_max_right _ _).trans (le_max_right _ _)).trans hτ_ge
    have hz_le : x - c * τ - ξ₀ + σ * δ₀ * (1 - Real.exp (-β * τ)) ≤ Z_bot := by
      have hmul : v * T_low - ξ₀ + σ * δ₀ - Z_bot ≤ τ * (c - v) := (div_le_iff₀ hgap).mp hτ_z
      have hvt : v * t = v * T_low + v * τ := by dsimp only [τ]; ring
      have hexp_pos : 0 < Real.exp (-β * τ) := Real.exp_pos _
      have hσd : σ * δ₀ * (1 - Real.exp (-β * τ)) ≤ σ * δ₀ := by nlinarith [mul_pos hσ hδ₀_pos]
      linarith
    have hU_lt : U (x - c * τ - ξ₀ + σ * δ₀ * (1 - Real.exp (-β * τ))) < δ / 2 := hZ_bot _ hz_le
    have hq_lt : δ₀ * Real.exp (-β * τ) < δ / 2 := hτ₁ τ hτ_τ₁
    have hstep := hsup τ hτ_nn x
    rw [show T_low + τ = t by dsimp only [τ]; ring, waveSupersol_apply] at hstep
    linarith
  refine ⟨hcone, fun x ↦ ?_⟩
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨T₂, hT₂, hext⟩ := hcone (c / 2) (by linarith) (δ / 2) (half_pos hδ)
  refine Filter.eventually_atTop.mpr ⟨max T₂ (2 * |x| / c), fun t ht ↦ ?_⟩
  have ht_T₂ : T₂ ≤ t := (le_max_left _ _).trans ht
  have hx_le : x ≤ (c / 2) * t := by
    have hmul : 2 * |x| ≤ t * c := (div_le_iff₀ hc).mp ((le_max_right _ _).trans ht)
    linarith [le_abs_self x]
  have hle := hext t ht_T₂ x hx_le
  have hge := (hu_mem t (hT₂.le.trans ht_T₂) x).1
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact ⟨by linarith, by linarith⟩

end InvasionAndExtinction

end TauCeti.PDE
