module

public import PaperLib.Analysis.SemilinearEllipticSplitting.OrbitalUniqueness
public import PaperLib.Analysis.SemilinearEllipticSplitting.GroundState.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Exact Yukawa Asymptotics and Berestycki–Lions Mass-Subcritical Ground State

This module proves the exact exponential Yukawa asymptotics for any shooting ground state
`radU N hN hp α` (`α ∈ shootGround`) and its radial derivative `radV`, rescales them to arbitrary
frequency $\lambda_\infty > 0$, and assembles the complete proof under standard Lean axioms of
`TauCeti.berestyckiLions_massGroundState`.

## Main declarations

* `TauCeti.tendsto_radU_yukawa_of_mem_shootGround`: exact Yukawa asymptotics for `radU` and `radV`
  at frequency $\lambda = 1$ with a strictly positive prefactor $c_1 > 0$.
* `TauCeti.berestyckiLions_massGroundState_proof`: complete proof under standard Lean axioms of
  `TauCeti.berestyckiLions_massGroundState`.
-/

public section
noncomputable section

namespace TauCeti

open Bornology Filter _root_.MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
local notation "H₀¹(" Ω ")" => W1p0 volume Ω 2
local notation "H¹(" Ω ")" => W1p volume Ω 2

/-! ### Exact Yukawa asymptotics for frequency-1 radial ground states -/

section YukawaAsymptotics

private lemma secondDeriv_nonpos_of_isLocalMax {f f' : ℝ → ℝ} {f'' x₀ : ℝ}
    (hmax : IsLocalMax f x₀) (hf' : ∀ᶠ x in 𝓝 x₀, HasDerivAt f (f' x) x)
    (hf'' : HasDerivAt f' f'' x₀) : f'' ≤ 0 := by
  have hf'0 : f' x₀ = 0 := hmax.hasDerivAt_eq_zero hf'.self_of_nhds
  by_contra hpos; push Not at hpos
  have hev_slope := hf''.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hpos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_slope
  obtain ⟨ε₁, hε₁, hball₁⟩ := hev_slope
  have hev_max : ∀ᶠ x in 𝓝 x₀, f x ≤ f x₀ := hmax
  have hev_both := hev_max.and hf'
  rw [Metric.eventually_nhds_iff] at hev_both
  obtain ⟨ε₂, hε₂, hball₂⟩ := hev_both
  set ε : ℝ := min (ε₁ / 2) (ε₂ / 2)
  have hε : 0 < ε := lt_min (half_pos hε₁) (half_pos hε₂)
  have hcont : ContinuousOn f (Icc x₀ (x₀ + ε)) := fun x hx ↦ by
    have hd : dist x x₀ < ε₂ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
      exact lt_of_le_of_lt (sub_le_iff_le_add'.mpr hx.2)
        ((min_le_right _ _).trans_lt (half_lt_self hε₂))
    exact (hball₂ hd).2.continuousAt.continuousWithinAt
  have hder : ∀ x ∈ Ioo x₀ (x₀ + ε), HasDerivAt f (f' x) x := fun x hx ↦ by
    have hd : dist x x₀ < ε₂ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
      exact lt_of_lt_of_le (sub_lt_iff_lt_add'.mpr hx.2)
        ((min_le_right _ _).trans (half_lt_self hε₂).le)
    exact (hball₂ hd).2
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f'
    (lt_add_of_pos_right x₀ hε) hcont hder
  have hfc_pos : 0 < f' c := by
    have ht_pos : 0 < c - x₀ := sub_pos.mpr hc.1
    have hd : dist (c - x₀) 0 < ε₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact lt_of_lt_of_le (sub_lt_iff_lt_add'.mpr hc.2)
        ((min_le_left _ _).trans (half_lt_self hε₁).le)
    have hs := hball₁ hd ht_pos
    simp only [smul_eq_mul, inv_mul_eq_div, add_sub_cancel, hf'0, sub_zero] at hs
    have hmul := mul_pos hs ht_pos
    rwa [div_mul_cancel₀ _ ht_pos.ne'] at hmul
  have hle : f (x₀ + ε) ≤ f x₀ := by
    have hd : dist (x₀ + ε) x₀ < ε₂ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε]
      exact (min_le_right _ _).trans_lt (half_lt_self hε₂)
    exact (hball₂ hd).1
  have hslope_le : (f (x₀ + ε) - f x₀) / (x₀ + ε - x₀) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle)
      (by rw [add_sub_cancel_left]; exact hε.le)
  exact hfc_pos.not_ge (hslope.le.trans hslope_le)

private lemma sq_div_four_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 2 / 4 ≤ Real.exp x := by
  have h1 : x / 2 + 1 ≤ Real.exp (x / 2) := Real.add_one_le_exp (x / 2)
  have h2 : (x / 2 + 1) ^ 2 ≤ (Real.exp (x / 2)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) h1 2
  have hexp : (Real.exp (x / 2)) ^ 2 = Real.exp x := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hexp] at h2
  nlinarith

private lemma rpow_mul_exp_neg_tendsto_zero {a k : ℝ} (ha : 0 < a) :
    Tendsto (fun r : ℝ ↦ r ^ k * Real.exp (-a * r)) atTop (𝓝 0) := by
  obtain ⟨m, hm⟩ := exists_nat_gt k
  have hnat : Tendsto (fun r : ℝ ↦ (a ^ m)⁻¹ * ((a * r) ^ m * Real.exp (-(a * r))))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ m * Real.exp (-x)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m
    have h2 := h1.comp (tendsto_id.const_mul_atTop ha)
    simpa only [Function.comp_def, id_eq, mul_zero] using h2.const_mul (a ^ m)⁻¹
  refine squeeze_zero_norm' (a := fun r : ℝ ↦ (a ^ m)⁻¹ * ((a * r) ^ m * Real.exp (-(a * r))))
    ?_ hnat
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hr_pos.le k)
    (Real.exp_pos _).le)]
  have hrpow : r ^ k ≤ r ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le hr hm.le
  rw [Real.rpow_natCast] at hrpow
  have hsimp : (a ^ m)⁻¹ * ((a * r) ^ m * Real.exp (-(a * r))) = r ^ m * Real.exp (-a * r) := by
    rw [mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_pos ha m).ne', one_mul, neg_mul]
  rw [hsimp]
  exact mul_le_mul_of_nonneg_right hrpow (Real.exp_pos _).le

private lemma barrier_nonpos_of_ode {R₁ : ℝ} {d d' : ℝ → ℝ}
    (hd_cont : ContinuousOn d (Ici R₁))
    (hd_deriv : ∀ r : ℝ, R₁ < r → HasDerivAt d (d' r) r)
    (hd_deriv2 : ∀ r : ℝ, R₁ < r → ∃ d'' : ℝ, HasDerivAt d' d'' r ∧
      (0 < d r → 0 < d''))
    (hd_init : d R₁ ≤ 0) (hd_lim : Tendsto d atTop (𝓝 0)) :
    ∀ r : ℝ, R₁ ≤ r → d r ≤ 0 := by
  intro r₀ hr₀
  by_contra hpos; push Not at hpos
  have hr₀_gt : R₁ < r₀ := lt_of_le_of_ne hr₀ (fun h ↦ by linarith [h ▸ hd_init])
  have hev := hd_lim.eventually (Iio_mem_nhds hpos)
  rw [eventually_atTop] at hev
  obtain ⟨R₂, hR₂⟩ := hev
  set R_big : ℝ := max (r₀ + 1) R₂
  have hR_le : R₁ ≤ R_big := by linarith [le_max_left (r₀ + 1) R₂]
  have hr₀_in : r₀ ∈ Icc R₁ R_big := ⟨hr₀, by linarith [le_max_left (r₀ + 1) R₂]⟩
  obtain ⟨r_star, hr_star_mem, hr_star_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨r₀, hr₀_in⟩ (hd_cont.mono Icc_subset_Ici_self)
  have hdr_pos : 0 < d r_star := lt_of_lt_of_le hpos (hr_star_max hr₀_in)
  have hr_gt_R₁ : R₁ < r_star := lt_of_le_of_ne hr_star_mem.1 (fun h ↦ by linarith [h ▸ hd_init])
  have hr_lt_Rbig : r_star < R_big := lt_of_le_of_ne hr_star_mem.2 fun h ↦ by
    have hlt := hR₂ R_big (le_max_right (r₀ + 1) R₂)
    have hmax : d r₀ ≤ d R_big := h ▸ hr_star_max hr₀_in
    linarith
  have hloc : IsLocalMax d r_star := by
    filter_upwards [Ioo_mem_nhds hr_gt_R₁ hr_lt_Rbig] with x hx
    exact hr_star_max ⟨hx.1.le, hx.2.le⟩
  have hder_nhds : ∀ᶠ x in 𝓝 r_star, HasDerivAt d (d' x) x := by
    filter_upwards [Ioi_mem_nhds hr_gt_R₁] with x hx
    exact hd_deriv x hx
  obtain ⟨d'', hd'', hd''_pos⟩ := hd_deriv2 r_star hr_gt_R₁
  have hle0 := secondDeriv_nonpos_of_isLocalMax hloc hder_nhds hd''
  linarith [hd''_pos hdr_pos]

private lemma hasDerivAt_const_div {C r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ C / s) (-C / r ^ 2) r := by
  convert (hasDerivAt_inv hr).const_mul C using 1
  · ext s; exact div_eq_mul_inv C s
  · field_simp [hr]

private lemma hasDerivAt_const_div_sq {C r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ C / s ^ 2) (-2 * C / r ^ 3) r := by
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  convert (hsq.inv (pow_ne_zero 2 hr)).const_mul C using 1
  · ext s; exact div_eq_mul_inv C (s ^ 2)
  · field_simp [hr]

private lemma tendsto_of_abs_deriv_le_inv_sq {R₁ C : ℝ} (hR₁ : 1 ≤ R₁) (hC : 0 ≤ C)
    {A A' : ℝ → ℝ} (hA_deriv : ∀ r : ℝ, R₁ ≤ r → HasDerivAt A (A' r) r)
    (hA'_bd : ∀ r : ℝ, R₁ ≤ r → |A' r| ≤ C / r ^ 2) :
    ∃ c₁ : ℝ, Tendsto A atTop (𝓝 c₁) := by
  let A_hi : ℝ → ℝ := fun r ↦ A r - C / r
  let A_lo : ℝ → ℝ := fun r ↦ A r + C / r
  have hhi_deriv : ∀ r : ℝ, R₁ ≤ r → HasDerivAt A_hi (A' r + C / r ^ 2) r := fun r hr ↦ by
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (hR₁.trans hr)
    convert (hA_deriv r hr).sub (hasDerivAt_const_div (C := C) hr_pos.ne') using 1; ring
  have hlo_deriv : ∀ r : ℝ, R₁ ≤ r → HasDerivAt A_lo (A' r - C / r ^ 2) r := fun r hr ↦ by
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (hR₁.trans hr)
    convert (hA_deriv r hr).add (hasDerivAt_const_div (C := C) hr_pos.ne') using 1; ring
  have hhi_mono : MonotoneOn A_hi (Ici R₁) :=
    monotoneOn_of_deriv_nonneg (convex_Ici R₁)
      (fun r hr ↦ (hhi_deriv r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ by
        rw [interior_Ici] at hr
        exact (hhi_deriv r hr.le).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ by
        rw [interior_Ici] at hr
        rw [(hhi_deriv r hr.le).deriv]
        linarith [(abs_le.mp (hA'_bd r hr.le)).1])
  have hlo_anti : AntitoneOn A_lo (Ici R₁) :=
    antitoneOn_of_deriv_nonpos (convex_Ici R₁)
      (fun r hr ↦ (hlo_deriv r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ by
        rw [interior_Ici] at hr
        exact (hlo_deriv r hr.le).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ by
        rw [interior_Ici] at hr
        rw [(hlo_deriv r hr.le).deriv]
        linarith [(abs_le.mp (hA'_bd r hr.le)).2])
  let F : ℝ → ℝ := fun r ↦ A_hi (max r R₁)
  have hF_mono : Monotone F := fun x y hxy ↦
    hhi_mono (le_max_right x R₁) (le_max_right y R₁) (max_le_max_right R₁ hxy)
  have hF_bdd : BddAbove (range F) := by
    refine ⟨A_lo R₁, ?_⟩
    rintro _ ⟨r, rfl⟩
    have hm : R₁ ≤ max r R₁ := le_max_right r R₁
    have hm_pos : 0 < max r R₁ := lt_of_lt_of_le zero_lt_one (hR₁.trans hm)
    have h1 : A_hi (max r R₁) ≤ A_lo (max r R₁) := by
      dsimp only [A_hi, A_lo]; linarith [div_nonneg hC hm_pos.le]
    exact h1.trans (hlo_anti le_rfl hm hm)
  have hF_ten : Tendsto F atTop (𝓝 (⨆ r, F r)) := tendsto_atTop_ciSup hF_mono hF_bdd
  refine ⟨⨆ r, F r, ?_⟩
  have hdiv0 : Tendsto (fun r : ℝ ↦ C / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hsum : Tendsto (fun r : ℝ ↦ F r + C / r) atTop (𝓝 ((⨆ r, F r) + 0)) := hF_ten.add hdiv0
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop R₁] with r hr
  simp only [F, A_hi, max_eq_left hr, sub_add_cancel]

private lemma abs_le_of_abs_deriv_le_exp_neg_two {R₁ C : ℝ} (hR₁ : 1 ≤ R₁) (hC : 0 ≤ C)
    {B B' : ℝ → ℝ} (hB_deriv : ∀ r : ℝ, R₁ ≤ r → HasDerivAt B (B' r) r)
    (hB'_bd : ∀ r : ℝ, R₁ ≤ r → |B' r| ≤ C * Real.exp (-2 * r) / r ^ 2)
    (hB_lim : Tendsto B atTop (𝓝 0)) :
    ∀ r : ℝ, R₁ ≤ r → |B r| ≤ C / (2 * r ^ 2) * Real.exp (-2 * r) := by
  intro r hr
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (hR₁.trans hr)
  let c : ℝ := C / (2 * r ^ 2)
  have hexp_d : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ c * Real.exp (-2 * x))
      (-(C / r ^ 2) * Real.exp (-2 * s)) s := fun s ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -2 * x) (-2) s := by
      simpa using (hasDerivAt_id s).const_mul (-2 : ℝ)
    convert (h1.exp).const_mul c using 1
    dsimp only [c]; field_simp [hr_pos.ne']
  have hexp0 : Tendsto (fun s : ℝ ↦ c * Real.exp (-2 * s)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ Real.exp (-2 * s)) atTop (𝓝 0) := by
      have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop zero_lt_two)
      exact ht.congr fun s ↦ by dsimp only [Function.comp_def, id_eq]; rw [neg_mul]
    simpa only [mul_zero] using h1.const_mul c
  have hupper : B r ≤ c * Real.exp (-2 * r) := by
    let F : ℝ → ℝ := fun s ↦ B s - c * Real.exp (-2 * s)
    have hFd : ∀ s : ℝ, R₁ ≤ s → HasDerivAt F (B' s - -(C / r ^ 2) * Real.exp (-2 * s)) s :=
      fun s hs ↦ (hB_deriv s hs).sub (hexp_d s)
    have hF_mono : MonotoneOn F (Ici r) :=
      monotoneOn_of_deriv_nonneg (convex_Ici r)
        (fun s hs ↦ (hFd s (hr.trans hs)).continuousAt.continuousWithinAt)
        (fun s hs ↦ by
          rw [interior_Ici] at hs
          exact (hFd s (hr.trans hs.le)).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [interior_Ici] at hs
          rw [(hFd s (hr.trans hs.le)).deriv]
          have hbd := (abs_le.mp (hB'_bd s (hr.trans hs.le))).1
          have hsq : r ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hr_pos.le hs.le 2
          have hdiv : C * Real.exp (-2 * s) / s ^ 2 ≤ C / r ^ 2 * Real.exp (-2 * s) := by
            rw [div_mul_eq_mul_div]
            exact div_le_div_of_nonneg_left (mul_nonneg hC (Real.exp_pos _).le)
              (sq_pos_of_pos hr_pos) hsq
          linarith)
    have hF_lim : Tendsto F atTop (𝓝 0) := by
      simpa only [sub_zero] using hB_lim.sub hexp0
    have hle0 : F r ≤ 0 := ge_of_tendsto hF_lim
      (by filter_upwards [eventually_ge_atTop r] with s hs; exact hF_mono le_rfl hs hs)
    dsimp only [F] at hle0; linarith
  have hlower : -(c * Real.exp (-2 * r)) ≤ B r := by
    let G : ℝ → ℝ := fun s ↦ B s + c * Real.exp (-2 * s)
    have hGd : ∀ s : ℝ, R₁ ≤ s → HasDerivAt G (B' s + -(C / r ^ 2) * Real.exp (-2 * s)) s :=
      fun s hs ↦ (hB_deriv s hs).add (hexp_d s)
    have hG_anti : AntitoneOn G (Ici r) :=
      antitoneOn_of_deriv_nonpos (convex_Ici r)
        (fun s hs ↦ (hGd s (hr.trans hs)).continuousAt.continuousWithinAt)
        (fun s hs ↦ by
          rw [interior_Ici] at hs
          exact (hGd s (hr.trans hs.le)).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [interior_Ici] at hs
          rw [(hGd s (hr.trans hs.le)).deriv]
          have hbd := (abs_le.mp (hB'_bd s (hr.trans hs.le))).2
          have hsq : r ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hr_pos.le hs.le 2
          have hdiv : C * Real.exp (-2 * s) / s ^ 2 ≤ C / r ^ 2 * Real.exp (-2 * s) := by
            rw [div_mul_eq_mul_div]
            exact div_le_div_of_nonneg_left (mul_nonneg hC (Real.exp_pos _).le)
              (sq_pos_of_pos hr_pos) hsq
          linarith)
    have hG_lim : Tendsto G atTop (𝓝 0) := by
      simpa only [add_zero] using hB_lim.add hexp0
    have hge0 : 0 ≤ G r := le_of_tendsto hG_lim
      (by filter_upwards [eventually_ge_atTop r] with s hs; exact hG_anti le_rfl hs hs)
    dsimp only [G] at hge0; linarith
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- **Exact Yukawa asymptotics at frequency $\lambda = 1$**: every shooting ground state
`radU N hN hp α` (`α ∈ shootGround`) admits a strictly positive asymptotic prefactor $c_1 > 0$
such that `radU α r * exp r * r^((N - 1)/2) → c₁` and `radV α r * exp r * r^((N - 1)/2) → -c₁`. -/
theorem tendsto_radU_yukawa_of_mem_shootGround {N : ℕ} (hN : 1 ≤ N) {p α : ℝ} (hp : 2 < p)
    (hα : α ∈ shootGround N hN hp) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      Tendsto (fun r : ℝ ↦ radU N hN hp α r * Real.exp r * r ^ (((N : ℝ) - 1) / 2))
        atTop (𝓝 c₁) ∧
      Tendsto (fun r : ℝ ↦ radV N hN hp α r * Real.exp r * r ^ (((N : ℝ) - 1) / 2))
        atTop (𝓝 (-c₁)) := by
  have hα_nn : 0 ≤ α := by linarith [hα.1]
  have hu := radU_spec hN hp hα_nn
  let u := radU N hN hp α
  let v := radV N hN hp α
  have hu_pos : ∀ r : ℝ, 0 < r → 0 < u r := fun r hr ↦ (hα.2 r hr).1
  obtain ⟨_, C_d, hCd_pos, hdecay⟩ := radU_exp_decay_of_mem_shootGround hN hp hα
  set k : ℝ := ((N : ℝ) - 1) / 2
  let z : ℝ → ℝ := fun r ↦ r ^ k * u r
  let z' : ℝ → ℝ := fun r ↦ k * r ^ (k - 1) * u r + r ^ k * v r
  let q : ℝ → ℝ := fun r ↦ k * (k - 1) / r ^ 2 - (u r) ^ (p - 2)
  have hz_pos : ∀ r : ℝ, 0 < r → 0 < z r := fun r hr ↦
    mul_pos (Real.rpow_pos_of_pos hr k) (hu_pos r hr)
  have hz_deriv : ∀ r : ℝ, 0 < r → HasDerivAt z (z' r) r := fun r hr ↦ by
    have hrk := Real.hasDerivAt_rpow_const (x := r) (p := k) (Or.inl hr.ne')
    convert hrk.mul (hu.2.2.2.2.2.1 r hr) using 1
  have hz'_deriv : ∀ r : ℝ, 0 < r → HasDerivAt z' ((1 + q r) * z r) r := fun r hr ↦ by
    have hrk1 := Real.hasDerivAt_rpow_const (x := r) (p := k - 1) (Or.inl hr.ne')
    have hrk := Real.hasDerivAt_rpow_const (x := r) (p := k) (Or.inl hr.ne')
    have hd1 := (hrk1.const_mul k).mul (hu.2.2.2.2.2.1 r hr)
    have hd2 := hrk.mul (hu.2.2.2.2.2.2 r hr)
    convert hd1.add hd2 using 1
    have hpow1 : r ^ (k - 1) = r ^ k / r := by rw [Real.rpow_sub hr, Real.rpow_one]
    have hpow2 : r ^ (k - 1 - 1) = r ^ k / r ^ 2 := by
      rw [show k - 1 - 1 = k - 2 by ring, Real.rpow_sub hr, Real.rpow_two]
    have hN1 : (N : ℝ) - 1 = 2 * k := by dsimp only [k]; ring
    have hg : gExt p (u r) = u r - (u r) ^ (p - 1) := gExt_of_nonneg (hu_pos r hr).le
    have hup : (u r) ^ (p - 1) = (u r) ^ (p - 2) * u r := by
      calc (u r) ^ (p - 1) = (u r) ^ ((p - 2) + 1) := by congr 1; ring
        _ = (u r) ^ (p - 2) * (u r) ^ (1 : ℝ) := Real.rpow_add (hu_pos r hr) _ _
        _ = (u r) ^ (p - 2) * u r := by rw [Real.rpow_one]
    rw [hpow1, hpow2, hN1, hg, hup]
    dsimp only [z, q]
    field_simp [hr.ne']; ring
  -- Quadratic tail decay `|q r| ≤ C_q / r^2` for `r ≥ 1`.
  set δp : ℝ := (p - 2) / 2
  have hδp : 0 < δp := half_pos (sub_pos.mpr hp)
  set C_q : ℝ := |k * (k - 1)| + C_d ^ (p - 2) * (4 / δp ^ 2) + 1
  have hCq_pos : 0 < C_q := by positivity
  have hq_bd : ∀ r : ℝ, 1 ≤ r → |q r| ≤ C_q / r ^ 2 := fun r hr ↦ by
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
    have hu_r := (hdecay r hr).1
    have hup2 : (u r) ^ (p - 2) ≤ C_d ^ (p - 2) * Real.exp (-(δp * r)) := by
      have h1 : (u r) ^ (p - 2) ≤ (C_d * Real.exp (-r / 2)) ^ (p - 2) :=
        Real.rpow_le_rpow (hu_pos r hr_pos).le hu_r (by linarith)
      rw [Real.mul_rpow hCd_pos.le (Real.exp_pos _).le, ← Real.exp_mul] at h1
      have heq : -r / 2 * (p - 2) = -(δp * r) := by dsimp only [δp]; ring
      rwa [heq] at h1
    have hexp_inv : Real.exp (-(δp * r)) ≤ 4 / (δp ^ 2 * r ^ 2) := by
      have hsq := sq_div_four_le_exp (mul_nonneg hδp.le hr_pos.le)
      rw [Real.exp_neg]
      have hpos1 : 0 < (δp * r) ^ 2 / 4 := by positivity
      have h1 := inv_anti₀ hpos1 hsq
      calc (Real.exp (δp * r))⁻¹ ≤ ((δp * r) ^ 2 / 4)⁻¹ := h1
        _ = 4 / (δp ^ 2 * r ^ 2) := by field_simp [hδp.ne', hr_pos.ne']
    have hup_sq : (u r) ^ (p - 2) ≤ C_d ^ (p - 2) * (4 / δp ^ 2) / r ^ 2 := by
      calc (u r) ^ (p - 2) ≤ C_d ^ (p - 2) * (4 / (δp ^ 2 * r ^ 2)) :=
            hup2.trans (mul_le_mul_of_nonneg_left hexp_inv (Real.rpow_nonneg hCd_pos.le _))
        _ = C_d ^ (p - 2) * (4 / δp ^ 2) / r ^ 2 := by field_simp [hδp.ne', hr_pos.ne']
    have habs_u : |(u r) ^ (p - 2)| = (u r) ^ (p - 2) :=
      abs_of_pos (Real.rpow_pos_of_pos (hu_pos r hr_pos) _)
    calc |q r| ≤ |k * (k - 1) / r ^ 2| + |(u r) ^ (p - 2)| := abs_sub _ _
      _ = |k * (k - 1)| / r ^ 2 + (u r) ^ (p - 2) := by
          rw [abs_div, abs_of_pos (sq_pos_of_pos hr_pos), habs_u]
      _ ≤ |k * (k - 1)| / r ^ 2 + C_d ^ (p - 2) * (4 / δp ^ 2) / r ^ 2 := by linarith
      _ ≤ C_q / r ^ 2 := by
          dsimp only [C_q]
          rw [← add_div]
          exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg r)
  have hz_lim : Tendsto z atTop (𝓝 0) := by
    have hten := (rpow_mul_exp_neg_tendsto_zero (a := 1 / 2) (k := k) (by norm_num)).const_mul C_d
    rw [mul_zero] at hten
    refine squeeze_zero_norm' (a := fun r : ℝ ↦ C_d * (r ^ k * Real.exp (-(1 / 2) * r))) ?_ hten
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
    rw [Real.norm_eq_abs, abs_of_pos (hz_pos r hr_pos)]
    have h1 := (hdecay r hr).1
    have heq : -(1 / 2 : ℝ) * r = -r / 2 := by ring
    rw [heq]
    calc r ^ k * u r ≤ r ^ k * (C_d * Real.exp (-r / 2)) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hr_pos.le k)
      _ = C_d * (r ^ k * Real.exp (-r / 2)) := by ring
  -- Two-sided barrier parameters `K` and `R₁`.
  set K : ℝ := max 1 (C_q + 1)
  have hK_ge1 : 1 ≤ K := le_max_left _ _
  have hK_gt : C_q < K := by linarith [le_max_right (1 : ℝ) (C_q + 1)]
  set R₁ : ℝ := max 2 (2 * K + 1)
  have hR₁_ge2 : 2 ≤ R₁ := le_max_left _ _
  have hR₁_ge1 : 1 ≤ R₁ := by linarith
  have hR₁_pos : 0 < R₁ := by linarith
  have hK_div_le : ∀ r : ℝ, R₁ ≤ r → K / r ≤ 1 / 2 := fun r hr ↦ by
    have h2K : 2 * K ≤ r := by linarith [le_max_right (2 : ℝ) (2 * K + 1)]
    rw [div_le_div_iff₀ (by linarith) zero_lt_two]; linarith
  have h1q_pos : ∀ r : ℝ, R₁ ≤ r → 0 < 1 + q r := fun r hr ↦ by
    have hbd := (abs_le.mp (hq_bd r (hR₁_ge1.trans hr))).1
    have hCq_lt : C_q / r ^ 2 < 1 / 2 := by
      have h1 : 2 * C_q < r ^ 2 := by nlinarith [le_max_right (2 : ℝ) (2 * K + 1)]
      rw [div_lt_div_iff₀ (sq_pos_of_pos (by linarith)) zero_lt_two]; linarith
    linarith
  -- Upper barrier `z r ≤ C_hi * exp (-r)` for `r ≥ R₁`.
  let φ_hi : ℝ → ℝ := fun r ↦ (1 - K / r) * Real.exp (-r)
  let φ_hi' : ℝ → ℝ := fun r ↦ (-1 + K / r + K / r ^ 2) * Real.exp (-r)
  have hφhi_pos : ∀ r : ℝ, R₁ ≤ r → 0 < φ_hi r := fun r hr ↦
    mul_pos (by linarith [hK_div_le r hr]) (Real.exp_pos _)
  have hφhi_d1 : ∀ r : ℝ, 0 < r → HasDerivAt φ_hi (φ_hi' r) r := fun r hr ↦ by
    have hinv : HasDerivAt (fun s : ℝ ↦ 1 - K / s) (K / r ^ 2) r := by
      convert (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_const_div (C := K) hr.ne') using 1
      ring
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-r)) r := by
      simpa using (hasDerivAt_id r).neg.exp
    convert hinv.mul hexp using 1; dsimp only [φ_hi']; ring
  have hφhi_d2 : ∀ r : ℝ, 0 < r → HasDerivAt φ_hi'
      ((1 - K / r - 2 * K / r ^ 2 - 2 * K / r ^ 3) * Real.exp (-r)) r := fun r hr ↦ by
    have hpref : HasDerivAt (fun s : ℝ ↦ -1 + K / s + K / s ^ 2)
        (-K / r ^ 2 + -2 * K / r ^ 3) r := by
      convert ((hasDerivAt_const r (-1 : ℝ)).add (hasDerivAt_const_div (C := K) hr.ne')).add
        (hasDerivAt_const_div_sq (C := K) hr.ne') using 1
      ring
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-r)) r := by
      simpa using (hasDerivAt_id r).neg.exp
    convert hpref.mul hexp using 1; ring
  have hφhi_ineq : ∀ r : ℝ, R₁ ≤ r →
      (1 - K / r - 2 * K / r ^ 2 - 2 * K / r ^ 3) * Real.exp (-r) < (1 + q r) * φ_hi r := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le hR₁_pos hr
    have hdiff : (1 + q r) * φ_hi r -
          (1 - K / r - 2 * K / r ^ 2 - 2 * K / r ^ 3) * Real.exp (-r) =
        (2 * K / r ^ 2 + 2 * K / r ^ 3 + q r * (1 - K / r)) * Real.exp (-r) := by
      dsimp only [φ_hi]; ring
    have hq_ge : -(C_q / r ^ 2) ≤ q r := (abs_le.mp (hq_bd r (hR₁_ge1.trans hr))).1
    have h1K_pos : 0 < 1 - K / r := by linarith [hK_div_le r hr]
    have h1K_lt1 : 1 - K / r < 1 := by linarith [div_pos (by linarith : 0 < K) hr_pos]
    have hterm : -(C_q / r ^ 2) ≤ q r * (1 - K / r) := by
      calc -(C_q / r ^ 2) = -(C_q / r ^ 2) * 1 := (mul_one _).symm
        _ ≤ -(C_q / r ^ 2) * (1 - K / r) := by nlinarith [div_pos hCq_pos (sq_pos_of_pos hr_pos)]
        _ ≤ q r * (1 - K / r) := mul_le_mul_of_nonneg_right hq_ge h1K_pos.le
    have h2K_gt : C_q / r ^ 2 < 2 * K / r ^ 2 :=
      div_lt_div_of_pos_right (by linarith) (sq_pos_of_pos hr_pos)
    have h3_pos : 0 < 2 * K / r ^ 3 := by positivity
    have hpos : 0 < (2 * K / r ^ 2 + 2 * K / r ^ 3 + q r * (1 - K / r)) * Real.exp (-r) :=
      mul_pos (by linarith) (Real.exp_pos _)
    linarith
  set C_hi : ℝ := (z R₁ + 1) / φ_hi R₁
  have hChi_pos : 0 < C_hi := div_pos (by linarith [hz_pos R₁ hR₁_pos]) (hφhi_pos R₁ le_rfl)
  have hz_upper : ∀ r : ℝ, R₁ ≤ r → z r ≤ C_hi * Real.exp (-r) := by
    have hφhi_lim : Tendsto φ_hi atTop (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ ↦ 1 - K / r) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
      simpa using h1.mul Real.tendsto_exp_neg_atTop_nhds_zero
    have hle := barrier_nonpos_of_ode (R₁ := R₁) (d := fun r ↦ z r - C_hi * φ_hi r)
      (d' := fun r ↦ z' r - C_hi * φ_hi' r)
      (fun r hr ↦ ((hz_deriv r (lt_of_lt_of_le hR₁_pos hr)).sub
        ((hφhi_d1 r (lt_of_lt_of_le hR₁_pos hr)).const_mul C_hi)).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hz_deriv r (hR₁_pos.trans hr)).sub
        ((hφhi_d1 r (hR₁_pos.trans hr)).const_mul C_hi))
      (fun r hr ↦ ⟨(1 + q r) * z r -
          C_hi * ((1 - K / r - 2 * K / r ^ 2 - 2 * K / r ^ 3) * Real.exp (-r)),
        (hz'_deriv r (hR₁_pos.trans hr)).sub ((hφhi_d2 r (hR₁_pos.trans hr)).const_mul C_hi),
        fun hd_pos ↦ by
          have h1 := hφhi_ineq r hr.le
          have h2 := h1q_pos r hr.le
          nlinarith⟩)
      (by
        dsimp only [C_hi]
        rw [div_mul_cancel₀ _ (hφhi_pos R₁ le_rfl).ne']; linarith)
      (by simpa using hz_lim.sub (hφhi_lim.const_mul C_hi))
    intro r hr
    have h1 := hle r hr
    have h2 : φ_hi r ≤ Real.exp (-r) := by
      dsimp only [φ_hi]
      have hle1 : 1 - K / r ≤ 1 := by
        linarith [div_pos (by linarith : 0 < K) (lt_of_lt_of_le hR₁_pos hr)]
      nlinarith [Real.exp_pos (-r)]
    nlinarith
  -- Lower barrier `C_lo * exp (-r) ≤ z r` for `r ≥ R₁`.
  let φ_lo : ℝ → ℝ := fun r ↦ (1 + K / r) * Real.exp (-r)
  let φ_lo' : ℝ → ℝ := fun r ↦ (-1 - K / r - K / r ^ 2) * Real.exp (-r)
  have hφlo_pos : ∀ r : ℝ, R₁ ≤ r → 0 < φ_lo r := fun r hr ↦ by
    have hr_pos : 0 < r := lt_of_lt_of_le hR₁_pos hr
    have hK_pos : 0 < K := by linarith
    exact mul_pos (by positivity) (Real.exp_pos _)
  have hφlo_d1 : ∀ r : ℝ, 0 < r → HasDerivAt φ_lo (φ_lo' r) r := fun r hr ↦ by
    have hinv : HasDerivAt (fun s : ℝ ↦ 1 + K / s) (-K / r ^ 2) r := by
      convert (hasDerivAt_const r (1 : ℝ)).add (hasDerivAt_const_div (C := K) hr.ne') using 1
      ring
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-r)) r := by
      simpa using (hasDerivAt_id r).neg.exp
    convert hinv.mul hexp using 1; dsimp only [φ_lo']; ring
  have hφlo_d2 : ∀ r : ℝ, 0 < r → HasDerivAt φ_lo'
      ((1 + K / r + 2 * K / r ^ 2 + 2 * K / r ^ 3) * Real.exp (-r)) r := fun r hr ↦ by
    have hpref : HasDerivAt (fun s : ℝ ↦ -1 - K / s - K / s ^ 2)
        (-(-K / r ^ 2) - -2 * K / r ^ 3) r := by
      convert ((hasDerivAt_const r (-1 : ℝ)).sub (hasDerivAt_const_div (C := K) hr.ne')).sub
        (hasDerivAt_const_div_sq (C := K) hr.ne') using 1
      ring
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-r)) r := by
      simpa using (hasDerivAt_id r).neg.exp
    convert hpref.mul hexp using 1; ring
  have hφlo_ineq : ∀ r : ℝ, R₁ ≤ r →
      (1 + q r) * φ_lo r < (1 + K / r + 2 * K / r ^ 2 + 2 * K / r ^ 3) * Real.exp (-r) := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le hR₁_pos hr
    have hdiff : (1 + K / r + 2 * K / r ^ 2 + 2 * K / r ^ 3) * Real.exp (-r) -
          (1 + q r) * φ_lo r =
        (2 * K / r ^ 2 + 2 * K / r ^ 3 - q r * (1 + K / r)) * Real.exp (-r) := by
      dsimp only [φ_lo]; ring
    have hq_le : q r ≤ C_q / r ^ 2 := (abs_le.mp (hq_bd r (hR₁_ge1.trans hr))).2
    have h1K_le : 1 + K / r ≤ 3 / 2 := by linarith [hK_div_le r hr]
    have hterm : q r * (1 + K / r) ≤ (3 / 2) * (C_q / r ^ 2) := by
      have h1 : q r * (1 + K / r) ≤ (C_q / r ^ 2) * (1 + K / r) :=
        mul_le_mul_of_nonneg_right hq_le (by positivity)
      have h2 : (C_q / r ^ 2) * (1 + K / r) ≤ (C_q / r ^ 2) * (3 / 2) :=
        mul_le_mul_of_nonneg_left h1K_le (div_nonneg hCq_pos.le (sq_nonneg r))
      linarith
    have h2K_gt : (3 / 2) * (C_q / r ^ 2) < 2 * K / r ^ 2 := by
      have h1 : (3 / 2) * C_q < 2 * K := by linarith
      have := div_lt_div_of_pos_right h1 (sq_pos_of_pos hr_pos)
      linarith [mul_div_assoc (3 / 2 : ℝ) C_q (r ^ 2)]
    have h3_pos : 0 < 2 * K / r ^ 3 := by positivity
    have hpos : 0 < (2 * K / r ^ 2 + 2 * K / r ^ 3 - q r * (1 + K / r)) * Real.exp (-r) :=
      mul_pos (by linarith) (Real.exp_pos _)
    linarith
  set C_lo : ℝ := (z R₁ / 2) / φ_lo R₁
  have hClo_pos : 0 < C_lo := div_pos (half_pos (hz_pos R₁ hR₁_pos)) (hφlo_pos R₁ le_rfl)
  have hz_lower : ∀ r : ℝ, R₁ ≤ r → C_lo * Real.exp (-r) ≤ z r := by
    have hφlo_lim : Tendsto φ_lo atTop (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ ↦ 1 + K / r) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
      simpa using h1.mul Real.tendsto_exp_neg_atTop_nhds_zero
    have hle := barrier_nonpos_of_ode (R₁ := R₁) (d := fun r ↦ C_lo * φ_lo r - z r)
      (d' := fun r ↦ C_lo * φ_lo' r - z' r)
      (fun r hr ↦ (((hφlo_d1 r (lt_of_lt_of_le hR₁_pos hr)).const_mul C_lo).sub
        (hz_deriv r (lt_of_lt_of_le hR₁_pos hr))).continuousAt.continuousWithinAt)
      (fun r hr ↦ ((hφlo_d1 r (hR₁_pos.trans hr)).const_mul C_lo).sub
        (hz_deriv r (hR₁_pos.trans hr)))
      (fun r hr ↦ ⟨C_lo * ((1 + K / r + 2 * K / r ^ 2 + 2 * K / r ^ 3) * Real.exp (-r)) -
          (1 + q r) * z r,
        ((hφlo_d2 r (hR₁_pos.trans hr)).const_mul C_lo).sub (hz'_deriv r (hR₁_pos.trans hr)),
        fun hd_pos ↦ by
          have h1 := hφlo_ineq r hr.le
          have h2 := h1q_pos r hr.le
          nlinarith⟩)
      (by
        dsimp only [C_lo]
        rw [div_mul_cancel₀ _ (hφlo_pos R₁ le_rfl).ne']; linarith [hz_pos R₁ hR₁_pos])
      (by simpa using (hφlo_lim.const_mul C_lo).sub hz_lim)
    intro r hr
    have h1 := hle r hr
    have h2 : Real.exp (-r) ≤ φ_lo r := by
      dsimp only [φ_lo]
      have hge1 : 1 ≤ 1 + K / r := by
        linarith [div_pos (by linarith : 0 < K) (lt_of_lt_of_le hR₁_pos hr)]
      nlinarith [Real.exp_pos (-r)]
    nlinarith
  -- Variation of parameters: `A r = (1/2) e^r (z - z')`, `B r = (1/2) e^{-r} (z + z')`.
  let A : ℝ → ℝ := fun r ↦ (1 / 2 : ℝ) * Real.exp r * (z r - z' r)
  let B : ℝ → ℝ := fun r ↦ (1 / 2 : ℝ) * Real.exp (-r) * (z r + z' r)
  have hA_deriv : ∀ r : ℝ, 0 < r → HasDerivAt A (-(1 / 2 : ℝ) * Real.exp r * q r * z r) r :=
    fun r hr ↦ by
      have hd := ((Real.hasDerivAt_exp r).const_mul (1 / 2 : ℝ)).mul
        ((hz_deriv r hr).sub (hz'_deriv r hr))
      convert hd using 1
      dsimp only [Pi.sub_apply]; ring
  have hB_deriv : ∀ r : ℝ, 0 < r → HasDerivAt B ((1 / 2 : ℝ) * Real.exp (-r) * q r * z r) r :=
    fun r hr ↦ by
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-r)) r := by
        simpa using (hasDerivAt_id r).neg.exp
      have hd := (hexp.const_mul (1 / 2 : ℝ)).mul ((hz_deriv r hr).add (hz'_deriv r hr))
      convert hd using 1
      dsimp only [Pi.add_apply]; ring
  set C_B : ℝ := (1 / 2 : ℝ) * C_q * C_hi
  have hCB_nn : 0 ≤ C_B := by positivity
  have hA'_bd : ∀ r : ℝ, R₁ ≤ r →
      |-(1 / 2 : ℝ) * Real.exp r * q r * z r| ≤ C_B / r ^ 2 := fun r hr ↦ by
    have hr_pos : 0 < r := lt_of_lt_of_le hR₁_pos hr
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_pos (Real.exp_pos r), abs_of_pos (hz_pos r hr_pos)]
    have h1 := hq_bd r (hR₁_ge1.trans hr)
    have h2 := hz_upper r hr
    have heq : Real.exp r * Real.exp (-r) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc (1 / 2 : ℝ) * Real.exp r * |q r| * z r
        ≤ (1 / 2 : ℝ) * Real.exp r * (C_q / r ^ 2) * (C_hi * Real.exp (-r)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (hz_pos r hr_pos).le
            (by positivity)
      _ = (1 / 2 : ℝ) * C_q * C_hi / r ^ 2 * (Real.exp r * Real.exp (-r)) := by ring
      _ = C_B / r ^ 2 := by rw [heq, mul_one]
  obtain ⟨c₁, hA_ten⟩ := tendsto_of_abs_deriv_le_inv_sq hR₁_ge1 hCB_nn
    (fun r hr ↦ hA_deriv r (lt_of_lt_of_le hR₁_pos hr)) hA'_bd
  have hB'_bd : ∀ r : ℝ, R₁ ≤ r →
      |(1 / 2 : ℝ) * Real.exp (-r) * q r * z r| ≤ C_B * Real.exp (-2 * r) / r ^ 2 := fun r hr ↦ by
    have hr_pos : 0 < r := lt_of_lt_of_le hR₁_pos hr
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_pos (Real.exp_pos (-r)), abs_of_pos (hz_pos r hr_pos)]
    have h1 := hq_bd r (hR₁_ge1.trans hr)
    have h2 := hz_upper r hr
    have heq : Real.exp (-r) * Real.exp (-r) = Real.exp (-2 * r) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (1 / 2 : ℝ) * Real.exp (-r) * |q r| * z r
        ≤ (1 / 2 : ℝ) * Real.exp (-r) * (C_q / r ^ 2) * (C_hi * Real.exp (-r)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (hz_pos r hr_pos).le
            (by positivity)
      _ = C_B * (Real.exp (-r) * Real.exp (-r)) / r ^ 2 := by dsimp only [C_B]; ring
      _ = C_B * Real.exp (-2 * r) / r ^ 2 := by rw [heq]
  have hz'_lim : Tendsto z' atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ k * r ^ (k - 1) * u r) atTop (𝓝 0) := by
      have ht := (rpow_mul_exp_neg_tendsto_zero (a := 1 / 2) (k := k - 1) (by norm_num)).const_mul
        (|k| * C_d)
      rw [mul_zero] at ht
      refine squeeze_zero_norm'
        (a := fun r : ℝ ↦ |k| * C_d * (r ^ (k - 1) * Real.exp (-(1 / 2) * r))) ?_ ht
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr_pos _),
        abs_of_pos (hu_pos r hr_pos)]
      have heq : -(1 / 2 : ℝ) * r = -r / 2 := by ring
      rw [heq]
      have hle := (hdecay r hr).1
      calc |k| * r ^ (k - 1) * u r
          ≤ |k| * r ^ (k - 1) * (C_d * Real.exp (-r / 2)) :=
            mul_le_mul_of_nonneg_left hle (mul_nonneg (abs_nonneg k) (Real.rpow_nonneg hr_pos.le _))
        _ = |k| * C_d * (r ^ (k - 1) * Real.exp (-r / 2)) := by ring
    have h2 : Tendsto (fun r : ℝ ↦ r ^ k * v r) atTop (𝓝 0) := by
      have ht := (rpow_mul_exp_neg_tendsto_zero (a := 1 / 2) (k := k) (by norm_num)).const_mul C_d
      rw [mul_zero] at ht
      refine squeeze_zero_norm'
        (a := fun r : ℝ ↦ C_d * (r ^ k * Real.exp (-(1 / 2) * r))) ?_ ht
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr_pos _)]
      have heq : -(1 / 2 : ℝ) * r = -r / 2 := by ring
      rw [heq]
      have hle := (hdecay r hr).2
      nlinarith [Real.rpow_nonneg hr_pos.le k]
    simpa [z'] using h1.add h2
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    have h1 := (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (1 / 2 : ℝ)).mul (hz_lim.add hz'_lim)
    simpa [B] using h1
  have hB_bd := abs_le_of_abs_deriv_le_exp_neg_two hR₁_ge1 hCB_nn
    (fun r hr ↦ hB_deriv r (lt_of_lt_of_le hR₁_pos hr)) hB'_bd hB_lim
  have hB_exp2 : Tendsto (fun r : ℝ ↦ B r * Real.exp (2 * r)) atTop (𝓝 0) := by
    have ht : Tendsto (fun r : ℝ ↦ C_B / (2 * r ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop zero_lt_two)
    refine squeeze_zero_norm' (a := fun r : ℝ ↦ C_B / (2 * r ^ 2)) ?_ ht
    filter_upwards [eventually_ge_atTop R₁] with r hr
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (2 * r))]
    have heq : Real.exp (-2 * r) * Real.exp (2 * r) = 1 := by
      rw [← Real.exp_add, show -2 * r + 2 * r = 0 by ring, Real.exp_zero]
    calc |B r| * Real.exp (2 * r)
        ≤ C_B / (2 * r ^ 2) * Real.exp (-2 * r) * Real.exp (2 * r) :=
          mul_le_mul_of_nonneg_right (hB_bd r hr) (Real.exp_pos _).le
      _ = C_B / (2 * r ^ 2) * (Real.exp (-2 * r) * Real.exp (2 * r)) := by ring
      _ = C_B / (2 * r ^ 2) := by rw [heq, mul_one]
  -- Reconstruct `exp r * z r` and `exp r * z' r` from `A` and `B`.
  have hez_eq : ∀ r : ℝ, Real.exp r * z r = A r + B r * Real.exp (2 * r) := fun r ↦ by
    dsimp only [A, B]
    have heq : Real.exp (-r) * Real.exp (2 * r) = Real.exp r := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp r * z r
        = (1 / 2 : ℝ) * Real.exp r * (z r - z' r) + (1 / 2 : ℝ) * Real.exp r * (z r + z' r) := by
          ring
      _ = (1 / 2 : ℝ) * Real.exp r * (z r - z' r) +
            (1 / 2 : ℝ) * (Real.exp (-r) * Real.exp (2 * r)) * (z r + z' r) := by rw [heq]
      _ = _ := by ring
  have hez'_eq : ∀ r : ℝ, Real.exp r * z' r = -A r + B r * Real.exp (2 * r) := fun r ↦ by
    dsimp only [A, B]
    have heq : Real.exp (-r) * Real.exp (2 * r) = Real.exp r := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp r * z' r
        = -((1 / 2 : ℝ) * Real.exp r * (z r - z' r)) + (1 / 2 : ℝ) * Real.exp r * (z r + z' r) :=
          by ring
      _ = -((1 / 2 : ℝ) * Real.exp r * (z r - z' r)) +
            (1 / 2 : ℝ) * (Real.exp (-r) * Real.exp (2 * r)) * (z r + z' r) := by rw [heq]
      _ = _ := by ring
  have hten_ez : Tendsto (fun r : ℝ ↦ Real.exp r * z r) atTop (𝓝 c₁) := by
    simpa [hez_eq] using hA_ten.add hB_exp2
  have hten_ez' : Tendsto (fun r : ℝ ↦ Real.exp r * z' r) atTop (𝓝 (-c₁)) := by
    simpa [hez'_eq] using hA_ten.neg.add hB_exp2
  have hc₁_pos : 0 < c₁ := by
    have hge : C_lo ≤ c₁ := ge_of_tendsto hten_ez <| by
      filter_upwards [eventually_ge_atTop R₁] with r hr
      have h1 := hz_lower r hr
      have heq : Real.exp r * Real.exp (-r) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc C_lo = Real.exp r * (C_lo * Real.exp (-r)) := by
            rw [← mul_assoc, mul_comm (Real.exp r) C_lo, mul_assoc, heq, mul_one]
        _ ≤ Real.exp r * z r := mul_le_mul_of_nonneg_left h1 (Real.exp_pos r).le
    exact lt_of_lt_of_le hClo_pos hge
  refine ⟨c₁, hc₁_pos, ?_, ?_⟩
  · refine hten_ez.congr fun r ↦ ?_; dsimp only [z, u]; ring
  · have hdiv0 : Tendsto (fun r : ℝ ↦ (k / r) * (Real.exp r * z r)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop tendsto_id).mul hten_ez
    have hsub : Tendsto (fun r : ℝ ↦ Real.exp r * z' r - (k / r) * (Real.exp r * z r))
        atTop (𝓝 (-c₁)) := by simpa using hten_ez'.sub hdiv0
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hpow : r ^ (k - 1) = r ^ k / r := by rw [Real.rpow_sub hr, Real.rpow_one]
    dsimp only [z, z', u, v]
    rw [hpow]; field_simp [hr.ne']; ring

end YukawaAsymptotics

/-! ### Complete (under standard Lean axioms) assembly of `berestyckiLions_massGroundState` -/

section MainTheoremAssembly

private lemma exists_yukawa_prefactor_of_radial_ode {N : ℕ} {p lam_inf : ℝ}
    (hN : 1 ≤ N) (hp2 : 2 < p) (hlam_inf : 0 < lam_inf) {w_rad : ℝ → ℝ}
    (hw_c2 : ContDiff ℝ 2 w_rad) (hw_pos : ∀ r : ℝ, 0 ≤ r → 0 < w_rad r)
    (hw_anti : StrictAntiOn w_rad (Ici 0)) (hw_d0 : deriv w_rad 0 = 0)
    (hw_ode : ∀ r : ℝ, 0 < r →
      -(deriv (deriv w_rad) r) - ((N : ℝ) - 1) / r * deriv w_rad r + lam_inf * w_rad r =
        (w_rad r) ^ (p - 1)) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      Tendsto (fun r : ℝ ↦ w_rad r * Real.exp (√lam_inf * r) * r ^ (((N : ℝ) - 1) / 2))
        atTop (𝓝 c₁) ∧
      Tendsto (fun r : ℝ ↦ deriv w_rad r * Real.exp (√lam_inf * r) * r ^ (((N : ℝ) - 1) / 2))
        atTop (𝓝 (-c₁ * √lam_inf)) := by
  let c : ℝ := lam_inf ^ (-(1 / (p - 2)))
  let t : ℝ := (√lam_inf)⁻¹
  let v_rad : ℝ → ℝ := fun r ↦ c * w_rad (t * r)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hlam_inf _
  have hslam : 0 < √lam_inf := Real.sqrt_pos.mpr hlam_inf
  have ht_pos : 0 < t := inv_pos.mpr hslam
  have hv_c2 : ContDiff ℝ 2 v_rad :=
    contDiff_const.mul (hw_c2.comp (contDiff_const.mul contDiff_id))
  have hv_pos : ∀ r : ℝ, 0 ≤ r → 0 < v_rad r := fun r hr ↦
    mul_pos hc_pos (hw_pos (t * r) (mul_nonneg ht_pos.le hr))
  have hv_anti : StrictAntiOn v_rad (Ici 0) := fun a ha b hb hab ↦
    mul_lt_mul_of_pos_left
      (hw_anti (mul_nonneg ht_pos.le ha) (mul_nonneg ht_pos.le hb)
        (mul_lt_mul_of_pos_left hab ht_pos))
      hc_pos
  have hdv_eq : ∀ r : ℝ, deriv v_rad r = c * t * deriv w_rad (t * r) := fun r ↦ by
    have hd : HasDerivAt v_rad (c * (deriv w_rad (t * r) * t)) r := by
      have h1 := (hw_c2.differentiable (by norm_num) (t * r)).hasDerivAt.comp r
        ((hasDerivAt_id r).const_mul t)
      simpa only [Function.comp_def, id_eq, mul_one] using h1.const_mul c
    rw [hd.deriv]; ring
  have hv_d0 : deriv v_rad 0 = 0 := by rw [hdv_eq 0, mul_zero, hw_d0, mul_zero]
  have hv_ode : ∀ r : ℝ, 0 < r →
      -(deriv (deriv v_rad) r) - ((N : ℝ) - 1) / r * deriv v_rad r + v_rad r =
        (v_rad r) ^ (p - 1) := fun r hr ↦ by
    have htr_pos : 0 < t * r := mul_pos ht_pos hr
    have hdw_c1 : ContDiff ℝ 1 (deriv w_rad) := by
      simpa only [show (1 + 1 : WithTop ℕ∞) = 2 by rfl] using
        (contDiff_succ_iff_deriv (n := 1)).mp hw_c2 |>.2.2
    have hd2 : HasDerivAt (deriv v_rad) (c * t ^ 2 * deriv (deriv w_rad) (t * r)) r := by
      have heq : deriv v_rad = fun s ↦ (c * t) * deriv w_rad (t * s) := funext hdv_eq
      rw [heq]
      have h1 := (hdw_c1.differentiable (by norm_num) (t * r)).hasDerivAt.comp r
        ((hasDerivAt_id r).const_mul t)
      convert h1.const_mul (c * t) using 1
      · rfl
      · ring
    have hpow_c : c ^ (p - 1) = c * lam_inf⁻¹ := by
      dsimp only [c]
      rw [← Real.rpow_mul hlam_inf.le,
        show -(1 / (p - 2)) * (p - 1) = -(1 / (p - 2)) + (-1 : ℝ) by
          have hp2' : p - 2 ≠ 0 := (sub_pos.mpr hp2).ne'
          field_simp [hp2']; ring,
        Real.rpow_add hlam_inf, Real.rpow_neg_one]
    have ht_sq : t ^ 2 = lam_inf⁻¹ := by
      dsimp only [t]; rw [inv_pow, Real.sq_sqrt hlam_inf.le]
    have hode_tr := hw_ode (t * r) htr_pos
    rw [hd2.deriv, hdv_eq r]
    dsimp only [v_rad]
    rw [Real.mul_rpow hc_pos.le (hw_pos _ htr_pos.le).le, hpow_c, ht_sq]
    have h1 := congrArg (fun z ↦ c * lam_inf⁻¹ * z) hode_tr
    have hdiv : ((N : ℝ) - 1) / (t * r) * (c * lam_inf⁻¹) =
        ((N : ℝ) - 1) / r * (c * t) := by
      have ht_ne : t ≠ 0 := ht_pos.ne'
      have hlam_ne : lam_inf ≠ 0 := hlam_inf.ne'
      have htsq' : t * (t * lam_inf) = 1 := by
        calc t * (t * lam_inf) = t ^ 2 * lam_inf := by ring
          _ = lam_inf⁻¹ * lam_inf := by rw [ht_sq]
          _ = 1 := inv_mul_cancel₀ hlam_ne
      field_simp [hr.ne', ht_ne, hlam_ne]
      nlinarith [htsq']
    have hlam_cancel : c * lam_inf⁻¹ * (lam_inf * w_rad (t * r)) = c * w_rad (t * r) := by
      rw [mul_assoc, ← mul_assoc lam_inf⁻¹, inv_mul_cancel₀ hlam_inf.ne', one_mul]
    calc -(c * lam_inf⁻¹ * deriv (deriv w_rad) (t * r)) -
          ((N : ℝ) - 1) / r * (c * t * deriv w_rad (t * r)) + c * w_rad (t * r)
        = c * lam_inf⁻¹ * (-(deriv (deriv w_rad) (t * r)) -
            ((N : ℝ) - 1) / (t * r) * deriv w_rad (t * r) + lam_inf * w_rad (t * r)) := by
          rw [mul_add, mul_sub, mul_neg, hlam_cancel]
          congr 1; congr 1
          calc ((N : ℝ) - 1) / r * (c * t * deriv w_rad (t * r))
              = (((N : ℝ) - 1) / r * (c * t)) * deriv w_rad (t * r) := by ring
            _ = (((N : ℝ) - 1) / (t * r) * (c * lam_inf⁻¹)) * deriv w_rad (t * r) := by rw [← hdiv]
            _ = c * lam_inf⁻¹ * (((N : ℝ) - 1) / (t * r) * deriv w_rad (t * r)) := by ring
      _ = c * lam_inf⁻¹ * (w_rad (t * r)) ^ (p - 1) := h1
  obtain ⟨hα_gr, hv_eq_u⟩ := radialGround_eq_radU hN hp2 hv_c2 hv_pos hv_anti hv_d0 hv_ode
  obtain ⟨c₀, hc₀_pos, hlim_u, hlim_v⟩ :=
    tendsto_radU_yukawa_of_mem_shootGround hN hp2 hα_gr
  set k : ℝ := ((N : ℝ) - 1) / 2
  set c₁ : ℝ := c⁻¹ * (√lam_inf) ^ (-k) * c₀
  have hc₁_pos : 0 < c₁ := by positivity
  have hlim_w : Tendsto (fun r : ℝ ↦ w_rad r * Real.exp (√lam_inf * r) * r ^ k) atTop (𝓝 c₁) := by
    have hcomp := (hlim_u.comp (tendsto_id.const_mul_atTop hslam)).const_mul
      (c⁻¹ * (√lam_inf) ^ (-k))
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hsr : 0 < √lam_inf * r := mul_pos hslam hr
    dsimp only [Function.comp_def, id_eq]
    rw [← (hv_eq_u (√lam_inf * r) hsr.le).1]
    have htr : t * (√lam_inf * r) = r := by
      dsimp only [t]; rw [← mul_assoc, inv_mul_cancel₀ hslam.ne', one_mul]
    have hpow : (√lam_inf * r) ^ k = (√lam_inf) ^ k * r ^ k :=
      Real.mul_rpow hslam.le hr.le
    have hkinv : (√lam_inf) ^ (-k) * (√lam_inf) ^ k = 1 := by
      rw [← Real.rpow_add hslam, neg_add_cancel, Real.rpow_zero]
    change c⁻¹ * (√lam_inf) ^ (-k) *
        (c * w_rad (t * (√lam_inf * r)) * Real.exp (√lam_inf * r) * (√lam_inf * r) ^ k) = _
    rw [htr, hpow]
    calc c⁻¹ * (√lam_inf) ^ (-k) *
          (c * w_rad r * Real.exp (√lam_inf * r) * ((√lam_inf) ^ k * r ^ k))
        = (c⁻¹ * c) * ((√lam_inf) ^ (-k) * (√lam_inf) ^ k) *
            (w_rad r * Real.exp (√lam_inf * r) * r ^ k) := by ring
      _ = w_rad r * Real.exp (√lam_inf * r) * r ^ k := by
          rw [inv_mul_cancel₀ hc_pos.ne', hkinv, one_mul, one_mul]
  have hlim_dw : Tendsto (fun r : ℝ ↦ deriv w_rad r * Real.exp (√lam_inf * r) * r ^ k)
      atTop (𝓝 (-c₁ * √lam_inf)) := by
    have hcomp := (hlim_v.comp (tendsto_id.const_mul_atTop hslam)).const_mul
      (c⁻¹ * √lam_inf * (√lam_inf) ^ (-k))
    have hval_lim : c⁻¹ * √lam_inf * (√lam_inf) ^ (-k) * (-c₀) = -c₁ * √lam_inf := by
      dsimp only [c₁]; ring
    rw [hval_lim] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hsr : 0 < √lam_inf * r := mul_pos hslam hr
    dsimp only [Function.comp_def, id_eq]
    rw [← (hv_eq_u (√lam_inf * r) hsr.le).2]
    have htr : t * (√lam_inf * r) = r := by
      dsimp only [t]; rw [← mul_assoc, inv_mul_cancel₀ hslam.ne', one_mul]
    have hpow : (√lam_inf * r) ^ k = (√lam_inf) ^ k * r ^ k :=
      Real.mul_rpow hslam.le hr.le
    have hkinv : (√lam_inf) ^ (-k) * (√lam_inf) ^ k = 1 := by
      rw [← Real.rpow_add hslam, neg_add_cancel, Real.rpow_zero]
    have hst : √lam_inf * t = 1 := mul_inv_cancel₀ hslam.ne'
    change c⁻¹ * √lam_inf * (√lam_inf) ^ (-k) *
        (deriv v_rad (√lam_inf * r) * Real.exp (√lam_inf * r) * (√lam_inf * r) ^ k) = _
    rw [hdv_eq (√lam_inf * r), htr, hpow]
    calc c⁻¹ * √lam_inf * (√lam_inf) ^ (-k) *
          (c * t * deriv w_rad r * Real.exp (√lam_inf * r) * ((√lam_inf) ^ k * r ^ k))
        = (c⁻¹ * c) * (√lam_inf * t) * ((√lam_inf) ^ (-k) * (√lam_inf) ^ k) *
            (deriv w_rad r * Real.exp (√lam_inf * r) * r ^ k) := by ring
      _ = deriv w_rad r * Real.exp (√lam_inf * r) * r ^ k := by
          rw [inv_mul_cancel₀ hc_pos.ne', hst, hkinv, one_mul, one_mul, one_mul]
  exact ⟨c₁, hc₁_pos, hlim_w, hlim_dw⟩

/-- Complete proof under standard Lean axioms of `TauCeti.berestyckiLions_massGroundState`:
existence of a centered
positive strictly-decreasing $C^2$ radial mass-sphere minimizer $(w, w_{\mathrm{rad}}, m,
\lambda_\infty, c_1)$ with full orbital uniqueness and exact Yukawa asymptotics. -/
theorem berestyckiLions_massGroundState_proof {N : ℕ} {p ρ : ℝ}
    (hp : IsMassSubcritical N p) (hρ : 0 < ρ) :
    ∃ (w : H₀¹(⊤Ω[N])) (w_rad : ℝ → ℝ) (m lam_inf c₁ : ℝ),
      IsAutonomousGroundStateAt p ρ w w_rad m lam_inf c₁ := by
  have hsub := isMassSubcritical_iff.mp hp
  rcases hsub with ⟨hN, hp2, _⟩
  have h0 := exists_centered_radial_minimizer_and_orbital_uniqueness hp hρ
  rcases h0 with ⟨w, w_rad, lam_inf, hw_sph, hw_sol, hlam_inf, hw_min, horb, hw_c2, hw_vec_c2,
    hw_pos, hw_anti, hw_d0, hw_ode, hw_val, hw_grad⟩
  have hyuk := exists_yukawa_prefactor_of_radial_ode hN hp2 hlam_inf hw_c2 hw_pos hw_anti hw_d0
    hw_ode
  rcases hyuk with ⟨c₁, hc₁_pos, hlim_w, hlim_dw⟩
  let m : ℝ := autonomousEnergy ⊤Ω[N] p w
  have hm_neg : m < 0 := by
    dsimp only [m]; rw [hw_min]; exact sInf_autonomousEnergy_massSphere_neg hp hρ
  exact ⟨w, w_rad, m, lam_inf, c₁, isAutonomousGroundStateAt_iff.mpr
    ⟨⟨hw_sph, hw_sol, hlam_inf, hc₁_pos⟩,
      ⟨bddBelow_autonomousEnergy_massSphere hp hρ, rfl, hw_min, hm_neg, horb⟩,
      ⟨hw_c2, hw_vec_c2, hw_pos, hw_anti, hw_val, hw_grad⟩,
      ⟨hlim_w, hlim_dw⟩⟩⟩

end MainTheoremAssembly

end TauCeti
