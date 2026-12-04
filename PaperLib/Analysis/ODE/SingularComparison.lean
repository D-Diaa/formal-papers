/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Singular Left-Endpoint Blowup ODE Comparison, Riccati Damping, and Moser Iteration

This module develops singular ODE comparison principles with a barrier blowing up at an endpoint,
universal Riccati and superlinear power-damping upper bounds independent of initial data, and the
Moser superlinear-damping iteration step and geometric-exponential recurrence:

1. **Endpoint-blowup ODE comparison**: if `y` is continuous on `[t₀, T)` and a differentiable
   barrier `Φ` satisfies `Φ(t) → +∞` as `t ↘ t₀` with `y'(t) ≤ Φ'(t)` (or `y'(t) < Φ'(t)`)
   whenever `Φ(t) < y(t)`, then `y(t) ≤ Φ(t)` on `(t₀, T)` (`ODE.le_of_deriv_le_of_tendsto_atTop`,
   `ODE.le_of_deriv_lt_of_tendsto_atTop`), together with the lower-barrier dual
   (`ODE.ge_of_deriv_ge_of_tendsto_atBot`) and the right-endpoint blowup dual
   (`ODE.le_of_deriv_ge_of_tendsto_atTop_nhdsLT`).
2. **Riccati and superlinear power-damping universal bounds**: any solution of
   `y' + p y² ≤ q` (`p > 0`, `q ≥ 0`) on `(t₀, T)` satisfies the initial-data-independent bound
   `y(t) ≤ 1 / (p (t - t₀)) + √(q / p)` (`ODE.le_inv_mul_sub_add_sqrt_div_of_riccati_le`) and,
   for `T ≤ t₀ + 1`, `y(t) ≤ (1 / p + √(q / p)) / (t - t₀)` (`ODE.le_div_sub_of_riccati_le`),
   generalized to arbitrary superlinear exponents `α > 1`
   (`ODE.le_rpow_add_rpow_of_superlinear_damping_le`).
3. **Moser superlinear-damping ODE comparison step**: for `n ≥ 1`, `τ ≤ 1`, `c₁ > 0`, `B ≥ 0`,
   `γ_prev > 0`, `M_prev > 0`, solutions of the weighted Moser inequality
   `y'(t) ≤ -c₁ y(t)^{(n+2)/n} t^{4 γ_prev / n} M_prev^{-4/n} + B M_prev² t^{-2 γ_prev}`
   satisfy `y(t) ≤ c t^{-γ}` with `γ = 2 γ_prev + n / 2` (`ODE.moser_power_damping_le`).
4. **Moser exponent sequence and geometric-exponential recursion**: recursive definition
   `ODE.moserExponentSeq` with closed form (`ODE.moserExponentSeq_eq`), lower/upper bounds and
   monotonicity, and exact and asymptotic bounds for the Moser quadratic recurrence
   `M (k + 1) ≤ c^{k+1} M(k)²` (`ODE.moser_geometric_recursion_exact`,
   `ODE.moser_geometric_recursion`, `ODE.moser_geometric_recursion_scaled`).
5. **Non-vacuity and sharpness witnesses**: explicit Riccati witness `y(t) = (t + 1)⁻¹`,
   `p = 0` sharpness counterexample, Moser step witness, and exact equality witness at `c = 2`
   for `ODE.moser_geometric_recursion_exact`.

## Main declarations

* `ODE.le_of_deriv_le_of_tendsto_atTop`, `ODE.le_of_deriv_lt_of_tendsto_atTop`,
  `ODE.ge_of_deriv_ge_of_tendsto_atBot`, `ODE.le_of_deriv_ge_of_tendsto_atTop_nhdsLT`:
  singular endpoint-blowup ODE comparison theorems.
* `ODE.le_inv_mul_sub_add_sqrt_div_of_riccati_le`, `ODE.le_div_sub_of_riccati_le`,
  `ODE.le_rpow_add_rpow_of_superlinear_damping_le`: universal Riccati and superlinear
  power-damping upper bounds.
* `ODE.moser_power_damping_le`: Moser superlinear-damping ODE comparison step.
* `ODE.moserExponentSeq`, `ODE.moserExponentSeq_zero`, `ODE.moserExponentSeq_succ`,
  `ODE.moserExponentSeq_eq`, `ODE.moserExponentSeq_ge_one`, `ODE.moserExponentSeq_le`,
  `ODE.moserExponentSeq_strictMono`, `ODE.moser_geometric_recursion_exact`,
  `ODE.moser_geometric_recursion`, `ODE.moser_geometric_recursion_scaled`:
  Moser exponent sequence and geometric-exponential recursion bounds.
* `ODE.exists_riccati_damping_witness`, `ODE.exists_riccati_zero_damping_sharpness`,
  `ODE.exists_moser_power_damping_witness`, `ODE.exists_moser_geometric_recursion_eq_witness`:
  positive witnesses and sharpness counterexamples.
-/

public section

noncomputable section

open Filter Real Set
open scoped Topology

namespace ODE

/-! ### 1. Singular endpoint-blowup ODE comparison -/

/-- **Left-endpoint blowup ODE comparison (nonstrict derivative inequality).**
If `y` is continuous on `[t₀, T)`, `Φ` is continuous on `(t₀, T)` with `Φ(t) → +∞` as `t ↘ t₀`,
both are differentiable on `(t₀, T)`, and `y'(t) ≤ Φ'(t)` whenever `Φ(t) < y(t)`, then
`y(t) ≤ Φ(t)` for every `t ∈ (t₀, T)`. (No hypothesis `t₀ < T` is needed since `(t₀, T)` is empty
otherwise.) -/
theorem le_of_deriv_le_of_tendsto_atTop {t₀ T : ℝ} {y Φ y' Φ' : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Ico t₀ T))
    (hΦ_cont : ContinuousOn Φ (Ioo t₀ T))
    (hy_deriv : ∀ t ∈ Ioo t₀ T, HasDerivAt y (y' t) t)
    (hΦ_deriv : ∀ t ∈ Ioo t₀ T, HasDerivAt Φ (Φ' t) t)
    (hΦ_blow : Tendsto Φ (𝓝[>] t₀) atTop)
    (hcomp : ∀ t ∈ Ioo t₀ T, Φ t < y t → y' t ≤ Φ' t) :
    ∀ t ∈ Ioo t₀ T, y t ≤ Φ t := by
  intro t₁ ht₁
  by_contra hnot
  push Not at hnot
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (hy_cont.mono (Icc_subset_Ico_right ht₁.2))
  have hev_Ioo : ∀ᶠ s in 𝓝[>] t₀, s ∈ Ioo t₀ t₁ := Ioo_mem_nhdsGT ht₁.1
  obtain ⟨s₀, hs₀_Ioo, hs₀_ge⟩ :=
    (hev_Ioo.and (hΦ_blow.eventually (eventually_ge_atTop M))).exists
  have hs₀_le : y s₀ ≤ Φ s₀ := (hM ⟨s₀, Ioo_subset_Icc_self hs₀_Ioo, rfl⟩).trans hs₀_ge
  let d : ℝ → ℝ := fun s ↦ y s - Φ s
  have hIcc_s₀_sub : Icc s₀ t₁ ⊆ Ioo t₀ T := fun s hs ↦
    ⟨hs₀_Ioo.1.trans_le hs.1, hs.2.trans_lt ht₁.2⟩
  have hd_cont : ContinuousOn d (Icc s₀ t₁) :=
    (hy_cont.mono (hIcc_s₀_sub.trans Ioo_subset_Ico_self)).sub (hΦ_cont.mono hIcc_s₀_sub)
  let S : Set ℝ := Icc s₀ t₁ ∩ d ⁻¹' Iic 0
  have hS_closed : IsClosed S :=
    hd_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_ne : S.Nonempty := ⟨s₀, left_mem_Icc.mpr hs₀_Ioo.2.le, sub_nonpos.mpr hs₀_le⟩
  have hS_bdd : BddAbove S := ⟨t₁, fun _ hs ↦ hs.1.2⟩
  let sstar : ℝ := sSup S
  have hsstar_mem : sstar ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hsstar_lt : sstar < t₁ := lt_of_le_of_ne hsstar_mem.1.2 fun hEq ↦ by
    have hle : y t₁ - Φ t₁ ≤ 0 := hEq ▸ hsstar_mem.2
    linarith [hnot, hle]
  have hd_anti : AntitoneOn d (Icc sstar t₁) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s ↦ y' s - Φ' s) (convex_Icc sstar t₁)
      (hd_cont.mono (Icc_subset_Icc_left hsstar_mem.1.1)) ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      have hs_Ioo : s ∈ Ioo t₀ T := hIcc_s₀_sub ⟨hsstar_mem.1.1.trans hs.1.le, hs.2.le⟩
      exact ((hy_deriv s hs_Ioo).sub (hΦ_deriv s hs_Ioo)).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hs_Icc : s ∈ Icc s₀ t₁ := ⟨hsstar_mem.1.1.trans hs.1.le, hs.2.le⟩
      have hgt : Φ s < y s := by
        by_contra hle
        push Not at hle
        exact hs.1.not_ge (le_csSup hS_bdd ⟨hs_Icc, sub_nonpos.mpr hle⟩)
      exact sub_nonpos.mpr (hcomp s (hIcc_s₀_sub hs_Icc) hgt)
  have hdt₁ : y t₁ - Φ t₁ ≤ y sstar - Φ sstar :=
    hd_anti (left_mem_Icc.mpr hsstar_lt.le) (right_mem_Icc.mpr hsstar_lt.le) hsstar_lt.le
  have hsstar_le : y sstar - Φ sstar ≤ 0 := hsstar_mem.2
  linarith [hdt₁, hsstar_le, hnot]

/-- **Left-endpoint blowup ODE comparison (strict derivative inequality).**
If `y` is continuous on `[t₀, T)`, `Φ` is continuous on `(t₀, T)` with `Φ(t) → +∞` as `t ↘ t₀`,
both are differentiable on `(t₀, T)`, and `y'(t) < Φ'(t)` whenever `Φ(t) < y(t)`, then
`y(t) ≤ Φ(t)` for every `t ∈ (t₀, T)`. -/
theorem le_of_deriv_lt_of_tendsto_atTop {t₀ T : ℝ} {y Φ y' Φ' : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Ico t₀ T))
    (hΦ_cont : ContinuousOn Φ (Ioo t₀ T))
    (hy_deriv : ∀ t ∈ Ioo t₀ T, HasDerivAt y (y' t) t)
    (hΦ_deriv : ∀ t ∈ Ioo t₀ T, HasDerivAt Φ (Φ' t) t)
    (hΦ_blow : Tendsto Φ (𝓝[>] t₀) atTop)
    (hcomp : ∀ t ∈ Ioo t₀ T, Φ t < y t → y' t < Φ' t) :
    ∀ t ∈ Ioo t₀ T, y t ≤ Φ t :=
  le_of_deriv_le_of_tendsto_atTop hy_cont hΦ_cont hy_deriv hΦ_deriv hΦ_blow
    fun t ht hlt ↦ (hcomp t ht hlt).le

/-- **Left-endpoint blowup lower-barrier ODE comparison.**
Dual of `ODE.le_of_deriv_le_of_tendsto_atTop`: if `Φ(t) → -∞` as `t ↘ t₀` and `Φ'(t) ≤ y'(t)`
whenever `y(t) < Φ(t)`, then `Φ(t) ≤ y(t)` for every `t ∈ (t₀, T)`. -/
theorem ge_of_deriv_ge_of_tendsto_atBot {t₀ T : ℝ} {y Φ y' Φ' : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Ico t₀ T))
    (hΦ_cont : ContinuousOn Φ (Ioo t₀ T))
    (hy_deriv : ∀ t ∈ Ioo t₀ T, HasDerivAt y (y' t) t)
    (hΦ_deriv : ∀ t ∈ Ioo t₀ T, HasDerivAt Φ (Φ' t) t)
    (hΦ_blow : Tendsto Φ (𝓝[>] t₀) atBot)
    (hcomp : ∀ t ∈ Ioo t₀ T, y t < Φ t → Φ' t ≤ y' t) :
    ∀ t ∈ Ioo t₀ T, Φ t ≤ y t := by
  have hle := le_of_deriv_le_of_tendsto_atTop hy_cont.neg hΦ_cont.neg
    (fun t ht ↦ (hy_deriv t ht).neg) (fun t ht ↦ (hΦ_deriv t ht).neg)
    (tendsto_neg_atBot_atTop.comp hΦ_blow)
    (fun t ht hlt ↦ neg_le_neg (hcomp t ht (neg_lt_neg_iff.mp hlt)))
  exact fun t ht ↦ neg_le_neg_iff.mp (hle t ht)

/-- **Right-endpoint blowup ODE comparison.**
Time-reversed dual of `ODE.le_of_deriv_le_of_tendsto_atTop`: if `y` is continuous on `(t₀, T]`,
`Φ` is continuous on `(t₀, T)` with `Φ(t) → +∞` as `t ↗ T`, and `Φ'(t) ≤ y'(t)` whenever
`Φ(t) < y(t)`, then `y(t) ≤ Φ(t)` for every `t ∈ (t₀, T)`. -/
theorem le_of_deriv_ge_of_tendsto_atTop_nhdsLT {t₀ T : ℝ} {y Φ y' Φ' : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Ioc t₀ T))
    (hΦ_cont : ContinuousOn Φ (Ioo t₀ T))
    (hy_deriv : ∀ t ∈ Ioo t₀ T, HasDerivAt y (y' t) t)
    (hΦ_deriv : ∀ t ∈ Ioo t₀ T, HasDerivAt Φ (Φ' t) t)
    (hΦ_blow : Tendsto Φ (𝓝[<] T) atTop)
    (hcomp : ∀ t ∈ Ioo t₀ T, Φ t < y t → Φ' t ≤ y' t) :
    ∀ t ∈ Ioo t₀ T, y t ≤ Φ t := by
  let rev : ℝ → ℝ := fun s ↦ t₀ + T - s
  have hrev_cont : Continuous rev := continuous_const.sub continuous_id
  have hrev_Ico : MapsTo rev (Ico t₀ T) (Ioc t₀ T) :=
    fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hrev_Ioo : MapsTo rev (Ioo t₀ T) (Ioo t₀ T) :=
    fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hrev_deriv : ∀ s, HasDerivAt rev (-1) s := fun s ↦
    ((hasDerivAt_const s (t₀ + T)).sub (hasDerivAt_id' s)).congr_deriv (by ring)
  have hrev_tendsto : Tendsto rev (𝓝[>] t₀) (𝓝[<] T) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within rev ?_ ?_
    · have h : Tendsto rev (𝓝[>] t₀) (𝓝 (rev t₀)) :=
        (hrev_cont.continuousAt (x := t₀)).tendsto.mono_left nhdsWithin_le_nhds
      simpa only [rev, add_sub_cancel_left] using h
    · filter_upwards [self_mem_nhdsWithin] with s hs
      change t₀ + T - s < T
      linarith [mem_Ioi.mp hs]
  have hle := le_of_deriv_le_of_tendsto_atTop (t₀ := t₀) (T := T)
    (y := y ∘ rev) (Φ := Φ ∘ rev) (y' := fun s ↦ -(y' (rev s))) (Φ' := fun s ↦ -(Φ' (rev s)))
    (hy_cont.comp hrev_cont.continuousOn hrev_Ico)
    (hΦ_cont.comp hrev_cont.continuousOn hrev_Ioo)
    (fun s hs ↦ ((hy_deriv (rev s) (hrev_Ioo hs)).comp s (hrev_deriv s)).congr_deriv (by ring))
    (fun s hs ↦ ((hΦ_deriv (rev s) (hrev_Ioo hs)).comp s (hrev_deriv s)).congr_deriv (by ring))
    (hΦ_blow.comp hrev_tendsto)
    (fun s hs hlt ↦ neg_le_neg (hcomp (rev s) (hrev_Ioo hs) hlt))
  intro t ht
  simpa only [Function.comp_apply, rev, sub_sub_cancel] using hle (rev t) (hrev_Ioo ht)

/-! ### 2. Riccati and superlinear power-damping universal upper bounds -/

/-- Auxiliary blowup lemma: `(a * (t - t₀)) ^ (-β) → +∞` as `t ↘ t₀` for `a > 0`, `β > 0`. -/
private lemma tendsto_mul_sub_rpow_neg_atTop {a β t₀ : ℝ} (ha : 0 < a) (hβ : 0 < β) :
    Tendsto (fun t : ℝ ↦ (a * (t - t₀)) ^ (-β)) (𝓝[>] t₀) atTop := by
  have hmul : Tendsto (fun t : ℝ ↦ a * (t - t₀)) (𝓝[>] t₀) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Tendsto (fun t : ℝ ↦ a * (t - t₀)) (𝓝[>] t₀) (𝓝 (a * (t₀ - t₀))) :=
        ((continuous_const.mul (continuous_id.sub continuous_const)).continuousAt
          (x := t₀)).tendsto.mono_left nhdsWithin_le_nhds
      simpa only [sub_self, mul_zero] using h
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos ha (sub_pos.mpr (mem_Ioi.mp ht))
  have hpow : Tendsto (fun t : ℝ ↦ (a * (t - t₀)) ^ β) (𝓝[>] t₀) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : ContinuousAt (fun x : ℝ ↦ x ^ β) 0 :=
        continuousAt_rpow_const 0 β (Or.inr hβ.le)
      have hcomp : Tendsto (fun t : ℝ ↦ (a * (t - t₀)) ^ β) (𝓝[>] t₀) (𝓝 ((0 : ℝ) ^ β)) :=
        hc.tendsto.comp (hmul.mono_right nhdsWithin_le_nhds)
      simpa only [zero_rpow hβ.ne'] using hcomp
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact rpow_pos_of_pos (mul_pos ha (sub_pos.mpr (mem_Ioi.mp ht))) β
  refine (tendsto_inv_nhdsGT_zero.comp hpow).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (rpow_neg (mul_pos ha (sub_pos.mpr (mem_Ioi.mp ht))).le β).symm

/-- Auxiliary superadditivity inequality: for `α ≥ 1` and `u, v ≥ 0`,
`u ^ α + v ^ α ≤ (u + v) ^ α`. -/
private lemma rpow_add_rpow_le_add_rpow {α u v : ℝ} (hα : 1 ≤ α) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u ^ α + v ^ α ≤ (u + v) ^ α := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  rcases eq_or_lt_of_le (add_nonneg hu hv) with huv | huv
  · simp [show u = 0 by linarith, show v = 0 by linarith, hα_pos.ne']
  · have h1 : (u / (u + v)) ^ α ≤ u / (u + v) :=
      rpow_le_self_of_le_one (div_nonneg hu huv.le) ((div_le_one huv).mpr (by linarith)) hα
    have h2 : (v / (u + v)) ^ α ≤ v / (u + v) :=
      rpow_le_self_of_le_one (div_nonneg hv huv.le) ((div_le_one huv).mpr (by linarith)) hα
    have hsum : (u / (u + v)) ^ α + (v / (u + v)) ^ α ≤ 1 := by
      have h1sum : u / (u + v) + v / (u + v) = 1 := by rw [← add_div, div_self huv.ne']
      linarith
    rw [div_rpow hu huv.le, div_rpow hv huv.le, ← add_div,
      div_le_one (rpow_pos_of_pos huv α)] at hsum
    exact hsum

/-- **Riccati damping universal upper bound.**
Any solution of `y'(t) + p y(t)² ≤ q` (`p > 0`, `q ≥ 0`) on `(t₀, T)` that is continuous on
`[t₀, T)` obeys the initial-data-independent singular bound
`y(t) ≤ 1 / (p * (t - t₀)) + √(q / p)` for all `t ∈ (t₀, T)`. -/
theorem le_inv_mul_sub_add_sqrt_div_of_riccati_le {p q t₀ T : ℝ} {y y' : ℝ → ℝ}
    (hp : 0 < p) (hq : 0 ≤ q)
    (hy_cont : ContinuousOn y (Ico t₀ T))
    (hy_deriv : ∀ t ∈ Ioo t₀ T, HasDerivAt y (y' t) t)
    (hineq : ∀ t ∈ Ioo t₀ T, y' t + p * (y t) ^ 2 ≤ q) :
    ∀ t ∈ Ioo t₀ T, y t ≤ 1 / (p * (t - t₀)) + √(q / p) := by
  let R : ℝ := √(q / p)
  let Φ : ℝ → ℝ := fun t ↦ 1 / (p * (t - t₀)) + R
  let Φ' : ℝ → ℝ := fun t ↦ -(1 / (p * (t - t₀) ^ 2))
  have hR_nonneg : 0 ≤ R := sqrt_nonneg _
  have hR_sq : p * R ^ 2 = q := by
    rw [sq_sqrt (div_nonneg hq hp.le), mul_div_cancel₀ _ hp.ne']
  have hΦ_cont : ContinuousOn Φ (Ioo t₀ T) := by
    refine ContinuousOn.add ?_ continuousOn_const
    exact continuousOn_const.div (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
      fun _ ht ↦ mul_ne_zero hp.ne' (sub_pos.mpr ht.1).ne'
  have hΦ_deriv : ∀ t ∈ Ioo t₀ T, HasDerivAt Φ (Φ' t) t := fun t ht ↦ by
    have hu : 0 < t - t₀ := sub_pos.mpr ht.1
    have hlin : HasDerivAt (fun s : ℝ ↦ p * (s - t₀)) p t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).sub_const t₀).const_mul p
    have hadd := (hlin.inv (mul_ne_zero hp.ne' hu.ne')).add_const R
    refine (hadd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      simp only [Φ, one_div, Pi.inv_apply])).congr_deriv ?_
    change -p / (p * (t - t₀)) ^ 2 = -(1 / (p * (t - t₀) ^ 2))
    field_simp [hp.ne', hu.ne']
  have hΦ_blow : Tendsto Φ (𝓝[>] t₀) atTop := by
    have hinv : Tendsto (fun t : ℝ ↦ 1 / (p * (t - t₀))) (𝓝[>] t₀) atTop := by
      refine (tendsto_mul_sub_rpow_neg_atTop hp zero_lt_one).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      rw [rpow_neg_one, one_div]
    exact hinv.atTop_add tendsto_const_nhds
  refine le_of_deriv_lt_of_tendsto_atTop hy_cont hΦ_cont hy_deriv hΦ_deriv hΦ_blow ?_
  intro t ht hlt
  have hu : 0 < t - t₀ := sub_pos.mpr ht.1
  have hΦ_pos : 0 < Φ t := add_pos_of_pos_of_nonneg (one_div_pos.mpr (mul_pos hp hu)) hR_nonneg
  have hsq_lt : (Φ t) ^ 2 < (y t) ^ 2 := by nlinarith
  have hpΦ_ge : 1 / (p * (t - t₀) ^ 2) + q ≤ p * (Φ t) ^ 2 := by
    have hcross : 0 ≤ 2 * R / (t - t₀) := div_nonneg (by linarith) hu.le
    have hexpand : p * (Φ t) ^ 2 = 1 / (p * (t - t₀) ^ 2) + 2 * R / (t - t₀) + p * R ^ 2 := by
      dsimp only [Φ]
      field_simp [hp.ne', hu.ne']
      ring
    linarith [hexpand, hR_sq, hcross]
  have hy_bound := hineq t ht
  dsimp only [Φ']
  nlinarith

/-- **Short-horizon Riccati damping bound.**
Under the hypotheses of `ODE.le_inv_mul_sub_add_sqrt_div_of_riccati_le` with `T ≤ t₀ + 1`,
every `t ∈ (t₀, T)` satisfies `y(t) ≤ (1 / p + √(q / p)) / (t - t₀)`. -/
theorem le_div_sub_of_riccati_le {p q t₀ T : ℝ} {y y' : ℝ → ℝ}
    (hp : 0 < p) (hq : 0 ≤ q) (hT1 : T ≤ t₀ + 1)
    (hy_cont : ContinuousOn y (Ico t₀ T))
    (hy_deriv : ∀ t ∈ Ioo t₀ T, HasDerivAt y (y' t) t)
    (hineq : ∀ t ∈ Ioo t₀ T, y' t + p * (y t) ^ 2 ≤ q) :
    ∀ t ∈ Ioo t₀ T, y t ≤ (1 / p + √(q / p)) / (t - t₀) := by
  have hbase := le_inv_mul_sub_add_sqrt_div_of_riccati_le hp hq hy_cont hy_deriv hineq
  intro t ht
  have hu_pos : 0 < t - t₀ := sub_pos.mpr ht.1
  have hu_le : t - t₀ ≤ 1 := by linarith [ht.2, hT1]
  have hR_le : √(q / p) ≤ √(q / p) / (t - t₀) := by
    rw [le_div_iff₀ hu_pos]
    nlinarith [sqrt_nonneg (q / p)]
  have hrew : (1 / p + √(q / p)) / (t - t₀) = 1 / (p * (t - t₀)) + √(q / p) / (t - t₀) := by
    rw [add_div, div_div]
  linarith [hbase t ht, hR_le, hrew]

/-- **General superlinear power-damping universal upper bound.**
For any exponent `α > 1`, damping coefficient `p > 0`, and forcing `q ≥ 0`, any continuous
function `y` on `[t₀, T)` differentiable on `(t₀, T)` solving `y'(t) + p y(t)^α ≤ q` whenever
`y(t) > 0` obeys `y(t) ≤ (p * (α - 1) * (t - t₀)) ^ (-(α - 1)⁻¹) + (q / p) ^ α⁻¹` on `(t₀, T)`. -/
theorem le_rpow_add_rpow_of_superlinear_damping_le {α p q t₀ T : ℝ} {y y' : ℝ → ℝ}
    (hα : 1 < α) (hp : 0 < p) (hq : 0 ≤ q)
    (hy_cont : ContinuousOn y (Ico t₀ T))
    (hy_deriv : ∀ t ∈ Ioo t₀ T, HasDerivAt y (y' t) t)
    (hineq : ∀ t ∈ Ioo t₀ T, 0 < y t → y' t + p * (y t) ^ α ≤ q) :
    ∀ t ∈ Ioo t₀ T, y t ≤ (p * (α - 1) * (t - t₀)) ^ (-(α - 1)⁻¹) + (q / p) ^ α⁻¹ := by
  have hα_sub : 0 < α - 1 := sub_pos.mpr hα
  have hα_pos : 0 < α := zero_lt_one.trans hα
  let a : ℝ := p * (α - 1)
  have ha_pos : 0 < a := mul_pos hp hα_sub
  let β : ℝ := (α - 1)⁻¹
  have hβ_pos : 0 < β := inv_pos.mpr hα_sub
  let R : ℝ := (q / p) ^ α⁻¹
  have hR_nonneg : 0 ≤ R := rpow_nonneg (div_nonneg hq hp.le) _
  have hR_pow : p * R ^ α = q := by
    dsimp only [R]
    rw [← rpow_mul (div_nonneg hq hp.le), inv_mul_cancel₀ hα_pos.ne', rpow_one,
      mul_div_cancel₀ _ hp.ne']
  let Φ : ℝ → ℝ := fun t ↦ (a * (t - t₀)) ^ (-β) + R
  let Φ' : ℝ → ℝ := fun t ↦ -p * (a * (t - t₀)) ^ (-β - 1)
  have hΦ_cont : ContinuousOn Φ (Ioo t₀ T) := by
    refine ContinuousOn.add ?_ continuousOn_const
    exact (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).rpow_const
      fun _ ht ↦ Or.inl (mul_pos ha_pos (sub_pos.mpr ht.1)).ne'
  have hΦ_deriv : ∀ t ∈ Ioo t₀ T, HasDerivAt Φ (Φ' t) t := fun t ht ↦ by
    have hau : 0 < a * (t - t₀) := mul_pos ha_pos (sub_pos.mpr ht.1)
    have hlin : HasDerivAt (fun s : ℝ ↦ a * (s - t₀)) a t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).sub_const t₀).const_mul a
    refine ((hlin.rpow_const (p := -β) (Or.inl hau.ne')).add_const R).congr_deriv ?_
    change a * (-β) * (a * (t - t₀)) ^ (-β - 1) = -p * (a * (t - t₀)) ^ (-β - 1)
    dsimp only [a, β]
    field_simp [hα_sub.ne']
  have hΦ_blow : Tendsto Φ (𝓝[>] t₀) atTop :=
    (tendsto_mul_sub_rpow_neg_atTop ha_pos hβ_pos).atTop_add tendsto_const_nhds
  refine le_of_deriv_lt_of_tendsto_atTop hy_cont hΦ_cont hy_deriv hΦ_deriv hΦ_blow ?_
  intro t ht hlt
  have hau : 0 < a * (t - t₀) := mul_pos ha_pos (sub_pos.mpr ht.1)
  have hterm_pos : 0 < (a * (t - t₀)) ^ (-β) := rpow_pos_of_pos hau (-β)
  have hΦ_pos : 0 < Φ t := add_pos_of_pos_of_nonneg hterm_pos hR_nonneg
  have hrpow_lt : (Φ t) ^ α < (y t) ^ α := rpow_lt_rpow hΦ_pos.le hlt hα_pos
  have hsuper : ((a * (t - t₀)) ^ (-β)) ^ α + R ^ α ≤ (Φ t) ^ α :=
    rpow_add_rpow_le_add_rpow hα.le hterm_pos.le hR_nonneg
  have hexp : (-β) * α = -β - 1 := by
    dsimp only [β]
    field_simp [hα_sub.ne']
    ring
  have hcomb : ((a * (t - t₀)) ^ (-β)) ^ α = (a * (t - t₀)) ^ (-β - 1) := by
    rw [← rpow_mul hau.le, hexp]
  have hy_bound := hineq t ht (hΦ_pos.trans hlt)
  dsimp only [Φ']
  nlinarith [mul_lt_mul_of_pos_left hrpow_lt hp, mul_le_mul_of_nonneg_left hsuper hp.le, hcomb,
    hR_pow]

/-! ### 3. Moser superlinear-damping ODE comparison step -/

/-- **Moser superlinear-damping ODE comparison step.**
For `n ≥ 1`, `τ ≤ 1`, `c₁ > 0`, `B ≥ 0`, `γ_prev > 0`, and `M_prev > 0`, set
`γ := 2 * γ_prev + n / 2` and
`c := max ((2 * γ / c₁) ^ (n / 2) * M_prev ^ 2) (max (B * M_prev ^ 2 / γ) 1)`.
If `y` is continuous on `[0, τ)` and differentiable on `(0, τ)` with
`y'(t) ≤ -c₁ * y(t)^((n + 2) / n) * t^(4 * γ_prev / n) * M_prev^(-4 / n) +
B * M_prev^2 * t^(-2 * γ_prev)` whenever `y(t) > 0`,
then `y(t) ≤ c * t^(-γ)` for all `t ∈ (0, τ)`. -/
theorem moser_power_damping_le {n : ℕ} {τ c₁ B γ_prev M_prev : ℝ} {y y' : ℝ → ℝ}
    (hn : 1 ≤ n) (hτ1 : τ ≤ 1) (hc₁ : 0 < c₁) (hB : 0 ≤ B)
    (hγp : 0 < γ_prev) (hM : 0 < M_prev)
    (hy_cont : ContinuousOn y (Ico 0 τ))
    (hy_deriv : ∀ t ∈ Ioo 0 τ, HasDerivAt y (y' t) t)
    (hineq : ∀ t ∈ Ioo 0 τ, 0 < y t →
      y' t ≤ -c₁ * (y t) ^ (((n : ℝ) + 2) / n) * t ^ (4 * γ_prev / n) * M_prev ^ (-(4 : ℝ) / n) +
        B * M_prev ^ 2 * t ^ (-2 * γ_prev)) :
    let γ : ℝ := 2 * γ_prev + (n : ℝ) / 2
    let c : ℝ := max ((2 * γ / c₁) ^ ((n : ℝ) / 2) * M_prev ^ 2) (max (B * M_prev ^ 2 / γ) 1)
    ∀ t ∈ Ioo 0 τ, y t ≤ c * t ^ (-γ) := by
  intro γ c
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hγ_pos : 0 < γ := add_pos (mul_pos two_pos hγp) (div_pos hn_pos two_pos)
  have hc_pos : 0 < c := zero_lt_one.trans_le (le_max_of_le_right (le_max_right _ _))
  have hc_ge_damp : (2 * γ / c₁) ^ ((n : ℝ) / 2) * M_prev ^ 2 ≤ c := le_max_left _ _
  have hc_ge_force : B * M_prev ^ 2 / γ ≤ c := le_max_of_le_right (le_max_left _ _)
  let Φ : ℝ → ℝ := fun t ↦ c * t ^ (-γ)
  let Φ' : ℝ → ℝ := fun t ↦ -γ * c * t ^ (-γ - 1)
  have hΦ_cont : ContinuousOn Φ (Ioo 0 τ) :=
    continuousOn_const.mul (continuousOn_id.rpow_const fun _ ht ↦ Or.inl ht.1.ne')
  have hΦ_deriv : ∀ t ∈ Ioo 0 τ, HasDerivAt Φ (Φ' t) t := fun t ht ↦
    (((hasDerivAt_id' t).rpow_const (p := -γ) (Or.inl ht.1.ne')).const_mul c).congr_deriv (by
      dsimp only [Φ']; ring)
  have hΦ_blow : Tendsto Φ (𝓝[>] 0) atTop := by
    have hbase : Tendsto (fun t : ℝ ↦ t ^ (-γ)) (𝓝[>] 0) atTop := by
      simpa only [one_mul, sub_zero] using
        tendsto_mul_sub_rpow_neg_atTop (a := 1) (t₀ := 0) zero_lt_one hγ_pos
    exact hbase.const_mul_atTop hc_pos
  refine le_of_deriv_lt_of_tendsto_atTop hy_cont hΦ_cont hy_deriv hΦ_deriv hΦ_blow ?_
  intro t ht hlt
  have ht_pos : 0 < t := ht.1
  have hΦ_pos : 0 < Φ t := mul_pos hc_pos (rpow_pos_of_pos ht_pos (-γ))
  have hexp_pos : 0 < ((n : ℝ) + 2) / (n : ℝ) := div_pos (by linarith) hn_pos
  have hy_pow_gt : (Φ t) ^ (((n : ℝ) + 2) / n) < (y t) ^ (((n : ℝ) + 2) / n) :=
    rpow_lt_rpow hΦ_pos.le hlt hexp_pos
  have hcoeff_pos : 0 < c₁ * t ^ (4 * γ_prev / n) * M_prev ^ (-(4 : ℝ) / n) :=
    mul_pos (mul_pos hc₁ (rpow_pos_of_pos ht_pos _)) (rpow_pos_of_pos hM _)
  have hdamp_strict :
      c₁ * (Φ t) ^ (((n : ℝ) + 2) / n) * t ^ (4 * γ_prev / n) * M_prev ^ (-(4 : ℝ) / n) <
      c₁ * (y t) ^ (((n : ℝ) + 2) / n) * t ^ (4 * γ_prev / n) * M_prev ^ (-(4 : ℝ) / n) := by
    have hmul := mul_lt_mul_of_pos_right hy_pow_gt hcoeff_pos
    linarith [show (Φ t) ^ (((n : ℝ) + 2) / n) *
        (c₁ * t ^ (4 * γ_prev / n) * M_prev ^ (-(4 : ℝ) / n)) =
        c₁ * (Φ t) ^ (((n : ℝ) + 2) / n) * t ^ (4 * γ_prev / n) * M_prev ^ (-(4 : ℝ) / n) by ring,
      show (y t) ^ (((n : ℝ) + 2) / n) *
        (c₁ * t ^ (4 * γ_prev / n) * M_prev ^ (-(4 : ℝ) / n)) =
        c₁ * (y t) ^ (((n : ℝ) + 2) / n) * t ^ (4 * γ_prev / n) * M_prev ^ (-(4 : ℝ) / n) by ring]
  have hc_rpow_ge : (2 * γ / c₁) * M_prev ^ ((4 : ℝ) / n) ≤ c ^ ((2 : ℝ) / n) := by
    have hmono := rpow_le_rpow (by positivity) hc_ge_damp (div_nonneg zero_le_two hn_pos.le)
    rw [mul_rpow (rpow_nonneg (div_nonneg (by positivity) hc₁.le) _) (sq_nonneg M_prev),
      ← rpow_mul (div_nonneg (by positivity) hc₁.le),
      show ((n : ℝ) / 2) * ((2 : ℝ) / (n : ℝ)) = 1 by field_simp [hn_pos.ne'], rpow_one] at hmono
    have hM_sq : (M_prev ^ 2) ^ ((2 : ℝ) / n) = M_prev ^ ((4 : ℝ) / n) := by
      rw [← rpow_natCast M_prev 2, ← rpow_mul hM.le]
      congr 1; push_cast; ring
    rwa [hM_sq] at hmono
  have hdamp_barrier :
      2 * γ * c * t ^ (-γ - 1) ≤
      c₁ * (Φ t) ^ (((n : ℝ) + 2) / n) * t ^ (4 * γ_prev / n) * M_prev ^ (-(4 : ℝ) / n) := by
    have hΦ_pow_eq : (Φ t) ^ (((n : ℝ) + 2) / n) =
        c * c ^ ((2 : ℝ) / n) * t ^ ((-γ) * (((n : ℝ) + 2) / n)) := by
      dsimp only [Φ]
      rw [mul_rpow hc_pos.le (rpow_nonneg ht_pos.le _), ← rpow_mul ht_pos.le,
        show ((n : ℝ) + 2) / (n : ℝ) = 1 + (2 : ℝ) / (n : ℝ) by field_simp [hn_pos.ne'],
        rpow_add hc_pos, rpow_one]
    have ht_mul : t ^ ((-γ) * (((n : ℝ) + 2) / n)) * t ^ (4 * γ_prev / n) = t ^ (-γ - 1) := by
      rw [← rpow_add ht_pos]
      congr 1; dsimp only [γ]; field_simp [hn_pos.ne']; ring
    have hM_cancel : M_prev ^ ((4 : ℝ) / n) * M_prev ^ (-(4 : ℝ) / n) = 1 := by
      rw [← rpow_add hM, show (4 : ℝ) / (n : ℝ) + (-(4 : ℝ)) / (n : ℝ) = 0 by ring, rpow_zero]
    have hscalar : 2 * γ * c ≤ c₁ * c * c ^ ((2 : ℝ) / n) * M_prev ^ (-(4 : ℝ) / n) := by
      have hstep := mul_le_mul_of_nonneg_left hc_rpow_ge
        (mul_nonneg (mul_nonneg hc₁.le hc_pos.le) (rpow_nonneg hM.le (-(4 : ℝ) / n)))
      have hlhs : c₁ * c * M_prev ^ (-(4 : ℝ) / n) * ((2 * γ / c₁) * M_prev ^ ((4 : ℝ) / n)) =
          2 * γ * c := by
        calc
          c₁ * c * M_prev ^ (-(4 : ℝ) / n) * ((2 * γ / c₁) * M_prev ^ ((4 : ℝ) / n))
            = (c₁ * (2 * γ / c₁)) * c * (M_prev ^ ((4 : ℝ) / n) * M_prev ^ (-(4 : ℝ) / n)) := by
                ring
          _ = 2 * γ * c := by rw [mul_div_cancel₀ _ hc₁.ne', hM_cancel, mul_one]
      linarith [hstep, hlhs, show c₁ * c * M_prev ^ (-(4 : ℝ) / n) * c ^ ((2 : ℝ) / n) =
        c₁ * c * c ^ ((2 : ℝ) / n) * M_prev ^ (-(4 : ℝ) / n) by ring]
    calc
      2 * γ * c * t ^ (-γ - 1)
        ≤ c₁ * c * c ^ ((2 : ℝ) / n) * M_prev ^ (-(4 : ℝ) / n) * t ^ (-γ - 1) :=
          mul_le_mul_of_nonneg_right hscalar (rpow_nonneg ht_pos.le _)
      _ = c₁ * (Φ t) ^ (((n : ℝ) + 2) / n) * t ^ (4 * γ_prev / n) * M_prev ^ (-(4 : ℝ) / n) := by
          rw [hΦ_pow_eq, ← ht_mul]; ring
  have hforce_le : B * M_prev ^ 2 * t ^ (-2 * γ_prev) ≤ γ * c * t ^ (-γ - 1) := by
    have hcoeff : B * M_prev ^ 2 ≤ γ * c := by
      have h := (div_le_iff₀ hγ_pos).mp hc_ge_force
      linarith
    have ht_pow_le : t ^ (-2 * γ_prev) ≤ t ^ (-γ - 1) :=
      rpow_le_rpow_of_exponent_ge ht_pos (ht.2.le.trans hτ1) (by dsimp only [γ]; linarith)
    exact (mul_le_mul_of_nonneg_left ht_pow_le (mul_nonneg hB (sq_nonneg M_prev))).trans
      (mul_le_mul_of_nonneg_right hcoeff (rpow_nonneg ht_pos.le _))
  have hy_bound := hineq t ht (hΦ_pos.trans hlt)
  dsimp only [Φ']
  linarith

/-! ### 4. Moser exponent sequence and geometric-exponential recursion -/

/-- Recursive Moser singular-time exponent sequence `γ_0 = 1`, `γ_{k+1} = 2 γ_k + n / 2`
governing iterated superlinear-damping bounds in spatial dimension `n`. -/
def moserExponentSeq (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => 2 * moserExponentSeq n k + (n : ℝ) / 2

@[simp, grind =]
theorem moserExponentSeq_zero (n : ℕ) : moserExponentSeq n 0 = 1 := by
  rfl

@[simp, grind =]
theorem moserExponentSeq_succ (n k : ℕ) :
    moserExponentSeq n (k + 1) = 2 * moserExponentSeq n k + (n : ℝ) / 2 := by
  rfl

/-- Closed-form formula for the Moser exponent sequence:
`γ_k = (1 + n / 2) * 2 ^ k - n / 2`. -/
theorem moserExponentSeq_eq (n k : ℕ) :
    moserExponentSeq n k = (1 + (n : ℝ) / 2) * (2 : ℝ) ^ k - (n : ℝ) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [moserExponentSeq_succ, ih, pow_succ]
    ring

/-- Every term of the Moser exponent sequence satisfies `1 ≤ γ_k`. -/
theorem moserExponentSeq_ge_one (n k : ℕ) : 1 ≤ moserExponentSeq n k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [moserExponentSeq_succ]
    have hn : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
    linarith

/-- Upper bound `γ_k ≤ (1 + n / 2) * 2 ^ k` for the Moser exponent sequence. -/
theorem moserExponentSeq_le (n k : ℕ) :
    moserExponentSeq n k ≤ (1 + (n : ℝ) / 2) * (2 : ℝ) ^ k := by
  rw [moserExponentSeq_eq]
  exact sub_le_self _ (by positivity)

/-- The Moser exponent sequence is strictly increasing in `k`. -/
theorem moserExponentSeq_strictMono (n : ℕ) : StrictMono (moserExponentSeq n) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    rw [moserExponentSeq_succ]
    have hge : 1 ≤ moserExponentSeq n k := moserExponentSeq_ge_one n k
    have hn : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
    linarith

/-- Auxiliary natural-number inequality `k + 2 ≤ 2 ^ (k + 1)` preventing clamping subtraction. -/
private lemma add_two_le_two_pow_succ (k : ℕ) : k + 2 ≤ 2 ^ (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [pow_succ, mul_two]
    have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
    omega

/-- Auxiliary exponent recurrence `(k + 1) + 2 * (2^(k+1) - k - 2) = 2^(k+2) - (k + 1) - 2`. -/
private lemma moser_exp_nat_recurrence (k : ℕ) :
    k + 1 + 2 * (2 ^ (k + 1) - k - 2) = 2 ^ (k + 2) - (k + 1) - 2 := by
  have hk := add_two_le_two_pow_succ k
  have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ, mul_comm]
  omega

/-- **Scaled geometric-exponential Moser recursion (exact exponent).**
If `0 ≤ A`, `0 ≤ c`, `∀ k, 0 ≤ M k`, and `M (k + 1) ≤ A * c ^ (k + 1) * (M k) ^ 2` for all `k`,
then `M k ≤ A ^ (2 ^ k - 1) * c ^ (2 ^ (k + 1) - k - 2) * (M 0) ^ (2 ^ k)` for all `k`. -/
theorem moser_geometric_recursion_scaled {A c : ℝ} {M : ℕ → ℝ} (hA : 0 ≤ A) (hc : 0 ≤ c)
    (hM : ∀ k, 0 ≤ M k) (hstep : ∀ k, M (k + 1) ≤ A * c ^ (k + 1) * (M k) ^ 2) (k : ℕ) :
    M k ≤ A ^ (2 ^ k - 1) * c ^ (2 ^ (k + 1) - k - 2) * (M 0) ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsq : (M k) ^ 2 ≤
        (A ^ (2 ^ k - 1) * c ^ (2 ^ (k + 1) - k - 2) * (M 0) ^ (2 ^ k)) ^ 2 :=
      pow_le_pow_left₀ (hM k) ih 2
    have hmul := (hstep k).trans
      (mul_le_mul_of_nonneg_left hsq (mul_nonneg hA (pow_nonneg hc (k + 1))))
    have hA_exp : 2 * (2 ^ k - 1) + 1 = 2 ^ (k + 1) - 1 := by
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
      omega
    have hpow_M : ((M 0) ^ (2 ^ k)) ^ 2 = (M 0) ^ (2 ^ (k + 1)) := by rw [← pow_mul, pow_succ]
    have hpow_c : c ^ (k + 1) * (c ^ (2 ^ (k + 1) - k - 2)) ^ 2 =
        c ^ (2 ^ (k + 2) - (k + 1) - 2) := by
      rw [← pow_mul, ← pow_add, mul_comm (2 ^ (k + 1) - k - 2) 2, moser_exp_nat_recurrence]
    have hpow_A : A * (A ^ (2 ^ k - 1)) ^ 2 = A ^ (2 ^ (k + 1) - 1) := by
      rw [← pow_mul, mul_comm (2 ^ k - 1) 2, ← pow_succ', hA_exp]
    calc
      M (k + 1)
        ≤ A * c ^ (k + 1) *
            (A ^ (2 ^ k - 1) * c ^ (2 ^ (k + 1) - k - 2) * (M 0) ^ (2 ^ k)) ^ 2 := hmul
      _ = (A * (A ^ (2 ^ k - 1)) ^ 2) *
            (c ^ (k + 1) * (c ^ (2 ^ (k + 1) - k - 2)) ^ 2) *
            ((M 0) ^ (2 ^ k)) ^ 2 := by ring
      _ = A ^ (2 ^ (k + 1) - 1) * c ^ (2 ^ (k + 2) - (k + 1) - 2) * (M 0) ^ (2 ^ (k + 1)) := by
            rw [hpow_A, hpow_c, hpow_M]

/-- **Exact geometric-exponential Moser recursion.**
If `0 ≤ c`, `∀ k, 0 ≤ M k`, and `M (k + 1) ≤ c ^ (k + 1) * (M k) ^ 2` for all `k`, then
`M k ≤ c ^ (2 ^ (k + 1) - k - 2) * (M 0) ^ (2 ^ k)` for all `k`. -/
theorem moser_geometric_recursion_exact {c : ℝ} {M : ℕ → ℝ} (hc : 0 ≤ c)
    (hM : ∀ k, 0 ≤ M k) (hstep : ∀ k, M (k + 1) ≤ c ^ (k + 1) * (M k) ^ 2) (k : ℕ) :
    M k ≤ c ^ (2 ^ (k + 1) - k - 2) * (M 0) ^ (2 ^ k) := by
  have h := moser_geometric_recursion_scaled zero_le_one hc hM
    (fun j ↦ by simpa only [one_mul] using hstep j) k
  simpa only [one_pow, one_mul] using h

/-- **Asymptotic geometric-exponential Moser recursion and `2^k`-th root bound.**
If `1 ≤ c`, `∀ k, 0 ≤ M k`, and `M (k + 1) ≤ c ^ (k + 1) * (M k) ^ 2` for all `k`, then for
every `k : ℕ`, `M k ≤ c ^ (2 ^ (k + 1)) * (M 0) ^ (2 ^ k)` and
`(M k) ^ (1 / (2 : ℝ) ^ k) ≤ c ^ 2 * M 0`. -/
theorem moser_geometric_recursion {c : ℝ} {M : ℕ → ℝ} (hc : 1 ≤ c)
    (hM : ∀ k, 0 ≤ M k) (hstep : ∀ k, M (k + 1) ≤ c ^ (k + 1) * (M k) ^ 2) (k : ℕ) :
    M k ≤ c ^ (2 ^ (k + 1)) * (M 0) ^ (2 ^ k) ∧
      (M k) ^ (1 / (2 : ℝ) ^ k) ≤ c ^ 2 * M 0 := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hexact := moser_geometric_recursion_exact hc0 hM hstep k
  have hpow_le : c ^ (2 ^ (k + 1) - k - 2) ≤ c ^ (2 ^ (k + 1)) :=
    pow_le_pow_right₀ hc ((Nat.sub_le _ _).trans (Nat.sub_le _ _))
  have hupper : M k ≤ c ^ (2 ^ (k + 1)) * (M 0) ^ (2 ^ k) :=
    hexact.trans (mul_le_mul_of_nonneg_right hpow_le (pow_nonneg (hM 0) _))
  refine ⟨hupper, ?_⟩
  have hexp_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hrpow := rpow_le_rpow (hM k) hupper (div_nonneg zero_le_one hexp_pos.le)
  rw [mul_rpow (pow_nonneg hc0 _) (pow_nonneg (hM 0) _),
    ← rpow_natCast c (2 ^ (k + 1)), ← rpow_mul hc0,
    ← rpow_natCast (M 0) (2 ^ k), ← rpow_mul (hM 0)] at hrpow
  have hc_exp : ((2 ^ (k + 1) : ℕ) : ℝ) * (1 / (2 : ℝ) ^ k) = 2 := by
    push_cast; rw [pow_succ]; field_simp [hexp_pos.ne']
  have hM_exp : ((2 ^ k : ℕ) : ℝ) * (1 / (2 : ℝ) ^ k) = 1 := by
    push_cast; field_simp [hexp_pos.ne']
  rw [hc_exp, hM_exp, rpow_two, rpow_one] at hrpow
  exact hrpow

/-! ### 5. Non-vacuity and sharpness witnesses -/

/-- **Positive witness for `ODE.le_inv_mul_sub_add_sqrt_div_of_riccati_le`.**
The exact Riccati solution `y(t) = (t + 1)⁻¹` on `[0, 1)` satisfies `y' + 1 * y² ≤ 0` and obeys
the universal bound `y(t) ≤ 1 / (1 * (t - 0)) + √(0 / 1)` on `(0, 1)`. -/
theorem exists_riccati_damping_witness :
    ∃ (y y' : ℝ → ℝ), ContinuousOn y (Ico 0 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt y (y' t) t) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, y' t + 1 * (y t) ^ 2 ≤ 0) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, y t ≤ 1 / (1 * (t - 0)) + √(0 / 1)) ∧
      0 < y (1 / 2) := by
  let y : ℝ → ℝ := fun t ↦ (t + 1)⁻¹
  let y' : ℝ → ℝ := fun t ↦ -((t + 1) ^ 2)⁻¹
  have hcont : ContinuousOn y (Ico 0 1) :=
    ((continuous_id.add continuous_const).continuousOn).inv₀ fun t ht ↦ by
      change t + 1 ≠ 0; linarith [ht.1]
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt y (y' t) t := fun t ht ↦ by
    have hd := ((hasDerivAt_id' t).add_const (1 : ℝ)).inv (by linarith [ht.1])
    refine hd.congr_deriv ?_
    change -(1 : ℝ) / (t + 1) ^ 2 = -((t + 1) ^ 2)⁻¹
    ring
  have hineq : ∀ t ∈ Ioo (0 : ℝ) 1, y' t + 1 * (y t) ^ 2 ≤ 0 := fun t _ ↦ by
    dsimp only [y, y']
    rw [one_mul, inv_pow, neg_add_cancel]
  exact ⟨y, y', hcont, hderiv, hineq,
    le_inv_mul_sub_add_sqrt_div_of_riccati_le zero_lt_one le_rfl hcont hderiv hineq,
    by norm_num [y]⟩

/-- **Sharpness counterexample for `ODE.le_inv_mul_sub_add_sqrt_div_of_riccati_le` at `p = 0`.**
When the quadratic damping vanishes (`p = 0`, `q = 0`), constant functions `y(t) = C` solve
`y' + 0 * y² ≤ 0` on `(0, 1)` with arbitrarily large value at `t = 1 / 2`, so no
initial-data-independent upper bound holds without `0 < p`. -/
theorem exists_riccati_zero_damping_sharpness (B : ℝ) :
    ∃ (y y' : ℝ → ℝ), ContinuousOn y (Ico 0 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt y (y' t) t) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, y' t + 0 * (y t) ^ 2 ≤ 0) ∧
      B < y (1 / 2) := by
  refine ⟨fun _ ↦ B + 1, fun _ ↦ 0, continuousOn_const, fun t _ ↦ hasDerivAt_const t (B + 1),
    fun _ _ ↦ by norm_num, by linarith⟩

/-- **Positive witness for `ODE.moser_power_damping_le`.**
In dimension `n = 2` with `τ = c₁ = B = γ_prev = M_prev = 1`, the constant trajectory `y(t) = 1`
satisfies the Moser differential inequality on `(0, 1)` and obeys the power-law bound
`1 ≤ c * t ^ (-3)`. -/
theorem exists_moser_power_damping_witness :
    ∃ (y y' : ℝ → ℝ), ContinuousOn y (Ico 0 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt y (y' t) t) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1,
        y' t ≤ -(1 : ℝ) * (y t) ^ (((2 : ℕ) + 2 : ℝ) / (2 : ℕ)) *
          t ^ (4 * (1 : ℝ) / (2 : ℕ)) * (1 : ℝ) ^ (-(4 : ℝ) / (2 : ℕ)) +
          (1 : ℝ) * (1 : ℝ) ^ 2 * t ^ (-2 * (1 : ℝ))) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1,
        let γ : ℝ := 2 * (1 : ℝ) + ((2 : ℕ) : ℝ) / 2
        let c : ℝ := max ((2 * γ / 1) ^ (((2 : ℕ) : ℝ) / 2) * (1 : ℝ) ^ 2)
          (max ((1 : ℝ) * (1 : ℝ) ^ 2 / γ) 1)
        y t ≤ c * t ^ (-γ)) ∧
      y (1 / 2) = 1 := by
  have hineq : ∀ t ∈ Ioo (0 : ℝ) 1,
      (0 : ℝ) ≤ -(1 : ℝ) * (1 : ℝ) ^ (((2 : ℕ) + 2 : ℝ) / (2 : ℕ)) *
        t ^ (4 * (1 : ℝ) / (2 : ℕ)) * (1 : ℝ) ^ (-(4 : ℝ) / (2 : ℕ)) +
        (1 : ℝ) * (1 : ℝ) ^ 2 * t ^ (-2 * (1 : ℝ)) := by
    intro t ht
    have hpow_le : t ^ (2 : ℝ) ≤ t ^ (-2 : ℝ) :=
      rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (by norm_num)
    rw [one_rpow, one_rpow, show (4 * (1 : ℝ)) / ((2 : ℕ) : ℝ) = 2 by norm_num,
      show (-2 * (1 : ℝ)) = (-2 : ℝ) by norm_num]
    linarith
  refine ⟨fun _ ↦ 1, fun _ ↦ 0, continuousOn_const, fun t _ ↦ hasDerivAt_const t (1 : ℝ),
    hineq, ?_, rfl⟩
  exact moser_power_damping_le (n := 2) (τ := 1) (c₁ := 1) (B := 1) (γ_prev := 1) (M_prev := 1)
    (by decide) le_rfl zero_lt_one zero_le_one zero_lt_one zero_lt_one
    continuousOn_const (fun t _ ↦ hasDerivAt_const t (1 : ℝ)) fun t ht _ ↦ hineq t ht

/-- **Exact equality witness for `ODE.moser_geometric_recursion_exact` at `c = 2`.**
The sequence `M k = 2 ^ (2 ^ (k + 1) - k - 2)` satisfies `M (k + 1) = 2 ^ (k + 1) * (M k) ^ 2`
with `M 0 = 1`, attaining equality at every step `k : ℕ`. -/
theorem exists_moser_geometric_recursion_eq_witness :
    ∃ M : ℕ → ℝ, (∀ k, 0 ≤ M k) ∧
      (∀ k, M (k + 1) = (2 : ℝ) ^ (k + 1) * (M k) ^ 2) ∧
      (∀ k, M k = (2 : ℝ) ^ (2 ^ (k + 1) - k - 2) * (M 0) ^ (2 ^ k)) ∧
      M 2 = 16 := by
  let M : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (2 ^ (k + 1) - k - 2)
  have hM0 : M 0 = 1 := by norm_num [M]
  refine ⟨M, fun k ↦ by positivity, fun k ↦ ?_, fun k ↦ by simp [M, hM0], by norm_num [M]⟩
  dsimp only [M]
  rw [← pow_mul, ← pow_add, mul_comm (2 ^ (k + 1) - k - 2) 2, moser_exp_nat_recurrence]

end ODE

end
