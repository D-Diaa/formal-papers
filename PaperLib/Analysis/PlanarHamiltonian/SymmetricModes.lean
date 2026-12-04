/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PlanarHamiltonian.SymmetricTimeMap

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Turning-Point Inversion, Velocity-Parametrized Periods, and Integer Mode Classifications

Companion module to `PaperLib.Analysis.PlanarHamiltonian.SymmetricTimeMap` establishing:
1. Smooth turning-point inversion `s ↦ signChangingTurningPoint μ ε q s` across all four
   potential-well geometries (`Ioi 0 → Ioi 0`, `Ioi 0 → Ioi x_*`, and `Ioo 0 γ → Ioo 0 c`).
2. Full `StrictMonoOn`/`StrictAntiOn`, `ContinuousOn`, endpoint limits, and exact range theorems
   for the velocity-parametrized period map `ODE.signChangingPeriodByVelocity` across all six
   sign-changing regimes of `x' = y`, `y' = -μ x + ε x |x|^{q - 1}`.
3. Exact `∃!` integer-mode `2π / k` equivalence theorems for both `ODE.signChangingTimeMap` and
   `ODE.signChangingPeriodByVelocity`, including the `k = 1` bifurcation threshold `1 < μ` in the
   focusing regimes (`ε = 1`).

## Main declarations

- **Turning-point inversions**: `ODE.turningPoint_neg_one_nonneg`,
  `ODE.turningPoint_neg_one_of_one_lt_neg`, `ODE.turningPoint_pos_one_of_one_lt`,
  `ODE.turningPoint_neg_one_of_lt_one_neg`, `ODE.turningPoint_pos_one_of_lt_one`.
- **Regime 1 (`ε = -1, 1 < q, 0 ≤ μ`)**:
  `ODE.existsUnique_signChangingTimeMap_neg_one_eq_two_pi_div_of_one_lt_pos`,
  `ODE.existsUnique_signChangingTimeMap_zero_neg_one_eq_two_pi_div_of_one_lt`,
  `ODE.strictAntiOn_signChangingPeriodByVelocity_neg_one_of_one_lt_nonneg`,
  `ODE.continuousOn_signChangingPeriodByVelocity_neg_one_of_one_lt_nonneg`,
  `ODE.image_signChangingPeriodByVelocity_neg_one_of_one_lt_pos`,
  `ODE.image_signChangingPeriodByVelocity_zero_neg_one_of_one_lt`,
  `ODE.existsUnique_signChangingPeriodByVelocity_neg_one_eq_two_pi_div_of_one_lt_pos`,
  `ODE.existsUnique_signChangingPeriodByVelocity_zero_neg_one_eq_two_pi_div_of_one_lt`.
- **Regime 2 (`ε = -1, 1 < q, μ < 0`)**:
  `ODE.existsUnique_signChangingTimeMap_neg_one_eq_two_pi_div_of_one_lt_neg`,
  `ODE.strictAntiOn_signChangingPeriodByVelocity_neg_one_of_one_lt_neg`,
  `ODE.continuousOn_signChangingPeriodByVelocity_neg_one_of_one_lt_neg`,
  `ODE.image_signChangingPeriodByVelocity_neg_one_of_one_lt_neg`,
  `ODE.existsUnique_signChangingPeriodByVelocity_neg_one_eq_two_pi_div_of_one_lt_neg`.
- **Regime 3 (`ε = 1, 1 < q, 0 < μ`)**:
  `ODE.existsUnique_signChangingTimeMap_pos_one_eq_two_pi_div_of_one_lt`,
  `ODE.strictMonoOn_signChangingPeriodByVelocity_pos_one_of_one_lt`,
  `ODE.continuousOn_signChangingPeriodByVelocity_pos_one_of_one_lt`,
  `ODE.image_signChangingPeriodByVelocity_pos_one_of_one_lt`,
  `ODE.existsUnique_signChangingPeriodByVelocity_pos_one_eq_two_pi_div_of_one_lt`,
  `ODE.existsUnique_signChangingPeriodByVelocity_pos_one_eq_two_pi_of_one_lt`.
- **Regime 4 (`ε = -1, 0 < q < 1, 0 ≤ μ`)**:
  `ODE.existsUnique_signChangingTimeMap_neg_one_eq_two_pi_div_of_lt_one_pos`,
  `ODE.existsUnique_signChangingTimeMap_zero_neg_one_eq_two_pi_div_of_lt_one`,
  `ODE.strictMonoOn_signChangingPeriodByVelocity_neg_one_of_lt_one_nonneg`,
  `ODE.continuousOn_signChangingPeriodByVelocity_neg_one_of_lt_one_nonneg`,
  `ODE.image_signChangingPeriodByVelocity_neg_one_of_lt_one_pos`,
  `ODE.image_signChangingPeriodByVelocity_zero_neg_one_of_lt_one`,
  `ODE.existsUnique_signChangingPeriodByVelocity_neg_one_eq_two_pi_div_of_lt_one_pos`,
  `ODE.existsUnique_signChangingPeriodByVelocity_zero_neg_one_eq_two_pi_div_of_lt_one`.
- **Regime 5 (`ε = -1, 0 < q < 1, μ < 0`)**:
  `ODE.existsUnique_signChangingTimeMap_neg_one_eq_two_pi_div_of_lt_one_neg`,
  `ODE.strictMonoOn_signChangingPeriodByVelocity_neg_one_of_lt_one_neg`,
  `ODE.continuousOn_signChangingPeriodByVelocity_neg_one_of_lt_one_neg`,
  `ODE.image_signChangingPeriodByVelocity_neg_one_of_lt_one_neg`,
  `ODE.existsUnique_signChangingPeriodByVelocity_neg_one_eq_two_pi_div_of_lt_one_neg`.
- **Regime 6 (`ε = 1, 0 < q < 1, 0 < μ`)**:
  `ODE.existsUnique_signChangingTimeMap_pos_one_eq_two_pi_div_of_lt_one`,
  `ODE.exists_nat_mode_pos_one_of_lt_one_iff`,
  `ODE.strictAntiOn_signChangingPeriodByVelocity_pos_one_of_lt_one`,
  `ODE.continuousOn_signChangingPeriodByVelocity_pos_one_of_lt_one`,
  `ODE.image_signChangingPeriodByVelocity_pos_one_of_lt_one`,
  `ODE.existsUnique_signChangingPeriodByVelocity_pos_one_eq_two_pi_div_of_lt_one`,
  `ODE.exists_mode_signChangingPeriodByVelocity_pos_one_of_lt_one_iff`.
-/

@[expose] public section

namespace ODE

open Filter Set Topology

/-! ### 1. Turning-Point Engines, Potential Helpers, and Mode Arithmetic -/

private lemma existsUnique_mem_eq_iff {f : ℝ → ℝ} {S : Set ℝ} {y : ℝ} (hinj : InjOn f S) :
    (∃! x : ℝ, x ∈ S ∧ f x = y) ↔ y ∈ f '' S :=
  ⟨fun ⟨x, ⟨hx, hfx⟩, _⟩ ↦ ⟨x, hx, hfx⟩,
    fun ⟨x, hx, hfx⟩ ↦ ⟨x, ⟨hx, hfx⟩, fun _ ⟨hx', hfx'⟩ ↦ hinj hx' hx (hfx'.trans hfx.symm)⟩⟩

private lemma existsUnique_gt_eq_iff {f : ℝ → ℝ} {a y : ℝ} (hinj : InjOn f (Ioi a)) :
    (∃! x : ℝ, a < x ∧ f x = y) ↔ y ∈ f '' Ioi a :=
  existsUnique_mem_eq_iff (S := Ioi a) hinj

private lemma two_pi_div_mem_Ioo_iff {μ : ℝ} (hμ : 0 < μ) {k : ℕ} (hk : 1 ≤ k) :
    2 * Real.pi / (k : ℝ) ∈ Ioo 0 (2 * Real.pi / Real.sqrt μ) ↔ Real.sqrt μ < (k : ℝ) := by
  have hkp : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsq : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  refine ⟨fun h ↦ by have := (div_lt_div_iff₀ hkp hsq).mp h.2; nlinarith [Real.pi_pos],
    fun h ↦ ⟨div_pos (by positivity) hkp,
      (div_lt_div_iff₀ hkp hsq).mpr (by nlinarith [Real.pi_pos])⟩⟩

private lemma two_pi_div_gt_iff {μ : ℝ} (hμ : 0 < μ) {k : ℕ} (hk : 1 ≤ k) :
    2 * Real.pi / Real.sqrt μ < 2 * Real.pi / (k : ℝ) ↔ (k : ℝ) < Real.sqrt μ := by
  rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr hμ) (Nat.cast_pos.mpr hk)]
  exact ⟨fun h ↦ by nlinarith [Real.pi_pos], fun h ↦ by nlinarith [Real.pi_pos]⟩

private lemma two_pi_div_lt_homoclinic_iff {μ q : ℝ} (hμ : 0 < μ) (hq1 : q < 1) {k : ℕ}
    (hk : 1 ≤ k) :
    2 * Real.pi / (k : ℝ) < 4 * Real.pi / ((1 - q) * Real.sqrt μ) ↔
      (1 - q) / 2 * Real.sqrt μ < (k : ℝ) := by
  rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hk) (mul_pos (sub_pos.mpr hq1) (Real.sqrt_pos.mpr hμ))]
  exact ⟨fun h ↦ by nlinarith [Real.pi_pos], fun h ↦ by nlinarith [Real.pi_pos]⟩

private lemma rpow_sub_one_lt_of_lt' {q X₁ X₂ : ℝ} (hX₁ : 0 < X₁) (hlt : X₁ < X₂) :
    (1 < q → X₁ ^ (q - 1) < X₂ ^ (q - 1)) ∧ (q < 1 → X₂ ^ (q - 1) < X₁ ^ (q - 1)) := by
  refine ⟨fun hq ↦ Real.rpow_lt_rpow hX₁.le hlt (by linarith), fun hq ↦ ?_⟩
  rw [show q - 1 = -(1 - q) by ring, Real.rpow_neg (hX₁.trans hlt).le, Real.rpow_neg hX₁.le]
  exact inv_strictAnti₀ (Real.rpow_pos_of_pos hX₁ _) (Real.rpow_lt_rpow hX₁.le hlt (by linarith))

private lemma continuousOn_of_strictMonoOn_image_open {g : ℝ → ℝ} {S T : Set ℝ}
    (hT : IsOpen T) (hm : StrictMonoOn g S) (himg : g '' S = T) : ContinuousOn g S := by
  intro s₀ hs₀
  have hmem : g s₀ ∈ T := himg ▸ ⟨s₀, hs₀, rfl⟩
  rw [ContinuousWithinAt, tendsto_order]
  refine ⟨fun b hb ↦ ?_, fun d hd ↦ ?_⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hT (g s₀) hmem
    have hy₁lt : max b (g s₀ - ε / 2) < g s₀ := max_lt hb (by linarith)
    have hy₁T : max b (g s₀ - ε / 2) ∈ T := hball <| Metric.mem_ball.mpr <| by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right b (g s₀ - ε / 2)], by linarith⟩
    obtain ⟨s₁, hs₁, hgs₁⟩ := himg.symm ▸ hy₁T
    have hs₁_lt : s₁ < s₀ := (hm.lt_iff_lt hs₁ hs₀).mp (hgs₁.symm ▸ hy₁lt)
    exact eventually_nhdsWithin_iff.mpr <| (eventually_gt_nhds hs₁_lt).mono fun s hs hsS ↦
      (le_max_left _ _).trans_lt (hgs₁ ▸ hm hs₁ hsS hs)
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hT (g s₀) hmem
    have hy₂gt : g s₀ < min d (g s₀ + ε / 2) := lt_min hd (by linarith)
    have hy₂T : min d (g s₀ + ε / 2) ∈ T := hball <| Metric.mem_ball.mpr <| by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith [min_le_right d (g s₀ + ε / 2)]⟩
    obtain ⟨s₂, hs₂, hgs₂⟩ := himg.symm ▸ hy₂T
    have hs₂_gt : s₀ < s₂ := (hm.lt_iff_lt hs₀ hs₂).mp (hgs₂.symm ▸ hy₂gt)
    exact eventually_nhdsWithin_iff.mpr <| (eventually_lt_nhds hs₂_gt).mono fun s hs hsS ↦
      (hgs₂ ▸ hm hsS hs₂ hs).trans_le (min_le_left _ _)

private lemma turningPoint_Ioi_engine {μ ε q a : ℝ} (ha : 0 ≤ a)
    (hcont : ContinuousOn (planarPotentialU μ ε q) (Ici a))
    (hmono : StrictMonoOn (planarPotentialU μ ε q) (Ici a))
    (hUa : planarPotentialU μ ε q a = 0)
    (hle0 : ∀ x ∈ Ico 0 a, planarPotentialU μ ε q x ≤ 0)
    (htop : Tendsto (planarPotentialU μ ε q) atTop atTop) :
    (∀ s : ℝ, 0 < s → IsSignChangingTurningPoint μ ε q (signChangingTurningPoint μ ε q s) s ∧
        a < signChangingTurningPoint μ ε q s) ∧
      (∀ X : ℝ, a < X →
        signChangingTurningPoint μ ε q (Real.sqrt (planarPotentialU μ ε q X)) = X) ∧
      StrictMonoOn (signChangingTurningPoint μ ε q) (Ioi 0) ∧
      ContinuousOn (signChangingTurningPoint μ ε q) (Ioi 0) ∧
      signChangingTurningPoint μ ε q '' Ioi 0 = Ioi a ∧
      Tendsto (signChangingTurningPoint μ ε q) (𝓝[>] 0) (𝓝[>] a) ∧
      Tendsto (signChangingTurningPoint μ ε q) atTop atTop := by
  have hU_pos : ∀ {X : ℝ}, a < X → 0 < planarPotentialU μ ε q X :=
    fun hX ↦ hUa ▸ hmono le_rfl hX.le hX
  have hchar : ∀ {X s : ℝ}, a < X → planarPotentialU μ ε q X = s ^ 2 →
      IsSignChangingTurningPoint μ ε q X s := fun hX hUX ↦
    ⟨ha.trans_lt hX, hUX, fun x hx ↦ (lt_or_ge x a).elim
      (fun hxa ↦ (hle0 x ⟨hx.1, hxa⟩).trans_lt (hUX ▸ hU_pos hX))
      (fun hax ↦ hUX ▸ hmono hax hX.le hx.2)⟩
  have hinv : ∀ {X : ℝ}, a < X →
      signChangingTurningPoint μ ε q (Real.sqrt (planarPotentialU μ ε q X)) = X := fun hX ↦
    (hchar hX (Real.sq_sqrt (hU_pos hX).le).symm).eq_signChangingTurningPoint
  have hex : ∀ s : ℝ, 0 < s →
      IsSignChangingTurningPoint μ ε q (signChangingTurningPoint μ ε q s) s ∧
        a < signChangingTurningPoint μ ε q s := fun s hs ↦ by
    obtain ⟨B, hUB, hBa⟩ :=
      ((htop.eventually (eventually_ge_atTop (s ^ 2))).and (eventually_gt_atTop a)).exists
    obtain ⟨X, hXmem, hUX⟩ := intermediate_value_Icc hBa.le
      (hcont.mono Icc_subset_Ici_self) ⟨by rw [hUa]; positivity, hUB⟩
    have hXa : a < X := lt_of_le_of_ne hXmem.1 fun heq ↦ by
      rw [← heq, hUa] at hUX; linarith [sq_pos_of_pos hs]
    have his := hchar hXa hUX
    exact ⟨his.eq_signChangingTurningPoint.symm ▸ his,
      his.eq_signChangingTurningPoint.symm ▸ hXa⟩
  have hsm : StrictMonoOn (signChangingTurningPoint μ ε q) (Ioi 0) := fun s₁ hs₁ s₂ hs₂ hlt ↦ by
    obtain ⟨h1, ha1⟩ := hex s₁ hs₁; obtain ⟨h2, ha2⟩ := hex s₂ hs₂
    by_contra hge
    have hUle := hmono.monotoneOn ha2.le ha1.le (not_lt.mp hge)
    nlinarith [mem_Ioi.mp hs₁, mem_Ioi.mp hs₂, h1.2.1, h2.2.1]
  have himg : signChangingTurningPoint μ ε q '' Ioi 0 = Ioi a := by
    ext X; exact ⟨fun ⟨s, hs, h⟩ ↦ h ▸ (hex s hs).2,
      fun hX ↦ ⟨Real.sqrt (planarPotentialU μ ε q X), Real.sqrt_pos.mpr (hU_pos hX), hinv hX⟩⟩
  have hlim0 : Tendsto (signChangingTurningPoint μ ε q) (𝓝[>] 0) (𝓝[>] a) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ (hex s hs).2)
    rw [tendsto_order]
    refine ⟨fun b hb ↦ Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦
        hb.trans (hex s hs).2,
      fun c hc' ↦ eventually_nhdsWithin_iff.mpr <|
        (eventually_lt_nhds (Real.sqrt_pos.mpr (hU_pos hc'))).mono fun s hs hspos ↦
          hinv hc' ▸ hsm hspos (Real.sqrt_pos.mpr (hU_pos hc')) hs⟩
  have hlimTop : Tendsto (signChangingTurningPoint μ ε q) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b
    have hBa : a < max (a + 1) b := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    refine ⟨Real.sqrt (planarPotentialU μ ε q (max (a + 1) b)), fun s hs ↦ ?_⟩
    have hsB : 0 < Real.sqrt (planarPotentialU μ ε q (max (a + 1) b)) :=
      Real.sqrt_pos.mpr (hU_pos hBa)
    exact (le_max_right _ _).trans (hinv hBa ▸ hsm.monotoneOn hsB (hsB.trans_le hs) hs)
  exact ⟨hex, fun _ hX ↦ hinv hX, hsm,
    continuousOn_of_strictMonoOn_image_open isOpen_Ioi hsm himg, himg, hlim0, hlimTop⟩

private lemma turningPoint_Ioo_engine {μ ε q c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ)
    (hcont : ContinuousOn (planarPotentialU μ ε q) (Icc 0 c))
    (hmono : StrictMonoOn (planarPotentialU μ ε q) (Icc 0 c))
    (hU0 : planarPotentialU μ ε q 0 = 0) (hUc : planarPotentialU μ ε q c = γ ^ 2) :
    (∀ s ∈ Ioo (0 : ℝ) γ, IsSignChangingTurningPoint μ ε q (signChangingTurningPoint μ ε q s) s ∧
        signChangingTurningPoint μ ε q s ∈ Ioo 0 c) ∧
      (∀ X ∈ Ioo (0 : ℝ) c,
        signChangingTurningPoint μ ε q (Real.sqrt (planarPotentialU μ ε q X)) = X) ∧
      StrictMonoOn (signChangingTurningPoint μ ε q) (Ioo 0 γ) ∧
      ContinuousOn (signChangingTurningPoint μ ε q) (Ioo 0 γ) ∧
      signChangingTurningPoint μ ε q '' Ioo 0 γ = Ioo 0 c ∧
      Tendsto (signChangingTurningPoint μ ε q) (𝓝[>] 0) (𝓝[>] 0) ∧
      Tendsto (signChangingTurningPoint μ ε q) (𝓝[<] γ) (𝓝[<] c) := by
  have hU_pos : ∀ {X : ℝ}, X ∈ Ioo 0 c → 0 < planarPotentialU μ ε q X :=
    fun hX ↦ hU0 ▸ hmono ⟨le_rfl, hc.le⟩ ⟨hX.1.le, hX.2.le⟩ hX.1
  have hU_lt : ∀ {X : ℝ}, X ∈ Ioo 0 c → planarPotentialU μ ε q X < γ ^ 2 :=
    fun hX ↦ hUc ▸ hmono ⟨hX.1.le, hX.2.le⟩ ⟨hc.le, le_rfl⟩ hX.2
  have hchar : ∀ {X s : ℝ}, X ∈ Ioo 0 c → planarPotentialU μ ε q X = s ^ 2 →
      IsSignChangingTurningPoint μ ε q X s := fun hX hUX ↦ ⟨hX.1, hUX, fun x hx ↦
    hUX ▸ hmono ⟨hx.1, hx.2.le.trans hX.2.le⟩ ⟨hX.1.le, hX.2.le⟩ hx.2⟩
  have hinv : ∀ {X : ℝ}, X ∈ Ioo 0 c →
      signChangingTurningPoint μ ε q (Real.sqrt (planarPotentialU μ ε q X)) = X := fun hX ↦
    (hchar hX (Real.sq_sqrt (hU_pos hX).le).symm).eq_signChangingTurningPoint
  have hex : ∀ s ∈ Ioo (0 : ℝ) γ,
      IsSignChangingTurningPoint μ ε q (signChangingTurningPoint μ ε q s) s ∧
        signChangingTurningPoint μ ε q s ∈ Ioo 0 c := fun s hs ↦ by
    have hs2 : s ^ 2 ∈ Icc (planarPotentialU μ ε q 0) (planarPotentialU μ ε q c) := by
      rw [hU0, hUc]; exact ⟨sq_nonneg s, by nlinarith [hs.1, hs.2]⟩
    obtain ⟨X, hXmem, hUX⟩ := intermediate_value_Icc hc.le hcont hs2
    have hX0 : 0 < X := lt_of_le_of_ne hXmem.1 fun heq ↦ by
      rw [← heq, hU0] at hUX; linarith [sq_pos_of_pos hs.1]
    have hXc : X < c := lt_of_le_of_ne hXmem.2 fun heq ↦ by
      rw [heq, hUc] at hUX; nlinarith [hs.1, hs.2]
    have his := hchar ⟨hX0, hXc⟩ hUX
    exact ⟨his.eq_signChangingTurningPoint.symm ▸ his,
      his.eq_signChangingTurningPoint.symm ▸ ⟨hX0, hXc⟩⟩
  have hsm : StrictMonoOn (signChangingTurningPoint μ ε q) (Ioo 0 γ) := fun s₁ hs₁ s₂ hs₂ hlt ↦ by
    obtain ⟨h1, hm1⟩ := hex s₁ hs₁; obtain ⟨h2, hm2⟩ := hex s₂ hs₂
    by_contra hge
    have hUle := hmono.monotoneOn ⟨hm2.1.le, hm2.2.le⟩ ⟨hm1.1.le, hm1.2.le⟩ (not_lt.mp hge)
    nlinarith [hs₁.1, hs₂.1, h1.2.1, h2.2.1]
  have hsqrt_mem : ∀ {X : ℝ}, X ∈ Ioo 0 c → Real.sqrt (planarPotentialU μ ε q X) ∈ Ioo 0 γ :=
    fun hX ↦ ⟨Real.sqrt_pos.mpr (hU_pos hX), (Real.sqrt_lt' hγ).mpr (hU_lt hX)⟩
  have himg : signChangingTurningPoint μ ε q '' Ioo 0 γ = Ioo 0 c := by
    ext X; exact ⟨fun ⟨s, hs, h⟩ ↦ h ▸ (hex s hs).2,
      fun hX ↦ ⟨Real.sqrt (planarPotentialU μ ε q X), hsqrt_mem hX, hinv hX⟩⟩
  have hlim0 : Tendsto (signChangingTurningPoint μ ε q) (𝓝[>] 0) (𝓝[>] 0) := by
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 γ :=
      eventually_nhdsWithin_iff.mpr <| (eventually_lt_nhds hγ).mono fun _ h1 h2 ↦ ⟨h2, h1⟩
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (hev.mono fun s hs ↦ (hex s hs).2.1)
    rw [tendsto_order]
    refine ⟨fun b hb ↦ hev.mono fun s hs ↦ hb.trans (hex s hs).2.1, fun d hd ↦ ?_⟩
    have hX₂ : min (c / 2) d ∈ Ioo 0 c :=
      ⟨lt_min (half_pos hc) hd, (min_le_left _ _).trans_lt (half_lt_self hc)⟩
    filter_upwards [hev, eventually_nhdsWithin_iff.mpr
      ((eventually_lt_nhds (hsqrt_mem hX₂).1).mono fun _ h _ ↦ h)] with s hs hlt
    exact (hinv hX₂ ▸ hsm hs (hsqrt_mem hX₂) hlt).trans_le (min_le_right _ _)
  have hlimγ : Tendsto (signChangingTurningPoint μ ε q) (𝓝[<] γ) (𝓝[<] c) := by
    have hev : ∀ᶠ s in 𝓝[<] γ, s ∈ Ioo 0 γ :=
      eventually_nhdsWithin_iff.mpr <| (eventually_gt_nhds hγ).mono fun _ h1 h2 ↦ ⟨h1, h2⟩
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (hev.mono fun s hs ↦ (hex s hs).2.2)
    rw [tendsto_order]
    refine ⟨fun b hb ↦ ?_, fun d hd ↦ hev.mono fun s hs ↦ (hex s hs).2.2.trans hd⟩
    have hX₁ : max (c / 2) b ∈ Ioo 0 c :=
      ⟨lt_of_lt_of_le (half_pos hc) (le_max_left _ _), max_lt (half_lt_self hc) hb⟩
    filter_upwards [hev, eventually_nhdsWithin_iff.mpr
      ((eventually_gt_nhds (hsqrt_mem hX₁).2).mono fun _ h _ ↦ h)] with s hs hgt
    exact (le_max_right _ _).trans_lt (hinv hX₁ ▸ hsm (hsqrt_mem hX₁) hs hgt)
  exact ⟨hex, fun _ hX ↦ hinv hX, hsm,
    continuousOn_of_strictMonoOn_image_open isOpen_Ioo hsm himg, himg, hlim0, hlimγ⟩

private lemma planarPotentialU_factor_pos {μ ε q x : ℝ} (hx : 0 < x) :
    planarPotentialU μ ε q x = x ^ 2 * (μ - 2 * ε / (q + 1) * x ^ (q - 1)) := by
  have hpow : x ^ (q + 1) = x ^ 2 * x ^ (q - 1) := by
    calc x ^ (q + 1) = x ^ ((2 : ℝ) + (q - 1)) := by ring_nf
      _ = x ^ (2 : ℝ) * x ^ (q - 1) := Real.rpow_add hx 2 (q - 1)
      _ = x ^ 2 * x ^ (q - 1) := by rw [Real.rpow_two]
  rw [planarPotentialU_apply, abs_of_pos hx, hpow]; ring

private lemma deriv_planarPotentialU_eq {μ ε q x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    deriv (planarPotentialU μ ε q) x = 2 * x * (μ - ε * x ^ (q - 1)) := by
  rw [(hasDerivAt_planarPotentialU μ ε hq x).deriv, planarForceQ_apply, signedPow_apply,
    abs_of_pos hx]; ring

private lemma planarCriticalPoint_lt_zeroIntercept {μ q : ℝ} (hμ : μ ≠ 0) (hq0 : -1 < q)
    (hq1 : q ≠ 1) : planarCriticalPoint μ q < planarZeroIntercept μ q := by
  have ha : 0 < |μ| := abs_pos.mpr hμ
  rw [planarCriticalPoint_apply, planarZeroIntercept_apply]
  rcases lt_or_gt_of_ne hq1 with hlt | hgt
  · have hq1p : 0 < q + 1 := by linarith
    have hbase : 0 < (q + 1) * |μ| / 2 := by positivity
    have hlt' : (q + 1) * |μ| / 2 < |μ| := by nlinarith
    have hexp : 1 / (q - 1) = -(1 / (1 - q)) := by
      field_simp [sub_ne_zero.mpr hlt.ne, sub_ne_zero.mpr hlt.ne']; ring
    rw [hexp, Real.rpow_neg ha.le, Real.rpow_neg hbase.le]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos hbase _)
      (Real.rpow_lt_rpow hbase.le hlt' (div_pos one_pos (sub_pos.mpr hlt)))
  · exact Real.rpow_lt_rpow ha.le (by nlinarith) (div_pos one_pos (sub_pos.mpr hgt))

private lemma periodByVelocity_eq_comp (μ ε q : ℝ) :
    signChangingPeriodByVelocity μ ε q =
      signChangingTimeMap μ ε q ∘ signChangingTurningPoint μ ε q := rfl

private lemma image_periodByVelocity_eq {μ ε q : ℝ} {S T : Set ℝ}
    (himg : signChangingTurningPoint μ ε q '' S = T) :
    signChangingPeriodByVelocity μ ε q '' S = signChangingTimeMap μ ε q '' T := by
  rw [periodByVelocity_eq_comp, image_comp, himg]

/-! ### 2. Turning-Point Inversion Theorems (All Four Well Geometries) -/

/-- Shared turning-point inversion for Regimes 1 & 4 (`ε = -1, 0 ≤ μ, 0 < q`):
`signChangingTurningPoint μ (-1) q` is a strictly increasing homeomorphism `Ioi 0 → Ioi 0`. -/
theorem turningPoint_neg_one_nonneg {μ q : ℝ} (hμ : 0 ≤ μ) (hq : 0 < q) :
    (∀ s : ℝ, 0 < s → IsSignChangingTurningPoint μ (-1) q (signChangingTurningPoint μ (-1) q s) s ∧
        0 < signChangingTurningPoint μ (-1) q s) ∧
      (∀ X : ℝ, 0 < X →
        signChangingTurningPoint μ (-1) q (Real.sqrt (planarPotentialU μ (-1) q X)) = X) ∧
      StrictMonoOn (signChangingTurningPoint μ (-1) q) (Ioi 0) ∧
      ContinuousOn (signChangingTurningPoint μ (-1) q) (Ioi 0) ∧
      signChangingTurningPoint μ (-1) q '' Ioi 0 = Ioi 0 ∧
      Tendsto (signChangingTurningPoint μ (-1) q) (𝓝[>] 0) (𝓝[>] 0) ∧
      Tendsto (signChangingTurningPoint μ (-1) q) atTop atTop := by
  refine turningPoint_Ioi_engine le_rfl
    (continuous_planarPotentialU_of_neg_one_lt μ (-1) (by linarith)).continuousOn
    (strictMonoOn_of_deriv_pos (convex_Ici 0)
      (continuous_planarPotentialU_of_neg_one_lt μ (-1) (by linarith)).continuousOn fun x hx ↦ by
        rw [interior_Ici] at hx; rw [deriv_planarPotentialU_eq hq hx]
        exact mul_pos (by linarith [mem_Ioi.mp hx])
          (by linarith [Real.rpow_pos_of_pos (mem_Ioi.mp hx) (q - 1)]))
    (planarPotentialU_zero (by linarith)) (fun _ hx ↦ (not_lt.mpr hx.1 hx.2).elim) ?_
  refine tendsto_atTop_mono' atTop (f₁ := fun x : ℝ ↦ 2 / (q + 1) * x ^ (q + 1)) ?_
    ((tendsto_rpow_atTop (by linarith : 0 < q + 1)).const_mul_atTop
      (div_pos (by norm_num) (by linarith)))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [planarPotentialU_apply, abs_of_nonneg hx,
    show (2 : ℝ) * -1 / (q + 1) = -(2 / (q + 1)) by ring]
  linarith [mul_nonneg hμ (sq_nonneg x)]

/-- Turning-point inversion for Regime 2 (`ε = -1, 1 < q, μ < 0`):
`signChangingTurningPoint μ (-1) q` maps `Ioi 0` homeomorphically onto `Ioi x_*`. -/
theorem turningPoint_neg_one_of_one_lt_neg {μ q : ℝ} (hμ : μ < 0) (hq : 1 < q) :
    (∀ s : ℝ, 0 < s → IsSignChangingTurningPoint μ (-1) q (signChangingTurningPoint μ (-1) q s) s ∧
        planarZeroIntercept μ q < signChangingTurningPoint μ (-1) q s) ∧
      (∀ X : ℝ, planarZeroIntercept μ q < X →
        signChangingTurningPoint μ (-1) q (Real.sqrt (planarPotentialU μ (-1) q X)) = X) ∧
      StrictMonoOn (signChangingTurningPoint μ (-1) q) (Ioi 0) ∧
      ContinuousOn (signChangingTurningPoint μ (-1) q) (Ioi 0) ∧
      signChangingTurningPoint μ (-1) q '' Ioi 0 = Ioi (planarZeroIntercept μ q) ∧
      Tendsto (signChangingTurningPoint μ (-1) q) (𝓝[>] 0) (𝓝[>] (planarZeroIntercept μ q)) ∧
      Tendsto (signChangingTurningPoint μ (-1) q) atTop atTop := by
  have hxs := planarZeroIntercept_pos hμ.ne (by linarith : -1 < q)
  have hq1 : 0 < q + 1 := by linarith
  have hU_xs : planarPotentialU μ (-1) q (planarZeroIntercept μ q) = 0 := by
    rw [planarPotentialU_factor_pos hxs, planarZeroIntercept_rpow_sub_one μ (by linarith) hq.ne',
      abs_of_neg hμ]
    field_simp [hq1.ne']; ring
  refine turningPoint_Ioi_engine hxs.le
    (continuous_planarPotentialU_of_neg_one_lt μ (-1) (by linarith)).continuousOn ?_ hU_xs ?_ ?_
  · refine strictMonoOn_of_deriv_pos (convex_Ici _)
      (continuous_planarPotentialU_of_neg_one_lt μ (-1) (by linarith)).continuousOn fun x hx ↦ ?_
    rw [interior_Ici] at hx
    have hc_lt := planarCriticalPoint_lt_zeroIntercept hμ.ne (by linarith : -1 < q) hq.ne'
    have hlt := Real.rpow_lt_rpow (planarCriticalPoint_pos hμ.ne).le (hc_lt.trans hx)
      (by linarith : 0 < q - 1)
    rw [planarCriticalPoint_rpow_sub_one μ hq.ne', abs_of_neg hμ] at hlt
    rw [deriv_planarPotentialU_eq (by linarith) (hxs.trans hx)]
    exact mul_pos (by linarith [hxs.trans hx]) (by linarith)
  · intro x hx
    rcases hx.1.eq_or_lt with rfl | hxpos
    · rw [planarPotentialU_zero (by linarith)]
    · rw [planarPotentialU_factor_pos hxpos]
      have hlt := Real.rpow_lt_rpow hxpos.le hx.2 (by linarith : 0 < q - 1)
      rw [planarZeroIntercept_rpow_sub_one μ (by linarith) hq.ne', abs_of_neg hμ] at hlt
      have hmul := mul_lt_mul_of_pos_left hlt (div_pos (show (0 : ℝ) < 2 by norm_num) hq1)
      have heq : 2 / (q + 1) * ((q + 1) * -μ / 2) = -μ := by field_simp [hq1.ne']
      have hneg : μ - 2 * (-1) / (q + 1) * x ^ (q - 1) ≤ 0 := by
        rw [show (2 : ℝ) * -1 / (q + 1) = -(2 / (q + 1)) by ring]; linarith
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) hneg
  · have hlin : Tendsto (fun x : ℝ ↦ μ + 2 / (q + 1) * x ^ (q - 1)) atTop atTop :=
      tendsto_atTop_add_const_left _ μ <|
        (tendsto_rpow_atTop (by linarith)).const_mul_atTop (div_pos (by norm_num) hq1)
    refine tendsto_atTop_mono' atTop (f₁ := fun x : ℝ ↦ x ^ 2) ?_
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    filter_upwards [eventually_gt_atTop (0 : ℝ), hlin.eventually (eventually_ge_atTop (1 : ℝ))]
      with x hx hge
    rw [planarPotentialU_factor_pos hx, show (2 : ℝ) * -1 / (q + 1) = -(2 / (q + 1)) by ring]
    nlinarith [sq_nonneg x]

/-- Turning-point inversion for Regime 3 (`ε = 1, 1 < q, 0 < μ`):
`signChangingTurningPoint μ 1 q` maps `Ioo 0 γ` homeomorphically onto `Ioo 0 c`. -/
theorem turningPoint_pos_one_of_one_lt {μ q : ℝ} (hμ : 0 < μ) (hq : 1 < q) :
    (∀ s ∈ Ioo (0 : ℝ) (planarThresholdGamma μ 1 q),
        IsSignChangingTurningPoint μ 1 q (signChangingTurningPoint μ 1 q s) s ∧
        signChangingTurningPoint μ 1 q s ∈ Ioo 0 (planarCriticalPoint μ q)) ∧
      (∀ X ∈ Ioo (0 : ℝ) (planarCriticalPoint μ q),
        signChangingTurningPoint μ 1 q (Real.sqrt (planarPotentialU μ 1 q X)) = X) ∧
      StrictMonoOn (signChangingTurningPoint μ 1 q) (Ioo 0 (planarThresholdGamma μ 1 q)) ∧
      ContinuousOn (signChangingTurningPoint μ 1 q) (Ioo 0 (planarThresholdGamma μ 1 q)) ∧
      signChangingTurningPoint μ 1 q '' Ioo 0 (planarThresholdGamma μ 1 q) =
        Ioo 0 (planarCriticalPoint μ q) ∧
      Tendsto (signChangingTurningPoint μ 1 q) (𝓝[>] 0) (𝓝[>] 0) ∧
      Tendsto (signChangingTurningPoint μ 1 q) (𝓝[<] (planarThresholdGamma μ 1 q))
        (𝓝[<] (planarCriticalPoint μ q)) := by
  refine turningPoint_Ioo_engine (planarCriticalPoint_pos hμ.ne')
    (planarThresholdGamma_pos_one_pos hμ hq)
    (continuous_planarPotentialU_of_neg_one_lt μ 1 (by linarith)).continuousOn ?_
    (planarPotentialU_zero (by linarith)) ?_
  · refine strictMonoOn_of_deriv_pos (convex_Icc 0 _)
      (continuous_planarPotentialU_of_neg_one_lt μ 1 (by linarith)).continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hlt := Real.rpow_lt_rpow hx.1.le hx.2 (by linarith : 0 < q - 1)
    rw [planarCriticalPoint_rpow_sub_one μ hq.ne', abs_of_pos hμ] at hlt
    rw [deriv_planarPotentialU_eq (by linarith) hx.1]
    exact mul_pos (by linarith [hx.1]) (by linarith)
  · rw [planarPotentialU_pos_one_planarCriticalPoint hμ hq.ne' (by linarith),
      sq_planarThresholdGamma_pos_one hμ hq]

/-- Turning-point inversion for Regime 5 (`ε = -1, 0 < q < 1, μ < 0`):
`signChangingTurningPoint μ (-1) q` maps `Ioo 0 γ` homeomorphically onto `Ioo 0 c`. -/
theorem turningPoint_neg_one_of_lt_one_neg {μ q : ℝ} (hμ : μ < 0) (hq0 : 0 < q) (hq1 : q < 1) :
    (∀ s ∈ Ioo (0 : ℝ) (planarThresholdGamma μ (-1) q),
        IsSignChangingTurningPoint μ (-1) q (signChangingTurningPoint μ (-1) q s) s ∧
        signChangingTurningPoint μ (-1) q s ∈ Ioo 0 (planarCriticalPoint μ q)) ∧
      (∀ X ∈ Ioo (0 : ℝ) (planarCriticalPoint μ q),
        signChangingTurningPoint μ (-1) q (Real.sqrt (planarPotentialU μ (-1) q X)) = X) ∧
      StrictMonoOn (signChangingTurningPoint μ (-1) q) (Ioo 0 (planarThresholdGamma μ (-1) q)) ∧
      ContinuousOn (signChangingTurningPoint μ (-1) q) (Ioo 0 (planarThresholdGamma μ (-1) q)) ∧
      signChangingTurningPoint μ (-1) q '' Ioo 0 (planarThresholdGamma μ (-1) q) =
        Ioo 0 (planarCriticalPoint μ q) ∧
      Tendsto (signChangingTurningPoint μ (-1) q) (𝓝[>] 0) (𝓝[>] 0) ∧
      Tendsto (signChangingTurningPoint μ (-1) q) (𝓝[<] (planarThresholdGamma μ (-1) q))
        (𝓝[<] (planarCriticalPoint μ q)) := by
  refine turningPoint_Ioo_engine (planarCriticalPoint_pos hμ.ne)
    (planarThresholdGamma_neg_one_pos_of_lt_one hμ (by linarith) hq1)
    (continuous_planarPotentialU_of_neg_one_lt μ (-1) (by linarith)).continuousOn ?_
    (planarPotentialU_zero (by linarith)) ?_
  · refine strictMonoOn_of_deriv_pos (convex_Icc 0 _)
      (continuous_planarPotentialU_of_neg_one_lt μ (-1) (by linarith)).continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hlt := (rpow_sub_one_lt_of_lt' hx.1 hx.2).2 hq1
    rw [planarCriticalPoint_rpow_sub_one μ hq1.ne, abs_of_neg hμ] at hlt
    rw [deriv_planarPotentialU_eq hq0 hx.1]
    exact mul_pos (by linarith [hx.1]) (by linarith)
  · rw [planarPotentialU_neg_one_planarCriticalPoint hμ hq1.ne (by linarith),
      sq_planarThresholdGamma_neg_one_of_lt_one hμ (by linarith) hq1]; ring

/-- Turning-point inversion for Regime 6 (`ε = 1, 0 < q < 1, 0 < μ`):
`signChangingTurningPoint μ 1 q` maps `Ioi 0` homeomorphically onto `Ioi x_*`. -/
theorem turningPoint_pos_one_of_lt_one {μ q : ℝ} (hμ : 0 < μ) (hq0 : 0 < q) (hq1 : q < 1) :
    (∀ s : ℝ, 0 < s → IsSignChangingTurningPoint μ 1 q (signChangingTurningPoint μ 1 q s) s ∧
        planarZeroIntercept μ q < signChangingTurningPoint μ 1 q s) ∧
      (∀ X : ℝ, planarZeroIntercept μ q < X →
        signChangingTurningPoint μ 1 q (Real.sqrt (planarPotentialU μ 1 q X)) = X) ∧
      StrictMonoOn (signChangingTurningPoint μ 1 q) (Ioi 0) ∧
      ContinuousOn (signChangingTurningPoint μ 1 q) (Ioi 0) ∧
      signChangingTurningPoint μ 1 q '' Ioi 0 = Ioi (planarZeroIntercept μ q) ∧
      Tendsto (signChangingTurningPoint μ 1 q) (𝓝[>] 0) (𝓝[>] (planarZeroIntercept μ q)) ∧
      Tendsto (signChangingTurningPoint μ 1 q) atTop atTop := by
  have hxs := planarZeroIntercept_pos hμ.ne' (by linarith : -1 < q)
  have hq1p : 0 < q + 1 := by linarith
  have hU_xs : planarPotentialU μ 1 q (planarZeroIntercept μ q) = 0 := by
    rw [planarPotentialU_factor_pos hxs, planarZeroIntercept_rpow_sub_one μ (by linarith) hq1.ne,
      abs_of_pos hμ]
    field_simp [hq1p.ne']; ring
  refine turningPoint_Ioi_engine hxs.le
    (continuous_planarPotentialU_of_neg_one_lt μ 1 (by linarith)).continuousOn ?_ hU_xs ?_ ?_
  · refine strictMonoOn_of_deriv_pos (convex_Ici _)
      (continuous_planarPotentialU_of_neg_one_lt μ 1 (by linarith)).continuousOn fun x hx ↦ ?_
    rw [interior_Ici] at hx
    have hc_lt := planarCriticalPoint_lt_zeroIntercept hμ.ne' (by linarith : -1 < q) hq1.ne
    have hlt := (rpow_sub_one_lt_of_lt' (planarCriticalPoint_pos hμ.ne') (hc_lt.trans hx)).2 hq1
    rw [planarCriticalPoint_rpow_sub_one μ hq1.ne, abs_of_pos hμ] at hlt
    rw [deriv_planarPotentialU_eq hq0 (hxs.trans hx)]
    exact mul_pos (by linarith [hxs.trans hx]) (by linarith)
  · intro x hx
    rcases hx.1.eq_or_lt with rfl | hxpos
    · rw [planarPotentialU_zero (by linarith)]
    · rw [planarPotentialU_factor_pos hxpos]
      have hlt := (rpow_sub_one_lt_of_lt' hxpos hx.2).2 hq1
      rw [planarZeroIntercept_rpow_sub_one μ (by linarith) hq1.ne, abs_of_pos hμ] at hlt
      have hmul := mul_lt_mul_of_pos_left hlt (div_pos (show (0 : ℝ) < 2 by norm_num) hq1p)
      have heq : 2 / (q + 1) * ((q + 1) * μ / 2) = μ := by field_simp [hq1p.ne']
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) (by linarith)
  · have hpow : Tendsto (fun x : ℝ ↦ x ^ (q - 1)) atTop (𝓝 0) := by
      refine (tendsto_inv_atTop_zero.comp
        (tendsto_rpow_atTop (by linarith : 0 < -(q - 1)))).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      simp only [Function.comp_apply, ← Real.rpow_neg hx.le, neg_neg]
    have hterm : Tendsto (fun x : ℝ ↦ 2 / (q + 1) * x ^ (q - 1)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 2 / (q + 1))).mul hpow
    refine tendsto_atTop_mono' atTop (f₁ := fun x : ℝ ↦ (μ / 2) * x ^ 2) ?_
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (half_pos hμ))
    filter_upwards [eventually_gt_atTop (0 : ℝ), hterm.eventually (gt_mem_nhds (half_pos hμ))]
      with x hx hlt
    rw [planarPotentialU_factor_pos hx]; nlinarith [sq_nonneg x]

/-! ### 3. Regime 1 (`ε = -1`, `1 < q`, `0 ≤ μ`): Velocity Period & Mode-`k` Theorems -/

/-- Regime 1 (`ε = -1, 1 < q, 0 < μ`): unique turning point with `T(X) = 2π / k` iff `√μ < k`. -/
theorem existsUnique_signChangingTimeMap_neg_one_eq_two_pi_div_of_one_lt_pos {μ q : ℝ}
    (hμ : 0 < μ) (hq : 1 < q) {k : ℕ} (hk : 1 ≤ k) :
    (∃! X : ℝ, 0 < X ∧ signChangingTimeMap μ (-1) q X = 2 * Real.pi / k) ↔
      Real.sqrt μ < (k : ℝ) := by
  rw [existsUnique_gt_eq_iff
    (strictAntiOn_signChangingTimeMap_neg_one_of_one_lt_nonneg hμ.le hq).injOn,
    image_signChangingTimeMap_neg_one_of_one_lt_pos hμ hq, two_pi_div_mem_Ioo_iff hμ hk]

/-- Regime 1 (`ε = -1, 1 < q, μ = 0`): unique turning point with `T(X) = 2π / k` for every
`k ≥ 1`. -/
theorem existsUnique_signChangingTimeMap_zero_neg_one_eq_two_pi_div_of_one_lt {q : ℝ} (hq : 1 < q)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃! X : ℝ, 0 < X ∧ signChangingTimeMap 0 (-1) q X = 2 * Real.pi / k := by
  rw [existsUnique_gt_eq_iff
    (strictAntiOn_signChangingTimeMap_neg_one_of_one_lt_nonneg le_rfl hq).injOn,
    image_signChangingTimeMap_zero_neg_one_of_one_lt hq]
  exact div_pos (by positivity) (Nat.cast_pos.mpr hk)

/-- Regime 1 (`ε = -1, 1 < q, 0 ≤ μ`): `signChangingPeriodByVelocity` is strictly decreasing on
`Ioi 0`. -/
theorem strictAntiOn_signChangingPeriodByVelocity_neg_one_of_one_lt_nonneg {μ q : ℝ} (hμ : 0 ≤ μ)
    (hq : 1 < q) : StrictAntiOn (signChangingPeriodByVelocity μ (-1) q) (Ioi 0) :=
  fun _ hs₁ _ hs₂ hlt ↦ strictAntiOn_signChangingTimeMap_neg_one_of_one_lt_nonneg hμ hq
    ((turningPoint_neg_one_nonneg hμ (by linarith)).1 _ hs₁).2
    ((turningPoint_neg_one_nonneg hμ (by linarith)).1 _ hs₂).2
    ((turningPoint_neg_one_nonneg hμ (by linarith)).2.2.1 hs₁ hs₂ hlt)

/-- Regime 1 (`ε = -1, 1 < q, 0 ≤ μ`): `signChangingPeriodByVelocity` is continuous on `Ioi 0`. -/
theorem continuousOn_signChangingPeriodByVelocity_neg_one_of_one_lt_nonneg {μ q : ℝ} (hμ : 0 ≤ μ)
    (hq : 1 < q) : ContinuousOn (signChangingPeriodByVelocity μ (-1) q) (Ioi 0) :=
  (continuousOn_signChangingTimeMap_neg_one_of_one_lt_nonneg hμ hq).comp
    (turningPoint_neg_one_nonneg hμ (by linarith)).2.2.2.1
    fun _ hs ↦ ((turningPoint_neg_one_nonneg hμ (by linarith)).1 _ hs).2

/-- Regime 1 (`ε = -1, 1 < q, 0 < μ`): `P(s) → 2π / √μ` as `s → 0⁺`. -/
theorem tendsto_signChangingPeriodByVelocity_neg_one_nhdsGT_zero_of_one_lt_pos {μ q : ℝ}
    (hμ : 0 < μ) (hq : 1 < q) :
    Tendsto (signChangingPeriodByVelocity μ (-1) q) (𝓝[>] 0)
      (𝓝 (2 * Real.pi / Real.sqrt μ)) :=
  (tendsto_signChangingTimeMap_neg_one_nhdsGT_zero_of_one_lt_pos hμ hq).comp
    (turningPoint_neg_one_nonneg hμ.le (by linarith)).2.2.2.2.2.1

/-- Regime 1 (`ε = -1, 1 < q, μ = 0`): `P(s) → +∞` as `s → 0⁺`. -/
theorem tendsto_signChangingPeriodByVelocity_zero_neg_one_nhdsGT_zero_of_one_lt {q : ℝ}
    (hq : 1 < q) : Tendsto (signChangingPeriodByVelocity 0 (-1) q) (𝓝[>] 0) atTop :=
  (tendsto_signChangingTimeMap_zero_neg_one_nhdsGT_zero_of_one_lt hq).comp
    (turningPoint_neg_one_nonneg le_rfl (by linarith)).2.2.2.2.2.1

/-- Regime 1 (`ε = -1, 1 < q, 0 ≤ μ`): `P(s) → 0` as `s → +∞`. -/
theorem tendsto_signChangingPeriodByVelocity_neg_one_atTop_of_one_lt_nonneg {μ q : ℝ} (hμ : 0 ≤ μ)
    (hq : 1 < q) : Tendsto (signChangingPeriodByVelocity μ (-1) q) atTop (𝓝 0) :=
  (tendsto_signChangingTimeMap_neg_one_atTop_of_one_lt hq).comp
    (turningPoint_neg_one_nonneg hμ (by linarith)).2.2.2.2.2.2

/-- Regime 1 (`ε = -1, 1 < q, 0 < μ`): exact image `Ioo 0 (2π / √μ)`. -/
theorem image_signChangingPeriodByVelocity_neg_one_of_one_lt_pos {μ q : ℝ} (hμ : 0 < μ)
    (hq : 1 < q) :
    signChangingPeriodByVelocity μ (-1) q '' Ioi 0 = Ioo 0 (2 * Real.pi / Real.sqrt μ) := by
  rw [image_periodByVelocity_eq (turningPoint_neg_one_nonneg hμ.le (by linarith)).2.2.2.2.1,
    image_signChangingTimeMap_neg_one_of_one_lt_pos hμ hq]

/-- Regime 1 (`ε = -1, 1 < q, μ = 0`): exact image `Ioi 0`. -/
theorem image_signChangingPeriodByVelocity_zero_neg_one_of_one_lt {q : ℝ} (hq : 1 < q) :
    signChangingPeriodByVelocity 0 (-1) q '' Ioi 0 = Ioi 0 := by
  rw [image_periodByVelocity_eq (turningPoint_neg_one_nonneg le_rfl (by linarith)).2.2.2.2.1,
    image_signChangingTimeMap_zero_neg_one_of_one_lt hq]

/-- Regime 1 (`ε = -1, 1 < q, 0 < μ`): unique initial velocity `s > 0` with `P(s) = 2π / k` iff
`√μ < k`. -/
theorem existsUnique_signChangingPeriodByVelocity_neg_one_eq_two_pi_div_of_one_lt_pos {μ q : ℝ}
    (hμ : 0 < μ) (hq : 1 < q) {k : ℕ} (hk : 1 ≤ k) :
    (∃! s : ℝ, 0 < s ∧ signChangingPeriodByVelocity μ (-1) q s = 2 * Real.pi / k) ↔
      Real.sqrt μ < (k : ℝ) := by
  rw [existsUnique_gt_eq_iff
    (strictAntiOn_signChangingPeriodByVelocity_neg_one_of_one_lt_nonneg hμ.le hq).injOn,
    image_signChangingPeriodByVelocity_neg_one_of_one_lt_pos hμ hq, two_pi_div_mem_Ioo_iff hμ hk]

/-- Regime 1 (`ε = -1, 1 < q, μ = 0`): unique initial velocity `s > 0` with `P(s) = 2π / k` for
every `k ≥ 1`. -/
theorem existsUnique_signChangingPeriodByVelocity_zero_neg_one_eq_two_pi_div_of_one_lt {q : ℝ}
    (hq : 1 < q) {k : ℕ} (hk : 1 ≤ k) :
    ∃! s : ℝ, 0 < s ∧ signChangingPeriodByVelocity 0 (-1) q s = 2 * Real.pi / k := by
  rw [existsUnique_gt_eq_iff
    (strictAntiOn_signChangingPeriodByVelocity_neg_one_of_one_lt_nonneg le_rfl hq).injOn,
    image_signChangingPeriodByVelocity_zero_neg_one_of_one_lt hq]
  exact div_pos (by positivity) (Nat.cast_pos.mpr hk)

/-! ### 4. Regime 2 (`ε = -1`, `1 < q`, `μ < 0`): Velocity Period & Mode-`k` Theorems -/

/-- Regime 2 (`ε = -1, 1 < q, μ < 0`): unique turning point `X > x_*` with `T(X) = 2π / k` for
every `k ≥ 1`. -/
theorem existsUnique_signChangingTimeMap_neg_one_eq_two_pi_div_of_one_lt_neg {μ q : ℝ} (hμ : μ < 0)
    (hq : 1 < q) {k : ℕ} (hk : 1 ≤ k) :
    ∃! X : ℝ, planarZeroIntercept μ q < X ∧
      signChangingTimeMap μ (-1) q X = 2 * Real.pi / k := by
  rw [existsUnique_gt_eq_iff
    (strictAntiOn_signChangingTimeMap_neg_one_of_one_lt_neg hμ hq).injOn,
    image_signChangingTimeMap_neg_one_of_one_lt_neg hμ hq]
  exact div_pos (by positivity) (Nat.cast_pos.mpr hk)

/-- Regime 2 (`ε = -1, 1 < q, μ < 0`): `signChangingPeriodByVelocity` is strictly decreasing on
`Ioi 0`. -/
theorem strictAntiOn_signChangingPeriodByVelocity_neg_one_of_one_lt_neg {μ q : ℝ} (hμ : μ < 0)
    (hq : 1 < q) : StrictAntiOn (signChangingPeriodByVelocity μ (-1) q) (Ioi 0) :=
  fun _ hs₁ _ hs₂ hlt ↦ strictAntiOn_signChangingTimeMap_neg_one_of_one_lt_neg hμ hq
    ((turningPoint_neg_one_of_one_lt_neg hμ hq).1 _ hs₁).2
    ((turningPoint_neg_one_of_one_lt_neg hμ hq).1 _ hs₂).2
    ((turningPoint_neg_one_of_one_lt_neg hμ hq).2.2.1 hs₁ hs₂ hlt)

/-- Regime 2 (`ε = -1, 1 < q, μ < 0`): `signChangingPeriodByVelocity` is continuous on `Ioi 0`. -/
theorem continuousOn_signChangingPeriodByVelocity_neg_one_of_one_lt_neg {μ q : ℝ} (hμ : μ < 0)
    (hq : 1 < q) : ContinuousOn (signChangingPeriodByVelocity μ (-1) q) (Ioi 0) :=
  (continuousOn_signChangingTimeMap_neg_one_of_one_lt_neg hμ hq).comp
    (turningPoint_neg_one_of_one_lt_neg hμ hq).2.2.2.1
    fun _ hs ↦ ((turningPoint_neg_one_of_one_lt_neg hμ hq).1 _ hs).2

/-- Regime 2 (`ε = -1, 1 < q, μ < 0`): `P(s) → +∞` as `s → 0⁺`. -/
theorem tendsto_signChangingPeriodByVelocity_neg_one_nhdsGT_zero_of_one_lt_neg {μ q : ℝ}
    (hμ : μ < 0) (hq : 1 < q) :
    Tendsto (signChangingPeriodByVelocity μ (-1) q) (𝓝[>] 0) atTop :=
  (tendsto_signChangingTimeMap_neg_one_nhdsGT_zeroIntercept_of_one_lt hμ hq).comp
    (turningPoint_neg_one_of_one_lt_neg hμ hq).2.2.2.2.2.1

/-- Regime 2 (`ε = -1, 1 < q, μ < 0`): `P(s) → 0` as `s → +∞`. -/
theorem tendsto_signChangingPeriodByVelocity_neg_one_atTop_of_one_lt_neg {μ q : ℝ} (hμ : μ < 0)
    (hq : 1 < q) : Tendsto (signChangingPeriodByVelocity μ (-1) q) atTop (𝓝 0) :=
  (tendsto_signChangingTimeMap_neg_one_atTop_of_one_lt hq).comp
    (turningPoint_neg_one_of_one_lt_neg hμ hq).2.2.2.2.2.2

/-- Regime 2 (`ε = -1, 1 < q, μ < 0`): exact image `Ioi 0`. -/
theorem image_signChangingPeriodByVelocity_neg_one_of_one_lt_neg {μ q : ℝ} (hμ : μ < 0)
    (hq : 1 < q) : signChangingPeriodByVelocity μ (-1) q '' Ioi 0 = Ioi 0 := by
  rw [image_periodByVelocity_eq (turningPoint_neg_one_of_one_lt_neg hμ hq).2.2.2.2.1,
    image_signChangingTimeMap_neg_one_of_one_lt_neg hμ hq]

/-- Regime 2 (`ε = -1, 1 < q, μ < 0`): unique initial velocity `s > 0` with `P(s) = 2π / k` for
every `k ≥ 1`. -/
theorem existsUnique_signChangingPeriodByVelocity_neg_one_eq_two_pi_div_of_one_lt_neg {μ q : ℝ}
    (hμ : μ < 0) (hq : 1 < q) {k : ℕ} (hk : 1 ≤ k) :
    ∃! s : ℝ, 0 < s ∧ signChangingPeriodByVelocity μ (-1) q s = 2 * Real.pi / k := by
  rw [existsUnique_gt_eq_iff
    (strictAntiOn_signChangingPeriodByVelocity_neg_one_of_one_lt_neg hμ hq).injOn,
    image_signChangingPeriodByVelocity_neg_one_of_one_lt_neg hμ hq]
  exact div_pos (by positivity) (Nat.cast_pos.mpr hk)

/-! ### 5. Regime 3 (`ε = 1`, `1 < q`, `0 < μ`): Velocity Period & Mode-`k` Theorems -/

/-- Regime 3 (`ε = 1, 1 < q, 0 < μ`): unique turning point `X ∈ Ioo 0 c` with `T(X) = 2π / k`
iff `k < √μ`. -/
theorem existsUnique_signChangingTimeMap_pos_one_eq_two_pi_div_of_one_lt {μ q : ℝ} (hμ : 0 < μ)
    (hq : 1 < q) {k : ℕ} (hk : 1 ≤ k) :
    (∃! X : ℝ, X ∈ Ioo 0 (planarCriticalPoint μ q) ∧
        signChangingTimeMap μ 1 q X = 2 * Real.pi / k) ↔ (k : ℝ) < Real.sqrt μ := by
  rw [existsUnique_mem_eq_iff (strictMonoOn_signChangingTimeMap_pos_one_of_one_lt hμ hq).injOn,
    image_signChangingTimeMap_pos_one_of_one_lt hμ hq, mem_Ioi, two_pi_div_gt_iff hμ hk]

/-- Regime 3 (`ε = 1, 1 < q, 0 < μ`): `signChangingPeriodByVelocity` is strictly increasing on
`Ioo 0 γ`. -/
theorem strictMonoOn_signChangingPeriodByVelocity_pos_one_of_one_lt {μ q : ℝ} (hμ : 0 < μ)
    (hq : 1 < q) :
    StrictMonoOn (signChangingPeriodByVelocity μ 1 q) (Ioo 0 (planarThresholdGamma μ 1 q)) :=
  fun _ hs₁ _ hs₂ hlt ↦ strictMonoOn_signChangingTimeMap_pos_one_of_one_lt hμ hq
    ((turningPoint_pos_one_of_one_lt hμ hq).1 _ hs₁).2
    ((turningPoint_pos_one_of_one_lt hμ hq).1 _ hs₂).2
    ((turningPoint_pos_one_of_one_lt hμ hq).2.2.1 hs₁ hs₂ hlt)

/-- Regime 3 (`ε = 1, 1 < q, 0 < μ`): `signChangingPeriodByVelocity` is continuous on `Ioo 0 γ`. -/
theorem continuousOn_signChangingPeriodByVelocity_pos_one_of_one_lt {μ q : ℝ} (hμ : 0 < μ)
    (hq : 1 < q) :
    ContinuousOn (signChangingPeriodByVelocity μ 1 q) (Ioo 0 (planarThresholdGamma μ 1 q)) :=
  (continuousOn_signChangingTimeMap_pos_one_of_one_lt hμ hq).comp
    (turningPoint_pos_one_of_one_lt hμ hq).2.2.2.1
    fun _ hs ↦ ((turningPoint_pos_one_of_one_lt hμ hq).1 _ hs).2

/-- Regime 3 (`ε = 1, 1 < q, 0 < μ`): `P(s) → 2π / √μ` as `s → 0⁺`. -/
theorem tendsto_signChangingPeriodByVelocity_pos_one_nhdsGT_zero_of_one_lt {μ q : ℝ} (hμ : 0 < μ)
    (hq : 1 < q) :
    Tendsto (signChangingPeriodByVelocity μ 1 q) (𝓝[>] 0) (𝓝 (2 * Real.pi / Real.sqrt μ)) :=
  (tendsto_signChangingTimeMap_pos_one_nhdsGT_zero_of_one_lt hμ hq).comp
    (turningPoint_pos_one_of_one_lt hμ hq).2.2.2.2.2.1

/-- Regime 3 (`ε = 1, 1 < q, 0 < μ`): `P(s) → +∞` as `s → γ⁻`. -/
theorem tendsto_signChangingPeriodByVelocity_pos_one_nhdsLT_gamma_of_one_lt {μ q : ℝ} (hμ : 0 < μ)
    (hq : 1 < q) :
    Tendsto (signChangingPeriodByVelocity μ 1 q) (𝓝[<] (planarThresholdGamma μ 1 q)) atTop :=
  (tendsto_signChangingTimeMap_pos_one_nhdsLT_criticalPoint_of_one_lt hμ hq).comp
    (turningPoint_pos_one_of_one_lt hμ hq).2.2.2.2.2.2

/-- Regime 3 (`ε = 1, 1 < q, 0 < μ`): exact image `Ioi (2π / √μ)`. -/
theorem image_signChangingPeriodByVelocity_pos_one_of_one_lt {μ q : ℝ} (hμ : 0 < μ) (hq : 1 < q) :
    signChangingPeriodByVelocity μ 1 q '' Ioo 0 (planarThresholdGamma μ 1 q) =
      Ioi (2 * Real.pi / Real.sqrt μ) := by
  rw [image_periodByVelocity_eq (turningPoint_pos_one_of_one_lt hμ hq).2.2.2.2.1,
    image_signChangingTimeMap_pos_one_of_one_lt hμ hq]

/-- Regime 3 (`ε = 1, 1 < q, 0 < μ`): unique velocity `s ∈ Ioo 0 γ` with `P(s) = 2π / k` iff
`k < √μ`. -/
theorem existsUnique_signChangingPeriodByVelocity_pos_one_eq_two_pi_div_of_one_lt {μ q : ℝ}
    (hμ : 0 < μ) (hq : 1 < q) {k : ℕ} (hk : 1 ≤ k) :
    (∃! s : ℝ, s ∈ Ioo 0 (planarThresholdGamma μ 1 q) ∧
        signChangingPeriodByVelocity μ 1 q s = 2 * Real.pi / k) ↔ (k : ℝ) < Real.sqrt μ := by
  rw [existsUnique_mem_eq_iff
    (strictMonoOn_signChangingPeriodByVelocity_pos_one_of_one_lt hμ hq).injOn,
    image_signChangingPeriodByVelocity_pos_one_of_one_lt hμ hq, mem_Ioi, two_pi_div_gt_iff hμ hk]

/-- Regime 3 (`ε = 1, 1 < q, 0 < μ`), fundamental mode `k = 1`: unique velocity `s ∈ Ioo 0 γ`
with `P(s) = 2π` iff `1 < μ`. -/
theorem existsUnique_signChangingPeriodByVelocity_pos_one_eq_two_pi_of_one_lt {μ q : ℝ}
    (hμ : 0 < μ) (hq : 1 < q) :
    (∃! s : ℝ, s ∈ Ioo 0 (planarThresholdGamma μ 1 q) ∧
        signChangingPeriodByVelocity μ 1 q s = 2 * Real.pi) ↔ 1 < μ := by
  have h1 := existsUnique_signChangingPeriodByVelocity_pos_one_eq_two_pi_div_of_one_lt hμ hq
    (k := 1) le_rfl
  rw [Nat.cast_one, div_one] at h1
  exact h1.trans ⟨fun h ↦ by nlinarith [Real.sq_sqrt hμ.le], fun h ↦ by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one h⟩

/-! ### 6. Regime 4 (`ε = -1`, `0 < q < 1`, `0 ≤ μ`): Velocity Period & Mode-`k` Theorems -/

/-- Regime 4 (`ε = -1, -1 < q < 1, 0 < μ`): unique turning point with `T(X) = 2π / k` iff
`√μ < k`. -/
theorem existsUnique_signChangingTimeMap_neg_one_eq_two_pi_div_of_lt_one_pos {μ q : ℝ} (hμ : 0 < μ)
    (hq0 : -1 < q) (hq1 : q < 1) {k : ℕ} (hk : 1 ≤ k) :
    (∃! X : ℝ, 0 < X ∧ signChangingTimeMap μ (-1) q X = 2 * Real.pi / k) ↔
      Real.sqrt μ < (k : ℝ) := by
  rw [existsUnique_gt_eq_iff
    (strictMonoOn_signChangingTimeMap_neg_one_of_lt_one_nonneg hμ.le hq0 hq1).injOn,
    image_signChangingTimeMap_neg_one_of_lt_one_pos hμ hq0 hq1, two_pi_div_mem_Ioo_iff hμ hk]

/-- Regime 4 (`ε = -1, -1 < q < 1, μ = 0`): unique turning point with `T(X) = 2π / k` for every
`k ≥ 1`. -/
theorem existsUnique_signChangingTimeMap_zero_neg_one_eq_two_pi_div_of_lt_one {q : ℝ}
    (hq0 : -1 < q) (hq1 : q < 1) {k : ℕ} (hk : 1 ≤ k) :
    ∃! X : ℝ, 0 < X ∧ signChangingTimeMap 0 (-1) q X = 2 * Real.pi / k := by
  rw [existsUnique_gt_eq_iff
    (strictMonoOn_signChangingTimeMap_neg_one_of_lt_one_nonneg le_rfl hq0 hq1).injOn,
    image_signChangingTimeMap_zero_neg_one_of_lt_one hq0 hq1]
  exact div_pos (by positivity) (Nat.cast_pos.mpr hk)

/-- Regime 4 (`ε = -1, 0 < q < 1, 0 ≤ μ`): `signChangingPeriodByVelocity` is strictly increasing on
`Ioi 0`. -/
theorem strictMonoOn_signChangingPeriodByVelocity_neg_one_of_lt_one_nonneg {μ q : ℝ} (hμ : 0 ≤ μ)
    (hq0 : 0 < q) (hq1 : q < 1) : StrictMonoOn (signChangingPeriodByVelocity μ (-1) q) (Ioi 0) :=
  fun _ hs₁ _ hs₂ hlt ↦ strictMonoOn_signChangingTimeMap_neg_one_of_lt_one_nonneg hμ
    (by linarith) hq1 ((turningPoint_neg_one_nonneg hμ hq0).1 _ hs₁).2
    ((turningPoint_neg_one_nonneg hμ hq0).1 _ hs₂).2
    ((turningPoint_neg_one_nonneg hμ hq0).2.2.1 hs₁ hs₂ hlt)

/-- Regime 4 (`ε = -1, 0 < q < 1, 0 ≤ μ`): `signChangingPeriodByVelocity` is continuous on
`Ioi 0`. -/
theorem continuousOn_signChangingPeriodByVelocity_neg_one_of_lt_one_nonneg {μ q : ℝ} (hμ : 0 ≤ μ)
    (hq0 : 0 < q) (hq1 : q < 1) : ContinuousOn (signChangingPeriodByVelocity μ (-1) q) (Ioi 0) :=
  (continuousOn_signChangingTimeMap_neg_one_of_lt_one_nonneg hμ (by linarith) hq1).comp
    (turningPoint_neg_one_nonneg hμ hq0).2.2.2.1
    fun _ hs ↦ ((turningPoint_neg_one_nonneg hμ hq0).1 _ hs).2

/-- Regime 4 (`ε = -1, 0 < q < 1, 0 ≤ μ`): `P(s) → 0` as `s → 0⁺`. -/
theorem tendsto_signChangingPeriodByVelocity_neg_one_nhdsGT_zero_of_lt_one_nonneg {μ q : ℝ}
    (hμ : 0 ≤ μ) (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (signChangingPeriodByVelocity μ (-1) q) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_signChangingTimeMap_neg_one_nhdsGT_zero_of_lt_one (by linarith) hq1).comp
    (turningPoint_neg_one_nonneg hμ hq0).2.2.2.2.2.1

/-- Regime 4 (`ε = -1, 0 < q < 1, 0 < μ`): `P(s) → 2π / √μ` as `s → +∞`. -/
theorem tendsto_signChangingPeriodByVelocity_neg_one_atTop_of_lt_one_pos {μ q : ℝ} (hμ : 0 < μ)
    (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (signChangingPeriodByVelocity μ (-1) q) atTop (𝓝 (2 * Real.pi / Real.sqrt μ)) :=
  (tendsto_signChangingTimeMap_neg_one_atTop_of_lt_one_pos hμ (by linarith) hq1).comp
    (turningPoint_neg_one_nonneg hμ.le hq0).2.2.2.2.2.2

/-- Regime 4 (`ε = -1, 0 < q < 1, μ = 0`): `P(s) → +∞` as `s → +∞`. -/
theorem tendsto_signChangingPeriodByVelocity_zero_neg_one_atTop_of_lt_one {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) : Tendsto (signChangingPeriodByVelocity 0 (-1) q) atTop atTop :=
  (tendsto_signChangingTimeMap_zero_neg_one_atTop_of_lt_one (by linarith) hq1).comp
    (turningPoint_neg_one_nonneg le_rfl hq0).2.2.2.2.2.2

/-- Regime 4 (`ε = -1, 0 < q < 1, 0 < μ`): exact image `Ioo 0 (2π / √μ)`. -/
theorem image_signChangingPeriodByVelocity_neg_one_of_lt_one_pos {μ q : ℝ} (hμ : 0 < μ)
    (hq0 : 0 < q) (hq1 : q < 1) :
    signChangingPeriodByVelocity μ (-1) q '' Ioi 0 = Ioo 0 (2 * Real.pi / Real.sqrt μ) := by
  rw [image_periodByVelocity_eq (turningPoint_neg_one_nonneg hμ.le hq0).2.2.2.2.1,
    image_signChangingTimeMap_neg_one_of_lt_one_pos hμ (by linarith) hq1]

/-- Regime 4 (`ε = -1, 0 < q < 1, μ = 0`): exact image `Ioi 0`. -/
theorem image_signChangingPeriodByVelocity_zero_neg_one_of_lt_one {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) : signChangingPeriodByVelocity 0 (-1) q '' Ioi 0 = Ioi 0 := by
  rw [image_periodByVelocity_eq (turningPoint_neg_one_nonneg le_rfl hq0).2.2.2.2.1,
    image_signChangingTimeMap_zero_neg_one_of_lt_one (by linarith) hq1]

/-- Regime 4 (`ε = -1, 0 < q < 1, 0 < μ`): unique initial velocity `s > 0` with `P(s) = 2π / k`
iff `√μ < k`. -/
theorem existsUnique_signChangingPeriodByVelocity_neg_one_eq_two_pi_div_of_lt_one_pos {μ q : ℝ}
    (hμ : 0 < μ) (hq0 : 0 < q) (hq1 : q < 1) {k : ℕ} (hk : 1 ≤ k) :
    (∃! s : ℝ, 0 < s ∧ signChangingPeriodByVelocity μ (-1) q s = 2 * Real.pi / k) ↔
      Real.sqrt μ < (k : ℝ) := by
  rw [existsUnique_gt_eq_iff
    (strictMonoOn_signChangingPeriodByVelocity_neg_one_of_lt_one_nonneg hμ.le hq0 hq1).injOn,
    image_signChangingPeriodByVelocity_neg_one_of_lt_one_pos hμ hq0 hq1,
    two_pi_div_mem_Ioo_iff hμ hk]

/-- Regime 4 (`ε = -1, 0 < q < 1, μ = 0`): unique initial velocity `s > 0` with `P(s) = 2π / k`
for every `k ≥ 1`. -/
theorem existsUnique_signChangingPeriodByVelocity_zero_neg_one_eq_two_pi_div_of_lt_one {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) {k : ℕ} (hk : 1 ≤ k) :
    ∃! s : ℝ, 0 < s ∧ signChangingPeriodByVelocity 0 (-1) q s = 2 * Real.pi / k := by
  rw [existsUnique_gt_eq_iff
    (strictMonoOn_signChangingPeriodByVelocity_neg_one_of_lt_one_nonneg le_rfl hq0 hq1).injOn,
    image_signChangingPeriodByVelocity_zero_neg_one_of_lt_one hq0 hq1]
  exact div_pos (by positivity) (Nat.cast_pos.mpr hk)

/-! ### 7. Regime 5 (`ε = -1`, `0 < q < 1`, `μ < 0`): Velocity Period & Mode-`k` Theorems -/

/-- Regime 5 (`ε = -1, 0 < q < 1, μ < 0`): unique turning point `X ∈ Ioo 0 c` with `T(X) = 2π / k`
for every `k ≥ 1`. -/
theorem existsUnique_signChangingTimeMap_neg_one_eq_two_pi_div_of_lt_one_neg {μ q : ℝ} (hμ : μ < 0)
    (hq0 : 0 < q) (hq1 : q < 1) {k : ℕ} (hk : 1 ≤ k) :
    ∃! X : ℝ, X ∈ Ioo 0 (planarCriticalPoint μ q) ∧
      signChangingTimeMap μ (-1) q X = 2 * Real.pi / k := by
  rw [existsUnique_mem_eq_iff
    (strictMonoOn_signChangingTimeMap_neg_one_of_lt_one_neg hμ (by linarith) hq1).injOn,
    image_signChangingTimeMap_neg_one_of_lt_one_neg hμ hq0 hq1]
  exact div_pos (by positivity) (Nat.cast_pos.mpr hk)

/-- Regime 5 (`ε = -1, 0 < q < 1, μ < 0`): `signChangingPeriodByVelocity` is strictly increasing on
`Ioo 0 γ`. -/
theorem strictMonoOn_signChangingPeriodByVelocity_neg_one_of_lt_one_neg {μ q : ℝ} (hμ : μ < 0)
    (hq0 : 0 < q) (hq1 : q < 1) :
    StrictMonoOn (signChangingPeriodByVelocity μ (-1) q) (Ioo 0 (planarThresholdGamma μ (-1) q)) :=
  fun _ hs₁ _ hs₂ hlt ↦ strictMonoOn_signChangingTimeMap_neg_one_of_lt_one_neg hμ (by linarith) hq1
    ((turningPoint_neg_one_of_lt_one_neg hμ hq0 hq1).1 _ hs₁).2
    ((turningPoint_neg_one_of_lt_one_neg hμ hq0 hq1).1 _ hs₂).2
    ((turningPoint_neg_one_of_lt_one_neg hμ hq0 hq1).2.2.1 hs₁ hs₂ hlt)

/-- Regime 5 (`ε = -1, 0 < q < 1, μ < 0`): `signChangingPeriodByVelocity` is continuous on
`Ioo 0 γ`. -/
theorem continuousOn_signChangingPeriodByVelocity_neg_one_of_lt_one_neg {μ q : ℝ} (hμ : μ < 0)
    (hq0 : 0 < q) (hq1 : q < 1) :
    ContinuousOn (signChangingPeriodByVelocity μ (-1) q) (Ioo 0 (planarThresholdGamma μ (-1) q)) :=
  (continuousOn_signChangingTimeMap_neg_one_of_lt_one_neg hμ (by linarith) hq1).comp
    (turningPoint_neg_one_of_lt_one_neg hμ hq0 hq1).2.2.2.1
    fun _ hs ↦ ((turningPoint_neg_one_of_lt_one_neg hμ hq0 hq1).1 _ hs).2

/-- Regime 5 (`ε = -1, 0 < q < 1, μ < 0`): `P(s) → 0` as `s → 0⁺`. -/
theorem tendsto_signChangingPeriodByVelocity_neg_one_nhdsGT_zero_of_lt_one_neg {μ q : ℝ}
    (hμ : μ < 0) (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (signChangingPeriodByVelocity μ (-1) q) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_signChangingTimeMap_neg_one_nhdsGT_zero_of_lt_one (by linarith) hq1).comp
    (turningPoint_neg_one_of_lt_one_neg hμ hq0 hq1).2.2.2.2.2.1

/-- Regime 5 (`ε = -1, 0 < q < 1, μ < 0`): `P(s) → +∞` as `s → γ⁻`. -/
theorem tendsto_signChangingPeriodByVelocity_neg_one_nhdsLT_gamma_of_lt_one_neg {μ q : ℝ}
    (hμ : μ < 0) (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (signChangingPeriodByVelocity μ (-1) q) (𝓝[<] (planarThresholdGamma μ (-1) q)) atTop :=
  (tendsto_signChangingTimeMap_neg_one_nhdsLT_criticalPoint_of_lt_one hμ hq0 hq1).comp
    (turningPoint_neg_one_of_lt_one_neg hμ hq0 hq1).2.2.2.2.2.2

/-- Regime 5 (`ε = -1, 0 < q < 1, μ < 0`): exact image `Ioi 0`. -/
theorem image_signChangingPeriodByVelocity_neg_one_of_lt_one_neg {μ q : ℝ} (hμ : μ < 0)
    (hq0 : 0 < q) (hq1 : q < 1) :
    signChangingPeriodByVelocity μ (-1) q '' Ioo 0 (planarThresholdGamma μ (-1) q) = Ioi 0 := by
  rw [image_periodByVelocity_eq (turningPoint_neg_one_of_lt_one_neg hμ hq0 hq1).2.2.2.2.1,
    image_signChangingTimeMap_neg_one_of_lt_one_neg hμ hq0 hq1]

/-- Regime 5 (`ε = -1, 0 < q < 1, μ < 0`): unique velocity `s ∈ Ioo 0 γ` with `P(s) = 2π / k` for
every `k ≥ 1`. -/
theorem existsUnique_signChangingPeriodByVelocity_neg_one_eq_two_pi_div_of_lt_one_neg {μ q : ℝ}
    (hμ : μ < 0) (hq0 : 0 < q) (hq1 : q < 1) {k : ℕ} (hk : 1 ≤ k) :
    ∃! s : ℝ, s ∈ Ioo 0 (planarThresholdGamma μ (-1) q) ∧
      signChangingPeriodByVelocity μ (-1) q s = 2 * Real.pi / k := by
  rw [existsUnique_mem_eq_iff
    (strictMonoOn_signChangingPeriodByVelocity_neg_one_of_lt_one_neg hμ hq0 hq1).injOn,
    image_signChangingPeriodByVelocity_neg_one_of_lt_one_neg hμ hq0 hq1]
  exact div_pos (by positivity) (Nat.cast_pos.mpr hk)

/-! ### 8. Regime 6 (`ε = 1`, `0 < q < 1`, `0 < μ`): Velocity Period & Mode-`k` Theorems -/

/-- Regime 6 (`ε = 1, -1 < q < 1, 0 < μ`): unique turning point `X > x_*` with `T(X) = 2π / k`
iff `(1 - q) / 2 * √μ < k ∧ k < √μ`. -/
theorem existsUnique_signChangingTimeMap_pos_one_eq_two_pi_div_of_lt_one {μ q : ℝ} (hμ : 0 < μ)
    (hq0 : -1 < q) (hq1 : q < 1) {k : ℕ} (hk : 1 ≤ k) :
    (∃! X : ℝ, planarZeroIntercept μ q < X ∧
        signChangingTimeMap μ 1 q X = 2 * Real.pi / k) ↔
      (1 - q) / 2 * Real.sqrt μ < (k : ℝ) ∧ (k : ℝ) < Real.sqrt μ := by
  rw [existsUnique_gt_eq_iff
    (strictAntiOn_signChangingTimeMap_pos_one_of_lt_one hμ hq0 hq1).injOn,
    image_signChangingTimeMap_pos_one_of_lt_one hμ hq0 hq1, mem_Ioo,
    two_pi_div_gt_iff hμ hk, two_pi_div_lt_homoclinic_iff hμ hq1 hk, and_comm]

/-- Arithmetic integer-mode existence in Regime 6 (`0 < q < 1, 0 < μ`): there exists an integer
`k ≥ 1` with `(1 - q) / 2 * √μ < k < √μ` if and only if `1 < μ`. -/
theorem exists_nat_mode_pos_one_of_lt_one_iff {μ q : ℝ} (hμ : 0 < μ) (hq0 : 0 < q)
    (hq1 : q < 1) :
    (∃ k : ℕ, 1 ≤ k ∧ (1 - q) / 2 * Real.sqrt μ < (k : ℝ) ∧ (k : ℝ) < Real.sqrt μ) ↔ 1 < μ := by
  constructor
  · rintro ⟨k, hk, _, hlt⟩
    have h1 : (1 : ℝ) < Real.sqrt μ := lt_of_le_of_lt (Nat.one_le_cast.mpr hk) hlt
    nlinarith [Real.sq_sqrt hμ.le]
  · intro hμ1
    have hsq1 : 1 < Real.sqrt μ := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hμ1
    by_cases h2 : Real.sqrt μ ≤ 2
    · exact ⟨1, le_rfl, by norm_num; nlinarith, by simpa using hsq1⟩
    · push Not at h2
      let n : ℕ := Nat.ceil (Real.sqrt μ)
      have hn3 : 2 < n := Nat.lt_ceil.mpr (by simpa using h2)
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      refine ⟨n - 1, by omega, ?_, ?_⟩
      · have hle : Real.sqrt μ ≤ (n : ℝ) := Nat.le_ceil (Real.sqrt μ)
        rw [hcast]; nlinarith
      · have hlt : (n : ℝ) < Real.sqrt μ + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg μ)
        rw [hcast]; linarith

/-- Regime 6 (`ε = 1, 0 < q < 1, 0 < μ`): `signChangingPeriodByVelocity` is strictly decreasing on
`Ioi 0`. -/
theorem strictAntiOn_signChangingPeriodByVelocity_pos_one_of_lt_one {μ q : ℝ} (hμ : 0 < μ)
    (hq0 : 0 < q) (hq1 : q < 1) : StrictAntiOn (signChangingPeriodByVelocity μ 1 q) (Ioi 0) :=
  fun _ hs₁ _ hs₂ hlt ↦ strictAntiOn_signChangingTimeMap_pos_one_of_lt_one hμ (by linarith) hq1
    ((turningPoint_pos_one_of_lt_one hμ hq0 hq1).1 _ hs₁).2
    ((turningPoint_pos_one_of_lt_one hμ hq0 hq1).1 _ hs₂).2
    ((turningPoint_pos_one_of_lt_one hμ hq0 hq1).2.2.1 hs₁ hs₂ hlt)

/-- Regime 6 (`ε = 1, 0 < q < 1, 0 < μ`): `signChangingPeriodByVelocity` is continuous on
`Ioi 0`. -/
theorem continuousOn_signChangingPeriodByVelocity_pos_one_of_lt_one {μ q : ℝ} (hμ : 0 < μ)
    (hq0 : 0 < q) (hq1 : q < 1) : ContinuousOn (signChangingPeriodByVelocity μ 1 q) (Ioi 0) :=
  (continuousOn_signChangingTimeMap_pos_one_of_lt_one hμ (by linarith) hq1).comp
    (turningPoint_pos_one_of_lt_one hμ hq0 hq1).2.2.2.1
    fun _ hs ↦ ((turningPoint_pos_one_of_lt_one hμ hq0 hq1).1 _ hs).2

/-- Regime 6 (`ε = 1, 0 < q < 1, 0 < μ`): `P(s) → 4π / ((1 - q) √μ)` as `s → 0⁺`. -/
theorem tendsto_signChangingPeriodByVelocity_pos_one_nhdsGT_zero_of_lt_one {μ q : ℝ} (hμ : 0 < μ)
    (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (signChangingPeriodByVelocity μ 1 q) (𝓝[>] 0)
      (𝓝 (4 * Real.pi / ((1 - q) * Real.sqrt μ))) :=
  (tendsto_signChangingTimeMap_pos_one_nhdsGT_zeroIntercept_of_lt_one hμ (by linarith) hq1).comp
    (turningPoint_pos_one_of_lt_one hμ hq0 hq1).2.2.2.2.2.1

/-- Regime 6 (`ε = 1, 0 < q < 1, 0 < μ`): `P(s) → 2π / √μ` as `s → +∞`. -/
theorem tendsto_signChangingPeriodByVelocity_pos_one_atTop_of_lt_one {μ q : ℝ} (hμ : 0 < μ)
    (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (signChangingPeriodByVelocity μ 1 q) atTop (𝓝 (2 * Real.pi / Real.sqrt μ)) :=
  (tendsto_signChangingTimeMap_pos_one_atTop_of_lt_one hμ (by linarith) hq1).comp
    (turningPoint_pos_one_of_lt_one hμ hq0 hq1).2.2.2.2.2.2

/-- Regime 6 (`ε = 1, 0 < q < 1, 0 < μ`): exact image `Ioo (2π / √μ) (4π / ((1 - q) √μ))`. -/
theorem image_signChangingPeriodByVelocity_pos_one_of_lt_one {μ q : ℝ} (hμ : 0 < μ) (hq0 : 0 < q)
    (hq1 : q < 1) :
    signChangingPeriodByVelocity μ 1 q '' Ioi 0 =
      Ioo (2 * Real.pi / Real.sqrt μ) (4 * Real.pi / ((1 - q) * Real.sqrt μ)) := by
  rw [image_periodByVelocity_eq (turningPoint_pos_one_of_lt_one hμ hq0 hq1).2.2.2.2.1,
    image_signChangingTimeMap_pos_one_of_lt_one hμ (by linarith) hq1]

/-- Regime 6 (`ε = 1, 0 < q < 1, 0 < μ`): unique velocity `s > 0` with `P(s) = 2π / k` iff
`(1 - q) / 2 * √μ < k ∧ k < √μ`. -/
theorem existsUnique_signChangingPeriodByVelocity_pos_one_eq_two_pi_div_of_lt_one {μ q : ℝ}
    (hμ : 0 < μ) (hq0 : 0 < q) (hq1 : q < 1) {k : ℕ} (hk : 1 ≤ k) :
    (∃! s : ℝ, 0 < s ∧ signChangingPeriodByVelocity μ 1 q s = 2 * Real.pi / k) ↔
      (1 - q) / 2 * Real.sqrt μ < (k : ℝ) ∧ (k : ℝ) < Real.sqrt μ := by
  rw [existsUnique_gt_eq_iff
    (strictAntiOn_signChangingPeriodByVelocity_pos_one_of_lt_one hμ hq0 hq1).injOn,
    image_signChangingPeriodByVelocity_pos_one_of_lt_one hμ hq0 hq1, mem_Ioo,
    two_pi_div_gt_iff hμ hk, two_pi_div_lt_homoclinic_iff hμ hq1 hk, and_comm]

/-- Regime 6 (`ε = 1, 0 < q < 1, 0 < μ`): existence of at least one `2π`-periodic sign-changing
mode (`k ≥ 1`, `P(s) = 2π / k`) iff `1 < μ`. -/
theorem exists_mode_signChangingPeriodByVelocity_pos_one_of_lt_one_iff {μ q : ℝ} (hμ : 0 < μ)
    (hq0 : 0 < q) (hq1 : q < 1) :
    (∃ k : ℕ, 1 ≤ k ∧ ∃! s : ℝ, 0 < s ∧
        signChangingPeriodByVelocity μ 1 q s = 2 * Real.pi / k) ↔ 1 < μ := by
  rw [← exists_nat_mode_pos_one_of_lt_one_iff hμ hq0 hq1]
  refine ⟨fun ⟨k, hk, h⟩ ↦ ⟨k, hk, ?_⟩, fun ⟨k, hk, h⟩ ↦ ⟨k, hk, ?_⟩⟩
  · exact (existsUnique_signChangingPeriodByVelocity_pos_one_eq_two_pi_div_of_lt_one
      hμ hq0 hq1 hk).mp h
  · exact (existsUnique_signChangingPeriodByVelocity_pos_one_eq_two_pi_div_of_lt_one
      hμ hq0 hq1 hk).mpr h

end ODE
