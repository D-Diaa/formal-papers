/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Hysteresis.Defs

import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Causality, Discrete Subdivision Formula, and Extension Uniqueness for Generalized Play

This module establishes the causality, finite-grid subdivision, and continuous-extension uniqueness
properties of the canonical scalar generalized play operator `PaperLib.Hysteresis.generalizedPlay`
constructed in `PaperLib.Analysis.ODE.Hysteresis.Defs`:

1. **Initial clamping, strip inclusion, and Volterra causality**
   (`PaperLib.Hysteresis.generalizedPlay_zero`,
   `PaperLib.Hysteresis.generalizedPlay_zero_eq_of_mem_Icc`,
   `PaperLib.Hysteresis.generalizedPlay_playClamp_init`,
   `PaperLib.Hysteresis.mem_Icc_generalizedPlay`,
   `PaperLib.Hysteresis.generalizedPlay_eqOn_of_eqOn`,
   `PaperLib.Hysteresis.generalizedPlay_eq_of_eqOn`).
2. **Discrete subdivision play operator** (`PaperLib.Hysteresis.playDiscreteNodes`,
   `PaperLib.Hysteresis.playDiscrete`) on arbitrary finite grids, with node and strip inclusion
   (`PaperLib.Hysteresis.mem_Icc_playDiscreteNodes`, `PaperLib.Hysteresis.mem_Icc_playDiscrete`),
   monotone refinement invariance (`PaperLib.Hysteresis.playDiscrete_refinement_eq`), exact
   agreement with `generalizedPlay` on piecewise-monotone subdivisions
   (`PaperLib.Hysteresis.generalizedPlay_eq_playDiscrete`), and uniqueness of any compactly-uniform
   continuous extension (`PaperLib.Hysteresis.eq_generalizedPlay_of_continuous`).

## Main declarations

* `PaperLib.Hysteresis.generalizedPlay_zero`,
  `PaperLib.Hysteresis.generalizedPlay_zero_eq_of_mem_Icc`,
  `PaperLib.Hysteresis.generalizedPlay_playClamp_init`,
  `PaperLib.Hysteresis.mem_Icc_generalizedPlay`, `PaperLib.Hysteresis.generalizedPlay_eqOn_of_eqOn`,
  `PaperLib.Hysteresis.generalizedPlay_eq_of_eqOn`
* `PaperLib.Hysteresis.playDiscreteNodes`, `PaperLib.Hysteresis.playDiscreteNodes_zero`,
  `PaperLib.Hysteresis.playDiscreteNodes_succ`, `PaperLib.Hysteresis.mem_Icc_playDiscreteNodes`
* `PaperLib.Hysteresis.playDiscrete`, `PaperLib.Hysteresis.playDiscrete_of_le_zero`,
  `PaperLib.Hysteresis.playDiscrete_eq_of_mem_Ioc`, `PaperLib.Hysteresis.playDiscrete_node`,
  `PaperLib.Hysteresis.mem_Icc_playDiscrete`, `PaperLib.Hysteresis.playDiscrete_refinement_eq`
* `PaperLib.Hysteresis.generalizedPlay_eq_playDiscrete`,
  `PaperLib.Hysteresis.eq_generalizedPlay_of_continuous`
-/

public section

namespace PaperLib.Hysteresis

open Filter Finset Set
open scoped BigOperators NNReal Topology

/-! ### 1. Initial value, strip inclusion, and causality of `generalizedPlay` -/

section BasicProps

/-- At `t = 0`, `generalizedPlay γr γl u w₀ 0` equals `playClamp γr γl (u 0) w₀`. -/
@[simp, grind =]
theorem generalizedPlay_zero (γr γl u : ℝ → ℝ) (w₀ : ℝ) :
    generalizedPlay γr γl u w₀ 0 = playClamp γr γl (u 0) w₀ :=
  generalizedPlay_of_nonpos γr γl u w₀ le_rfl

/-- If `w₀ ∈ [γr (u 0), γl (u 0)]`, then `generalizedPlay γr γl u w₀ 0 = w₀`. -/
theorem generalizedPlay_zero_eq_of_mem_Icc {γr γl u : ℝ → ℝ} {w₀ : ℝ}
    (hw₀ : w₀ ∈ Set.Icc (γr (u 0)) (γl (u 0))) :
    generalizedPlay γr γl u w₀ 0 = w₀ := by
  rw [generalizedPlay_zero, playClamp_eq_self hw₀]

/-- Clamping the initial state `w₀` at `u 0` does not change `generalizedPlay` anywhere on `ℝ`. -/
theorem generalizedPlay_playClamp_init {γr γl : ℝ → ℝ} (u : ℝ → ℝ) (w₀ : ℝ) (t : ℝ) :
    generalizedPlay γr γl u (playClamp γr γl (u 0) w₀) t = generalizedPlay γr γl u w₀ t := by
  have hnodes : ∀ n k, playDyadicNodes γr γl u (playClamp γr γl (u 0) w₀) n k =
      playDyadicNodes γr γl u w₀ n k := by
    intro n k
    induction k with
    | zero => rw [playDyadicNodes_zero, playDyadicNodes_zero, playClamp_idem]
    | succ k ih => rw [playDyadicNodes_succ, playDyadicNodes_succ, ih]
  have hdyad : ∀ n, playDyadic γr γl u (playClamp γr γl (u 0) w₀) n t =
      playDyadic γr γl u w₀ n t := by
    intro n
    rcases le_or_gt t 0 with ht | ht
    · rw [playDyadic_of_nonpos _ _ _ _ n ht, playDyadic_of_nonpos _ _ _ _ n ht, hnodes]
    · simp only [playDyadic_def, not_le.mpr ht, ↓reduceIte, hnodes]
  simp only [generalizedPlay_def, hdyad]

/-- When `γr ≤ γl` are monotone and continuous and `u` is continuous on `[0, ∞)`,
`generalizedPlay γr γl u w₀ t ∈ [γr (u t), γl (u t)]` for all `t ≥ 0`. -/
theorem mem_Icc_generalizedPlay {γr γl : ℝ → ℝ} (hγr : Monotone γr) (hγl : Monotone γl)
    (hγ : γr ≤ γl) (hγr_cont : Continuous γr) (hγl_cont : Continuous γl)
    {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Ici 0)) (w₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    generalizedPlay γr γl u w₀ t ∈ Set.Icc (γr (u t)) (γl (u t)) := by
  have hlim_w : Tendsto (fun n ↦ playDyadic γr γl u w₀ n t) atTop
      (𝓝 (generalizedPlay γr γl u w₀ t)) :=
    (tendstoUniformlyOn_playDyadic_of_continuousOn_Ici hγr hγl hγ hγr_cont hγl_cont w₀ t
      hu).tendsto_at ⟨ht, le_rfl⟩
  have hlim_u : Tendsto (fun n ↦ dyadicInterp u n t) atTop (𝓝 (u t)) :=
    (tendstoUniformlyOn_dyadicInterp_of_continuousOn_Ici t hu).tendsto_at ⟨ht, le_rfl⟩
  have h_le : ∀ᶠ n in atTop, γr (dyadicInterp u n t) ≤ playDyadic γr γl u w₀ n t :=
    Eventually.of_forall fun n ↦ (mem_Icc_playDyadic hγ u w₀ n t).1
  have h_ge : ∀ᶠ n in atTop, playDyadic γr γl u w₀ n t ≤ γl (dyadicInterp u n t) :=
    Eventually.of_forall fun n ↦ (mem_Icc_playDyadic hγ u w₀ n t).2
  exact ⟨le_of_tendsto_of_tendsto (hγr_cont.continuousAt.tendsto.comp hlim_u) hlim_w h_le,
    le_of_tendsto_of_tendsto hlim_w (hγl_cont.continuousAt.tendsto.comp hlim_u) h_ge⟩

private lemma playDyadicNodes_eq_of_eqOn {γr γl u₁ u₂ : ℝ → ℝ} (w₀ : ℝ) {n K : ℕ}
    {t : ℝ} (ht_le : dyadicNode n K ≤ t) (heq : Set.EqOn u₁ u₂ (Set.Icc 0 t)) :
    ∀ k ≤ K, playDyadicNodes γr γl u₁ w₀ n k = playDyadicNodes γr γl u₂ w₀ n k := by
  intro k hk
  induction k with
  | zero =>
    simp only [playDyadicNodes_zero]
    rw [heq ⟨le_rfl, (dyadicNode_nonneg n K).trans ht_le⟩]
  | succ k ih =>
    simp only [playDyadicNodes_succ]
    have hmem : dyadicNode n (k + 1) ∈ Set.Icc 0 t :=
      ⟨dyadicNode_nonneg n (k + 1), (dyadicNode_mono n hk).trans ht_le⟩
    rw [ih (Nat.le_of_succ_le hk), heq hmem]

private lemma dyadicInterp_eq_of_eqOn {u₁ u₂ : ℝ → ℝ} {n : ℕ} {s t : ℝ}
    (hs : 0 ≤ s) (hst : s + dyadicStep n ≤ t) (heq : Set.EqOn u₁ u₂ (Set.Icc 0 t)) :
    dyadicInterp u₁ n s = dyadicInterp u₂ n s := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [dyadicInterp_of_nonpos u₁ n le_rfl, dyadicInterp_of_nonpos u₂ n le_rfl,
      heq ⟨le_rfl, (dyadicStep_pos n).le.trans (by simpa using hst)⟩]
  · simp only [dyadicInterp_def, not_le.mpr hs_pos, ↓reduceIte]
    set k := Nat.floor (s * (2 : ℝ) ^ n)
    have hk_le : dyadicNode n k ≤ s := by
      calc dyadicNode n k = (k : ℝ) * dyadicStep n := dyadicNode_def n k
        _ ≤ (s * (2 : ℝ) ^ n) * dyadicStep n :=
            mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (dyadicStep_pos n).le
        _ = s := by rw [mul_assoc, pow_mul_dyadicStep, mul_one]
    have hk1_le : dyadicNode n (k + 1) ≤ t := by
      rw [dyadicNode_add_one]
      linarith
    have hmk : dyadicNode n k ∈ Set.Icc 0 t :=
      ⟨dyadicNode_nonneg n k,
        hk_le.trans ((le_add_of_nonneg_right (dyadicStep_pos n).le).trans hst)⟩
    have hmk1 : dyadicNode n (k + 1) ∈ Set.Icc 0 t := ⟨dyadicNode_nonneg n (k + 1), hk1_le⟩
    rw [heq hmk, heq hmk1]

/-- **Causality (Volterra property)** of `generalizedPlay`: if `u₁ = u₂` on `[0, t]`, then
`generalizedPlay γr γl u₁ w₀` and `generalizedPlay γr γl u₂ w₀` agree on `[0, t]`. -/
theorem generalizedPlay_eqOn_of_eqOn {γr γl : ℝ → ℝ} (hγr : Monotone γr) (hγl : Monotone γl)
    (hγ : γr ≤ γl) (hγr_cont : Continuous γr) (hγl_cont : Continuous γl)
    {u₁ u₂ : ℝ → ℝ} (hu₁ : ContinuousOn u₁ (Set.Ici 0)) (hu₂ : ContinuousOn u₂ (Set.Ici 0))
    (w₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) (heq : Set.EqOn u₁ u₂ (Set.Icc 0 t)) :
    Set.EqOn (generalizedPlay γr γl u₁ w₀) (generalizedPlay γr γl u₂ w₀) (Set.Icc 0 t) := by
  have hlt : ∀ s ∈ Set.Ico 0 t, generalizedPlay γr γl u₁ w₀ s = generalizedPlay γr γl u₂ w₀ s := by
    intro s hs
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hs.2) (by norm_num : (1 / 2 : ℝ) < 1)
    have hstep_N : dyadicStep N < t - s := by
      simpa [dyadicStep_def, zpow_neg, zpow_natCast, one_div, inv_pow] using hN
    have hev : ∀ᶠ n in atTop, playDyadic γr γl u₁ w₀ n s = playDyadic γr γl u₂ w₀ n s := by
      rw [eventually_atTop]
      refine ⟨N, fun n hn ↦ ?_⟩
      have hstep_le : dyadicStep n ≤ dyadicStep N := by
        rw [dyadicStep_def, dyadicStep_def, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        exact inv_anti₀ (by positivity) (pow_right_mono₀ (by norm_num) hn)
      have hst : s + dyadicStep n ≤ t := by linarith
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · rw [playDyadic_of_nonpos _ _ _ _ n le_rfl, playDyadic_of_nonpos _ _ _ _ n le_rfl,
          playDyadicNodes_zero, playDyadicNodes_zero, heq ⟨le_rfl, ht⟩]
      · simp only [playDyadic_def, not_le.mpr hs_pos, ↓reduceIte]
        set k := Nat.floor (s * (2 : ℝ) ^ n)
        have hk_le : dyadicNode n k ≤ t := by
          calc dyadicNode n k = (k : ℝ) * dyadicStep n := dyadicNode_def n k
            _ ≤ (s * (2 : ℝ) ^ n) * dyadicStep n :=
                mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (dyadicStep_pos n).le
            _ = s := by rw [mul_assoc, pow_mul_dyadicStep, mul_one]
            _ ≤ t := hs.2.le
        rw [dyadicInterp_eq_of_eqOn hs.1 hst heq,
          playDyadicNodes_eq_of_eqOn w₀ hk_le heq k le_rfl]
    have h1 := (tendstoUniformlyOn_playDyadic_of_continuousOn_Ici hγr hγl hγ hγr_cont hγl_cont w₀
      t hu₁).tendsto_at ⟨hs.1, hs.2.le⟩
    have h2 := (tendstoUniformlyOn_playDyadic_of_continuousOn_Ici hγr hγl hγ hγr_cont hγl_cont w₀
      t hu₂).tendsto_at ⟨hs.1, hs.2.le⟩
    exact tendsto_nhds_unique (h1.congr' hev) h2
  intro s hs
  rcases eq_or_lt_of_le hs.2 with rfl | hst
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [generalizedPlay_zero, heq ⟨le_rfl, le_rfl⟩]
    · have hc₁ : ContinuousWithinAt (generalizedPlay γr γl u₁ w₀) (Set.Ico 0 s) s :=
        ((continuousOn_generalizedPlay hγr hγl hγ hγr_cont hγl_cont hu₁ w₀) s
          hs.1).mono Set.Ico_subset_Ici_self
      have hc₂ : ContinuousWithinAt (generalizedPlay γr γl u₂ w₀) (Set.Ico 0 s) s :=
        ((continuousOn_generalizedPlay hγr hγl hγ hγr_cont hγl_cont hu₂ w₀) s
          hs.1).mono Set.Ico_subset_Ici_self
      have hne : (𝓝[Set.Ico 0 s] s).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT ht_pos]
        infer_instance
      exact tendsto_nhds_unique (hc₁.congr' (eventually_nhdsWithin_of_forall hlt)) hc₂
  · exact hlt s ⟨hs.1, hst⟩

/-- Pointwise causality corollary at a single time `t ≥ 0`. -/
theorem generalizedPlay_eq_of_eqOn {γr γl : ℝ → ℝ} (hγr : Monotone γr) (hγl : Monotone γl)
    (hγ : γr ≤ γl) (hγr_cont : Continuous γr) (hγl_cont : Continuous γl)
    {u₁ u₂ : ℝ → ℝ} (hu₁ : ContinuousOn u₁ (Set.Ici 0)) (hu₂ : ContinuousOn u₂ (Set.Ici 0))
    (w₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) (heq : Set.EqOn u₁ u₂ (Set.Icc 0 t)) :
    generalizedPlay γr γl u₁ w₀ t = generalizedPlay γr γl u₂ w₀ t :=
  generalizedPlay_eqOn_of_eqOn hγr hγl hγ hγr_cont hγl_cont hu₁ hu₂ w₀ ht heq ⟨ht, le_rfl⟩

end BasicProps

/-! ### 2. Discrete subdivision play operator and piecewise-affine agreement -/

section DiscreteSubdivision

/-- Discrete play state at grid index `i` along an arbitrary partition `τ : Fin (N + 1) → ℝ`,
clamping recursively onto `[γr (u (τ i)), γl (u (τ i))]`. -/
noncomputable def playDiscreteNodes (γr γl u : ℝ → ℝ) (w₀ : ℝ) {N : ℕ}
    (τ : Fin (N + 1) → ℝ) : ℕ → ℝ
  | 0 => playClamp γr γl (u (τ 0)) w₀
  | i + 1 =>
    if h : i + 1 ≤ N then
      playClamp γr γl (u (τ ⟨i + 1, Nat.lt_succ_of_le h⟩)) (playDiscreteNodes γr γl u w₀ τ i)
    else playDiscreteNodes γr γl u w₀ τ i

/-- Initial node state of `playDiscreteNodes`. -/
@[simp, grind =]
theorem playDiscreteNodes_zero (γr γl u : ℝ → ℝ) (w₀ : ℝ) {N : ℕ} (τ : Fin (N + 1) → ℝ) :
    playDiscreteNodes γr γl u w₀ τ 0 = playClamp γr γl (u (τ 0)) w₀ := by
  rfl

/-- Successor recurrence of `playDiscreteNodes` within `0 < i + 1 ≤ N`. -/
@[simp, grind =]
theorem playDiscreteNodes_succ (γr γl u : ℝ → ℝ) (w₀ : ℝ) {N : ℕ} (τ : Fin (N + 1) → ℝ)
    {i : ℕ} (hi : i + 1 ≤ N) :
    playDiscreteNodes γr γl u w₀ τ (i + 1) =
      playClamp γr γl (u (τ ⟨i + 1, Nat.lt_succ_of_le hi⟩)) (playDiscreteNodes γr γl u w₀ τ i) := by
  simp [playDiscreteNodes, hi]

/-- Every node state `playDiscreteNodes γr γl u w₀ τ i` (`i ≤ N`) lies in the strip at `τ i`. -/
theorem mem_Icc_playDiscreteNodes {γr γl : ℝ → ℝ} (hγ : γr ≤ γl) (u : ℝ → ℝ) (w₀ : ℝ) {N : ℕ}
    (τ : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    playDiscreteNodes γr γl u w₀ τ i ∈ Set.Icc (γr (u (τ i))) (γl (u (τ i))) := by
  rcases i with ⟨k, hk⟩
  cases k with
  | zero => exact mem_Icc_playClamp (hγ _)
  | succ k =>
    have hkN : k + 1 ≤ N := Nat.lt_succ_iff.mp hk
    rw [playDiscreteNodes_succ γr γl u w₀ τ hkN]
    exact mem_Icc_playClamp (hγ _)

/-- Recursive discrete play interpolation along a partition `τ : Fin (N + 1) → ℝ` (`τ 0 = 0`,
`τ` strictly increasing): equals `playClamp γr γl (u t) (playDiscreteNodes ... i)` on
`(τ i, τ (i + 1)]`. -/
noncomputable def playDiscrete (γr γl u : ℝ → ℝ) (w₀ : ℝ) :
    {N : ℕ} → (Fin (N + 1) → ℝ) → ℝ → ℝ
  | 0, τ, _ => playClamp γr γl (u (τ 0)) w₀
  | N + 1, τ, t =>
    if t ≤ τ (Fin.castSucc (Fin.last N)) then
      playDiscrete γr γl u w₀ (fun j : Fin (N + 1) ↦ τ j.castSucc) t
    else
      playClamp γr γl (u t) (playDiscreteNodes γr γl u w₀ τ N)

/-- On times `t ≤ τ 0` along a monotone partition `τ`, `playDiscrete` equals the initial node
state. -/
theorem playDiscrete_of_le_zero (γr γl u : ℝ → ℝ) (w₀ : ℝ) {N : ℕ}
    {τ : Fin (N + 1) → ℝ} (hτ : Monotone τ) {t : ℝ} (ht : t ≤ τ 0) :
    playDiscrete γr γl u w₀ τ t = playDiscreteNodes γr γl u w₀ τ 0 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have htN : t ≤ τ (Fin.castSucc (Fin.last N)) := ht.trans (hτ (Fin.zero_le _))
    simp only [playDiscrete, htN, ↓reduceIte]
    exact ih (fun _ _ hab ↦ hτ (Fin.castSucc_le_castSucc_iff.mpr hab)) ht

private lemma playDiscreteNodes_castSucc (γr γl u : ℝ → ℝ) (w₀ : ℝ) {N : ℕ}
    (τ : Fin (N + 2) → ℝ) {k : ℕ} (hk : k ≤ N) :
    playDiscreteNodes γr γl u w₀ (fun j : Fin (N + 1) ↦ τ j.castSucc) k =
      playDiscreteNodes γr γl u w₀ τ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hkN : k + 1 ≤ N := hk
    rw [playDiscreteNodes_succ _ _ _ _ _ hkN,
      playDiscreteNodes_succ _ _ _ _ _ (hkN.trans (Nat.le_succ N)),
      ih (Nat.le_of_succ_le hkN)]
    rfl

/-- Evaluation of `playDiscrete` on any cell `(τ i.castSucc, τ i.succ]`. -/
theorem playDiscrete_eq_of_mem_Ioc (γr γl u : ℝ → ℝ) (w₀ : ℝ) {N : ℕ}
    {τ : Fin (N + 1) → ℝ} (hτ : Monotone τ) (i : Fin N)
    {t : ℝ} (ht₁ : τ i.castSucc < t) (ht₂ : t ≤ τ i.succ) :
    playDiscrete γr γl u w₀ τ t = playClamp γr γl (u t) (playDiscreteNodes γr γl u w₀ τ i) := by
  induction N with
  | zero => exact Fin.elim0 i
  | succ N ih =>
    refine Fin.lastCases
      (motive := fun i ↦ τ i.castSucc < t → t ≤ τ i.succ →
        playDiscrete γr γl u w₀ τ t = playClamp γr γl (u t) (playDiscreteNodes γr γl u w₀ τ i))
      ?_ ?_ i ht₁ ht₂
    · intro ht₁' _
      have hnot : ¬ t ≤ τ (Fin.castSucc (Fin.last N)) := not_le.mpr ht₁'
      simp only [playDiscrete, hnot, ↓reduceIte, Fin.val_last]
    · intro j ht₁' ht₂'
      have ht_le : t ≤ τ (Fin.castSucc (Fin.last N)) :=
        ht₂'.trans (hτ (Fin.mk_le_mk.mpr j.isLt))
      simp only [playDiscrete, ht_le, ↓reduceIte]
      rw [ih (fun _ _ hab ↦ hτ (Fin.castSucc_le_castSucc_iff.mpr hab)) j ht₁' ht₂',
        playDiscreteNodes_castSucc γr γl u w₀ τ (Nat.le_of_lt j.isLt)]
      rfl

/-- At every grid node `τ i`, `playDiscrete` equals `playDiscreteNodes ... i`. -/
theorem playDiscrete_node (γr γl u : ℝ → ℝ) (w₀ : ℝ) {N : ℕ}
    {τ : Fin (N + 1) → ℝ} (hτ : StrictMono τ) (i : Fin (N + 1)) :
    playDiscrete γr γl u w₀ τ (τ i) = playDiscreteNodes γr γl u w₀ τ i := by
  refine Fin.cases ?_ ?_ i
  · exact playDiscrete_of_le_zero γr γl u w₀ hτ.monotone le_rfl
  · intro j
    rw [playDiscrete_eq_of_mem_Ioc γr γl u w₀ hτ.monotone j
      (hτ (Fin.castSucc_lt_succ (n := N) (i := j))) le_rfl]
    have hnode : playDiscreteNodes γr γl u w₀ τ j.succ =
        playClamp γr γl (u (τ j.succ)) (playDiscreteNodes γr γl u w₀ τ j) :=
      playDiscreteNodes_succ γr γl u w₀ τ (Nat.lt_succ_iff.mp j.succ.isLt)
    rw [hnode]

/-- When `γr ≤ γl`, `playDiscrete γr γl u w₀ τ t` always lies in `[γr (u t), γl (u t)]`
for every `t ∈ [τ 0, τ (Fin.last N)]`. -/
theorem mem_Icc_playDiscrete {γr γl : ℝ → ℝ} (hγ : γr ≤ γl) (u : ℝ → ℝ) (w₀ : ℝ) {N : ℕ}
    {τ : Fin (N + 1) → ℝ} (hτ : Monotone τ) {t : ℝ} (ht₀ : τ 0 ≤ t) (htN : t ≤ τ (Fin.last N)) :
    playDiscrete γr γl u w₀ τ t ∈ Set.Icc (γr (u t)) (γl (u t)) := by
  induction N with
  | zero =>
    have h0 : Fin.last 0 = 0 := rfl
    rw [h0] at htN
    rw [le_antisymm htN ht₀]
    simp only [playDiscrete]
    exact mem_Icc_playClamp (hγ (u (τ 0)))
  | succ N ih =>
    simp only [playDiscrete]
    split_ifs with h
    · exact ih (fun _ _ hab ↦ hτ (Fin.castSucc_le_castSucc_iff.mpr hab)) ht₀ h
    · exact mem_Icc_playClamp (hγ (u t))

private noncomputable def insertBreakpoint {N : ℕ} (τ : Fin (N + 1) → ℝ) (i : Fin N) (s : ℝ)
    (k : Fin (N + 2)) : ℝ :=
  if h1 : (k : ℕ) ≤ (i : ℕ) then τ ⟨k, Nat.lt_succ_of_le (h1.trans (Nat.le_of_lt i.isLt))⟩
  else if (k : ℕ) = (i : ℕ) + 1 then s
  else τ ⟨(k : ℕ) - 1, by omega⟩

private lemma insertBreakpoint_of_le {N : ℕ} (τ : Fin (N + 1) → ℝ) (i : Fin N) (s : ℝ)
    {k : Fin (N + 2)} (hk : (k : ℕ) ≤ (i : ℕ)) :
    insertBreakpoint τ i s k = τ ⟨k, by omega⟩ := by
  simp [insertBreakpoint, hk]

private lemma insertBreakpoint_of_eq {N : ℕ} (τ : Fin (N + 1) → ℝ) (i : Fin N) (s : ℝ)
    {k : Fin (N + 2)} (hk : (k : ℕ) = (i : ℕ) + 1) :
    insertBreakpoint τ i s k = s := by
  simp [insertBreakpoint, hk]

private lemma insertBreakpoint_of_gt {N : ℕ} (τ : Fin (N + 1) → ℝ) (i : Fin N) (s : ℝ)
    {k : Fin (N + 2)} (hk : (i : ℕ) + 1 < (k : ℕ)) :
    insertBreakpoint τ i s k = τ ⟨(k : ℕ) - 1, by omega⟩ := by
  have h1 : ¬ ((k : ℕ) ≤ (i : ℕ)) := by omega
  have h2 : ¬ ((k : ℕ) = (i : ℕ) + 1) := by omega
  simp [insertBreakpoint, h1, h2]

private lemma insertBreakpoint_strictMono {N : ℕ} {τ : Fin (N + 1) → ℝ} (hτ : StrictMono τ)
    (i : Fin N) {s : ℝ} (hs₁ : τ i.castSucc < s) (hs₂ : s < τ i.succ) :
    StrictMono (insertBreakpoint τ i s) := by
  intro a b hab
  have hab' : (a : ℕ) < (b : ℕ) := hab
  simp only [insertBreakpoint]
  split_ifs with ha1 hb1 hb2 ha2 hb1' hb2' ha2' hb1''
  · exact hτ (Fin.mk_lt_mk.mpr hab')
  · exact lt_of_le_of_lt (hτ.monotone (Fin.mk_le_mk.mpr ha1)) hs₁
  · exact hτ (Fin.mk_lt_mk.mpr (by omega))
  · omega
  · omega
  · exact lt_of_lt_of_le hs₂ (hτ.monotone (Fin.mk_le_mk.mpr (by omega)))
  · omega
  · omega
  · exact hτ (Fin.mk_lt_mk.mpr (by omega))

private lemma exists_mem_Ioc_of_strictMono {N : ℕ} {τ : Fin (N + 1) → ℝ} (hτ : StrictMono τ)
    {t : ℝ} (ht₀ : τ 0 < t) (htN : t ≤ τ (Fin.last N)) :
    ∃ j : Fin N, τ j.castSucc < t ∧ t ≤ τ j.succ := by
  induction N with
  | zero =>
    have h0 : Fin.last 0 = 0 := rfl
    rw [h0] at htN
    linarith
  | succ N ih =>
    by_cases hmid : t ≤ τ (Fin.castSucc (Fin.last N))
    · obtain ⟨j, hj₁, hj₂⟩ := ih (fun _ _ hab ↦ hτ (Fin.castSucc_lt_castSucc_iff.mpr hab)) ht₀ hmid
      exact ⟨j.castSucc, hj₁, hj₂⟩
    · exact ⟨Fin.last N, lt_of_not_ge hmid, htN⟩

private theorem playDiscrete_insert_cell_eq {γr γl : ℝ → ℝ} (hγr : Monotone γr) (hγl : Monotone γl)
    (hγ : γr ≤ γl) {u : ℝ → ℝ} (w₀ : ℝ) {N : ℕ} {τ : Fin (N + 1) → ℝ} (hτ : StrictMono τ)
    (i : Fin N) {s : ℝ} (hs₁ : τ i.castSucc < s) (hs₂ : s < τ i.succ)
    (hu_mono : MonotoneOn u (Set.Icc (τ i.castSucc) (τ i.succ)) ∨
      AntitoneOn u (Set.Icc (τ i.castSucc) (τ i.succ)))
    {t : ℝ} (ht : t ≤ τ (Fin.last N)) :
    playDiscrete γr γl u w₀ (insertBreakpoint τ i s) t = playDiscrete γr γl u w₀ τ t := by
  let τ' := insertBreakpoint τ i s
  have hτ'_strict : StrictMono τ' := insertBreakpoint_strictMono hτ i hs₁ hs₂
  have h_nodes_before : ∀ k ≤ (i : ℕ),
      playDiscreteNodes γr γl u w₀ τ' k = playDiscreteNodes γr γl u w₀ τ k := by
    intro k hk
    induction k with
    | zero =>
      simp only [playDiscreteNodes_zero]
      have h0 : τ' 0 = τ 0 := insertBreakpoint_of_le τ i s (Nat.zero_le (i : ℕ))
      rw [h0]
    | succ k ih =>
      have hkN : k + 1 ≤ N := by omega
      have hnode_k : τ' ⟨k + 1, by omega⟩ = τ ⟨k + 1, by omega⟩ :=
        insertBreakpoint_of_le τ i s hk
      rw [playDiscreteNodes_succ _ _ _ _ _ (by omega),
        playDiscreteNodes_succ _ _ _ _ _ hkN, ih (by omega), hnode_k]
  have hw_i_mem := mem_Icc_playDiscreteNodes hγ u w₀ τ i.castSucc
  have h_absorb : ∀ x ∈ Set.Icc s (τ i.succ),
      playClamp γr γl (u x) (playClamp γr γl (u s) (playDiscreteNodes γr γl u w₀ τ i)) =
        playClamp γr γl (u x) (playDiscreteNodes γr γl u w₀ τ i) := by
    intro x hx
    have hs_mem : s ∈ Set.Icc (τ i.castSucc) (τ i.succ) := ⟨hs₁.le, hs₂.le⟩
    have hx_mem : x ∈ Set.Icc (τ i.castSucc) (τ i.succ) := ⟨hs₁.le.trans hx.1, hx.2⟩
    rcases hu_mono with hinc | hdec
    · exact playClamp_comp_of_le hγr hγl hγ (hinc ⟨le_rfl, (hs₁.trans hs₂).le⟩ hs_mem hs₁.le)
        (hinc hs_mem hx_mem hx.1) hw_i_mem
    · exact playClamp_comp_of_ge hγr hγl hγ (hdec hs_mem hx_mem hx.1)
        (hdec ⟨le_rfl, (hs₁.trans hs₂).le⟩ hs_mem hs₁.le) hw_i_mem
  have h_nodes_after : ∀ k ≤ N, (i : ℕ) < k →
      playDiscreteNodes γr γl u w₀ τ' (k + 1) = playDiscreteNodes γr γl u w₀ τ k := by
    intro k hk hik
    induction k, hik using Nat.le_induction with
    | base =>
      have h_eq1 : τ' ⟨(i : ℕ) + 1, by omega⟩ = s :=
        insertBreakpoint_of_eq τ i s rfl
      have h_gt1 : τ' ⟨(i : ℕ) + 1 + 1, by omega⟩ = τ ⟨(i : ℕ) + 1, by omega⟩ :=
        insertBreakpoint_of_gt τ i s (by simp)
      rw [playDiscreteNodes_succ _ _ _ _ _ (by omega),
        playDiscreteNodes_succ _ _ _ _ _ (by omega),
        playDiscreteNodes_succ _ _ _ _ _ hk, h_nodes_before i le_rfl, h_eq1, h_gt1]
      exact h_absorb (τ i.succ) ⟨hs₂.le, le_rfl⟩
    | succ k hik ih =>
      have hk1N : k + 1 ≤ N := hk
      have h_gt2 : τ' ⟨k + 1 + 1, by omega⟩ = τ ⟨k + 1, by omega⟩ :=
        insertBreakpoint_of_gt τ i s (by dsimp only; omega)
      rw [playDiscreteNodes_succ _ _ _ _ _ (by omega),
        playDiscreteNodes_succ _ _ _ _ _ hk1N, ih (by omega), h_gt2]
  rcases le_or_gt t (τ 0) with ht₀ | ht₀
  · have h0 : τ' 0 = τ 0 := insertBreakpoint_of_le τ i s (Nat.zero_le (i : ℕ))
    have ht₀' : t ≤ τ' 0 := h0 ▸ ht₀
    rw [playDiscrete_of_le_zero γr γl u w₀ hτ'_strict.monotone ht₀',
      playDiscrete_of_le_zero γr γl u w₀ hτ.monotone ht₀]
    exact h_nodes_before 0 (Nat.zero_le _)
  · obtain ⟨j, hj₁, hj₂⟩ := exists_mem_Ioc_of_strictMono hτ ht₀ ht
    rw [playDiscrete_eq_of_mem_Ioc γr γl u w₀ hτ.monotone j hj₁ hj₂]
    rcases lt_trichotomy (j : ℕ) (i : ℕ) with hji | hji | hij
    · let j' : Fin (N + 1) := ⟨(j : ℕ), by omega⟩
      have heq1 : τ' j'.castSucc = τ j.castSucc :=
        insertBreakpoint_of_le τ i s (by simp only [j', Fin.val_castSucc]; omega)
      have heq2 : τ' j'.succ = τ j.succ :=
        insertBreakpoint_of_le τ i s (by simp only [j', Fin.val_succ]; omega)
      have hj'₁ : τ' j'.castSucc < t := heq1 ▸ hj₁
      have hj'₂ : t ≤ τ' j'.succ := heq2 ▸ hj₂
      rw [playDiscrete_eq_of_mem_Ioc γr γl u w₀ hτ'_strict.monotone j' hj'₁ hj'₂,
        h_nodes_before (j : ℕ) (by omega)]
    · have hj_eq : j = i := Fin.ext hji
      subst hj_eq
      rcases le_or_gt t s with hts | hst
      · let j' : Fin (N + 1) := ⟨(j : ℕ), by omega⟩
        have heq1 : τ' j'.castSucc = τ j.castSucc :=
          insertBreakpoint_of_le τ j s (by simp only [j', Fin.val_castSucc]; omega)
        have heq2 : τ' j'.succ = s :=
          insertBreakpoint_of_eq τ j s (by simp only [j', Fin.val_succ])
        have hj'₁ : τ' j'.castSucc < t := heq1 ▸ hj₁
        have hj'₂ : t ≤ τ' j'.succ := heq2 ▸ hts
        rw [playDiscrete_eq_of_mem_Ioc γr γl u w₀ hτ'_strict.monotone j' hj'₁ hj'₂,
          h_nodes_before (j : ℕ) le_rfl]
      · let j' : Fin (N + 1) := ⟨(j : ℕ) + 1, by omega⟩
        have heq1 : τ' j'.castSucc = s :=
          insertBreakpoint_of_eq τ j s (by simp only [j', Fin.val_castSucc])
        have heq2 : τ' j'.succ = τ j.succ :=
          insertBreakpoint_of_gt τ j s (by simp only [j', Fin.val_succ]; omega)
        have hj'₁ : τ' j'.castSucc < t := heq1 ▸ hst
        have hj'₂ : t ≤ τ' j'.succ := heq2 ▸ hj₂
        have hnode_j1 : τ' ⟨(j : ℕ) + 1, by omega⟩ = s := insertBreakpoint_of_eq τ j s rfl
        rw [playDiscrete_eq_of_mem_Ioc γr γl u w₀ hτ'_strict.monotone j' hj'₁ hj'₂,
          playDiscreteNodes_succ _ _ _ _ _ (by omega), h_nodes_before (j : ℕ) le_rfl, hnode_j1]
        exact h_absorb t ⟨hst.le, hj₂⟩
    · let j' : Fin (N + 1) := j.succ
      have heq1 : τ' j'.castSucc = τ j.castSucc :=
        insertBreakpoint_of_gt τ i s (by simp only [j', Fin.val_castSucc, Fin.val_succ]; omega)
      have heq2 : τ' j'.succ = τ j.succ :=
        insertBreakpoint_of_gt τ i s (by simp only [j', Fin.val_succ]; omega)
      have hj'₁ : τ' j'.castSucc < t := heq1 ▸ hj₁
      have hj'₂ : t ≤ τ' j'.succ := heq2 ▸ hj₂
      rw [playDiscrete_eq_of_mem_Ioc γr γl u w₀ hτ'_strict.monotone j' hj'₁ hj'₂]
      exact congrArg (playClamp γr γl (u t)) (h_nodes_after (j : ℕ) (by omega) hij)

private lemma strictMono_fin_eq_id {n : ℕ} {f : Fin n → Fin n} (hf : StrictMono f) : f = id := by
  cases n with
  | zero =>
    ext i
    exact Fin.elim0 i
  | succ m =>
    ext i
    refine le_antisymm ?_ (hf.id_le i)
    by_contra hlt
    push Not at hlt
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf.injective, rfl⟩
    obtain ⟨j, hj⟩ := hbij.2 (Fin.last m)
    have hfl : f j ≤ f (Fin.last m) := hf.monotone (Fin.le_last j)
    rw [hj] at hfl
    have hfl' : f (Fin.last m) = Fin.last m := le_antisymm (Fin.le_last _) hfl
    have h_id_bound : ∀ k : ℕ, (hk : k ≤ m) → (f ⟨k, Nat.lt_succ_of_le hk⟩ : ℕ) ≤ k := by
      intro k hk
      induction d : m - k generalizing k with
      | zero =>
        have hk_last : (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (m + 1)) = Fin.last m :=
          Fin.ext (by simp only [Fin.val_last]; omega)
        have hmk : m ≤ k := Nat.sub_eq_zero_iff_le.mp d
        simp only [hk_last, hfl', Fin.val_last]
        exact hmk
      | succ d ih =>
        have hk1 : k + 1 ≤ m := by omega
        have hlt_step :
            (f ⟨k, Nat.lt_succ_of_le hk⟩ : ℕ) < (f ⟨k + 1, Nat.lt_succ_of_le hk1⟩ : ℕ) :=
          hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
        have h_next := ih (k + 1) hk1 (by omega)
        omega
    exact not_lt_of_ge (h_id_bound (i : ℕ) (Nat.le_of_lt_succ i.isLt)) hlt

private lemma insertBreakpoint_range {N : ℕ} (τ : Fin (N + 1) → ℝ) (i : Fin N) (s : ℝ) :
    Set.range (insertBreakpoint τ i s) = insert s (Set.range τ) := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, insertBreakpoint]
  constructor
  · rintro ⟨k, rfl⟩
    split_ifs with h1 h2
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨_, rfl⟩
  · rintro (rfl | ⟨k, rfl⟩)
    · refine ⟨⟨(i : ℕ) + 1, by omega⟩, ?_⟩
      have h1 : ¬ ((i : ℕ) + 1 ≤ (i : ℕ)) := by omega
      simp [h1]
    · by_cases hk : (k : ℕ) ≤ (i : ℕ)
      · refine ⟨⟨(k : ℕ), by omega⟩, ?_⟩
        simp [hk]
      · refine ⟨⟨(k : ℕ) + 1, by omega⟩, ?_⟩
        have h1 : ¬ ((k : ℕ) + 1 ≤ (i : ℕ)) := by omega
        have h3 : ¬ ((k : ℕ) = (i : ℕ)) := by omega
        simp [h1, h3]

/-- General refinement invariance for `playDiscrete`: if `σ` is a finer strictly increasing
partition of `[τ 0, τ (Fin.last N)]` containing every node of `τ`, and `u` is monotone or antitone
on every cell of `τ`, then `playDiscrete` on `σ` agrees with `playDiscrete` on `τ` everywhere on
`(-∞, τ (Fin.last N)]`. -/
theorem playDiscrete_refinement_eq {γr γl : ℝ → ℝ} (hγr : Monotone γr) (hγl : Monotone γl)
    (hγ : γr ≤ γl) {u : ℝ → ℝ} (w₀ : ℝ) {N M : ℕ} {τ : Fin (N + 1) → ℝ} {σ : Fin (M + 1) → ℝ}
    (hτ : StrictMono τ) (hσ : StrictMono σ)
    (h0 : σ 0 = τ 0) (hlast : σ (Fin.last M) = τ (Fin.last N))
    (hsub : Set.range τ ⊆ Set.range σ)
    (hu_mono : ∀ i : Fin N, MonotoneOn u (Set.Icc (τ i.castSucc) (τ i.succ)) ∨
      AntitoneOn u (Set.Icc (τ i.castSucc) (τ i.succ)))
    {t : ℝ} (ht : t ≤ τ (Fin.last N)) :
    playDiscrete γr γl u w₀ σ t = playDiscrete γr γl u w₀ τ t := by
  have hNM : N ≤ M := by
    have hcard := Fintype.card_le_of_injective
      (fun i : Fin (N + 1) ↦ Classical.choose (hsub ⟨i, rfl⟩))
      (fun i j hij ↦ hτ.injective <| by
        have hi := Classical.choose_spec (hsub ⟨i, rfl⟩)
        have hj := Classical.choose_spec (hsub ⟨j, rfl⟩)
        dsimp only at hij
        rw [← hi, ← hj, hij])
    simpa using hcard
  induction d : M - N generalizing N τ with
  | zero =>
    have hMN : M = N := by omega
    subst hMN
    let f : Fin (M + 1) → Fin (M + 1) := fun i ↦ Classical.choose (hsub ⟨i, rfl⟩)
    have hf_spec : ∀ i, σ (f i) = τ i := fun i ↦ Classical.choose_spec (hsub ⟨i, rfl⟩)
    have hf_mono : StrictMono f := fun i j hij ↦
      hσ.lt_iff_lt.mp (by rw [hf_spec, hf_spec]; exact hτ hij)
    have hf_id : f = id := strictMono_fin_eq_id hf_mono
    have hτσ : τ = σ := by
      ext i
      have hi := hf_spec i
      rw [hf_id] at hi
      exact hi.symm
    subst hτσ
    rfl
  | succ d ih =>
    have h_not_surj : ¬ ∀ m : Fin (M + 1), σ m ∈ Set.range τ := by
      intro hsurj
      have hcard := Fintype.card_le_of_injective
        (fun m : Fin (M + 1) ↦ Classical.choose (hsurj m))
        (fun m₁ m₂ hm ↦ hσ.injective <| by
          have hm₁ := Classical.choose_spec (hsurj m₁)
          have hm₂ := Classical.choose_spec (hsurj m₂)
          dsimp only at hm
          rw [← hm₁, ← hm₂, hm])
      simp at hcard
      omega
    push Not at h_not_surj
    obtain ⟨m, hm⟩ := h_not_surj
    have hm_ne0 : m ≠ 0 := by
      rintro rfl
      exact hm ⟨0, h0.symm⟩
    have hm_ne_last : m ≠ Fin.last M := by
      rintro rfl
      exact hm ⟨Fin.last N, hlast.symm⟩
    have hm_gt : τ 0 < σ m := h0 ▸ hσ (Fin.pos_of_ne_zero hm_ne0)
    have hm_lt : σ m < τ (Fin.last N) :=
      hlast ▸ hσ (lt_of_le_of_ne (Fin.le_last m) hm_ne_last)
    obtain ⟨i, hi₁, hi₂_le⟩ := exists_mem_Ioc_of_strictMono hτ hm_gt hm_lt.le
    have hi₂ : σ m < τ i.succ := lt_of_le_of_ne hi₂_le (fun heq ↦ hm ⟨i.succ, heq.symm⟩)
    let τ' := insertBreakpoint τ i (σ m)
    have hτ'_strict : StrictMono τ' := insertBreakpoint_strictMono hτ i hi₁ hi₂
    have h0' : σ 0 = τ' 0 := by
      have h0τ : τ' 0 = τ 0 := insertBreakpoint_of_le τ i (σ m) (Nat.zero_le (i : ℕ))
      rw [h0τ, h0]
    have hlast' : σ (Fin.last M) = τ' (Fin.last (N + 1)) := by
      have hlastτ : τ' (Fin.last (N + 1)) = τ (Fin.last N) :=
        insertBreakpoint_of_gt τ i (σ m) (by simp only [Fin.val_last]; omega)
      rw [hlastτ, hlast]
    have hsub' : Set.range τ' ⊆ Set.range σ := by
      rw [insertBreakpoint_range]
      exact Set.insert_subset ⟨m, rfl⟩ hsub
    have hu_mono' : ∀ j : Fin (N + 1),
        MonotoneOn u (Set.Icc (τ' j.castSucc) (τ' j.succ)) ∨
          AntitoneOn u (Set.Icc (τ' j.castSucc) (τ' j.succ)) := by
      intro j
      rcases lt_trichotomy (j : ℕ) (i : ℕ) with hji | hji | hij
      · have heq1 : τ' j.castSucc = τ ⟨(j : ℕ), by omega⟩ :=
          insertBreakpoint_of_le τ i (σ m) (by simp only [Fin.val_castSucc]; omega)
        have heq2 : τ' j.succ = τ ⟨(j : ℕ) + 1, by omega⟩ :=
          insertBreakpoint_of_le τ i (σ m) (by simp only [Fin.val_succ]; omega)
        rw [heq1, heq2]
        exact hu_mono ⟨(j : ℕ), by omega⟩
      · have heq1 : τ' j.castSucc = τ i.castSucc :=
          (insertBreakpoint_of_le τ i (σ m) (by simp only [Fin.val_castSucc]; omega)).trans
            (congrArg τ (Fin.ext hji))
        have heq2 : τ' j.succ = σ m :=
          insertBreakpoint_of_eq τ i (σ m) (by simp only [Fin.val_succ]; omega)
        rw [heq1, heq2]
        have hsub_cell : Set.Icc (τ i.castSucc) (σ m) ⊆ Set.Icc (τ i.castSucc) (τ i.succ) :=
          Set.Icc_subset_Icc_right hi₂.le
        exact (hu_mono i).imp (fun h ↦ h.mono hsub_cell) (fun h ↦ h.mono hsub_cell)
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hij) with hji1 | hij1
        · have heq1 : τ' j.castSucc = σ m :=
            insertBreakpoint_of_eq τ i (σ m) (by simp only [Fin.val_castSucc]; omega)
          have heq2 : τ' j.succ = τ i.succ :=
            (insertBreakpoint_of_gt τ i (σ m) (by simp only [Fin.val_succ]; omega)).trans
              (congrArg τ (Fin.ext (by simp only [Fin.val_succ]; omega)))
          rw [heq1, heq2]
          have hsub_cell : Set.Icc (σ m) (τ i.succ) ⊆ Set.Icc (τ i.castSucc) (τ i.succ) :=
            Set.Icc_subset_Icc_left hi₁.le
          exact (hu_mono i).imp (fun h ↦ h.mono hsub_cell) (fun h ↦ h.mono hsub_cell)
        · have heq1 : τ' j.castSucc = τ ⟨(j : ℕ) - 1, by omega⟩ :=
            insertBreakpoint_of_gt τ i (σ m) (by simp only [Fin.val_castSucc]; omega)
          have heq2 : τ' j.succ = τ ⟨(j : ℕ), by omega⟩ :=
            (insertBreakpoint_of_gt τ i (σ m) (by simp only [Fin.val_succ]; omega)).trans
              (congrArg τ (Fin.ext (by simp only [Fin.val_succ]; omega)))
          rw [heq1, heq2]
          have hcell : (⟨(j : ℕ) - 1, by omega⟩ : Fin N).castSucc = ⟨(j : ℕ) - 1, by omega⟩ := rfl
          have hcell2 : (⟨(j : ℕ) - 1, by omega⟩ : Fin N).succ = ⟨(j : ℕ), by omega⟩ :=
            Fin.ext (by simp only [Fin.val_succ]; omega)
          rw [← hcell, ← hcell2]
          exact hu_mono ⟨(j : ℕ) - 1, by omega⟩
    have ht' : t ≤ τ' (Fin.last (N + 1)) := by
      have : τ' (Fin.last (N + 1)) = τ (Fin.last N) := by rw [← hlast, hlast']
      rwa [this]
    rw [ih hτ'_strict h0' hlast' hsub' hu_mono' ht' (by omega) (by omega)]
    exact playDiscrete_insert_cell_eq hγr hγl hγ w₀ hτ i hi₁ hi₂ (hu_mono i) ht

end DiscreteSubdivision

/-! ### 3. Extension uniqueness and Visintin's uniform continuity inequality -/

section ExtensionAndVisintin

private lemma dyadicNode_floor_le_of_nonneg (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    dyadicNode n ⌊t * (2 : ℝ) ^ n⌋₊ ≤ t := by
  calc dyadicNode n ⌊t * (2 : ℝ) ^ n⌋₊ = (⌊t * (2 : ℝ) ^ n⌋₊ : ℝ) * dyadicStep n :=
      dyadicNode_def _ _
    _ ≤ (t * (2 : ℝ) ^ n) * dyadicStep n :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg ht (by positivity)))
          (dyadicStep_pos n).le
    _ = t := by rw [mul_assoc, pow_mul_dyadicStep, mul_one]

private lemma lt_dyadicNode_floor_add_one (n : ℕ) (t : ℝ) :
    t < dyadicNode n (⌊t * (2 : ℝ) ^ n⌋₊ + 1) := by
  calc t = (t * (2 : ℝ) ^ n) * dyadicStep n := by rw [mul_assoc, pow_mul_dyadicStep, mul_one]
    _ < ((⌊t * (2 : ℝ) ^ n⌋₊ + 1 : ℕ) : ℝ) * dyadicStep n :=
        mul_lt_mul_of_pos_right (by push_cast; exact Nat.lt_floor_add_one _) (dyadicStep_pos n)
    _ = dyadicNode n (⌊t * (2 : ℝ) ^ n⌋₊ + 1) := (dyadicNode_def _ _).symm

private lemma finset_sort_strictMono (S : Finset ℝ) (n : ℕ) (hn : S.card = n) :
    StrictMono
      (fun i : Fin n ↦ (S.sort (· ≤ ·)).get (i.cast (by rw [Finset.length_sort, hn]))) := by
  intro i j hij
  have hlen : n = (S.sort (· ≤ ·)).length := by rw [Finset.length_sort, hn]
  have hsorted : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hnodup : (S.sort (· ≤ ·)).Nodup := S.sort_nodup (· ≤ ·)
  have hij' : (i.cast hlen : Fin (S.sort (· ≤ ·)).length) < j.cast hlen := hij
  have hle : (S.sort (· ≤ ·)).get (i.cast hlen) ≤ (S.sort (· ≤ ·)).get (j.cast hlen) :=
    List.Pairwise.rel_get_of_lt hsorted hij'
  have hne : (S.sort (· ≤ ·)).get (i.cast hlen) ≠ (S.sort (· ≤ ·)).get (j.cast hlen) := by
    intro heq
    have hinj := hnodup.get_inj_iff.mp heq
    exact hij.ne (Fin.cast_injective hlen hinj)
  exact lt_of_le_of_ne hle hne

private lemma dyadicInterp_monotoneOn_or_antitoneOn (u : ℝ → ℝ) (n k : ℕ) :
    MonotoneOn (dyadicInterp u n) (Set.Icc (dyadicNode n k) (dyadicNode n (k + 1))) ∨
      AntitoneOn (dyadicInterp u n) (Set.Icc (dyadicNode n k) (dyadicNode n (k + 1))) := by
  have hpos : 0 < (2 : ℝ) ^ n := by positivity
  have h_eval : ∀ x ∈ Set.Icc (dyadicNode n k) (dyadicNode n (k + 1)),
      dyadicInterp u n x =
        (1 - (x * (2 : ℝ) ^ n - (k : ℝ))) * u (dyadicNode n k) +
          (x * (2 : ℝ) ^ n - (k : ℝ)) * u (dyadicNode n (k + 1)) := by
    intro x hx
    rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
    · rw [dyadicInterp_node, dyadicNode_mul_pow]
      push_cast
      ring
    · rcases eq_or_lt_of_le ((dyadicNode_nonneg n k).trans hx.1) with hx0 | hx0
      · have hk0 : k = 0 := by
          by_contra hne
          exact (hx0 ▸ hx.1).not_gt (dyadicNode_pos (Nat.pos_of_ne_zero hne))
        subst hk0
        rw [← hx0, dyadicInterp_of_nonpos u n le_rfl]
        simp
      · have hfl : Nat.floor (x * (2 : ℝ) ^ n) = k :=
          Nat.floor_eq_iff (mul_nonneg hx0.le (by positivity)) |>.mpr
            ⟨by calc (k : ℝ) = dyadicNode n k * (2 : ℝ) ^ n := (dyadicNode_mul_pow n k).symm
                _ ≤ x * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hx.1 (by positivity),
              by calc x * (2 : ℝ) ^ n < dyadicNode n (k + 1) * (2 : ℝ) ^ n :=
                    mul_lt_mul_of_pos_right hx_lt (by positivity)
                _ = (k : ℝ) + 1 := by rw [dyadicNode_mul_pow]; push_cast; rfl⟩
        simp only [dyadicInterp_def, not_le.mpr hx0, ↓reduceIte, hfl]
  have hdiff : ∀ x y : ℝ, x ∈ Set.Icc (dyadicNode n k) (dyadicNode n (k + 1)) →
      y ∈ Set.Icc (dyadicNode n k) (dyadicNode n (k + 1)) →
      dyadicInterp u n y - dyadicInterp u n x =
        (y - x) * (2 : ℝ) ^ n * (u (dyadicNode n (k + 1)) - u (dyadicNode n k)) := by
    intro x y hx hy
    rw [h_eval x hx, h_eval y hy]
    ring
  rcases le_total (u (dyadicNode n k)) (u (dyadicNode n (k + 1))) with hab | hba
  · refine Or.inl fun x hx y hy hxy ↦ ?_
    linarith [hdiff x y hx hy,
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hxy) hpos.le) (sub_nonneg.mpr hab)]
  · refine Or.inr fun x hx y hy hxy ↦ ?_
    linarith [hdiff x y hx hy,
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.mpr hxy) hpos.le)
        (sub_nonpos.mpr hba)]

/-- For a continuous function `u` on `[0, ∞)` that is monotone or antitone on each cell of a
strictly increasing partition `τ` with `τ 0 = 0`, `generalizedPlay γr γl u w₀` agrees with
`playDiscrete γr γl u w₀ τ` everywhere on `[0, τ (Fin.last N)]`. -/
theorem generalizedPlay_eq_playDiscrete {γr γl : ℝ → ℝ} (hγr : Monotone γr) (hγl : Monotone γl)
    (hγ : γr ≤ γl) (hγr_cont : Continuous γr) (hγl_cont : Continuous γl)
    {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Ici 0)) (w₀ : ℝ) {N : ℕ} {τ : Fin (N + 1) → ℝ}
    (hτ : StrictMono τ) (hτ0 : τ 0 = 0)
    (hu_mono : ∀ i : Fin N, MonotoneOn u (Set.Icc (τ i.castSucc) (τ i.succ)) ∨
      AntitoneOn u (Set.Icc (τ i.castSucc) (τ i.succ)))
    {t : ℝ} (ht : t ∈ Set.Icc 0 (τ (Fin.last N))) :
    generalizedPlay γr γl u w₀ t = playDiscrete γr γl u w₀ τ t := by
  set T := τ (Fin.last N)
  have hT_nonneg : 0 ≤ T := hτ0 ▸ hτ.monotone (Fin.zero_le _)
  have hu_compact : ContinuousOn u (Set.Icc 0 (T + 1)) :=
    hu.mono Set.Icc_subset_Ici_self
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.bddAbove_image hu_compact
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.bddBelow_image hu_compact
  let B : ℝ := max (max C₁ (-C₂)) 0
  have hu_bound : ∀ y ∈ Set.Icc 0 (T + 1), u y ∈ Set.Icc (-B) B := by
    intro y hy
    refine ⟨?_, (hC₁ ⟨y, hy, rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _))⟩
    have hlow : C₂ ≤ u y := hC₂ ⟨y, hy, rfl⟩
    have hneg : -C₂ ≤ B := (le_max_right _ _).trans (le_max_left _ _)
    linarith
  have h_approx : ∀ ε > 0, |playDiscrete γr γl u w₀ τ t - generalizedPlay γr γl u w₀ t| < ε := by
    intro ε hε
    have hmod : Tendsto (playModulus γr γl B) (𝓝[≥] 0) (𝓝 0) :=
      tendsto_playModulus_zero hγr_cont.continuousOn hγl_cont.continuousOn
    obtain ⟨δ, hδ, hδ_mod⟩ := Metric.tendsto_nhdsWithin_nhds.mp hmod (ε / 2) (half_pos hε)
    have huc_u : UniformContinuousOn u (Set.Icc 0 (T + 1)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous
        (hu.mono (Set.Icc_subset_Ici_self : Set.Icc (0 : ℝ) (T + 1) ⊆ Set.Ici 0))
    obtain ⟨η, hη, hη_u⟩ := Metric.uniformContinuousOn_iff.mp huc_u (δ / 2) (half_pos hδ)
    have hmin_pos : 0 < min η (1 : ℝ) := lt_min hη zero_lt_one
    obtain ⟨N₁, hN₁⟩ := exists_pow_lt_of_lt_one hmin_pos (by norm_num : (1 / 2 : ℝ) < 1)
    have h_unif_w := Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_playDyadic_of_continuousOn_Ici hγr hγl hγ hγr_cont hγl_cont w₀ T hu)
      (ε / 2) (half_pos hε)
    rw [eventually_atTop] at h_unif_w
    obtain ⟨N₂, hN₂⟩ := h_unif_w
    let n := max N₁ N₂
    have hstep_lt : dyadicStep n < min η (1 : ℝ) := by
      have hle : dyadicStep n ≤ dyadicStep N₁ := by
        rw [dyadicStep_def, dyadicStep_def, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        exact inv_anti₀ (by positivity) (pow_right_mono₀ (by norm_num) (le_max_left _ _))
      have hN₁' : dyadicStep N₁ < min η (1 : ℝ) := by
        simpa [dyadicStep_def, zpow_neg, zpow_natCast, one_div, inv_pow] using hN₁
      exact hle.trans_lt hN₁'
    have hstep_η : dyadicStep n < η := hstep_lt.trans_le (min_le_left _ _)
    have hstep_one : dyadicStep n < 1 := hstep_lt.trans_le (min_le_right _ _)
    have hw_close : |generalizedPlay γr γl u w₀ t - playDyadic γr γl u w₀ n t| < ε / 2 := by
      simpa [Real.dist_eq] using hN₂ n (le_max_right _ _) t ht
    let K := Nat.floor (T * (2 : ℝ) ^ n)
    let S : Finset ℝ :=
      Finset.univ.image τ ∪ (Finset.range (K + 1)).image (fun k ↦ dyadicNode n k)
    have hS_ne : S.Nonempty := ⟨0, Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, hτ0⟩)⟩
    obtain ⟨M, hM⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hS_ne).ne'
    have hlen : (S.sort (· ≤ ·)).length = M + 1 := by rw [Finset.length_sort, hM]
    let σ : Fin (M + 1) → ℝ := fun j ↦ (S.sort (· ≤ ·)).get (j.cast hlen.symm)
    have hσ : StrictMono σ := finset_sort_strictMono S (M + 1) hM
    have hσ_mem : ∀ x, x ∈ Set.range σ ↔ x ∈ S := by
      intro x
      constructor
      · rintro ⟨j, rfl⟩
        exact (Finset.mem_sort (· ≤ ·)).mp (List.get_mem _ _)
      · intro hx
        obtain ⟨idx, hidx⟩ := List.get_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hx)
        exact ⟨idx.cast hlen, hidx⟩
    have h_all_nonneg : ∀ x ∈ S, 0 ≤ x := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxτ | hxd
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hxτ
        exact hτ0 ▸ hτ.monotone (Fin.zero_le i)
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hxd
        exact dyadicNode_nonneg n k
    have h_all_le_T : ∀ x ∈ S, x ≤ T := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxτ | hxd
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hxτ
        exact hτ.monotone (Fin.le_last i)
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxd
        have hk_le : (k : ℝ) ≤ T * (2 : ℝ) ^ n :=
          (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).trans
            (Nat.floor_le (mul_nonneg hT_nonneg (by positivity)))
        calc dyadicNode n k = (k : ℝ) * dyadicStep n := dyadicNode_def _ _
          _ ≤ (T * (2 : ℝ) ^ n) * dyadicStep n :=
              mul_le_mul_of_nonneg_right hk_le (dyadicStep_pos n).le
          _ = T := by rw [mul_assoc, pow_mul_dyadicStep, mul_one]
    have hσ0 : σ 0 = 0 := by
      obtain ⟨j, hj⟩ := (hσ_mem 0).mpr (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, hτ0⟩))
      exact le_antisymm (hj ▸ hσ.monotone (Fin.zero_le j))
        (h_all_nonneg _ ((hσ_mem _).mp ⟨0, rfl⟩))
    have hσT : σ (Fin.last M) = T := by
      obtain ⟨j, hj⟩ := (hσ_mem T).mpr (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨Fin.last N, Finset.mem_univ _, rfl⟩))
      exact le_antisymm (h_all_le_T _ ((hσ_mem _).mp ⟨Fin.last M, rfl⟩))
        (hj ▸ hσ.monotone (Fin.le_last j))
    have hsub : Set.range τ ⊆ Set.range σ := by
      rintro _ ⟨i, rfl⟩
      exact (hσ_mem _).mpr (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    have hdyad_sub : ∀ k : ℕ, dyadicNode n k ≤ T → dyadicNode n k ∈ Set.range σ := by
      intro k hk
      have hk_le : k ≤ K := Nat.le_floor <| by
        calc (k : ℝ) = dyadicNode n k * (2 : ℝ) ^ n := (dyadicNode_mul_pow n k).symm
          _ ≤ T * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hk (by positivity)
      exact (hσ_mem _).mpr (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le), rfl⟩))
    have h_ref : playDiscrete γr γl u w₀ τ t = playDiscrete γr γl u w₀ σ t :=
      (playDiscrete_refinement_eq hγr hγl hγ w₀ hτ hσ (hσ0.trans hτ0.symm) hσT hsub hu_mono
        ht.2).symm
    let E := playModulus γr γl B (δ / 2)
    have hE_lt : E < ε / 2 := by
      have hdist : dist (δ / 2) 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
        exact half_lt_self hδ
      have hres := hδ_mod (half_pos hδ).le hdist
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (playModulus_nonneg _ _ _ _)] at hres
    have hu_osc : ∀ x ∈ Set.Icc 0 (T + 1), ∀ y ∈ Set.Icc 0 (T + 1), |x - y| ≤ dyadicStep n →
        max |γl (u x) - γl (u y)| |γr (u x) - γr (u y)| ≤ E := by
      intro x hx y hy hxy
      have hdist : dist x y < η := by
        rw [Real.dist_eq]
        exact hxy.trans_lt hstep_η
      have hud : |u x - u y| ≤ δ / 2 := by
        simpa [Real.dist_eq] using (hη_u x hx y hy hdist).le
      exact max_abs_sub_le_playModulus hγr_cont.continuousOn hγl_cont.continuousOn
        (hu_bound x hx) (hu_bound y hy) hud
    have h_node_bound : ∀ m : ℕ, (hm : m ≤ M) →
        |playDiscreteNodes γr γl u w₀ σ m -
          playDyadicNodes γr γl u w₀ n
            (Nat.floor (σ ⟨m, Nat.lt_succ_of_le hm⟩ * (2 : ℝ) ^ n))| ≤ E := by
      intro m hm
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        cases m with
        | zero =>
          have hfl : Nat.floor (σ ⟨0, Nat.lt_succ_of_le hm⟩ * (2 : ℝ) ^ n) = 0 := by simp [hσ0]
          rw [hfl, playDiscreteNodes_zero, playDyadicNodes_zero, hσ0, sub_self, abs_zero]
          exact playModulus_nonneg _ _ _ _
        | succ m =>
          let xm := σ ⟨m, by omega⟩
          let xm1 := σ ⟨m + 1, Nat.lt_succ_of_le hm⟩
          have hxm_nonneg : 0 ≤ xm := hσ0 ▸ hσ.monotone (Fin.zero_le _)
          have hxm1_nonneg : 0 ≤ xm1 := hσ0 ▸ hσ.monotone (Fin.zero_le _)
          have hxm_le_T : xm ≤ T := hσT ▸ hσ.monotone (Fin.le_last _)
          have hxm1_le_T : xm1 ≤ T := hσT ▸ hσ.monotone (Fin.le_last _)
          have hxm_lt : xm < xm1 := hσ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
          set km := Nat.floor (xm * (2 : ℝ) ^ n)
          set km1 := Nat.floor (xm1 * (2 : ℝ) ^ n)
          have hkm_le_km1 : km ≤ km1 :=
            Nat.floor_mono (mul_le_mul_of_nonneg_right hxm_lt.le (by positivity))
          have h_no_dyad_between : km1 ≤ km + 1 := by
            by_contra hgt
            push Not at hgt
            have h_node_lt : dyadicNode n (km + 1) < xm1 :=
              (dyadicNode_strictMono n (by omega : km + 1 < km1)).trans_le
                (dyadicNode_floor_le_of_nonneg n hxm1_nonneg)
            have h_mem := hdyad_sub (km + 1) (h_node_lt.le.trans hxm1_le_T)
            obtain ⟨j, hj⟩ := h_mem
            have hj_gt : (⟨m, by omega⟩ : Fin (M + 1)) < j := hσ.lt_iff_lt.mp <| by
              rw [hj]
              exact lt_dyadicNode_floor_add_one n xm
            have hj_lt : j < ⟨m + 1, Nat.lt_succ_of_le hm⟩ := hσ.lt_iff_lt.mp (hj.symm ▸ h_node_lt)
            have : m < (j : ℕ) ∧ (j : ℕ) < m + 1 := ⟨hj_gt, hj_lt⟩
            omega
          rcases eq_or_lt_of_le hkm_le_km1 with heq_k | hlt_k
          · obtain ⟨p, hp⟩ :=
              hdyad_sub km ((dyadicNode_floor_le_of_nonneg n hxm_nonneg).trans hxm_le_T)
            have hp_le_m : (p : ℕ) ≤ m := Fin.mk_le_mk.mp <| hσ.le_iff_le.mp <| by
              rw [hp]
              exact dyadicNode_floor_le_of_nonneg n hxm_nonneg
            have hp_floor : Nat.floor (σ p * (2 : ℝ) ^ n) = km := by
              rw [hp]
              exact Nat.floor_eq_iff (mul_nonneg (dyadicNode_nonneg n km) (by positivity)) |>.mpr
                ⟨by rw [dyadicNode_mul_pow],
                  by rw [dyadicNode_mul_pow]; exact lt_add_one _⟩
            have h_base : |playDiscreteNodes γr γl u w₀ σ p -
                playDyadicNodes γr γl u w₀ n km| ≤ E := by
              have h_ih := ih (p : ℕ) (Nat.lt_succ_of_le hp_le_m) (hp_le_m.trans (by omega))
              simpa [hp_floor] using h_ih
            have h_walk : ∀ r : ℕ, (hr : r ≤ m + 1) → (p : ℕ) ≤ r →
                |playDiscreteNodes γr γl u w₀ σ r - playDyadicNodes γr γl u w₀ n km| ≤ E := by
              intro r hr hpr
              induction r, hpr using Nat.le_induction with
              | base => exact h_base
              | succ r hpr ihr =>
                have hr_le_m : r ≤ m := by omega
                have hxr_mem : σ ⟨r + 1, Nat.lt_succ_of_le (hr.trans hm)⟩ ∈ Set.Icc 0 (T + 1) :=
                  ⟨hσ0 ▸ hσ.monotone (Fin.zero_le _),
                    (hσT ▸ hσ.monotone (Fin.le_last ⟨r + 1, Nat.lt_succ_of_le (hr.trans hm)⟩)).trans
                      (le_add_of_nonneg_right zero_le_one)⟩
                have hdk_mem : dyadicNode n km ∈ Set.Icc 0 (T + 1) :=
                  ⟨dyadicNode_nonneg n km,
                    (dyadicNode_floor_le_of_nonneg n hxm_nonneg).trans
                      (hxm_le_T.trans (le_add_of_nonneg_right zero_le_one))⟩
                have hdist_r : |σ ⟨r + 1, Nat.lt_succ_of_le (hr.trans hm)⟩ - dyadicNode n km| ≤
                    dyadicStep n := by
                  have hge : dyadicNode n km ≤ σ ⟨r + 1, Nat.lt_succ_of_le (hr.trans hm)⟩ :=
                    hp ▸ hσ.monotone (Fin.mk_le_mk.mpr (Nat.le_succ_of_le hpr))
                  have hle1 : σ ⟨r + 1, Nat.lt_succ_of_le (hr.trans hm)⟩ ≤ xm1 :=
                    hσ.monotone (Fin.mk_le_mk.mpr hr)
                  have hlt2 : xm1 < dyadicNode n (km + 1) := by
                    have h_fl_eq : Nat.floor (xm1 * (2 : ℝ) ^ n) = km := heq_k.symm
                    rw [← h_fl_eq]
                    exact lt_dyadicNode_floor_add_one n xm1
                  rw [abs_of_nonneg (sub_nonneg.mpr hge)]
                  linarith [dyadicNode_add_one n km]
                have h_fix_dyad :
                    playClamp γr γl (u (dyadicNode n km)) (playDyadicNodes γr γl u w₀ n km) =
                      playDyadicNodes γr γl u w₀ n km :=
                  playClamp_eq_self (mem_Icc_playDyadicNodes hγ u w₀ n km)
                rw [playDiscreteNodes_succ _ _ _ _ _ (hr.trans hm), ← h_fix_dyad]
                calc
                  |playClamp γr γl (u (σ ⟨r + 1, Nat.lt_succ_of_le (hr.trans hm)⟩))
                      (playDiscreteNodes γr γl u w₀ σ r) -
                    playClamp γr γl (u (dyadicNode n km))
                      (playDyadicNodes γr γl u w₀ n km)|
                    ≤ max |playDiscreteNodes γr γl u w₀ σ r -
                        playDyadicNodes γr γl u w₀ n km|
                      (max |γl (u (σ ⟨r + 1, Nat.lt_succ_of_le (hr.trans hm)⟩)) -
                          γl (u (dyadicNode n km))|
                        |γr (u (σ ⟨r + 1, Nat.lt_succ_of_le (hr.trans hm)⟩)) -
                          γr (u (dyadicNode n km))|) := abs_playClamp_sub_le _ _ _ _ _ _
                  _ ≤ max E E :=
                      max_le_max (ihr (hr_le_m.trans (Nat.le_succ m)))
                        (hu_osc _ hxr_mem _ hdk_mem hdist_r)
                  _ = E := max_self E
            rw [← heq_k]
            exact h_walk (m + 1) le_rfl (hp_le_m.trans (Nat.le_succ m))
          · have hkm1_eq : km1 = km + 1 := by omega
            have hxm1_eq : xm1 = dyadicNode n (km + 1) := by
              have hge : dyadicNode n (km + 1) ≤ xm1 :=
                hkm1_eq ▸ dyadicNode_floor_le_of_nonneg n hxm1_nonneg
              refine le_antisymm ?_ hge
              by_contra hgt
              push Not at hgt
              obtain ⟨j, hj⟩ := hdyad_sub (km + 1) (hge.trans hxm1_le_T)
              have hj_gt : (⟨m, by omega⟩ : Fin (M + 1)) < j := hσ.lt_iff_lt.mp <| by
                rw [hj]
                exact lt_dyadicNode_floor_add_one n xm
              have hj_lt : j < ⟨m + 1, Nat.lt_succ_of_le hm⟩ := hσ.lt_iff_lt.mp (hj.symm ▸ hgt)
              have : m < (j : ℕ) ∧ (j : ℕ) < m + 1 := ⟨hj_gt, hj_lt⟩
              omega
            rw [hkm1_eq, playDiscreteNodes_succ _ _ _ _ _ hm, playDyadicNodes_succ]
            change |playClamp γr γl (u xm1) (playDiscreteNodes γr γl u w₀ σ m) -
              playClamp γr γl (u (dyadicNode n (km + 1))) (playDyadicNodes γr γl u w₀ n km)| ≤ E
            rw [hxm1_eq]
            calc
              |playClamp γr γl (u (dyadicNode n (km + 1))) (playDiscreteNodes γr γl u w₀ σ m) -
                playClamp γr γl (u (dyadicNode n (km + 1))) (playDyadicNodes γr γl u w₀ n km)|
                ≤ max |playDiscreteNodes γr γl u w₀ σ m - playDyadicNodes γr γl u w₀ n km|
                  (max |γl (u (dyadicNode n (km + 1))) - γl (u (dyadicNode n (km + 1)))|
                    |γr (u (dyadicNode n (km + 1))) - γr (u (dyadicNode n (km + 1)))|) :=
                  abs_playClamp_sub_le _ _ _ _ _ _
              _ = max |playDiscreteNodes γr γl u w₀ σ m - playDyadicNodes γr γl u w₀ n km| 0 := by
                  simp
              _ = |playDiscreteNodes γr γl u w₀ σ m - playDyadicNodes γr γl u w₀ n km| :=
                  max_eq_left (abs_nonneg _)
              _ ≤ E := ih m (Nat.lt_succ_self m) (Nat.le_of_succ_le hm)
    have h_σ_dyad : |playDiscrete γr γl u w₀ σ t - playDyadic γr γl u w₀ n t| ≤ E := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · rw [playDiscrete_of_le_zero _ _ _ _ hσ.monotone (hσ0 ▸ le_rfl),
          playDyadic_of_nonpos _ _ _ _ n le_rfl, playDiscreteNodes_zero, playDyadicNodes_zero,
          hσ0, sub_self, abs_zero]
        exact playModulus_nonneg _ _ _ _
      · obtain ⟨j, hj₁, hj₂⟩ := exists_mem_Ioc_of_strictMono hσ (hσ0 ▸ ht_pos) (hσT ▸ ht.2)
        rw [playDiscrete_eq_of_mem_Ioc _ _ _ _ hσ.monotone j hj₁ hj₂]
        simp only [playDyadic_def, not_le.mpr ht_pos, ↓reduceIte]
        set kt := Nat.floor (t * (2 : ℝ) ^ n)
        set kj := Nat.floor (σ j.castSucc * (2 : ℝ) ^ n)
        have hkj_le_kt : kj ≤ kt :=
          Nat.floor_mono (mul_le_mul_of_nonneg_right hj₁.le (by positivity))
        have h_cell_no_dyad : ¬ (dyadicNode n (kj + 1) < t) := by
          intro hlt_t
          obtain ⟨q, hq⟩ := hdyad_sub (kj + 1) (hlt_t.le.trans ht.2)
          have hq_gt : j.castSucc < q := hσ.lt_iff_lt.mp <| by
            rw [hq]
            exact lt_dyadicNode_floor_add_one n (σ j.castSucc)
          have hq_lt : q < j.succ := hσ.lt_iff_lt.mp (hq.symm ▸ (hlt_t.trans_le hj₂))
          have : (j : ℕ) < (q : ℕ) ∧ (q : ℕ) < (j : ℕ) + 1 := ⟨hq_gt, hq_lt⟩
          omega
        have h_interp_close : |u t - dyadicInterp u n t| ≤ δ / 2 := by
          have ht_mem : t ∈ Set.Icc 0 (T + 1) :=
            ⟨ht.1, ht.2.trans (le_add_of_nonneg_right zero_le_one)⟩
          have hk_mem : dyadicNode n kt ∈ Set.Icc 0 (T + 1) :=
            ⟨dyadicNode_nonneg n kt, (dyadicNode_floor_le_of_nonneg n ht.1).trans ht_mem.2⟩
          have hk1_mem : dyadicNode n (kt + 1) ∈ Set.Icc 0 (T + 1) := by
            refine ⟨dyadicNode_nonneg n (kt + 1), ?_⟩
            rw [dyadicNode_add_one]
            linarith [dyadicNode_floor_le_of_nonneg n ht.1, ht.2, hstep_one]
          have hdist_k : dist t (dyadicNode n kt) < η := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (dyadicNode_floor_le_of_nonneg n ht.1))]
            have hlt_k : t - dyadicNode n kt < dyadicStep n := by
              linarith [dyadicNode_add_one n kt, lt_dyadicNode_floor_add_one n t]
            exact lt_trans hlt_k hstep_η
          have hdist_k1 : dist t (dyadicNode n (kt + 1)) < η := by
            rw [Real.dist_eq, abs_sub_comm,
              abs_of_nonneg (sub_nonneg.mpr (lt_dyadicNode_floor_add_one n t).le)]
            have hle_k1 : dyadicNode n (kt + 1) - t ≤ dyadicStep n := by
              linarith [dyadicNode_add_one n kt, dyadicNode_floor_le_of_nonneg n ht.1]
            exact lt_of_le_of_lt hle_k1 hstep_η
          have hu_k : |u t - u (dyadicNode n kt)| ≤ δ / 2 := by
            simpa [Real.dist_eq] using (hη_u t ht_mem _ hk_mem hdist_k).le
          have hu_k1 : |u t - u (dyadicNode n (kt + 1))| ≤ δ / 2 := by
            simpa [Real.dist_eq] using (hη_u t ht_mem _ hk1_mem hdist_k1).le
          have hmem := dyadicInterp_mem_uIcc u n t
          change dyadicInterp u n t ∈
            Set.Icc (min (u (dyadicNode n kt)) (u (dyadicNode n (kt + 1))))
              (max (u (dyadicNode n kt)) (u (dyadicNode n (kt + 1)))) at hmem
          rw [abs_sub_le_iff] at hu_k hu_k1 ⊢
          rcases le_total (u (dyadicNode n kt)) (u (dyadicNode n (kt + 1))) with hle | hle
          · rw [min_eq_left hle, max_eq_right hle] at hmem
            constructor <;> linarith [hmem.1, hmem.2]
          · rw [min_eq_right hle, max_eq_left hle] at hmem
            constructor <;> linarith [hmem.1, hmem.2]
        have h_u_mod : max |γl (u t) - γl (dyadicInterp u n t)|
            |γr (u t) - γr (dyadicInterp u n t)| ≤ E := by
          have ht_mem : t ∈ Set.Icc 0 (T + 1) :=
            ⟨ht.1, ht.2.trans (le_add_of_nonneg_right zero_le_one)⟩
          have hinterp_mem : dyadicInterp u n t ∈ Set.Icc (-B) B := by
            have hk_mem : dyadicNode n kt ∈ Set.Icc 0 (T + 1) :=
              ⟨dyadicNode_nonneg n kt, (dyadicNode_floor_le_of_nonneg n ht.1).trans ht_mem.2⟩
            have hk1_mem : dyadicNode n (kt + 1) ∈ Set.Icc 0 (T + 1) := by
              refine ⟨dyadicNode_nonneg n (kt + 1), ?_⟩
              rw [dyadicNode_add_one]
              linarith [dyadicNode_floor_le_of_nonneg n ht.1, ht.2, hstep_one]
            have hmem := dyadicInterp_mem_uIcc u n t
            change dyadicInterp u n t ∈
              Set.Icc (min (u (dyadicNode n kt)) (u (dyadicNode n (kt + 1))))
                (max (u (dyadicNode n kt)) (u (dyadicNode n (kt + 1)))) at hmem
            exact ⟨(le_min (hu_bound _ hk_mem).1 (hu_bound _ hk1_mem).1).trans hmem.1,
              hmem.2.trans (max_le (hu_bound _ hk_mem).2 (hu_bound _ hk1_mem).2)⟩
          exact max_abs_sub_le_playModulus hγr_cont.continuousOn hγl_cont.continuousOn
            (hu_bound t ht_mem) hinterp_mem h_interp_close
        rcases eq_or_lt_of_le hkj_le_kt with heq_k | hlt_k
        · have hb : |playDiscreteNodes γr γl u w₀ σ j - playDyadicNodes γr γl u w₀ n kt| ≤ E := by
            have hb0 := h_node_bound j j.isLt.le
            have hkj_kt : Nat.floor (σ ⟨(j : ℕ), Nat.lt_succ_of_lt j.isLt⟩ * (2 : ℝ) ^ n) = kt :=
              heq_k
            rwa [hkj_kt] at hb0
          calc
            |playClamp γr γl (u t) (playDiscreteNodes γr γl u w₀ σ j) -
              playClamp γr γl (dyadicInterp u n t) (playDyadicNodes γr γl u w₀ n kt)|
              ≤ max |playDiscreteNodes γr γl u w₀ σ j - playDyadicNodes γr γl u w₀ n kt|
                (max |γl (u t) - γl (dyadicInterp u n t)| |γr (u t) - γr (dyadicInterp u n t)|) :=
                abs_playClamp_sub_le _ _ _ _ _ _
            _ ≤ max E E := max_le_max hb h_u_mod
            _ = E := max_self E
        · have ht_eq : t = dyadicNode n (kj + 1) :=
            le_antisymm (le_of_not_gt h_cell_no_dyad)
              ((dyadicNode_mono n (Nat.succ_le_of_lt hlt_k)).trans
                (dyadicNode_floor_le_of_nonneg n ht.1))
          have hkt_eq : kt = kj + 1 := by
            dsimp [kt]
            rw [ht_eq]
            exact (Nat.floor_eq_iff
              (mul_nonneg (dyadicNode_nonneg n (kj + 1)) (by positivity))).mpr
              ⟨by rw [dyadicNode_mul_pow], by rw [dyadicNode_mul_pow]; exact lt_add_one _⟩
          have h_step_w :
              |playDiscreteNodes γr γl u w₀ σ j - playDyadicNodes γr γl u w₀ n kt| ≤ E := by
            rw [hkt_eq, playDyadicNodes_succ]
            have h_node_diff : |σ j.castSucc - dyadicNode n (kj + 1)| ≤ dyadicStep n := by
              have hge : dyadicNode n kj ≤ σ j.castSucc :=
                dyadicNode_floor_le_of_nonneg n (hσ0 ▸ hσ.monotone (Fin.zero_le _))
              have hle : σ j.castSucc ≤ dyadicNode n (kj + 1) :=
                (lt_dyadicNode_floor_add_one n (σ j.castSucc)).le
              rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
              linarith [dyadicNode_add_one n kj]
            have hxj_mem : σ j.castSucc ∈ Set.Icc 0 (T + 1) :=
              ⟨hσ0 ▸ hσ.monotone (Fin.zero_le _),
                (hσT ▸ hσ.monotone (Fin.le_last j.castSucc)).trans
                  (le_add_of_nonneg_right zero_le_one)⟩
            have hd_mem : dyadicNode n (kj + 1) ∈ Set.Icc 0 (T + 1) :=
              ⟨dyadicNode_nonneg n (kj + 1),
                (ht_eq ▸ ht.2).trans (le_add_of_nonneg_right zero_le_one)⟩
            have h_inner :
                |playClamp γr γl (u (σ j.castSucc)) (playDiscreteNodes γr γl u w₀ σ j) -
                  playClamp γr γl (u (dyadicNode n (kj + 1)))
                    (playDyadicNodes γr γl u w₀ n kj)| ≤ E := by
              calc
                |playClamp γr γl (u (σ j.castSucc)) (playDiscreteNodes γr γl u w₀ σ j) -
                  playClamp γr γl (u (dyadicNode n (kj + 1))) (playDyadicNodes γr γl u w₀ n kj)|
                  ≤ max |playDiscreteNodes γr γl u w₀ σ j - playDyadicNodes γr γl u w₀ n kj|
                    (max |γl (u (σ j.castSucc)) - γl (u (dyadicNode n (kj + 1)))|
                      |γr (u (σ j.castSucc)) - γr (u (dyadicNode n (kj + 1)))|) :=
                    abs_playClamp_sub_le _ _ _ _ _ _
                _ ≤ max E E := max_le_max (h_node_bound j j.isLt.le)
                    (hu_osc _ hxj_mem _ hd_mem h_node_diff)
                _ = E := max_self E
            have h_idem : playClamp γr γl (u (σ j.castSucc)) (playDiscreteNodes γr γl u w₀ σ j) =
                playDiscreteNodes γr γl u w₀ σ j :=
              playClamp_eq_self (mem_Icc_playDiscreteNodes hγ u w₀ σ j.castSucc)
            rw [h_idem] at h_inner
            exact h_inner
          calc
            |playClamp γr γl (u t) (playDiscreteNodes γr γl u w₀ σ j) -
              playClamp γr γl (dyadicInterp u n t) (playDyadicNodes γr γl u w₀ n kt)|
              ≤ max |playDiscreteNodes γr γl u w₀ σ j - playDyadicNodes γr γl u w₀ n kt|
                (max |γl (u t) - γl (dyadicInterp u n t)| |γr (u t) - γr (dyadicInterp u n t)|) :=
                abs_playClamp_sub_le _ _ _ _ _ _
            _ ≤ max E E := max_le_max h_step_w h_u_mod
            _ = E := max_self E
    calc
      |playDiscrete γr γl u w₀ τ t - generalizedPlay γr γl u w₀ t|
        ≤ |playDiscrete γr γl u w₀ σ t - playDyadic γr γl u w₀ n t| +
            |playDyadic γr γl u w₀ n t - generalizedPlay γr γl u w₀ t| := by
          rw [h_ref]
          exact abs_sub_le _ _ _
      _ = |playDiscrete γr γl u w₀ σ t - playDyadic γr γl u w₀ n t| +
            |generalizedPlay γr γl u w₀ t - playDyadic γr γl u w₀ n t| := by
          rw [abs_sub_comm (playDyadic γr γl u w₀ n t)]
      _ < E + ε / 2 := add_lt_add_of_le_of_lt h_σ_dyad hw_close
      _ < ε / 2 + ε / 2 := add_lt_add_left hE_lt _
      _ = ε := add_halves ε
  by_contra hne
  have hpos : 0 < |playDiscrete γr γl u w₀ τ t - generalizedPlay γr γl u w₀ t| :=
    abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  exact lt_irrefl _ (h_approx _ hpos)

/-- **Uniqueness of the continuous extension**: any operator `H̃` that is continuous with respect
to compact-uniform convergence in `u` and agrees with `playDiscrete` on every piecewise-monotone
input on `[0, T]` coincides with `generalizedPlay` everywhere on `[0, ∞)`. -/
theorem eq_generalizedPlay_of_continuous {γr γl : ℝ → ℝ} (hγr : Monotone γr) (hγl : Monotone γl)
    (hγ : γr ≤ γl) (hγr_cont : Continuous γr) (hγl_cont : Continuous γl)
    (H_tilde : (ℝ → ℝ) → ℝ → ℝ → ℝ)
    (hH_cont : ∀ (u : ℝ → ℝ) (w₀ T : ℝ), ContinuousOn u (Set.Ici 0) →
      ∀ ε > 0, ∃ δ > 0, ∀ v : ℝ → ℝ, ContinuousOn v (Set.Ici 0) →
        (∀ s ∈ Set.Icc 0 (T + 1), |v s - u s| < δ) →
        ∀ s ∈ Set.Icc 0 T, |H_tilde v w₀ s - H_tilde u w₀ s| < ε)
    (hH_disc : ∀ (w₀ : ℝ) {N : ℕ} (τ : Fin (N + 1) → ℝ) (_hτ : StrictMono τ), τ 0 = 0 →
      ∀ (v : ℝ → ℝ),
        (∀ i : Fin N, MonotoneOn v (Set.Icc (τ i.castSucc) (τ i.succ)) ∨
          AntitoneOn v (Set.Icc (τ i.castSucc) (τ i.succ))) →
        ∀ s ∈ Set.Icc 0 (τ (Fin.last N)),
          H_tilde v w₀ s = playDiscrete γr γl v w₀ τ s)
    {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Ici 0)) (w₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    H_tilde u w₀ t = generalizedPlay γr γl u w₀ t := by
  have h_approx : ∀ ε > 0, |H_tilde u w₀ t - generalizedPlay γr γl u w₀ t| < ε := by
    intro ε hε
    obtain ⟨δ, hδ, hδ_H⟩ := hH_cont u w₀ t hu (ε / 2) (half_pos hε)
    have h_unif_u := Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_dyadicInterp_of_continuousOn_Ici (t + 1) hu) δ hδ
    have h_unif_w := Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_playDyadic_of_continuousOn_Ici hγr hγl hγ hγr_cont hγl_cont w₀ t hu)
      (ε / 2) (half_pos hε)
    rw [eventually_atTop] at h_unif_u h_unif_w
    obtain ⟨N₁, hN₁⟩ := h_unif_u
    obtain ⟨N₂, hN₂⟩ := h_unif_w
    let n := max N₁ N₂
    let K := Nat.floor (t * (2 : ℝ) ^ n) + 1
    let τ : Fin (K + 1) → ℝ := fun j ↦ dyadicNode n (j : ℕ)
    have hτ : StrictMono τ := fun a b hab ↦ dyadicNode_strictMono n hab
    have hτ0 : τ 0 = 0 := dyadicNode_zero n
    have ht_le_τ : t ≤ τ (Fin.last K) := (lt_dyadicNode_floor_add_one n t).le
    have hmono_dyad : ∀ i : Fin K,
        MonotoneOn (dyadicInterp u n) (Set.Icc (τ i.castSucc) (τ i.succ)) ∨
          AntitoneOn (dyadicInterp u n) (Set.Icc (τ i.castSucc) (τ i.succ)) :=
      fun i ↦ dyadicInterp_monotoneOn_or_antitoneOn u n (i : ℕ)
    have h1 : |H_tilde (dyadicInterp u n) w₀ t - H_tilde u w₀ t| < ε / 2 :=
      hδ_H (dyadicInterp u n) (continuous_dyadicInterp u n).continuousOn
        (fun s hs ↦ by simpa [Real.dist_eq, abs_sub_comm] using hN₁ n (le_max_left _ _) s hs)
        t ⟨ht, le_rfl⟩
    have h2 : H_tilde (dyadicInterp u n) w₀ t = generalizedPlay γr γl (dyadicInterp u n) w₀ t := by
      rw [hH_disc w₀ τ hτ hτ0 (dyadicInterp u n) hmono_dyad t ⟨ht, ht_le_τ⟩,
        generalizedPlay_eq_playDiscrete hγr hγl hγ hγr_cont hγl_cont
          (continuous_dyadicInterp u n).continuousOn w₀ hτ hτ0 hmono_dyad ⟨ht, ht_le_τ⟩]
    have h3 : |generalizedPlay γr γl (dyadicInterp u n) w₀ t - generalizedPlay γr γl u w₀ t| <
        ε / 2 := by
      have h_id : generalizedPlay γr γl (dyadicInterp u n) w₀ t =
          playDyadic γr γl u w₀ n t := by
        have h_n : ∀ m : ℕ, playDyadic γr γl (dyadicInterp u n) w₀ (m + n) t =
            playDyadic γr γl u w₀ n t :=
          fun m ↦ by rw [add_comm]; exact playDyadic_refinement_eq hγr hγl hγ u w₀ n m t
        have h_lim : Tendsto (fun m : ℕ ↦ playDyadic γr γl (dyadicInterp u n) w₀ (m + n) t)
            atTop (𝓝 (generalizedPlay γr γl (dyadicInterp u n) w₀ t)) :=
          ((tendstoUniformlyOn_playDyadic_of_continuousOn_Ici hγr hγl hγ hγr_cont hγl_cont w₀ t
            (continuous_dyadicInterp u n).continuousOn).tendsto_at ⟨ht, le_rfl⟩).comp
              (tendsto_add_atTop_nat n)
        have h_const : (fun m : ℕ ↦ playDyadic γr γl (dyadicInterp u n) w₀ (m + n) t) =
            fun _ ↦ playDyadic γr γl u w₀ n t := funext h_n
        rw [h_const] at h_lim
        exact tendsto_nhds_unique h_lim tendsto_const_nhds
      rw [h_id, abs_sub_comm]
      simpa [Real.dist_eq] using hN₂ n (le_max_right _ _) t ⟨ht, le_rfl⟩
    calc
      |H_tilde u w₀ t - generalizedPlay γr γl u w₀ t|
        ≤ |H_tilde u w₀ t - H_tilde (dyadicInterp u n) w₀ t| +
            |H_tilde (dyadicInterp u n) w₀ t - generalizedPlay γr γl u w₀ t| := abs_sub_le _ _ _
      _ = |H_tilde (dyadicInterp u n) w₀ t - H_tilde u w₀ t| +
            |generalizedPlay γr γl (dyadicInterp u n) w₀ t - generalizedPlay γr γl u w₀ t| := by
          rw [abs_sub_comm (H_tilde u w₀ t), h2]
      _ < ε / 2 + ε / 2 := add_lt_add h1 h3
      _ = ε := add_halves ε
  by_contra hne
  have hpos : 0 < |H_tilde u w₀ t - generalizedPlay γr γl u w₀ t| :=
    abs_pos.mpr (sub_ne_zero.mpr hne)
  exact lt_irrefl _ (h_approx _ hpos)

end ExtensionAndVisintin

end PaperLib.Hysteresis
