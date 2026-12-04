/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.Flow.Consensus.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Time-Delayed Multiagent Consensus: Grönwall Contraction and Exponential Consensus

Directional Grönwall bounds, the window-step inequality, pairwise contraction mechanisms, and
three-step exponential convergence to consensus for time-delayed convex-averaging multiagent
trajectories over finite agent ensembles `ι` and real inner product spaces `E`:

1. **Scalar affine Grönwall comparison**: `PaperLib.Dynamics.le_affine_exp_of_hasDerivAt_le` and
   `PaperLib.Dynamics.ge_affine_exp_of_hasDerivAt_ge` via integrating factor
   `exp (K * t) * (φ t - A)`
   on `[a, b]` assuming only `ContinuousOn` on `[a, b]` and `HasDerivAt` on `(a, b)`.
2. **Directional Grönwall bounds and window-step inequality**:
   `PaperLib.Dynamics.IsDelayedAveragingOn.inner_le_gronwall`,
   `PaperLib.Dynamics.IsDelayedAveragingOn.gronwall_le_inner`,
   `PaperLib.Dynamics.IsDelayedAveragingOn.inner_sub_le_gronwall`, and
   `PaperLib.Dynamics.IsDelayedAveragingOn.windowDiam_succ_le_step`.
3. **Pairwise contraction mechanisms**: common influencer with equal delays
   (`contractionFactorOne`), stationary anchor with zero delay (`contractionFactorOne`), and
   autonomous two-agent mutual delayed coupling with heterogeneous positive delays
   (`twoAgentDelta`, `contractionFactorTwo`), plus uniform `configDiam` contraction bounds at
   `t = n * τ` (`2 ≤ n`).
4. **Three-step contraction and exponential consensus**: `PaperLib.Dynamics.threeStepFactor`,
   `PaperLib.Dynamics.threeStepRate`, window-diameter decay every three steps, explicit
   exponential decay
   `configDiam z t ≤ windowDiam z τ 0 * exp (-γ * (t - 2 * τ))` for all `t ≥ 0`, and
   `PaperLib.Dynamics.IsDelayedAveragingOn.convergesToConsensus_of_contraction`.

## Main declarations

* `PaperLib.Dynamics.le_affine_exp_of_hasDerivAt_le`,
  `PaperLib.Dynamics.ge_affine_exp_of_hasDerivAt_ge`.
* `PaperLib.Dynamics.IsDelayedAveragingOn.inner_le_gronwall`,
  `PaperLib.Dynamics.IsDelayedAveragingOn.gronwall_le_inner`,
  `PaperLib.Dynamics.IsDelayedAveragingOn.inner_sub_le_gronwall`,
  `PaperLib.Dynamics.IsDelayedAveragingOn.windowDiam_succ_le_step`.
* `PaperLib.Dynamics.contractionFactorOne`, `PaperLib.Dynamics.contractionFactorOne_def`,
  `PaperLib.Dynamics.contractionFactorOne_pos`, `PaperLib.Dynamics.contractionFactorOne_lt_one`,
  `PaperLib.Dynamics.twoAgentDelta`, `PaperLib.Dynamics.twoAgentDelta_def`,
  `PaperLib.Dynamics.twoAgentDelta_pos`,
  `PaperLib.Dynamics.twoAgentDelta_le`, `PaperLib.Dynamics.contractionFactorTwo`,
  `PaperLib.Dynamics.contractionFactorTwo_def`,
  `PaperLib.Dynamics.contractionFactorTwo_pos`, `PaperLib.Dynamics.contractionFactorTwo_lt_one`.
* `PaperLib.Dynamics.IsDelayedAveragingOn.norm_sub_le_contractionFactorOne_of_commonInfluencer`,
  `PaperLib.Dynamics.IsDelayedAveragingOn.norm_sub_le_contractionFactorOne_of_stationaryAnchor`,
  `PaperLib.Dynamics.IsDelayedAveragingOn.norm_sub_le_contractionFactorTwo_of_twoAgentCoupling`,
  `PaperLib.Dynamics.IsDelayedAveragingOn.configDiam_le_contractionFactorOne`,
  `PaperLib.Dynamics.IsDelayedAveragingOn.configDiam_le_of_pairwise_contraction`.
* `PaperLib.Dynamics.threeStepFactor`, `PaperLib.Dynamics.threeStepFactor_def`,
  `PaperLib.Dynamics.threeStepFactor_pos`,
  `PaperLib.Dynamics.threeStepFactor_lt_one`, `PaperLib.Dynamics.threeStepRate`,
  `PaperLib.Dynamics.threeStepRate_def`,
  `PaperLib.Dynamics.threeStepRate_pos`,
  `PaperLib.Dynamics.IsDelayedAveragingOn.windowDiam_succ_le_threeStepFactor`,
  `PaperLib.Dynamics.IsDelayedAveragingOn.windowDiam_three_mul_le`,
  `PaperLib.Dynamics.IsDelayedAveragingOn.configDiam_le_mul_exp`,
  `PaperLib.Dynamics.IsDelayedAveragingOn.convergesToConsensus_of_contraction`.
-/

public section

open Filter Set
open scoped RealInnerProductSpace Topology

namespace PaperLib.Dynamics

/-! ### Scalar affine Grönwall comparison -/

section ScalarGronwall

/-- **Scalar affine Grönwall upper comparison**: if `φ` is continuous on `[a, b]` and satisfies
`φ' t ≤ K * (A - φ t)` on `(a, b)`, then
`φ t ≤ exp (-K * (t - a)) * φ a + (1 - exp (-K * (t - a))) * A` for all `t ∈ [a, b]`. -/
theorem le_affine_exp_of_hasDerivAt_le {φ φ' : ℝ → ℝ} {a b K A : ℝ}
    (hab : a ≤ b) (hφ : ContinuousOn φ (Set.Icc a b))
    (hd : ∀ t ∈ Set.Ioo a b, HasDerivAt φ (φ' t) t)
    (hle : ∀ t ∈ Set.Ioo a b, φ' t ≤ K * (A - φ t)) :
    ∀ t ∈ Set.Icc a b,
      φ t ≤ Real.exp (-K * (t - a)) * φ a + (1 - Real.exp (-K * (t - a))) * A := by
  intro t ht
  let g : ℝ → ℝ := fun s ↦ Real.exp (K * s) * (φ s - A)
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hφ.sub continuousOn_const)
  have hg_anti : AntitoneOn g (Set.Icc a b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hg_cont
      (f' := fun s ↦ Real.exp (K * s) * K * (φ s - A) + Real.exp (K * s) * φ' s) ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (K * r)) (Real.exp (K * s) * K) s := by
        have hlin : HasDerivAt (fun r : ℝ ↦ K * r) K s := by
          simpa using (hasDerivAt_id s).const_mul K
        exact hlin.exp
      exact (hexp.mul ((hd s hs).sub_const A)).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hnonpos : K * (φ s - A) + φ' s ≤ 0 := by linarith [hle s hs]
      have hfac : Real.exp (K * s) * K * (φ s - A) + Real.exp (K * s) * φ' s =
          Real.exp (K * s) * (K * (φ s - A) + φ' s) := by ring
      rw [hfac]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hnonpos
  have hga : g t ≤ g a := hg_anti ⟨le_rfl, hab⟩ ht ht.1
  have hmul : Real.exp (-K * t) * g t ≤ Real.exp (-K * t) * g a :=
    mul_le_mul_of_nonneg_left hga (Real.exp_pos _).le
  have hleft : Real.exp (-K * t) * g t = φ t - A := by
    dsimp [g]
    rw [← mul_assoc, ← Real.exp_add]
    have hsum : -K * t + K * t = 0 := by ring
    rw [hsum, Real.exp_zero, one_mul]
  have hright : Real.exp (-K * t) * g a = Real.exp (-K * (t - a)) * (φ a - A) := by
    dsimp [g]
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hleft, hright] at hmul
  linarith

/-- **Scalar affine Grönwall lower comparison**: if `φ` is continuous on `[a, b]` and satisfies
`K * (A - φ t) ≤ φ' t` on `(a, b)`, then
`exp (-K * (t - a)) * φ a + (1 - exp (-K * (t - a))) * A ≤ φ t` for all `t ∈ [a, b]`. -/
theorem ge_affine_exp_of_hasDerivAt_ge {φ φ' : ℝ → ℝ} {a b K A : ℝ}
    (hab : a ≤ b) (hφ : ContinuousOn φ (Set.Icc a b))
    (hd : ∀ t ∈ Set.Ioo a b, HasDerivAt φ (φ' t) t)
    (hge : ∀ t ∈ Set.Ioo a b, K * (A - φ t) ≤ φ' t) :
    ∀ t ∈ Set.Icc a b,
      Real.exp (-K * (t - a)) * φ a + (1 - Real.exp (-K * (t - a))) * A ≤ φ t := by
  intro t ht
  have hneg := le_affine_exp_of_hasDerivAt_le (φ := fun s ↦ -φ s) (φ' := fun s ↦ -φ' s)
    (A := -A) (K := K) hab hφ.neg (fun s hs ↦ (hd s hs).neg)
    (fun s hs ↦ by linarith [hge s hs]) t ht
  linarith

end ScalarGronwall

/-! ### Directional Grönwall bounds and the window-step inequality -/

section GronwallWindowStep

variable {ι : Type*} [Fintype ι] [Nonempty ι]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Directional Grönwall upper bound**: along a delayed convex-averaging trajectory on `[0, ∞)`
with row-sum bound `∑ j, w i j t ≤ K` (`0 ≤ K`), for any `n : ℕ`, direction `v`, agent `i`, and
times `n * τ ≤ t₀ ≤ t`,
`⟪z i t, v⟫ ≤ exp (-K * (t - t₀)) * ⟪z i t₀, v⟫ +
(1 - exp (-K * (t - t₀))) * windowProjMax z τ v (n * τ)`. -/
theorem IsDelayedAveragingOn.inner_le_gronwall
    {z : ι → ℝ → E} {w : ι → ι → ℝ → ℝ} {τMat : ι → ι → ℝ} {τ K : ℝ}
    (h : IsDelayedAveragingOn z w τMat τ 0) (hτ : 0 ≤ τ) (_ : 0 ≤ K)
    (hw : ∀ i : ι, ∀ t : ℝ, 0 < t → ∑ j : ι, w i j t ≤ K)
    (n : ℕ) (v : E) (i : ι) {t₀ t : ℝ} (ht₀ : (n : ℝ) * τ ≤ t₀) (ht : t₀ ≤ t) :
    ⟪z i t, v⟫ ≤
      Real.exp (-K * (t - t₀)) * ⟪z i t₀, v⟫ +
        (1 - Real.exp (-K * (t - t₀))) * windowProjMax z τ v ((n : ℝ) * τ) := by
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) * τ := mul_nonneg (Nat.cast_nonneg n) hτ
  have hsub : Set.Icc t₀ t ⊆ Set.Ici (0 - τ) := fun _ hr ↦ by
    have : t₀ ≤ _ := hr.1
    change 0 - τ ≤ _
    linarith
  have hφ : ContinuousOn (fun s : ℝ ↦ ⟪z i s, v⟫) (Set.Icc t₀ t) :=
    ((h.continuousOn i).mono hsub).inner continuousOn_const
  have hd : ∀ s ∈ Set.Ioo t₀ t,
      HasDerivAt (fun r : ℝ ↦ ⟪z i r, v⟫)
        ⟪∑ j : ι, w i j s • (z j (s - τMat i j) - z i s), v⟫ s := by
    intro s hs
    have hs_pos : 0 < s := by linarith [hs.1, ht₀, hn_nonneg]
    simpa using HasDerivAt.inner ℝ (h.hasDerivAt i s hs_pos) (hasDerivAt_const s v)
  have hle : ∀ s ∈ Set.Ioo t₀ t,
      ⟪∑ j : ι, w i j s • (z j (s - τMat i j) - z i s), v⟫ ≤
        K * (windowProjMax z τ v ((n : ℝ) * τ) - ⟪z i s, v⟫) := by
    intro s hs
    have hs_pos : 0 < s := by linarith [hs.1, ht₀, hn_nonneg]
    have hsi_ge : (n : ℝ) * τ - τ ≤ s := by linarith [hs.1, ht₀, hτ]
    have hzi_le : ⟪z i s, v⟫ ≤ windowProjMax z τ v ((n : ℝ) * τ) :=
      h.inner_le_windowProjMax hτ hn_nonneg v i hsi_ge
    rw [sum_inner]
    have hterm : ∑ j : ι, ⟪w i j s • (z j (s - τMat i j) - z i s), v⟫ ≤
        ∑ j : ι, w i j s * (windowProjMax z τ v ((n : ℝ) * τ) - ⟪z i s, v⟫) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [real_inner_smul_left, inner_sub_left]
      refine mul_le_mul_of_nonneg_left ?_ (h.weight_nonneg i j s hs_pos)
      have hdel_ge : (n : ℝ) * τ - τ ≤ s - τMat i j := by
        linarith [hs.1, ht₀, h.delay_le i j]
      linarith [h.inner_le_windowProjMax hτ hn_nonneg v j hdel_ge]
    calc
      ∑ j : ι, ⟪w i j s • (z j (s - τMat i j) - z i s), v⟫
          ≤ (∑ j : ι, w i j s) * (windowProjMax z τ v ((n : ℝ) * τ) - ⟪z i s, v⟫) := by
            simpa [Finset.sum_mul] using hterm
      _ ≤ K * (windowProjMax z τ v ((n : ℝ) * τ) - ⟪z i s, v⟫) :=
            mul_le_mul_of_nonneg_right (hw i s hs_pos) (sub_nonneg.mpr hzi_le)
  exact le_affine_exp_of_hasDerivAt_le ht hφ hd hle t ⟨ht, le_rfl⟩

/-- **Directional Grönwall lower bound**: symmetric lower estimate with `windowProjMin`. -/
theorem IsDelayedAveragingOn.gronwall_le_inner
    {z : ι → ℝ → E} {w : ι → ι → ℝ → ℝ} {τMat : ι → ι → ℝ} {τ K : ℝ}
    (h : IsDelayedAveragingOn z w τMat τ 0) (hτ : 0 ≤ τ) (hK : 0 ≤ K)
    (hw : ∀ i : ι, ∀ t : ℝ, 0 < t → ∑ j : ι, w i j t ≤ K)
    (n : ℕ) (v : E) (i : ι) {t₀ t : ℝ} (ht₀ : (n : ℝ) * τ ≤ t₀) (ht : t₀ ≤ t) :
    Real.exp (-K * (t - t₀)) * ⟪z i t₀, v⟫ +
        (1 - Real.exp (-K * (t - t₀))) * windowProjMin z τ v ((n : ℝ) * τ) ≤
      ⟪z i t, v⟫ := by
  have hmax := h.inner_le_gronwall hτ hK hw n (-v) i ht₀ ht
  rw [inner_neg_right, inner_neg_right, windowProjMax_neg] at hmax
  linarith

/-- **Pairwise directional Grönwall contraction**: for any vector `v` with `‖v‖ ≤ 1`,
`⟪z i t - z j t, v⟫ ≤ exp (-K * (t - t₀)) * ⟪z i t₀ - z j t₀, v⟫ +
(1 - exp (-K * (t - t₀))) * windowDiam z τ n`. -/
theorem IsDelayedAveragingOn.inner_sub_le_gronwall
    {z : ι → ℝ → E} {w : ι → ι → ℝ → ℝ} {τMat : ι → ι → ℝ} {τ K : ℝ}
    (h : IsDelayedAveragingOn z w τMat τ 0) (hτ : 0 ≤ τ) (hK : 0 ≤ K)
    (hw : ∀ i : ι, ∀ t : ℝ, 0 < t → ∑ j : ι, w i j t ≤ K)
    (n : ℕ) {v : E} (hv : ‖v‖ ≤ 1) (i j : ι) {t₀ t : ℝ} (ht₀ : (n : ℝ) * τ ≤ t₀)
    (ht : t₀ ≤ t) :
    ⟪z i t - z j t, v⟫ ≤
      Real.exp (-K * (t - t₀)) * ⟪z i t₀ - z j t₀, v⟫ +
        (1 - Real.exp (-K * (t - t₀))) * windowDiam z τ n := by
  have hi := h.inner_le_gronwall hτ hK hw n v i ht₀ ht
  have hj := h.gronwall_le_inner hτ hK hw n v j ht₀ ht
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) * τ := mul_nonneg (Nat.cast_nonneg n) hτ
  have hcontWin : ∀ k : ι, ContinuousOn (z k) (Set.Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ)) :=
    fun k ↦ (h.continuousOn k).mono fun r hr ↦ by
      have hr1 : (n : ℝ) * τ - τ ≤ r := hr.1
      change 0 - τ ≤ r
      linarith
  have hspread := windowProjMax_sub_windowProjMin_le_windowDiam hτ hcontWin hv
  have hexp_le : Real.exp (-K * (t - t₀)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sub_nonneg.mpr ht])
  have h1_nonneg : 0 ≤ 1 - Real.exp (-K * (t - t₀)) := sub_nonneg.mpr hexp_le
  have hmul : (1 - Real.exp (-K * (t - t₀))) *
      (windowProjMax z τ v ((n : ℝ) * τ) - windowProjMin z τ v ((n : ℝ) * τ)) ≤
      (1 - Real.exp (-K * (t - t₀))) * windowDiam z τ n :=
    mul_le_mul_of_nonneg_left hspread h1_nonneg
  rw [inner_sub_left, inner_sub_left]
  linarith

private lemma inner_unit_self_contract {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {u : F} (hu : u ≠ 0) : ‖u‖ = ⟪u, ‖u‖⁻¹ • u⟫ := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
    inv_mul_cancel₀ hu_pos.ne', one_mul]

/-- **Window-step inequality**:
`windowDiam z τ (n + 1) ≤ exp (-K * τ) * configDiam z (n * τ) +
(1 - exp (-K * τ)) * windowDiam z τ n`. -/
theorem IsDelayedAveragingOn.windowDiam_succ_le_step
    {z : ι → ℝ → E} {w : ι → ι → ℝ → ℝ} {τMat : ι → ι → ℝ} {τ K : ℝ}
    (h : IsDelayedAveragingOn z w τMat τ 0) (hτ : 0 ≤ τ) (hK : 0 ≤ K)
    (hw : ∀ i : ι, ∀ t : ℝ, 0 < t → ∑ j : ι, w i j t ≤ K) (n : ℕ) :
    windowDiam z τ (n + 1) ≤
      Real.exp (-K * τ) * configDiam z ((n : ℝ) * τ) +
        (1 - Real.exp (-K * τ)) * windowDiam z τ n := by
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) * τ := mul_nonneg (Nat.cast_nonneg n) hτ
  have hn1_nonneg : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * τ :=
    mul_nonneg (Nat.cast_nonneg (n + 1)) hτ
  have hcontWin : ∀ k : ι,
      ContinuousOn (z k) (Set.Icc (((n + 1 : ℕ) : ℝ) * τ - τ) (((n + 1 : ℕ) : ℝ) * τ)) :=
    fun k ↦ (h.continuousOn k).mono fun r hr ↦ by
      have hr1 : ((n + 1 : ℕ) : ℝ) * τ - τ ≤ r := hr.1
      change 0 - τ ≤ r
      linarith
  rw [windowDiam_le_iff hτ hcontWin]
  intro i j s hs t ht
  have hs_ge : (n : ℝ) * τ ≤ s := by push_cast at hs; linarith [hs.1]
  have hs_le : s ≤ (n : ℝ) * τ + τ := by push_cast at hs; linarith [hs.2]
  have ht_ge : (n : ℝ) * τ ≤ t := by push_cast at ht; linarith [ht.1]
  have ht_le : t ≤ (n : ℝ) * τ + τ := by push_cast at ht; linarith [ht.2]
  by_cases hu : z i s - z j t = 0
  · rw [hu, norm_zero]
    have hexp_nonneg : 0 ≤ Real.exp (-K * τ) := (Real.exp_pos _).le
    have h1_nonneg : 0 ≤ 1 - Real.exp (-K * τ) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
    exact add_nonneg (mul_nonneg hexp_nonneg (configDiam_nonneg _ _))
      (mul_nonneg h1_nonneg (windowDiam_nonneg _ _ _))
  let u : E := z i s - z j t
  let v : E := ‖u‖⁻¹ • u
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv_norm : ‖v‖ ≤ 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu_pos.ne']
  have hcont_n : ∀ k : ι, ContinuousOn (z k) (Set.Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ)) :=
    fun k ↦ (h.continuousOn k).mono fun r hr ↦ by
      have hr1 : (n : ℝ) * τ - τ ≤ r := hr.1
      change 0 - τ ≤ r
      linarith
  have hspread := windowProjMax_sub_windowProjMin_le_windowDiam hτ hcont_n hv_norm
  have hi_gron := h.inner_le_gronwall hτ hK hw n v i le_rfl hs_ge
  have hj_gron := h.gronwall_le_inner hτ hK hw n v j le_rfl ht_ge
  have hi_win : ⟪z i ((n : ℝ) * τ), v⟫ ≤ windowProjMax z τ v ((n : ℝ) * τ) :=
    inner_le_windowProjMax_of_mem hcont_n v i ⟨sub_le_self _ hτ, le_rfl⟩
  have hj_win : windowProjMin z τ v ((n : ℝ) * τ) ≤ ⟪z j ((n : ℝ) * τ), v⟫ :=
    windowProjMin_le_inner_of_mem hcont_n v j ⟨sub_le_self _ hτ, le_rfl⟩
  have hexp_s : Real.exp (-K * τ) ≤ Real.exp (-K * (s - (n : ℝ) * τ)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hexp_t : Real.exp (-K * τ) ≤ Real.exp (-K * (t - (n : ℝ) * τ)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hi_step : ⟪z i s, v⟫ ≤
      Real.exp (-K * τ) * ⟪z i ((n : ℝ) * τ), v⟫ +
        (1 - Real.exp (-K * τ)) * windowProjMax z τ v ((n : ℝ) * τ) := by
    have h1 : Real.exp (-K * (s - (n : ℝ) * τ)) * ⟪z i ((n : ℝ) * τ), v⟫ +
          (1 - Real.exp (-K * (s - (n : ℝ) * τ))) * windowProjMax z τ v ((n : ℝ) * τ) =
        windowProjMax z τ v ((n : ℝ) * τ) -
          Real.exp (-K * (s - (n : ℝ) * τ)) *
            (windowProjMax z τ v ((n : ℝ) * τ) - ⟪z i ((n : ℝ) * τ), v⟫) := by ring
    have h2 : Real.exp (-K * τ) * ⟪z i ((n : ℝ) * τ), v⟫ +
          (1 - Real.exp (-K * τ)) * windowProjMax z τ v ((n : ℝ) * τ) =
        windowProjMax z τ v ((n : ℝ) * τ) -
          Real.exp (-K * τ) *
            (windowProjMax z τ v ((n : ℝ) * τ) - ⟪z i ((n : ℝ) * τ), v⟫) := by ring
    rw [h1] at hi_gron
    rw [h2]
    nlinarith [sub_nonneg.mpr hi_win]
  have hj_step :
      Real.exp (-K * τ) * ⟪z j ((n : ℝ) * τ), v⟫ +
        (1 - Real.exp (-K * τ)) * windowProjMin z τ v ((n : ℝ) * τ) ≤ ⟪z j t, v⟫ := by
    have h1 : Real.exp (-K * (t - (n : ℝ) * τ)) * ⟪z j ((n : ℝ) * τ), v⟫ +
          (1 - Real.exp (-K * (t - (n : ℝ) * τ))) * windowProjMin z τ v ((n : ℝ) * τ) =
        windowProjMin z τ v ((n : ℝ) * τ) +
          Real.exp (-K * (t - (n : ℝ) * τ)) *
            (⟪z j ((n : ℝ) * τ), v⟫ - windowProjMin z τ v ((n : ℝ) * τ)) := by ring
    have h2 : Real.exp (-K * τ) * ⟪z j ((n : ℝ) * τ), v⟫ +
          (1 - Real.exp (-K * τ)) * windowProjMin z τ v ((n : ℝ) * τ) =
        windowProjMin z τ v ((n : ℝ) * τ) +
          Real.exp (-K * τ) *
            (⟪z j ((n : ℝ) * τ), v⟫ - windowProjMin z τ v ((n : ℝ) * τ)) := by ring
    rw [h1] at hj_gron
    rw [h2]
    nlinarith [sub_nonneg.mpr hj_win]
  have hcs : ⟪z i ((n : ℝ) * τ) - z j ((n : ℝ) * τ), v⟫ ≤ configDiam z ((n : ℝ) * τ) :=
    (real_inner_le_norm _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hv_norm).trans (norm_sub_le_configDiam z _ i j))
  have h1_nonneg : 0 ≤ 1 - Real.exp (-K * τ) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  have hexp_nonneg : 0 ≤ Real.exp (-K * τ) := (Real.exp_pos _).le
  rw [inner_sub_left] at hcs
  calc
    ‖z i s - z j t‖ = ⟪u, v⟫ := inner_unit_self_contract hu
    _ = ⟪z i s, v⟫ - ⟪z j t, v⟫ := inner_sub_left _ _ _
    _ ≤ Real.exp (-K * τ) * (⟪z i ((n : ℝ) * τ), v⟫ - ⟪z j ((n : ℝ) * τ), v⟫) +
          (1 - Real.exp (-K * τ)) *
            (windowProjMax z τ v ((n : ℝ) * τ) - windowProjMin z τ v ((n : ℝ) * τ)) := by
          linarith
    _ ≤ Real.exp (-K * τ) * configDiam z ((n : ℝ) * τ) +
          (1 - Real.exp (-K * τ)) * windowDiam z τ n := by
          gcongr

end GronwallWindowStep

/-! ### Pairwise contraction mechanisms -/

section PairwiseContraction

/-- Contraction constant $C_1 = 1 - \frac{\alpha}{K}(1 - \mathrm{e}^{-K\tau})$ for common-influencer
and stationary-anchor mechanisms. -/
@[expose] noncomputable def contractionFactorOne (α K τ : ℝ) : ℝ :=
  1 - (α / K) * (1 - Real.exp (-K * τ))

/-- Definitional equality for `PaperLib.Dynamics.contractionFactorOne`. -/
theorem contractionFactorOne_def (α K τ : ℝ) :
    contractionFactorOne α K τ = 1 - (α / K) * (1 - Real.exp (-K * τ)) := rfl

@[simp]
theorem contractionFactorOne_zero_left (K τ : ℝ) :
    contractionFactorOne 0 K τ = 1 := by
  simp [contractionFactorOne_def]

@[simp]
theorem contractionFactorOne_zero_right (α K : ℝ) :
    contractionFactorOne α K 0 = 1 := by
  simp [contractionFactorOne_def]

/-- Positivity of `PaperLib.Dynamics.contractionFactorOne` when `α ≤ K`, `0 < K`, and `0 < τ`. -/
theorem contractionFactorOne_pos {α K τ : ℝ} (hK : 0 < K) (hαK : α ≤ K) (hτ : 0 < τ) :
    0 < contractionFactorOne α K τ := by
  rw [contractionFactorOne_def]
  have h1 : α / K ≤ 1 := (div_le_one hK).mpr hαK
  have h2 : 0 < Real.exp (-K * τ) := Real.exp_pos _
  have h4 : 0 ≤ 1 - Real.exp (-K * τ) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  nlinarith

/-- Strict contraction `contractionFactorOne α K τ < 1` when `0 < α`, `0 < K`, and `0 < τ`. -/
theorem contractionFactorOne_lt_one {α K τ : ℝ} (hα : 0 < α) (hK : 0 < K) (hτ : 0 < τ) :
    contractionFactorOne α K τ < 1 := by
  rw [contractionFactorOne_def]
  have h1 : 0 < α / K := div_pos hα hK
  have h2 : 0 < 1 - Real.exp (-K * τ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  linarith [mul_pos h1 h2]

/-- Sub-interval length $\delta = \min(\tau, \frac{\ln(3/2)}{K})$ used in the two-agent mutual
delayed coupling estimate. -/
@[expose] noncomputable def twoAgentDelta (K τ : ℝ) : ℝ :=
  min τ (Real.log (3 / 2) / K)

/-- Definitional equality for `PaperLib.Dynamics.twoAgentDelta`. -/
theorem twoAgentDelta_def (K τ : ℝ) :
    twoAgentDelta K τ = min τ (Real.log (3 / 2) / K) := rfl

/-- Positivity of `PaperLib.Dynamics.twoAgentDelta` when `0 < K` and `0 < τ`. -/
theorem twoAgentDelta_pos {K τ : ℝ} (hK : 0 < K) (hτ : 0 < τ) : 0 < twoAgentDelta K τ :=
  lt_min hτ (div_pos (Real.log_pos (by norm_num)) hK)

/-- Upper bound `twoAgentDelta K τ ≤ τ`. -/
theorem twoAgentDelta_le (K τ : ℝ) : twoAgentDelta K τ ≤ τ :=
  min_le_left _ _

private lemma two_thirds_le_exp_neg_mul_twoAgentDelta {K τ : ℝ} (hK : 0 < K) :
    (2 / 3 : ℝ) ≤ Real.exp (-K * twoAgentDelta K τ) := by
  have hle : twoAgentDelta K τ ≤ Real.log (3 / 2) / K := by
    rw [twoAgentDelta_def]
    exact min_le_right _ _
  have hK_le : K * twoAgentDelta K τ ≤ Real.log (3 / 2) := (le_div_iff₀' hK).mp hle
  have hneg : -Real.log (3 / 2) ≤ -K * twoAgentDelta K τ := by linarith
  have hexp : Real.exp (-Real.log (3 / 2)) ≤ Real.exp (-K * twoAgentDelta K τ) :=
    Real.exp_le_exp.mpr hneg
  rwa [Real.exp_neg, Real.exp_log (by norm_num), inv_div] at hexp

/-- Contraction constant
$C_2 = \max\bigl\{1 - \frac{1}{2}\mathrm{e}^{-K\tau},\ 1 - \frac{\alpha}{4K}(1 -
\mathrm{e}^{-K\delta})\bigr\}$
for autonomous two-agent mutual delayed coupling. -/
@[expose] noncomputable def contractionFactorTwo (α K τ : ℝ) : ℝ :=
  max (1 - (1 / 2 : ℝ) * Real.exp (-K * τ))
    (1 - (α / (4 * K)) * (1 - Real.exp (-K * twoAgentDelta K τ)))

/-- Definitional equality for `PaperLib.Dynamics.contractionFactorTwo`. -/
theorem contractionFactorTwo_def (α K τ : ℝ) :
    contractionFactorTwo α K τ =
      max (1 - (1 / 2 : ℝ) * Real.exp (-K * τ))
        (1 - (α / (4 * K)) * (1 - Real.exp (-K * twoAgentDelta K τ))) := rfl

/-- Positivity of `PaperLib.Dynamics.contractionFactorTwo` when `α ≤ K`, `0 < K`, and `0 < τ`. -/
theorem contractionFactorTwo_pos {α K τ : ℝ} (hK : 0 < K) (hτ : 0 < τ) :
    0 < contractionFactorTwo α K τ := by
  rw [contractionFactorTwo_def]
  have h1 : Real.exp (-K * τ) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  exact lt_max_of_lt_left (by linarith)

/-- Strict contraction `contractionFactorTwo α K τ < 1` when `0 < α`, `0 < K`, and `0 < τ`. -/
theorem contractionFactorTwo_lt_one {α K τ : ℝ} (hα : 0 < α) (hK : 0 < K) (hτ : 0 < τ) :
    contractionFactorTwo α K τ < 1 := by
  rw [contractionFactorTwo_def, max_lt_iff]
  have hδ : 0 < twoAgentDelta K τ := twoAgentDelta_pos hK hτ
  have he1 : 0 < Real.exp (-K * τ) := Real.exp_pos _
  have he2 : 0 < 1 - Real.exp (-K * twoAgentDelta K τ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hfrac : 0 < α / (4 * K) := div_pos hα (by linarith)
  exact ⟨by linarith, by linarith [mul_pos hfrac he2]⟩

variable {ι : Type*} [Fintype ι] [Nonempty ι]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma cast_nat_sub_one_mul {n : ℕ} (hn : 2 ≤ n) (τ : ℝ) :
    ((n - 1 : ℕ) : ℝ) * τ = (n : ℝ) * τ - τ := by
  have hn1 : 1 ≤ n := by omega
  rw [Nat.cast_sub hn1, Nat.cast_one]
  ring

private lemma cast_nat_sub_two_mul {n : ℕ} (hn : 2 ≤ n) (τ : ℝ) :
    ((n - 2 : ℕ) : ℝ) * τ = (n : ℝ) * τ - 2 * τ := by
  rw [Nat.cast_sub hn, Nat.cast_two]
  ring

private lemma single_le_sum_of_nonpos {α : Type*} {s : Finset α} {f : α → ℝ}
    (hf : ∀ a ∈ s, f a ≤ 0) {a : α} (ha : a ∈ s) :
    ∑ x ∈ s, f x ≤ f a := by
  have hge := Finset.single_le_sum (f := fun x ↦ -f x) (fun x hx ↦ neg_nonneg.mpr (hf x hx)) ha
  rw [Finset.sum_neg_distrib] at hge
  linarith

private lemma unit_smul_inv_norm_le_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : F} (hu : u ≠ 0) : ‖‖u‖⁻¹ • u‖ ≤ 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_pos_iff.mpr hu).ne']

omit [Nonempty ι] in
private lemma continuousOn_window_Icc {z : ι → ℝ → E} {w : ι → ι → ℝ → ℝ} {τMat : ι → ι → ℝ}
    {τ T : ℝ} (h : IsDelayedAveragingOn z w τMat τ 0) (hT : 0 ≤ T) (l : ι) :
    ContinuousOn (z l) (Set.Icc (T - τ) T) :=
  (h.continuousOn l).mono fun r hr ↦ by
    have hr1 : T - τ ≤ r := hr.1
    change 0 - τ ≤ r
    linarith

private lemma cast_nat_sub_two_add {n : ℕ} (hn : 2 ≤ n) (τ : ℝ) :
    ((n - 2 : ℕ) : ℝ) * τ + τ = ((n - 1 : ℕ) : ℝ) * τ := by
  rw [cast_nat_sub_two_mul hn, cast_nat_sub_one_mul hn]
  ring

private lemma sum_weight_inner_sub_le
    {z : ι → ℝ → E} {w : ι → ι → ℝ → ℝ} {τMat : ι → ι → ℝ} {τ K α : ℝ}
    (h : IsDelayedAveragingOn z w τMat τ 0) (hτ : 0 < τ)
    (hw : ∀ m : ι, ∀ t : ℝ, 0 < t → ∑ l : ι, w m l t ≤ K)
    {n : ℕ} (hn : 2 ≤ n) (i k : ι) (v : E)
    {t : ℝ} (ht : t ∈ Set.Ioc (((n - 1 : ℕ) : ℝ) * τ) ((n : ℝ) * τ))
    (hik : α ≤ w i k t) :
    ⟪∑ l : ι, w i l t • (z l (t - τMat i l) - z i t), v⟫ ≤
      α * (⟪z k (t - τMat i k), v⟫ - windowProjMax z τ v (((n - 2 : ℕ) : ℝ) * τ)) +
        K * (windowProjMax z τ v (((n - 2 : ℕ) : ℝ) * τ) - ⟪z i t, v⟫) := by
  let T : ℝ := ((n - 2 : ℕ) : ℝ) * τ
  let M := windowProjMax z τ v T
  have hT_nonneg : 0 ≤ T := mul_nonneg (Nat.cast_nonneg _) hτ.le
  have hTa : T + τ = ((n - 1 : ℕ) : ℝ) * τ := cast_nat_sub_two_add hn τ
  have ht_pos : 0 < t := by linarith [ht.1, mul_nonneg (Nat.cast_nonneg (n - 1)) hτ.le]
  have hti_ge : T - τ ≤ t := by linarith [ht.1, hTa]
  have hzi_le : ⟪z i t, v⟫ ≤ M := h.inner_le_windowProjMax hτ.le hT_nonneg v i hti_ge
  rw [sum_inner]
  have hdecomp :
      ∑ l : ι, ⟪w i l t • (z l (t - τMat i l) - z i t), v⟫ =
        ∑ l : ι, w i l t * (⟪z l (t - τMat i l), v⟫ - M) +
          (∑ l : ι, w i l t) * (M - ⟪z i t, v⟫) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [real_inner_smul_left, inner_sub_left]
    ring
  rw [hdecomp]
  have h1 : ∑ l : ι, w i l t * (⟪z l (t - τMat i l), v⟫ - M) ≤
      w i k t * (⟪z k (t - τMat i k), v⟫ - M) := by
    refine single_le_sum_of_nonpos (f := fun l ↦ w i l t * (⟪z l (t - τMat i l), v⟫ - M))
      (fun l _ ↦ ?_) (Finset.mem_univ k)
    have hdel : T - τ ≤ t - τMat i l := by linarith [ht.1, hTa, h.delay_le i l]
    exact mul_nonpos_of_nonneg_of_nonpos (h.weight_nonneg i l t ht_pos)
      (sub_nonpos.mpr (h.inner_le_windowProjMax hτ.le hT_nonneg v l hdel))
  have h1' : w i k t * (⟪z k (t - τMat i k), v⟫ - M) ≤ α * (⟪z k (t - τMat i k), v⟫ - M) := by
    have hdelk : T - τ ≤ t - τMat i k := by linarith [ht.1, hTa, h.delay_le i k]
    have hnonpos : ⟪z k (t - τMat i k), v⟫ - M ≤ 0 :=
      sub_nonpos.mpr (h.inner_le_windowProjMax hτ.le hT_nonneg v k hdelk)
    exact mul_le_mul_of_nonpos_right hik hnonpos
  have h2 : (∑ l : ι, w i l t) * (M - ⟪z i t, v⟫) ≤ K * (M - ⟪z i t, v⟫) :=
    mul_le_mul_of_nonneg_right (hw i t ht_pos) (sub_nonneg.mpr hzi_le)
  linarith

private lemma ge_sum_weight_inner_sub
    {z : ι → ℝ → E} {w : ι → ι → ℝ → ℝ} {τMat : ι → ι → ℝ} {τ K α : ℝ}
    (h : IsDelayedAveragingOn z w τMat τ 0) (hτ : 0 < τ)
    (hw : ∀ m : ι, ∀ t : ℝ, 0 < t → ∑ l : ι, w m l t ≤ K)
    {n : ℕ} (hn : 2 ≤ n) (j k : ι) (v : E)
    {t : ℝ} (ht : t ∈ Set.Ioc (((n - 1 : ℕ) : ℝ) * τ) ((n : ℝ) * τ))
    (hjk : α ≤ w j k t) :
    α * (⟪z k (t - τMat j k), v⟫ - windowProjMin z τ v (((n - 2 : ℕ) : ℝ) * τ)) +
        K * (windowProjMin z τ v (((n - 2 : ℕ) : ℝ) * τ) - ⟪z j t, v⟫) ≤
      ⟪∑ l : ι, w j l t • (z l (t - τMat j l) - z j t), v⟫ := by
  have hup := sum_weight_inner_sub_le h hτ hw hn j k (-v) ht hjk
  rw [inner_neg_right, inner_neg_right, inner_neg_right, windowProjMax_neg] at hup
  linarith

private lemma norm_sub_le_contractionFactorOne_of_deriv
    {z : ι → ℝ → E} {w : ι → ι → ℝ → ℝ} {τMat : ι → ι → ℝ} {τ K α : ℝ}
    (h : IsDelayedAveragingOn z w τMat τ 0) (hτ : 0 < τ) (hαK : α ≤ K) (hK : 0 < K)
    {n : ℕ} (hn : 2 ≤ n) (i j : ι)
    (hderiv : ∀ v : E, ∀ t ∈ Set.Ioo (((n - 1 : ℕ) : ℝ) * τ) ((n : ℝ) * τ),
      ⟪(∑ l : ι, w i l t • (z l (t - τMat i l) - z i t)) -
        (∑ l : ι, w j l t • (z l (t - τMat j l) - z j t)), v⟫ ≤
        K * (((1 - α / K) * (windowProjMax z τ v (((n - 2 : ℕ) : ℝ) * τ) -
          windowProjMin z τ v (((n - 2 : ℕ) : ℝ) * τ))) - ⟪z i t - z j t, v⟫)) :
    ‖z i ((n : ℝ) * τ) - z j ((n : ℝ) * τ)‖ ≤
      contractionFactorOne α K τ * windowDiam z τ (n - 2) := by
  by_cases hu : z i ((n : ℝ) * τ) - z j ((n : ℝ) * τ) = 0
  · rw [hu, norm_zero]
    exact mul_nonneg (contractionFactorOne_pos hK hαK hτ).le (windowDiam_nonneg z τ (n - 2))
  let u : E := z i ((n : ℝ) * τ) - z j ((n : ℝ) * τ)
  let v : E := ‖u‖⁻¹ • u
  have hv_norm : ‖v‖ ≤ 1 := unit_smul_inv_norm_le_one hu
  let T : ℝ := ((n - 2 : ℕ) : ℝ) * τ
  let a : ℝ := ((n - 1 : ℕ) : ℝ) * τ
  let b : ℝ := (n : ℝ) * τ
  have hT_nonneg : 0 ≤ T := mul_nonneg (Nat.cast_nonneg _) hτ.le
  have hab : a ≤ b := by
    dsimp [a, b]
    rw [cast_nat_sub_one_mul hn]
    linarith
  have hTa : T + τ = a := cast_nat_sub_two_add hn τ
  have hab_diff : b - a = τ := by
    dsimp [a, b]
    rw [cast_nat_sub_one_mul hn]
    ring
  let M := windowProjMax z τ v T
  let m := windowProjMin z τ v T
  have hcontWin : ∀ l : ι, ContinuousOn (z l) (Set.Icc (T - τ) T) :=
    continuousOn_window_Icc h hT_nonneg
  have hspread : M - m ≤ windowDiam z τ (n - 2) :=
    windowProjMax_sub_windowProjMin_le_windowDiam hτ.le hcontWin hv_norm
  have hsub_ci : Set.Icc a b ⊆ Set.Ici (0 - τ) := fun r hr ↦ by
    have hr1 : a ≤ r := hr.1
    change 0 - τ ≤ r
    linarith
  have hφ_cont : ContinuousOn (fun t : ℝ ↦ ⟪z i t - z j t, v⟫) (Set.Icc a b) :=
    (((h.continuousOn i).sub (h.continuousOn j)).mono hsub_ci).inner continuousOn_const
  have hφ_deriv : ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun s : ℝ ↦ ⟪z i s - z j s, v⟫)
        ⟪(∑ l : ι, w i l t • (z l (t - τMat i l) - z i t)) -
          (∑ l : ι, w j l t • (z l (t - τMat j l) - z j t)), v⟫ t := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    simpa using HasDerivAt.inner ℝ
      ((h.hasDerivAt i t ht_pos).sub (h.hasDerivAt j t ht_pos)) (hasDerivAt_const t v)
  have hgron := le_affine_exp_of_hasDerivAt_le hab hφ_cont hφ_deriv (hderiv v) b ⟨hab, le_rfl⟩
  rw [hab_diff] at hgron
  have ha_ge : T - τ ≤ a := by linarith [hTa, hτ]
  have hinit : ⟪z i a - z j a, v⟫ ≤ M - m := by
    rw [inner_sub_left]
    linarith [h.inner_le_windowProjMax hτ.le hT_nonneg v i ha_ge,
      h.windowProjMin_le_inner hτ.le hT_nonneg v j ha_ge]
  have halg : Real.exp (-K * τ) * (M - m) + (1 - Real.exp (-K * τ)) * ((1 - α / K) * (M - m)) =
      contractionFactorOne α K τ * (M - m) := by
    rw [contractionFactorOne_def]
    ring
  have hnorm_eq : ‖z i b - z j b‖ = ⟪z i b - z j b, v⟫ := inner_unit_self_contract hu
  have hpos_C1 : 0 ≤ contractionFactorOne α K τ := (contractionFactorOne_pos hK hαK hτ).le
  calc
    ‖z i b - z j b‖ = ⟪z i b - z j b, v⟫ := hnorm_eq
    _ ≤ Real.exp (-K * τ) * ⟪z i a - z j a, v⟫ +
          (1 - Real.exp (-K * τ)) * ((1 - α / K) * (M - m)) := hgron
    _ ≤ Real.exp (-K * τ) * (M - m) +
          (1 - Real.exp (-K * τ)) * ((1 - α / K) * (M - m)) := by gcongr
    _ = contractionFactorOne α K τ * (M - m) := halg
    _ ≤ contractionFactorOne α K τ * windowDiam z τ (n - 2) :=
          mul_le_mul_of_nonneg_left hspread hpos_C1

/-- **Pairwise contraction mechanism (i): Common influencer**.
If `k` influences both `i` and `j` with equal delay `τMat i k = τMat j k` and weights
`w i k t, w j k t ≥ α` on `((n - 1) * τ, n * τ]` (`2 ≤ n`), then
`‖z i (n * τ) - z j (n * τ)‖ ≤ contractionFactorOne α K τ * windowDiam z τ (n - 2)`. -/
theorem IsDelayedAveragingOn.norm_sub_le_contractionFactorOne_of_commonInfluencer
    {z : ι → ℝ → E} {w : ι → ι → ℝ → ℝ} {τMat : ι → ι → ℝ} {τ K α : ℝ}
    (h : IsDelayedAveragingOn z w τMat τ 0) (hτ : 0 < τ) (hα : 0 < α) (hαK : α ≤ K)
    (hw : ∀ m : ι, ∀ t : ℝ, 0 < t → ∑ l : ι, w m l t ≤ K)
    {n : ℕ} (hn : 2 ≤ n) (i j k : ι) (hdel : τMat i k = τMat j k)
    (hik : ∀ t ∈ Set.Ioc (((n - 1 : ℕ) : ℝ) * τ) ((n : ℝ) * τ), α ≤ w i k t)
    (hjk : ∀ t ∈ Set.Ioc (((n - 1 : ℕ) : ℝ) * τ) ((n : ℝ) * τ), α ≤ w j k t) :
    ‖z i ((n : ℝ) * τ) - z j ((n : ℝ) * τ)‖ ≤
      contractionFactorOne α K τ * windowDiam z τ (n - 2) := by
  have hK : 0 < K := hα.trans_le hαK
  refine norm_sub_le_contractionFactorOne_of_deriv h hτ hαK hK hn i j fun v t ht ↦ ?_
  have ht_Ioc : t ∈ Set.Ioc (((n - 1 : ℕ) : ℝ) * τ) ((n : ℝ) * τ) := ⟨ht.1, ht.2.le⟩
  have hsum_i := sum_weight_inner_sub_le h hτ hw hn i k v ht_Ioc (hik t ht_Ioc)
  have hsum_j := ge_sum_weight_inner_sub h hτ hw hn j k v ht_Ioc (hjk t ht_Ioc)
  rw [inner_sub_left]
  have hcancel :
      α * (⟪z k (t - τMat i k), v⟫ - windowProjMax z τ v (((n - 2 : ℕ) : ℝ) * τ)) +
          K * (windowProjMax z τ v (((n - 2 : ℕ) : ℝ) * τ) - ⟪z i t, v⟫) -
        (α * (⟪z k (t - τMat j k), v⟫ - windowProjMin z τ v (((n - 2 : ℕ) : ℝ) * τ)) +
          K * (windowProjMin z τ v (((n - 2 : ℕ) : ℝ) * τ) - ⟪z j t, v⟫)) =
        K * (((1 - α / K) * (windowProjMax z τ v (((n - 2 : ℕ) : ℝ) * τ) -
          windowProjMin z τ v (((n - 2 : ℕ) : ℝ) * τ))) - ⟪z i t - z j t, v⟫) := by
    rw [hdel, inner_sub_left]
    have hK_ne : K ≠ 0 := hK.ne'
    field_simp
    ring
  linarith

/-- **Pairwise contraction mechanism (ii): Stationary anchor**.
If `j` is stationary (`w j l t = 0`) on `((n - 1) * τ, n * τ]` and `i` is attracted to `j` with
delay `τMat i j = 0` and weight `w i j t ≥ α` on `((n - 1) * τ, n * τ]` (`2 ≤ n`), then
`‖z i (n * τ) - z j (n * τ)‖ ≤ contractionFactorOne α K τ * windowDiam z τ (n - 2)`. -/
theorem IsDelayedAveragingOn.norm_sub_le_contractionFactorOne_of_stationaryAnchor
    {z : ι → ℝ → E} {w : ι → ι → ℝ → ℝ} {τMat : ι → ι → ℝ} {τ K α : ℝ}
    (h : IsDelayedAveragingOn z w τMat τ 0) (hτ : 0 < τ) (hα : 0 < α) (hαK : α ≤ K)
    (hw : ∀ m : ι, ∀ t : ℝ, 0 < t → ∑ l : ι, w m l t ≤ K)
    {n : ℕ} (hn : 2 ≤ n) (i j : ι) (hdel : τMat i j = 0)
    (hwj : ∀ l : ι, ∀ t ∈ Set.Ioc (((n - 1 : ℕ) : ℝ) * τ) ((n : ℝ) * τ), w j l t = 0)
    (hij : ∀ t ∈ Set.Ioc (((n - 1 : ℕ) : ℝ) * τ) ((n : ℝ) * τ), α ≤ w i j t) :
    ‖z i ((n : ℝ) * τ) - z j ((n : ℝ) * τ)‖ ≤
      contractionFactorOne α K τ * windowDiam z τ (n - 2) := by
  have hK : 0 < K := hα.trans_le hαK
  refine norm_sub_le_contractionFactorOne_of_deriv h hτ hαK hK hn i j fun v t ht ↦ ?_
  have ht_Ioc : t ∈ Set.Ioc (((n - 1 : ℕ) : ℝ) * τ) ((n : ℝ) * τ) := ⟨ht.1, ht.2.le⟩
  have hsum_i := sum_weight_inner_sub_le h hτ hw hn i j v ht_Ioc (hij t ht_Ioc)
  rw [hdel, sub_zero] at hsum_i
  have hT_nonneg : 0 ≤ ((n - 2 : ℕ) : ℝ) * τ := mul_nonneg (Nat.cast_nonneg _) hτ.le
  have hTa : ((n - 2 : ℕ) : ℝ) * τ + τ = ((n - 1 : ℕ) : ℝ) * τ := cast_nat_sub_two_add hn τ
  have hzj_ge : windowProjMin z τ v (((n - 2 : ℕ) : ℝ) * τ) ≤ ⟪z j t, v⟫ :=
    h.windowProjMin_le_inner hτ.le hT_nonneg v j (by linarith [ht.1, hTa])
  have hsum_j :
      ⟪∑ l : ι, w j l t • (z l (t - τMat j l) - z j t), v⟫ = 0 := by
    rw [Finset.sum_eq_zero]
    · simp
    · intro l _
      rw [hwj l t ht_Ioc, zero_smul]
  have hlow_j :
      α * (⟪z j t, v⟫ - windowProjMin z τ v (((n - 2 : ℕ) : ℝ) * τ)) +
        K * (windowProjMin z τ v (((n - 2 : ℕ) : ℝ) * τ) - ⟪z j t, v⟫) ≤ 0 := by
    have h1 :
        α * (⟪z j t, v⟫ - windowProjMin z τ v (((n - 2 : ℕ) : ℝ) * τ)) +
            K * (windowProjMin z τ v (((n - 2 : ℕ) : ℝ) * τ) - ⟪z j t, v⟫) =
          -(K - α) * (⟪z j t, v⟫ - windowProjMin z τ v (((n - 2 : ℕ) : ℝ) * τ)) := by
      ring
    rw [h1]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hzj_ge)
  rw [inner_sub_left, hsum_j, sub_zero]
  have halg :
      α * (⟪z j t, v⟫ - windowProjMax z τ v (((n - 2 : ℕ) : ℝ) * τ)) +
          K * (windowProjMax z τ v (((n - 2 : ℕ) : ℝ) * τ) - ⟪z i t, v⟫) -
        (α * (⟪z j t, v⟫ - windowProjMin z τ v (((n - 2 : ℕ) : ℝ) * τ)) +
          K * (windowProjMin z τ v (((n - 2 : ℕ) : ℝ) * τ) - ⟪z j t, v⟫)) =
        K * (((1 - α / K) * (windowProjMax z τ v (((n - 2 : ℕ) : ℝ) * τ) -
          windowProjMin z τ v (((n - 2 : ℕ) : ℝ) * τ))) - ⟪z i t - z j t, v⟫) := by
    rw [inner_sub_left]
    have hK_ne : K ≠ 0 := hK.ne'
    field_simp
    ring
  linarith

private lemma twoAgent_inner_le_upper
    {z : ι → ℝ → E} {w : ι → ι → ℝ → ℝ} {τMat : ι → ι → ℝ} {τ K : ℝ}
    (h : IsDelayedAveragingOn z w τMat τ 0) (hτ : 0 < τ) (_ : 0 < K)
    {n : ℕ} (_ : 2 ≤ n) (i₁ i₂ : ι) (_ : i₁ ≠ i₂) (v : E)
    (hzero : ∀ l : ι, l ≠ i₂ → ∀ t ∈ Set.Ioc (((n - 2 : ℕ) : ℝ) * τ) ((n : ℝ) * τ),
      w i₁ l t = 0)
    (hw_le : ∀ t ∈ Set.Ioc (((n - 2 : ℕ) : ℝ) * τ) ((n : ℝ) * τ), w i₁ i₂ t ≤ K)
    {a b : ℝ} (ha : ((n - 2 : ℕ) : ℝ) * τ ≤ a) (hab : a ≤ b) (hb : b ≤ (n : ℝ) * τ) :
    ⟪z i₁ b, v⟫ ≤
      Real.exp (-K * (b - a)) * ⟪z i₁ a, v⟫ +
        (1 - Real.exp (-K * (b - a))) * windowProjMax z τ v (((n - 2 : ℕ) : ℝ) * τ) := by
  let T : ℝ := ((n - 2 : ℕ) : ℝ) * τ
  have hT_nonneg : 0 ≤ T := mul_nonneg (Nat.cast_nonneg _) hτ.le
  have hsub : Set.Icc a b ⊆ Set.Ici (0 - τ) := fun r hr ↦ by
    have hr1 : a ≤ r := hr.1
    change 0 - τ ≤ r
    linarith
  have hφ : ContinuousOn (fun t : ℝ ↦ ⟪z i₁ t, v⟫) (Set.Icc a b) :=
    ((h.continuousOn i₁).mono hsub).inner continuousOn_const
  have hd : ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun s : ℝ ↦ ⟪z i₁ s, v⟫)
        ⟪∑ l : ι, w i₁ l t • (z l (t - τMat i₁ l) - z i₁ t), v⟫ t := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1, ha, hT_nonneg]
    simpa using HasDerivAt.inner ℝ (h.hasDerivAt i₁ t ht_pos) (hasDerivAt_const t v)
  have hle : ∀ t ∈ Set.Ioo a b,
      ⟪∑ l : ι, w i₁ l t • (z l (t - τMat i₁ l) - z i₁ t), v⟫ ≤
        K * (windowProjMax z τ v T - ⟪z i₁ t, v⟫) := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1, ha, hT_nonneg]
    have ht_Ioc : t ∈ Set.Ioc T ((n : ℝ) * τ) := ⟨by linarith [ht.1, ha], ht.2.le.trans hb⟩
    have hsum_eq :
        ∑ l : ι, w i₁ l t • (z l (t - τMat i₁ l) - z i₁ t) =
          w i₁ i₂ t • (z i₂ (t - τMat i₁ i₂) - z i₁ t) := by
      refine Finset.sum_eq_single i₂ (fun l _ hl ↦ ?_)
        (fun hnot ↦ (hnot (Finset.mem_univ i₂)).elim)
      rw [hzero l hl t ht_Ioc, zero_smul]
    rw [hsum_eq, real_inner_smul_left, inner_sub_left]
    have hdel : T - τ ≤ t - τMat i₁ i₂ := by linarith [ht.1, ha, h.delay_le i₁ i₂]
    have hdel_le : ⟪z i₂ (t - τMat i₁ i₂), v⟫ ≤ windowProjMax z τ v T :=
      h.inner_le_windowProjMax hτ.le hT_nonneg v i₂ hdel
    have hcur_le : ⟪z i₁ t, v⟫ ≤ windowProjMax z τ v T :=
      h.inner_le_windowProjMax hτ.le hT_nonneg v i₁ (by linarith [ht.1, ha, hτ])
    have h1 : w i₁ i₂ t * (⟪z i₂ (t - τMat i₁ i₂), v⟫ - ⟪z i₁ t, v⟫) ≤
        w i₁ i₂ t * (windowProjMax z τ v T - ⟪z i₁ t, v⟫) :=
      mul_le_mul_of_nonneg_left (by linarith) (h.weight_nonneg i₁ i₂ t ht_pos)
    have h2 : w i₁ i₂ t * (windowProjMax z τ v T - ⟪z i₁ t, v⟫) ≤
        K * (windowProjMax z τ v T - ⟪z i₁ t, v⟫) :=
      mul_le_mul_of_nonneg_right (hw_le t ht_Ioc) (sub_nonneg.mpr hcur_le)
    exact h1.trans h2
  exact le_affine_exp_of_hasDerivAt_le hab hφ hd hle b ⟨hab, le_rfl⟩

private lemma twoAgent_ge_lower
    {z : ι → ℝ → E} {w : ι → ι → ℝ → ℝ} {τMat : ι → ι → ℝ} {τ K : ℝ}
    (h : IsDelayedAveragingOn z w τMat τ 0) (hτ : 0 < τ) (hK : 0 < K)
    {n : ℕ} (hn : 2 ≤ n) (i₁ i₂ : ι) (hne : i₁ ≠ i₂) (v : E)
    (hzero : ∀ l : ι, l ≠ i₂ → ∀ t ∈ Set.Ioc (((n - 2 : ℕ) : ℝ) * τ) ((n : ℝ) * τ),
      w i₁ l t = 0)
    (hw_le : ∀ t ∈ Set.Ioc (((n - 2 : ℕ) : ℝ) * τ) ((n : ℝ) * τ), w i₁ i₂ t ≤ K)
    {a b : ℝ} (ha : ((n - 2 : ℕ) : ℝ) * τ ≤ a) (hab : a ≤ b) (hb : b ≤ (n : ℝ) * τ) :
    Real.exp (-K * (b - a)) * ⟪z i₁ a, v⟫ +
        (1 - Real.exp (-K * (b - a))) * windowProjMin z τ v (((n - 2 : ℕ) : ℝ) * τ) ≤
      ⟪z i₁ b, v⟫ := by
  have hmax := twoAgent_inner_le_upper h hτ hK hn i₁ i₂ hne (-v) hzero hw_le ha hab hb
  rw [inner_neg_right, inner_neg_right, windowProjMax_neg] at hmax
  linarith

/-- **Pairwise contraction mechanism (iii): Autonomous two-agent mutual delayed coupling**.
If `{i, j}` form an autonomous two-agent subsystem on `((n - 2) * τ, n * τ]` (`2 ≤ n`) with
positive delays `0 < τMat i j, τMat j i` and coupling weights in `[α, K]`, then
`‖z i (n * τ) - z j (n * τ)‖ ≤ contractionFactorTwo α K τ * windowDiam z τ (n - 2)`. -/
theorem IsDelayedAveragingOn.norm_sub_le_contractionFactorTwo_of_twoAgentCoupling
    {z : ι → ℝ → E} {w : ι → ι → ℝ → ℝ} {τMat : ι → ι → ℝ} {τ K α : ℝ}
    (h : IsDelayedAveragingOn z w τMat τ 0) (hτ : 0 < τ) (hα : 0 < α) (hαK : α ≤ K)
    {n : ℕ} (hn : 2 ≤ n) (i j : ι) (hne : i ≠ j)
    (hτ_ij : 0 < τMat i j) (_ : 0 < τMat j i)
    (hzero_i : ∀ l : ι, l ≠ j → ∀ t ∈ Set.Ioc (((n - 2 : ℕ) : ℝ) * τ) ((n : ℝ) * τ),
      w i l t = 0)
    (hzero_j : ∀ l : ι, l ≠ i → ∀ t ∈ Set.Ioc (((n - 2 : ℕ) : ℝ) * τ) ((n : ℝ) * τ),
      w j l t = 0)
    (hij : ∀ t ∈ Set.Ioc (((n - 2 : ℕ) : ℝ) * τ) ((n : ℝ) * τ), α ≤ w i j t ∧ w i j t ≤ K)
    (hji : ∀ t ∈ Set.Ioc (((n - 2 : ℕ) : ℝ) * τ) ((n : ℝ) * τ), α ≤ w j i t ∧ w j i t ≤ K) :
    ‖z i ((n : ℝ) * τ) - z j ((n : ℝ) * τ)‖ ≤
      contractionFactorTwo α K τ * windowDiam z τ (n - 2) := by
  have hK : 0 < K := hα.trans_le hαK
  by_cases hu : z i ((n : ℝ) * τ) - z j ((n : ℝ) * τ) = 0
  · rw [hu, norm_zero]
    exact mul_nonneg (contractionFactorTwo_pos hK hτ).le (windowDiam_nonneg z τ (n - 2))
  let u : E := z i ((n : ℝ) * τ) - z j ((n : ℝ) * τ)
  let v : E := ‖u‖⁻¹ • u
  have hv_norm : ‖v‖ ≤ 1 := unit_smul_inv_norm_le_one hu
  let T : ℝ := ((n - 2 : ℕ) : ℝ) * τ
  let b : ℝ := (n : ℝ) * τ
  have hT_nonneg : 0 ≤ T := mul_nonneg (Nat.cast_nonneg _) hτ.le
  have hTb : T + 2 * τ = b := by
    dsimp [T, b]
    rw [cast_nat_sub_two_mul hn]
    ring
  let M := windowProjMax z τ v T
  let m := windowProjMin z τ v T
  have hcontWin : ∀ l : ι, ContinuousOn (z l) (Set.Icc (T - τ) T) :=
    continuousOn_window_Icc h hT_nonneg
  have hspread : M - m ≤ windowDiam z τ (n - 2) :=
    windowProjMax_sub_windowProjMin_le_windowDiam hτ.le hcontWin hv_norm
  have hmM : m ≤ M := windowProjMin_le_windowProjMax hτ.le hcontWin v
  let μ : ℝ := (M + m) / 2
  have hC2_pos : 0 ≤ contractionFactorTwo α K τ := (contractionFactorTwo_pos hK hτ).le
  have hnorm_eq : ‖z i b - z j b‖ = ⟪z i b, v⟫ - ⟪z j b, v⟫ := by
    rw [inner_unit_self_contract hu, inner_sub_left]
  have hzi_le_M : ⟪z i b, v⟫ ≤ M :=
    h.inner_le_windowProjMax hτ.le hT_nonneg v i (by linarith [hTb, hτ])
  have hzj_ge_m : m ≤ ⟪z j b, v⟫ :=
    h.windowProjMin_le_inner hτ.le hT_nonneg v j (by linarith [hTb, hτ])
  by_cases hmid : μ ≤ ⟪z j (b - τMat i j), v⟫
  · have ha : T ≤ b - τMat i j := by linarith [hTb, h.delay_le i j]
    have hab : b - τMat i j ≤ b := sub_le_self b hτ_ij.le
    have hj_low := twoAgent_ge_lower h hτ hK hn j i hne.symm v hzero_j
      (fun t ht ↦ (hji t ht).2) ha hab le_rfl
    have hdiff_eq : b - (b - τMat i j) = τMat i j := by ring
    rw [hdiff_eq] at hj_low
    have hexp_ge : Real.exp (-K * τ) ≤ Real.exp (-K * τMat i j) :=
      Real.exp_le_exp.mpr (by nlinarith [h.delay_le i j])
    have hj_bound : m + (1 / 2 : ℝ) * Real.exp (-K * τ) * (M - m) ≤ ⟪z j b, v⟫ := by
      have h1 : Real.exp (-K * τMat i j) * ⟪z j (b - τMat i j), v⟫ +
            (1 - Real.exp (-K * τMat i j)) * m ≥
          Real.exp (-K * τMat i j) * μ + (1 - Real.exp (-K * τMat i j)) * m := by
        nlinarith [(Real.exp_pos (-K * τMat i j)).le]
      have h2 : Real.exp (-K * τMat i j) * μ + (1 - Real.exp (-K * τMat i j)) * m =
          m + (1 / 2 : ℝ) * Real.exp (-K * τMat i j) * (M - m) := by
        dsimp [μ]
        ring
      have h3 : m + (1 / 2 : ℝ) * Real.exp (-K * τ) * (M - m) ≤
          m + (1 / 2 : ℝ) * Real.exp (-K * τMat i j) * (M - m) := by
        nlinarith [sub_nonneg.mpr hmM]
      linarith
    have hC1_le : 1 - (1 / 2 : ℝ) * Real.exp (-K * τ) ≤ contractionFactorTwo α K τ :=
      le_max_left _ _
    calc
      ‖z i b - z j b‖ = ⟪z i b, v⟫ - ⟪z j b, v⟫ := hnorm_eq
      _ ≤ (1 - (1 / 2 : ℝ) * Real.exp (-K * τ)) * (M - m) := by linarith
      _ ≤ contractionFactorTwo α K τ * (M - m) :=
            mul_le_mul_of_nonneg_right hC1_le (sub_nonneg.mpr hmM)
      _ ≤ contractionFactorTwo α K τ * windowDiam z τ (n - 2) :=
            mul_le_mul_of_nonneg_left hspread hC2_pos
  · push Not at hmid
    let δ : ℝ := twoAgentDelta K τ
    have hδ_pos : 0 < δ := twoAgentDelta_pos hK hτ
    have hδ_le : δ ≤ τ := twoAgentDelta_le K τ
    have hdel_le : τMat i j ≤ τ := h.delay_le i j
    have hpoint : ∀ t ∈ Set.Icc (b - δ) b,
        ⟪z j (t - τMat i j), v⟫ - M ≤ -(1 / 4 : ℝ) * (M - m) := by
      intro t ht
      let u_t : ℝ := t - τMat i j
      have hu_ge : T ≤ u_t := by dsimp [u_t]; linarith [ht.1, hδ_le, hdel_le, hTb]
      have hu_le : u_t ≤ b - τMat i j := by dsimp [u_t]; linarith [ht.2]
      have hb_le : b - τMat i j ≤ b := sub_le_self b hτ_ij.le
      have hj_low := twoAgent_ge_lower h hτ hK hn j i hne.symm v hzero_j
        (fun s hs ↦ (hji s hs).2) hu_ge hu_le hb_le
      have hdiff : b - τMat i j - u_t = b - t := by dsimp [u_t]; ring
      rw [hdiff] at hj_low
      have hexp_ge : (2 / 3 : ℝ) ≤ Real.exp (-K * (b - t)) := by
        have hbt : b - t ≤ δ := by linarith [ht.1]
        have hexp1 : Real.exp (-K * δ) ≤ Real.exp (-K * (b - t)) :=
          Real.exp_le_exp.mpr (by nlinarith)
        exact (two_thirds_le_exp_neg_mul_twoAgentDelta hK).trans hexp1
      have hcur_ge : m ≤ ⟪z j u_t, v⟫ :=
        h.windowProjMin_le_inner hτ.le hT_nonneg v j (by linarith [hu_ge, hτ])
      have hmid_ineq :
          Real.exp (-K * (b - t)) * (⟪z j u_t, v⟫ - m) < (M - m) / 2 := by
        have hrew : Real.exp (-K * (b - t)) * ⟪z j u_t, v⟫ +
              (1 - Real.exp (-K * (b - t))) * m =
            m + Real.exp (-K * (b - t)) * (⟪z j u_t, v⟫ - m) := by ring
        rw [hrew] at hj_low
        have hμ_eq : μ - m = (M - m) / 2 := by dsimp [μ]; ring
        linarith
      have hmul23 : (2 / 3 : ℝ) * (⟪z j u_t, v⟫ - m) ≤
          Real.exp (-K * (b - t)) * (⟪z j u_t, v⟫ - m) :=
        mul_le_mul_of_nonneg_right hexp_ge (sub_nonneg.mpr hcur_ge)
      change ⟪z j u_t, v⟫ - M ≤ -(1 / 4 : ℝ) * (M - m)
      linarith
    have ha_ge : T ≤ b - δ := by linarith [hTb, hδ_le]
    have hsub_ci : Set.Icc (b - δ) b ⊆ Set.Ici (0 - τ) := fun r hr ↦ by
      have hr1 : b - δ ≤ r := hr.1
      change 0 - τ ≤ r
      linarith
    have hφ_cont : ContinuousOn (fun t : ℝ ↦ ⟪z i t, v⟫) (Set.Icc (b - δ) b) :=
      ((h.continuousOn i).mono hsub_ci).inner continuousOn_const
    have hφ_deriv : ∀ t ∈ Set.Ioo (b - δ) b,
        HasDerivAt (fun s : ℝ ↦ ⟪z i s, v⟫)
          ⟪∑ l : ι, w i l t • (z l (t - τMat i l) - z i t), v⟫ t := by
      intro t ht
      have ht_pos : 0 < t := by linarith [ht.1, ha_ge, hT_nonneg]
      simpa using HasDerivAt.inner ℝ (h.hasDerivAt i t ht_pos) (hasDerivAt_const t v)
    have hφ_le : ∀ t ∈ Set.Ioo (b - δ) b,
        ⟪∑ l : ι, w i l t • (z l (t - τMat i l) - z i t), v⟫ ≤
          K * ((M - (α / (4 * K)) * (M - m)) - ⟪z i t, v⟫) := by
      intro t ht
      have ht_Ioc : t ∈ Set.Ioc T b := ⟨by linarith [ht.1, ha_ge], ht.2.le⟩
      have hsum_eq :
          ∑ l : ι, w i l t • (z l (t - τMat i l) - z i t) =
            w i j t • (z j (t - τMat i j) - z i t) := by
        refine Finset.sum_eq_single j (fun l _ hl ↦ ?_)
          (fun hnot ↦ (hnot (Finset.mem_univ j)).elim)
        rw [hzero_i l hl t ht_Ioc, zero_smul]
      rw [hsum_eq, real_inner_smul_left, inner_sub_left]
      have hsplit : w i j t * (⟪z j (t - τMat i j), v⟫ - ⟪z i t, v⟫) =
          w i j t * (⟪z j (t - τMat i j), v⟫ - M) + w i j t * (M - ⟪z i t, v⟫) := by ring
      rw [hsplit]
      have hpt := hpoint t (Ioo_subset_Icc_self ht)
      have hnonpos : ⟪z j (t - τMat i j), v⟫ - M ≤ 0 :=
        hpt.trans (by nlinarith [sub_nonneg.mpr hmM])
      have h1 : w i j t * (⟪z j (t - τMat i j), v⟫ - M) ≤ α * (-(1 / 4 : ℝ) * (M - m)) :=
        (mul_le_mul_of_nonpos_right (hij t ht_Ioc).1 hnonpos).trans
          (mul_le_mul_of_nonneg_left hpt hα.le)
      have hzi_le : ⟪z i t, v⟫ ≤ M :=
        h.inner_le_windowProjMax hτ.le hT_nonneg v i (by linarith [ht.1, ha_ge, hτ])
      have h2 : w i j t * (M - ⟪z i t, v⟫) ≤ K * (M - ⟪z i t, v⟫) :=
        mul_le_mul_of_nonneg_right (hij t ht_Ioc).2 (sub_nonneg.mpr hzi_le)
      have halg : α * (-(1 / 4 : ℝ) * (M - m)) + K * (M - ⟪z i t, v⟫) =
          K * ((M - (α / (4 * K)) * (M - m)) - ⟪z i t, v⟫) := by
        have hK_ne : K ≠ 0 := hK.ne'
        field_simp
        ring
      linarith
    have hgron := le_affine_exp_of_hasDerivAt_le (by linarith [hδ_pos]) hφ_cont hφ_deriv hφ_le
      b ⟨by linarith [hδ_pos], le_rfl⟩
    have hdiff_b : b - (b - δ) = δ := by ring
    rw [hdiff_b] at hgron
    have hinit : ⟪z i (b - δ), v⟫ ≤ M :=
      h.inner_le_windowProjMax hτ.le hT_nonneg v i (by linarith [ha_ge, hτ])
    have hi_bound : ⟪z i b, v⟫ ≤ M - (α / (4 * K)) * (1 - Real.exp (-K * δ)) * (M - m) := by
      have h1 : Real.exp (-K * δ) * ⟪z i (b - δ), v⟫ +
            (1 - Real.exp (-K * δ)) * (M - (α / (4 * K)) * (M - m)) ≤
          Real.exp (-K * δ) * M +
            (1 - Real.exp (-K * δ)) * (M - (α / (4 * K)) * (M - m)) := by
        gcongr
      linarith
    have hC2_le : 1 - (α / (4 * K)) * (1 - Real.exp (-K * δ)) ≤ contractionFactorTwo α K τ :=
      le_max_right _ _
    calc
      ‖z i b - z j b‖ = ⟪z i b, v⟫ - ⟪z j b, v⟫ := hnorm_eq
      _ ≤ (1 - (α / (4 * K)) * (1 - Real.exp (-K * δ))) * (M - m) := by linarith
      _ ≤ contractionFactorTwo α K τ * (M - m) :=
            mul_le_mul_of_nonneg_right hC2_le (sub_nonneg.mpr hmM)
      _ ≤ contractionFactorTwo α K τ * windowDiam z τ (n - 2) :=
            mul_le_mul_of_nonneg_left hspread hC2_pos

/-- Uniform configuration-diameter contraction
`configDiam z (n * τ) ≤ contractionFactorOne α K τ * windowDiam z τ (n - 2)`
when every distinct pair `(i, j)` satisfies either the common-influencer mechanism or the
stationary-anchor mechanism (in either orientation). -/
theorem IsDelayedAveragingOn.configDiam_le_contractionFactorOne
    {z : ι → ℝ → E} {w : ι → ι → ℝ → ℝ} {τMat : ι → ι → ℝ} {τ K α : ℝ}
    (h : IsDelayedAveragingOn z w τMat τ 0) (hτ : 0 < τ) (hα : 0 < α) (hαK : α ≤ K)
    (hw : ∀ m : ι, ∀ t : ℝ, 0 < t → ∑ l : ι, w m l t ≤ K)
    {n : ℕ} (hn : 2 ≤ n)
    (hmech : ∀ i j : ι, i ≠ j →
      (∃ k : ι, τMat i k = τMat j k ∧
        ∀ t ∈ Set.Ioc (((n - 1 : ℕ) : ℝ) * τ) ((n : ℝ) * τ), α ≤ w i k t ∧ α ≤ w j k t) ∨
      (τMat i j = 0 ∧
        (∀ l : ι, ∀ t ∈ Set.Ioc (((n - 1 : ℕ) : ℝ) * τ) ((n : ℝ) * τ), w j l t = 0) ∧
        (∀ t ∈ Set.Ioc (((n - 1 : ℕ) : ℝ) * τ) ((n : ℝ) * τ), α ≤ w i j t)) ∨
      (τMat j i = 0 ∧
        (∀ l : ι, ∀ t ∈ Set.Ioc (((n - 1 : ℕ) : ℝ) * τ) ((n : ℝ) * τ), w i l t = 0) ∧
        (∀ t ∈ Set.Ioc (((n - 1 : ℕ) : ℝ) * τ) ((n : ℝ) * τ), α ≤ w j i t))) :
    configDiam z ((n : ℝ) * τ) ≤ contractionFactorOne α K τ * windowDiam z τ (n - 2) := by
  have hK : 0 < K := hα.trans_le hαK
  rw [configDiam_le_iff]
  intro i j
  by_cases hij : i = j
  · subst hij
    rw [sub_self, norm_zero]
    exact mul_nonneg (contractionFactorOne_pos hK hαK hτ).le (windowDiam_nonneg _ _ _)
  rcases hmech i j hij with ⟨k, hdel, hijk⟩ | ⟨hdel, hwj, hijw⟩ | ⟨hdel, hwi, hjiw⟩
  · exact h.norm_sub_le_contractionFactorOne_of_commonInfluencer hτ hα hαK hw hn i j k hdel
      (fun t ht ↦ (hijk t ht).1) (fun t ht ↦ (hijk t ht).2)
  · exact h.norm_sub_le_contractionFactorOne_of_stationaryAnchor hτ hα hαK hw hn i j hdel
      hwj hijw
  · rw [norm_sub_rev]
    exact h.norm_sub_le_contractionFactorOne_of_stationaryAnchor hτ hα hαK hw hn j i hdel
      hwi hjiw

/-- Uniform configuration-diameter contraction
`configDiam z (n * τ) ≤ max (contractionFactorOne α K τ) (contractionFactorTwo α K τ) *
windowDiam z τ (n - 2)`
when every distinct pair `(i, j)` satisfies at least one of the three mechanisms. -/
theorem IsDelayedAveragingOn.configDiam_le_of_pairwise_contraction
    {z : ι → ℝ → E} {w : ι → ι → ℝ → ℝ} {τMat : ι → ι → ℝ} {τ K α : ℝ}
    (h : IsDelayedAveragingOn z w τMat τ 0) (hτ : 0 < τ) (hα : 0 < α) (hαK : α ≤ K)
    (hw : ∀ m : ι, ∀ t : ℝ, 0 < t → ∑ l : ι, w m l t ≤ K)
    {n : ℕ} (hn : 2 ≤ n)
    (hmech : ∀ i j : ι, i ≠ j →
      (∃ k : ι, τMat i k = τMat j k ∧
        ∀ t ∈ Set.Ioc (((n - 1 : ℕ) : ℝ) * τ) ((n : ℝ) * τ), α ≤ w i k t ∧ α ≤ w j k t) ∨
      (τMat i j = 0 ∧
        (∀ l : ι, ∀ t ∈ Set.Ioc (((n - 1 : ℕ) : ℝ) * τ) ((n : ℝ) * τ), w j l t = 0) ∧
        (∀ t ∈ Set.Ioc (((n - 1 : ℕ) : ℝ) * τ) ((n : ℝ) * τ), α ≤ w i j t)) ∨
      (τMat j i = 0 ∧
        (∀ l : ι, ∀ t ∈ Set.Ioc (((n - 1 : ℕ) : ℝ) * τ) ((n : ℝ) * τ), w i l t = 0) ∧
        (∀ t ∈ Set.Ioc (((n - 1 : ℕ) : ℝ) * τ) ((n : ℝ) * τ), α ≤ w j i t)) ∨
      (0 < τMat i j ∧ 0 < τMat j i ∧
        (∀ l : ι, l ≠ j → ∀ t ∈ Set.Ioc (((n - 2 : ℕ) : ℝ) * τ) ((n : ℝ) * τ), w i l t = 0) ∧
        (∀ l : ι, l ≠ i → ∀ t ∈ Set.Ioc (((n - 2 : ℕ) : ℝ) * τ) ((n : ℝ) * τ), w j l t = 0) ∧
        (∀ t ∈ Set.Ioc (((n - 2 : ℕ) : ℝ) * τ) ((n : ℝ) * τ), α ≤ w i j t ∧ w i j t ≤ K) ∧
        (∀ t ∈ Set.Ioc (((n - 2 : ℕ) : ℝ) * τ) ((n : ℝ) * τ), α ≤ w j i t ∧ w j i t ≤ K))) :
    configDiam z ((n : ℝ) * τ) ≤
      max (contractionFactorOne α K τ) (contractionFactorTwo α K τ) * windowDiam z τ (n - 2) := by
  have hK : 0 < K := hα.trans_le hαK
  have hC_nonneg : 0 ≤ max (contractionFactorOne α K τ) (contractionFactorTwo α K τ) :=
    le_max_of_le_left (contractionFactorOne_pos hK hαK hτ).le
  rw [configDiam_le_iff]
  intro i j
  by_cases hij : i = j
  · subst hij
    rw [sub_self, norm_zero]
    exact mul_nonneg hC_nonneg (windowDiam_nonneg _ _ _)
  rcases hmech i j hij with ⟨k, hdel, hijk⟩ | ⟨hdel, hwj, hijw⟩ | ⟨hdel, hwi, hjiw⟩ |
      ⟨hτ1, hτ2, hzi, hzj, hijw, hjiw⟩
  · exact (h.norm_sub_le_contractionFactorOne_of_commonInfluencer hτ hα hαK hw hn i j k hdel
      (fun t ht ↦ (hijk t ht).1) (fun t ht ↦ (hijk t ht).2)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (windowDiam_nonneg _ _ _))
  · exact (h.norm_sub_le_contractionFactorOne_of_stationaryAnchor hτ hα hαK hw hn i j hdel
      hwj hijw).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (windowDiam_nonneg _ _ _))
  · rw [norm_sub_rev]
    exact (h.norm_sub_le_contractionFactorOne_of_stationaryAnchor hτ hα hαK hw hn j i hdel
      hwi hjiw).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (windowDiam_nonneg _ _ _))
  · exact (h.norm_sub_le_contractionFactorTwo_of_twoAgentCoupling hτ hα hαK hn i j hij
      hτ1 hτ2 hzi hzj hijw hjiw).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (windowDiam_nonneg _ _ _))

end PairwiseContraction

/-! ### Three-step contraction and exponential consensus -/

section ThreeStepConsensus

/-- Three-step contraction factor $\tilde{C} = 1 - \mathrm{e}^{-K\tau}(1 - C)$. -/
@[expose] noncomputable def threeStepFactor (K τ C : ℝ) : ℝ :=
  1 - Real.exp (-K * τ) * (1 - C)

/-- Definitional equality for `PaperLib.Dynamics.threeStepFactor`. -/
theorem threeStepFactor_def (K τ C : ℝ) :
    threeStepFactor K τ C = 1 - Real.exp (-K * τ) * (1 - C) := rfl

@[simp]
theorem threeStepFactor_one (K τ : ℝ) :
    threeStepFactor K τ 1 = 1 := by
  simp [threeStepFactor_def]

/-- Positivity of `PaperLib.Dynamics.threeStepFactor` when `0 < C` and `0 ≤ K`, `0 ≤ τ`. -/
theorem threeStepFactor_pos {K τ C : ℝ} (hK : 0 ≤ K) (hτ : 0 ≤ τ) (hC : 0 < C) :
    0 < threeStepFactor K τ C := by
  rw [threeStepFactor_def]
  have he : Real.exp (-K * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have he_pos : 0 < Real.exp (-K * τ) := Real.exp_pos _
  nlinarith

/-- Strict contraction `threeStepFactor K τ C < 1` when `C < 1`. -/
theorem threeStepFactor_lt_one {K τ C : ℝ} (hC : C < 1) :
    threeStepFactor K τ C < 1 := by
  rw [threeStepFactor_def]
  have h1 : 0 < Real.exp (-K * τ) * (1 - C) := mul_pos (Real.exp_pos _) (sub_pos.mpr hC)
  linarith

/-- Exponential consensus decay rate $\gamma = \frac{1}{3\tau} \ln(1 / \tilde{C})$. -/
@[expose] noncomputable def threeStepRate (K τ C : ℝ) : ℝ :=
  (1 / (3 * τ)) * Real.log (1 / threeStepFactor K τ C)

/-- Definitional equality for `PaperLib.Dynamics.threeStepRate`. -/
theorem threeStepRate_def (K τ C : ℝ) :
    threeStepRate K τ C = (1 / (3 * τ)) * Real.log (1 / threeStepFactor K τ C) := rfl

@[simp]
theorem threeStepRate_one (K τ : ℝ) :
    threeStepRate K τ 1 = 0 := by
  simp [threeStepRate_def]

/-- Positivity of `PaperLib.Dynamics.threeStepRate` when `0 ≤ K`, `0 < τ`, and `C ∈ (0, 1)`. -/
theorem threeStepRate_pos {K τ C : ℝ} (hK : 0 ≤ K) (hτ : 0 < τ) (hC0 : 0 < C) (hC1 : C < 1) :
    0 < threeStepRate K τ C := by
  rw [threeStepRate_def]
  have hpos := threeStepFactor_pos hK hτ.le hC0
  have hlt := threeStepFactor_lt_one (K := K) (τ := τ) hC1
  have hlog : 0 < Real.log (1 / threeStepFactor K τ C) :=
    Real.log_pos ((one_lt_div hpos).mpr hlt)
  exact mul_pos (div_pos one_pos (by linarith)) hlog

private lemma exp_neg_three_mul_threeStepRate_mul {K τ C : ℝ}
    (hK : 0 ≤ K) (hτ : 0 < τ) (hC0 : 0 < C) :
    Real.exp (-3 * threeStepRate K τ C * τ) = threeStepFactor K τ C := by
  have hpos := threeStepFactor_pos hK hτ.le hC0
  have hτ_ne : τ ≠ 0 := hτ.ne'
  rw [threeStepRate_def, one_div, one_div, Real.log_inv]
  have harg : -3 * ((3 * τ)⁻¹ * -Real.log (threeStepFactor K τ C)) * τ =
      Real.log (threeStepFactor K τ C) := by
    field_simp
  rw [harg, Real.exp_log hpos]

variable {ι : Type*} [Fintype ι] [Nonempty ι]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Three-step window-diameter contraction
`windowDiam z τ (n + 1) ≤ threeStepFactor K τ C * windowDiam z τ (n - 2)` for `n ≥ 2`. -/
theorem IsDelayedAveragingOn.windowDiam_succ_le_threeStepFactor
    {z : ι → ℝ → E} {w : ι → ι → ℝ → ℝ} {τMat : ι → ι → ℝ} {τ K C : ℝ}
    (h : IsDelayedAveragingOn z w τMat τ 0) (hτ : 0 ≤ τ) (hK : 0 ≤ K)
    (hw : ∀ i : ι, ∀ t : ℝ, 0 < t → ∑ j : ι, w i j t ≤ K)
    {n : ℕ} (hn : 2 ≤ n) (hstep : configDiam z ((n : ℝ) * τ) ≤ C * windowDiam z τ (n - 2)) :
    windowDiam z τ (n + 1) ≤ threeStepFactor K τ C * windowDiam z τ (n - 2) := by
  have h1 := h.windowDiam_succ_le_step hτ hK hw n
  have hanti := h.antitone_windowDiam hτ
  have hDn : windowDiam z τ n ≤ windowDiam z τ (n - 2) := hanti (by omega)
  have h1_nonneg : 0 ≤ 1 - Real.exp (-K * τ) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  calc
    windowDiam z τ (n + 1)
        ≤ Real.exp (-K * τ) * configDiam z ((n : ℝ) * τ) +
            (1 - Real.exp (-K * τ)) * windowDiam z τ n := h1
    _ ≤ Real.exp (-K * τ) * (C * windowDiam z τ (n - 2)) +
            (1 - Real.exp (-K * τ)) * windowDiam z τ (n - 2) := by gcongr
    _ = threeStepFactor K τ C * windowDiam z τ (n - 2) := by
          rw [threeStepFactor_def]
          ring

/-- Geometric decay every three windows:
`windowDiam z τ (3 * n) ≤ (threeStepFactor K τ C) ^ n * windowDiam z τ 0`. -/
theorem IsDelayedAveragingOn.windowDiam_three_mul_le
    {z : ι → ℝ → E} {w : ι → ι → ℝ → ℝ} {τMat : ι → ι → ℝ} {τ K C : ℝ}
    (h : IsDelayedAveragingOn z w τMat τ 0) (hτ : 0 ≤ τ) (hK : 0 ≤ K)
    (hw : ∀ i : ι, ∀ t : ℝ, 0 < t → ∑ j : ι, w i j t ≤ K)
    (hstep : ∀ n : ℕ, 2 ≤ n → configDiam z ((n : ℝ) * τ) ≤ C * windowDiam z τ (n - 2))
    (n : ℕ) :
    windowDiam z τ (3 * n) ≤ threeStepFactor K τ C ^ n * windowDiam z τ 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hsucc : windowDiam z τ ((3 * k + 2) + 1) ≤
        threeStepFactor K τ C * windowDiam z τ (3 * k) := by
      simpa using h.windowDiam_succ_le_threeStepFactor hτ hK hw (n := 3 * k + 2) (by omega)
        (hstep (3 * k + 2) (by omega))
    by_cases hC0 : 0 ≤ threeStepFactor K τ C
    · rw [show 3 * (k + 1) = (3 * k + 2) + 1 by ring, pow_succ]
      calc
        windowDiam z τ ((3 * k + 2) + 1) ≤ threeStepFactor K τ C * windowDiam z τ (3 * k) := hsucc
        _ ≤ threeStepFactor K τ C * (threeStepFactor K τ C ^ k * windowDiam z τ 0) :=
              mul_le_mul_of_nonneg_left ih hC0
        _ = threeStepFactor K τ C ^ k * threeStepFactor K τ C * windowDiam z τ 0 := by ring
    · push Not at hC0
      have hC_neg : C < 0 := by
        rw [threeStepFactor_def] at hC0
        by_contra hCge
        push Not at hCge
        have he : Real.exp (-K * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        nlinarith [Real.exp_pos (-K * τ)]
      have hzero : configDiam z ((2 : ℝ) * τ) ≤ C * windowDiam z τ 0 := hstep 2 le_rfl
      have hD0_zero : windowDiam z τ 0 = 0 := by
        have hcd := configDiam_nonneg z ((2 : ℝ) * τ)
        have hwd := windowDiam_nonneg z τ 0
        nlinarith
      have hanti := h.antitone_windowDiam hτ
      have h3k1_zero : windowDiam z τ (3 * (k + 1)) = 0 :=
        le_antisymm ((hanti (Nat.zero_le _)).trans hD0_zero.le) (windowDiam_nonneg _ _ _)
      rw [h3k1_zero, hD0_zero, mul_zero]

/-- **Three-step exponential consensus estimate**:
`configDiam z t ≤ windowDiam z τ 0 * exp (-threeStepRate K τ C * (t - 2 * τ))` for all `t ≥ 0`. -/
theorem IsDelayedAveragingOn.configDiam_le_mul_exp
    {z : ι → ℝ → E} {w : ι → ι → ℝ → ℝ} {τMat : ι → ι → ℝ} {τ K C : ℝ}
    (h : IsDelayedAveragingOn z w τMat τ 0) (hτ : 0 < τ) (hK : 0 ≤ K)
    (hw : ∀ i : ι, ∀ t : ℝ, 0 < t → ∑ j : ι, w i j t ≤ K)
    (hC0 : 0 < C) (hC1 : C < 1)
    (hstep : ∀ n : ℕ, 2 ≤ n → configDiam z ((n : ℝ) * τ) ≤ C * windowDiam z τ (n - 2))
    {t : ℝ} (ht : 0 ≤ t) :
    configDiam z t ≤ windowDiam z τ 0 * Real.exp (-threeStepRate K τ C * (t - 2 * τ)) := by
  let γ : ℝ := threeStepRate K τ C
  have hγ : 0 < γ := threeStepRate_pos hK hτ hC0 hC1
  let n : ℕ := Nat.floor ((t + τ) / (3 * τ))
  have hdiv_nonneg : 0 ≤ (t + τ) / (3 * τ) := div_nonneg (by linarith) (by linarith)
  have hfl_le : (n : ℝ) ≤ (t + τ) / (3 * τ) := Nat.floor_le hdiv_nonneg
  have hlt_fl : (t + τ) / (3 * τ) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have h3τ : 0 < 3 * τ := by linarith
  have hn_le_t : (n : ℝ) * (3 * τ) ≤ t + τ := (le_div_iff₀ h3τ).mp hfl_le
  have ht_lt_n1 : t + τ < ((n : ℝ) + 1) * (3 * τ) := (div_lt_iff₀ h3τ).mp hlt_fl
  have hwin_lower : ((3 * n : ℕ) : ℝ) * τ - τ ≤ t := by
    push_cast
    linarith
  have hdiam_le : configDiam z t ≤ windowDiam z τ (3 * n) :=
    h.configDiam_le_windowDiam hτ.le (3 * n) hwin_lower
  have h3n_le : windowDiam z τ (3 * n) ≤ threeStepFactor K τ C ^ n * windowDiam z τ 0 :=
    h.windowDiam_three_mul_le hτ.le hK hw hstep n
  have hexp_eq : threeStepFactor K τ C ^ n = Real.exp (-3 * (n : ℝ) * γ * τ) := by
    rw [← exp_neg_three_mul_threeStepRate_mul hK hτ hC0, ← Real.exp_nat_mul]
    congr 1
    dsimp [γ]
    ring
  have hexp_mon : Real.exp (-3 * (n : ℝ) * γ * τ) ≤ Real.exp (-γ * (t - 2 * τ)) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  calc
    configDiam z t ≤ windowDiam z τ (3 * n) := hdiam_le
    _ ≤ threeStepFactor K τ C ^ n * windowDiam z τ 0 := h3n_le
    _ = windowDiam z τ 0 * Real.exp (-3 * (n : ℝ) * γ * τ) := by rw [hexp_eq, mul_comm]
    _ ≤ windowDiam z τ 0 * Real.exp (-γ * (t - 2 * τ)) :=
          mul_le_mul_of_nonneg_left hexp_mon (windowDiam_nonneg z τ 0)

/-- **Asymptotic consensus from three-step contraction**: `ConvergesToConsensus z`. -/
theorem IsDelayedAveragingOn.convergesToConsensus_of_contraction
    {z : ι → ℝ → E} {w : ι → ι → ℝ → ℝ} {τMat : ι → ι → ℝ} {τ K C : ℝ}
    (h : IsDelayedAveragingOn z w τMat τ 0) (hτ : 0 < τ) (hK : 0 ≤ K)
    (hw : ∀ i : ι, ∀ t : ℝ, 0 < t → ∑ j : ι, w i j t ≤ K)
    (hC0 : 0 < C) (hC1 : C < 1)
    (hstep : ∀ n : ℕ, 2 ≤ n → configDiam z ((n : ℝ) * τ) ≤ C * windowDiam z τ (n - 2)) :
    ConvergesToConsensus z :=
  convergesToConsensus_of_le_mul_exp (threeStepRate_pos hK hτ hC0 hC1)
    fun _ ht ↦ h.configDiam_le_mul_exp hτ hK hw hC0 hC1 hstep ht

end ThreeStepConsensus

end PaperLib.Dynamics
