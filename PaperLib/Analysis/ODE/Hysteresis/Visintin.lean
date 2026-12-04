/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Hysteresis.Basic

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Visintin Stability, Semigroup Law, Monotone Branches, and Prandtl–Ishlinskii Sums

This module establishes the quantitative stability, algebraic semigroup, order-comparison, exact
branch-evaluation, and finite parallel superposition properties of the canonical scalar generalized
play operator `PaperLib.Hysteresis.generalizedPlay`:

1. **Visintin's uniform continuity inequality and Lipschitz stability** on arbitrary compact
   subintervals `[t₁, t₂] ⊆ [0, ∞)` (`PaperLib.Hysteresis.abs_generalizedPlay_sub_le_zero`,
   `PaperLib.Hysteresis.abs_generalizedPlay_sub_le`,
   `PaperLib.Hysteresis.abs_generalizedPlay_sub_le_of_lipschitzWith`).
2. **Semigroup shift law and pointwise order comparison**
   (`PaperLib.Hysteresis.generalizedPlay_add`, `PaperLib.Hysteresis.generalizedPlay_mono`).
3. **Exact monotone branch and interior-gap constancy formulas**
   (`PaperLib.Hysteresis.generalizedPlay_eq_max_of_monotoneOn`,
   `PaperLib.Hysteresis.generalizedPlay_eq_min_of_antitoneOn`,
   `PaperLib.Hysteresis.generalizedPlay_eq_of_mem_Icc`).
4. **Finite parallel Prandtl–Ishlinskii superpositions** (`PaperLib.Hysteresis.piSuperposition`)
   with continuity, semigroup shift, Lipschitz continuity, and nonnegative-weight comparison.

## Main declarations

* `PaperLib.Hysteresis.abs_generalizedPlay_sub_le_zero`,
  `PaperLib.Hysteresis.abs_generalizedPlay_sub_le`,
  `PaperLib.Hysteresis.abs_generalizedPlay_sub_le_of_lipschitzWith`
* `PaperLib.Hysteresis.generalizedPlay_add`, `PaperLib.Hysteresis.generalizedPlay_mono`
* `PaperLib.Hysteresis.generalizedPlay_eq_max_of_monotoneOn`,
  `PaperLib.Hysteresis.generalizedPlay_eq_min_of_antitoneOn`,
  `PaperLib.Hysteresis.generalizedPlay_eq_of_mem_Icc`
* `PaperLib.Hysteresis.piSuperposition`, `PaperLib.Hysteresis.continuousOn_piSuperposition`,
  `PaperLib.Hysteresis.piSuperposition_add`,
  `PaperLib.Hysteresis.abs_piSuperposition_sub_le_of_lipschitzWith`,
  `PaperLib.Hysteresis.piSuperposition_mono`
-/

public section

namespace PaperLib.Hysteresis

open Filter Finset Set
open scoped BigOperators NNReal Topology

/-! ### 1. Visintin's stability inequality at `t₁ = 0` -/

section VisintinZero

private lemma dyadicNode_floor_le_of_nonneg' (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    dyadicNode n ⌊t * (2 : ℝ) ^ n⌋₊ ≤ t := by
  calc dyadicNode n ⌊t * (2 : ℝ) ^ n⌋₊ = (⌊t * (2 : ℝ) ^ n⌋₊ : ℝ) * dyadicStep n :=
      dyadicNode_def _ _
    _ ≤ (t * (2 : ℝ) ^ n) * dyadicStep n :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg ht (by positivity)))
          (dyadicStep_pos n).le
    _ = t := by rw [mul_assoc, pow_mul_dyadicStep, mul_one]

/-- **Visintin's uniform continuity inequality** starting from `t = 0`: on `[0, τ]`, the distance
between `generalizedPlay γr γl u₁ w₁₀ τ` and `generalizedPlay γr γl u₂ w₂₀ τ` is controlled by
`max |w₁₀ - w₂₀| (playModulus γr γl B D)` whenever `u₁, u₂` take values in `[-B, B]` and satisfy
`|u₁ s - u₂ s| ≤ D` on `[0, τ]`. -/
theorem abs_generalizedPlay_sub_le_zero {γr γl : ℝ → ℝ} (hγr : Monotone γr) (hγl : Monotone γl)
    (hγ : γr ≤ γl) (hγr_cont : Continuous γr) (hγl_cont : Continuous γl)
    {u₁ u₂ : ℝ → ℝ} (hu₁ : ContinuousOn u₁ (Set.Ici 0)) (hu₂ : ContinuousOn u₂ (Set.Ici 0))
    (w₁₀ w₂₀ : ℝ) {τ B D : ℝ} (hτ : 0 ≤ τ)
    (hu₁_mem : ∀ s ∈ Set.Icc 0 τ, u₁ s ∈ Set.Icc (-B) B)
    (hu₂_mem : ∀ s ∈ Set.Icc 0 τ, u₂ s ∈ Set.Icc (-B) B)
    (hu_diff : ∀ s ∈ Set.Icc 0 τ, |u₁ s - u₂ s| ≤ D) :
    |generalizedPlay γr γl u₁ w₁₀ τ - generalizedPlay γr γl u₂ w₂₀ τ| ≤
      max |w₁₀ - w₂₀| (playModulus γr γl B D) := by
  set M₀ := max |w₁₀ - w₂₀| (playModulus γr γl B D)
  have h_nodes : ∀ n k : ℕ, dyadicNode n k ≤ τ →
      |playDyadicNodes γr γl u₁ w₁₀ n k - playDyadicNodes γr γl u₂ w₂₀ n k| ≤ M₀ := by
    intro n k hk
    induction k with
    | zero =>
      rw [playDyadicNodes_zero, playDyadicNodes_zero]
      have h0_mem : (0 : ℝ) ∈ Set.Icc 0 τ := ⟨le_rfl, hτ⟩
      have h_mod : max |γl (u₁ 0) - γl (u₂ 0)| |γr (u₁ 0) - γr (u₂ 0)| ≤ M₀ :=
        (max_abs_sub_le_playModulus hγr_cont.continuousOn hγl_cont.continuousOn
          (hu₁_mem 0 h0_mem) (hu₂_mem 0 h0_mem) (hu_diff 0 h0_mem)).trans (le_max_right _ _)
      exact (abs_playClamp_sub_le _ _ _ _ _ _).trans (max_le (le_max_left _ _) h_mod)
    | succ k ih =>
      rw [playDyadicNodes_succ, playDyadicNodes_succ]
      have hk_prev : dyadicNode n k ≤ τ :=
        (dyadicNode_mono n (Nat.le_succ k)).trans hk
      have hk1_mem : dyadicNode n (k + 1) ∈ Set.Icc 0 τ :=
        ⟨dyadicNode_nonneg n (k + 1), hk⟩
      have h_mod : max |γl (u₁ (dyadicNode n (k + 1))) - γl (u₂ (dyadicNode n (k + 1)))|
          |γr (u₁ (dyadicNode n (k + 1))) - γr (u₂ (dyadicNode n (k + 1)))| ≤ M₀ :=
        (max_abs_sub_le_playModulus hγr_cont.continuousOn hγl_cont.continuousOn
          (hu₁_mem _ hk1_mem) (hu₂_mem _ hk1_mem) (hu_diff _ hk1_mem)).trans (le_max_right _ _)
      exact (abs_playClamp_sub_le _ _ _ _ _ _).trans (max_le (ih hk_prev) h_mod)
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · rw [generalizedPlay_zero, generalizedPlay_zero]
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 0 := ⟨le_rfl, le_rfl⟩
    have h_mod : max |γl (u₁ 0) - γl (u₂ 0)| |γr (u₁ 0) - γr (u₂ 0)| ≤ M₀ :=
      (max_abs_sub_le_playModulus hγr_cont.continuousOn hγl_cont.continuousOn
        (hu₁_mem 0 h0_mem) (hu₂_mem 0 h0_mem) (hu_diff 0 h0_mem)).trans (le_max_right _ _)
    exact (abs_playClamp_sub_le _ _ _ _ _ _).trans (max_le (le_max_left _ _) h_mod)
  · have h_dyad : ∀ n : ℕ,
        |playDyadic γr γl u₁ w₁₀ n τ - playDyadic γr γl u₂ w₂₀ n τ| ≤
          max M₀ (max |γl (dyadicInterp u₁ n τ) - γl (dyadicInterp u₂ n τ)|
            |γr (dyadicInterp u₁ n τ) - γr (dyadicInterp u₂ n τ)|) := by
      intro n
      simp only [playDyadic_def, not_le.mpr hτ_pos, ↓reduceIte]
      set k := Nat.floor (τ * (2 : ℝ) ^ n)
      exact (abs_playClamp_sub_le _ _ _ _ _ _).trans
        (max_le_max (h_nodes n k (dyadicNode_floor_le_of_nonneg' n hτ_pos.le)) le_rfl)
    have hlim_lhs : Tendsto
        (fun n ↦ |playDyadic γr γl u₁ w₁₀ n τ - playDyadic γr γl u₂ w₂₀ n τ|)
        atTop (𝓝 |generalizedPlay γr γl u₁ w₁₀ τ - generalizedPlay γr γl u₂ w₂₀ τ|) :=
      continuous_abs.continuousAt.tendsto.comp
        (Filter.Tendsto.sub
          ((tendstoUniformlyOn_playDyadic_of_continuousOn_Ici hγr hγl hγ hγr_cont hγl_cont w₁₀ τ
            hu₁).tendsto_at ⟨hτ_pos.le, le_rfl⟩)
          ((tendstoUniformlyOn_playDyadic_of_continuousOn_Ici hγr hγl hγ hγr_cont hγl_cont w₂₀ τ
            hu₂).tendsto_at ⟨hτ_pos.le, le_rfl⟩))
    have hlim_u₁ : Tendsto (fun n ↦ dyadicInterp u₁ n τ) atTop (𝓝 (u₁ τ)) :=
      (tendstoUniformlyOn_dyadicInterp_of_continuousOn_Ici τ hu₁).tendsto_at ⟨hτ_pos.le, le_rfl⟩
    have hlim_u₂ : Tendsto (fun n ↦ dyadicInterp u₂ n τ) atTop (𝓝 (u₂ τ)) :=
      (tendstoUniformlyOn_dyadicInterp_of_continuousOn_Ici τ hu₂).tendsto_at ⟨hτ_pos.le, le_rfl⟩
    have hlim_rhs : Tendsto
        (fun n ↦ max M₀ (max |γl (dyadicInterp u₁ n τ) - γl (dyadicInterp u₂ n τ)|
          |γr (dyadicInterp u₁ n τ) - γr (dyadicInterp u₂ n τ)|))
        atTop (𝓝 (max M₀ (max |γl (u₁ τ) - γl (u₂ τ)| |γr (u₁ τ) - γr (u₂ τ)|))) :=
      tendsto_const_nhds.max
        ((continuous_abs.continuousAt.tendsto.comp
            (Filter.Tendsto.sub (hγl_cont.continuousAt.tendsto.comp hlim_u₁)
              (hγl_cont.continuousAt.tendsto.comp hlim_u₂))).max
          (continuous_abs.continuousAt.tendsto.comp
            (Filter.Tendsto.sub (hγr_cont.continuousAt.tendsto.comp hlim_u₁)
              (hγr_cont.continuousAt.tendsto.comp hlim_u₂))))
    have h_lim_le := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall h_dyad)
    have hτ_mem : τ ∈ Set.Icc 0 τ := ⟨hτ_pos.le, le_rfl⟩
    have h_mod_τ := max_abs_sub_le_playModulus hγr_cont.continuousOn hγl_cont.continuousOn
      (hu₁_mem τ hτ_mem) (hu₂_mem τ hτ_mem) (hu_diff τ hτ_mem)
    exact h_lim_le.trans (max_le le_rfl (h_mod_τ.trans (le_max_right _ _)))

end VisintinZero

/-! ### 2. Semigroup shift law and general Visintin stability -/

section SemigroupAndStability

private lemma dyadicNode_add_nat (n a b : ℕ) :
    dyadicNode n (a + b) = dyadicNode n a + dyadicNode n b := by
  simp only [dyadicNode_def, Nat.cast_add]
  ring

private lemma dyadicNode_refine_pow (n₀ k₀ n : ℕ) (hn : n₀ ≤ n) :
    dyadicNode n (k₀ * 2 ^ (n - n₀)) = dyadicNode n₀ k₀ := by
  simp only [dyadicNode_def, dyadicStep_def, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_assoc, ← zpow_natCast (2 : ℝ) (n - n₀), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 2
  omega

private lemma playDyadicNodes_add_shift {γr γl : ℝ → ℝ} (hγ : γr ≤ γl) (u : ℝ → ℝ) (w₀ : ℝ)
    (n K m : ℕ) :
    playDyadicNodes γr γl u w₀ n (K + m) =
      playDyadicNodes γr γl (fun s ↦ u (dyadicNode n K + s))
        (playDyadicNodes γr γl u w₀ n K) n m := by
  induction m with
  | zero =>
    simp only [playDyadicNodes_zero, add_zero]
    exact (playClamp_eq_self (mem_Icc_playDyadicNodes hγ u w₀ n K)).symm
  | succ m ih =>
    rw [← Nat.add_assoc, playDyadicNodes_succ, playDyadicNodes_succ, ih,
      dyadicNode_add_nat n (K + m) 1, dyadicNode_add_nat n K m, add_assoc,
      dyadicNode_add_nat n m 1]

private lemma abs_playDyadicNodes_sub_w₀_le (γr γl u : ℝ → ℝ) (w₁₀ w₂₀ : ℝ) (n k : ℕ) :
    |playDyadicNodes γr γl u w₁₀ n k - playDyadicNodes γr γl u w₂₀ n k| ≤ |w₁₀ - w₂₀| := by
  induction k with
  | zero =>
    rw [playDyadicNodes_zero, playDyadicNodes_zero]
    have h := abs_playClamp_sub_le γr γl (u 0) (u 0) w₁₀ w₂₀
    simp only [sub_self, abs_zero, max_self] at h
    exact h.trans (max_le le_rfl (abs_nonneg _))
  | succ k ih =>
    rw [playDyadicNodes_succ, playDyadicNodes_succ]
    have h := abs_playClamp_sub_le γr γl (u (dyadicNode n (k + 1))) (u (dyadicNode n (k + 1)))
      (playDyadicNodes γr γl u w₁₀ n k) (playDyadicNodes γr γl u w₂₀ n k)
    simp only [sub_self, abs_zero, max_self] at h
    exact (h.trans (max_le le_rfl (abs_nonneg _))).trans ih

private lemma abs_playDyadic_sub_w₀_le (γr γl u : ℝ → ℝ) (w₁₀ w₂₀ : ℝ) (n : ℕ) (t : ℝ) :
    |playDyadic γr γl u w₁₀ n t - playDyadic γr γl u w₂₀ n t| ≤ |w₁₀ - w₂₀| := by
  rcases le_or_gt t 0 with ht | ht
  · rw [playDyadic_of_nonpos _ _ _ _ n ht, playDyadic_of_nonpos _ _ _ _ n ht]
    exact abs_playDyadicNodes_sub_w₀_le γr γl u w₁₀ w₂₀ n 0
  · simp only [playDyadic_def, not_le.mpr ht, ↓reduceIte]
    have h := abs_playClamp_sub_le γr γl (dyadicInterp u n t) (dyadicInterp u n t)
      (playDyadicNodes γr γl u w₁₀ n ⌊t * (2 : ℝ) ^ n⌋₊)
      (playDyadicNodes γr γl u w₂₀ n ⌊t * (2 : ℝ) ^ n⌋₊)
    simp only [sub_self, abs_zero, max_self] at h
    exact (h.trans (max_le le_rfl (abs_nonneg _))).trans
      (abs_playDyadicNodes_sub_w₀_le γr γl u w₁₀ w₂₀ n ⌊t * (2 : ℝ) ^ n⌋₊)

private lemma playDyadic_add_dyadic {γr γl : ℝ → ℝ} (hγ : γr ≤ γl) (u : ℝ → ℝ) (w₀ : ℝ)
    (n₀ k₀ n : ℕ) (hn : n₀ ≤ n) {t₂ : ℝ} (ht₂ : 0 ≤ t₂) :
    playDyadic γr γl u w₀ n (dyadicNode n₀ k₀ + t₂) =
      playDyadic γr γl (fun s ↦ u (dyadicNode n₀ k₀ + s))
        (playDyadic γr γl u w₀ n (dyadicNode n₀ k₀)) n t₂ := by
  set K := k₀ * 2 ^ (n - n₀)
  have hK : dyadicNode n K = dyadicNode n₀ k₀ := dyadicNode_refine_pow n₀ k₀ n hn
  have h_eval_t₁ : playDyadic γr γl u w₀ n (dyadicNode n₀ k₀) =
      playDyadicNodes γr γl u w₀ n K := by
    rw [← hK, playDyadic_node]
  rw [h_eval_t₁]
  rcases eq_or_lt_of_le ht₂ with rfl | ht₂_pos
  · rw [add_zero, ← hK, playDyadic_node, playDyadic_of_nonpos _ _ _ _ n le_rfl,
      playDyadicNodes_zero, add_zero]
    exact (playClamp_eq_self (mem_Icc_playDyadicNodes hγ u w₀ n K)).symm
  · have ht_sum_pos : 0 < dyadicNode n₀ k₀ + t₂ :=
      add_pos_of_nonneg_of_pos (dyadicNode_nonneg n₀ k₀) ht₂_pos
    simp only [playDyadic_def, not_le.mpr ht_sum_pos, not_le.mpr ht₂_pos, ↓reduceIte]
    have hmul : (dyadicNode n₀ k₀ + t₂) * (2 : ℝ) ^ n = (K : ℝ) + t₂ * (2 : ℝ) ^ n := by
      rw [← hK, add_mul, dyadicNode_mul_pow]
    have hfloor : Nat.floor ((dyadicNode n₀ k₀ + t₂) * (2 : ℝ) ^ n) =
        K + Nat.floor (t₂ * (2 : ℝ) ^ n) := by
      rw [hmul]
      have h1 := Nat.floor_le (mul_nonneg ht₂_pos.le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n))
      have h2 := Nat.lt_floor_add_one (t₂ * (2 : ℝ) ^ n)
      refine (Nat.floor_eq_iff (by positivity)).mpr ⟨?_, ?_⟩
      · push_cast
        linarith
      · push_cast
        linarith
    set m := Nat.floor (t₂ * (2 : ℝ) ^ n)
    have h_interp : dyadicInterp u n (dyadicNode n₀ k₀ + t₂) =
        dyadicInterp (fun s ↦ u (dyadicNode n₀ k₀ + s)) n t₂ := by
      simp only [dyadicInterp_def, not_le.mpr ht_sum_pos, not_le.mpr ht₂_pos, ↓reduceIte, hmul]
      have hfloor' : Nat.floor ((K : ℝ) + t₂ * (2 : ℝ) ^ n) = K + m := by
        rw [← hmul, hfloor]
      rw [hfloor']
      have h_sub : (K : ℝ) + t₂ * (2 : ℝ) ^ n - ((K + m : ℕ) : ℝ) =
          t₂ * (2 : ℝ) ^ n - (m : ℝ) := by
        push_cast
        ring
      rw [h_sub, ← hK, dyadicNode_add_nat n K m, dyadicNode_add_nat n (K + m) 1,
        dyadicNode_add_nat n K m, add_assoc, dyadicNode_add_nat n m 1]
    rw [hfloor, h_interp, playDyadicNodes_add_shift hγ u w₀ n K m, hK]

private lemma generalizedPlay_add_dyadic {γr γl : ℝ → ℝ} (hγr : Monotone γr) (hγl : Monotone γl)
    (hγ : γr ≤ γl) (hγr_cont : Continuous γr) (hγl_cont : Continuous γl)
    {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Ici 0)) (w₀ : ℝ)
    (n₀ k₀ : ℕ) {t₂ : ℝ} (ht₂ : 0 ≤ t₂) :
    generalizedPlay γr γl u w₀ (dyadicNode n₀ k₀ + t₂) =
      generalizedPlay γr γl (fun s ↦ u (dyadicNode n₀ k₀ + s))
        (generalizedPlay γr γl u w₀ (dyadicNode n₀ k₀)) t₂ := by
  set t₁ := dyadicNode n₀ k₀
  have ht₁ : 0 ≤ t₁ := dyadicNode_nonneg n₀ k₀
  have hu' : ContinuousOn (fun s ↦ u (t₁ + s)) (Set.Ici 0) :=
    hu.comp (continuousOn_const.add continuousOn_id)
      (fun s hs ↦ add_nonneg ht₁ hs)
  set w₁ := generalizedPlay γr γl u w₀ t₁
  have h_approx : ∀ ε > 0,
      |generalizedPlay γr γl u w₀ (t₁ + t₂) - generalizedPlay γr γl (fun s ↦ u (t₁ + s)) w₁ t₂| <
        ε := by
    intro ε hε
    have h_u_sum := Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_playDyadic_of_continuousOn_Ici hγr hγl hγ hγr_cont hγl_cont w₀ (t₁ + t₂)
        hu) (ε / 3) (by positivity)
    have h_u_t₁ := Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_playDyadic_of_continuousOn_Ici hγr hγl hγ hγr_cont hγl_cont w₀ t₁ hu)
      (ε / 3) (by positivity)
    have h_u'_t₂ := Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_playDyadic_of_continuousOn_Ici hγr hγl hγ hγr_cont hγl_cont w₁ t₂ hu')
      (ε / 3) (by positivity)
    rw [eventually_atTop] at h_u_sum h_u_t₁ h_u'_t₂
    obtain ⟨N₁, hN₁⟩ := h_u_sum
    obtain ⟨N₂, hN₂⟩ := h_u_t₁
    obtain ⟨N₃, hN₃⟩ := h_u'_t₂
    let n := max n₀ (max N₁ (max N₂ N₃))
    have e1 :
        |generalizedPlay γr γl u w₀ (t₁ + t₂) - playDyadic γr γl u w₀ n (t₁ + t₂)| < ε / 3 := by
      simpa [Real.dist_eq] using
        hN₁ n ((le_max_left _ _).trans (le_max_right _ _)) (t₁ + t₂) ⟨add_nonneg ht₁ ht₂, le_rfl⟩
    have e2 : |playDyadic γr γl u w₀ n t₁ - w₁| < ε / 3 := by
      rw [abs_sub_comm]
      simpa [Real.dist_eq] using
        hN₂ n ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) t₁
          ⟨ht₁, le_rfl⟩
    have e3 : |playDyadic γr γl (fun s ↦ u (t₁ + s)) w₁ n t₂ -
        generalizedPlay γr γl (fun s ↦ u (t₁ + s)) w₁ t₂| < ε / 3 := by
      rw [abs_sub_comm]
      simpa [Real.dist_eq] using
        hN₃ n ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) t₂
          ⟨ht₂, le_rfl⟩
    have e_mid : |playDyadic γr γl u w₀ n (t₁ + t₂) -
        playDyadic γr γl (fun s ↦ u (t₁ + s)) w₁ n t₂| < ε / 3 := by
      rw [playDyadic_add_dyadic hγ u w₀ n₀ k₀ n (le_max_left _ _) ht₂]
      exact (abs_playDyadic_sub_w₀_le γr γl (fun s ↦ u (t₁ + s))
        (playDyadic γr γl u w₀ n t₁) w₁ n t₂).trans_lt e2
    calc
      |generalizedPlay γr γl u w₀ (t₁ + t₂) -
        generalizedPlay γr γl (fun s ↦ u (t₁ + s)) w₁ t₂|
        ≤ |generalizedPlay γr γl u w₀ (t₁ + t₂) - playDyadic γr γl u w₀ n (t₁ + t₂)| +
            (|playDyadic γr γl u w₀ n (t₁ + t₂) -
              playDyadic γr γl (fun s ↦ u (t₁ + s)) w₁ n t₂| +
             |playDyadic γr γl (fun s ↦ u (t₁ + s)) w₁ n t₂ -
              generalizedPlay γr γl (fun s ↦ u (t₁ + s)) w₁ t₂|) := by
          have h1 := abs_sub_le (generalizedPlay γr γl u w₀ (t₁ + t₂))
            (playDyadic γr γl u w₀ n (t₁ + t₂))
            (generalizedPlay γr γl (fun s ↦ u (t₁ + s)) w₁ t₂)
          have h2 := abs_sub_le (playDyadic γr γl u w₀ n (t₁ + t₂))
            (playDyadic γr γl (fun s ↦ u (t₁ + s)) w₁ n t₂)
            (generalizedPlay γr γl (fun s ↦ u (t₁ + s)) w₁ t₂)
          linarith
      _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add e1 (add_lt_add e_mid e3)
      _ = ε := by ring
  by_contra hne
  exact lt_irrefl _ (h_approx _ (abs_pos.mpr (sub_ne_zero.mpr hne)))

/-- **Semigroup shift law** for `generalizedPlay`: for all `t₁, t₂ ≥ 0`, evolving `u` from `w₀`
for time `t₁ + t₂` equals evolving the shifted input `s ↦ u (t₁ + s)` from the intermediate
state `generalizedPlay γr γl u w₀ t₁` for time `t₂`. -/
theorem generalizedPlay_add {γr γl : ℝ → ℝ} (hγr : Monotone γr) (hγl : Monotone γl)
    (hγ : γr ≤ γl) (hγr_cont : Continuous γr) (hγl_cont : Continuous γl)
    {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Ici 0)) (w₀ : ℝ)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    generalizedPlay γr γl u w₀ (t₁ + t₂) =
      generalizedPlay γr γl (fun s ↦ u (t₁ + s)) (generalizedPlay γr γl u w₀ t₁) t₂ := by
  let T := t₁ + t₂ + 1
  have hu_comp : ContinuousOn u (Set.Icc 0 T) := hu.mono Set.Icc_subset_Ici_self
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.bddAbove_image hu_comp
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.bddBelow_image hu_comp
  let B : ℝ := max (max C₁ (-C₂)) 0
  have hu_bound : ∀ y ∈ Set.Icc 0 T, u y ∈ Set.Icc (-B) B := by
    intro y hy
    refine ⟨?_, (hC₁ ⟨y, hy, rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _))⟩
    have hlow : C₂ ≤ u y := hC₂ ⟨y, hy, rfl⟩
    have hneg : -C₂ ≤ B := (le_max_right _ _).trans (le_max_left _ _)
    linarith
  have hw_cont : ContinuousOn (generalizedPlay γr γl u w₀) (Set.Icc 0 T) :=
    (continuousOn_generalizedPlay hγr hγl hγ hγr_cont hγl_cont hu w₀).mono Set.Icc_subset_Ici_self
  have h_approx : ∀ ε > 0,
      |generalizedPlay γr γl u w₀ (t₁ + t₂) -
        generalizedPlay γr γl (fun s ↦ u (t₁ + s)) (generalizedPlay γr γl u w₀ t₁) t₂| < ε := by
    intro ε hε
    obtain ⟨δ₁, hδ₁, hδ₁_mod⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (tendsto_playModulus_zero (M := B) hγr_cont.continuousOn hγl_cont.continuousOn)
      (ε / 3) (by positivity)
    obtain ⟨δ₂, hδ₂, hδ₂_u⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hu_comp) (δ₁ / 2) (half_pos hδ₁)
    obtain ⟨δ₃, hδ₃, hδ₃_w⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hw_cont) (ε / 3) (by positivity)
    have hmin_pos : 0 < min (1 : ℝ) (min δ₂ δ₃) := lt_min zero_lt_one (lt_min hδ₂ hδ₃)
    obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one hmin_pos (by norm_num : (1 / 2 : ℝ) < 1)
    have hstep_lt : dyadicStep n₀ < min (1 : ℝ) (min δ₂ δ₃) := by
      simpa [dyadicStep_def, zpow_neg, zpow_natCast, one_div, inv_pow] using hn₀
    set k₀ := Nat.floor (t₁ * (2 : ℝ) ^ n₀)
    set d₁ := dyadicNode n₀ k₀
    have hd₁_nonneg : 0 ≤ d₁ := dyadicNode_nonneg n₀ k₀
    have hd₁_le : d₁ ≤ t₁ := dyadicNode_floor_le_of_nonneg' n₀ ht₁
    have hd₁_diff : t₁ - d₁ < min (1 : ℝ) (min δ₂ δ₃) := by
      have hlt_step : t₁ - d₁ < dyadicStep n₀ := by
        have hlt1 : t₁ < dyadicNode n₀ (k₀ + 1) := by
          calc t₁ = (t₁ * (2 : ℝ) ^ n₀) * dyadicStep n₀ := by
                rw [mul_assoc, pow_mul_dyadicStep, mul_one]
            _ < ((k₀ + 1 : ℕ) : ℝ) * dyadicStep n₀ :=
                mul_lt_mul_of_pos_right (by push_cast; exact Nat.lt_floor_add_one _)
                  (dyadicStep_pos n₀)
            _ = dyadicNode n₀ (k₀ + 1) := (dyadicNode_def _ _).symm
        linarith [dyadicNode_add_one n₀ k₀]
      exact lt_trans hlt_step hstep_lt
    have hd₁_mem : d₁ ∈ Set.Icc 0 T := ⟨hd₁_nonneg, by linarith⟩
    have ht₁_mem : t₁ ∈ Set.Icc 0 T := ⟨ht₁, by linarith⟩
    have hd₁t₂_mem : d₁ + t₂ ∈ Set.Icc 0 T := ⟨add_nonneg hd₁_nonneg ht₂, by linarith⟩
    have ht₁t₂_mem : t₁ + t₂ ∈ Set.Icc 0 T := ⟨add_nonneg ht₁ ht₂, by linarith⟩
    have e1 : |generalizedPlay γr γl u w₀ (t₁ + t₂) - generalizedPlay γr γl u w₀ (d₁ + t₂)| <
        ε / 3 := by
      have hdist : dist (t₁ + t₂) (d₁ + t₂) < δ₃ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]
        linarith [hd₁_diff.trans_le ((min_le_right _ _).trans (min_le_right _ _))]
      have h := hδ₃_w (t₁ + t₂) ht₁t₂_mem (d₁ + t₂) hd₁t₂_mem hdist
      rwa [Real.dist_eq] at h
    have ew_init : |generalizedPlay γr γl u w₀ d₁ - generalizedPlay γr γl u w₀ t₁| < ε / 3 := by
      have hdist : dist d₁ t₁ < δ₃ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hd₁_le)]
        exact hd₁_diff.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have h := hδ₃_w d₁ hd₁_mem t₁ ht₁_mem hdist
      rwa [Real.dist_eq] at h
    have e_mid : |generalizedPlay γr γl (fun s ↦ u (d₁ + s)) (generalizedPlay γr γl u w₀ d₁) t₂ -
        generalizedPlay γr γl (fun s ↦ u (t₁ + s)) (generalizedPlay γr γl u w₀ t₁) t₂| <
        ε / 3 := by
      have hu_d₁ : ContinuousOn (fun s ↦ u (d₁ + s)) (Set.Ici 0) :=
        hu.comp (continuousOn_const.add continuousOn_id)
          (fun s hs ↦ add_nonneg hd₁_nonneg hs)
      have hu_t₁ : ContinuousOn (fun s ↦ u (t₁ + s)) (Set.Ici 0) :=
        hu.comp (continuousOn_const.add continuousOn_id)
          (fun s hs ↦ add_nonneg ht₁ hs)
      have h_stab := abs_generalizedPlay_sub_le_zero hγr hγl hγ hγr_cont hγl_cont hu_d₁ hu_t₁
        (generalizedPlay γr γl u w₀ d₁) (generalizedPlay γr γl u w₀ t₁) ht₂
        (fun s hs ↦ hu_bound (d₁ + s) ⟨add_nonneg hd₁_nonneg hs.1, by linarith [hs.2]⟩)
        (fun s hs ↦ hu_bound (t₁ + s) ⟨add_nonneg ht₁ hs.1, by linarith [hs.2]⟩)
        (D := δ₁ / 2)
        (fun s hs ↦ by
          have hd_mem : d₁ + s ∈ Set.Icc 0 T := ⟨add_nonneg hd₁_nonneg hs.1, by linarith [hs.2]⟩
          have ht_mem : t₁ + s ∈ Set.Icc 0 T := ⟨add_nonneg ht₁ hs.1, by linarith [hs.2]⟩
          have hdist : dist (d₁ + s) (t₁ + s) < δ₂ := by
            rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
            linarith [hd₁_diff.trans_le ((min_le_right _ _).trans (min_le_left _ _))]
          have h := (hδ₂_u (d₁ + s) hd_mem (t₁ + s) ht_mem hdist).le
          rwa [Real.dist_eq] at h)
      have h_mod_lt : playModulus γr γl B (δ₁ / 2) < ε / 3 := by
        have hmem_nhds : δ₁ / 2 ∈ Set.Ici (0 : ℝ) := (half_pos hδ₁).le
        have hdist : dist (δ₁ / 2) 0 < δ₁ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ₁)]
          exact half_lt_self hδ₁
        have h := hδ₁_mod hmem_nhds hdist
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (playModulus_nonneg _ _ _ _)] at h
      exact h_stab.trans_lt (max_lt ew_init h_mod_lt)
    rw [generalizedPlay_add_dyadic hγr hγl hγ hγr_cont hγl_cont hu w₀ n₀ k₀ ht₂] at e1
    calc
      |generalizedPlay γr γl u w₀ (t₁ + t₂) -
        generalizedPlay γr γl (fun s ↦ u (t₁ + s)) (generalizedPlay γr γl u w₀ t₁) t₂|
        ≤ |generalizedPlay γr γl u w₀ (t₁ + t₂) -
            generalizedPlay γr γl (fun s ↦ u (d₁ + s)) (generalizedPlay γr γl u w₀ d₁) t₂| +
          |generalizedPlay γr γl (fun s ↦ u (d₁ + s)) (generalizedPlay γr γl u w₀ d₁) t₂ -
            generalizedPlay γr γl (fun s ↦ u (t₁ + s)) (generalizedPlay γr γl u w₀ t₁) t₂| :=
          abs_sub_le _ _ _
      _ < ε / 3 + ε / 3 := add_lt_add e1 e_mid
      _ < ε := by linarith
  by_contra hne
  exact lt_irrefl _ (h_approx _ (abs_pos.mpr (sub_ne_zero.mpr hne)))

/-- **Visintin's uniform continuity inequality** on an arbitrary compact interval `[t₁, t₂]`
(`0 ≤ t₁ ≤ t₂`):
`|generalizedPlay γr γl u₁ w₁₀ t₂ - generalizedPlay γr γl u₂ w₂₀ t₂|` is bounded by
`max |generalizedPlay γr γl u₁ w₁₀ t₁ - generalizedPlay γr γl u₂ w₂₀ t₁|
(playModulus γr γl B D)`. -/
theorem abs_generalizedPlay_sub_le {γr γl : ℝ → ℝ} (hγr : Monotone γr) (hγl : Monotone γl)
    (hγ : γr ≤ γl) (hγr_cont : Continuous γr) (hγl_cont : Continuous γl)
    {u₁ u₂ : ℝ → ℝ} (hu₁ : ContinuousOn u₁ (Set.Ici 0)) (hu₂ : ContinuousOn u₂ (Set.Ici 0))
    (w₁₀ w₂₀ : ℝ) {t₁ t₂ B D : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (hu₁_mem : ∀ s ∈ Set.Icc t₁ t₂, u₁ s ∈ Set.Icc (-B) B)
    (hu₂_mem : ∀ s ∈ Set.Icc t₁ t₂, u₂ s ∈ Set.Icc (-B) B)
    (hu_diff : ∀ s ∈ Set.Icc t₁ t₂, |u₁ s - u₂ s| ≤ D) :
    |generalizedPlay γr γl u₁ w₁₀ t₂ - generalizedPlay γr γl u₂ w₂₀ t₂| ≤
      max |generalizedPlay γr γl u₁ w₁₀ t₁ - generalizedPlay γr γl u₂ w₂₀ t₁|
        (playModulus γr γl B D) := by
  have hτ : 0 ≤ t₂ - t₁ := sub_nonneg.mpr ht₁₂
  have h_eq : t₁ + (t₂ - t₁) = t₂ := add_sub_cancel t₁ t₂
  rw [← h_eq, generalizedPlay_add hγr hγl hγ hγr_cont hγl_cont hu₁ w₁₀ ht₁ hτ,
    generalizedPlay_add hγr hγl hγ hγr_cont hγl_cont hu₂ w₂₀ ht₁ hτ]
  have hu₁' : ContinuousOn (fun s ↦ u₁ (t₁ + s)) (Set.Ici 0) :=
    hu₁.comp (continuousOn_const.add continuousOn_id)
      (fun s hs ↦ add_nonneg ht₁ hs)
  have hu₂' : ContinuousOn (fun s ↦ u₂ (t₁ + s)) (Set.Ici 0) :=
    hu₂.comp (continuousOn_const.add continuousOn_id)
      (fun s hs ↦ add_nonneg ht₁ hs)
  exact abs_generalizedPlay_sub_le_zero hγr hγl hγ hγr_cont hγl_cont hu₁' hu₂'
    (generalizedPlay γr γl u₁ w₁₀ t₁) (generalizedPlay γr γl u₂ w₂₀ t₁) hτ
    (fun s hs ↦ hu₁_mem (t₁ + s) ⟨le_add_of_nonneg_right hs.1, by linarith [hs.2]⟩)
    (fun s hs ↦ hu₂_mem (t₁ + s) ⟨le_add_of_nonneg_right hs.1, by linarith [hs.2]⟩)
    (fun s hs ↦ hu_diff (t₁ + s) ⟨le_add_of_nonneg_right hs.1, by linarith [hs.2]⟩)

/-- **Lipschitz stability of `generalizedPlay`**: when `γr` and `γl` are `L`-Lipschitz,
`|generalizedPlay γr γl u₁ w₁₀ t₂ - generalizedPlay γr γl u₂ w₂₀ t₂| ≤
max |generalizedPlay γr γl u₁ w₁₀ t₁ - generalizedPlay γr γl u₂ w₂₀ t₁| (L * D)`. -/
theorem abs_generalizedPlay_sub_le_of_lipschitzWith {γr γl : ℝ → ℝ}
    (hγr : Monotone γr) (hγl : Monotone γl) (hγ : γr ≤ γl)
    {L : ℝ≥0} (hγr_lip : LipschitzWith L γr) (hγl_lip : LipschitzWith L γl)
    {u₁ u₂ : ℝ → ℝ} (hu₁ : ContinuousOn u₁ (Set.Ici 0)) (hu₂ : ContinuousOn u₂ (Set.Ici 0))
    (w₁₀ w₂₀ : ℝ) {t₁ t₂ D : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (hD : 0 ≤ D)
    (hu_diff : ∀ s ∈ Set.Icc t₁ t₂, |u₁ s - u₂ s| ≤ D) :
    |generalizedPlay γr γl u₁ w₁₀ t₂ - generalizedPlay γr γl u₂ w₂₀ t₂| ≤
      max |generalizedPlay γr γl u₁ w₁₀ t₁ - generalizedPlay γr γl u₂ w₂₀ t₁|
        ((L : ℝ) * D) := by
  have hu₁_comp : ContinuousOn u₁ (Set.Icc t₁ t₂) :=
    hu₁.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ht₁))
  have hu₂_comp : ContinuousOn u₂ (Set.Icc t₁ t₂) :=
    hu₂.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ht₁))
  obtain ⟨A₁, hA₁⟩ := isCompact_Icc.bddAbove_image hu₁_comp
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.bddBelow_image hu₁_comp
  obtain ⟨A₂, hA₂⟩ := isCompact_Icc.bddAbove_image hu₂_comp
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.bddBelow_image hu₂_comp
  let B : ℝ := max (max (max A₁ (-B₁)) (max A₂ (-B₂))) 0
  have hB : 0 ≤ B := le_max_right _ _
  have hu₁_mem : ∀ s ∈ Set.Icc t₁ t₂, u₁ s ∈ Set.Icc (-B) B := by
    intro s hs
    have hi := hA₁ ⟨s, hs, rfl⟩
    have hlo := hB₁ ⟨s, hs, rfl⟩
    refine ⟨?_, hi.trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))⟩
    have hneg : -B₁ ≤ B := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
    linarith
  have hu₂_mem : ∀ s ∈ Set.Icc t₁ t₂, u₂ s ∈ Set.Icc (-B) B := by
    intro s hs
    have hi := hA₂ ⟨s, hs, rfl⟩
    have hlo := hB₂ ⟨s, hs, rfl⟩
    refine ⟨?_, hi.trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))⟩
    have hneg : -B₂ ≤ B := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
    linarith
  have h_lip_bound : playModulus γr γl B D ≤ (L : ℝ) * D := by
    simpa using playModulus_le_mul_of_lipschitzWith hγr_lip hγl_lip hB hD
  exact (abs_generalizedPlay_sub_le hγr hγl hγ hγr_lip.continuous hγl_lip.continuous hu₁ hu₂
    w₁₀ w₂₀ ht₁ ht₁₂ hu₁_mem hu₂_mem hu_diff).trans (max_le_max le_rfl h_lip_bound)

/-- **Pointwise comparison monotonicity** for `generalizedPlay`: if `γr₁ ≤ γr₂`, `γl₁ ≤ γl₂`,
`u₁ ≤ u₂` on `[0, t]`, and `w₁₀ ≤ w₂₀`, then `generalizedPlay γr₁ γl₁ u₁ w₁₀ t ≤
generalizedPlay γr₂ γl₂ u₂ w₂₀ t`. -/
theorem generalizedPlay_mono {γr₁ γl₁ γr₂ γl₂ : ℝ → ℝ}
    (hγr₁ : Monotone γr₁) (hγl₁ : Monotone γl₁) (hγ₁ : γr₁ ≤ γl₁)
    (hγr₁_cont : Continuous γr₁) (hγl₁_cont : Continuous γl₁)
    (hγr₂ : Monotone γr₂) (hγl₂ : Monotone γl₂) (hγ₂ : γr₂ ≤ γl₂)
    (hγr₂_cont : Continuous γr₂) (hγl₂_cont : Continuous γl₂)
    (hγr_le : γr₁ ≤ γr₂) (hγl_le : γl₁ ≤ γl₂)
    {u₁ u₂ : ℝ → ℝ} (hu₁ : ContinuousOn u₁ (Set.Ici 0)) (hu₂ : ContinuousOn u₂ (Set.Ici 0))
    {w₁₀ w₂₀ : ℝ} (hw₀ : w₁₀ ≤ w₂₀) {t : ℝ} (ht : 0 ≤ t)
    (hu_le : ∀ s ∈ Set.Icc 0 t, u₁ s ≤ u₂ s) :
    generalizedPlay γr₁ γl₁ u₁ w₁₀ t ≤ generalizedPlay γr₂ γl₂ u₂ w₂₀ t := by
  have h_clamp_le : ∀ x w, playClamp γr₁ γl₁ x w ≤ playClamp γr₂ γl₂ x w := fun x w ↦ by
    rw [playClamp_def, playClamp_def]
    exact min_le_min (hγl_le x) (max_le_max (hγr_le x) le_rfl)
  have h_nodes : ∀ n k : ℕ, dyadicNode n k ≤ t →
      playDyadicNodes γr₁ γl₁ u₁ w₁₀ n k ≤ playDyadicNodes γr₂ γl₂ u₂ w₂₀ n k := by
    intro n k hk
    induction k with
    | zero =>
      rw [playDyadicNodes_zero, playDyadicNodes_zero]
      exact (playClamp_mono hγr₁ hγl₁ (hu_le 0 ⟨le_rfl, ht⟩) hw₀).trans (h_clamp_le _ _)
    | succ k ih =>
      rw [playDyadicNodes_succ, playDyadicNodes_succ]
      have hk_prev : dyadicNode n k ≤ t := (dyadicNode_mono n (Nat.le_succ k)).trans hk
      have hk1_mem : dyadicNode n (k + 1) ∈ Set.Icc 0 t := ⟨dyadicNode_nonneg n (k + 1), hk⟩
      exact (playClamp_mono hγr₁ hγl₁ (hu_le _ hk1_mem) (ih hk_prev)).trans (h_clamp_le _ _)
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [generalizedPlay_zero, generalizedPlay_zero]
    exact (playClamp_mono hγr₁ hγl₁ (hu_le 0 ⟨le_rfl, le_rfl⟩) hw₀).trans (h_clamp_le _ _)
  · have h_tilde_le : ∀ s : ℝ, 0 ≤ s → u₁ (min s t) ≤ u₂ (min s t) := fun s hs ↦
      hu_le (min s t) ⟨le_min hs ht, min_le_right s t⟩
    have h_dyad : ∀ n : ℕ,
        playDyadic γr₁ γl₁ (fun s ↦ u₁ (min s t)) w₁₀ n t ≤
          playDyadic γr₂ γl₂ (fun s ↦ u₂ (min s t)) w₂₀ n t := by
      intro n
      simp only [playDyadic_def, not_le.mpr ht_pos, ↓reduceIte]
      set k := Nat.floor (t * (2 : ℝ) ^ n)
      have h_interp_le :
          dyadicInterp (fun s ↦ u₁ (min s t)) n t ≤ dyadicInterp (fun s ↦ u₂ (min s t)) n t := by
        simp only [dyadicInterp_def, not_le.mpr ht_pos, ↓reduceIte]
        have hθ_nonneg : 0 ≤ t * (2 : ℝ) ^ n - (k : ℝ) :=
          sub_nonneg.mpr (Nat.floor_le (mul_nonneg ht_pos.le (by positivity)))
        have hθ_le : t * (2 : ℝ) ^ n - (k : ℝ) ≤ 1 := by
          have hlt : t * (2 : ℝ) ^ n < (k : ℝ) + 1 := by
            simpa using Nat.lt_floor_add_one (t * (2 : ℝ) ^ n)
          linarith
        exact add_le_add
          (mul_le_mul_of_nonneg_left (h_tilde_le _ (dyadicNode_nonneg n k)) (sub_nonneg.mpr hθ_le))
          (mul_le_mul_of_nonneg_left (h_tilde_le _ (dyadicNode_nonneg n (k + 1))) hθ_nonneg)
      have h_node_k := h_nodes n k (dyadicNode_floor_le_of_nonneg' n ht_pos.le)
      have h_node_k' :
          playDyadicNodes γr₁ γl₁ (fun s ↦ u₁ (min s t)) w₁₀ n k ≤
            playDyadicNodes γr₂ γl₂ (fun s ↦ u₂ (min s t)) w₂₀ n k := by
        have heq1 : playDyadicNodes γr₁ γl₁ (fun s ↦ u₁ (min s t)) w₁₀ n k =
            playDyadicNodes γr₁ γl₁ u₁ w₁₀ n k := by
          have h_aux : ∀ m : ℕ, dyadicNode n m ≤ t →
              playDyadicNodes γr₁ γl₁ (fun s ↦ u₁ (min s t)) w₁₀ n m =
                playDyadicNodes γr₁ γl₁ u₁ w₁₀ n m := by
            intro m hm
            induction m with
            | zero =>
              simp only [playDyadicNodes_zero, min_eq_left ht]
            | succ m ihm =>
              simp only [playDyadicNodes_succ]
              rw [ihm ((dyadicNode_mono n (Nat.le_succ m)).trans hm), min_eq_left hm]
          exact h_aux k (dyadicNode_floor_le_of_nonneg' n ht_pos.le)
        have heq2 : playDyadicNodes γr₂ γl₂ (fun s ↦ u₂ (min s t)) w₂₀ n k =
            playDyadicNodes γr₂ γl₂ u₂ w₂₀ n k := by
          have h_aux : ∀ m : ℕ, dyadicNode n m ≤ t →
              playDyadicNodes γr₂ γl₂ (fun s ↦ u₂ (min s t)) w₂₀ n m =
                playDyadicNodes γr₂ γl₂ u₂ w₂₀ n m := by
            intro m hm
            induction m with
            | zero =>
              simp only [playDyadicNodes_zero, min_eq_left ht]
            | succ m ihm =>
              simp only [playDyadicNodes_succ]
              rw [ihm ((dyadicNode_mono n (Nat.le_succ m)).trans hm), min_eq_left hm]
          exact h_aux k (dyadicNode_floor_le_of_nonneg' n ht_pos.le)
        rw [heq1, heq2]
        exact h_node_k
      exact (playClamp_mono hγr₁ hγl₁ h_interp_le h_node_k').trans (h_clamp_le _ _)
    have hu₁_tilde : ContinuousOn (fun s ↦ u₁ (min s t)) (Set.Ici 0) :=
      hu₁.comp (continuous_id.min continuous_const).continuousOn
        (fun s hs ↦ le_min hs ht)
    have hu₂_tilde : ContinuousOn (fun s ↦ u₂ (min s t)) (Set.Ici 0) :=
      hu₂.comp (continuous_id.min continuous_const).continuousOn
        (fun s hs ↦ le_min hs ht)
    have h_cau₁ := generalizedPlay_eq_of_eqOn hγr₁ hγl₁ hγ₁ hγr₁_cont hγl₁_cont hu₁ hu₁_tilde w₁₀ ht
      (fun s hs ↦ by simp [min_eq_left hs.2])
    have h_cau₂ := generalizedPlay_eq_of_eqOn hγr₂ hγl₂ hγ₂ hγr₂_cont hγl₂_cont hu₂ hu₂_tilde w₂₀ ht
      (fun s hs ↦ by simp [min_eq_left hs.2])
    rw [h_cau₁, h_cau₂]
    exact le_of_tendsto_of_tendsto
      ((tendstoUniformlyOn_playDyadic_of_continuousOn_Ici hγr₁ hγl₁ hγ₁ hγr₁_cont hγl₁_cont w₁₀ t
        hu₁_tilde).tendsto_at ⟨ht_pos.le, le_rfl⟩)
      ((tendstoUniformlyOn_playDyadic_of_continuousOn_Ici hγr₂ hγl₂ hγ₂ hγr₂_cont hγl₂_cont w₂₀ t
        hu₂_tilde).tendsto_at ⟨ht_pos.le, le_rfl⟩)
      (Eventually.of_forall h_dyad)

end SemigroupAndStability

/-! ### 3. Exact monotone branch and interior-gap constancy formulas -/

section MonotoneBranches

/-- If `u` is nondecreasing on `[0, t]` and `w₀ ∈ [γr (u 0), γl (u 0)]`, then
`generalizedPlay γr γl u w₀ t = max (γr (u t)) w₀`. -/
theorem generalizedPlay_eq_max_of_monotoneOn {γr γl : ℝ → ℝ} (hγr : Monotone γr) (hγl : Monotone γl)
    (hγ : γr ≤ γl) (hγr_cont : Continuous γr) (hγl_cont : Continuous γl)
    {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Ici 0)) {w₀ : ℝ}
    (hw₀ : w₀ ∈ Set.Icc (γr (u 0)) (γl (u 0))) {t : ℝ} (ht : 0 ≤ t)
    (hu_mono : MonotoneOn u (Set.Icc 0 t)) :
    generalizedPlay γr γl u w₀ t = max (γr (u t)) w₀ := by
  have hw₀_le_γl : w₀ ≤ γl (u t) :=
    hw₀.2.trans (hγl (hu_mono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht))
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [generalizedPlay_zero_eq_of_mem_Icc hw₀, max_eq_right hw₀.1]
  · let τ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else t
    have hτ : StrictMono τ := by
      intro a b hab
      rcases a with ⟨_ | _ | a, ha⟩ <;> rcases b with ⟨_ | _ | b, hb⟩ <;>
        simp_all [τ, Fin.lt_def] <;> omega
    have hτ0 : τ 0 = 0 := rfl
    have hτ1 : τ (Fin.last 1) = t := rfl
    have h_cell : ∀ i : Fin 1,
        MonotoneOn u (Set.Icc (τ i.castSucc) (τ i.succ)) ∨
          AntitoneOn u (Set.Icc (τ i.castSucc) (τ i.succ)) := by
      intro i
      rcases i with ⟨_ | i, hi⟩
      · exact Or.inl hu_mono
      · omega
    rw [generalizedPlay_eq_playDiscrete hγr hγl hγ hγr_cont hγl_cont hu w₀ hτ hτ0 h_cell
      (hτ1 ▸ ⟨ht_pos.le, le_rfl⟩),
      playDiscrete_eq_of_mem_Ioc γr γl u w₀ hτ.monotone (0 : Fin 1) ht_pos le_rfl,
      Fin.val_zero, playDiscreteNodes_zero, hτ0, playClamp_eq_self hw₀]
    simp only [playClamp_apply, max_le_iff.mpr ⟨hγ (u t), hw₀_le_γl⟩, min_eq_right]

/-- If `u` is nonincreasing on `[0, t]` and `w₀ ∈ [γr (u 0), γl (u 0)]`, then
`generalizedPlay γr γl u w₀ t = min (γl (u t)) w₀`. -/
theorem generalizedPlay_eq_min_of_antitoneOn {γr γl : ℝ → ℝ} (hγr : Monotone γr) (hγl : Monotone γl)
    (hγ : γr ≤ γl) (hγr_cont : Continuous γr) (hγl_cont : Continuous γl)
    {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Ici 0)) {w₀ : ℝ}
    (hw₀ : w₀ ∈ Set.Icc (γr (u 0)) (γl (u 0))) {t : ℝ} (ht : 0 ≤ t)
    (hu_anti : AntitoneOn u (Set.Icc 0 t)) :
    generalizedPlay γr γl u w₀ t = min (γl (u t)) w₀ := by
  have hγr_le_w₀ : γr (u t) ≤ w₀ :=
    (hγr (hu_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht)).trans hw₀.1
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [generalizedPlay_zero_eq_of_mem_Icc hw₀, min_eq_right hw₀.2]
  · let τ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else t
    have hτ : StrictMono τ := by
      intro a b hab
      rcases a with ⟨_ | _ | a, ha⟩ <;> rcases b with ⟨_ | _ | b, hb⟩ <;>
        simp_all [τ, Fin.lt_def] <;> omega
    have hτ0 : τ 0 = 0 := rfl
    have hτ1 : τ (Fin.last 1) = t := rfl
    have h_cell : ∀ i : Fin 1,
        MonotoneOn u (Set.Icc (τ i.castSucc) (τ i.succ)) ∨
          AntitoneOn u (Set.Icc (τ i.castSucc) (τ i.succ)) := by
      intro i
      rcases i with ⟨_ | i, hi⟩
      · exact Or.inr hu_anti
      · omega
    rw [generalizedPlay_eq_playDiscrete hγr hγl hγ hγr_cont hγl_cont hu w₀ hτ hτ0 h_cell
      (hτ1 ▸ ⟨ht_pos.le, le_rfl⟩),
      playDiscrete_eq_of_mem_Ioc γr γl u w₀ hτ.monotone (0 : Fin 1) ht_pos le_rfl,
      Fin.val_zero, playDiscreteNodes_zero, hτ0, playClamp_eq_self hw₀]
    simp only [playClamp_apply, max_eq_right hγr_le_w₀]

/-- **Interior-gap constancy**: if `w₀ ∈ [γr (u s), γl (u s)]` for all `s ∈ [0, t]`, then
`generalizedPlay γr γl u w₀ t = w₀`. -/
theorem generalizedPlay_eq_of_mem_Icc {γr γl : ℝ → ℝ} (hγr : Monotone γr) (hγl : Monotone γl)
    (hγ : γr ≤ γl) (hγr_cont : Continuous γr) (hγl_cont : Continuous γl)
    {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Ici 0)) {w₀ : ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hw₀ : ∀ s ∈ Set.Icc 0 t, w₀ ∈ Set.Icc (γr (u s)) (γl (u s))) :
    generalizedPlay γr γl u w₀ t = w₀ := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact generalizedPlay_zero_eq_of_mem_Icc (hw₀ 0 ⟨le_rfl, le_rfl⟩)
  · have h_nodes : ∀ n k : ℕ, dyadicNode n k ≤ t →
        playDyadicNodes γr γl u w₀ n k = w₀ := by
      intro n k hk
      induction k with
      | zero =>
        rw [playDyadicNodes_zero, playClamp_eq_self (hw₀ 0 ⟨le_rfl, ht⟩)]
      | succ k ih =>
        rw [playDyadicNodes_succ, ih ((dyadicNode_mono n (Nat.le_succ k)).trans hk),
          playClamp_eq_self (hw₀ _ ⟨dyadicNode_nonneg n (k + 1), hk⟩)]
    have h_dyad : ∀ n : ℕ,
        playDyadic γr γl u w₀ n t = playClamp γr γl (dyadicInterp u n t) w₀ := by
      intro n
      simp only [playDyadic_def, not_le.mpr ht_pos, ↓reduceIte]
      rw [h_nodes n _ (dyadicNode_floor_le_of_nonneg' n ht_pos.le)]
    have hlim_lhs : Tendsto (fun n ↦ playDyadic γr γl u w₀ n t) atTop
        (𝓝 (generalizedPlay γr γl u w₀ t)) :=
      (tendstoUniformlyOn_playDyadic_of_continuousOn_Ici hγr hγl hγ hγr_cont hγl_cont w₀ t
        hu).tendsto_at ⟨ht_pos.le, le_rfl⟩
    have hlim_u : Tendsto (fun n ↦ dyadicInterp u n t) atTop (𝓝 (u t)) :=
      (tendstoUniformlyOn_dyadicInterp_of_continuousOn_Ici t hu).tendsto_at ⟨ht_pos.le, le_rfl⟩
    have hlim_rhs : Tendsto (fun n ↦ playClamp γr γl (dyadicInterp u n t) w₀) atTop
        (𝓝 (playClamp γr γl (u t) w₀)) := by
      simp only [playClamp_apply]
      exact (hγl_cont.continuousAt.tendsto.comp hlim_u).min
        ((hγr_cont.continuousAt.tendsto.comp hlim_u).max tendsto_const_nhds)
    rw [playClamp_eq_self (hw₀ t ⟨ht_pos.le, le_rfl⟩)] at hlim_rhs
    exact tendsto_nhds_unique (hlim_lhs.congr h_dyad) hlim_rhs

end MonotoneBranches

/-! ### 4. Finite parallel Prandtl–Ishlinskii superpositions -/

section PISuperposition

/-- Finite parallel Prandtl–Ishlinskii superposition of scalar generalized play operators indexed
by `s : Finset ι` with weights `μ : ι → ℝ`, boundary curves `γr γl : ι → ℝ → ℝ`, input `u`, and
initial states `w₀ : ι → ℝ`. -/
noncomputable def piSuperposition {ι : Type*} (s : Finset ι) (μ : ι → ℝ)
    (γr γl : ι → ℝ → ℝ) (u : ℝ → ℝ) (w₀ : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ s, μ i * generalizedPlay (γr i) (γl i) u (w₀ i) t

/-- Continuity of `piSuperposition` on `[0, ∞)`. -/
theorem continuousOn_piSuperposition {ι : Type*} (s : Finset ι) (μ : ι → ℝ)
    {γr γl : ι → ℝ → ℝ} (hγr : ∀ i ∈ s, Monotone (γr i)) (hγl : ∀ i ∈ s, Monotone (γl i))
    (hγ : ∀ i ∈ s, γr i ≤ γl i) (hγr_cont : ∀ i ∈ s, Continuous (γr i))
    (hγl_cont : ∀ i ∈ s, Continuous (γl i)) {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Ici 0))
    (w₀ : ι → ℝ) :
    ContinuousOn (piSuperposition s μ γr γl u w₀) (Set.Ici 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : piSuperposition ∅ μ γr γl u w₀ = fun _ ↦ 0 := by
      ext t
      simp [piSuperposition]
    rw [h0]
    exact continuousOn_const
  | insert a s ha ih =>
    have h_eq : piSuperposition (insert a s) μ γr γl u w₀ =
        fun t ↦ μ a * generalizedPlay (γr a) (γl a) u (w₀ a) t +
          piSuperposition s μ γr γl u w₀ t := by
      ext t
      simp [piSuperposition, Finset.sum_insert ha]
    rw [h_eq]
    exact (ContinuousOn.mul continuousOn_const
      (continuousOn_generalizedPlay (hγr a (Finset.mem_insert_self a s))
        (hγl a (Finset.mem_insert_self a s)) (hγ a (Finset.mem_insert_self a s))
        (hγr_cont a (Finset.mem_insert_self a s)) (hγl_cont a (Finset.mem_insert_self a s))
        hu (w₀ a))).add
      (ih (fun i hi ↦ hγr i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hγl i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hγ i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hγr_cont i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hγl_cont i (Finset.mem_insert_of_mem hi)))

/-- Semigroup shift law for `piSuperposition`. -/
theorem piSuperposition_add {ι : Type*} (s : Finset ι) (μ : ι → ℝ)
    {γr γl : ι → ℝ → ℝ} (hγr : ∀ i ∈ s, Monotone (γr i)) (hγl : ∀ i ∈ s, Monotone (γl i))
    (hγ : ∀ i ∈ s, γr i ≤ γl i) (hγr_cont : ∀ i ∈ s, Continuous (γr i))
    (hγl_cont : ∀ i ∈ s, Continuous (γl i)) {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Ici 0))
    (w₀ : ι → ℝ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    piSuperposition s μ γr γl u w₀ (t₁ + t₂) =
      piSuperposition s μ γr γl (fun τ ↦ u (t₁ + τ))
        (fun i ↦ generalizedPlay (γr i) (γl i) u (w₀ i) t₁) t₂ := by
  simp only [piSuperposition]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [generalizedPlay_add (hγr i hi) (hγl i hi) (hγ i hi) (hγr_cont i hi) (hγl_cont i hi) hu
    (w₀ i) ht₁ ht₂]

/-- Quantitative Lipschitz stability for `piSuperposition`. -/
theorem abs_piSuperposition_sub_le_of_lipschitzWith {ι : Type*} (s : Finset ι) (μ : ι → ℝ)
    {γr γl : ι → ℝ → ℝ} (hγr : ∀ i ∈ s, Monotone (γr i)) (hγl : ∀ i ∈ s, Monotone (γl i))
    (hγ : ∀ i ∈ s, γr i ≤ γl i) {L : ι → ℝ≥0}
    (hγr_lip : ∀ i ∈ s, LipschitzWith (L i) (γr i))
    (hγl_lip : ∀ i ∈ s, LipschitzWith (L i) (γl i))
    {u₁ u₂ : ℝ → ℝ} (hu₁ : ContinuousOn u₁ (Set.Ici 0)) (hu₂ : ContinuousOn u₂ (Set.Ici 0))
    (w₁₀ w₂₀ : ι → ℝ) {t₁ t₂ D : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (hD : 0 ≤ D)
    (hu_diff : ∀ τ ∈ Set.Icc t₁ t₂, |u₁ τ - u₂ τ| ≤ D) :
    |piSuperposition s μ γr γl u₁ w₁₀ t₂ - piSuperposition s μ γr γl u₂ w₂₀ t₂| ≤
      ∑ i ∈ s, |μ i| *
        max |generalizedPlay (γr i) (γl i) u₁ (w₁₀ i) t₁ -
              generalizedPlay (γr i) (γl i) u₂ (w₂₀ i) t₁|
          ((L i : ℝ) * D) := by
  simp only [piSuperposition, ← Finset.sum_sub_distrib, ← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    (abs_generalizedPlay_sub_le_of_lipschitzWith (hγr i hi) (hγl i hi) (hγ i hi)
      (hγr_lip i hi) (hγl_lip i hi) hu₁ hu₂ (w₁₀ i) (w₂₀ i) ht₁ ht₁₂ hD hu_diff)
    (abs_nonneg _)

/-- Comparison monotonicity for `piSuperposition` with nonnegative weights `μ i ≥ 0`. -/
theorem piSuperposition_mono {ι : Type*} (s : Finset ι) {μ : ι → ℝ} (hμ : ∀ i ∈ s, 0 ≤ μ i)
    {γr₁ γl₁ γr₂ γl₂ : ι → ℝ → ℝ}
    (hγr₁ : ∀ i ∈ s, Monotone (γr₁ i)) (hγl₁ : ∀ i ∈ s, Monotone (γl₁ i))
    (hγ₁ : ∀ i ∈ s, γr₁ i ≤ γl₁ i) (hγr₁_cont : ∀ i ∈ s, Continuous (γr₁ i))
    (hγl₁_cont : ∀ i ∈ s, Continuous (γl₁ i))
    (hγr₂ : ∀ i ∈ s, Monotone (γr₂ i)) (hγl₂ : ∀ i ∈ s, Monotone (γl₂ i))
    (hγ₂ : ∀ i ∈ s, γr₂ i ≤ γl₂ i) (hγr₂_cont : ∀ i ∈ s, Continuous (γr₂ i))
    (hγl₂_cont : ∀ i ∈ s, Continuous (γl₂ i))
    (hγr_le : ∀ i ∈ s, γr₁ i ≤ γr₂ i) (hγl_le : ∀ i ∈ s, γl₁ i ≤ γl₂ i)
    {u₁ u₂ : ℝ → ℝ} (hu₁ : ContinuousOn u₁ (Set.Ici 0)) (hu₂ : ContinuousOn u₂ (Set.Ici 0))
    {w₁₀ w₂₀ : ι → ℝ} (hw₀ : ∀ i ∈ s, w₁₀ i ≤ w₂₀ i) {t : ℝ} (ht : 0 ≤ t)
    (hu_le : ∀ τ ∈ Set.Icc 0 t, u₁ τ ≤ u₂ τ) :
    piSuperposition s μ γr₁ γl₁ u₁ w₁₀ t ≤ piSuperposition s μ γr₂ γl₂ u₂ w₂₀ t :=
  Finset.sum_le_sum fun i hi ↦
    mul_le_mul_of_nonneg_left
      (generalizedPlay_mono (hγr₁ i hi) (hγl₁ i hi) (hγ₁ i hi) (hγr₁_cont i hi) (hγl₁_cont i hi)
        (hγr₂ i hi) (hγl₂ i hi) (hγ₂ i hi) (hγr₂_cont i hi) (hγl₂_cont i hi)
        (hγr_le i hi) (hγl_le i hi) hu₁ hu₂ (hw₀ i hi) ht hu_le)
      (hμ i hi)

end PISuperposition

end PaperLib.Hysteresis
