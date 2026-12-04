/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.InvertibleMap.SplitCouplingRidge

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bidirectional List Composition and Ridge Splitting Flows

Provides a general compact-set bidirectional approximation theorem for finite compositions of
homeomorphisms (`PaperLib.Analysis.composeHomeomorphList_approx`) and $P$-fold splitting flows for
shallow `Real.arctan` ridge networks in a single coordinate
(`PaperLib.Analysis.coordNetSplitHomeo`), realizing every shallow `arctan` network Euler step on
`Fin (d₁ + d₂) → ℝ` as a compact limit of `PaperLib.Analysis.SplitAffineCouplingGen d₁ d₂` maps
with global shift bounds and $O(\Delta t^2)$ forward Euler accuracy:

1. **Bidirectional compact approximation** (`PaperLib.Analysis.composeHomeomorphList_approx`):
   compact-set forward and inverse approximation of `PaperLib.Analysis.composeHomeomorphList` on
   a proper normed space `E`, closed under any predicate preserved by `refl` and `trans`.
2. **Coordinate shallow-network splitting flows** (`PaperLib.Analysis.evalRidgeList`,
   `PaperLib.Analysis.coordNetSplitHomeo`,
   `PaperLib.Analysis.splitAffineCouplingGen_coordNetSplit_approx`):
   splitting a time step `Δt ≥ 0` into `P` substeps so every single-neuron increment satisfies
   the monotone `arctanStepHomeomorph` slope condition `|h * c * w_k| ≤ 1 / 2`.
3. **Global shift & Euler error bounds** (`PaperLib.Analysis.norm_coordNetSplitHomeo_sub_le`,
   `PaperLib.Analysis.norm_coordNetSplitHomeo_symm_sub_le`,
   `PaperLib.Analysis.norm_coordNetSplitHomeo_sub_euler_le`):
   linear-in-`Δt` global bounds on forward and inverse displacements and quadratic-in-`Δt` Euler
   remainder bounds.

## Main declarations

* `PaperLib.Analysis.composeHomeomorphList_approx`
* `PaperLib.Analysis.evalRidgeList`, `PaperLib.Analysis.evalRidgeList_nil`,
  `PaperLib.Analysis.evalRidgeList_cons`, `PaperLib.Analysis.coordNetSplitHomeo`,
  `PaperLib.Analysis.splitAffineCouplingGen_coordNetSplit_approx`
* `PaperLib.Analysis.norm_coordNetSplitHomeo_sub_le`,
  `PaperLib.Analysis.norm_coordNetSplitHomeo_symm_sub_le`,
  `PaperLib.Analysis.norm_coordNetSplitHomeo_sub_euler_le`
-/

public section

open Metric Set
open scoped BigOperators Pointwise

namespace PaperLib.Analysis

/-! ### 1. Bidirectional Compact Approximation of List Compositions -/

/-- General bidirectional compact-set approximation lemma for finite compositions of
homeomorphisms (`composeHomeomorphList`). -/
theorem composeHomeomorphList_approx {E : Type*}
    [NormedAddCommGroup E] [ProperSpace E]
    {P : (E ≃ₜ E) → Prop}
    (h_refl : P (Homeomorph.refl E))
    (h_trans : ∀ {A B : E ≃ₜ E}, P A → P B → P (A.trans B))
    (L : List (E ≃ₜ E))
    (hL : ∀ T ∈ L, ∀ {K₁ K₂ : Set E}, IsCompact K₁ → IsCompact K₂ → ∀ {η : ℝ}, 0 < η →
      ∃ H : E ≃ₜ E, P H ∧ (∀ x ∈ K₁, ‖H x - T x‖ < η) ∧ (∀ y ∈ K₂, ‖H.symm y - T.symm y‖ < η))
    {K₁ K₂ : Set E} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) {η : ℝ} (hη : 0 < η) :
    ∃ H : E ≃ₜ E, P H ∧
      (∀ x ∈ K₁, ‖H x - composeHomeomorphList L x‖ < η) ∧
      (∀ y ∈ K₂, ‖H.symm y - (composeHomeomorphList L).symm y‖ < η) := by
  induction L generalizing K₁ K₂ η with
  | nil =>
    refine ⟨Homeomorph.refl E, h_refl, fun x _ ↦ by simpa using hη, fun y _ ↦ by simpa using hη⟩
  | cons T ts ih =>
    have hT : ∀ {K₁ K₂ : Set E}, IsCompact K₁ → IsCompact K₂ → ∀ {η : ℝ}, 0 < η →
        ∃ H : E ≃ₜ E, P H ∧ (∀ x ∈ K₁, ‖H x - T x‖ < η) ∧ (∀ y ∈ K₂, ‖H.symm y - T.symm y‖ < η) :=
      fun {_ _} h1 h2 {_} h3 ↦ hL T (by simp) h1 h2 h3
    have hts : ∀ T' ∈ ts, ∀ {K₁ K₂ : Set E}, IsCompact K₁ → IsCompact K₂ → ∀ {η : ℝ}, 0 < η →
        ∃ H : E ≃ₜ E, P H ∧ (∀ x ∈ K₁, ‖H x - T' x‖ < η) ∧
          (∀ y ∈ K₂, ‖H.symm y - T'.symm y‖ < η) := fun T' hmem ↦ hL T' (by simp [hmem])
    let K₁' : Set E := (T '' K₁) + Metric.closedBall (0 : E) 1
    let K₂' : Set E := ((composeHomeomorphList ts).symm '' K₂) + Metric.closedBall (0 : E) 1
    have hK₁' : IsCompact K₁' :=
      (hK₁.image T.continuous).add (isCompact_closedBall (0 : E) 1)
    have hK₂' : IsCompact K₂' :=
      (hK₂.image (composeHomeomorphList ts).symm.continuous).add (isCompact_closedBall (0 : E) 1)
    have huc₁ : UniformContinuousOn (composeHomeomorphList ts) K₁' :=
      hK₁'.uniformContinuousOn_of_continuous (composeHomeomorphList ts).continuous.continuousOn
    have huc₂ : UniformContinuousOn T.symm K₂' :=
      hK₂'.uniformContinuousOn_of_continuous T.symm.continuous.continuousOn
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp huc₁ (η / 2) (half_pos hη)
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.uniformContinuousOn_iff.mp huc₂ (η / 2) (half_pos hη)
    let η₁ : ℝ := min (min δ₁ 1) (η / 2)
    let η₂ : ℝ := min (min δ₂ 1) (η / 2)
    have hη₁ : 0 < η₁ := lt_min (lt_min hδ₁_pos zero_lt_one) (half_pos hη)
    have hη₂ : 0 < η₂ := lt_min (lt_min hδ₂_pos zero_lt_one) (half_pos hη)
    obtain ⟨HT, hHT, hHT_fwd, hHT_inv⟩ := hT hK₁ hK₂' hη₁
    obtain ⟨Hts, hHts, hHts_fwd, hHts_inv⟩ := ih hts hK₁' hK₂ hη₂
    refine ⟨HT.trans Hts, h_trans hHT hHts, ?_, ?_⟩
    · intro x hx
      have hTx_mem : T x ∈ K₁' :=
        ⟨T x, ⟨x, hx, rfl⟩, 0, Metric.mem_closedBall_self zero_le_one, add_zero _⟩
      have hHTx_err : ‖HT x - T x‖ < min δ₁ 1 :=
        (hHT_fwd x hx).trans_le (min_le_left _ _)
      have hHTx_mem : HT x ∈ K₁' := by
        refine ⟨T x, ⟨x, hx, rfl⟩, HT x - T x, ?_, add_sub_cancel _ _⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hHTx_err.le.trans (min_le_right _ _)
      have h1 : ‖Hts (HT x) - composeHomeomorphList ts (HT x)‖ < η / 2 :=
        (hHts_fwd (HT x) hHTx_mem).trans_le (min_le_right _ _)
      have h2 : ‖composeHomeomorphList ts (HT x) - composeHomeomorphList ts (T x)‖ < η / 2 := by
        have hd : dist (HT x) (T x) < δ₁ := by
          rw [dist_eq_norm]
          exact hHTx_err.trans_le (min_le_left _ _)
        simpa [dist_eq_norm] using hδ₁ (HT x) hHTx_mem (T x) hTx_mem hd
      simp only [Homeomorph.trans_apply, composeHomeomorphList_cons]
      calc ‖Hts (HT x) - composeHomeomorphList ts (T x)‖
          ≤ ‖Hts (HT x) - composeHomeomorphList ts (HT x)‖ +
              ‖composeHomeomorphList ts (HT x) - composeHomeomorphList ts (T x)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < η / 2 + η / 2 := add_lt_add h1 h2
        _ = η := add_halves η
    · intro y hy
      have hTsym_mem : (composeHomeomorphList ts).symm y ∈ K₂' :=
        ⟨(composeHomeomorphList ts).symm y, ⟨y, hy, rfl⟩, 0, Metric.mem_closedBall_self zero_le_one,
          add_zero _⟩
      have hHsym_err : ‖Hts.symm y - (composeHomeomorphList ts).symm y‖ < min δ₂ 1 :=
        (hHts_inv y hy).trans_le (min_le_left _ _)
      have hHsym_mem : Hts.symm y ∈ K₂' := by
        refine ⟨(composeHomeomorphList ts).symm y, ⟨y, hy, rfl⟩,
          Hts.symm y - (composeHomeomorphList ts).symm y, ?_, add_sub_cancel _ _⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hHsym_err.le.trans (min_le_right _ _)
      have h1 : ‖HT.symm (Hts.symm y) - T.symm (Hts.symm y)‖ < η / 2 :=
        (hHT_inv (Hts.symm y) hHsym_mem).trans_le (min_le_right _ _)
      have h2 : ‖T.symm (Hts.symm y) - T.symm ((composeHomeomorphList ts).symm y)‖ < η / 2 := by
        have hd : dist (Hts.symm y) ((composeHomeomorphList ts).symm y) < δ₂ := by
          rw [dist_eq_norm]
          exact hHsym_err.trans_le (min_le_left _ _)
        simpa [dist_eq_norm] using hδ₂ (Hts.symm y) hHsym_mem ((composeHomeomorphList ts).symm y)
          hTsym_mem hd
      simp only [Homeomorph.symm_trans_apply, composeHomeomorphList_cons]
      calc ‖HT.symm (Hts.symm y) - T.symm ((composeHomeomorphList ts).symm y)‖
          ≤ ‖HT.symm (Hts.symm y) - T.symm (Hts.symm y)‖ +
              ‖T.symm (Hts.symm y) - T.symm ((composeHomeomorphList ts).symm y)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < η / 2 + η / 2 := add_lt_add h1 h2
        _ = η := add_halves η

/-! ### 2. $P$-Fold Ridge Splitting Flows -/

private lemma abs_arctan_sub_le (s t : ℝ) : |Real.arctan s - Real.arctan t| ≤ |s - t| := by
  rcases le_total s t with hst | hts
  · rcases eq_or_lt_of_le hst with rfl | hlt
    · simp
    · obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope Real.arctan (fun x ↦ (1 + x ^ 2)⁻¹) hlt
        Real.continuous_arctan.continuousOn (fun x _ ↦ Real.hasDerivAt_arctan' x)
      have hden : 1 ≤ 1 + ξ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      have hpos : 0 < (1 + ξ ^ 2)⁻¹ := by positivity
      have hle1 : (1 + ξ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hden
      rw [hξ, lt_div_iff₀ (sub_pos.mpr hlt), zero_mul] at hpos
      rw [hξ, div_le_one (sub_pos.mpr hlt)] at hle1
      rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_sub_comm s t,
        abs_of_nonneg (sub_nonneg.mpr hst)]
      linarith
  · rcases eq_or_lt_of_le hts with rfl | hlt
    · simp
    · obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope Real.arctan (fun x ↦ (1 + x ^ 2)⁻¹) hlt
        Real.continuous_arctan.continuousOn (fun x _ ↦ Real.hasDerivAt_arctan' x)
      have hden : 1 ≤ 1 + ξ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      have hpos : 0 < (1 + ξ ^ 2)⁻¹ := by positivity
      have hle1 : (1 + ξ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hden
      rw [hξ, lt_div_iff₀ (sub_pos.mpr hlt), zero_mul] at hpos
      rw [hξ, div_le_one (sub_pos.mpr hlt)] at hle1
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (sub_nonneg.mpr hts)]
      linarith

/-- Scalar shallow `Real.arctan` ridge network evaluated at `x : Fin n → ℝ`. -/
@[expose] noncomputable def evalRidgeList {n : ℕ} (neurons : List (ℝ × (Fin n → ℝ) × ℝ))
    (x : Fin n → ℝ) : ℝ :=
  (neurons.map fun t ↦ t.1 * Real.arctan ((∑ i, t.2.1 i * x i) + t.2.2)).sum

@[simp]
theorem evalRidgeList_nil {n : ℕ} (x : Fin n → ℝ) :
    evalRidgeList ([] : List (ℝ × (Fin n → ℝ) × ℝ)) x = 0 :=
  rfl

@[simp]
theorem evalRidgeList_cons {n : ℕ} (t : ℝ × (Fin n → ℝ) × ℝ)
    (ts : List (ℝ × (Fin n → ℝ) × ℝ)) (x : Fin n → ℝ) :
    evalRidgeList (t :: ts) x =
      t.1 * Real.arctan ((∑ i, t.2.1 i * x i) + t.2.2) + evalRidgeList ts x :=
  rfl

private def ridgeWeightSum {n : ℕ} (neurons : List (ℝ × (Fin n → ℝ) × ℝ)) : ℝ :=
  (neurons.map fun t ↦ |t.1|).sum

private def ridgeCoordLip {n : ℕ} (neurons : List (ℝ × (Fin n → ℝ) × ℝ)) (k : Fin n) : ℝ :=
  (neurons.map fun t ↦ |t.1 * t.2.1 k|).sum

private lemma ridgeWeightSum_nonneg {n : ℕ} (neurons : List (ℝ × (Fin n → ℝ) × ℝ)) :
    0 ≤ ridgeWeightSum neurons := by
  induction neurons with
  | nil => simp [ridgeWeightSum]
  | cons a t ih =>
    simp only [ridgeWeightSum, List.map_cons, List.sum_cons] at ih ⊢
    exact add_nonneg (abs_nonneg _) ih

private lemma ridgeCoordLip_nonneg {n : ℕ} (neurons : List (ℝ × (Fin n → ℝ) × ℝ)) (k : Fin n) :
    0 ≤ ridgeCoordLip neurons k := by
  induction neurons with
  | nil => simp [ridgeCoordLip]
  | cons a t ih =>
    simp only [ridgeCoordLip, List.map_cons, List.sum_cons] at ih ⊢
    exact add_nonneg (abs_nonneg _) ih

private lemma abs_evalRidgeList_sub_le_of_update {n : ℕ}
    (neurons : List (ℝ × (Fin n → ℝ) × ℝ)) (k : Fin n) {x y : Fin n → ℝ}
    (hagree : ∀ j ≠ k, y j = x j) :
    |evalRidgeList neurons y - evalRidgeList neurons x| ≤
      ridgeCoordLip neurons k * ‖y - x‖ := by
  induction neurons with
  | nil => simp [evalRidgeList, ridgeCoordLip]
  | cons t ts ih =>
    rcases t with ⟨c, w, b⟩
    simp only [evalRidgeList, ridgeCoordLip, List.map_cons, List.sum_cons] at ih ⊢
    have hdiff_sum : (∑ i, w i * y i + b) - (∑ i, w i * x i + b) = w k * (y k - x k) := by
      have heq : ∑ i, w i * (y i - x i) = w k * (y k - x k) :=
        Finset.sum_eq_single k (fun i _ hik ↦ by simp [hagree i hik]) (by simp)
      calc (∑ i, w i * y i + b) - (∑ i, w i * x i + b)
          = (∑ i, w i * y i) - (∑ i, w i * x i) := by ring
        _ = ∑ i, (w i * y i - w i * x i) := (Finset.sum_sub_distrib _ _).symm
        _ = ∑ i, w i * (y i - x i) := Finset.sum_congr rfl fun i _ ↦ by ring
        _ = w k * (y k - x k) := heq
    have hterm : |c * Real.arctan (∑ i, w i * y i + b) - c * Real.arctan (∑ i, w i * x i + b)| ≤
        |c * w k| * ‖y - x‖ := by
      rw [← mul_sub, abs_mul]
      calc |c| * |Real.arctan (∑ i, w i * y i + b) - Real.arctan (∑ i, w i * x i + b)|
          ≤ |c| * |(∑ i, w i * y i + b) - (∑ i, w i * x i + b)| :=
            mul_le_mul_of_nonneg_left (abs_arctan_sub_le _ _) (abs_nonneg c)
        _ = |c| * |w k * (y k - x k)| := by rw [hdiff_sum]
        _ = |c * w k| * |y k - x k| := by rw [abs_mul, abs_mul, mul_assoc]
        _ ≤ |c * w k| * ‖y - x‖ :=
            mul_le_mul_of_nonneg_left (norm_le_pi_norm (y - x) k) (abs_nonneg _)
    calc |(c * Real.arctan (∑ i, w i * y i + b) + evalRidgeList ts y) -
          (c * Real.arctan (∑ i, w i * x i + b) + evalRidgeList ts x)|
        ≤ |c * Real.arctan (∑ i, w i * y i + b) - c * Real.arctan (∑ i, w i * x i + b)| +
            |evalRidgeList ts y - evalRidgeList ts x| := by
          rw [show (c * Real.arctan (∑ i, w i * y i + b) + evalRidgeList ts y) -
                (c * Real.arctan (∑ i, w i * x i + b) + evalRidgeList ts x) =
              (c * Real.arctan (∑ i, w i * y i + b) - c * Real.arctan (∑ i, w i * x i + b)) +
                (evalRidgeList ts y - evalRidgeList ts x) by ring]
          exact abs_add_le _ _
      _ ≤ |c * w k| * ‖y - x‖ + ridgeCoordLip ts k * ‖y - x‖ := add_le_add hterm ih
      _ = (|c * w k| + ridgeCoordLip ts k) * ‖y - x‖ := by ring

private noncomputable def splitSubstepCount {n : ℕ}
    (neurons : List (ℝ × (Fin n → ℝ) × ℝ)) (k : Fin n) (Δt : ℝ) : ℕ :=
  Nat.floor (2 * Δt * ridgeCoordLip neurons k) + 1

private noncomputable def singlePassHomeoList {n : ℕ}
    (neurons : List (ℝ × (Fin n → ℝ) × ℝ)) (k : Fin n)
    (hk : ∀ t ∈ neurons, t.2.1 k ≠ 0) (h : ℝ) (hh : 0 ≤ h)
    (hstep : ∀ t ∈ neurons, |h * t.1 * t.2.1 k| ≤ 1 / 2) :
    List ((Fin n → ℝ) ≃ₜ (Fin n → ℝ)) :=
  match neurons with
  | [] => []
  | (c, w, b) :: rest =>
    have hw : w k ≠ 0 := hk (c, w, b) (by simp)
    have hcw : |(h * c) * w k| ≤ 1 / 2 := by
      simpa [mul_assoc] using hstep (c, w, b) (by simp)
    ridgeStepHomeomorph k w hw b (h * c) hcw ::
      singlePassHomeoList rest k (fun t ht ↦ hk t (by simp [ht])) h hh
        (fun t ht ↦ hstep t (by simp [ht]))

private lemma splitStep_cond {n : ℕ} (neurons : List (ℝ × (Fin n → ℝ) × ℝ)) (k : Fin n)
    (Δt : ℝ) (hΔt : 0 ≤ Δt) :
    let P := splitSubstepCount neurons k Δt
    let h := Δt / (P : ℝ)
    ∀ t ∈ neurons, |h * t.1 * t.2.1 k| ≤ 1 / 2 := by
  intro P h t ht
  have hP_pos : (0 : ℝ) < P := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hh : 0 ≤ h := div_nonneg hΔt hP_pos.le
  have hle : |t.1 * t.2.1 k| ≤ ridgeCoordLip neurons k := by
    clear hh hΔt h P hP_pos
    induction neurons with
    | nil => simp at ht
    | cons a rest ih =>
      simp only [List.mem_cons] at ht
      rcases ht with rfl | ht'
      · simp only [ridgeCoordLip, List.map_cons, List.sum_cons]
        exact le_add_of_nonneg_right (ridgeCoordLip_nonneg rest k)
      · simp only [ridgeCoordLip, List.map_cons, List.sum_cons]
        exact (ih ht').trans (le_add_of_nonneg_left (abs_nonneg _))
  have hlt : 2 * Δt * ridgeCoordLip neurons k < P := by
    dsimp only [P, splitSubstepCount]
    push_cast
    exact Nat.lt_floor_add_one _
  have hmul : h * |t.1 * t.2.1 k| ≤ 1 / 2 := by
    rw [show h * |t.1 * t.2.1 k| = (Δt * |t.1 * t.2.1 k|) / P by simp [h]; ring]
    rw [div_le_iff₀ hP_pos]
    have h1 : Δt * |t.1 * t.2.1 k| ≤ Δt * ridgeCoordLip neurons k :=
      mul_le_mul_of_nonneg_left hle hΔt
    linarith
  simpa [abs_mul, abs_of_nonneg hh, mul_assoc] using hmul

private noncomputable def coordNetSplitList {n : ℕ}
    (neurons : List (ℝ × (Fin n → ℝ) × ℝ)) (k : Fin n)
    (hk : ∀ t ∈ neurons, t.2.1 k ≠ 0) (Δt : ℝ) (hΔt : 0 ≤ Δt) :
    List ((Fin n → ℝ) ≃ₜ (Fin n → ℝ)) :=
  let P := splitSubstepCount neurons k Δt
  let h := Δt / (P : ℝ)
  have hh : 0 ≤ h := div_nonneg hΔt (Nat.cast_nonneg P)
  (List.replicate P
    (singlePassHomeoList neurons k hk h hh (splitStep_cond neurons k Δt hΔt))).flatten

/-- Realizes a $P$-fold splitting of the single-coordinate shallow `Real.arctan` Euler step
`x ↦ x + (Δt * evalRidgeList neurons x) • Pi.single k 1` as a composition of exact
`ridgeStepHomeomorph` layers. -/
noncomputable def coordNetSplitHomeo {n : ℕ}
    (neurons : List (ℝ × (Fin n → ℝ) × ℝ)) (k : Fin n)
    (hk : ∀ t ∈ neurons, t.2.1 k ≠ 0) (Δt : ℝ) (hΔt : 0 ≤ Δt) :
    (Fin n → ℝ) ≃ₜ (Fin n → ℝ) :=
  composeHomeomorphList (coordNetSplitList neurons k hk Δt hΔt)

private lemma singlePassHomeoList_mem_split {n : ℕ}
    (neurons : List (ℝ × (Fin n → ℝ) × ℝ)) (k : Fin n)
    (hk : ∀ t ∈ neurons, t.2.1 k ≠ 0) (h : ℝ) (hh : 0 ≤ h)
    (hstep : ∀ t ∈ neurons, |h * t.1 * t.2.1 k| ≤ 1 / 2)
    {T : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)}
    (hT : T ∈ singlePassHomeoList neurons k hk h hh hstep) :
    ∃ c w b hw hcw, T = ridgeStepHomeomorph k w hw b c hcw := by
  induction neurons with
  | nil => simp [singlePassHomeoList] at hT
  | cons a rest ih =>
    rcases a with ⟨c, w, b⟩
    simp only [singlePassHomeoList, List.mem_cons] at hT
    rcases hT with rfl | hrest
    · exact ⟨h * c, w, b, _, _, rfl⟩
    · exact ih _ _ hrest

/-- Every `coordNetSplitHomeo` map is uniformly approximated in both forward and inverse
directions on compact sets by `SplitAffineCouplingGen d₁ d₂`. -/
theorem splitAffineCouplingGen_coordNetSplit_approx {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (neurons : List (ℝ × (Fin (d₁ + d₂) → ℝ) × ℝ)) (k : Fin (d₁ + d₂))
    (hk : ∀ t ∈ neurons, t.2.1 k ≠ 0) (Δt : ℝ) (hΔt : 0 ≤ Δt)
    {K₁ K₂ : Set (Fin (d₁ + d₂) → ℝ)} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    {η : ℝ} (hη : 0 < η) :
    ∃ H : (Fin (d₁ + d₂) → ℝ) ≃ₜ (Fin (d₁ + d₂) → ℝ),
      SplitAffineCouplingGen d₁ d₂ H ∧
        (∀ x ∈ K₁, ‖H x - coordNetSplitHomeo neurons k hk Δt hΔt x‖ < η) ∧
        (∀ y ∈ K₂, ‖H.symm y - (coordNetSplitHomeo neurons k hk Δt hΔt).symm y‖ < η) := by
  refine composeHomeomorphList_approx SplitAffineCouplingGen.refl
    (fun hA hB ↦ SplitAffineCouplingGen.trans hA hB) _ ?_ hK₁ hK₂ hη
  intro T hT K₁' K₂' hK₁' hK₂' η' hη'
  simp only [coordNetSplitList, List.mem_flatten, List.mem_replicate] at hT
  obtain ⟨L, ⟨_, rfl⟩, hTL⟩ := hT
  obtain ⟨c, w, b, hw, hcw, rfl⟩ := singlePassHomeoList_mem_split _ _ _ _ _ _ hTL
  exact splitAffineCouplingGen_ridgeStep_approx hd₁ hd₂ k w hw b c hcw hK₁' hK₂' hη'

private lemma singlePass_bounds {n : ℕ} (neurons : List (ℝ × (Fin n → ℝ) × ℝ)) (k : Fin n)
    (hk : ∀ t ∈ neurons, t.2.1 k ≠ 0) (h : ℝ) (hh : 0 ≤ h)
    (hstep : ∀ t ∈ neurons, |h * t.1 * t.2.1 k| ≤ 1 / 2) :
    let F := composeHomeomorphList (singlePassHomeoList neurons k hk h hh hstep)
    (∀ x j, j ≠ k → F x j = x j) ∧
    (∀ y j, j ≠ k → F.symm y j = y j) ∧
    (∀ x, ‖F x - x‖ ≤ h * (Real.pi / 2) * ridgeWeightSum neurons) ∧
    (∀ y, ‖F.symm y - y‖ ≤ h * (Real.pi / 2) * ridgeWeightSum neurons) ∧
    (∀ x, ‖F x - (x + (h * evalRidgeList neurons x) • Pi.single k 1)‖ ≤
      h ^ 2 * (Real.pi / 2) * ridgeWeightSum neurons * ridgeCoordLip neurons k) := by
  induction neurons with
  | nil =>
    refine ⟨fun x j _ ↦ rfl, fun y j _ ↦ rfl,
      fun x ↦ by simp [singlePassHomeoList, composeHomeomorphList_nil, ridgeWeightSum],
      fun y ↦ by simp [singlePassHomeoList, composeHomeomorphList_nil, ridgeWeightSum],
      fun x ↦ by
        simp [singlePassHomeoList, composeHomeomorphList_nil, evalRidgeList, ridgeWeightSum]⟩
  | cons a rest ih =>
    rcases a with ⟨c, w, b⟩
    obtain ⟨ih_ne, ih_symm_ne, ih_fwd, ih_inv, ih_eul⟩ :=
      ih (fun t ht ↦ hk t (by simp [ht])) (fun t ht ↦ hstep t (by simp [ht]))
    have hw : w k ≠ 0 := hk (c, w, b) (by simp)
    have hcw : |(h * c) * w k| ≤ 1 / 2 := by simpa [mul_assoc] using hstep (c, w, b) (by simp)
    let T := ridgeStepHomeomorph k w hw b (h * c) hcw
    let R := composeHomeomorphList (singlePassHomeoList rest k
      (fun t ht ↦ hk t (by simp [ht])) h hh (fun t ht ↦ hstep t (by simp [ht])))
    have hF_eq : composeHomeomorphList (singlePassHomeoList ((c, w, b) :: rest) k hk h hh hstep) =
        T.trans R := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x j hjk
      rw [hF_eq, Homeomorph.trans_apply, ih_ne _ j hjk,
        ridgeStepHomeomorph_apply_ne _ _ _ _ _ _ hjk]
    · intro y j hjk
      rw [hF_eq, Homeomorph.symm_trans_apply,
        ridgeStepHomeomorph_symm_apply_ne _ _ _ _ _ _ hjk, ih_symm_ne _ j hjk]
    · intro x
      rw [hF_eq, Homeomorph.trans_apply]
      have h1 := ih_fwd (T x)
      have h2 := norm_ridgeStepHomeomorph_sub_le k w hw b (h * c) hcw x
      rw [abs_mul, abs_of_nonneg hh] at h2
      calc ‖R (T x) - x‖ ≤ ‖R (T x) - T x‖ + ‖T x - x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ h * (Real.pi / 2) * ridgeWeightSum rest + h * |c| * (Real.pi / 2) := add_le_add h1 h2
        _ = h * (Real.pi / 2) * ridgeWeightSum ((c, w, b) :: rest) := by
          simp [ridgeWeightSum]; ring
    · intro y
      rw [hF_eq, Homeomorph.symm_trans_apply]
      have h1 := norm_ridgeStepHomeomorph_symm_sub_le k w hw b (h * c) hcw (R.symm y)
      rw [abs_mul, abs_of_nonneg hh] at h1
      have h2 := ih_inv y
      calc ‖T.symm (R.symm y) - y‖
          ≤ ‖T.symm (R.symm y) - R.symm y‖ + ‖R.symm y - y‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ h * |c| * (Real.pi / 2) + h * (Real.pi / 2) * ridgeWeightSum rest := add_le_add h1 h2
        _ = h * (Real.pi / 2) * ridgeWeightSum ((c, w, b) :: rest) := by
          simp [ridgeWeightSum]; ring
    · intro x
      rw [hF_eq, Homeomorph.trans_apply]
      have hTx : T x = x + (h * c * Real.arctan (∑ i, w i * x i + b)) • Pi.single k 1 := by
        simp [T, mul_assoc]
      have hTx_shift : ‖T x - x‖ ≤ h * |c| * (Real.pi / 2) := by
        have hb := norm_ridgeStepHomeomorph_sub_le k w hw b (h * c) hcw x
        rwa [abs_mul, abs_of_nonneg hh] at hb
      have hTx_agree : ∀ j ≠ k, T x j = x j :=
        fun j hjk ↦ ridgeStepHomeomorph_apply_ne _ _ _ _ _ _ hjk x
      have hReul := ih_eul (T x)
      have hRest_lip : |evalRidgeList rest (T x) - evalRidgeList rest x| ≤
          ridgeCoordLip rest k * ‖T x - x‖ :=
        abs_evalRidgeList_sub_le_of_update rest k hTx_agree
      have hsplit : R (T x) - (x + (h * evalRidgeList ((c, w, b) :: rest) x) • Pi.single k 1) =
          (R (T x) - (T x + (h * evalRidgeList rest (T x)) • Pi.single k 1)) +
            (h * (evalRidgeList rest (T x) - evalRidgeList rest x)) • Pi.single k 1 := by
        rw [hTx]
        simp only [evalRidgeList, List.map_cons, List.sum_cons]
        ext j
        by_cases hjk : j = k <;> simp [Pi.single_apply, hjk]; ring
      have hpi : ‖(Pi.single k (1 : ℝ) : Fin n → ℝ)‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        by_cases hi : i = k <;> simp [hi]
      have h2 : ‖(h * (evalRidgeList rest (T x) - evalRidgeList rest x)) • Pi.single k (1 : ℝ)‖ ≤
          h ^ 2 * (Real.pi / 2) * |c| * ridgeCoordLip rest k := by
        have hrc := ridgeCoordLip_nonneg rest k
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hh]
        calc h * |evalRidgeList rest (T x) - evalRidgeList rest x| *
              ‖(Pi.single k (1 : ℝ) : Fin n → ℝ)‖
            ≤ h * (ridgeCoordLip rest k * ‖T x - x‖) * 1 := by
              refine mul_le_mul ?_ hpi (norm_nonneg _)
                (mul_nonneg hh (mul_nonneg hrc (norm_nonneg _)))
              exact mul_le_mul_of_nonneg_left hRest_lip hh
          _ ≤ h * (ridgeCoordLip rest k * (h * |c| * (Real.pi / 2))) * 1 := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hh) zero_le_one
              exact mul_le_mul_of_nonneg_left hTx_shift (ridgeCoordLip_nonneg rest k)
          _ = h ^ 2 * (Real.pi / 2) * |c| * ridgeCoordLip rest k := by ring
      have hr1 : 0 ≤ h ^ 2 * (Real.pi / 2) * ridgeWeightSum rest * |c * w k| := by
        have hws := ridgeWeightSum_nonneg rest
        positivity
      have hr2 : 0 ≤ h ^ 2 * (Real.pi / 2) * |c| * |c * w k| := by positivity
      calc ‖R (T x) - (x + (h * evalRidgeList ((c, w, b) :: rest) x) • Pi.single k 1)‖
          ≤ ‖R (T x) - (T x + (h * evalRidgeList rest (T x)) • Pi.single k 1)‖ +
              ‖(h * (evalRidgeList rest (T x) - evalRidgeList rest x)) • Pi.single k (1 : ℝ)‖ := by
            rw [hsplit]
            exact norm_add_le _ _
        _ ≤ h ^ 2 * (Real.pi / 2) * ridgeWeightSum rest * ridgeCoordLip rest k +
              h ^ 2 * (Real.pi / 2) * |c| * ridgeCoordLip rest k := add_le_add hReul h2
        _ ≤ h ^ 2 * (Real.pi / 2) * (|c| + ridgeWeightSum rest) *
              (|c * w k| + ridgeCoordLip rest k) := by
          have hexp : h ^ 2 * (Real.pi / 2) * (|c| + ridgeWeightSum rest) *
                (|c * w k| + ridgeCoordLip rest k) =
              (h ^ 2 * (Real.pi / 2) * ridgeWeightSum rest * ridgeCoordLip rest k +
                h ^ 2 * (Real.pi / 2) * |c| * ridgeCoordLip rest k) +
                (h ^ 2 * (Real.pi / 2) * ridgeWeightSum rest * |c * w k| +
                  h ^ 2 * (Real.pi / 2) * |c| * |c * w k|) := by ring
          linarith
        _ = h ^ 2 * (Real.pi / 2) * ridgeWeightSum ((c, w, b) :: rest) *
              ridgeCoordLip ((c, w, b) :: rest) k := by
          simp [ridgeWeightSum, ridgeCoordLip]

private lemma replicate_composeHomeomorphList {n : ℕ} (P : ℕ)
    (L : List ((Fin n → ℝ) ≃ₜ (Fin n → ℝ))) :
    composeHomeomorphList (List.replicate P L).flatten =
      composeHomeomorphList (List.replicate P (composeHomeomorphList L)) := by
  induction P with
  | zero => simp
  | succ m ih =>
    simp only [List.replicate_succ, List.flatten_cons, composeHomeomorphList_append,
      composeHomeomorphList_cons, ih]

private lemma iterate_singlePass_bounds {n : ℕ} (neurons : List (ℝ × (Fin n → ℝ) × ℝ))
    (k : Fin n) (hk : ∀ t ∈ neurons, t.2.1 k ≠ 0) (h : ℝ) (hh : 0 ≤ h)
    (hstep : ∀ t ∈ neurons, |h * t.1 * t.2.1 k| ≤ 1 / 2) (Q : ℕ) :
    let F := composeHomeomorphList (singlePassHomeoList neurons k hk h hh hstep)
    let S := composeHomeomorphList (List.replicate Q F)
    (∀ x j, j ≠ k → S x j = x j) ∧
    (∀ x, ‖S x - x‖ ≤ (Q : ℝ) * (h * (Real.pi / 2) * ridgeWeightSum neurons)) ∧
    (∀ y, ‖S.symm y - y‖ ≤ (Q : ℝ) * (h * (Real.pi / 2) * ridgeWeightSum neurons)) ∧
    (∀ x, ‖S x - (x + ((Q : ℝ) * h * evalRidgeList neurons x) • Pi.single k 1)‖ ≤
      (Q : ℝ) ^ 2 * (h ^ 2 * (Real.pi / 2) * ridgeWeightSum neurons *
        ridgeCoordLip neurons k)) := by
  intro F
  obtain ⟨hF_ne, _, hF_fwd, hF_inv, hF_eul⟩ :=
    singlePass_bounds neurons k hk h hh hstep
  induction Q with
  | zero =>
    refine ⟨fun x j _ ↦ rfl, fun x ↦ by simp, fun y ↦ by simp, fun x ↦ by simp⟩
  | succ m ih =>
    rcases ih with ⟨ih_ne, ih_fwd, ih_inv, ih_eul⟩
    let Sm := composeHomeomorphList (List.replicate m F)
    have hS_eq : composeHomeomorphList (List.replicate (m + 1) F) = F.trans Sm := by
      simp [Sm, List.replicate_succ, composeHomeomorphList_cons]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x j hjk
      rw [hS_eq, Homeomorph.trans_apply, ih_ne _ j hjk, hF_ne _ j hjk]
    · intro x
      rw [hS_eq, Homeomorph.trans_apply]
      have h1 := ih_fwd (F x)
      have h2 := hF_fwd x
      calc ‖Sm (F x) - x‖ ≤ ‖Sm (F x) - F x‖ + ‖F x - x‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (m : ℝ) * (h * (Real.pi / 2) * ridgeWeightSum neurons) +
              h * (Real.pi / 2) * ridgeWeightSum neurons := add_le_add h1 h2
        _ = ((m + 1 : ℕ) : ℝ) * (h * (Real.pi / 2) * ridgeWeightSum neurons) := by
            push_cast; ring
    · intro y
      rw [hS_eq, Homeomorph.symm_trans_apply]
      have h1 := hF_inv (Sm.symm y)
      have h2 := ih_inv y
      calc ‖F.symm (Sm.symm y) - y‖ ≤ ‖F.symm (Sm.symm y) - Sm.symm y‖ + ‖Sm.symm y - y‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ h * (Real.pi / 2) * ridgeWeightSum neurons +
              (m : ℝ) * (h * (Real.pi / 2) * ridgeWeightSum neurons) := add_le_add h1 h2
        _ = ((m + 1 : ℕ) : ℝ) * (h * (Real.pi / 2) * ridgeWeightSum neurons) := by
            push_cast; ring
    · intro x
      rw [hS_eq, Homeomorph.trans_apply]
      let C := h ^ 2 * (Real.pi / 2) * ridgeWeightSum neurons * ridgeCoordLip neurons k
      have hC_nn : 0 ≤ C := by
        have := ridgeWeightSum_nonneg neurons
        have := ridgeCoordLip_nonneg neurons k
        positivity
      have hpi : ‖(Pi.single k (1 : ℝ) : Fin n → ℝ)‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        by_cases hi : i = k <;> simp [hi]
      have hsplit : Sm (F x) - (x + (((m + 1 : ℕ) : ℝ) * h * evalRidgeList neurons x) •
              Pi.single k 1) =
          (Sm (F x) - (F x + ((m : ℝ) * h * evalRidgeList neurons (F x)) • Pi.single k 1)) +
          (F x - (x + (h * evalRidgeList neurons x) • Pi.single k 1)) +
          (((m : ℝ) * h * (evalRidgeList neurons (F x) - evalRidgeList neurons x)) •
            Pi.single k 1) := by
        ext j
        push_cast
        by_cases hjk : j = k <;> simp [hjk]; ring
      have h1 := ih_eul (F x)
      have h2 := hF_eul x
      have hlip : |evalRidgeList neurons (F x) - evalRidgeList neurons x| ≤
          ridgeCoordLip neurons k * ‖F x - x‖ :=
        abs_evalRidgeList_sub_le_of_update neurons k (fun j hjk ↦ hF_ne x j hjk)
      have h3 : ‖((m : ℝ) * h * (evalRidgeList neurons (F x) - evalRidgeList neurons x)) •
            Pi.single k (1 : ℝ)‖ ≤ (m : ℝ) * C := by
        have hrc := ridgeCoordLip_nonneg neurons k
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg m),
          abs_of_nonneg hh]
        calc (m : ℝ) * h * |evalRidgeList neurons (F x) - evalRidgeList neurons x| *
              ‖(Pi.single k (1 : ℝ) : Fin n → ℝ)‖
            ≤ (m : ℝ) * h * (ridgeCoordLip neurons k * ‖F x - x‖) * 1 := by
              refine mul_le_mul ?_ hpi (norm_nonneg _) (by positivity)
              exact mul_le_mul_of_nonneg_left hlip (by positivity)
          _ ≤ (m : ℝ) * h * (ridgeCoordLip neurons k *
                (h * (Real.pi / 2) * ridgeWeightSum neurons)) * 1 := by
              refine mul_le_mul_of_nonneg_right ?_ zero_le_one
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hF_fwd x) hrc)
                (by positivity)
          _ = (m : ℝ) * C := by simp only [C]; ring
      calc ‖Sm (F x) - (x + (((m + 1 : ℕ) : ℝ) * h * evalRidgeList neurons x) •
              Pi.single k 1)‖
          ≤ ‖Sm (F x) - (F x + ((m : ℝ) * h * evalRidgeList neurons (F x)) • Pi.single k 1)‖ +
              ‖F x - (x + (h * evalRidgeList neurons x) • Pi.single k 1)‖ +
              ‖((m : ℝ) * h * (evalRidgeList neurons (F x) - evalRidgeList neurons x)) •
                Pi.single k (1 : ℝ)‖ := by
            rw [hsplit]
            exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
        _ ≤ (m : ℝ) ^ 2 * C + C + (m : ℝ) * C := add_le_add (add_le_add h1 h2) h3
        _ ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * C := by
            have hpoly : ((m : ℝ) ^ 2 + 1 + (m : ℝ)) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
              push_cast
              have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
              nlinarith
            have heq : (m : ℝ) ^ 2 * C + C + (m : ℝ) * C = ((m : ℝ) ^ 2 + 1 + (m : ℝ)) * C := by
              ring
            rw [heq]
            exact mul_le_mul_of_nonneg_right hpoly hC_nn

private lemma coordNetSplitHomeo_eq_replicate {n : ℕ}
    (neurons : List (ℝ × (Fin n → ℝ) × ℝ)) (k : Fin n)
    (hk : ∀ t ∈ neurons, t.2.1 k ≠ 0) (Δt : ℝ) (hΔt : 0 ≤ Δt) :
    let P := splitSubstepCount neurons k Δt
    let h := Δt / (P : ℝ)
    (0 : ℝ) < P ∧ 0 ≤ h ∧ (P : ℝ) * h = Δt ∧
      coordNetSplitHomeo neurons k hk Δt hΔt =
        composeHomeomorphList (List.replicate P (composeHomeomorphList
          (singlePassHomeoList neurons k hk h
            (div_nonneg hΔt (Nat.cast_pos.mpr (Nat.succ_pos _)).le)
            (splitStep_cond neurons k Δt hΔt)))) := by
  have hP_pos : (0 : ℝ) < splitSubstepCount neurons k Δt :=
    Nat.cast_pos.mpr (Nat.succ_pos _)
  refine ⟨hP_pos, div_nonneg hΔt hP_pos.le, mul_div_cancel₀ Δt hP_pos.ne', ?_⟩
  dsimp only [coordNetSplitHomeo, coordNetSplitList]
  exact replicate_composeHomeomorphList _ _

/-- Global forward shift bound for `coordNetSplitHomeo`. -/
theorem norm_coordNetSplitHomeo_sub_le {n : ℕ}
    (neurons : List (ℝ × (Fin n → ℝ) × ℝ)) (k : Fin n)
    (hk : ∀ t ∈ neurons, t.2.1 k ≠ 0) (Δt : ℝ) (hΔt : 0 ≤ Δt) (x : Fin n → ℝ) :
    ‖coordNetSplitHomeo neurons k hk Δt hΔt x - x‖ ≤
      Δt * (Real.pi / 2) * (neurons.map fun t ↦ |t.1|).sum := by
  obtain ⟨_, hh, hPh, heq⟩ := coordNetSplitHomeo_eq_replicate neurons k hk Δt hΔt
  rw [heq]
  have hb := (iterate_singlePass_bounds neurons k hk _ hh
    (splitStep_cond neurons k Δt hΔt) (splitSubstepCount neurons k Δt)).2.1 x
  calc _ ≤ (splitSubstepCount neurons k Δt : ℝ) *
          ((Δt / (splitSubstepCount neurons k Δt : ℝ)) * (Real.pi / 2) *
            ridgeWeightSum neurons) := hb
    _ = ((splitSubstepCount neurons k Δt : ℝ) *
          (Δt / (splitSubstepCount neurons k Δt : ℝ))) * (Real.pi / 2) *
            ridgeWeightSum neurons := by ring
    _ = Δt * (Real.pi / 2) * (neurons.map fun t ↦ |t.1|).sum := by rw [hPh]; rfl

/-- Global inverse shift bound for `coordNetSplitHomeo`. -/
theorem norm_coordNetSplitHomeo_symm_sub_le {n : ℕ}
    (neurons : List (ℝ × (Fin n → ℝ) × ℝ)) (k : Fin n)
    (hk : ∀ t ∈ neurons, t.2.1 k ≠ 0) (Δt : ℝ) (hΔt : 0 ≤ Δt) (y : Fin n → ℝ) :
    ‖(coordNetSplitHomeo neurons k hk Δt hΔt).symm y - y‖ ≤
      Δt * (Real.pi / 2) * (neurons.map fun t ↦ |t.1|).sum := by
  obtain ⟨_, hh, hPh, heq⟩ := coordNetSplitHomeo_eq_replicate neurons k hk Δt hΔt
  rw [heq]
  have hb := (iterate_singlePass_bounds neurons k hk _ hh
    (splitStep_cond neurons k Δt hΔt) (splitSubstepCount neurons k Δt)).2.2.1 y
  calc _ ≤ (splitSubstepCount neurons k Δt : ℝ) *
          ((Δt / (splitSubstepCount neurons k Δt : ℝ)) * (Real.pi / 2) *
            ridgeWeightSum neurons) := hb
    _ = ((splitSubstepCount neurons k Δt : ℝ) *
          (Δt / (splitSubstepCount neurons k Δt : ℝ))) * (Real.pi / 2) *
            ridgeWeightSum neurons := by ring
    _ = Δt * (Real.pi / 2) * (neurons.map fun t ↦ |t.1|).sum := by rw [hPh]; rfl

/-- Global $O(\Delta t^2)$ forward Euler approximation bound for `coordNetSplitHomeo`. -/
theorem norm_coordNetSplitHomeo_sub_euler_le {n : ℕ}
    (neurons : List (ℝ × (Fin n → ℝ) × ℝ)) (k : Fin n)
    (hk : ∀ t ∈ neurons, t.2.1 k ≠ 0) (Δt : ℝ) (hΔt : 0 ≤ Δt) (x : Fin n → ℝ) :
    ‖coordNetSplitHomeo neurons k hk Δt hΔt x -
        (x + (Δt * evalRidgeList neurons x) • Pi.single k 1)‖ ≤
      Δt ^ 2 * (Real.pi / 2) * (neurons.map fun t ↦ |t.1|).sum *
        (neurons.map fun t ↦ |t.1 * t.2.1 k|).sum := by
  obtain ⟨_, hh, hPh, heq⟩ := coordNetSplitHomeo_eq_replicate neurons k hk Δt hΔt
  rw [heq]
  have hb := (iterate_singlePass_bounds neurons k hk _ hh
    (splitStep_cond neurons k Δt hΔt) (splitSubstepCount neurons k Δt)).2.2.2 x
  rw [hPh] at hb
  calc _ ≤ (splitSubstepCount neurons k Δt : ℝ) ^ 2 *
          ((Δt / (splitSubstepCount neurons k Δt : ℝ)) ^ 2 * (Real.pi / 2) *
            ridgeWeightSum neurons * ridgeCoordLip neurons k) := hb
    _ = ((splitSubstepCount neurons k Δt : ℝ) *
          (Δt / (splitSubstepCount neurons k Δt : ℝ))) ^ 2 * (Real.pi / 2) *
            ridgeWeightSum neurons * ridgeCoordLip neurons k := by ring
    _ = Δt ^ 2 * (Real.pi / 2) * (neurons.map fun t ↦ |t.1|).sum *
          (neurons.map fun t ↦ |t.1 * t.2.1 k|).sum := by rw [hPh]; rfl

end PaperLib.Analysis
