/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Wave.FourierWavePropagators
public import PaperLib.Analysis.Wave.LinearForwardMap

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Higher-Regularity Free-Wave Duhamel Solution Operator

This module packages the whole-space free-wave Duhamel solution operator `freeWaveDuhamel s T` on
`TauCeti.SpacetimeSobolev ⊤ s T` using the Fourier `Wkp` cosine/sine propagators
`HyperbolicWave.waveCosWkp` and `HyperbolicWave.waveSinWkp`:

1. **Duhamel Slice Recursion & Continuity (`duhamelSlice`, `freeWaveDuhamel`)**:
   defines `w(t) = ∫₀ᵗ waveSinWkp s (t - τ) (G(τ)) dτ` at order `0`,
   `∂_t w(t) = ∫₀ᵗ lowerOrderIter (waveCosWkp s (t - τ) (G(τ))) dτ` at order `1`, and closes all
   higher time-derivative slices `k + 2 ≤ s` recursively via `∂_t^{k+2} w = ∂_t^k G + Δ ∂_t^k w`
   using `HyperbolicWave.wkpLaplacianGeneral` and moving-boundary Leibniz differentiation.
2. **Whole-Space Free-Wave Well-Posedness & Slice Integral Bounds**:
   proves `IsLinearWaveSolution 0 hs G (freeWaveDuhamel s T G)` (`2 ≤ s`), operator norm bound
   `‖freeWaveDuhamel s T‖ ≤ freeWaveDuhamelBound s T`, Volterra slice-wise integral bounds for
   Picard contraction on variable-coefficient problems, and non-vacuity for every `0 < T`.

## Main declarations

* `HyperbolicWave.freeWaveDuhamelBound`
* `HyperbolicWave.freeWaveDuhamelBound_def`
* `HyperbolicWave.freeWaveDuhamel`
* `HyperbolicWave.freeWaveDuhamel_slice_zero`
* `HyperbolicWave.freeWaveDuhamel_slice_one`
* `HyperbolicWave.freeWaveDuhamel_slice_add_two`
* `HyperbolicWave.freeWaveDuhamel_evalTime`
* `HyperbolicWave.freeWaveDuhamel_evalTime_zero`
* `HyperbolicWave.freeWaveDuhamel_dt1`
* `HyperbolicWave.freeWaveDuhamel_dt1_zero`
* `HyperbolicWave.freeWaveDuhamel_dt2`
* `HyperbolicWave.isLinearWaveSolution_freeWaveDuhamel`
* `HyperbolicWave.norm_freeWaveDuhamel_le`
* `HyperbolicWave.norm_slice_freeWaveDuhamel_zero_le`
* `HyperbolicWave.norm_slice_freeWaveDuhamel_one_le`
* `HyperbolicWave.norm_slice_freeWaveDuhamel_add_two_le`
* `HyperbolicWave.exists_nonzero_freeWaveDuhamel`

## Source correspondence

* L. C. Evans, *Partial Differential Equations*, 2nd ed. (AMS, 2010), §2.4 & §7.2.
* J. Rauch, *Hyperbolic Partial Differential Equations and Geometric Optics* (AMS, 2012), Ch. 4.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal

namespace HyperbolicWave

local instance instFactOneLeTwoFreeWaveFourier : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

local notation "E3" => EuclideanSpace ℝ (Fin 3)

section WkpDuhamel

private def clampTimeW (T t : ℝ) : ℝ :=
  min (max 0 T) (max 0 t)

private lemma clampTimeW_of_mem {T t : ℝ} (ht : t ∈ Set.Icc 0 (max 0 T)) :
    clampTimeW T t = t := by
  simp only [clampTimeW, max_eq_right ht.1, min_eq_right ht.2]

private lemma clampTimeW_of_lt_zero {T t : ℝ} (ht : t < 0) :
    clampTimeW T t = 0 := by
  simp only [clampTimeW, max_eq_left ht.le, min_eq_right (le_max_left 0 T)]

private lemma clampTimeW_of_gt_top {T t : ℝ} (ht : max 0 T < t) :
    clampTimeW T t = max 0 T := by
  have ht0 : 0 ≤ t := (le_max_left 0 T).trans ht.le
  simp only [clampTimeW, max_eq_right ht0, min_eq_left ht.le]

private def duhamelSlice (s : ℕ) (T : ℝ) (G : TauCeti.SpacetimeSobolev ⊤ s T) :
    ∀ (k : ℕ), k ≤ s → ℝ → TauCeti.Wkp (volume : Measure E3) ⊤ 2 (s - k)
  | 0, _, t =>
      ∫ τ in (0 : ℝ)..(clampTimeW T t),
        waveSinWkp s (clampTimeW T t - τ) (G.slice 0 (Nat.zero_le s) τ)
  | 1, _, t =>
      ∫ τ in (0 : ℝ)..(clampTimeW T t),
        TauCeti.Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_succ 0) s)
          (waveCosWkp s (clampTimeW T t - τ) (G.slice 0 (Nat.zero_le s) τ))
  | k + 2, _, t =>
      TauCeti.Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_add_right k 2) s)
        (G.slice k (by omega) t) +
      wkpLaplacianGeneral (E := E3) (by omega : s - (k + 2) + 2 ≤ s - k)
        (duhamelSlice s T G k (by omega) t)

private lemma continuousOn_duhamelSlice (s : ℕ) (T : ℝ) (G : TauCeti.SpacetimeSobolev ⊤ s T) :
    ∀ (k : ℕ) (hk : k ≤ s),
      ContinuousOn (duhamelSlice s T G k hk) (Set.Icc 0 (max 0 T))
  | 0, _ => by
    have hF : ContinuousOn (Function.uncurry fun τ t : ℝ ↦
        waveSinWkp s (t - τ) (G.slice 0 (Nat.zero_le s) τ))
        (Set.Icc 0 (max 0 T) ×ˢ Set.Icc 0 (max 0 T)) :=
      ((continuous_waveSinWkp s).comp
        ((continuous_snd.sub continuous_fst).prodMk
          ((G.continuous_slice 0 (Nat.zero_le s)).comp continuous_fst))).continuousOn
    have hcont := intervalIntegral.continuousOn_integral_upper_of_continuousOn hF
      (⟨le_rfl, le_max_left 0 T⟩ : (0 : ℝ) ∈ Set.Icc 0 (max 0 T)) continuousOn_id
      (mapsTo_id _)
    exact hcont.congr fun t ht ↦ by
      simp only [duhamelSlice, clampTimeW_of_mem ht, id_eq]
  | 1, _ => by
    have hsub : s - 1 ≤ s := Nat.sub_le_sub_left (Nat.le_succ 0) s
    let L := TauCeti.Wkp.lowerOrderIterL (mu := (volume : Measure E3)) (Omega := ⊤)
      (p := 2) (s - 1) hsub
    have hF : ContinuousOn (Function.uncurry fun τ t : ℝ ↦
        L (waveCosWkp s (t - τ) (G.slice 0 (Nat.zero_le s) τ)))
        (Set.Icc 0 (max 0 T) ×ˢ Set.Icc 0 (max 0 T)) :=
      (L.continuous.comp ((continuous_waveCosWkp s).comp
        ((continuous_snd.sub continuous_fst).prodMk
          ((G.continuous_slice 0 (Nat.zero_le s)).comp continuous_fst)))).continuousOn
    have hcont := intervalIntegral.continuousOn_integral_upper_of_continuousOn hF
      (⟨le_rfl, le_max_left 0 T⟩ : (0 : ℝ) ∈ Set.Icc 0 (max 0 T)) continuousOn_id
      (mapsTo_id _)
    exact hcont.congr fun t ht ↦ by
      simp only [duhamelSlice, clampTimeW_of_mem ht, L,
        TauCeti.Wkp.lowerOrderIterL_apply, id_eq]
  | k + 2, _ => by
    have hsub := Nat.sub_le_sub_left (Nat.le_add_right k 2) s
    let L := TauCeti.Wkp.lowerOrderIterL (mu := (volume : Measure E3)) (Omega := ⊤)
      (p := 2) (s - (k + 2)) hsub
    have hg : ContinuousOn (fun t ↦ TauCeti.Wkp.lowerOrderIter hsub (G.slice k (by omega) t))
        (Set.Icc 0 (max 0 T)) := by
      have hc := L.continuous.comp_continuousOn (G.continuousOn_slice k (by omega))
      exact hc.congr fun t _ ↦ by
        simp only [Function.comp_apply, L, TauCeti.Wkp.lowerOrderIterL_apply]
    have hw : ContinuousOn (fun t ↦ wkpLaplacianGeneral (E := E3)
        (by omega : s - (k + 2) + 2 ≤ s - k) (duhamelSlice s T G k (by omega) t))
        (Set.Icc 0 (max 0 T)) :=
      (wkpLaplacianGeneral (E := E3) _).continuous.comp_continuousOn
        (continuousOn_duhamelSlice s T G k (by omega))
    exact hg.add hw

private lemma duhamelSlice_of_lt_zero (s : ℕ) (T : ℝ) (G : TauCeti.SpacetimeSobolev ⊤ s T) :
    ∀ (k : ℕ) (hk : k ≤ s) (t : ℝ), t < 0 →
      duhamelSlice s T G k hk t = duhamelSlice s T G k hk 0
  | 0, _, t, ht => by
    simp only [duhamelSlice, clampTimeW_of_lt_zero ht,
      clampTimeW_of_mem ⟨le_rfl, le_max_left 0 T⟩]
  | 1, _, t, ht => by
    simp only [duhamelSlice, clampTimeW_of_lt_zero ht,
      clampTimeW_of_mem ⟨le_rfl, le_max_left 0 T⟩]
  | k + 2, _, t, ht => by
    simp only [duhamelSlice, G.slice_of_lt_zero k (by omega) t ht,
      duhamelSlice_of_lt_zero s T G k (by omega) t ht]

private lemma duhamelSlice_of_gt_top (s : ℕ) (T : ℝ) (G : TauCeti.SpacetimeSobolev ⊤ s T) :
    ∀ (k : ℕ) (hk : k ≤ s) (t : ℝ), max 0 T < t →
      duhamelSlice s T G k hk t = duhamelSlice s T G k hk (max 0 T)
  | 0, _, t, ht => by
    simp only [duhamelSlice, clampTimeW_of_gt_top ht,
      clampTimeW_of_mem ⟨le_max_left 0 T, le_rfl⟩]
  | 1, _, t, ht => by
    simp only [duhamelSlice, clampTimeW_of_gt_top ht,
      clampTimeW_of_mem ⟨le_max_left 0 T, le_rfl⟩]
  | k + 2, _, t, ht => by
    simp only [duhamelSlice, G.slice_of_gt_top k (by omega) t ht,
      duhamelSlice_of_gt_top s T G k (by omega) t ht]

private lemma hasDerivWithinAt_duhamelSlice (s : ℕ) (T : ℝ) (G : TauCeti.SpacetimeSobolev ⊤ s T) :
    ∀ (k : ℕ) (hk : k + 1 ≤ s), ∀ t ∈ Set.Icc (0 : ℝ) (max 0 T),
      HasDerivWithinAt
        (fun τ ↦ TauCeti.Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_succ k) s)
          (duhamelSlice s T G k (Nat.le_of_succ_le hk) τ))
        (duhamelSlice s T G (k + 1) hk t) (Set.Icc 0 (max 0 T)) t
  | 0, hk, t, ht => by
    let hsub : s - 1 ≤ s := Nat.sub_le_sub_left (Nat.le_succ 0) s
    let L := TauCeti.Wkp.lowerOrderIterL (mu := (volume : Measure E3)) (Omega := ⊤)
      (p := 2) (s - 1) hsub
    let F : ℝ → ℝ → TauCeti.Wkp (volume : Measure E3) ⊤ 2 (s - 1) := fun τ σ ↦
      L (waveSinWkp s (σ - τ) (G.slice 0 (Nat.zero_le s) τ))
    let Ft : ℝ → ℝ → TauCeti.Wkp (volume : Measure E3) ⊤ 2 (s - 1) := fun τ σ ↦
      L (waveCosWkp s (σ - τ) (G.slice 0 (Nat.zero_le s) τ))
    have hF_cont : ContinuousOn (Function.uncurry F)
        (Set.Icc 0 (max 0 T) ×ˢ Set.Icc 0 (max 0 T)) :=
      (L.continuous.comp ((continuous_waveSinWkp s).comp
        ((continuous_snd.sub continuous_fst).prodMk
          ((G.continuous_slice 0 (Nat.zero_le s)).comp continuous_fst)))).continuousOn
    have hFt_cont : ContinuousOn (Function.uncurry Ft)
        (Set.Icc 0 (max 0 T) ×ˢ Set.Icc 0 (max 0 T)) :=
      (L.continuous.comp ((continuous_waveCosWkp s).comp
        ((continuous_snd.sub continuous_fst).prodMk
          ((G.continuous_slice 0 (Nat.zero_le s)).comp continuous_fst)))).continuousOn
    have hder_F : ∀ τ ∈ Set.Icc (0 : ℝ) (max 0 T), ∀ σ ∈ Set.Icc (0 : ℝ) (max 0 T),
        HasDerivWithinAt (fun u ↦ F τ u) (Ft τ σ) (Set.Icc 0 (max 0 T)) σ := by
      intro τ _ σ _
      have hd1 := L.hasFDerivAt.comp_hasDerivAt σ
        ((hasDerivAt_waveSinWkp s (G.slice 0 (Nat.zero_le s) τ) (σ - τ)).comp_sub_const σ τ)
      simpa only [F, Ft, Function.comp_def] using hd1.hasDerivWithinAt
    have hleib := intervalIntegral.hasDerivWithinAt_integral_upper_smul_of_continuousOn
      (s := fun x : ℝ ↦ x) (s' := (1 : ℝ))
      hF_cont hFt_cont hder_F ⟨le_rfl, le_max_left 0 T⟩ ht
      eventually_mem_nhdsWithin (hasDerivWithinAt_id t _)
    have hF_self : (1 : ℝ) • F t t = 0 := by
      dsimp only [F]
      rw [sub_self, waveSinWkp_zero, map_zero, smul_zero]
    rw [hF_self, zero_add] at hleib
    have hfun : Set.EqOn
        (fun τ ↦ TauCeti.Wkp.lowerOrderIter hsub (duhamelSlice s T G 0 (Nat.zero_le s) τ))
        (fun τ ↦ ∫ σ in (0 : ℝ)..τ, F σ τ) (Set.Icc 0 (max 0 T)) := by
      intro τ hτ
      dsimp only [duhamelSlice, F]
      rw [clampTimeW_of_mem hτ, ← TauCeti.Wkp.lowerOrderIterL_apply]
      have hint : IntervalIntegrable (fun σ ↦ waveSinWkp s (τ - σ) (G.slice 0 (Nat.zero_le s) σ))
          volume 0 τ :=
        (((continuous_waveSinWkp s).comp ((continuous_const.sub continuous_id).prodMk
          (G.continuous_slice 0 (Nat.zero_le s)))).continuousOn.intervalIntegrable)
      exact (L.intervalIntegral_comp_comm hint).symm
    have hval_t : (∫ σ in (0 : ℝ)..t, Ft σ t) = duhamelSlice s T G 1 hk t := by
      dsimp only [duhamelSlice, Ft]
      rw [clampTimeW_of_mem ht]
      refine intervalIntegral.integral_congr fun σ _ ↦ ?_
      simp only [L, TauCeti.Wkp.lowerOrderIterL_apply]
    rw [hval_t] at hleib
    exact hleib.congr hfun (hfun ht)
  | 1, hk, t, ht => by
    let hsub12 : s - 2 ≤ s - 1 := Nat.sub_le_sub_left (Nat.le_succ 1) s
    let hsub02 : s - 2 ≤ s := Nat.sub_le_sub_left (Nat.le_add_right 0 2) s
    let L12 := TauCeti.Wkp.lowerOrderIterL (mu := (volume : Measure E3)) (Omega := ⊤)
      (p := 2) (s - 2) hsub12
    let L02 := TauCeti.Wkp.lowerOrderIterL (mu := (volume : Measure E3)) (Omega := ⊤)
      (p := 2) (s - 2) hsub02
    let hlap : s - 2 + 2 ≤ s := by omega
    let W := wkpLaplacianGeneral (E := E3) hlap
    let F : ℝ → ℝ → TauCeti.Wkp (volume : Measure E3) ⊤ 2 (s - 2) := fun σ τ ↦
      L02 (waveCosWkp s (τ - σ) (G.slice 0 (Nat.zero_le s) σ))
    let Ft : ℝ → ℝ → TauCeti.Wkp (volume : Measure E3) ⊤ 2 (s - 2) := fun σ τ ↦
      W (waveSinWkp s (τ - σ) (G.slice 0 (Nat.zero_le s) σ))
    have hF_cont : ContinuousOn (Function.uncurry F)
        (Set.Icc 0 (max 0 T) ×ˢ Set.Icc 0 (max 0 T)) :=
      (L02.continuous.comp ((continuous_waveCosWkp s).comp
        ((continuous_snd.sub continuous_fst).prodMk
          ((G.continuous_slice 0 (Nat.zero_le s)).comp continuous_fst)))).continuousOn
    have hFt_cont : ContinuousOn (Function.uncurry Ft)
        (Set.Icc 0 (max 0 T) ×ˢ Set.Icc 0 (max 0 T)) :=
      (W.continuous.comp ((continuous_waveSinWkp s).comp
        ((continuous_snd.sub continuous_fst).prodMk
          ((G.continuous_slice 0 (Nat.zero_le s)).comp continuous_fst)))).continuousOn
    have hder_F : ∀ σ ∈ Set.Icc (0 : ℝ) (max 0 T), ∀ τ ∈ Set.Icc (0 : ℝ) (max 0 T),
        HasDerivWithinAt (fun u ↦ F σ u) (Ft σ τ) (Set.Icc 0 (max 0 T)) τ := by
      intro σ _ τ _
      have hd := (hasDerivAt_lowerOrderIter_waveCosWkp hlap
        (G.slice 0 (Nat.zero_le s) σ) (τ - σ)).comp_sub_const τ σ
      have heq : (fun u ↦ TauCeti.Wkp.lowerOrderIter (by omega : s - 2 ≤ s)
          (waveCosWkp s (u - σ) (G.slice 0 (Nat.zero_le s) σ))) = F σ := by
        funext u
        simp only [F, L02, TauCeti.Wkp.lowerOrderIterL_apply]
      rw [heq] at hd
      simpa only [Ft, W] using hd.hasDerivWithinAt
    have hleib := intervalIntegral.hasDerivWithinAt_integral_upper_smul_of_continuousOn
      (s := fun x : ℝ ↦ x) (s' := (1 : ℝ))
      hF_cont hFt_cont hder_F ⟨le_rfl, le_max_left 0 T⟩ ht
      eventually_mem_nhdsWithin (hasDerivWithinAt_id t _)
    have hF_self : (1 : ℝ) • F t t =
        TauCeti.Wkp.lowerOrderIter hsub02 (G.slice 0 (Nat.zero_le s) t) := by
      dsimp only [F, L02]
      rw [one_smul, sub_self, waveCosWkp_zero, TauCeti.Wkp.lowerOrderIterL_apply]
    have hInt_eq : (∫ σ in (0 : ℝ)..t, Ft σ t) =
        W (duhamelSlice s T G 0 (Nat.zero_le s) t) := by
      dsimp only [Ft, duhamelSlice]
      rw [clampTimeW_of_mem ht]
      have hint : IntervalIntegrable
          (fun σ ↦ waveSinWkp s (t - σ) (G.slice 0 (Nat.zero_le s) σ)) volume 0 t :=
        (((continuous_waveSinWkp s).comp ((continuous_const.sub continuous_id).prodMk
          (G.continuous_slice 0 (Nat.zero_le s)))).continuousOn.intervalIntegrable)
      exact W.intervalIntegral_comp_comm hint
    rw [hF_self, hInt_eq] at hleib
    have hfun : Set.EqOn
        (fun τ ↦ TauCeti.Wkp.lowerOrderIter hsub12 (duhamelSlice s T G 1 (Nat.le_of_succ_le hk) τ))
        (fun τ ↦ ∫ σ in (0 : ℝ)..τ, F σ τ) (Set.Icc 0 (max 0 T)) := by
      intro τ hτ
      dsimp only [duhamelSlice]
      rw [clampTimeW_of_mem hτ, ← TauCeti.Wkp.lowerOrderIterL_apply]
      have hint : IntervalIntegrable
          (fun σ ↦ TauCeti.Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_succ 0) s)
            (waveCosWkp s (τ - σ) (G.slice 0 (Nat.zero_le s) σ))) volume 0 τ := by
        let L1 := TauCeti.Wkp.lowerOrderIterL (mu := (volume : Measure E3)) (Omega := ⊤)
          (p := 2) (s - 1) (Nat.sub_le_sub_left (Nat.le_succ 0) s)
        have hc : IntervalIntegrable
            (fun σ ↦ L1 (waveCosWkp s (τ - σ) (G.slice 0 (Nat.zero_le s) σ))) volume 0 τ :=
          ((L1.continuous.comp ((continuous_waveCosWkp s).comp
            ((continuous_const.sub continuous_id).prodMk
              (G.continuous_slice 0 (Nat.zero_le s))))).continuousOn.intervalIntegrable)
        refine hc.congr (fun σ _ ↦ ?_)
        simp only [L1, TauCeti.Wkp.lowerOrderIterL_apply]
      rw [← L12.intervalIntegral_comp_comm hint]
      refine intervalIntegral.integral_congr fun σ _ ↦ ?_
      dsimp only [F, L12, L02]
      rw [TauCeti.Wkp.lowerOrderIterL_apply, TauCeti.Wkp.lowerOrderIterL_apply,
        TauCeti.Wkp.lowerOrderIter_lowerOrderIter]
    have hval_t : TauCeti.Wkp.lowerOrderIter hsub02 (G.slice 0 (Nat.zero_le s) t) +
        W (duhamelSlice s T G 0 (Nat.zero_le s) t) = duhamelSlice s T G 2 hk t := rfl
    rw [hval_t] at hleib
    exact hleib.congr hfun (hfun ht)
  | k + 2, hk, t, ht => by
    let hk0 : k + 2 ≤ s := Nat.le_of_succ_le hk
    let hsub_g : s - (k + 3) ≤ s - (k + 1) := Nat.sub_le_sub_left (Nat.le_add_right (k + 1) 2) s
    let hsub_d : s - (k + 3) ≤ s - (k + 2) := Nat.sub_le_sub_left (Nat.le_succ (k + 2)) s
    let L_g := TauCeti.Wkp.lowerOrderIterL (mu := (volume : Measure E3)) (Omega := ⊤)
      (p := 2) (s - (k + 3)) hsub_g
    have hd_g := L_g.hasFDerivAt.comp_hasDerivWithinAt t
      (G.hasDerivWithinAt_slice k (by omega) t ht)
    have hfun_g : Set.EqOn
        (fun τ ↦ TauCeti.Wkp.lowerOrderIter hsub_d
          (TauCeti.Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_add_right k 2) s)
            (G.slice k (by omega) τ)))
        (L_g ∘ fun τ ↦ TauCeti.Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_succ k) s)
          (G.slice k (by omega) τ))
        (Set.Icc 0 (max 0 T)) := fun τ _ ↦ by
      dsimp only [Function.comp_apply, L_g]
      rw [TauCeti.Wkp.lowerOrderIterL_apply, TauCeti.Wkp.lowerOrderIter_lowerOrderIter,
        TauCeti.Wkp.lowerOrderIter_lowerOrderIter]
    have hd_g' := hd_g.congr hfun_g (hfun_g ht)
    dsimp only [L_g] at hd_g'
    rw [TauCeti.Wkp.lowerOrderIterL_apply] at hd_g'
    let hlap_hi : s - (k + 3) + 2 ≤ s - (k + 1) := by omega
    have hd_w := (wkpLaplacianGeneral (E := E3) hlap_hi).hasFDerivAt.comp_hasDerivWithinAt t
      (hasDerivWithinAt_duhamelSlice s T G k (by omega) t ht)
    have hfun_w : Set.EqOn
        (fun τ ↦ TauCeti.Wkp.lowerOrderIter hsub_d
          (wkpLaplacianGeneral (E := E3) (by omega : s - (k + 2) + 2 ≤ s - k)
            (duhamelSlice s T G k (by omega) τ)))
        (wkpLaplacianGeneral (E := E3) hlap_hi ∘
          fun τ ↦ TauCeti.Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_succ k) s)
            (duhamelSlice s T G k (by omega) τ))
        (Set.Icc 0 (max 0 T)) := fun τ _ ↦
      lowerOrderIter_wkpLaplacianGeneral (by omega : s - (k + 2) + 2 ≤ s - k)
        (Nat.sub_le_sub_left (Nat.le_succ k) s) hsub_d hlap_hi _
    have hd_w' := hd_w.congr (fun τ hτ ↦ hfun_w hτ) (hfun_w ht)
    have hsum := hd_g'.add hd_w'
    have hfun_sum : Set.EqOn
        (fun τ ↦ TauCeti.Wkp.lowerOrderIter hsub_d (duhamelSlice s T G (k + 2) hk0 τ))
        (fun τ ↦ TauCeti.Wkp.lowerOrderIter hsub_d
            (TauCeti.Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_add_right k 2) s)
              (G.slice k (by omega) τ)) +
          TauCeti.Wkp.lowerOrderIter hsub_d
            (wkpLaplacianGeneral (E := E3) (by omega : s - (k + 2) + 2 ≤ s - k)
              (duhamelSlice s T G k (by omega) τ)))
        (Set.Icc 0 (max 0 T)) := fun τ _ ↦ by
      dsimp only [duhamelSlice]
      rw [← TauCeti.Wkp.lowerOrderIterL_apply, map_add]
      simp_rw [TauCeti.Wkp.lowerOrderIterL_apply]
    exact hsum.congr hfun_sum (hfun_sum ht)

private lemma duhamelSlice_add (s : ℕ) (T : ℝ) (G₁ G₂ : TauCeti.SpacetimeSobolev ⊤ s T) :
    ∀ (k : ℕ) (hk : k ≤ s) (t : ℝ),
      duhamelSlice s T (G₁ + G₂) k hk t =
        duhamelSlice s T G₁ k hk t + duhamelSlice s T G₂ k hk t
  | 0, _, t => by
    dsimp only [duhamelSlice]
    have hc1 : IntervalIntegrable
        (fun τ ↦ waveSinWkp s (clampTimeW T t - τ) (G₁.slice 0 (Nat.zero_le s) τ))
        volume 0 (clampTimeW T t) :=
      (((continuous_waveSinWkp s).comp ((continuous_const.sub continuous_id).prodMk
        (G₁.continuous_slice 0 (Nat.zero_le s)))).continuousOn.intervalIntegrable)
    have hc2 : IntervalIntegrable
        (fun τ ↦ waveSinWkp s (clampTimeW T t - τ) (G₂.slice 0 (Nat.zero_le s) τ))
        volume 0 (clampTimeW T t) :=
      (((continuous_waveSinWkp s).comp ((continuous_const.sub continuous_id).prodMk
        (G₂.continuous_slice 0 (Nat.zero_le s)))).continuousOn.intervalIntegrable)
    rw [← intervalIntegral.integral_add hc1 hc2]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [TauCeti.SpacetimeSobolev.add_slice, map_add]
  | 1, _, t => by
    dsimp only [duhamelSlice]
    have hsub : s - 1 ≤ s := Nat.sub_le_sub_left (Nat.le_succ 0) s
    let L := TauCeti.Wkp.lowerOrderIterL (mu := (volume : Measure E3)) (Omega := ⊤)
      (p := 2) (s - 1) hsub
    have hc1 : IntervalIntegrable
        (fun τ ↦ TauCeti.Wkp.lowerOrderIter hsub
          (waveCosWkp s (clampTimeW T t - τ) (G₁.slice 0 (Nat.zero_le s) τ)))
        volume 0 (clampTimeW T t) :=
      ((L.continuous.comp ((continuous_waveCosWkp s).comp
        (((continuous_const (y := clampTimeW T t)).sub continuous_id).prodMk
          (G₁.continuous_slice 0 (Nat.zero_le s))))).continuousOn.intervalIntegrable).congr
        fun _ _ ↦ by
          dsimp only [Function.comp_apply, Pi.sub_apply, id_eq, L]
          rw [TauCeti.Wkp.lowerOrderIterL_apply]
    have hc2 : IntervalIntegrable
        (fun τ ↦ TauCeti.Wkp.lowerOrderIter hsub
          (waveCosWkp s (clampTimeW T t - τ) (G₂.slice 0 (Nat.zero_le s) τ)))
        volume 0 (clampTimeW T t) :=
      ((L.continuous.comp ((continuous_waveCosWkp s).comp
        (((continuous_const (y := clampTimeW T t)).sub continuous_id).prodMk
          (G₂.continuous_slice 0 (Nat.zero_le s))))).continuousOn.intervalIntegrable).congr
        fun _ _ ↦ by
          dsimp only [Function.comp_apply, Pi.sub_apply, id_eq, L]
          rw [TauCeti.Wkp.lowerOrderIterL_apply]
    rw [← intervalIntegral.integral_add hc1 hc2]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [TauCeti.SpacetimeSobolev.add_slice, map_add, ← TauCeti.Wkp.lowerOrderIterL_apply, map_add]
    simp_rw [TauCeti.Wkp.lowerOrderIterL_apply]
  | k + 2, _, t => by
    dsimp only [duhamelSlice]
    rw [TauCeti.SpacetimeSobolev.add_slice, ← TauCeti.Wkp.lowerOrderIterL_apply, map_add]
    simp only [TauCeti.Wkp.lowerOrderIterL_apply]
    rw [duhamelSlice_add s T G₁ G₂ k (by omega) t, map_add]
    abel_nf

private lemma duhamelSlice_smul (s : ℕ) (T : ℝ) (c : ℝ) (G : TauCeti.SpacetimeSobolev ⊤ s T) :
    ∀ (k : ℕ) (hk : k ≤ s) (t : ℝ),
      duhamelSlice s T (c • G) k hk t = c • duhamelSlice s T G k hk t
  | 0, _, t => by
    dsimp only [duhamelSlice]
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [TauCeti.SpacetimeSobolev.smul_slice, map_smul]
  | 1, _, t => by
    dsimp only [duhamelSlice]
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [TauCeti.SpacetimeSobolev.smul_slice, map_smul, ← TauCeti.Wkp.lowerOrderIterL_apply,
      map_smul, TauCeti.Wkp.lowerOrderIterL_apply]
  | k + 2, _, t => by
    dsimp only [duhamelSlice]
    rw [TauCeti.SpacetimeSobolev.smul_slice, ← TauCeti.Wkp.lowerOrderIterL_apply, map_smul,
      TauCeti.Wkp.lowerOrderIterL_apply, duhamelSlice_smul s T c G k (by omega) t, map_smul,
      smul_add]

private def freeWaveDuhamelFun (s : ℕ) (T : ℝ) (G : TauCeti.SpacetimeSobolev ⊤ s T) :
    TauCeti.SpacetimeSobolev ⊤ s T where
  slice := duhamelSlice s T G
  continuousOn_slice := continuousOn_duhamelSlice s T G
  slice_of_lt_zero := duhamelSlice_of_lt_zero s T G
  slice_of_gt_top := duhamelSlice_of_gt_top s T G
  hasDerivWithinAt_slice := hasDerivWithinAt_duhamelSlice s T G

private lemma norm_duhamelSlice_zero_integral_le (s : ℕ) (T : ℝ)
    (G : TauCeti.SpacetimeSobolev ⊤ s T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (max 0 T)) :
    ‖(freeWaveDuhamelFun s T G).slice 0 (Nat.zero_le s) t‖ ≤
      ‖(wkpToRealFracSobolevCLE (E := E3) s).symm.toContinuousLinearMap‖ *
        ‖(wkpToRealFracSobolevCLE (E := E3) s).toContinuousLinearMap‖ * (max 0 T) *
        ∫ τ in (0 : ℝ)..t, ‖G.slice 0 (Nat.zero_le s) τ‖ := by
  change ‖duhamelSlice s T G 0 (Nat.zero_le s) t‖ ≤ _
  dsimp only [duhamelSlice]
  rw [clampTimeW_of_mem ht]
  have hnorm_le := intervalIntegral.norm_integral_le_integral_norm
    (μ := volume) (a := (0 : ℝ)) (b := t)
    (f := fun τ ↦ waveSinWkp s (t - τ) (G.slice 0 (Nat.zero_le s) τ)) ht.1
  have hi1 : IntervalIntegrable
      (fun τ ↦ ‖waveSinWkp s (t - τ) (G.slice 0 (Nat.zero_le s) τ)‖) volume 0 t :=
    (((continuous_waveSinWkp s).comp ((continuous_const.sub continuous_id).prodMk
      (G.continuous_slice 0 (Nat.zero_le s)))).norm.continuousOn.intervalIntegrable)
  have hi2 : IntervalIntegrable (fun τ ↦
      ‖(wkpToRealFracSobolevCLE (E := E3) s).symm.toContinuousLinearMap‖ *
        ‖(wkpToRealFracSobolevCLE (E := E3) s).toContinuousLinearMap‖ * (max 0 T) *
        ‖G.slice 0 (Nat.zero_le s) τ‖) volume 0 t :=
    ((G.continuous_slice 0 (Nat.zero_le s)).norm.const_mul _).continuousOn.intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on ht.1 hi1 hi2 fun τ hτ ↦ by
    have habs : |t - τ| ≤ max 0 T := by
      rw [abs_of_nonneg (sub_nonneg.mpr hτ.2)]
      linarith [hτ.1, ht.2]
    calc ‖waveSinWkp s (t - τ) (G.slice 0 (Nat.zero_le s) τ)‖
        ≤ ‖waveSinWkp s (t - τ)‖ * ‖G.slice 0 (Nat.zero_le s) τ‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖(wkpToRealFracSobolevCLE (E := E3) s).symm.toContinuousLinearMap‖ *
            ‖(wkpToRealFracSobolevCLE (E := E3) s).toContinuousLinearMap‖ * |t - τ|) *
            ‖G.slice 0 (Nat.zero_le s) τ‖ :=
          mul_le_mul_of_nonneg_right (norm_waveSinWkp_le s (t - τ)) (norm_nonneg _)
      _ ≤ ‖(wkpToRealFracSobolevCLE (E := E3) s).symm.toContinuousLinearMap‖ *
            ‖(wkpToRealFracSobolevCLE (E := E3) s).toContinuousLinearMap‖ * (max 0 T) *
            ‖G.slice 0 (Nat.zero_le s) τ‖ := by
          gcongr
  rw [intervalIntegral.integral_const_mul] at hmono
  exact hnorm_le.trans hmono

private lemma norm_duhamelSlice_one_integral_le (s : ℕ) (T : ℝ)
    (G : TauCeti.SpacetimeSobolev ⊤ s T) (hk : 1 ≤ s) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) (max 0 T)) :
    ‖(freeWaveDuhamelFun s T G).slice 1 hk t‖ ≤
      ‖(wkpToRealFracSobolevCLE (E := E3) s).symm.toContinuousLinearMap‖ *
        ‖(wkpToRealFracSobolevCLE (E := E3) s).toContinuousLinearMap‖ *
        ∫ τ in (0 : ℝ)..t, ‖G.slice 0 (Nat.zero_le s) τ‖ := by
  change ‖duhamelSlice s T G 1 hk t‖ ≤ _
  dsimp only [duhamelSlice]
  rw [clampTimeW_of_mem ht]
  have hsub : s - 1 ≤ s := Nat.sub_le_sub_left (Nat.le_succ 0) s
  let L := TauCeti.Wkp.lowerOrderIterL (mu := (volume : Measure E3)) (Omega := ⊤)
    (p := 2) (s - 1) hsub
  have hnorm_le := intervalIntegral.norm_integral_le_integral_norm
    (μ := volume) (a := (0 : ℝ)) (b := t)
    (f := fun τ ↦ TauCeti.Wkp.lowerOrderIter hsub
      (waveCosWkp s (t - τ) (G.slice 0 (Nat.zero_le s) τ))) ht.1
  have hi1 : IntervalIntegrable (fun τ ↦ ‖TauCeti.Wkp.lowerOrderIter hsub
      (waveCosWkp s (t - τ) (G.slice 0 (Nat.zero_le s) τ))‖) volume 0 t :=
    (((L.continuous.comp ((continuous_waveCosWkp s).comp
      (((continuous_const (y := t)).sub continuous_id).prodMk
        (G.continuous_slice 0 (Nat.zero_le s))))).norm.continuousOn.intervalIntegrable).congr
      fun _ _ ↦ by
        dsimp only [Function.comp_apply, Pi.sub_apply, id_eq, L]
        rw [TauCeti.Wkp.lowerOrderIterL_apply])
  have hi2 : IntervalIntegrable (fun τ ↦
      ‖(wkpToRealFracSobolevCLE (E := E3) s).symm.toContinuousLinearMap‖ *
        ‖(wkpToRealFracSobolevCLE (E := E3) s).toContinuousLinearMap‖ *
        ‖G.slice 0 (Nat.zero_le s) τ‖) volume 0 t :=
    ((G.continuous_slice 0 (Nat.zero_le s)).norm.const_mul _).continuousOn.intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on ht.1 hi1 hi2 fun τ _ ↦ by
    calc ‖TauCeti.Wkp.lowerOrderIter hsub (waveCosWkp s (t - τ) (G.slice 0 (Nat.zero_le s) τ))‖
        ≤ ‖waveCosWkp s (t - τ) (G.slice 0 (Nat.zero_le s) τ)‖ :=
          TauCeti.Wkp.norm_lowerOrderIter_le hsub _
      _ ≤ ‖waveCosWkp s (t - τ)‖ * ‖G.slice 0 (Nat.zero_le s) τ‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖(wkpToRealFracSobolevCLE (E := E3) s).symm.toContinuousLinearMap‖ *
            ‖(wkpToRealFracSobolevCLE (E := E3) s).toContinuousLinearMap‖ *
            ‖G.slice 0 (Nat.zero_le s) τ‖ :=
          mul_le_mul_of_nonneg_right (norm_waveCosWkp_le s (t - τ)) (norm_nonneg _)
  rw [intervalIntegral.integral_const_mul] at hmono
  exact hnorm_le.trans hmono

/-- Explicit upper bound for the operator norm `‖freeWaveDuhamel s T‖`. -/
def freeWaveDuhamelBound (s : ℕ) (T : ℝ) : ℝ :=
  let L_lap : ℝ := ∑ j : Fin (s + 1), ∑ i : Fin (s + 1),
    if h : j.1 + 2 ≤ i.1 then ‖wkpLaplacianGeneral (E := E3) h‖ else 0
  let C_cle : ℝ :=
    ‖(wkpToRealFracSobolevCLE (E := E3) s).symm.toContinuousLinearMap‖ *
      ‖(wkpToRealFracSobolevCLE (E := E3) s).toContinuousLinearMap‖
  ((s : ℝ) + 1) * (1 + C_cle * (max 0 T + 1) ^ 2) * (1 + L_lap) ^ s

/-- Definitional unfolding of `HyperbolicWave.freeWaveDuhamelBound`. -/
theorem freeWaveDuhamelBound_def (s : ℕ) (T : ℝ) :
    freeWaveDuhamelBound s T =
      ((s : ℝ) + 1) *
        (1 + (‖(wkpToRealFracSobolevCLE (E := E3) s).symm.toContinuousLinearMap‖ *
            ‖(wkpToRealFracSobolevCLE (E := E3) s).toContinuousLinearMap‖) *
          (max 0 T + 1) ^ 2) *
        (1 + ∑ j : Fin (s + 1), ∑ i : Fin (s + 1),
          if h : j.1 + 2 ≤ i.1 then ‖wkpLaplacianGeneral (E := E3) h‖ else 0) ^ s := (rfl)

private lemma norm_duhamelSlice_le (s : ℕ) (T : ℝ) (G : TauCeti.SpacetimeSobolev ⊤ s T) :
    ∀ (k : ℕ) (hk : k ≤ s) (t : ℝ),
      ‖(freeWaveDuhamelFun s T G).slice k hk t‖ ≤
        (1 + ∑ j : Fin (s + 1), ∑ i : Fin (s + 1),
          if h : j.1 + 2 ≤ i.1 then ‖wkpLaplacianGeneral (E := E3) h‖ else 0) ^ k *
          (1 + ‖(wkpToRealFracSobolevCLE (E := E3) s).symm.toContinuousLinearMap‖ *
            ‖(wkpToRealFracSobolevCLE (E := E3) s).toContinuousLinearMap‖ *
            (max 0 T + 1) ^ 2) * ‖G‖ := by
  let L_lap : ℝ := ∑ j : Fin (s + 1), ∑ i : Fin (s + 1),
    if h : j.1 + 2 ≤ i.1 then ‖wkpLaplacianGeneral (E := E3) h‖ else 0
  let C_cle : ℝ :=
    ‖(wkpToRealFracSobolevCLE (E := E3) s).symm.toContinuousLinearMap‖ *
      ‖(wkpToRealFracSobolevCLE (E := E3) s).toContinuousLinearMap‖
  let B : ℝ := 1 + C_cle * (max 0 T + 1) ^ 2
  have hL_nn : 0 ≤ L_lap := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
    split_ifs <;> positivity
  have hB_ge : 1 ≤ B := le_add_of_nonneg_right (by dsimp [C_cle]; positivity)
  have h_on_icc : ∀ (k : ℕ) (hk : k ≤ s), ∀ t ∈ Set.Icc (0 : ℝ) (max 0 T),
      ‖(freeWaveDuhamelFun s T G).slice k hk t‖ ≤ (1 + L_lap) ^ k * B * ‖G‖ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk t ht
      rcases k with _ | _ | k
      · have hint := norm_duhamelSlice_zero_integral_le s T G ht
        have hi_le : ∫ τ in (0 : ℝ)..t, ‖G.slice 0 (Nat.zero_le s) τ‖ ≤ (max 0 T) * ‖G‖ := by
          have hbdd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
            (f := fun τ ↦ ‖G.slice 0 (Nat.zero_le s) τ‖) (C := ‖G‖) fun τ _ ↦ by
              rw [Real.norm_of_nonneg (norm_nonneg _)]
              exact G.norm_slice_le 0 (Nat.zero_le s) τ
          have hnn : 0 ≤ ∫ τ in (0 : ℝ)..t, ‖G.slice 0 (Nat.zero_le s) τ‖ :=
            intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _
          rw [Real.norm_of_nonneg hnn, sub_zero, abs_of_nonneg ht.1] at hbdd
          exact hbdd.trans
            ((mul_le_mul_of_nonneg_left ht.2 (norm_nonneg G)).trans_eq (mul_comm _ _))
        have hstep : C_cle * max 0 T * (max 0 T * ‖G‖) ≤ B * ‖G‖ := by
          have hsq : max 0 T * max 0 T ≤ (max 0 T + 1) ^ 2 := by
            nlinarith [le_max_left (0 : ℝ) T]
          have hCB : C_cle * (max 0 T * max 0 T) ≤ B := by
            calc C_cle * (max 0 T * max 0 T) ≤ C_cle * (max 0 T + 1) ^ 2 :=
                  mul_le_mul_of_nonneg_left hsq (by dsimp [C_cle]; positivity)
              _ ≤ 1 + C_cle * (max 0 T + 1) ^ 2 := by linarith
          calc C_cle * max 0 T * (max 0 T * ‖G‖)
              = (C_cle * (max 0 T * max 0 T)) * ‖G‖ := by ring
            _ ≤ B * ‖G‖ := mul_le_mul_of_nonneg_right hCB (norm_nonneg G)
        have hcomb := hint.trans (mul_le_mul_of_nonneg_left hi_le (by positivity))
        simpa only [pow_zero, one_mul] using hcomb.trans hstep
      · have hint := norm_duhamelSlice_one_integral_le s T G hk ht
        have hi_le : ∫ τ in (0 : ℝ)..t, ‖G.slice 0 (Nat.zero_le s) τ‖ ≤ (max 0 T) * ‖G‖ := by
          have hbdd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
            (f := fun τ ↦ ‖G.slice 0 (Nat.zero_le s) τ‖) (C := ‖G‖) fun τ _ ↦ by
              rw [Real.norm_of_nonneg (norm_nonneg _)]
              exact G.norm_slice_le 0 (Nat.zero_le s) τ
          have hnn : 0 ≤ ∫ τ in (0 : ℝ)..t, ‖G.slice 0 (Nat.zero_le s) τ‖ :=
            intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _
          rw [Real.norm_of_nonneg hnn, sub_zero, abs_of_nonneg ht.1] at hbdd
          exact hbdd.trans
            ((mul_le_mul_of_nonneg_left ht.2 (norm_nonneg G)).trans_eq (mul_comm _ _))
        have hstep : C_cle * (max 0 T * ‖G‖) ≤ (1 + L_lap) ^ 1 * B * ‖G‖ := by
          have hT_sq : max 0 T ≤ (max 0 T + 1) ^ 2 := by nlinarith [le_max_left (0 : ℝ) T]
          have hCB : C_cle * max 0 T ≤ B := by
            calc C_cle * max 0 T ≤ C_cle * (max 0 T + 1) ^ 2 :=
                  mul_le_mul_of_nonneg_left hT_sq (by dsimp [C_cle]; positivity)
              _ ≤ 1 + C_cle * (max 0 T + 1) ^ 2 := by linarith
          have hB_nn : 0 ≤ B := by positivity
          calc C_cle * (max 0 T * ‖G‖) = (C_cle * max 0 T) * ‖G‖ := by ring
            _ ≤ B * ‖G‖ := mul_le_mul_of_nonneg_right hCB (norm_nonneg G)
            _ = 1 * (B * ‖G‖) := (one_mul _).symm
            _ ≤ (1 + L_lap) * (B * ‖G‖) :=
                mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hB_nn (norm_nonneg G))
            _ = (1 + L_lap) ^ 1 * B * ‖G‖ := by rw [pow_one]; ring
        exact (hint.trans (mul_le_mul_of_nonneg_left hi_le (by positivity))).trans hstep
      · change ‖duhamelSlice s T G (k + 2) hk t‖ ≤ (1 + L_lap) ^ (k + 2) * B * ‖G‖
        dsimp only [duhamelSlice]
        have hG : ‖TauCeti.Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_add_right k 2) s)
            (G.slice k (by omega) t)‖ ≤ ‖G‖ :=
          (TauCeti.Wkp.norm_lowerOrderIter_le _ _).trans (G.norm_slice_le k (by omega) t)
        let hlap : s - (k + 2) + 2 ≤ s - k := by omega
        have hlap_le : ‖wkpLaplacianGeneral (E := E3) hlap‖ ≤ L_lap := by
          let j : Fin (s + 1) := ⟨s - (k + 2), by omega⟩
          let i : Fin (s + 1) := ⟨s - k, by omega⟩
          let f : Fin (s + 1) → ℝ := fun a ↦ ∑ b : Fin (s + 1),
            if h : a.1 + 2 ≤ b.1 then ‖wkpLaplacianGeneral (E := E3) h‖ else 0
          have hj_le : f j ≤ L_lap :=
            Finset.single_le_sum (f := f)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
              (Finset.mem_univ j)
          let g : Fin (s + 1) → ℝ := fun b ↦
            if h : j.1 + 2 ≤ b.1 then ‖wkpLaplacianGeneral (E := E3) h‖ else 0
          have hi_le : g i ≤ f j :=
            Finset.single_le_sum (f := g)
              (fun _ _ ↦ by dsimp [g]; split_ifs <;> positivity) (Finset.mem_univ i)
          have hif : g i = ‖wkpLaplacianGeneral (E := E3) hlap‖ := by
            dsimp only [g]; exact dite_eq_left hlap
          exact hif ▸ hi_le.trans hj_le
        have hih := ih k (by omega) (by omega) t ht
        have hw : ‖wkpLaplacianGeneral (E := E3) hlap (duhamelSlice s T G k (by omega) t)‖ ≤
            L_lap * ((1 + L_lap) ^ k * B * ‖G‖) :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hlap_le hih (norm_nonneg _) hL_nn)
        have hpow_le : (1 : ℝ) ≤ (1 + L_lap) ^ k * B :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hB_ge
        have hG' : ‖TauCeti.Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_add_right k 2) s)
            (G.slice k (by omega) t)‖ ≤ (1 + L_lap) ^ k * B * ‖G‖ :=
          hG.trans (le_mul_of_one_le_left (norm_nonneg G) hpow_le)
        calc ‖TauCeti.Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_add_right k 2) s)
                (G.slice k (by omega) t) +
              wkpLaplacianGeneral (E := E3) hlap (duhamelSlice s T G k (by omega) t)‖
            ≤ ‖TauCeti.Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_add_right k 2) s)
                  (G.slice k (by omega) t)‖ +
                ‖wkpLaplacianGeneral (E := E3) hlap (duhamelSlice s T G k (by omega) t)‖ :=
              norm_add_le _ _
          _ ≤ (1 + L_lap) ^ k * B * ‖G‖ + L_lap * ((1 + L_lap) ^ k * B * ‖G‖) :=
              add_le_add hG' hw
          _ = (1 + L_lap) ^ (k + 1) * B * ‖G‖ := by rw [pow_succ]; ring
          _ ≤ (1 + L_lap) ^ (k + 2) * B * ‖G‖ := by
              have h1L : 1 ≤ 1 + L_lap := by linarith
              have hp : (1 + L_lap) ^ (k + 1) ≤ (1 + L_lap) ^ (k + 2) := by
                rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) h1L
              gcongr
  intro k hk t
  rcases lt_trichotomy t 0 with ht0 | rfl | ht_pos
  · rw [(freeWaveDuhamelFun s T G).slice_of_lt_zero k hk t ht0]
    exact h_on_icc k hk 0 ⟨le_rfl, le_max_left 0 T⟩
  · exact h_on_icc k hk 0 ⟨le_rfl, le_max_left 0 T⟩
  · by_cases htT : t ≤ max 0 T
    · exact h_on_icc k hk t ⟨ht_pos.le, htT⟩
    · push Not at htT
      rw [(freeWaveDuhamelFun s T G).slice_of_gt_top k hk t htT]
      exact h_on_icc k hk (max 0 T) ⟨le_max_left 0 T, le_rfl⟩

/-- Continuous linear whole-space free-wave Duhamel operator
`G ↦ w` solving `□w = G` on `(0, T) × ℝ³` with vanishing Cauchy data `w(0) = ∂_t w(0) = 0`. -/
def freeWaveDuhamel (s : ℕ) (T : ℝ) :
    TauCeti.SpacetimeSobolev ⊤ s T →L[ℝ] TauCeti.SpacetimeSobolev ⊤ s T :=
  LinearMap.mkContinuous
    { toFun := freeWaveDuhamelFun s T
      map_add' G₁ G₂ := TauCeti.SpacetimeSobolev.ext fun k hk t ↦
        duhamelSlice_add s T G₁ G₂ k hk t
      map_smul' c G := TauCeti.SpacetimeSobolev.ext fun k hk t ↦
        duhamelSlice_smul s T c G k hk t }
    (freeWaveDuhamelBound s T)
    fun G ↦ by
      rw [TauCeti.SpacetimeSobolev.norm_def]
      let L_lap : ℝ := ∑ j : Fin (s + 1), ∑ i : Fin (s + 1),
        if h : j.1 + 2 ≤ i.1 then ‖wkpLaplacianGeneral (E := E3) h‖ else 0
      let C_cle : ℝ :=
        ‖(wkpToRealFracSobolevCLE (E := E3) s).symm.toContinuousLinearMap‖ *
          ‖(wkpToRealFracSobolevCLE (E := E3) s).toContinuousLinearMap‖
      have hL_nn : 0 ≤ L_lap := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
        split_ifs <;> positivity
      have h1L : 1 ≤ 1 + L_lap := by linarith
      have hterm : ∀ k : Fin (s + 1),
          sSup ((fun t ↦ ‖(freeWaveDuhamelFun s T G).slice k.1
            (Nat.lt_succ_iff.mp k.isLt) t‖) '' Set.Icc 0 (max 0 T)) ≤
            (1 + L_lap) ^ s * (1 + C_cle * (max 0 T + 1) ^ 2) * ‖G‖ := fun k ↦ by
        refine csSup_le ⟨_, 0, ⟨le_rfl, le_max_left 0 T⟩, rfl⟩ ?_
        rintro _ ⟨t, _, rfl⟩
        have hk : k.1 ≤ s := Nat.lt_succ_iff.mp k.isLt
        refine (norm_duhamelSlice_le s T G k.1 hk t).trans ?_
        have hpow : (1 + L_lap) ^ k.1 ≤ (1 + L_lap) ^ s := pow_le_pow_right₀ h1L hk
        gcongr
      calc ∑ k : Fin (s + 1),
            sSup ((fun t ↦ ‖(freeWaveDuhamelFun s T G).slice k.1
              (Nat.lt_succ_iff.mp k.isLt) t‖) '' Set.Icc 0 (max 0 T))
          ≤ ∑ _ : Fin (s + 1), (1 + L_lap) ^ s * (1 + C_cle * (max 0 T + 1) ^ 2) * ‖G‖ :=
            Finset.sum_le_sum fun k _ ↦ hterm k
        _ = freeWaveDuhamelBound s T * ‖G‖ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              freeWaveDuhamelBound_def, Nat.cast_add, Nat.cast_one]
            ring

/-- Slice `k = 0` formula for `freeWaveDuhamel` on `[0, max 0 T]`. -/
theorem freeWaveDuhamel_slice_zero (s : ℕ) (T : ℝ) (G : TauCeti.SpacetimeSobolev ⊤ s T)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (max 0 T)) :
    (freeWaveDuhamel s T G).slice 0 (Nat.zero_le s) t =
      ∫ τ in (0 : ℝ)..t, waveSinWkp s (t - τ) (G.slice 0 (Nat.zero_le s) τ) := by
  change duhamelSlice s T G 0 (Nat.zero_le s) t = _
  dsimp only [duhamelSlice]
  rw [clampTimeW_of_mem ht]

/-- Slice `k = 1` formula for `freeWaveDuhamel` on `[0, max 0 T]`. -/
theorem freeWaveDuhamel_slice_one (s : ℕ) (T : ℝ) (G : TauCeti.SpacetimeSobolev ⊤ s T)
    (hk : 1 ≤ s) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (max 0 T)) :
    (freeWaveDuhamel s T G).slice 1 hk t =
      ∫ τ in (0 : ℝ)..t, TauCeti.Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_succ 0) s)
        (waveCosWkp s (t - τ) (G.slice 0 (Nat.zero_le s) τ)) := by
  change duhamelSlice s T G 1 hk t = _
  dsimp only [duhamelSlice]
  rw [clampTimeW_of_mem ht]

/-- Recursive PDE identity for slices `k + 2 ≤ s` of `freeWaveDuhamel`. -/
theorem freeWaveDuhamel_slice_add_two (s : ℕ) (T : ℝ) (G : TauCeti.SpacetimeSobolev ⊤ s T)
    {k : ℕ} (hk : k + 2 ≤ s) (t : ℝ) :
    (freeWaveDuhamel s T G).slice (k + 2) hk t =
      TauCeti.Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_add_right k 2) s)
          (G.slice k (by omega) t) +
        wkpLaplacianGeneral (E := E3) (by omega : s - (k + 2) + 2 ≤ s - k)
          ((freeWaveDuhamel s T G).slice k (by omega) t) := by
  change duhamelSlice s T G (k + 2) hk t = _
  rfl

/-- Evaluation `evalTime` of `freeWaveDuhamel` on `[0, max 0 T]`. -/
theorem freeWaveDuhamel_evalTime (s : ℕ) (T : ℝ) (G : TauCeti.SpacetimeSobolev ⊤ s T)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (max 0 T)) :
    (freeWaveDuhamel s T G).evalTime t =
      ∫ τ in (0 : ℝ)..t, waveSinWkp s (t - τ) (G.evalTime τ) := by
  simpa only [TauCeti.SpacetimeSobolev.evalTime_def] using
    freeWaveDuhamel_slice_zero s T G ht

@[simp]
theorem freeWaveDuhamel_evalTime_zero (s : ℕ) (T : ℝ) (G : TauCeti.SpacetimeSobolev ⊤ s T) :
    (freeWaveDuhamel s T G).evalTime 0 = 0 := by
  rw [freeWaveDuhamel_evalTime s T G ⟨le_rfl, le_max_left 0 T⟩, intervalIntegral.integral_same]

/-- First time derivative `dt1` of `freeWaveDuhamel` on `[0, max 0 T]`. -/
theorem freeWaveDuhamel_dt1 {s : ℕ} (hs : 1 ≤ s) (T : ℝ) (G : TauCeti.SpacetimeSobolev ⊤ s T)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (max 0 T)) :
    (freeWaveDuhamel s T G).dt1 hs t =
      ∫ τ in (0 : ℝ)..t, TauCeti.Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_succ 0) s)
        (waveCosWkp s (t - τ) (G.evalTime τ)) := by
  simpa only [TauCeti.SpacetimeSobolev.dt1_def, TauCeti.SpacetimeSobolev.evalTime_def] using
    freeWaveDuhamel_slice_one s T G hs ht

@[simp]
theorem freeWaveDuhamel_dt1_zero {s : ℕ} (hs : 1 ≤ s) (T : ℝ)
    (G : TauCeti.SpacetimeSobolev ⊤ s T) :
    (freeWaveDuhamel s T G).dt1 hs 0 = 0 := by
  rw [freeWaveDuhamel_dt1 hs T G ⟨le_rfl, le_max_left 0 T⟩, intervalIntegral.integral_same]

/-- Second time derivative `dt2` of `freeWaveDuhamel` for `2 ≤ s`. -/
theorem freeWaveDuhamel_dt2 {s : ℕ} (hs : 2 ≤ s) (T : ℝ) (G : TauCeti.SpacetimeSobolev ⊤ s T)
    (t : ℝ) :
    (freeWaveDuhamel s T G).dt2 hs t =
      TauCeti.Wkp.lowerOrderIter (by omega : s - 2 ≤ s) (G.evalTime t) +
        wkpLaplacianGeneral (E := E3) (by omega : s - 2 + 2 ≤ s)
          ((freeWaveDuhamel s T G).evalTime t) := by
  simp only [TauCeti.SpacetimeSobolev.dt2_def, TauCeti.SpacetimeSobolev.evalTime_def]
  exact freeWaveDuhamel_slice_add_two s T G (k := 0) hs t

/-- `freeWaveDuhamel s T G` solves the whole-space free wave equation `□w = G` with zero
initial Cauchy data `w(0) = ∂_t w(0) = 0` for every `2 ≤ s` and `G`. -/
theorem isLinearWaveSolution_freeWaveDuhamel {s : ℕ} (hs : 2 ≤ s) (T : ℝ)
    (G : TauCeti.SpacetimeSobolev ⊤ s T) :
    TauCeti.IsLinearWaveSolution 0 hs G (freeWaveDuhamel s T G) := by
  rw [TauCeti.isLinearWaveSolution_iff]
  refine ⟨freeWaveDuhamel_evalTime_zero s T G,
    freeWaveDuhamel_dt1_zero (Nat.le_of_succ_le hs) T G, fun t _ ↦ ?_⟩
  have hbox : (freeWaveDuhamel s T G).boxSlice hs t = TauCeti.Wkp.value s (G.evalTime t) := by
    rw [TauCeti.SpacetimeSobolev.boxSlice_def, freeWaveDuhamel_dt2 hs T G t,
      ← TauCeti.Wkp.valueL_apply, map_add, TauCeti.Wkp.valueL_apply,
      TauCeti.Wkp.valueL_apply, TauCeti.Wkp.value_lowerOrderIter,
      value_wkpLaplacianGeneral (E := E3) (by omega : s - 2 + 2 ≤ s),
      TauCeti.SpacetimeSobolev.spatialLaplacianSlice_def, add_sub_cancel_right]
  rw [hbox]
  exact Eventually.of_forall fun x ↦ by simp

private lemma freeWaveDuhamelBound_nonneg (s : ℕ) (T : ℝ) : 0 ≤ freeWaveDuhamelBound s T := by
  rw [freeWaveDuhamelBound_def]
  have hlap : 0 ≤ ∑ j : Fin (s + 1), ∑ i : Fin (s + 1),
      if h : j.1 + 2 ≤ i.1 then ‖wkpLaplacianGeneral (E := E3) h‖ else 0 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  positivity

/-- Operator norm bound `‖freeWaveDuhamel s T‖ ≤ freeWaveDuhamelBound s T`. -/
theorem norm_freeWaveDuhamel_le (s : ℕ) (T : ℝ) :
    ‖freeWaveDuhamel s T‖ ≤ freeWaveDuhamelBound s T :=
  LinearMap.mkContinuous_norm_le _ (freeWaveDuhamelBound_nonneg s T) _

/-- Slice `k = 0` Volterra integral norm bound for `freeWaveDuhamel` on `[0, max 0 T]`. -/
theorem norm_slice_freeWaveDuhamel_zero_le (s : ℕ) (T : ℝ)
    (G : TauCeti.SpacetimeSobolev ⊤ s T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (max 0 T)) :
    ‖(freeWaveDuhamel s T G).slice 0 (Nat.zero_le s) t‖ ≤
      ‖(wkpToRealFracSobolevCLE (E := E3) s).symm.toContinuousLinearMap‖ *
        ‖(wkpToRealFracSobolevCLE (E := E3) s).toContinuousLinearMap‖ * (max 0 T) *
        ∫ τ in (0 : ℝ)..t, ‖G.slice 0 (Nat.zero_le s) τ‖ :=
  norm_duhamelSlice_zero_integral_le s T G ht

/-- Slice `k = 1` Volterra integral norm bound for `freeWaveDuhamel` on `[0, max 0 T]`. -/
theorem norm_slice_freeWaveDuhamel_one_le (s : ℕ) (T : ℝ)
    (G : TauCeti.SpacetimeSobolev ⊤ s T) (hk : 1 ≤ s) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) (max 0 T)) :
    ‖(freeWaveDuhamel s T G).slice 1 hk t‖ ≤
      ‖(wkpToRealFracSobolevCLE (E := E3) s).symm.toContinuousLinearMap‖ *
        ‖(wkpToRealFracSobolevCLE (E := E3) s).toContinuousLinearMap‖ *
        ∫ τ in (0 : ℝ)..t, ‖G.slice 0 (Nat.zero_le s) τ‖ :=
  norm_duhamelSlice_one_integral_le s T G hk ht

/-- Higher-slice (`k + 2 ≤ s`) norm bound for `freeWaveDuhamel`. -/
theorem norm_slice_freeWaveDuhamel_add_two_le (s : ℕ) (T : ℝ)
    (G : TauCeti.SpacetimeSobolev ⊤ s T) {k : ℕ} (hk : k + 2 ≤ s) (t : ℝ) :
    ‖(freeWaveDuhamel s T G).slice (k + 2) hk t‖ ≤
      ‖G.slice k (by omega) t‖ +
        ‖wkpLaplacianGeneral (E := E3) (by omega : s - (k + 2) + 2 ≤ s - k)‖ *
          ‖(freeWaveDuhamel s T G).slice k (by omega) t‖ := by
  rw [freeWaveDuhamel_slice_add_two s T G hk t]
  refine (norm_add_le _ _).trans ?_
  exact add_le_add (TauCeti.Wkp.norm_lowerOrderIter_le _ _) (ContinuousLinearMap.le_opNorm _ _)

/-- Non-vacuity witness: for every `0 < T` and `2 ≤ s`, there exists a nonzero source `G` for
which `freeWaveDuhamel s T G ≠ 0` solves `□w = G`. -/
theorem exists_nonzero_freeWaveDuhamel {T : ℝ} (hT : 0 < T) {s : ℕ} (hs : 2 ≤ s) :
    ∃ G : TauCeti.SpacetimeSobolev ⊤ s T, G ≠ 0 ∧ freeWaveDuhamel s T G ≠ 0 ∧
      TauCeti.IsLinearWaveSolution 0 hs G (freeWaveDuhamel s T G) := by
  obtain ⟨ψ, hψ_ne, -, -, -⟩ :=
    PaperLib.RealFracSobolev.exists_nonzero_supported_in_open (E := E3) (s := (s : ℝ))
      isOpen_univ ⟨0, mem_univ 0⟩
  let w : TauCeti.Wkp (volume : Measure E3) ⊤ 2 s := (wkpToRealFracSobolevCLE (E := E3) s).symm ψ
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hψ_ne
    have h := congrArg (wkpToRealFracSobolevCLE (E := E3) s) hw0
    simpa [w] using h
  let G : TauCeti.SpacetimeSobolev ⊤ s T :=
    TauCeti.SpacetimeSobolev.ofTimeProfile (fun _ : ℝ ↦ 1) contDiff_const w
  have hG_mid : G.evalTime (T / 2) = w := by
    have ht_icc : T / 2 ∈ Set.Icc (0 : ℝ) (max 0 T) := by
      rw [max_eq_right hT.le]; exact ⟨by linarith, by linarith⟩
    rw [TauCeti.SpacetimeSobolev.ofTimeProfile_evalTime_of_mem _ _ w ht_icc, one_smul]
  have hG_ne : G ≠ 0 := fun hG0 ↦ hw_ne <| by
    rw [← hG_mid, hG0, TauCeti.SpacetimeSobolev.zero_evalTime]
  have hsol := isLinearWaveSolution_freeWaveDuhamel hs T G
  have hw_sol_ne : freeWaveDuhamel s T G ≠ 0 := fun h0 ↦ by
    have h0' : TauCeti.IsLinearWaveSolution 0 hs G 0 := h0 ▸ hsol
    exact TauCeti.not_isLinearWaveSolution_zero_of_evalTime_ne_zero hs
      ⟨half_pos hT, half_lt_self hT⟩ (hG_mid ▸ hw_ne) h0'
  exact ⟨G, hG_ne, hw_sol_ne, hsol⟩

end WkpDuhamel

end HyperbolicWave

end
