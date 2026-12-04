/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.FourierDecoupling.Slicing
public import PaperLib.Analysis.NonlinearKineticDecoupling.CurvedHypersurface

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Extension Bridges for Smooth Definite-Hessian Hypersurfaces and Unit-Cube Decoupling

This module builds the reusable harmonic-analysis and differential-calculus bridge connecting
`graphExtension` / `graphNeighborhood` over `[0, 1]^d`
(`PaperLib.Analysis.HarmonicAnalysis.FourierDecoupling`) with Bourgain–Demeter's definite-Hessian
curved-hypersurface theorem on `[-1, 1]^d`
(`PaperLib.Analysis.NonlinearKineticDecoupling.CurvedHypersurface`):

* **Global $C^3$ definite extension of `[0, 1]` curves (`extendDefiniteC3`)**: extends any `C^3`
  curve on an open neighborhood of `[0, 1]` satisfying `c₀ ≤ φ'' ≤ C₀` and `|φ'''| ≤ M₃` to all
  of `ℝ` via the rational cubic tail kernel `u^3 / (1 + u^4)`, preserving derivatives `0..3` on
  `[0, 1]` and definite convexity `c₀ / 2 ≤ ext'' ≤ C₀ + c₀ / 2` with `|ext'''| ≤ 64 M₃`
  everywhere on `ℝ`.
* **Unit-cube definite-Hessian Schwartz and separable extension decoupling**:
  `decoupling_halfUnitCube_definite_C3_schwartz` (for general $C^3$ definite-Hessian phases on
  `[-1, 1]^d` over pairwise almost-disjoint axis-parallel cubes of side length `r ∈ (0, 1)` in
  `[-1/2, 1/2]^d` with `R ≥ r⁻²`) and `bourgainDemeter_unitCube_separable_smooth_decoupling`
  (for separable $C^3$ strictly convex phases `Φ(η) = ∑ i, φ i (η i)` on open neighborhoods
  `U_i ⊇ [0, 1]` over pairwise almost-disjoint axis-parallel cubes of side length `r ∈ (0, 1)`
  in `[0, 1]^d` with `R ≥ r⁻²`, across `2 ≤ p ≤ 2(d+2)/d`).

## Main declarations

* `PaperLib.MeasureTheory.extendDefiniteC3`, `PaperLib.MeasureTheory.extendDefiniteC3_spec`: global
  $C^3$ extension on `ℝ` preserving derivatives `0..3` on `[0, 1]` and strict positive-definiteness
  globally.
* `PaperLib.MeasureTheory.decoupling_halfUnitCube_definite_C3_schwartz`: global Schwartz `ℓ²(L^p)`
  decoupling over pairwise almost-disjoint cubes of side length `r ∈ (0, 1)` (`R ≥ r⁻²`) in
  `[-1/2, 1/2]^d` for $C^3$ definite-Hessian phases on `[-1, 1]^d`.
* `PaperLib.MeasureTheory.bourgainDemeter_unitCube_separable_smooth_decoupling`: local
  ball-to-weight `ℓ²(L^p)` decoupling for separable $C^3$ strictly convex phases
  `Φ(η) = ∑ i, φ i (η i)` over `[0, 1]^d` (all `d ≥ 1`, `2 ≤ p ≤ 2(d+2)/d`, `0 < r < 1`,
  `R ≥ r⁻²`).
-/

public section

noncomputable section

open MeasureTheory Filter Topology Function
open scoped ENNReal NNReal Real BigOperators FourierTransform SchwartzMap RealInnerProductSpace
  ContDiff

namespace PaperLib.MeasureTheory

/-! ### Global $C^3$ extension of convex `[0, 1]` curves via `u^3 / (1 + u^4)` -/

section ExtendDefiniteC3

/-- Smooth cubic tail kernel `u ↦ u^3 / (1 + u^4)` satisfying `k(0) = k'(0) = k''(0) = 0`,
`k'''(0) = 6`, and bounded second derivative `|k''(u)| ≤ 32`. -/
def cubicKernel (u : ℝ) : ℝ :=
  u ^ 3 / (1 + u ^ 4)

private def cubicKernelD1 (u : ℝ) : ℝ :=
  (3 * u ^ 2 - u ^ 6) / (1 + u ^ 4) ^ 2

private def cubicKernelD2 (u : ℝ) : ℝ :=
  (6 * u - 24 * u ^ 5 + 2 * u ^ 9) / (1 + u ^ 4) ^ 3

private def cubicKernelD3 (u : ℝ) : ℝ :=
  (6 - 186 * u ^ 4 + 186 * u ^ 8 - 6 * u ^ 12) / (1 + u ^ 4) ^ 4

private lemma one_add_pow4_pos (u : ℝ) : 0 < 1 + u ^ 4 := by
  have : u ^ 4 = (u ^ 2) ^ 2 := by ring
  linarith [show 0 ≤ u ^ 4 by rw [this]; positivity]

private lemma hasDerivAt_cubicKernel (u : ℝ) :
    HasDerivAt cubicKernel (cubicKernelD1 u) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * u ^ 2) u := by
    simpa [Nat.cast_ofNat] using (hasDerivAt_pow 3 u)
  have h2 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 4) (4 * u ^ 3) u := by
    simpa [Nat.cast_ofNat] using ((hasDerivAt_pow 4 u).const_add (1 : ℝ))
  have hq : 1 + u ^ 4 ≠ 0 := (one_add_pow4_pos u).ne'
  refine (h1.div h2 hq).congr_deriv ?_
  dsimp only [cubicKernelD1]; field_simp [hq]; ring

private lemma hasDerivAt_cubicKernelD1 (u : ℝ) :
    HasDerivAt cubicKernelD1 (cubicKernelD2 u) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2 - t ^ 6) (6 * u - 6 * u ^ 5) u := by
    have ha : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2) (3 * (2 * u)) u := by
      simpa using ((hasDerivAt_pow 2 u).const_mul 3)
    have hb : HasDerivAt (fun t : ℝ ↦ t ^ 6) (6 * u ^ 5) u := by simpa using (hasDerivAt_pow 6 u)
    refine (ha.sub hb).congr_deriv ?_; ring
  have hq1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 4) (4 * u ^ 3) u := by
    simpa using ((hasDerivAt_pow 4 u).const_add (1 : ℝ))
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 4) ^ 2) (2 * (1 + u ^ 4) * (4 * u ^ 3)) u := by
    refine (hq1.pow 2).congr_deriv ?_; ring
  have hq : (1 + u ^ 4) ^ 2 ≠ 0 := pow_ne_zero 2 (one_add_pow4_pos u).ne'
  refine (h1.div h2 hq).congr_deriv ?_
  dsimp only [cubicKernelD2]; field_simp [(one_add_pow4_pos u).ne']; ring

private lemma hasDerivAt_cubicKernelD2 (u : ℝ) :
    HasDerivAt cubicKernelD2 (cubicKernelD3 u) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 6 * t - 24 * t ^ 5 + 2 * t ^ 9)
      (6 - 120 * u ^ 4 + 18 * u ^ 8) u := by
    have ha : HasDerivAt (fun t : ℝ ↦ 6 * t) 6 u := by simpa using ((hasDerivAt_id u).const_mul 6)
    have hb : HasDerivAt (fun t : ℝ ↦ 24 * t ^ 5) (120 * u ^ 4) u := by
      refine ((hasDerivAt_pow 5 u).const_mul 24).congr_deriv ?_; ring
    have hc : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 9) (18 * u ^ 8) u := by
      refine ((hasDerivAt_pow 9 u).const_mul 2).congr_deriv ?_; ring
    exact (ha.sub hb).add hc
  have hq1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 4) (4 * u ^ 3) u := by
    simpa using ((hasDerivAt_pow 4 u).const_add (1 : ℝ))
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 4) ^ 3) (3 * (1 + u ^ 4) ^ 2 * (4 * u ^ 3)) u := by
    refine (hq1.pow 3).congr_deriv ?_; ring
  have hq : (1 + u ^ 4) ^ 3 ≠ 0 := pow_ne_zero 3 (one_add_pow4_pos u).ne'
  refine (h1.div h2 hq).congr_deriv ?_
  dsimp only [cubicKernelD3]; field_simp [(one_add_pow4_pos u).ne']; ring

private lemma contDiff_cubicKernelD3 : Continuous cubicKernelD3 := by
  unfold cubicKernelD3; fun_prop (disch := intro u; exact pow_ne_zero 4 (one_add_pow4_pos u).ne')

private lemma abs_pow_le_one_add_pow4 (u : ℝ) {k m : ℕ} (hk : k ≤ 4 * m) :
    |u| ^ k ≤ (1 + u ^ 4) ^ m := by
  have hu4_nn : 0 ≤ u ^ 4 := by
    have : u ^ 4 = (u ^ 2) ^ 2 := by ring
    rw [this]; exact sq_nonneg _
  have h1 : (1 : ℝ) ≤ 1 + u ^ 4 := by linarith
  have h4 : |u| ^ 4 ≤ 1 + u ^ 4 := by
    have heq : |u| ^ 4 = u ^ 4 := by
      have : |u| ^ 4 = (|u| ^ 2) ^ 2 := by ring
      rw [this, sq_abs]; ring
    linarith
  have hpow : |u| ^ (4 * k) ≤ (1 + u ^ 4) ^ k := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h4 k
  have hle1 : (|u| ^ k) ^ 4 ≤ ((1 + u ^ 4) ^ m) ^ 4 := by
    calc (|u| ^ k) ^ 4 = |u| ^ (4 * k) := by ring
      _ ≤ (1 + u ^ 4) ^ k := hpow
      _ ≤ (1 + u ^ 4) ^ (4 * m) := pow_le_pow_right₀ h1 hk
      _ = ((1 + u ^ 4) ^ m) ^ 4 := by ring
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hle1

private lemma abs_cubicKernelD2_le (u : ℝ) : |cubicKernelD2 u| ≤ 32 := by
  have hq3 : 0 < (1 + u ^ 4) ^ 3 := pow_pos (one_add_pow4_pos u) 3
  rw [cubicKernelD2, abs_div, abs_of_pos hq3, div_le_iff₀ hq3]
  have hnum : |6 * u - 24 * u ^ 5 + 2 * u ^ 9| ≤
      6 * |u| ^ 1 + 24 * |u| ^ 5 + 2 * |u| ^ 9 := by
    have h1 := abs_add_le (6 * u - 24 * u ^ 5) (2 * u ^ 9)
    have h2 := abs_sub (6 * u) (24 * u ^ 5)
    have ha : |6 * u| = 6 * |u| ^ 1 := by simp [abs_mul]
    have hb : |24 * u ^ 5| = 24 * |u| ^ 5 := by simp [abs_mul, abs_pow]
    have hc : |2 * u ^ 9| = 2 * |u| ^ 9 := by simp [abs_mul, abs_pow]
    linarith
  have hp1 := abs_pow_le_one_add_pow4 u (k := 1) (m := 3) (by norm_num)
  have hp5 := abs_pow_le_one_add_pow4 u (k := 5) (m := 3) (by norm_num)
  have hp9 := abs_pow_le_one_add_pow4 u (k := 9) (m := 3) (by norm_num)
  linarith

private lemma abs_cubicKernelD3_le (u : ℝ) : |cubicKernelD3 u| ≤ 384 := by
  have hq4 : 0 < (1 + u ^ 4) ^ 4 := pow_pos (one_add_pow4_pos u) 4
  rw [cubicKernelD3, abs_div, abs_of_pos hq4, div_le_iff₀ hq4]
  have hnum : |6 - 186 * u ^ 4 + 186 * u ^ 8 - 6 * u ^ 12| ≤
      6 * |u| ^ 0 + 186 * |u| ^ 4 + 186 * |u| ^ 8 + 6 * |u| ^ 12 := by
    have h1 := abs_sub (6 - 186 * u ^ 4 + 186 * u ^ 8) (6 * u ^ 12)
    have h2 := abs_add_le (6 - 186 * u ^ 4) (186 * u ^ 8)
    have h3 := abs_sub (6 : ℝ) (186 * u ^ 4)
    have ha : |(6 : ℝ)| = 6 * |u| ^ 0 := by norm_num
    have hb : |186 * u ^ 4| = 186 * |u| ^ 4 := by simp [abs_mul, abs_pow]
    have hc : |186 * u ^ 8| = 186 * |u| ^ 8 := by simp [abs_mul, abs_pow]
    have hd : |6 * u ^ 12| = 6 * |u| ^ 12 := by simp [abs_mul, abs_pow]
    linarith
  have hp0 := abs_pow_le_one_add_pow4 u (k := 0) (m := 4) (by norm_num)
  have hp4 := abs_pow_le_one_add_pow4 u (k := 4) (m := 4) (by norm_num)
  have hp8 := abs_pow_le_one_add_pow4 u (k := 8) (m := 4) (by norm_num)
  have hp12 := abs_pow_le_one_add_pow4 u (k := 12) (m := 4) (by norm_num)
  linarith

/-- Shared piecewise gluing lemma on `ℝ`: if `F(t) = L(t)` for `t < 0`, `M(t)` on `[0, 1]`,
and `R(t)` for `1 < t`, with matching values at `0` and `1` and matching derivatives
`L'(0) = M'_+(0)`, `M'_-(1) = R'(1)`, then `F` has global derivative `F'(t)`. -/
private lemma hasDerivAt_piecewise_zero_one
    (L M R L' M' R' : ℝ → ℝ)
    (hL : ∀ t, HasDerivAt L (L' t) t)
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt M (M' t) (Set.Icc 0 1) t)
    (hR : ∀ t, HasDerivAt R (R' t) t)
    (hLM0 : L 0 = M 0) (hLM'0 : L' 0 = M' 0)
    (hMR1 : M 1 = R 1) (hMR'1 : M' 1 = R' 1) (t : ℝ) :
    HasDerivAt (fun u ↦ if u < 0 then L u else if u ≤ 1 then M u else R u)
      (if t < 0 then L' t else if t ≤ 1 then M' t else R' t) t := by
  let F : ℝ → ℝ := fun u ↦ if u < 0 then L u else if u ≤ 1 then M u else R u
  have hF_lt : ∀ u < 0, F u = L u := fun u hu ↦ by simp [F, hu]
  have hF_mid : ∀ u, 0 ≤ u → u ≤ 1 → F u = M u := fun u h0 h1 ↦ by
    have hn : ¬ u < 0 := not_lt.2 h0
    simp [F, hn, h1]
  have hF_gt : ∀ u, 1 < u → F u = R u := fun u hu ↦ by
    have h1 : ¬ u < 0 := by linarith
    have h2 : ¬ u ≤ 1 := not_le.2 hu
    simp [F, h1, h2]
  by_cases hlt : t < 0
  · simp only [hlt, ↓reduceIte]
    exact (hL t).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun u hu ↦ hF_lt u hu)
  · by_cases hgt : 1 < t
    · have hnt : ¬ t < 0 := hlt
      have hn1 : ¬ t ≤ 1 := not_le.2 hgt
      simp only [hnt, hn1, ↓reduceIte]
      exact (hR t).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun u hu ↦ hF_gt u hu)
    · push Not at hlt hgt
      have hnt : ¬ t < 0 := not_lt.2 hlt
      simp only [hnt, hgt, ↓reduceIte]
      rcases eq_or_lt_of_le hlt with rfl | h0_lt
      · have hleft : HasDerivWithinAt F (M' 0) (Set.Iic 0) 0 := by
          have h0 := (hL 0).hasDerivWithinAt (s := Set.Iic 0)
          rw [hLM'0] at h0
          refine h0.congr (fun u hu ↦ ?_) (by rw [hF_mid 0 le_rfl zero_le_one, hLM0])
          rcases eq_or_lt_of_le hu with rfl | hu_lt
          · rw [hF_mid 0 le_rfl zero_le_one, hLM0]
          · exact hF_lt u hu_lt
        have hright : HasDerivWithinAt F (M' 0) (Set.Ici 0) 0 := by
          have h1 := (hM 0 ⟨le_rfl, zero_le_one⟩).congr
            (fun u hu ↦ hF_mid u hu.1 hu.2) (hF_mid 0 le_rfl zero_le_one)
          exact h1.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE zero_lt_one)
        have hunion := hleft.union hright
        rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      · rcases eq_or_lt_of_le hgt with rfl | ht_lt
        · have hleft : HasDerivWithinAt F (M' 1) (Set.Iic 1) 1 := by
            have h1 := (hM 1 ⟨zero_le_one, le_rfl⟩).congr
              (fun u hu ↦ hF_mid u hu.1 hu.2) (hF_mid 1 zero_le_one le_rfl)
            exact h1.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE zero_lt_one)
          have hright : HasDerivWithinAt F (M' 1) (Set.Ici 1) 1 := by
            have h0 := (hR 1).hasDerivWithinAt (s := Set.Ici 1)
            rw [← hMR'1] at h0
            refine h0.congr (fun u hu ↦ ?_) (by rw [hF_mid 1 zero_le_one le_rfl, hMR1])
            rcases eq_or_lt_of_le hu with rfl | hu_gt
            · rw [hF_mid 1 zero_le_one le_rfl, hMR1]
            · exact hF_gt u hu_gt
          have hunion := hleft.union hright
          rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
        · have hnhds : Set.Icc (0 : ℝ) 1 ∈ nhds t := Icc_mem_nhds h0_lt ht_lt
          have h1 := (hM t ⟨h0_lt.le, ht_lt.le⟩).hasDerivAt hnhds
          exact h1.congr_of_eventuallyEq
            (Filter.eventually_of_mem hnhds fun u hu ↦ hF_mid u hu.1 hu.2)

private lemma continuous_piecewise_zero_one (L M R : ℝ → ℝ)
    (hL : Continuous L) (hM : ContinuousOn M (Set.Icc 0 1)) (hR : Continuous R)
    (hLM0 : L 0 = M 0) (hMR1 : M 1 = R 1) :
    Continuous (fun u ↦ if u < 0 then L u else if u ≤ 1 then M u else R u) := by
  let F : ℝ → ℝ := fun u ↦ if u < 0 then L u else if u ≤ 1 then M u else R u
  have hF_lt : ∀ u < 0, F u = L u := fun u hu ↦ by simp [F, hu]
  have hF_mid : ∀ u, 0 ≤ u → u ≤ 1 → F u = M u := fun u h0 h1 ↦ by
    have hn : ¬ u < 0 := not_lt.2 h0
    simp [F, hn, h1]
  have hF_gt : ∀ u, 1 < u → F u = R u := fun u hu ↦ by
    have h1 : ¬ u < 0 := by linarith
    have h2 : ¬ u ≤ 1 := not_le.2 hu
    simp [F, h1, h2]
  rw [continuous_iff_continuousAt]
  intro t
  by_cases hlt : t < 0
  · exact hL.continuousAt.congr
      (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun u hu ↦ (hF_lt u hu).symm)
  · by_cases hgt : 1 < t
    · exact hR.continuousAt.congr
        (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun u hu ↦ (hF_gt u hu).symm)
    · push Not at hlt hgt
      rcases eq_or_lt_of_le hlt with rfl | h0_lt
      · refine continuousAt_iff_continuous_left'_right'.2 ⟨?_, ?_⟩
        · have hleft : ContinuousWithinAt L (Set.Iic 0) 0 := hL.continuousWithinAt
          have hleft' : ContinuousWithinAt F (Set.Iic 0) 0 := by
            refine hleft.congr (fun u hu ↦ ?_) ?_
            · rcases eq_or_lt_of_le hu with rfl | hu'
              · rw [hF_mid 0 le_rfl zero_le_one, hLM0]
              · exact hF_lt u hu'
            · rw [hF_mid 0 le_rfl zero_le_one, hLM0]
          exact hleft'.mono Set.Iio_subset_Iic_self
        · have hright : ContinuousWithinAt M (Set.Ici 0) 0 :=
            (hM 0 ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE zero_lt_one)
          have hev : F =ᶠ[𝓝[≥] 0] M :=
            Filter.eventually_of_mem (Icc_mem_nhdsGE zero_lt_one) fun u hu ↦
              hF_mid u hu.1 hu.2
          have hright' : ContinuousWithinAt F (Set.Ici 0) 0 :=
            hright.congr_of_eventuallyEq hev (hF_mid 0 le_rfl zero_le_one)
          exact hright'.mono Set.Ioi_subset_Ici_self
      · rcases eq_or_lt_of_le hgt with rfl | ht_lt
        · refine continuousAt_iff_continuous_left'_right'.2 ⟨?_, ?_⟩
          · have hleft : ContinuousWithinAt M (Set.Iic 1) 1 :=
              (hM 1 ⟨zero_le_one, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE zero_lt_one)
            have hev : F =ᶠ[𝓝[≤] 1] M :=
              Filter.eventually_of_mem (Icc_mem_nhdsLE zero_lt_one) fun u hu ↦
                hF_mid u hu.1 hu.2
            have hleft' : ContinuousWithinAt F (Set.Iic 1) 1 :=
              hleft.congr_of_eventuallyEq hev (hF_mid 1 zero_le_one le_rfl)
            exact hleft'.mono Set.Iio_subset_Iic_self
          · have hright : ContinuousWithinAt R (Set.Ici 1) 1 := hR.continuousWithinAt
            have hright' : ContinuousWithinAt F (Set.Ici 1) 1 := by
              refine hright.congr (fun u hu ↦ ?_) ?_
              · rcases eq_or_lt_of_le hu with rfl | hu'
                · rw [hF_mid 1 zero_le_one le_rfl, hMR1]
                · exact hF_gt u hu'
              · rw [hF_mid 1 zero_le_one le_rfl, hMR1]
            exact hright'.mono Set.Ioi_subset_Ici_self
        · have hnhds : Set.Icc (0 : ℝ) 1 ∈ nhds t := Icc_mem_nhds h0_lt ht_lt
          exact ((hM t ⟨h0_lt.le, ht_lt.le⟩).continuousAt hnhds).congr
            (Filter.eventually_of_mem hnhds fun u hu ↦ (hF_mid u hu.1 hu.2).symm)

/-- Global $C^3(\mathbb{R})$ extension of a $C^3$ strictly convex univariate curve on an open
neighborhood of `[0, 1]`, matching `φ` on `[0, 1]` and retaining global convexity bounds
`c₀ / 2 ≤ ext'' ≤ C₀ + c₀ / 2` and `|ext'''| ≤ 64 * M₃`. -/
def extendDefiniteC3 (φ : ℝ → ℝ) (c₀ M₃ : ℝ) : ℝ → ℝ :=
  let a : ℝ := 32 * (M₃ + 1) / c₀
  let φ' : ℝ → ℝ := deriv φ
  let φ'' : ℝ → ℝ := deriv φ'
  let φ''' : ℝ → ℝ := deriv φ''
  let leftTail : ℝ → ℝ := fun t ↦
    φ 0 + φ' 0 * t + (1 / 2) * φ'' 0 * t ^ 2 +
      (1 / 6) * φ''' 0 * (a ^ (-3 : ℤ) * cubicKernel (a * t))
  let rightTail : ℝ → ℝ := fun t ↦
    φ 1 + φ' 1 * (t - 1) + (1 / 2) * φ'' 1 * (t - 1) ^ 2 +
      (1 / 6) * φ''' 1 * (a ^ (-3 : ℤ) * cubicKernel (a * (t - 1)))
  fun t ↦ if t < 0 then leftTail t else if t ≤ 1 then φ t else rightTail t

theorem extendDefiniteC3_eqOn {φ : ℝ → ℝ} (c₀ M₃ : ℝ) :
    Set.EqOn (extendDefiniteC3 φ c₀ M₃) φ (Set.Icc 0 1) := by
  intro t ht
  dsimp only [extendDefiniteC3]
  have hnt : ¬ t < 0 := not_lt.2 ht.1
  simp only [hnt, ht.2, ↓reduceIte]

/-- Smoothness, agreement on `[0, 1]`, global strict convexity (`c₀ / 2 ≤ φ_ext'' ≤ C₀ + c₀ / 2`),
and global $C^3$ control (`|φ_ext'''| ≤ 64 * M₃`) for `extendDefiniteC3`. -/
theorem extendDefiniteC3_spec {U : Set ℝ} (hU : IsOpen U) (hsub : Set.Icc (0 : ℝ) 1 ⊆ U)
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 3 φ U) {c₀ C₀ M₃ : ℝ}
    (hc₀ : 0 < c₀) (hM₃ : 0 ≤ M₃)
    (hcurv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      c₀ ≤ iteratedDeriv 2 φ t ∧ iteratedDeriv 2 φ t ≤ C₀ ∧ |iteratedDeriv 3 φ t| ≤ M₃) :
    let ψ := extendDefiniteC3 φ c₀ M₃
    ContDiff ℝ 3 ψ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        ψ t = φ t ∧ deriv ψ t = deriv φ t ∧
          iteratedDeriv 2 ψ t = iteratedDeriv 2 φ t ∧
          iteratedDeriv 3 ψ t = iteratedDeriv 3 φ t) ∧
      (∀ t : ℝ, c₀ / 2 ≤ iteratedDeriv 2 ψ t ∧ iteratedDeriv 2 ψ t ≤ C₀ + c₀ / 2 ∧
        |iteratedDeriv 3 ψ t| ≤ 64 * M₃) := by
  let a : ℝ := 32 * (M₃ + 1) / c₀
  have ha_pos : 0 < a := by positivity
  let φ' : ℝ → ℝ := deriv φ
  let φ'' : ℝ → ℝ := deriv φ'
  let φ''' : ℝ → ℝ := deriv φ''
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hid2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, iteratedDeriv 2 φ t = φ'' t := fun t _ ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hid3 : ∀ t ∈ Set.Icc (0 : ℝ) 1, iteratedDeriv 3 φ t = φ''' t := fun t _ ↦ by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ,
      show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hφ_cd1 : ContDiffOn ℝ 2 φ' U := hφ.deriv_of_isOpen hU (by norm_num)
  have hφ_cd2 : ContDiffOn ℝ 1 φ'' U := hφ_cd1.deriv_of_isOpen hU (by norm_num)
  have hφ_cd3 : ContinuousOn φ''' U := hφ_cd2.continuousOn_deriv_of_isOpen hU (by norm_num)
  have hM0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt φ (φ' t) (Set.Icc 0 1) t :=
    fun t ht ↦ ((hφ.differentiableOn (by norm_num) t (hsub ht)).differentiableAt
      (hU.mem_nhds (hsub ht))).hasDerivAt.hasDerivWithinAt
  have hM1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt φ' (φ'' t) (Set.Icc 0 1) t :=
    fun t ht ↦ ((hφ_cd1.differentiableOn (by norm_num) t (hsub ht)).differentiableAt
      (hU.mem_nhds (hsub ht))).hasDerivAt.hasDerivWithinAt
  have hM2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt φ'' (φ''' t) (Set.Icc 0 1) t :=
    fun t ht ↦ ((hφ_cd2.differentiableOn (by norm_num) t (hsub ht)).differentiableAt
      (hU.mem_nhds (hsub ht))).hasDerivAt.hasDerivWithinAt
  let L0 : ℝ → ℝ := fun t ↦ φ 0 + φ' 0 * t + (1 / 2) * φ'' 0 * t ^ 2 +
    (1 / 6) * φ''' 0 * (a ^ (-3 : ℤ) * cubicKernel (a * t))
  let L1 : ℝ → ℝ := fun t ↦ φ' 0 + φ'' 0 * t +
    (1 / 6) * φ''' 0 * (a ^ (-2 : ℤ) * cubicKernelD1 (a * t))
  let L2 : ℝ → ℝ := fun t ↦ φ'' 0 +
    (1 / 6) * φ''' 0 * (a ^ (-1 : ℤ) * cubicKernelD2 (a * t))
  let L3 : ℝ → ℝ := fun t ↦ (1 / 6) * φ''' 0 * cubicKernelD3 (a * t)
  let R0 : ℝ → ℝ := fun t ↦ φ 1 + φ' 1 * (t - 1) + (1 / 2) * φ'' 1 * (t - 1) ^ 2 +
    (1 / 6) * φ''' 1 * (a ^ (-3 : ℤ) * cubicKernel (a * (t - 1)))
  let R1 : ℝ → ℝ := fun t ↦ φ' 1 + φ'' 1 * (t - 1) +
    (1 / 6) * φ''' 1 * (a ^ (-2 : ℤ) * cubicKernelD1 (a * (t - 1)))
  let R2 : ℝ → ℝ := fun t ↦ φ'' 1 +
    (1 / 6) * φ''' 1 * (a ^ (-1 : ℤ) * cubicKernelD2 (a * (t - 1)))
  let R3 : ℝ → ℝ := fun t ↦ (1 / 6) * φ''' 1 * cubicKernelD3 (a * (t - 1))
  let ψ0 : ℝ → ℝ := extendDefiniteC3 φ c₀ M₃
  let ψ1 : ℝ → ℝ := fun t ↦ if t < 0 then L1 t else if t ≤ 1 then φ' t else R1 t
  let ψ2 : ℝ → ℝ := fun t ↦ if t < 0 then L2 t else if t ≤ 1 then φ'' t else R2 t
  let ψ3 : ℝ → ℝ := fun t ↦ if t < 0 then L3 t else if t ≤ 1 then φ''' t else R3 t
  have hL0 : ∀ t, HasDerivAt L0 (L1 t) t := fun t ↦ by
    have ht1 : HasDerivAt (fun u : ℝ ↦ φ 0 + φ' 0 * u) (φ' 0) t := by
      have h := ((hasDerivAt_id t).const_mul (φ' 0)).const_add (φ 0)
      simpa using h
    have ht2 : HasDerivAt (fun u : ℝ ↦ (1 / 2) * φ'' 0 * u ^ 2) (φ'' 0 * t) t := by
      have h := (hasDerivAt_pow 2 t).const_mul ((1 / 2) * φ'' 0)
      refine h.congr_deriv ?_
      ring
    have ha_t : HasDerivAt (fun u : ℝ ↦ a * u) a t := by
      simpa using ((hasDerivAt_id t).const_mul a)
    have hk : HasDerivAt (fun u : ℝ ↦ cubicKernel (a * u)) (cubicKernelD1 (a * t) * a) t :=
      (hasDerivAt_cubicKernel (a * t)).comp t ha_t
    have ht3 : HasDerivAt (fun u : ℝ ↦ (1 / 6) * φ''' 0 * (a ^ (-3 : ℤ) * cubicKernel (a * u)))
        ((1 / 6) * φ''' 0 * (a ^ (-2 : ℤ) * cubicKernelD1 (a * t))) t := by
      have h := hk.const_mul ((1 / 6) * φ''' 0 * a ^ (-3 : ℤ))
      have hmul : HasDerivAt (fun u : ℝ ↦ (1 / 6) * φ''' 0 * (a ^ (-3 : ℤ) * cubicKernel (a * u)))
          ((1 / 6) * φ''' 0 * a ^ (-3 : ℤ) * (cubicKernelD1 (a * t) * a)) t := by
        simpa only [mul_assoc] using h
      refine hmul.congr_deriv ?_
      have haz : a ^ (-3 : ℤ) * a = a ^ (-2 : ℤ) := by
        rw [← zpow_add_one₀ ha_pos.ne']
        norm_num
      calc (1 / 6) * φ''' 0 * a ^ (-3 : ℤ) * (cubicKernelD1 (a * t) * a)
          = (1 / 6) * φ''' 0 * ((a ^ (-3 : ℤ) * a) * cubicKernelD1 (a * t)) := by ring
        _ = (1 / 6) * φ''' 0 * (a ^ (-2 : ℤ) * cubicKernelD1 (a * t)) := by rw [haz]
    exact ((ht1.add ht2).add ht3).congr_deriv rfl
  have hL1 : ∀ t, HasDerivAt L1 (L2 t) t := fun t ↦ by
    have ht1 : HasDerivAt (fun u : ℝ ↦ φ' 0 + φ'' 0 * u) (φ'' 0) t := by
      have h := ((hasDerivAt_id t).const_mul (φ'' 0)).const_add (φ' 0)
      simpa using h
    have ha_t : HasDerivAt (fun u : ℝ ↦ a * u) a t := by
      simpa using ((hasDerivAt_id t).const_mul a)
    have hk : HasDerivAt (fun u : ℝ ↦ cubicKernelD1 (a * u)) (cubicKernelD2 (a * t) * a) t :=
      (hasDerivAt_cubicKernelD1 (a * t)).comp t ha_t
    have ht2 : HasDerivAt (fun u : ℝ ↦ (1 / 6) * φ''' 0 * (a ^ (-2 : ℤ) * cubicKernelD1 (a * u)))
        ((1 / 6) * φ''' 0 * (a ^ (-1 : ℤ) * cubicKernelD2 (a * t))) t := by
      have h := hk.const_mul ((1 / 6) * φ''' 0 * a ^ (-2 : ℤ))
      have hmul : HasDerivAt
          (fun u : ℝ ↦ (1 / 6) * φ''' 0 * (a ^ (-2 : ℤ) * cubicKernelD1 (a * u)))
          ((1 / 6) * φ''' 0 * a ^ (-2 : ℤ) * (cubicKernelD2 (a * t) * a)) t := by
        simpa only [mul_assoc] using h
      refine hmul.congr_deriv ?_
      have haz : a ^ (-2 : ℤ) * a = a ^ (-1 : ℤ) := by
        rw [← zpow_add_one₀ ha_pos.ne']
        norm_num
      calc (1 / 6) * φ''' 0 * a ^ (-2 : ℤ) * (cubicKernelD2 (a * t) * a)
          = (1 / 6) * φ''' 0 * ((a ^ (-2 : ℤ) * a) * cubicKernelD2 (a * t)) := by ring
        _ = (1 / 6) * φ''' 0 * (a ^ (-1 : ℤ) * cubicKernelD2 (a * t)) := by rw [haz]
    exact (ht1.add ht2).congr_deriv rfl
  have hL2 : ∀ t, HasDerivAt L2 (L3 t) t := fun t ↦ by
    have ha_t : HasDerivAt (fun u : ℝ ↦ a * u) a t := by
      simpa using ((hasDerivAt_id t).const_mul a)
    have hk : HasDerivAt (fun u : ℝ ↦ cubicKernelD2 (a * u)) (cubicKernelD3 (a * t) * a) t :=
      (hasDerivAt_cubicKernelD2 (a * t)).comp t ha_t
    have ht : HasDerivAt (fun u : ℝ ↦ φ'' 0 +
        (1 / 6) * φ''' 0 * (a ^ (-1 : ℤ) * cubicKernelD2 (a * u)))
        ((1 / 6) * φ''' 0 * a ^ (-1 : ℤ) * (cubicKernelD3 (a * t) * a)) t := by
      simpa only [mul_assoc] using
        (hk.const_mul ((1 / 6) * φ''' 0 * a ^ (-1 : ℤ))).const_add (φ'' 0)
    refine ht.congr_deriv ?_
    have haz : a ^ (-1 : ℤ) * a = 1 := by simp [ha_pos.ne']
    calc (1 / 6) * φ''' 0 * a ^ (-1 : ℤ) * (cubicKernelD3 (a * t) * a)
        = (1 / 6) * φ''' 0 * ((a ^ (-1 : ℤ) * a) * cubicKernelD3 (a * t)) := by ring
      _ = L3 t := by rw [haz, one_mul]
  have hR0 : ∀ t, HasDerivAt R0 (R1 t) t := fun t ↦ by
    have hsub : HasDerivAt (fun u : ℝ ↦ u - 1) 1 t := (hasDerivAt_id t).sub_const 1
    have ht1 : HasDerivAt (fun u : ℝ ↦ φ 1 + φ' 1 * (u - 1)) (φ' 1) t := by
      simpa using ((hsub.const_mul (φ' 1)).const_add (φ 1))
    have ht2 : HasDerivAt (fun u : ℝ ↦ (1 / 2) * φ'' 1 * (u - 1) ^ 2) (φ'' 1 * (t - 1)) t := by
      have h := (hsub.pow 2).const_mul ((1 / 2) * φ'' 1)
      refine h.congr_deriv ?_
      ring
    have ha_t : HasDerivAt (fun u : ℝ ↦ a * (u - 1)) a t := by
      simpa using (hsub.const_mul a)
    have hk : HasDerivAt (fun u : ℝ ↦ cubicKernel (a * (u - 1)))
        (cubicKernelD1 (a * (t - 1)) * a) t :=
      HasDerivAt.comp (h₂ := fun u ↦ cubicKernel u) t (hasDerivAt_cubicKernel (a * (t - 1))) ha_t
    have ht3 :
        HasDerivAt (fun u : ℝ ↦ (1 / 6) * φ''' 1 * (a ^ (-3 : ℤ) * cubicKernel (a * (u - 1))))
          ((1 / 6) * φ''' 1 * (a ^ (-2 : ℤ) * cubicKernelD1 (a * (t - 1)))) t := by
      have h := hk.const_mul ((1 / 6) * φ''' 1 * a ^ (-3 : ℤ))
      have hmul : HasDerivAt
          (fun u : ℝ ↦ (1 / 6) * φ''' 1 * (a ^ (-3 : ℤ) * cubicKernel (a * (u - 1))))
          ((1 / 6) * φ''' 1 * a ^ (-3 : ℤ) * (cubicKernelD1 (a * (t - 1)) * a)) t := by
        simpa only [mul_assoc] using h
      refine hmul.congr_deriv ?_
      have haz : a ^ (-3 : ℤ) * a = a ^ (-2 : ℤ) := by
        rw [← zpow_add_one₀ ha_pos.ne']
        norm_num
      calc (1 / 6) * φ''' 1 * a ^ (-3 : ℤ) * (cubicKernelD1 (a * (t - 1)) * a)
          = (1 / 6) * φ''' 1 * ((a ^ (-3 : ℤ) * a) * cubicKernelD1 (a * (t - 1))) := by ring
        _ = (1 / 6) * φ''' 1 * (a ^ (-2 : ℤ) * cubicKernelD1 (a * (t - 1))) := by rw [haz]
    exact ((ht1.add ht2).add ht3).congr_deriv rfl
  have hR1 : ∀ t, HasDerivAt R1 (R2 t) t := fun t ↦ by
    have hsub : HasDerivAt (fun u : ℝ ↦ u - 1) 1 t := (hasDerivAt_id t).sub_const 1
    have ht1 : HasDerivAt (fun u : ℝ ↦ φ' 1 + φ'' 1 * (u - 1)) (φ'' 1) t := by
      simpa using ((hsub.const_mul (φ'' 1)).const_add (φ' 1))
    have ha_t : HasDerivAt (fun u : ℝ ↦ a * (u - 1)) a t := by
      simpa using (hsub.const_mul a)
    have hk : HasDerivAt (fun u : ℝ ↦ cubicKernelD1 (a * (u - 1)))
        (cubicKernelD2 (a * (t - 1)) * a) t :=
      HasDerivAt.comp (h₂ := fun u ↦ cubicKernelD1 u) t
        (hasDerivAt_cubicKernelD1 (a * (t - 1))) ha_t
    have ht2 :
        HasDerivAt (fun u : ℝ ↦ (1 / 6) * φ''' 1 * (a ^ (-2 : ℤ) * cubicKernelD1 (a * (u - 1))))
          ((1 / 6) * φ''' 1 * (a ^ (-1 : ℤ) * cubicKernelD2 (a * (t - 1)))) t := by
      have h := hk.const_mul ((1 / 6) * φ''' 1 * a ^ (-2 : ℤ))
      have hmul : HasDerivAt
          (fun u : ℝ ↦ (1 / 6) * φ''' 1 * (a ^ (-2 : ℤ) * cubicKernelD1 (a * (u - 1))))
          ((1 / 6) * φ''' 1 * a ^ (-2 : ℤ) * (cubicKernelD2 (a * (t - 1)) * a)) t := by
        simpa only [mul_assoc] using h
      refine hmul.congr_deriv ?_
      have haz : a ^ (-2 : ℤ) * a = a ^ (-1 : ℤ) := by
        rw [← zpow_add_one₀ ha_pos.ne']
        norm_num
      calc (1 / 6) * φ''' 1 * a ^ (-2 : ℤ) * (cubicKernelD2 (a * (t - 1)) * a)
          = (1 / 6) * φ''' 1 * ((a ^ (-2 : ℤ) * a) * cubicKernelD2 (a * (t - 1))) := by ring
        _ = (1 / 6) * φ''' 1 * (a ^ (-1 : ℤ) * cubicKernelD2 (a * (t - 1))) := by rw [haz]
    exact (ht1.add ht2).congr_deriv rfl
  have hR2 : ∀ t, HasDerivAt R2 (R3 t) t := fun t ↦ by
    have hsub : HasDerivAt (fun u : ℝ ↦ u - 1) 1 t := (hasDerivAt_id t).sub_const 1
    have ha_t : HasDerivAt (fun u : ℝ ↦ a * (u - 1)) a t := by
      simpa using (hsub.const_mul a)
    have hk : HasDerivAt (fun u : ℝ ↦ cubicKernelD2 (a * (u - 1)))
        (cubicKernelD3 (a * (t - 1)) * a) t :=
      HasDerivAt.comp (h₂ := fun u ↦ cubicKernelD2 u) t
        (hasDerivAt_cubicKernelD2 (a * (t - 1))) ha_t
    have ht : HasDerivAt (fun u : ℝ ↦ φ'' 1 +
        (1 / 6) * φ''' 1 * (a ^ (-1 : ℤ) * cubicKernelD2 (a * (u - 1))))
        ((1 / 6) * φ''' 1 * a ^ (-1 : ℤ) * (cubicKernelD3 (a * (t - 1)) * a)) t := by
      simpa only [mul_assoc] using
        (hk.const_mul ((1 / 6) * φ''' 1 * a ^ (-1 : ℤ))).const_add (φ'' 1)
    refine ht.congr_deriv ?_
    have haz : a ^ (-1 : ℤ) * a = 1 := by simp [ha_pos.ne']
    calc (1 / 6) * φ''' 1 * a ^ (-1 : ℤ) * (cubicKernelD3 (a * (t - 1)) * a)
        = (1 / 6) * φ''' 1 * ((a ^ (-1 : ℤ) * a) * cubicKernelD3 (a * (t - 1))) := by ring
      _ = R3 t := by rw [haz, one_mul]
  have hk0 : cubicKernel 0 = 0 := by simp [cubicKernel]
  have hk1_0 : cubicKernelD1 0 = 0 := by simp [cubicKernelD1]
  have hk2_0 : cubicKernelD2 0 = 0 := by simp [cubicKernelD2]
  have hk3_0 : cubicKernelD3 0 = 6 := by simp [cubicKernelD3]
  have hψ0_deriv : ∀ t, HasDerivAt ψ0 (ψ1 t) t := fun t ↦ by
    change HasDerivAt (fun u ↦ if u < 0 then L0 u else if u ≤ 1 then φ u else R0 u)
      (if t < 0 then L1 t else if t ≤ 1 then φ' t else R1 t) t
    exact hasDerivAt_piecewise_zero_one L0 φ R0 L1 φ' R1 hL0 hM0 hR0
      (by simp [L0, hk0]) (by simp [L1, hk1_0])
      (by simp [R0, hk0]) (by simp [R1, hk1_0]) t
  have hψ1_deriv : ∀ t, HasDerivAt ψ1 (ψ2 t) t := fun t ↦
    hasDerivAt_piecewise_zero_one L1 φ' R1 L2 φ'' R2 hL1 hM1 hR1
      (by simp [L1, hk1_0]) (by simp [L2, hk2_0])
      (by simp [R1, hk1_0]) (by simp [R2, hk2_0]) t
  have hψ2_deriv : ∀ t, HasDerivAt ψ2 (ψ3 t) t := fun t ↦
    hasDerivAt_piecewise_zero_one L2 φ'' R2 L3 φ''' R3 hL2 hM2 hR2
      (by simp [L2, hk2_0]) (by simp [L3, hk3_0]; ring)
      (by simp [R2, hk2_0]) (by simp [R3, hk3_0]; ring) t
  have hd0 : deriv ψ0 = ψ1 := funext fun t ↦ (hψ0_deriv t).deriv
  have hd1 : deriv ψ1 = ψ2 := funext fun t ↦ (hψ1_deriv t).deriv
  have hd2 : deriv ψ2 = ψ3 := funext fun t ↦ (hψ2_deriv t).deriv
  have hψ3_cont : Continuous ψ3 := by
    have hL3_cont : Continuous L3 :=
      continuous_const.mul (contDiff_cubicKernelD3.comp (continuous_const.mul continuous_id))
    have hR3_cont : Continuous R3 :=
      continuous_const.mul (contDiff_cubicKernelD3.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))
    have hM3_cont : ContinuousOn φ''' (Set.Icc 0 1) := hφ_cd3.mono hsub
    exact continuous_piecewise_zero_one L3 φ''' R3 hL3_cont hM3_cont hR3_cont
      (by simp [L3, hk3_0]; ring) (by simp [R3, hk3_0]; ring)
  have hsm_ψ2 : ContDiff ℝ 1 ψ2 := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun t ↦ (hψ2_deriv t).differentiableAt, hd2 ▸ hψ3_cont⟩
  have hsm_ψ1 : ContDiff ℝ 2 ψ1 := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨fun t ↦ (hψ1_deriv t).differentiableAt, by simp, hd1 ▸ hsm_ψ2⟩
  have hsm_ψ0 : ContDiff ℝ 3 ψ0 := by
    rw [show (3 : ℕ∞ω) = (2 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨fun t ↦ (hψ0_deriv t).differentiableAt, by simp, hd0 ▸ hsm_ψ1⟩
  have hit2_ψ0 : iteratedDeriv 2 ψ0 = ψ2 := by
    ext t
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd0, hd1]
  have hit3_ψ0 : iteratedDeriv 3 ψ0 = ψ3 := by
    ext t; rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hit2_ψ0, hd2]
  have hmatch : ∀ t ∈ Set.Icc (0 : ℝ) 1, ψ0 t = φ t ∧ deriv ψ0 t = deriv φ t ∧
      iteratedDeriv 2 ψ0 t = iteratedDeriv 2 φ t ∧ iteratedDeriv 3 ψ0 t = iteratedDeriv 3 φ t := by
    intro t ht
    have hnt : ¬ t < 0 := not_lt.2 ht.1
    refine ⟨extendDefiniteC3_eqOn c₀ M₃ ht, ?_, ?_, ?_⟩
    · rw [hd0]; simp [ψ1, hnt, ht.2, φ']
    · rw [hit2_ψ0, hid2 t ht]; simp [ψ2, hnt, ht.2]
    · rw [hit3_ψ0, hid3 t ht]; simp [ψ3, hnt, ht.2]
  have htail_err : ∀ (m3 k2 : ℝ), |m3| ≤ M₃ → |k2| ≤ 32 →
      |(1 / 6 : ℝ) * m3 * (a ^ (-1 : ℤ) * k2)| ≤ c₀ / 2 := by
    intro m3 k2 hm3 hk2
    have hM3_pos : 0 < M₃ + 1 := by linarith
    have ha_inv : a ^ (-1 : ℤ) = c₀ / (32 * (M₃ + 1)) := by
      dsimp only [a]; rw [zpow_neg_one, inv_div]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6),
      ha_inv, abs_of_pos (by positivity : 0 < c₀ / (32 * (M₃ + 1)))]
    calc (1 / 6 : ℝ) * |m3| * (c₀ / (32 * (M₃ + 1)) * |k2|)
        ≤ (1 / 6 : ℝ) * M₃ * (c₀ / (32 * (M₃ + 1)) * 32) := by gcongr
      _ = (c₀ / 6) * (M₃ / (M₃ + 1)) := by field_simp [hM3_pos.ne']
      _ ≤ (c₀ / 6) * 1 := by gcongr; rw [div_le_one hM3_pos]; linarith
      _ ≤ c₀ / 2 := by linarith
  have htail_d3 : ∀ (m3 k3 : ℝ), |m3| ≤ M₃ → |k3| ≤ 384 → |(1 / 6 : ℝ) * m3 * k3| ≤ 64 * M₃ := by
    intro m3 k3 hm3 hk3
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
    calc (1 / 6 : ℝ) * |m3| * |k3| ≤ (1 / 6 : ℝ) * M₃ * 384 := by gcongr
      _ = 64 * M₃ := by ring
  have h0_curv := hcurv 0 h0_mem
  have h1_curv := hcurv 1 h1_mem
  rw [hid2 0 h0_mem, hid3 0 h0_mem] at h0_curv
  rw [hid2 1 h1_mem, hid3 1 h1_mem] at h1_curv
  have hglob : ∀ t : ℝ, c₀ / 2 ≤ iteratedDeriv 2 ψ0 t ∧
      iteratedDeriv 2 ψ0 t ≤ C₀ + c₀ / 2 ∧ |iteratedDeriv 3 ψ0 t| ≤ 64 * M₃ := by
    intro t; rw [hit2_ψ0, hit3_ψ0]
    by_cases hlt : t < 0
    · simp only [ψ2, ψ3, hlt, ↓reduceIte, L2, L3]
      have hbd := abs_le.1
        (htail_err (φ''' 0) (cubicKernelD2 (a * t)) h0_curv.2.2 (abs_cubicKernelD2_le _))
      exact ⟨by linarith [h0_curv.1], by linarith [h0_curv.2.1],
        htail_d3 (φ''' 0) (cubicKernelD3 (a * t)) h0_curv.2.2 (abs_cubicKernelD3_le _)⟩
    · by_cases hgt : 1 < t
      · have hnt : ¬ t < 0 := hlt
        have hn1 : ¬ t ≤ 1 := not_le.2 hgt
        simp only [ψ2, ψ3, hnt, hn1, ↓reduceIte, R2, R3]
        have hbd := abs_le.1
          (htail_err (φ''' 1) (cubicKernelD2 (a * (t - 1))) h1_curv.2.2 (abs_cubicKernelD2_le _))
        exact ⟨by linarith [h1_curv.1], by linarith [h1_curv.2.1],
          htail_d3 (φ''' 1) (cubicKernelD3 (a * (t - 1))) h1_curv.2.2 (abs_cubicKernelD3_le _)⟩
      · push Not at hlt hgt
        have hnt : ¬ t < 0 := not_lt.2 hlt
        simp only [ψ2, ψ3, hnt, hgt, ↓reduceIte]
        have ht_curv := hcurv t ⟨hlt, hgt⟩
        rw [hid2 t ⟨hlt, hgt⟩, hid3 t ⟨hlt, hgt⟩] at ht_curv
        exact ⟨by linarith [ht_curv.1], by linarith [ht_curv.2.1], by linarith [ht_curv.2.2, hM₃]⟩
  exact ⟨hsm_ψ0, hmatch, hglob⟩

end ExtendDefiniteC3

/-! ### Separable $C^3$ definite-Hessian extension on `[-1, 1]^d` and `[0, 1]^d` -/

section SeparableUnitCube

/-- Closed unit cube `[0, 1]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def unitCube01 (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {η : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, η i ∈ Set.Icc (0 : ℝ) 1}

@[grind =]
theorem mem_unitCube01_iff {d : ℕ} {η : EuclideanSpace ℝ (Fin d)} :
    η ∈ unitCube01 d ↔ ∀ i : Fin d, η i ∈ Set.Icc (0 : ℝ) 1 := by exact Iff.rfl

theorem measurableSet_unitCube01 (d : ℕ) : MeasurableSet (unitCube01 d) := by
  have heq : unitCube01 d = ⋂ i : Fin d, (fun η : EuclideanSpace ℝ (Fin d) ↦ η i) ⁻¹' Set.Icc 0 1 :=
    by ext η; simp [mem_unitCube01_iff]
  rw [heq]; exact MeasurableSet.iInter fun i ↦
    measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ i).measurable

theorem isClosed_unitCube01 (d : ℕ) : IsClosed (unitCube01 d) := by
  have heq : unitCube01 d = ⋂ i : Fin d, (fun η : EuclideanSpace ℝ (Fin d) ↦ η i) ⁻¹' Set.Icc 0 1 :=
    by ext η; simp [mem_unitCube01_iff]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)

theorem isBounded_hypersurfaceCube {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Bornology.IsBounded (hypersurfaceCube c r) := by
  refine (Metric.isBounded_iff_subset_closedBall c).2 ⟨(d : ℝ) * (|r| / 2), fun u hu ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hsq : ‖u - c‖ ^ 2 ≤ ((d : ℝ) * (|r| / 2)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ j : Fin d, ‖(u - c) j‖ ^ 2 ≤ ∑ _j : Fin d, (|r| / 2) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              ((hu j).trans (div_le_div_of_nonneg_right (le_abs_self r) zero_le_two)) 2
      _ = (d : ℝ) * (|r| / 2) ^ 2 := by simp
      _ ≤ ((d : ℝ) * (|r| / 2)) ^ 2 := by
          rcases Nat.eq_zero_or_pos d with rfl | hd_pos
          · simp
          · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd_pos
            nlinarith [sq_nonneg (|r| / 2)]
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using hsq)

theorem isBounded_unitCube01 (d : ℕ) : Bornology.IsBounded (unitCube01 d) := by
  refine (isBounded_hypersurfaceCube (0 : EuclideanSpace ℝ (Fin d)) 2).subset fun η hη i ↦ ?_
  have hi := hη i; simp only [PiLp.zero_apply, sub_zero, abs_le]
  constructor <;> linarith [hi.1, hi.2]

/-- Separable phase `η ↦ ∑ i, φ i (η i)` on `EuclideanSpace ℝ (Fin d)`. -/
def separablePhase {d : ℕ} (φ : Fin d → ℝ → ℝ) (η : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, φ i (η i)

/-- Global $C^3(\mathbb{R}^d)$ extension of a separable phase `∑ i, φ i (η i)` on `[0, 1]^d`
via `extendDefiniteC3`. -/
def extendSeparableDefiniteC3 {d : ℕ} (φ : Fin d → ℝ → ℝ) (c₀ M₃ : ℝ)
    (η : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, extendDefiniteC3 (φ i) c₀ M₃ (η i)

theorem extendSeparableDefiniteC3_eqOn {d : ℕ} (φ : Fin d → ℝ → ℝ) (c₀ M₃ : ℝ) :
    Set.EqOn (extendSeparableDefiniteC3 φ c₀ M₃) (separablePhase φ) (unitCube01 d) := fun _ hη ↦
  Finset.sum_congr rfl fun i _ ↦ extendDefiniteC3_eqOn c₀ M₃ (hη i)

private def coordProjCLM {d : ℕ} (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ u i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma hasDerivAt_iteratedDeriv_two_of_contDiff3 {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) (t : ℝ) :
    HasDerivAt (iteratedDeriv 2 ψ) (iteratedDeriv 3 ψ t) t := by
  rw [show iteratedDeriv 3 ψ t = deriv (iteratedDeriv 2 ψ) t from congrFun iteratedDeriv_succ t]
  exact ((hψ.differentiable_iteratedDeriv 2 (by norm_num)) t).hasDerivAt

private lemma hasDerivAt_deriv_of_contDiff3 {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) (t : ℝ) :
    HasDerivAt (deriv ψ) (iteratedDeriv 2 ψ t) t := by
  rw [show iteratedDeriv 2 ψ t = deriv (deriv ψ) t by rw [iteratedDeriv_succ, iteratedDeriv_one]]
  simpa [iteratedDeriv_one] using ((hψ.differentiable_iteratedDeriv 1 (by norm_num)) t).hasDerivAt

private lemma coordComposite_derivs {d : ℕ} {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) (i : Fin d) :
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ ψ (u i + 1 / 2)
    ContDiff ℝ 3 g ∧
      (∀ u v, fderiv ℝ g u v = deriv ψ (u i + 1 / 2) * v i) ∧
      (∀ u v w, iteratedFDeriv ℝ 2 g u ![v, w] = iteratedDeriv 2 ψ (u i + 1 / 2) * v i * w i) ∧
      (∀ u v w z, iteratedFDeriv ℝ 3 g u ![v, w, z] =
        iteratedDeriv 3 ψ (u i + 1 / 2) * v i * w i * z i) := by
  intro g
  let e : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := coordProjCLM i
  have h0 : ∀ u, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ x i + 1 / 2) e u := fun u ↦
    e.hasFDerivAt.add_const (1 / 2 : ℝ)
  have h1 : ∀ u, HasFDerivAt g (deriv ψ (u i + 1 / 2) • e) u := fun u ↦
    ((hψ.differentiable (by norm_num) (u i + 1 / 2)).hasDerivAt).comp_hasFDerivAt u (h0 u)
  have hf1 : fderiv ℝ g = fun u ↦ deriv ψ (u i + 1 / 2) • e := funext fun u ↦ (h1 u).fderiv
  have h2 : ∀ u, HasFDerivAt (fderiv ℝ g)
      ((iteratedDeriv 2 ψ (u i + 1 / 2) • e).smulRight e) u := fun u ↦ by
    rw [hf1]; exact HasFDerivAt.smul_const
      ((hasDerivAt_deriv_of_contDiff3 hψ (u i + 1 / 2)).comp_hasFDerivAt u (h0 u)) e
  have hf2 : fderiv ℝ (fderiv ℝ g) = fun u ↦ iteratedDeriv 2 ψ (u i + 1 / 2) • (e.smulRight e) :=
    funext fun u ↦ by rw [(h2 u).fderiv]; ext v w; simp [mul_assoc]
  have h3 : ∀ u, HasFDerivAt (fderiv ℝ (fderiv ℝ g))
      ((iteratedDeriv 3 ψ (u i + 1 / 2) • e).smulRight (e.smulRight e)) u := fun u ↦ by
    rw [hf2]
    exact ((hasDerivAt_iteratedDeriv_two_of_contDiff3 hψ (u i + 1 / 2)).comp_hasFDerivAt u
      (h0 u)).smul_const (e.smulRight e)
  refine ⟨hψ.comp (e.contDiff.add contDiff_const), fun u v ↦ ?_, fun u v w ↦ ?_, fun u v w z ↦ ?_⟩
  · rw [(h1 u).fderiv]; rfl
  · rw [← iteratedFDerivWithin_univ,
      iteratedFDerivWithin_two_apply' g uniqueDiffOn_univ (Set.mem_univ u) v w,
      fderivWithin_univ, fderivWithin_univ, (h2 u).fderiv]; rfl
  · change iteratedFDeriv ℝ (2 + 1) g u ![v, w, z] = _
    rw [iteratedFDeriv_succ_apply_right,
      show (Fin.init (![v, w, z] : Fin 3 → EuclideanSpace ℝ (Fin d))) = ![v, w] by
        ext k; fin_cases k <;> rfl,
      show (![v, w, z] : Fin 3 → EuclideanSpace ℝ (Fin d)) (Fin.last 2) = z from rfl,
      ← iteratedFDerivWithin_univ,
      iteratedFDerivWithin_two_apply' (fderiv ℝ g) uniqueDiffOn_univ (Set.mem_univ u) v w,
      fderivWithin_univ, fderivWithin_univ, (h3 u).fderiv]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
    exact (mul_assoc _ _ _).symm

/-- Shifted global $C^3(\mathbb{R}^d)$ extension of a separable strictly convex phase on `[0, 1]^d`
to `[-1/2, 1/2]^d` (and `[-1, 1]^d`), inheriting uniform `HasBoundedC3NormOnUnitCube`,
`HasNonzeroGaussianCurvatureOnUnitCube`, and `HasDefiniteHessianOnUnitCube`. -/
theorem extendSeparableDefiniteC3_shifted_unitCube_props {d : ℕ}
    {U : Fin d → Set ℝ} (hU : ∀ i, IsOpen (U i)) (hsub : ∀ i, Set.Icc (0 : ℝ) 1 ⊆ U i)
    {φ : Fin d → ℝ → ℝ} (hφ : ∀ i, ContDiffOn ℝ 3 (φ i) (U i))
    {c₀ C₀ M₃ M₀ : ℝ} (hc₀ : 0 < c₀) (hC₀ : c₀ ≤ C₀) (hM₃ : 0 ≤ M₃) (hM₀ : 0 ≤ M₀)
    (hcurv : ∀ i : Fin d, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |φ i t| ≤ M₀ ∧ |deriv (φ i) t| ≤ M₀ ∧
        c₀ ≤ iteratedDeriv 2 (φ i) t ∧ iteratedDeriv 2 (φ i) t ≤ C₀ ∧
        |iteratedDeriv 3 (φ i) t| ≤ M₃) :
    let Ψ_shift : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun u ↦ extendSeparableDefiniteC3 φ c₀ M₃
        (affineFreqMap (WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ 1) u)
    let B₂ : ℝ := C₀ + c₀ / 2
    let B₁ : ℝ := M₀ + 2 * B₂
    let B₀ : ℝ := M₀ + 2 * B₁
    let M_unif : ℝ := (d : ℝ) * max (max B₀ B₁) (max B₂ (64 * M₃))
    let K_unif : ℝ := max 1 ((2 / c₀) ^ d)
    ContDiff ℝ 3 Ψ_shift ∧
      HasBoundedC3NormOnUnitCube d Ψ_shift M_unif ∧
      HasNonzeroGaussianCurvatureOnUnitCube d Ψ_shift K_unif ∧
      HasDefiniteHessianOnUnitCube d Ψ_shift := by
  intro Ψ_shift B₂ B₁ B₀ M_unif K_unif
  let ψ : Fin d → ℝ → ℝ := fun i ↦ extendDefiniteC3 (φ i) c₀ M₃
  have hψ_spec : ∀ i : Fin d, ContDiff ℝ 3 (ψ i) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        ψ i t = φ i t ∧ deriv (ψ i) t = deriv (φ i) t ∧
          iteratedDeriv 2 (ψ i) t = iteratedDeriv 2 (φ i) t ∧
          iteratedDeriv 3 (ψ i) t = iteratedDeriv 3 (φ i) t) ∧
      (∀ t : ℝ, c₀ / 2 ≤ iteratedDeriv 2 (ψ i) t ∧ iteratedDeriv 2 (ψ i) t ≤ C₀ + c₀ / 2 ∧
        |iteratedDeriv 3 (ψ i) t| ≤ 64 * M₃) := fun i ↦
    extendDefiniteC3_spec (hU i) (hsub i) (hφ i) hc₀ hM₃ fun t ht ↦
      ⟨(hcurv i t ht).2.2.1, (hcurv i t ht).2.2.2.1, (hcurv i t ht).2.2.2.2⟩
  have hB₂_nn : 0 ≤ B₂ := by dsimp [B₂]; linarith
  have hB₁_nn : 0 ≤ B₁ := by dsimp [B₁]; linarith
  have hB₀_nn : 0 ≤ B₀ := by dsimp [B₀]; linarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hψ_bds : ∀ (i : Fin d) (t : ℝ), |t| ≤ 2 →
      |ψ i t| ≤ B₀ ∧ |deriv (ψ i) t| ≤ B₁ ∧
        |iteratedDeriv 2 (ψ i) t| ≤ B₂ ∧ |iteratedDeriv 3 (ψ i) t| ≤ 64 * M₃ := by
    intro i t ht
    obtain ⟨hsm_i, hmatch_i, hglob_i⟩ := hψ_spec i
    have hd2_bd : ∀ s : ℝ, |iteratedDeriv 2 (ψ i) s| ≤ B₂ := fun s ↦ by
      have hs := hglob_i s; rw [abs_le]; exact ⟨by linarith, hs.2.1⟩
    have hd1_0 : |deriv (ψ i) 0| ≤ M₀ := by
      rw [(hmatch_i 0 h0_mem).2.1]; exact (hcurv i 0 h0_mem).2.1
    have hd1_bd : ∀ s : ℝ, |s| ≤ 2 → |deriv (ψ i) s| ≤ B₁ := fun s hs ↦ by
      have hmvt : |deriv (ψ i) s - deriv (ψ i) 0| ≤ B₂ * |s - 0| :=
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun x _ ↦ (hasDerivAt_deriv_of_contDiff3 hsm_i x).hasDerivWithinAt)
          (fun x _ ↦ by simpa [Real.norm_eq_abs] using hd2_bd x)
          convex_univ (Set.mem_univ 0) (Set.mem_univ s)
      rw [sub_zero] at hmvt
      have htri : |deriv (ψ i) s| ≤ |deriv (ψ i) s - deriv (ψ i) 0| + |deriv (ψ i) 0| := by
        calc |deriv (ψ i) s| = |(deriv (ψ i) s - deriv (ψ i) 0) + deriv (ψ i) 0| := by ring_nf
          _ ≤ |deriv (ψ i) s - deriv (ψ i) 0| + |deriv (ψ i) 0| := abs_add_le _ _
      dsimp [B₁]; nlinarith [abs_nonneg s]
    have h0_val : |ψ i 0| ≤ M₀ := by
      rw [(hmatch_i 0 h0_mem).1]; exact (hcurv i 0 h0_mem).1
    have h0_bd : |ψ i t| ≤ B₀ := by
      have ht_mem : t ∈ Set.Icc (-2 : ℝ) 2 := abs_le.1 ht
      have h0_in : (0 : ℝ) ∈ Set.Icc (-2 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
      have hmvt : |ψ i t - ψ i 0| ≤ B₁ * |t - 0| :=
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun x _ ↦ ((hsm_i.differentiable (by norm_num) x).hasDerivAt).hasDerivWithinAt)
          (fun x hx ↦ by simpa [Real.norm_eq_abs] using hd1_bd x (abs_le.2 hx))
          (convex_Icc (-2) 2) h0_in ht_mem
      rw [sub_zero] at hmvt
      have htri : |ψ i t| ≤ |ψ i t - ψ i 0| + |ψ i 0| := by
        calc |ψ i t| = |(ψ i t - ψ i 0) + ψ i 0| := by ring_nf
          _ ≤ |ψ i t - ψ i 0| + |ψ i 0| := abs_add_le _ _
      dsimp [B₀]; nlinarith [abs_nonneg t]
    exact ⟨h0_bd, hd1_bd t ht, hd2_bd t, (hglob_i t).2.2⟩
  let g : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i u ↦ ψ i (u i + 1 / 2)
  have hΨ_eq : Ψ_shift = fun u ↦ ∑ i : Fin d, g i u := by
    ext u; dsimp [Ψ_shift, extendSeparableDefiniteC3, g, ψ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [affineFreqMap_apply]; simp [add_comm]
  have hΨ_eq' : Ψ_shift = ∑ i : Fin d, g i := by
    ext u; rw [Finset.sum_apply]; exact congrFun hΨ_eq u
  have hg_props : ∀ i : Fin d, ContDiff ℝ 3 (g i) ∧
      (∀ u v, fderiv ℝ (g i) u v = deriv (ψ i) (u i + 1 / 2) * v i) ∧
      (∀ u v w, iteratedFDeriv ℝ 2 (g i) u ![v, w] =
        iteratedDeriv 2 (ψ i) (u i + 1 / 2) * v i * w i) ∧
      (∀ u v w z, iteratedFDeriv ℝ 3 (g i) u ![v, w, z] =
        iteratedDeriv 3 (ψ i) (u i + 1 / 2) * v i * w i * z i) := fun i ↦
    coordComposite_derivs (hψ_spec i).1 i
  have hΨ_cd : ContDiff ℝ 3 Ψ_shift := by rw [hΨ_eq]; exact ContDiff.sum fun i _ ↦ (hg_props i).1
  have hΨ_f1 : ∀ u v, fderiv ℝ Ψ_shift u v = ∑ i : Fin d, deriv (ψ i) (u i + 1 / 2) * v i := by
    intro u v
    rw [hΨ_eq', fderiv_sum (u := Finset.univ) fun i _ ↦
      (hg_props i).1.differentiable (by norm_num) u, sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ (hg_props i).2.1 u v
  have hΨ_f2 : ∀ u v w, iteratedFDeriv ℝ 2 Ψ_shift u ![v, w] =
      ∑ i : Fin d, iteratedDeriv 2 (ψ i) (u i + 1 / 2) * v i * w i := by
    intro u v w
    rw [hΨ_eq, iteratedFDeriv_sum (u := Finset.univ) fun i _ ↦
      (hg_props i).1.of_le (by norm_num), Finset.sum_apply, sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ (hg_props i).2.2.1 u v w
  have hΨ_f3 : ∀ u v w z, iteratedFDeriv ℝ 3 Ψ_shift u ![v, w, z] =
      ∑ i : Fin d, iteratedDeriv 3 (ψ i) (u i + 1 / 2) * v i * w i * z i := by
    intro u v w z
    rw [hΨ_eq, iteratedFDeriv_sum (u := Finset.univ) fun i _ ↦ (hg_props i).1,
      Finset.sum_apply, sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ (hg_props i).2.2.2 u v w z
  let Bmax : ℝ := max (max B₀ B₁) (max B₂ (64 * M₃))
  have hBmax_nn : 0 ≤ Bmax := le_trans hB₀_nn (le_trans (le_max_left _ _) (le_max_left _ _))
  have hM_nn : 0 ≤ M_unif := mul_nonneg (Nat.cast_nonneg d) hBmax_nn
  have hcoord_le : ∀ (v : EuclideanSpace ℝ (Fin d)) (i : Fin d), |v i| ≤ ‖v‖ := fun v i ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
  have hC3_bd : HasBoundedC3NormOnUnitCube d Ψ_shift M_unif := by
    rw [hasBoundedC3NormOnUnitCube_iff_of_contDiff hΨ_cd]
    refine ⟨hM_nn, fun u hu ↦ ?_⟩
    have hu' := mem_unitFreqCube_iff_abs_le.1 hu
    have ht_le : ∀ i : Fin d, |u i + 1 / 2| ≤ 2 := fun i ↦ by
      have hi := abs_le.1 (hu' i); rw [abs_le]; constructor <;> linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hΨ_eq]
      calc |∑ i : Fin d, g i u| ≤ ∑ i : Fin d, |g i u| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin d, Bmax := Finset.sum_le_sum fun i _ ↦
            (hψ_bds i _ (ht_le i)).1.trans ((le_max_left _ _).trans (le_max_left _ _))
        _ = M_unif := by simp [M_unif, Bmax]
    · refine ContinuousLinearMap.opNorm_le_bound _ hM_nn fun v ↦ ?_
      rw [Real.norm_eq_abs, hΨ_f1]
      calc |∑ i : Fin d, deriv (ψ i) (u i + 1 / 2) * v i|
          ≤ ∑ i : Fin d, |deriv (ψ i) (u i + 1 / 2) * v i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin d, Bmax * ‖v‖ := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul]; exact mul_le_mul ((hψ_bds i _ (ht_le i)).2.1.trans
              ((le_max_right _ _).trans (le_max_left _ _))) (hcoord_le v i) (abs_nonneg _) hBmax_nn
        _ = M_unif * ‖v‖ := by simp [M_unif, Bmax, mul_assoc]
    · refine ContinuousMultilinearMap.opNorm_le_bound hM_nn fun m ↦ ?_
      have hm_eq : m = ![m 0, m 1] := by ext k; fin_cases k <;> rfl
      rw [hm_eq, Real.norm_eq_abs, hΨ_f2, Fin.prod_univ_two]
      calc |∑ i : Fin d, iteratedDeriv 2 (ψ i) (u i + 1 / 2) * m 0 i * m 1 i|
          ≤ ∑ i : Fin d, |iteratedDeriv 2 (ψ i) (u i + 1 / 2) * m 0 i * m 1 i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin d, Bmax * (‖m 0‖ * ‖m 1‖) := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul, abs_mul, ← mul_assoc]
            refine mul_le_mul ?_ (hcoord_le (m 1) i) (abs_nonneg _)
              (mul_nonneg hBmax_nn (norm_nonneg _))
            exact mul_le_mul ((hψ_bds i _ (ht_le i)).2.2.1.trans
              ((le_max_left _ _).trans (le_max_right _ _)))
              (hcoord_le (m 0) i) (abs_nonneg _) hBmax_nn
        _ = M_unif * (‖m 0‖ * ‖m 1‖) := by simp [M_unif, Bmax, mul_assoc]
    · refine ContinuousMultilinearMap.opNorm_le_bound hM_nn fun m ↦ ?_
      have hm_eq : m = ![m 0, m 1, m 2] := by ext k; fin_cases k <;> rfl
      rw [hm_eq, Real.norm_eq_abs, hΨ_f3, Fin.prod_univ_three]
      calc |∑ i : Fin d, iteratedDeriv 3 (ψ i) (u i + 1 / 2) * m 0 i * m 1 i * m 2 i|
          ≤ ∑ i : Fin d, |iteratedDeriv 3 (ψ i) (u i + 1 / 2) * m 0 i * m 1 i * m 2 i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin d, Bmax * (‖m 0‖ * ‖m 1‖ * ‖m 2‖) := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul, abs_mul, abs_mul, ← mul_assoc, ← mul_assoc]
            refine mul_le_mul ?_ (hcoord_le (m 2) i) (abs_nonneg _)
              (mul_nonneg (mul_nonneg hBmax_nn (norm_nonneg _)) (norm_nonneg _))
            refine mul_le_mul ?_ (hcoord_le (m 1) i) (abs_nonneg _)
              (mul_nonneg hBmax_nn (norm_nonneg _))
            exact mul_le_mul ((hψ_bds i _ (ht_le i)).2.2.2.trans
              ((le_max_right _ _).trans (le_max_right _ _)))
              (hcoord_le (m 0) i) (abs_nonneg _) hBmax_nn
        _ = M_unif * (‖m 0‖ * ‖m 1‖ * ‖m 2‖) := by simp [M_unif, Bmax, mul_assoc]
  have hhess : ∀ u ∈ unitFreqCube d, hypersurfaceHessianMatrix Ψ_shift u =
      Matrix.diagonal (fun i : Fin d ↦ iteratedDeriv 2 (ψ i) (u i + 1 / 2)) := by
    intro u hu
    rw [hypersurfaceHessianMatrix_eq_of_contDiffAt ((hΨ_cd.of_le (by norm_num)).contDiffAt) hu]
    ext i j; rw [Matrix.of_apply, hΨ_f2, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, PiLp.single_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hki : k = i
      · subst hki; simp [hij]
      · simp [hki]
  have hcurv_cube : HasNonzeroGaussianCurvatureOnUnitCube d Ψ_shift K_unif := by
    refine ⟨le_max_left 1 _, fun u hu ↦ ?_⟩
    rw [hhess u hu, Matrix.det_diagonal]
    have hprod_ge : (c₀ / 2) ^ d ≤ ∏ i : Fin d, iteratedDeriv 2 (ψ i) (u i + 1 / 2) := by
      have hgen : ∀ s : Finset (Fin d),
          (c₀ / 2) ^ s.card ≤ ∏ i ∈ s, iteratedDeriv 2 (ψ i) (u i + 1 / 2) := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
          rw [Finset.card_insert_of_notMem ha, pow_succ', Finset.prod_insert ha]
          exact mul_le_mul ((hψ_spec a).2.2 _).1 ih (by positivity)
            (le_trans (by positivity) ((hψ_spec a).2.2 _).1)
      simpa using hgen Finset.univ
    have hprod_nn : 0 ≤ ∏ i : Fin d, iteratedDeriv 2 (ψ i) (u i + 1 / 2) :=
      le_trans (by positivity) hprod_ge
    rw [abs_of_nonneg hprod_nn]
    have hinv_le : K_unif⁻¹ ≤ ((2 / c₀) ^ d)⁻¹ := inv_anti₀ (by positivity) (le_max_right 1 _)
    have hinv_eq : ((2 / c₀) ^ d)⁻¹ = (c₀ / 2) ^ d := by rw [div_pow, inv_div, div_pow]
    linarith
  have hdef_cube : HasDefiniteHessianOnUnitCube d Ψ_shift := by
    refine Or.inl fun u hu ↦ ?_
    rw [hhess u hu]
    exact Matrix.PosSemidef.diagonal fun i ↦ le_trans (by positivity) ((hψ_spec i).2.2 _).1
  exact ⟨hΨ_cd, hC3_bd, hcurv_cube, hdef_cube⟩

/-! ### Bourgain–Demeter unit-cube decoupling bridge for `graphExtension` -/

private lemma schwartz_finset_sum_l2_toReal {α : Type*} {d : ℕ} {p : ℝ} (hp1 : 1 ≤ p)
    (s : Finset α) (f : α → 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) :
    (eLpNorm ((∑ i ∈ s, f i : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) :
        EuclideanSpace ℝ (Fin (d + 1)) → ℂ) (ENNReal.ofReal p) volume).toReal ^ (2 : ℝ) ≤
      (s.card : ℝ) * ∑ i ∈ s,
        (eLpNorm (f i : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
          (ENNReal.ofReal p) volume).toReal ^ (2 : ℝ) := by
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp1
  have htriv := eLpNorm_finset_sum_le_sqrt_card_mul_l2 (μ := volume) hp_enn s
    (fun i x ↦ (f i : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x)
  have hcoe : ((∑ i ∈ s, f i : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) :
      EuclideanSpace ℝ (Fin (d + 1)) → ℂ) =
      fun x ↦ ∑ i ∈ s, (f i : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x := by ext x; simp
  have hfin : ∀ i ∈ s,
      eLpNorm (f i : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) (ENNReal.ofReal p) volume ≠ ⊤ :=
    fun i _ ↦ ((f i).memLp (ENNReal.ofReal p)).eLpNorm_ne_top
  have hne_top : ENNReal.ofReal (Real.sqrt (s.card : ℝ)) *
      (∑ i ∈ s, eLpNorm (fun x ↦ (f i : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x)
        (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.sum_ne_top.2 fun i hi ↦ ENNReal.rpow_ne_top_of_nonneg zero_le_two (hfin i hi)))
  have htoReal : (eLpNorm ((∑ i ∈ s, f i : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) :
      EuclideanSpace ℝ (Fin (d + 1)) → ℂ) (ENNReal.ofReal p) volume).toReal ≤
      (s.card : ℝ) ^ ((1 : ℝ) / 2) *
        (∑ i ∈ s, (eLpNorm (f i : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
          (ENNReal.ofReal p) volume).toReal ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
    rw [hcoe]
    have htr := ENNReal.toReal_mono hne_top htriv
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← ENNReal.toReal_rpow, ENNReal.toReal_sum
        (fun i hi ↦ ENNReal.rpow_ne_top_of_nonneg zero_le_two (hfin i hi))] at htr
    simpa [← ENNReal.toReal_rpow] using htr
  have h1 := Real.rpow_le_rpow ENNReal.toReal_nonneg htoReal zero_le_two
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)] at h1
  norm_num at h1; simpa only [Real.rpow_two] using h1

/-- **Global Schwartz decoupling over pairwise almost-disjoint cubes of side length `r ∈ (0, 1)`
(`R ≥ r⁻²`) in `[-1/2, 1/2]^d`** for any `C^3` definite-Hessian phase on `[-1, 1]^d`. -/
theorem decoupling_halfUnitCube_definite_C3_schwartz {ι : Type*} {d : ℕ} (hd : 1 ≤ d)
    {Ψ : EuclideanSpace ℝ (Fin d) → ℝ} {M K : ℝ}
    (hΨ_M : HasBoundedC3NormOnUnitCube d Ψ M)
    (hΨ_K : HasNonzeroGaussianCurvatureOnUnitCube d Ψ K)
    (hΨ_def : HasDefiniteHessianOnUnitCube d Ψ)
    {ε p : ℝ} (hε : 0 < ε) (hp2 : 2 ≤ p) (hp_hi : p ≤ 2 * ((d : ℝ) + 2) / (d : ℝ)) :
    ∃ C_dec : ℝ, 0 < C_dec ∧
      ∀ {r R : ℝ} (hr0 : 0 < r), r < 1 → ∀ (hR_ge : 1 / r ^ 2 ≤ R)
        (x₀ : EuclideanSpace ℝ (Fin (d + 1))) (S : Finset ι)
        (c : ι → EuclideanSpace ℝ (Fin d))
        (hsub : ∀ i ∈ S, hypersurfaceCube (c i) r ⊆
          {η : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, |η j| ≤ 1 / 2}),
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
          volume (hypersurfaceCube (c i) r ∩ hypersurfaceCube (c j) r) = 0) →
        ∀ (g : EuclideanSpace ℝ (Fin d) → ℂ)
          (hg : ∀ i ∈ S, IntegrableOn g (hypersurfaceCube (c i) r) volume),
        let hR : 0 < R := lt_of_lt_of_le (by positivity) hR_ge
        let f : {i // i ∈ S} → 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ) := fun i ↦
          graphExtensionSchwartz Ψ (hypersurfaceCube (c i.1) r) g (ballEnvelope d hR x₀)
            (isBounded_hypersurfaceCube (c i.1) r)
            (isClosed_hypersurfaceCube (c i.1) r).measurableSet
            ((Metric.isBounded_iff_subset_closedBall (0 : ℝ)).2 ⟨M, fun _ ⟨η, hη, hval⟩ ↦ by
              rw [Metric.mem_closedBall, dist_zero_right, ← hval]
              exact (hΨ_M.2.2 η (mem_unitFreqCube_iff_abs_le.2 fun j ↦
                (hsub i.1 i.2 hη j).trans (by norm_num))).1⟩)
            ((hΨ_M.2.1.continuousOn.aemeasurable
              (isClosed_unitFreqCube d).measurableSet).mono_measure
              (Measure.restrict_mono (fun _ hη ↦ mem_unitFreqCube_iff_abs_le.2 fun j ↦
                (hsub i.1 i.2 hη j).trans (by norm_num)) le_rfl))
            (hg i.1 i.2)
        (eLpNorm (∑ i ∈ S.attach, (f i : EuclideanSpace ℝ (Fin (d + 1)) → ℂ))
          (ENNReal.ofReal p) volume).toReal ≤
          C_dec * r ^ (-2 * ε) *
            (∑ i ∈ S.attach, (eLpNorm (f i : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
              (ENNReal.ofReal p) volume).toReal ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
  let A : ℝ := max 3 (M + 1)
  have hA_ge1 : 1 ≤ A := le_trans (by norm_num) (le_max_left 3 _)
  have hM_nn : 0 ≤ M := hΨ_M.1
  obtain ⟨C_dim, _hC_dim, hBD1⟩ := bourgainDemeter_definite_hypersurface_l2_toReal hd
  obtain ⟨C_bd, hC_bd, hBD2⟩ := hBD1 ε p M A hε hp2 hp_hi hM_nn hA_ge1
  refine ⟨C_bd * K ^ C_dim * ((2 : ℝ) ^ d) ^ ((1 : ℝ) / 2),
    mul_pos (mul_pos hC_bd (Real.rpow_pos_of_pos (by linarith [hΨ_K.1]) _))
      (Real.rpow_pos_of_pos (by positivity) _), ?_⟩
  intro r R hr0 hr1 hR_ge x₀ S c hsub hdisj g hg hR f
  let δ : ℝ := r ^ 2
  have hδ0 : 0 < δ := sq_pos_of_pos hr0
  have hδ1 : δ < 1 := by simpa [δ] using pow_lt_pow_left₀ hr1 hr0.le two_ne_zero
  have hsqrt_δ : Real.sqrt δ = r := Real.sqrt_sq hr0.le
  have h1R_le_δ : 1 / R ≤ δ := by rw [one_div] at hR_ge ⊢; exact inv_le_of_inv_le₀ hδ0 hR_ge
  have h1R_le_r : 1 / R ≤ r := by nlinarith [sq_nonneg r]
  let 𝓣 : Finset (EuclideanSpace ℝ (Fin d)) := hypersurfaceGridTiling d r
  have h𝓣 : IsHypersurfaceCubeTiling d (Real.sqrt δ) 𝓣 := by
    rw [hsqrt_δ]; exact isHypersurfaceCubeTiling_hypersurfaceGridTiling d hr0 hr1.le
  have hcover_c : ∀ i : {i // i ∈ S}, ∃ c' ∈ 𝓣, c i.1 ∈ hypersurfaceCube c' r := by
    intro i
    have hci_mem : c i.1 ∈ hypersurfaceCube (c i.1) r := fun j ↦ by simp; linarith
    have hci_unit : c i.1 ∈ unitFreqCube d :=
      mem_unitFreqCube_iff_abs_le.2 fun j ↦ (hsub i.1 i.2 hci_mem j).trans (by norm_num)
    have hcov := h𝓣.2.1 hci_unit
    rw [hsqrt_δ, Set.mem_iUnion] at hcov; rcases hcov with ⟨c', hc'⟩
    rw [Set.mem_iUnion] at hc'; rcases hc' with ⟨hc'T, hc'm⟩; exact ⟨c', hc'T, hc'm⟩
  choose projC hπ_mem hπ_cube using hcover_c
  let F_tile : EuclideanSpace ℝ (Fin d) → 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ) :=
    fun c' ↦ ∑ i ∈ S.attach.filter (fun i ↦ projC i = c'), f i
  have hsupp : IsHypersurfaceDecouplingSupported Ψ δ A 𝓣 F_tile := by
    intro c' hc' ζ hζ
    have hts_sum : tsupport (𝓕 (F_tile c' : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) ⊆
        ⋃ i ∈ S.attach.filter (fun i ↦ projC i = c'),
          tsupport (𝓕 (f i : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) := by
      have hcoe : (𝓕 (F_tile c' : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) =
          ∑ i ∈ S.attach.filter (fun i ↦ projC i = c'),
            𝓕 (f i : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) := by
        classical
        ext ξ; rw [← SchwartzMap.fourier_coe]
        dsimp [F_tile]
        induction S.attach.filter (fun i ↦ projC i = c') using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, FourierTransform.fourier_add, add_apply,
            Finset.sum_insert ha, Pi.add_apply, ih, SchwartzMap.fourier_coe]
      rw [hcoe]
      intro z hz
      by_contra hnot
      simp only [Set.mem_iUnion, exists_prop, not_exists, not_and] at hnot
      have hev : ∀ i ∈ S.attach.filter (fun i ↦ projC i = c'),
          (𝓕 (f i : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) =ᶠ[𝓝 z] 0 :=
        fun i hi ↦ notMem_tsupport_iff_eventuallyEq.1 (hnot i hi)
      have hsum_ev : (∑ i ∈ S.attach.filter (fun i ↦ projC i = c'),
          𝓕 (f i : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) =ᶠ[𝓝 z] 0 := by
        have hall : ∀ᶠ w in 𝓝 z, ∀ i ∈ S.attach.filter (fun i ↦ projC i = c'),
            𝓕 (f i : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) w = 0 :=
          (eventually_all_finset _).2 hev
        filter_upwards [hall] with w hw
        simp only [Finset.sum_apply]; exact Finset.sum_eq_zero fun i hi ↦ hw i hi
      exact absurd hz (notMem_tsupport_iff_eventuallyEq.2 hsum_ev)
    rcases Set.mem_iUnion.1 (hts_sum hζ) with ⟨i, hi⟩
    rcases Set.mem_iUnion.1 hi with ⟨hi_filt, hζ_i⟩
    have hπ_eq : projC i = c' := (Finset.mem_filter.1 hi_filt).2
    have hball_nbhd := tsupport_fourier_graphExtensionSchwartz_ballEnvelope_subset
      (ψ := Ψ) (Q := hypersurfaceCube (c i.1) r) (g := g) hR x₀ _ _ _ _ _ hζ_i
    rcases hball_nbhd with ⟨η, hη_Q, hdist_lt⟩
    have hdist : ‖ζ - joinLast η (Ψ η)‖ ≤ 1 / (4 * R) := hdist_lt.le
    let ζ' : EuclideanSpace ℝ (Fin d) := hypersurfaceHorizProj ζ
    have hdiff_η : ‖ζ' - η‖ ≤ 1 / (4 * R) := by
      have h1 : ‖(splitLast ζ).1 - η‖ ≤ ‖ζ - joinLast η (Ψ η)‖ := by
        have hsq : ‖(splitLast ζ).1 - η‖ ^ 2 ≤ ‖ζ - joinLast η (Ψ η)‖ ^ 2 := by
          have hsp : splitLast (ζ - joinLast η (Ψ η)) =
              ((splitLast ζ).1 - η, (splitLast ζ).2 - Ψ η) := by
            ext k
            · simp [splitLast_fst_apply, joinLast_castSucc]
            · simp [splitLast_snd, joinLast_last]
          have hnorm_sp := norm_sq_splitLast (ζ - joinLast η (Ψ η))
          rw [hsp] at hnorm_sp
          linarith [sq_nonneg ((splitLast ζ).2 - Ψ η)]
        exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)
      have hζ'_eq : (splitLast ζ).1 = ζ' := by
        ext k; rw [splitLast_fst_apply]; rfl
      rw [hζ'_eq] at h1
      exact h1.trans hdist
    have hcoord_diff : ∀ j : Fin d, |ζ' j - η j| ≤ r / 4 := fun j ↦ by
      have hj : |ζ' j - η j| ≤ ‖ζ' - η‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (ζ' - η) j
      have hr4 : 1 / (4 * R) ≤ r / 4 := by
        calc 1 / (4 * R) = (1 / R) / 4 := by ring
          _ ≤ r / 4 := div_le_div_of_nonneg_right h1R_le_r (by norm_num)
      linarith
    have hζ'_unit : ζ' ∈ unitFreqCube d := by
      rw [mem_unitFreqCube_iff_abs_le]
      intro j
      have hcd := abs_le.1 (hcoord_diff j)
      have hηb := abs_le.1 (hsub i.1 i.2 hη_Q j)
      rw [abs_le]; constructor <;> linarith
    have hζ'_cube : ζ' ∈ hypersurfaceCube c' (A * Real.sqrt δ) := by
      rw [hsqrt_δ, mem_hypersurfaceCube_iff]
      intro j
      have h1 := hcoord_diff j
      have h2 : |η j - c i.1 j| ≤ r / 2 := hη_Q j
      have h3 : |c i.1 j - c' j| ≤ r / 2 := hπ_eq ▸ hπ_cube i j
      have htri : |ζ' j - c' j| ≤ |ζ' j - η j| + |η j - c i.1 j| + |c i.1 j - c' j| := by
        calc |ζ' j - c' j| = |(ζ' j - η j) + (η j - c i.1 j) + (c i.1 j - c' j)| := by ring_nf
          _ ≤ |(ζ' j - η j) + (η j - c i.1 j)| + |c i.1 j - c' j| := abs_add_le _ _
          _ ≤ |ζ' j - η j| + |η j - c i.1 j| + |c i.1 j - c' j| := by
              linarith [abs_add_le (ζ' j - η j) (η j - c i.1 j)]
      have hA3 : (3 : ℝ) ≤ A := le_max_left 3 (M + 1)
      have hAr : (3 : ℝ) * r / 2 ≤ A * r / 2 := by nlinarith [hr0]
      linarith
    have hη_unit : η ∈ unitFreqCube d :=
      mem_unitFreqCube_iff_abs_le.2 fun j ↦ (hsub i.1 i.2 hη_Q j).trans (by norm_num)
    have hΨ_lip : |Ψ ζ' - Ψ η| ≤ M * ‖ζ' - η‖ := by
      have hfd : ∀ x ∈ unitFreqCube d,
          HasFDerivWithinAt Ψ (fderivWithin ℝ Ψ (unitFreqCube d) x) (unitFreqCube d) x :=
        fun x hx ↦ ((hΨ_M.2.1.differentiableOn (by norm_num) x hx).hasFDerivWithinAt)
      exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hfd
        (fun x hx ↦ (hΨ_M.2.2 x hx).2.1) (convex_unitFreqCube d) hη_unit hζ'_unit
    have hvert : |ζ (Fin.last d) - Ψ ζ'| ≤ A * δ := by
      have hlast_dist : |ζ (Fin.last d) - Ψ η| ≤ 1 / (4 * R) := by
        have hsq : |ζ (Fin.last d) - Ψ η| ^ 2 ≤ ‖ζ - joinLast η (Ψ η)‖ ^ 2 := by
          have hsp : splitLast (ζ - joinLast η (Ψ η)) =
              ((splitLast ζ).1 - η, ζ (Fin.last d) - Ψ η) := by
            ext k
            · simp [splitLast_fst_apply, joinLast_castSucc]
            · simp [splitLast_snd, joinLast_last]
          have hnorm_sp := norm_sq_splitLast (ζ - joinLast η (Ψ η))
          rw [hsp] at hnorm_sp
          linarith [sq_nonneg ‖(splitLast ζ).1 - η‖, sq_abs (ζ (Fin.last d) - Ψ η)]
        exact (nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)).trans hdist
      have htri : |ζ (Fin.last d) - Ψ ζ'| ≤ |ζ (Fin.last d) - Ψ η| + |Ψ η - Ψ ζ'| := by
        calc |ζ (Fin.last d) - Ψ ζ'| = |(ζ (Fin.last d) - Ψ η) + (Ψ η - Ψ ζ')| := by ring_nf
          _ ≤ |ζ (Fin.last d) - Ψ η| + |Ψ η - Ψ ζ'| := abs_add_le _ _
      rw [abs_sub_comm (Ψ η) (Ψ ζ')] at htri
      have hM1_le : M + 1 ≤ A := le_max_right 3 (M + 1)
      have h14 : 1 / (4 * R) ≤ δ :=
        (one_div_le_one_div_of_le hR (by linarith)).trans h1R_le_δ
      calc |ζ (Fin.last d) - Ψ ζ'| ≤ 1 / (4 * R) + M * (1 / (4 * R)) := by
            nlinarith [hΨ_lip, hdiff_η, hM_nn]
        _ = (M + 1) * (1 / (4 * R)) := by ring
        _ ≤ A * δ := mul_le_mul hM1_le h14 (by positivity) (by linarith)
    exact ⟨⟨hζ'_unit, hζ'_cube⟩, hvert⟩
  have hbd_apply := hBD2 K δ hΨ_K.1 hδ0 hδ1 Ψ hΨ_M hΨ_K hΨ_def 𝓣 h𝓣 F_tile hsupp
  have hsum_eq : (∑ c' ∈ 𝓣, (F_tile c' : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) =
      ∑ i ∈ S.attach, (f i : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) := by
    ext x; simp only [F_tile, Finset.sum_apply, sum_apply]
    exact Finset.sum_fiberwise_of_maps_to (fun i _ ↦ hπ_mem i) _
  have hfiber_card : ∀ c' ∈ 𝓣, (S.attach.filter (fun i ↦ projC i = c')).card ≤ 2 ^ d := by
    intro c' _
    let Fib := S.attach.filter (fun i ↦ projC i = c')
    have hsub_big : (⋃ i ∈ Fib, hypersurfaceCube (c i.1) r) ⊆ hypersurfaceCube c' (2 * r) := by
      refine Set.iUnion₂_subset fun i hi η hη j ↦ ?_
      have hπ_eq : projC i = c' := (Finset.mem_filter.1 hi).2
      have htri : |η j - c' j| ≤ |η j - c i.1 j| + |c i.1 j - c' j| := by
        calc |η j - c' j| = |(η j - c i.1 j) + (c i.1 j - c' j)| := by ring_nf
          _ ≤ |η j - c i.1 j| + |c i.1 j - c' j| := abs_add_le _ _
      linarith [hη j, hπ_eq ▸ hπ_cube i j]
    have hvol_eq : volume (⋃ i ∈ Fib, hypersurfaceCube (c i.1) r) =
        ∑ i ∈ Fib, volume (hypersurfaceCube (c i.1) r) := by
      refine measure_biUnion_finset₀ ?_ fun i _ ↦
        (isClosed_hypersurfaceCube (c i.1) r).measurableSet.nullMeasurableSet
      intro i hi j hj hij
      exact hdisj i.1 i.2 j.1 j.2 fun heq ↦ hij (Subtype.ext heq)
    have hvol_le : ENNReal.ofReal ((Fib.card : ℝ) * r ^ d) ≤ ENNReal.ofReal ((2 * r) ^ d) := by
      calc ENNReal.ofReal ((Fib.card : ℝ) * r ^ d)
          = ∑ i ∈ Fib, volume (hypersurfaceCube (c i.1) r) := by
            simp [volume_hypersurfaceCube _ hr0.le, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ = volume (⋃ i ∈ Fib, hypersurfaceCube (c i.1) r) := hvol_eq.symm
        _ ≤ volume (hypersurfaceCube c' (2 * r)) := measure_mono hsub_big
        _ = ENNReal.ofReal ((2 * r) ^ d) := volume_hypersurfaceCube c' (by positivity)
    have hreal_le : (Fib.card : ℝ) * r ^ d ≤ (2 * r) ^ d :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hvol_le
    rw [mul_pow] at hreal_le
    exact_mod_cast le_of_mul_le_mul_right hreal_le (pow_pos hr0 d)
  have htile_l2 : ∀ c' ∈ 𝓣,
      (eLpNorm (F_tile c' : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
        (ENNReal.ofReal p) volume).toReal ^ (2 : ℝ) ≤
      (2 : ℝ) ^ d * ∑ i ∈ S.attach.filter (fun i ↦ projC i = c'),
        (eLpNorm (f i : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
          (ENNReal.ofReal p) volume).toReal ^ (2 : ℝ) := by
    intro c' hc'
    have hsq := schwartz_finset_sum_l2_toReal (by linarith : 1 ≤ p)
      (S.attach.filter (fun i ↦ projC i = c')) f
    have hcard_real : ((S.attach.filter (fun i ↦ projC i = c')).card : ℝ) ≤ (2 : ℝ) ^ d := by
      exact_mod_cast hfiber_card c' hc'
    exact hsq.trans (mul_le_mul_of_nonneg_right hcard_real
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _))
  have hsum_l2 : ∑ c' ∈ 𝓣,
      (eLpNorm (F_tile c' : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
        (ENNReal.ofReal p) volume).toReal ^ (2 : ℝ) ≤
      (2 : ℝ) ^ d * ∑ i ∈ S.attach,
        (eLpNorm (f i : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
          (ENNReal.ofReal p) volume).toReal ^ (2 : ℝ) := by
    calc ∑ c' ∈ 𝓣, (eLpNorm (F_tile c' : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
          (ENNReal.ofReal p) volume).toReal ^ (2 : ℝ)
        ≤ ∑ c' ∈ 𝓣, (2 : ℝ) ^ d * ∑ i ∈ S.attach.filter (fun i ↦ projC i = c'),
            (eLpNorm (f i : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
              (ENNReal.ofReal p) volume).toReal ^ (2 : ℝ) := Finset.sum_le_sum htile_l2
      _ = (2 : ℝ) ^ d * ∑ c' ∈ 𝓣, ∑ i ∈ S.attach.filter (fun i ↦ projC i = c'),
            (eLpNorm (f i : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
              (ENNReal.ofReal p) volume).toReal ^ (2 : ℝ) := by rw [← Finset.mul_sum]
      _ = (2 : ℝ) ^ d * ∑ i ∈ S.attach,
            (eLpNorm (f i : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
              (ENNReal.ofReal p) volume).toReal ^ (2 : ℝ) := by
          congr 1; exact Finset.sum_fiberwise_of_maps_to (fun i _ ↦ hπ_mem i) _
  have hδ_pow : δ ^ (-ε) = r ^ (-2 * ε) := by
    dsimp [δ]; rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le]; ring_nf
  have hrhs_rpow : (∑ c' ∈ 𝓣, (eLpNorm (F_tile c' : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
      (ENNReal.ofReal p) volume).toReal ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) ≤
      ((2 : ℝ) ^ d) ^ ((1 : ℝ) / 2) *
        (∑ i ∈ S.attach, (eLpNorm (f i : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
          (ENNReal.ofReal p) volume).toReal ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
    rw [← Real.mul_rpow (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)]
    exact Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _) hsum_l2 (by positivity)
  have hpref_nn : 0 ≤ C_bd * K ^ C_dim * r ^ (-2 * ε) :=
    mul_nonneg (mul_nonneg hC_bd.le (Real.rpow_nonneg (by linarith [hΨ_K.1]) _))
      (Real.rpow_nonneg hr0.le _)
  rw [← hsum_eq]
  calc (eLpNorm (∑ c' ∈ 𝓣, (F_tile c' : EuclideanSpace ℝ (Fin (d + 1)) → ℂ))
        (ENNReal.ofReal p) volume).toReal
      ≤ C_bd * K ^ C_dim * δ ^ (-ε) *
          (∑ c' ∈ 𝓣, (eLpNorm (F_tile c' : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
            (ENNReal.ofReal p) volume).toReal ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := hbd_apply
    _ ≤ C_bd * K ^ C_dim * r ^ (-2 * ε) *
          (((2 : ℝ) ^ d) ^ ((1 : ℝ) / 2) *
            (∑ i ∈ S.attach, (eLpNorm (f i : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
              (ENNReal.ofReal p) volume).toReal ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) := by
        rw [hδ_pow]; exact mul_le_mul_of_nonneg_left hrhs_rpow hpref_nn
    _ = C_bd * K ^ C_dim * ((2 : ℝ) ^ d) ^ ((1 : ℝ) / 2) * r ^ (-2 * ε) *
          (∑ i ∈ S.attach, (eLpNorm (f i : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
            (ENNReal.ofReal p) volume).toReal ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by ring

/-- **Bourgain–Demeter local ball-to-weight `ℓ²(L^p)` decoupling over `[0, 1]^d`** for any smooth
separable strictly convex phase `Φ(η) = ∑ i, φ i (η i)` with uniform bounds on `[0, 1]`. -/
theorem bourgainDemeter_unitCube_separable_smooth_decoupling {ι : Type*} {d : ℕ} (hd : 1 ≤ d)
    {U : Fin d → Set ℝ} (hU : ∀ i, IsOpen (U i)) (hsub : ∀ i, Set.Icc (0 : ℝ) 1 ⊆ U i)
    {φ : Fin d → ℝ → ℝ} (hφ : ∀ i, ContDiffOn ℝ 3 (φ i) (U i))
    {c₀ C₀ M₃ M₀ : ℝ} (hc₀ : 0 < c₀) (hC₀ : c₀ ≤ C₀) (hM₃ : 0 ≤ M₃) (hM₀ : 0 ≤ M₀)
    (hcurv : ∀ i : Fin d, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |φ i t| ≤ M₀ ∧ |deriv (φ i) t| ≤ M₀ ∧
        c₀ ≤ iteratedDeriv 2 (φ i) t ∧ iteratedDeriv 2 (φ i) t ≤ C₀ ∧
        |iteratedDeriv 3 (φ i) t| ≤ M₃)
    {ε p : ℝ} (hε : 0 < ε) (hp2 : 2 ≤ p) (hp_hi : p ≤ 2 * ((d : ℝ) + 2) / (d : ℝ)) :
    ∃ C_dec : ℝ, 0 < C_dec ∧
      ∀ {r R : ℝ}, 0 < r → r < 1 → 1 / r ^ 2 ≤ R →
        ∀ (x₀ : EuclideanSpace ℝ (Fin (d + 1))) (S : Finset ι)
          (c : ι → EuclideanSpace ℝ (Fin d)),
          (∀ i ∈ S, hypersurfaceCube (c i) r ⊆ unitCube01 d) →
          (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
            volume (hypersurfaceCube (c i) r ∩ hypersurfaceCube (c j) r) = 0) →
          ∀ (g : EuclideanSpace ℝ (Fin d) → ℂ),
            (∀ i ∈ S, IntegrableOn g (hypersurfaceCube (c i) r) volume) →
        eLpNorm (graphExtension (separablePhase φ) (⋃ i ∈ S, hypersurfaceCube (c i) r) g)
          (ENNReal.ofReal p) (volume.restrict (Metric.ball x₀ R)) ≤
          ENNReal.ofReal (C_dec * r ^ (-2 * ε)) *
            (∑ i ∈ S, eLpNorm (graphExtension (separablePhase φ) (hypersurfaceCube (c i) r) g)
              (ENNReal.ofReal p) (ballWeightMeasure (d + 1) x₀ R) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
  obtain ⟨hΨ_cd, hΨ_M, hΨ_K, hΨ_def⟩ :=
    extendSeparableDefiniteC3_shifted_unitCube_props hU hsub hφ hc₀ hC₀ hM₃ hM₀ hcurv
  obtain ⟨C_sch, hC_sch, hdec_sch⟩ :=
    decoupling_halfUnitCube_definite_C3_schwartz (ι := ι) hd hΨ_M hΨ_K hΨ_def hε hp2 hp_hi
  refine ⟨ballEnvelopeConst d * C_sch, mul_pos (ballEnvelopeConst_pos d) hC_sch, ?_⟩
  intro r R hr0 hr1 hR_ge x₀ S c hcube_sub hdisj g hg
  have hR : 0 < R := lt_of_lt_of_le (by positivity) hR_ge
  let a_sh : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
  let D_sh : Fin d → ℝ := fun _ ↦ 1
  have hD_nz : ∀ i : Fin d, D_sh i ≠ 0 := fun _ ↦ one_ne_zero
  let c_sh : ι → EuclideanSpace ℝ (Fin d) := fun i ↦ WithLp.toLp 2 fun j : Fin d ↦ c i j - 1 / 2
  have haff_eq_add : affineFreqMap a_sh D_sh = fun u ↦ a_sh + u := by
    ext u j; simp [affineFreqMap_apply, D_sh]
  have hcube_img : ∀ i : ι,
      affineFreqMap a_sh D_sh '' hypersurfaceCube (c_sh i) r = hypersurfaceCube (c i) r := by
    intro i; ext η; simp only [Set.mem_image, mem_hypersurfaceCube_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, rfl⟩ j
      have hsub_eq : affineFreqMap a_sh D_sh u j - c i j = u j - c_sh i j := by
        simp only [affineFreqMap_apply, a_sh, D_sh, c_sh]; ring
      rw [hsub_eq]; exact hu j
    · intro hη
      refine ⟨WithLp.toLp 2 fun j ↦ η j - 1 / 2, fun j ↦ ?_, ?_⟩
      · have hsub_eq : η j - 1 / 2 - c_sh i j = η j - c i j := by simp only [c_sh]; ring
        rw [hsub_eq]; exact hη j
      · ext j; simp only [affineFreqMap_apply, a_sh, D_sh]; ring
  have hsub_half : ∀ i ∈ S, hypersurfaceCube (c_sh i) r ⊆
      {u : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, |u j| ≤ 1 / 2} := by
    intro i hi u hu j
    have himg_u : affineFreqMap a_sh D_sh u ∈ hypersurfaceCube (c i) r := by
      rw [← hcube_img i]; exact ⟨u, hu, rfl⟩
    have h01 := hcube_sub i hi himg_u j
    simp only [affineFreqMap_apply, a_sh, D_sh, Set.mem_Icc] at h01
    rw [abs_le]; constructor <;> linarith
  have hmp_add : MeasurePreserving (affineFreqMap a_sh D_sh) volume volume := by
    rw [haff_eq_add]; exact measurePreserving_add_left volume a_sh
  have hemb_add : MeasurableEmbedding (affineFreqMap a_sh D_sh) := by
    rw [haff_eq_add]; exact (Homeomorph.addLeft a_sh).measurableEmbedding
  have hdisj_sh : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      volume (hypersurfaceCube (c_sh i) r ∩ hypersurfaceCube (c_sh j) r) = 0 := by
    intro i hi j hj hij
    have hpre := Set.preimage_image_eq
      (hypersurfaceCube (c_sh i) r ∩ hypersurfaceCube (c_sh j) r) hemb_add.injective
    rw [← hpre, Set.image_inter hemb_add.injective, hcube_img i, hcube_img j,
      hmp_add.measure_preimage
        ((isClosed_hypersurfaceCube (c i) r).measurableSet.inter
          (isClosed_hypersurfaceCube (c j) r).measurableSet).nullMeasurableSet]
    exact hdisj i hi j hj hij
  let g_sh : EuclideanSpace ℝ (Fin d) → ℂ := g ∘ affineFreqMap a_sh D_sh
  have hg_sh : ∀ i ∈ S, IntegrableOn g_sh (hypersurfaceCube (c_sh i) r) volume := by
    intro i hi
    have hmp_res := hmp_add.restrict_preimage_emb hemb_add (hypersurfaceCube (c i) r)
    rw [← hcube_img i, Set.preimage_image_eq _ hemb_add.injective] at hmp_res
    exact (hmp_res.integrable_comp_emb hemb_add).2 (by rw [hcube_img i]; exact hg i hi)
  let Ψ_shift : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun u ↦ extendSeparableDefiniteC3 φ c₀ M₃ (affineFreqMap a_sh D_sh u)
  have hΨ_shift_cd : ContDiff ℝ 3 Ψ_shift := hΨ_cd
  have hL_id : ∀ x : EuclideanSpace ℝ (Fin (d + 1)),
      affineSpaceEquiv D_sh hD_nz 0 (c := (1 : ℝ)) one_ne_zero x = x := by
    intro x; ext k
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · simp [affineSpaceEquiv_apply, affineSpaceMap_last]
    · simp [affineSpaceEquiv_apply, affineSpaceMap_castSucc, D_sh]
  have haff_eLp : ∀ (Q_orig Q_sh : Set (EuclideanSpace ℝ (Fin d)))
      (himg : affineFreqMap a_sh D_sh '' Q_sh = Q_orig)
      (hsub_Q : Q_orig ⊆ unitCube01 d) (hQ_meas : MeasurableSet Q_orig)
      (hQ_sh_meas : MeasurableSet Q_sh) (hg_Q : IntegrableOn g Q_orig volume)
      (hg_Q_sh : IntegrableOn g_sh Q_sh volume)
      (μ : Measure (EuclideanSpace ℝ (Fin (d + 1)))),
      eLpNorm (graphExtension (separablePhase φ) Q_orig g) (ENNReal.ofReal p) μ =
        eLpNorm (graphExtension Ψ_shift Q_sh g_sh) (ENNReal.ofReal p) μ := by
    intro Q_orig Q_sh himg hsub_Q hQ_meas hQ_sh_meas hg_Q hg_Q_sh μ
    have heq_on : graphExtension (separablePhase φ) Q_orig g =
        graphExtension (extendSeparableDefiniteC3 φ c₀ M₃) Q_orig g := by
      ext x; simp only [graphExtension_def]
      refine setIntegral_congr_fun hQ_meas fun η hη ↦ ?_
      rw [extendSeparableDefiniteC3_eqOn φ c₀ M₃ (hsub_Q hη)]
    have hnorm_eq : ∀ x, ‖graphExtension (separablePhase φ) Q_orig g x‖ =
        ‖graphExtension Ψ_shift Q_sh g_sh x‖ := by
      intro x
      rw [heq_on, ← himg, norm_graphExtension_affine (extendSeparableDefiniteC3 φ c₀ M₃)
        a_sh 0 D_sh hD_nz 0 one_ne_zero Q_sh g x, hL_id x]
      have hphase : (fun η ↦ (1 : ℝ) * (extendSeparableDefiniteC3 φ c₀ M₃
          (affineFreqMap a_sh D_sh η) - 0 -
            ∑ i : Fin d, (0 : EuclideanSpace ℝ (Fin d)) i * (D_sh i * η i))) = Ψ_shift := by
        ext u; simp [Ψ_shift]
      rw [hphase]; simp [D_sh, g_sh]
    refine eLpNorm_congr_norm_ae
      ((continuous_graphExtension (fun η hη ↦ by
        have hcd : ContinuousOn (separablePhase φ) (unitCube01 d) := by
          unfold separablePhase
          classical
          induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
          | empty => simp only [Finset.sum_empty]; exact continuousOn_const
          | @insert j s hj ih =>
            exact ((((hφ j).continuousOn.mono (hsub j)).comp
              (PiLp.continuous_apply 2 _ j).continuousOn
              fun _ h ↦ (mem_unitCube01_iff.1 h) j).add ih).congr
              fun u _ ↦ by simp only [Finset.sum_insert hj]; rfl
        exact hcd.mono hsub_Q η hη) hQ_meas hg_Q).aestronglyMeasurable)
      ((continuous_graphExtension hΨ_shift_cd.continuous.continuousOn
        hQ_sh_meas hg_Q_sh).aestronglyMeasurable)
      (ae_of_all _ hnorm_eq)
  have hunion_img : affineFreqMap a_sh D_sh '' (⋃ i ∈ S, hypersurfaceCube (c_sh i) r) =
      ⋃ i ∈ S, hypersurfaceCube (c i) r := by
    rw [Set.image_iUnion]; refine Set.iUnion_congr fun i ↦ ?_
    rw [Set.image_iUnion]; exact Set.iUnion_congr fun _ ↦ hcube_img i
  rw [haff_eLp (⋃ i ∈ S, hypersurfaceCube (c i) r)
    (⋃ i ∈ S, hypersurfaceCube (c_sh i) r) hunion_img
    (Set.iUnion₂_subset fun i hi ↦ hcube_sub i hi)
    (S.measurableSet_biUnion fun i _ ↦ (isClosed_hypersurfaceCube (c i) r).measurableSet)
    (S.measurableSet_biUnion fun i _ ↦ (isClosed_hypersurfaceCube (c_sh i) r).measurableSet)
    (integrableOn_finset_iUnion.2 fun i hi ↦ hg i hi)
    (integrableOn_finset_iUnion.2 fun i hi ↦ hg_sh i hi)
    (volume.restrict (Metric.ball x₀ R))]
  have hcube_bdd : ∀ i ∈ S, Bornology.IsBounded (hypersurfaceCube (c_sh i) r) := fun i _ ↦
    (Metric.isBounded_iff_subset_closedBall (c_sh i)).2 ⟨(d : ℝ) * (r / 2), fun u hu ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsq : ‖u - c_sh i‖ ^ 2 ≤ ((d : ℝ) * (r / 2)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ j : Fin d, ‖(u - c_sh i) j‖ ^ 2 ≤ ∑ _j : Fin d, (r / 2) ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ by
                rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hu j) 2
          _ = (d : ℝ) * (r / 2) ^ 2 := by simp
          _ ≤ ((d : ℝ) * (r / 2)) ^ 2 := by
              rcases Nat.eq_zero_or_pos d with rfl | hd_pos
              · simp
              · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd_pos
                nlinarith [sq_nonneg (r / 2)]
      exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using hsq)⟩
  have hψ_bdd : ∀ i ∈ S, Bornology.IsBounded (Ψ_shift '' hypersurfaceCube (c_sh i) r) := fun i hi ↦
    (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).2
      ⟨(d : ℝ) * max (max (M₀ + 2 * (M₀ + 2 * (C₀ + c₀ / 2)))
        (M₀ + 2 * (C₀ + c₀ / 2))) (max (C₀ + c₀ / 2) (64 * M₃)), by
      rintro _ ⟨u, hu, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      exact (hΨ_M.2.2 u (mem_unitFreqCube_iff_abs_le.2 fun j ↦
        (hsub_half i hi hu j).trans (by norm_num))).1⟩
  have hsch_raw := hdec_sch hr0 hr1 hR_ge x₀ S c_sh hsub_half hdisj_sh g_sh hg_sh
  let f_sh : {i // i ∈ S} → 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ) := fun i ↦
    graphExtensionSchwartz Ψ_shift (hypersurfaceCube (c_sh i.1) r) g_sh (ballEnvelope d hR x₀)
      (hcube_bdd i.1 i.2) (isClosed_hypersurfaceCube (c_sh i.1) r).measurableSet
      (hψ_bdd i.1 i.2) hΨ_shift_cd.continuous.aemeasurable (hg_sh i.1 i.2)
  change (eLpNorm (∑ i ∈ S.attach, (f_sh i : EuclideanSpace ℝ (Fin (d + 1)) → ℂ))
      (ENNReal.ofReal p) volume).toReal ≤
    C_sch * r ^ (-2 * ε) * (∑ i ∈ S.attach,
      (eLpNorm (f_sh i : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
        (ENNReal.ofReal p) volume).toReal ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) at hsch_raw
  have hsch_enn : eLpNorm (fun x ↦ ∑ i ∈ S.attach, (f_sh i : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x)
      (ENNReal.ofReal p) volume ≤
    ENNReal.ofReal (C_sch * r ^ (-2 * ε)) *
      (∑ i ∈ S.attach, eLpNorm (f_sh i : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
        (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
    have hcoe_f : (∑ i ∈ S.attach, (f_sh i : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) =
        ⇑(∑ i ∈ S.attach, f_sh i) := by ext x; simp
    have hfin_sum : eLpNorm (∑ i ∈ S.attach, (f_sh i : EuclideanSpace ℝ (Fin (d + 1)) → ℂ))
        (ENNReal.ofReal p) volume ≠ ⊤ := by
      rw [hcoe_f]; exact ((∑ i ∈ S.attach, f_sh i).memLp (ENNReal.ofReal p)).eLpNorm_ne_top
    have hfin_i : ∀ i ∈ S.attach,
        eLpNorm (f_sh i : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) (ENNReal.ofReal p) volume ≠ ⊤ :=
      fun i _ ↦ ((f_sh i).memLp (ENNReal.ofReal p)).eLpNorm_ne_top
    have hsum_fn : (fun x ↦ ∑ i ∈ S.attach, (f_sh i : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x) =
        ∑ i ∈ S.attach, (f_sh i : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) := by ext x; simp
    rw [hsum_fn, ← ENNReal.ofReal_toReal hfin_sum]
    refine (ENNReal.ofReal_le_ofReal hsch_raw).trans_eq ?_
    have hrpow_eq : ENNReal.ofReal ((∑ i ∈ S.attach,
        (eLpNorm (f_sh i : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
          (ENNReal.ofReal p) volume).toReal ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) =
        (∑ i ∈ S.attach, eLpNorm (f_sh i : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
          (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg
        (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)]
      refine congrArg (fun z : ℝ≥0∞ ↦ z ^ ((1 : ℝ) / 2)) ?_
      rw [ENNReal.ofReal_sum_of_nonneg (s := S.attach)
        fun i _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg zero_le_two,
        ENNReal.ofReal_toReal (hfin_i i hi)]
    rw [ENNReal.ofReal_mul (mul_nonneg hC_sch.le (Real.rpow_nonneg hr0.le _)), hrpow_eq]
  have hloc := eLpNorm_graphExtension_ball_le_of_schwartz_decoupling S
    hcube_bdd (fun i _ ↦ (isClosed_hypersurfaceCube (c_sh i) r).measurableSet)
    hdisj_sh hψ_bdd (fun i _ ↦ hΨ_shift_cd.continuous.aemeasurable)
    hg_sh (by linarith : 1 ≤ p) hR x₀ (mul_nonneg hC_sch.le (Real.rpow_nonneg hr0.le _)) hsch_enn
  refine hloc.trans_eq ?_; rw [← mul_assoc]; congr 2
  refine Finset.sum_congr rfl fun i hi ↦ ?_; congr 1
  exact (haff_eLp (hypersurfaceCube (c i) r) (hypersurfaceCube (c_sh i) r) (hcube_img i)
    (hcube_sub i hi) (isClosed_hypersurfaceCube (c i) r).measurableSet
    (isClosed_hypersurfaceCube (c_sh i) r).measurableSet (hg i hi) (hg_sh i hi)
    (ballWeightMeasure (d + 1) x₀ R)).symm

end SeparableUnitCube

end PaperLib.MeasureTheory
