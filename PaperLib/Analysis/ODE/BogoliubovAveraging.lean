/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.LinearAveraging

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Bogoliubov Averaging and Class-K Bounds under Uniform Zero Cesàro Mean

This module removes the exact bounded-primitive hypothesis from linear ODE averaging by building
Bogoliubov's moving-window approximate primitives and class-$\mathcal{K}$ envelopes directly from
uniform zero Cesàro mean (`ODE.HasUniformZeroMean`), matching the classical non-periodic averaging
theorem of Bogoliubov and Khalil (Theorem 10.4):

1. **Bogoliubov moving-window primitive (`ODE.exists_bogoliubov_primitive_on_Ici`)**: for any
   continuous bounded function `g` on `[0, ∞)` and window length `L > 0`, constructs a bounded
   `C¹` approximate primitive `B` on `[0, ∞)` with `|B s| ≤ L * max M 0` and
   `B'(s) = g s - L⁻¹ * ∫ r in s..(s + L), g r`.
2. **Class-K envelope of affine upper bounds (`ODE.exists_classK_of_inf_linear_bound`)**:
   given `a k > 0` with `a k → 0` and `b k ≥ 0`, constructs a canonical `ODE.IsClassK` function `κ`
   such that for every `ε > 0` there exists `k` with `a k + b k * ε ≤ κ ε`.
3. **Matrix averaging under uniform zero Cesàro mean**:
   - `Matrix.exists_classK_norm_inv_mulVec_sub_le`: for every `T ≥ 0`, produces a class-K bound
     `κ` with `‖Ψinv s *ᵥ x s - xbar s‖ ≤ κ ε * ‖xbar 0‖` on `[0, T / ε]`.
   - `Matrix.exists_eps_expDecay_of_hasUniformZeroMean` and
     `Matrix.exists_eps_expDecay_rescaled_of_hasUniformZeroMean`: when `Abar` is Hurwitz stable,
     transfers uniform exponential decay to both fast and original timescales under
     `ODE.HasUniformZeroMean` alone.

## Main declarations

* `ODE.exists_bogoliubov_primitive_on_Ici`
* `ODE.exists_classK_of_inf_linear_bound`
* `Matrix.exists_classK_norm_inv_mulVec_sub_le`
* `Matrix.exists_eps_expDecay_of_hasUniformZeroMean`
* `Matrix.exists_eps_expDecay_rescaled_of_hasUniformZeroMean`
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Matrix intervalIntegral

/-! ### 1. Bogoliubov Moving-Window Primitive and Class-K Envelope -/

namespace ODE

/-- **Bogoliubov moving-window approximate primitive on `[0, ∞)`**:
For any function `g : ℝ → ℝ` continuous and bounded by `M` on `[0, ∞)` and any window length
`L > 0`, there exists a continuous function `B : ℝ → ℝ` on `[0, ∞)` satisfying
`|B s| ≤ L * max M 0` and `B'(s) = g s - L⁻¹ * ∫ r in s..(s + L), g r` within `[0, ∞)`. -/
theorem exists_bogoliubov_primitive_on_Ici {g : ℝ → ℝ} {M L : ℝ}
    (hg_cont : ContinuousOn g (Ici 0)) (hg_bdd : ∀ s ∈ Ici (0 : ℝ), |g s| ≤ M) (hL : 0 < L) :
    ∃ B : ℝ → ℝ, ContinuousOn B (Ici 0) ∧
      (∀ s ∈ Ici (0 : ℝ), |B s| ≤ L * max M 0) ∧
      (∀ s ∈ Ici (0 : ℝ),
        HasDerivWithinAt B (g s - L⁻¹ * ∫ r in s..(s + L), g r) (Ici 0) s) := by
  let gtilde : ℝ → ℝ := fun r ↦ g (max r 0)
  have hgt_cont : Continuous gtilde :=
    hg_cont.comp_continuous (continuous_id.max continuous_const) fun r ↦ le_max_right r 0
  have hgt_eq : ∀ r ≥ (0 : ℝ), gtilde r = g r := fun r hr ↦ by simp [gtilde, max_eq_left hr]
  have hgt_bdd : ∀ r : ℝ, |gtilde r| ≤ max M 0 := fun r ↦
    (hg_bdd (max r 0) (le_max_right r 0)).trans (le_max_left M 0)
  let F : ℝ → ℝ := fun r ↦ ∫ τ in (0 : ℝ)..r, gtilde τ
  have hF_deriv : ∀ r : ℝ, HasDerivAt F (gtilde r) r := fun r ↦
    intervalIntegral.integral_hasDerivAt_right
      (hgt_cont.intervalIntegrable 0 r)
      (hgt_cont.stronglyMeasurableAtFilter volume (𝓝 r))
      hgt_cont.continuousAt
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun r ↦ (hF_deriv r).continuousAt
  let G : ℝ → ℝ := fun r ↦ ∫ u in (0 : ℝ)..r, F u
  have hG_deriv : ∀ r : ℝ, HasDerivAt G (F r) r := fun r ↦
    intervalIntegral.integral_hasDerivAt_right
      (hF_cont.intervalIntegrable 0 r)
      (hF_cont.stronglyMeasurableAtFilter volume (𝓝 r))
      hF_cont.continuousAt
  let B : ℝ → ℝ := fun s ↦ F s - L⁻¹ * (G (s + L) - G s)
  have hB_deriv_all : ∀ s : ℝ,
      HasDerivAt B (gtilde s - L⁻¹ * (F (s + L) - F s)) s := fun s ↦ by
    have hshift : HasDerivAt (fun r ↦ G (r + L)) (F (s + L)) s := by
      simpa only [Function.comp_def, id_eq, mul_one] using
        (hG_deriv (s + L)).comp s ((hasDerivAt_id s).add_const L)
    exact (hF_deriv s).sub ((hshift.sub (hG_deriv s)).const_mul L⁻¹)
  refine ⟨B, (continuous_iff_continuousAt.mpr fun s ↦ (hB_deriv_all s).continuousAt).continuousOn,
    fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have hG_diff : G (s + L) - G s = ∫ u in s..(s + L), F u :=
      intervalIntegral.integral_interval_sub_left
        (hF_cont.intervalIntegrable 0 (s + L)) (hF_cont.intervalIntegrable 0 s)
    have hB_int : B s = L⁻¹ * ∫ u in s..(s + L), (F s - F u) := by
      have hint_c : IntervalIntegrable (fun _ : ℝ ↦ F s) volume s (s + L) :=
        continuous_const.intervalIntegrable s (s + L)
      have hint_F : IntervalIntegrable F volume s (s + L) := hF_cont.intervalIntegrable s (s + L)
      rw [intervalIntegral.integral_sub hint_c hint_F, intervalIntegral.integral_const,
        add_sub_cancel_left, smul_eq_mul, mul_sub, inv_mul_cancel_left₀ hL.ne', ← hG_diff]
    rw [hB_int, abs_mul, abs_of_pos (inv_pos.mpr hL)]
    have hFu_bound : ∀ u ∈ uIoc s (s + L), ‖F s - F u‖ ≤ L * max M 0 := fun u hu ↦ by
      rw [uIoc_of_le (by linarith)] at hu
      have hdiff : F s - F u = -(∫ τ in s..u, gtilde τ) := by
        have h := intervalIntegral.integral_interval_sub_left (μ := volume)
          (hgt_cont.intervalIntegrable 0 u) (hgt_cont.intervalIntegrable 0 s)
        linarith
      rw [hdiff, norm_neg]
      have hnorm : ‖∫ τ in s..u, gtilde τ‖ ≤ max M 0 * |u - s| :=
        intervalIntegral.norm_integral_le_of_norm_le_const (C := max M 0) fun τ _ ↦ by
          simpa only [Real.norm_eq_abs] using hgt_bdd τ
      have habs : |u - s| ≤ L := by
        rw [abs_of_nonneg (by linarith [hu.1])]
        linarith [hu.2]
      calc ‖∫ τ in s..u, gtilde τ‖ ≤ max M 0 * |u - s| := hnorm
        _ ≤ max M 0 * L := mul_le_mul_of_nonneg_left habs (le_max_right M 0)
        _ = L * max M 0 := mul_comm _ _
    have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const hFu_bound
    rw [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hL] at hint_norm
    calc L⁻¹ * |∫ u in s..(s + L), (F s - F u)|
        ≤ L⁻¹ * (L * max M 0 * L) :=
          mul_le_mul_of_nonneg_left hint_norm (inv_pos.mpr hL).le
      _ = L * max M 0 := by field_simp [hL.ne']
  · have hF_diff : F (s + L) - F s = ∫ r in s..(s + L), g r := by
      rw [intervalIntegral.integral_interval_sub_left
        (hgt_cont.intervalIntegrable 0 (s + L)) (hgt_cont.intervalIntegrable 0 s)]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le (by linarith)] at hr
      exact hgt_eq r (hs.trans hr.1)
    have hd := (hB_deriv_all s).hasDerivWithinAt (s := Ici (0 : ℝ))
    rwa [hgt_eq s hs, hF_diff] at hd

/-- **Class-$\mathcal{K}$ envelope of affine upper bounds**:
Given `a : ℕ → ℝ` with `∀ k, 0 < a k` and `a k → 0`, and `b : ℕ → ℝ` with `∀ k, 0 ≤ b k`, there
exists a class-$\mathcal{K}$ function `κ : ℝ → ℝ` (`ODE.IsClassK κ`) such that for every `ε > 0`,
some index `k` satisfies `a k + b k * ε ≤ κ ε`. -/
theorem exists_classK_of_inf_linear_bound {a b : ℕ → ℝ} (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 ≤ b k)
    (ha_lim : Tendsto a atTop (𝓝 0)) :
    ∃ κ : ℝ → ℝ, IsClassK κ ∧ ∀ ε > (0 : ℝ), ∃ k : ℕ, a k + b k * ε ≤ κ ε := by
  let f : ℝ → ℝ := fun r ↦ if r ≤ 0 then 0 else sInf (Set.range fun k ↦ a k + b k * r)
  have hf_bdd : ∀ r ≥ (0 : ℝ), BddBelow (Set.range fun k ↦ a k + b k * r) := fun r hr ↦
    ⟨0, by rintro _ ⟨k, rfl⟩; exact add_nonneg (ha k).le (mul_nonneg (hb k) hr)⟩
  have hf_nonneg : ∀ r : ℝ, 0 ≤ f r := fun r ↦ by
    by_cases hr : r ≤ 0
    · simp [f, hr]
    · simp only [f, hr, ↓reduceIte]
      exact le_csInf (Set.range_nonempty _) (by
        rintro _ ⟨k, rfl⟩
        exact add_nonneg (ha k).le (mul_nonneg (hb k) (not_le.mp hr).le))
  have hf_le : ∀ (r : ℝ), 0 < r → ∀ k : ℕ, f r ≤ a k + b k * r := fun r hr k ↦ by
    simp only [f, hr.not_ge, ↓reduceIte]
    exact csInf_le (hf_bdd r hr.le) ⟨k, rfl⟩
  have hf_mono : Monotone f := fun x y hxy ↦ by
    by_cases hx : x ≤ 0
    · simp only [f, hx, ↓reduceIte]; exact hf_nonneg y
    · have hy : ¬ y ≤ 0 := fun h ↦ hx (hxy.trans h)
      simp only [f, hx, hy, ↓reduceIte]
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨k, rfl⟩
      exact (csInf_le (hf_bdd x (not_le.mp hx).le) ⟨k, rfl⟩).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left hxy (hb k)) _)
  have hf_tendsto : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro η hη
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp ha_lim (η / 2) (half_pos hη)
    have hak : a k < η / 2 := by
      have h := hk k le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_pos (ha k)] at h
      exact h
    refine ⟨(η / 2) / (b k + 1), div_pos (half_pos hη) (by linarith [hb k]), fun r hr hdist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hr] at hdist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf_nonneg r)]
    have hbk : b k * r < η / 2 := by
      have h1 : r * (b k + 1) < η / 2 := (lt_div_iff₀ (by linarith [hb k])).mp hdist
      nlinarith [hb k, hr]
    calc f r ≤ a k + b k * r := hf_le r hr k
      _ < η / 2 + η / 2 := add_lt_add hak hbk
      _ = η := add_halves η
  let g : ℝ → ℝ := fun r ↦ if r ≤ 0 then 0 else r⁻¹ * ∫ u in r..((2 : ℝ) * r), f u
  have hg_nonneg : ∀ r : ℝ, 0 ≤ g r := fun r ↦ by
    by_cases hr : r ≤ 0
    · simp [g, hr]
    · have hrpos : 0 < r := not_le.mp hr
      simp only [g, hr, ↓reduceIte]
      exact mul_nonneg (inv_nonneg.mpr hrpos.le)
        (intervalIntegral.integral_nonneg (by linarith) fun u _ ↦ hf_nonneg u)
  have hf_le_g : ∀ r > (0 : ℝ), f r ≤ g r := fun r hr ↦ by
    simp only [g, hr.not_ge, ↓reduceIte]
    have hint_c : IntervalIntegrable (fun _ : ℝ ↦ f r) volume r ((2 : ℝ) * r) :=
      continuous_const.intervalIntegrable r ((2 : ℝ) * r)
    have hint_f : IntervalIntegrable f volume r ((2 : ℝ) * r) :=
      hf_mono.intervalIntegrable
    have hle : ∫ _ in r..((2 : ℝ) * r), f r ≤ ∫ u in r..((2 : ℝ) * r), f u :=
      intervalIntegral.integral_mono_on (by linarith) hint_c hint_f fun u hu ↦ hf_mono hu.1
    rw [intervalIntegral.integral_const, show (2 : ℝ) * r - r = r by ring, smul_eq_mul] at hle
    calc f r = r⁻¹ * (r * f r) := by field_simp [hr.ne']
      _ ≤ r⁻¹ * ∫ u in r..((2 : ℝ) * r), f u := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hr).le
  have hg_le_f2 : ∀ r > (0 : ℝ), g r ≤ f ((2 : ℝ) * r) := fun r hr ↦ by
    simp only [g, hr.not_ge, ↓reduceIte]
    have hint_c : IntervalIntegrable (fun _ : ℝ ↦ f ((2 : ℝ) * r)) volume r ((2 : ℝ) * r) :=
      continuous_const.intervalIntegrable r ((2 : ℝ) * r)
    have hint_f : IntervalIntegrable f volume r ((2 : ℝ) * r) := hf_mono.intervalIntegrable
    have hle : ∫ u in r..((2 : ℝ) * r), f u ≤ ∫ _ in r..((2 : ℝ) * r), f ((2 : ℝ) * r) :=
      intervalIntegral.integral_mono_on (by linarith) hint_f hint_c fun u hu ↦ hf_mono hu.2
    rw [intervalIntegral.integral_const, show (2 : ℝ) * r - r = r by ring, smul_eq_mul] at hle
    calc r⁻¹ * ∫ u in r..((2 : ℝ) * r), f u
        ≤ r⁻¹ * (r * f ((2 : ℝ) * r)) := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hr).le
      _ = f ((2 : ℝ) * r) := by field_simp [hr.ne']
  have hg_mono : MonotoneOn g (Ici 0) := by
    intro x hx y hy hxy
    by_cases hx0 : x = 0
    · rw [hx0]; simp only [g, le_rfl, ↓reduceIte]; exact hg_nonneg y
    · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      have hypos : 0 < y := hxpos.trans_le hxy
      simp only [g, hxpos.not_ge, hypos.not_ge, ↓reduceIte]
      have hch_x : x⁻¹ * ∫ u in x..((2 : ℝ) * x), f u = ∫ s in (1 : ℝ)..2, f (x * s) := by
        have h := intervalIntegral.integral_comp_mul_left f (a := 1) (b := 2) hxpos.ne'
        rw [mul_one, mul_comm x 2, smul_eq_mul] at h
        exact h.symm
      have hch_y : y⁻¹ * ∫ u in y..((2 : ℝ) * y), f u = ∫ s in (1 : ℝ)..2, f (y * s) := by
        have h := intervalIntegral.integral_comp_mul_left f (a := 1) (b := 2) hypos.ne'
        rw [mul_one, mul_comm y 2, smul_eq_mul] at h
        exact h.symm
      rw [hch_x, hch_y]
      refine intervalIntegral.integral_mono_on (by norm_num)
        (hf_mono.comp (monotone_id.const_mul hxpos.le)).intervalIntegrable
        (hf_mono.comp (monotone_id.const_mul hypos.le)).intervalIntegrable fun s hs ↦ ?_
      exact hf_mono (mul_le_mul_of_nonneg_right hxy (by linarith [hs.1]))
  have hg_cont : ContinuousOn g (Ici 0) := by
    intro r hr
    by_cases hr0 : r = 0
    · subst hr0
      rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
      intro η hη
      obtain ⟨δ, hδ, hlim⟩ := Metric.tendsto_nhdsWithin_nhds.mp hf_tendsto η hη
      refine ⟨δ / 2, half_pos hδ, fun x hx hdist ↦ ?_⟩
      simp only [g, le_rfl, ↓reduceIte, Real.dist_eq, sub_zero, abs_of_nonneg (hg_nonneg x)]
      by_cases hx0 : x = 0
      · subst hx0; simpa [g] using hη
      · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
        rw [Real.dist_eq, sub_zero, abs_of_pos hxpos] at hdist
        have h2x : 0 < (2 : ℝ) * x := by positivity
        have h2d : dist ((2 : ℝ) * x) 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos h2x]; linarith
        have hf2 := hlim h2x h2d
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf_nonneg _)] at hf2
        exact (hg_le_f2 x hxpos).trans_lt hf2
    · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
      let F : ℝ → ℝ := fun u ↦ ∫ t in (0 : ℝ)..u, f t
      have hF_cont : Continuous F := by
        rw [continuous_iff_continuousAt]
        intro u
        refine Metric.continuousAt_iff.mpr fun η hη ↦ ?_
        let M : ℝ := f (|u| + 1) + 1
        have hMpos : 0 < M := by linarith [hf_nonneg (|u| + 1)]
        refine ⟨min 1 (η / M), lt_min one_pos (div_pos hη hMpos), fun v hv ↦ ?_⟩
        rw [Real.dist_eq] at hv ⊢
        have hv1 : |v - u| < 1 := hv.trans_le (min_le_left _ _)
        have hvM : |v - u| < η / M := hv.trans_le (min_le_right _ _)
        have hdiff : F v - F u = ∫ t in u..v, f t :=
          intervalIntegral.integral_interval_sub_left hf_mono.intervalIntegrable
            hf_mono.intervalIntegrable
        rw [hdiff]
        have hbound : ∀ t ∈ uIoc u v, ‖f t‖ ≤ M := fun t ht ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg t)]
          have ht_le : t ≤ |u| + 1 := by
            have hmem := uIoc_subset_uIcc ht
            rw [mem_uIcc] at hmem
            rcases hmem with ⟨_, htv⟩ | ⟨_, htu⟩
            · linarith [le_abs_self u, (abs_lt.mp hv1).2]
            · linarith [le_abs_self u]
          exact (hf_mono ht_le).trans (by linarith)
        have hint_n := intervalIntegral.norm_integral_le_of_norm_le_const hbound
        rw [Real.norm_eq_abs] at hint_n
        calc |∫ t in u..v, f t| ≤ M * |v - u| := hint_n
          _ < M * (η / M) := mul_lt_mul_of_pos_left hvM hMpos
          _ = η := mul_div_cancel₀ η hMpos.ne'
      have hcomb : ContinuousAt (fun x : ℝ ↦ x⁻¹ * (F ((2 : ℝ) * x) - F x)) r :=
        (continuousAt_inv₀ hrpos.ne').mul
          ((hF_cont.comp (continuous_const.mul continuous_id)).continuousAt.sub
            hF_cont.continuousAt)
      have hev : (fun x : ℝ ↦ x⁻¹ * (F ((2 : ℝ) * x) - F x)) =ᶠ[𝓝 r] g := by
        filter_upwards [Ioi_mem_nhds hrpos] with x hx
        simp only [g, hx.not_ge, ↓reduceIte]
        rw [intervalIntegral.integral_interval_sub_left
          (hf_mono.intervalIntegrable (a := 0) (b := (2 : ℝ) * x))
          (hf_mono.intervalIntegrable (a := 0) (b := x))]
      exact (hcomb.congr hev).continuousWithinAt
  let κ : ℝ → ℝ := fun r ↦ r + g r
  refine ⟨κ, ⟨continuousOn_id.add hg_cont, by simp [κ, g], fun x hx y hy hxy ↦
    add_lt_add_of_lt_of_le hxy (hg_mono hx hy hxy.le)⟩, fun ε hε ↦ ?_⟩
  have hlt : f ε < κ ε := by dsimp [κ]; linarith [hf_le_g ε hε]
  have hmem : ∃ y ∈ Set.range (fun k : ℕ ↦ a k + b k * ε), y < κ ε := by
    have h := hlt
    simp only [f, hε.not_ge, ↓reduceIte] at h
    exact exists_lt_of_csInf_lt (Set.range_nonempty _) h
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hmem
  exact ⟨k, hk.le⟩

end ODE

/-! ### 2. Matrix Averaging under Uniform Zero Cesàro Mean -/

namespace Matrix

section BogoliubovMatrixAveraging

variable {ι : Type*} [Fintype ι]

private lemma abs_conj_sub_le {A Abar : Matrix ι ι ℝ}
    {Ψ Ψinv : ℝ → Matrix ι ι ℝ} {MΨ MΨinv : ℝ}
    (hΨ_bdd : ∀ s ∈ Ici (0 : ℝ), ∀ i j, |Ψ s i j| ≤ MΨ)
    (hΨinv_bdd : ∀ s ∈ Ici (0 : ℝ), ∀ i j, |Ψinv s i j| ≤ MΨinv) {s : ℝ} (hs : s ∈ Ici (0 : ℝ))
    (i j : ι) :
    |(Ψinv s * A * Ψ s - Abar) i j| ≤
      (Fintype.card ι : ℝ) ^ 2 * max MΨinv 0 * (∑ u : ι, ∑ v : ι, |A u v| + 1) * max MΨ 0 +
        ∑ u : ι, ∑ v : ι, |Abar u v| := by
  have hA_le : ∀ a b, |A a b| ≤ ∑ u : ι, ∑ v : ι, |A u v| + 1 := fun a b ↦ by
    have h1 : |A a b| ≤ ∑ v : ι, |A a v| :=
      Finset.single_le_sum (f := fun v ↦ |A a v|) (fun v _ ↦ abs_nonneg _) (Finset.mem_univ b)
    have h2 : ∑ v : ι, |A a v| ≤ ∑ u : ι, ∑ v : ι, |A u v| :=
      Finset.single_le_sum (f := fun u ↦ ∑ v : ι, |A u v|)
        (fun u _ ↦ Finset.sum_nonneg fun v _ ↦ abs_nonneg _) (Finset.mem_univ a)
    linarith
  have hAbar_le : |Abar i j| ≤ ∑ u : ι, ∑ v : ι, |Abar u v| := by
    have h1 : |Abar i j| ≤ ∑ v : ι, |Abar i v| :=
      Finset.single_le_sum (f := fun v ↦ |Abar i v|) (fun v _ ↦ abs_nonneg _) (Finset.mem_univ j)
    exact h1.trans (Finset.single_le_sum (f := fun u ↦ ∑ v : ι, |Abar u v|)
      (fun u _ ↦ Finset.sum_nonneg fun v _ ↦ abs_nonneg _) (Finset.mem_univ i))
  have hprod : |(Ψinv s * A * Ψ s) i j| ≤
      (Fintype.card ι : ℝ) ^ 2 * max MΨinv 0 * (∑ u : ι, ∑ v : ι, |A u v| + 1) * max MΨ 0 := by
    have hmul_eq : (Ψinv s * A * Ψ s) i j =
        ∑ k : ι, ∑ l : ι, Ψinv s i l * A l k * Ψ s k j := by
      simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [hmul_eq]
    calc |∑ k : ι, ∑ l : ι, Ψinv s i l * A l k * Ψ s k j|
        ≤ ∑ k : ι, |∑ l : ι, Ψinv s i l * A l k * Ψ s k j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : ι, ∑ l : ι, |Ψinv s i l * A l k * Ψ s k j| :=
          Finset.sum_le_sum fun k _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : ι, ∑ _l : ι,
            max MΨinv 0 * (∑ u : ι, ∑ v : ι, |A u v| + 1) * max MΨ 0 := by
          refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul
            (mul_le_mul ((hΨinv_bdd s hs i l).trans (le_max_left _ _)) (hA_le l k)
              (abs_nonneg _) (le_max_right _ _))
            ((hΨ_bdd s hs k j).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
      _ = (Fintype.card ι : ℝ) ^ 2 * max MΨinv 0 *
            (∑ u : ι, ∑ v : ι, |A u v| + 1) * max MΨ 0 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  exact (abs_sub _ _).trans (add_le_add hprod hAbar_le)

variable [DecidableEq ι]

/-- **Matrix finite-horizon Bogoliubov averaging theorem (class-$\mathcal{K}$ bound)**:
Under uniform bounds on `Ψ`, `Ψinv` and entrywise uniform zero Cesàro mean
`ODE.HasUniformZeroMean (fun s ↦ (Ψinv s * A * Ψ s - Abar) i j)` on `[0, ∞)` (without requiring an
exact bounded primitive), for every `T ≥ 0` there exists a class-$\mathcal{K}$ function `κ`
(`ODE.IsClassK κ`) such that `‖Ψinv s *ᵥ x s - xbar s‖ ≤ κ ε * ‖xbar 0‖` for all `ε > 0` and
`s ∈ [0, T / ε]` whenever `x'(s) = (ε A + V s) *ᵥ x s`, `xbar'(s) = (ε Abar) *ᵥ xbar s`, and
`Ψinv 0 *ᵥ x 0 = xbar 0`. -/
theorem exists_classK_norm_inv_mulVec_sub_le {A Abar : Matrix ι ι ℝ}
    {V Ψ Ψinv : ℝ → Matrix ι ι ℝ} {MΨ MΨinv : ℝ}
    (hΨinv_cont : ContinuousOn Ψinv (Ici 0))
    (hΨ_deriv : ∀ s ∈ Ici (0 : ℝ), ∀ i j,
      HasDerivWithinAt (fun r ↦ Ψ r i j) ((V s * Ψ s) i j) (Ici 0) s)
    (hΨ_mul : ∀ s ∈ Ici (0 : ℝ), Ψ s * Ψinv s = 1)
    (hΨinv_mul : ∀ s ∈ Ici (0 : ℝ), Ψinv s * Ψ s = 1)
    (hΨ_bdd : ∀ s ∈ Ici (0 : ℝ), ∀ i j, |Ψ s i j| ≤ MΨ)
    (hΨinv_bdd : ∀ s ∈ Ici (0 : ℝ), ∀ i j, |Ψinv s i j| ≤ MΨinv)
    (havg : ∀ i j, ODE.HasUniformZeroMean (fun s ↦ (Ψinv s * A * Ψ s - Abar) i j))
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ κ : ℝ → ℝ, ODE.IsClassK κ ∧ ∀ ε > (0 : ℝ), ∀ x xbar : ℝ → ι → ℝ,
      ContinuousOn x (Ici 0) →
      (∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt x ((ε • A + V s) *ᵥ x s) (Ici 0) s) →
      ContinuousOn xbar (Ici 0) →
      (∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt xbar ((ε • Abar) *ᵥ xbar s) (Ici 0) s) →
      Ψinv 0 *ᵥ x 0 = xbar 0 →
      ∀ s ∈ Icc (0 : ℝ) (T / ε), ‖Ψinv s *ᵥ x s - xbar s‖ ≤ κ ε * ‖xbar 0‖ := by
  have hΨ_cont : ContinuousOn Ψ (Ici 0) :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j s hs ↦
      (hΨ_deriv s hs i j).continuousWithinAt
  have hfluct_cont : ContinuousOn (fun s ↦ Ψinv s * A * Ψ s - Abar) (Ici 0) :=
    ((hΨinv_cont.mul continuousOn_const).mul hΨ_cont).sub continuousOn_const
  let MΨ' : ℝ := (Fintype.card ι : ℝ) * max MΨ 0
  let MΨinv' : ℝ := (Fintype.card ι : ℝ) * max MΨinv 0
  let CM : ℝ := max MΨinv' 0 * ‖A.toMulVecCLM‖ * max MΨ' 0
  let C_η : ℝ := Real.exp (CM * T) * T * Real.exp (‖Abar.toMulVecCLM‖ * T)
  have hC_η_nonneg : 0 ≤ C_η := by positivity
  let Mg : ℝ := (Fintype.card ι : ℝ) ^ 2 * max MΨinv 0 *
      (∑ i : ι, ∑ j : ι, |A i j| + 1) * max MΨ 0 + ∑ i : ι, ∑ j : ι, |Abar i j|
  have hMg_bdd : ∀ s ∈ Ici (0 : ℝ), ∀ i j, |(Ψinv s * A * Ψ s - Abar) i j| ≤ Mg :=
    fun s hs i j ↦ abs_conj_sub_le hΨ_bdd hΨinv_bdd hs i j
  have hstep : ∀ k : ℕ, ∃ bk ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∀ x xbar : ℝ → ι → ℝ,
      ContinuousOn x (Ici 0) →
      (∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt x ((ε • A + V s) *ᵥ x s) (Ici 0) s) →
      ContinuousOn xbar (Ici 0) →
      (∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt xbar ((ε • Abar) *ᵥ xbar s) (Ici 0) s) →
      Ψinv 0 *ᵥ x 0 = xbar 0 →
      ∀ s ∈ Icc (0 : ℝ) (T / ε),
        ‖Ψinv s *ᵥ x s - xbar s‖ ≤ ((C_η + 1) / (k + 1 : ℝ) + bk * ε) * ‖xbar 0‖ := by
    intro k
    let η : ℝ := 1 / (k + 1 : ℝ)
    have hη_pos : 0 < η := by positivity
    let η_entry : ℝ := η / ((Fintype.card ι : ℝ) + 1)
    have hη_entry_pos : 0 < η_entry := by positivity
    have hL_each : ∀ p : ι × ι, ∃ L₀ > (0 : ℝ), ∀ L ≥ L₀, ∀ s₀ ≥ (0 : ℝ),
        |L⁻¹ * ∫ s in s₀..(s₀ + L), (Ψinv s * A * Ψ s - Abar) p.1 p.2| ≤ η_entry := fun p ↦
      havg p.1 p.2 η_entry hη_entry_pos
    choose L₀ hL₀_pos hL₀_bound using hL_each
    have hL_spec : ∃ L > (0 : ℝ), ∀ i j, ∀ s₀ ≥ (0 : ℝ),
        |L⁻¹ * ∫ s in s₀..(s₀ + L), (Ψinv s * A * Ψ s - Abar) i j| ≤ η_entry := by
      refine ⟨1 + ∑ p : ι × ι, L₀ p, by
        have hsum : 0 ≤ ∑ p : ι × ι, L₀ p := Finset.sum_nonneg fun p _ ↦ (hL₀_pos p).le
        linarith, fun i j s₀ hs₀ ↦ ?_⟩
      refine hL₀_bound (i, j) (1 + ∑ p : ι × ι, L₀ p) ?_ s₀ hs₀
      have hle : L₀ (i, j) ≤ ∑ p : ι × ι, L₀ p :=
        Finset.single_le_sum (fun p _ ↦ (hL₀_pos p).le) (Finset.mem_univ (i, j))
      linarith
    obtain ⟨Lw, hLw_pos, hLw_bound⟩ := hL_spec
    have hB_entry : ∀ i j, ∃ Bij : ℝ → ℝ, ContinuousOn Bij (Ici 0) ∧
        (∀ s ∈ Ici (0 : ℝ), |Bij s| ≤ Lw * max Mg 0) ∧
        (∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt Bij
          ((Ψinv s * A * Ψ s - Abar) i j -
            Lw⁻¹ * ∫ r in s..(s + Lw), (Ψinv r * A * Ψ r - Abar) i j) (Ici 0) s) := fun i j ↦
      ODE.exists_bogoliubov_primitive_on_Ici
        (fun s hs ↦ (continuous_apply j).continuousAt.comp_continuousWithinAt
          ((continuous_apply i).continuousAt.comp_continuousWithinAt (hfluct_cont s hs)))
        (fun s hs ↦ hMg_bdd s hs i j) hLw_pos
    choose B_ent hB_cont hB_bdd hB_deriv using hB_entry
    let B : ℝ → Matrix ι ι ℝ := fun s i j ↦ B_ent i j s
    let D : ℝ → Matrix ι ι ℝ := fun s i j ↦
      Lw⁻¹ * ∫ r in s..(s + Lw), (Ψinv r * A * Ψ r - Abar) i j
    let MB : ℝ := (Fintype.card ι : ℝ) * max (Lw * max Mg 0) 0
    have hMB0 : 0 ≤ MB := by positivity
    let CR : ℝ := ‖Abar.toMulVecCLM‖ * max MB 0 + max MB 0 * CM
    let bk : ℝ :=
      (max MB 0 + CR * Real.exp (CM * T) * T) * Real.exp (‖Abar.toMulVecCLM‖ * T) +
        max MB 0 * Real.exp (CM * T)
    refine ⟨bk, by positivity,
      fun ε hε x xbar hx_cont hx_deriv hxbar_cont hxbar_deriv hinit s hs ↦ ?_⟩
    have hB_cont_mat : ContinuousOn B (Ici 0) :=
      continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ hB_cont i j
    have hD_op : ∀ t ∈ Ici (0 : ℝ), ‖(D t).toMulVecCLM‖ ≤ η := fun t ht ↦ by
      have h1 := opNorm_toMulVecCLM_le (D t) hη_entry_pos.le (fun i j ↦ hLw_bound i j t ht)
      have h2 : (Fintype.card ι : ℝ) * η_entry ≤ η := by
        dsimp [η_entry]
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [hη_pos]
      exact h1.trans h2
    have hres := ODE.exists_norm_inv_apply_sub_le_with_residual
      (A := A.toMulVecCLM) (Abar := Abar.toMulVecCLM)
      (V := fun r ↦ (V r).toMulVecCLM) (Ψ := fun r ↦ (Ψ r).toMulVecCLM)
      (Ψinv := fun r ↦ (Ψinv r).toMulVecCLM) (B := fun r ↦ (B r).toMulVecCLM)
      (D := fun r ↦ (D r).toMulVecCLM) (MΨ := MΨ') (MΨinv := MΨinv') (MB := MB) (η := η)
      (continuous_toMulVecCLM.comp_continuousOn hΨinv_cont)
      (fun r hr ↦ by
        simpa only [toMulVecCLM_mul] using
          hasDerivWithinAt_toMulVecCLM_of_entries (M := fun u ↦ V u * Ψ u) (hΨ_deriv r hr))
      (fun r hr ↦ by rw [← toMulVecCLM_mul, hΨ_mul r hr, toMulVecCLM_one])
      (fun r hr ↦ by rw [← toMulVecCLM_mul, hΨinv_mul r hr, toMulVecCLM_one])
      (fun r hr ↦ opNorm_toMulVecCLM_le (Ψ r) (le_max_right _ _) fun i j ↦
        (hΨ_bdd r hr i j).trans (le_max_left _ _))
      (fun r hr ↦ opNorm_toMulVecCLM_le (Ψinv r) (le_max_right _ _) fun i j ↦
        (hΨinv_bdd r hr i j).trans (le_max_left _ _))
      (continuous_toMulVecCLM.comp_continuousOn hB_cont_mat)
      (fun r hr ↦ by
        simpa only [toMulVecCLM_sub, toMulVecCLM_mul] using
          hasDerivWithinAt_toMulVecCLM_of_entries
            (M := fun u ↦ Ψinv u * A * Ψ u - Abar - D u) (fun i j ↦ hB_deriv i j r hr))
      (fun r hr ↦ opNorm_toMulVecCLM_le (B r) (le_max_right _ _) fun i j ↦
        (hB_bdd i j r hr).trans (le_max_left _ _))
      hD_op hη_pos.le hT ε hε x xbar hx_cont
      (fun r hr ↦ by convert hx_deriv r hr using 1; simp [Matrix.add_mulVec, Matrix.smul_mulVec])
      hxbar_cont
      (fun r hr ↦ by convert hxbar_deriv r hr using 1; simp [Matrix.smul_mulVec])
      hinit s hs
    have hcoeff : C_η * η + bk * ε ≤ (C_η + 1) / (k + 1 : ℝ) + bk * ε := by
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have h1 : C_η * η = C_η / ((k : ℝ) + 1) := by dsimp [η]; ring
      have h2 : C_η / ((k : ℝ) + 1) ≤ (C_η + 1) / ((k : ℝ) + 1) :=
        div_le_div_of_nonneg_right (by linarith) hkpos.le
      linarith
    exact hres.trans (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _))
  choose b hb_nonneg hb_bound using hstep
  let a : ℕ → ℝ := fun k ↦ (C_η + 1) / (k + 1 : ℝ)
  have ha_pos : ∀ k, 0 < a k := fun k ↦ by positivity
  have ha_lim : Tendsto a atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (C_η + 1)
    simpa only [a, mul_zero, div_eq_mul_inv, one_mul] using h
  obtain ⟨κ, hκ, hκ_dom⟩ := ODE.exists_classK_of_inf_linear_bound ha_pos hb_nonneg ha_lim
  refine ⟨κ, hκ, fun ε hε x xbar hx_cont hx_deriv hxbar_cont hxbar_deriv hinit s hs ↦ ?_⟩
  obtain ⟨k, hk⟩ := hκ_dom ε hε
  exact (hb_bound k ε hε x xbar hx_cont hx_deriv hxbar_cont hxbar_deriv hinit s hs).trans
    (mul_le_mul_of_nonneg_right hk (norm_nonneg _))

/-- **Matrix slow-timescale Bogoliubov exponential stability transfer**:
Under uniform bounds on `Ψ`, `Ψinv` and entrywise uniform zero Cesàro mean
`ODE.HasUniformZeroMean (fun s ↦ (Ψinv s * A * Ψ s - Abar) i j)` on `[0, ∞)`, if `Abar` is
Hurwitz stable, then there exist `ε₀ > 0`, `K ≥ 1`, and `α > 0` such that every forward solution of
`x'(s) = (ε • A + V s) *ᵥ x s` on `[s₀, ∞)` (`s₀ ≥ 0`, `0 < ε < ε₀`) satisfies
`‖x s‖ ≤ K * Real.exp (-α * ε * (s - s₀)) * ‖x s₀‖`. -/
theorem exists_eps_expDecay_of_hasUniformZeroMean {A Abar : Matrix ι ι ℝ}
    {V Ψ Ψinv : ℝ → Matrix ι ι ℝ} {MΨ MΨinv : ℝ}
    (hΨinv_cont : ContinuousOn Ψinv (Ici 0))
    (hΨ_deriv : ∀ s ∈ Ici (0 : ℝ), ∀ i j,
      HasDerivWithinAt (fun r ↦ Ψ r i j) ((V s * Ψ s) i j) (Ici 0) s)
    (hΨ_mul : ∀ s ∈ Ici (0 : ℝ), Ψ s * Ψinv s = 1)
    (hΨinv_mul : ∀ s ∈ Ici (0 : ℝ), Ψinv s * Ψ s = 1)
    (hΨ_bdd : ∀ s ∈ Ici (0 : ℝ), ∀ i j, |Ψ s i j| ≤ MΨ)
    (hΨinv_bdd : ∀ s ∈ Ici (0 : ℝ), ∀ i j, |Ψinv s i j| ≤ MΨinv)
    (havg : ∀ i j, ODE.HasUniformZeroMean (fun s ↦ (Ψinv s * A * Ψ s - Abar) i j))
    (hAbar : Abar.IsHurwitzStable) :
    ∃ ε₀ > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ s₀ ≥ (0 : ℝ), ∀ x : ℝ → ι → ℝ,
        ContinuousOn x (Ici s₀) →
        (∀ s ∈ Ici s₀, HasDerivWithinAt x ((ε • A + V s) *ᵥ x s) (Ici s₀) s) →
        ∀ s ≥ s₀, ‖x s‖ ≤ K * Real.exp (-α * ε * (s - s₀)) * ‖x s₀‖ := by
  have hΨ_cont : ContinuousOn Ψ (Ici 0) :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j s hs ↦
      (hΨ_deriv s hs i j).continuousWithinAt
  have hfluct_cont : ContinuousOn (fun s ↦ Ψinv s * A * Ψ s - Abar) (Ici 0) :=
    ((hΨinv_cont.mul continuousOn_const).mul hΨ_cont).sub continuousOn_const
  let Mg : ℝ := (Fintype.card ι : ℝ) ^ 2 * max MΨinv 0 *
      (∑ i : ι, ∑ j : ι, |A i j| + 1) * max MΨ 0 + ∑ i : ι, ∑ j : ι, |Abar i j|
  have hMg_bdd : ∀ s ∈ Ici (0 : ℝ), ∀ i j, |(Ψinv s * A * Ψ s - Abar) i j| ≤ Mg :=
    fun s hs i j ↦ abs_conj_sub_le hΨ_bdd hΨinv_bdd hs i j
  have hAbar_clm : Abar.toMulVecCLM.IsHurwitzStable :=
    (isHurwitzStable_toContinuousLinearMap_mulVecLin_iff Abar).mpr hAbar
  obtain ⟨ε₀, hε₀, K, hK, α, hα, hdec⟩ :=
    ODE.exists_eps_expDecay_of_isHurwitzStable_with_residual
      (A := A.toMulVecCLM) (Abar := Abar.toMulVecCLM)
      (V := fun s ↦ (V s).toMulVecCLM) (Ψ := fun s ↦ (Ψ s).toMulVecCLM)
      (Ψinv := fun s ↦ (Ψinv s).toMulVecCLM)
      (MΨ := (Fintype.card ι : ℝ) * max MΨ 0)
      (MΨinv := (Fintype.card ι : ℝ) * max MΨinv 0)
      (continuous_toMulVecCLM.comp_continuousOn hΨinv_cont)
      (fun s hs ↦ by
        simpa only [toMulVecCLM_mul] using
          hasDerivWithinAt_toMulVecCLM_of_entries (M := fun r ↦ V r * Ψ r) (hΨ_deriv s hs))
      (fun s hs ↦ by rw [← toMulVecCLM_mul, hΨ_mul s hs, toMulVecCLM_one])
      (fun s hs ↦ by rw [← toMulVecCLM_mul, hΨinv_mul s hs, toMulVecCLM_one])
      (fun s hs ↦ opNorm_toMulVecCLM_le (Ψ s) (le_max_right _ _) fun i j ↦
        (hΨ_bdd s hs i j).trans (le_max_left _ _))
      (fun s hs ↦ opNorm_toMulVecCLM_le (Ψinv s) (le_max_right _ _) fun i j ↦
        (hΨinv_bdd s hs i j).trans (le_max_left _ _))
      hAbar_clm
      (fun η hη ↦ by
        let η_entry : ℝ := η / ((Fintype.card ι : ℝ) + 1)
        have hη_entry_pos : 0 < η_entry := by positivity
        choose L₀ hL₀_pos hL₀_bound using fun p : ι × ι ↦ havg p.1 p.2 η_entry hη_entry_pos
        let Lw : ℝ := 1 + ∑ p : ι × ι, L₀ p
        have hLw_pos : 0 < Lw := by
          have hsum : 0 ≤ ∑ p : ι × ι, L₀ p := Finset.sum_nonneg fun p _ ↦ (hL₀_pos p).le
          linarith
        have hLw_bound : ∀ i j, ∀ s₀ ≥ (0 : ℝ),
            |Lw⁻¹ * ∫ s in s₀..(s₀ + Lw), (Ψinv s * A * Ψ s - Abar) i j| ≤ η_entry := by
          intro i j s₀ hs₀
          refine hL₀_bound (i, j) Lw ?_ s₀ hs₀
          have hle : L₀ (i, j) ≤ ∑ p : ι × ι, L₀ p :=
            Finset.single_le_sum (fun p _ ↦ (hL₀_pos p).le) (Finset.mem_univ (i, j))
          linarith
        choose B_ent hB_cont hB_bdd hB_deriv using fun i j ↦
          ODE.exists_bogoliubov_primitive_on_Ici
            (fun s hs ↦ (continuous_apply j).continuousAt.comp_continuousWithinAt
              ((continuous_apply i).continuousAt.comp_continuousWithinAt (hfluct_cont s hs)))
            (fun s hs ↦ hMg_bdd s hs i j) hLw_pos
        let B : ℝ → Matrix ι ι ℝ := fun s i j ↦ B_ent i j s
        let D : ℝ → Matrix ι ι ℝ := fun s i j ↦
          Lw⁻¹ * ∫ r in s..(s + Lw), (Ψinv r * A * Ψ r - Abar) i j
        refine ⟨fun s ↦ (B s).toMulVecCLM, fun s ↦ (D s).toMulVecCLM,
          (Fintype.card ι : ℝ) * max (Lw * max Mg 0) 0,
          continuous_toMulVecCLM.comp_continuousOn
            (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ hB_cont i j),
          fun s hs ↦ by
            simpa only [toMulVecCLM_sub, toMulVecCLM_mul] using
              hasDerivWithinAt_toMulVecCLM_of_entries
                (M := fun r ↦ Ψinv r * A * Ψ r - Abar - D r) (fun i j ↦ hB_deriv i j s hs),
          fun s hs ↦ opNorm_toMulVecCLM_le (B s) (le_max_right _ _) fun i j ↦
            (hB_bdd i j s hs).trans (le_max_left _ _),
          fun s hs ↦ by
            have h1 := opNorm_toMulVecCLM_le (D s) hη_entry_pos.le (fun i j ↦ hLw_bound i j s hs)
            have h2 : (Fintype.card ι : ℝ) * η_entry ≤ η := by
              dsimp [η_entry]
              rw [mul_div_assoc', div_le_iff₀ (by positivity)]
              nlinarith
            exact h1.trans h2⟩)
  refine ⟨ε₀, hε₀, K, hK, α, hα, fun ε hε s₀ hs₀ x hx_cont hx_deriv s hs ↦ ?_⟩
  refine hdec ε hε s₀ hs₀ x hx_cont (fun r hr ↦ ?_) s hs
  convert hx_deriv r hr using 1
  simp [Matrix.add_mulVec, Matrix.smul_mulVec]

/-- **Matrix original-timescale Bogoliubov vibrational stabilization**:
Under uniform bounds on `Ψ`, `Ψinv` and entrywise uniform zero Cesàro mean
`ODE.HasUniformZeroMean (fun s ↦ (Ψinv s * A * Ψ s - Abar) i j)` on `[0, ∞)`, if `Abar` is
Hurwitz stable, then there exist `ε₀ > 0`, `K ≥ 1`, and `α > 0` such that every forward solution of
`x'(t) = (A + ε⁻¹ • V (t / ε)) *ᵥ x t` on `[t₀, ∞)` (`t₀ ≥ 0`, `0 < ε < ε₀`) satisfies
`‖x t‖ ≤ K * Real.exp (-α * (t - t₀)) * ‖x t₀‖`. -/
theorem exists_eps_expDecay_rescaled_of_hasUniformZeroMean {A Abar : Matrix ι ι ℝ}
    {V Ψ Ψinv : ℝ → Matrix ι ι ℝ} {MΨ MΨinv : ℝ}
    (hΨinv_cont : ContinuousOn Ψinv (Ici 0))
    (hΨ_deriv : ∀ s ∈ Ici (0 : ℝ), ∀ i j,
      HasDerivWithinAt (fun r ↦ Ψ r i j) ((V s * Ψ s) i j) (Ici 0) s)
    (hΨ_mul : ∀ s ∈ Ici (0 : ℝ), Ψ s * Ψinv s = 1)
    (hΨinv_mul : ∀ s ∈ Ici (0 : ℝ), Ψinv s * Ψ s = 1)
    (hΨ_bdd : ∀ s ∈ Ici (0 : ℝ), ∀ i j, |Ψ s i j| ≤ MΨ)
    (hΨinv_bdd : ∀ s ∈ Ici (0 : ℝ), ∀ i j, |Ψinv s i j| ≤ MΨinv)
    (havg : ∀ i j, ODE.HasUniformZeroMean (fun s ↦ (Ψinv s * A * Ψ s - Abar) i j))
    (hAbar : Abar.IsHurwitzStable) :
    ∃ ε₀ > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ t₀ ≥ (0 : ℝ), ∀ x : ℝ → ι → ℝ,
        ContinuousOn x (Ici t₀) →
        (∀ t ∈ Ici t₀, HasDerivWithinAt x ((A + ε⁻¹ • V (t / ε)) *ᵥ x t) (Ici t₀) t) →
        ∀ t ≥ t₀, ‖x t‖ ≤ K * Real.exp (-α * (t - t₀)) * ‖x t₀‖ := by
  obtain ⟨ε₀, hε₀, K, hK, α, hα, hdec⟩ := exists_eps_expDecay_of_hasUniformZeroMean
    hΨinv_cont hΨ_deriv hΨ_mul hΨinv_mul hΨ_bdd hΨinv_bdd havg hAbar
  refine ⟨ε₀, hε₀, K, hK, α, hα, fun ε hε t₀ ht₀ x hx_cont hx_deriv t ht ↦ ?_⟩
  have hdec_clm : ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ s₀ ≥ (0 : ℝ), ∀ x : ℝ → ι → ℝ,
      ContinuousOn x (Ici s₀) →
      (∀ s ∈ Ici s₀, HasDerivWithinAt x ((ε • A.toMulVecCLM + (V s).toMulVecCLM) (x s))
        (Ici s₀) s) →
      ∀ s ≥ s₀, ‖x s‖ ≤ K * Real.exp (-α * ε * (s - s₀)) * ‖x s₀‖ := fun ε hε s₀ hs₀ y hy hy' s hs ↦
    hdec ε hε s₀ hs₀ y hy (fun r hr ↦ by
      convert hy' r hr using 1; simp [Matrix.add_mulVec, Matrix.smul_mulVec]) s hs
  refine ODE.exists_eps_expDecay_rescaled_of_slow_decay hdec_clm ε hε t₀ ht₀ x hx_cont
    (fun r hr ↦ ?_) t ht
  convert hx_deriv r hr using 1
  simp [Matrix.add_mulVec, Matrix.smul_mulVec]

end BogoliubovMatrixAveraging

end Matrix
