/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Lipschitz

import PaperLib.Analysis.ODE.CompactExit
import PaperLib.Analysis.ODE.RelaxationOscillation.PlanarFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Global Cutoff, Section Intersection, and Hausdorff Geometry for Kolmogorov Relaxation Cycles

Smooth cutoff extension, vertical nullcline monotonicity, global extremum Poincaré section
intersection for arbitrary periodic orbits in a singular-cycle neighborhood, and bidirectional
$O(\varepsilon^{2/3})$ Hausdorff distance bounds for planar slow-fast Kolmogorov systems under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `PaperLib.Dynamics.exists_cutoff_kolmogorov_ext`: constructs an open neighborhood
  `U_ext ⊆ R` of a compact set `K_big ⊆ R ⊆ Ω` and, for every `ε > 0`, a globally Lipschitz
  `C²` slow-time vector field `Vtilde` agreeing with `(u φ(u, v) / ε, v ψ(u, v))` on `U_ext`.
* `PaperLib.Dynamics.strictAntiOn_phi_snd`: strict decrease of `v ↦ φ(u, v)` on `[0, b_v]`.
* `PaperLib.Dynamics.fderiv_f_snd_neg`: strict negativity of `∂_v (u φ(u, v))` for `u > 0`.
* `PaperLib.Dynamics.kolmogorov_periodicOrbit_hits_section`: every periodic orbit of
  `(u φ(u, v), ε v ψ(u, v))` inside `U₀` crosses the horizontal Poincaré section
  `(u_sec - δ_S, u_sec + δ_S) × {v_sec}`.
* `PaperLib.Dynamics.kolmogorov_fixedPoint_hausdorff`: bidirectional `O(ε^(2/3))` Hausdorff
  distance estimate between a four-stage closed trajectory and the singular cycle `Γ₀`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff NNReal

open ODE PaperLib.ODE

namespace PaperLib.Dynamics

/-! ## 1. Periodic Extremum Helpers and Smooth Slow-Time Cutoff Extension -/

private lemma periodic_exists_mem_Icc_eeg {α : Type*} {f : ℝ → α} {T : ℝ}
    (hT : 0 < T) (hper : Periodic f T) (t : ℝ) : ∃ s ∈ Icc 0 T, f s = f t := by
  let k : ℤ := ⌊t / T⌋
  let s : ℝ := t - k * T
  have hs0 : 0 ≤ s := by linarith [(le_div_iff₀ hT).mp (Int.floor_le (t / T))]
  have hsT : s ≤ T := by linarith [(div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))]
  have hst : s + k • T = t := by rw [zsmul_eq_mul]; dsimp only [s]; ring
  exact ⟨s, ⟨hs0, hsT⟩, hst ▸ (hper.zsmul k s).symm⟩

private lemma eventually_lt_right_of_neg_eeg {u : ℝ → ℝ} {a c d : ℝ}
    (hd : HasDerivAt u d a) (h0 : u a = c) (hd_neg : d < 0) : ∀ᶠ t in 𝓝[>] a, u t < c := by
  have hsl := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono a fun _ hx ↦ ne_of_gt (Set.mem_Ioi.mp hx)) (Iio_mem_nhds hd_neg)
  filter_upwards [hsl, self_mem_nhdsWithin] with t ht hgt
  change slope u a t < 0 at ht
  rw [slope_def_field, h0] at ht
  have hpos := sub_pos.mpr hgt
  have hneg := mul_neg_of_neg_of_pos ht hpos
  rw [div_mul_cancel₀ _ hpos.ne'] at hneg
  linarith only [hneg]

private lemma deriv_eq_zero_of_forall_ge_eeg {w : ℝ → ℝ} {t₀ d : ℝ}
    (hd : HasDerivAt w d t₀) (hmin : ∀ t : ℝ, w t₀ ≤ w t) : d = 0 := by
  refine le_antisymm (not_lt.mp fun hd_pos ↦ ?_) (not_lt.mp fun hd_neg ↦ ?_)
  · have hd_neg1 : HasDerivAt (fun s : ℝ ↦ -s) (-1) (-t₀) := (hasDerivAt_id' (-t₀)).neg
    have hd_rev : HasDerivAt (fun s ↦ w (-s)) (-d) (-t₀) := by
      have hc := (show HasDerivAt w d (- -t₀) by rw [neg_neg]; exact hd).comp (-t₀) hd_neg1
      simpa only [mul_neg_one, Function.comp_def] using hc
    obtain ⟨s, hs⟩ := ((eventually_lt_right_of_neg_eeg hd_rev (by rw [neg_neg])
      (neg_lt_zero.mpr hd_pos)).and self_mem_nhdsWithin).exists
    linarith only [hs.1, hmin (-s)]
  · obtain ⟨s, hs⟩ := ((eventually_lt_right_of_neg_eeg hd rfl hd_neg).and
      self_mem_nhdsWithin).exists
    linarith only [hs.1, hmin s]

private lemma deriv_eq_zero_of_forall_le_eeg {w : ℝ → ℝ} {t₀ d : ℝ}
    (hd : HasDerivAt w d t₀) (hmax : ∀ t : ℝ, w t ≤ w t₀) : d = 0 := by
  have h := deriv_eq_zero_of_forall_ge_eeg (w := fun t ↦ -w t) hd.neg fun t ↦ neg_le_neg (hmax t)
  linarith only [h]

/-- Smooth compactly supported cutoff extension of the slow-time Kolmogorov vector field
`(u φ(u, v) / ε, v ψ(u, v))` from a compact subset `K_big ⊆ R ⊆ Ω` to a globally Lipschitz `C²`
planar vector field `Vtilde : ℝ × ℝ → ℝ × ℝ`. -/
theorem exists_cutoff_kolmogorov_ext {Ω R K_big : Set (ℝ × ℝ)} {φ ψ : ℝ × ℝ → ℝ}
    (hR_open : IsOpen R) (hR_Ω : R ⊆ Ω) (hK_cpt : IsCompact K_big) (hK_R : K_big ⊆ R)
    (hφ_c3 : ContDiffOn ℝ 3 φ Ω) (hψ_c3 : ContDiffOn ℝ 3 ψ Ω) :
    ∃ U_ext : Set (ℝ × ℝ), IsOpen U_ext ∧ K_big ⊆ U_ext ∧ U_ext ⊆ R ∧
      ∀ {ε : ℝ}, 0 < ε →
        ∃ (Vtilde : ℝ × ℝ → ℝ × ℝ) (L : ℝ≥0),
          ContDiff ℝ 2 Vtilde ∧ LipschitzWith L Vtilde ∧
          (∀ p ∈ U_ext, Vtilde p = (p.1 * φ p / ε, p.2 * ψ p)) ∧
          (∀ p ∈ U_ext, (p.1 * φ p, ε * p.2 * ψ p) = ε • Vtilde p) ∧
          LocallyLipschitzOn U_ext (fun p : ℝ × ℝ ↦ (p.1 * φ p, ε * p.2 * ψ p)) := by
  obtain ⟨χ, U_ext, hU_open, hKU, hU_clR, hχ_smooth, hχ_cs, hχ_tsuppR, _, hχ_one⟩ :=
    exists_contDiff_cutoff_of_isCompact hR_open hK_cpt hK_R
  have hU_R : U_ext ⊆ R := subset_closure.trans hU_clR
  have hf_c3 : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ p.1 * φ p) Ω := contDiffOn_fst.mul hφ_c3
  have hg_c3 : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ p.2 * ψ p) Ω := contDiffOn_snd.mul hψ_c3
  refine ⟨U_ext, hU_open, hKU, hU_R, fun {ε} hε ↦ ?_⟩
  let V_raw : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 * φ p / ε, p.2 * ψ p)
  have hV_c2 : ContDiffOn ℝ 2 V_raw R :=
    (((hf_c3.mono hR_Ω).div_const ε).of_le (by norm_num)).prodMk
      ((hg_c3.mono hR_Ω).of_le (by norm_num))
  let Vtilde : ℝ × ℝ → ℝ × ℝ := fun p ↦ χ p • V_raw p
  have hχ_c2 : ContDiff ℝ 2 χ := hχ_smooth.of_le (by simp)
  have hVt_zero : ∀ p ∉ tsupport χ, Vtilde p = 0 := fun p hp ↦ by
    simp [Vtilde, image_eq_zero_of_notMem_tsupport hp]
  have hVt_c2 : ContDiff ℝ 2 Vtilde := by
    rw [contDiff_iff_contDiffAt]; intro p
    by_cases hp : p ∈ R
    · exact hχ_c2.contDiffAt.smul (hV_c2.contDiffAt (hR_open.mem_nhds hp))
    · have hp' : p ∈ (tsupport χ)ᶜ := fun hm ↦ hp (hχ_tsuppR hm)
      exact contDiffAt_const.congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isClosed_tsupport χ).isOpen_compl.mem_nhds hp')
          fun w hw ↦ hVt_zero w hw)
  have hfderiv_cont : Continuous (fderiv ℝ Vtilde) := hVt_c2.continuous_fderiv (by simp)
  have hfderiv_zero : ∀ p ∉ tsupport χ, fderiv ℝ Vtilde p = 0 := fun p hp ↦ by
    have hev : Vtilde =ᶠ[𝓝 p] fun _ : ℝ × ℝ ↦ (0 : ℝ × ℝ) :=
      Filter.eventually_of_mem ((isClosed_tsupport χ).isOpen_compl.mem_nhds hp)
        fun w hw ↦ hVt_zero w hw
    rw [hev.fderiv_eq, fderiv_const_apply]
  obtain ⟨M, hM⟩ := hχ_cs.exists_bound_of_continuousOn hfderiv_cont.continuousOn
  let L : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  have hLip : LipschitzWith L Vtilde := by
    refine lipschitzWith_of_nnNorm_fderiv_le (hVt_c2.differentiable (by simp)) fun p ↦ ?_
    change ‖fderiv ℝ Vtilde p‖ ≤ max M 0
    by_cases hp : p ∈ tsupport χ
    · exact (hM p hp).trans (le_max_left M 0)
    · rw [hfderiv_zero p hp, norm_zero]; exact le_max_right M 0
  have hU_Ω : U_ext ⊆ Ω := hU_R.trans hR_Ω
  have hK_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ (p.1 * φ p, ε * p.2 * ψ p)) U_ext :=
    ((hf_c3.mono hU_Ω).of_le (by norm_num)).prodMk
      ((contDiffOn_const.mul ((hg_c3.mono hU_Ω).of_le (by norm_num))).congr fun p _ ↦ by ring)
  have hK_lip : LocallyLipschitzOn U_ext (fun p : ℝ × ℝ ↦ (p.1 * φ p, ε * p.2 * ψ p)) := by
    intro p hp
    obtain ⟨K, t, ht, hft⟩ := (hK_c1.contDiffAt (hU_open.mem_nhds hp)).exists_lipschitzOnWith
    exact ⟨K, t, nhdsWithin_le_nhds ht, hft⟩
  refine ⟨Vtilde, L, hVt_c2, hLip, fun p hp ↦ by simp [Vtilde, V_raw, hχ_one p hp],
    fun p hp ↦ ?_, hK_lip⟩
  simp only [Vtilde, V_raw, hχ_one p hp, Prod.smul_mk, smul_eq_mul, one_mul]
  exact Prod.ext (mul_div_cancel₀ _ hε.ne').symm (by ring)

/-- Strict vertical decrease of `v ↦ φ(u, v)` on `[0, b_v]` from `∂_v φ < 0` on
`[0, b_u] × [0, b_v]`. -/
theorem strictAntiOn_phi_snd {Ω : Set (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ} {b_u b_v : ℝ}
    (hΩ_open : IsOpen Ω) (hbox_Ω : Icc 0 b_u ×ˢ Icc 0 b_v ⊆ Ω) (hφ_c3 : ContDiffOn ℝ 3 φ Ω)
    (hφ_v : ∀ p ∈ Icc 0 b_u ×ˢ Icc 0 b_v, deriv (fun v ↦ φ (p.1, v)) p.2 < 0)
    {u : ℝ} (hu : u ∈ Icc 0 b_u) :
    StrictAntiOn (fun v ↦ φ (u, v)) (Icc 0 b_v) := by
  have hd_v : ∀ v ∈ Icc 0 b_v, DifferentiableAt ℝ (fun w ↦ φ (u, w)) v := fun v hv ↦
    (((hφ_c3.contDiffAt (hΩ_open.mem_nhds (hbox_Ω ⟨hu, hv⟩))).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt v
        ((hasDerivAt_const v u).prodMk (hasDerivAt_id' v))).differentiableAt
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 b_v)
    (fun v hv ↦ (hd_v v hv).continuousAt.continuousWithinAt) fun v hv ↦ ?_
  rw [interior_Icc] at hv; exact hφ_v (u, v) ⟨hu, Ioo_subset_Icc_self hv⟩

/-- Strict negativity of the vertical directional derivative `(fderiv ℝ (w ↦ w.1 * φ w) p) (0, 1)`
when `p ∈ [0, b_u] × [0, b_v]` has `p.1 > 0` and `∂_v φ < 0`. -/
theorem fderiv_f_snd_neg {Ω : Set (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ} {b_u b_v : ℝ}
    (hΩ_open : IsOpen Ω) (hbox_Ω : Icc 0 b_u ×ˢ Icc 0 b_v ⊆ Ω) (hφ_c3 : ContDiffOn ℝ 3 φ Ω)
    (hφ_v : ∀ p ∈ Icc 0 b_u ×ˢ Icc 0 b_v, deriv (fun v ↦ φ (p.1, v)) p.2 < 0)
    {p : ℝ × ℝ} (hp : p ∈ Icc 0 b_u ×ˢ Icc 0 b_v) (hp1 : 0 < p.1) :
    fderiv ℝ (fun w : ℝ × ℝ ↦ w.1 * φ w) p (0, 1) < 0 := by
  let f : ℝ × ℝ → ℝ := fun w ↦ w.1 * φ w
  have hf_diff : DifferentiableAt ℝ f p :=
    ((contDiffOn_fst.mul hφ_c3).contDiffAt (hΩ_open.mem_nhds (hbox_Ω hp))).differentiableAt
      (by norm_num)
  have hd1 : HasDerivAt (fun v ↦ f (p.1, v)) (fderiv ℝ f p (0, 1)) p.2 := by
    simpa [Function.comp_def] using hf_diff.hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
  have hφ_diff : DifferentiableAt ℝ (fun v ↦ φ (p.1, v)) p.2 :=
    (((hφ_c3.contDiffAt (hΩ_open.mem_nhds (hbox_Ω hp))).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))).differentiableAt
  rw [hd1.unique (hφ_diff.hasDerivAt.const_mul p.1)]
  exact mul_neg_of_pos_of_neg hp1 (hφ_v p hp)

/-! ## 2. Periodic Orbit Extremum Argument for Section Intersection -/

/-- Every periodic orbit `γ'` of `(u φ(u, v), ε v ψ(u, v))` contained in the open singular-cycle
neighborhood `U₀` remains in `{u > 0}` and crosses the horizontal Poincaré section
`(u_sec - δ_S, u_sec + δ_S) × {v_sec}`. -/
theorem kolmogorov_periodicOrbit_hits_section
    {Ω U₀ : Set (ℝ × ℝ)} {φ ψ : ℝ × ℝ → ℝ} {q : ℝ → ℝ}
    {b_u b_v u_land v_min v₀ v_sec u_f u_sec δ₀ δ_S ρ₀ ε : ℝ}
    (hΩ_open : IsOpen Ω) (hbox_Ω : Icc 0 b_u ×ˢ Icc 0 b_v ⊆ Ω)
    (hφ_c3 : ContDiffOn ℝ 3 φ Ω) (hφ_null : ∀ u ∈ Icc 0 b_u, φ (u, q u) = 0)
    (hφ_v : ∀ p ∈ Icc 0 b_u ×ˢ Icc 0 b_v, deriv (fun v ↦ φ (p.1, v)) p.2 < 0)
    (hv_min_pos : 0 < v_min) (hq_bds_ext : ∀ u ∈ Icc 0 (u_land + δ₀), q u ∈ Icc 0 b_v)
    (hul_δ₀_bu : u_land + δ₀ ≤ b_u) (hε : 0 < ε)
    (hρ₀_gap : v₀ + ρ₀ < v_sec ∧ v_sec < q u_f - ρ₀) (hU₀_Ω : U₀ ⊆ Ω)
    (hU₀_ule0 : ∀ p ∈ U₀, p.1 ≤ 0 → 0 < p.2 ∧ ψ p < 0)
    (hU₀_upos_box : ∀ p ∈ U₀, 0 < p.1 →
      p.1 ∈ Ioo 0 (u_land + δ₀) ∧ p.1 < u_land + ρ₀ ∧
      p.2 ∈ Icc v_min b_v ∧ v₀ - ρ₀ < p.2 ∧ p.2 < q u_f + ρ₀)
    (hU₀_mid_ψ : ∀ p ∈ U₀, p.2 ∈ Icc (v₀ + ρ₀) (q u_f - ρ₀) → ψ p ≠ 0)
    (hU₀_sec_ψ : ∀ p ∈ U₀, p.2 = v_sec → 0 ≤ ψ p → p.1 ∈ Ioo (u_sec - δ_S) (u_sec + δ_S))
    (hU₀_top_ψ : ∀ u_min ∈ Ioo 0 (u_land + δ₀), ∀ u_max ∈ Ioo 0 (u_land + δ₀),
      q u_f - ρ₀ < q u_min → q u_f - ρ₀ < q u_max →
      ∀ p : ℝ × ℝ, p.1 ∈ Icc u_min u_max → p.2 ∈ Ioo (q u_f - ρ₀) (q u_f + ρ₀) → 0 < ψ p)
    (hU₀_bot_ψ : ∀ u_min ∈ Ioo 0 (u_land + δ₀), q u_min < v₀ + ρ₀ →
      ∀ p : ℝ × ℝ, p.1 ∈ Icc u_min (u_land + ρ₀) → p.2 ∈ Ioo (v₀ - ρ₀) (v₀ + ρ₀) → 0 < ψ p)
    {γ' : ℝ → ℝ × ℝ} {T' : ℝ} (hT' : 0 < T') (hper' : Periodic γ' T')
    (hderiv' : ∀ t : ℝ, HasDerivAt γ' ((γ' t).1 * φ (γ' t), ε * (γ' t).2 * ψ (γ' t)) t)
    (hrange_U₀ : Set.range γ' ⊆ U₀) :
    ∃ t_s : ℝ, γ' t_s ∈ Ioo (u_sec - δ_S) (u_sec + δ_S) ×ˢ ({v_sec} : Set ℝ) := by
  have hγ'_cont : Continuous γ' :=
    continuous_iff_continuousAt.mpr fun t ↦ (hderiv' t).continuousAt
  have hγ'_U₀ : ∀ t : ℝ, γ' t ∈ U₀ := fun t ↦ hrange_U₀ ⟨t, rfl⟩
  have hdu : ∀ t : ℝ, HasDerivAt (fun s ↦ (γ' s).1) ((γ' t).1 * φ (γ' t)) t :=
    fun t ↦ (hderiv' t).fst
  have hdv : ∀ t : ℝ, HasDerivAt (fun s ↦ (γ' s).2) (ε * (γ' t).2 * ψ (γ' t)) t :=
    fun t ↦ (hderiv' t).snd
  obtain ⟨t_vmin, _, hv_min_Icc⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hT'.le) hγ'_cont.snd.continuousOn
  obtain ⟨t_vmax, _, hv_max_Icc⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hT'.le) hγ'_cont.snd.continuousOn
  have hv_min_all : ∀ t : ℝ, (γ' t_vmin).2 ≤ (γ' t).2 := fun t ↦ by
    obtain ⟨s, hs, heq⟩ := periodic_exists_mem_Icc_eeg hT' hper' t; exact heq ▸ hv_min_Icc hs
  have hv_max_all : ∀ t : ℝ, (γ' t).2 ≤ (γ' t_vmax).2 := fun t ↦ by
    obtain ⟨s, hs, heq⟩ := periodic_exists_mem_Icc_eeg hT' hper' t; exact heq ▸ hv_max_Icc hs
  have hd_vmin : ε * (γ' t_vmin).2 * ψ (γ' t_vmin) = 0 :=
    deriv_eq_zero_of_forall_ge_eeg (hdv t_vmin) hv_min_all
  have hd_vmax : ε * (γ' t_vmax).2 * ψ (γ' t_vmax) = 0 :=
    deriv_eq_zero_of_forall_le_eeg (hdv t_vmax) hv_max_all
  have hφ_comp_cont : Continuous (fun s ↦ φ (γ' s)) :=
    hφ_c3.continuousOn.comp_continuous hγ'_cont fun s ↦ hU₀_Ω (hγ'_U₀ s)
  let I_φ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, φ (γ' s)
  have hI_deriv : ∀ t : ℝ, HasDerivAt I_φ (φ (γ' t)) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hφ_comp_cont.intervalIntegrable 0 t)
      hφ_comp_cont.stronglyMeasurable.stronglyMeasurableAtFilter hφ_comp_cont.continuousAt
  let h_exp : ℝ → ℝ := fun t ↦ (γ' t).1 * Real.exp (-I_φ t)
  have hh_deriv : ∀ t : ℝ, HasDerivAt h_exp 0 t := fun t ↦
    ((hdu t).mul (hI_deriv t).neg.exp).congr_deriv (by ring)
  have hu_eq_exp : ∀ t : ℝ, (γ' t).1 = (γ' 0).1 * Real.exp (I_φ t) := fun t ↦ by
    have hc : h_exp t = h_exp 0 := is_const_of_deriv_eq_zero
      (fun s ↦ (hh_deriv s).differentiableAt) (fun s ↦ (hh_deriv s).deriv) t 0
    have h0 : h_exp 0 = (γ' 0).1 := by simp [h_exp, I_φ]
    calc (γ' t).1 = h_exp t * Real.exp (I_φ t) := by
          dsimp only [h_exp]
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ = (γ' 0).1 * Real.exp (I_φ t) := by rw [hc, h0]
  have hu0_pos : 0 < (γ' 0).1 := by
    by_contra! hle0
    have hut_le0 : (γ' t_vmin).1 ≤ 0 :=
      (hu_eq_exp t_vmin).symm ▸ mul_nonpos_of_nonpos_of_nonneg hle0 (Real.exp_pos _).le
    obtain ⟨hv_pos, hψ_neg⟩ := hU₀_ule0 (γ' t_vmin) (hγ'_U₀ t_vmin) hut_le0
    linarith only [hd_vmin, mul_neg_of_pos_of_neg (mul_pos hε hv_pos) hψ_neg]
  have hu_pos : ∀ t : ℝ, 0 < (γ' t).1 := fun t ↦
    (hu_eq_exp t).symm ▸ mul_pos hu0_pos (Real.exp_pos _)
  have hv_pos : ∀ t : ℝ, 0 < (γ' t).2 := fun t ↦
    lt_of_lt_of_le hv_min_pos (hU₀_upos_box (γ' t) (hγ'_U₀ t) (hu_pos t)).2.2.1.1
  have hψ_vmin : ψ (γ' t_vmin) = 0 :=
    (mul_eq_zero.mp hd_vmin).resolve_left (mul_pos hε (hv_pos t_vmin)).ne'
  have hψ_vmax : ψ (γ' t_vmax) = 0 :=
    (mul_eq_zero.mp hd_vmax).resolve_left (mul_pos hε (hv_pos t_vmax)).ne'
  obtain ⟨t_umin, _, hu_min_Icc⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hT'.le) hγ'_cont.fst.continuousOn
  obtain ⟨t_umax, _, hu_max_Icc⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hT'.le) hγ'_cont.fst.continuousOn
  have hu_min_all : ∀ t : ℝ, (γ' t_umin).1 ≤ (γ' t).1 := fun t ↦ by
    obtain ⟨s, hs, heq⟩ := periodic_exists_mem_Icc_eeg hT' hper' t; exact heq ▸ hu_min_Icc hs
  have hu_max_all : ∀ t : ℝ, (γ' t).1 ≤ (γ' t_umax).1 := fun t ↦ by
    obtain ⟨s, hs, heq⟩ := periodic_exists_mem_Icc_eeg hT' hper' t; exact heq ▸ hu_max_Icc hs
  have hv_eq_q_of_φ0 : ∀ t : ℝ, φ (γ' t) = 0 → (γ' t).2 = q (γ' t).1 := fun t hφ0 ↦ by
    have hb := hU₀_upos_box (γ' t) (hγ'_U₀ t) (hu_pos t)
    have huI : (γ' t).1 ∈ Icc 0 b_u := ⟨hb.1.1.le, hb.1.2.le.trans hul_δ₀_bu⟩
    exact (strictAntiOn_phi_snd hΩ_open hbox_Ω hφ_c3 hφ_v huI).injOn
      ⟨hv_min_pos.le.trans hb.2.2.1.1, hb.2.2.1.2⟩
      (hq_bds_ext (γ' t).1 (Ioo_subset_Icc_self hb.1)) (hφ0.trans (hφ_null (γ' t).1 huI).symm)
  have hq_umin : (γ' t_umin).2 = q (γ' t_umin).1 := hv_eq_q_of_φ0 t_umin
    ((mul_eq_zero.mp (deriv_eq_zero_of_forall_ge_eeg (hdu t_umin) hu_min_all)).resolve_left
      (hu_pos t_umin).ne')
  have hq_umax : (γ' t_umax).2 = q (γ' t_umax).1 := hv_eq_q_of_φ0 t_umax
    ((mul_eq_zero.mp (deriv_eq_zero_of_forall_le_eeg (hdu t_umax) hu_max_all)).resolve_left
      (hu_pos t_umax).ne')
  have hv_straddle : (γ' t_vmin).2 < v_sec ∧ v_sec < (γ' t_vmax).2 := by
    have hvmin_cases : (γ' t_vmin).2 < v₀ + ρ₀ ∨ q u_f - ρ₀ < (γ' t_vmin).2 := by
      by_contra! h; exact hU₀_mid_ψ (γ' t_vmin) (hγ'_U₀ t_vmin) ⟨h.1, h.2⟩ hψ_vmin
    have hvmax_cases : (γ' t_vmax).2 < v₀ + ρ₀ ∨ q u_f - ρ₀ < (γ' t_vmax).2 := by
      by_contra! h; exact hU₀_mid_ψ (γ' t_vmax) (hγ'_U₀ t_vmax) ⟨h.1, h.2⟩ hψ_vmax
    rcases hvmin_cases with hmin_lo | hmin_hi
    · rcases hvmax_cases with hmax_lo | hmax_hi
      · exfalso
        have hub_min := (hU₀_upos_box (γ' t_umin) (hγ'_U₀ t_umin) (hu_pos t_umin)).1
        have hvb := hU₀_upos_box (γ' t_vmax) (hγ'_U₀ t_vmax) (hu_pos t_vmax)
        have hψ_pos := hU₀_bot_ψ (γ' t_umin).1 hub_min
          (hq_umin ▸ (hv_max_all t_umin).trans_lt hmax_lo) (γ' t_vmax)
          ⟨hu_min_all t_vmax, hvb.2.1.le⟩ ⟨hvb.2.2.2.1, hmax_lo⟩
        linarith only [hψ_vmax, hψ_pos]
      · exact ⟨hmin_lo.trans hρ₀_gap.1, hρ₀_gap.2.trans hmax_hi⟩
    · exfalso
      have hub_min := (hU₀_upos_box (γ' t_umin) (hγ'_U₀ t_umin) (hu_pos t_umin)).1
      have hub_max := (hU₀_upos_box (γ' t_umax) (hγ'_U₀ t_umax) (hu_pos t_umax)).1
      have hvb := hU₀_upos_box (γ' t_vmin) (hγ'_U₀ t_vmin) (hu_pos t_vmin)
      have hψ_pos := hU₀_top_ψ (γ' t_umin).1 hub_min (γ' t_umax).1 hub_max
        (hq_umin ▸ hmin_hi.trans_le (hv_min_all t_umin))
        (hq_umax ▸ hmin_hi.trans_le (hv_min_all t_umax)) (γ' t_vmin)
        ⟨hu_min_all t_vmin, hu_max_all t_vmin⟩ ⟨hmin_hi, hvb.2.2.2.2⟩
      linarith only [hψ_vmin, hψ_pos]
  let k : ℕ := ⌈(t_vmin - t_vmax) / T'⌉₊ + 1
  set t_b : ℝ := t_vmax + (k : ℝ) * T'
  have htb_gt : t_vmin < t_b := by
    have h1 : t_vmin - t_vmax ≤ (⌈(t_vmin - t_vmax) / T'⌉₊ : ℝ) * T' :=
      (div_le_iff₀ hT').mp (Nat.le_ceil _)
    dsimp only [t_b, k]; push_cast; linarith only [h1, hT']
  have htb_eq : γ' t_b = γ' t_vmax := by simpa [t_b, nsmul_eq_mul] using hper'.nsmul k t_vmax
  have hvb_gt : v_sec < (γ' t_b).2 := htb_eq.symm ▸ hv_straddle.2
  let S_le : Set ℝ := {t ∈ Icc t_vmin t_b | (γ' t).2 ≤ v_sec}
  have hS_closed : IsClosed S_le :=
    isClosed_Icc.inter (isClosed_le hγ'_cont.snd continuous_const)
  have hS_ne : S_le.Nonempty := ⟨t_vmin, ⟨le_rfl, htb_gt.le⟩, hv_straddle.1.le⟩
  have hS_bdd : BddAbove S_le := ⟨t_b, fun _ ht ↦ ht.1.2⟩
  set t_star : ℝ := sSup S_le
  have ht_star_mem : t_star ∈ S_le := hS_closed.csSup_mem hS_ne hS_bdd
  have ht_star_lt : t_star < t_b := ht_star_mem.1.2.lt_of_ne fun heq ↦ by
    have hle := ht_star_mem.2; rw [heq] at hle; linarith only [hle, hvb_gt]
  have hgt_after : ∀ t ∈ Ioc t_star t_b, v_sec < (γ' t).2 := fun t ht ↦ by
    by_contra! hle
    exact ht.1.not_ge (le_csSup hS_bdd ⟨⟨ht_star_mem.1.1.trans ht.1.le, ht.2⟩, hle⟩)
  have hv_star_ge : v_sec ≤ (γ' t_star).2 :=
    ge_of_tendsto (hγ'_cont.snd.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi t_star)))
      (by filter_upwards [Ioc_mem_nhdsGT ht_star_lt] with t ht using (hgt_after t ht).le)
  have hv_star_eq : (γ' t_star).2 = v_sec := le_antisymm ht_star_mem.2 hv_star_ge
  have hdv_star_nn : 0 ≤ ε * (γ' t_star).2 * ψ (γ' t_star) := by
    by_contra! hneg
    obtain ⟨t, ht1, ht2⟩ := ((eventually_lt_right_of_neg_eeg (hdv t_star) hv_star_eq hneg).and
      (Ioc_mem_nhdsGT ht_star_lt)).exists
    linarith only [ht1, hgt_after t ht2]
  have hψ_star_nn : 0 ≤ ψ (γ' t_star) := by
    rw [hv_star_eq] at hdv_star_nn
    have hp : 0 < ε * v_sec := mul_pos hε (hv_star_eq ▸ hv_pos t_star)
    by_contra! hneg; linarith only [hdv_star_nn, mul_neg_of_pos_of_neg hp hneg]
  exact ⟨t_star, hU₀_sec_ψ (γ' t_star) (hγ'_U₀ t_star) hv_star_eq hψ_star_nn, hv_star_eq⟩

/-! ## 3. Bidirectional Hausdorff Distance Bound for Four-Stage Orbits -/

/-- Bidirectional `O(ε^(2/3))` Hausdorff distance bound between the trace `z '' [0, τ_s]` of a
four-stage closed trajectory starting and ending on `{v = v_sec}` and the four-segment singular
relaxation cycle `Γ₀`. -/
theorem kolmogorov_fixedPoint_hausdorff {q : ℝ → ℝ}
    {δ_u u_f u_sec u_land v₀ v_sec C_q_lip A_br C_div_br C_in C_H_ee C_H_bot C_H_all ε : ℝ}
    {t_ent t₁ t₂ t₃ τ_s : ℝ} {z : ℝ → ℝ × ℝ}
    (hδ_u : 0 < δ_u) (hu_f : δ_u < u_f) (hu_f_sec : u_f < u_sec) (hu_sec_land : u_sec < u_land)
    (hC_q_lip : 0 < C_q_lip) (hCH_all_pos : 0 < C_H_all) (hε_pos : 0 < ε)
    (hv_sec : v_sec = q u_sec)
    (hq_lip : ∀ u ∈ Icc u_f u_land, |q u - q u_sec| ≤ C_q_lip * |u - u_sec|)
    (hz_cont : Continuous z)
    (ht_order : 0 ≤ t_ent ∧ t_ent < t₁ ∧ t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ < τ_s)
    (hu_star_gt : u_sec < (z 0).1)
    (hu_star_bd : (z 0).1 - u_sec ≤ C_H_bot * ε ^ ((2 : ℝ) / 3))
    (hz02 : (z 0).2 = v_sec) (hz_fix : (z τ_s).1 = (z 0).1)
    (huent_near : |(z t_ent).1 - u_sec| ≤ C_div_br * ε ^ ((2 : ℝ) / 3))
    (hent_on : ∀ s ∈ Icc 0 t_ent,
      (z s).1 ∈ Icc (min (z 0).1 (z t_ent).1) (max (z 0).1 (z t_ent).1) ∧
      |(z s).2 - v_sec| ≤ C_div_br * ε ^ ((2 : ℝ) / 3))
    (hch1_on : ∀ s ∈ Icc t_ent t₁,
      (z s).1 ∈ Icc u_f u_land ∧ |(z s).2 - q (z s).1| ≤ A_br * ε ^ ((2 : ℝ) / 3))
    (hz1_u : (z t₁).1 = u_f)
    (htop_on : ∀ s ∈ Icc t₁ t₂,
      (z s).1 ∈ Icc δ_u u_f ∧ |(z s).2 - q u_f| ≤ C_in * ε ^ ((2 : ℝ) / 3))
    (htop_cov : ∀ u ∈ Icc δ_u u_f, ∃ s ∈ Icc t₁ t₂, (z s).1 = u)
    (hee_fwd : ∀ s ∈ Icc t₂ t₃,
      ∃ w ∈ ({0} ×ˢ Icc v₀ (q u_f)) ∪ (Icc 0 δ_u ×ˢ {q u_f}) ∪ (Icc 0 δ_u ×ˢ {v₀}),
        dist (z s) w ≤ C_H_ee * ε ^ ((2 : ℝ) / 3))
    (hee_bwd : ∀ w ∈ ({0} ×ˢ Icc v₀ (q u_f)) ∪ (Icc 0 δ_u ×ˢ {q u_f}) ∪ (Icc 0 δ_u ×ˢ {v₀}),
      ∃ s ∈ Icc t₂ t₃, dist (z s) w ≤ C_H_ee * ε ^ ((2 : ℝ) / 3))
    (hbot_fwd : ∀ s ∈ Icc t₃ τ_s,
      ∃ w ∈ (Icc δ_u u_land ×ˢ {v₀}) ∪ ((fun u ↦ (u, q u)) '' Icc (z τ_s).1 u_land),
        dist (z s) w ≤ C_H_bot * ε ^ ((2 : ℝ) / 3))
    (hbot_bwd : ∀ w ∈ (Icc δ_u u_land ×ˢ {v₀}) ∪ ((fun u ↦ (u, q u)) '' Icc (z τ_s).1 u_land),
      ∃ s ∈ Icc t₃ τ_s, dist (z s) w ≤ C_H_bot * ε ^ ((2 : ℝ) / 3))
    (hC_div_pos : 0 < C_div_br)
    (hCH_bds : A_br ≤ C_H_all ∧ C_in ≤ C_H_all ∧ C_H_ee ≤ C_H_all ∧ C_H_bot ≤ C_H_all ∧
      2 * max C_div_br C_H_bot ≤ C_H_all ∧ C_q_lip * max C_div_br C_H_bot ≤ C_H_all) :
    let Γ₀ : Set (ℝ × ℝ) :=
      ((fun u ↦ (u, q u)) '' Icc u_f u_land) ∪ (Icc 0 u_f ×ˢ {q u_f}) ∪
        ({0} ×ˢ Icc v₀ (q u_f)) ∪ (Icc 0 u_land ×ˢ {v₀})
    Metric.hausdorffDist ((fun s ↦ z s) '' Icc 0 τ_s) Γ₀ ≤ C_H_all * ε ^ ((2 : ℝ) / 3) := by
  intro Γ₀
  have hε23_nn : 0 ≤ ε ^ ((2 : ℝ) / 3) := (Real.rpow_pos_of_pos hε_pos _).le
  have hCH_nn : 0 ≤ C_H_all * ε ^ ((2 : ℝ) / 3) := mul_nonneg hCH_all_pos.le hε23_nn
  have hτ_pos : 0 < τ_s := lt_of_le_of_lt ht_order.1
    (ht_order.2.1.trans (ht_order.2.2.1.trans (ht_order.2.2.2.1.trans ht_order.2.2.2.2)))
  set M_eb := max C_div_br C_H_bot
  have hCdiv_M : C_div_br ≤ M_eb := le_max_left _ _
  have hCHbot_M : C_H_bot ≤ M_eb := le_max_right _ _
  have hM_CH : M_eb ≤ C_H_all := by
    have h0 : 0 ≤ M_eb := hC_div_pos.le.trans hCdiv_M
    linarith only [h0, hCH_bds.2.2.2.2.1]
  have hu0_abs : |(z 0).1 - u_sec| ≤ M_eb * ε ^ ((2 : ℝ) / 3) := by
    rw [abs_of_pos (sub_pos.mpr hu_star_gt)]
    exact hu_star_bd.trans (mul_le_mul_of_nonneg_right hCHbot_M hε23_nn)
  have huent_abs : |(z t_ent).1 - u_sec| ≤ M_eb * ε ^ ((2 : ℝ) / 3) :=
    huent_near.trans (mul_le_mul_of_nonneg_right hCdiv_M hε23_nn)
  have hΓ_ee_sub :
      ({0} ×ˢ Icc v₀ (q u_f)) ∪ (Icc 0 δ_u ×ˢ {q u_f}) ∪ (Icc 0 δ_u ×ˢ {v₀}) ⊆ Γ₀ := by
    rintro p ((hp | hp) | hp)
    · exact Or.inl (Or.inr hp)
    · exact Or.inl (Or.inl (Or.inr ⟨⟨hp.1.1, hp.1.2.trans hu_f.le⟩, hp.2⟩))
    · exact Or.inr ⟨⟨hp.1.1, hp.1.2.trans (hu_f.le.trans (hu_f_sec.trans hu_sec_land).le)⟩, hp.2⟩
  have hΓ_bot_sub :
      (Icc δ_u u_land ×ˢ {v₀}) ∪ ((fun u ↦ (u, q u)) '' Icc (z τ_s).1 u_land) ⊆ Γ₀ := by
    rintro p (hp | ⟨u, hu, rfl⟩)
    · exact Or.inr ⟨⟨hδ_u.le.trans hp.1.1, hp.1.2⟩, hp.2⟩
    · rw [hz_fix] at hu
      exact Or.inl (Or.inl (Or.inl ⟨u, ⟨hu_f_sec.le.trans (hu_star_gt.le.trans hu.1), hu.2⟩, rfl⟩))
  refine Metric.hausdorffDist_le_of_mem_dist hCH_nn ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    rcases le_or_gt s t_ent with hs0 | hs0
    · refine ⟨(u_sec, q u_sec),
        Or.inl (Or.inl (Or.inl ⟨u_sec, ⟨hu_f_sec.le, hu_sec_land.le⟩, rfl⟩)), ?_⟩
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, ← hv_sec]
      have he := hent_on s ⟨hs.1, hs0⟩
      have hlo : u_sec - M_eb * ε ^ ((2 : ℝ) / 3) ≤ min (z 0).1 (z t_ent).1 :=
        le_min (by linarith only [(abs_le.mp hu0_abs).1])
          (by linarith only [(abs_le.mp huent_abs).1])
      have hhi : max (z 0).1 (z t_ent).1 ≤ u_sec + M_eb * ε ^ ((2 : ℝ) / 3) :=
        max_le (by linarith only [(abs_le.mp hu0_abs).2])
          (by linarith only [(abs_le.mp huent_abs).2])
      have hu_d : |(z s).1 - u_sec| ≤ M_eb * ε ^ ((2 : ℝ) / 3) :=
        abs_le.mpr ⟨(by linarith only [he.1.1, hlo]), (by linarith only [he.1.2, hhi])⟩
      exact max_le (hu_d.trans (mul_le_mul_of_nonneg_right hM_CH hε23_nn))
        (he.2.trans (mul_le_mul_of_nonneg_right (hCdiv_M.trans hM_CH) hε23_nn))
    · rcases le_or_gt s t₁ with hs1 | hs1
      · have hc := hch1_on s ⟨hs0.le, hs1⟩
        refine ⟨((z s).1, q (z s).1), Or.inl (Or.inl (Or.inl ⟨(z s).1, hc.1, rfl⟩)), ?_⟩
        rw [Prod.dist_eq, dist_self, Real.dist_eq]
        exact max_le hCH_nn (hc.2.trans (mul_le_mul_of_nonneg_right hCH_bds.1 hε23_nn))
      · rcases le_or_gt s t₂ with hs2 | hs2
        · have ht := htop_on s ⟨hs1.le, hs2⟩
          refine ⟨((z s).1, q u_f),
            Or.inl (Or.inl (Or.inr ⟨⟨hδ_u.le.trans ht.1.1, ht.1.2⟩, rfl⟩)), ?_⟩
          rw [Prod.dist_eq, dist_self, Real.dist_eq]
          exact max_le hCH_nn (ht.2.trans (mul_le_mul_of_nonneg_right hCH_bds.2.1 hε23_nn))
        · rcases le_or_gt s t₃ with hs3 | hs3
          · obtain ⟨w, hw, hd⟩ := hee_fwd s ⟨hs2.le, hs3⟩
            exact ⟨w, hΓ_ee_sub hw,
              hd.trans (mul_le_mul_of_nonneg_right hCH_bds.2.2.1 hε23_nn)⟩
          · obtain ⟨w, hw, hd⟩ := hbot_fwd s ⟨hs3.le, hs.2⟩
            exact ⟨w, hΓ_bot_sub hw,
              hd.trans (mul_le_mul_of_nonneg_right hCH_bds.2.2.2.1 hε23_nn)⟩
  · rintro w (((⟨u, hu, rfl⟩ | ⟨hu, hv⟩) | ⟨hu, hv⟩) | ⟨hu, hv⟩)
    · rcases le_or_gt u (z t_ent).1 with hle_ent | hgt_ent
      · obtain ⟨s, hs, hus⟩ := intermediate_value_Icc' ht_order.2.1.le
          (hz_cont.fst.continuousOn.mono Subset.rfl) ⟨hz1_u ▸ hu.1, hle_ent⟩
        dsimp only at hus
        have hc := hch1_on s hs
        refine ⟨z s, ⟨s, ⟨ht_order.1.trans hs.1,
          hs.2.trans (ht_order.2.2.1.le.trans (ht_order.2.2.2.1.le.trans ht_order.2.2.2.2.le))⟩,
          rfl⟩, ?_⟩
        rw [dist_comm, Prod.dist_eq, hus, dist_self, Real.dist_eq]
        exact max_le hCH_nn ((hus ▸ hc.2).trans (mul_le_mul_of_nonneg_right hCH_bds.1 hε23_nn))
      · rcases le_or_gt (z 0).1 u with hge_u0 | hlt_u0
        · obtain ⟨s, hs, hd⟩ := hbot_bwd (u, q u) (Or.inr ⟨u, ⟨hz_fix ▸ hge_u0, hu.2⟩, rfl⟩)
          exact ⟨z s, ⟨s, ⟨(ht_order.1.trans (ht_order.2.1.le.trans
            (ht_order.2.2.1.le.trans ht_order.2.2.2.1.le))).trans hs.1, hs.2⟩, rfl⟩,
            (dist_comm _ _).trans_le
              (hd.trans (mul_le_mul_of_nonneg_right hCH_bds.2.2.2.1 hε23_nn))⟩
        · refine ⟨z 0, ⟨0, ⟨le_rfl, hτ_pos.le⟩, rfl⟩, ?_⟩
          rw [dist_comm, Prod.dist_eq, Real.dist_eq, Real.dist_eq, hz02, hv_sec]
          have hu_abs : |u - u_sec| ≤ M_eb * ε ^ ((2 : ℝ) / 3) :=
            abs_le.mpr ⟨by linarith only [(abs_le.mp huent_abs).1, hgt_ent],
              by linarith only [(abs_le.mp hu0_abs).2, hlt_u0]⟩
          have hd1 : |(z 0).1 - u| ≤ (2 * M_eb) * ε ^ ((2 : ℝ) / 3) := by
            have htri : |(z 0).1 - u| ≤ |(z 0).1 - u_sec| + |u_sec - u| := by
              simpa [sub_add_sub_cancel] using abs_add_le ((z 0).1 - u_sec) (u_sec - u)
            rw [abs_sub_comm u_sec u] at htri; linarith only [htri, hu0_abs, hu_abs]
          have hd2 : |q u_sec - q u| ≤ (C_q_lip * M_eb) * ε ^ ((2 : ℝ) / 3) := by
            rw [abs_sub_comm]
            exact (hq_lip u hu).trans
              ((mul_le_mul_of_nonneg_left hu_abs hC_q_lip.le).trans_eq (by ring))
          exact max_le (hd1.trans (mul_le_mul_of_nonneg_right hCH_bds.2.2.2.2.1 hε23_nn))
            (hd2.trans (mul_le_mul_of_nonneg_right hCH_bds.2.2.2.2.2 hε23_nn))
    · rw [show w = (w.1, q u_f) from Prod.ext rfl (mem_singleton_iff.mp hv)]
      rcases le_or_gt w.1 δ_u with hle_du | hgt_du
      · obtain ⟨s, hs, hd⟩ := hee_bwd (w.1, q u_f) (Or.inl (Or.inr ⟨⟨hu.1, hle_du⟩, rfl⟩))
        exact ⟨z s, ⟨s, ⟨(ht_order.1.trans (ht_order.2.1.le.trans ht_order.2.2.1.le)).trans hs.1,
          hs.2.trans ht_order.2.2.2.2.le⟩, rfl⟩,
          (dist_comm _ _).trans_le (hd.trans (mul_le_mul_of_nonneg_right hCH_bds.2.2.1 hε23_nn))⟩
      · obtain ⟨s, hs, hus⟩ := htop_cov w.1 ⟨hgt_du.le, hu.2⟩
        refine ⟨z s, ⟨s, ⟨(ht_order.1.trans ht_order.2.1.le).trans hs.1,
          hs.2.trans (ht_order.2.2.2.1.le.trans ht_order.2.2.2.2.le)⟩, rfl⟩, ?_⟩
        rw [dist_comm, Prod.dist_eq, hus, dist_self, Real.dist_eq]
        exact max_le hCH_nn ((htop_on s hs).2.trans
          (mul_le_mul_of_nonneg_right hCH_bds.2.1 hε23_nn))
    · rw [show w = (0, w.2) from Prod.ext (mem_singleton_iff.mp hu) rfl]
      obtain ⟨s, hs, hd⟩ := hee_bwd (0, w.2) (Or.inl (Or.inl ⟨rfl, hv⟩))
      exact ⟨z s, ⟨s, ⟨(ht_order.1.trans (ht_order.2.1.le.trans ht_order.2.2.1.le)).trans hs.1,
        hs.2.trans ht_order.2.2.2.2.le⟩, rfl⟩,
        (dist_comm _ _).trans_le (hd.trans (mul_le_mul_of_nonneg_right hCH_bds.2.2.1 hε23_nn))⟩
    · rw [show w = (w.1, v₀) from Prod.ext rfl (mem_singleton_iff.mp hv)]
      rcases le_or_gt w.1 δ_u with hle_du | hgt_du
      · obtain ⟨s, hs, hd⟩ := hee_bwd (w.1, v₀) (Or.inr ⟨⟨hu.1, hle_du⟩, rfl⟩)
        exact ⟨z s, ⟨s, ⟨(ht_order.1.trans (ht_order.2.1.le.trans ht_order.2.2.1.le)).trans hs.1,
          hs.2.trans ht_order.2.2.2.2.le⟩, rfl⟩,
          (dist_comm _ _).trans_le (hd.trans (mul_le_mul_of_nonneg_right hCH_bds.2.2.1 hε23_nn))⟩
      · obtain ⟨s, hs, hd⟩ := hbot_bwd (w.1, v₀) (Or.inl ⟨⟨hgt_du.le, hu.2⟩, rfl⟩)
        exact ⟨z s, ⟨s, ⟨(ht_order.1.trans (ht_order.2.1.le.trans
          (ht_order.2.2.1.le.trans ht_order.2.2.2.1.le))).trans hs.1, hs.2⟩, rfl⟩,
          (dist_comm _ _).trans_le
            (hd.trans (mul_le_mul_of_nonneg_right hCH_bds.2.2.2.1 hε23_nn))⟩

end PaperLib.Dynamics
