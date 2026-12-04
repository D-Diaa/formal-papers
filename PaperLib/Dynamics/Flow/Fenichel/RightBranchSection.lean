/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.Flow.Fenichel.SlowManifoldChannel

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Right-Branch Poincaré Section Approach and Core Contraction

Fast logarithmic approach from a horizontal Poincaré section $\{v = v_{\mathrm{sec}}\}$ into the
right-branch rational trapping channel, slow-manifold traversal to the upper fold $u = u_f$, and
$-c_{\mathrm{neg}}/\varepsilon + O(\varepsilon^{-1/3})$ integrated planar divergence under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.Dynamics.rightBranch_section_to_fold`: Poincaré-section approach, rational trapping
  channel traversal to $u = u_f$, and $-c_{\mathrm{neg}}/\varepsilon + O(\varepsilon^{-1/3})$
  integrated divergence.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff NNReal

open ODE PaperLib.ODE

namespace PaperLib.Dynamics

/-! ## 1. Internal Comparison and Approach Helpers -/

private lemma drift_le {ψ ψ' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn ψ (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt ψ (ψ' t) t ∧ ψ' t ≤ M) :
    ψ b ≤ ψ a + M * (b - a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ ψ' hlt hcont fun t ht ↦ (hderiv t ht).1
    have h1 := (div_le_iff₀ (sub_pos.mpr hlt)).mp (hslope.symm ▸ (hderiv c hc).2)
    linarith only [h1]

private lemma drift_ge {ψ ψ' : ℝ → ℝ} {a b m : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn ψ (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt ψ (ψ' t) t ∧ m ≤ ψ' t) :
    ψ a + m * (b - a) ≤ ψ b := by
  have h := drift_le (ψ := fun s ↦ -ψ s) (ψ' := fun s ↦ -ψ' s) (M := -m) hab hcont.neg
    fun t ht ↦ ⟨(hderiv t ht).1.neg, by linarith only [(hderiv t ht).2]⟩
  linarith only [h]

private lemma compact_pos_bounds {α : Type*} [TopologicalSpace α] {K : Set α}
    (hK : IsCompact K) (hKne : K.Nonempty) {ψ : α → ℝ} (hcont : ContinuousOn ψ K)
    (hpos : ∀ p ∈ K, 0 < ψ p) :
    ∃ m M, 0 < m ∧ m ≤ M ∧ ∀ p ∈ K, m ≤ ψ p ∧ ψ p ≤ M := by
  obtain ⟨p₁, hp₁, hmin⟩ := hK.exists_isMinOn hKne hcont
  obtain ⟨p₂, hp₂, hmax⟩ := hK.exists_isMaxOn hKne hcont
  exact ⟨ψ p₁, ψ p₂, hpos p₁ hp₁, hmin hp₂, fun p hp ↦ ⟨hmin hp, hmax hp⟩⟩

private lemma compact_abs_bound {α : Type*} [TopologicalSpace α] {K : Set α}
    (hK : IsCompact K) {ψ : α → ℝ} (hcont : ContinuousOn ψ K) :
    ∃ M > 0, ∀ p ∈ K, |ψ p| ≤ M := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun _ hp ↦ hp.elim⟩
  · obtain ⟨p₀, _, hp₀⟩ := hK.exists_isMaxOn hne hcont.abs
    exact ⟨max |ψ p₀| 1, lt_of_lt_of_le one_pos (le_max_right _ _),
      fun p hp ↦ (hp₀ hp).trans (le_max_left _ _)⟩

private lemma fderiv_apply_contOn {R : Set (ℝ × ℝ)} (hR : IsOpen R) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F R) (w : ℝ × ℝ) : ContinuousOn (fun p ↦ fderiv ℝ F p w) R :=
  ContinuousOn.clm_apply (fun p hp ↦ ((hF.contDiffAt (hR.mem_nhds hp)).fderiv_right (m := 0)
    (by simp)).continuousAt.continuousWithinAt) continuousOn_const

private lemma sol_derivs_open {ε : ℝ} {f g : ℝ × ℝ → ℝ} {U_ext : Set (ℝ × ℝ)}
    {Vtilde : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0} (hLip : LipschitzWith L Vtilde)
    (hV_eq : ∀ p ∈ U_ext, Vtilde p = (f p / ε, g p)) {p₀ : ℝ × ℝ} {s : ℝ}
    (hmem : globalSolution Vtilde hLip p₀ s ∈ U_ext) :
    HasDerivAt (fun r ↦ (globalSolution Vtilde hLip p₀ r).1)
      (f (globalSolution Vtilde hLip p₀ s) / ε) s ∧
    HasDerivAt (fun r ↦ (globalSolution Vtilde hLip p₀ r).2)
      (g (globalSolution Vtilde hLip p₀ s)) s := by
  have hV := hV_eq _ hmem; have hd := hasDerivAt_globalSolution Vtilde hLip p₀ s
  exact ⟨by simpa [Function.comp_def, hV] using
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd,
    by simpa [Function.comp_def, hV] using
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd⟩

private lemma eventually_gt_right_of_hasDerivAt_pos {u : ℝ → ℝ} {a c d : ℝ}
    (hd : HasDerivAt u d a) (h0 : u a = c) (hd_pos : 0 < d) : ∀ᶠ t in 𝓝[>] a, c < u t := by
  have hsl := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono a fun _ hx ↦ ne_of_gt (Set.mem_Ioi.mp hx)) (Ioi_mem_nhds hd_pos)
  filter_upwards [hsl, self_mem_nhdsWithin] with t ht hgt
  change 0 < slope u a t at ht; rw [slope_def_field, h0] at ht
  linarith [(div_pos_iff_of_pos_right (sub_pos.mpr hgt)).mp ht]

private lemma eventually_lt_right_of_hasDerivAt_neg {u : ℝ → ℝ} {a c d : ℝ}
    (hd : HasDerivAt u d a) (h0 : u a = c) (hd_neg : d < 0) : ∀ᶠ t in 𝓝[>] a, u t < c := by
  have hsl := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono a fun _ hx ↦ ne_of_gt (Set.mem_Ioi.mp hx)) (Iio_mem_nhds hd_neg)
  filter_upwards [hsl, self_mem_nhdsWithin] with t ht hgt
  change slope u a t < 0 at ht; rw [slope_def_field, h0] at ht
  linarith [(div_neg_iff.mp ht).resolve_left (fun h ↦ (not_lt.mpr h.2.le) (sub_pos.mpr hgt))]

private lemma first_exit_from_open {a T : ℝ} (haT : a < T) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {z : ℝ → ℝ × ℝ} (hz : Continuous z) (hright : ∀ᶠ t in 𝓝[>] a, z t ∈ U) :
    ∃ tStar ∈ Ioc a T, (∀ t ∈ Ioo a tStar, z t ∈ U) ∧ (tStar < T → z tStar ∉ U) := by
  obtain ⟨η, hη_pos, hη⟩ := Metric.mem_nhdsWithin_iff.mp hright
  set t_a : ℝ := a + min (η / 2) ((T - a) / 2)
  have hta : a < t_a := by linarith [lt_min (half_pos hη_pos) (half_pos (sub_pos.mpr haT))]
  have hle_a : ∀ t ∈ Ioc a t_a, z t ∈ U := fun t ht ↦ hη ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
    linarith [ht.2, min_le_left (η / 2) ((T - a) / 2)], ht.1⟩
  set Bad : Set ℝ := {t ∈ Icc t_a T | z t ∉ U}
  have hcl : IsClosed Bad := isClosed_Icc.inter (hU.isClosed_compl.preimage hz)
  have hbdd : BddBelow Bad := ⟨t_a, fun _ hs ↦ hs.1.1⟩
  by_cases hne : Bad.Nonempty
  · set tStar := sInf Bad
    have hmem : tStar ∈ Bad := hcl.csInf_mem hne hbdd
    have hgt : t_a < tStar := hmem.1.1.lt_of_ne' fun e ↦ hmem.2 (e ▸ hle_a t_a ⟨hta, le_rfl⟩)
    refine ⟨tStar, ⟨hta.trans hgt, hmem.1.2⟩, fun t ht ↦ ?_, fun _ ↦ hmem.2⟩
    rcases le_or_gt t t_a with h1 | h1
    · exact hle_a t ⟨ht.1, h1⟩
    · by_contra hn
      exact absurd (csInf_le hbdd ⟨⟨h1.le, ht.2.le.trans hmem.1.2⟩, hn⟩) (not_le.mpr ht.2)
  · refine ⟨T, ⟨haT, le_rfl⟩, fun t ht ↦ ?_, fun hlt ↦ absurd hlt (lt_irrefl T)⟩
    rcases le_or_gt t t_a with h1 | h1
    · exact hle_a t ⟨ht.1, h1⟩
    · by_contra hn; exact hne ⟨t, ⟨h1.le, ht.2.le⟩, hn⟩

private lemma box_exit_on_Icc {T x1 x2 r : ℝ} (hT : 0 < T) {z : ℝ → ℝ × ℝ} (hz : Continuous z)
    {ψ₁ ψ₂ : ℝ × ℝ → ℝ} (hψ₁ : ∀ p, p.1 ∈ Icc x1 x2 → ContinuousAt ψ₁ p)
    (hψ₂ : ∀ p, p.1 ∈ Icc x1 x2 → ContinuousAt ψ₂ p)
    (hx0 : (z 0).1 ∈ Icc x1 x2) (hψ₁0 : ψ₁ (z 0) < r) (hψ₂0 : 0 < ψ₂ (z 0))
    (hright_x : ∀ᶠ t in 𝓝[>] 0, (z t).1 ∈ Ioo x1 x2) :
    ∃ tStar ∈ Ioc 0 T,
      (∀ t ∈ Ioo 0 tStar, (z t).1 ∈ Ioo x1 x2 ∧ ψ₁ (z t) < r ∧ 0 < ψ₂ (z t)) ∧
      (∀ t ∈ Icc 0 tStar, (z t).1 ∈ Icc x1 x2 ∧ ψ₁ (z t) ≤ r ∧ 0 ≤ ψ₂ (z t)) ∧
      (tStar < T → ¬((z tStar).1 ∈ Ioo x1 x2 ∧ ψ₁ (z tStar) < r ∧ 0 < ψ₂ (z tStar))) := by
  let U : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo x1 x2 ∧ ψ₁ p < r ∧ 0 < ψ₂ p}
  have hU : IsOpen U := isOpen_iff_mem_nhds.mpr fun p hp ↦
    Filter.inter_mem ((isOpen_Ioo.preimage continuous_fst).mem_nhds hp.1)
      (Filter.inter_mem (hψ₁ p (Ioo_subset_Icc_self hp.1) (Iio_mem_nhds hp.2.1))
        (hψ₂ p (Ioo_subset_Icc_self hp.1) (Ioi_mem_nhds hp.2.2)))
  obtain ⟨tStar, htStar_Ioc, hin, hexit⟩ := first_exit_from_open hT hU hz (by
    filter_upwards [hright_x,
      nhdsWithin_le_nhds (((hψ₁ (z 0) hx0).comp hz.continuousAt) (Iio_mem_nhds hψ₁0)),
      nhdsWithin_le_nhds (((hψ₂ (z 0) hx0).comp hz.continuousAt) (Ioi_mem_nhds hψ₂0))]
      with t h1 h2 h3 using ⟨h1, h2, h3⟩)
  refine ⟨tStar, htStar_Ioc, hin, fun t ht ↦ ?_, hexit⟩
  rcases ht.1.eq_or_lt with rfl | hgt
  · exact ⟨hx0, hψ₁0.le, hψ₂0.le⟩
  · rcases ht.2.eq_or_lt with heq | hlt
    · rw [heq]
      have hle : ∀ {u : ℝ → ℝ} {c : ℝ}, ContinuousAt u tStar → (∀ s ∈ Ioo 0 tStar, u s < c) →
          u tStar ≤ c := fun hc hlt ↦
        le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio tStar)))
          (by filter_upwards [Ioo_mem_nhdsLT htStar_Ioc.1] with s hs using (hlt s hs).le)
      have hge : ∀ {u : ℝ → ℝ} {c : ℝ}, ContinuousAt u tStar → (∀ s ∈ Ioo 0 tStar, c < u s) →
          c ≤ u tStar := fun hc hgt ↦
        ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio tStar)))
          (by filter_upwards [Ioo_mem_nhdsLT htStar_Ioc.1] with s hs using (hgt s hs).le)
      have hx1 := hge hz.fst.continuousAt fun s hs ↦ (hin s hs).1.1
      have hx2 := hle hz.fst.continuousAt fun s hs ↦ (hin s hs).1.2
      exact ⟨⟨hx1, hx2⟩,
        hle ((hψ₁ (z tStar) ⟨hx1, hx2⟩).comp hz.continuousAt) fun s hs ↦ (hin s hs).2.1,
        hge ((hψ₂ (z tStar) ⟨hx1, hx2⟩).comp hz.continuousAt) fun s hs ↦ (hin s hs).2.2⟩
    · exact ⟨Ioo_subset_Icc_self (hin t ⟨hgt, hlt⟩).1, (hin t ⟨hgt, hlt⟩).2.1.le,
        (hin t ⟨hgt, hlt⟩).2.2.le⟩

private lemma f_above_below_of_tube {f : ℝ × ℝ → ℝ} {q : ℝ → ℝ} {R : Set (ℝ × ℝ)}
    {a b δ₀ m_Y M_Y : ℝ} (hR : IsOpen R) (hf_c1 : ContDiffOn ℝ 1 f R)
    (hN₀_sub : {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ |p.2 - q p.1| ≤ δ₀} ⊆ R)
    (hf_null : ∀ u ∈ Icc a b, f (u, q u) = 0)
    (hfy : ∀ p ∈ {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ |p.2 - q p.1| ≤ δ₀},
      -M_Y ≤ fderiv ℝ f p (0, 1) ∧ fderiv ℝ f p (0, 1) ≤ -m_Y) :
    (∀ u ∈ Icc a b, ∀ v, q u ≤ v → v - q u ≤ δ₀ →
      -M_Y * (v - q u) ≤ f (u, v) ∧ f (u, v) ≤ -m_Y * (v - q u)) ∧
    (∀ u ∈ Icc a b, ∀ v, v ≤ q u → q u - v ≤ δ₀ →
      m_Y * (q u - v) ≤ f (u, v) ∧ f (u, v) ≤ M_Y * (q u - v)) := by
  have hd_v : ∀ u ∈ Icc a b, ∀ w, |w - q u| ≤ δ₀ →
      HasDerivAt (fun t ↦ f (u, t)) (fderiv ℝ f (u, w) (0, 1)) w := fun u hu w hw ↦ by
    have hdiff : DifferentiableAt ℝ f (u, w) :=
      (hf_c1.contDiffAt (x := (u, w)) (hR.mem_nhds (hN₀_sub ⟨hu, hw⟩))).differentiableAt (by simp)
    simpa [Function.comp_def] using
      hdiff.hasFDerivAt.comp_hasDerivAt w ((hasDerivAt_const w u).prodMk (hasDerivAt_id' w))
  refine ⟨fun u hu v hge hle ↦ ?_, fun u hu v hle hge ↦ ?_⟩
  · have hmem : ∀ w ∈ Icc (q u) v, |w - q u| ≤ δ₀ := fun w hw ↦ by
      rw [abs_of_nonneg (sub_nonneg.mpr hw.1)]; linarith only [hw.2, hle]
    have hc : ContinuousOn (fun t ↦ f (u, t)) (Icc (q u) v) :=
      fun w hw ↦ (hd_v u hu w (hmem w hw)).continuousAt.continuousWithinAt
    have hhi := drift_le (M := -m_Y) hge hc fun w hw ↦
      ⟨hd_v u hu w (hmem w (Ioo_subset_Icc_self hw)),
       (hfy (u, w) ⟨hu, hmem w (Ioo_subset_Icc_self hw)⟩).2⟩
    have hlo := drift_ge (m := -M_Y) hge hc fun w hw ↦
      ⟨hd_v u hu w (hmem w (Ioo_subset_Icc_self hw)),
       (hfy (u, w) ⟨hu, hmem w (Ioo_subset_Icc_self hw)⟩).1⟩
    rw [hf_null u hu, zero_add] at hhi hlo
    exact ⟨hlo, hhi⟩
  · have hmem : ∀ w ∈ Icc v (q u), |w - q u| ≤ δ₀ := fun w hw ↦ by
      rw [abs_of_nonpos (sub_nonpos.mpr hw.2)]; linarith only [hw.1, hge]
    have hc : ContinuousOn (fun t ↦ f (u, t)) (Icc v (q u)) :=
      fun w hw ↦ (hd_v u hu w (hmem w hw)).continuousAt.continuousWithinAt
    have hhi := drift_le (M := -m_Y) hle hc fun w hw ↦
      ⟨hd_v u hu w (hmem w (Ioo_subset_Icc_self hw)),
       (hfy (u, w) ⟨hu, hmem w (Ioo_subset_Icc_self hw)⟩).2⟩
    have hlo := drift_ge (m := -M_Y) hle hc fun w hw ↦
      ⟨hd_v u hu w (hmem w (Ioo_subset_Icc_self hw)),
       (hfy (u, w) ⟨hu, hmem w (Ioo_subset_Icc_self hw)⟩).1⟩
    rw [hf_null u hu] at hhi hlo
    exact ⟨by linarith only [hhi], by linarith only [hlo]⟩

private lemma approach_time_log_eps {T a0 b0 δ ε : ℝ} (hT : 0 ≤ T)
    (ha0 : 0 < a0) (hb0 : 0 < b0) (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {u u' : ℝ → ℝ} (hcont : ContinuousOn u (Icc 0 T))
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt u (u' t) t) (h0 : u 0 ≤ δ) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ u t)
    (hdecay : ∀ t ∈ Ioo 0 T, u' t ≤ -(a0 / ε * u t + b0)) :
    T ≤ (1 / a0 * max (Real.log (1 + a0 * δ / b0)) 1) * ε * (1 + Real.log (1 / ε)) := by
  have hlog := approach_time_log_bound hT (div_pos ha0 hε) hb0 hcont hderiv h0 hnn hdecay
  have hK : 0 < a0 * δ / b0 := div_pos (mul_pos ha0 hδ) hb0
  have hlog_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).mpr hε1)
  have hle : Real.log (1 + a0 * δ / b0 / ε) ≤
      max (Real.log (1 + a0 * δ / b0)) 1 * (1 + Real.log (1 / ε)) := by
    have h1 := Real.log_le_log (by positivity) (by
      have := (one_le_div hε).mpr hε1
      linarith [show (1 + a0 * δ / b0) * (1 / ε) = 1 / ε + a0 * δ / b0 / ε by ring] :
        1 + a0 * δ / b0 / ε ≤ (1 + a0 * δ / b0) * (1 / ε))
    rw [Real.log_mul (by positivity) (by positivity)] at h1
    nlinarith [le_max_left (Real.log (1 + a0 * δ / b0)) 1,
      le_max_right (Real.log (1 + a0 * δ / b0)) 1]
  rw [show 1 / (a0 / ε) = 1 / a0 * ε by field_simp [ha0.ne', hε.ne'],
    show a0 / ε * δ / b0 = a0 * δ / b0 / ε by ring] at hlog
  exact hlog.trans ((mul_le_mul_of_nonneg_left hle
    (mul_pos (div_pos one_pos ha0) hε).le).trans_eq (by ring))

private lemma eps_log_le_four_rpow_two_thirds {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ε * (1 + Real.log (1 / ε)) ≤ 4 * ε ^ ((2 : ℝ) / 3) := by
  have hlog3 : Real.log (1 / ε) ≤ 3 * (1 / ε) ^ ((1 : ℝ) / 3) := by
    have h1 := Real.log_le_sub_one_of_pos
      (Real.rpow_pos_of_pos (one_div_pos.mpr hε) ((1 : ℝ) / 3))
    rw [Real.log_rpow (one_div_pos.mpr hε)] at h1; linarith only [h1]
  have h13 : (1 / ε) ^ ((1 : ℝ) / 3) = ε ^ (-(1 : ℝ) / 3) := by
    rw [one_div, Real.inv_rpow hε.le, ← Real.rpow_neg hε.le]; ring_nf
  have h1_le : 1 ≤ ε ^ (-(1 : ℝ) / 3) := by
    rw [← h13, one_div, Real.inv_rpow hε.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hε _)).mpr
      (Real.rpow_le_one hε.le hε1 (by norm_num))
  have hpow : ε * ε ^ (-(1 : ℝ) / 3) = ε ^ ((2 : ℝ) / 3) := by
    rw [show ε * ε ^ (-(1 : ℝ) / 3) = ε ^ (1 : ℝ) * ε ^ (-(1 : ℝ) / 3) by simp,
      ← Real.rpow_add hε]; norm_num
  rw [h13] at hlog3
  have hp := mul_le_mul_of_nonneg_left (by linarith only [hlog3, h1_le] :
    1 + Real.log (1 / ε) ≤ 4 * ε ^ (-(1 : ℝ) / 3)) hε.le
  linarith only [hp, hpow, show ε * (4 * ε ^ (-(1 : ℝ) / 3)) = 4 * (ε * ε ^ (-(1 : ℝ) / 3))
    by ring]

private lemma right_above_decay_bound {m_Y M_G c₁ A ε u_f u_sec u_land ut wt dq fval gval : ℝ}
    (hm_y : 0 < m_Y) (hc₁ : 0 < c₁) (hA_pos : 0 < A) (hA_lin : 4 * M_G < c₁ * m_Y * A)
    (hε_pos : 0 < ε) (hε1 : ε ≤ 1) (huf_sec : 0 < u_sec - u_f) (hu_land : ut ≤ u_land)
    (hut_ge : u_sec - (u_sec - u_f) / 4 ≤ ut)
    (hε_13 : ε ^ ((1 : ℝ) / 3) ≤ 3 * (u_sec - u_f) / 4)
    (hw_ge : (3 / 4 : ℝ) * (A * ε / (ut - u_f + ε ^ ((1 : ℝ) / 3))) ≤ wt)
    (hf_le : fval ≤ -m_Y * wt) (hdq : c₁ * (ut - u_f) ≤ -dq) (hg_le : gval ≤ M_G) :
    gval - dq * (fval / ε) ≤
      -(c₁ * (3 * (u_sec - u_f) / 4) * m_Y / (6 * ε) * wt +
        c₁ * (3 * (u_sec - u_f) / 4) * m_Y * ((3 / 4 : ℝ) * A / (u_land - u_f + 1)) / 6) := by
  set c_sec := c₁ * (3 * (u_sec - u_f) / 4)
  set b₀ := (3 / 4 : ℝ) * A / (u_land - u_f + 1)
  have hc_sec : 0 < c_sec := mul_pos hc₁ (by positivity)
  have huf_ge : 3 * (u_sec - u_f) / 4 ≤ ut - u_f := by linarith only [hut_ge]
  have hut_uf : u_f ≤ ut := by linarith only [huf_ge, huf_sec]
  have hD_pos : 0 < ut - u_f + ε ^ ((1 : ℝ) / 3) := by
    linarith [Real.rpow_pos_of_pos hε_pos ((1 : ℝ) / 3)]
  have hwt_nn : 0 ≤ wt := by linarith [hw_ge, div_pos (mul_pos hA_pos hε_pos) hD_pos]
  have hnf_ge : m_Y * wt / ε ≤ -fval / ε :=
    div_le_div_of_nonneg_right (by linarith only [hf_le]) hε_pos.le
  have hterm_ge : c₁ * (ut - u_f) * (m_Y * wt / ε) ≤ (-dq) * (-fval / ε) :=
    mul_le_mul hdq hnf_ge (by positivity) (by nlinarith only [hc₁, hut_uf, hdq])
  have hfrac : (1 : ℝ) / 2 ≤ (ut - u_f) / (ut - u_f + ε ^ ((1 : ℝ) / 3)) := by
    rw [div_le_div_iff₀ two_pos hD_pos]; linarith only [huf_ge, hε_13]
  have hbig : (3 / 2 : ℝ) * M_G < c₁ * (ut - u_f) * (m_Y * wt / ε) := by
    have h2 := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw_ge hm_y.le) hε_pos.le)
      (mul_nonneg hc₁.le (sub_nonneg.mpr hut_uf))
    rw [show c₁ * (ut - u_f) * (m_Y * ((3 / 4) * (A * ε / (ut - u_f + ε ^ ((1 : ℝ) / 3)))) / ε) =
        (3 / 4) * (c₁ * m_Y * A) * ((ut - u_f) / (ut - u_f + ε ^ ((1 : ℝ) / 3))) by
      field_simp [hε_pos.ne', hD_pos.ne']] at h2
    nlinarith [mul_pos (mul_pos hc₁ hm_y) hA_pos]
  have h13 : (1 / 3 : ℝ) * (c_sec * (m_Y * wt / ε)) ≤
      (1 / 3) * (c₁ * (ut - u_f) * (m_Y * wt / ε)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left huf_ge hc₁.le) (by positivity)) (by norm_num)
  have hwb0 : b₀ * ε ≤ wt := by
    have hden_le : ut - u_f + ε ^ ((1 : ℝ) / 3) ≤ u_land - u_f + 1 := by
      linarith [Real.rpow_le_one hε_pos.le hε1 (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    have hr_ge : A * ε / (u_land - u_f + 1) ≤ A * ε / (ut - u_f + ε ^ ((1 : ℝ) / 3)) :=
      div_le_div_of_nonneg_left (by positivity) hD_pos hden_le
    linarith [show b₀ * ε = (3 / 4) * (A * ε / (u_land - u_f + 1)) by dsimp [b₀]; ring]
  have hsplit : c_sec * m_Y / (6 * ε) * wt + c_sec * m_Y * b₀ / 6 ≤
      (1 / 3 : ℝ) * (c_sec * (m_Y * wt / ε)) := by
    have h1 := mul_le_mul_of_nonneg_left hwb0 (by positivity : 0 ≤ c_sec * m_Y / (6 * ε))
    linarith [show c_sec * m_Y / (6 * ε) * (b₀ * ε) = c_sec * m_Y * b₀ / 6 by
        field_simp [hε_pos.ne'],
      show (1 / 3 : ℝ) * (c_sec * (m_Y * wt / ε)) = 2 * (c_sec * m_Y / (6 * ε) * wt) by ring]
  have hsign : dq * (fval / ε) = (-dq) * (-fval / ε) := by ring
  linarith only [hterm_ge, hbig, h13, hsplit, hg_le, hsign]

private lemma q_near_section_bound {q : ℝ → ℝ} {u_f u_sec u_land v_sec δ₀ c₁ C₁ δ_S u₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) (hu_f_land : u_f < u_land)
    (hδS_pos : 0 < δ_S) (hδS_uf : δ_S < (u_sec - u_f) / 4)
    (hδS_ul : δ_S < (u_land - u_sec) / 4)
    (hδS_C : δ_S ≤ δ₀ / (4 * (C₁ * (u_land - u_f))))
    (hq_diff : ∀ u ∈ Ioo (u_f - δ₀) (u_land + δ₀), DifferentiableAt ℝ q u)
    (hdq : ∀ u ∈ Icc u_f (u_land + δ₀ / 2),
      c₁ * (u - u_f) ≤ -deriv q u ∧ -deriv q u ≤ C₁ * (u - u_f))
    (hv_sec : v_sec = q u_sec) (hu₀ : u₀ ∈ Icc (u_sec - δ_S) (u_sec + δ_S)) :
    |q u₀ - v_sec| ≤ δ₀ / 4 := by
  set C_sec := C₁ * (u_land - u_f)
  have hC_sec : 0 < C_sec := mul_pos hC₁ (sub_pos.mpr hu_f_land)
  rw [hv_sec]
  have hlip : ∀ a b : ℝ, a ≤ b → a ∈ Icc (u_sec - δ_S) (u_sec + δ_S) →
      b ∈ Icc (u_sec - δ_S) (u_sec + δ_S) → |q b - q a| ≤ C_sec * (b - a) :=
    fun a b hab ha hb ↦ by
      have hsub : Icc a b ⊆ Icc u_f (u_land + δ₀ / 2) := fun u hu ↦
        ⟨by linarith only [ha.1, hu.1, hδS_uf, hδS_pos],
         by linarith only [hb.2, hu.2, hδS_ul, hδS_pos, hδ₀]⟩
      have hlo := drift_ge (m := -C_sec) hab
        (fun u hu ↦ (hq_diff u ⟨by linarith only [(hsub hu).1, hδ₀],
          by linarith only [(hsub hu).2, hδ₀]⟩).continuousAt.continuousWithinAt)
        fun u hu ↦ by
          have huI := hsub (Ioo_subset_Icc_self hu)
          have h1 := (hdq u huI).2
          have hu_le : u - u_f ≤ u_land - u_f := by
            linarith only [hb.2, hu.2, hδS_ul, hδS_pos]
          exact ⟨(hq_diff u ⟨by linarith only [huI.1, hδ₀],
            by linarith only [huI.2, hδ₀]⟩).hasDerivAt,
            by dsimp [C_sec]; nlinarith only [h1, hu_le, hC₁]⟩
      have hhi := drift_le (M := 0) hab
        (fun u hu ↦ (hq_diff u ⟨by linarith only [(hsub hu).1, hδ₀],
          by linarith only [(hsub hu).2, hδ₀]⟩).continuousAt.continuousWithinAt)
        fun u hu ↦ by
          have huI := hsub (Ioo_subset_Icc_self hu)
          exact ⟨(hq_diff u ⟨by linarith only [huI.1, hδ₀],
            by linarith only [huI.2, hδ₀]⟩).hasDerivAt,
            by nlinarith only [(hdq u huI).1, huI.1, hc₁]⟩
      simp only [zero_mul, add_zero] at hhi
      have hnn := mul_nonneg hC_sec.le (sub_nonneg.mpr hab)
      exact abs_le.mpr ⟨by linarith only [hlo], by linarith only [hhi, hnn]⟩
  have hsec_mem : u_sec ∈ Icc (u_sec - δ_S) (u_sec + δ_S) :=
    ⟨by linarith only [hδS_pos], by linarith only [hδS_pos]⟩
  have hbd : |q u₀ - q u_sec| ≤ C_sec * δ_S := (le_total u₀ u_sec).elim
    (fun hle ↦ by
      rw [abs_sub_comm]
      exact (hlip u₀ u_sec hle hu₀ hsec_mem).trans
        (mul_le_mul_of_nonneg_left (by linarith only [hu₀.1]) hC_sec.le))
    (fun hge ↦ (hlip u_sec u₀ hge hsec_mem hu₀).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hu₀.2]) hC_sec.le))
  exact hbd.trans ((mul_le_mul_of_nonneg_left hδS_C hC_sec.le).trans_eq
    (by field_simp [hC_sec.ne']))

/-! ## 2. Right-Branch Section Approach and Core Contraction Theorem -/

private lemma rightBranch_div_bound {f g : ℝ × ℝ → ℝ} {q : ℝ → ℝ}
    {R U_ext : Set (ℝ × ℝ)} {u_f u_sec u_land δ₀ m_Y c₁ L_Fu A M_fu M_gv : ℝ}
    {C_log τ_br c_core c_Fu c_neg C_div_br ε t_ent r_b r_a t_M : ℝ}
    {Vtilde : ℝ × ℝ → ℝ × ℝ} {z : ℝ → ℝ × ℝ}
    (hu_f_sec : u_f < u_sec) (hu_sec_land : u_sec < u_land) (hδ₀ : 0 < δ₀)
    (hm_y : 0 < m_Y) (hc₁ : 0 < c₁) (hL_Fu : 0 < L_Fu) (hA_pos : 0 < A)
    (hM_fu : 0 < M_fu) (hM_gv : 0 < M_gv) (hClog_pos : 0 < C_log)
    (hc_Fu_pos : 0 < c_Fu) (hc_Fu_def : c_Fu = m_Y * c₁ * ((u_sec - u_f) / 4) / 2)
    (hc_neg_def : c_neg = c_Fu * c_core / 2)
    (hCdiv_ge4 : 4 * C_log * (M_fu + M_gv) + τ_br * (L_Fu * A + M_gv) ≤ C_div_br)
    (hR_open : IsOpen R) (hU_open : IsOpen U_ext) (hU_R : U_ext ⊆ R)
    (hN₀_U : {p : ℝ × ℝ | p.1 ∈ Icc (u_f - δ₀) (u_land + δ₀) ∧ |p.2 - q p.1| ≤ δ₀} ⊆ U_ext)
    (hf_c1 : ContDiffOn ℝ 1 f R) (hg_c1 : ContDiffOn ℝ 1 g R)
    (hV_eq : ∀ p ∈ U_ext, Vtilde p = (f p / ε, g p)) (hV_c2 : ContDiff ℝ 2 Vtilde)
    (hq_diff : ∀ u ∈ Ioo (u_f - δ₀) (u_land + δ₀), DifferentiableAt ℝ q u)
    (hfy : ∀ p ∈ {p : ℝ × ℝ | p.1 ∈ Icc (u_f - δ₀) (u_land + δ₀) ∧ |p.2 - q p.1| ≤ δ₀},
      fderiv ℝ f p (0, 1) ≤ -m_Y)
    (hdq : ∀ u ∈ Icc u_f (u_land + δ₀ / 2), c₁ * (u - u_f) ≤ -deriv q u)
    (hfu_null_eq : ∀ u ∈ Ioo (u_f - δ₀) (u_land + δ₀), DifferentiableAt ℝ q u →
      fderiv ℝ f (u, q u) (1, 0) = -fderiv ℝ f (u, q u) (0, 1) * deriv q u)
    (hfu_lip : ∀ u ∈ Icc (u_f - δ₀) (u_land + δ₀), ∀ v, |v - q u| ≤ δ₀ →
      |fderiv ℝ f (u, v) (1, 0) - fderiv ℝ f (u, q u) (1, 0)| ≤ L_Fu * |v - q u|)
    (hfu_bd : ∀ p ∈ {p : ℝ × ℝ | p.1 ∈ Icc (u_f - δ₀) (u_land + δ₀) ∧ |p.2 - q p.1| ≤ δ₀},
      |fderiv ℝ f p (1, 0)| ≤ M_fu)
    (hgv_bd : ∀ p ∈ {p : ℝ × ℝ | p.1 ∈ Icc (u_f - δ₀) (u_land + δ₀) ∧ |p.2 - q p.1| ≤ δ₀},
      |fderiv ℝ g p (0, 1)| ≤ M_gv)
    (hε_pos : 0 < ε) (hε1 : ε ≤ 1) (hε_rad : A * ε ^ ((2 : ℝ) / 3) ≤ δ₀ / 2)
    (hr_Fu : ε ^ ((2 : ℝ) / 3) ≤ c_Fu / (L_Fu * A)) (hε_gv : ε < c_Fu / (2 * M_gv))
    (hz_cont : Continuous z) (ht_ent_nn : 0 ≤ t_ent) (ht_M_pos : 0 < t_M)
    (htent_23 : t_ent ≤ 4 * C_log * ε ^ ((2 : ℝ) / 3)) (htf_le : t_ent + t_M ≤ τ_br)
    (huent_sub : (z t_ent).1 ∈ Icc u_f (u_land + δ₀ / 2))
    (hmem_N₀_all : ∀ s ∈ Icc 0 (t_ent + t_M),
      (z s).1 ∈ Icc u_f (u_land + δ₀) ∧ |(z s).2 - q (z s).1| ≤ δ₀)
    (hch_on : ∀ r ∈ Icc 0 t_M,
      (z (t_ent + r)).1 ∈ Icc u_f (z t_ent).1 ∧
      0 ≤ (z (t_ent + r)).2 - q (z (t_ent + r)).1 ∧
      (z (t_ent + r)).2 - q (z (t_ent + r)).1 <
        channelRadius A ε (-u_f) (-(z (t_ent + r)).1))
    (hch_anti : AntitoneOn (fun r ↦ (z (t_ent + r)).1) (Icc 0 t_M))
    (hr_b : r_b ∈ Icc 0 t_M) (hr_a_sub : r_a ∈ Icc r_b t_M) (hrb_lt_ra : r_b < r_a)
    (hurb : (z (t_ent + r_b)).1 = u_f + 3 * (u_sec - u_f) / 4)
    (hura : (z (t_ent + r_a)).1 = u_f + (u_sec - u_f) / 4)
    (hcore_len : c_core ≤ r_a - r_b) :
    ∫ s in (0 : ℝ)..(t_ent + t_M), planarDiv Vtilde (z s) ≤
      -c_neg / ε + C_div_br * ε ^ (-(1 : ℝ) / 3) := by
  let N₀ : Set (ℝ × ℝ) := {p | p.1 ∈ Icc (u_f - δ₀) (u_land + δ₀) ∧ |p.2 - q p.1| ≤ δ₀}
  set t_f := t_ent + t_M
  set u_a := u_f + (u_sec - u_f) / 4
  set u_b := u_f + 3 * (u_sec - u_f) / 4
  have hdiv_cont : Continuous (planarDiv Vtilde) :=
    (continuous_fst.comp ((hV_c2.continuous_fderiv (by simp)).clm_apply continuous_const)).add
      (continuous_snd.comp ((hV_c2.continuous_fderiv (by simp)).clm_apply continuous_const))
  have hd_int : ∀ a b : ℝ, IntervalIntegrable (fun s ↦ planarDiv Vtilde (z s)) volume a b :=
    fun a b ↦ (hdiv_cont.comp hz_cont).intervalIntegrable (μ := volume) a b
  set t_b := t_ent + r_b
  set t_a := t_ent + r_a
  have h1_le_13 : 1 ≤ ε ^ (-(1 : ℝ) / 3) := by
    rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hε_pos.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hε_pos _)).mpr
      (Real.rpow_le_one hε_pos.le hε1 (by norm_num))
  have hint1 : ∫ s in (0 : ℝ)..t_ent, planarDiv Vtilde (z s) ≤
      4 * C_log * (M_fu + M_gv) * ε ^ (-(1 : ℝ) / 3) := by
    have hmono := intervalIntegral.integral_mono_on (f := fun s ↦ planarDiv Vtilde (z s))
      (μ := volume) ht_ent_nn (hd_int 0 t_ent)
      intervalIntegrable_const (g := fun _ ↦ M_fu / ε + M_gv) fun s hs ↦ by
        have hs_f : s ∈ Icc 0 t_f :=
          ⟨hs.1, hs.2.trans (by dsimp [t_f]; linarith only [ht_M_pos])⟩
        have hNs : z s ∈ N₀ := ⟨⟨by linarith only [(hmem_N₀_all s hs_f).1.1, hδ₀],
          (hmem_N₀_all s hs_f).1.2⟩, (hmem_N₀_all s hs_f).2⟩
        rw [planarDiv_slowFast_open hR_open hU_open hU_R hf_c1 hg_c1 hV_eq (hN₀_U hNs)]
        have h1 := div_le_div_of_nonneg_right (abs_le.mp (hfu_bd (z s) hNs)).2 hε_pos.le
        have h2 := (abs_le.mp (hgv_bd (z s) hNs)).2
        linarith only [h1, h2]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    have hpow1 : ε ^ ((2 : ℝ) / 3) / ε = ε ^ (-(1 : ℝ) / 3) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hε_pos]; norm_num
    have hpow2 : ε ^ ((2 : ℝ) / 3) ≤ ε ^ (-(1 : ℝ) / 3) :=
      (Real.rpow_le_one hε_pos.le hε1 (by norm_num)).trans h1_le_13
    have hprod := mul_le_mul_of_nonneg_right htent_23 (by positivity : 0 ≤ M_fu / ε + M_gv)
    have hsplit : 4 * C_log * ε ^ ((2 : ℝ) / 3) * (M_fu / ε + M_gv) =
        4 * C_log * M_fu * (ε ^ ((2 : ℝ) / 3) / ε) + 4 * C_log * M_gv * ε ^ ((2 : ℝ) / 3) := by
      ring
    rw [hsplit, hpow1] at hprod
    have hle_gv := mul_le_mul_of_nonneg_left hpow2 (by positivity : 0 ≤ 4 * C_log * M_gv)
    linarith only [hmono, hprod, hle_gv]
  have hdiv_ch : ∀ s ∈ Icc t_ent t_f,
      planarDiv Vtilde (z s) ≤
        fderiv ℝ f ((z s).1, q (z s).1) (1, 0) / ε + (L_Fu * A + M_gv) * ε ^ (-(1 : ℝ) / 3) :=
    fun s hs ↦ by
      have hc := hch_on (s - t_ent)
        ⟨sub_nonneg.mpr hs.1, by dsimp [t_f] at hs; linarith only [hs.2]⟩
      rw [show t_ent + (s - t_ent) = s by ring] at hc
      have hrad := channelRadius_le hA_pos hε_pos
        (show -(z s).1 ≤ -u_f by linarith only [hc.1.1])
      have hNs : z s ∈ N₀ :=
        ⟨⟨by linarith only [hc.1.1, hδ₀], by linarith only [hc.1.2, huent_sub.2, hδ₀]⟩,
         by rw [abs_of_nonneg hc.2.1]; linarith only [hc.2.2, hrad, hε_rad, hδ₀]⟩
      rw [planarDiv_slowFast_open hR_open hU_open hU_R hf_c1 hg_c1 hV_eq (hN₀_U hNs)]
      have hlip_s := (abs_le.mp (hfu_lip (z s).1 hNs.1 (z s).2 hNs.2)).2
      have habs_w : |(z s).2 - q (z s).1| ≤ A * ε ^ ((2 : ℝ) / 3) := by
        rw [abs_of_nonneg hc.2.1]; linarith only [hc.2.2, hrad]
      have hfu_le : fderiv ℝ f (z s) (1, 0) ≤
          fderiv ℝ f ((z s).1, q (z s).1) (1, 0) + L_Fu * A * ε ^ ((2 : ℝ) / 3) := by
        have hm := mul_le_mul_of_nonneg_left habs_w hL_Fu.le
        linarith only [hlip_s, hm, show L_Fu * (A * ε ^ ((2 : ℝ) / 3)) =
          L_Fu * A * ε ^ ((2 : ℝ) / 3) by ring]
      have hfu_div := div_le_div_of_nonneg_right hfu_le hε_pos.le
      rw [add_div, mul_div_assoc, show ε ^ ((2 : ℝ) / 3) / ε = ε ^ (-(1 : ℝ) / 3) by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hε_pos]; norm_num] at hfu_div
      have hgv_le : fderiv ℝ g (z s) (0, 1) ≤ M_gv * ε ^ (-(1 : ℝ) / 3) :=
        (abs_le.mp (hgv_bd (z s) hNs)).2.trans
          ((mul_one M_gv).symm.trans_le (mul_le_mul_of_nonneg_left h1_le_13 hM_gv.le))
      linarith only [hfu_div, hgv_le]
  have hfu_null_np : ∀ s ∈ Icc t_ent t_f, fderiv ℝ f ((z s).1, q (z s).1) (1, 0) ≤ 0 :=
    fun s hs ↦ by
      have hc := hch_on (s - t_ent)
        ⟨sub_nonneg.mpr hs.1, by dsimp [t_f] at hs; linarith only [hs.2]⟩
      rw [show t_ent + (s - t_ent) = s by ring] at hc
      have hus_sub : (z s).1 ∈ Icc u_f (u_land + δ₀ / 2) := ⟨hc.1.1, hc.1.2.trans huent_sub.2⟩
      have hus_Ioo : (z s).1 ∈ Ioo (u_f - δ₀) (u_land + δ₀) :=
        ⟨by linarith only [hus_sub.1, hδ₀], by linarith only [hus_sub.2, hδ₀]⟩
      rw [hfu_null_eq _ hus_Ioo (hq_diff _ hus_Ioo)]
      have hfy_np := hfy ((z s).1, q (z s).1) ⟨Ioo_subset_Icc_self hus_Ioo, by simp [hδ₀.le]⟩
      have hdq_np : deriv q (z s).1 ≤ 0 := by nlinarith only [hdq (z s).1 hus_sub, hus_sub.1, hc₁]
      nlinarith only [hfy_np, hm_y, hdq_np]
  have hint2 : ∫ s in t_ent..t_b, planarDiv Vtilde (z s) ≤
      (t_b - t_ent) * ((L_Fu * A + M_gv) * ε ^ (-(1 : ℝ) / 3)) := by
    have hle_tb : t_ent ≤ t_b := by dsimp [t_b]; linarith only [hr_b.1]
    have hmono := intervalIntegral.integral_mono_on (f := fun s ↦ planarDiv Vtilde (z s))
      (g := fun _ ↦ (L_Fu * A + M_gv) * ε ^ (-(1 : ℝ) / 3))
      (μ := volume) hle_tb (hd_int t_ent t_b)
      intervalIntegrable_const fun s hs ↦ by
        have hs_ch : s ∈ Icc t_ent t_f :=
          ⟨hs.1, hs.2.trans (by dsimp [t_b, t_f]; linarith only [hr_b.2])⟩
        have hnp := div_nonpos_of_nonpos_of_nonneg (hfu_null_np s hs_ch) hε_pos.le
        linarith only [hdiv_ch s hs_ch, hnp]
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono; exact hmono
  have hint3 : ∫ s in t_b..t_a, planarDiv Vtilde (z s) ≤ -c_neg / ε := by
    have hle_ba : t_b ≤ t_a := by dsimp [t_b, t_a]; linarith only [hrb_lt_ra]
    have hmono := intervalIntegral.integral_mono_on (f := fun s ↦ planarDiv Vtilde (z s))
      (μ := volume) hle_ba (hd_int t_b t_a)
      intervalIntegrable_const (g := fun _ ↦ -(c_Fu / (2 * ε))) fun s hs ↦ by
        have hr_mem : s - t_ent ∈ Icc r_b r_a :=
          ⟨by dsimp [t_b] at hs; linarith only [hs.1], by dsimp [t_a] at hs; linarith only [hs.2]⟩
        have hr0 : s - t_ent ∈ Icc 0 t_M :=
          ⟨hr_b.1.trans hr_mem.1, hr_mem.2.trans hr_a_sub.2⟩
        have hu_ge_a : u_a ≤ (z s).1 := by
          have hm := hch_anti hr0 ⟨hr_b.1.trans hr_a_sub.1, hr_a_sub.2⟩ hr_mem.2
          dsimp only at hm
          rwa [show t_ent + (s - t_ent) = s by ring, hura] at hm
        have hu_le_b : (z s).1 ≤ u_b := by
          have hm := hch_anti ⟨hr_b.1, hr_b.2⟩ hr0 hr_mem.1
          dsimp only at hm
          rwa [show t_ent + (s - t_ent) = s by ring, hurb] at hm
        have hc := hch_on (s - t_ent) hr0
        rw [show t_ent + (s - t_ent) = s by ring] at hc
        have hrad := channelRadius_le hA_pos hε_pos (show -(z s).1 ≤ -u_f by linarith only [hc.1.1])
        have hNs : z s ∈ N₀ :=
          ⟨⟨by linarith only [hc.1.1, hδ₀], by linarith only [hc.1.2, huent_sub.2, hδ₀]⟩,
           by rw [abs_of_nonneg hc.2.1]; linarith only [hc.2.2, hrad, hε_rad, hδ₀]⟩
        rw [planarDiv_slowFast_open hR_open hU_open hU_R hf_c1 hg_c1 hV_eq (hN₀_U hNs)]
        have hus_sub : (z s).1 ∈ Icc u_f (u_land + δ₀ / 2) :=
          ⟨by dsimp [u_a] at hu_ge_a; linarith only [hu_ge_a, hu_f_sec],
           by dsimp [u_b] at hu_le_b; linarith only [hu_le_b, hu_f_sec, hu_sec_land, hδ₀]⟩
        have hus_Ioo : (z s).1 ∈ Ioo (u_f - δ₀) (u_land + δ₀) :=
          ⟨by linarith only [hus_sub.1, hδ₀], by linarith only [hus_sub.2, hδ₀]⟩
        have hnull_fu : fderiv ℝ f ((z s).1, q (z s).1) (1, 0) ≤ -(2 * c_Fu) := by
          rw [hfu_null_eq _ hus_Ioo (hq_diff _ hus_Ioo)]
          have hfy_le := hfy ((z s).1, q (z s).1) ⟨Ioo_subset_Icc_self hus_Ioo, by simp [hδ₀.le]⟩
          have hdq_ge : c₁ * ((u_sec - u_f) / 4) ≤ -deriv q (z s).1 := by
            have h1 := hdq (z s).1 hus_sub
            dsimp [u_a] at hu_ge_a; nlinarith only [h1, hu_ge_a, hc₁]
          have hfy_ge : m_Y ≤ -fderiv ℝ f ((z s).1, q (z s).1) (0, 1) := by linarith only [hfy_le]
          have hmul := mul_le_mul hfy_ge hdq_ge (by positivity) (by linarith only [hfy_ge, hm_y])
          have hring : (-fderiv ℝ f ((z s).1, q (z s).1) (0, 1)) * (-deriv q (z s).1) =
              fderiv ℝ f ((z s).1, q (z s).1) (0, 1) * deriv q (z s).1 := by ring
          linarith only [hmul, hring, hc_Fu_def]
        have hlip_s := (abs_le.mp (hfu_lip (z s).1 hNs.1 (z s).2 hNs.2)).2
        have habs_w : |(z s).2 - q (z s).1| ≤ A * ε ^ ((2 : ℝ) / 3) := by
          rw [abs_of_nonneg hc.2.1]; linarith only [hc.2.2, hrad]
        have herr_fu : L_Fu * |(z s).2 - q (z s).1| ≤ c_Fu := by
          calc L_Fu * |(z s).2 - q (z s).1| ≤ L_Fu * (A * ε ^ ((2 : ℝ) / 3)) :=
                mul_le_mul_of_nonneg_left habs_w hL_Fu.le
            _ = (L_Fu * A) * ε ^ ((2 : ℝ) / 3) := by ring
            _ ≤ (L_Fu * A) * (c_Fu / (L_Fu * A)) := mul_le_mul_of_nonneg_left hr_Fu (by positivity)
            _ = c_Fu := by field_simp [(mul_pos hL_Fu hA_pos).ne']
        have hfu_le : fderiv ℝ f (z s) (1, 0) ≤ -c_Fu := by
          linarith only [hnull_fu, hlip_s, herr_fu]
        have hfu_div : fderiv ℝ f (z s) (1, 0) / ε ≤ -c_Fu / ε :=
          div_le_div_of_nonneg_right hfu_le hε_pos.le
        have hgv_le : fderiv ℝ g (z s) (0, 1) ≤ c_Fu / (2 * ε) := by
          have h1 := (abs_le.mp (hgv_bd (z s) hNs)).2
          have h2 : M_gv ≤ c_Fu / (2 * ε) := by
            rw [le_div_iff₀ (by positivity : 0 < 2 * ε)]
            linarith only [(lt_div_iff₀ (by positivity : 0 < 2 * M_gv)).mp hε_gv]
          exact h1.trans h2
        linarith only [hfu_div, hgv_le, show -c_Fu / ε + c_Fu / (2 * ε) = -(c_Fu / (2 * ε)) by ring]
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show t_a - t_b = r_a - r_b by dsimp [t_a, t_b]; ring] at hmono
    have hmul := mul_le_mul_of_nonneg_right hcore_len
      (div_pos hc_Fu_pos (by positivity : 0 < 2 * ε)).le
    rw [hc_neg_def]
    linarith only [hmono, hmul, show (r_a - r_b) * -(c_Fu / (2 * ε)) =
      -((r_a - r_b) * (c_Fu / (2 * ε))) by ring,
      show -((c_Fu * c_core / 2) / ε) = -(c_Fu * c_core / 2) / ε by ring,
      show c_core * (c_Fu / (2 * ε)) = (c_Fu * c_core / 2) / ε by ring]
  have hint4 : ∫ s in t_a..t_f, planarDiv Vtilde (z s) ≤
      (t_f - t_a) * ((L_Fu * A + M_gv) * ε ^ (-(1 : ℝ) / 3)) := by
    have hle_af : t_a ≤ t_f := by dsimp [t_a, t_f]; linarith only [hr_a_sub.2]
    have hmono := intervalIntegral.integral_mono_on (f := fun s ↦ planarDiv Vtilde (z s))
      (g := fun _ ↦ (L_Fu * A + M_gv) * ε ^ (-(1 : ℝ) / 3))
      (μ := volume) hle_af (hd_int t_a t_f)
      intervalIntegrable_const fun s hs ↦ by
        have hs_ch : s ∈ Icc t_ent t_f :=
          ⟨(by dsimp [t_a]; linarith only [hr_b.1, hr_a_sub.1] : t_ent ≤ t_a).trans hs.1, hs.2⟩
        have hnp := div_nonpos_of_nonpos_of_nonneg (hfu_null_np s hs_ch) hε_pos.le
        linarith only [hdiv_ch s hs_ch, hnp]
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono; exact hmono
  have hadj1 := intervalIntegral.integral_add_adjacent_intervals
    (hd_int 0 t_ent) (hd_int t_ent t_b)
  have hadj2 := intervalIntegral.integral_add_adjacent_intervals (hd_int 0 t_b) (hd_int t_b t_a)
  have hadj3 := intervalIntegral.integral_add_adjacent_intervals (hd_int 0 t_a) (hd_int t_a t_f)
  rw [← hadj3, ← hadj2, ← hadj1]
  have hlen_rem : (t_b - t_ent) + (t_f - t_a) ≤ τ_br := by
    dsimp [t_b, t_a, t_f] at *
    linarith only [htf_le, ht_ent_nn, hrb_lt_ra]
  have hrem_bd : (t_b - t_ent) * ((L_Fu * A + M_gv) * ε ^ (-(1 : ℝ) / 3)) +
      (t_f - t_a) * ((L_Fu * A + M_gv) * ε ^ (-(1 : ℝ) / 3)) ≤
      τ_br * (L_Fu * A + M_gv) * ε ^ (-(1 : ℝ) / 3) := by
    rw [← add_mul]
    exact (mul_le_mul_of_nonneg_right hlen_rem (by positivity)).trans_eq (by ring)
  have hdiv_sum : 4 * C_log * (M_fu + M_gv) * ε ^ (-(1 : ℝ) / 3) +
      τ_br * (L_Fu * A + M_gv) * ε ^ (-(1 : ℝ) / 3) ≤ C_div_br * ε ^ (-(1 : ℝ) / 3) := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hCdiv_ge4 (Real.rpow_pos_of_pos hε_pos _).le
  linarith only [hint1, hint2, hint3, hint4, hrem_bd, hdiv_sum]

private lemma rightBranch_section_approach {f g : ℝ × ℝ → ℝ} {q : ℝ → ℝ}
    {U_ext : Set (ℝ × ℝ)} {u_f u_sec u_land v_sec δ₀ δ_S m_Y M_Y m_G M_G c₁ C₁ A : ℝ}
    {c_sec b₀ C_log1 C_log2 C_log C_ent_u ε u₀ : ℝ}
    {Vtilde : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0} (hLip : LipschitzWith L Vtilde)
    (hu_f_sec : u_f < u_sec) (hu_sec_land : u_sec < u_land) (hδ₀ : 0 < δ₀)
    (hm_y : 0 < m_Y) (hm_g : 0 < m_G) (hMg_pos : 0 < M_G) (hc₁ : 0 < c₁)
    (hA_pos : 0 < A) (hA_lin : 4 * M_G < c₁ * m_Y * A)
    (hc_sec : 0 < c_sec) (hc_sec_def : c_sec = c₁ * (3 * (u_sec - u_f) / 4))
    (hb₀_pos : 0 < b₀) (hb₀_def : b₀ = (3 / 4 : ℝ) * A / (u_land - u_f + 1))
    (hClog1_def : C_log1 = (6 / (c_sec * m_Y)) * max (Real.log (1 + δ₀ / (4 * b₀))) 1)
    (hClog2_def :
      C_log2 = (1 / (c_sec * m_Y)) * max (Real.log (1 + c_sec * m_Y * (δ₀ / 4) / m_G)) 1)
    (hClog_def : C_log = max C_log1 C_log2) (hClog_pos : 0 < C_log)
    (hCent_u_pos : 0 < C_ent_u)
    (hδS_pos : 0 < δ_S) (hδS_uf : δ_S < (u_sec - u_f) / 4) (hδS_ul : δ_S < (u_land - u_sec) / 4)
    (hN₀_U : {p : ℝ × ℝ | p.1 ∈ Icc (u_f - δ₀) (u_land + δ₀) ∧ |p.2 - q p.1| ≤ δ₀} ⊆ U_ext)
    (hV_eq : ∀ p ∈ U_ext, Vtilde p = (f p / ε, g p))
    (hq_diff : ∀ u ∈ Ioo (u_f - δ₀) (u_land + δ₀), DifferentiableAt ℝ q u)
    (hq_anti_all : StrictAntiOn q (Icc u_f (u_land + δ₀ / 2)))
    (hf_above : ∀ u ∈ Icc (u_f - δ₀) (u_land + δ₀), ∀ v, q u ≤ v → v - q u ≤ δ₀ →
      -M_Y * (v - q u) ≤ f (u, v) ∧ f (u, v) ≤ -m_Y * (v - q u))
    (hf_below : ∀ u ∈ Icc (u_f - δ₀) (u_land + δ₀), ∀ v, v ≤ q u → q u - v ≤ δ₀ →
      m_Y * (q u - v) ≤ f (u, v) ∧ f (u, v) ≤ M_Y * (q u - v))
    (hgb : ∀ p ∈ {p : ℝ × ℝ | p.1 ∈ Icc (u_f - δ₀) (u_land + δ₀) ∧ |p.2 - q p.1| ≤ δ₀},
      m_G ≤ g p ∧ g p ≤ M_G)
    (hdq : ∀ u ∈ Icc u_f (u_land + δ₀ / 2),
      c₁ * (u - u_f) ≤ -deriv q u ∧ -deriv q u ≤ C₁ * (u - u_f))
    (hv_sec : v_sec = q u_sec)
    (hε_pos : 0 < ε) (hε1 : ε ≤ 1) (hε_13 : ε ^ ((1 : ℝ) / 3) ≤ 3 * (u_sec - u_f) / 4)
    (hlog4 : ε * (1 + Real.log (1 / ε)) ≤ 4 * ε ^ ((2 : ℝ) / 3))
    (hr_uf : ε ^ ((2 : ℝ) / 3) ≤ (u_sec - u_f) / (16 * (M_G * C_log / c_sec + C_ent_u + 1)))
    (hu₀ : u₀ ∈ Icc (u_sec - δ_S) (u_sec + δ_S))
    (hq_near_u0 : |q u₀ - v_sec| ≤ δ₀ / 4) :
    let z := globalSolution Vtilde hLip (u₀, v_sec)
    let uL := u_sec - (u_sec - u_f) / 4
    ∃ t_ent ≥ 0,
      t_ent ≤ C_log * ε * (1 + Real.log (1 / ε)) ∧
      (∀ s ∈ Icc 0 t_ent,
        (z s).1 ∈ Icc uL (u_sec + δ_S) ∧ |(z s).2 - q (z s).1| ≤ δ₀ / 2 ∧
        (z s).1 ∈ Icc (min u₀ (z t_ent).1) (max u₀ (z t_ent).1) ∧
        |(z s).2 - v_sec| ≤ M_G * t_ent) ∧
      (∀ s ∈ Ioc 0 t_ent, v_sec < (z s).2) ∧
      0 ≤ (z t_ent).2 - q (z t_ent).1 ∧
      (z t_ent).2 - q (z t_ent).1 < A * ε / ((z t_ent).1 - u_f + ε ^ ((1 : ℝ) / 3)) := by
  intro z uL
  let N₀ : Set (ℝ × ℝ) := {p | p.1 ∈ Icc (u_f - δ₀) (u_land + δ₀) ∧ |p.2 - q p.1| ≤ δ₀}
  have hu0_sub : u₀ ∈ Icc u_f (u_land + δ₀ / 2) :=
    ⟨by linarith only [hu₀.1, hδS_uf, hδS_pos],
     by linarith only [hu₀.2, hδS_ul, hδS_pos, hδ₀]⟩
  have hz_cont : Continuous z := continuous_globalSolution_apply Vtilde hLip (u₀, v_sec)
  have hz01 : (z 0).1 = u₀ := by simp [z, globalSolution_zero]
  have hz02 : (z 0).2 = v_sec := by simp [z, globalSolution_zero]
  rcases le_or_gt u_sec u₀ with hge_sec | hlt_sec
  · have hw0_nn : 0 ≤ v_sec - q u₀ := by
      rw [hv_sec]
      exact sub_nonneg.mpr (hq_anti_all.antitoneOn
        ⟨hu_f_sec.le, by linarith only [hu_sec_land, hδ₀]⟩ hu0_sub hge_sec)
    rcases lt_or_ge (v_sec - q u₀) (A * ε / (u₀ - u_f + ε ^ ((1 : ℝ) / 3))) with hlt_r | hge_r
    · refine ⟨0, le_rfl, mul_nonneg (mul_nonneg hClog_pos.le hε_pos.le)
        (by linarith [Real.log_nonneg ((one_le_div hε_pos).mpr hε1)]),
        fun s hs ↦ ?_, fun s hs ↦ by linarith only [hs.1, hs.2],
        by simpa [hz01, hz02] using hw0_nn, by simpa [hz01, hz02] using hlt_r⟩
      obtain rfl : s = 0 := le_antisymm hs.2 hs.1
      refine ⟨⟨by rw [hz01]; dsimp only [uL]; linarith only [hge_sec, hu_f_sec],
        by rw [hz01]; exact hu₀.2⟩,
        by rw [hz01, hz02, abs_sub_comm]; linarith only [hq_near_u0, hδ₀],
        ⟨by rw [hz01]; exact min_le_left _ _,
         by rw [hz01]; exact le_max_left _ _⟩, by simp [hz02]⟩
    · set T_bd := C_log1 * ε * (1 + Real.log (1 / ε))
      have hClog1_pos : 0 < C_log1 := by
        rw [hClog1_def]
        exact mul_pos (div_pos (by norm_num) (mul_pos hc_sec hm_y))
          (lt_of_lt_of_le one_pos (le_max_right _ _))
      have h0_N₀ : (u₀, v_sec) ∈ N₀ :=
        ⟨⟨by linarith only [hu0_sub.1, hδ₀], by linarith only [hu0_sub.2, hδ₀]⟩,
         by rw [abs_sub_comm]; linarith only [hq_near_u0, hδ₀]⟩
      have hdx0 : HasDerivAt (fun s ↦ (z s).1) (f (u₀, v_sec) / ε) 0 := by
        simpa [z, globalSolution_zero] using
          (sol_derivs_open hLip hV_eq (s := 0)
            (by simpa [globalSolution_zero] using hN₀_U h0_N₀)).1
      have hr0_pos : 0 < A * ε / (u₀ - u_f + ε ^ ((1 : ℝ) / 3)) :=
        div_pos (mul_pos hA_pos hε_pos)
          (by linarith [Real.rpow_pos_of_pos hε_pos ((1 : ℝ) / 3), hu0_sub.1])
      have hf0_neg : f (u₀, v_sec) / ε < 0 := by
        have hf_le := (hf_above u₀ h0_N₀.1 v_sec (sub_nonneg.mp hw0_nn)
          (by linarith only [(abs_le.mp hq_near_u0).1, hδ₀])).2
        exact div_neg_of_neg_of_pos (by nlinarith only [hm_y, hr0_pos, hge_r, hf_le]) hε_pos
      have hsub_box : Icc uL (u_sec + δ_S) ⊆ Ioo (u_f - δ₀) (u_land + δ₀) := fun u hu ↦
        ⟨by dsimp only [uL] at hu; linarith only [hu.1, hu_f_sec, hδ₀],
         by linarith only [hu.2, hδS_ul, hδS_pos, hδ₀]⟩
      have hr_eq : ∀ u, A * ε / (u - u_f + ε ^ ((1 : ℝ) / 3)) = channelRadius A ε (-u_f) (-u) :=
        fun u ↦ by rw [channelRadius_apply, show -u_f - -u = u - u_f by ring]
      obtain ⟨tStar, htStar_Ioc, _, hbox_on, htStar_exit⟩ := box_exit_on_Icc
        (ψ₁ := fun p : ℝ × ℝ ↦ |p.2 - q p.1|)
        (ψ₂ := fun p : ℝ × ℝ ↦ p.2 - q p.1 - (3 / 4 : ℝ) * channelRadius A ε (-u_f) (-p.1))
        (r := δ₀ / 2)
        (by
          have hlog_nn := Real.log_nonneg ((one_le_div hε_pos).mpr hε1)
          have hnn : 0 ≤ T_bd := mul_nonneg (mul_nonneg hClog1_pos.le hε_pos.le)
            (by linarith only [hlog_nn])
          linarith only [hnn] : 0 < T_bd + 1)
        hz_cont
        (fun p hp ↦ (continuousAt_snd.sub
          ((hq_diff p.1 (hsub_box hp)).continuousAt.comp continuousAt_fst)).abs)
        (fun p hp ↦ (continuousAt_snd.sub
          ((hq_diff p.1 (hsub_box hp)).continuousAt.comp continuousAt_fst)).sub
            (continuousAt_const.mul ((hasDerivAt_channelRadius (A := A) hε_pos
              (by dsimp only [uL] at hp; linarith only [hp.1, hu_f_sec])).continuousAt.comp
                continuousAt_fst.neg)))
        (by rw [hz01]; exact ⟨by dsimp only [uL]; linarith only [hge_sec, hu_f_sec], hu₀.2⟩)
        (by rw [hz01, hz02, abs_sub_comm]; linarith only [hq_near_u0, hδ₀])
        (by rw [hz01, hz02, ← hr_eq u₀]; linarith only [hge_r, hr0_pos])
        (by
          filter_upwards [nhdsWithin_le_nhds (hz_cont.fst.continuousAt (Ioi_mem_nhds
              (show uL < (z 0).1 by
                rw [hz01]; dsimp only [uL]; linarith only [hge_sec, hu_f_sec]))),
            hu₀.2.eq_or_lt.elim
              (fun e ↦ eventually_lt_right_of_hasDerivAt_neg hdx0
                (by rw [hz01, e]) hf0_neg)
              (fun hlt ↦ nhdsWithin_le_nhds (hz_cont.fst.continuousAt
                (Iio_mem_nhds (show (z 0).1 < u_sec + δ_S by rwa [hz01]))))]
            with t h1 h2 using ⟨h1, h2⟩)
      have hN₀_on : ∀ t ∈ Icc 0 tStar, z t ∈ N₀ := fun t ht ↦
        ⟨Ioo_subset_Icc_self (hsub_box (hbox_on t ht).1),
         by linarith only [(hbox_on t ht).2.1, hδ₀]⟩
      have hdx_on : ∀ t ∈ Icc 0 tStar, HasDerivAt (fun s ↦ (z s).1) (f (z t) / ε) t :=
        fun t ht ↦ (sol_derivs_open hLip hV_eq (hN₀_U (hN₀_on t ht))).1
      have hdy_on : ∀ t ∈ Icc 0 tStar, HasDerivAt (fun s ↦ (z s).2) (g (z t)) t :=
        fun t ht ↦ (sol_derivs_open hLip hV_eq (hN₀_U (hN₀_on t ht))).2
      let w : ℝ → ℝ := fun t ↦ (z t).2 - q (z t).1
      have hw_deriv : ∀ t ∈ Icc 0 tStar,
          HasDerivAt w (g (z t) - deriv q (z t).1 * (f (z t) / ε)) t := fun t ht ↦
        (hdy_on t ht).sub
          ((hq_diff (z t).1 (hsub_box (hbox_on t ht).1)).hasDerivAt.comp t (hdx_on t ht))
      have hw_pos_on : ∀ t ∈ Icc 0 tStar, 0 < w t := fun t ht ↦ by
        have hrp := channelRadius_pos hA_pos hε_pos
          (show -(z t).1 ≤ -u_f by
            have h1 := (hbox_on t ht).1.1; dsimp only [uL] at h1; linarith only [h1, hu_f_sec])
        dsimp [w]; linarith only [(hbox_on t ht).2.2, hrp]
      have hw_decay : ∀ t ∈ Icc 0 tStar,
          g (z t) - deriv q (z t).1 * (f (z t) / ε) ≤
            -(c_sec * m_Y / 6 / ε * w t + c_sec * m_Y * b₀ / 6) := fun t ht ↦ by
        have hut_sub : (z t).1 ∈ Icc u_f (u_land + δ₀ / 2) :=
          ⟨by have h1 := (hbox_on t ht).1.1; dsimp only [uL] at h1; linarith only [h1, hu_f_sec],
           by linarith only [(hbox_on t ht).1.2, hδS_ul, hδS_pos, hδ₀]⟩
        have hwt := hw_pos_on t ht
        have hd := right_above_decay_bound (u_land := u_land) (wt := w t)
          hm_y hc₁ hA_pos hA_lin hε_pos hε1 (sub_pos.mpr hu_f_sec)
          (by linarith only [(hbox_on t ht).1.2, hδS_ul, hδS_pos])
          (hbox_on t ht).1.1 hε_13
          (by have h1 := (hbox_on t ht).2.2; rw [← hr_eq (z t).1] at h1; linarith only [h1])
          (hf_above (z t).1 (hN₀_on t ht).1 (z t).2
            (by dsimp [w] at hwt; linarith only [hwt])
            (by linarith only [(abs_le.mp (hbox_on t ht).2.1).2, hδ₀])).2
          (hdq (z t).1 hut_sub).1 (hgb (z t) (hN₀_on t ht)).2
        rwa [← hc_sec_def, ← hb₀_def,
          show c_sec * m_Y / (6 * ε) * w t = c_sec * m_Y / 6 / ε * w t by ring] at hd
      have htStar_le1 : tStar ≤ T_bd := by
        have hlog := approach_time_log_eps (a0 := c_sec * m_Y / 6) (b0 := c_sec * m_Y * b₀ / 6)
          (δ := δ₀ / 4) htStar_Ioc.1.le (by positivity) (by positivity) (by positivity)
          hε_pos hε1 (fun t ht ↦ (hw_deriv t ht).continuousAt.continuousWithinAt)
          (fun t ht ↦ hw_deriv t (Ioo_subset_Icc_self ht))
          (by dsimp only [w, z]; rw [globalSolution_zero]
              linarith only [(abs_le.mp hq_near_u0).1])
          (fun t ht ↦ (hw_pos_on t ht).le)
          (fun t ht ↦ hw_decay t (Ioo_subset_Icc_self ht))
        rw [show 1 / (c_sec * m_Y / 6) = 6 / (c_sec * m_Y) by
            field_simp [hc_sec.ne', hm_y.ne'],
          show c_sec * m_Y / 6 * (δ₀ / 4) / (c_sec * m_Y * b₀ / 6) = δ₀ / (4 * b₀) by
            field_simp [hc_sec.ne', hm_y.ne', hb₀_pos.ne']] at hlog
        dsimp only [T_bd]; rwa [hClog1_def]
      have htStar_le : tStar ≤ C_log * ε * (1 + Real.log (1 / ε)) := by
        rw [hClog_def]
        exact htStar_le1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hε_pos.le)
          (by linarith [Real.log_nonneg ((one_le_div hε_pos).mpr hε1)]))
      have hx_anti_ent : StrictAntiOn (fun s ↦ (z s).1) (Icc 0 tStar) :=
        strictAntiOn_of_deriv_neg (convex_Icc 0 tStar) hz_cont.fst.continuousOn fun t ht ↦ by
          rw [interior_Icc] at ht; have htI := Ioo_subset_Icc_self ht
          rw [(hdx_on t htI).deriv]
          have hwt := hw_pos_on t htI
          have hf_le := (hf_above (z t).1 (hN₀_on t htI).1 (z t).2
            (by dsimp [w] at hwt; linarith only [hwt])
            (by linarith only [(abs_le.mp (hbox_on t htI).2.1).2, hδ₀])).2
          exact div_neg_of_neg_of_pos (by nlinarith only [hm_y, hwt, hf_le]) hε_pos
      have hy_bds : ∀ t ∈ Icc 0 tStar,
          v_sec + m_G * t ≤ (z t).2 ∧ (z t).2 ≤ v_sec + M_G * t := fun t ht ↦
        ⟨by have h1 := drift_ge (m := m_G) ht.1 hz_cont.snd.continuousOn fun s hs ↦
              ⟨hdy_on s ⟨hs.1.le, hs.2.le.trans ht.2⟩,
               (hgb (z s) (hN₀_on s ⟨hs.1.le, hs.2.le.trans ht.2⟩)).1⟩
            simpa [hz02] using h1,
         by have h2 := drift_le (M := M_G) ht.1 hz_cont.snd.continuousOn fun s hs ↦
              ⟨hdy_on s ⟨hs.1.le, hs.2.le.trans ht.2⟩,
               (hgb (z s) (hN₀_on s ⟨hs.1.le, hs.2.le.trans ht.2⟩)).2⟩
            simpa [hz02] using h2⟩
      have htM : tStar ∈ Icc 0 tStar := ⟨htStar_Ioc.1.le, le_rfl⟩
      have hw_end_lt : w tStar < A * ε / ((z tStar).1 - u_f + ε ^ ((1 : ℝ) / 3)) := by
        have hx_lt_u0 : (z tStar).1 < u₀ := by
          simpa [hz01] using hx_anti_ent ⟨le_rfl, htStar_Ioc.1.le⟩ htM htStar_Ioc.1
        have hx_lt : (z tStar).1 < u_sec + δ_S := lt_of_lt_of_le hx_lt_u0 hu₀.2
        have hx_gt : uL < (z tStar).1 := by
          rcases le_or_gt u_sec (z tStar).1 with hge' | hlt'
          · dsimp only [uL]; linarith only [hge', hu_f_sec]
          · have hle_q := drift_le (M := -c_sec) hlt'.le
              (fun u hu ↦ (hq_diff u (hsub_box ⟨(hbox_on tStar htM).1.1.trans hu.1,
                hu.2.trans (by linarith only [hδS_pos])⟩)).continuousAt.continuousWithinAt)
              fun u hu ↦ by
                have h1 := (hbox_on tStar htM).1.1; dsimp only [uL] at h1
                have hu_sub : u ∈ Icc u_f (u_land + δ₀ / 2) :=
                  ⟨by linarith only [h1, hu.1, hu_f_sec],
                   by linarith only [hu.2, hu_sec_land, hδ₀]⟩
                have hd1 := (hdq u hu_sub).1
                have hge_uL : 3 * (u_sec - u_f) / 4 ≤ u - u_f := by linarith only [h1, hu.1]
                exact ⟨(hq_diff u ⟨by linarith only [hu_sub.1, hδ₀],
                  by linarith only [hu_sub.2, hδ₀]⟩).hasDerivAt,
                  by rw [hc_sec_def]; nlinarith only [hd1, hge_uL, hc₁]⟩
            have h1 : c_sec * (u_sec - (z tStar).1) ≤ M_G * tStar := by
              have hwt := (hw_pos_on tStar htM).le; dsimp [w] at hwt
              linarith only [hle_q, hwt, (hy_bds tStar htM).2, hv_sec]
            have htent_23' : tStar ≤ 4 * C_log * ε ^ ((2 : ℝ) / 3) := by
              calc tStar ≤ C_log * (ε * (1 + Real.log (1 / ε))) := by linarith only [htStar_le]
                _ ≤ C_log * (4 * ε ^ ((2 : ℝ) / 3)) :=
                    mul_le_mul_of_nonneg_left hlog4 hClog_pos.le
                _ = 4 * C_log * ε ^ ((2 : ℝ) / 3) := by ring
            have h2 : M_G * tStar ≤ 4 * M_G * C_log * ε ^ ((2 : ℝ) / 3) := by
              calc M_G * tStar ≤ M_G * (4 * C_log * ε ^ ((2 : ℝ) / 3)) :=
                    mul_le_mul_of_nonneg_left htent_23' hMg_pos.le
                _ = 4 * M_G * C_log * ε ^ ((2 : ℝ) / 3) := by ring
            have h3 : 4 * (M_G * C_log / c_sec) * ε ^ ((2 : ℝ) / 3) < (u_sec - u_f) / 4 := by
              have hden_p : 0 < 16 * (M_G * C_log / c_sec + C_ent_u + 1) := by positivity
              have hm := mul_le_mul_of_nonneg_left hr_uf
                (by positivity : 0 ≤ 4 * (M_G * C_log / c_sec))
              have hlt_f : 4 * (M_G * C_log / c_sec) *
                  ((u_sec - u_f) / (16 * (M_G * C_log / c_sec + C_ent_u + 1))) <
                  (u_sec - u_f) / 4 := by
                rw [mul_div_assoc', div_lt_div_iff₀ hden_p (by norm_num : (0 : ℝ) < 4)]
                nlinarith [sub_pos.mpr hu_f_sec, hCent_u_pos,
                  div_pos (mul_pos hMg_pos hClog_pos) hc_sec]
              exact hm.trans_lt hlt_f
            have h4 : u_sec - (z tStar).1 ≤ 4 * (M_G * C_log / c_sec) * ε ^ ((2 : ℝ) / 3) := by
              rw [show 4 * (M_G * C_log / c_sec) * ε ^ ((2 : ℝ) / 3) =
                (4 * M_G * C_log * ε ^ ((2 : ℝ) / 3)) / c_sec by ring, le_div_iff₀ hc_sec]
              linarith only [h1, h2]
            dsimp only [uL]; linarith only [h3, h4]
        have habs_lt : |(z tStar).2 - q (z tStar).1| < δ₀ / 2 := by
          have hw_le := drift_le (M := 0) htStar_Ioc.1.le
            (fun t ht ↦ (hw_deriv t ht).continuousAt.continuousWithinAt) fun t ht ↦ by
              have htI := Ioo_subset_Icc_self ht
              have hwnn := (hw_pos_on t htI).le
              have hnn : 0 ≤ c_sec * m_Y / 6 / ε * w t := by positivity
              have hpos_b : 0 < c_sec * m_Y * b₀ / 6 := by positivity
              exact ⟨hw_deriv t htI, by linarith only [hw_decay t htI, hnn, hpos_b]⟩
          simp only [w, z, globalSolution_zero, zero_mul, add_zero] at hw_le
          rw [abs_of_pos (hw_pos_on tStar htM)]
          linarith only [hw_le, (abs_le.mp hq_near_u0).1, hδ₀]
        have hle_34 : w tStar ≤ (3 / 4 : ℝ) * channelRadius A ε (-u_f) (-(z tStar).1) := by
          by_contra! hgt
          exact htStar_exit (by linarith only [htStar_le1])
            ⟨⟨hx_gt, hx_lt⟩, habs_lt, sub_pos.mpr hgt⟩
        have hrp := channelRadius_pos hA_pos hε_pos
          (show -(z tStar).1 ≤ -u_f by dsimp only [uL] at hx_gt; linarith only [hx_gt, hu_f_sec])
        rw [hr_eq]
        linarith only [hle_34, hrp]
      refine ⟨tStar, htStar_Ioc.1.le, htStar_le, fun s hs ↦ ?_,
        fun s hs ↦ by
          have hp := mul_pos hm_g hs.1
          linarith only [(hy_bds s (Ioc_subset_Icc_self hs)).1, hp],
        (hw_pos_on tStar htM).le, hw_end_lt⟩
      have hmono_x1 : (z tStar).1 ≤ (z s).1 := hx_anti_ent.antitoneOn hs htM hs.2
      have hmono_x2 : (z s).1 ≤ u₀ :=
        hz01 ▸ hx_anti_ent.antitoneOn ⟨le_rfl, htStar_Ioc.1.le⟩ hs hs.1
      have hy_s := hy_bds s hs
      have hnn1 : 0 ≤ m_G * s := mul_nonneg hm_g.le hs.1
      have hnn2 : 0 ≤ M_G * tStar := mul_nonneg hMg_pos.le (hs.1.trans hs.2)
      have hle3 : M_G * s ≤ M_G * tStar := mul_le_mul_of_nonneg_left hs.2 hMg_pos.le
      exact ⟨(hbox_on s hs).1, (hbox_on s hs).2.1,
        ⟨by rw [min_eq_right (hmono_x1.trans hmono_x2)]; exact hmono_x1,
         by rw [max_eq_left (hmono_x1.trans hmono_x2)]; exact hmono_x2⟩,
        abs_le.mpr ⟨by linarith only [hy_s.1, hnn1, hnn2], by linarith only [hy_s.2, hle3]⟩⟩
  · set T_bd := C_log2 * ε * (1 + Real.log (1 / ε))
    have hClog2_pos : 0 < C_log2 := by
      rw [hClog2_def]
      exact mul_pos (div_pos one_pos (mul_pos hc_sec hm_y))
        (lt_of_lt_of_le one_pos (le_max_right _ _))
    have hv0_pos : 0 < q u₀ - v_sec := by
      rw [hv_sec]
      exact sub_pos.mpr
        (hq_anti_all hu0_sub ⟨hu_f_sec.le, by linarith only [hu_sec_land, hδ₀]⟩ hlt_sec)
    have hsub_box : Icc (u_sec - δ_S) (u_sec + δ_S) ⊆ Ioo (u_f - δ₀) (u_land + δ₀) :=
      fun u hu ↦ ⟨by linarith only [hu.1, hδS_uf, hδS_pos, hδ₀],
        by linarith only [hu.2, hδS_ul, hδS_pos, hδ₀]⟩
    have h0_N₀ : (u₀, v_sec) ∈ N₀ :=
      ⟨Ioo_subset_Icc_self (hsub_box hu₀), by rw [abs_sub_comm]; linarith only [hq_near_u0, hδ₀]⟩
    have hdx0 : HasDerivAt (fun s ↦ (z s).1) (f (u₀, v_sec) / ε) 0 := by
      simpa [z, globalSolution_zero] using
        (sol_derivs_open hLip hV_eq (s := 0)
          (by simpa [globalSolution_zero] using hN₀_U h0_N₀)).1
    have hf0_pos : 0 < f (u₀, v_sec) / ε := by
      have hf_ge := (hf_below u₀ h0_N₀.1 v_sec (sub_nonneg.mp hv0_pos.le)
        (by linarith only [(abs_le.mp hq_near_u0).2, hδ₀])).1
      exact div_pos (by nlinarith only [hm_y, hv0_pos, hf_ge]) hε_pos
    have hψ₂_c : ∀ p : ℝ × ℝ, p.1 ∈ Icc (u_sec - δ_S) (u_sec + δ_S) →
        ContinuousAt (fun r : ℝ × ℝ ↦ q r.1 - r.2) p := fun p hp ↦
      ((hq_diff p.1 (hsub_box hp)).continuousAt.comp continuousAt_fst).sub continuousAt_snd
    obtain ⟨tStar, htStar_Ioc, _, hbox_on, htStar_exit⟩ := box_exit_on_Icc
      (ψ₁ := fun p : ℝ × ℝ ↦ |p.2 - q p.1|) (ψ₂ := fun p : ℝ × ℝ ↦ q p.1 - p.2)
      (r := δ₀ / 2)
      (by
        have hlog_nn := Real.log_nonneg ((one_le_div hε_pos).mpr hε1)
        have hnn : 0 ≤ T_bd := mul_nonneg (mul_nonneg hClog2_pos.le hε_pos.le)
          (by linarith only [hlog_nn])
        linarith only [hnn] : 0 < T_bd + 1)
      hz_cont
      (fun p hp ↦ (continuousAt_snd.sub
        ((hq_diff p.1 (hsub_box hp)).continuousAt.comp continuousAt_fst)).abs)
      hψ₂_c (by rwa [hz01])
      (by rw [hz01, hz02, abs_sub_comm]; linarith only [hq_near_u0, hδ₀])
      (by simpa [hz01, hz02] using hv0_pos)
      (by
        filter_upwards [hu₀.1.eq_or_lt.elim
            (fun e ↦ eventually_gt_right_of_hasDerivAt_pos hdx0
              (by rw [hz01, ← e]) hf0_pos)
            (fun hgt ↦ nhdsWithin_le_nhds (hz_cont.fst.continuousAt
              (Ioi_mem_nhds (show u_sec - δ_S < (z 0).1 by rwa [hz01])))),
          nhdsWithin_le_nhds (hz_cont.fst.continuousAt (Iio_mem_nhds
            (show (z 0).1 < u_sec + δ_S by rw [hz01]; linarith only [hlt_sec, hδS_pos])))]
          with t h1 h2 using ⟨h1, h2⟩)
    have hN₀_on : ∀ t ∈ Icc 0 tStar, z t ∈ N₀ := fun t ht ↦
      ⟨Ioo_subset_Icc_self (hsub_box (hbox_on t ht).1),
       by linarith only [(hbox_on t ht).2.1, hδ₀]⟩
    have hdx_on : ∀ t ∈ Icc 0 tStar, HasDerivAt (fun s ↦ (z s).1) (f (z t) / ε) t :=
      fun t ht ↦ (sol_derivs_open hLip hV_eq (hN₀_U (hN₀_on t ht))).1
    have hdy_on : ∀ t ∈ Icc 0 tStar, HasDerivAt (fun s ↦ (z s).2) (g (z t)) t :=
      fun t ht ↦ (sol_derivs_open hLip hV_eq (hN₀_U (hN₀_on t ht))).2
    let w_b : ℝ → ℝ := fun t ↦ q (z t).1 - (z t).2
    have hwb_deriv : ∀ t ∈ Icc 0 tStar,
        HasDerivAt w_b (deriv q (z t).1 * (f (z t) / ε) - g (z t)) t := fun t ht ↦
      ((hq_diff (z t).1 (hsub_box (hbox_on t ht).1)).hasDerivAt.comp t (hdx_on t ht)).sub
        (hdy_on t ht)
    have hwb_decay : ∀ t ∈ Icc 0 tStar,
        deriv q (z t).1 * (f (z t) / ε) - g (z t) ≤ -(c_sec * m_Y / ε * w_b t + m_G) :=
      fun t ht ↦ by
        have hut_sub : (z t).1 ∈ Icc u_f (u_land + δ₀ / 2) :=
          ⟨by linarith only [(hbox_on t ht).1.1, hδS_uf, hδS_pos],
           by linarith only [(hbox_on t ht).1.2, hδS_ul, hδS_pos, hδ₀]⟩
        have hwb_nn : 0 ≤ w_b t := (hbox_on t ht).2.2
        have hf_ge := (hf_below (z t).1 (hN₀_on t ht).1 (z t).2
          (by dsimp [w_b] at hwb_nn; linarith only [hwb_nn])
          (by linarith only [(abs_le.mp (hbox_on t ht).2.1).1, hδ₀])).1
        have hg_ge := (hgb (z t) (hN₀_on t ht)).1
        have hd_ge : c_sec ≤ -deriv q (z t).1 := by
          have hd1 := (hdq (z t).1 hut_sub).1
          have hu_ge : 3 * (u_sec - u_f) / 4 ≤ (z t).1 - u_f := by
            linarith only [(hbox_on t ht).1.1, hδS_uf, hδS_pos]
          rw [hc_sec_def]; nlinarith only [hd1, hu_ge, hc₁]
        have hf_div : m_Y * w_b t / ε ≤ f (z t) / ε :=
          div_le_div_of_nonneg_right hf_ge hε_pos.le
        have hmul := mul_le_mul hd_ge hf_div (by positivity) (by linarith only [hc_sec, hd_ge])
        linarith only [hmul, hg_ge,
          show c_sec * (m_Y * w_b t / ε) = c_sec * m_Y / ε * w_b t by ring,
          show (-deriv q (z t).1) * (f (z t) / ε) = -(deriv q (z t).1 * (f (z t) / ε)) by ring]
    have htStar_le2 : tStar ≤ T_bd := by
      have hlog := approach_time_log_eps (a0 := c_sec * m_Y) (b0 := m_G) (δ := δ₀ / 4)
        htStar_Ioc.1.le (by positivity) hm_g (by positivity) hε_pos hε1
        (fun t ht ↦ (hwb_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ hwb_deriv t (Ioo_subset_Icc_self ht))
        (by simpa [w_b, z, globalSolution_zero] using (abs_le.mp hq_near_u0).2)
        (fun t ht ↦ (hbox_on t ht).2.2)
        (fun t ht ↦ hwb_decay t (Ioo_subset_Icc_self ht))
      dsimp only [T_bd]; rwa [hClog2_def]
    have htStar_le : tStar ≤ C_log * ε * (1 + Real.log (1 / ε)) := by
      rw [hClog_def]
      exact htStar_le2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hε_pos.le)
        (by linarith [Real.log_nonneg ((one_le_div hε_pos).mpr hε1)]))
    have hy_bds : ∀ t ∈ Icc 0 tStar,
        v_sec + m_G * t ≤ (z t).2 ∧ (z t).2 ≤ v_sec + M_G * t := fun t ht ↦
      ⟨by have h1 := drift_ge (m := m_G) ht.1 hz_cont.snd.continuousOn fun s hs ↦
            ⟨hdy_on s ⟨hs.1.le, hs.2.le.trans ht.2⟩,
             (hgb (z s) (hN₀_on s ⟨hs.1.le, hs.2.le.trans ht.2⟩)).1⟩
          simpa [hz02] using h1,
       by have h2 := drift_le (M := M_G) ht.1 hz_cont.snd.continuousOn fun s hs ↦
            ⟨hdy_on s ⟨hs.1.le, hs.2.le.trans ht.2⟩,
             (hgb (z s) (hN₀_on s ⟨hs.1.le, hs.2.le.trans ht.2⟩)).2⟩
          simpa [hz02] using h2⟩
    have hx_mono_ent : MonotoneOn (fun s ↦ (z s).1) (Icc 0 tStar) := fun a ha b hb hab ↦ by
      have hge := drift_ge (m := 0) hab hz_cont.fst.continuousOn fun s hs ↦ by
        have hsI : s ∈ Icc 0 tStar := ⟨ha.1.trans hs.1.le, hs.2.le.trans hb.2⟩
        have hwb_s := (hbox_on s hsI).2.2
        have hf_ge := (hf_below (z s).1 (hN₀_on s hsI).1 (z s).2
          (sub_nonneg.mp hwb_s)
          (by linarith only [(abs_le.mp (hbox_on s hsI).2.1).1, hδ₀])).1
        exact ⟨hdx_on s hsI,
          div_nonneg (by nlinarith only [hm_y, hwb_s, hf_ge]) hε_pos.le⟩
      linarith only [hge]
    have htM : tStar ∈ Icc 0 tStar := ⟨htStar_Ioc.1.le, le_rfl⟩
    have hwb_end : w_b tStar = 0 := by
      have hx_le_sec : (z tStar).1 < u_sec := by
        by_contra! hge
        have hq_le' : q (z tStar).1 ≤ v_sec := hv_sec ▸
          hq_anti_all.antitoneOn ⟨hu_f_sec.le, by linarith only [hu_sec_land, hδ₀]⟩
            ⟨hu_f_sec.le.trans hge,
             by linarith only [(hbox_on tStar htM).1.2, hδS_ul, hδS_pos, hδ₀]⟩ hge
        have hy_gt : v_sec < (z tStar).2 := by
          have hp := mul_pos hm_g htStar_Ioc.1
          linarith only [(hy_bds tStar htM).1, hp]
        have hwb_t : 0 ≤ q (z tStar).1 - (z tStar).2 := (hbox_on tStar htM).2.2
        linarith only [hq_le', hy_gt, hwb_t]
      have hx_gt : u_sec - δ_S < (z tStar).1 := by
        refine lt_of_le_of_lt hu₀.1 ?_
        have h1 := eventually_gt_right_of_hasDerivAt_pos hdx0 hz01 hf0_pos
        obtain ⟨η, hη, hgt_ball⟩ := Metric.mem_nhdsWithin_iff.mp h1
        set s₁ := min (η / 2) (tStar / 2)
        have hs1_pos : 0 < s₁ := lt_min (half_pos hη) (half_pos htStar_Ioc.1)
        have hs1_lt : u₀ < (z s₁).1 := hgt_ball ⟨by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs1_pos]
          have hm := min_le_left (η / 2) (tStar / 2)
          linarith only [hm, hη], hs1_pos⟩
        have hs1_le : s₁ ≤ tStar := by
          have hm := min_le_right (η / 2) (tStar / 2)
          linarith only [hm, htStar_Ioc.1]
        exact hs1_lt.trans_le (hx_mono_ent ⟨hs1_pos.le, hs1_le⟩ htM hs1_le)
      have hwb_le : w_b tStar ≤ δ₀ / 4 := by
        have hle := drift_le (M := 0) htStar_Ioc.1.le
          (fun t ht ↦ (hwb_deriv t ht).continuousAt.continuousWithinAt) fun t ht ↦ by
            have htI := Ioo_subset_Icc_self ht
            have hnn : 0 ≤ c_sec * m_Y / ε * w_b t := by
              have := (hbox_on t htI).2.2; positivity
            exact ⟨hwb_deriv t htI, by linarith only [hwb_decay t htI, hnn, hm_g]⟩
        simp only [w_b, z, globalSolution_zero, zero_mul, add_zero] at hle
        linarith only [hle, (abs_le.mp hq_near_u0).2]
      have habs_lt : |(z tStar).2 - q (z tStar).1| < δ₀ / 2 := by
        rw [abs_sub_comm, abs_of_nonneg (hbox_on tStar htM).2.2]
        dsimp [w_b] at hwb_le; linarith only [hwb_le, hδ₀]
      refine le_antisymm ?_ (hbox_on tStar htM).2.2
      by_contra! hpos
      exact htStar_exit (by linarith only [htStar_le2])
        ⟨⟨hx_gt, by linarith only [hx_le_sec, hδS_pos]⟩, habs_lt, hpos⟩
    have hrp : 0 < A * ε / ((z tStar).1 - u_f + ε ^ ((1 : ℝ) / 3)) :=
      div_pos (mul_pos hA_pos hε_pos) (by
        have hp := Real.rpow_pos_of_pos hε_pos ((1 : ℝ) / 3)
        linarith only [hp, (hbox_on tStar htM).1.1, hδS_uf, hδS_pos])
    refine ⟨tStar, htStar_Ioc.1.le, htStar_le, fun s hs ↦ ?_,
      fun s hs ↦ by
        have hp := mul_pos hm_g hs.1
        linarith only [(hy_bds s (Ioc_subset_Icc_self hs)).1, hp],
      by dsimp [w_b] at hwb_end; linarith only [hwb_end],
      by dsimp [w_b] at hwb_end; linarith only [hwb_end, hrp]⟩
    have hm1 : u₀ ≤ (z s).1 := hz01 ▸ hx_mono_ent ⟨le_rfl, htStar_Ioc.1.le⟩ hs hs.1
    have hm2 : (z s).1 ≤ (z tStar).1 := hx_mono_ent hs htM hs.2
    have hy_s := hy_bds s hs
    exact ⟨⟨by dsimp only [uL]; linarith only [(hbox_on s hs).1.1, hδS_uf, hδS_pos],
        (hbox_on s hs).1.2⟩, (hbox_on s hs).2.1,
      ⟨by rw [min_eq_left (hm1.trans hm2)]; exact hm1,
       by rw [max_eq_right (hm1.trans hm2)]; exact hm2⟩,
      abs_le.mpr ⟨(by
        have h1 := mul_nonneg hm_g.le hs.1
        have h2 := mul_nonneg hMg_pos.le (hs.1.trans hs.2)
        linarith only [hy_s.1, h1, h2]),
        (by have h3 := mul_le_mul_of_nonneg_left hs.2 hMg_pos.le; linarith only [hy_s.2, h3])⟩⟩

/-- **Right-branch section approach, trapping traversal, and core contraction**: starting on the
horizontal section $[u_{\mathrm{sec}} - \delta_S, u_{\mathrm{sec}} + \delta_S] \times
\{v_{\mathrm{sec}}\}$, the trajectory enters the right-branch rational trapping channel within
$O(\varepsilon(1 + \ln(1/\varepsilon)))$ time, hits $u = u_f$ at height $0 < v - q(u_f) <
A \varepsilon^{2/3}$, and accumulates integrated divergence at most $-c_{\mathrm{neg}}/\varepsilon +
C_{\mathrm{div,br}} \varepsilon^{-1/3}$. -/
theorem rightBranch_section_to_fold {f g : ℝ × ℝ → ℝ} {q : ℝ → ℝ} {R : Set (ℝ × ℝ)}
    {u_f u_sec u_land v_sec δ₀ : ℝ}
    (hu_f_sec : u_f < u_sec) (hu_sec_land : u_sec < u_land) (hδ₀ : 0 < δ₀)
    (hR_open : IsOpen R)
    (hN₀_sub : {p : ℝ × ℝ | p.1 ∈ Icc (u_f - δ₀) (u_land + δ₀) ∧ |p.2 - q p.1| ≤ δ₀} ⊆ R)
    (hq_c3 : ContDiffOn ℝ 3 q (Icc (u_f - δ₀) (u_land + δ₀)))
    (hf_c2 : ContDiffOn ℝ 2 f R) (hg_c2 : ContDiffOn ℝ 2 g R)
    (hf_null : ∀ u ∈ Icc (u_f - δ₀) (u_land + δ₀), f (u, q u) = 0)
    (hf_v_neg : ∀ p ∈ {p : ℝ × ℝ | p.1 ∈ Icc (u_f - δ₀) (u_land + δ₀) ∧ |p.2 - q p.1| ≤ δ₀},
      fderiv ℝ f p (0, 1) < 0)
    (hg_pos : ∀ p ∈ {p : ℝ × ℝ | p.1 ∈ Icc (u_f - δ₀) (u_land + δ₀) ∧ |p.2 - q p.1| ≤ δ₀},
      0 < g p)
    (hq'_uf : deriv q u_f = 0) (hq''_uf : iteratedDeriv 2 q u_f < 0)
    (hq'_neg : ∀ u ∈ Ioc u_f (u_land + δ₀), deriv q u < 0)
    (hv_sec : v_sec = q u_sec) :
    ∃ (δ_S A ε_br c_core τ_br c_neg C_div_br : ℝ),
      δ_S ∈ Ioo 0 (min ((u_sec - u_f) / 4) ((u_land - u_sec) / 4)) ∧
      0 < A ∧ 0 < ε_br ∧ 0 < c_core ∧ c_core ≤ τ_br ∧ 0 < c_neg ∧ 0 < C_div_br ∧
      ∀ ε ∈ Ioo 0 ε_br,
        ∀ {Vtilde : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0} (hLip : LipschitzWith L Vtilde)
          {U_ext : Set (ℝ × ℝ)},
          IsOpen U_ext →
          {p : ℝ × ℝ | p.1 ∈ Icc (u_f - δ₀) (u_land + δ₀) ∧ |p.2 - q p.1| ≤ δ₀} ⊆ U_ext →
          U_ext ⊆ R →
          (∀ p ∈ U_ext, Vtilde p = (f p / ε, g p)) →
          ∀ u₀ ∈ Icc (u_sec - δ_S) (u_sec + δ_S),
            let z := globalSolution Vtilde hLip (u₀, v_sec)
            ∃ t_f ∈ Icc c_core τ_br,
              (z t_f).1 = u_f ∧
              0 < (z t_f).2 - q u_f ∧ (z t_f).2 - q u_f < A * ε ^ ((2 : ℝ) / 3) ∧
              (∀ s ∈ Icc 0 t_f, (z s).1 ∈ Icc u_f (u_land + δ₀) ∧
                |(z s).2 - q (z s).1| ≤ δ₀) ∧
              (∀ s ∈ Ioc 0 t_f, v_sec < (z s).2) ∧
              (∃ t_ent ∈ Ico 0 t_f,
                t_ent ≤ C_div_br * ε * (1 + Real.log (1 / ε)) ∧
                |(z t_ent).1 - u_sec| ≤ C_div_br * ε ^ ((2 : ℝ) / 3) ∧
                (∀ s ∈ Icc 0 t_ent,
                  (z s).1 ∈ Icc (min u₀ (z t_ent).1) (max u₀ (z t_ent).1) ∧
                  |(z s).2 - v_sec| ≤ C_div_br * ε ^ ((2 : ℝ) / 3)) ∧
                StrictAntiOn (fun s ↦ (z s).1) (Icc t_ent t_f) ∧
                (∀ s ∈ Icc t_ent t_f, 0 ≤ (z s).2 - q (z s).1 ∧
                  (z s).2 - q (z s).1 < A * ε / ((z s).1 - u_f + ε ^ ((1 : ℝ) / 3)))) ∧
              (ContDiff ℝ 2 Vtilde →
                ∫ s in (0 : ℝ)..t_f, planarDiv Vtilde (z s) ≤
                  -c_neg / ε + C_div_br * ε ^ (-(1 : ℝ) / 3)) := by
  let N₀ : Set (ℝ × ℝ) := {p | p.1 ∈ Icc (u_f - δ₀) (u_land + δ₀) ∧ |p.2 - q p.1| ≤ δ₀}
  have hu_f_land : u_f < u_land := hu_f_sec.trans hu_sec_land
  have hf_c1 : ContDiffOn ℝ 1 f R := hf_c2.of_le (by norm_num)
  have hg_c1 : ContDiffOn ℝ 1 g R := hg_c2.of_le (by norm_num)
  have hN₀_cpt : IsCompact N₀ := isCompact_nullclineTube hq_c3.continuousOn
  have hN₀_ne : N₀.Nonempty := ⟨(u_f, q u_f), ⟨by linarith, by linarith⟩, by simp [hδ₀.le]⟩
  obtain ⟨m_Y, M_Y, hm_y, _, hfy_neg⟩ := compact_pos_bounds hN₀_cpt hN₀_ne
    ((fderiv_apply_contOn hR_open hf_c1 (0, 1)).mono hN₀_sub).neg
    fun p hp ↦ neg_pos.mpr (hf_v_neg p hp)
  simp only [Pi.neg_apply] at hfy_neg
  have hfy : ∀ p ∈ N₀, -M_Y ≤ fderiv ℝ f p (0, 1) ∧ fderiv ℝ f p (0, 1) ≤ -m_Y :=
    fun p hp ↦ ⟨by linarith only [(hfy_neg p hp).2], by linarith only [(hfy_neg p hp).1]⟩
  obtain ⟨m_G, M_G, hm_g, hMg_ge, hgb⟩ := compact_pos_bounds hN₀_cpt hN₀_ne
    (hg_c1.continuousOn.mono hN₀_sub) hg_pos
  have hMg_pos : 0 < M_G := lt_of_lt_of_le hm_g hMg_ge
  obtain ⟨hf_above, hf_below⟩ := f_above_below_of_tube hR_open hf_c1 hN₀_sub hf_null hfy
  have hq_diff : ∀ u ∈ Ioo (u_f - δ₀) (u_land + δ₀), DifferentiableAt ℝ q u := fun u hu ↦
    ((hq_c3.mono Ioo_subset_Icc_self).contDiffAt
      (isOpen_Ioo.mem_nhds hu)).differentiableAt (by norm_num)
  obtain ⟨c₁, C₁, hc₁, hC₁, hdq⟩ :=
    right_fold_slope_bounds hu_f_land hδ₀ hq_c3 hq'_uf hq''_uf hq'_neg
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le hc₁ hC₁
  obtain ⟨⟨L_Fu, hL_Fu, hfu_lip⟩, hfu_null_eq⟩ :=
    fu_lip_and_nullcline_on_tube hδ₀.le hR_open hf_c2 hq_c3.continuousOn hN₀_sub hf_null
  obtain ⟨M_fu, hM_fu, hfu_bd⟩ := compact_abs_bound hN₀_cpt
    ((fderiv_apply_contOn hR_open hf_c1 (1, 0)).mono hN₀_sub)
  obtain ⟨M_gv, hM_gv, hgv_bd⟩ := compact_abs_bound hN₀_cpt
    ((fderiv_apply_contOn hR_open hg_c1 (0, 1)).mono hN₀_sub)
  set A := max (4 * M_G / (c₁ * m_Y) + 1) (Real.sqrt (8 * M_G / m_Y) + 1)
  have hA_pos : 0 < A := lt_of_lt_of_le (add_pos (by positivity) one_pos) (le_max_left _ _)
  have hA_lin1 : 4 * M_G / (c₁ * m_Y) < A := lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
  have hA_lin : 4 * M_G < c₁ * m_Y * A := by
    linarith [(div_lt_iff₀ (mul_pos hc₁ hm_y)).mp hA_lin1]
  set c_sec := c₁ * (3 * (u_sec - u_f) / 4)
  have hc_sec : 0 < c_sec := mul_pos hc₁ (by linarith only [hu_f_sec])
  set C_sec := C₁ * (u_land - u_f)
  have _hC_sec : 0 < C_sec := mul_pos hC₁_pos (sub_pos.mpr hu_f_land)
  set δ_S_cap := min ((u_sec - u_f) / 8) ((u_land - u_sec) / 8)
  have hδS_cap_pos : 0 < δ_S_cap := lt_min (by linarith) (by linarith)
  set δ_S := min δ_S_cap (min (δ₀ / 4) (δ₀ / (4 * C_sec)))
  have hδS_pos : 0 < δ_S := lt_min hδS_cap_pos (lt_min (by positivity) (by positivity))
  have hδS_uf : δ_S < (u_sec - u_f) / 4 := by
    have h1 : δ_S ≤ (u_sec - u_f) / 8 := (min_le_left _ _).trans (min_le_left _ _)
    linarith only [h1, hu_f_sec]
  have hδS_ul : δ_S < (u_land - u_sec) / 4 := by
    have h2 : δ_S ≤ (u_land - u_sec) / 8 := (min_le_left _ _).trans (min_le_right _ _)
    linarith only [h2, hu_sec_land]
  have hδS_mem : δ_S ∈ Ioo 0 (min ((u_sec - u_f) / 4) ((u_land - u_sec) / 4)) :=
    ⟨hδS_pos, lt_min hδS_uf hδS_ul⟩
  set u_a := u_f + (u_sec - u_f) / 4
  set u_b := u_f + 3 * (u_sec - u_f) / 4
  have hua_lt_ub : u_a < u_b := by dsimp [u_a, u_b]; linarith only [hu_f_sec]
  have hq_anti_all : StrictAntiOn q (Icc u_f (u_land + δ₀ / 2)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (hq_c3.continuousOn.mono fun u hu ↦ ⟨by linarith only [hu.1, hδ₀],
        by linarith only [hu.2, hδ₀]⟩)
      fun u hu ↦ by
        rw [interior_Icc] at hu
        exact hq'_neg u ⟨hu.1, by linarith only [hu.2, hδ₀]⟩
  have hqa_gt_qb : q u_b < q u_a :=
    hq_anti_all ⟨by dsimp [u_a]; linarith, by dsimp [u_a]; linarith⟩
      ⟨by dsimp [u_b]; linarith, by dsimp [u_b]; linarith⟩ hua_lt_ub
  set c_core := (q u_a - q u_b) / (2 * M_G)
  have hc_core_pos : 0 < c_core := div_pos (sub_pos.mpr hqa_gt_qb) (by positivity)
  set c_Fu := m_Y * c₁ * ((u_sec - u_f) / 4) / 2
  have hc_Fu_pos : 0 < c_Fu := mul_pos (mul_pos hm_y hc₁) (by linarith) |> half_pos
  set c_neg := c_Fu * c_core / 2
  have hc_neg_pos : 0 < c_neg := half_pos (mul_pos hc_Fu_pos hc_core_pos)
  set b₀ := (3 / 4 : ℝ) * A / (u_land - u_f + 1)
  have hb₀_pos : 0 < b₀ := div_pos (by positivity) (by linarith)
  obtain ⟨C_log1, hClog1_def⟩ : ∃ x, x =
      (6 / (c_sec * m_Y)) * max (Real.log (1 + δ₀ / (4 * b₀))) 1 := ⟨_, rfl⟩
  obtain ⟨C_log2, hClog2_def⟩ : ∃ x, x =
      (1 / (c_sec * m_Y)) * max (Real.log (1 + c_sec * m_Y * (δ₀ / 4) / m_G)) 1 := ⟨_, rfl⟩
  obtain ⟨C_log, hClog_def⟩ : ∃ x, x = max C_log1 C_log2 := ⟨_, rfl⟩
  have hClog_pos : 0 < C_log := by
    rw [hClog_def, hClog1_def]
    exact lt_of_lt_of_le (mul_pos (div_pos (by norm_num) (mul_pos hc_sec hm_y))
      (lt_of_lt_of_le one_pos (le_max_right _ _))) (le_max_left _ _)
  set τ_br := 4 * C_log + (q u_f - q (u_land + δ₀ / 2) + δ₀) / m_G
  have hq_uf_gt_end : q (u_land + δ₀ / 2) < q u_f :=
    hq_anti_all ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hτ_br_ge : c_core ≤ τ_br := by
    have h1 : q u_a - q u_b ≤ q u_f - q (u_land + δ₀ / 2) + δ₀ := by
      have ha_le : q u_a ≤ q u_f := (hq_anti_all ⟨le_rfl, by linarith⟩
        ⟨by dsimp [u_a]; linarith, by dsimp [u_a]; linarith⟩ (by dsimp [u_a]; linarith)).le
      have hb_ge : q (u_land + δ₀ / 2) ≤ q u_b := (hq_anti_all
        ⟨by dsimp [u_b]; linarith, by dsimp [u_b]; linarith⟩ ⟨by linarith, le_rfl⟩
        (by dsimp [u_b]; linarith)).le
      linarith only [ha_le, hb_ge, hδ₀]
    have h2 : (q u_a - q u_b) / (2 * M_G) ≤ (q u_f - q (u_land + δ₀ / 2) + δ₀) / m_G :=
      div_le_div₀ (by linarith only [hq_uf_gt_end, hδ₀]) h1 hm_g
        (by linarith only [hMg_ge, hm_g])
    dsimp [c_core, τ_br]; linarith only [h2, hClog_pos]
  set C_ent_u := (4 * M_G * C_log + A) / c_sec
  have hCent_u_pos : 0 < C_ent_u := by positivity
  obtain ⟨C_div_br, hCdiv_def⟩ : ∃ x, x = max (max C_log C_ent_u)
      (max (4 * M_G * C_log) (4 * C_log * (M_fu + M_gv) + τ_br * (L_Fu * A + M_gv))) := ⟨_, rfl⟩
  have hCdiv_pos : 0 < C_div_br := hCdiv_def ▸
    lt_of_lt_of_le hClog_pos ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨r_23, hr23_def⟩ : ∃ x, x = min (min (δ₀ / (2 * A)) ((q u_a - q u_b) / (2 * A)))
      (min (c_Fu / (L_Fu * A))
        (min ((u_sec - u_f) / (16 * (M_G * C_log / c_sec + C_ent_u + 1)))
          ((u_land - u_sec) / (16 * (C_ent_u + 1))))) := ⟨_, rfl⟩
  have hr23_pos : 0 < r_23 := by
    rw [hr23_def]; simp only [lt_min_iff]
    exact ⟨⟨by positivity, div_pos (sub_pos.mpr hqa_gt_qb) (by positivity)⟩,
      ⟨by positivity, ⟨div_pos (sub_pos.mpr hu_f_sec) (by positivity),
        div_pos (sub_pos.mpr hu_sec_land) (by positivity)⟩⟩⟩
  obtain ⟨ε_br, hε_br_def⟩ : ∃ x, x = min (min 1 (r_23 ^ ((3 : ℝ) / 2)))
      (min ((3 * (u_sec - u_f) / 4) ^ (3 : ℕ)) (c_Fu / (2 * M_gv))) := ⟨_, rfl⟩
  have hε_br_pos : 0 < ε_br := by
    rw [hε_br_def]; simp only [lt_min_iff]
    exact ⟨⟨one_pos, Real.rpow_pos_of_pos hr23_pos _⟩,
      ⟨pow_pos (by linarith only [hu_f_sec]) 3, by positivity⟩⟩
  refine ⟨δ_S, A, ε_br, c_core, τ_br, c_neg, C_div_br, hδS_mem, hA_pos, hε_br_pos,
    hc_core_pos, hτ_br_ge, hc_neg_pos, hCdiv_pos, ?_⟩
  intro ε hε Vtilde L hLip U_ext hU_open hN₀_U hU_R hV_eq u₀ hu₀ z
  have hε_pos : 0 < ε := hε.1
  have hε_lt := hε.2; rw [hε_br_def] at hε_lt; simp only [lt_min_iff] at hε_lt
  have hε1 : ε ≤ 1 := hε_lt.1.1.le
  have hr : ε ^ ((2 : ℝ) / 3) ≤ r_23 :=
    (Real.rpow_le_rpow hε_pos.le hε_lt.1.2.le (by norm_num)).trans_eq
      (by rw [← Real.rpow_mul hr23_pos.le]; norm_num)
  rw [hr23_def] at hr; simp only [le_min_iff] at hr
  have hε_rad : A * ε ^ ((2 : ℝ) / 3) ≤ δ₀ / 2 :=
    (mul_le_mul_of_nonneg_left hr.1.1 hA_pos.le).trans_eq (by field_simp [hA_pos.ne'])
  have hε_13 : ε ^ ((1 : ℝ) / 3) ≤ 3 * (u_sec - u_f) / 4 :=
    (Real.rpow_le_rpow hε_pos.le hε_lt.2.1.le (by norm_num)).trans_eq (by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ 3 * (u_sec - u_f) / 4)]
      norm_num)
  have hlog4 := eps_log_le_four_rpow_two_thirds hε_pos hε1
  have hq_near_u0 : |q u₀ - v_sec| ≤ δ₀ / 4 :=
    q_near_section_bound hδ₀ hc₁ hC₁_pos hu_f_land hδS_pos hδS_uf hδS_ul
      ((min_le_right _ _).trans (min_le_right _ _)) hq_diff hdq hv_sec hu₀
  have hz_cont : Continuous z := continuous_globalSolution_apply Vtilde hLip (u₀, v_sec)
  have hz02 : (z 0).2 = v_sec := by simp [z, globalSolution_zero]
  obtain ⟨t_ent, ht_ent_nn, ht_ent_le, hent_on, hent_v_gt, hwent_nn, hwent_lt⟩ :=
    rightBranch_section_approach hLip hu_f_sec hu_sec_land hδ₀ hm_y hm_g hMg_pos hc₁ hA_pos
      hA_lin hc_sec rfl hb₀_pos rfl hClog1_def hClog2_def hClog_def hClog_pos hCent_u_pos
      hδS_pos hδS_uf hδS_ul hN₀_U hV_eq hq_diff hq_anti_all hf_above hf_below hgb hdq hv_sec
      hε_pos hε1 hε_13 hlog4 hr.2.2.1 hu₀ hq_near_u0
  have htent_23 : t_ent ≤ 4 * C_log * ε ^ ((2 : ℝ) / 3) := by
    calc t_ent ≤ C_log * (ε * (1 + Real.log (1 / ε))) := by linarith only [ht_ent_le]
      _ ≤ C_log * (4 * ε ^ ((2 : ℝ) / 3)) := mul_le_mul_of_nonneg_left hlog4 hClog_pos.le
      _ = 4 * C_log * ε ^ ((2 : ℝ) / 3) := by ring
  have huent_box := (hent_on t_ent ⟨ht_ent_nn, le_rfl⟩).1
  have huent_sub : (z t_ent).1 ∈ Icc u_f (u_land + δ₀ / 2) :=
    ⟨by linarith only [huent_box.1, hu_f_sec],
     by linarith only [huent_box.2, hδS_ul, hδS_pos, hδ₀]⟩
  have huent_near : |(z t_ent).1 - u_sec| ≤ C_ent_u * ε ^ ((2 : ℝ) / 3) := by
    have hrad_ent : (z t_ent).2 - q (z t_ent).1 ≤ A * ε ^ ((2 : ℝ) / 3) := by
      have h1 := channelRadius_le hA_pos hε_pos
        (show -(z t_ent).1 ≤ -u_f by linarith only [huent_sub.1])
      rw [channelRadius_apply, show -u_f - -(z t_ent).1 = (z t_ent).1 - u_f by ring] at h1
      linarith only [hwent_lt, h1]
    have hv_ent_bd := (hent_on t_ent ⟨ht_ent_nn, le_rfl⟩).2.2.2
    have hq_diff_bd : |q (z t_ent).1 - q u_sec| ≤ (4 * M_G * C_log + A) * ε ^ ((2 : ℝ) / 3) := by
      rw [← hv_sec, add_mul]
      have hv1 := abs_le.mp hv_ent_bd
      have hmg_t : M_G * t_ent ≤ 4 * M_G * C_log * ε ^ ((2 : ℝ) / 3) :=
        (mul_le_mul_of_nonneg_left htent_23 hMg_pos.le).trans_eq (by ring)
      have hA_nn : 0 ≤ A * ε ^ ((2 : ℝ) / 3) :=
        mul_nonneg hA_pos.le (Real.rpow_pos_of_pos hε_pos _).le
      exact abs_le.mpr ⟨by linarith only [hv1.1, hrad_ent, hmg_t],
        by linarith only [hv1.2, hwent_nn, hmg_t, hA_nn]⟩
    have hq_coerc : c_sec * |(z t_ent).1 - u_sec| ≤ |q (z t_ent).1 - q u_sec| := by
      rcases le_total u_sec (z t_ent).1 with hge | hle
      · have hle_q := drift_le (M := -c_sec) hge
          (fun u hu ↦ (hq_diff u ⟨by linarith only [hu_f_sec, hu.1, hδ₀],
            by linarith only [hu.2, huent_sub.2, hδ₀]⟩).continuousAt.continuousWithinAt)
          fun u hu ↦ by
            have huI : u ∈ Icc u_f (u_land + δ₀ / 2) :=
              ⟨hu_f_sec.le.trans hu.1.le, hu.2.le.trans huent_sub.2⟩
            exact ⟨(hq_diff u ⟨by linarith only [huI.1, hδ₀],
              by linarith only [huI.2, hδ₀]⟩).hasDerivAt,
              by dsimp [c_sec]; nlinarith only [(hdq u huI).1, hc₁, hu.1, hu_f_sec]⟩
        rw [abs_of_nonneg (sub_nonneg.mpr hge),
          abs_of_nonpos (by nlinarith only [hle_q, hc_sec, hge])]
        linarith only [hle_q]
      · have hle_q := drift_le (M := -c_sec) hle
          (fun u hu ↦ (hq_diff u ⟨by linarith only [huent_box.1, hu.1, hu_f_sec, hδ₀],
            by linarith only [hu.2, hu_sec_land, hδ₀]⟩).continuousAt.continuousWithinAt)
          fun u hu ↦ by
            have huI : u ∈ Icc u_f (u_land + δ₀ / 2) :=
              ⟨huent_sub.1.trans hu.1.le, by linarith only [hu.2, hu_sec_land, hδ₀]⟩
            have hu_ge : 3 * (u_sec - u_f) / 4 ≤ u - u_f := by
              linarith only [huent_box.1, hu.1]
            exact ⟨(hq_diff u ⟨by linarith only [huI.1, hδ₀],
              by linarith only [huI.2, hδ₀]⟩).hasDerivAt,
              by dsimp [c_sec]; nlinarith only [(hdq u huI).1, hu_ge, hc₁]⟩
        rw [abs_of_nonpos (sub_nonpos.mpr hle),
          abs_of_nonneg (by nlinarith only [hle_q, hc_sec, hle])]
        linarith only [hle_q]
    dsimp [C_ent_u]; rw [div_mul_eq_mul_div, le_div_iff₀ hc_sec, mul_comm _ c_sec]
    exact hq_coerc.trans hq_diff_bd
  obtain ⟨t_M, ht_M_nn, ht_M_le, hxM_eq, hch_on, hch_pos, hch_anti, hch_mono⟩ :=
    rightChannel_trapping_to_fold hLip hδ₀ hm_y hm_g hMg_ge hc₁ hR_open hf_c1 hN₀_U hU_R hV_eq
      hq_diff hf_null hfy hgb hdq hε_pos hε_rad huent_sub hwent_nn hwent_lt
  rw [Prod.mk.eta] at hxM_eq hch_on hch_pos hch_anti hch_mono
  set t_f := t_ent + t_M
  have hshift : ∀ r, globalSolution Vtilde hLip (z t_ent) r = z (t_ent + r) :=
    fun r ↦ (globalSolution_add Vtilde hLip (u₀, v_sec) t_ent r).symm
  have huent_gt_ub : u_b < (z t_ent).1 := by
    have h1 : (C_ent_u + 1) * ε ^ ((2 : ℝ) / 3) ≤ (u_sec - u_f) / 16 := by
      have hm := mul_le_mul_of_nonneg_left hr.2.2.1 (by positivity : 0 ≤ C_ent_u + 1)
      have hden_p : 0 < 16 * (M_G * C_log / c_sec + C_ent_u + 1) := by positivity
      have hle_f : (C_ent_u + 1) *
          ((u_sec - u_f) / (16 * (M_G * C_log / c_sec + C_ent_u + 1))) ≤ (u_sec - u_f) / 16 := by
        rw [mul_div_assoc', div_le_div_iff₀ hden_p (by norm_num : (0 : ℝ) < 16)]
        nlinarith only [sub_pos.mpr hu_f_sec, div_pos (mul_pos hMg_pos hClog_pos) hc_sec]
      exact hm.trans hle_f
    dsimp [u_b]
    nlinarith only [h1, (abs_le.mp huent_near).1, Real.rpow_pos_of_pos hε_pos ((2 : ℝ) / 3),
      hu_f_sec]
  have ht_M_pos : 0 < t_M := ht_M_nn.lt_of_ne' fun e ↦ by
    rw [e, globalSolution_zero] at hxM_eq
    dsimp [u_b] at huent_gt_ub; linarith only [hxM_eq, huent_gt_ub, hu_f_sec]
  have hzf_1 : (z t_f).1 = u_f := by dsimp [t_f]; rw [← hshift t_M]; exact hxM_eq
  have hzf_pos : 0 < (z t_f).2 - q u_f := by
    have h1 := hch_pos t_M ⟨ht_M_pos, le_rfl⟩
    rwa [hshift t_M, show t_ent + t_M = t_f from rfl, hzf_1] at h1
  have hzf_lt : (z t_f).2 - q u_f < A * ε ^ ((2 : ℝ) / 3) := by
    have h1 := (hch_on t_M ⟨ht_M_nn, le_rfl⟩).2.2
    rw [hshift t_M, show t_ent + t_M = t_f from rfl, hzf_1, sub_self, zero_add] at h1
    have h2 := channelRadius_le hA_pos hε_pos (le_refl (-u_f))
    rw [channelRadius_apply, sub_self, zero_add] at h2
    exact lt_of_lt_of_le h1 h2
  obtain ⟨r_b, hr_b, hurb⟩ := intermediate_value_Icc' ht_M_pos.le
    (continuous_globalSolution_apply Vtilde hLip (z t_ent)).fst.continuousOn
    ⟨hxM_eq ▸ (by dsimp [u_b]; linarith only [hu_f_sec] : u_f ≤ u_b),
     by simp [globalSolution_zero, huent_gt_ub.le]⟩
  dsimp only at hurb; rw [hshift r_b] at hurb
  obtain ⟨r_a, hr_a_sub, hura⟩ := intermediate_value_Icc' hr_b.2
    (continuous_globalSolution_apply Vtilde hLip (z t_ent)).fst.continuousOn
    ⟨hxM_eq ▸ (by dsimp [u_a]; linarith only [hu_f_sec] : u_f ≤ u_a),
     by change u_a ≤ (globalSolution Vtilde hLip (z t_ent) r_b).1
        rw [hshift r_b, hurb]; exact hua_lt_ub.le⟩
  dsimp only at hura; rw [hshift r_a] at hura
  have hrb_lt_ra : r_b < r_a := hr_a_sub.1.lt_of_ne' fun e ↦ by
    rw [e, hurb] at hura; linarith only [hura, hua_lt_ub]
  have hcore_len : c_core ≤ r_a - r_b := by
    have hr_b0 : r_b ∈ Icc 0 t_M := ⟨hr_b.1, hr_b.2⟩
    have hr_a0 : r_a ∈ Icc 0 t_M := ⟨hr_b.1.trans hr_a_sub.1, hr_a_sub.2⟩
    have hvb_lt : (z (t_ent + r_b)).2 < q u_b + A * ε ^ ((2 : ℝ) / 3) := by
      have h1 := (hch_on r_b hr_b0).2.2
      have h2 := channelRadius_le hA_pos hε_pos
        (show -(globalSolution Vtilde hLip (z t_ent) r_b).1 ≤ -u_f by
          linarith only [(hch_on r_b hr_b0).1.1])
      rw [channelRadius_apply, show -u_f - -(globalSolution Vtilde hLip (z t_ent) r_b).1 =
        (globalSolution Vtilde hLip (z t_ent) r_b).1 - u_f by ring] at h2
      rw [hshift r_b, hurb] at h1 h2; linarith only [h1, h2]
    have hva_ge : q u_a ≤ (z (t_ent + r_a)).2 := by
      have h1 := (hch_on r_a hr_a0).2.1; rw [hshift r_a, hura] at h1; linarith only [h1]
    have hv_rise := drift_le (ψ := fun r ↦ (z (t_ent + r)).2) (M := M_G) hrb_lt_ra.le
      (hz_cont.snd.comp (continuous_const.add continuous_id)).continuousOn fun r hr ↦ by
        have hr0 : r ∈ Icc 0 t_M := ⟨hr_b.1.trans hr.1.le, hr.2.le.trans hr_a_sub.2⟩
        have hch_r := hch_on r hr0; rw [hshift r] at hch_r
        have hrad := channelRadius_le hA_pos hε_pos
          (show -(z (t_ent + r)).1 ≤ -u_f by linarith only [hch_r.1.1])
        rw [channelRadius_apply,
          show -u_f - -(z (t_ent + r)).1 = (z (t_ent + r)).1 - u_f by ring] at hrad
        have hN : z (t_ent + r) ∈ N₀ :=
          ⟨⟨by linarith only [hch_r.1.1, hδ₀], by linarith only [hch_r.1.2, huent_sub.2, hδ₀]⟩,
           by rw [abs_of_nonneg hch_r.2.1]; linarith only [hch_r.2.2, hrad, hε_rad, hδ₀]⟩
        have hd : HasDerivAt (fun s ↦ (z (t_ent + s)).2) (g (z (t_ent + r))) r := by
          simpa only [mul_one, Function.comp_def] using
            ((sol_derivs_open hLip hV_eq (hN₀_U hN)).2).comp r
              ((hasDerivAt_id' r).const_add t_ent)
        exact ⟨hd, (hgb _ hN).2⟩
    have hA_gap : A * ε ^ ((2 : ℝ) / 3) ≤ (q u_a - q u_b) / 2 :=
      (mul_le_mul_of_nonneg_left hr.1.2 hA_pos.le).trans_eq (by field_simp [hA_pos.ne'])
    dsimp [c_core]; rw [div_le_iff₀ (by positivity : 0 < 2 * M_G)]
    linarith only [hvb_lt, hva_ge, hv_rise, hA_gap]
  have htf_ge : c_core ≤ t_f := by
    dsimp [t_f]; linarith only [hcore_len, ht_ent_nn, hr_b.1, hr_a_sub.2]
  have htf_le : t_f ≤ τ_br := by
    have h1 : t_ent ≤ 4 * C_log := by
      calc t_ent ≤ 4 * C_log * ε ^ ((2 : ℝ) / 3) := htent_23
        _ ≤ 4 * C_log * 1 := mul_le_mul_of_nonneg_left
            (Real.rpow_le_one hε_pos.le hε1 (by norm_num)) (by positivity)
        _ = 4 * C_log := mul_one _
    have h2 : t_M ≤ (q u_f - q (u_land + δ₀ / 2) + δ₀) / m_G := by
      have hq_ge : q (u_land + δ₀ / 2) ≤ q (z t_ent).1 :=
        hq_anti_all.antitoneOn huent_sub ⟨by linarith only [hu_f_land, hδ₀], le_rfl⟩ huent_sub.2
      refine ht_M_le.trans (div_le_div_of_nonneg_right ?_ hm_g.le)
      linarith only [hq_ge, hε_rad, hδ₀]
    dsimp [t_f, τ_br]; linarith only [h1, h2]
  have hmem_N₀_all : ∀ s ∈ Icc 0 t_f,
      (z s).1 ∈ Icc u_f (u_land + δ₀) ∧ |(z s).2 - q (z s).1| ≤ δ₀ := fun s hs ↦ by
    rcases le_or_gt s t_ent with hle | hgt
    · have he := hent_on s ⟨hs.1, hle⟩
      exact ⟨⟨by linarith only [he.1.1, hu_f_sec],
        by linarith only [he.1.2, hδS_ul, hδS_pos, hδ₀]⟩,
        by linarith only [he.2.1, hδ₀]⟩
    · set r := s - t_ent
      have hr0 : r ∈ Icc 0 t_M := ⟨by dsimp [r]; linarith only [hgt],
        by dsimp [r, t_f] at hs ⊢; linarith only [hs.2]⟩
      have hc := hch_on r hr0
      rw [hshift r, show t_ent + r = s by dsimp [r]; ring] at hc
      have hrad := channelRadius_le hA_pos hε_pos
        (show -(z s).1 ≤ -u_f by linarith only [hc.1.1])
      rw [channelRadius_apply, show -u_f - -(z s).1 = (z s).1 - u_f by ring] at hrad
      exact ⟨⟨hc.1.1, by linarith only [hc.1.2, huent_sub.2, hδ₀]⟩,
        by rw [abs_of_nonneg hc.2.1]; linarith only [hc.2.2, hrad, hε_rad, hδ₀]⟩
  have hv_gt_all : ∀ s ∈ Ioc 0 t_f, v_sec < (z s).2 := fun s hs ↦ by
    rcases le_or_gt s t_ent with hle | hgt
    · exact hent_v_gt s ⟨hs.1, hle⟩
    · set r := s - t_ent
      have hr_pos : 0 < r := sub_pos.mpr hgt
      have hr0 : r ∈ Icc 0 t_M := ⟨hr_pos.le, by dsimp [r, t_f] at hs ⊢; linarith only [hs.2]⟩
      have hv_ge0 : v_sec ≤ (z t_ent).2 := ht_ent_nn.eq_or_lt.elim
        (fun e ↦ by rw [← e, hz02]) (fun hp ↦ (hent_v_gt t_ent ⟨hp, le_rfl⟩).le)
      have hm := hch_mono ⟨le_rfl, ht_M_pos.le⟩ hr0 hr_pos
      dsimp only at hm
      rw [globalSolution_zero, hshift r, show t_ent + r = s by dsimp [r]; ring] at hm
      exact lt_of_le_of_lt hv_ge0 hm
  have hCdiv_ge1 : C_log ≤ C_div_br := hCdiv_def ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hCdiv_ge2 : C_ent_u ≤ C_div_br := hCdiv_def ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hCdiv_ge3 : 4 * M_G * C_log ≤ C_div_br :=
    hCdiv_def ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hCdiv_ge4 : 4 * C_log * (M_fu + M_gv) + τ_br * (L_Fu * A + M_gv) ≤ C_div_br :=
    hCdiv_def ▸ (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨t_f, ⟨htf_ge, htf_le⟩, hzf_1, hzf_pos, hzf_lt, hmem_N₀_all, hv_gt_all,
    ⟨t_ent, ⟨ht_ent_nn, by dsimp [t_f]; linarith only [ht_M_pos]⟩,
      ht_ent_le.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCdiv_ge1 hε_pos.le)
        (by have hl := Real.log_nonneg ((one_le_div hε_pos).mpr hε1); linarith only [hl])),
      huent_near.trans (mul_le_mul_of_nonneg_right hCdiv_ge2
        (Real.rpow_pos_of_pos hε_pos _).le),
      fun s hs ↦ ⟨(hent_on s hs).2.2.1,
        ((hent_on s hs).2.2.2.trans (by
          calc M_G * t_ent ≤ M_G * (4 * C_log * ε ^ ((2 : ℝ) / 3)) :=
                mul_le_mul_of_nonneg_left htent_23 hMg_pos.le
            _ = 4 * M_G * C_log * ε ^ ((2 : ℝ) / 3) := by ring)).trans
          (mul_le_mul_of_nonneg_right hCdiv_ge3 (Real.rpow_pos_of_pos hε_pos _).le)⟩,
      fun a ha b hb hab ↦ by
        have hm := hch_anti ⟨sub_nonneg.mpr ha.1, by dsimp [t_f] at ha; linarith only [ha.2]⟩
          ⟨sub_nonneg.mpr hb.1, by dsimp [t_f] at hb; linarith only [hb.2]⟩ (by linarith only [hab])
        change (globalSolution Vtilde hLip (z t_ent) (b - t_ent)).1 <
          (globalSolution Vtilde hLip (z t_ent) (a - t_ent)).1 at hm
        rwa [hshift (a - t_ent), hshift (b - t_ent),
          show t_ent + (a - t_ent) = a by ring, show t_ent + (b - t_ent) = b by ring] at hm,
      fun s hs ↦ by
        have hc := hch_on (s - t_ent)
          ⟨sub_nonneg.mpr hs.1, by dsimp [t_f] at hs; linarith only [hs.2]⟩
        rw [hshift (s - t_ent), show t_ent + (s - t_ent) = s by ring] at hc
        exact hc.2⟩,
    fun hV_c2 ↦ rightBranch_div_bound hu_f_sec hu_sec_land hδ₀ hm_y hc₁ hL_Fu hA_pos
      hM_fu hM_gv hClog_pos hc_Fu_pos rfl rfl hCdiv_ge4 hR_open hU_open hU_R hN₀_U hf_c1 hg_c1
      hV_eq hV_c2 hq_diff (fun p hp ↦ (hfy p hp).2) (fun u hu ↦ (hdq u hu).1) hfu_null_eq hfu_lip
      hfu_bd hgv_bd hε_pos hε1 hε_rad hr.2.1 hε_lt.2.2 hz_cont ht_ent_nn ht_M_pos htent_23
      htf_le huent_sub hmem_N₀_all
      (fun r hr ↦ by
        have hc := hch_on r hr; rw [hshift r] at hc
        refine ⟨hc.1, hc.2.1, ?_⟩
        rw [channelRadius_apply, show -u_f - -(z (t_ent + r)).1 = (z (t_ent + r)).1 - u_f by ring]
        exact hc.2.2)
      (fun a ha b hb hab ↦ by
        have hm := hch_anti.antitoneOn ha hb hab
        change (globalSolution Vtilde hLip (z t_ent) b).1 ≤
          (globalSolution Vtilde hLip (z t_ent) a).1 at hm
        rwa [hshift a, hshift b] at hm)
      hr_b hr_a_sub hrb_lt_ra hurb hura hcore_len⟩

end PaperLib.Dynamics
