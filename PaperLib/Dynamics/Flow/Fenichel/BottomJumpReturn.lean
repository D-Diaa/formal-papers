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
# Bottom Fast Jump, Landing Turnaround, and Poincaré Section Return

Fast $O(\varepsilon)$ lower horizontal jump across $[\delta_u, u_{\mathrm{land}}]$, logarithmic
landing turnaround onto $v = q(u)$ near $(u_{\mathrm{land}}, v_0)$, and upward right-branch
trapping-channel return to the horizontal Poincaré section $\{v = v_{\mathrm{sec}}\}$ under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.Dynamics.bottomJump_landing_to_section`: bottom fast jump, landing turnaround, and
  Poincaré section return with bidirectional $O(\varepsilon^{2/3})$ Hausdorff proximity and
  $O(\varepsilon^{-1/3})$ integrated divergence.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff NNReal

open ODE PaperLib.ODE

namespace PaperLib.Dynamics

/-! ## 1. Internal Calculus and Logarithmic Landing Helpers -/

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
    (hF : ContDiffOn ℝ 1 F R) (w : ℝ × ℝ) :
    ContinuousOn (fun p ↦ fderiv ℝ F p w) R :=
  ContinuousOn.clm_apply
    (fun p hp ↦ ((hF.contDiffAt (hR.mem_nhds hp)).fderiv_right (m := 0)
      (by simp)).continuousAt.continuousWithinAt)
    continuousOn_const

private lemma sol_derivs_open {ε : ℝ} {f g : ℝ × ℝ → ℝ} {U_ext : Set (ℝ × ℝ)}
    {Vtilde : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0} (hLip : LipschitzWith L Vtilde)
    (hV_eq : ∀ p ∈ U_ext, Vtilde p = (f p / ε, g p)) {p₀ : ℝ × ℝ} {s : ℝ}
    (hmem : globalSolution Vtilde hLip p₀ s ∈ U_ext) :
    HasDerivAt (fun r ↦ (globalSolution Vtilde hLip p₀ r).1)
      (f (globalSolution Vtilde hLip p₀ s) / ε) s ∧
    HasDerivAt (fun r ↦ (globalSolution Vtilde hLip p₀ r).2)
      (g (globalSolution Vtilde hLip p₀ s)) s := by
  have hV := hV_eq _ hmem
  have hd := hasDerivAt_globalSolution Vtilde hLip p₀ s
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

private lemma q_c3_deriv_contOn {q : ℝ → ℝ} {a b : ℝ} (hq : ContDiffOn ℝ 3 q (Icc a b)) :
    (∀ u ∈ Ioo a b, DifferentiableAt ℝ q u) ∧ ContDiffOn ℝ 2 (deriv q) (Ioo a b) := by
  have hq_I : ContDiffOn ℝ 3 q (Ioo a b) := hq.mono Ioo_subset_Icc_self
  have hdiff_q : ∀ u ∈ Ioo a b, DifferentiableAt ℝ q u := fun u hu ↦
    (hq_I.contDiffAt (isOpen_Ioo.mem_nhds hu)).differentiableAt (by norm_num)
  have hfd_c2 : ContDiffOn ℝ 2 (fun u ↦ fderiv ℝ q u 1) (Ioo a b) :=
    ContDiffOn.clm_apply
      (fun u hu ↦ ((hq_I.contDiffAt (isOpen_Ioo.mem_nhds hu)).fderiv_right (m := 2)
        (by norm_num)).contDiffWithinAt)
      contDiffOn_const
  have hfd_eq : ∀ u ∈ Ioo a b, fderiv ℝ q u 1 = deriv q u := fun u hu ↦ by
    rw [(hdiff_q u hu).hasDerivAt.hasFDerivAt.fderiv]; simp
  exact ⟨hdiff_q, hfd_c2.congr fun u hu ↦ (hfd_eq u hu).symm⟩

private lemma f_below_of_tube {f : ℝ × ℝ → ℝ} {q : ℝ → ℝ} {R : Set (ℝ × ℝ)}
    {a b δ₀ m_Y M_Y : ℝ} (hR : IsOpen R) (hf_c1 : ContDiffOn ℝ 1 f R)
    (hN₀_sub : {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ |p.2 - q p.1| ≤ δ₀} ⊆ R)
    (hf_null : ∀ u ∈ Icc a b, f (u, q u) = 0)
    (hfy : ∀ p ∈ {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ |p.2 - q p.1| ≤ δ₀},
      -M_Y ≤ fderiv ℝ f p (0, 1) ∧ fderiv ℝ f p (0, 1) ≤ -m_Y) :
    ∀ u ∈ Icc a b, ∀ v, v ≤ q u → q u - v ≤ δ₀ →
      m_Y * (q u - v) ≤ f (u, v) ∧ f (u, v) ≤ M_Y * (q u - v) := by
  have hd_v : ∀ u ∈ Icc a b, ∀ w, |w - q u| ≤ δ₀ →
      HasDerivAt (fun t ↦ f (u, t)) (fderiv ℝ f (u, w) (0, 1)) w := fun u hu w hw ↦ by
    have hdiff : DifferentiableAt ℝ f (u, w) :=
      (hf_c1.contDiffAt (x := (u, w)) (hR.mem_nhds (hN₀_sub ⟨hu, hw⟩))).differentiableAt (by simp)
    simpa [Function.comp_def] using
      hdiff.hasFDerivAt.comp_hasDerivAt w ((hasDerivAt_const w u).prodMk (hasDerivAt_id' w))
  intro u hu v hle hge
  have hmem : ∀ w ∈ Icc v (q u), |w - q u| ≤ δ₀ := fun w hw ↦ by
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
  have hle : Real.log (1 + a0 * δ / b0 / ε) ≤
      max (Real.log (1 + a0 * δ / b0)) 1 * (1 + Real.log (1 / ε)) := by
    have h1 := Real.log_le_log (by positivity) (by
      have := (one_le_div hε).mpr hε1
      linarith [show (1 + a0 * δ / b0) * (1 / ε) = 1 / ε + a0 * δ / b0 / ε by ring] :
        1 + a0 * δ / b0 / ε ≤ (1 + a0 * δ / b0) * (1 / ε))
    rw [Real.log_mul (by positivity) (by positivity)] at h1
    nlinarith [le_max_left (Real.log (1 + a0 * δ / b0)) 1,
      le_max_right (Real.log (1 + a0 * δ / b0)) 1,
      Real.log_nonneg ((one_le_div hε).mpr hε1)]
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

/-! ## 2. Bottom Fast Jump, Landing Turnaround, and Section Return Theorem -/

private lemma bottomJump_div_bound {f g : ℝ × ℝ → ℝ} {q : ℝ → ℝ}
    {R U_ext B_bot : Set (ℝ × ℝ)} {u_f u_land δ₀ m_Y c₁ L_Fu A M_fu M_gv : ℝ}
    {C_jump C_land τ_bot C_div_bot ε t_turn r_sec t_M : ℝ}
    {Vtilde : ℝ × ℝ → ℝ × ℝ} {z : ℝ → ℝ × ℝ}
    (hδ₀ : 0 < δ₀) (hm_y : 0 < m_Y) (hc₁ : 0 < c₁) (hL_Fu : 0 < L_Fu) (hA_pos : 0 < A)
    (hM_gv : 0 < M_gv) (hC_jump_pos : 0 < C_jump) (hC_land_pos : 0 < C_land)
    (hCdiv_def : C_div_bot = (C_jump + 4 * C_land) * (M_fu + M_gv) + τ_bot * (L_Fu * A + M_gv))
    (hR_open : IsOpen R) (hU_open : IsOpen U_ext) (hU_R : U_ext ⊆ R)
    (hK_U : B_bot ∪ {p : ℝ × ℝ | p.1 ∈ Icc (u_f - δ₀) (u_land + δ₀) ∧ |p.2 - q p.1| ≤ δ₀} ⊆ U_ext)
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
    (hfu_bd : ∀ p ∈ B_bot ∪
      {p : ℝ × ℝ | p.1 ∈ Icc (u_f - δ₀) (u_land + δ₀) ∧ |p.2 - q p.1| ≤ δ₀},
      |fderiv ℝ f p (1, 0)| ≤ M_fu)
    (hgv_bd : ∀ p ∈ B_bot ∪
      {p : ℝ × ℝ | p.1 ∈ Icc (u_f - δ₀) (u_land + δ₀) ∧ |p.2 - q p.1| ≤ δ₀},
      |fderiv ℝ g p (0, 1)| ≤ M_gv)
    (hε_pos : 0 < ε) (hε1 : ε ≤ 1) (hε_rad : A * ε ^ ((2 : ℝ) / 3) ≤ δ₀ / 2)
    (hz_cont : Continuous z) (ht_turn_pos : 0 < t_turn) (hr_sec_pos : 0 < r_sec)
    (hr_sec_le : r_sec ≤ t_M)
    (ht_turn_23 : t_turn ≤ (C_jump + 4 * C_land) * ε ^ ((2 : ℝ) / 3))
    (htsec_le : t_turn + r_sec ≤ τ_bot)
    (huturn_sub : (z t_turn).1 ∈ Icc u_f (u_land + δ₀ / 2))
    (hIco_mem : ∀ s ∈ Ico 0 (t_turn + r_sec),
      z s ∈ B_bot ∪ {p : ℝ × ℝ | p.1 ∈ Icc (u_f - δ₀) (u_land + δ₀) ∧ |p.2 - q p.1| ≤ δ₀})
    (hch_on : ∀ r ∈ Icc 0 t_M,
      (z (t_turn + r)).1 ∈ Icc u_f (z t_turn).1 ∧
      0 ≤ (z (t_turn + r)).2 - q (z (t_turn + r)).1 ∧
      (z (t_turn + r)).2 - q (z (t_turn + r)).1 <
        channelRadius A ε (-u_f) (-(z (t_turn + r)).1)) :
    ∫ s in (0 : ℝ)..(t_turn + r_sec), planarDiv Vtilde (z s) ≤
      C_div_bot * ε ^ (-(1 : ℝ) / 3) := by
  let N₀ : Set (ℝ × ℝ) := {p | p.1 ∈ Icc (u_f - δ₀) (u_land + δ₀) ∧ |p.2 - q p.1| ≤ δ₀}
  have hN₀_U : N₀ ⊆ U_ext := subset_union_right.trans hK_U
  set t_sec := t_turn + r_sec
  have hdiv_cont : Continuous (planarDiv Vtilde) :=
    (continuous_fst.comp ((hV_c2.continuous_fderiv (by simp)).clm_apply continuous_const)).add
      (continuous_snd.comp ((hV_c2.continuous_fderiv (by simp)).clm_apply continuous_const))
  have hd_int : ∀ a b : ℝ, IntervalIntegrable (fun s ↦ planarDiv Vtilde (z s)) volume a b :=
    fun a b ↦ (hdiv_cont.comp hz_cont).intervalIntegrable (μ := volume) a b
  have hpow1 : ε ^ ((2 : ℝ) / 3) / ε = ε ^ (-(1 : ℝ) / 3) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hε_pos]; norm_num
  have h1_le_13 : 1 ≤ ε ^ (-(1 : ℝ) / 3) := by
    rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hε_pos.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hε_pos _)).mpr
      (Real.rpow_le_one hε_pos.le hε1 (by norm_num))
  have hpow2 : ε ^ ((2 : ℝ) / 3) ≤ ε ^ (-(1 : ℝ) / 3) :=
    (Real.rpow_le_one hε_pos.le hε1 (by norm_num)).trans h1_le_13
  have hint_turn : ∫ s in (0 : ℝ)..t_turn, planarDiv Vtilde (z s) ≤
      (C_jump + 4 * C_land) * (M_fu + M_gv) * ε ^ (-(1 : ℝ) / 3) := by
    have hM_fu_nn : 0 ≤ M_fu :=
      (abs_nonneg _).trans (hfu_bd (u_f, q u_f) (Or.inr ⟨⟨by linarith [huturn_sub.1, huturn_sub.2],
        by linarith [huturn_sub.1, huturn_sub.2]⟩, by simp [hδ₀.le]⟩))
    have hmono := intervalIntegral.integral_mono_on (f := fun s ↦ planarDiv Vtilde (z s))
      (μ := volume) ht_turn_pos.le (hd_int 0 t_turn)
      intervalIntegrable_const (g := fun _ ↦ M_fu / ε + M_gv) fun s hs ↦ by
        have hKs : z s ∈ B_bot ∪ N₀ :=
          hIco_mem s ⟨hs.1, hs.2.trans_lt (by dsimp [t_sec]; linarith only [hr_sec_pos])⟩
        rw [planarDiv_slowFast_open hR_open hU_open hU_R hf_c1 hg_c1 hV_eq (hK_U hKs)]
        have h1 := div_le_div_of_nonneg_right (abs_le.mp (hfu_bd (z s) hKs)).2 hε_pos.le
        have h2 := (abs_le.mp (hgv_bd (z s) hKs)).2
        linarith only [h1, h2]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    have hprod := mul_le_mul_of_nonneg_right ht_turn_23 (by positivity : 0 ≤ M_fu / ε + M_gv)
    have hsplit : (C_jump + 4 * C_land) * ε ^ ((2 : ℝ) / 3) * (M_fu / ε + M_gv) =
        (C_jump + 4 * C_land) * M_fu * (ε ^ ((2 : ℝ) / 3) / ε) +
        (C_jump + 4 * C_land) * M_gv * ε ^ ((2 : ℝ) / 3) := by ring
    rw [hsplit, hpow1] at hprod
    have hle_gv := mul_le_mul_of_nonneg_left hpow2
      (by positivity : 0 ≤ (C_jump + 4 * C_land) * M_gv)
    linarith only [hmono, hprod, hle_gv,
      show (C_jump + 4 * C_land) * (M_fu + M_gv) * ε ^ (-(1 : ℝ) / 3) =
        (C_jump + 4 * C_land) * M_fu * ε ^ (-(1 : ℝ) / 3) +
        (C_jump + 4 * C_land) * M_gv * ε ^ (-(1 : ℝ) / 3) by ring]
  have hint_ch : ∫ s in t_turn..t_sec, planarDiv Vtilde (z s) ≤
      τ_bot * (L_Fu * A + M_gv) * ε ^ (-(1 : ℝ) / 3) := by
    have hle_ts : t_turn ≤ t_sec := by dsimp [t_sec]; linarith only [hr_sec_pos]
    have hmono := intervalIntegral.integral_mono_on (f := fun s ↦ planarDiv Vtilde (z s))
      (μ := volume) hle_ts (hd_int t_turn t_sec)
      intervalIntegrable_const (g := fun _ ↦ (L_Fu * A + M_gv) * ε ^ (-(1 : ℝ) / 3)) fun s hs ↦ by
        have hr0 : s - t_turn ∈ Icc 0 t_M :=
          ⟨sub_nonneg.mpr hs.1,
           (by dsimp [t_sec] at hs; linarith only [hs.2] : s - t_turn ≤ r_sec).trans hr_sec_le⟩
        have hc := hch_on (s - t_turn) hr0
        rw [show t_turn + (s - t_turn) = s by ring] at hc
        have hrad := channelRadius_le hA_pos hε_pos
          (show -(z s).1 ≤ -u_f by linarith only [hc.1.1])
        have hNs : z s ∈ N₀ :=
          ⟨⟨by linarith only [hc.1.1, hδ₀], by linarith only [hc.1.2, huturn_sub.2, hδ₀]⟩,
           by rw [abs_of_nonneg hc.2.1]; linarith only [hc.2.2, hrad, hε_rad, hδ₀]⟩
        rw [planarDiv_slowFast_open hR_open hU_open hU_R hf_c1 hg_c1 hV_eq (hN₀_U hNs)]
        have hus_sub : (z s).1 ∈ Icc u_f (u_land + δ₀ / 2) := ⟨hc.1.1, hc.1.2.trans huturn_sub.2⟩
        have hus_Ioo : (z s).1 ∈ Ioo (u_f - δ₀) (u_land + δ₀) :=
          ⟨by linarith only [hus_sub.1, hδ₀], by linarith only [hus_sub.2, hδ₀]⟩
        have hnull_np : fderiv ℝ f ((z s).1, q (z s).1) (1, 0) ≤ 0 := by
          rw [hfu_null_eq _ hus_Ioo (hq_diff _ hus_Ioo)]
          have hfy_np := hfy ((z s).1, q (z s).1)
            ⟨Ioo_subset_Icc_self hus_Ioo, by simp [hδ₀.le]⟩
          have hdq_np : deriv q (z s).1 ≤ 0 := by
            nlinarith only [hdq (z s).1 hus_sub, hus_sub.1, hc₁]
          nlinarith only [hfy_np, hm_y, hdq_np]
        have hlip_s := (abs_le.mp (hfu_lip (z s).1 hNs.1 (z s).2 hNs.2)).2
        have habs_w : |(z s).2 - q (z s).1| ≤ A * ε ^ ((2 : ℝ) / 3) := by
          rw [abs_of_nonneg hc.2.1]; linarith only [hc.2.2, hrad]
        have hfu_le : fderiv ℝ f (z s) (1, 0) ≤ L_Fu * A * ε ^ ((2 : ℝ) / 3) := by
          have hm := mul_le_mul_of_nonneg_left habs_w hL_Fu.le
          linarith only [hnull_np, hlip_s, hm,
            show L_Fu * (A * ε ^ ((2 : ℝ) / 3)) = L_Fu * A * ε ^ ((2 : ℝ) / 3) by ring]
        have hfu_div := div_le_div_of_nonneg_right hfu_le hε_pos.le
        rw [mul_div_assoc, hpow1] at hfu_div
        have hgv_le : fderiv ℝ g (z s) (0, 1) ≤ M_gv * ε ^ (-(1 : ℝ) / 3) :=
          (abs_le.mp (hgv_bd (z s) (Or.inr hNs))).2.trans
            ((mul_one M_gv).symm.trans_le (mul_le_mul_of_nonneg_left h1_le_13 hM_gv.le))
        linarith only [hfu_div, hgv_le]
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hlen : t_sec - t_turn ≤ τ_bot := by linarith only [htsec_le, ht_turn_pos]
    exact hmono.trans ((mul_le_mul_of_nonneg_right hlen (by positivity)).trans_eq (by ring))
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hd_int 0 t_turn) (hd_int t_turn t_sec)
  rw [← hadj, hCdiv_def]
  linarith only [hint_turn, hint_ch,
    show ((C_jump + 4 * C_land) * (M_fu + M_gv) + τ_bot * (L_Fu * A + M_gv)) *
      ε ^ (-(1 : ℝ) / 3) =
      (C_jump + 4 * C_land) * (M_fu + M_gv) * ε ^ (-(1 : ℝ) / 3) +
      τ_bot * (L_Fu * A + M_gv) * ε ^ (-(1 : ℝ) / 3) by ring]

private lemma bottomJump_hausdorff_bound {q : ℝ → ℝ}
    {δ_u u_f u_sec u_land v₀ δ₀ δ₂ C_v2 C_vturn C_uturn A C_H_bot ε : ℝ}
    {t₁ t_land r_sec t_M : ℝ} {z : ℝ → ℝ × ℝ}
    (hu_f_sec : u_f < u_sec) (hu_sec_land : u_sec < u_land)
    (hδ₀ : 0 < δ₀) (hδ₂_pos : 0 < δ₂) (hj_lt : δ_u < u_land - δ₂)
    (hA_pos : 0 < A) (hCH_pos : 0 < C_H_bot) (hε_pos : 0 < ε)
    (hCH_v2 : C_v2 ≤ C_H_bot) (hCH_ge1 : C_vturn ≤ C_H_bot)
    (hCH_ge2 : C_uturn ≤ C_H_bot) (hCH_ge3 : A ≤ C_H_bot)
    (hq_anti_all : StrictAntiOn q (Icc u_f (u_land + δ₀ / 2)))
    (hq_land : q u_land = v₀)
    (hz_cont : Continuous z) (hz01 : (z 0).1 = δ_u)
    (ht₁_pos : 0 < t₁) (ht_land_pos : 0 < t_land) (hr_sec_pos : 0 < r_sec)
    (hr_sec_le : r_sec ≤ t_M) (ht_M_pos : 0 < t_M)
    (hmem₁_u : ∀ s ∈ Icc 0 t₁, (z s).1 ∈ Icc δ_u (u_land - δ₂))
    (hv₁_bd : ∀ s ∈ Icc 0 t₁, |(z s).2 - v₀| ≤ C_v2 * ε ^ ((2 : ℝ) / 3))
    (hbox_land_u : ∀ r ∈ Icc 0 t_land, u_land - δ₂ ≤ (z (t₁ + r)).1)
    (hv_land_bd : ∀ r ∈ Icc 0 t_land, |(z (t₁ + r)).2 - v₀| ≤ C_vturn * ε ^ ((2 : ℝ) / 3))
    (hx_mono_land : MonotoneOn (fun r ↦ (z (t₁ + r)).1) (Icc 0 t_land))
    (hq_uturn_eq : (z (t₁ + t_land)).2 = q (z (t₁ + t_land)).1)
    (huturn_sub : (z (t₁ + t_land)).1 ∈ Icc u_f (u_land + δ₀ / 2))
    (huturn_near : |(z (t₁ + t_land)).1 - u_land| ≤ C_uturn * ε ^ ((2 : ℝ) / 3))
    (husec_lt : u_sec < (z (t₁ + t_land + r_sec)).1)
    (hch_on : ∀ r ∈ Icc 0 t_M,
      (z (t₁ + t_land + r)).1 ∈ Icc u_f (z (t₁ + t_land)).1 ∧
      0 ≤ (z (t₁ + t_land + r)).2 - q (z (t₁ + t_land + r)).1 ∧
      (z (t₁ + t_land + r)).2 - q (z (t₁ + t_land + r)).1 <
        channelRadius A ε (-u_f) (-(z (t₁ + t_land + r)).1))
    (hch_anti : AntitoneOn (fun r ↦ (z (t₁ + t_land + r)).1) (Icc 0 t_M))
    (hch_mono : MonotoneOn (fun r ↦ (z (t₁ + t_land + r)).2) (Icc 0 t_M)) :
    let t_sec := t₁ + t_land + r_sec
    let Γ_bot : Set (ℝ × ℝ) :=
      (Icc δ_u u_land ×ˢ {v₀}) ∪ ((fun u ↦ (u, q u)) '' Icc (z t_sec).1 u_land)
    (∀ s ∈ Icc 0 t_sec, ∃ p ∈ Γ_bot, dist (z s) p ≤ C_H_bot * ε ^ ((2 : ℝ) / 3)) ∧
    (∀ p ∈ Γ_bot, ∃ s ∈ Icc 0 t_sec, dist (z s) p ≤ C_H_bot * ε ^ ((2 : ℝ) / 3)) := by
  intro t_sec Γ_bot
  set t_turn := t₁ + t_land
  have hu_f_land : u_f < u_land := hu_f_sec.trans hu_sec_land
  have hε23_nn : 0 ≤ ε ^ ((2 : ℝ) / 3) := (Real.rpow_pos_of_pos hε_pos _).le
  have hCH_nn : 0 ≤ C_H_bot * ε ^ ((2 : ℝ) / 3) := mul_nonneg hCH_pos.le hε23_nn
  have hr_sec : r_sec ∈ Icc 0 t_M := ⟨hr_sec_pos.le, hr_sec_le⟩
  refine ⟨fun s hs ↦ ?_, ?_⟩
  · rcases le_or_gt s t₁ with hle1 | hgt1
    · refine ⟨((z s).1, v₀), Or.inl ⟨⟨(hmem₁_u s ⟨hs.1, hle1⟩).1,
        by linarith only [(hmem₁_u s ⟨hs.1, hle1⟩).2, hδ₂_pos]⟩, rfl⟩, ?_⟩
      rw [Prod.dist_eq, dist_self, Real.dist_eq]
      exact max_le hCH_nn ((hv₁_bd s ⟨hs.1, hle1⟩).trans
        (mul_le_mul_of_nonneg_right hCH_v2 hε23_nn))
    · rcases le_or_gt s t_turn with hle2 | hgt2
      · set r := s - t₁
        have hr0 : r ∈ Icc 0 t_land :=
          ⟨(sub_pos.mpr hgt1).le, by dsimp [r, t_turn] at hle2 ⊢; linarith only [hle2]⟩
        have hv_r := hv_land_bd r hr0
        rw [show t₁ + r = s by dsimp [r]; ring] at hv_r
        rcases le_or_gt (z s).1 u_land with hle_ul | hgt_ul
        · have hu_ge : δ_u ≤ (z s).1 := by
            have hb := hbox_land_u r hr0
            rw [show t₁ + r = s by dsimp [r]; ring] at hb
            linarith only [hb, hj_lt]
          refine ⟨((z s).1, v₀), Or.inl ⟨⟨hu_ge, hle_ul⟩, rfl⟩, ?_⟩
          rw [Prod.dist_eq, dist_self, Real.dist_eq]
          exact max_le hCH_nn (hv_r.trans (mul_le_mul_of_nonneg_right hCH_ge1 hε23_nn))
        · have hu_le_turn : (z s).1 ≤ (z t_turn).1 := by
            have hm := hx_mono_land hr0 ⟨ht_land_pos.le, le_rfl⟩ hr0.2
            dsimp only at hm
            rwa [show t₁ + r = s by dsimp [r]; ring] at hm
          refine ⟨(u_land, v₀),
            Or.inl ⟨⟨hj_lt.le.trans (by linarith only [hδ₂_pos]), le_rfl⟩, rfl⟩, ?_⟩
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          have hu_d : |(z s).1 - u_land| ≤ C_uturn * ε ^ ((2 : ℝ) / 3) := by
            rw [abs_of_pos (sub_pos.mpr hgt_ul)]
            linarith only [(abs_le.mp huturn_near).2, hu_le_turn]
          exact max_le (hu_d.trans (mul_le_mul_of_nonneg_right hCH_ge2 hε23_nn))
            (hv_r.trans (mul_le_mul_of_nonneg_right hCH_ge1 hε23_nn))
      · set r := s - t_turn
        have hr_le : r ≤ r_sec := by dsimp [r, t_sec, t_turn] at hs ⊢; linarith only [hs.2]
        have hr0 : r ∈ Icc 0 t_M := ⟨(sub_pos.mpr hgt2).le, hr_le.trans hr_sec_le⟩
        have hc := hch_on r hr0
        have hu_ge_sec : (z t_sec).1 ≤ (z s).1 := by
          have hm := hch_anti hr0 hr_sec hr_le
          dsimp only at hm
          rwa [show t₁ + t_land + r = s by dsimp [r, t_turn]; ring] at hm
        rw [show t₁ + t_land + r = s by dsimp [r, t_turn]; ring] at hc
        have hrad := channelRadius_le hA_pos hε_pos
          (show -(z s).1 ≤ -u_f by linarith only [hc.1.1])
        rcases le_or_gt (z s).1 u_land with hle_ul | hgt_ul
        · refine ⟨((z s).1, q (z s).1), Or.inr ⟨(z s).1, ⟨hu_ge_sec, hle_ul⟩, rfl⟩, ?_⟩
          rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_of_nonneg hc.2.1]
          exact max_le hCH_nn ((hc.2.2.le.trans hrad).trans
            (mul_le_mul_of_nonneg_right hCH_ge3 hε23_nn))
        · refine ⟨(u_land, v₀),
            Or.inl ⟨⟨hj_lt.le.trans (by linarith only [hδ₂_pos]), le_rfl⟩, rfl⟩, ?_⟩
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          have hu_d : |(z s).1 - u_land| ≤ C_uturn * ε ^ ((2 : ℝ) / 3) := by
            rw [abs_of_pos (sub_pos.mpr hgt_ul)]
            linarith only [(abs_le.mp huturn_near).2, hc.1.2]
          have hv_d : |(z s).2 - v₀| ≤ C_H_bot * ε ^ ((2 : ℝ) / 3) := by
            have hq_lt_v0 : q (z s).1 < v₀ := by
              rw [← hq_land]
              exact hq_anti_all ⟨hu_f_land.le, by linarith only [hδ₀]⟩
                ⟨hc.1.1, hc.1.2.trans huturn_sub.2⟩ hgt_ul
            have hv_ge_turn : (z t_turn).2 ≤ (z s).2 := by
              have hm := hch_mono ⟨le_rfl, ht_M_pos.le⟩ hr0 hr0.1
              dsimp only at hm
              rwa [add_zero, show t₁ + t_land + r = s by dsimp [r, t_turn]; ring] at hm
            have hv_turn_v0 : |(z t_turn).2 - v₀| ≤ C_vturn * ε ^ ((2 : ℝ) / 3) :=
              hv_land_bd t_land ⟨ht_land_pos.le, le_rfl⟩
            have hlo_v : -(C_H_bot * ε ^ ((2 : ℝ) / 3)) ≤ (z s).2 - v₀ := by
              have h1 := mul_le_mul_of_nonneg_right hCH_ge1 hε23_nn
              linarith only [(abs_le.mp hv_turn_v0).1, hv_ge_turn, h1]
            have hhi_v : (z s).2 - v₀ ≤ C_H_bot * ε ^ ((2 : ℝ) / 3) := by
              have h1 := mul_le_mul_of_nonneg_right hCH_ge3 hε23_nn
              linarith only [hc.2.2, hrad, hq_lt_v0, h1]
            exact abs_le.mpr ⟨hlo_v, hhi_v⟩
          exact max_le (hu_d.trans (mul_le_mul_of_nonneg_right hCH_ge2 hε23_nn)) hv_d
  · rintro ⟨u0_p, v0_p⟩ (⟨hu_Icc, hv_eq⟩ | ⟨u, hu'_Icc, hp_eq⟩)
    · have hv_eq' : v0_p = v₀ := mem_singleton_iff.mp hv_eq
      rw [hv_eq']
      have hu_Icc' : u0_p ∈ Icc δ_u u_land := hu_Icc
      rcases le_or_gt u0_p (z t_turn).1 with hle_ut | hgt_ut
      · obtain ⟨s, hs, hus⟩ := intermediate_value_Icc
          (add_pos ht₁_pos ht_land_pos).le hz_cont.fst.continuousOn ⟨hz01 ▸ hu_Icc'.1, hle_ut⟩
        dsimp only at hus
        refine ⟨s, ⟨hs.1, hs.2.trans (by dsimp [t_sec, t_turn]; linarith only [hr_sec_pos])⟩, ?_⟩
        rw [Prod.dist_eq, hus, dist_self, Real.dist_eq]
        rcases le_or_gt s t₁ with hle1 | hgt1
        · exact max_le hCH_nn ((hv₁_bd s ⟨hs.1, hle1⟩).trans
            (mul_le_mul_of_nonneg_right hCH_v2 hε23_nn))
        · have hv_r := hv_land_bd (s - t₁)
            ⟨(sub_pos.mpr hgt1).le, by linarith only [hs.2]⟩
          rw [show t₁ + (s - t₁) = s by ring] at hv_r
          exact max_le hCH_nn (hv_r.trans (mul_le_mul_of_nonneg_right hCH_ge1 hε23_nn))
      · refine ⟨t_turn, ⟨(add_pos ht₁_pos ht_land_pos).le,
          by dsimp [t_sec, t_turn]; linarith only [hr_sec_pos]⟩, ?_⟩
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        have hu_d : |(z t_turn).1 - u0_p| ≤ C_uturn * ε ^ ((2 : ℝ) / 3) := by
          rw [abs_of_neg (sub_neg.mpr hgt_ut)]
          linarith only [(abs_le.mp huturn_near).1, hu_Icc'.2]
        have hv_d : |(z t_turn).2 - v₀| ≤ C_vturn * ε ^ ((2 : ℝ) / 3) :=
          hv_land_bd t_land ⟨ht_land_pos.le, le_rfl⟩
        exact max_le (hu_d.trans (mul_le_mul_of_nonneg_right hCH_ge2 hε23_nn))
          (hv_d.trans (mul_le_mul_of_nonneg_right hCH_ge1 hε23_nn))
    · rcases Prod.mk.inj hp_eq with ⟨rfl, rfl⟩
      rcases le_or_gt u (z t_turn).1 with hle_ut | hgt_ut
      · have hcont_shift : ContinuousOn (fun r ↦ (z (t_turn + r)).1) (Icc 0 r_sec) :=
          (hz_cont.fst.comp (continuous_const.add continuous_id)).continuousOn
        obtain ⟨r, hr_r, hur⟩ := intermediate_value_Icc' hr_sec_pos.le hcont_shift
          ⟨hu'_Icc.1, by change (z (t_turn + 0)).1 ≥ u; rw [add_zero]; exact hle_ut⟩
        dsimp only at hur
        have hr0 : r ∈ Icc 0 t_M := ⟨hr_r.1, hr_r.2.trans hr_sec_le⟩
        have hc := hch_on r hr0
        have hrad := channelRadius_le hA_pos hε_pos
          (show -(z (t_turn + r)).1 ≤ -u_f by linarith only [hc.1.1])
        refine ⟨t_turn + r, ⟨by linarith only [ht₁_pos, ht_land_pos, hr_r.1],
          by dsimp [t_sec, t_turn]; linarith only [hr_r.2]⟩, ?_⟩
        simp only [Prod.dist_eq, hur, dist_self, Real.dist_eq]
        rw [abs_of_nonneg (hur ▸ hc.2.1)]
        exact max_le hCH_nn ((hur ▸ (hc.2.2.le.trans hrad)).trans
          (mul_le_mul_of_nonneg_right hCH_ge3 hε23_nn))
      · refine ⟨t_turn, ⟨(add_pos ht₁_pos ht_land_pos).le,
          by dsimp [t_sec, t_turn]; linarith only [hr_sec_pos]⟩, ?_⟩
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, hq_uturn_eq]
        have hu_d : |(z t_turn).1 - u| ≤ C_uturn * ε ^ ((2 : ℝ) / 3) := by
          rw [abs_of_neg (sub_neg.mpr hgt_ut)]
          linarith only [(abs_le.mp huturn_near).1, hu'_Icc.2]
        have hq_ge_v0 : v₀ ≤ q u := hq_land ▸
          hq_anti_all.antitoneOn ⟨hu_f_sec.le.trans (husec_lt.le.trans hu'_Icc.1),
            hu'_Icc.2.trans (by linarith only [hδ₀])⟩
            ⟨hu_f_land.le, by linarith only [hδ₀]⟩ hu'_Icc.2
        have hq_lt_ut : q u < q (z t_turn).1 :=
          hq_anti_all huturn_sub ⟨hu_f_sec.le.trans (husec_lt.le.trans hu'_Icc.1),
            hu'_Icc.2.trans (by linarith only [hδ₀])⟩ hgt_ut
        have hv_turn_v0 : |q (z t_turn).1 - v₀| ≤ C_vturn * ε ^ ((2 : ℝ) / 3) := by
          rw [← hq_uturn_eq]; exact hv_land_bd t_land ⟨ht_land_pos.le, le_rfl⟩
        have hv_d : |q (z t_turn).1 - q u| ≤ C_vturn * ε ^ ((2 : ℝ) / 3) := by
          rw [abs_of_pos (sub_pos.mpr hq_lt_ut)]
          linarith only [(abs_le.mp hv_turn_v0).2, hq_ge_v0]
        exact max_le (hu_d.trans (mul_le_mul_of_nonneg_right hCH_ge2 hε23_nn))
          (hv_d.trans (mul_le_mul_of_nonneg_right hCH_ge1 hε23_nn))

private lemma bottomJump_to_turnaround {f g : ℝ × ℝ → ℝ} {q : ℝ → ℝ} {U_ext : Set (ℝ × ℝ)}
    {δ_u u_f u_sec u_land v₀ δ₀ δ_pre δ₂ δ_j c_j : ℝ}
    {m_Y m_G M_G M_G_bot c₃ C₃ C_out C_jump C_land C_v2 C_vturn C_uturn ε v_out : ℝ}
    {Vtilde : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0} (hLip : LipschitzWith L Vtilde)
    (hu_f_sec : u_f < u_sec) (hu_sec_land : u_sec < u_land) (hδ₀ : 0 < δ₀)
    (hδ_pre_pos : 0 < δ_pre) (hδ₂_pos : 0 < δ₂) (hδ_j_pos : 0 < δ_j) (hc_j_pos : 0 < c_j)
    (hm_y : 0 < m_Y) (hm_g : 0 < m_G) (hMg_pos : 0 < M_G) (hMG_bot : 0 < M_G_bot)
    (hc₃ : 0 < c₃) (hC₃ : c₃ ≤ C₃)
    (hC_jump_pos : 0 < C_jump) (hC_land_pos : 0 < C_land)
    (hj_lt : δ_u < u_land - δ₂) (hδ₂_scale : (2 * C₃ + 2) * δ₂ ≤ δ₀)
    (hδ₂_pre : δ₂ ≤ δ_pre / 2) (hδ₂_sec : δ₂ ≤ (u_land - u_sec) / 8) (hδ₂_δ₀ : δ₂ ≤ δ₀ / 4)
    (hδj_0 : δ_j ≤ δ₀ / 2) (hδj_2 : δ_j ≤ δ₂ / 2)
    (hC_jump_def : C_jump = (u_land - δ₂ - δ_u) / c_j)
    (hC_land_def : C_land =
      (1 / (c₃ * m_Y)) * max (Real.log (1 + c₃ * m_Y * ((C₃ + 2) * δ₂) / m_G)) 1)
    (hCv2_def : C_v2 = C_out + M_G_bot * C_jump)
    (hCvturn_def : C_vturn = C_v2 + 4 * M_G * C_land)
    (hCuturn_def : C_uturn = C_vturn / c₃)
    (hB_U : Icc δ_u (u_land + δ₀) ×ˢ Icc (v₀ - δ₀) (v₀ + δ₀) ⊆ U_ext)
    (hN₀_U : {p : ℝ × ℝ | p.1 ∈ Icc (u_f - δ₀) (u_land + δ₀) ∧ |p.2 - q p.1| ≤ δ₀} ⊆ U_ext)
    (hV_eq : ∀ p ∈ U_ext, Vtilde p = (f p / ε, g p))
    (hq_diff : ∀ u ∈ Ioo (u_f - δ₀) (u_land + δ₀), DifferentiableAt ℝ q u)
    (hq_anti_all : StrictAntiOn q (Icc u_f (u_land + δ₀ / 2)))
    (hq_land : q u_land = v₀)
    (hf_below : ∀ u ∈ Icc (u_f - δ₀) (u_land + δ₀), ∀ v, v ≤ q u → q u - v ≤ δ₀ →
      m_Y * (q u - v) ≤ f (u, v))
    (hgb : ∀ p ∈ {p : ℝ × ℝ | p.1 ∈ Icc (u_f - δ₀) (u_land + δ₀) ∧ |p.2 - q p.1| ≤ δ₀},
      m_G ≤ g p ∧ g p ≤ M_G)
    (hg_bot_bd : ∀ p ∈ Icc δ_u (u_land + δ₀) ×ˢ Icc (v₀ - δ₀) (v₀ + δ₀), |g p| ≤ M_G_bot)
    (hdq_land : ∀ u ∈ Icc (u_land - δ_pre) (u_land + δ₀ / 2), c₃ ≤ -deriv q u)
    (hq_land_bds : ∀ u ∈ Icc (u_land - δ₂) (u_land + δ₂), |q u - v₀| ≤ C₃ * |u - u_land|)
    (hq_land_coerc : ∀ u ∈ Icc (u_land - δ₂) (u_land + δ₂), c₃ * |u - u_land| ≤ |q u - v₀|)
    (hf_strip : ∀ u ∈ Icc δ_u (u_land - δ₂), ∀ v ∈ Icc (v₀ - δ_j) (v₀ + δ_j), c_j ≤ f (u, v))
    (hε_pos : 0 < ε) (hε1 : ε ≤ 1) (hε_23 : ε ≤ ε ^ ((2 : ℝ) / 3))
    (hlog4 : ε * (1 + Real.log (1 / ε)) ≤ 4 * ε ^ ((2 : ℝ) / 3))
    (hCv2_δj : C_v2 * ε ^ ((2 : ℝ) / 3) ≤ δ_j / 2)
    (hCvturn_c3 : C_vturn * ε ^ ((2 : ℝ) / 3) ≤ c₃ * δ₂ / 2)
    (hv_out : |v_out - v₀| ≤ C_out * ε ^ ((2 : ℝ) / 3)) :
    let B_bot : Set (ℝ × ℝ) := Icc δ_u (u_land + δ₀) ×ˢ Icc (v₀ - δ₀) (v₀ + δ₀)
    let N₀ : Set (ℝ × ℝ) := {p | p.1 ∈ Icc (u_f - δ₀) (u_land + δ₀) ∧ |p.2 - q p.1| ≤ δ₀}
    let z := globalSolution Vtilde hLip (δ_u, v_out)
    ∃ t₁ > 0, ∃ t_land > 0,
      t₁ ≤ C_jump * ε ∧
      t_land ≤ 4 * C_land * ε ^ ((2 : ℝ) / 3) ∧
      (∀ s ∈ Icc 0 t₁,
        (z s).1 ∈ Icc δ_u (u_land - δ₂) ∧ (z s).2 ≤ v₀ + δ_j ∧
        z s ∈ B_bot ∧ |(z s).2 - v₀| ≤ C_v2 * ε ^ ((2 : ℝ) / 3)) ∧
      (∀ r ∈ Icc 0 t_land,
        (z (t₁ + r)).1 ∈ Icc (u_land - δ₂) (u_land + δ₂) ∧
        0 ≤ q (z (t₁ + r)).1 - (z (t₁ + r)).2 ∧
        z (t₁ + r) ∈ N₀ ∧ |(z (t₁ + r)).2 - v₀| ≤ C_vturn * ε ^ ((2 : ℝ) / 3)) ∧
      MonotoneOn (fun r ↦ (z (t₁ + r)).1) (Icc 0 t_land) ∧
      (z (t₁ + t_land)).2 = q (z (t₁ + t_land)).1 ∧
      |(z (t₁ + t_land)).1 - u_land| ≤ C_uturn * ε ^ ((2 : ℝ) / 3) := by
  intro B_bot N₀ z
  have hu_f_land : u_f < u_land := hu_f_sec.trans hu_sec_land
  have hC₃_pos : 0 < C₃ := lt_of_lt_of_le hc₃ hC₃
  have hz_cont : Continuous z := continuous_globalSolution_apply Vtilde hLip (δ_u, v_out)
  have hz01 : (z 0).1 = δ_u := by simp [z, globalSolution_zero]
  have hz02 : (z 0).2 = v_out := by simp [z, globalSolution_zero]
  have hvout_δj : |v_out - v₀| ≤ δ_j / 2 := by
    have h1 : C_out * ε ^ ((2 : ℝ) / 3) ≤ C_v2 * ε ^ ((2 : ℝ) / 3) :=
      mul_le_mul_of_nonneg_right
        (by rw [hCv2_def]; linarith only [mul_pos hMG_bot hC_jump_pos])
        (Real.rpow_pos_of_pos hε_pos _).le
    exact hv_out.trans (h1.trans hCv2_δj)
  have h0_B : (δ_u, v_out) ∈ B_bot :=
    ⟨⟨le_rfl, by linarith only [hj_lt, hδ₂_pos, hδ₀]⟩,
     ⟨by linarith only [(abs_le.mp hvout_δj).1, hδj_0, hδ₀],
      by linarith only [(abs_le.mp hvout_δj).2, hδj_0, hδ₀]⟩⟩
  have hdx0 : HasDerivAt (fun s ↦ (z s).1) (f (δ_u, v_out) / ε) 0 := by
    simpa [z, globalSolution_zero] using
      (sol_derivs_open hLip hV_eq (s := 0) (by simpa [globalSolution_zero] using hB_U h0_B)).1
  have hf0_pos : 0 < f (δ_u, v_out) / ε := by
    have h1 := hf_strip δ_u ⟨le_rfl, hj_lt.le⟩ v_out
      ⟨by linarith only [(abs_le.mp hvout_δj).1, hδ_j_pos],
       by linarith only [(abs_le.mp hvout_δj).2, hδ_j_pos]⟩
    exact div_pos (lt_of_lt_of_le hc_j_pos h1) hε_pos
  let U₁ : Set (ℝ × ℝ) := Ioo δ_u (u_land - δ₂) ×ˢ Ioo (v₀ - δ_j) (v₀ + δ_j)
  have hz0_u_lt : (z 0).1 < u_land - δ₂ := hz01 ▸ hj_lt
  have hz0_v_mem : (z 0).2 ∈ Ioo (v₀ - δ_j) (v₀ + δ_j) :=
    ⟨by rw [hz02]; linarith only [(abs_le.mp hvout_δj).1, hδ_j_pos],
     by rw [hz02]; linarith only [(abs_le.mp hvout_δj).2, hδ_j_pos]⟩
  obtain ⟨t₁, ht₁_Ioc, hin₁, hexit₁⟩ := first_exit_from_open (U := U₁)
    (show 0 < C_jump * ε + 1 by positivity)
    (isOpen_Ioo.prod isOpen_Ioo) hz_cont (by
      filter_upwards [eventually_gt_right_of_hasDerivAt_pos hdx0 hz01 hf0_pos,
        nhdsWithin_le_nhds (hz_cont.fst.continuousAt (Iio_mem_nhds hz0_u_lt)),
        nhdsWithin_le_nhds (hz_cont.snd.continuousAt (isOpen_Ioo.mem_nhds hz0_v_mem))]
        with s h1 h2 h3 using ⟨⟨h1, h2⟩, h3⟩)
  have hmem₁ : ∀ s ∈ Icc 0 t₁,
      z s ∈ Icc δ_u (u_land - δ₂) ×ˢ Icc (v₀ - δ_j) (v₀ + δ_j) := fun s hs ↦ by
    rcases hs.1.eq_or_lt with rfl | hgt
    · exact ⟨⟨hz01 ▸ le_rfl, hz0_u_lt.le⟩, Ioo_subset_Icc_self hz0_v_mem⟩
    · rcases hs.2.eq_or_lt with heq | hlt
      · rw [heq]
        refine (isClosed_Icc.prod isClosed_Icc).mem_of_tendsto
          (hz_cont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t₁))) ?_
        filter_upwards [Ioo_mem_nhdsLT ht₁_Ioc.1] with r hr
        exact ⟨Ioo_subset_Icc_self (hin₁ r hr).1, Ioo_subset_Icc_self (hin₁ r hr).2⟩
      · exact ⟨Ioo_subset_Icc_self (hin₁ s ⟨hgt, hlt⟩).1,
          Ioo_subset_Icc_self (hin₁ s ⟨hgt, hlt⟩).2⟩
  have hB₁ : ∀ s ∈ Icc 0 t₁, z s ∈ B_bot := fun s hs ↦
    ⟨⟨(hmem₁ s hs).1.1, by linarith only [(hmem₁ s hs).1.2, hδ₂_pos, hδ₀]⟩,
     ⟨by linarith only [(hmem₁ s hs).2.1, hδj_0, hδ₀],
      by linarith only [(hmem₁ s hs).2.2, hδj_0, hδ₀]⟩⟩
  have hdx₁ : ∀ s ∈ Icc 0 t₁, HasDerivAt (fun r ↦ (z r).1) (f (z s) / ε) s :=
    fun s hs ↦ (sol_derivs_open hLip hV_eq (hB_U (hB₁ s hs))).1
  have hdy₁ : ∀ s ∈ Icc 0 t₁, HasDerivAt (fun r ↦ (z r).2) (g (z s)) s :=
    fun s hs ↦ (sol_derivs_open hLip hV_eq (hB_U (hB₁ s hs))).2
  have ht₁_le : t₁ ≤ C_jump * ε := by
    have hrise := drift_ge (m := c_j / ε) ht₁_Ioc.1.le hz_cont.fst.continuousOn fun s hs ↦
      ⟨hdx₁ s (Ioo_subset_Icc_self hs),
       div_le_div_of_nonneg_right
         (hf_strip (z s).1 (hmem₁ s (Ioo_subset_Icc_self hs)).1
           (z s).2 (hmem₁ s (Ioo_subset_Icc_self hs)).2) hε_pos.le⟩
    have hu_le : (z t₁).1 ≤ u_land - δ₂ := (hmem₁ t₁ ⟨ht₁_Ioc.1.le, le_rfl⟩).1.2
    rw [hz01, sub_zero] at hrise
    have h1 : (c_j / ε) * t₁ ≤ u_land - δ₂ - δ_u := by linarith only [hrise, hu_le]
    exact ((le_div_iff₀' (div_pos hc_j_pos hε_pos)).mpr h1).trans_eq
      (by rw [hC_jump_def]; field_simp [hc_j_pos.ne', hε_pos.ne'])
  have hv₁_bd : ∀ s ∈ Icc 0 t₁, |(z s).2 - v₀| ≤ C_v2 * ε ^ ((2 : ℝ) / 3) := fun s hs ↦ by
    have hhi := drift_le (M := M_G_bot) hs.1 hz_cont.snd.continuousOn fun r hr ↦
      ⟨hdy₁ r ⟨hr.1.le, hr.2.le.trans hs.2⟩,
       (abs_le.mp (hg_bot_bd (z r) (hB₁ r ⟨hr.1.le, hr.2.le.trans hs.2⟩))).2⟩
    have hlo := drift_ge (m := -M_G_bot) hs.1 hz_cont.snd.continuousOn fun r hr ↦
      ⟨hdy₁ r ⟨hr.1.le, hr.2.le.trans hs.2⟩,
       (abs_le.mp (hg_bot_bd (z r) (hB₁ r ⟨hr.1.le, hr.2.le.trans hs.2⟩))).1⟩
    rw [hz02, sub_zero] at hhi hlo
    have hs_bd : M_G_bot * s ≤ M_G_bot * C_jump * ε ^ ((2 : ℝ) / 3) := by
      calc M_G_bot * s ≤ M_G_bot * (C_jump * ε) :=
            mul_le_mul_of_nonneg_left (hs.2.trans ht₁_le) hMG_bot.le
        _ ≤ M_G_bot * (C_jump * ε ^ ((2 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hε_23 hC_jump_pos.le) hMG_bot.le
        _ = M_G_bot * C_jump * ε ^ ((2 : ℝ) / 3) := by ring
    have htri : |(z s).2 - v₀| ≤ |(z s).2 - v_out| + |v_out - v₀| := by
      simpa [sub_add_sub_cancel] using abs_add_le ((z s).2 - v_out) (v_out - v₀)
    have hdiff : |(z s).2 - v_out| ≤ M_G_bot * C_jump * ε ^ ((2 : ℝ) / 3) :=
      abs_le.mpr ⟨by linarith only [hlo, hs_bd], by linarith only [hhi, hs_bd]⟩
    rw [hCv2_def]
    linarith only [htri, hdiff, hv_out,
      show (C_out + M_G_bot * C_jump) * ε ^ ((2 : ℝ) / 3) =
        C_out * ε ^ ((2 : ℝ) / 3) + M_G_bot * C_jump * ε ^ ((2 : ℝ) / 3) by ring]
  have hu₁_eq : (z t₁).1 = u_land - δ₂ := by
    have hex := hexit₁ (by linarith only [ht₁_le])
    have hu_gt : δ_u < (z t₁).1 := by
      have hmono := strictMonoOn_of_deriv_pos (convex_Icc 0 t₁) hz_cont.fst.continuousOn
        fun s hs ↦ by
          rw [interior_Icc] at hs
          rw [(hdx₁ s (Ioo_subset_Icc_self hs)).deriv]
          exact div_pos (lt_of_lt_of_le hc_j_pos
            (hf_strip (z s).1 (hmem₁ s (Ioo_subset_Icc_self hs)).1
              (z s).2 (hmem₁ s (Ioo_subset_Icc_self hs)).2)) hε_pos
      simpa [hz01] using hmono ⟨le_rfl, ht₁_Ioc.1.le⟩ ⟨ht₁_Ioc.1.le, le_rfl⟩ ht₁_Ioc.1
    have hv_abs : |(z t₁).2 - v₀| < δ_j := by
      have hb := hv₁_bd t₁ ⟨ht₁_Ioc.1.le, le_rfl⟩
      linarith only [hb, hCv2_δj, hδ_j_pos]
    refine le_antisymm (hmem₁ t₁ ⟨ht₁_Ioc.1.le, le_rfl⟩).1.2 ?_
    by_contra! hlt
    exact hex ⟨⟨hu_gt, hlt⟩,
      ⟨by linarith only [(abs_lt.mp hv_abs).1], by linarith only [(abs_lt.mp hv_abs).2]⟩⟩
  let z₂ := globalSolution Vtilde hLip (z t₁)
  have hz₂_shift : ∀ r, z₂ r = z (t₁ + r) :=
    fun r ↦ (globalSolution_add Vtilde hLip (δ_u, v_out) t₁ r).symm
  have hz₂_cont : Continuous z₂ := continuous_globalSolution_apply Vtilde hLip (z t₁)
  have hL_sub_N₀ : ∀ p : ℝ × ℝ, p.1 ∈ Icc (u_land - δ₂) (u_land + δ₂) →
      |p.2 - v₀| ≤ (C₃ + 2) * δ₂ → p ∈ N₀ := fun p hp1 hp2 ↦ by
    have hq_near := hq_land_bds p.1 hp1
    have habs_u : |p.1 - u_land| ≤ δ₂ :=
      abs_le.mpr ⟨by linarith only [hp1.1], by linarith only [hp1.2]⟩
    have hq_bd : |q p.1 - v₀| ≤ C₃ * δ₂ :=
      hq_near.trans (mul_le_mul_of_nonneg_left habs_u hC₃_pos.le)
    have htri : |p.2 - q p.1| ≤ |p.2 - v₀| + |v₀ - q p.1| := by
      simpa [sub_add_sub_cancel] using abs_add_le (p.2 - v₀) (v₀ - q p.1)
    rw [abs_sub_comm v₀] at htri
    exact ⟨⟨by linarith only [hp1.1, hu_f_sec, hu_sec_land, hδ₂_sec, hδ₀],
      by linarith only [hp1.2, hδ₂_δ₀, hδ₀]⟩, by linarith only [htri, hp2, hq_bd, hδ₂_scale]⟩
  have hq_left_gt : v₀ + c₃ * δ₂ ≤ q (u_land - δ₂) := by
    have hcoerc := hq_land_coerc (u_land - δ₂) ⟨le_rfl, by linarith only [hδ₂_pos]⟩
    have hge : v₀ ≤ q (u_land - δ₂) := by
      rw [← hq_land]
      exact (hq_anti_all ⟨by linarith only [hu_f_sec, hu_sec_land, hδ₂_sec],
        by linarith only [hδ₂_pos, hδ₀]⟩ ⟨hu_f_land.le, by linarith only [hδ₀]⟩
        (by linarith only [hδ₂_pos])).le
    rw [show u_land - δ₂ - u_land = -δ₂ by ring, abs_neg, abs_of_pos hδ₂_pos,
      abs_of_nonneg (sub_nonneg.mpr hge)] at hcoerc
    linarith only [hcoerc]
  have hv₁_c3 : |(z t₁).2 - v₀| ≤ c₃ * δ₂ / 2 := by
    have h1 : C_v2 * ε ^ ((2 : ℝ) / 3) ≤ C_vturn * ε ^ ((2 : ℝ) / 3) :=
      mul_le_mul_of_nonneg_right (by rw [hCvturn_def]; linarith only [mul_pos hMg_pos hC_land_pos])
        (Real.rpow_pos_of_pos hε_pos _).le
    exact (hv₁_bd t₁ ⟨ht₁_Ioc.1.le, le_rfl⟩).trans (h1.trans hCvturn_c3)
  have hw2_0_pos : 0 < q (z t₁).1 - (z t₁).2 := by
    rw [hu₁_eq]
    have hp := mul_pos hc₃ hδ₂_pos
    linarith only [hq_left_gt, (abs_le.mp hv₁_c3).2, hp]
  have hv₁_δ₂ : |(z t₁).2 - v₀| ≤ δ₂ := by
    have hb := hv₁_bd t₁ ⟨ht₁_Ioc.1.le, le_rfl⟩
    linarith only [hb, hCv2_δj, hδj_2, hδ₂_pos]
  have hw2_0_le : q (z t₁).1 - (z t₁).2 ≤ (C₃ + 2) * δ₂ := by
    have h1 := hq_land_bds (u_land - δ₂) ⟨le_rfl, by linarith only [hδ₂_pos]⟩
    rw [show u_land - δ₂ - u_land = -δ₂ by ring, abs_neg, abs_of_pos hδ₂_pos] at h1
    rw [hu₁_eq]
    linarith only [(abs_le.mp h1).2, (abs_le.mp hv₁_δ₂).1, hδ₂_pos]
  have ht₁_N₀ : z t₁ ∈ N₀ := hL_sub_N₀ (z t₁)
    ⟨hu₁_eq ▸ le_rfl, hu₁_eq ▸ by linarith only [hδ₂_pos]⟩
    (by nlinarith only [hv₁_δ₂, hC₃_pos, hδ₂_pos])
  have hdx2_0 : HasDerivAt (fun r ↦ (z₂ r).1) (f (z t₁) / ε) 0 := by
    simpa [z₂, globalSolution_zero] using
      (sol_derivs_open hLip hV_eq (s := 0) (by simpa [globalSolution_zero] using hN₀_U ht₁_N₀)).1
  have hf2_0_pos : 0 < f (z t₁) / ε := by
    have hf_ge := hf_below (z t₁).1 ht₁_N₀.1 (z t₁).2 (sub_nonneg.mp hw2_0_pos.le)
      (by linarith only [(abs_le.mp ht₁_N₀.2).1])
    exact div_pos (by nlinarith only [hm_y, hw2_0_pos, hf_ge]) hε_pos
  have hsub_land_Ioo : Icc (u_land - δ₂) (u_land + δ₂) ⊆ Ioo (u_f - δ₀) (u_land + δ₀) :=
    fun u hu ↦ ⟨by linarith only [hu.1, hu_f_sec, hu_sec_land, hδ₂_sec, hδ₀],
      by linarith only [hu.2, hδ₂_δ₀, hδ₀]⟩
  obtain ⟨t_land, ht_land_Ioc, _, hbox_land, hexit_land⟩ := box_exit_on_Icc
    (ψ₁ := fun p : ℝ × ℝ ↦ |p.2 - v₀|) (ψ₂ := fun p : ℝ × ℝ ↦ q p.1 - p.2)
    (r := (C₃ + 2) * δ₂)
    (by
      have hlog_nn := Real.log_nonneg ((one_le_div hε_pos).mpr hε1)
      have hnn : 0 ≤ C_land * ε * (1 + Real.log (1 / ε)) :=
        mul_nonneg (mul_nonneg hC_land_pos.le hε_pos.le) (by linarith only [hlog_nn])
      linarith only [hnn] : 0 < C_land * ε * (1 + Real.log (1 / ε)) + 1)
    hz₂_cont
    (fun _ _ ↦ (continuousAt_snd.sub continuousAt_const).abs)
    (fun p hp ↦ ((hq_diff p.1 (hsub_land_Ioo hp)).continuousAt.comp continuousAt_fst).sub
      continuousAt_snd)
    (by simp only [z₂, globalSolution_zero, hu₁_eq]; exact ⟨le_rfl, by linarith only [hδ₂_pos]⟩)
    (by simp only [z₂, globalSolution_zero]; nlinarith only [hv₁_δ₂, hC₃_pos, hδ₂_pos])
    (by simpa [z₂, globalSolution_zero] using hw2_0_pos)
    (by
      filter_upwards [eventually_gt_right_of_hasDerivAt_pos hdx2_0
          (by simp only [z₂, globalSolution_zero, hu₁_eq]; rfl) hf2_0_pos,
        nhdsWithin_le_nhds (hz₂_cont.fst.continuousAt (Iio_mem_nhds
          (show (z₂ 0).1 < u_land + δ₂ by
            simp only [z₂, globalSolution_zero, hu₁_eq]; linarith only [hδ₂_pos])))]
        with r h1 h2 using ⟨h1, h2⟩)
  have hN₀_land : ∀ r ∈ Icc 0 t_land, z₂ r ∈ N₀ := fun r hr ↦
    hL_sub_N₀ (z₂ r) (hbox_land r hr).1 (hbox_land r hr).2.1
  have hdx_land : ∀ r ∈ Icc 0 t_land, HasDerivAt (fun s ↦ (z₂ s).1) (f (z₂ r) / ε) r :=
    fun r hr ↦ (sol_derivs_open hLip hV_eq (hN₀_U (hN₀_land r hr))).1
  have hdy_land : ∀ r ∈ Icc 0 t_land, HasDerivAt (fun s ↦ (z₂ s).2) (g (z₂ r)) r :=
    fun r hr ↦ (sol_derivs_open hLip hV_eq (hN₀_U (hN₀_land r hr))).2
  let w_l : ℝ → ℝ := fun r ↦ q (z₂ r).1 - (z₂ r).2
  have hwl_deriv : ∀ r ∈ Icc 0 t_land,
      HasDerivAt w_l (deriv q (z₂ r).1 * (f (z₂ r) / ε) - g (z₂ r)) r := fun r hr ↦
    ((hq_diff (z₂ r).1 (hsub_land_Ioo (hbox_land r hr).1)).hasDerivAt.comp r (hdx_land r hr)).sub
      (hdy_land r hr)
  have hwl_decay : ∀ r ∈ Icc 0 t_land,
      deriv q (z₂ r).1 * (f (z₂ r) / ε) - g (z₂ r) ≤ -(c₃ * m_Y / ε * w_l r + m_G) :=
    fun r hr ↦ by
      have hf_ge := hf_below (z₂ r).1 (hN₀_land r hr).1 (z₂ r).2
        (sub_nonneg.mp (hbox_land r hr).2.2)
        (by linarith only [(abs_le.mp (hN₀_land r hr).2).1])
      have hg_ge := (hgb (z₂ r) (hN₀_land r hr)).1
      have hu_pre : (z₂ r).1 ∈ Icc (u_land - δ_pre) (u_land + δ₀ / 2) :=
        ⟨by linarith only [(hbox_land r hr).1.1, hδ₂_pre, hδ_pre_pos],
         by linarith only [(hbox_land r hr).1.2, hδ₂_δ₀, hδ₀]⟩
      have hd_ge : c₃ ≤ -deriv q (z₂ r).1 := hdq_land (z₂ r).1 hu_pre
      have hf_div : m_Y * w_l r / ε ≤ f (z₂ r) / ε :=
        div_le_div_of_nonneg_right hf_ge hε_pos.le
      have hwl_nn : 0 ≤ w_l r := (hbox_land r hr).2.2
      have hmul := mul_le_mul hd_ge hf_div (by positivity) (by linarith only [hc₃, hd_ge])
      have hr1 : c₃ * (m_Y * w_l r / ε) = c₃ * m_Y / ε * w_l r := by ring
      have hr2 : (-deriv q (z₂ r).1) * (f (z₂ r) / ε) =
        -(deriv q (z₂ r).1 * (f (z₂ r) / ε)) := by ring
      linarith only [hmul, hg_ge, hr1, hr2]
  have ht_land_le : t_land ≤ C_land * ε * (1 + Real.log (1 / ε)) :=
    hC_land_def ▸ approach_time_log_eps (a0 := c₃ * m_Y) (b0 := m_G)
      (δ := (C₃ + 2) * δ₂) ht_land_Ioc.1.le
      (by positivity) hm_g (by positivity) hε_pos hε1
      (fun r hr ↦ (hwl_deriv r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ hwl_deriv r (Ioo_subset_Icc_self hr))
      (by simpa [w_l, z₂, globalSolution_zero] using hw2_0_le)
      (fun r hr ↦ (hbox_land r hr).2.2)
      (fun r hr ↦ hwl_decay r (Ioo_subset_Icc_self hr))
  have ht_land_23 : t_land ≤ 4 * C_land * ε ^ ((2 : ℝ) / 3) := by
    calc t_land ≤ C_land * (ε * (1 + Real.log (1 / ε))) := by linarith only [ht_land_le]
      _ ≤ C_land * (4 * ε ^ ((2 : ℝ) / 3)) := mul_le_mul_of_nonneg_left hlog4 hC_land_pos.le
      _ = 4 * C_land * ε ^ ((2 : ℝ) / 3) := by ring
  have hv_land_bd : ∀ r ∈ Icc 0 t_land, |(z₂ r).2 - v₀| ≤ C_vturn * ε ^ ((2 : ℝ) / 3) :=
    fun r hr ↦ by
      have hhi := drift_le (M := M_G) hr.1 hz₂_cont.snd.continuousOn fun s hs ↦
        ⟨hdy_land s ⟨hs.1.le, hs.2.le.trans hr.2⟩,
         (hgb (z₂ s) (hN₀_land s ⟨hs.1.le, hs.2.le.trans hr.2⟩)).2⟩
      have hlo := drift_ge (m := m_G) hr.1 hz₂_cont.snd.continuousOn fun s hs ↦
        ⟨hdy_land s ⟨hs.1.le, hs.2.le.trans hr.2⟩,
         (hgb (z₂ s) (hN₀_land s ⟨hs.1.le, hs.2.le.trans hr.2⟩)).1⟩
      simp only [z₂, globalSolution_zero, sub_zero] at hhi hlo
      have hr_bd : M_G * r ≤ 4 * M_G * C_land * ε ^ ((2 : ℝ) / 3) :=
        (mul_le_mul_of_nonneg_left (hr.2.trans ht_land_23) hMg_pos.le).trans_eq (by ring)
      have hv1 := hv₁_bd t₁ ⟨ht₁_Ioc.1.le, le_rfl⟩
      rw [hCvturn_def, add_mul]
      have hnn1 : 0 ≤ m_G * r := mul_nonneg hm_g.le hr.1
      have hnn2 : 0 ≤ 4 * M_G * C_land * ε ^ ((2 : ℝ) / 3) := by positivity
      exact abs_le.mpr ⟨by linarith only [(abs_le.mp hv1).1, hlo, hnn1, hnn2],
        by linarith only [(abs_le.mp hv1).2, hhi, hr_bd]⟩
  have hx_mono_land : MonotoneOn (fun r ↦ (z₂ r).1) (Icc 0 t_land) := fun a ha b hb hab ↦ by
    have hge := drift_ge (m := 0) hab hz₂_cont.fst.continuousOn fun s hs ↦ by
      have hsI : s ∈ Icc 0 t_land := ⟨ha.1.trans hs.1.le, hs.2.le.trans hb.2⟩
      have hwl_s := (hbox_land s hsI).2.2
      have hf_ge := hf_below (z₂ s).1 (hN₀_land s hsI).1 (z₂ s).2
        (sub_nonneg.mp hwl_s)
        (by linarith only [(abs_le.mp (hN₀_land s hsI).2).1])
      exact ⟨hdx_land s hsI,
        div_nonneg (by nlinarith only [hm_y, hwl_s, hf_ge]) hε_pos.le⟩
    linarith only [hge]
  have hwl_end : w_l t_land = 0 := by
    have htM : t_land ∈ Icc 0 t_land := ⟨ht_land_Ioc.1.le, le_rfl⟩
    have hx_gt : u_land - δ₂ < (z₂ t_land).1 := by
      have h1 := eventually_gt_right_of_hasDerivAt_pos hdx2_0
        (by simp only [z₂, globalSolution_zero, hu₁_eq]; rfl) hf2_0_pos
      obtain ⟨η, hη, hball⟩ := Metric.mem_nhdsWithin_iff.mp h1
      set s₁ := min (η / 2) (t_land / 2)
      have hs1_pos : 0 < s₁ := lt_min (half_pos hη) (half_pos ht_land_Ioc.1)
      have hs1_gt : u_land - δ₂ < (z₂ s₁).1 := hball ⟨by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs1_pos]
        have hm := min_le_left (η / 2) (t_land / 2)
        linarith only [hm, hη], hs1_pos⟩
      have hs1_le : s₁ ≤ t_land := by
        have hm := min_le_right (η / 2) (t_land / 2)
        linarith only [hm, ht_land_Ioc.1]
      exact hs1_gt.trans_le (hx_mono_land ⟨hs1_pos.le, hs1_le⟩ htM hs1_le)
    have hx_lt : (z₂ t_land).1 < u_land + δ₂ := by
      refine (hbox_land t_land htM).1.2.lt_of_ne fun heq ↦ ?_
      have hcoerc := hq_land_coerc (u_land + δ₂) ⟨by linarith only [hδ₂_pos], le_rfl⟩
      have hle_q : q (u_land + δ₂) ≤ v₀ := by
        rw [← hq_land]
        exact (hq_anti_all ⟨hu_f_land.le, by linarith only [hδ₀]⟩
          ⟨by linarith only [hu_f_land, hδ₂_pos], by linarith only [hδ₂_δ₀, hδ₀]⟩
          (by linarith only [hδ₂_pos])).le
      rw [show u_land + δ₂ - u_land = δ₂ by ring, abs_of_pos hδ₂_pos,
        abs_of_nonpos (sub_nonpos.mpr hle_q)] at hcoerc
      have hv_ge := (abs_le.mp (hv_land_bd t_land htM)).1
      have hwl_nn : 0 ≤ q (z₂ t_land).1 - (z₂ t_land).2 := (hbox_land t_land htM).2.2
      rw [heq] at hwl_nn
      have hp := mul_pos hc₃ hδ₂_pos
      linarith only [hcoerc, hv_ge, hCvturn_c3, hp, hwl_nn]
    have hv_abs : |(z₂ t_land).2 - v₀| < (C₃ + 2) * δ₂ := by
      have hb := hv_land_bd t_land htM
      nlinarith only [hb, hCvturn_c3, hc₃, hC₃, hδ₂_pos]
    refine le_antisymm ?_ (hbox_land t_land htM).2.2
    by_contra! hpos
    exact hexit_land (by linarith only [ht_land_le]) ⟨⟨hx_gt, hx_lt⟩, hv_abs, hpos⟩
  have hq_uturn_eq : (z (t₁ + t_land)).2 = q (z (t₁ + t_land)).1 := by
    rw [← hz₂_shift t_land]; dsimp only [w_l] at hwl_end; linarith only [hwl_end]
  have huturn_near : |(z (t₁ + t_land)).1 - u_land| ≤ C_uturn * ε ^ ((2 : ℝ) / 3) := by
    have hbox_t : (z (t₁ + t_land)).1 ∈ Icc (u_land - δ₂) (u_land + δ₂) := by
      rw [← hz₂_shift t_land]; exact (hbox_land t_land ⟨ht_land_Ioc.1.le, le_rfl⟩).1
    have hcoerc := hq_land_coerc (z (t₁ + t_land)).1 hbox_t
    have hv_bd : |q (z (t₁ + t_land)).1 - v₀| ≤ C_vturn * ε ^ ((2 : ℝ) / 3) := by
      rw [← hq_uturn_eq, ← hz₂_shift t_land]
      exact hv_land_bd t_land ⟨ht_land_Ioc.1.le, le_rfl⟩
    rw [hCuturn_def, div_mul_eq_mul_div, le_div_iff₀ hc₃, mul_comm _ c₃]
    exact hcoerc.trans hv_bd
  refine ⟨t₁, ht₁_Ioc.1, t_land, ht_land_Ioc.1, ht₁_le, ht_land_23,
    fun s hs ↦ ⟨(hmem₁ s hs).1, (hmem₁ s hs).2.2, hB₁ s hs, hv₁_bd s hs⟩,
    fun r hr ↦ ?_, fun a ha b hb hab ↦ ?_, hq_uturn_eq, huturn_near⟩
  · have hb := hbox_land r hr; have hN := hN₀_land r hr; have hv := hv_land_bd r hr
    rw [hz₂_shift r] at hb hN hv
    exact ⟨hb.1, hb.2.2, hN, hv⟩
  · have hm := hx_mono_land ha hb hab
    change (z₂ a).1 ≤ (z₂ b).1 at hm
    rwa [hz₂_shift a, hz₂_shift b] at hm

/-- **Bottom fast jump, landing turnaround, and return to the Poincaré section**: starting at
$(\delta_u, v_{\mathrm{out}})$ with $|v_{\mathrm{out}} - v_0| \le C_{\mathrm{out}}
\varepsilon^{2/3}$, the trajectory jumps across $[\delta_u, u_{\mathrm{land}}]$, turns upward onto
$v = q(u)$ near $(u_{\mathrm{land}}, v_0)$, and climbs the right-branch trapping channel to hit
$\{v = v_{\mathrm{sec}}\}$ in $(u_{\mathrm{sec}}, u_{\mathrm{sec}} + \delta_S / 2)$ with
bidirectional $O(\varepsilon^{2/3})$ Hausdorff proximity and $O(\varepsilon^{-1/3})$ integrated
divergence. -/
theorem bottomJump_landing_to_section {f g : ℝ × ℝ → ℝ} {q : ℝ → ℝ} {R : Set (ℝ × ℝ)}
    {δ_u u_f u_sec u_land v₀ v_sec δ₀ C_out δ_S : ℝ}
    (hu_f : δ_u < u_f) (hu_f_sec : u_f < u_sec)
    (hu_sec_land : u_sec < u_land) (hδ₀ : 0 < δ₀)
    (hC_out : 0 < C_out) (hδ_S : δ_S ∈ Ioo 0 ((u_land - u_sec) / 4))
    (hR_open : IsOpen R)
    (hB_sub : Icc δ_u (u_land + δ₀) ×ˢ Icc (v₀ - δ₀) (v₀ + δ₀) ⊆ R)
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
    (hq_land : q u_land = v₀) (hv_sec : v_sec = q u_sec)
    (hf_jump_pos : ∀ u ∈ Ico δ_u u_land, 0 < f (u, v₀)) :
    ∃ (A ε_bot τ_bot C_H_bot C_div_bot : ℝ),
      0 < A ∧ 0 < ε_bot ∧ 0 < τ_bot ∧ 0 < C_H_bot ∧ 0 < C_div_bot ∧
      ∀ ε ∈ Ioo 0 ε_bot,
        ∀ {Vtilde : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0} (hLip : LipschitzWith L Vtilde)
          {U_ext : Set (ℝ × ℝ)},
          IsOpen U_ext →
          (Icc δ_u (u_land + δ₀) ×ˢ Icc (v₀ - δ₀) (v₀ + δ₀)) ∪
            {p : ℝ × ℝ | p.1 ∈ Icc (u_f - δ₀) (u_land + δ₀) ∧ |p.2 - q p.1| ≤ δ₀} ⊆ U_ext →
          U_ext ⊆ R →
          (∀ p ∈ U_ext, Vtilde p = (f p / ε, g p)) →
          ∀ {v_out : ℝ}, |v_out - v₀| ≤ C_out * ε ^ ((2 : ℝ) / 3) →
            let z := globalSolution Vtilde hLip (δ_u, v_out)
            ∃ t_sec ∈ Ioc 0 τ_bot,
              (z t_sec).1 ∈ Ioo u_sec (u_sec + δ_S / 2) ∧
              (z t_sec).1 - u_sec ≤ C_H_bot * ε ^ ((2 : ℝ) / 3) ∧
              (z t_sec).2 = v_sec ∧
              0 < v_sec - q (z t_sec).1 ∧
              v_sec - q (z t_sec).1 < A * ε / ((z t_sec).1 - u_f + ε ^ ((1 : ℝ) / 3)) ∧
              (∀ s ∈ Ico 0 t_sec, (z s).2 < v_sec ∧
                z s ∈ (Icc δ_u (u_land + δ₀) ×ˢ Icc (v₀ - δ₀) (v₀ + δ₀)) ∪
                  {p : ℝ × ℝ | p.1 ∈ Icc (u_f - δ₀) (u_land + δ₀) ∧ |p.2 - q p.1| ≤ δ₀}) ∧
              (let Γ_bot : Set (ℝ × ℝ) :=
                  (Icc δ_u u_land ×ˢ {v₀}) ∪
                    ((fun u ↦ (u, q u)) '' Icc (z t_sec).1 u_land);
                (∀ s ∈ Icc 0 t_sec, ∃ p ∈ Γ_bot,
                  dist (z s) p ≤ C_H_bot * ε ^ ((2 : ℝ) / 3)) ∧
                (∀ p ∈ Γ_bot, ∃ s ∈ Icc 0 t_sec,
                  dist (z s) p ≤ C_H_bot * ε ^ ((2 : ℝ) / 3))) ∧
              (ContDiff ℝ 2 Vtilde →
                ∫ s in (0 : ℝ)..t_sec, planarDiv Vtilde (z s) ≤
                  C_div_bot * ε ^ (-(1 : ℝ) / 3)) := by
  let B_bot : Set (ℝ × ℝ) := Icc δ_u (u_land + δ₀) ×ˢ Icc (v₀ - δ₀) (v₀ + δ₀)
  let N₀ : Set (ℝ × ℝ) := {p | p.1 ∈ Icc (u_f - δ₀) (u_land + δ₀) ∧ |p.2 - q p.1| ≤ δ₀}
  have hu_f_land : u_f < u_land := hu_f_sec.trans hu_sec_land
  have hf_c1 : ContDiffOn ℝ 1 f R := hf_c2.of_le (by norm_num)
  have hg_c1 : ContDiffOn ℝ 1 g R := hg_c2.of_le (by norm_num)
  have hB_bot_cpt : IsCompact B_bot := isCompact_Icc.prod isCompact_Icc
  have hN₀_cpt : IsCompact N₀ := isCompact_nullclineTube hq_c3.continuousOn
  have hK_cpt : IsCompact (B_bot ∪ N₀) := hB_bot_cpt.union hN₀_cpt
  have hK_R : B_bot ∪ N₀ ⊆ R := union_subset hB_sub hN₀_sub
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
  have hf_below := f_below_of_tube hR_open hf_c1 hN₀_sub hf_null hfy
  obtain ⟨M_G_bot, hMG_bot, hg_bot_bd⟩ := compact_abs_bound hB_bot_cpt
    (hg_c1.continuousOn.mono hB_sub)
  obtain ⟨M_fu, hM_fu, hfu_bd⟩ := compact_abs_bound hK_cpt
    ((fderiv_apply_contOn hR_open hf_c1 (1, 0)).mono hK_R)
  obtain ⟨M_gv, hM_gv, hgv_bd⟩ := compact_abs_bound hK_cpt
    ((fderiv_apply_contOn hR_open hg_c1 (0, 1)).mono hK_R)
  obtain ⟨hq_diff, hdq_c2⟩ := q_c3_deriv_contOn hq_c3
  obtain ⟨c₁, C₁, hc₁, _hC₁, hdq⟩ :=
    right_fold_slope_bounds hu_f_land hδ₀ hq_c3 hq'_uf hq''_uf hq'_neg
  -- Slope bounds `0 < c₃ ≤ -q'(u) ≤ C₃` on `[u_land - δ₀ / 2, u_land + δ₀ / 2]`
  have hland_sub : Icc (u_land - min (δ₀ / 2) ((u_land - u_sec) / 2)) (u_land + δ₀ / 2) ⊆
      Ioo (u_f - δ₀) (u_land + δ₀) := fun u hu ↦
    ⟨by linarith [hu.1, min_le_right (δ₀ / 2) ((u_land - u_sec) / 2), hu_f_sec, hδ₀],
     by linarith [hu.2, hδ₀]⟩
  set δ_pre := min (δ₀ / 2) ((u_land - u_sec) / 2)
  have hδ_pre_pos : 0 < δ_pre := lt_min (half_pos hδ₀) (by linarith)
  obtain ⟨c₃, C₃, hc₃, hC₃, hdq_land⟩ := compact_pos_bounds isCompact_Icc
    (⟨u_land, ⟨by linarith [hδ_pre_pos], by linarith [hδ₀]⟩⟩ :
      (Icc (u_land - δ_pre) (u_land + δ₀ / 2)).Nonempty)
    ((hdq_c2.continuousOn.mono hland_sub).neg)
    fun u hu ↦ neg_pos.mpr (hq'_neg u
      ⟨by linarith [hu.1, min_le_right (δ₀ / 2) ((u_land - u_sec) / 2), hu_f_sec],
       by linarith [hu.2, hδ₀]⟩)
  simp only [Pi.neg_apply] at hdq_land
  have hC₃_pos : 0 < C₃ := lt_of_lt_of_le hc₃ hC₃
  set δ₂ := min (min (δ_pre / 2) ((u_land - u_sec) / 8)) (δ₀ / (2 * C₃ + 2))
  have hδ₂_pos : 0 < δ₂ :=
    lt_min (lt_min (half_pos hδ_pre_pos) (by linarith)) (by positivity)
  have hδ₂_scale : (2 * C₃ + 2) * δ₂ ≤ δ₀ :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
      (by field_simp [(by positivity : (0 : ℝ) < 2 * C₃ + 2).ne'])
  have hδ₂_pre : δ₂ ≤ δ_pre / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₂_sec : δ₂ ≤ (u_land - u_sec) / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ₂_δ₀ : δ₂ ≤ δ₀ / 4 := by linarith [hδ₂_pre, min_le_left (δ₀ / 2) ((u_land - u_sec) / 2)]
  have hq_land_bds : ∀ u ∈ Icc (u_land - δ₂) (u_land + δ₂),
      |q u - v₀| ≤ C₃ * |u - u_land| := fun u hu ↦ by
    rw [← hq_land]
    have hsub_u : Icc (u_land - δ₂) (u_land + δ₂) ⊆ Icc (u_land - δ_pre) (u_land + δ₀ / 2) :=
      fun t ht ↦ ⟨by linarith [ht.1, hδ₂_pre, hδ_pre_pos], by linarith [ht.2, hδ₂_δ₀, hδ₀]⟩
    rcases le_total u u_land with hle | hge
    · have hlo := drift_ge (m := -C₃) hle
        (fun t ht ↦ (hq_diff t (hland_sub (hsub_u ⟨hu.1.trans ht.1,
          ht.2.trans (by linarith [hδ₂_pos])⟩))).continuousAt.continuousWithinAt)
        fun t ht ↦ by
          have htI := hsub_u ⟨hu.1.trans ht.1.le, ht.2.le.trans (by linarith [hδ₂_pos])⟩
          exact ⟨(hq_diff t (hland_sub htI)).hasDerivAt, by linarith [(hdq_land t htI).2]⟩
      have hhi := drift_le (M := 0) hle
        (fun t ht ↦ (hq_diff t (hland_sub (hsub_u ⟨hu.1.trans ht.1,
          ht.2.trans (by linarith [hδ₂_pos])⟩))).continuousAt.continuousWithinAt)
        fun t ht ↦ by
          have htI := hsub_u ⟨hu.1.trans ht.1.le, ht.2.le.trans (by linarith [hδ₂_pos])⟩
          exact ⟨(hq_diff t (hland_sub htI)).hasDerivAt, by linarith [(hdq_land t htI).1, hc₃]⟩
      simp only [zero_mul, add_zero] at hhi
      have hnn := mul_nonneg hC₃_pos.le (sub_nonneg.mpr hle)
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      exact abs_le.mpr ⟨by linarith only [hhi, hnn], by linarith only [hlo]⟩
    · have hlo := drift_ge (m := -C₃) hge
        (fun t ht ↦ (hq_diff t (hland_sub (hsub_u
          ⟨(by linarith only [hδ₂_pos] : u_land - δ₂ ≤ u_land).trans ht.1,
          ht.2.trans hu.2⟩))).continuousAt.continuousWithinAt)
        fun t ht ↦ by
          have htI := hsub_u ⟨(by linarith [hδ₂_pos] : u_land - δ₂ ≤ u_land).trans ht.1.le,
            ht.2.le.trans hu.2⟩
          exact ⟨(hq_diff t (hland_sub htI)).hasDerivAt, by linarith [(hdq_land t htI).2]⟩
      have hhi := drift_le (M := 0) hge
        (fun t ht ↦ (hq_diff t (hland_sub (hsub_u
          ⟨(by linarith only [hδ₂_pos] : u_land - δ₂ ≤ u_land).trans ht.1,
          ht.2.trans hu.2⟩))).continuousAt.continuousWithinAt)
        fun t ht ↦ by
          have htI := hsub_u ⟨(by linarith [hδ₂_pos] : u_land - δ₂ ≤ u_land).trans ht.1.le,
            ht.2.le.trans hu.2⟩
          exact ⟨(hq_diff t (hland_sub htI)).hasDerivAt, by linarith [(hdq_land t htI).1, hc₃]⟩
      simp only [zero_mul, add_zero] at hhi
      have hnn := mul_nonneg hC₃_pos.le (sub_nonneg.mpr hge)
      rw [abs_of_nonneg (sub_nonneg.mpr hge)]
      exact abs_le.mpr ⟨by linarith only [hlo], by linarith only [hhi, hnn]⟩
  have hq_land_coerc : ∀ u ∈ Icc (u_land - δ₂) (u_land + δ₂),
      c₃ * |u - u_land| ≤ |q u - v₀| := fun u hu ↦ by
    rw [← hq_land]
    have hsub_u : Icc (u_land - δ₂) (u_land + δ₂) ⊆ Icc (u_land - δ_pre) (u_land + δ₀ / 2) :=
      fun t ht ↦ ⟨by linarith [ht.1, hδ₂_pre, hδ_pre_pos], by linarith [ht.2, hδ₂_δ₀, hδ₀]⟩
    rcases le_total u u_land with hle | hge
    · have hhi := drift_le (M := -c₃) hle
        (fun t ht ↦ (hq_diff t (hland_sub (hsub_u ⟨hu.1.trans ht.1,
          ht.2.trans (by linarith [hδ₂_pos])⟩))).continuousAt.continuousWithinAt)
        fun t ht ↦ by
          have htI := hsub_u ⟨hu.1.trans ht.1.le, ht.2.le.trans (by linarith [hδ₂_pos])⟩
          exact ⟨(hq_diff t (hland_sub htI)).hasDerivAt, by linarith [(hdq_land t htI).1]⟩
      rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_nonneg (by nlinarith [hc₃])]
      linarith only [hhi]
    · have hhi := drift_le (M := -c₃) hge
        (fun t ht ↦ (hq_diff t (hland_sub (hsub_u
          ⟨(by linarith only [hδ₂_pos] : u_land - δ₂ ≤ u_land).trans ht.1,
          ht.2.trans hu.2⟩))).continuousAt.continuousWithinAt)
        fun t ht ↦ by
          have htI := hsub_u ⟨(by linarith [hδ₂_pos] : u_land - δ₂ ≤ u_land).trans ht.1.le,
            ht.2.le.trans hu.2⟩
          exact ⟨(hq_diff t (hland_sub htI)).hasDerivAt, by linarith [(hdq_land t htI).1]⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hge), abs_of_nonpos (by nlinarith [hc₃])]
      linarith only [hhi]
  have hq_anti_all : StrictAntiOn q (Icc u_f (u_land + δ₀ / 2)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (hq_c3.continuousOn.mono fun u hu ↦ ⟨by linarith [hu.1, hδ₀], by linarith [hu.2, hδ₀]⟩)
      fun u hu ↦ by
        rw [interior_Icc] at hu
        exact hq'_neg u ⟨hu.1, by linarith [hu.2, hδ₀]⟩
  have hv₀_lt_vsec : v₀ < v_sec := by
    rw [← hq_land, hv_sec]
    exact hq_anti_all ⟨hu_f_sec.le, by linarith⟩ ⟨hu_f_land.le, by linarith⟩ hu_sec_land
  -- Fast-jump positive bound on `Icc δ_u (u_land - δ₂) ×ˢ Icc (v₀ - δ_j) (v₀ + δ_j)`
  have hj_lt : δ_u < u_land - δ₂ := by linarith [hu_f, hu_f_sec, hu_sec_land, hδ₂_sec]
  obtain ⟨c_j0, _, hcj0_pos, _, hfj0⟩ := compact_pos_bounds isCompact_Icc
    (⟨δ_u, left_mem_Icc.mpr hj_lt.le⟩ : (Icc δ_u (u_land - δ₂)).Nonempty)
    (hf_c1.continuousOn.comp (f := fun u ↦ (u, v₀))
      (continuousOn_id.prodMk continuousOn_const)
      fun u (hu : u ∈ Icc δ_u (u_land - δ₂)) ↦ hB_sub
        ⟨⟨hu.1, by linarith [hu.2, hδ₂_pos, hδ₀]⟩, ⟨by linarith [hδ₀], by linarith [hδ₀]⟩⟩)
    fun u hu ↦ hf_jump_pos u ⟨hu.1, by linarith [hu.2, hδ₂_pos]⟩
  simp only [Function.comp_apply] at hfj0
  obtain ⟨η_j, hη_j_pos, huc_f⟩ := Metric.uniformContinuousOn_iff.mp
    (hB_bot_cpt.uniformContinuousOn_of_continuous (hf_c1.continuousOn.mono hB_sub))
    (c_j0 / 2) (half_pos hcj0_pos)
  set δ_j := min (min (δ₀ / 2) (δ₂ / 2)) (min (η_j / 2) ((v_sec - v₀) / 2))
  have hδ_j_pos : 0 < δ_j :=
    lt_min (lt_min (half_pos hδ₀) (half_pos hδ₂_pos))
      (lt_min (half_pos hη_j_pos) (half_pos (sub_pos.mpr hv₀_lt_vsec)))
  set c_j := c_j0 / 2
  have hc_j_pos : 0 < c_j := half_pos hcj0_pos
  have hf_strip : ∀ u ∈ Icc δ_u (u_land - δ₂), ∀ v ∈ Icc (v₀ - δ_j) (v₀ + δ_j),
      c_j ≤ f (u, v) := fun u hu v hv ↦ by
    have hδj_0 : δ_j ≤ δ₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hδj_η : δ_j ≤ η_j / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hp_B : (u, v) ∈ B_bot :=
      ⟨⟨hu.1, by linarith [hu.2, hδ₂_pos, hδ₀]⟩,
       ⟨by linarith [hv.1, hδj_0, hδ₀], by linarith [hv.2, hδj_0, hδ₀]⟩⟩
    have hq_B : (u, v₀) ∈ B_bot :=
      ⟨⟨hu.1, by linarith [hu.2, hδ₂_pos, hδ₀]⟩, ⟨by linarith [hδ₀], by linarith [hδ₀]⟩⟩
    have hdist : dist (u, v) (u, v₀) < η_j := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq]
      exact max_lt hη_j_pos (abs_lt.mpr
        ⟨by linarith [hv.1, hδj_η, hη_j_pos], by linarith [hv.2, hδj_η, hη_j_pos]⟩)
    have hdiff := huc_f (u, v) hp_B (u, v₀) hq_B hdist
    rw [Real.dist_eq] at hdiff
    dsimp [c_j] at hdiff ⊢; linarith only [(abs_lt.mp hdiff).1, (hfj0 u hu).1]
  obtain ⟨A, hA_def⟩ : ∃ x, x =
      max (4 * M_G / (c₁ * m_Y) + 1) (Real.sqrt (8 * M_G / m_Y) + 1) := ⟨_, rfl⟩
  have hA_pos : 0 < A :=
    hA_def ▸ lt_of_lt_of_le (add_pos (by positivity) one_pos) (le_max_left _ _)
  obtain ⟨C_jump, hC_jump_def⟩ : ∃ x, x = (u_land - δ₂ - δ_u) / c_j := ⟨_, rfl⟩
  have hC_jump_pos : 0 < C_jump := hC_jump_def ▸ div_pos (sub_pos.mpr hj_lt) hc_j_pos
  obtain ⟨C_land, hC_land_def⟩ : ∃ x, x =
      (1 / (c₃ * m_Y)) * max (Real.log (1 + c₃ * m_Y * ((C₃ + 2) * δ₂) / m_G)) 1 := ⟨_, rfl⟩
  have hC_land_pos : 0 < C_land := hC_land_def ▸ mul_pos (by positivity)
    (lt_of_lt_of_le one_pos (le_max_right _ _))
  obtain ⟨C_v2, hCv2_def⟩ : ∃ x, x = C_out + M_G_bot * C_jump := ⟨_, rfl⟩
  have hCv2_pos : 0 < C_v2 := hCv2_def ▸ by positivity
  obtain ⟨C_vturn, hCvturn_def⟩ : ∃ x, x = C_v2 + 4 * M_G * C_land := ⟨_, rfl⟩
  have hCvturn_pos : 0 < C_vturn := hCvturn_def ▸ by positivity
  obtain ⟨C_uturn, hCuturn_def⟩ : ∃ x, x = C_vturn / c₃ := ⟨_, rfl⟩
  have hCuturn_pos : 0 < C_uturn := hCuturn_def ▸ div_pos hCvturn_pos hc₃
  obtain ⟨C_usec, hCusec_def⟩ : ∃ x, x = A / (c₁ * (u_sec - u_f)) := ⟨_, rfl⟩
  have hCusec_pos : 0 < C_usec := hCusec_def ▸ div_pos hA_pos (mul_pos hc₁ (sub_pos.mpr hu_f_sec))
  obtain ⟨τ_bot, hτ_bot_def⟩ : ∃ x, x =
      C_jump + 4 * C_land + (q u_f - q (u_land + δ₀ / 2) + δ₀) / m_G := ⟨_, rfl⟩
  have hq_uf_gt_end : q (u_land + δ₀ / 2) < q u_f :=
    hq_anti_all ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hτ_bot_pos : 0 < τ_bot := by
    have := div_pos (by linarith only [hq_uf_gt_end, hδ₀] :
      0 < q u_f - q (u_land + δ₀ / 2) + δ₀) hm_g
    rw [hτ_bot_def]; positivity
  obtain ⟨C_H_bot, hCH_def⟩ : ∃ x, x = max (max C_vturn C_uturn) (max A C_usec) := ⟨_, rfl⟩
  have hCH_pos : 0 < C_H_bot := hCH_def ▸
    lt_of_lt_of_le hCvturn_pos ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨⟨L_Fu, hL_Fu, hfu_lip⟩, hfu_null_eq⟩ :=
    fu_lip_and_nullcline_on_tube hδ₀.le hR_open hf_c2 hq_c3.continuousOn hN₀_sub hf_null
  obtain ⟨C_div_bot, hCdiv_def⟩ : ∃ x, x =
      (C_jump + 4 * C_land) * (M_fu + M_gv) + τ_bot * (L_Fu * A + M_gv) := ⟨_, rfl⟩
  have hCdiv_pos : 0 < C_div_bot := hCdiv_def ▸ by positivity
  obtain ⟨r_23, hr23_def⟩ : ∃ x, x = min (min (δ_j / (2 * C_v2)) (c₃ * δ₂ / (2 * C_vturn)))
    (min (δ₀ / (2 * A))
      (min ((u_land - u_sec) / (4 * C_uturn)) ((δ_S / 4) / C_usec))) := ⟨_, rfl⟩
  have hr23_pos : 0 < r_23 := by
    rw [hr23_def]; simp only [lt_min_iff]
    exact ⟨⟨by positivity, by positivity⟩,
      ⟨by positivity, ⟨div_pos (sub_pos.mpr hu_sec_land) (by positivity),
        div_pos (by linarith only [hδ_S.1]) hCusec_pos⟩⟩⟩
  obtain ⟨ε_bot, hε_bot_def⟩ : ∃ x, x = min 1 (r_23 ^ ((3 : ℝ) / 2)) := ⟨_, rfl⟩
  have hε_bot_pos : 0 < ε_bot := hε_bot_def ▸ lt_min one_pos (Real.rpow_pos_of_pos hr23_pos _)
  refine ⟨A, ε_bot, τ_bot, C_H_bot, C_div_bot, hA_pos, hε_bot_pos, hτ_bot_pos,
    hCH_pos, hCdiv_pos, ?_⟩
  intro ε hε Vtilde L hLip U_ext hU_open hK_U hU_R hV_eq v_out hv_out z
  have hB_U : B_bot ⊆ U_ext := subset_union_left.trans hK_U
  have hN₀_U : N₀ ⊆ U_ext := subset_union_right.trans hK_U
  have hε_pos : 0 < ε := hε.1
  have hε_lt : ε < 1 ∧ ε < r_23 ^ ((3 : ℝ) / 2) := by
    have h := hε.2; rw [hε_bot_def, lt_min_iff] at h; exact h
  have hε1 : ε ≤ 1 := hε_lt.1.le
  have hr : ε ^ ((2 : ℝ) / 3) ≤ r_23 :=
    (Real.rpow_le_rpow hε_pos.le hε_lt.2.le (by norm_num)).trans_eq
      (by rw [← Real.rpow_mul hr23_pos.le]; norm_num)
  rw [hr23_def] at hr; simp only [le_min_iff] at hr
  have hε_23 : ε ≤ ε ^ ((2 : ℝ) / 3) := by
    conv_lhs => rw [← Real.rpow_one ε]
    exact Real.rpow_le_rpow_of_exponent_ge hε_pos hε1 (by norm_num)
  have hlog4 := eps_log_le_four_rpow_two_thirds hε_pos hε1
  have hCv2_δj : C_v2 * ε ^ ((2 : ℝ) / 3) ≤ δ_j / 2 :=
    (mul_le_mul_of_nonneg_left hr.1.1 hCv2_pos.le).trans_eq (by field_simp [hCv2_pos.ne'])
  have hCvturn_c3 : C_vturn * ε ^ ((2 : ℝ) / 3) ≤ c₃ * δ₂ / 2 :=
    (mul_le_mul_of_nonneg_left hr.1.2 hCvturn_pos.le).trans_eq (by field_simp [hCvturn_pos.ne'])
  have hε_rad : A * ε ^ ((2 : ℝ) / 3) ≤ δ₀ / 2 :=
    (mul_le_mul_of_nonneg_left hr.2.1 hA_pos.le).trans_eq (by field_simp [hA_pos.ne'])
  have hz_cont : Continuous z := continuous_globalSolution_apply Vtilde hLip (δ_u, v_out)
  have hz01 : (z 0).1 = δ_u := by simp [z, globalSolution_zero]
  obtain ⟨t₁, ht₁_pos, t_land, ht_land_pos, ht₁_le, ht_land_23, hmem₁_on, hland_on,
      hx_mono_land, hq_uturn_eq, huturn_near⟩ :=
    bottomJump_to_turnaround hLip hu_f_sec hu_sec_land hδ₀ hδ_pre_pos hδ₂_pos hδ_j_pos hc_j_pos
      hm_y hm_g hMg_pos hMG_bot hc₃ hC₃ hC_jump_pos hC_land_pos hj_lt hδ₂_scale hδ₂_pre hδ₂_sec
      hδ₂_δ₀ ((min_le_left _ _).trans (min_le_left _ _))
      ((min_le_left _ _).trans (min_le_right _ _))
      hC_jump_def hC_land_def hCv2_def hCvturn_def hCuturn_def hB_U hN₀_U hV_eq hq_diff
      hq_anti_all hq_land (fun u hu v h1 h2 ↦ (hf_below u hu v h1 h2).1) hgb hg_bot_bd
      (fun u hu ↦ (hdq_land u hu).1) hq_land_bds hq_land_coerc hf_strip hε_pos hε1 hε_23 hlog4
      hCv2_δj hCvturn_c3 hv_out
  set t_turn := t₁ + t_land
  change (z t_turn).2 = q (z t_turn).1 at hq_uturn_eq
  have huturn_box : (z t_turn).1 ∈ Icc (u_land - δ₂) (u_land + δ₂) :=
    (hland_on t_land ⟨ht_land_pos.le, le_rfl⟩).1
  -- Stage 3: Climb right trapping channel from `z t_turn` to `{v = v_sec}`
  have huturn_sub : (z t_turn).1 ∈ Icc u_f (u_land + δ₀ / 2) :=
    ⟨by linarith only [huturn_box.1, hu_f_sec, hu_sec_land, hδ₂_sec],
     by linarith only [huturn_box.2, hδ₂_δ₀, hδ₀]⟩
  have huturn_gt_sec : u_sec < (z t_turn).1 := by
    have h1 : C_uturn * ε ^ ((2 : ℝ) / 3) ≤ (u_land - u_sec) / 4 :=
      (mul_le_mul_of_nonneg_left hr.2.2.1 hCuturn_pos.le).trans_eq
        (by field_simp [hCuturn_pos.ne'])
    linarith only [(abs_le.mp huturn_near).1, h1, hu_sec_land]
  have hrp_turn : 0 < A * ε / ((z t_turn).1 - u_f + ε ^ ((1 : ℝ) / 3)) :=
    div_pos (mul_pos hA_pos hε_pos)
      (by have hp := Real.rpow_pos_of_pos hε_pos ((1 : ℝ) / 3); linarith only [hp, huturn_sub.1])
  obtain ⟨t_M, ht_M_nn, ht_M_le, hxM_eq, hch_on, hch_pos, hch_anti, hch_mono⟩ :=
    rightChannel_trapping_to_fold (y_s := (z t_turn).2) hLip hδ₀ hm_y hm_g hMg_ge hc₁ hR_open
      hf_c1 hN₀_U hU_R hV_eq hq_diff hf_null hfy hgb hdq hε_pos (hA_def ▸ hε_rad) huturn_sub
      (sub_nonneg.mpr hq_uturn_eq.symm.le) (by rw [hq_uturn_eq, sub_self, ← hA_def]; exact hrp_turn)
  rw [← hA_def] at ht_M_le hch_on
  rw [Prod.mk.eta] at hxM_eq hch_on hch_pos hch_anti hch_mono
  let z₃ := globalSolution Vtilde hLip (z t_turn)
  have hshift3 : ∀ r, globalSolution Vtilde hLip (z t_turn) r = z (t_turn + r) :=
    fun r ↦ (globalSolution_add Vtilde hLip (δ_u, v_out) t_turn r).symm
  have hz₃_shift : ∀ r, z₃ r = z (t_turn + r) := hshift3
  have hz₃_cont : Continuous z₃ := continuous_globalSolution_apply Vtilde hLip (z t_turn)
  have ht_M_pos : 0 < t_M := ht_M_nn.lt_of_ne' fun e ↦ by
    rw [e, globalSolution_zero] at hxM_eq
    linarith only [hxM_eq, huturn_gt_sec, hu_f_sec]
  have hv_turn_lt_sec : (z₃ 0).2 < v_sec := by
    dsimp only [z₃]
    rw [globalSolution_zero, hq_uturn_eq, hv_sec]
    exact hq_anti_all ⟨hu_f_sec.le, by linarith only [hu_sec_land, hδ₀]⟩ huturn_sub huturn_gt_sec
  have hv_M_gt_sec : v_sec < (z₃ t_M).2 := by
    dsimp only [z₃]
    have h1 := (hch_on t_M ⟨ht_M_nn, le_rfl⟩).2.1
    rw [hxM_eq] at h1
    have h2 : v_sec < q u_f := by
      rw [hv_sec]
      exact hq_anti_all ⟨le_rfl, by linarith only [hu_f_land, hδ₀]⟩
        ⟨hu_f_sec.le, by linarith only [hu_sec_land, hδ₀]⟩ hu_f_sec
    linarith only [h1, h2]
  obtain ⟨r_sec, hr_sec, hvr_sec⟩ := intermediate_value_Icc ht_M_nn hz₃_cont.snd.continuousOn
    ⟨hv_turn_lt_sec.le, hv_M_gt_sec.le⟩
  dsimp only at hvr_sec
  have hr_sec_pos : 0 < r_sec := hr_sec.1.lt_of_ne' fun e ↦ by
    rw [e] at hvr_sec; linarith only [hvr_sec, hv_turn_lt_sec]
  set t_sec := t_turn + r_sec
  have htsec_pos : 0 < t_sec := add_pos (add_pos ht₁_pos ht_land_pos) hr_sec_pos
  have htsec_le : t_sec ≤ τ_bot := by
    have h1 : t₁ ≤ C_jump := ht₁_le.trans ((mul_le_mul_of_nonneg_left hε1 hC_jump_pos.le).trans_eq
      (mul_one _))
    have h2 : t_land ≤ 4 * C_land := ht_land_23.trans
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_one hε_pos.le hε1 (by norm_num))
        (by positivity)).trans_eq (mul_one _))
    have h3 : r_sec ≤ (q u_f - q (u_land + δ₀ / 2) + δ₀) / m_G := by
      have hq_ge : q (u_land + δ₀ / 2) ≤ q (z t_turn).1 :=
        hq_anti_all.antitoneOn huturn_sub ⟨by linarith only [hu_f_land, hδ₀], le_rfl⟩ huturn_sub.2
      exact hr_sec.2.trans (ht_M_le.trans (div_le_div_of_nonneg_right
        (by linarith only [hq_ge, hε_rad, hδ₀]) hm_g.le))
    dsimp only [t_sec, t_turn]; rw [hτ_bot_def]; linarith only [h1, h2, h3]
  have hzsec_2 : (z t_sec).2 = v_sec := by
    dsimp only [t_sec]; rw [← hz₃_shift r_sec]; exact hvr_sec
  have hw_sec_pos : 0 < v_sec - q (z t_sec).1 := by
    have h1 := hch_pos r_sec ⟨hr_sec_pos, hr_sec.2⟩
    rwa [hshift3 r_sec, show t_turn + r_sec = t_sec from rfl, hzsec_2] at h1
  have hw_sec_lt : v_sec - q (z t_sec).1 <
      A * ε / ((z t_sec).1 - u_f + ε ^ ((1 : ℝ) / 3)) := by
    have h1 := (hch_on r_sec hr_sec).2.2
    rwa [hshift3 r_sec, show t_turn + r_sec = t_sec from rfl, hzsec_2] at h1
  have husec_lt : u_sec < (z t_sec).1 := by
    have hc := (hch_on r_sec hr_sec).1
    rw [hshift3 r_sec, show t_turn + r_sec = t_sec from rfl] at hc
    by_contra! hle
    have hq_ge : v_sec ≤ q (z t_sec).1 := hv_sec ▸ hq_anti_all.antitoneOn
      ⟨hc.1, hc.2.trans huturn_sub.2⟩ ⟨hu_f_sec.le, by linarith only [hu_sec_land, hδ₀]⟩ hle
    linarith only [hq_ge, hw_sec_pos]
  have husec_diff : (z t_sec).1 - u_sec ≤ C_usec * ε ^ ((2 : ℝ) / 3) := by
    have hc := (hch_on r_sec hr_sec).1
    rw [hshift3 r_sec, show t_turn + r_sec = t_sec from rfl] at hc
    have hrad := channelRadius_le hA_pos hε_pos (show -(z t_sec).1 ≤ -u_f by linarith only [hc.1])
    rw [channelRadius_apply, show -u_f - -(z t_sec).1 = (z t_sec).1 - u_f by ring] at hrad
    have hq_le := drift_le (M := -(c₁ * (u_sec - u_f))) husec_lt.le
      (fun u hu ↦ (hq_diff u ⟨by linarith only [hu_f_sec, hu.1, hδ₀],
        by linarith only [hu.2, hc.2, huturn_sub.2, hδ₀]⟩).continuousAt.continuousWithinAt)
      fun u hu ↦ by
        have huI : u ∈ Icc u_f (u_land + δ₀ / 2) :=
          ⟨hu_f_sec.le.trans hu.1.le, hu.2.le.trans (hc.2.trans huturn_sub.2)⟩
        have hd1 := (hdq u huI).1
        exact ⟨(hq_diff u ⟨by linarith only [huI.1, hδ₀],
          by linarith only [huI.2, hδ₀]⟩).hasDerivAt,
          by nlinarith only [hd1, hc₁, hu.1]⟩
    have hcoerc : c₁ * (u_sec - u_f) * ((z t_sec).1 - u_sec) ≤ A * ε ^ ((2 : ℝ) / 3) := by
      rw [← hv_sec] at hq_le
      linarith only [hq_le, hw_sec_lt, hrad]
    rw [hCusec_def, div_mul_eq_mul_div, le_div_iff₀ (mul_pos hc₁ (sub_pos.mpr hu_f_sec)), mul_comm]
    exact hcoerc
  have husec_Ioo : (z t_sec).1 ∈ Ioo u_sec (u_sec + δ_S / 2) := by
    refine ⟨husec_lt, ?_⟩
    have h1 : C_usec * ε ^ ((2 : ℝ) / 3) ≤ δ_S / 4 :=
      (mul_le_mul_of_nonneg_left hr.2.2.2 hCusec_pos.le).trans_eq
        (by field_simp [hCusec_pos.ne'])
    linarith only [husec_diff, h1, hδ_S.1]
  have hCH_ge1 : C_vturn ≤ C_H_bot := hCH_def ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hCH_ge2 : C_uturn ≤ C_H_bot := hCH_def ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hCH_ge3 : A ≤ C_H_bot := hCH_def ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hCH_ge4 : C_usec ≤ C_H_bot := hCH_def ▸ (le_max_right _ _).trans (le_max_right _ _)
  have hε23_nn : 0 ≤ ε ^ ((2 : ℝ) / 3) := (Real.rpow_pos_of_pos hε_pos _).le
  -- `z s` stays below `v_sec` and in `B_bot ∪ N₀` on `[0, t_sec)`
  have hIco_bot : ∀ s ∈ Ico 0 t_sec, (z s).2 < v_sec ∧ z s ∈ B_bot ∪ N₀ := fun s hs ↦ by
    rcases le_or_gt s t₁ with hle1 | hgt1
    · have hδj_sec : δ_j ≤ (v_sec - v₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      have hm := hmem₁_on s ⟨hs.1, hle1⟩
      exact ⟨by linarith only [hm.2.1, hδj_sec, hv₀_lt_vsec], Or.inl hm.2.2.1⟩
    · rcases le_or_gt s t_turn with hle2 | hgt2
      · set r := s - t₁
        have hr0 : r ∈ Icc 0 t_land :=
          ⟨(sub_pos.mpr hgt1).le, by dsimp only [r, t_turn] at hle2 ⊢; linarith only [hle2]⟩
        have hl := hland_on r hr0
        rw [show t₁ + r = s by dsimp only [r]; ring] at hl
        have hq_lt_sec : q (z s).1 < v_sec := by
          rw [hv_sec]
          exact hq_anti_all ⟨hu_f_sec.le, by linarith only [hu_sec_land, hδ₀]⟩
            ⟨by linarith only [hl.1.1, hu_f_sec, hu_sec_land, hδ₂_sec],
             by linarith only [hl.1.2, hδ₂_δ₀, hδ₀]⟩
            (by linarith only [hl.1.1, hδ₂_sec, hu_sec_land])
        exact ⟨by linarith only [hl.2.1, hq_lt_sec], Or.inr hl.2.2.1⟩
      · set r := s - t_turn
        have hr_lt : r < r_sec := by dsimp only [r, t_sec] at hs ⊢; linarith only [hs.2]
        have hr0 : r ∈ Icc 0 t_M := ⟨(sub_pos.mpr hgt2).le, hr_lt.le.trans hr_sec.2⟩
        have hm := hch_mono hr0 hr_sec hr_lt
        change (z₃ r).2 < (z₃ r_sec).2 at hm
        rw [hz₃_shift r, show t_turn + r = s by dsimp only [r]; ring, hvr_sec] at hm
        have hc := hch_on r hr0
        rw [hshift3 r, show t_turn + r = s by dsimp only [r]; ring] at hc
        have hrad := channelRadius_le hA_pos hε_pos
          (show -(z s).1 ≤ -u_f by linarith only [hc.1.1])
        rw [channelRadius_apply, show -u_f - -(z s).1 = (z s).1 - u_f by ring] at hrad
        have hN : z s ∈ N₀ :=
          ⟨⟨by linarith only [hc.1.1, hδ₀], by linarith only [hc.1.2, huturn_sub.2, hδ₀]⟩,
           by rw [abs_of_nonneg hc.2.1]; linarith only [hc.2.2, hrad, hε_rad, hδ₀]⟩
        exact ⟨hm, Or.inr hN⟩
  -- Bidirectional `O(ε^(2/3))` Hausdorff bound to `Γ_bot`
  have hCH_v2 : C_v2 ≤ C_H_bot :=
    (show C_v2 ≤ C_vturn by
      rw [hCvturn_def]; linarith only [mul_pos hMg_pos hC_land_pos]).trans hCH_ge1
  have hch_on_rad : ∀ r ∈ Icc 0 t_M,
      (z (t_turn + r)).1 ∈ Icc u_f (z t_turn).1 ∧
      0 ≤ (z (t_turn + r)).2 - q (z (t_turn + r)).1 ∧
      (z (t_turn + r)).2 - q (z (t_turn + r)).1 <
        channelRadius A ε (-u_f) (-(z (t_turn + r)).1) := fun r hr ↦ by
    have hc := hch_on r hr; rw [hshift3 r] at hc
    refine ⟨hc.1, hc.2.1, ?_⟩
    rw [channelRadius_apply, show -u_f - -(z (t_turn + r)).1 = (z (t_turn + r)).1 - u_f by ring]
    exact hc.2.2
  have hH_bot := bottomJump_hausdorff_bound hu_f_sec hu_sec_land hδ₀ hδ₂_pos hj_lt hA_pos
    hCH_pos hε_pos hCH_v2 hCH_ge1 hCH_ge2 hCH_ge3 hq_anti_all hq_land hz_cont hz01 ht₁_pos
    ht_land_pos hr_sec_pos hr_sec.2 ht_M_pos
    (fun s hs ↦ (hmem₁_on s hs).1) (fun s hs ↦ (hmem₁_on s hs).2.2.2)
    (fun r hr ↦ (hland_on r hr).1.1) (fun r hr ↦ (hland_on r hr).2.2.2)
    hx_mono_land hq_uturn_eq huturn_sub huturn_near husec_lt hch_on_rad
    (fun a ha b hb hab ↦ by
      have hm := hch_anti.antitoneOn ha hb hab; change (z₃ b).1 ≤ (z₃ a).1 at hm
      rwa [hz₃_shift a, hz₃_shift b] at hm)
    (fun a ha b hb hab ↦ by
      have hm := hch_mono.monotoneOn ha hb hab; change (z₃ a).2 ≤ (z₃ b).2 at hm
      rwa [hz₃_shift a, hz₃_shift b] at hm)
  refine ⟨t_sec, ⟨htsec_pos, htsec_le⟩, husec_Ioo,
    husec_diff.trans (mul_le_mul_of_nonneg_right hCH_ge4 hε23_nn),
    hzsec_2, hw_sec_pos, hw_sec_lt, hIco_bot, hH_bot, fun hV_c2 ↦ ?_⟩
  have ht_turn_23 : t_turn ≤ (C_jump + 4 * C_land) * ε ^ ((2 : ℝ) / 3) := by
    have h1 : t₁ ≤ C_jump * ε ^ ((2 : ℝ) / 3) :=
      ht₁_le.trans (mul_le_mul_of_nonneg_left hε_23 hC_jump_pos.le)
    dsimp only [t_turn]; linarith only [h1, ht_land_23,
      show (C_jump + 4 * C_land) * ε ^ ((2 : ℝ) / 3) =
        C_jump * ε ^ ((2 : ℝ) / 3) + 4 * C_land * ε ^ ((2 : ℝ) / 3) by ring]
  exact bottomJump_div_bound hδ₀ hm_y hc₁ hL_Fu hA_pos hM_gv hC_jump_pos hC_land_pos hCdiv_def
    hR_open hU_open hU_R hK_U hf_c1 hg_c1 hV_eq hV_c2 hq_diff
    (fun p hp ↦ (hfy p hp).2) (fun u hu ↦ (hdq u hu).1) hfu_null_eq hfu_lip hfu_bd hgv_bd
    hε_pos hε1 hε_rad hz_cont (add_pos ht₁_pos ht_land_pos) hr_sec_pos hr_sec.2
    ht_turn_23 htsec_le huturn_sub (fun s hs ↦ (hIco_bot s hs).2) hch_on_rad

end PaperLib.Dynamics
