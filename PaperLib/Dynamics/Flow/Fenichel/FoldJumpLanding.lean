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
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Top Quadratic Fold Exit and Fast Jump to the Entry Line

Riccati passage past a generic quadratic jump fold $(u_f, q(u_f))$ and $O(\varepsilon)$ fast
horizontal jump to a vertical entry line $u = \delta_u$, with $O(\varepsilon^{-1/3})$ integrated
planar divergence under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.Dynamics.topFold_jump_to_line`: Riccati fold exit and fast jump across $[\delta_u,
  u_f]$ with $O(\varepsilon^{2/3})$ arrival accuracy and $O(\varepsilon^{-1/3})$ integrated
  divergence.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff NNReal

open ODE PaperLib.ODE

namespace PaperLib.Dynamics

/-! ## 1. Internal Calculus and Quadratic Fold Coercivity Helpers -/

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

private lemma q_c3_interior_derivs {q : ℝ → ℝ} {a b : ℝ} (hq : ContDiffOn ℝ 3 q (Icc a b)) :
    (∀ u ∈ Ioo a b, DifferentiableAt ℝ q u) ∧
    ContDiffOn ℝ 2 (deriv q) (Ioo a b) ∧
    (∀ u ∈ Ioo a b, DifferentiableAt ℝ (deriv q) u) ∧
    ContinuousOn (deriv (deriv q)) (Ioo a b) ∧
    (∀ u ∈ Ioo a b, iteratedDeriv 2 q u = deriv (deriv q) u) := by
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
  have hdq_c2 : ContDiffOn ℝ 2 (deriv q) (Ioo a b) :=
    hfd_c2.congr fun u hu ↦ (hfd_eq u hu).symm
  have hdiff_dq : ∀ u ∈ Ioo a b, DifferentiableAt ℝ (deriv q) u := fun u hu ↦
    (hdq_c2.contDiffAt (isOpen_Ioo.mem_nhds hu)).differentiableAt (by norm_num)
  have hfd2_c1 : ContDiffOn ℝ 1 (fun u ↦ fderiv ℝ (deriv q) u 1) (Ioo a b) :=
    ContDiffOn.clm_apply
      (fun u hu ↦ ((hdq_c2.contDiffAt (isOpen_Ioo.mem_nhds hu)).fderiv_right (m := 1)
        (by norm_num)).contDiffWithinAt)
      contDiffOn_const
  have hfd2_eq : ∀ u ∈ Ioo a b, fderiv ℝ (deriv q) u 1 = deriv (deriv q) u := fun u hu ↦ by
    rw [(hdiff_dq u hu).hasDerivAt.hasFDerivAt.fderiv]; simp
  have hddq_cont : ContinuousOn (deriv (deriv q)) (Ioo a b) :=
    (hfd2_c1.congr fun u hu ↦ (hfd2_eq u hu).symm).continuousOn
  exact ⟨hdiff_q, hdq_c2, hdiff_dq, hddq_cont, fun u _ ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one]⟩

private lemma nonneg_of_deriv2_nonneg_Icc {ψ ψ' ψ'' : ℝ → ℝ} {c δ : ℝ}
    (h0 : ψ c = 0) (hd0 : ψ' c = 0)
    (hd1 : ∀ t ∈ Icc (c - δ) (c + δ), HasDerivAt ψ (ψ' t) t)
    (hd2 : ∀ t ∈ Icc (c - δ) (c + δ), HasDerivAt ψ' (ψ'' t) t)
    (hnn : ∀ t ∈ Ioo (c - δ) (c + δ), 0 ≤ ψ'' t) :
    ∀ x ∈ Icc (c - δ) (c + δ), 0 ≤ ψ x := by
  intro x hx
  rcases le_total c x with hle | hle
  · have hδ_nn : 0 ≤ δ := by linarith only [hx.1, hx.2]
    have hc_mem : c ∈ Icc (c - δ) (c + δ) := ⟨by linarith only [hδ_nn], by linarith only [hδ_nn]⟩
    have hd_ge0 : ∀ t ∈ Icc c x, 0 ≤ ψ' t := fun t ht ↦ by
      have hm := drift_ge (m := 0) ht.1
        (fun s hs ↦ (hd2 s
          ⟨hc_mem.1.trans hs.1, hs.2.trans (ht.2.trans hx.2)⟩).continuousAt.continuousWithinAt)
        fun s hs ↦ ⟨hd2 s ⟨hc_mem.1.trans hs.1.le, hs.2.le.trans (ht.2.trans hx.2)⟩,
          hnn s ⟨lt_of_le_of_lt hc_mem.1 hs.1, lt_of_lt_of_le hs.2 (ht.2.trans hx.2)⟩⟩
      simpa [hd0] using hm
    have hm := drift_ge (m := 0) hle
      (fun t ht ↦ (hd1 t ⟨hc_mem.1.trans ht.1, ht.2.trans hx.2⟩).continuousAt.continuousWithinAt)
      fun t ht ↦ ⟨hd1 t ⟨hc_mem.1.trans ht.1.le, ht.2.le.trans hx.2⟩,
        hd_ge0 t (Ioo_subset_Icc_self ht)⟩
    simpa [h0] using hm
  · have hδ_nn : 0 ≤ δ := by linarith only [hx.1, hx.2]
    have hc_mem : c ∈ Icc (c - δ) (c + δ) := ⟨by linarith only [hδ_nn], by linarith only [hδ_nn]⟩
    have hd_le0 : ∀ t ∈ Icc x c, ψ' t ≤ 0 := fun t ht ↦ by
      have hm := drift_ge (m := 0) ht.2
        (fun s hs ↦ (hd2 s
          ⟨(hx.1.trans ht.1).trans hs.1, hs.2.trans hc_mem.2⟩).continuousAt.continuousWithinAt)
        fun s hs ↦ ⟨hd2 s ⟨(hx.1.trans ht.1).trans hs.1.le, hs.2.le.trans hc_mem.2⟩,
          hnn s ⟨lt_of_le_of_lt (hx.1.trans ht.1) hs.1, lt_of_lt_of_le hs.2 hc_mem.2⟩⟩
      rw [hd0] at hm; linarith only [hm]
    have hm := drift_le (M := 0) hle
      (fun t ht ↦ (hd1 t ⟨hx.1.trans ht.1, ht.2.trans hc_mem.2⟩).continuousAt.continuousWithinAt)
      fun t ht ↦ ⟨hd1 t ⟨hx.1.trans ht.1.le, ht.2.le.trans hc_mem.2⟩,
        hd_le0 t (Ioo_subset_Icc_self ht)⟩
    rw [h0] at hm; linarith only [hm]

private lemma top_fold_quad_bounds {q : ℝ → ℝ} {δ_u u_f δ₁ δ_v : ℝ}
    (hu_f : δ_u < u_f) (hδ₁ : δ₁ ∈ Ioo 0 ((u_f - δ_u) / 2)) (hδ_v : 0 < δ_v)
    (hq_c3 : ContDiffOn ℝ 3 q (Icc δ_u (u_f + δ₁)))
    (hq'_uf : deriv q u_f = 0) (hq''_uf : iteratedDeriv 2 q u_f < 0) :
    ∃ (δ₁_eff c_q C_q : ℝ),
      0 < δ₁_eff ∧ δ₁_eff ≤ δ₁ / 2 ∧ 0 < c_q ∧ c_q ≤ C_q ∧ C_q * δ₁_eff ^ 2 ≤ δ_v / 2 ∧
      ∀ u ∈ Icc (u_f - δ₁_eff) (u_f + δ₁_eff),
        c_q * (u - u_f) ^ 2 ≤ q u_f - q u ∧ q u_f - q u ≤ C_q * (u - u_f) ^ 2 := by
  obtain ⟨hq_diff, _, hdiff_dq, hddq_cont, hiter2⟩ := q_c3_interior_derivs hq_c3
  have huf_Ioo : u_f ∈ Ioo δ_u (u_f + δ₁) := ⟨hu_f, by linarith [hδ₁.1]⟩
  have hddq_neg : deriv (deriv q) u_f < 0 := hiter2 u_f huf_Ioo ▸ hq''_uf
  set κ₂ := -deriv (deriv q) u_f
  have hκ₂_pos : 0 < κ₂ := neg_pos.mpr hddq_neg
  have hca : ContinuousAt (fun t ↦ -deriv (deriv q) t) u_f :=
    (hddq_cont.continuousAt (isOpen_Ioo.mem_nhds huf_Ioo)).neg
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp
    (Filter.Eventually.and (p := fun t ↦ κ₂ / 2 < -deriv (deriv q) t)
      (q := fun t ↦ -deriv (deriv q) t < 2 * κ₂)
      (hca (Ioi_mem_nhds (half_lt_self hκ₂_pos)))
      (hca (Iio_mem_nhds (by linarith only [hκ₂_pos]))))
  set c_q := κ₂ / 4
  set C_q := κ₂
  set δ₁_eff := min (δ₁ / 2) (min (r₁ / 2) (Real.sqrt (δ_v / (2 * C_q))))
  have hδ₁_eff_pos : 0 < δ₁_eff :=
    lt_min (half_pos hδ₁.1) (lt_min (half_pos hr₁_pos) (Real.sqrt_pos.mpr (by positivity)))
  have hsub : Icc (u_f - δ₁_eff) (u_f + δ₁_eff) ⊆ Ioo δ_u (u_f + δ₁) := fun t ht ↦ by
    have hle1 : δ₁_eff ≤ δ₁ / 2 := min_le_left _ _
    exact ⟨by linarith only [ht.1, hle1, hδ₁.1, hδ₁.2], by linarith only [ht.2, hle1, hδ₁.1]⟩
  have hd2_bds : ∀ t ∈ Icc (u_f - δ₁_eff) (u_f + δ₁_eff),
      κ₂ / 2 ≤ -deriv (deriv q) t ∧ -deriv (deriv q) t ≤ 2 * κ₂ := fun t ht ↦ by
    have hle2 : δ₁_eff ≤ r₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hm := hr₁ (y := t) (by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith only [ht.1, hle2, hr₁_pos], by linarith only [ht.2, hle2, hr₁_pos]⟩)
    exact ⟨hm.1.le, hm.2.le⟩
  have hsq_d : ∀ (k t : ℝ), HasDerivAt (fun s ↦ k * (s - u_f) ^ 2) (2 * k * (t - u_f)) t :=
    fun k t ↦ by convert (((hasDerivAt_id' t).sub_const u_f).pow 2).const_mul k using 1; ring
  have hlo := nonneg_of_deriv2_nonneg_Icc
    (ψ := fun u ↦ q u_f - q u - c_q * (u - u_f) ^ 2)
    (ψ' := fun t ↦ -deriv q t - 2 * c_q * (t - u_f))
    (ψ'' := fun t ↦ -deriv (deriv q) t - 2 * c_q) (c := u_f) (δ := δ₁_eff)
    (by simp) (by simp [hq'_uf])
    (fun t ht ↦ (((hasDerivAt_const t (q u_f)).fun_sub
      (hq_diff t (hsub ht)).hasDerivAt).fun_sub (hsq_d c_q t)).congr_deriv (by ring))
    (fun t ht ↦ (((hdiff_dq t (hsub ht)).hasDerivAt.fun_neg).fun_sub
      (((hasDerivAt_id' t).sub_const u_f).const_mul (2 * c_q))).congr_deriv (by ring))
    (fun t ht ↦ by dsimp [c_q]; linarith only [(hd2_bds t (Ioo_subset_Icc_self ht)).1])
  have hhi := nonneg_of_deriv2_nonneg_Icc
    (ψ := fun u ↦ C_q * (u - u_f) ^ 2 - (q u_f - q u))
    (ψ' := fun t ↦ 2 * C_q * (t - u_f) - -deriv q t)
    (ψ'' := fun t ↦ 2 * C_q - -deriv (deriv q) t) (c := u_f) (δ := δ₁_eff)
    (by simp) (by simp [hq'_uf])
    (fun t ht ↦ ((hsq_d C_q t).fun_sub
      ((hasDerivAt_const t (q u_f)).fun_sub
        (hq_diff t (hsub ht)).hasDerivAt)).congr_deriv (by ring))
    (fun t ht ↦ ((((hasDerivAt_id' t).sub_const u_f).const_mul (2 * C_q)).fun_sub
      ((hdiff_dq t (hsub ht)).hasDerivAt.fun_neg)).congr_deriv (by ring))
    (fun t ht ↦ by dsimp [C_q]; linarith only [(hd2_bds t (Ioo_subset_Icc_self ht)).2])
  have hCq_sq : C_q * δ₁_eff ^ 2 ≤ δ_v / 2 := by
    have hle3 : δ₁_eff ≤ Real.sqrt (δ_v / (2 * C_q)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hsq : δ₁_eff ^ 2 ≤ δ_v / (2 * C_q) :=
      (pow_le_pow_left₀ hδ₁_eff_pos.le hle3 2).trans_eq (Real.sq_sqrt (by positivity))
    exact (mul_le_mul_of_nonneg_left hsq hκ₂_pos.le).trans_eq (by field_simp [hκ₂_pos.ne'])
  exact ⟨δ₁_eff, c_q, C_q, hδ₁_eff_pos, min_le_left _ _, by positivity,
    by dsimp [c_q, C_q]; linarith only [hκ₂_pos], hCq_sq,
    fun u hu ↦ ⟨by linarith only [hlo u hu], by linarith only [hhi u hu]⟩⟩

/-! ## 2. Top Quadratic Fold Exit and Fast Jump Theorem -/

private lemma topFold_div_bound {f g : ℝ × ℝ → ℝ} {R U_ext B_top : Set (ℝ × ℝ)}
    {ε t_in C_top M_fu M_gv : ℝ} {Vtilde : ℝ × ℝ → ℝ × ℝ} {z : ℝ → ℝ × ℝ}
    (hε_pos : 0 < ε) (hε1 : ε ≤ 1) (htin_nn : 0 ≤ t_in)
    (htin_le : t_in ≤ C_top * ε ^ ((2 : ℝ) / 3))
    (hC_top_pos : 0 < C_top) (hM_fu : 0 < M_fu) (hM_gv : 0 < M_gv)
    (hR_open : IsOpen R) (hU_open : IsOpen U_ext) (hU_R : U_ext ⊆ R) (hB_U : B_top ⊆ U_ext)
    (hf_c1 : ContDiffOn ℝ 1 f R) (hg_c1 : ContDiffOn ℝ 1 g R)
    (hV_eq : ∀ p ∈ U_ext, Vtilde p = (f p / ε, g p)) (hV_c2 : ContDiff ℝ 2 Vtilde)
    (hz_cont : Continuous z) (hmem_B : ∀ s ∈ Icc 0 t_in, z s ∈ B_top)
    (hfu_bd : ∀ p ∈ B_top, |fderiv ℝ f p (1, 0)| ≤ M_fu)
    (hgv_bd : ∀ p ∈ B_top, |fderiv ℝ g p (0, 1)| ≤ M_gv) :
    ∫ s in (0 : ℝ)..t_in, planarDiv Vtilde (z s) ≤
      (C_top * (M_fu + M_gv)) * ε ^ (-(1 : ℝ) / 3) := by
  have hdiv_cont : Continuous (planarDiv Vtilde) :=
    (continuous_fst.comp ((hV_c2.continuous_fderiv (by simp)).clm_apply continuous_const)).add
      (continuous_snd.comp ((hV_c2.continuous_fderiv (by simp)).clm_apply continuous_const))
  have hmono := intervalIntegral.integral_mono_on (f := fun s ↦ planarDiv Vtilde (z s))
    (μ := volume) htin_nn
    ((hdiv_cont.comp hz_cont).intervalIntegrable (μ := volume) 0 t_in)
    (intervalIntegrable_const (c := M_fu / ε + M_gv)) fun s hs ↦ by
      have hBs := hmem_B s hs
      rw [planarDiv_slowFast_open hR_open hU_open hU_R hf_c1 hg_c1 hV_eq (hB_U hBs)]
      have h1 := div_le_div_of_nonneg_right (abs_le.mp (hfu_bd (z s) hBs)).2 hε_pos.le
      have h2 := (abs_le.mp (hgv_bd (z s) hBs)).2
      linarith only [h1, h2]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  have hpow1 : ε ^ ((2 : ℝ) / 3) / ε = ε ^ (-(1 : ℝ) / 3) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hε_pos]; norm_num
  have h1_le_13 : 1 ≤ ε ^ (-(1 : ℝ) / 3) := by
    rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hε_pos.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hε_pos _)).mpr
      (Real.rpow_le_one hε_pos.le hε1 (by norm_num))
  have hpow2 : ε ^ ((2 : ℝ) / 3) ≤ ε ^ (-(1 : ℝ) / 3) :=
    (Real.rpow_le_one hε_pos.le hε1 (by norm_num)).trans h1_le_13
  have hprod := mul_le_mul_of_nonneg_right htin_le (by positivity : 0 ≤ M_fu / ε + M_gv)
  have hsplit : C_top * ε ^ ((2 : ℝ) / 3) * (M_fu / ε + M_gv) =
      C_top * M_fu * (ε ^ ((2 : ℝ) / 3) / ε) + C_top * M_gv * ε ^ ((2 : ℝ) / 3) := by ring
  rw [hsplit, hpow1] at hprod
  have hle_gv := mul_le_mul_of_nonneg_left hpow2 (by positivity : 0 ≤ C_top * M_gv)
  have hring : (C_top * (M_fu + M_gv)) * ε ^ (-(1 : ℝ) / 3) =
      C_top * M_fu * ε ^ (-(1 : ℝ) / 3) + C_top * M_gv * ε ^ (-(1 : ℝ) / 3) := by ring
  linarith only [hmono, hprod, hle_gv, hring]

/-- **Top quadratic fold exit and fast jump to the entry line**: starting at $(u_f, v_f^*)$ with
$0 < v_f^* - q(u_f) < A \varepsilon^{2/3}$, the solution passes $(u_f, q(u_f))$ and jumps across
$[\delta_u, u_f]$ to $u = \delta_u$ in time $t_{\mathrm{in}} \le C_{\mathrm{top}}
\varepsilon^{2/3}$, arriving within $C_{\mathrm{in}} \varepsilon^{2/3}$ of $q(u_f)$ with
$O(\varepsilon^{-1/3})$ integrated divergence. -/
theorem topFold_jump_to_line {f g : ℝ × ℝ → ℝ} {q : ℝ → ℝ} {R : Set (ℝ × ℝ)}
    {δ_u u_f δ₁ δ_v A : ℝ}
    (hδ_u : 0 < δ_u) (hu_f : δ_u < u_f)
    (hδ₁ : δ₁ ∈ Ioo 0 ((u_f - δ_u) / 2)) (hδ_v : 0 < δ_v) (hA : 0 < A)
    (hR_open : IsOpen R)
    (hB_sub : Icc δ_u (u_f + δ₁) ×ˢ Icc (q u_f - δ_v) (q u_f + δ_v) ⊆ R)
    (hq_c3 : ContDiffOn ℝ 3 q (Icc δ_u (u_f + δ₁)))
    (hf_c2 : ContDiffOn ℝ 2 f R) (hg_c2 : ContDiffOn ℝ 2 g R)
    (hf_null : ∀ u ∈ Icc δ_u (u_f + δ₁), f (u, q u) = 0)
    (hf_v_neg : ∀ p ∈ Icc (u_f - δ₁) (u_f + δ₁) ×ˢ Icc (q u_f - δ_v) (q u_f + δ_v),
      fderiv ℝ f p (0, 1) < 0)
    (hg_pos : ∀ p ∈ Icc (u_f - δ₁) (u_f + δ₁) ×ˢ Icc (q u_f - δ_v) (q u_f + δ_v),
      0 < g p)
    (hq'_uf : deriv q u_f = 0) (hq''_uf : iteratedDeriv 2 q u_f < 0)
    (hf_jump_neg : ∀ u ∈ Ico δ_u u_f, f (u, q u_f) < 0) :
    ∃ (ε_top C_top C_in C_div_top : ℝ),
      0 < ε_top ∧ 0 < C_top ∧ 0 < C_in ∧ 0 < C_div_top ∧
      ∀ ε ∈ Ioo 0 ε_top,
        ∀ {Vtilde : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0} (hLip : LipschitzWith L Vtilde)
          {U_ext : Set (ℝ × ℝ)},
          IsOpen U_ext →
          Icc δ_u (u_f + δ₁) ×ˢ Icc (q u_f - δ_v) (q u_f + δ_v) ⊆ U_ext →
          U_ext ⊆ R →
          (∀ p ∈ U_ext, Vtilde p = (f p / ε, g p)) →
          ∀ {v_f_star : ℝ}, 0 < v_f_star - q u_f →
            v_f_star - q u_f < A * ε ^ ((2 : ℝ) / 3) →
            let z := globalSolution Vtilde hLip (u_f, v_f_star)
            ∃ t_in ∈ Ioc 0 (C_top * ε ^ ((2 : ℝ) / 3)),
              (z t_in).1 = δ_u ∧
              |(z t_in).2 - q u_f| ≤ C_in * ε ^ ((2 : ℝ) / 3) ∧
              (∀ s ∈ Ico 0 t_in, δ_u < (z s).1 ∧ (z s).1 ≤ u_f) ∧
              (∀ s ∈ Icc 0 t_in,
                z s ∈ Icc δ_u u_f ×ˢ Icc (q u_f - δ_v) (q u_f + δ_v) ∧
                |(z s).2 - q u_f| ≤ C_in * ε ^ ((2 : ℝ) / 3)) ∧
              (∀ u ∈ Icc δ_u u_f, ∃ s ∈ Icc 0 t_in, (z s).1 = u) ∧
              (ContDiff ℝ 2 Vtilde →
                ∫ s in (0 : ℝ)..t_in, planarDiv Vtilde (z s) ≤
                  C_div_top * ε ^ (-(1 : ℝ) / 3)) := by
  have _ := hδ_u
  let B_top : Set (ℝ × ℝ) := Icc δ_u (u_f + δ₁) ×ˢ Icc (q u_f - δ_v) (q u_f + δ_v)
  let B_fold : Set (ℝ × ℝ) := Icc (u_f - δ₁) (u_f + δ₁) ×ˢ Icc (q u_f - δ_v) (q u_f + δ_v)
  have hB_top_cpt : IsCompact B_top := isCompact_Icc.prod isCompact_Icc
  have hB_fold_cpt : IsCompact B_fold := isCompact_Icc.prod isCompact_Icc
  have hfold_sub_top : B_fold ⊆ B_top := Set.prod_mono
    (fun u hu ↦ ⟨by linarith [hu.1, hδ₁.2], hu.2⟩) Subset.rfl
  have hf_c1 : ContDiffOn ℝ 1 f R := hf_c2.of_le (by norm_num)
  have hg_c1 : ContDiffOn ℝ 1 g R := hg_c2.of_le (by norm_num)
  have hfold_ne : B_fold.Nonempty :=
    ⟨(u_f, q u_f), ⟨by linarith [hδ₁.1], by linarith [hδ₁.1]⟩,
      ⟨by linarith [hδ_v], by linarith [hδ_v]⟩⟩
  obtain ⟨m_Y, M_Y, hm_y, _, hfy_neg⟩ := compact_pos_bounds hB_fold_cpt hfold_ne
    ((fderiv_apply_contOn hR_open hf_c1 (0, 1)).mono (hfold_sub_top.trans hB_sub)).neg
    fun p hp ↦ neg_pos.mpr (hf_v_neg p hp)
  simp only [Pi.neg_apply] at hfy_neg
  obtain ⟨m_G, M_G, hm_g, hMg_ge, hgb_fold⟩ := compact_pos_bounds hB_fold_cpt hfold_ne
    (hg_c1.continuousOn.mono (hfold_sub_top.trans hB_sub)) hg_pos
  have hMg_pos : 0 < M_G := lt_of_lt_of_le hm_g hMg_ge
  obtain ⟨M_G_all, hMG_all, hg_top_bd⟩ := compact_abs_bound hB_top_cpt
    (hg_c1.continuousOn.mono hB_sub)
  obtain ⟨M_fu, hM_fu, hfu_bd⟩ := compact_abs_bound hB_top_cpt
    ((fderiv_apply_contOn hR_open hf_c1 (1, 0)).mono hB_sub)
  obtain ⟨M_gv, hM_gv, hgv_bd⟩ := compact_abs_bound hB_top_cpt
    ((fderiv_apply_contOn hR_open hg_c1 (0, 1)).mono hB_sub)
  obtain ⟨δ₁_eff, c_q, C_q, hδ₁_eff, hδ₁_eff_le, hc_q, hcq_le, hCq_sq, hq_quad⟩ :=
    top_fold_quad_bounds hu_f hδ₁ hδ_v hq_c3 hq'_uf hq''_uf
  -- Fast-jump negative bound on `Icc δ_u (u_f - δ₁_eff) ×ˢ Icc (q u_f - δ_j) (q u_f + δ_j)`
  have hj_lt : δ_u < u_f - δ₁_eff := by linarith [hδ₁_eff_le, hδ₁.2]
  obtain ⟨c_j0, _, hcj0_pos, _, hfj0⟩ := compact_pos_bounds isCompact_Icc
    (⟨δ_u, left_mem_Icc.mpr hj_lt.le⟩ : (Icc δ_u (u_f - δ₁_eff)).Nonempty)
    ((hf_c1.continuousOn.comp (f := fun u ↦ (u, q u_f))
      (continuousOn_id.prodMk continuousOn_const)
      fun u (hu : u ∈ Icc δ_u (u_f - δ₁_eff)) ↦ hB_sub
        ⟨⟨hu.1, by linarith [hu.2, hδ₁_eff, hδ₁.1]⟩,
         ⟨by linarith [hδ_v], by linarith [hδ_v]⟩⟩).neg)
    fun u hu ↦ neg_pos.mpr (hf_jump_neg u ⟨hu.1, by linarith [hu.2, hδ₁_eff]⟩)
  simp only [Pi.neg_apply, Function.comp_apply] at hfj0
  obtain ⟨η_j, hη_j_pos, huc_f⟩ := Metric.uniformContinuousOn_iff.mp
    (hB_top_cpt.uniformContinuousOn_of_continuous (hf_c1.continuousOn.mono hB_sub))
    (c_j0 / 2) (half_pos hcj0_pos)
  set δ_j := min (δ_v / 2) (η_j / 2)
  have hδ_j_pos : 0 < δ_j := lt_min (half_pos hδ_v) (half_pos hη_j_pos)
  set c_j := c_j0 / 2
  have hc_j_pos : 0 < c_j := half_pos hcj0_pos
  have hf_strip : ∀ u ∈ Icc δ_u (u_f - δ₁_eff), ∀ v ∈ Icc (q u_f - δ_j) (q u_f + δ_j),
      f (u, v) ≤ -c_j := fun u hu v hv ↦ by
    have hp_B : (u, v) ∈ B_top :=
      ⟨⟨hu.1, by linarith [hu.2, hδ₁_eff, hδ₁.1]⟩,
       ⟨by linarith [hv.1, min_le_left (δ_v / 2) (η_j / 2)],
        by linarith [hv.2, min_le_left (δ_v / 2) (η_j / 2)]⟩⟩
    have hq_B : (u, q u_f) ∈ B_top :=
      ⟨⟨hu.1, by linarith [hu.2, hδ₁_eff, hδ₁.1]⟩, ⟨by linarith [hδ_v], by linarith [hδ_v]⟩⟩
    have hdist : dist (u, v) (u, q u_f) < η_j := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq]
      exact max_lt hη_j_pos (abs_lt.mpr
        ⟨by linarith [hv.1, min_le_right (δ_v / 2) (η_j / 2), hη_j_pos],
         by linarith [hv.2, min_le_right (δ_v / 2) (η_j / 2), hη_j_pos]⟩)
    have hdiff := huc_f (u, v) hp_B (u, q u_f) hq_B hdist
    rw [Real.dist_eq] at hdiff
    have h0 := (hfj0 u hu).1
    dsimp [c_j] at hdiff ⊢; linarith only [(abs_lt.mp hdiff).2, h0]
  set C_fold := 3 * (m_Y ^ 2 * c_q * m_G) ^ (-(1 : ℝ) / 3)
  have hC_fold_pos : 0 < C_fold := mul_pos (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  set C_jump := (u_f - δ₁_eff - δ_u) / c_j
  have hC_jump_pos : 0 < C_jump := div_pos (sub_pos.mpr hj_lt) hc_j_pos
  set C_top := C_fold + C_jump
  have hC_top_pos : 0 < C_top := add_pos hC_fold_pos hC_jump_pos
  set C_in := A + M_G * C_fold + M_G_all * C_jump
  have hC_in_pos : 0 < C_in := by positivity
  set C_div_top := C_top * (M_fu + M_gv)
  have hC_div_pos : 0 < C_div_top := by positivity
  set r_23 := δ_j / (2 * C_in)
  have hr23_pos : 0 < r_23 := by positivity
  set ε_top := min 1 (r_23 ^ ((3 : ℝ) / 2))
  have hε_top_pos : 0 < ε_top := lt_min one_pos (Real.rpow_pos_of_pos hr23_pos _)
  refine ⟨ε_top, C_top, C_in, C_div_top, hε_top_pos, hC_top_pos, hC_in_pos, hC_div_pos, ?_⟩
  intro ε hε Vtilde L hLip U_ext hU_open hB_U hU_R hV_eq v_f_star hvf_pos hvf_lt z
  have hε_pos : 0 < ε := hε.1
  have hε1 : ε ≤ 1 := hε.2.le.trans (min_le_left _ _)
  have hr : ε ^ ((2 : ℝ) / 3) ≤ r_23 :=
    (Real.rpow_le_rpow hε_pos.le (hε.2.le.trans (min_le_right _ _)) (by norm_num)).trans_eq
      (by rw [← Real.rpow_mul hr23_pos.le]; norm_num)
  have hCin_δj : C_in * ε ^ ((2 : ℝ) / 3) ≤ δ_j / 2 :=
    (mul_le_mul_of_nonneg_left hr hC_in_pos.le).trans_eq
      (by dsimp [r_23]; field_simp [hC_in_pos.ne'])
  have hδj_δv : δ_j ≤ δ_v / 2 := min_le_left _ _
  have hz_cont : Continuous z := continuous_globalSolution_apply Vtilde hLip (u_f, v_f_star)
  have hz01 : (z 0).1 = u_f := by simp [z, globalSolution_zero]
  have hz02 : (z 0).2 = v_f_star := by simp [z, globalSolution_zero]
  -- Stage 1: Quadratic fold passage from `u_f` to `u_f - δ₁_eff`
  have hvf_le_δj : v_f_star - q u_f < δ_j / 2 := by
    have h1 : A * ε ^ ((2 : ℝ) / 3) ≤ C_in * ε ^ ((2 : ℝ) / 3) :=
      mul_le_mul_of_nonneg_right
        (by
          dsimp [C_in]
          linarith only [mul_pos hMg_pos hC_fold_pos, mul_pos hMG_all hC_jump_pos])
        (Real.rpow_pos_of_pos hε_pos _).le
    linarith only [hvf_lt, h1, hCin_δj]
  have h0_fold : (u_f, v_f_star) ∈ B_fold :=
    ⟨⟨by linarith only [hδ₁.1], by linarith only [hδ₁.1]⟩,
     ⟨by linarith only [hvf_pos, hδ_v], by linarith only [hvf_le_δj, hδj_δv, hδ_v]⟩⟩
  have hf_fold_above : ∀ u ∈ Icc (u_f - δ₁_eff) u_f, ∀ v ∈ Icc (q u_f) (q u_f + δ_v / 2),
      f (u, v) ≤ -m_Y * (v - q u) := fun u hu v hv ↦ by
    have hq_u := hq_quad u ⟨hu.1, by linarith only [hu.2, hδ₁_eff]⟩
    have hqu_le : q u ≤ q u_f := by
      have hnn : 0 ≤ c_q * (u - u_f) ^ 2 := by positivity
      linarith only [hq_u.1, hnn]
    have hqu_ge : q u_f - δ_v / 2 ≤ q u := by
      have hsq : (u - u_f) ^ 2 ≤ δ₁_eff ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonpos (sub_nonpos.mpr hu.2), abs_of_pos hδ₁_eff]
          linarith only [hu.1])
      have h1 := mul_le_mul_of_nonneg_left hsq (by linarith only [hc_q, hcq_le] : 0 ≤ C_q)
      linarith only [hq_u.2, h1, hCq_sq]
    have hmem_fold : ∀ w ∈ Icc (q u) v, (u, w) ∈ B_fold := fun w hw ↦
      ⟨⟨by linarith only [hu.1, hδ₁_eff_le, hδ₁.1], by linarith only [hu.2, hδ₁.1]⟩,
       ⟨by linarith only [hw.1, hqu_ge, hδ_v], by linarith only [hw.2, hv.2, hδ_v]⟩⟩
    have hd_v : ∀ w ∈ Icc (q u) v,
        HasDerivAt (fun t ↦ f (u, t)) (fderiv ℝ f (u, w) (0, 1)) w := fun w hw ↦ by
      have hp_R : (u, w) ∈ R := hB_sub (hfold_sub_top (hmem_fold w hw))
      simpa [Function.comp_def] using
        ((hf_c1.contDiffAt (hR_open.mem_nhds hp_R)).differentiableAt
          (by simp)).hasFDerivAt.comp_hasDerivAt w
            ((hasDerivAt_const w u).prodMk (hasDerivAt_id' w))
    have hhi := drift_le (M := -m_Y) (hqu_le.trans hv.1)
      (fun w hw ↦ (hd_v w hw).continuousAt.continuousWithinAt) fun w hw ↦
        ⟨hd_v w (Ioo_subset_Icc_self hw),
         by linarith only [(hfy_neg (u, w) (hmem_fold w (Ioo_subset_Icc_self hw))).1]⟩
    rw [hf_null u ⟨by linarith only [hu.1, hj_lt], by linarith only [hu.2, hδ₁.1]⟩, zero_add] at hhi
    exact hhi
  have hdx0 : HasDerivAt (fun s ↦ (z s).1) (f (u_f, v_f_star) / ε) 0 := by
    simpa [z, globalSolution_zero] using
      (sol_derivs_open hLip hV_eq (s := 0)
        (by simpa [globalSolution_zero] using hB_U (hfold_sub_top h0_fold))).1
  have hf0_neg : f (u_f, v_f_star) / ε < 0 := by
    have h1 := hf_fold_above u_f ⟨by linarith only [hδ₁_eff], le_rfl⟩ v_f_star
      ⟨by linarith only [hvf_pos], by linarith only [hvf_le_δj, hδj_δv, hδ_v]⟩
    exact div_neg_of_neg_of_pos (by nlinarith only [hm_y, hvf_pos, h1]) hε_pos
  let U₁ : Set (ℝ × ℝ) := Ioo (u_f - δ₁_eff) u_f ×ˢ Ioo (q u_f) (q u_f + δ_v / 2)
  have hz0_u_gt : u_f - δ₁_eff < (z 0).1 := by rw [hz01]; linarith only [hδ₁_eff]
  have hz0_v_mem : (z 0).2 ∈ Ioo (q u_f) (q u_f + δ_v / 2) :=
    ⟨by rw [hz02]; linarith only [hvf_pos],
     by rw [hz02]; linarith only [hvf_le_δj, hδj_δv, hδ_v]⟩
  obtain ⟨t₁, ht₁_Ioc, hin₁, hexit₁⟩ := first_exit_from_open (U := U₁)
    (show 0 < C_fold * ε ^ ((2 : ℝ) / 3) + 1 by positivity)
    (isOpen_Ioo.prod isOpen_Ioo) hz_cont (by
      filter_upwards [nhdsWithin_le_nhds (hz_cont.fst.continuousAt (Ioi_mem_nhds hz0_u_gt)),
        eventually_lt_right_of_hasDerivAt_neg hdx0 hz01 hf0_neg,
        nhdsWithin_le_nhds (hz_cont.snd.continuousAt (isOpen_Ioo.mem_nhds hz0_v_mem))]
        with s h1 h2 h3 using ⟨⟨h1, h2⟩, h3⟩)
  have hmem₁ : ∀ s ∈ Icc 0 t₁,
      z s ∈ Icc (u_f - δ₁_eff) u_f ×ˢ Icc (q u_f) (q u_f + δ_v / 2) := fun s hs ↦ by
    rcases hs.1.eq_or_lt with rfl | hgt
    · exact ⟨⟨hz0_u_gt.le, hz01.le⟩, Ioo_subset_Icc_self hz0_v_mem⟩
    · rcases hs.2.eq_or_lt with heq | hlt
      · rw [heq]
        refine (isClosed_Icc.prod isClosed_Icc).mem_of_tendsto
          (hz_cont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t₁))) ?_
        filter_upwards [Ioo_mem_nhdsLT ht₁_Ioc.1] with r hr
        exact ⟨Ioo_subset_Icc_self (hin₁ r hr).1, Ioo_subset_Icc_self (hin₁ r hr).2⟩
      · exact ⟨Ioo_subset_Icc_self (hin₁ s ⟨hgt, hlt⟩).1,
          Ioo_subset_Icc_self (hin₁ s ⟨hgt, hlt⟩).2⟩
  have hfold₁ : ∀ s ∈ Icc 0 t₁, z s ∈ B_fold := fun s hs ↦
    ⟨⟨by linarith only [(hmem₁ s hs).1.1, hδ₁_eff_le, hδ₁.1],
      by linarith only [(hmem₁ s hs).1.2, hδ₁.1]⟩,
     ⟨by linarith only [(hmem₁ s hs).2.1, hδ_v],
      by linarith only [(hmem₁ s hs).2.2, hδ_v]⟩⟩
  have hdx₁ : ∀ s ∈ Icc 0 t₁, HasDerivAt (fun r ↦ (z r).1) (f (z s) / ε) s :=
    fun s hs ↦ (sol_derivs_open hLip hV_eq (hB_U (hfold_sub_top (hfold₁ s hs)))).1
  have hdy₁ : ∀ s ∈ Icc 0 t₁, HasDerivAt (fun r ↦ (z r).2) (g (z s)) s :=
    fun s hs ↦ (sol_derivs_open hLip hV_eq (hB_U (hfold_sub_top (hfold₁ s hs)))).2
  have hv₁_bds : ∀ s ∈ Icc 0 t₁,
      v_f_star + m_G * s ≤ (z s).2 ∧ (z s).2 ≤ v_f_star + M_G * s := fun s hs ↦
    ⟨by have h1 := drift_ge (m := m_G) hs.1 hz_cont.snd.continuousOn fun r hr ↦
          ⟨hdy₁ r ⟨hr.1.le, hr.2.le.trans hs.2⟩,
           (hgb_fold (z r) (hfold₁ r ⟨hr.1.le, hr.2.le.trans hs.2⟩)).1⟩
        simpa [hz02] using h1,
     by have h2 := drift_le (M := M_G) hs.1 hz_cont.snd.continuousOn fun r hr ↦
          ⟨hdy₁ r ⟨hr.1.le, hr.2.le.trans hs.2⟩,
           (hgb_fold (z r) (hfold₁ r ⟨hr.1.le, hr.2.le.trans hs.2⟩)).2⟩
        simpa [hz02] using h2⟩
  have ht₁_le : t₁ ≤ C_fold * ε ^ ((2 : ℝ) / 3) := by
    let u_til : ℝ → ℝ := fun s ↦ u_f - (z s).1
    have hricc := fold_exit_time_upper (T := t₁) (α := m_Y * c_q / ε) (β := m_Y * m_G / ε)
      (u := u_til) (u' := fun s ↦ -f (z s) / ε) (by positivity) (by positivity)
      (continuous_const.sub hz_cont.fst).continuousOn
      (fun s hs ↦ (((hasDerivAt_const s u_f).sub
        (hdx₁ s (Ioo_subset_Icc_self hs))).congr_deriv (by ring)))
      (by simp [u_til, hz01])
      fun s hs ↦ by
        have hsI := Ioo_subset_Icc_self hs
        have hmem_s := hmem₁ s hsI
        have hfl := hf_fold_above (z s).1 hmem_s.1 (z s).2 hmem_s.2
        have hquad := (hq_quad (z s).1 ⟨hmem_s.1.1, by linarith only [hmem_s.1.2, hδ₁_eff]⟩).1
        have hv_lo := (hv₁_bds s hsI).1
        have hw_ge : c_q * u_til s ^ 2 + m_G * s ≤ (z s).2 - q (z s).1 := by
          have hsq : ((z s).1 - u_f) ^ 2 = u_til s ^ 2 := by dsimp [u_til]; ring
          rw [hsq] at hquad
          linarith only [hquad, hv_lo, hvf_pos]
        have hnf : m_Y * (c_q * u_til s ^ 2 + m_G * s) ≤ -f (z s) := by
          nlinarith only [hm_y, hw_ge, hfl]
        have hdiv := div_le_div_of_nonneg_right hnf hε_pos.le
        linarith only [hdiv, show m_Y * (c_q * u_til s ^ 2 + m_G * s) / ε =
          m_Y * c_q / ε * u_til s ^ 2 + m_Y * m_G / ε * s by ring]
    have hprod_eq : (m_Y * c_q / ε * (m_Y * m_G / ε)) ^ (-(1 : ℝ) / 3) =
        (m_Y ^ 2 * c_q * m_G) ^ (-(1 : ℝ) / 3) * ε ^ ((2 : ℝ) / 3) := by
      rw [show m_Y * c_q / ε * (m_Y * m_G / ε) = (m_Y ^ 2 * c_q * m_G) * (ε ^ (-(2 : ℝ))) by
          rw [show -(2 : ℝ) = -((2 : ℝ)) by ring, Real.rpow_neg hε_pos.le,
            show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
          field_simp [hε_pos.ne'],
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hε_pos.le _),
        ← Real.rpow_mul hε_pos.le]
      norm_num
    rw [hprod_eq] at hricc
    dsimp [C_fold]; linarith only [hricc]
  have hv₁_t₁_bd : (z t₁).2 - q u_f ≤ (A + M_G * C_fold) * ε ^ ((2 : ℝ) / 3) := by
    have h1 := (hv₁_bds t₁ ⟨ht₁_Ioc.1.le, le_rfl⟩).2
    have h2 := mul_le_mul_of_nonneg_left ht₁_le hMg_pos.le
    linarith only [h1, h2, hvf_lt,
      show M_G * (C_fold * ε ^ ((2 : ℝ) / 3)) = M_G * C_fold * ε ^ ((2 : ℝ) / 3) by ring,
      show (A + M_G * C_fold) * ε ^ ((2 : ℝ) / 3) =
        A * ε ^ ((2 : ℝ) / 3) + M_G * C_fold * ε ^ ((2 : ℝ) / 3) by ring]
  have hv₁_t₁_lt_δj : (z t₁).2 - q u_f ≤ δ_j / 2 := by
    have h1 : (A + M_G * C_fold) * ε ^ ((2 : ℝ) / 3) ≤ C_in * ε ^ ((2 : ℝ) / 3) :=
      mul_le_mul_of_nonneg_right
        (by
          dsimp [C_in]
          linarith only [mul_pos hMg_pos hC_fold_pos, mul_pos hMG_all hC_jump_pos])
        (Real.rpow_pos_of_pos hε_pos _).le
    linarith only [hv₁_t₁_bd, h1, hCin_δj]
  have hu₁_eq : (z t₁).1 = u_f - δ₁_eff := by
    have hex := hexit₁ (by linarith only [ht₁_le])
    have hu_lt : (z t₁).1 < u_f := by
      have hanti := strictAntiOn_of_deriv_neg (convex_Icc 0 t₁) hz_cont.fst.continuousOn
        fun s hs ↦ by
          rw [interior_Icc] at hs
          rw [(hdx₁ s (Ioo_subset_Icc_self hs)).deriv]
          have hm := hin₁ s hs
          have hfl := hf_fold_above (z s).1 (Ioo_subset_Icc_self hm.1) (z s).2
            (Ioo_subset_Icc_self hm.2)
          have hq_le : q (z s).1 ≤ q u_f := by
            have hq_u := (hq_quad (z s).1 ⟨hm.1.1.le, by linarith only [hm.1.2, hδ₁_eff]⟩).1
            have hnn : 0 ≤ c_q * ((z s).1 - u_f) ^ 2 := by positivity
            linarith only [hq_u, hnn]
          exact div_neg_of_neg_of_pos (by nlinarith only [hm_y, hm.2.1, hq_le, hfl]) hε_pos
      simpa [hz01] using hanti ⟨le_rfl, ht₁_Ioc.1.le⟩ ⟨ht₁_Ioc.1.le, le_rfl⟩ ht₁_Ioc.1
    have hv_gt : q u_f < (z t₁).2 := by
      have hp := mul_pos hm_g ht₁_Ioc.1
      linarith only [(hv₁_bds t₁ ⟨ht₁_Ioc.1.le, le_rfl⟩).1, hvf_pos, hp]
    have hv_lt : (z t₁).2 < q u_f + δ_v / 2 := by linarith only [hv₁_t₁_lt_δj, hδj_δv, hδ_j_pos]
    refine le_antisymm ?_ (hmem₁ t₁ ⟨ht₁_Ioc.1.le, le_rfl⟩).1.1
    by_contra! hgt
    exact hex ⟨⟨hgt, hu_lt⟩, ⟨hv_gt, hv_lt⟩⟩
  -- Stage 2: Fast horizontal jump from `z t₁` across `[δ_u, u_f - δ₁_eff]`
  let z₂ := globalSolution Vtilde hLip (z t₁)
  have hz₂_shift : ∀ r, z₂ r = z (t₁ + r) :=
    fun r ↦ (globalSolution_add Vtilde hLip (u_f, v_f_star) t₁ r).symm
  have hz₂_cont : Continuous z₂ := continuous_globalSolution_apply Vtilde hLip (z t₁)
  have ht₁_B : z t₁ ∈ B_top := hfold_sub_top (hfold₁ t₁ ⟨ht₁_Ioc.1.le, le_rfl⟩)
  have hdx₂_0 : HasDerivAt (fun r ↦ (z₂ r).1) (f (z t₁) / ε) 0 := by
    simpa [z₂, globalSolution_zero] using
      (sol_derivs_open hLip hV_eq (s := 0) (by simpa [globalSolution_zero] using hB_U ht₁_B)).1
  have hf₂_0_neg : f (z t₁) / ε < 0 := by
    have hv_gt : 0 < (z t₁).2 - q u_f := by
      have hp := mul_pos hm_g ht₁_Ioc.1
      linarith only [(hv₁_bds t₁ ⟨ht₁_Ioc.1.le, le_rfl⟩).1, hvf_pos, hp]
    have h1 := hf_strip (z t₁).1 ⟨hu₁_eq ▸ hj_lt.le, hu₁_eq.le⟩ (z t₁).2
      ⟨by linarith only [hv_gt, hδ_j_pos], by linarith only [hv₁_t₁_lt_δj, hδ_j_pos]⟩
    exact div_neg_of_neg_of_pos (by linarith only [h1, hc_j_pos]) hε_pos
  let U₂ : Set (ℝ × ℝ) := Ioo δ_u (u_f - δ₁_eff) ×ˢ Ioo (q u_f - δ_j) (q u_f + δ_j)
  have hv_t1_pos : 0 < (z t₁).2 - q u_f := by
    have hp := mul_pos hm_g ht₁_Ioc.1
    linarith only [(hv₁_bds t₁ ⟨ht₁_Ioc.1.le, le_rfl⟩).1, hvf_pos, hp]
  have hz2_0_u_gt : δ_u < (z₂ 0).1 := by simp only [z₂, globalSolution_zero, hu₁_eq]; exact hj_lt
  have hz2_0_v_mem : (z₂ 0).2 ∈ Ioo (q u_f - δ_j) (q u_f + δ_j) := by
    simp only [z₂, globalSolution_zero]
    exact ⟨by linarith only [hv_t1_pos, hδ_j_pos], by linarith only [hv₁_t₁_lt_δj, hδ_j_pos]⟩
  obtain ⟨t₂, ht₂_Ioc, hin₂, hexit₂⟩ := first_exit_from_open (U := U₂)
    (show 0 < C_jump * ε + 1 by positivity) (isOpen_Ioo.prod isOpen_Ioo) hz₂_cont (by
      filter_upwards [nhdsWithin_le_nhds (hz₂_cont.fst.continuousAt (Ioi_mem_nhds hz2_0_u_gt)),
        eventually_lt_right_of_hasDerivAt_neg hdx₂_0
          (by simp only [z₂, globalSolution_zero, hu₁_eq]; rfl) hf₂_0_neg,
        nhdsWithin_le_nhds (hz₂_cont.snd.continuousAt (isOpen_Ioo.mem_nhds hz2_0_v_mem))]
        with r h1 h2 h3 using ⟨⟨h1, h2⟩, h3⟩)
  have hmem₂ : ∀ r ∈ Icc 0 t₂,
      z₂ r ∈ Icc δ_u (u_f - δ₁_eff) ×ˢ Icc (q u_f - δ_j) (q u_f + δ_j) := fun r hr ↦ by
    rcases hr.1.eq_or_lt with rfl | hgt
    · simp only [z₂, globalSolution_zero]
      exact ⟨⟨hu₁_eq ▸ hj_lt.le, hu₁_eq.le⟩,
        ⟨by linarith only [hv_t1_pos, hδ_j_pos],
         by linarith only [hv₁_t₁_lt_δj, hδ_j_pos]⟩⟩
    · rcases hr.2.eq_or_lt with heq | hlt
      · rw [heq]
        refine (isClosed_Icc.prod isClosed_Icc).mem_of_tendsto
          (hz₂_cont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t₂))) ?_
        filter_upwards [Ioo_mem_nhdsLT ht₂_Ioc.1] with s hs
        exact ⟨Ioo_subset_Icc_self (hin₂ s hs).1, Ioo_subset_Icc_self (hin₂ s hs).2⟩
      · exact ⟨Ioo_subset_Icc_self (hin₂ r ⟨hgt, hlt⟩).1,
          Ioo_subset_Icc_self (hin₂ r ⟨hgt, hlt⟩).2⟩
  have hB₂ : ∀ r ∈ Icc 0 t₂, z₂ r ∈ B_top := fun r hr ↦
    ⟨⟨(hmem₂ r hr).1.1, by linarith only [(hmem₂ r hr).1.2, hδ₁_eff, hδ₁.1]⟩,
     ⟨by linarith only [(hmem₂ r hr).2.1, hδj_δv, hδ_v],
      by linarith only [(hmem₂ r hr).2.2, hδj_δv, hδ_v]⟩⟩
  have hdx₂ : ∀ r ∈ Icc 0 t₂, HasDerivAt (fun s ↦ (z₂ s).1) (f (z₂ r) / ε) r :=
    fun r hr ↦ (sol_derivs_open hLip hV_eq (hB_U (hB₂ r hr))).1
  have hdy₂ : ∀ r ∈ Icc 0 t₂, HasDerivAt (fun s ↦ (z₂ s).2) (g (z₂ r)) r :=
    fun r hr ↦ (sol_derivs_open hLip hV_eq (hB_U (hB₂ r hr))).2
  have ht₂_le : t₂ ≤ C_jump * ε := by
    have hdrop := drift_le (M := -(c_j / ε)) ht₂_Ioc.1.le hz₂_cont.fst.continuousOn fun r hr ↦ by
      have hrI := Ioo_subset_Icc_self hr
      have hfl := hf_strip (z₂ r).1 (hmem₂ r hrI).1 (z₂ r).2 (hmem₂ r hrI).2
      exact ⟨hdx₂ r hrI, by
        have := div_le_div_of_nonneg_right hfl hε_pos.le
        rwa [neg_div] at this⟩
    have hz20 : (z₂ 0).1 = u_f - δ₁_eff := by simp [z₂, globalSolution_zero, hu₁_eq]
    have hz2_ge : δ_u ≤ (z₂ t₂).1 := (hmem₂ t₂ ⟨ht₂_Ioc.1.le, le_rfl⟩).1.1
    rw [hz20, sub_zero] at hdrop
    have h1 : (c_j / ε) * t₂ ≤ u_f - δ₁_eff - δ_u := by linarith only [hdrop, hz2_ge]
    have h2 := (le_div_iff₀' (div_pos hc_j_pos hε_pos)).mpr h1
    exact h2.trans_eq (by dsimp [C_jump]; field_simp [hc_j_pos.ne', hε_pos.ne'])
  have hv₂_drift : ∀ r ∈ Icc 0 t₂, |(z₂ r).2 - (z t₁).2| ≤ M_G_all * C_jump * ε ^ ((2 : ℝ) / 3) :=
    fun r hr ↦ by
      have hhi := drift_le (M := M_G_all) hr.1 hz₂_cont.snd.continuousOn fun s hs ↦
        ⟨hdy₂ s ⟨hs.1.le, hs.2.le.trans hr.2⟩,
         (abs_le.mp (hg_top_bd (z₂ s) (hB₂ s ⟨hs.1.le, hs.2.le.trans hr.2⟩))).2⟩
      have hlo := drift_ge (m := -M_G_all) hr.1 hz₂_cont.snd.continuousOn fun s hs ↦
        ⟨hdy₂ s ⟨hs.1.le, hs.2.le.trans hr.2⟩,
         (abs_le.mp (hg_top_bd (z₂ s) (hB₂ s ⟨hs.1.le, hs.2.le.trans hr.2⟩))).1⟩
      simp only [z₂, globalSolution_zero, sub_zero] at hhi hlo
      have hε_23 : ε ≤ ε ^ ((2 : ℝ) / 3) := by
        conv_lhs => rw [← Real.rpow_one ε]
        exact Real.rpow_le_rpow_of_exponent_ge hε_pos hε1 (by norm_num)
      have hr_bd : M_G_all * r ≤ M_G_all * C_jump * ε ^ ((2 : ℝ) / 3) := by
        calc M_G_all * r ≤ M_G_all * (C_jump * ε) :=
              mul_le_mul_of_nonneg_left (hr.2.trans ht₂_le) hMG_all.le
          _ ≤ M_G_all * (C_jump * ε ^ ((2 : ℝ) / 3)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hε_23 hC_jump_pos.le) hMG_all.le
          _ = M_G_all * C_jump * ε ^ ((2 : ℝ) / 3) := by ring
      exact abs_le.mpr ⟨by linarith only [hlo, hr_bd], by linarith only [hhi, hr_bd]⟩
  have hv₂_bd : ∀ r ∈ Icc 0 t₂, |(z₂ r).2 - q u_f| ≤ C_in * ε ^ ((2 : ℝ) / 3) := fun r hr ↦ by
    have htri : |(z₂ r).2 - q u_f| ≤ |(z₂ r).2 - (z t₁).2| + |(z t₁).2 - q u_f| := by
      simpa [sub_add_sub_cancel] using abs_add_le ((z₂ r).2 - (z t₁).2) ((z t₁).2 - q u_f)
    rw [abs_of_pos hv_t1_pos] at htri
    have hd := hv₂_drift r hr
    dsimp [C_in]
    linarith only [htri, hd, hv₁_t₁_bd,
      show (A + M_G * C_fold + M_G_all * C_jump) * ε ^ ((2 : ℝ) / 3) =
        (A + M_G * C_fold) * ε ^ ((2 : ℝ) / 3) + M_G_all * C_jump * ε ^ ((2 : ℝ) / 3) by ring]
  have hu₂_eq : (z₂ t₂).1 = δ_u := by
    have hex := hexit₂ (by linarith only [ht₂_le])
    have hu_lt : (z₂ t₂).1 < u_f - δ₁_eff := by
      have hanti := strictAntiOn_of_deriv_neg (convex_Icc 0 t₂) hz₂_cont.fst.continuousOn
        fun r hr ↦ by
          rw [interior_Icc] at hr
          rw [(hdx₂ r (Ioo_subset_Icc_self hr)).deriv]
          have hfl := hf_strip (z₂ r).1 (hmem₂ r (Ioo_subset_Icc_self hr)).1 (z₂ r).2
            (hmem₂ r (Ioo_subset_Icc_self hr)).2
          exact div_neg_of_neg_of_pos (by linarith only [hfl, hc_j_pos]) hε_pos
      simpa [z₂, globalSolution_zero, hu₁_eq] using
        hanti ⟨le_rfl, ht₂_Ioc.1.le⟩ ⟨ht₂_Ioc.1.le, le_rfl⟩ ht₂_Ioc.1
    have hv_abs : |(z₂ t₂).2 - q u_f| < δ_j := by
      have hbd2 := hv₂_bd t₂ ⟨ht₂_Ioc.1.le, le_rfl⟩
      linarith only [hbd2, hCin_δj, hδ_j_pos]
    refine le_antisymm ?_ (hmem₂ t₂ ⟨ht₂_Ioc.1.le, le_rfl⟩).1.1
    by_contra! hgt
    exact hex ⟨⟨hgt, hu_lt⟩,
      ⟨by linarith only [(abs_lt.mp hv_abs).1], by linarith only [(abs_lt.mp hv_abs).2]⟩⟩
  -- Assemble total trajectory on `[0, t_in]` (`t_in = t₁ + t₂`)
  set t_in := t₁ + t₂
  have htin_pos : 0 < t_in := add_pos ht₁_Ioc.1 ht₂_Ioc.1
  have htin_le : t_in ≤ C_top * ε ^ ((2 : ℝ) / 3) := by
    have hε_23 : ε ≤ ε ^ ((2 : ℝ) / 3) := by
      conv_lhs => rw [← Real.rpow_one ε]
      exact Real.rpow_le_rpow_of_exponent_ge hε_pos hε1 (by norm_num)
    have h2 : t₂ ≤ C_jump * ε ^ ((2 : ℝ) / 3) :=
      ht₂_le.trans (mul_le_mul_of_nonneg_left hε_23 hC_jump_pos.le)
    dsimp [t_in, C_top]; linarith only [ht₁_le, h2,
      show (C_fold + C_jump) * ε ^ ((2 : ℝ) / 3) =
        C_fold * ε ^ ((2 : ℝ) / 3) + C_jump * ε ^ ((2 : ℝ) / 3) by ring]
  have hzin_1 : (z t_in).1 = δ_u := by dsimp [t_in]; rw [← hz₂_shift t₂]; exact hu₂_eq
  have hzin_2 : |(z t_in).2 - q u_f| ≤ C_in * ε ^ ((2 : ℝ) / 3) := by
    dsimp [t_in]; rw [← hz₂_shift t₂]; exact hv₂_bd t₂ ⟨ht₂_Ioc.1.le, le_rfl⟩
  have hIco_u : ∀ s ∈ Ico 0 t_in, δ_u < (z s).1 ∧ (z s).1 ≤ u_f := fun s hs ↦ by
    rcases le_or_gt s t₁ with hle | hgt
    · exact ⟨lt_of_lt_of_le hj_lt (hmem₁ s ⟨hs.1, hle⟩).1.1, (hmem₁ s ⟨hs.1, hle⟩).1.2⟩
    · set r := s - t₁
      have hr_Ioo : r ∈ Ioo 0 t₂ :=
        ⟨sub_pos.mpr hgt, by dsimp [r, t_in] at hs ⊢; linarith only [hs.2]⟩
      have hm := hin₂ r hr_Ioo
      rw [hz₂_shift r, show t₁ + r = s by dsimp [r]; ring] at hm
      exact ⟨hm.1.1, by linarith only [hm.1.2, hδ₁_eff]⟩
  have hIcc_all : ∀ s ∈ Icc 0 t_in,
      z s ∈ Icc δ_u u_f ×ˢ Icc (q u_f - δ_v) (q u_f + δ_v) ∧
      |(z s).2 - q u_f| ≤ C_in * ε ^ ((2 : ℝ) / 3) := fun s hs ↦ by
    rcases le_or_gt s t₁ with hle | hgt
    · have hm := hmem₁ s ⟨hs.1, hle⟩
      have hvb := hv₁_bds s ⟨hs.1, hle⟩
      have hv_pos : 0 < (z s).2 - q u_f := by
        have hnn := mul_nonneg hm_g.le hs.1
        linarith only [hvb.1, hvf_pos, hnn]
      have hv_hi : (z s).2 - q u_f ≤ C_in * ε ^ ((2 : ℝ) / 3) := by
        have h1 := mul_le_mul_of_nonneg_left (hle.trans ht₁_le) hMg_pos.le
        have h2 : (A + M_G * C_fold) * ε ^ ((2 : ℝ) / 3) ≤ C_in * ε ^ ((2 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right
            (by
              dsimp [C_in]
              linarith only [mul_pos hMg_pos hC_fold_pos, mul_pos hMG_all hC_jump_pos])
            (Real.rpow_pos_of_pos hε_pos _).le
        linarith only [hvb.2, hvf_lt, h1, h2,
          show M_G * (C_fold * ε ^ ((2 : ℝ) / 3)) = M_G * C_fold * ε ^ ((2 : ℝ) / 3) by ring,
          show (A + M_G * C_fold) * ε ^ ((2 : ℝ) / 3) =
            A * ε ^ ((2 : ℝ) / 3) + M_G * C_fold * ε ^ ((2 : ℝ) / 3) by ring]
      exact ⟨⟨⟨hj_lt.le.trans hm.1.1, hm.1.2⟩,
        ⟨by linarith only [hm.2.1, hδ_v], by linarith only [hm.2.2, hδ_v]⟩⟩,
        by rw [abs_of_pos hv_pos]; exact hv_hi⟩
    · set r := s - t₁
      have hr0 : r ∈ Icc 0 t₂ :=
        ⟨(sub_pos.mpr hgt).le, by dsimp [r, t_in] at hs ⊢; linarith only [hs.2]⟩
      have hm := hmem₂ r hr0
      have hvb := hv₂_bd r hr0
      rw [hz₂_shift r, show t₁ + r = s by dsimp [r]; ring] at hm hvb
      exact ⟨⟨⟨hm.1.1, by linarith only [hm.1.2, hδ₁_eff]⟩,
        ⟨by linarith only [hm.2.1, hδj_δv, hδ_v],
         by linarith only [hm.2.2, hδj_δv, hδ_v]⟩⟩, hvb⟩
  have hcov_u : ∀ u ∈ Icc δ_u u_f, ∃ s ∈ Icc 0 t_in, (z s).1 = u := fun u hu ↦ by
    obtain ⟨s, hs, hus⟩ := intermediate_value_Icc' htin_pos.le hz_cont.fst.continuousOn
      ⟨hzin_1 ▸ hu.1, hz01 ▸ hu.2⟩
    exact ⟨s, hs, hus⟩
  exact ⟨t_in, ⟨htin_pos, htin_le⟩, hzin_1, hzin_2, hIco_u, hIcc_all, hcov_u, fun hV_c2 ↦
    topFold_div_bound hε_pos hε1 htin_pos.le htin_le hC_top_pos hM_fu hM_gv hR_open hU_open
      hU_R hB_U hf_c1 hg_c1 hV_eq hV_c2 hz_cont
      (fun s hs ↦ ⟨⟨(hIcc_all s hs).1.1.1,
        by linarith only [(hIcc_all s hs).1.1.2, hδ₁.1]⟩, (hIcc_all s hs).1.2⟩)
      hfu_bd hgv_bd⟩

end PaperLib.Dynamics
