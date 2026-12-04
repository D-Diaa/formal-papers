/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.RelaxationOscillation.ChannelFlow

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.Compact

/-!
# Half-Cycle Fold Exit, Fast Jump, Landing, and Turnaround for Relaxation Oscillators

Half-cycle trajectory tracking past the lower and upper folds of domain-localized planar slow-fast
relaxation oscillators `ODE.IsRelaxationOscillatorOn`, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
- bottom half-cycle fold exit, fast horizontal jump, landing overshoot, and turnaround into the
  right-branch trapping channel (`PaperLib.ODE.halfCycle_fold_jump_turnaround`),
- reflected top half-cycle fold exit, jump, landing, and turnaround into the left-branch trapping
  channel (`PaperLib.ODE.halfCycle_top_fold_jump_turnaround`).
-/

public section

open Filter Metric Set Topology
open scoped NNReal

open ODE

namespace PaperLib.ODE

/-! ## 1. Local Exit-Time, Drift, Reflection, and Scaling Helpers -/

section LocalHelpers

private lemma infEDist_neg_preimage_neg {K : Set (ℝ × ℝ)} (p : ℝ × ℝ) :
    Metric.infEDist (-p) (Neg.neg ⁻¹' K) = Metric.infEDist p K := by
  simp only [Metric.infEDist]
  exact le_antisymm
    (le_iInf fun (q : ℝ × ℝ) ↦ le_iInf fun (hq : q ∈ K) ↦
      iInf_le_of_le (-q) (iInf_le_of_le (by simpa using hq) (by rw [edist_neg_neg])))
    (le_iInf fun (q : ℝ × ℝ) ↦ le_iInf fun (hq : -q ∈ K) ↦
      iInf_le_of_le (-q) (iInf_le_of_le hq (by rw [← edist_neg_neg, neg_neg])))

private lemma cthickening_preimage_neg' {K : Set (ℝ × ℝ)} (r : ℝ) :
    Metric.cthickening r (Neg.neg ⁻¹' K) = Neg.neg ⁻¹' Metric.cthickening r K := by
  ext p; simp only [Metric.mem_cthickening_iff, mem_preimage]
  rw [← infEDist_neg_preimage_neg (-p), neg_neg]

private lemma infDist_neg_preimage_neg {K : Set (ℝ × ℝ)} (p : ℝ × ℝ) :
    Metric.infDist (-p) (Neg.neg ⁻¹' K) = Metric.infDist p K := by
  simp only [Metric.infDist, infEDist_neg_preimage_neg]

private abbrev IsSolField (ε δW : ℝ) (f g : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (xA xm xM xC : ℝ)
    (V : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∀ p ∈ Metric.cthickening (3 * δW) (singularCycleClosure φ xA xm xM xC),
    V p = slowFastField ε f g p

private lemma lipschitzWith_reflect {V : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0} (hLip : LipschitzWith L V) :
    LipschitzWith L (fun q ↦ -V (-q)) := by
  have hneg : LipschitzWith 1 (Neg.neg : ℝ × ℝ → ℝ × ℝ) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by simp [dist_neg_neg]
  simpa [Function.comp_def] using (hneg.comp hLip).comp hneg

private lemma reflect_field_eq {ε δW : ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {xA xm xM xC : ℝ}
    {Vtilde : ℝ × ℝ → ℝ × ℝ} (hV : IsSolField ε δW f g φ xA xm xM xC Vtilde) :
    IsSolField ε δW (fun x y ↦ -f (-x) (-y)) (fun x y ↦ -g (-x) (-y)) (fun x ↦ -φ (-x))
      (-xC) (-xM) (-xm) (-xA) (fun q ↦ -Vtilde (-q)) := fun p hp ↦ by
  rw [singularCycleClosure_reflect, cthickening_preimage_neg'] at hp
  have h1 := slowFastField_reflect ε f g (-p); rw [neg_neg] at h1; rw [h1, ← hV (-p) hp]

private lemma sol_derivs_on {ε δW : ℝ} {f g : ℝ → ℝ → ℝ} {K : Set (ℝ × ℝ)}
    {Vtilde : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0} (hLip : LipschitzWith L Vtilde) (hδW : 0 < δW)
    (hV_eq : ∀ p ∈ Metric.cthickening (3 * δW) K, Vtilde p = slowFastField ε f g p)
    {p0 : ℝ × ℝ} {t : ℝ} (hK2 : globalSolution Vtilde hLip p0 t ∈ Metric.cthickening (2 * δW) K) :
    HasDerivAt (fun s ↦ (globalSolution Vtilde hLip p0 s).1)
      (f (globalSolution Vtilde hLip p0 t).1 (globalSolution Vtilde hLip p0 t).2 / ε) t ∧
    HasDerivAt (fun s ↦ (globalSolution Vtilde hLip p0 s).2)
      (g (globalSolution Vtilde hLip p0 t).1 (globalSolution Vtilde hLip p0 t).2) t := by
  have hV := hV_eq _ (Metric.cthickening_mono (by linarith) K hK2)
  have hd := hasDerivAt_globalSolution Vtilde hLip p0 t
  exact ⟨by simpa [Function.comp_def, hV, slowFastField_apply] using
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd,
    by simpa [Function.comp_def, hV, slowFastField_apply] using
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd⟩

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
  · set tStar := sInf Bad; have hmem : tStar ∈ Bad := hcl.csInf_mem hne hbdd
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
          u tStar ≤ c := fun hc hlt ↦ le_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [Ioo_mem_nhdsLT htStar_Ioc.1] with s hs using (hlt s hs).le)
      have hge : ∀ {u : ℝ → ℝ} {c : ℝ}, ContinuousAt u tStar → (∀ s ∈ Ioo 0 tStar, c < u s) →
          c ≤ u tStar := fun hc hgt ↦ ge_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [Ioo_mem_nhdsLT htStar_Ioc.1] with s hs using (hgt s hs).le)
      have hx1 := hge hz.fst.continuousAt fun s hs ↦ (hin s hs).1.1
      have hx2 := hle hz.fst.continuousAt fun s hs ↦ (hin s hs).1.2
      exact ⟨⟨hx1, hx2⟩, hle ((hψ₁ (z tStar) ⟨hx1, hx2⟩).comp hz.continuousAt) fun s hs ↦
        (hin s hs).2.1,
        hge ((hψ₂ (z tStar) ⟨hx1, hx2⟩).comp hz.continuousAt) fun s hs ↦ (hin s hs).2.2⟩
    · exact ⟨Ioo_subset_Icc_self (hin t ⟨hgt, hlt⟩).1, (hin t ⟨hgt, hlt⟩).2.1.le,
        (hin t ⟨hgt, hlt⟩).2.2.le⟩

private lemma rect_exit_on_Icc {T x1 x2 y0 r : ℝ} (hT : 0 < T) {z : ℝ → ℝ × ℝ}
    (hz : Continuous z) (hx0 : (z 0).1 ∈ Icc x1 x2) (hy0 : |(z 0).2 - y0| < r)
    (hright_x : ∀ᶠ t in 𝓝[>] 0, (z t).1 ∈ Ioo x1 x2) :
    ∃ tStar ∈ Ioc 0 T,
      (∀ t ∈ Icc 0 tStar, (z t).1 ∈ Icc x1 x2 ∧ |(z t).2 - y0| ≤ r) ∧
      (tStar < T → ¬((z tStar).1 ∈ Ioo x1 x2 ∧ |(z tStar).2 - y0| < r)) := by
  obtain ⟨tStar, hIoc, _, hIcc, hexit⟩ := box_exit_on_Icc (ψ₁ := fun p : ℝ × ℝ ↦ |p.2 - y0|)
    (ψ₂ := fun _ ↦ (1 : ℝ)) (r := r) hT hz
    (fun _ _ ↦ (continuous_snd.sub continuous_const).abs.continuousAt)
    (fun _ _ ↦ continuousAt_const) hx0 hy0 one_pos hright_x
  exact ⟨tStar, hIoc, fun t ht ↦ ⟨(hIcc t ht).1, (hIcc t ht).2.1⟩,
    fun hlt h ↦ hexit hlt ⟨h.1, h.2, one_pos⟩⟩

private lemma drift_le {u u' : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hcont : ContinuousOn u (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt u (u' t) t ∧ u' t ≤ c) : u b ≤ u a + c * (b - a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · obtain ⟨t, ht, heq⟩ := exists_hasDerivAt_eq_slope u u' hlt hcont fun t ht ↦ (hd t ht).1
    have := (div_le_iff₀ (sub_pos.mpr hlt)).mp (heq.symm ▸ (hd t ht).2); linarith

private lemma drift_ge {u u' : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hcont : ContinuousOn u (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt u (u' t) t ∧ c ≤ u' t) : u a + c * (b - a) ≤ u b := by
  have h := drift_le (u := fun s ↦ -u s) (u' := fun s ↦ -u' s) (c := -c) hab hcont.neg
    fun t ht ↦ ⟨(hd t ht).1.neg, by linarith [(hd t ht).2]⟩
  linarith

private lemma sol_drift_bds {u u' : ℝ → ℝ} {T lo hi : ℝ} (hcont : ContinuousOn u (Icc 0 T))
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt u (u' s) s ∧ lo ≤ u' s ∧ u' s ≤ hi) :
    ∀ t ∈ Icc 0 T, u 0 + lo * t ≤ u t ∧ u t ≤ u 0 + hi * t := fun t ht ↦
  ⟨by simpa only [sub_zero] using drift_ge ht.1 (hcont.mono (Icc_subset_Icc_right ht.2))
        fun s hs ↦ ⟨(hd s ⟨hs.1, hs.2.trans_le ht.2⟩).1, (hd s ⟨hs.1, hs.2.trans_le ht.2⟩).2.1⟩,
   by simpa only [sub_zero] using drift_le ht.1 (hcont.mono (Icc_subset_Icc_right ht.2))
        fun s hs ↦ ⟨(hd s ⟨hs.1, hs.2.trans_le ht.2⟩).1, (hd s ⟨hs.1, hs.2.trans_le ht.2⟩).2.2⟩⟩

private lemma f_below_of_box {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {xA xm xM xC : ℝ}
    (h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC) {W : Set (ℝ × ℝ)} (hW_sub : W ⊆ I ×ˢ J)
    {δW δ₀ mY MY x y : ℝ} (hδW : 0 < δW)
    (hK_sub_W : Metric.cthickening (4 * δW) (singularCycleClosure φ xA xm xM xC) ⊆ W)
    (hxI : x ∈ I) (hy1 : y ≤ φ x) (hy2 : φ x - y ≤ δ₀)
    (hbox : ∀ v, |v - φ x| ≤ δ₀ →
      (x, v) ∈ Metric.cthickening (2 * δW) (singularCycleClosure φ xA xm xM xC) ∧
      -MY ≤ partialY f x v ∧ partialY f x v ≤ -mY) :
    mY * (φ x - y) ≤ f x y ∧ f x y ≤ MY * (φ x - y) := by
  have hseg : ∀ v ∈ Icc y (φ x), v ∈ J ∧ -MY ≤ partialY f x v ∧ partialY f x v ≤ -mY :=
    fun v hv ↦ by
      have hb := hbox v (by rw [abs_of_nonpos (sub_nonpos.mpr hv.2)]; linarith [hv.1])
      exact ⟨(hW_sub (hK_sub_W (Metric.cthickening_mono (by linarith) _ hb.1))).2, hb.2⟩
  have hd : ∀ v ∈ Ioo y (φ x), HasDerivAt (fun t ↦ f x t) (partialY f x v) v := fun v hv ↦ by
    simpa [Function.comp_def, smul_eq_mul] using
      (h.hasFDerivAt_f hxI (hseg v (Ioo_subset_Icc_self hv)).1).comp_hasDerivAt v
        ((hasDerivAt_const v x).prodMk (hasDerivAt_id' v))
  have hc : ContinuousOn (fun t ↦ f x t) (Icc y (φ x)) :=
    h.smooth_f.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      fun v hv ↦ ⟨hxI, (hseg v hv).1⟩
  have hlo := drift_ge (c := -MY) hy1 hc fun v hv ↦
    ⟨hd v hv, (hseg v (Ioo_subset_Icc_self hv)).2.1⟩
  have hhi := drift_le (c := -mY) hy1 hc fun v hv ↦
    ⟨hd v hv, (hseg v (Ioo_subset_Icc_self hv)).2.2⟩
  rw [h.f_phi_eq_zero hxI] at hlo hhi; exact ⟨by linarith, by linarith⟩

private lemma mul_rpow_two_thirds_le {c r ε : ℝ} (hc : 0 < c) (hbd : ε ^ ((2 : ℝ) / 3) ≤ r / c) :
    c * ε ^ ((2 : ℝ) / 3) ≤ r :=
  (mul_le_mul_of_nonneg_left hbd hc.le).trans (by field_simp [hc.ne']; exact le_rfl)

private lemma rpow_inv_nat_le {ε r : ℝ} {n : ℕ} (hn : n ≠ 0) (hε : 0 < ε) (hr : 0 < r)
    (hbd : ε ≤ r ^ n) : ε ^ ((1 : ℝ) / n) ≤ r :=
  (Real.rpow_le_rpow hε.le hbd (by positivity)).trans_eq (by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, mul_one_div_cancel (Nat.cast_ne_zero.mpr hn),
      Real.rpow_one])

private lemma eps_log_le_rpow {K c ε : ℝ} (hK : 0 < K) (hc : 0 < c) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hbd : ε ≤ (c / (6 * (1 + K) ^ ((1 : ℝ) / 6))) ^ (6 : ℕ)) :
    ε * Real.log (1 + K / ε) ≤ c * ε ^ ((2 : ℝ) / 3) := by
  set M := 6 * (1 + K) ^ ((1 : ℝ) / 6)
  have hM : 0 < M := mul_pos (by norm_num) (Real.rpow_pos_of_pos (by linarith) _)
  have h16 : ε ^ ((1 : ℝ) / 6) ≤ c / M := by
    simpa using rpow_inv_nat_le (n := 6) (by norm_num) hε (div_pos hc hM) hbd
  have hlog : Real.log (1 + K / ε) ≤ M * ε ^ (-(1 : ℝ) / 6) := by
    have hpos : 0 < (1 + K) / ε := div_pos (by linarith) hε
    have h6 : Real.log ((1 + K) / ε) ≤ 6 * ((1 + K) / ε) ^ ((1 : ℝ) / 6) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos ((1 : ℝ) / 6))
      rw [Real.log_rpow hpos] at h1; linarith
    have hu : 1 + K / ε ≤ (1 + K) / ε := by rw [add_div]; linarith [(one_le_div hε).mpr hε1]
    have h1 := (Real.log_le_log (by positivity) hu).trans h6
    have hrw : ((1 + K) / ε) ^ ((1 : ℝ) / 6) =
        (1 + K) ^ ((1 : ℝ) / 6) * ε ^ (-(1 : ℝ) / 6) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by linarith) (inv_nonneg.mpr hε.le), Real.inv_rpow hε.le,
        ← Real.rpow_neg hε.le]; ring_nf
    rw [hrw] at h1; dsimp [M]; linarith
  have hpow : ε * ε ^ (-(1 : ℝ) / 6) = ε ^ ((1 : ℝ) / 6) * ε ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_add hε, show ε * ε ^ (-(1 : ℝ) / 6) = ε ^ (1 : ℝ) * ε ^ (-(1 : ℝ) / 6) by simp,
      ← Real.rpow_add hε]; norm_num
  have hMc : M * ε ^ ((1 : ℝ) / 6) ≤ c :=
    (mul_le_mul_of_nonneg_left h16 hM.le).trans (by field_simp [hM.ne']; exact le_rfl)
  calc ε * Real.log (1 + K / ε) ≤ ε * (M * ε ^ (-(1 : ℝ) / 6)) :=
        mul_le_mul_of_nonneg_left hlog hε.le
    _ = M * ε ^ ((1 : ℝ) / 6) * ε ^ ((2 : ℝ) / 3) := by
        rw [← mul_assoc, mul_comm ε M, mul_assoc, hpow]; ring
    _ ≤ c * ε ^ ((2 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_right hMc (Real.rpow_pos_of_pos hε _).le

end LocalHelpers

/-! ## 2. Bottom Half-Cycle Fold Exit, Fast Jump, Landing, and Turnaround -/

section HalfCycleJump

variable {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {xA xm xM xC : ℝ}
  {h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC} {W : Set (ℝ × ℝ)}
  {Vtilde : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0}

private lemma OneSidedBounds.mem_I_left (S : OneSidedBounds h W) {x : ℝ}
    (hx : x ∈ Icc (xA - S.δ₀) (xm + S.δ₀)) : x ∈ I :=
  S.hI_pad ⟨by linarith [hx.1, S.hδW_pos, S.hδ₀_lt.trans_le (min_le_left _ _)],
    by linarith [hx.2, S.hδW_pos, h.xm_lt_xM, h.xM_lt_xC, S.hδ₀_lt.trans_le (min_le_left _ _)]⟩

private lemma OneSidedBounds.mem_I_right (S : OneSidedBounds h W) {x : ℝ}
    (hx : x ∈ Icc (xM - S.δ₀) (xC + S.δ₀)) : x ∈ I :=
  S.hI_pad ⟨by linarith [hx.1, S.hδW_pos, h.xA_lt_xm, h.xm_lt_xM,
      S.hδ₀_lt.trans_le (min_le_left _ _)],
    by linarith [hx.2, S.hδW_pos, S.hδ₀_lt.trans_le (min_le_left _ _)]⟩

private lemma OneSidedBounds.f_ge_of_left_below (S : OneSidedBounds h W) (hW_sub : W ⊆ I ×ˢ J)
    {x y : ℝ} (hx : x ∈ Icc (xA - S.δ₀) (xm + S.δ₀)) (hy1 : y ≤ φ x) (hy2 : φ x - y ≤ S.δ₀) :
    S.mY * (φ x - y) ≤ f x y ∧ f x y ≤ S.MY * (φ x - y) :=
  f_below_of_box h hW_sub S.hδW_pos S.hK_sub_W (S.mem_I_left hx) hy1 hy2
    fun v hv ↦ ⟨S.hleft_box_K x hx v hv, S.hleft_fy x hx v hv⟩

private lemma OneSidedBounds.f_ge_of_land_C_below (S : OneSidedBounds h W) (hW_sub : W ⊆ I ×ˢ J)
    {x y : ℝ} (hx : x ∈ Icc (xC - S.δ₂) (xC + S.δ₂))
    (hy : y ∈ Icc (φ xC - (S.C₃ + 2) * S.δ₂) (φ xC + (S.C₃ + 2) * S.δ₂)) (hyle : y ≤ φ x) :
    S.mY * (φ x - y) ≤ f x y ∧ f x y ≤ S.MY * (φ x - y) :=
  f_below_of_box h hW_sub S.hδW_pos S.hK_sub_W
    (S.mem_I_right ⟨by linarith [hx.1, h.xM_lt_xC, S.hδ₂_le], by linarith [hx.2, S.hδ₂_le]⟩)
    hyle (by linarith [(abs_le.mp (S.hland_C_phi_near x hx)).2, hy.1, S.hδ₂_scale])
    fun v hv ↦ ⟨S.hright_box_K x ⟨by linarith [hx.1, h.xM_lt_xC, S.hδ₂_le],
      by linarith [hx.2, S.hδ₂_le]⟩ v hv,
      S.hright_fy x ⟨by linarith [hx.1, h.xM_lt_xC, S.hδ₂_le], by linarith [hx.2, S.hδ₂_le]⟩ v hv⟩

private lemma OneSidedBounds.exists_bottom_jump_eff (S : OneSidedBounds h W)
    (hW_sub : W ⊆ I ×ˢ J) :
    let δ₁_eff := min S.δ₁ (Real.sqrt (S.δ₀ / (2 * S.Cφ)))
    0 < δ₁_eff ∧ δ₁_eff ≤ S.δ₁ ∧ S.Cφ * δ₁_eff ^ 2 ≤ S.δ₀ / 2 ∧
    ∃ δ_j c_j : ℝ, 0 < δ_j ∧ δ_j ≤ min (S.δ₀ / 2) S.δ₂ ∧ 0 < c_j ∧
      ∀ x ∈ Icc (xm + δ₁_eff) (xC - S.δ₂), ∀ y, |y - φ xm| ≤ δ_j →
        (x, y) ∈ Metric.cthickening (2 * S.δW) (singularCycleClosure φ xA xm xM xC) ∧
        c_j ≤ f x y := by
  intro δ₁_eff
  have hCφ : 0 < S.Cφ := lt_of_lt_of_le S.hc_φ S.hC_φ
  have hδ₀ := S.hδ₀_pos
  have hδ₁_pos : 0 < δ₁_eff :=
    lt_min S.hδ₁_pos (Real.sqrt_pos.mpr (div_pos hδ₀ (mul_pos two_pos hCφ)))
  have hδ₁_le : δ₁_eff ≤ S.δ₁ := min_le_left _ _
  have hδ₁_sq : S.Cφ * δ₁_eff ^ 2 ≤ S.δ₀ / 2 :=
    (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hδ₁_pos.le (min_le_right _ _) 2).trans_eq
      (Real.sq_sqrt (by positivity))) hCφ.le).trans_eq (by field_simp [hCφ.ne'])
  set K := singularCycleClosure φ xA xm xM xC
  have hδ₀_b := S.hδ₀_lt; simp only [lt_min_iff] at hδ₀_b
  have hsub_I : Icc (xm + δ₁_eff) (xC - S.δ₂) ⊆ I := fun x hx ↦
    h.Icc_sub_I ⟨by linarith [h.xA_lt_xm, hx.1], by linarith [hx.2, S.hδ₂_pos]⟩
  obtain ⟨x_min, hx_min, hmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨xm + δ₁_eff, left_mem_Icc.mpr (by linarith [h.xm_lt_xM, h.xM_lt_xC, hδ₁_le, S.hδ₁_le, S.hδ₂_le,
      hδ₀_b.2.2.1, hδ₀_b.2.2.2])⟩
    (h.smooth_f.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx ↦ ⟨hsub_I hx, h.phi_mem_J xm h.xm_mem⟩)
  have hphi_le : φ x_min ≤ φ xM := by
    rcases le_or_gt x_min xM with hle | hgt
    · exact hle.eq_or_lt.elim (fun e ↦ e ▸ le_rfl) fun hlt ↦
        ((IsRelaxationOscillatorOn.phi_lt_phi_xM_of_Ioo h) (by linarith [h.xA_lt_xm,
          hx_min.1]) hlt).le
    · exact (strictAntiOn_of_deriv_neg (convex_Icc xM xC)
        (h.continuousOn_phi.mono fun t ht ↦ h.mem_I_of_Icc_right ht.1 ht.2) fun t ht ↦ by
          rw [interior_Icc] at ht
          exact h.deriv_neg_right (h.mem_I_of_Icc_right ht.1.le ht.2.le) ht.1)
        ⟨le_rfl, h.xM_lt_xC.le⟩ ⟨hgt.le, by linarith [hx_min.2, S.hδ₂_pos]⟩ hgt |>.le
  have hc0 : 0 < f x_min (φ xm) :=
    (IsRelaxationOscillatorOn.f_gt_zero_of_lt_on_Icc h) (hsub_I hx_min)
    ((IsRelaxationOscillatorOn.phi_xm_lt_of_Ioo h) (by linarith [hx_min.1]) (by linarith [hx_min.2,
      S.hδ₂_pos]))
    ((Icc_subset_Icc_right hphi_le).trans fun y hy ↦
      S.hJ_pad ⟨by linarith [hy.1, S.hδW_pos], by linarith [hy.2, S.hδW_pos]⟩)
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp
    (((IsRelaxationOscillatorOn.isCompact_singularCycleClosure h).cthickening
      (r := 3 * S.δW)).uniformContinuousOn_of_continuous
      (h.smooth_f.continuousOn.mono
        (((Metric.cthickening_mono (by linarith [S.hδW_pos] : 3 * S.δW ≤ 4 * S.δW) K).trans
          S.hK_sub_W).trans hW_sub)))
    (f x_min (φ xm) / 2) (half_pos hc0)
  refine ⟨hδ₁_pos, hδ₁_le, hδ₁_sq, min (min (S.δ₀ / 2) S.δ₂) (η / 2), f x_min (φ xm) / 2,
    lt_min (lt_min (half_pos hδ₀) S.hδ₂_pos) (half_pos hη_pos), min_le_left _ _,
    half_pos hc0, fun x hx y hy ↦ ?_⟩
  have hx_K : (x, φ xm) ∈ K :=
    Or.inl (Or.inl (Or.inr ⟨⟨by linarith [hx.1], by linarith [hx.2, S.hδ₂_pos]⟩, rfl⟩))
  have hK2 : (x, y) ∈ Metric.cthickening (2 * S.δW) K :=
    Metric.mem_cthickening_of_dist_le (x, y) (x, φ xm) (2 * S.δW) K hx_K (by
      rw [Prod.dist_eq, dist_self, Real.dist_eq]
      exact max_le (by linarith [S.hδW_pos])
        (hy.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (by linarith [hδ₀_b.1])))))
  have hdiff := hη (x, y)
    (Metric.cthickening_mono (by linarith [S.hδW_pos] : 2 * S.δW ≤ 3 * S.δW) K hK2)
    (x, φ xm) (Metric.self_subset_cthickening K hx_K) (by
      rw [Prod.dist_eq, dist_self, Real.dist_eq]
      exact max_lt hη_pos (lt_of_le_of_lt hy (lt_of_le_of_lt (min_le_right _ _)
        (half_lt_self hη_pos))))
  rw [Real.dist_eq] at hdiff; dsimp only at hdiff
  have hmin' : f x_min (φ xm) ≤ f x (φ xm) := hmin hx
  exact ⟨hK2, by linarith [(abs_lt.mp hdiff).1]⟩

private lemma rpow_fold_upper_eq {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    (c / ε ^ 2) ^ (-(1 : ℝ) / 3) = c ^ (-(1 : ℝ) / 3) * ε ^ ((2 : ℝ) / 3) := by
  rw [div_eq_mul_inv, Real.mul_rpow hc.le (inv_nonneg.mpr (sq_nonneg ε)),
    Real.inv_rpow (sq_nonneg ε), ← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le,
    ← Real.rpow_neg hε.le]; norm_num

private lemma rpow_fold_lower_eq {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    1 / (2 * Real.sqrt (c * ε ^ (-(4 : ℝ) / 3))) =
      (1 / (2 * Real.sqrt c)) * ε ^ ((2 : ℝ) / 3) := by
  have hsq : Real.sqrt (ε ^ (-(4 : ℝ) / 3)) = (ε ^ ((2 : ℝ) / 3))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hε.le,
      show (-(4 : ℝ) / 3) * (1 / 2) = -((2 : ℝ) / 3) by norm_num, Real.rpow_neg hε.le]
  rw [Real.sqrt_mul hc.le, hsq]
  field_simp [(Real.sqrt_pos.mpr hc).ne', (Real.rpow_pos_of_pos hε ((2 : ℝ) / 3)).ne']

private lemma phase2a_fold_exit (S : OneSidedBounds h W) (hW_sub : W ⊆ I ×ˢ J)
    {δ₁_eff A ε y_m : ℝ} (hδ₁_pos : 0 < δ₁_eff) (hδ₁_le : δ₁_eff ≤ S.δ₁)
    (hδ₁_sq : S.Cφ * δ₁_eff ^ 2 ≤ S.δ₀ / 2) (hA : 0 < A) (hε : 0 < ε)
    (hLip : LipschitzWith L Vtilde) (hV_eq : IsSolField ε S.δW f g φ xA xm xM xC Vtilde)
    (hym_pos : 0 < φ xm - y_m) (hym_lt : φ xm - y_m < A * ε ^ ((2 : ℝ) / 3))
    (hε_y1 : (A + S.MG * (3 * (S.mY ^ 2 * S.cφ * S.mG) ^ (-(1 : ℝ) / 3))) *
      ε ^ ((2 : ℝ) / 3) < S.δ₀ / 2)
    (hε_ric : ((A + S.MG * (3 * (S.mY ^ 2 * S.cφ * S.mG) ^ (-(1 : ℝ) / 3))) / S.Cφ) *
      ε ^ ((2 : ℝ) / 3) ≤ δ₁_eff ^ 2) :
    let C_fold := 3 * (S.mY ^ 2 * S.cφ * S.mG) ^ (-(1 : ℝ) / 3)
    let C_y1 := A + S.MG * C_fold
    let c_drop := S.mG / (2 * Real.sqrt (S.MY ^ 2 * S.Cφ * C_y1))
    let z := globalSolution Vtilde hLip (xm, y_m)
    ∃ t₁ > 0, t₁ ≤ C_fold * ε ^ ((2 : ℝ) / 3) ∧ (z t₁).1 = xm + δ₁_eff ∧
      c_drop * ε ^ ((2 : ℝ) / 3) ≤ φ xm - (z t₁).2 ∧
      φ xm - (z t₁).2 ≤ C_y1 * ε ^ ((2 : ℝ) / 3) ∧
      ∀ t ∈ Icc 0 t₁,
        z t ∈ Metric.cthickening (2 * S.δW) (singularCycleClosure φ xA xm xM xC) ∧
        (z t).1 ∈ Icc xm (xm + δ₁_eff) ∧ 0 < φ xm - (z t).2 ∧
        φ xm - (z t).2 ≤ C_y1 * ε ^ ((2 : ℝ) / 3) := by
  intro C_fold C_y1 c_drop z
  have hmy := S.hm_y; have hmg := S.hm_g; have hcφ := S.hc_φ
  have hCφ : 0 < S.Cφ := lt_of_lt_of_le hcφ S.hC_φ
  have hMy : 0 < S.MY := lt_of_lt_of_le hmy S.hMy
  have hMg : 0 < S.MG := lt_of_lt_of_le hmg S.hMg
  have hCfold : 0 < C_fold := mul_pos (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hCy1 : 0 < C_y1 := add_pos hA (mul_pos hMg hCfold)
  set K := singularCycleClosure φ xA xm xM xC
  have hz_cont : Continuous z := continuous_globalSolution_apply Vtilde hLip (xm, y_m)
  have hbox_K2 : ∀ x ∈ Icc xm (xm + δ₁_eff), ∀ y, |y - φ xm| ≤ S.δ₀ / 2 →
      (x, y) ∈ Metric.cthickening (2 * S.δW) K ∧ |y - φ x| ≤ S.δ₀ ∧
      x ∈ Icc (xA - S.δ₀) (xm + S.δ₀) := fun x hx y hy ↦ by
    have hfold := S.hfold_m_phi x ⟨by linarith [hx.1, S.hδ₁_pos], by linarith [hx.2, hδ₁_le]⟩
    have hφ_bd : |φ x - φ xm| ≤ S.δ₀ / 2 := by
      rw [abs_of_nonneg (by nlinarith [sq_nonneg (x - xm)])]
      exact hfold.2.trans ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sub_nonneg.mpr hx.1) (by linarith [hx.2]) 2) hCφ.le).trans hδ₁_sq)
    have habs : |y - φ x| ≤ S.δ₀ := by
      have := abs_add_le (y - φ xm) (φ xm - φ x)
      rw [sub_add_sub_cancel, abs_sub_comm (φ xm)] at this; linarith
    have hx_l : x ∈ Icc (xA - S.δ₀) (xm + S.δ₀) :=
      ⟨by linarith [hx.1, h.xA_lt_xm, S.hδ₀_pos], by linarith [hx.2, hδ₁_le, S.hδ₁_le]⟩
    exact ⟨S.hleft_box_K x hx_l y habs, habs, hx_l⟩
  have h0_y : |y_m - φ xm| < S.δ₀ / 2 := by
    rw [abs_sub_comm, abs_of_pos hym_pos]
    have h1 := mul_le_mul_of_nonneg_right (by dsimp [C_y1]; linarith [mul_pos hMg hCfold] :
      A ≤ C_y1) (Real.rpow_pos_of_pos hε ((2 : ℝ) / 3)).le
    linarith [show C_y1 * ε ^ ((2 : ℝ) / 3) < S.δ₀ / 2 from hε_y1]
  have hb0 := hbox_K2 xm ⟨le_rfl, by linarith⟩ y_m h0_y.le
  have hdx0 : HasDerivAt (fun s ↦ (z s).1) (f xm y_m / ε) 0 := by
    simpa [z, globalSolution_zero] using (sol_derivs_on hLip S.hδW_pos hV_eq (t := 0)
      (by simpa [globalSolution_zero] using hb0.1)).1
  have hf0 : 0 < f xm y_m / ε := div_pos (lt_of_lt_of_le (mul_pos hmy hym_pos)
    (S.f_ge_of_left_below hW_sub hb0.2.2 (by linarith) (by linarith [(abs_le.mp hb0.2.1).1])).1) hε
  obtain ⟨tStar, htStar_Ioc, hbox_on, htStar_exit⟩ := rect_exit_on_Icc
    (x1 := xm) (x2 := xm + δ₁_eff) (y0 := φ xm) (r := S.δ₀ / 2)
    (by positivity : (0 : ℝ) < C_fold * ε ^ ((2 : ℝ) / 3) + 1) hz_cont
    (by simp only [z, globalSolution_zero]; exact ⟨le_rfl, by linarith⟩)
    (by simpa [z, globalSolution_zero] using h0_y) (by
      have h0lt : (z 0).1 < xm + δ₁_eff := by
        rw [show (z 0).1 = xm by simp [z, globalSolution_zero]]; linarith
      filter_upwards [eventually_gt_right_of_hasDerivAt_pos (c := xm) hdx0
          (by simp [z, globalSolution_zero]) hf0,
        nhdsWithin_le_nhds (hz_cont.fst.continuousAt (Iio_mem_nhds h0lt))] with t h1 h2 using
        ⟨h1, h2⟩)
  have hK2_on : ∀ t ∈ Icc 0 tStar, z t ∈ Metric.cthickening (2 * S.δW) K := fun t ht ↦
    (hbox_K2 (z t).1 (hbox_on t ht).1 (z t).2 (hbox_on t ht).2).1
  have hdx_on : ∀ t ∈ Icc 0 tStar, HasDerivAt (fun s ↦ (z s).1) (f (z t).1 (z t).2 / ε) t :=
    fun t ht ↦ (sol_derivs_on hLip S.hδW_pos hV_eq (hK2_on t ht)).1
  have hy_bds : ∀ t ∈ Icc 0 tStar, y_m - S.MG * t ≤ (z t).2 ∧ (z t).2 ≤ y_m - S.mG * t := by
    have hb := sol_drift_bds (u := fun s ↦ (z s).2) (lo := -S.MG) (hi := -S.mG)
      hz_cont.snd.continuousOn fun s hs ↦ by
        have hsI := Ioo_subset_Icc_self hs
        have hb := hbox_K2 (z s).1 (hbox_on s hsI).1 (z s).2 (hbox_on s hsI).2
        exact ⟨(sol_derivs_on hLip S.hδW_pos hV_eq (hK2_on s hsI)).2,
          S.hleft_g (z s).1 hb.2.2 (z s).2 hb.2.1⟩
    intro t ht; have := hb t ht; simp only [z, globalSolution_zero] at this
    exact ⟨by linarith, by linarith⟩
  have hfold_on : ∀ t ∈ Icc 0 tStar, S.cφ * ((z t).1 - xm) ^ 2 ≤ φ (z t).1 - φ xm ∧
      φ (z t).1 - φ xm ≤ S.Cφ * ((z t).1 - xm) ^ 2 := fun t ht ↦
    S.hfold_m_phi (z t).1 ⟨by linarith [(hbox_on t ht).1.1, S.hδ₁_pos],
      by linarith [(hbox_on t ht).1.2, hδ₁_le]⟩
  have hf_on : ∀ t ∈ Icc 0 tStar, S.mY * (φ (z t).1 - (z t).2) ≤ f (z t).1 (z t).2 ∧
      f (z t).1 (z t).2 ≤ S.MY * (φ (z t).1 - (z t).2) := fun t ht ↦ by
    have hb := hbox_K2 (z t).1 (hbox_on t ht).1 (z t).2 (hbox_on t ht).2
    have hphi_ge : φ xm ≤ φ (z t).1 := by nlinarith [(hfold_on t ht).1, sq_nonneg ((z t).1 - xm)]
    exact S.f_ge_of_left_below hW_sub hb.2.2
      (by linarith [(hy_bds t ht).2, mul_nonneg hmg.le ht.1]) (by linarith [(abs_le.mp hb.2.1).1])
  have htStar_le : tStar ≤ C_fold * ε ^ ((2 : ℝ) / 3) := by
    have hup := fold_exit_time_upper (T := tStar) (α := S.mY * S.cφ / ε) (β := S.mY * S.mG / ε)
      (u := fun s ↦ (z s).1 - xm) (u' := fun s ↦ f (z s).1 (z s).2 / ε) (by positivity)
      (by positivity) (hz_cont.fst.sub continuous_const).continuousOn
      (fun s hs ↦ (hdx_on s (Ioo_subset_Icc_self hs)).sub_const xm)
      (by simp [z, globalSolution_zero]) fun s hs ↦ by
        have hsI := Ioo_subset_Icc_self hs
        have h1 := div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left
          (by linarith [(hfold_on s hsI).1, (hy_bds s hsI).2] :
            S.cφ * ((z s).1 - xm) ^ 2 + S.mG * s ≤ φ (z s).1 - (z s).2) hmy.le).trans
          (hf_on s hsI).1) hε.le
        linarith [show S.mY * (S.cφ * ((z s).1 - xm) ^ 2 + S.mG * s) / ε =
          S.mY * S.cφ / ε * ((z s).1 - xm) ^ 2 + S.mY * S.mG / ε * s by ring]
    rw [show S.mY * S.cφ / ε * (S.mY * S.mG / ε) = S.mY ^ 2 * S.cφ * S.mG / ε ^ 2 by ring,
      rpow_fold_upper_eq (by positivity) hε] at hup
    dsimp [C_fold]; linarith
  have hy_band : ∀ t ∈ Icc 0 tStar, 0 < φ xm - (z t).2 ∧
      φ xm - (z t).2 ≤ C_y1 * ε ^ ((2 : ℝ) / 3) :=
    fun t ht ↦ ⟨by linarith [(hy_bds t ht).2, mul_nonneg hmg.le ht.1], by
      have := mul_le_mul_of_nonneg_left (ht.2.trans htStar_le) hMg.le
      dsimp [C_y1]; linarith [(hy_bds t ht).1]⟩
  have hx_end : (z tStar).1 = xm + δ₁_eff := by
    have hx_gt : xm < (z tStar).1 := by
      have hm := strictMonoOn_of_deriv_pos (convex_Icc 0 tStar) hz_cont.fst.continuousOn
        fun s hs ↦ by
          rw [interior_Icc] at hs; have hsI := Ioo_subset_Icc_self hs; rw [(hdx_on s hsI).deriv]
          have hphi_ge : φ xm ≤ φ (z s).1 := by
            nlinarith [(hfold_on s hsI).1, sq_nonneg ((z s).1 - xm)]
          exact div_pos (lt_of_lt_of_le (mul_pos hmy (by linarith [(hy_band s hsI).1]))
            (hf_on s hsI).1) hε
      simpa [z, globalSolution_zero] using hm ⟨le_rfl, htStar_Ioc.1.le⟩ ⟨htStar_Ioc.1.le, le_rfl⟩
        htStar_Ioc.1
    have hy_in : |(z tStar).2 - φ xm| < S.δ₀ / 2 := by
      have hb := hy_band tStar ⟨htStar_Ioc.1.le, le_rfl⟩
      rw [abs_sub_comm, abs_of_pos hb.1]
      linarith [show C_y1 * ε ^ ((2 : ℝ) / 3) < S.δ₀ / 2 from hε_y1]
    refine le_antisymm (hbox_on tStar ⟨htStar_Ioc.1.le, le_rfl⟩).1.2 ?_
    by_contra! hlt; exact htStar_exit (by linarith) ⟨⟨hx_gt, hlt⟩, hy_in⟩
  have htStar_ge : (1 / (2 * Real.sqrt (S.MY ^ 2 * S.Cφ * C_y1))) * ε ^ ((2 : ℝ) / 3) ≤
    tStar := by
    set A_ric := S.MY * S.Cφ / ε; set B_ric := S.MY * C_y1 * ε ^ (-(1 : ℝ) / 3)
    have hpow1 : ε ^ ((2 : ℝ) / 3) / ε = ε ^ (-(1 : ℝ) / 3) := by
      rw [show ε ^ ((2 : ℝ) / 3) / ε = ε ^ ((2 : ℝ) / 3) / ε ^ (1 : ℝ) by simp,
        ← Real.rpow_sub hε]; norm_num
    have hlo := fold_drop_lower (A := A_ric) (B := B_ric) htStar_Ioc.1.le (by positivity)
      (by positivity) (by
        rw [Real.sqrt_le_left hδ₁_pos.le]
        have hr : B_ric / A_ric = (C_y1 / S.Cφ) * ε ^ ((2 : ℝ) / 3) := by
          dsimp [A_ric, B_ric]; rw [← hpow1]; field_simp [hMy.ne', hCφ.ne', hε.ne']
        rw [hr]; exact hε_ric)
      (u := fun s ↦ (z s).1 - xm) (u' := fun s ↦ f (z s).1 (z s).2 / ε)
      (hz_cont.fst.sub continuous_const).continuousOn
      (fun s hs ↦ (hdx_on s (Ioo_subset_Icc_self hs)).sub_const xm)
      (by simp [z, globalSolution_zero]) (by simp [hx_end])
      (fun s hs ↦ sub_nonneg.mpr (hbox_on s hs).1.1) fun s hs ↦ by
        have hsI := Ioo_subset_Icc_self hs
        have h1 := div_le_div_of_nonneg_right ((hf_on s hsI).2.trans (mul_le_mul_of_nonneg_left
          (by linarith [(hfold_on s hsI).2, (hy_band s hsI).2] :
            φ (z s).1 - (z s).2 ≤ S.Cφ * ((z s).1 - xm) ^ 2 + C_y1 * ε ^ ((2 : ℝ) / 3))
          hMy.le)) hε.le
        have heq : S.MY * (S.Cφ * ((z s).1 - xm) ^ 2 + C_y1 * ε ^ ((2 : ℝ) / 3)) / ε =
            A_ric * ((z s).1 - xm) ^ 2 + B_ric := by dsimp [A_ric, B_ric]; rw [← hpow1]; ring
        linarith
    have hAB : A_ric * B_ric = (S.MY ^ 2 * S.Cφ * C_y1) * ε ^ (-(4 : ℝ) / 3) := by
      have hp : ε⁻¹ * ε ^ (-(1 : ℝ) / 3) = ε ^ (-(4 : ℝ) / 3) := by
        rw [← Real.rpow_neg_one ε, ← Real.rpow_add hε]; norm_num
      dsimp [A_ric, B_ric]; rw [← hp]; ring
    rwa [hAB, rpow_fold_lower_eq (by positivity) hε] at hlo
  refine ⟨tStar, htStar_Ioc.1, htStar_le, hx_end, ?_, (hy_band tStar ⟨htStar_Ioc.1.le, le_rfl⟩).2,
    fun t ht ↦ ⟨hK2_on t ht, (hbox_on t ht).1, (hy_band t ht).1, (hy_band t ht).2⟩⟩
  have h1 := (hy_bds tStar ⟨htStar_Ioc.1.le, le_rfl⟩).2
  have h2 := mul_le_mul_of_nonneg_left htStar_ge hmg.le
  dsimp [c_drop]; ring_nf at h2 ⊢; linarith

private lemma phase2b_bottom_jump (S : OneSidedBounds h W) {δ₁_eff δ_j c_j c_drop C_y1 ε y₁ : ℝ}
    (hδ₁_lt : xm + δ₁_eff < xC - S.δ₂) (hc_j : 0 < c_j)
    (hjump : ∀ x ∈ Icc (xm + δ₁_eff) (xC - S.δ₂), ∀ y, |y - φ xm| ≤ δ_j →
      (x, y) ∈ Metric.cthickening (2 * S.δW) (singularCycleClosure φ xA xm xM xC) ∧ c_j ≤ f x y)
    (hc_drop : 0 < c_drop) (hε : 0 < ε) (hLip : LipschitzWith L Vtilde)
    (hV_eq : IsSolField ε S.δW f g φ xA xm xM xC Vtilde)
    (hy₁_lo : c_drop * ε ^ ((2 : ℝ) / 3) ≤ φ xm - y₁)
    (hy₁_hi : φ xm - y₁ ≤ C_y1 * ε ^ ((2 : ℝ) / 3))
    (hε_drift : S.MGAll * ((xC - S.δ₂ - (xm + δ₁_eff)) / c_j) * ε ≤
      (c_drop / 2) * ε ^ ((2 : ℝ) / 3))
    (hε_box : (C_y1 + c_drop / 2) * ε ^ ((2 : ℝ) / 3) < δ_j) :
    let C_2b := (xC - S.δ₂ - (xm + δ₁_eff)) / c_j
    let C_y2 := C_y1 + c_drop / 2
    let z := globalSolution Vtilde hLip (xm + δ₁_eff, y₁)
    ∃ Δt > 0, Δt ≤ C_2b * ε ∧ (z Δt).1 = xC - S.δ₂ ∧
      (c_drop / 2) * ε ^ ((2 : ℝ) / 3) ≤ φ xm - (z Δt).2 ∧
      φ xm - (z Δt).2 ≤ C_y2 * ε ^ ((2 : ℝ) / 3) ∧
      ∀ t ∈ Icc 0 Δt,
        z t ∈ Metric.cthickening (2 * S.δW) (singularCycleClosure φ xA xm xM xC) ∧
        (z t).1 ∈ Icc (xm + δ₁_eff) (xC - S.δ₂) ∧ |(z t).2 - φ xm| ≤ C_y2 * ε ^ ((2 : ℝ) / 3) := by
  intro C_2b C_y2 z
  set K := singularCycleClosure φ xA xm xM xC
  have hC2b : 0 < C_2b := div_pos (sub_pos.mpr hδ₁_lt) hc_j
  have hz_cont : Continuous z := continuous_globalSolution_apply Vtilde hLip (xm + δ₁_eff, y₁)
  have h0_y : |y₁ - φ xm| < δ_j := by
    rw [abs_sub_comm, abs_of_pos (lt_of_lt_of_le (by positivity) hy₁_lo)]
    linarith [(show 0 < (c_drop / 2) * ε ^ ((2 : ℝ) / 3) by positivity)]
  have h0_j := hjump (xm + δ₁_eff) ⟨le_rfl, hδ₁_lt.le⟩ y₁ h0_y.le
  have hdx0 : HasDerivAt (fun s ↦ (z s).1) (f (xm + δ₁_eff) y₁ / ε) 0 := by
    simpa [z, globalSolution_zero] using (sol_derivs_on hLip S.hδW_pos hV_eq (t := 0)
      (by simpa [globalSolution_zero] using h0_j.1)).1
  obtain ⟨tStar, htStar_Ioc, hbox_on, htStar_exit⟩ := rect_exit_on_Icc
    (x1 := xm + δ₁_eff) (x2 := xC - S.δ₂) (y0 := φ xm) (r := δ_j)
    (by positivity : (0 : ℝ) < C_2b * ε + 1) hz_cont
    (by simp only [z, globalSolution_zero]; exact ⟨le_rfl, hδ₁_lt.le⟩)
    (by simpa [z, globalSolution_zero] using h0_y) (by
      filter_upwards [eventually_gt_right_of_hasDerivAt_pos (c := xm + δ₁_eff) hdx0
          (by simp [z, globalSolution_zero]) (div_pos (lt_of_lt_of_le hc_j h0_j.2) hε),
        nhdsWithin_le_nhds (hz_cont.fst.continuousAt (Iio_mem_nhds
          (by simpa [z, globalSolution_zero] using hδ₁_lt)))] with t h1 h2 using ⟨h1, h2⟩)
  have hK2_on : ∀ t ∈ Icc 0 tStar, z t ∈ Metric.cthickening (2 * S.δW) K := fun t ht ↦
    (hjump (z t).1 (hbox_on t ht).1 (z t).2 (hbox_on t ht).2).1
  have hx_lb := drift_ge (u := fun s ↦ (z s).1) (c := c_j / ε) htStar_Ioc.1.le
    hz_cont.fst.continuousOn fun s hs ↦ by
      have hsI := Ioo_subset_Icc_self hs
      exact ⟨(sol_derivs_on hLip S.hδW_pos hV_eq (hK2_on s hsI)).1, div_le_div_of_nonneg_right
        (hjump (z s).1 (hbox_on s hsI).1 (z s).2 (hbox_on s hsI).2).2 hε.le⟩
  simp only [z, globalSolution_zero, sub_zero] at hx_lb
  have htStar_le : tStar ≤ C_2b * ε := by
    have h2 := (le_div_iff₀' (div_pos hc_j hε)).mpr
      (by linarith [(hbox_on tStar ⟨htStar_Ioc.1.le, le_rfl⟩).1.2] :
        c_j / ε * tStar ≤ xC - S.δ₂ - (xm + δ₁_eff))
    dsimp [C_2b]; rwa [show (xC - S.δ₂ - (xm + δ₁_eff)) / (c_j / ε) =
      (xC - S.δ₂ - (xm + δ₁_eff)) / c_j * ε by field_simp [hc_j.ne', hε.ne']] at h2
  have hy_band : ∀ t ∈ Icc 0 tStar, (c_drop / 2) * ε ^ ((2 : ℝ) / 3) ≤ φ xm - (z t).2 ∧
      φ xm - (z t).2 ≤ C_y2 * ε ^ ((2 : ℝ) / 3) := by
    have hb := sol_drift_bds (u := fun s ↦ (z s).2) (lo := -S.MGAll) (hi := S.MGAll)
      hz_cont.snd.continuousOn fun s hs ↦ by
        have hsI := Ioo_subset_Icc_self hs
        exact ⟨(sol_derivs_on hLip S.hδW_pos hV_eq (hK2_on s hsI)).2, abs_le.mp (S.hK3_g (z s)
          (Metric.cthickening_mono (by linarith [S.hδW_pos]) K (hK2_on s hsI)))⟩
    intro t ht; have hbt := hb t ht; simp only [z, globalSolution_zero] at hbt
    have hd := mul_le_mul_of_nonneg_left (ht.2.trans htStar_le) S.hM_g_all.le
    dsimp [C_y2]; exact ⟨by linarith, by linarith⟩
  have hx_end : (z tStar).1 = xC - S.δ₂ := by
    have hb := hy_band tStar ⟨htStar_Ioc.1.le, le_rfl⟩
    have hy_in : |(z tStar).2 - φ xm| < δ_j := by
      rw [abs_sub_comm, abs_of_pos (lt_of_lt_of_le (by positivity) hb.1)]
      linarith [show C_y2 * ε ^ ((2 : ℝ) / 3) < δ_j from hε_box]
    refine le_antisymm (hbox_on tStar ⟨htStar_Ioc.1.le, le_rfl⟩).1.2 ?_
    by_contra! hlt
    exact htStar_exit (by linarith) ⟨⟨by linarith [mul_pos (div_pos hc_j hε) htStar_Ioc.1], hlt⟩,
      hy_in⟩
  refine ⟨tStar, htStar_Ioc.1, htStar_le, hx_end,
    (hy_band tStar ⟨htStar_Ioc.1.le, le_rfl⟩).1, (hy_band tStar ⟨htStar_Ioc.1.le, le_rfl⟩).2,
    fun t ht ↦ ⟨hK2_on t ht, (hbox_on t ht).1, ?_⟩⟩
  have hb := hy_band t ht
  rw [abs_sub_comm, abs_of_pos (lt_of_lt_of_le (by positivity) hb.1)]; exact hb.2

private lemma phase2c_landing_turnaround (S : OneSidedBounds h W) (hW_sub : W ⊆ I ×ˢ J)
    {c_drop C_y2 ε y₂ : ℝ} (hc_drop : 0 < c_drop) (hCy2 : 0 < C_y2) (hε : 0 < ε)
    (hLip : LipschitzWith L Vtilde) (hV_eq : IsSolField ε S.δW f g φ xA xm xM xC Vtilde)
    (hy₂_lo : (c_drop / 2) * ε ^ ((2 : ℝ) / 3) ≤ φ xC - y₂)
    (hy₂_hi : φ xC - y₂ ≤ C_y2 * ε ^ ((2 : ℝ) / 3))
    (hε_y2 : C_y2 * ε ^ ((2 : ℝ) / 3) < S.δ₂)
    (hε_turn : (C_y2 / S.c₃) * ε ^ ((2 : ℝ) / 3) < S.δ₂ / 2)
    (hε_log : S.MG * ((ε / (S.c₃ * S.mY)) *
      Real.log (1 + S.c₃ * S.mY * ((S.C₃ + 1) * S.δ₂) / (S.mG * ε))) ≤
      (c_drop / 4) * ε ^ ((2 : ℝ) / 3)) :
    let K_2c := S.c₃ * S.mY * ((S.C₃ + 1) * S.δ₂) / S.mG
    let T_2c := (ε / (S.c₃ * S.mY)) * Real.log (1 + K_2c / ε)
    let z := globalSolution Vtilde hLip (xC - S.δ₂, y₂)
    ∃ Δt > 0, Δt ≤ T_2c ∧
      (z Δt).1 ∈ Ioo xC (xC + (C_y2 / S.c₃ + 1) * ε ^ ((2 : ℝ) / 3)) ∧
      (z Δt).2 = φ (z Δt).1 ∧ φ xC - C_y2 * ε ^ ((2 : ℝ) / 3) ≤ (z Δt).2 ∧
      ∀ t ∈ Icc 0 Δt,
        z t ∈ Metric.cthickening (2 * S.δW) (singularCycleClosure φ xA xm xM xC) ∧
        (z t).1 ∈ Icc (xC - S.δ₂) (xC + (C_y2 / S.c₃) * ε ^ ((2 : ℝ) / 3)) ∧
        |(z t).2 - φ xC| ≤ C_y2 * ε ^ ((2 : ℝ) / 3) := by
  intro K_2c T_2c z
  set K := singularCycleClosure φ xA xm xM xC
  have hc₃ := S.hc₃; have hmy := S.hm_y; have hmg := S.hm_g; have hδ₂ := S.hδ₂_pos
  have hC₃ : 0 < S.C₃ := lt_of_lt_of_le hc₃ S.hC₃
  have hMg : 0 < S.MG := lt_of_lt_of_le hmg S.hMg
  have hsub_I : Icc (xC - S.δ₂) (xC + S.δ₂) ⊆ I := fun x hx ↦
    S.mem_I_right ⟨by linarith [hx.1, h.xM_lt_xC, S.hδ₂_le], by linarith [hx.2, S.hδ₂_le]⟩
  have hphi_drop : ∀ {a b : ℝ}, a ∈ Icc (xC - S.δ₂) (xC + S.δ₂) →
      b ∈ Icc (xC - S.δ₂) (xC + S.δ₂) → a ≤ b → S.c₃ * (b - a) ≤ φ a - φ b := fun ha hb hab ↦ by
    have hle := drift_le (u := φ) (c := -S.c₃) hab
      (h.continuousOn_phi.mono fun t ht ↦ hsub_I ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩)
      fun t ht ↦
        ⟨(h.differentiableAt_phi (hsub_I ⟨ha.1.trans ht.1.le, ht.2.le.trans hb.2⟩)).hasDerivAt,
         by linarith [(S.hland_C_dphi t ⟨ha.1.trans ht.1.le, ht.2.le.trans hb.2⟩).1]⟩
    linarith
  have hT2c_nn : 0 ≤ T_2c := mul_nonneg (by positivity)
    (Real.log_nonneg (by linarith [(show 0 < K_2c / ε by dsimp [K_2c]; positivity)]))
  have hz_cont : Continuous z := continuous_globalSolution_apply Vtilde hLip (xC - S.δ₂, y₂)
  have h0_y : |y₂ - φ xC| < (S.C₃ + 2) * S.δ₂ := abs_lt.mpr
    ⟨by nlinarith, by linarith [(show 0 < (c_drop / 2) * ε ^ ((2 : ℝ) / 3) by positivity),
      (show 0 < (S.C₃ + 2) * S.δ₂ by positivity)]⟩
  have hw0 : 0 < φ (xC - S.δ₂) - y₂ := by
    have := hphi_drop (a := xC - S.δ₂) (b := xC) ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith)
    nlinarith [(show 0 < (c_drop / 2) * ε ^ ((2 : ℝ) / 3) by positivity)]
  have h0_yIcc : y₂ ∈ Icc (φ xC - (S.C₃ + 2) * S.δ₂) (φ xC + (S.C₃ + 2) * S.δ₂) :=
    ⟨by linarith [(abs_lt.mp h0_y).1], by linarith [(abs_lt.mp h0_y).2]⟩
  have hdx0 : HasDerivAt (fun s ↦ (z s).1) (f (xC - S.δ₂) y₂ / ε) 0 := by
    simpa [z, globalSolution_zero] using (sol_derivs_on hLip S.hδW_pos hV_eq (t := 0)
      (by simpa [globalSolution_zero] using
        S.hland_C_box_K (xC - S.δ₂) ⟨le_rfl, by linarith⟩ y₂ h0_yIcc)).1
  have hf0 : 0 < f (xC - S.δ₂) y₂ / ε := div_pos (lt_of_lt_of_le (mul_pos hmy hw0)
    (S.f_ge_of_land_C_below hW_sub ⟨le_rfl, by linarith⟩ h0_yIcc (by linarith)).1) hε
  obtain ⟨tStar, htStar_Ioc, htStar_in, hbox_on, htStar_exit⟩ := box_exit_on_Icc
    (ψ₁ := fun p : ℝ × ℝ ↦ |p.2 - φ xC|) (ψ₂ := fun p : ℝ × ℝ ↦ φ p.1 - p.2)
    (r := (S.C₃ + 2) * S.δ₂) (by linarith : (0 : ℝ) < T_2c + 1) hz_cont
    (fun _ _ ↦ (continuous_snd.sub continuous_const).abs.continuousAt)
    (fun p hp ↦ ((h.continuousOn_phi.continuousAt (h.open_I.mem_nhds (hsub_I hp))).comp
      continuousAt_fst).sub continuousAt_snd)
    (by simp only [z, globalSolution_zero]; exact ⟨le_rfl, by linarith⟩)
    (by simpa [z, globalSolution_zero] using h0_y) (by simpa [z, globalSolution_zero] using hw0)
    (by
      have hz0x : (z 0).1 = xC - S.δ₂ := by simp [z, globalSolution_zero]
      filter_upwards [eventually_gt_right_of_hasDerivAt_pos hdx0 hz0x hf0,
        nhdsWithin_le_nhds (hz_cont.fst.continuousAt (Iio_mem_nhds
          (show (z 0).1 < xC + S.δ₂ by rw [hz0x]; linarith)))] with t h1 h2 using ⟨h1, h2⟩)
  have hyIcc : ∀ t ∈ Icc 0 tStar,
      (z t).2 ∈ Icc (φ xC - (S.C₃ + 2) * S.δ₂) (φ xC + (S.C₃ + 2) * S.δ₂) := fun t ht ↦
    ⟨by linarith [(abs_le.mp (hbox_on t ht).2.1).1], by linarith [(abs_le.mp (hbox_on t ht).2.1).2]⟩
  have hK2_on : ∀ t ∈ Icc 0 tStar, z t ∈ Metric.cthickening (2 * S.δW) K := fun t ht ↦
    S.hland_C_box_K (z t).1 (hbox_on t ht).1 (z t).2 (hyIcc t ht)
  have hdx_on : ∀ t ∈ Icc 0 tStar, HasDerivAt (fun s ↦ (z s).1) (f (z t).1 (z t).2 / ε) t :=
    fun t ht ↦ (sol_derivs_on hLip S.hδW_pos hV_eq (hK2_on t ht)).1
  have hdy_on : ∀ t ∈ Icc 0 tStar, HasDerivAt (fun s ↦ (z s).2) (g (z t).1 (z t).2) t :=
    fun t ht ↦ (sol_derivs_on hLip S.hδW_pos hV_eq (hK2_on t ht)).2
  let w : ℝ → ℝ := fun t ↦ φ (z t).1 - (z t).2
  have hw_deriv : ∀ t ∈ Icc 0 tStar,
      HasDerivAt w (deriv φ (z t).1 * (f (z t).1 (z t).2 / ε) - g (z t).1 (z t).2) t :=
    fun t ht ↦
      ((h.differentiableAt_phi (hsub_I (hbox_on t ht).1)).hasDerivAt.comp t (hdx_on t ht)).fun_sub
        (hdy_on t ht)
  have htStar_le : tStar ≤ T_2c := by
    have hlog := approach_time_log_bound (T := tStar) (a := S.c₃ * S.mY / ε) (b := S.mG)
      (δ := (S.C₃ + 1) * S.δ₂) htStar_Ioc.1.le (by positivity) hmg
      (fun t ht ↦ (hw_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hw_deriv t (Ioo_subset_Icc_self ht))
      (by simp only [w, z, globalSolution_zero]
          linarith [(abs_le.mp (S.hland_C_phi_near (xC - S.δ₂) ⟨le_rfl, by linarith⟩)).2])
      (fun t ht ↦ (hbox_on t ht).2.2) fun t ht ↦ by
        have htI := Ioo_subset_Icc_self ht
        have hf := (S.f_ge_of_land_C_below hW_sub (hbox_on t htI).1 (hyIcc t htI)
          (by linarith [(hbox_on t htI).2.2])).1
        have hd := (S.hland_C_dphi (z t).1 (hbox_on t htI).1).1
        have hmul := mul_le_mul hd (div_le_div_of_nonneg_right hf hε.le)
          (div_nonneg (mul_nonneg hmy.le (hbox_on t htI).2.2) hε.le) (by linarith)
        have hg := (S.hland_C_g (z t).1 (hbox_on t htI).1 (z t).2 (hyIcc t htI)).1
        linarith [show S.c₃ * (S.mY * w t / ε) = S.c₃ * S.mY / ε * w t by ring]
    rwa [show 1 / (S.c₃ * S.mY / ε) = ε / (S.c₃ * S.mY) by field_simp [hc₃.ne', hmy.ne', hε.ne'],
      show S.c₃ * S.mY / ε * ((S.C₃ + 1) * S.δ₂) / S.mG = K_2c / ε by dsimp [K_2c]; ring] at hlog
  have hy_in_band : ∀ t ∈ Icc 0 tStar, φ xC - C_y2 * ε ^ ((2 : ℝ) / 3) ≤ (z t).2 ∧
      (z t).2 ≤ φ xC - (c_drop / 4) * ε ^ ((2 : ℝ) / 3) := by
    have hb := sol_drift_bds (u := fun s ↦ (z s).2) (lo := S.mG) (hi := S.MG)
      hz_cont.snd.continuousOn fun s hs ↦ by
        have hsI := Ioo_subset_Icc_self hs
        exact ⟨hdy_on s hsI, S.hland_C_g (z s).1 (hbox_on s hsI).1 (z s).2 (hyIcc s hsI)⟩
    have hlog_eq : S.MG * T_2c ≤ (c_drop / 4) * ε ^ ((2 : ℝ) / 3) := by
      dsimp [T_2c]
      rwa [show K_2c / ε = S.c₃ * S.mY * ((S.C₃ + 1) * S.δ₂) / (S.mG * ε) by dsimp [K_2c]; ring]
    intro t ht; have hbt := hb t ht; simp only [z, globalSolution_zero] at hbt
    have := mul_le_mul_of_nonneg_left (ht.2.trans htStar_le) hMg.le
    exact ⟨by nlinarith [ht.1], by linarith⟩
  have hx_ub : ∀ t ∈ Icc 0 tStar, (z t).1 ≤ xC + (C_y2 / S.c₃) * ε ^ ((2 : ℝ) / 3) := fun t ht ↦ by
    rcases le_or_gt (z t).1 xC with hle | hgt
    · linarith [(show 0 < (C_y2 / S.c₃) * ε ^ ((2 : ℝ) / 3) by positivity)]
    · have hdrop := hphi_drop ⟨by linarith, by linarith⟩ (hbox_on t ht).1 hgt.le
      have h2 := (le_div_iff₀' hc₃).mpr (by linarith [(hbox_on t ht).2.2, (hy_in_band t ht).1] :
        S.c₃ * ((z t).1 - xC) ≤ C_y2 * ε ^ ((2 : ℝ) / 3))
      linarith [show C_y2 * ε ^ ((2 : ℝ) / 3) / S.c₃ = C_y2 / S.c₃ * ε ^ ((2 : ℝ) / 3) by ring]
  have htM : tStar ∈ Icc 0 tStar := ⟨htStar_Ioc.1.le, le_rfl⟩
  have hy_end_eq : (z tStar).2 = φ (z tStar).1 := by
    have hx_gt : xC - S.δ₂ < (z tStar).1 := by
      have hm := strictMonoOn_of_deriv_pos (convex_Icc 0 tStar) hz_cont.fst.continuousOn
        fun s hs ↦ by
          rw [interior_Icc] at hs; have hsI := Ioo_subset_Icc_self hs; rw [(hdx_on s hsI).deriv]
          exact div_pos (lt_of_lt_of_le (mul_pos hmy (htStar_in s hs).2.2)
            (S.f_ge_of_land_C_below hW_sub (hbox_on s hsI).1 (hyIcc s hsI)
              (by linarith [(hbox_on s hsI).2.2])).1) hε
      simpa [z, globalSolution_zero] using hm ⟨le_rfl, htStar_Ioc.1.le⟩ htM htStar_Ioc.1
    have hy_in : |(z tStar).2 - φ xC| < (S.C₃ + 2) * S.δ₂ := abs_lt.mpr
      ⟨by nlinarith [(hy_in_band tStar htM).1],
        by linarith [(hy_in_band tStar htM).2,
          (show 0 < (c_drop / 4) * ε ^ ((2 : ℝ) / 3) by positivity),
          (show 0 < (S.C₃ + 2) * S.δ₂ by positivity)]⟩
    refine le_antisymm (by linarith [(hbox_on tStar htM).2.2]) ?_
    by_contra! hlt
    exact htStar_exit (by linarith) ⟨⟨hx_gt, lt_of_le_of_lt (hx_ub tStar htM) (by linarith)⟩,
      hy_in, sub_pos.mpr hlt⟩
  have hx_end_gt : xC < (z tStar).1 := by
    by_contra! hle
    have hdrop := hphi_drop (hbox_on tStar htM).1 ⟨by linarith, by linarith⟩ hle
    linarith [mul_nonneg hc₃.le (sub_nonneg.mpr hle), (hy_in_band tStar htM).2,
      (show 0 < (c_drop / 4) * ε ^ ((2 : ℝ) / 3) by positivity)]
  refine ⟨tStar, htStar_Ioc.1, htStar_le,
    ⟨hx_end_gt, by linarith [hx_ub tStar htM, Real.rpow_pos_of_pos hε ((2 : ℝ) / 3)]⟩,
    hy_end_eq, (hy_in_band tStar htM).1,
    fun t ht ↦ ⟨hK2_on t ht, ⟨(hbox_on t ht).1.1, hx_ub t ht⟩, abs_le.mpr
      ⟨by linarith [(hy_in_band t ht).1], by linarith [(hy_in_band t ht).2,
        (show 0 < (c_drop / 4) * ε ^ ((2 : ℝ) / 3) by positivity),
        (show 0 < C_y2 * ε ^ ((2 : ℝ) / 3) by positivity)]⟩⟩⟩

private lemma phase2d_right_return (S : OneSidedBounds h W) (hW_sub : W ⊆ I ×ˢ J)
    {C_turn C_y2 ε x_turn : ℝ} (hε : 0 < ε)
    (hε_rad : S.channelConst * ε ^ ((2 : ℝ) / 3) ≤ S.δ₀ / 2)
    (hε_turn : C_turn * ε ^ ((2 : ℝ) / 3) ≤ S.δ₀ / 2)
    (hLip : LipschitzWith L Vtilde) (hV_eq : IsSolField ε S.δW f g φ xA xm xM xC Vtilde)
    (hx_turn : x_turn ∈ Ioo xC (xC + C_turn * ε ^ ((2 : ℝ) / 3)))
    (hy_turn_lo : φ xC - C_y2 * ε ^ ((2 : ℝ) / 3) ≤ φ x_turn) :
    let A := S.channelConst
    let z := globalSolution Vtilde hLip (x_turn, φ x_turn)
    ∃ s_C > 0, s_C ≤ ((C_y2 + A) / S.mG) * ε ^ ((2 : ℝ) / 3) ∧
      (z s_C).1 = xC ∧ 0 < (z s_C).2 - φ xC ∧
      (z s_C).2 - φ xC < channelRadius A ε (-xM) (-xC) ∧
      ∀ s ∈ Ioc 0 s_C,
        z s ∈ Metric.cthickening (2 * S.δW) (singularCycleClosure φ xA xm xM xC) ∧
        (z s).1 ∈ Icc xC x_turn ∧ 0 < (z s).2 - φ (z s).1 ∧
        (z s).2 - φ (z s).1 < channelRadius A ε (-xM) (-(z s).1) ∧
        |(z s).2 - φ xC| ≤ max C_y2 A * ε ^ ((2 : ℝ) / 3) := by
  intro A z
  have hA : 0 < A := S.channelConst_pos
  obtain ⟨t_R, ht_R, _, hzR1, hinv_R, hpos_R, _, hx_anti, hy_mono⟩ :=
    S.rightChannel_traverse_of_le hW_sub hε hε_rad hLip hV_eq (x_s := x_turn) (y_s := φ x_turn)
      ⟨h.xM_lt_xC.le.trans hx_turn.1.le, by linarith [hx_turn.2]⟩ (by simp)
      (by simpa only [sub_self] using channelRadius_pos hA hε
            (by linarith [hx_turn.1, h.xM_lt_xC] : -x_turn ≤ -xM))
  have hz_cont : Continuous z := continuous_globalSolution_apply Vtilde hLip (x_turn, φ x_turn)
  obtain ⟨s_C, hs_C_Icc, hs_C_eq⟩ := intermediate_value_Icc' ht_R hz_cont.fst.continuousOn
    (by rw [hzR1]; simp only [z, globalSolution_zero]; exact ⟨h.xM_lt_xC.le, hx_turn.1.le⟩)
  dsimp only at hs_C_eq
  have hs_C_pos : 0 < s_C := hs_C_Icc.1.lt_of_ne' fun e ↦ by
    rw [e] at hs_C_eq; simp only [z, globalSolution_zero] at hs_C_eq; linarith [hx_turn.1]
  have hy_step : ∀ s ∈ Icc 0 s_C,
      z s ∈ Metric.cthickening (2 * S.δW) (singularCycleClosure φ xA xm xM xC) ∧
      (z s).1 ∈ Icc xC x_turn ∧ 0 ≤ (z s).2 - φ (z s).1 ∧
      (z s).2 - φ (z s).1 < channelRadius A ε (-xM) (-(z s).1) := fun s hs ↦ by
    have hsR : s ∈ Icc 0 t_R := ⟨hs.1, hs.2.trans hs_C_Icc.2⟩
    have hi := hinv_R s hsR
    exact ⟨hi.1, ⟨hs_C_eq ▸ hx_anti.antitoneOn hsR hs_C_Icc hs.2, hi.2.1.2⟩, hi.2.2.1, hi.2.2.2⟩
  have hy_lb : φ x_turn + S.mG * s_C ≤ (z s_C).2 := by
    simpa [z, globalSolution_zero, sub_zero] using drift_ge (u := fun s ↦ (z s).2) (c := S.mG)
      hs_C_pos.le hz_cont.snd.continuousOn fun s hs ↦ by
        have hst := hy_step s (Ioo_subset_Icc_self hs)
        have hrad := channelRadius_le hA hε (by linarith [hst.2.1.1, h.xM_lt_xC] : -(z s).1 ≤ -xM)
        have hg := (S.hright_g (z s).1 ⟨by linarith [hst.2.1.1, h.xM_lt_xC, S.hδ₀_pos],
          by linarith [hst.2.1.2, hx_turn.2]⟩ (z s).2
          (by rw [abs_of_nonneg hst.2.2.1]; linarith [hst.2.2.2])).1
        exact ⟨(sol_derivs_on hLip S.hδW_pos hV_eq hst.1).2, hg⟩
  have hC_end := hy_step s_C ⟨hs_C_pos.le, le_rfl⟩; rw [hs_C_eq] at hC_end
  have hrad_C := channelRadius_le hA hε (by linarith [h.xM_lt_xC] : -xC ≤ -xM)
  have hs_C_le : s_C ≤ ((C_y2 + A) / S.mG) * ε ^ ((2 : ℝ) / 3) := by
    have h2 := (le_div_iff₀' S.hm_g).mpr
      (by linarith [hC_end.2.2.2] : S.mG * s_C ≤ (C_y2 + A) * ε ^ ((2 : ℝ) / 3))
    linarith [show (C_y2 + A) * ε ^ ((2 : ℝ) / 3) / S.mG =
      (C_y2 + A) / S.mG * ε ^ ((2 : ℝ) / 3) by ring]
  refine ⟨s_C, hs_C_pos, hs_C_le, hs_C_eq,
    by simpa [z, hs_C_eq] using hpos_R s_C ⟨hs_C_pos, hs_C_Icc.2⟩,
    hC_end.2.2.2, fun s hs ↦ ?_⟩
  have hst := hy_step s (Ioc_subset_Icc_self hs)
  have hy_lo : φ x_turn ≤ (z s).2 := by
    simpa [z, globalSolution_zero] using
      hy_mono.monotoneOn ⟨le_rfl, ht_R⟩ ⟨hs.1.le, hs.2.trans hs_C_Icc.2⟩ hs.1.le
  have hy_hi := hy_mono.monotoneOn ⟨hs.1.le, hs.2.trans hs_C_Icc.2⟩ hs_C_Icc hs.2
  have hM1 := mul_le_mul_of_nonneg_right (le_max_left C_y2 A)
    (Real.rpow_pos_of_pos hε ((2 : ℝ) / 3)).le
  have hM2 := mul_le_mul_of_nonneg_right (le_max_right C_y2 A)
    (Real.rpow_pos_of_pos hε ((2 : ℝ) / 3)).le
  exact ⟨hst.1, hst.2.1, hpos_R s ⟨hs.1, hs.2.trans hs_C_Icc.2⟩, hst.2.2.2,
    abs_le.mpr ⟨by linarith, by linarith [hC_end.2.2.2]⟩⟩

/-- **Half-cycle fold exit, fast jump, landing, and turnaround**: starting below the lower fold
`(xm, y_m)` with `0 < φ xm - y_m < A ε^(2/3)`, the trajectory exits the fold neighborhood,
jumps horizontally across the fast field to the right branch, overshoots to a turning point
`x_turn ∈ (xC, xC + C_turn ε^(2/3))` on `y = φ x`, and enters the right-branch trapping channel
at `x = xC`, all within `O(ε^(2/3))` time and `O(ε^(2/3))` Hausdorff distance to the singular
cycle. -/
theorem halfCycle_fold_jump_turnaround (S : OneSidedBounds h W) (hW_sub : W ⊆ I ×ˢ J) :
    let A := S.channelConst
    ∃ ε₂ C_jump C_turn C_y C_H : ℝ,
      0 < ε₂ ∧ 0 < C_jump ∧ 0 < C_turn ∧ 0 < C_y ∧ 0 < C_H ∧
      ∀ ε ∈ Set.Ioo 0 ε₂,
        ∀ {Vtilde : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0} (hLip : LipschitzWith L Vtilde),
          (∀ p ∈ Metric.cthickening (3 * S.δW) (singularCycleClosure φ xA xm xM xC),
            Vtilde p = slowFastField ε f g p) →
          ∀ {y_m : ℝ}, 0 < φ xm - y_m → φ xm - y_m < A * ε ^ ((2 : ℝ) / 3) →
            let z : ℝ → ℝ × ℝ := globalSolution Vtilde hLip (xm, y_m)
            ∃ t_turn t_C : ℝ, 0 < t_turn ∧ t_turn < t_C ∧
              t_C ≤ C_jump * ε ^ ((2 : ℝ) / 3) ∧
              (∀ t ∈ Set.Icc 0 t_C,
                z t ∈ Metric.cthickening (2 * S.δW) (singularCycleClosure φ xA xm xM xC) ∧
                Metric.infDist (z t) (singularCycleClosure φ xA xm xM xC) ≤
                  C_H * ε ^ ((2 : ℝ) / 3)) ∧
              (∀ t ∈ Set.Icc 0 t_turn,
                (z t).1 ∈ Set.Icc xm (xC + C_turn * ε ^ ((2 : ℝ) / 3)) ∧
                |(z t).2 - φ xm| ≤ C_y * ε ^ ((2 : ℝ) / 3)) ∧
              ((z t_turn).1 ∈ Set.Ioo xC (xC + C_turn * ε ^ ((2 : ℝ) / 3)) ∧
                (z t_turn).2 = φ (z t_turn).1) ∧
              ((z t_C).1 = xC ∧ 0 < (z t_C).2 - φ xC ∧
                (z t_C).2 - φ xC < channelRadius A ε (-xM) (-xC)) ∧
              (∀ t ∈ Set.Ioc t_turn t_C,
                (z t).1 ∈ Set.Icc xC (z t_turn).1 ∧ 0 < (z t).2 - φ (z t).1 ∧
                (z t).2 - φ (z t).1 < channelRadius A ε (-xM) (-(z t).1) ∧
                |(z t).2 - φ xC| ≤ C_y * ε ^ ((2 : ℝ) / 3)) := by
  intro A
  have hA : 0 < A := S.channelConst_pos
  have hδ₀ := S.hδ₀_pos; have hδ₂ := S.hδ₂_pos; have hmy := S.hm_y; have hmg := S.hm_g
  have hcφ := S.hc_φ; have hc₃ := S.hc₃; have hMgall := S.hM_g_all
  have hCφ : 0 < S.Cφ := lt_of_lt_of_le hcφ S.hC_φ
  have hMy : 0 < S.MY := lt_of_lt_of_le hmy S.hMy
  have hMg : 0 < S.MG := lt_of_lt_of_le hmg S.hMg
  have hC₃ : 0 < S.C₃ := lt_of_lt_of_le hc₃ S.hC₃
  obtain ⟨hδ₁_pos, hδ₁_le, hδ₁_sq, δ_j, c_j, hδ_j, _, hc_j, hjump⟩ :=
    S.exists_bottom_jump_eff hW_sub
  set δ₁_eff := min S.δ₁ (Real.sqrt (S.δ₀ / (2 * S.Cφ)))
  have hδ₀_b := S.hδ₀_lt; simp only [lt_min_iff] at hδ₀_b
  have hδ₁_lt : xm + δ₁_eff < xC - S.δ₂ := by
    linarith [h.xm_lt_xM, h.xM_lt_xC, hδ₁_le.trans S.hδ₁_le, S.hδ₂_le, hδ₀_b.2.2.1, hδ₀_b.2.2.2]
  set C_fold := 3 * (S.mY ^ 2 * S.cφ * S.mG) ^ (-(1 : ℝ) / 3)
  have hCfold : 0 < C_fold := mul_pos (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  set C_y1 := A + S.MG * C_fold; have hCy1 : 0 < C_y1 := by positivity
  set c_drop := S.mG / (2 * Real.sqrt (S.MY ^ 2 * S.Cφ * C_y1))
  have hc_drop : 0 < c_drop := div_pos hmg (mul_pos two_pos (Real.sqrt_pos.mpr (by positivity)))
  set C_2b := (xC - S.δ₂ - (xm + δ₁_eff)) / c_j
  have hC2b : 0 < C_2b := div_pos (sub_pos.mpr hδ₁_lt) hc_j
  set C_y2 := C_y1 + c_drop / 2; have hCy2 : 0 < C_y2 := by positivity
  set C_turn := C_y2 / S.c₃ + 1; have hCturn : 0 < C_turn := by positivity
  set C_y := max C_y2 A; have hCy : 0 < C_y := lt_of_lt_of_le hCy2 (le_max_left _ _)
  set C_H := max C_turn C_y; have hCH : 0 < C_H := lt_of_lt_of_le hCturn (le_max_left _ _)
  set C_jump := C_fold + C_2b + c_drop / (4 * S.MG) + (C_y2 + A) / S.mG
  set K_2c := S.c₃ * S.mY * ((S.C₃ + 1) * S.δ₂) / S.mG
  set c_log := S.c₃ * S.mY * c_drop / (4 * S.MG)
  set r_23 : ℝ := min (min (S.δ₀ / 4 / C_y1) (δ₁_eff ^ 2 / (C_y1 / S.Cφ)))
    (min (min (δ_j / 2 / C_y2) (S.δ₂ / 2 / C_y2))
      (min (S.δ₂ / 4 / (C_y2 / S.c₃)) (min (S.δ₀ / 2 / A) (S.δ₀ / 2 / C_turn))))
  have hr23 : 0 < r_23 := by
    dsimp [r_23]; simp only [lt_min_iff]
    exact ⟨⟨by positivity, by positivity⟩,
      ⟨⟨by positivity, by positivity⟩, ⟨by positivity, ⟨by positivity, by positivity⟩⟩⟩⟩
  set ε₂ : ℝ := min 1 (min (r_23 ^ ((3 : ℝ) / 2))
    (min ((c_drop / (2 * S.MGAll * C_2b)) ^ (3 : ℕ))
      ((c_log / (6 * (1 + K_2c) ^ ((1 : ℝ) / 6))) ^ (6 : ℕ))))
  have hK2c : 0 < K_2c := by dsimp [K_2c]; positivity
  have hcl : 0 < c_log := by dsimp [c_log]; positivity
  have hε₂ : 0 < ε₂ := by
    dsimp [ε₂]; simp only [lt_min_iff]
    exact ⟨one_pos, Real.rpow_pos_of_pos hr23 _, by positivity,
      pow_pos (div_pos hcl (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by linarith) _))) 6⟩
  refine ⟨ε₂, C_jump, C_turn, C_y, C_H, hε₂, by dsimp [C_jump]; positivity, hCturn, hCy, hCH,
    fun ε hε Vtilde L hLip hV_eq y_m hym_pos hym_lt ↦ ?_⟩
  intro z
  have hε1 := hε.1
  have hεb := hε.2.le; dsimp only [ε₂] at hεb; simp only [le_min_iff] at hεb
  have hε23 : ε ^ ((2 : ℝ) / 3) ≤ r_23 :=
    (Real.rpow_le_rpow hε1.le hεb.2.1 (by norm_num)).trans_eq
      (by rw [← Real.rpow_mul hr23.le]; norm_num)
  have hr := hε23; dsimp only [r_23] at hr; simp only [le_min_iff] at hr
  have hε_drift : S.MGAll * C_2b * ε ≤ (c_drop / 2) * ε ^ ((2 : ℝ) / 3) := by
    have h13 := rpow_inv_nat_le (n := 3) (by norm_num) hε1 (by positivity) hεb.2.2.1
    have hsp : ε = ε ^ ((1 : ℝ) / 3) * ε ^ ((2 : ℝ) / 3) := by rw [← Real.rpow_add hε1]; norm_num
    have hm : S.MGAll * C_2b * ε ^ ((1 : ℝ) / 3) ≤ c_drop / 2 :=
      (mul_le_mul_of_nonneg_left h13 (by positivity)).trans_eq
        (by field_simp [hMgall.ne', hC2b.ne'])
    conv_lhs => rw [hsp, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hm (Real.rpow_pos_of_pos hε1 _).le
  have hε_log : S.MG * ((ε / (S.c₃ * S.mY)) *
      Real.log (1 + S.c₃ * S.mY * ((S.C₃ + 1) * S.δ₂) / (S.mG * ε))) ≤
      (c_drop / 4) * ε ^ ((2 : ℝ) / 3) := by
    have hlog := eps_log_le_rpow hK2c hcl hε1 hεb.1 hεb.2.2.2
    rw [show S.c₃ * S.mY * ((S.C₃ + 1) * S.δ₂) / (S.mG * ε) = K_2c / ε by dsimp [K_2c]; ring]
    have hm := mul_le_mul_of_nonneg_left hlog (div_pos hMg (mul_pos hc₃ hmy)).le
    have hR : S.MG / (S.c₃ * S.mY) * (c_log * ε ^ ((2 : ℝ) / 3)) =
        c_drop / 4 * ε ^ ((2 : ℝ) / 3) := by
      dsimp [c_log]; field_simp [hc₃.ne', hmy.ne', hMg.ne']
    linarith [show S.MG / (S.c₃ * S.mY) * (ε * Real.log (1 + K_2c / ε)) =
      S.MG * (ε / (S.c₃ * S.mY) * Real.log (1 + K_2c / ε)) by ring]
  obtain ⟨t₁, ht₁_pos, ht₁_le, hx₁_eq, hy₁_lo, hy₁_hi, h2a_on⟩ := phase2a_fold_exit S hW_sub
    hδ₁_pos hδ₁_le hδ₁_sq hA hε1 hLip hV_eq hym_pos hym_lt
    (lt_of_le_of_lt (mul_rpow_two_thirds_le hCy1 hr.1.1) (by linarith))
    (mul_rpow_two_thirds_le (by positivity) hr.1.2)
  set y₁ := (z t₁).2
  have hz_s1 : ∀ s, globalSolution Vtilde hLip (xm + δ₁_eff, y₁) s = z (t₁ + s) := fun s ↦ by
    rw [show (xm + δ₁_eff, y₁) = z t₁ from Prod.ext hx₁_eq.symm rfl, ← globalSolution_add]
  obtain ⟨Δt₂, hΔt₂_pos, hΔt₂_le, hx₂_eq, hy₂_lo, hy₂_hi, h2b_on⟩ := phase2b_bottom_jump S
    hδ₁_lt hc_j hjump hc_drop hε1 hLip hV_eq hy₁_lo hy₁_hi hε_drift
    (lt_of_le_of_lt (mul_rpow_two_thirds_le hCy2 hr.2.1.1) (half_lt_self hδ_j))
  set t₂ := t₁ + Δt₂; set y₂ := (z t₂).2
  have hx₂_z : (z t₂).1 = xC - S.δ₂ := by rw [← hz_s1 Δt₂]; exact hx₂_eq
  have hy₂_z : (globalSolution Vtilde hLip (xm + δ₁_eff, y₁) Δt₂).2 = y₂ := by rw [hz_s1 Δt₂]
  have hz_s2 : ∀ s, globalSolution Vtilde hLip (xC - S.δ₂, y₂) s = z (t₂ + s) := fun s ↦ by
    rw [show (xC - S.δ₂, y₂) = z t₂ from Prod.ext hx₂_z.symm rfl, ← globalSolution_add]
  obtain ⟨Δt₃, hΔt₃_pos, hΔt₃_le, hx_turn_Ioo, hy_turn_eq, hy_turn_lo, h2c_on⟩ :=
    phase2c_landing_turnaround S hW_sub hc_drop hCy2 hε1 hLip hV_eq (y₂ := y₂)
      (by rw [h.anchor_right, ← hy₂_z]; exact hy₂_lo)
      (by rw [h.anchor_right, ← hy₂_z]; exact hy₂_hi)
      (lt_of_le_of_lt (mul_rpow_two_thirds_le hCy2 hr.2.1.2) (half_lt_self hδ₂))
      (lt_of_le_of_lt (mul_rpow_two_thirds_le (by positivity) hr.2.2.1) (by linarith)) hε_log
  set t_turn := t₂ + Δt₃; set x_turn := (z t_turn).1
  have hx_turn_z : x_turn ∈ Ioo xC (xC + C_turn * ε ^ ((2 : ℝ) / 3)) := by
    simpa [x_turn, t_turn, ← hz_s2 Δt₃, C_turn] using hx_turn_Ioo
  have hy_turn_z : (z t_turn).2 = φ x_turn := by
    simpa [x_turn, t_turn, ← hz_s2 Δt₃] using hy_turn_eq
  have hz_s3 : ∀ s, globalSolution Vtilde hLip (x_turn, φ x_turn) s = z (t_turn + s) := fun s ↦ by
    rw [show (x_turn, φ x_turn) = z t_turn from Prod.ext rfl hy_turn_z.symm, ← globalSolution_add]
  obtain ⟨s_C, hs_C_pos, hs_C_le, hxC_eq, hyC_pos, hyC_lt, h2d_on⟩ := phase2d_right_return S hW_sub
    hε1 (mul_rpow_two_thirds_le hA hr.2.2.2.1) (mul_rpow_two_thirds_le hCturn hr.2.2.2.2)
    hLip hV_eq hx_turn_z (by rw [← hy_turn_z]; simpa [t_turn, ← hz_s2 Δt₃] using hy_turn_lo)
  set t_C := t_turn + s_C; set K := singularCycleClosure φ xA xm xM xC
  have hε_23 : ε ≤ ε ^ ((2 : ℝ) / 3) := by
    conv_lhs => rw [← Real.rpow_one ε]
    exact Real.rpow_le_rpow_of_exponent_ge hε1 hεb.1 (by norm_num)
  have hΔt₃_23 : Δt₃ ≤ (c_drop / (4 * S.MG)) * ε ^ ((2 : ℝ) / 3) := by
    have h1 : S.MG * Δt₃ ≤ (c_drop / 4) * ε ^ ((2 : ℝ) / 3) :=
      (mul_le_mul_of_nonneg_left hΔt₃_le hMg.le).trans (by
        rw [show K_2c / ε = S.c₃ * S.mY * ((S.C₃ + 1) * S.δ₂) / (S.mG * ε) by dsimp [K_2c]; ring]
        exact hε_log)
    linarith [(le_div_iff₀' hMg).mpr h1,
      show c_drop / 4 * ε ^ ((2 : ℝ) / 3) / S.MG =
        c_drop / (4 * S.MG) * ε ^ ((2 : ℝ) / 3) by ring]
  have hinf_seg : ∀ p : ℝ × ℝ, p.1 ∈ Icc xm xC → |p.2 - φ xm| ≤ C_y * ε ^ ((2 : ℝ) / 3) →
      Metric.infDist p K ≤ C_H * ε ^ ((2 : ℝ) / 3) := fun p hp1 hp2 ↦
    (Metric.infDist_le_dist_of_mem (Or.inl (Or.inl (Or.inr ⟨hp1, rfl⟩)) : (p.1, φ xm) ∈ K)).trans
      (by rw [Prod.dist_eq, dist_self, Real.dist_eq]
          exact max_le (by positivity) (hp2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Real.rpow_pos_of_pos hε1 _).le)))
  have hinf_xC : ∀ p : ℝ × ℝ, p.1 ∈ Icc xC (xC + C_turn * ε ^ ((2 : ℝ) / 3)) →
      |p.2 - φ xC| ≤ C_y * ε ^ ((2 : ℝ) / 3) → Metric.infDist p K ≤ C_H * ε ^ ((2 : ℝ) / 3) :=
    fun p hp1 hp2 ↦ (Metric.infDist_le_dist_of_mem
      (Or.inl (Or.inr ⟨⟨h.xM_lt_xC.le, le_rfl⟩, rfl⟩) : (xC, φ xC) ∈ K)).trans (by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hp1.1)]
        exact max_le ((by linarith [hp1.2] : p.1 - xC ≤ C_turn * ε ^ ((2 : ℝ) / 3)).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos hε1 _).le))
          (hp2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Real.rpow_pos_of_pos hε1 _).le)))
  have h_on_turn : ∀ t ∈ Icc 0 t_turn, z t ∈ Metric.cthickening (2 * S.δW) K ∧
      (z t).1 ∈ Icc xm (xC + C_turn * ε ^ ((2 : ℝ) / 3)) ∧
      |(z t).2 - φ xm| ≤ C_y * ε ^ ((2 : ℝ) / 3) ∧
      Metric.infDist (z t) K ≤ C_H * ε ^ ((2 : ℝ) / 3) := fun t ht ↦ by
    rcases le_or_gt t t₁ with hle1 | hgt1
    · have h2a := h2a_on t ⟨ht.1, hle1⟩
      have hyb : |(z t).2 - φ xm| ≤ C_y * ε ^ ((2 : ℝ) / 3) := by
        rw [abs_sub_comm, abs_of_pos h2a.2.2.1]
        exact h2a.2.2.2.trans (mul_le_mul_of_nonneg_right
          ((by dsimp [C_y2]; linarith : C_y1 ≤ C_y2).trans (le_max_left _ _))
          (Real.rpow_pos_of_pos hε1 _).le)
      exact ⟨h2a.1, ⟨h2a.2.1.1, by linarith [h2a.2.1.2, hδ₁_lt,
          show 0 < C_turn * ε ^ ((2 : ℝ) / 3) by positivity]⟩,
        hyb, hinf_seg (z t) ⟨h2a.2.1.1, by linarith [h2a.2.1.2, hδ₁_lt]⟩ hyb⟩
    · rcases le_or_gt t t₂ with hle2 | hgt2
      · have h2b := h2b_on (t - t₁) ⟨by linarith, by linarith⟩
        rw [hz_s1 (t - t₁), add_sub_cancel] at h2b
        have hyb := h2b.2.2.trans (mul_le_mul_of_nonneg_right (le_max_left C_y2 A)
          (Real.rpow_pos_of_pos hε1 _).le)
        have hxI : (z t).1 ∈ Icc xm xC := ⟨by linarith [h2b.2.1.1], by linarith [h2b.2.1.2]⟩
        exact ⟨h2b.1,
          ⟨hxI.1, by linarith [hxI.2, show 0 < C_turn * ε ^ ((2 : ℝ) / 3) by positivity]⟩,
          hyb, hinf_seg (z t) hxI hyb⟩
      · have h2c := h2c_on (t - t₂) ⟨by linarith, by linarith [ht.2]⟩
        rw [hz_s2 (t - t₂), add_sub_cancel] at h2c
        have hyb_xC := h2c.2.2.trans (mul_le_mul_of_nonneg_right (le_max_left C_y2 A)
          (Real.rpow_pos_of_pos hε1 _).le)
        have hyb_xm : |(z t).2 - φ xm| ≤ C_y * ε ^ ((2 : ℝ) / 3) := by rwa [← h.anchor_right]
        have hx_lo : xm ≤ (z t).1 := by linarith [h2c.2.1.1, hδ₁_lt]
        have hx_hi : (z t).1 ≤ xC + C_turn * ε ^ ((2 : ℝ) / 3) := by
          dsimp [C_turn]; linarith [h2c.2.1.2, Real.rpow_pos_of_pos hε1 ((2 : ℝ) / 3)]
        exact ⟨h2c.1, ⟨hx_lo, hx_hi⟩, hyb_xm, (le_or_gt (z t).1 xC).elim
          (fun hleC ↦ hinf_seg (z t) ⟨hx_lo, hleC⟩ hyb_xm)
          (fun hgtC ↦ hinf_xC (z t) ⟨hgtC.le, hx_hi⟩ hyb_xC)⟩
  refine ⟨t_turn, t_C, by linarith, by linarith, ?_,
    fun t ht ↦ (le_or_gt t t_turn).elim
      (fun hle ↦ ⟨(h_on_turn t ⟨ht.1, hle⟩).1, (h_on_turn t ⟨ht.1, hle⟩).2.2.2⟩)
      (fun hgt ↦ by
        have h2d := h2d_on (t - t_turn) ⟨by linarith, by linarith [ht.2]⟩
        rw [hz_s3 (t - t_turn), add_sub_cancel] at h2d
        exact ⟨h2d.1, hinf_xC (z t) ⟨h2d.2.1.1, h2d.2.1.2.trans hx_turn_z.2.le⟩ h2d.2.2.2.2⟩),
    fun t ht ↦ ⟨(h_on_turn t ht).2.1, (h_on_turn t ht).2.2.1⟩, ⟨hx_turn_z, hy_turn_z⟩,
    ⟨by simpa [t_C, ← hz_s3 s_C] using hxC_eq, by simpa [t_C, ← hz_s3 s_C] using hyC_pos,
      by simpa [t_C, ← hz_s3 s_C] using hyC_lt⟩, fun t ht ↦ by
        have h2d := h2d_on (t - t_turn) ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [hz_s3 (t - t_turn), add_sub_cancel] at h2d
        exact ⟨h2d.2.1, h2d.2.2.1, h2d.2.2.2.1, h2d.2.2.2.2⟩⟩
  have h1 : t₁ ≤ C_fold * ε ^ ((2 : ℝ) / 3) := ht₁_le
  have h2b := hΔt₂_le.trans (mul_le_mul_of_nonneg_left hε_23 hC2b.le)
  have h4 : s_C ≤ ((C_y2 + A) / S.mG) * ε ^ ((2 : ℝ) / 3) := hs_C_le
  have hsum : C_jump * ε ^ ((2 : ℝ) / 3) = C_fold * ε ^ ((2 : ℝ) / 3) +
      C_2b * ε ^ ((2 : ℝ) / 3) + (c_drop / (4 * S.MG)) * ε ^ ((2 : ℝ) / 3) +
      ((C_y2 + A) / S.mG) * ε ^ ((2 : ℝ) / 3) := by dsimp [C_jump]; ring
  dsimp [t_C, t_turn, t₂]; linarith

end HalfCycleJump

/-! ## 3. Reflected Top Half-Cycle Corollary -/

section TopHalfCycle

variable {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {xA xm xM xC : ℝ}
  {h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC} {W : Set (ℝ × ℝ)}

/-- **Top half-cycle fold exit, fast jump, landing, and turnaround**: reflected counterpart of
`PaperLib.ODE.halfCycle_fold_jump_turnaround` starting above the upper fold `(xM, y_M)` and entering
the
left-branch trapping channel at `x = xA`. -/
theorem halfCycle_top_fold_jump_turnaround (B : RelaxationBounds h W) (hW_sub : W ⊆ I ×ˢ J) :
    let A := B.toLeftOneSided.channelConst
    ∃ ε₂ C_jump C_turn C_y C_H : ℝ,
      0 < ε₂ ∧ 0 < C_jump ∧ 0 < C_turn ∧ 0 < C_y ∧ 0 < C_H ∧
      ∀ ε ∈ Set.Ioo 0 ε₂,
        ∀ {Vtilde : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0} (hLip : LipschitzWith L Vtilde),
          (∀ p ∈ Metric.cthickening (3 * B.δW) (singularCycleClosure φ xA xm xM xC),
            Vtilde p = slowFastField ε f g p) →
          ∀ {y_M : ℝ}, 0 < y_M - φ xM → y_M - φ xM < A * ε ^ ((2 : ℝ) / 3) →
            let z : ℝ → ℝ × ℝ := globalSolution Vtilde hLip (xM, y_M)
            ∃ t_turn t_A : ℝ, 0 < t_turn ∧ t_turn < t_A ∧
              t_A ≤ C_jump * ε ^ ((2 : ℝ) / 3) ∧
              (∀ t ∈ Set.Icc 0 t_A,
                z t ∈ Metric.cthickening (2 * B.δW) (singularCycleClosure φ xA xm xM xC) ∧
                Metric.infDist (z t) (singularCycleClosure φ xA xm xM xC) ≤
                  C_H * ε ^ ((2 : ℝ) / 3)) ∧
              (∀ t ∈ Set.Icc 0 t_turn,
                (z t).1 ∈ Set.Icc (xA - C_turn * ε ^ ((2 : ℝ) / 3)) xM ∧
                |(z t).2 - φ xM| ≤ C_y * ε ^ ((2 : ℝ) / 3)) ∧
              ((z t_turn).1 ∈ Set.Ioo (xA - C_turn * ε ^ ((2 : ℝ) / 3)) xA ∧
                (z t_turn).2 = φ (z t_turn).1) ∧
              ((z t_A).1 = xA ∧ 0 < φ xA - (z t_A).2 ∧
                φ xA - (z t_A).2 < channelRadius A ε xm xA) ∧
              (∀ t ∈ Set.Ioc t_turn t_A,
                (z t).1 ∈ Set.Icc (z t_turn).1 xA ∧ 0 < φ (z t).1 - (z t).2 ∧
                φ (z t).1 - (z t).2 < channelRadius A ε xm (z t).1 ∧
                |(z t).2 - φ xA| ≤ C_y * ε ^ ((2 : ℝ) / 3)) := by
  intro A
  obtain ⟨ε₂, C_jump, C_turn, C_y, C_H, hε₂, hCj, hCt, hCy, hCH, hmain⟩ :=
    halfCycle_fold_jump_turnaround B.toRightOneSided (fun _ hp ↦ ⟨(hW_sub hp).1, (hW_sub hp).2⟩)
  refine ⟨ε₂, C_jump, C_turn, C_y, C_H, hε₂, hCj, hCt, hCy, hCH,
    fun ε hε Vtilde L hLip hV_eq y_M hyM_pos hyM_lt ↦ ?_⟩
  let Vref : ℝ × ℝ → ℝ × ℝ := fun q ↦ -Vtilde (-q)
  have hLipRef : LipschitzWith L Vref := lipschitzWith_reflect hLip
  have href : ∀ t, globalSolution Vref hLipRef (-xM, -y_M) t =
      -globalSolution Vtilde hLip (xM, y_M) t :=
    fun t ↦ globalSolution_reflect hLip hLipRef (fun _ ↦ rfl) (xM, y_M) t
  obtain ⟨t_turn, t_A, ht1, ht2, ht_le, hK_inf, h_turn, h_at_turn, h_at_A, h_after⟩ :=
    hmain ε hε hLipRef
      (by simpa only [RelaxationBounds.toRightOneSided_δW] using reflect_field_eq hV_eq)
      (y_m := -y_M) (by simp only [neg_neg]; linarith)
      (by simp only [neg_neg, B.toRightOneSided_channelConst]; linarith)
  simp only [href, B.toRightOneSided_channelConst, B.toRightOneSided_δW,
    singularCycleClosure_reflect, cthickening_preimage_neg', infDist_neg_preimage_neg, mem_preimage,
    Prod.fst_neg, Prod.snd_neg, neg_neg] at hK_inf h_turn h_at_turn h_at_A h_after
  refine ⟨t_turn, t_A, ht1, ht2, ht_le, hK_inf, fun t ht ↦ ?_,
    ⟨⟨by linarith [h_at_turn.1.2], by linarith [h_at_turn.1.1]⟩, by linarith [h_at_turn.2]⟩,
    ⟨by linarith [h_at_A.1], by linarith [h_at_A.2.1], by linarith [h_at_A.2.2]⟩, fun t ht ↦ ?_⟩
  · have h1 := h_turn t ht
    refine ⟨⟨by linarith [h1.1.2], by linarith [h1.1.1]⟩, ?_⟩
    simpa only [show -(globalSolution Vtilde hLip (xM, y_M) t).2 - -φ xM =
      -((globalSolution Vtilde hLip (xM, y_M) t).2 - φ xM) by ring, abs_neg] using h1.2
  · have h1 := h_after t ht
    refine ⟨⟨by linarith [h1.1.2], by linarith [h1.1.1]⟩, by linarith [h1.2.1],
      by linarith [h1.2.2.1], ?_⟩
    simpa only [show -(globalSolution Vtilde hLip (xM, y_M) t).2 - -φ xA =
      -((globalSolution Vtilde hLip (xM, y_M) t).2 - φ xA) by ring, abs_neg] using h1.2.2.2

end TopHalfCycle

end PaperLib.ODE
