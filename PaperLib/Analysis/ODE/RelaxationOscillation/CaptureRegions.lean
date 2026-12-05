/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.RelaxationOscillation.Geometry
public import TauCeti.Analysis.ODE.GlobalSolution

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# One-Sided Capture Regions for Planar Relaxation Oscillators

Trapping-box hitting lemmas, reflection-symmetric geometric capture bundles
(`PaperLib.ODE.CaptureBounds`,
`PaperLib.ODE.SectionParams`), forward-capture combinators (`PaperLib.ODE.Captures`), and one-sided
region capture
theorems for domain-localized planar slow-fast relaxation oscillators
`ODE.IsRelaxationOscillatorOn`, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `PaperLib.ODE.exists_first_hit_in_trapping_box`: multi-barrier first-hitting theorem on `[0, T]`.
- `PaperLib.ODE.CaptureBounds`, `PaperLib.ODE.SectionParams`: reflection-symmetric capture bounds
  and section scales.
- `PaperLib.ODE.Captures`: forward-trajectory capture predicate with composition and reflection
  combinators.
- `PaperLib.ODE.capture_upper_left_tube_to_section`: upper-left branch tube → left Poincaré section.
- `PaperLib.ODE.capture_landing_box_to_lower_right_tube`: landing box near `xC` → lower-right tube.
- `PaperLib.ODE.capture_bottom_jump_strip_to_landing_box`: bottom fast-jump strip → landing box near
  `xC`.
-/

public section

open Filter Metric Set Topology
open scoped NNReal

open ODE

namespace PaperLib.ODE

/-! ## 1. Reflection Equivariance, Comparison Helpers, and Trapping-Box Hitting Lemma -/

section Helpers

private lemma infEDist_preimage_neg {K : Set (ℝ × ℝ)} (p : ℝ × ℝ) :
    Metric.infEDist p (Neg.neg ⁻¹' K) = Metric.infEDist (-p) K := by
  simp only [Metric.infEDist]
  exact le_antisymm
    (le_iInf fun q ↦ le_iInf fun hq ↦
      iInf_le_of_le (-q) (iInf_le_of_le (by simpa using hq) (by rw [← edist_neg_neg, neg_neg])))
    (le_iInf fun q ↦ le_iInf fun hq ↦
      iInf_le_of_le (-q) (iInf_le_of_le hq (by rw [← edist_neg_neg, neg_neg, neg_neg])))

private lemma cthickening_preimage_neg {K : Set (ℝ × ℝ)} (r : ℝ) :
    Metric.cthickening r (Neg.neg ⁻¹' K) = Neg.neg ⁻¹' Metric.cthickening r K := by
  ext p; simp only [Metric.mem_cthickening_iff, mem_preimage, infEDist_preimage_neg]

private lemma lipschitzWith_reflect {V : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0} (hLip : LipschitzWith L V) :
    LipschitzWith L (fun p ↦ -V (-p)) := fun p q ↦ by
  rw [edist_neg_neg]; simpa only [edist_neg_neg] using hLip (-p) (-q)

private lemma globalSolution_neg_conj {V : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0} (hLip : LipschitzWith L V)
    (p₀ : ℝ × ℝ) (t : ℝ) :
    globalSolution (fun p ↦ -V (-p)) (lipschitzWith_reflect hLip) (-p₀) t =
      -globalSolution V hLip p₀ t := by
  let γ : ℝ → ℝ × ℝ := fun s ↦ -globalSolution V hLip p₀ s
  have hγ : ∀ s, HasDerivAt γ (-V (-γ s)) s := fun s ↦ by
    simpa [γ, neg_neg] using (hasDerivAt_globalSolution V hLip p₀ s).fun_neg
  have heq := eq_globalSolution (fun p ↦ -V (-p)) (lipschitzWith_reflect hLip) hγ
  rw [show γ 0 = -p₀ by simp [γ, globalSolution_zero]] at heq; exact (congrFun heq t).symm

/-- A continuous function on `[a, b]` with nonnegative derivative on `(a, b)` is monotone on
`[a, b]`. -/
lemma mono_Icc_of_hasDerivAt {g g' : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn g (Icc a b))
    (hd : ∀ s ∈ Ioo a b, HasDerivAt g (g' s) s) (hnn : ∀ s ∈ Ioo a b, 0 ≤ g' s) :
    MonotoneOn g (Icc a b) :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b) hc
    (fun s hs ↦ by rw [interior_Icc] at hs; exact (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by rw [interior_Icc] at hs; rw [(hd s hs).deriv]; exact hnn s hs)

/-- A continuous function on `[a, b]` with nonpositive derivative on `(a, b)` is antitone on
`[a, b]`. -/
lemma anti_Icc_of_hasDerivAt {g g' : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn g (Icc a b))
    (hd : ∀ s ∈ Ioo a b, HasDerivAt g (g' s) s) (hnp : ∀ s ∈ Ioo a b, g' s ≤ 0) :
    AntitoneOn g (Icc a b) :=
  antitoneOn_of_deriv_nonpos (convex_Icc a b) hc
    (fun s hs ↦ by rw [interior_Icc] at hs; exact (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by rw [interior_Icc] at hs; rw [(hd s hs).deriv]; exact hnp s hs)

private lemma le_sub_mul_of_deriv_le_neg {u u' : ℝ → ℝ} {T m : ℝ} (hT : 0 ≤ T)
    (hc : ContinuousOn u (Icc 0 T)) (hd : ∀ s ∈ Ioo 0 T, HasDerivAt u (u' s) s)
    (hle : ∀ s ∈ Ioo 0 T, u' s ≤ -m) : u T ≤ u 0 - m * T := by
  linarith [anti_Icc_of_hasDerivAt (g := fun s ↦ u s + m * s)
    (hc.add (continuousOn_const.mul continuousOn_id))
    (fun s hs ↦ (hd s hs).fun_add ((hasDerivAt_id' s).const_mul m))
    (fun s hs ↦ by linarith [hle s hs]) ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT]

private lemma add_mul_le_of_deriv_ge {u u' : ℝ → ℝ} {T m : ℝ} (hT : 0 ≤ T)
    (hc : ContinuousOn u (Icc 0 T)) (hd : ∀ s ∈ Ioo 0 T, HasDerivAt u (u' s) s)
    (hge : ∀ s ∈ Ioo 0 T, m ≤ u' s) : u 0 + m * T ≤ u T := by
  linarith [mono_Icc_of_hasDerivAt (g := fun s ↦ u s - m * s)
    (hc.sub (continuousOn_const.mul continuousOn_id))
    (fun s hs ↦ (hd s hs).fun_sub ((hasDerivAt_id' s).const_mul m))
    (fun s hs ↦ by linarith [hge s hs]) ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT]

private lemma hasDerivAt_upper_drift {u : ℝ → ℝ} {d s c M r : ℝ} (hu : HasDerivAt u d s) :
    HasDerivAt (fun t ↦ c + M * t + r - u t) (M - d) s := by
  convert (((hasDerivAt_const s c).fun_add ((hasDerivAt_id' s).const_mul M)).fun_add
    (hasDerivAt_const s r)).fun_sub hu using 1; ring

private lemma hasDerivAt_lower_drift {u : ℝ → ℝ} {d s c M r : ℝ} (hu : HasDerivAt u d s) :
    HasDerivAt (fun t ↦ u t - (c - M * t - r)) (d + M) s := by
  convert hu.fun_sub (((hasDerivAt_const s c).fun_sub ((hasDerivAt_id' s).const_mul M)).fun_sub
    (hasDerivAt_const s r)) using 1; ring

private lemma eventually_pos_right_of_hasDerivAt_pos {u : ℝ → ℝ} {d : ℝ}
    (h0 : u 0 = 0) (hd : HasDerivAt u d 0) (hd_pos : 0 < d) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < u t := by
  filter_upwards [hd.tendsto_slope_zero_right (Ioi_mem_nhds hd_pos),
    self_mem_nhdsWithin] with t ht htp
  simp only [mem_preimage, mem_Ioi, smul_eq_mul, zero_add, h0, sub_zero] at ht htp
  have hmul : 0 < t * (t⁻¹ * u t) := mul_pos htp ht
  rwa [mul_inv_cancel_left₀ (ne_of_gt htp)] at hmul

private lemma log_time_small {a₀ K B : ℝ} (ha₀ : 0 < a₀) (hK : 0 < K) (hB : 0 < B) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, (ε / a₀) * Real.log (1 + K / ε) + ε ≤ B := by
  set M : ℝ := 2 * Real.sqrt (1 + K) + a₀
  have hM : 0 < M := by positivity
  refine ⟨min 1 ((a₀ * B / (2 * M)) ^ 2), lt_min one_pos (by positivity), fun ε hε ↦ ?_⟩
  have hε1 : ε ≤ 1 := hε.2.le.trans (min_le_left _ _)
  have h1K : 0 < 1 + K / ε := by have := hε.1; positivity
  have hlog : Real.log (1 + K / ε) ≤ 2 * Real.sqrt (1 + K / ε) := by
    linarith [Real.log_sqrt h1K.le, Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr h1K)]
  have hprod : ε * Real.sqrt (1 + K / ε) ≤ Real.sqrt (1 + K) * Real.sqrt ε := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt h1K.le, Real.sq_sqrt (by linarith), Real.sq_sqrt hε.1.le,
      show ε ^ 2 * (1 + K / ε) = ε ^ 2 + K * ε by field_simp [hε.1.ne']]; nlinarith [hε.1]
  have hε_sq : ε ≤ Real.sqrt ε :=
    le_of_sq_le_sq (by rw [Real.sq_sqrt hε.1.le]; nlinarith [hε.1]) (Real.sqrt_nonneg _)
  have hrt : Real.sqrt ε ≤ a₀ * B / (2 * M) := by
    simpa [Real.sqrt_sq (by positivity : 0 ≤ a₀ * B / (2 * M))] using
      Real.sqrt_le_sqrt (hε.2.le.trans (min_le_right _ _))
  have h1 : (ε / a₀) * Real.log (1 + K / ε) ≤ (2 * Real.sqrt (1 + K) / a₀) * Real.sqrt ε := by
    have ha := mul_le_mul_of_nonneg_left hlog (div_nonneg hε.1.le ha₀.le)
    have hb := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 2 / a₀)
    linarith [show (ε / a₀) * (2 * Real.sqrt (1 + K / ε)) = (2 / a₀) * (ε * Real.sqrt (1 + K / ε))
      by ring, show (2 / a₀) * (Real.sqrt (1 + K) * Real.sqrt ε) =
      (2 * Real.sqrt (1 + K) / a₀) * Real.sqrt ε by ring]
  have h2 : (M / a₀) * Real.sqrt ε ≤ B / 2 := by
    simpa [show (M / a₀) * (a₀ * B / (2 * M)) = B / 2 by field_simp [ha₀.ne', hM.ne']] using
      mul_le_mul_of_nonneg_left hrt (div_nonneg hM.le ha₀.le)
  have h3 : (M / a₀) * Real.sqrt ε = (2 * Real.sqrt (1 + K) / a₀) * Real.sqrt ε + Real.sqrt ε := by
    dsimp [M]; field_simp [ha₀.ne']
  linarith

private lemma log_time_pos {a₀ K ε : ℝ} (ha₀ : 0 < a₀) (hK : 0 < K) (hε : 0 < ε) :
    0 < (ε / a₀) * Real.log (1 + K / ε) + ε := by
  have hlog : 0 ≤ Real.log (1 + K / ε) := Real.log_nonneg (by linarith [div_pos hK hε])
  linarith [mul_nonneg (div_nonneg hε.le ha₀.le) hlog]

private lemma not_all_nonneg_of_approach_ineq {a₀ b δ ε : ℝ} (ha₀ : 0 < a₀) (hb : 0 < b)
    (hδ : 0 < δ) (hε : 0 < ε) {u u' : ℝ → ℝ} (hc : Continuous u) (hu0 : u 0 ≤ δ)
    (hnn : ∀ s ∈ Icc 0 ((ε / a₀) * Real.log (1 + a₀ * δ / b / ε) + ε), 0 ≤ u s)
    (hd : ∀ s ∈ Ioo 0 ((ε / a₀) * Real.log (1 + a₀ * δ / b / ε) + ε), HasDerivAt u (u' s) s)
    (hineq : ∀ s ∈ Ioo 0 ((ε / a₀) * Real.log (1 + a₀ * δ / b / ε) + ε),
      u' s ≤ -((a₀ / ε) * u s + b)) : False := by
  set T : ℝ := (ε / a₀) * Real.log (1 + a₀ * δ / b / ε) + ε
  have hbd := approach_time_log_bound (T := T) (a := a₀ / ε) (b := b) (δ := δ)
    (log_time_pos ha₀ (div_pos (mul_pos ha₀ hδ) hb) hε).le (div_pos ha₀ hε) hb
    hc.continuousOn hd hu0 hnn hineq
  have heq : 1 / (a₀ / ε) * Real.log (1 + a₀ / ε * δ / b) = T - ε := by
    dsimp [T]; rw [one_div_div, show a₀ / ε * δ / b = a₀ * δ / b / ε by ring]; ring
  linarith

/-- Universal multi-barrier first-hitting theorem on `[0, T]`: if `ψ` and all barriers `hb i`
start nonnegative at `0`, every barrier `hb i` has strictly positive derivative whenever it
vanishes along a valid prefix, and `ψ` cannot remain strictly positive together with all barriers
nonnegative on `[0, T]`, then there is a first hitting time `t_hit ∈ [0, T]` with `ψ t_hit = 0`
along which `ψ` and every barrier remain nonnegative. -/
theorem exists_first_hit_in_trapping_box {k : ℕ} {T : ℝ} (hT : 0 < T)
    {ψ : ℝ → ℝ} {hb : Fin k → ℝ → ℝ} (hψ_cont : Continuous ψ) (hh_cont : ∀ i, Continuous (hb i))
    (hψ0 : 0 ≤ ψ 0) (hh0 : ∀ i, 0 ≤ hb i 0)
    (hinward : ∀ t ∈ Icc 0 T, (∀ s ∈ Icc 0 t, 0 ≤ ψ s ∧ ∀ i, 0 ≤ hb i s) →
      ∀ i, ∃ d, HasDerivAt (hb i) d t ∧ (hb i t = 0 → 0 < d))
    (hno_full : ¬ (∀ s ∈ Icc 0 T, 0 < ψ s ∧ ∀ i, 0 ≤ hb i s)) :
    ∃ t_hit ∈ Icc 0 T, ψ t_hit = 0 ∧ (∀ s ∈ Icc 0 t_hit, 0 ≤ ψ s ∧ ∀ i, 0 ≤ hb i s) := by
  rcases hψ0.eq_or_lt with h0 | hψ0
  · exact ⟨0, ⟨le_rfl, hT.le⟩, h0.symm, fun s hs ↦ by
      rw [le_antisymm hs.2 hs.1]; exact ⟨h0.le, hh0⟩⟩
  have hh0_s : ∀ i, hb i 0 = 0 → ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < hb i t := fun i h0 ↦ by
    obtain ⟨d, hd, hp⟩ := hinward 0 ⟨le_rfl, hT.le⟩
      (fun s hs ↦ by rw [le_antisymm hs.2 hs.1]; exact ⟨hψ0.le, hh0⟩) i
    exact eventually_pos_right_of_hasDerivAt_pos h0 hd (hp h0)
  set Bad : Set ℝ := {t ∈ Icc 0 T | ψ t ≤ 0 ∨ ∃ i, hb i t < 0}
  have hBad_ne : Bad.Nonempty := by
    by_contra hE; rw [Set.not_nonempty_iff_eq_empty] at hE; apply hno_full; intro s hs
    have hnot : s ∉ Bad := by rw [hE]; exact notMem_empty s
    simp only [Bad, mem_ofPred_eq, not_and, not_or, not_le, not_exists, not_lt] at hnot
    exact hnot hs
  have hBad_bdd : BddBelow Bad := ⟨0, fun s hs ↦ hs.1.1⟩
  set tStar : ℝ := sInf Bad
  have htStar_le : tStar ≤ T := by
    obtain ⟨s, hs⟩ := hBad_ne; exact (csInf_le hBad_bdd hs).trans hs.1.2
  have hh_r : ∀ i, ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < hb i s := fun i ↦ (hh0 i).lt_or_eq.elim
    (fun hp ↦ nhdsWithin_le_nhds ((hh_cont i).continuousAt (Ioi_mem_nhds hp)))
    (fun e ↦ hh0_s i e.symm)
  have hψ_r : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < ψ s :=
    nhdsWithin_le_nhds (hψ_cont.continuousAt (Ioi_mem_nhds hψ0))
  have htStar_pos : 0 < tStar := by
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp
      (hψ_r.and (Filter.eventually_all.mpr hh_r))
    have hlb : min (δ / 2) T ≤ tStar := le_csInf hBad_ne fun s hs ↦ by
      by_contra! hlt
      rcases hs.1.1.eq_or_lt with rfl | hsp
      · rcases hs.2 with hle | ⟨i, hi⟩ <;> [linarith; linarith [hh0 i]]
      · have hg := hδ ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hsp]
                          linarith [min_le_left (δ / 2) T], hsp⟩
        rcases hs.2 with hle | ⟨i, hi⟩ <;> [linarith [hg.1]; linarith [hg.2 i]]
    linarith [lt_min (half_pos hδ_pos) hT]
  have hbefore : ∀ s ∈ Ico 0 tStar, 0 < ψ s ∧ ∀ i, 0 ≤ hb i s := fun s hs ↦ by
    have hnot : s ∉ Bad := fun hm ↦ (not_le.mpr hs.2) (csInf_le hBad_bdd hm)
    simp only [Bad, mem_ofPred_eq, not_and, not_or, not_le, not_exists, not_lt] at hnot
    exact hnot ⟨hs.1, hs.2.le.trans htStar_le⟩
  have hlim : ∀ {g : ℝ → ℝ}, Continuous g → (∀ s ∈ Ico 0 tStar, 0 ≤ g s) → 0 ≤ g tStar :=
    fun hg hnn ↦ by
      by_contra! hneg
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp (hg.continuousAt (Iio_mem_nhds hneg))
      have hm : 0 < min (δ / 2) (tStar / 2) := lt_min (half_pos hδ_pos) (half_pos htStar_pos)
      have hball : tStar - min (δ / 2) (tStar / 2) ∈ Metric.ball tStar δ := by
        rw [Metric.mem_ball, Real.dist_eq,
          show tStar - min (δ / 2) (tStar / 2) - tStar = -min (δ / 2) (tStar / 2) by ring,
          abs_neg, abs_of_pos hm]; linarith [min_le_left (δ / 2) (tStar / 2)]
      exact absurd (hδ hball) (not_lt.mpr (hnn (tStar - min (δ / 2) (tStar / 2))
        ⟨by linarith [min_le_right (δ / 2) (tStar / 2)], by linarith⟩))
  have hgood_Icc : ∀ s ∈ Icc 0 tStar, 0 ≤ ψ s ∧ ∀ i, 0 ≤ hb i s := fun s hs ↦ hs.2.eq_or_lt.elim
    (fun e ↦ e ▸ ⟨hlim hψ_cont fun r hr ↦ (hbefore r hr).1.le,
      fun i ↦ hlim (hh_cont i) fun r hr ↦ (hbefore r hr).2 i⟩)
    fun hlt ↦ ⟨(hbefore s ⟨hs.1, hlt⟩).1.le, (hbefore s ⟨hs.1, hlt⟩).2⟩
  have hbar_pos : ∀ i, ∀ s ∈ Ioc 0 tStar, 0 < hb i s := fun i ↦ by
    have hex : ∀ s ∈ Ioc 0 tStar, ∃ d, HasDerivAt (hb i) d s ∧ (hb i s = 0 → 0 < d) :=
      fun s hs ↦ hinward s ⟨hs.1.le, hs.2.trans htStar_le⟩
        (fun r hr ↦ hgood_Icc r ⟨hr.1, hr.2.trans hs.2⟩) i
    classical
    let h' : ℝ → ℝ := fun s ↦ if hs : s ∈ Ioc 0 tStar then Classical.choose (hex s hs) else 0
    exact stay_above_barrier_of_strict_inward (h' := h') htStar_pos.le (hh_cont i).continuousOn
      (fun s hs ↦ by
        rw [show h' s = Classical.choose (hex s hs) by simp only [h', hs, ↓reduceDIte]]
        exact (Classical.choose_spec (hex s hs)).1.hasDerivWithinAt) (hh0 i) (hh0_s i)
      (fun s hs h0 ↦ by
        rw [show h' s = Classical.choose (hex s hs) by simp only [h', hs, ↓reduceDIte]]
        exact (Classical.choose_spec (hex s hs)).2 h0)
  have hψ_tStar : ψ tStar = 0 := le_antisymm (by
    by_contra! hpos
    have hψ_at : ∀ᶠ s in 𝓝 tStar, 0 < ψ s := hψ_cont.continuousAt (Ioi_mem_nhds hpos)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp (hψ_at.and
      (Filter.eventually_all.mpr fun i ↦
        (hh_cont i).continuousAt (Ioi_mem_nhds (hbar_pos i tStar ⟨htStar_pos, le_rfl⟩))))
    obtain ⟨s, hsBad, hs_lt⟩ := exists_lt_of_csInf_lt hBad_ne (lt_add_of_pos_right tStar hδ_pos)
    have hg := hδ (by rw [Metric.mem_ball, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (csInf_le hBad_bdd hsBad))]; linarith)
    rcases hsBad.2 with hle | ⟨i, hi⟩ <;> [linarith [hg.1]; linarith [mem_Ioi.mp (hg.2 i)]])
    (hgood_Icc tStar ⟨htStar_pos.le, le_rfl⟩).1
  exact ⟨tStar, ⟨htStar_pos.le, htStar_le⟩, hψ_tStar, hgood_Icc⟩

private lemma concat_trajectory {V : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0} (hLip : LipschitzWith L V)
    {K : Set (ℝ × ℝ)} {p₀ : ℝ × ℝ} {t₁ t₂ : ℝ}
    (h1 : ∀ t ∈ Icc 0 t₁, globalSolution V hLip p₀ t ∈ K)
    (h2 : ∀ t ∈ Icc 0 t₂, globalSolution V hLip (globalSolution V hLip p₀ t₁) t ∈ K) :
    ∀ t ∈ Icc 0 (t₁ + t₂), globalSolution V hLip p₀ t ∈ K := fun t ht ↦ by
  rcases le_or_gt t t₁ with hle | hgt
  · exact h1 t ⟨ht.1, hle⟩
  · rw [show t = t₁ + (t - t₁) by ring, globalSolution_add]
    exact h2 (t - t₁) ⟨by linarith, by linarith [ht.2]⟩

end Helpers

/-! ## 2. Symmetric Capture Bounds Bundle (`CaptureBounds` & `SectionParams`) -/

section CaptureBundle

/-- Reflection-symmetric bundle of geometric, slope, fold, landing, and slow-fast comparison bounds
derived from `PaperLib.ODE.RelaxationBounds` on both left and right attracting branches. -/
structure CaptureBounds {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {xA xm xM xC : ℝ}
    (h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC) where
  /-- Left-branch midpoint abscissa. -/ x₀ : ℝ
  /-- Right-branch midpoint abscissa. -/ x₀R : ℝ
  /-- Common mid-height `(φ xm + φ xM) / 2`. -/ y₀ : ℝ
  hx₀ : x₀ ∈ Set.Ioo xA xm
  hx₀_R : x₀R ∈ Set.Ioo xM xC
  hy₀ : y₀ = (φ xm + φ xM) / 2
  hφx₀ : φ x₀ = y₀
  hφx₀_R : φ x₀R = y₀
  /-- Singular-cycle neighborhood thickening scale. -/ δW : ℝ
  /-- Slow-branch vertical/horizontal tubular radius. -/ δ₀ : ℝ
  /-- Fold-neighborhood quadratic-approximation radius. -/ δ₁ : ℝ
  /-- Fast-jump landing-box radius. -/ δ₂ : ℝ
  hδW_pos : 0 < δW
  hδ₀_pos : 0 < δ₀
  hδ₁_pos : 0 < δ₁
  hδ₂_pos : 0 < δ₂
  hI_pad : Set.Icc (xA - 4 * δW) (xC + 4 * δW) ⊆ I
  hJ_pad : Set.Icc (φ xm - 4 * δW) (φ xM + 4 * δW) ⊆ J
  hδ₀_W : δ₀ < δW
  hδ₀_L1 : δ₀ < (xm - x₀) / 4
  hδ₀_L2 : δ₀ < (x₀ - xA) / 4
  hδ₀_R1 : δ₀ < (xC - x₀R) / 4
  hδ₀_R2 : δ₀ < (x₀R - xM) / 4
  hδ₀_M : δ₀ < (xM - xm) / 4
  hδ₁_le : δ₁ ≤ δ₀
  hδ₂_le : δ₂ ≤ δ₀
  /-- Positive lower bound on `-∂_y f` along attracting branches. -/ mY : ℝ
  /-- Positive lower bound on `|g|` along attracting branches. -/ mG : ℝ
  /-- Positive upper bound on `|g|` along attracting branches. -/ MG : ℝ
  /-- Positive lower linear fold-slope coefficient for `-φ'`. -/ c₁ : ℝ
  /-- Positive upper linear fold-slope coefficient for `-φ'`. -/ C₁ : ℝ
  /-- Positive lower quadratic fold-curvature constant for `φ`. -/ cφ : ℝ
  /-- Positive upper quadratic fold-curvature constant for `φ`. -/ Cφ : ℝ
  /-- Positive lower slope bound for `-φ'` near landing points. -/ c₃ : ℝ
  /-- Positive upper slope bound for `-φ'` near landing points. -/ C₃ : ℝ
  hm_y : 0 < mY
  hm_g : 0 < mG
  hMg : mG ≤ MG
  hc₁ : 0 < c₁
  hC₁ : c₁ ≤ C₁
  hc_φ : 0 < cφ
  hC_φ : cφ ≤ Cφ
  hc₃ : 0 < c₃
  hC₃ : c₃ ≤ C₃
  hδ₂_scale : (2 * C₃ + 2) * δ₂ ≤ δ₀
  hleft_box_K : ∀ x ∈ Set.Icc (xA - δ₀) (xm + δ₀), ∀ y, |y - φ x| ≤ δ₀ →
    (x, y) ∈ Metric.cthickening (2 * δW) (singularCycleClosure φ xA xm xM xC)
  hleft_f_below : ∀ x ∈ Set.Icc (xA - δ₀) (xm + δ₀), ∀ y, y ≤ φ x → φ x - y ≤ δ₀ →
    mY * (φ x - y) ≤ f x y
  hleft_f_above : ∀ x ∈ Set.Icc (xA - δ₀) (xm + δ₀), ∀ y, φ x ≤ y → y - φ x ≤ δ₀ →
    f x y ≤ -mY * (y - φ x)
  hleft_g : ∀ x ∈ Set.Icc (xA - δ₀) (xm + δ₀), ∀ y, |y - φ x| ≤ δ₀ → -MG ≤ g x y ∧ g x y ≤ -mG
  hleft_dphi : ∀ x ∈ Set.Icc (xA - δ₀) xm, c₁ * (xm - x) ≤ -deriv φ x ∧ -deriv φ x ≤ C₁ * (xm - x)
  hfold_m_phi : ∀ x ∈ Set.Icc (xm - δ₁) (xm + δ₁),
    cφ * (x - xm) ^ 2 ≤ φ x - φ xm ∧ φ x - φ xm ≤ Cφ * (x - xm) ^ 2
  hland_C_dphi : ∀ x ∈ Set.Icc (xC - δ₂) (xC + δ₂), c₃ ≤ -deriv φ x ∧ -deriv φ x ≤ C₃
  hright_box_K : ∀ x ∈ Set.Icc (xM - δ₀) (xC + δ₀), ∀ y, |y - φ x| ≤ δ₀ →
    (x, y) ∈ Metric.cthickening (2 * δW) (singularCycleClosure φ xA xm xM xC)
  hright_f_below : ∀ x ∈ Set.Icc (xM - δ₀) (xC + δ₀), ∀ y, y ≤ φ x → φ x - y ≤ δ₀ →
    mY * (φ x - y) ≤ f x y
  hright_f_above : ∀ x ∈ Set.Icc (xM - δ₀) (xC + δ₀), ∀ y, φ x ≤ y → y - φ x ≤ δ₀ →
    f x y ≤ -mY * (y - φ x)
  hright_g : ∀ x ∈ Set.Icc (xM - δ₀) (xC + δ₀), ∀ y, |y - φ x| ≤ δ₀ → mG ≤ g x y ∧ g x y ≤ MG
  hright_dphi : ∀ x ∈ Set.Icc xM (xC + δ₀), c₁ * (x - xM) ≤ -deriv φ x ∧ -deriv φ x ≤ C₁ * (x - xM)
  hfold_M_phi : ∀ x ∈ Set.Icc (xM - δ₁) (xM + δ₁),
    cφ * (xM - x) ^ 2 ≤ φ xM - φ x ∧ φ xM - φ x ≤ Cφ * (xM - x) ^ 2
  hland_A_dphi : ∀ x ∈ Set.Icc (xA - δ₂) (xA + δ₂), c₃ ≤ -deriv φ x ∧ -deriv φ x ≤ C₃

/-- Construct a reflection-symmetric `CaptureBounds` bundle from `PaperLib.ODE.RelaxationBounds`. -/
noncomputable def CaptureBounds.ofRelaxationBounds
    {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {xA xm xM xC : ℝ}
    {h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC} {W : Set (ℝ × ℝ)}
    (hW_sub : W ⊆ I ×ˢ J) (B : RelaxationBounds h W) : CaptureBounds h :=
  let hmidR := (IsRelaxationOscillatorOn.exists_mid_point (IsRelaxationOscillatorOn.reflect h))
  let x₀R : ℝ := -Classical.choose hmidR
  let hsR := Classical.choose_spec hmidR
  let hx₀_R : x₀R ∈ Ioo xM xC := ⟨by linarith [hsR.1.2], by linarith [hsR.1.1]⟩
  let δ₀' : ℝ := min B.δ₀ (min ((xC - x₀R) / 8) ((x₀R - xM) / 8))
  let δ₁' : ℝ := min B.δ₁ δ₀'
  let δ₂' : ℝ := min B.δ₂ (δ₀' / (2 * B.C₃ + 2))
  let hC3 : 0 < 2 * B.C₃ + 2 := by linarith [B.hc₃, B.hC₃]
  let hδ₀'_pos : 0 < δ₀' :=
    lt_min B.hδ₀_pos (lt_min (by linarith [hx₀_R.2]) (by linarith [hx₀_R.1]))
  let hδ₀'_le : δ₀' ≤ B.δ₀ := min_le_left _ _
  let hδ₁'_le : δ₁' ≤ B.δ₁ := min_le_left _ _
  let hδ₂'_le : δ₂' ≤ B.δ₂ := min_le_left _ _
  let hδ₂'_sc : (2 * B.C₃ + 2) * δ₂' ≤ δ₀' := (le_div_iff₀' hC3).mp (min_le_right _ _)
  let hW : B.δ₀ < B.δW := B.hδ₀_lt.trans_le (min_le_left _ _)
  let hL1 : B.δ₀ < (xm - B.x₀) / 4 := B.hδ₀_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  let hL2 : B.δ₀ < (B.x₀ - xA) / 4 :=
    B.hδ₀_lt.trans_le (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  let hM : B.δ₀ < (xM - xm) / 4 := B.hδ₀_lt.trans_le
    ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (min_le_right _ _))
  let sub0 : ∀ {a b x : ℝ}, x ∈ Icc (a - δ₀') (b + δ₀') → x ∈ Icc (a - B.δ₀) (b + B.δ₀) :=
    fun hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  { x₀ := B.x₀, x₀R, y₀ := B.y₀, hx₀ := B.hx₀, hx₀_R, hy₀ := B.hy₀, hφx₀ := B.hφx₀
    hφx₀_R := by have h1 := hsR.2; simp only [x₀R, neg_neg, B.hy₀] at h1 ⊢; linarith
    δW := B.δW, δ₀ := δ₀', δ₁ := δ₁', δ₂ := δ₂', hδW_pos := B.hδW_pos
    hI_pad := B.hI_pad, hJ_pad := B.hJ_pad, hδ₀_pos := hδ₀'_pos
    hδ₁_pos := lt_min B.hδ₁_pos hδ₀'_pos, hδ₂_pos := lt_min B.hδ₂_pos (div_pos hδ₀'_pos hC3)
    hδ₀_W := lt_of_le_of_lt hδ₀'_le hW, hδ₀_L1 := lt_of_le_of_lt hδ₀'_le hL1
    hδ₀_L2 := lt_of_le_of_lt hδ₀'_le hL2
    hδ₀_R1 := by have : δ₀' ≤ (xC - x₀R) / 8 :=
      (min_le_right _ _).trans (min_le_left _ _); linarith [hx₀_R.2]
    hδ₀_R2 := by have : δ₀' ≤ (x₀R - xM) / 8 :=
      (min_le_right _ _).trans (min_le_right _ _); linarith [hx₀_R.1]
    hδ₀_M := lt_of_le_of_lt hδ₀'_le hM, hδ₁_le := min_le_right _ _
    hδ₂_le := by nlinarith [B.hc₃, B.hC₃]
    mY := B.mY, mG := B.mG, MG := B.MG, c₁ := B.c₁, C₁ := B.C₁, cφ := B.cφ
    Cφ := B.Cφ, c₃ := B.c₃, C₃ := B.C₃, hm_y := B.hm_y, hm_g := B.hm_g, hMg := B.hMg
    hc₁ := B.hc₁, hC₁ := B.hC₁, hc_φ := B.hc_φ, hC_φ := B.hC_φ, hc₃ := B.hc₃, hC₃ := B.hC₃
    hδ₂_scale := hδ₂'_sc
    hleft_box_K := fun x hx y hy ↦ B.hleft_box_K x (sub0 hx) y (hy.trans hδ₀'_le)
    hleft_f_below :=
      fun _ hx _ h1 h2 ↦ (B.f_ge_of_left_below hW_sub (sub0 hx) h1 (h2.trans hδ₀'_le)).1
    hleft_f_above :=
      fun _ hx _ h1 h2 ↦ (B.f_le_of_left_above hW_sub (sub0 hx) h1 (h2.trans hδ₀'_le)).2
    hleft_g := fun x hx y hy ↦ B.hleft_g x (sub0 hx) y (hy.trans hδ₀'_le)
    hleft_dphi := fun x hx ↦ B.hleft_dphi x ⟨by linarith [hx.1], hx.2⟩
    hfold_m_phi := fun x hx ↦ B.hfold_m_phi x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    hland_C_dphi := fun x hx ↦ B.hland_C_dphi x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    hright_box_K := fun x hx y hy ↦ B.hright_box_K x (sub0 hx) y (hy.trans hδ₀'_le)
    hright_f_below := fun _ hx _ h1 h2 ↦
      (B.f_ge_of_right_below hW_sub (sub0 hx) h1 (h2.trans hδ₀'_le)).1
    hright_f_above := fun _ hx _ h1 h2 ↦
      (B.f_le_of_right_above hW_sub (sub0 hx) h1 (h2.trans hδ₀'_le)).2
    hright_g := fun x hx y hy ↦ B.hright_g x (sub0 hx) y (hy.trans hδ₀'_le)
    hright_dphi := fun x hx ↦ B.hright_dphi x ⟨hx.1, by linarith [hx.2]⟩
    hfold_M_phi := fun x hx ↦ B.hfold_M_phi x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    hland_A_dphi := fun x hx ↦ B.hland_A_dphi x ⟨by linarith [hx.1], by linarith [hx.2]⟩ }

/-- Section and thickening projections of `CaptureBounds.ofRelaxationBounds`. -/
lemma CaptureBounds.ofRelaxationBounds_proj
    {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {xA xm xM xC : ℝ}
    {h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC} {W : Set (ℝ × ℝ)}
    (hW_sub : W ⊆ I ×ˢ J) (B : RelaxationBounds h W) :
    (CaptureBounds.ofRelaxationBounds hW_sub B).x₀ = B.x₀ ∧
    (CaptureBounds.ofRelaxationBounds hW_sub B).y₀ = B.y₀ ∧
    (CaptureBounds.ofRelaxationBounds hW_sub B).δW = B.δW := by exact ⟨rfl, rfl, rfl⟩

private lemma deriv_neg_comp_neg (ψ : ℝ → ℝ) (x : ℝ) :
    deriv (fun u ↦ -ψ (-u)) x = deriv ψ (-x) := by
  rw [show deriv (fun u ↦ -ψ (-u)) x = -deriv (fun u ↦ ψ (-u)) x from deriv.neg,
    deriv_comp_neg, neg_neg]

/-- Reflection involution on `CaptureBounds`, swapping the left and right attracting branches. -/
def CaptureBounds.reflect {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {xA xm xM xC : ℝ}
    {h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC} (C : CaptureBounds h) :
    CaptureBounds (IsRelaxationOscillatorOn.reflect h) :=
  let flipI : ∀ {a b r x : ℝ}, x ∈ Icc (-b - r) (-a + r) → -x ∈ Icc (a - r) (b + r) :=
    fun hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  let flipY : ∀ {x y : ℝ}, |y - -φ (-x)| ≤ C.δ₀ → |-y - φ (-x)| ≤ C.δ₀ :=
    fun {x y} hy ↦ by rwa [show -y - φ (-x) = -(y - -φ (-x)) by ring, abs_neg]
  { x₀ := -C.x₀R, x₀R := -C.x₀, y₀ := -C.y₀
    hx₀ := ⟨by linarith [C.hx₀_R.2], by linarith [C.hx₀_R.1]⟩
    hx₀_R := ⟨by linarith [C.hx₀.2], by linarith [C.hx₀.1]⟩
    hy₀ := by simp only [neg_neg, C.hy₀]; ring
    hφx₀ := by simp [C.hφx₀_R], hφx₀_R := by simp [C.hφx₀]
    δW := C.δW, δ₀ := C.δ₀, δ₁ := C.δ₁, δ₂ := C.δ₂, hδW_pos := C.hδW_pos
    hI_pad := fun _ hx ↦ C.hI_pad (flipI hx)
    hJ_pad := fun _ hy ↦ by simp only [neg_neg] at hy; exact C.hJ_pad (flipI hy)
    hδ₀_pos := C.hδ₀_pos, hδ₁_pos := C.hδ₁_pos, hδ₂_pos := C.hδ₂_pos
    hδ₀_W := C.hδ₀_W, hδ₀_L1 := by linarith [C.hδ₀_R2], hδ₀_L2 := by linarith [C.hδ₀_R1]
    hδ₀_R1 := by linarith [C.hδ₀_L2], hδ₀_R2 := by linarith [C.hδ₀_L1]
    hδ₀_M := by linarith [C.hδ₀_M], hδ₁_le := C.hδ₁_le, hδ₂_le := C.hδ₂_le
    mY := C.mY, mG := C.mG, MG := C.MG, c₁ := C.c₁, C₁ := C.C₁, cφ := C.cφ
    Cφ := C.Cφ, c₃ := C.c₃, C₃ := C.C₃, hm_y := C.hm_y, hm_g := C.hm_g, hMg := C.hMg
    hc₁ := C.hc₁, hC₁ := C.hC₁, hc_φ := C.hc_φ, hC_φ := C.hC_φ, hc₃ := C.hc₃, hC₃ := C.hC₃
    hδ₂_scale := C.hδ₂_scale
    hleft_box_K := fun x hx y hy ↦ by
      rw [singularCycleClosure_reflect, cthickening_preimage_neg]
      exact C.hright_box_K (-x) (flipI hx) (-y) (flipY hy)
    hleft_f_below := fun x hx y _ _ ↦ by
      linarith [C.hright_f_above (-x) (flipI hx) (-y) (by linarith) (by linarith)]
    hleft_f_above := fun x hx y _ _ ↦ by
      linarith [C.hright_f_below (-x) (flipI hx) (-y) (by linarith) (by linarith)]
    hleft_g := fun x hx y hy ↦
      let hg := C.hright_g (-x) (flipI hx) (-y) (flipY hy); ⟨by linarith [hg.2], by linarith [hg.1]⟩
    hleft_dphi := fun x hx ↦ by
      rw [deriv_neg_comp_neg]
      have hd := C.hright_dphi (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
      exact ⟨by linarith [hd.1], by linarith [hd.2]⟩
    hfold_m_phi := fun x hx ↦ by
      have hf := C.hfold_M_phi (-x) (flipI hx)
      simp only [neg_neg]; exact ⟨by nlinarith [hf.1], by nlinarith [hf.2]⟩
    hland_C_dphi := fun x hx ↦ by rw [deriv_neg_comp_neg]; exact C.hland_A_dphi (-x) (flipI hx)
    hright_box_K := fun x hx y hy ↦ by
      rw [singularCycleClosure_reflect, cthickening_preimage_neg]
      exact C.hleft_box_K (-x) (flipI hx) (-y) (flipY hy)
    hright_f_below := fun x hx y _ _ ↦ by
      linarith [C.hleft_f_above (-x) (flipI hx) (-y) (by linarith) (by linarith)]
    hright_f_above := fun x hx y _ _ ↦ by
      linarith [C.hleft_f_below (-x) (flipI hx) (-y) (by linarith) (by linarith)]
    hright_g := fun x hx y hy ↦
      let hg := C.hleft_g (-x) (flipI hx) (-y) (flipY hy); ⟨by linarith [hg.2], by linarith [hg.1]⟩
    hright_dphi := fun x hx ↦ by
      rw [deriv_neg_comp_neg]
      have hd := C.hleft_dphi (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
      exact ⟨by linarith [hd.1], by linarith [hd.2]⟩
    hfold_M_phi := fun x hx ↦ by
      have hf := C.hfold_m_phi (-x) (flipI hx)
      simp only [neg_neg]; exact ⟨by nlinarith [hf.1], by nlinarith [hf.2]⟩
    hland_A_dphi := fun x hx ↦ by rw [deriv_neg_comp_neg]; exact C.hland_C_dphi (-x) (flipI hx) }

namespace CaptureBounds

variable {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {xA xm xM xC : ℝ}
  {h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC}

/-- Positivity of the upper slow-speed bound `C.MG`. -/
lemma hMg_pos (C : CaptureBounds h) : 0 < C.MG := lt_of_lt_of_le C.hm_g C.hMg

/-- Positivity of the upper linear slope bound `C.C₁`. -/
lemma hC₁_pos (C : CaptureBounds h) : 0 < C.C₁ := lt_of_lt_of_le C.hc₁ C.hC₁

/-- Positivity of the upper quadratic fold curvature bound `C.Cφ`. -/
lemma hC_φ_pos (C : CaptureBounds h) : 0 < C.Cφ := lt_of_lt_of_le C.hc_φ C.hC_φ

/-- Positivity of the upper landing-zone slope bound `C.C₃`. -/
lemma hC₃_pos (C : CaptureBounds h) : 0 < C.C₃ := lt_of_lt_of_le C.hc₃ C.hC₃

/-- Every point in `[xA - C.δ₀, xm + C.δ₀]` belongs to the horizontal domain `I`. -/
lemma mem_I_left (C : CaptureBounds h) {x : ℝ} (hx : x ∈ Icc (xA - C.δ₀) (xm + C.δ₀)) : x ∈ I :=
  C.hI_pad ⟨by linarith [hx.1, C.hδW_pos, C.hδ₀_W],
    by linarith [hx.2, C.hδW_pos, h.xm_lt_xM, h.xM_lt_xC, C.hδ₀_W]⟩

private lemma mem_I_right (C : CaptureBounds h) {x : ℝ}
    (hx : x ∈ Icc (xM - C.δ₀) (xC + C.δ₀)) : x ∈ I :=
  C.hI_pad ⟨by linarith [hx.1, C.hδW_pos, h.xA_lt_xm, h.xm_lt_xM, C.hδ₀_W],
    by linarith [hx.2, C.hδW_pos, C.hδ₀_W]⟩

/-- Globally continuous extension of the critical curve `φ` clamped to `[xA - 4 δW, xC + 4 δW]`. -/
def phiClamp (C : CaptureBounds h) (x : ℝ) : ℝ :=
  φ (max (xA - 4 * C.δW) (min x (xC + 4 * C.δW)))

/-- Continuity of the clamped critical curve `C.phiClamp`. -/
lemma continuous_phiClamp (C : CaptureBounds h) : Continuous C.phiClamp :=
  (h.continuousOn_phi.mono C.hI_pad).comp_continuous
    (continuous_const.max (continuous_id.min continuous_const)) fun _ ↦
      ⟨le_max_left _ _, max_le (by linarith [h.xA_lt_xm, h.xm_lt_xM, h.xM_lt_xC, C.hδW_pos])
        (min_le_right _ _)⟩

/-- `C.phiClamp` agrees with `φ` on `[xA - 4 δW, xC + 4 δW]`. -/
lemma phiClamp_eq (C : CaptureBounds h) {x : ℝ}
    (hx : x ∈ Icc (xA - 4 * C.δW) (xC + 4 * C.δW)) : C.phiClamp x = φ x := by
  simp [phiClamp, min_eq_left hx.2, max_eq_right hx.1]

private lemma hasDerivAt_phiClamp (C : CaptureBounds h) {x : ℝ}
    (hx : x ∈ Ioo (xA - 4 * C.δW) (xC + 4 * C.δW)) : HasDerivAt C.phiClamp (deriv φ x) x :=
  (h.differentiableAt_phi (C.hI_pad (Ioo_subset_Icc_self hx))).hasDerivAt.congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun _ hu ↦
      C.phiClamp_eq (Ioo_subset_Icc_self hu))

private lemma phi_mvt_of_neg_deriv_ge (h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC)
    {a b s : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ I) (hd_ge : ∀ u ∈ Icc a b, s ≤ -deriv φ u) :
    s * (b - a) ≤ φ a - φ b := by
  linarith [anti_Icc_of_hasDerivAt (g := fun u ↦ φ u + s * u)
    ((h.continuousOn_phi.mono hsub).add (continuousOn_const.mul continuousOn_id))
    (fun u hu ↦ ((h.differentiableAt_phi (hsub (Ioo_subset_Icc_self hu))).hasDerivAt).fun_add
      ((hasDerivAt_id' u).const_mul s))
    (fun u hu ↦ by linarith [hd_ge u (Ioo_subset_Icc_self hu)]) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab]

/-- Mean-value Lipschitz bound for `φ` on a compact subinterval where `0 ≤ -deriv φ ≤ L`. -/
lemma phi_lip_of_neg_deriv (h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC)
    {A B L : ℝ} (hsub : Icc A B ⊆ I) (hbd : ∀ u ∈ Icc A B, 0 ≤ -deriv φ u ∧ -deriv φ u ≤ L)
    {a b : ℝ} (ha : a ∈ Icc A B) (hb : b ∈ Icc A B) : |φ a - φ b| ≤ L * |a - b| := by
  have haux : ∀ u v : ℝ, u ≤ v → u ∈ Icc A B → v ∈ Icc A B → |φ v - φ u| ≤ L * (v - u) :=
    fun u v huv hu hv ↦ by
      have hsub' : Icc u v ⊆ Icc A B := fun t ht ↦ ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩
      have h1 := mono_Icc_of_hasDerivAt (g := fun t ↦ φ t + L * t)
        ((h.continuousOn_phi.mono fun t ht ↦ hsub (hsub' ht)).add
          (continuousOn_const.mul continuousOn_id))
        (fun t ht ↦
          ((h.differentiableAt_phi (hsub (hsub' (Ioo_subset_Icc_self ht)))).hasDerivAt).fun_add
            ((hasDerivAt_id' t).const_mul L))
        (fun t ht ↦ by linarith [(hbd t (hsub' (Ioo_subset_Icc_self ht))).2])
        ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv
      have h2 := phi_mvt_of_neg_deriv_ge h huv (fun t ht ↦ hsub (hsub' ht))
        fun t ht ↦ (hbd t (hsub' ht)).1
      have : 0 ≤ L := by have := hbd u hu; linarith
      rw [abs_le]; exact ⟨by linarith, by nlinarith⟩
  rcases le_total a b with hle | hle
  · rw [abs_sub_comm (φ a), abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact haux a b hle ha hb
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact haux b a hle hb ha

/-- Strict antitonicity of `φ` on `[xA - C.δ₀, xm]`. -/
lemma phi_strictAntiOn_left (C : CaptureBounds h) : StrictAntiOn φ (Icc (xA - C.δ₀) xm) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (h.continuousOn_phi.mono fun u hu ↦ C.mem_I_left ⟨hu.1, hu.2.trans (by linarith [C.hδ₀_pos])⟩)
    fun u hu ↦ by rw [interior_Icc] at hu; nlinarith [(C.hleft_dphi u ⟨hu.1.le, hu.2.le⟩).1, C.hc₁,
      hu.2]

private lemma phi_land_C_near (C : CaptureBounds h) {x : ℝ}
    (hx : x ∈ Icc (xC - C.δ₂) (xC + C.δ₂)) : |φ x - φ xC| ≤ C.C₃ * |x - xC| :=
  phi_lip_of_neg_deriv h
    (fun u hu ↦ C.mem_I_right
      ⟨by linarith [hu.1, h.xM_lt_xC, C.hδ₂_le], by linarith [hu.2, C.hδ₂_le]⟩)
    (fun u hu ↦ ⟨by linarith [(C.hland_C_dphi u hu).1, C.hc₃], (C.hland_C_dphi u hu).2⟩)
    hx ⟨by linarith [C.hδ₂_pos], by linarith [C.hδ₂_pos]⟩

section FlowDerivs
variable (C : CaptureBounds h) {ε : ℝ} {Vtilde : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0}
  (hLip : LipschitzWith L Vtilde)
  (hVt : ∀ p ∈ Metric.cthickening (3 * C.δW) (singularCycleClosure φ xA xm xM xC),
    Vtilde p = slowFastField ε f g p)
include hVt

/-- First-coordinate ODE derivative for a global trajectory inside the `2 δW`-thickening. -/
lemma hasDerivAt_fst_of_mem_K2 {p₀ : ℝ × ℝ} {t : ℝ}
    (hmem : globalSolution Vtilde hLip p₀ t ∈
      Metric.cthickening (2 * C.δW) (singularCycleClosure φ xA xm xM xC)) :
    HasDerivAt (fun s ↦ (globalSolution Vtilde hLip p₀ s).1)
      (f (globalSolution Vtilde hLip p₀ t).1 (globalSolution Vtilde hLip p₀ t).2 / ε) t := by
  simpa only [Function.comp_def, ContinuousLinearMap.coe_fst',
    hVt _ (Metric.cthickening_mono (by linarith [C.hδW_pos]) _ hmem), slowFastField_apply] using
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_globalSolution Vtilde hLip p₀ t)

/-- Second-coordinate ODE derivative for a global trajectory inside the `2 δW`-thickening. -/
lemma hasDerivAt_snd_of_mem_K2 {p₀ : ℝ × ℝ} {t : ℝ}
    (hmem : globalSolution Vtilde hLip p₀ t ∈
      Metric.cthickening (2 * C.δW) (singularCycleClosure φ xA xm xM xC)) :
    HasDerivAt (fun s ↦ (globalSolution Vtilde hLip p₀ s).2)
      (g (globalSolution Vtilde hLip p₀ t).1 (globalSolution Vtilde hLip p₀ t).2) t := by
  simpa only [Function.comp_def, ContinuousLinearMap.coe_snd',
    hVt _ (Metric.cthickening_mono (by linarith [C.hδW_pos]) _ hmem), slowFastField_apply] using
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_globalSolution Vtilde hLip p₀ t)

/-- Derivative of `C.phiClamp` composed with the first coordinate of a trajectory in `K₂`. -/
lemma hasDerivAt_phiClamp_fst {p₀ : ℝ × ℝ} {t : ℝ}
    (hmem : globalSolution Vtilde hLip p₀ t ∈
      Metric.cthickening (2 * C.δW) (singularCycleClosure φ xA xm xM xC))
    (hx : (globalSolution Vtilde hLip p₀ t).1 ∈ Ioo (xA - 4 * C.δW) (xC + 4 * C.δW)) :
    HasDerivAt (fun s ↦ C.phiClamp (globalSolution Vtilde hLip p₀ s).1)
      (deriv φ (globalSolution Vtilde hLip p₀ t).1 *
        (f (globalSolution Vtilde hLip p₀ t).1 (globalSolution Vtilde hLip p₀ t).2 / ε)) t := by
  simpa only [Function.comp_def] using
    (C.hasDerivAt_phiClamp hx).comp t (C.hasDerivAt_fst_of_mem_K2 hLip hVt hmem)

/-- Linear vertical decay estimate along the left attracting branch box. -/
lemma y_le_sub_mul_left {p₀ : ℝ × ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hmem : ∀ r ∈ Icc 0 t, (globalSolution Vtilde hLip p₀ r).1 ∈ Icc (xA - C.δ₀) (xm + C.δ₀) ∧
      |(globalSolution Vtilde hLip p₀ r).2 - φ (globalSolution Vtilde hLip p₀ r).1| ≤ C.δ₀) :
    (globalSolution Vtilde hLip p₀ t).2 ≤ p₀.2 - C.mG * t := by
  simpa only [globalSolution_zero] using le_sub_mul_of_deriv_le_neg
    (u := fun r ↦ (globalSolution Vtilde hLip p₀ r).2)
    (u' := fun r ↦ g (globalSolution Vtilde hLip p₀ r).1 (globalSolution Vtilde hLip p₀ r).2) ht
    (continuous_globalSolution_apply Vtilde hLip p₀).snd.continuousOn
    (fun r hr ↦ C.hasDerivAt_snd_of_mem_K2 hLip hVt
      (C.hleft_box_K _ (hmem r (Ioo_subset_Icc_self hr)).1 _ (hmem r (Ioo_subset_Icc_self hr)).2))
    (fun r hr ↦
      (C.hleft_g _ (hmem r (Ioo_subset_Icc_self hr)).1 _ (hmem r (Ioo_subset_Icc_self hr)).2).2)
end FlowDerivs

end CaptureBounds

/-- Symmetric hierarchy of section, landing, fold, fast-jump strip, and tube scales derived from a
`CaptureBounds` bundle. -/
structure SectionParams {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {xA xm xM xC : ℝ}
    {h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC} (C : CaptureBounds h) where
  /-- Horizontal half-width of the left/right Poincaré sections. -/ δSec : ℝ
  /-- Vertical thickness around the landing height `φ xC` / `φ xA`. -/ δY : ℝ
  /-- Vertical half-width of the fast-jump landing box. -/ δLand : ℝ
  /-- Horizontal fold-vicinity scale `η₁`. -/ η₁ : ℝ
  /-- Vertical thickness of the fast-jump strip. -/ δStrip : ℝ
  /-- Inner horizontal fold-exit radius. -/ ηFold : ℝ
  /-- Vertical offset of the upper-left / lower-right capture tube. -/ δTube : ℝ
  hδ_sec_pos : 0 < δSec
  hδ_y_pos : 0 < δY
  hδ_land_pos : 0 < δLand
  hη₁_pos : 0 < η₁
  hδ_strip_pos : 0 < δStrip
  hη_fold_pos : 0 < ηFold
  hδ_tube_pos : 0 < δTube
  hδ_sec_δ₀ : δSec ≤ C.δ₀ / 4
  hδ_sec_L1 : δSec ≤ (xm - C.x₀) / 8
  hδ_sec_L2 : δSec ≤ (C.x₀ - xA) / 8
  hδ_sec_R1 : δSec ≤ (xC - C.x₀R) / 8
  hδ_sec_R2 : δSec ≤ (C.x₀R - xM) / 8
  hδ_y_c₃ : δY ≤ C.c₃ * C.δ₂ / 16
  hδ_y_δ₀ : δY ≤ C.δ₀ / 8
  hδ_y_gap : δY ≤ (φ xM - φ xm) / 16
  hδ_y_C₃ : δY ≤ (C.C₃ + 2) * C.δ₂ / 2
  hδ_land_eq : δLand = δY / 2
  hη₁_δ₁ : η₁ ≤ C.δ₁ / 4
  hη₁_δ₀ : C.Cφ * η₁ ^ 2 ≤ C.δ₀ / 8
  hη₁_land : C.Cφ * η₁ ^ 2 ≤ δLand / 8
  hδ_strip_cφ : δStrip ≤ C.cφ * η₁ ^ 2 / 2
  hδ_strip_land : δStrip ≤ δLand / 2
  hδ_strip_δ₀ : δStrip ≤ C.δ₀ / 4
  hδ_strip_W : δStrip ≤ C.δW
  hη_fold_η₁ : ηFold ≤ η₁ / 2
  hη_fold_strip : C.Cφ * ηFold ^ 2 ≤ δStrip / 32
  hδ_tube_strip : δTube ≤ δStrip / 8
  hδ_tube_δ₀ : δTube ≤ C.δ₀ / 4
  hδ_tube_c₃ : δTube ≤ C.c₃ * C.δ₂ / 16
  hδ_tube_sL : δTube ≤ C.c₁ * ((xm - C.x₀) / 2) * δSec / 2
  hδ_tube_sR : δTube ≤ C.c₁ * ((C.x₀R - xM) / 2) * δSec / 2
  hδ_tube_gap : δTube ≤ (φ xM - φ xm) / 16

/-- Reflection of a `SectionParams` bundle onto `C.reflect`. -/
def SectionParams.reflect {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {xA xm xM xC : ℝ}
    {h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC} {C : CaptureBounds h}
    (P : SectionParams C) : SectionParams C.reflect :=
  { δSec := P.δSec, δY := P.δY, δLand := P.δLand, η₁ := P.η₁, δStrip := P.δStrip
    ηFold := P.ηFold, δTube := P.δTube, hδ_sec_pos := P.hδ_sec_pos, hδ_y_pos := P.hδ_y_pos
    hδ_land_pos := P.hδ_land_pos, hη₁_pos := P.hη₁_pos, hδ_strip_pos := P.hδ_strip_pos
    hη_fold_pos := P.hη_fold_pos, hδ_tube_pos := P.hδ_tube_pos, hδ_sec_δ₀ := P.hδ_sec_δ₀
    hδ_sec_L1 := by dsimp [CaptureBounds.reflect]; linarith [P.hδ_sec_R2]
    hδ_sec_L2 := by dsimp [CaptureBounds.reflect]; linarith [P.hδ_sec_R1]
    hδ_sec_R1 := by dsimp [CaptureBounds.reflect]; linarith [P.hδ_sec_L2]
    hδ_sec_R2 := by dsimp [CaptureBounds.reflect]; linarith [P.hδ_sec_L1]
    hδ_y_c₃ := P.hδ_y_c₃, hδ_y_δ₀ := P.hδ_y_δ₀
    hδ_y_gap := by simp only [neg_neg]; linarith [P.hδ_y_gap]
    hδ_y_C₃ := P.hδ_y_C₃, hδ_land_eq := P.hδ_land_eq, hη₁_δ₁ := P.hη₁_δ₁, hη₁_δ₀ := P.hη₁_δ₀
    hη₁_land := P.hη₁_land, hδ_strip_cφ := P.hδ_strip_cφ, hδ_strip_land := P.hδ_strip_land
    hδ_strip_δ₀ := P.hδ_strip_δ₀, hδ_strip_W := P.hδ_strip_W, hη_fold_η₁ := P.hη_fold_η₁
    hη_fold_strip := P.hη_fold_strip, hδ_tube_strip := P.hδ_tube_strip
    hδ_tube_δ₀ := P.hδ_tube_δ₀, hδ_tube_c₃ := P.hδ_tube_c₃
    hδ_tube_sL := by dsimp [CaptureBounds.reflect]; linarith [P.hδ_tube_sR]
    hδ_tube_sR := by dsimp [CaptureBounds.reflect]; linarith [P.hδ_tube_sL]
    hδ_tube_gap := by simp only [neg_neg]; linarith [P.hδ_tube_gap] }

namespace SectionParams

variable {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {xA xm xM xC : ℝ}
  {h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC}

/-- Upper-left attracting tube above `y₀` along the left slow branch. -/
@[expose] def InUpperLeftTube {C : CaptureBounds h} (P : SectionParams C) (p : ℝ × ℝ) : Prop :=
  p.1 ∈ Icc (xA - C.δ₂ / 2) (C.x₀ + P.δSec) ∧ p.2 ∈ Icc C.y₀ (φ xA + P.δY) ∧
    |p.2 - φ p.1| ≤ P.δTube

/-- Lower-right attracting tube below `y₀` along the right slow branch. -/
@[expose] def InLowerRightTube {C : CaptureBounds h} (P : SectionParams C) (p : ℝ × ℝ) : Prop :=
  p.1 ∈ Icc (C.x₀R - P.δSec) (xC + C.δ₂ / 2) ∧ p.2 ∈ Icc (φ xC - P.δY) C.y₀ ∧
    |p.2 - φ p.1| ≤ P.δTube

/-- Horizontal transverse Poincaré section `Σ_L` on the left slow branch. -/
@[expose] def InLeftSection {C : CaptureBounds h} (P : SectionParams C) (p : ℝ × ℝ) : Prop :=
  p.1 ∈ Icc (C.x₀ - P.δSec) (C.x₀ + P.δSec) ∧ p.2 = C.y₀ ∧ |p.2 - φ p.1| ≤ P.δTube

/-- Horizontal transverse Poincaré section `Σ_R` on the right slow branch. -/
@[expose] def InRightSection {C : CaptureBounds h} (P : SectionParams C) (p : ℝ × ℝ) : Prop :=
  p.1 ∈ Icc (C.x₀R - P.δSec) (C.x₀R + P.δSec) ∧ p.2 = C.y₀ ∧ |p.2 - φ p.1| ≤ P.δTube

/-- Reflection exchanges the upper-left and lower-right tubes. -/
@[simp] lemma inUpperLeftTube_reflect {C : CaptureBounds h} (P : SectionParams C) (p : ℝ × ℝ) :
    P.reflect.InUpperLeftTube (-p) ↔ P.InLowerRightTube p := by
  simp only [InUpperLeftTube, InLowerRightTube, SectionParams.reflect, CaptureBounds.reflect,
    mem_Icc, Prod.fst_neg, Prod.snd_neg, neg_neg]
  rw [show -p.2 - -φ p.1 = -(p.2 - φ p.1) by ring, abs_neg]
  constructor <;> rintro ⟨⟨a, b⟩, ⟨c, d⟩, e⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, e⟩

/-- Reflection maps the left section of `P.reflect` to the right section of `P`. -/
@[simp] lemma inLeftSection_reflect {C : CaptureBounds h} (P : SectionParams C) (p : ℝ × ℝ) :
    P.reflect.InLeftSection (-p) ↔ P.InRightSection p := by
  simp only [InLeftSection, InRightSection, SectionParams.reflect, CaptureBounds.reflect,
    mem_Icc, Prod.fst_neg, Prod.snd_neg, neg_neg]
  rw [show -p.2 - -φ p.1 = -(p.2 - φ p.1) by ring, abs_neg]
  constructor <;> rintro ⟨⟨a, b⟩, c, d⟩ <;> exact ⟨⟨by linarith, by linarith⟩, by linarith, d⟩

/-- Reflection maps the right section of `P.reflect` to the left section of `P`. -/
@[simp] lemma inRightSection_reflect {C : CaptureBounds h} (P : SectionParams C) (p : ℝ × ℝ) :
    P.reflect.InRightSection (-p) ↔ P.InLeftSection p := by
  simp only [InLeftSection, InRightSection, SectionParams.reflect, CaptureBounds.reflect,
    mem_Icc, Prod.fst_neg, Prod.snd_neg, neg_neg]
  rw [show -p.2 - -φ p.1 = -(p.2 - φ p.1) by ring, abs_neg]
  constructor <;> rintro ⟨⟨a, b⟩, c, d⟩ <;> exact ⟨⟨by linarith, by linarith⟩, by linarith, d⟩

private lemma left_upper_slope_bound {C : CaptureBounds h} (P : SectionParams C) {u : ℝ}
    (hu : u ∈ Icc (xA - C.δ₂ / 2) (C.x₀ + P.δSec)) :
    C.c₁ * ((xm - C.x₀) / 2) ≤ -deriv φ u := by
  nlinarith [(C.hleft_dphi u ⟨by linarith [hu.1, C.hδ₂_le, C.hδ₂_pos],
    by linarith [hu.2, C.hx₀.2, P.hδ_sec_L1]⟩).1, C.hc₁, hu.2, P.hδ_sec_L1, C.hx₀.2]

/-- Quantitative lower bound on `|φ u - C.y₀|` along the upper-left interval. -/
lemma phi_sub_y₀_lower {C : CaptureBounds h} (P : SectionParams C) {u : ℝ}
    (hu : u ∈ Icc (xA - C.δ₂ / 2) (C.x₀ + P.δSec)) :
    C.c₁ * ((xm - C.x₀) / 2) * |u - C.x₀| ≤ |φ u - C.y₀| := by
  have hx0_m : C.x₀ ∈ Icc (xA - C.δ₂ / 2) (C.x₀ + P.δSec) :=
    ⟨by linarith [C.hx₀.1, C.hδ₂_pos], by linarith [P.hδ_sec_pos]⟩
  have hsubI : ∀ a b, a ∈ Icc (xA - C.δ₂ / 2) (C.x₀ + P.δSec) →
      b ∈ Icc (xA - C.δ₂ / 2) (C.x₀ + P.δSec) → Icc a b ⊆ I := fun a b ha hb t ht ↦
    C.mem_I_left ⟨by linarith [ha.1, ht.1, C.hδ₂_le, C.hδ₂_pos],
      by linarith [hb.2, ht.2, C.hx₀.2, C.hδ₀_pos, P.hδ_sec_L1]⟩
  have hs0 : 0 ≤ C.c₁ * ((xm - C.x₀) / 2) := mul_nonneg C.hc₁.le (by linarith [C.hx₀.2])
  rcases le_total u C.x₀ with hle | hle
  · have hmvt := CaptureBounds.phi_mvt_of_neg_deriv_ge h hle (hsubI u C.x₀ hu hx0_m)
      fun t ht ↦ P.left_upper_slope_bound ⟨hu.1.trans ht.1, ht.2.trans hx0_m.2⟩
    rw [C.hφx₀] at hmvt
    rw [abs_of_nonpos (sub_nonpos.mpr hle),
      abs_of_nonneg ((mul_nonneg hs0 (sub_nonneg.mpr hle)).trans hmvt)]; linarith
  · have hmvt := CaptureBounds.phi_mvt_of_neg_deriv_ge h hle (hsubI C.x₀ u hx0_m hu)
      fun t ht ↦ P.left_upper_slope_bound ⟨hx0_m.1.trans ht.1, ht.2.trans hu.2⟩
    rw [C.hφx₀] at hmvt
    have : 0 ≤ C.y₀ - φ u := (mul_nonneg hs0 (sub_nonneg.mpr hle)).trans hmvt
    rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonpos (by linarith)]; linarith

end SectionParams

end CaptureBundle

/-! ## 3. Capture Combinator and One-Sided Region Capture Theorems -/

section OneSidedCapture

variable {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {xA xm xM xC : ℝ}
  {h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC}

/-- Uniform forward capture from region `A` to region `B` inside the closed `2 * C.δW`-thickening
of `singularCycleClosure φ xA xm xM xC` for all sufficiently small `ε > 0`. -/
@[expose] def Captures (C : CaptureBounds h) (A B : ℝ × ℝ → Prop) : Prop :=
  ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
    ∀ (Vtilde : ℝ × ℝ → ℝ × ℝ) (L : ℝ≥0) (hLip : LipschitzWith L Vtilde),
      (∀ p ∈ Metric.cthickening (3 * C.δW) (singularCycleClosure φ xA xm xM xC),
        Vtilde p = slowFastField ε f g p) →
      ∀ p₀, A p₀ → ∃ t_hit : ℝ, 0 ≤ t_hit ∧
        (∀ t ∈ Icc 0 t_hit, globalSolution Vtilde hLip p₀ t ∈
          Metric.cthickening (2 * C.δW) (singularCycleClosure φ xA xm xM xC)) ∧
        B (globalSolution Vtilde hLip p₀ t_hit)

/-- Monotonicity of `Captures` in its source and target predicates. -/
lemma Captures.mono {C : CaptureBounds h} {A A' B B' : ℝ × ℝ → Prop}
    (hC : Captures C A B) (hA : ∀ p, A' p → A p) (hB : ∀ p, B p → B' p) : Captures C A' B' := by
  obtain ⟨ε₀, hε₀, hcap⟩ := hC
  exact ⟨ε₀, hε₀, fun ε hε V L hL hVt p₀ hp₀ ↦
    let ⟨t, ht, hK, hBt⟩ := hcap ε hε V L hL hVt p₀ (hA p₀ hp₀); ⟨t, ht, hK, hB _ hBt⟩⟩

/-- Sequential composition of `Captures` via the flow semigroup property. -/
lemma Captures.trans {C : CaptureBounds h} {A B D : ℝ × ℝ → Prop}
    (h1 : Captures C A B) (h2 : Captures C B D) : Captures C A D := by
  obtain ⟨ε₁, hε₁, hc1⟩ := h1; obtain ⟨ε₂, hε₂, hc2⟩ := h2
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε V L hL hVt p₀ hp₀ ↦ ?_⟩
  obtain ⟨t₁, ht₁, hK₁, hB⟩ := hc1 ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩ V L hL hVt p₀ hp₀
  obtain ⟨t₂, ht₂, hK₂, hD⟩ := hc2 ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩ V L hL hVt _ hB
  exact ⟨t₁ + t₂, add_nonneg ht₁ ht₂, concat_trajectory hL hK₁ hK₂,
    by simpa only [globalSolution_add] using hD⟩

/-- Union of source regions for `Captures`. -/
lemma Captures.or_left {C : CaptureBounds h} {A₁ A₂ B : ℝ × ℝ → Prop}
    (h1 : Captures C A₁ B) (h2 : Captures C A₂ B) : Captures C (fun p ↦ A₁ p ∨ A₂ p) B := by
  obtain ⟨ε₁, hε₁, hc1⟩ := h1; obtain ⟨ε₂, hε₂, hc2⟩ := h2
  exact ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε V L hL hVt p₀ hp₀ ↦ hp₀.elim
    (hc1 ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩ V L hL hVt p₀)
    (hc2 ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩ V L hL hVt p₀)⟩

/-- Reflection transport of `Captures` from `C.reflect` back to `C`. -/
lemma Captures.reflect {C : CaptureBounds h} {A B : ℝ × ℝ → Prop}
    (hC : Captures C.reflect A B) : Captures C (fun p ↦ A (-p)) (fun p ↦ B (-p)) := by
  obtain ⟨ε₀, hε₀, hc⟩ := hC
  refine ⟨ε₀, hε₀, fun ε hε V L hL hVt p₀ hp₀ ↦ ?_⟩
  have hVt' : ∀ p ∈ Metric.cthickening (3 * C.reflect.δW)
      (singularCycleClosure (fun u ↦ -φ (-u)) (-xC) (-xM) (-xm) (-xA)),
      (fun q ↦ -V (-q)) p =
        slowFastField ε (fun x y ↦ -f (-x) (-y)) (fun x y ↦ -g (-x) (-y)) p := fun p hp ↦ by
    rw [singularCycleClosure_reflect, cthickening_preimage_neg] at hp
    dsimp only; rw [hVt (-p) hp]
    simpa only [neg_neg] using (slowFastField_reflect ε f g (-p)).symm
  obtain ⟨t, ht, hK, hB⟩ := hc ε hε (fun q ↦ -V (-q)) L (lipschitzWith_reflect hL) hVt' (-p₀) hp₀
  refine ⟨t, ht, fun s hs ↦ ?_, by rwa [globalSolution_neg_conj] at hB⟩
  have hm := hK s hs
  rwa [singularCycleClosure_reflect, cthickening_preimage_neg, mem_preimage,
    globalSolution_neg_conj, neg_neg] at hm

/-- Zero-time capture when the source region already lies inside `K₂` and satisfies the target. -/
lemma Captures.zero_of_mem {C : CaptureBounds h} {A B : ℝ × ℝ → Prop}
    (hAB : ∀ p, A p →
      p ∈ Metric.cthickening (2 * C.δW) (singularCycleClosure φ xA xm xM xC) ∧ B p) :
    Captures C A B :=
  ⟨1, one_pos, fun _ _ V _ hL _ p₀ hp₀ ↦
    ⟨0, le_rfl, fun t ht ↦ by rw [le_antisymm ht.2 ht.1, globalSolution_zero]; exact (hAB p₀ hp₀).1,
     by rw [globalSolution_zero]; exact (hAB p₀ hp₀).2⟩⟩

/-- Every trajectory starting in the upper-left tube stays in the `2 δW`-thickening and hits the
left Poincaré section `Σ_L` in finite forward time for all sufficiently small `ε > 0`. -/
theorem capture_upper_left_tube_to_section (C : CaptureBounds h) (P : SectionParams C) :
    Captures C P.InUpperLeftTube P.InLeftSection := by
  set s_L : ℝ := C.c₁ * ((xm - C.x₀) / 2)
  have hs_L : 0 < s_L := mul_pos C.hc₁ (half_pos (sub_pos.mpr C.hx₀.2))
  have hmem : ∀ p : ℝ × ℝ, P.InUpperLeftTube p →
      p.1 ∈ Icc (xA - C.δ₀) (xm + C.δ₀) ∧ |p.2 - φ p.1| ≤ C.δ₀ := fun p hp ↦
    ⟨⟨by linarith [hp.1.1, C.hδ₂_le, C.hδ₂_pos],
      by linarith [hp.1.2, C.hx₀.2, P.hδ_sec_L1, C.hδ₀_pos]⟩,
     by linarith [hp.2.2, P.hδ_tube_δ₀, C.hδ₀_pos]⟩
  have hsec : ∀ p : ℝ × ℝ, P.InUpperLeftTube p → p.2 = C.y₀ → P.InLeftSection p := fun p hp hy ↦ by
    have h1 : s_L * |p.1 - C.x₀| ≤ |p.2 - φ p.1| := by
      have := P.phi_sub_y₀_lower hp.1; rwa [← hy, abs_sub_comm (φ p.1) p.2] at this
    have hle : |p.1 - C.x₀| ≤ P.δSec := by
      dsimp [s_L] at h1 hs_L; nlinarith [hp.2.2, P.hδ_tube_sL, P.hδ_sec_pos, hs_L]
    exact ⟨⟨by linarith [(abs_le.mp hle).1], by linarith [(abs_le.mp hle).2]⟩, hy, hp.2.2⟩
  refine ⟨s_L * C.mY * P.δTube / (2 * C.MG),
    by have := C.hm_y; have := P.hδ_tube_pos; have := C.hMg_pos; positivity,
    fun ε hε Vtilde L hLip hVt p₀ hp₀ ↦ ?_⟩
  rcases hp₀.2.1.1.eq_or_lt with hy_eq | hy_lt
  · exact ⟨0, le_rfl, fun t ht ↦ by
      rw [le_antisymm ht.2 ht.1, globalSolution_zero]
      exact C.hleft_box_K _ (hmem p₀ hp₀).1 _ (hmem p₀ hp₀).2,
     by rw [globalSolution_zero]; exact hsec p₀ hp₀ hy_eq.symm⟩
  · set z := globalSolution Vtilde hLip p₀
    have hz_cont := continuous_globalSolution_apply Vtilde hLip p₀
    have hz0 : z 0 = p₀ := globalSolution_zero Vtilde hLip p₀
    set T : ℝ := (φ xA + P.δY - C.y₀) / C.mG + 1
    have hT_pos : 0 < T := by
      have : 0 < φ xA + P.δY - C.y₀ := by
        rw [C.hy₀, h.anchor_left]; linarith [(IsRelaxationOscillatorOn.phi_xm_lt_phi_xM h),
          P.hδ_y_pos]
      have := C.hm_g; positivity
    let ψ : ℝ → ℝ := fun t ↦ (z t).2 - C.y₀
    let hb : Fin 5 → ℝ → ℝ
      | ⟨0, _⟩ => fun t ↦ P.δTube - ((z t).2 - C.phiClamp (z t).1)
      | ⟨1, _⟩ => fun t ↦ P.δTube - (C.phiClamp (z t).1 - (z t).2)
      | ⟨2, _⟩ => fun t ↦ (φ xA + P.δY) - (z t).2
      | ⟨3, _⟩ => fun t ↦ (z t).1 - (xA - C.δ₂ / 2)
      | ⟨4, _⟩ => fun t ↦ (C.x₀ + P.δSec) - (z t).1
    have hx_oo : ∀ {x}, x ∈ Icc (xA - C.δ₂ / 2) (C.x₀ + P.δSec) →
        x ∈ Ioo (xA - 4 * C.δW) (xC + 4 * C.δW) := fun hx ↦
      ⟨by linarith [hx.1, C.hδ₂_le, C.hδ₂_pos, C.hδ₀_W, C.hδW_pos],
       by linarith [hx.2, C.hx₀.2, P.hδ_sec_L1, h.xm_lt_xM, h.xM_lt_xC, C.hδW_pos]⟩
    have htube : ∀ {s}, 0 ≤ ψ s ∧ (∀ i, 0 ≤ hb i s) → P.InUpperLeftTube (z s) := fun {s} hg ↦ by
      have h0 := hg.2 0; have h1 := hg.2 1; have h2 := hg.2 2
      have h3 := hg.2 3; have h4 := hg.2 4; dsimp [ψ, hb] at hg h0 h1 h2 h3 h4
      have hx : (z s).1 ∈ Icc (xA - C.δ₂ / 2) (C.x₀ + P.δSec) := ⟨by linarith, by linarith⟩
      have hpc := C.phiClamp_eq (Ioo_subset_Icc_self (hx_oo hx))
      exact ⟨hx, ⟨by linarith [hg.1], by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hpc0 : C.phiClamp p₀.1 = φ p₀.1 := C.phiClamp_eq (Ioo_subset_Icc_self (hx_oo hp₀.1))
    obtain ⟨t_hit, ht_hit, hψ_hit, hgood_hit⟩ :=
      exists_first_hit_in_trapping_box (ψ := ψ) (hb := hb) hT_pos
      (hz_cont.snd.sub continuous_const)
      (fun i ↦ by
        have hcp := C.continuous_phiClamp.comp hz_cont.fst
        fin_cases i <;> [exact continuous_const.sub (hz_cont.snd.sub hcp);
          exact continuous_const.sub (hcp.sub hz_cont.snd); exact continuous_const.sub hz_cont.snd;
          exact hz_cont.fst.sub continuous_const; exact continuous_const.sub hz_cont.fst])
      (by dsimp [ψ]; rw [hz0]; linarith)
      (fun i ↦ by
        fin_cases i <;> (dsimp [hb]; rw [hz0]; try rw [hpc0]
                         linarith [(abs_le.mp hp₀.2.2).1, (abs_le.mp hp₀.2.2).2,
                           hp₀.2.1.2, hp₀.1.1, hp₀.1.2]))
      (fun s hs hgood i ↦ by
        have ht := htube (hgood s ⟨hs.1, le_rfl⟩); have hbm := hmem _ ht
        have hK := C.hleft_box_K _ hbm.1 _ hbm.2; have hg := C.hleft_g _ hbm.1 _ hbm.2
        have hd1 := C.hasDerivAt_fst_of_mem_K2 hLip hVt hK
        have hd2 := C.hasDerivAt_snd_of_mem_K2 hLip hVt hK
        have hdp := C.hasDerivAt_phiClamp_fst hLip hVt hK (hx_oo ht.1)
        have hpc := C.phiClamp_eq (Ioo_subset_Icc_self (hx_oo ht.1))
        fin_cases i
        · refine ⟨_, (hasDerivAt_const _ _).fun_sub (hd2.fun_sub hdp), fun h0 ↦ ?_⟩
          have hval : (z s).2 - φ (z s).1 = P.δTube := by dsimp [hb] at h0; linarith
          have hf := C.hleft_f_above _ hbm.1 _ (by linarith [P.hδ_tube_pos])
            (by linarith [P.hδ_tube_δ₀, C.hδ₀_pos])
          have : 0 < (-deriv φ (z s).1) * (-f (z s).1 (z s).2 / ε) :=
            mul_pos (lt_of_lt_of_le hs_L (P.left_upper_slope_bound ht.1))
              (div_pos (by nlinarith [C.hm_y, P.hδ_tube_pos]) hε.1)
          linarith [show deriv φ (z s).1 * (f (z s).1 (z s).2 / ε) =
            (-deriv φ (z s).1) * (-f (z s).1 (z s).2 / ε) by ring, hg.2, C.hm_g]
        · refine ⟨_, (hasDerivAt_const _ _).fun_sub (hdp.fun_sub hd2), fun h0 ↦ ?_⟩
          have hval : φ (z s).1 - (z s).2 = P.δTube := by dsimp [hb] at h0; linarith
          have hf := C.hleft_f_below _ hbm.1 _ (by linarith [P.hδ_tube_pos])
            (by linarith [P.hδ_tube_δ₀, C.hδ₀_pos])
          rw [hval] at hf; have h1 := P.left_upper_slope_bound ht.1
          have hmul := mul_le_mul h1 (div_le_div_of_nonneg_right hf hε.1.le)
            (div_nonneg (mul_nonneg C.hm_y.le P.hδ_tube_pos.le) hε.1.le) (hs_L.le.trans h1)
          have hbig : 2 * C.MG < s_L * (C.mY * P.δTube / ε) := by
            rw [show s_L * (C.mY * P.δTube / ε) = (s_L * C.mY * P.δTube) / ε by ring,
              lt_div_iff₀ hε.1]
            have := C.hMg_pos; linarith [(lt_div_iff₀ (by positivity : 0 < 2 * C.MG)).mp hε.2]
          dsimp [s_L] at hbig
          linarith [show -(deriv φ (z s).1 * (f (z s).1 (z s).2 / ε) - g (z s).1 (z s).2) =
            (-deriv φ (z s).1) * (f (z s).1 (z s).2 / ε) + g (z s).1 (z s).2 by ring,
            hg.1, C.hm_g, C.hMg]
        · exact ⟨_, (hasDerivAt_const _ _).fun_sub hd2, fun _ ↦ by linarith [hg.2, C.hm_g]⟩
        · refine ⟨_, hd1.sub_const _, fun h0 ↦ False.elim ?_⟩
          have hxL : (z s).1 = xA - C.δ₂ / 2 := by dsimp [hb] at h0; linarith
          have hmvt := CaptureBounds.phi_mvt_of_neg_deriv_ge h (a := xA - C.δ₂ / 2) (b := xA)
            (s := C.c₃) (by linarith [C.hδ₂_pos])
            (fun u hu ↦ C.mem_I_left ⟨by linarith [hu.1, C.hδ₂_le, C.hδ₂_pos],
              by linarith [hu.2, h.xA_lt_xm, C.hδ₀_pos]⟩)
            (fun u hu ↦ (C.hland_A_dphi u ⟨by linarith [hu.1, C.hδ₂_pos],
              by linarith [hu.2, C.hδ₂_pos]⟩).1)
          have hphi := (abs_le.mp ht.2.2).1; rw [hxL] at hphi
          nlinarith [ht.2.1.2, P.hδ_y_c₃, P.hδ_tube_c₃, C.hc₃, C.hδ₂_pos]
        · refine ⟨_, (hasDerivAt_const _ _).fun_sub hd1, fun h0 ↦ False.elim ?_⟩
          have hxR : (z s).1 = C.x₀ + P.δSec := by dsimp [hb] at h0; linarith
          have h1 := P.phi_sub_y₀_lower ht.1
          rw [hxR, show C.x₀ + P.δSec - C.x₀ = P.δSec by ring, abs_of_pos P.hδ_sec_pos] at h1
          have hle : φ (C.x₀ + P.δSec) ≤ C.y₀ := by
            rw [← C.hφx₀]; exact C.phi_strictAntiOn_left.antitoneOn
              ⟨by linarith [C.hx₀.1, C.hδ₀_pos], C.hx₀.2.le⟩
              ⟨by linarith [C.hx₀.1, C.hδ₀_pos, P.hδ_sec_pos],
                by linarith [C.hx₀.2, P.hδ_sec_L1]⟩ (by linarith [P.hδ_sec_pos])
          rw [abs_of_nonpos (sub_nonpos.mpr hle)] at h1
          have hphi := (abs_le.mp ht.2.2).2; rw [hxR] at hphi
          linarith [ht.2.1.1, P.hδ_tube_sL, P.hδ_tube_pos])
      (fun hfull ↦ by
        have hdec := C.y_le_sub_mul_left hLip hVt hT_pos.le fun r hr ↦
          hmem _ (htube ⟨(hfull r hr).1.le, (hfull r hr).2⟩)
        have hmT : C.mG * T = (φ xA + P.δY - C.y₀) + C.mG := by
          dsimp [T]; field_simp [C.hm_g.ne']
        have hψT := (hfull T ⟨hT_pos.le, le_rfl⟩).1; dsimp [ψ] at hψT
        linarith [hp₀.2.1.2, C.hm_g])
    exact ⟨t_hit, ht_hit.1, fun s hs ↦
      C.hleft_box_K _ (hmem _ (htube (hgood_hit s hs))).1 _ (hmem _ (htube (hgood_hit s hs))).2,
      hsec _ (htube (hgood_hit t_hit ⟨ht_hit.1, le_rfl⟩)) (by dsimp [ψ] at hψ_hit; linarith)⟩

/-- Every trajectory starting in the landing box near `(xC, φ xC)` contracts rapidly onto the
right slow branch and enters the lower-right tube in time `O(ε |log ε|)`. -/
theorem capture_landing_box_to_lower_right_tube (C : CaptureBounds h) (P : SectionParams C) :
    Captures C (fun p ↦ p.1 ∈ Icc (xC - C.δ₂ / 2) (xC + C.δ₂ / 2) ∧ |p.2 - φ xC| ≤ P.δLand)
      P.InLowerRightTube := by
  set a₀ : ℝ := C.c₃ * C.mY; set δ_init : ℝ := (C.C₃ + 1) * C.δ₂
  set B_t : ℝ := P.δLand / (4 * (C.MG + 1))
  have ha₀ : 0 < a₀ := mul_pos C.hc₃ C.hm_y
  have hδi : 0 < δ_init := by have := C.hC₃_pos; have := C.hδ₂_pos; positivity
  have hMg : 0 < C.MG := C.hMg_pos
  have hBt : 0 < B_t := by have := P.hδ_land_pos; positivity
  obtain ⟨ε₂a, hε₂a, hT2a⟩ := log_time_small ha₀ (div_pos (mul_pos ha₀ hδi) C.hm_g) hBt
  obtain ⟨ε₂b, hε₂b, hT2b⟩ := log_time_small ha₀ (div_pos (mul_pos ha₀ hδi) hMg) hBt
  set ε₂c : ℝ := a₀ * P.δTube / (4 * C.MG)
  have hmem_R : ∀ p : ℝ × ℝ, p.1 ∈ Icc (xC - C.δ₂ / 2) (xC + C.δ₂ / 2) →
      |p.2 - φ xC| ≤ 2 * P.δLand →
      p.1 ∈ Icc (xM - C.δ₀) (xC + C.δ₀) ∧ |p.2 - φ p.1| ≤ C.δ₀ ∧
        |p.2 - φ p.1| ≤ δ_init ∧ p.1 ∈ Ioo (xA - 4 * C.δW) (xC + 4 * C.δW) := fun p hx hy ↦ by
    have hx_abs : |p.1 - xC| ≤ C.δ₂ / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hphi := (C.phi_land_C_near (x := p.1)
      ⟨by linarith [hx.1, C.hδ₂_pos], by linarith [hx.2, C.hδ₂_pos]⟩).trans
      (mul_le_mul_of_nonneg_left hx_abs C.hC₃_pos.le)
    have hdiff : |p.2 - φ p.1| ≤ δ_init := by
      have ht := abs_sub_le p.2 (φ xC) (φ p.1); rw [abs_sub_comm (φ xC)] at ht
      dsimp [δ_init]; linarith [P.hδ_land_eq, P.hδ_y_C₃]
    exact ⟨⟨by linarith [hx.1, h.xM_lt_xC, C.hδ₂_le, C.hδ₂_pos],
        by linarith [hx.2, C.hδ₂_le, C.hδ₂_pos]⟩,
      by dsimp [δ_init] at hdiff; nlinarith [C.hδ₂_scale, C.hδ₂_pos, C.hC₃_pos], hdiff,
      ⟨by linarith [hx.1, h.xA_lt_xm, h.xm_lt_xM, h.xM_lt_xC, C.hδ₂_le, C.hδ₂_pos, C.hδ₀_W],
       by linarith [hx.2, C.hδ₂_le, C.hδ₂_pos, C.hδ₀_W]⟩⟩
  have hto_tube : ∀ p : ℝ × ℝ, p.1 ∈ Icc (xC - C.δ₂ / 2) (xC + C.δ₂ / 2) →
      |p.2 - φ xC| ≤ 2 * P.δLand → |p.2 - φ p.1| ≤ P.δTube → P.InLowerRightTube p :=
    fun p hx hy hφ ↦ ⟨⟨by linarith [hx.1, C.hδ₂_le, C.hδ₂_pos, C.hδ₀_R1, P.hδ_sec_pos], hx.2⟩,
      ⟨by linarith [(abs_le.mp hy).1, P.hδ_land_eq],
       by rw [C.hy₀]; linarith [(abs_le.mp hy).2, h.anchor_right, P.hδ_land_eq, P.hδ_y_gap,
         (IsRelaxationOscillatorOn.phi_xm_lt_phi_xM h)]⟩, hφ⟩
  have hphi_mvt : ∀ {a b}, a ≤ b → Icc a b ⊆ Icc (xC - C.δ₂) (xC + C.δ₂) →
      C.c₃ * (b - a) ≤ φ a - φ b := fun hab hsub ↦
    CaptureBounds.phi_mvt_of_neg_deriv_ge h hab (fun u hu ↦ C.mem_I_right
      ⟨by linarith [(hsub hu).1, h.xM_lt_xC, C.hδ₂_le], by linarith [(hsub hu).2, C.hδ₂_le]⟩)
      fun u hu ↦ (C.hland_C_dphi u (hsub hu)).1
  have hphi_L : C.c₃ * (C.δ₂ / 2) ≤ φ (xC - C.δ₂ / 2) - φ xC := by
    linarith [hphi_mvt (a := xC - C.δ₂ / 2) (b := xC) (by linarith [C.hδ₂_pos])
      fun u hu ↦ ⟨by linarith [hu.1, C.hδ₂_pos], by linarith [hu.2, C.hδ₂_pos]⟩]
  have hphi_R : C.c₃ * (C.δ₂ / 2) ≤ φ xC - φ (xC + C.δ₂ / 2) := by
    linarith [hphi_mvt (a := xC) (b := xC + C.δ₂ / 2) (by linarith [C.hδ₂_pos])
      fun u hu ↦ ⟨by linarith [hu.1, C.hδ₂_pos], by linarith [hu.2, C.hδ₂_pos]⟩]
  have hc3δ2 : 0 < C.c₃ * C.δ₂ := mul_pos C.hc₃ C.hδ₂_pos
  refine ⟨min ε₂a (min ε₂b ε₂c), lt_min hε₂a (lt_min hε₂b (by have := P.hδ_tube_pos; positivity)),
    fun ε hε Vtilde L hLip hVt p₀ ⟨hp₀x, hp₀y⟩ ↦ ?_⟩
  by_cases h_in : |p₀.2 - φ p₀.1| ≤ P.δTube
  · exact ⟨0, le_rfl, fun t ht ↦ by
      rw [le_antisymm ht.2 ht.1, globalSolution_zero]
      have hm := hmem_R p₀ hp₀x (by linarith [P.hδ_land_pos]); exact C.hright_box_K _ hm.1 _ hm.2.1,
     by rw [globalSolution_zero]; exact hto_tube p₀ hp₀x (by linarith [P.hδ_land_pos]) h_in⟩
  · set z := globalSolution Vtilde hLip p₀
    have hz_cont := continuous_globalSolution_apply Vtilde hLip p₀
    have hz0 : z 0 = p₀ := globalSolution_zero Vtilde hLip p₀
    let hb : Fin 4 → ℝ → ℝ
      | ⟨0, _⟩ => fun t ↦ (z t).2 - (φ xC - 2 * P.δLand)
      | ⟨1, _⟩ => fun t ↦ p₀.2 + (C.MG + 1) * t + P.δLand / 4 - (z t).2
      | ⟨2, _⟩ => fun t ↦ (z t).1 - (xC - C.δ₂ / 2)
      | ⟨3, _⟩ => fun t ↦ (xC + C.δ₂ / 2) - (z t).1
    have hbar_cont : ∀ i, Continuous (hb i) := fun i ↦ by
      fin_cases i <;> [exact hz_cont.snd.sub continuous_const;
        exact ((continuous_const.add (continuous_const.mul continuous_id)).add
          continuous_const).sub hz_cont.snd;
        exact hz_cont.fst.sub continuous_const; exact continuous_const.sub hz_cont.fst]
    have hbar_box : ∀ {T s}, s ∈ Icc 0 T → T ≤ B_t → (∀ i, 0 ≤ hb i s) →
        (z s).1 ∈ Icc (xC - C.δ₂ / 2) (xC + C.δ₂ / 2) ∧ |(z s).2 - φ xC| ≤ 2 * P.δLand :=
      fun {T s} hs hTB hbi ↦ by
        have hMT : (C.MG + 1) * T ≤ P.δLand / 4 := by
          simpa [show (C.MG + 1) * B_t = P.δLand / 4 by
            dsimp [B_t]; field_simp [(by positivity : C.MG + 1 ≠ 0)]] using
            mul_le_mul_of_nonneg_left hTB (by positivity : 0 ≤ C.MG + 1)
        have hMs := (mul_le_mul_of_nonneg_left hs.2 (by positivity : 0 ≤ C.MG + 1)).trans hMT
        have h0 := hbi 0; have h1 := hbi 1; have h2 := hbi 2; have h3 := hbi 3
        dsimp [hb] at h0 h1 h2 h3
        exact ⟨⟨by linarith, by linarith⟩,
          abs_le.mpr ⟨by linarith, by linarith [(abs_le.mp hp₀y).2, P.hδ_land_pos]⟩⟩
    have hbar0 : ∀ i, 0 ≤ hb i 0 := fun i ↦ by
      fin_cases i <;> (dsimp [hb]; rw [hz0]; linarith [(abs_le.mp hp₀y).1, P.hδ_land_pos,
        hp₀x.1, hp₀x.2])
    have hpc0 : C.phiClamp (z 0).1 = φ p₀.1 := by
      rw [hz0]; exact C.phiClamp_eq
        (Ioo_subset_Icc_self (hmem_R p₀ hp₀x (by linarith [P.hδ_land_pos])).2.2.2)
    have hrun : ∀ (ψ : ℝ → ℝ) (T : ℝ), 0 < T → T ≤ B_t → Continuous ψ → 0 < ψ 0 →
        (∀ s ∈ Icc 0 T, (∀ r ∈ Icc 0 s, 0 ≤ ψ r ∧ ∀ i, 0 ≤ hb i r) →
          ((z s).1 = xC - C.δ₂ / 2 → 0 < f (z s).1 (z s).2 / ε) ∧
          ((z s).1 = xC + C.δ₂ / 2 → 0 < -(f (z s).1 (z s).2 / ε))) →
        (¬ (∀ s ∈ Icc 0 T, 0 < ψ s ∧ ∀ i, 0 ≤ hb i s)) →
        (∀ t ∈ Icc 0 T, ψ t = 0 → (z t).1 ∈ Icc (xC - C.δ₂ / 2) (xC + C.δ₂ / 2) →
          |(z t).2 - φ xC| ≤ 2 * P.δLand → |(z t).2 - φ (z t).1| ≤ P.δTube) →
        ∃ t_hit : ℝ, 0 ≤ t_hit ∧
          (∀ t ∈ Icc 0 t_hit, z t ∈ Metric.cthickening (2 * C.δW)
            (singularCycleClosure φ xA xm xM xC)) ∧ P.InLowerRightTube (z t_hit) :=
      fun ψ T hT hTB hψc hψ0 hside hno hfin ↦ by
        obtain ⟨t_hit, ht_hit, hψ_hit, hgood_hit⟩ :=
          exists_first_hit_in_trapping_box hT hψc hbar_cont hψ0.le hbar0
          (fun s hs hgood i ↦ by
            have hbx := hbar_box hs hTB (hgood s ⟨hs.1, le_rfl⟩).2
            have hm := hmem_R _ hbx.1 hbx.2; have hK := C.hright_box_K _ hm.1 _ hm.2.1
            have hg := C.hright_g _ hm.1 _ hm.2.1
            have hd1 := C.hasDerivAt_fst_of_mem_K2 hLip hVt hK
            have hd2 := C.hasDerivAt_snd_of_mem_K2 hLip hVt hK
            fin_cases i
            · exact ⟨_, hd2.sub_const _, fun _ ↦ by linarith [hg.1, C.hm_g]⟩
            · exact ⟨_, hasDerivAt_upper_drift hd2, fun _ ↦ by linarith [hg.2]⟩
            · exact ⟨_, hd1.sub_const _,
                fun h0 ↦ (hside s hs hgood).1 (by dsimp [hb] at h0; linarith)⟩
            · exact ⟨_, (hasDerivAt_const _ _).fun_sub hd1,
                fun h0 ↦ by have := (hside s hs hgood).2 (by dsimp [hb] at h0; linarith); linarith⟩)
          hno
        have hbx_h := hbar_box ht_hit hTB (hgood_hit t_hit ⟨ht_hit.1, le_rfl⟩).2
        exact ⟨t_hit, ht_hit.1, fun s hs ↦
            let hbx := hbar_box ⟨hs.1, hs.2.trans ht_hit.2⟩ hTB (hgood_hit s hs).2
            C.hright_box_K _ (hmem_R _ hbx.1 hbx.2).1 _ (hmem_R _ hbx.1 hbx.2).2.1,
          hto_tube _ hbx_h.1 hbx_h.2 (hfin t_hit ht_hit hψ_hit hbx_h.1 hbx_h.2)⟩
    rcases lt_or_gt_of_ne (show p₀.2 ≠ φ p₀.1 by
      intro e; exact h_in (by simp [e, P.hδ_tube_pos.le])) with hlt | hgt
    · set T : ℝ := (ε / a₀) * Real.log (1 + a₀ * δ_init / C.mG / ε) + ε
      have hT_le : T ≤ B_t := hT2a ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
      refine hrun (fun t ↦ C.phiClamp (z t).1 - (z t).2) T
        (log_time_pos ha₀ (div_pos (mul_pos ha₀ hδi) C.hm_g) hε.1) hT_le
        ((C.continuous_phiClamp.comp hz_cont.fst).sub hz_cont.snd)
        (by rw [hpc0, hz0]; linarith) (fun s hs hgood ↦ ?_) (fun hfull ↦ ?_)
        (fun t _ hψt hx hy ↦ ?_)
      · have hbx := hbar_box hs hT_le (hgood s ⟨hs.1, le_rfl⟩).2
        have hm := hmem_R _ hbx.1 hbx.2; have hpc := C.phiClamp_eq (Ioo_subset_Icc_self hm.2.2.2)
        refine ⟨fun hxL ↦ ?_, fun hxR ↦ False.elim ?_⟩
        · have hgap : 0 < φ (z s).1 - (z s).2 := by
            rw [hxL]; linarith [(abs_le.mp hbx.2).2, P.hδ_land_eq, P.hδ_y_c₃, hphi_L, hc3δ2]
          exact div_pos (lt_of_lt_of_le (mul_pos C.hm_y hgap)
            (C.hright_f_below _ hm.1 _ (by linarith) (by linarith [(abs_le.mp hm.2.1).1]))) hε.1
        · have hψs := (hgood s ⟨hs.1, le_rfl⟩).1; rw [hpc, hxR] at hψs
          linarith [(abs_le.mp hbx.2).1, P.hδ_land_eq, P.hδ_y_c₃, hphi_R, hc3δ2]
      · exact not_all_nonneg_of_approach_ineq (u := fun t ↦ C.phiClamp (z t).1 - (z t).2)
          ha₀ C.hm_g hδi hε.1 ((C.continuous_phiClamp.comp hz_cont.fst).sub hz_cont.snd)
          (by rw [hpc0, hz0]
              linarith [(abs_le.mp (hmem_R p₀ hp₀x (by linarith [P.hδ_land_pos])).2.2.1).1])
          (fun s hs ↦ (hfull s hs).1.le)
          (fun s hs ↦
            let hbx := hbar_box (Ioo_subset_Icc_self hs) hT_le (hfull s (Ioo_subset_Icc_self hs)).2
            let hm := hmem_R _ hbx.1 hbx.2; let hK := C.hright_box_K _ hm.1 _ hm.2.1
            (C.hasDerivAt_phiClamp_fst hLip hVt hK hm.2.2.2).fun_sub
              (C.hasDerivAt_snd_of_mem_K2 hLip hVt hK))
          (fun s hs ↦ by
            have hbx := hbar_box (Ioo_subset_Icc_self hs) hT_le (hfull s (Ioo_subset_Icc_self hs)).2
            have hm := hmem_R _ hbx.1 hbx.2; have hpc :=
              C.phiClamp_eq (Ioo_subset_Icc_self hm.2.2.2)
            have hψs : 0 ≤ φ (z s).1 - (z s).2 := by
              have := (hfull s (Ioo_subset_Icc_self hs)).1.le; linarith
            have hf := C.hright_f_below _ hm.1 _ (by linarith) (by linarith [(abs_le.mp hm.2.1).1])
            have hdp := (C.hland_C_dphi (z s).1 ⟨by linarith [hbx.1.1, C.hδ₂_pos],
              by linarith [hbx.1.2, C.hδ₂_pos]⟩).1
            have hmul := mul_le_mul hdp (div_le_div_of_nonneg_right hf hε.1.le)
              (div_nonneg (mul_nonneg C.hm_y.le hψs) hε.1.le) (C.hc₃.le.trans hdp)
            have h1 : C.c₃ * (C.mY * (φ (z s).1 - (z s).2) / ε) =
                a₀ / ε * (C.phiClamp (z s).1 - (z s).2) := by rw [hpc]; dsimp [a₀]; ring
            have h2 : deriv φ (z s).1 * (f (z s).1 (z s).2 / ε) =
                -((-deriv φ (z s).1) * (f (z s).1 (z s).2 / ε)) := by ring
            linarith [(C.hright_g _ hm.1 _ hm.2.1).1])
      · have hpc := C.phiClamp_eq (Ioo_subset_Icc_self (hmem_R _ hx hy).2.2.2)
        rw [show (z t).2 - φ (z t).1 = 0 by linarith, abs_zero]; exact P.hδ_tube_pos.le
    · have hgt_t : P.δTube < p₀.2 - φ p₀.1 := by
        rw [abs_of_pos (sub_pos.mpr hgt)] at h_in; linarith
      set T : ℝ := (ε / a₀) * Real.log (1 + a₀ * δ_init / C.MG / ε) + ε
      have hT_le : T ≤ B_t := hT2b ε ⟨hε.1, lt_of_lt_of_le hε.2 ((min_le_right _ _).trans
        (min_le_left _ _))⟩
      have hεc : ε < ε₂c := lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_right _ _))
      refine hrun (fun t ↦ (z t).2 - C.phiClamp (z t).1 - P.δTube / 2) T
        (log_time_pos ha₀ (div_pos (mul_pos ha₀ hδi) hMg) hε.1) hT_le
        ((hz_cont.snd.sub (C.continuous_phiClamp.comp hz_cont.fst)).sub continuous_const)
        (by rw [hpc0, hz0]; linarith [P.hδ_tube_pos])
        (fun s hs hgood ↦ ?_) (fun hfull ↦ ?_) (fun t _ hψt hx hy ↦ ?_)
      · have hbx := hbar_box hs hT_le (hgood s ⟨hs.1, le_rfl⟩).2
        have hm := hmem_R _ hbx.1 hbx.2; have hpc := C.phiClamp_eq (Ioo_subset_Icc_self hm.2.2.2)
        have hψs := (hgood s ⟨hs.1, le_rfl⟩).1
        refine ⟨fun hxL ↦ False.elim ?_, fun _ ↦ ?_⟩
        · rw [hpc, hxL] at hψs
          linarith [(abs_le.mp hbx.2).2, P.hδ_tube_pos, P.hδ_land_eq, P.hδ_y_c₃, hphi_L, hc3δ2]
        · have hf := C.hright_f_above (z s).1 hm.1 (z s).2 (by linarith [hψs, hpc, P.hδ_tube_pos])
            (by linarith [(abs_le.mp hm.2.1).2])
          have hfn : f (z s).1 (z s).2 < 0 := by nlinarith [C.hm_y, P.hδ_tube_pos, hψs, hpc]
          linarith [div_neg_of_neg_of_pos hfn hε.1]
      · exact not_all_nonneg_of_approach_ineq
          (u := fun t ↦ (z t).2 - C.phiClamp (z t).1 - P.δTube / 2) ha₀ hMg hδi hε.1
          ((hz_cont.snd.sub (C.continuous_phiClamp.comp hz_cont.fst)).sub continuous_const)
          (by rw [hpc0, hz0]
              linarith [(abs_le.mp (hmem_R p₀ hp₀x (by linarith [P.hδ_land_pos])).2.2.1).2,
                P.hδ_tube_pos])
          (fun s hs ↦ (hfull s hs).1.le)
          (fun s hs ↦
            let hbx := hbar_box (Ioo_subset_Icc_self hs) hT_le (hfull s (Ioo_subset_Icc_self hs)).2
            let hm := hmem_R _ hbx.1 hbx.2; let hK := C.hright_box_K _ hm.1 _ hm.2.1
            ((C.hasDerivAt_snd_of_mem_K2 hLip hVt hK).fun_sub
              (C.hasDerivAt_phiClamp_fst hLip hVt hK hm.2.2.2)).sub_const (P.δTube / 2))
          (fun s hs ↦ by
            have hbx := hbar_box (Ioo_subset_Icc_self hs) hT_le (hfull s (Ioo_subset_Icc_self hs)).2
            have hm := hmem_R _ hbx.1 hbx.2; have hpc :=
              C.phiClamp_eq (Ioo_subset_Icc_self hm.2.2.2)
            have hd_ge : P.δTube / 2 ≤ (z s).2 - φ (z s).1 := by
              have := (hfull s (Ioo_subset_Icc_self hs)).1.le; linarith
            have hf := C.hright_f_above (z s).1 hm.1 (z s).2 (by linarith [P.hδ_tube_pos])
              (by linarith [(abs_le.mp hm.2.1).2])
            have hdp := (C.hland_C_dphi (z s).1 ⟨by linarith [hbx.1.1, C.hδ₂_pos],
              by linarith [hbx.1.2, C.hδ₂_pos]⟩).1
            have hmul := mul_le_mul hdp (div_le_div_of_nonneg_right (by linarith : C.mY *
              ((z s).2 - φ (z s).1) ≤ -f (z s).1 (z s).2) hε.1.le)
              (div_nonneg (mul_nonneg C.hm_y.le (by linarith [P.hδ_tube_pos])) hε.1.le)
              (C.hc₃.le.trans hdp)
            have hbig : 2 * C.MG < a₀ * P.δTube / (2 * ε) := by
              rw [lt_div_iff₀ (mul_pos two_pos hε.1)]
              linarith [(lt_div_iff₀ (by positivity : 0 < 4 * C.MG)).mp hεc]
            have h1 : C.c₃ * (C.mY * ((z s).2 - φ (z s).1) / ε) =
                (a₀ / ε) * ((z s).2 - C.phiClamp (z s).1 - P.δTube / 2) +
                a₀ * P.δTube / (2 * ε) := by rw [hpc]; dsimp [a₀]; ring
            have h2 : deriv φ (z s).1 * (f (z s).1 (z s).2 / ε) =
                (-deriv φ (z s).1) * (-f (z s).1 (z s).2 / ε) := by ring
            linarith [(C.hright_g _ hm.1 _ hm.2.1).2])
      · have hpc := C.phiClamp_eq (Ioo_subset_Icc_self (hmem_R _ hx hy).2.2.2)
        rw [show (z t).2 - φ (z t).1 = P.δTube / 2 by linarith,
          abs_of_pos (half_pos P.hδ_tube_pos)]; linarith [P.hδ_tube_pos]

private lemma exists_bottom_jump_strip_bounds (C : CaptureBounds h) (P : SectionParams C) :
    ∃ c_strip M_strip : ℝ, 0 < c_strip ∧ 0 < M_strip ∧
      ∀ x ∈ Icc (xm + P.η₁) (xC - C.δ₂ / 2), ∀ y, |y - φ xm| ≤ P.δStrip →
        (x, y) ∈ Metric.cthickening (2 * C.δW) (singularCycleClosure φ xA xm xM xC) ∧
        c_strip ≤ f x y ∧ |g x y| ≤ M_strip := by
  have hxm_lt : xm + P.η₁ < xC - C.δ₂ / 2 := by
    linarith [P.hη₁_δ₁, C.hδ₁_le, C.hδ₂_le, C.hδ₀_M, C.hδ₀_R1, C.hx₀_R.1, C.hx₀_R.2,
      C.hδ₀_pos, h.xm_lt_xM]
  set R : Set (ℝ × ℝ) :=
    Icc (xm + P.η₁) (xC - C.δ₂ / 2) ×ˢ Icc (φ xm - P.δStrip) (φ xm + P.δStrip)
  have hR_ne : R.Nonempty := ⟨(xm + P.η₁, φ xm), ⟨le_rfl, hxm_lt.le⟩,
    ⟨by linarith [P.hδ_strip_pos], by linarith [P.hδ_strip_pos]⟩⟩
  have hR_K2 : ∀ p ∈ R, p ∈ Metric.cthickening (2 * C.δW) (singularCycleClosure φ xA xm xM xC) :=
    fun p hp ↦ Metric.mem_cthickening_of_dist_le p (p.1, φ xm) (2 * C.δW) _
      (Or.inl (Or.inl (Or.inr ⟨⟨by linarith [hp.1.1, P.hη₁_pos],
        by linarith [hp.1.2, C.hδ₂_pos]⟩, rfl⟩)))
      (by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
        have : |p.2 - φ xm| ≤ P.δStrip := abs_le.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
        linarith [P.hδ_strip_W, C.hδW_pos])
  have hR_IJ : R ⊆ I ×ˢ J := fun p hp ↦
    ⟨C.hI_pad ⟨by linarith [hp.1.1, h.xA_lt_xm, P.hη₁_pos, C.hδW_pos],
       by linarith [hp.1.2, C.hδ₂_pos, C.hδW_pos]⟩,
     C.hJ_pad ⟨by linarith [hp.2.1, P.hδ_strip_W, C.hδW_pos],
       by linarith [hp.2.2, P.hδ_strip_W, (IsRelaxationOscillatorOn.phi_xm_lt_phi_xM h),
         C.hδW_pos]⟩⟩
  have hf_pos : ∀ p ∈ R, 0 < f p.1 p.2 := fun p hp ↦ by
    have hpg : φ xm + P.δStrip < φ p.1 ∧ φ p.1 ≤ φ xM := by
      rcases le_total p.1 xM with hle | hle
      · have hmono : StrictMonoOn φ (Icc xm xM) := strictMonoOn_of_deriv_pos (convex_Icc xm xM)
          (h.continuousOn_phi.mono fun t ht ↦
            h.Icc_sub_I ⟨h.xA_lt_xm.le.trans ht.1, ht.2.trans h.xM_lt_xC.le⟩)
          fun t ht ↦ by rw [interior_Icc] at ht; exact h.deriv_pos_mid ht.1 ht.2
        have h1 := hmono.monotoneOn ⟨by linarith [P.hη₁_pos],
          by linarith [P.hη₁_δ₁, C.hδ₁_le, C.hδ₀_M, C.hδ₀_pos, h.xm_lt_xM]⟩
          ⟨by linarith [hp.1.1, P.hη₁_pos], hle⟩ hp.1.1
        have h3 := (C.hfold_m_phi (xm + P.η₁)
          ⟨by linarith [P.hη₁_pos, C.hδ₁_pos], by linarith [P.hη₁_δ₁, C.hδ₁_pos]⟩).1
        rw [add_sub_cancel_left] at h3
        have : 0 < C.cφ * P.η₁ ^ 2 := by have := C.hc_φ; have := P.hη₁_pos; positivity
        exact ⟨by linarith [P.hδ_strip_cφ],
          hmono.monotoneOn ⟨by linarith [hp.1.1, P.hη₁_pos], hle⟩ ⟨h.xm_lt_xM.le, le_rfl⟩ hle⟩
      · have hanti : StrictAntiOn φ (Icc xM xC) := strictAntiOn_of_deriv_neg (convex_Icc xM xC)
          (h.continuousOn_phi.mono fun t ht ↦ h.mem_I_of_Icc_right ht.1 ht.2) fun t ht ↦ by
            rw [interior_Icc] at ht
            exact h.deriv_neg_right (h.mem_I_of_Icc_right ht.1.le ht.2.le) ht.1
        have h1 := hanti.antitoneOn ⟨hle, by linarith [hp.1.2, C.hδ₂_pos]⟩
          ⟨by linarith [C.hδ₂_le, C.hδ₂_pos, C.hδ₀_R1, C.hx₀_R.1, C.hx₀_R.2],
            by linarith [C.hδ₂_pos]⟩ hp.1.2
        have hmvt := CaptureBounds.phi_mvt_of_neg_deriv_ge h (a := xC - C.δ₂ / 2) (b := xC)
          (s := C.c₃) (by linarith [C.hδ₂_pos]) (fun u hu ↦ C.mem_I_right
            ⟨by linarith [hu.1, h.xM_lt_xC, C.hδ₂_le, C.hδ₂_pos], by linarith [hu.2, C.hδ₀_pos]⟩)
          (fun u hu ↦ (C.hland_C_dphi u
            ⟨by linarith [hu.1, C.hδ₂_pos], by linarith [hu.2, C.hδ₂_pos]⟩).1)
        have : 0 < C.c₃ * C.δ₂ := mul_pos C.hc₃ C.hδ₂_pos
        exact ⟨by linarith [h.anchor_right, P.hδ_strip_land, P.hδ_land_eq, P.hδ_y_c₃],
          hanti.antitoneOn ⟨le_rfl, h.xM_lt_xC.le⟩ ⟨hle, by linarith [hp.1.2, C.hδ₂_pos]⟩ hle⟩
    exact (IsRelaxationOscillatorOn.f_gt_zero_of_lt_on_Icc h)
      (hR_IJ hp).1 (by linarith [hp.2.2]) fun v hv ↦
      C.hJ_pad ⟨by linarith [hv.1, hp.2.1, P.hδ_strip_W, C.hδW_pos], by linarith [hv.2, C.hδW_pos]⟩
  obtain ⟨p₁, hp₁, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn hR_ne
    (h.smooth_f.continuousOn.mono hR_IJ)
  obtain ⟨p₂, _, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hR_ne
    (h.smooth_g.continuousOn.mono hR_IJ).abs
  exact ⟨f p₁.1 p₁.2, max (|g p₂.1 p₂.2|) 1, hf_pos p₁ hp₁, by positivity, fun x hx y hy ↦
    let hp : (x, y) ∈ R := ⟨hx, ⟨by linarith [(abs_le.mp hy).1], by linarith [(abs_le.mp hy).2]⟩⟩
    ⟨hR_K2 _ hp, hmin hp, (hmax hp).trans (le_max_left _ _)⟩⟩

/-- Every trajectory starting in the inner bottom fast-jump strip crosses horizontally to
`x = xC - C.δ₂ / 2` in time `O(ε)` and enters the landing box near `(xC, φ xC)`. -/
theorem capture_bottom_jump_strip_to_landing_box (C : CaptureBounds h) (P : SectionParams C) :
    Captures C (fun p ↦ p.1 ∈ Icc (xm + P.η₁) (xC - C.δ₂ / 2) ∧ |p.2 - φ xm| ≤ P.δStrip / 2)
      (fun p ↦ p.1 = xC - C.δ₂ / 2 ∧ |p.2 - φ xC| ≤ P.δLand) := by
  obtain ⟨c_s, M_s, hc_s, hM_s, hstrip⟩ := exists_bottom_jump_strip_bounds C P
  set α : ℝ := (xC - xm) / c_s + 1
  have hα : 0 < α := by
    have : 0 < xC - xm := by linarith [h.xm_lt_xM, h.xM_lt_xC]
    dsimp [α]; positivity
  refine ⟨P.δStrip / (4 * (M_s + 1) * α), by have := P.hδ_strip_pos; positivity,
    fun ε hε Vtilde L hLip hVt p₀ ⟨hp₀x, hp₀y⟩ ↦ ?_⟩
  rcases hp₀x.2.eq_or_lt with hx_eq | hx_lt
  · exact ⟨0, le_rfl, fun t ht ↦ by
      rw [le_antisymm ht.2 ht.1, globalSolution_zero]
      exact (hstrip _ hp₀x _ (by linarith [P.hδ_strip_pos])).1,
     ⟨by rw [globalSolution_zero, hx_eq],
      by rw [globalSolution_zero, h.anchor_right]; linarith [P.hδ_strip_land, P.hδ_strip_pos]⟩⟩
  · set z := globalSolution Vtilde hLip p₀
    have hz_cont := continuous_globalSolution_apply Vtilde hLip p₀
    have hz0 : z 0 = p₀ := globalSolution_zero Vtilde hLip p₀
    set T : ℝ := α * ε; have hT_pos : 0 < T := mul_pos hα hε.1
    have hMT : (M_s + 1) * T ≤ P.δStrip / 4 := by
      have := (lt_div_iff₀ (by positivity : 0 < 4 * (M_s + 1) * α)).mp hε.2; dsimp [T]; nlinarith
    let ψ : ℝ → ℝ := fun t ↦ (xC - C.δ₂ / 2) - (z t).1
    let hb : Fin 3 → ℝ → ℝ
      | ⟨0, _⟩ => fun t ↦ (z t).1 - (xm + P.η₁)
      | ⟨1, _⟩ => fun t ↦ p₀.2 + (M_s + 1) * t + P.δStrip / 4 - (z t).2
      | ⟨2, _⟩ => fun t ↦ (z t).2 - (p₀.2 - (M_s + 1) * t - P.δStrip / 4)
    have hbox : ∀ {s}, s ∈ Icc 0 T → 0 ≤ ψ s → (∀ i, 0 ≤ hb i s) →
        (z s).1 ∈ Icc (xm + P.η₁) (xC - C.δ₂ / 2) ∧ |(z s).2 - φ xm| ≤ P.δStrip :=
      fun hs hψs hbi ↦ by
        have hMs := (mul_le_mul_of_nonneg_left hs.2 (by positivity : 0 ≤ M_s + 1)).trans hMT
        have h0 := hbi 0; have h1 := hbi 1; have h2 := hbi 2; dsimp [ψ, hb] at hψs h0 h1 h2
        exact ⟨⟨by linarith, by linarith⟩,
          abs_le.mpr ⟨by linarith [(abs_le.mp hp₀y).1], by linarith [(abs_le.mp hp₀y).2]⟩⟩
    obtain ⟨t_hit, ht_hit, hψ_hit, hgood_hit⟩ :=
      exists_first_hit_in_trapping_box (ψ := ψ) (hb := hb) hT_pos (continuous_const.sub hz_cont.fst)
      (fun i ↦ by fin_cases i <;> [exact hz_cont.fst.sub continuous_const;
        exact ((continuous_const.add (continuous_const.mul continuous_id)).add
          continuous_const).sub hz_cont.snd;
        exact hz_cont.snd.sub ((continuous_const.sub
          (continuous_const.mul continuous_id)).sub continuous_const)])
      (by dsimp [ψ]; rw [hz0]; linarith)
      (fun i ↦ by fin_cases i <;> (dsimp [hb]; rw [hz0]; linarith [hp₀x.1, P.hδ_strip_pos]))
      (fun s hs hgood i ↦ by
        have hbx := hbox hs (hgood s ⟨hs.1, le_rfl⟩).1 (hgood s ⟨hs.1, le_rfl⟩).2
        have hst := hstrip _ hbx.1 _ hbx.2
        have hd1 := C.hasDerivAt_fst_of_mem_K2 hLip hVt hst.1
        have hd2 := C.hasDerivAt_snd_of_mem_K2 hLip hVt hst.1
        fin_cases i
        · exact ⟨_, hd1.sub_const _, fun _ ↦ div_pos (lt_of_lt_of_le hc_s hst.2.1) hε.1⟩
        · exact ⟨_, hasDerivAt_upper_drift hd2, fun _ ↦ by linarith [(abs_le.mp hst.2.2).2]⟩
        · exact ⟨_, hasDerivAt_lower_drift hd2, fun _ ↦ by linarith [(abs_le.mp hst.2.2).1]⟩)
      (fun hfull ↦ by
        have hst_f := fun s (hs : s ∈ Ioo 0 T) ↦
          let hbx := hbox (Ioo_subset_Icc_self hs) (hfull s (Ioo_subset_Icc_self hs)).1.le
            (hfull s (Ioo_subset_Icc_self hs)).2
          hstrip _ hbx.1 _ hbx.2
        have hinc := add_mul_le_of_deriv_ge (u := fun s ↦ (z s).1)
          (u' := fun s ↦ f (z s).1 (z s).2 / ε) (m := c_s / ε) hT_pos.le hz_cont.fst.continuousOn
          (fun s hs ↦ C.hasDerivAt_fst_of_mem_K2 hLip hVt (hst_f s hs).1)
          (fun s hs ↦ div_le_div_of_nonneg_right (hst_f s hs).2.1 hε.1.le)
        have hcalc : c_s / ε * T = (xC - xm) + c_s := by
          dsimp [T, α]; field_simp [hc_s.ne', hε.1.ne']
        have hT_pos_ψ := (hfull T ⟨hT_pos.le, le_rfl⟩).1
        dsimp [ψ] at hT_pos_ψ; rw [hz0] at hinc; linarith [hp₀x.1, P.hη₁_pos, C.hδ₂_pos, hc_s])
    have hbx_hit := hbox ht_hit (hgood_hit t_hit ⟨ht_hit.1, le_rfl⟩).1
      (hgood_hit t_hit ⟨ht_hit.1, le_rfl⟩).2
    exact ⟨t_hit, ht_hit.1, fun s hs ↦
      (hstrip _ (hbox ⟨hs.1, hs.2.trans ht_hit.2⟩ (hgood_hit s hs).1 (hgood_hit s hs).2).1 _
        (hbox ⟨hs.1, hs.2.trans ht_hit.2⟩ (hgood_hit s hs).1 (hgood_hit s hs).2).2).1,
      ⟨by dsimp [ψ] at hψ_hit; linarith,
       by rw [h.anchor_right]; linarith [hbx_hit.2, P.hδ_strip_land, P.hδ_strip_pos]⟩⟩

end OneSidedCapture

end PaperLib.ODE
