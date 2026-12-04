/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.MinkowskiGauge

import TauCeti.Analysis.Convex.MongeAmpere.Convergence

/-!
# Quantitative Interior Strict Convexity and Uniform Engulfing on Normalized Sections

This module proves that on any normalized Aleksandrov Monge–Ampère section `S ⊆ ℝⁿ` (`n ≥ 1`)
with `ball 0 r₁ ⊆ S ⊆ ball 0 r₂`, `u ∈ C(closure S)` convex on `S`, `u ≥ 0` on `S`, `u = 1` on
`frontier S`, and `lam • volume ≤ MA_u ≤ Lam • volume`, supporting planes at sublevel points
`z₀ ∈ {u ≤ s}` (`s ∈ (0, 1)`) stay uniformly separated from `1` on `frontier S`:
`∃ c_s > 0, ∀ p ∈ frontier S, c_s ≤ u p - u z₀ - ℓ (p - z₀)`.

Combining this quantitative boundary buffer with Caffarelli's interior engulfing theorem
(`TauCeti.exists_convexSection_subset_convexSection`) yields uniform quasi-symmetry and uniform
engulfing for all sections centered in `{u ≤ s}`.

## Main declarations

* `TauCeti.PDE.exists_interior_section_buffer`: quantitative boundary separation
  `c_s ≤ u p - u z₀ - ℓ (p - z₀)` for all `z₀ ∈ S` with `u z₀ ≤ s` and `p ∈ frontier S`.
* `TauCeti.PDE.interior_section_uniform_engulfing`: uniform boundary buffer, quasi-symmetry,
  and engulfing on `{x ∈ S | u x ≤ s}`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Section 5: Quantitative boundary buffer and uniform engulfing on `S_s` -/

/-- A convex function on `S` that extends continuously to `closure S` is convex on `closure S`. -/
private lemma convexOn_closure_of_continuousOn {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_conv : ConvexOn ℝ S u) (hu_cont : ContinuousOn u (closure S)) :
    ConvexOn ℝ (closure S) u := by
  refine ⟨hu_conv.1.closure, fun x hx y hy a b ha hb hab ↦ ?_⟩
  obtain ⟨xn, hxn_S, hxn_tend⟩ := mem_closure_iff_seq_limit.mp hx
  obtain ⟨yn, hyn_S, hyn_tend⟩ := mem_closure_iff_seq_limit.mp hy
  have hzn_S : ∀ k, a • xn k + b • yn k ∈ S := fun k ↦
    hu_conv.1 (hxn_S k) (hyn_S k) ha hb hab
  have hzn_tend : Tendsto (fun k ↦ a • xn k + b • yn k) atTop (𝓝 (a • x + b • y)) :=
    (tendsto_const_nhds.smul hxn_tend).add (tendsto_const_nhds.smul hyn_tend)
  have hux : Tendsto (fun k ↦ u (xn k)) atTop (𝓝 (u x)) :=
    (hu_cont x hx).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxn_tend
        (Eventually.of_forall fun k ↦ subset_closure (hxn_S k)))
  have huy : Tendsto (fun k ↦ u (yn k)) atTop (𝓝 (u y)) :=
    (hu_cont y hy).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hyn_tend
        (Eventually.of_forall fun k ↦ subset_closure (hyn_S k)))
  have huz : Tendsto (fun k ↦ u (a • xn k + b • yn k)) atTop (𝓝 (u (a • x + b • y))) :=
    (hu_cont _ (hu_conv.1.closure hx hy ha hb hab)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hzn_tend
        (Eventually.of_forall fun k ↦ subset_closure (hzn_S k)))
  refine le_of_tendsto_of_tendsto huz
    ((tendsto_const_nhds.mul hux).add (tendsto_const_nhds.mul huy))
    (Eventually.of_forall fun k ↦ ?_)
  simpa only [smul_eq_mul] using hu_conv.2 (hxn_S k) (hyn_S k) ha hb hab

/-- A convex function on a normalized section with boundary value `1` satisfies `u ≤ 1` on `S`. -/
private lemma convex_le_one_on_normalizedSection {n : ℕ} (hn : 1 ≤ n)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁r₂ : r₁ ≤ r₂)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hSo : IsOpen S) (hSc : Convex ℝ S)
    (hball₁ : ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ S)
    (hball₂ : S ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_conv : ConvexOn ℝ S u) (hu_cont : ContinuousOn u (closure S))
    (hu_fr : ∀ z ∈ frontier S, u z = 1) :
    ∀ x ∈ S, u x ≤ 1 := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hr₂ : 0 < r₂ := hr₁.trans_le hr₁r₂
  have hconv_cl := convexOn_closure_of_continuousOn hu_conv hu_cont
  intro x hx
  have hμx : minkowskiGauge S x < 1 :=
    (mem_iff_minkowskiGauge_lt_one hSo hSc hr₁ hball₁).mp hx
  by_cases h0 : x = 0
  · subst h0
    obtain ⟨e, he⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin n)) hr₁.le
    have hpos : 0 < minkowskiGauge S e :=
      lt_of_lt_of_le (div_pos (by linarith) hr₂) (div_le_minkowskiGauge hr₁ hr₂ hball₁ hball₂ e)
    have hpos' : 0 < minkowskiGauge S (-e) :=
      lt_of_lt_of_le (div_pos (by rw [norm_neg]; linarith) hr₂)
        (div_le_minkowskiGauge hr₁ hr₂ hball₁ hball₂ (-e))
    set a := minkowskiGauge S e
    set b := minkowskiGauge S (-e)
    have ha_fr : a⁻¹ • e ∈ frontier S := by
      rw [mem_frontier_iff_minkowskiGauge_eq_one hSo hSc hr₁ hball₁,
        minkowskiGauge_smul hr₁ hball₁ (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hb_fr : b⁻¹ • (-e) ∈ frontier S := by
      rw [mem_frontier_iff_minkowskiGauge_eq_one hSo hSc hr₁ hball₁,
        minkowskiGauge_smul hr₁ hball₁ (inv_nonneg.mpr hpos'.le), inv_mul_cancel₀ hpos'.ne']
    have h0comb : (0 : EuclideanSpace ℝ (Fin n)) =
        (a / (a + b)) • (a⁻¹ • e) + (b / (a + b)) • (b⁻¹ • (-e)) := by
      rw [smul_smul, smul_smul, div_mul_eq_mul_div, mul_inv_cancel₀ hpos.ne',
        div_mul_eq_mul_div, mul_inv_cancel₀ hpos'.ne', smul_neg]
      module
    have hle := hconv_cl.2 (frontier_subset_closure ha_fr) (frontier_subset_closure hb_fr)
      (show 0 ≤ a / (a + b) by positivity) (show 0 ≤ b / (a + b) by positivity)
      (by rw [← add_div, div_self (by linarith)])
    rw [← h0comb, hu_fr _ ha_fr, hu_fr _ hb_fr, smul_eq_mul, smul_eq_mul] at hle
    have : a / (a + b) * 1 + b / (a + b) * 1 = 1 := by
      rw [mul_one, mul_one, ← add_div, div_self (by linarith)]
    linarith
  · have hμ_pos : 0 < minkowskiGauge S x :=
      lt_of_lt_of_le (div_pos (norm_pos_iff.mpr h0) hr₂)
        (div_le_minkowskiGauge hr₁ hr₂ hball₁ hball₂ x)
    have hμn_pos : 0 < minkowskiGauge S (-x) :=
      lt_of_lt_of_le (div_pos (by rw [norm_neg]; exact norm_pos_iff.mpr h0) hr₂)
        (div_le_minkowskiGauge hr₁ hr₂ hball₁ hball₂ (-x))
    set a := minkowskiGauge S x
    set b := minkowskiGauge S (-x)
    have ha_fr : a⁻¹ • x ∈ frontier S := by
      rw [mem_frontier_iff_minkowskiGauge_eq_one hSo hSc hr₁ hball₁,
        minkowskiGauge_smul hr₁ hball₁ (inv_nonneg.mpr hμ_pos.le), inv_mul_cancel₀ hμ_pos.ne']
    have hb_fr : b⁻¹ • (-x) ∈ frontier S := by
      rw [mem_frontier_iff_minkowskiGauge_eq_one hSo hSc hr₁ hball₁,
        minkowskiGauge_smul hr₁ hball₁ (inv_nonneg.mpr hμn_pos.le), inv_mul_cancel₀ hμn_pos.ne']
    set t : ℝ := (a + a * b) / (a + b)
    have hab_pos : 0 < a + b := by linarith
    have ht_pos : 0 < t := by positivity
    have ht_lt1 : t < 1 := by
      rw [show t = (a + a * b) / (a + b) from rfl, div_lt_one hab_pos]; nlinarith
    have hxcomb : x = t • (a⁻¹ • x) + (1 - t) • (b⁻¹ • (-x)) := by
      rw [smul_smul, smul_smul, smul_neg, ← neg_smul, ← add_smul]
      have hcoef : t * a⁻¹ + -((1 - t) * b⁻¹) = 1 := by
        simp only [t]; field_simp [hab_pos.ne', hμ_pos.ne', hμn_pos.ne']; ring
      rw [hcoef, one_smul]
    have hle := hconv_cl.2 (frontier_subset_closure ha_fr) (frontier_subset_closure hb_fr)
      (show 0 ≤ t from ht_pos.le) (show 0 ≤ 1 - t by linarith) (by ring)
    rw [← hxcomb, hu_fr _ ha_fr, hu_fr _ hb_fr, smul_eq_mul, smul_eq_mul] at hle
    linarith

/-- Passing two-sided Aleksandrov Monge–Ampère bounds to a locally uniform limit on `S_∞`. -/
private lemma limit_mongeAmpereMeasure_bounds {n : ℕ} {r₁ r₂ lam Lam : ℝ}
    (hr₁ : 0 < r₁) (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    {S : ℕ → Set (EuclideanSpace ℝ (Fin n))} [∀ k, DecidablePred (· ∈ S k)]
    {S_inf : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ S_inf)]
    (hSo : ∀ k, IsOpen (S k)) (hSc : ∀ k, Convex ℝ (S k))
    (hball₁ : ∀ k, ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ S k)
    (hS_inf_o : IsOpen S_inf) (hS_inf_c : Convex ℝ S_inf)
    (hball₁_inf : ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ S_inf)
    (hball₂_inf : S_inf ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂)
    (hμ_unif : TendstoUniformlyOn (fun k x ↦ minkowskiGauge (S k) x) (minkowskiGauge S_inf)
      atTop (closedBall 0 (2 * r₂)))
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {u_inf : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_conv : ∀ k, ConvexOn ℝ (S k) (u k))
    (hMA_lo : ∀ k, (ENNReal.ofReal lam) • volume.restrict (S k) ≤
      TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ S k then (u k x : EReal) else ⊤))
    (hMA_hi : ∀ k, TauCeti.mongeAmpereMeasure volume
        (fun x ↦ if x ∈ S k then (u k x : EReal) else ⊤) ≤
      (ENNReal.ofReal Lam) • volume.restrict (S k))
    (hu_unif : TendstoUniformlyOn
      (fun k x ↦ if x ∈ S k then u k x else 1) u_inf atTop (closedBall 0 (2 * r₂)))
    (hu_inf_conv : ConvexOn ℝ S_inf u_inf) :
    (ENNReal.ofReal lam) • volume.restrict S_inf ≤
      TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ S_inf then (u_inf x : EReal) else ⊤) ∧
    TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ S_inf then (u_inf x : EReal) else ⊤) ≤
      (ENNReal.ofReal Lam) • volume.restrict S_inf := by
  classical
  have hr₂ : 0 < r₂ := by
    have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ ball 0 r₂ :=
      hball₂_inf (hball₁_inf (mem_ball_self hr₁))
    simpa using h0
  set μ_inf := TauCeti.mongeAmpereMeasure volume
    (fun x ↦ if x ∈ S_inf then (u_inf x : EReal) else ⊤)
  -- Exhaust `S_inf` by open convex sublevel sets `W m = {μ_inf < 1 - 1 / (m + 2)}`.
  let W : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun m ↦ {x | minkowskiGauge S_inf x < 1 - 1 / ((m : ℝ) + 2)}
  have hμ_inf_cont : Continuous (minkowskiGauge S_inf) := by
    rw [Metric.continuous_iff]
    intro y ε hε
    refine ⟨ε * r₁, by positivity, fun z hz ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 := abs_minkowskiGauge_sub_le hS_inf_c hr₁ hball₁_inf z y
    rw [dist_eq_norm] at hz
    have h2 : (1 / r₁) * ‖z - y‖ < (1 / r₁) * (ε * r₁) :=
      mul_lt_mul_of_pos_left hz (by positivity)
    have h3 : (1 / r₁) * (ε * r₁) = ε := by field_simp [hr₁.ne']
    linarith
  have hWo : ∀ m, IsOpen (W m) := fun m ↦ isOpen_lt hμ_inf_cont continuous_const
  have hWc : ∀ m, Convex ℝ (W m) := fun m x hx y hy s t hs ht hst ↦ by
    have h1 := minkowskiGauge_add_le hS_inf_c hr₁ hball₁_inf (s • x) (t • y)
    rw [minkowskiGauge_smul hr₁ hball₁_inf hs, minkowskiGauge_smul hr₁ hball₁_inf ht] at h1
    have hbound : s * minkowskiGauge S_inf x + t * minkowskiGauge S_inf y <
        (s + t) * (1 - 1 / ((m : ℝ) + 2)) := by
      rcases hs.eq_or_lt with rfl | hs_pos
      · have ht1 : t = 1 := by linarith
        subst ht1; simp only [zero_mul, zero_add, one_mul]; exact hy
      · have hx' : s * minkowskiGauge S_inf x < s * (1 - 1 / ((m : ℝ) + 2)) :=
          mul_lt_mul_of_pos_left hx hs_pos
        have hy' : t * minkowskiGauge S_inf y ≤ t * (1 - 1 / ((m : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left hy.le ht
        linarith
    rw [hst, one_mul] at hbound
    exact lt_of_le_of_lt h1 hbound
  have hW_sub : ∀ m, W m ⊆ S_inf := fun m x hx ↦
    (mem_iff_minkowskiGauge_lt_one hS_inf_o hS_inf_c hr₁ hball₁_inf).mpr
      (lt_trans hx (by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 2) by positivity]))
  have hW_ball2 : ∀ m, W m ⊆ closedBall 0 (2 * r₂) := fun m x hx ↦ by
    have hx' : ‖x‖ < r₂ := mem_ball_zero_iff.mp (hball₂_inf (hW_sub m hx))
    rw [mem_closedBall_zero_iff]; linarith
  have hW_ev_sub : ∀ m, ∀ᶠ k in atTop, W m ⊆ S k := fun m ↦ by
    have hε : 0 < 1 / ((m : ℝ) + 2) := by positivity
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hμ_unif) _ hε] with k hk x hx
    rw [mem_iff_minkowskiGauge_lt_one (hSo k) (hSc k) hr₁ (hball₁ k)]
    have hd := hk x (hW_ball2 m hx)
    rw [Real.dist_eq] at hd
    have h1 := (abs_lt.mp hd).1
    have h2 : minkowskiGauge S_inf x < 1 - 1 / ((m : ℝ) + 2) := hx
    linarith
  -- Local upper and lower bounds on each `W m` via `Convergence.lean`.
  let F : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x ↦ if x ∈ S k then u k x else 1
  have hU_hi : ∀ m, ∀ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U → U ⊆ W m →
      μ_inf U ≤ ENNReal.ofReal Lam * volume U := fun m U hUo hUW ↦ by
    have hF_conv : ∀ᶠ k in atTop, ConvexOn ℝ (W m) (F k) := by
      filter_upwards [hW_ev_sub m] with k hk
      refine ((hu_conv k).subset hk (hWc m)).congr fun x hx ↦ ?_
      simp [F, hk hx]
    have hF_loc : TendstoLocallyUniformlyOn F u_inf atTop (W m) :=
      (hu_unif.mono (hW_ball2 m)).tendstoLocallyUniformlyOn
    have hlim := TauCeti.mongeAmpereMeasure_le_liminf volume Measure.AbsolutelyContinuous.rfl
      (hWo m) hF_conv hF_loc hUo hUW
    have hμ_eq : μ_inf U = TauCeti.mongeAmpereMeasure volume
        (fun x ↦ if x ∈ W m then (u_inf x : EReal) else ⊤) U := by
      rw [TauCeti.mongeAmpereMeasure_ite_eq_restrict volume (hWo m) (hWc m) (hW_sub m)
        hu_inf_conv, Measure.restrict_apply hUo.measurableSet,
        inter_eq_left.mpr hUW]
    rw [hμ_eq]
    refine hlim.trans (liminf_le_of_frequently_le' ?_)
    refine (hW_ev_sub m).frequently.mono fun k hk ↦ ?_
    have hFk_eq : (fun x ↦ if x ∈ W m then (F k x : EReal) else ⊤) =
        fun x ↦ if x ∈ W m then (u k x : EReal) else ⊤ := by
      ext x
      by_cases hx : x ∈ W m
      · simp [F, hx, hk hx]
      · simp [hx]
    rw [hFk_eq, TauCeti.mongeAmpereMeasure_ite_eq_restrict volume (hWo m) (hWc m) hk
      (hu_conv k), Measure.restrict_apply hUo.measurableSet,
      inter_eq_left.mpr hUW]
    have hle := Measure.le_iff'.mp (hMA_hi k) U
    simpa [Measure.restrict_apply hUo.measurableSet, inter_eq_left.mpr (hUW.trans hk)] using hle
  have hK_lo : ∀ m, ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ W m →
      ENNReal.ofReal lam * volume K ≤ μ_inf K := fun m K hKc hKW ↦ by
    have hF_conv : ∀ᶠ k in atTop, ConvexOn ℝ (W m) (F k) := by
      filter_upwards [hW_ev_sub m] with k hk
      refine ((hu_conv k).subset hk (hWc m)).congr fun x hx ↦ ?_
      simp [F, hk hx]
    have hF_loc : TendstoLocallyUniformlyOn F u_inf atTop (W m) :=
      (hu_unif.mono (hW_ball2 m)).tendstoLocallyUniformlyOn
    have hlim := TauCeti.limsup_mongeAmpereMeasure_le volume Measure.AbsolutelyContinuous.rfl
      (hWo m) hF_conv hF_loc hKc hKW
    have hμ_eq : μ_inf K = TauCeti.mongeAmpereMeasure volume
        (fun x ↦ if x ∈ W m then (u_inf x : EReal) else ⊤) K := by
      rw [TauCeti.mongeAmpereMeasure_ite_eq_restrict volume (hWo m) (hWc m) (hW_sub m)
        hu_inf_conv,
        Measure.restrict_apply hKc.measurableSet, inter_eq_left.mpr hKW]
    rw [hμ_eq]
    refine le_trans ?_ hlim
    refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
    refine (hW_ev_sub m).frequently.mono fun k hk ↦ ?_
    have hFk_eq : (fun x ↦ if x ∈ W m then (F k x : EReal) else ⊤) =
        fun x ↦ if x ∈ W m then (u k x : EReal) else ⊤ := by
      ext x
      by_cases hx : x ∈ W m
      · simp [F, hx, hk hx]
      · simp [hx]
    rw [hFk_eq, TauCeti.mongeAmpereMeasure_ite_eq_restrict volume (hWo m) (hWc m) hk
      (hu_conv k), Measure.restrict_apply hKc.measurableSet,
      inter_eq_left.mpr hKW]
    have hle := Measure.le_iff'.mp (hMA_lo k) K
    simpa [Measure.restrict_apply hKc.measurableSet, inter_eq_left.mpr (hKW.trans hk)] using hle
  -- Upgrade upper bound to all open `U ⊆ S_inf`, then to all measurable sets.
  have hW_mono : Monotone W := fun m₁ m₂ hm x hx ↦ by
    have h1 : 1 / ((m₂ : ℝ) + 2) ≤ 1 / ((m₁ : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 2)
    have hx' : minkowskiGauge S_inf x < 1 - 1 / ((m₁ : ℝ) + 2) := hx
    change minkowskiGauge S_inf x < 1 - 1 / ((m₂ : ℝ) + 2)
    linarith
  have hW_union : ⋃ m, W m = S_inf := by
    refine Subset.antisymm (iUnion_subset hW_sub) fun x hx ↦ ?_
    have hlt : minkowskiGauge S_inf x < 1 :=
      (mem_iff_minkowskiGauge_lt_one hS_inf_o hS_inf_c hr₁ hball₁_inf).mp hx
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    refine mem_iUnion.mpr ⟨m, ?_⟩
    have h1 : 1 / ((m : ℝ) + 2) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    change minkowskiGauge S_inf x < 1 - 1 / ((m : ℝ) + 2)
    linarith
  have hU_hi_all : ∀ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U → U ⊆ S_inf →
      μ_inf U ≤ ENNReal.ofReal Lam * volume U := fun U hUo hUS ↦ by
    have hmono : Monotone fun m ↦ U ∩ W m := fun m₁ m₂ hm ↦ inter_subset_inter_right U (hW_mono hm)
    have hunion : ⋃ m, (U ∩ W m) = U := by rw [← inter_iUnion, hW_union, inter_eq_left.mpr hUS]
    calc μ_inf U = μ_inf (⋃ m, (U ∩ W m)) := by rw [hunion]
      _ = ⨆ m, μ_inf (U ∩ W m) := hmono.measure_iUnion
      _ ≤ ⨆ m, ENNReal.ofReal Lam * volume (U ∩ W m) :=
          iSup_mono fun m ↦ hU_hi m (U ∩ W m) (hUo.inter (hWo m)) inter_subset_right
      _ ≤ ENNReal.ofReal Lam * volume U :=
          iSup_le fun m ↦ mul_le_mul_right (measure_mono inter_subset_left) _
  have hμ_compl : μ_inf S_infᶜ = 0 := by
    have h := TauCeti.mongeAmpereMeasure_compl_interior volume
      (f := fun x ↦ if x ∈ S_inf then (u_inf x : EReal) else ⊤)
    have heq : {x | (if x ∈ S_inf then (u_inf x : EReal) else ⊤) ≠ ⊤} = S_inf := by
      ext x; by_cases hx : x ∈ S_inf <;> simp [hx]
    rw [heq, hS_inf_o.interior_eq] at h
    exact h
  have hLam_ne0 : ENNReal.ofReal Lam ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (hlam.trans_le hlamLam)).ne'
  have hLam_netop : ENNReal.ofReal Lam ≠ ⊤ := ENNReal.ofReal_ne_top
  have hhi : μ_inf ≤ (ENNReal.ofReal Lam) • volume.restrict S_inf := by
    refine Measure.le_iff.mpr fun s hs ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply hs]
    have hμs : μ_inf s = μ_inf (s ∩ S_inf) := by
      have h1 := measure_inter_add_sdiff (μ := μ_inf) s hS_inf_o.measurableSet
      have h2 : μ_inf (s \ S_inf) = 0 :=
        measure_mono_null (fun _ hx ↦ hx.2) hμ_compl
      rw [h2, add_zero] at h1; exact h1.symm
    rw [hμs, Set.measure_eq_iInf_isOpen (μ := volume) (s ∩ S_inf)]
    rw [ENNReal.mul_iInf_of_ne hLam_ne0 hLam_netop]
    refine le_iInf fun V ↦ ?_
    rw [ENNReal.mul_iInf_of_ne hLam_ne0 hLam_netop]
    refine le_iInf fun hVsub ↦ ?_
    rw [ENNReal.mul_iInf_of_ne hLam_ne0 hLam_netop]
    refine le_iInf fun hVo ↦ ?_
    calc μ_inf (s ∩ S_inf) ≤ μ_inf (V ∩ S_inf) :=
          measure_mono (subset_inter hVsub inter_subset_right)
      _ ≤ ENNReal.ofReal Lam * volume (V ∩ S_inf) :=
          hU_hi_all (V ∩ S_inf) (hVo.inter hS_inf_o) inter_subset_right
      _ ≤ ENNReal.ofReal Lam * volume V :=
          mul_le_mul_right (measure_mono inter_subset_left) _
  -- Since `μ_inf` is finite on `ℝⁿ`, it is outer regular; upgrade lower bound.
  have hμ_fin : IsFiniteMeasure μ_inf := by
    refine ⟨lt_of_le_of_lt (Measure.le_iff'.mp hhi univ) ?_⟩
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_of_le_of_lt (measure_mono hball₂_inf) measure_ball_lt_top)
  have hU_lo_all : ∀ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U → U ⊆ S_inf →
      ENNReal.ofReal lam * volume U ≤ μ_inf U := fun U hUo hUS ↦ by
    have hvol_lt : volume U ≠ ⊤ :=
      ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono (hUS.trans hball₂_inf))
    rw [hUo.measurableSet.measure_eq_iSup_isCompact_of_ne_top hvol_lt,
      ENNReal.mul_iSup]
    refine iSup_le fun K ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hKU ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hKc ↦ ?_
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp
    · obtain ⟨x₀, hx₀, hmax⟩ := hKc.exists_isMaxOn hKne hμ_inf_cont.continuousOn
      have hlt : minkowskiGauge S_inf x₀ < 1 :=
        (mem_iff_minkowskiGauge_lt_one hS_inf_o hS_inf_c hr₁ hball₁_inf).mp (hUS (hKU hx₀))
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      have hKW : K ⊆ W m := fun x hx ↦ by
        have h1 : minkowskiGauge S_inf x ≤ minkowskiGauge S_inf x₀ := hmax hx
        have h2 : 1 / ((m : ℝ) + 2) ≤ 1 / ((m : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        exact lt_of_le_of_lt h1 (by linarith)
      exact (hK_lo m K hKc hKW).trans (measure_mono hKU)
  have hlo : (ENNReal.ofReal lam) • volume.restrict S_inf ≤ μ_inf := by
    refine Measure.le_iff.mpr fun s hs ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply hs]
    have hμs : μ_inf (s ∩ S_inf) ≤ μ_inf s := measure_mono inter_subset_left
    refine le_trans ?_ hμs
    rw [Set.measure_eq_iInf_isOpen (μ := μ_inf) (s ∩ S_inf)]
    refine le_iInf fun V ↦ le_iInf fun hVsub ↦ le_iInf fun hVo ↦ ?_
    calc ENNReal.ofReal lam * volume (s ∩ S_inf)
        ≤ ENNReal.ofReal lam * volume (V ∩ S_inf) :=
          mul_le_mul_right (measure_mono (subset_inter hVsub inter_subset_right)) _
      _ ≤ μ_inf (V ∩ S_inf) := hU_lo_all (V ∩ S_inf) (hVo.inter hS_inf_o) inter_subset_right
      _ ≤ μ_inf V := measure_mono inter_subset_left
  exact ⟨hlo, hhi⟩

/-- Helper for `normalizedSection_compactness_subseq`: constructs the limit normalized convex
domain `S_inf` from a uniform limit `μ_inf` of Minkowski gauges. -/
private lemma normalizedSection_limit_domain_props {n : ℕ}
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁r₂ : r₁ ≤ r₂)
    {S : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    (hSc : ∀ m, Convex ℝ (S m))
    (hb1 : ∀ m, ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ S m)
    (hb2 : ∀ m, S m ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂)
    {μ_inf : EuclideanSpace ℝ (Fin n) → ℝ}
    (hμ_unif : TendstoUniformlyOn (fun m x ↦ minkowskiGauge (S m) x) μ_inf
      atTop (closedBall 0 (2 * r₂))) :
    ∃ S_inf : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen S_inf ∧ Convex ℝ S_inf ∧
      ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ S_inf ∧ S_inf ⊆ ball 0 r₂ ∧
      TendstoUniformlyOn (fun m x ↦ minkowskiGauge (S m) x) (minkowskiGauge S_inf)
        atTop (closedBall 0 (2 * r₂)) := by
  have hr₂ : 0 < r₂ := hr₁.trans_le hr₁r₂
  have hμ_inf_pt : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * r₂),
      Tendsto (fun m ↦ minkowskiGauge (S m) x) atTop (𝓝 (μ_inf x)) := fun x hx ↦
    hμ_unif.tendsto_at hx
  have hμ_inf_bounds : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * r₂),
      ‖x‖ / r₂ ≤ μ_inf x ∧ μ_inf x ≤ ‖x‖ / r₁ := fun x hx ↦
    ⟨ge_of_tendsto (hμ_inf_pt x hx) (Eventually.of_forall fun m ↦
        div_le_minkowskiGauge hr₁ hr₂ (hb1 m) (hb2 m) x),
     le_of_tendsto (hμ_inf_pt x hx) (Eventually.of_forall fun m ↦
        minkowskiGauge_le_div hr₁ (hb1 m) x)⟩
  let S_inf : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ ball 0 (2 * r₂) | μ_inf x < 1}
  have hμ_inf_lip : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * r₂),
      ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * r₂),
      |μ_inf x - μ_inf y| ≤ (1 / r₁) * ‖x - y‖ := fun x hx y hy ↦
    le_of_tendsto (continuous_abs.continuousAt.tendsto.comp
        ((hμ_inf_pt x hx).sub (hμ_inf_pt y hy)))
      (Eventually.of_forall fun m ↦ abs_minkowskiGauge_sub_le (hSc m) hr₁ (hb1 m) x y)
  have hμ_inf_cont : ContinuousOn μ_inf (closedBall 0 (2 * r₂)) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε * r₁, by positivity, fun y hy hxy ↦ ?_⟩
    rw [Real.dist_eq]; rw [dist_eq_norm] at hxy
    have h1 := hμ_inf_lip y hy x hx
    have h2 : (1 / r₁) * ‖y - x‖ < (1 / r₁) * (ε * r₁) :=
      mul_lt_mul_of_pos_left hxy (by positivity)
    have h3 : (1 / r₁) * (ε * r₁) = ε := by field_simp [hr₁.ne']
    linarith
  have hS_inf_o : IsOpen S_inf := by
    have heq : S_inf = ball 0 (2 * r₂) ∩ μ_inf ⁻¹' Iio 1 := rfl
    rw [heq]
    exact (hμ_inf_cont.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball isOpen_Iio
  have hball₁_inf : ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ S_inf := fun x hx ↦ by
    have hx_n : ‖x‖ < r₁ := mem_ball_zero_iff.mp hx
    have hx_b : x ∈ closedBall 0 (2 * r₂) := by rw [mem_closedBall_zero_iff]; linarith
    refine ⟨by rw [mem_ball_zero_iff]; linarith, ?_⟩
    exact lt_of_le_of_lt (hμ_inf_bounds x hx_b).2 ((div_lt_one hr₁).mpr hx_n)
  have hball₂_inf : S_inf ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂ := fun x hx ↦ by
    have hx_b : x ∈ closedBall 0 (2 * r₂) := ball_subset_closedBall hx.1
    have h1 : ‖x‖ / r₂ < 1 := lt_of_le_of_lt (hμ_inf_bounds x hx_b).1 hx.2
    rw [mem_ball_zero_iff]; rwa [div_lt_one hr₂] at h1
  have hS_inf_c : Convex ℝ S_inf := fun x hx y hy a b ha hb hab ↦ by
    have hx_b : x ∈ closedBall 0 (2 * r₂) :=
      ball_subset_closedBall (ball_subset_ball (by linarith) (hball₂_inf hx))
    have hy_b : y ∈ closedBall 0 (2 * r₂) :=
      ball_subset_closedBall (ball_subset_ball (by linarith) (hball₂_inf hy))
    have hz_norm : ‖a • x + b • y‖ < r₂ := by
      have h1 : ‖x‖ < r₂ := mem_ball_zero_iff.mp (hball₂_inf hx)
      have h2 : ‖y‖ < r₂ := mem_ball_zero_iff.mp (hball₂_inf hy)
      have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
        calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
          _ = a * ‖x‖ + b * ‖y‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      rcases ha.eq_or_lt with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; simp only [zero_mul, zero_add, one_mul] at htri; linarith
      · nlinarith
    have hz_b : a • x + b • y ∈ closedBall 0 (2 * r₂) := by
      rw [mem_closedBall_zero_iff]; linarith
    refine ⟨by rw [mem_ball_zero_iff]; linarith, ?_⟩
    have hle : μ_inf (a • x + b • y) ≤ a * μ_inf x + b * μ_inf y := by
      refine le_of_tendsto_of_tendsto (hμ_inf_pt _ hz_b)
        ((tendsto_const_nhds.mul (hμ_inf_pt x hx_b)).add
          (tendsto_const_nhds.mul (hμ_inf_pt y hy_b)))
        (Eventually.of_forall fun m ↦ ?_)
      have h1 := minkowskiGauge_add_le (hSc m) hr₁ (hb1 m) (a • x) (b • y)
      rw [minkowskiGauge_smul hr₁ (hb1 m) ha, minkowskiGauge_smul hr₁ (hb1 m) hb] at h1
      exact h1
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simp only [zero_mul, zero_add, one_mul] at hle; exact lt_of_le_of_lt hle hy.2
    · have : a * μ_inf x + b * μ_inf y < a * 1 + b * 1 := by nlinarith [hx.2, hy.2]
      linarith
  have hμ_eq_inf : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * r₂),
      minkowskiGauge S_inf x = μ_inf x := fun x hx ↦ by
    have hsmul : ∀ c : ℝ, 0 ≤ c → ∀ y, y ∈ closedBall 0 (2 * r₂) →
        c • y ∈ closedBall 0 (2 * r₂) → μ_inf (c • y) = c * μ_inf y := fun c hc y hy hcy ↦ by
      refine tendsto_nhds_unique (hμ_inf_pt (c • y) hcy) ?_
      simpa only [minkowskiGauge_smul hr₁ (hb1 _) hc] using
        (tendsto_const_nhds (x := c)).mul (hμ_inf_pt y hy)
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      set t : ℝ := μ_inf x + ε
      have ht_pos : 0 < t := by
        have hnn : 0 ≤ μ_inf x :=
          le_trans (div_nonneg (norm_nonneg x) hr₂.le) (hμ_inf_bounds x hx).1
        linarith
      have htx_norm : ‖t⁻¹ • x‖ < r₂ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), inv_mul_eq_div,
          div_lt_iff₀ ht_pos]
        have h1 : ‖x‖ ≤ μ_inf x * r₂ := (div_le_iff₀ hr₂).mp (hμ_inf_bounds x hx).1
        nlinarith
      have htx_cb : t⁻¹ • x ∈ closedBall 0 (2 * r₂) := by rw [mem_closedBall_zero_iff]; linarith
      have htx_S : t⁻¹ • x ∈ S_inf := by
        refine ⟨by rw [mem_ball_zero_iff]; linarith, ?_⟩
        rw [hsmul t⁻¹ (inv_nonneg.mpr ht_pos.le) x hx htx_cb, inv_mul_eq_div, div_lt_one ht_pos]
        simp only [t]; linarith
      have hlt1 : minkowskiGauge S_inf (t⁻¹ • x) < 1 :=
        (mem_iff_minkowskiGauge_lt_one hS_inf_o hS_inf_c hr₁ hball₁_inf).mp htx_S
      rw [minkowskiGauge_smul hr₁ hball₁_inf (inv_nonneg.mpr ht_pos.le), inv_mul_eq_div,
        div_lt_one ht_pos] at hlt1
      exact hlt1.le
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      set t : ℝ := minkowskiGauge S_inf x + ε
      have ht_pos : 0 < t := by linarith [minkowskiGauge_nonneg S_inf x]
      have hlt1 : minkowskiGauge S_inf (t⁻¹ • x) < 1 := by
        rw [minkowskiGauge_smul hr₁ hball₁_inf (inv_nonneg.mpr ht_pos.le), inv_mul_eq_div,
          div_lt_one ht_pos]
        simp only [t]; linarith
      have htx_S : t⁻¹ • x ∈ S_inf :=
        (mem_iff_minkowskiGauge_lt_one hS_inf_o hS_inf_c hr₁ hball₁_inf).mpr hlt1
      have htx_cb : t⁻¹ • x ∈ closedBall 0 (2 * r₂) := ball_subset_closedBall htx_S.1
      have h1 : μ_inf (t⁻¹ • x) < 1 := htx_S.2
      rw [hsmul t⁻¹ (inv_nonneg.mpr ht_pos.le) x hx htx_cb, inv_mul_eq_div, div_lt_one ht_pos] at h1
      exact h1.le
  exact ⟨S_inf, hS_inf_o, hS_inf_c, hball₁_inf, hball₂_inf,
    hμ_unif.congr_right fun x hx ↦ (hμ_eq_inf x hx).symm⟩

/-- Uniform equicontinuity of the continuous boundary-`1` extensions of normalized sections. -/
private lemma normalizedSection_ext_equicont {n : ℕ} (hn : 1 ≤ n)
    {r₁ r₂ Lam : ℝ} (hr₁ : 0 < r₁) (_hr₁r₂ : r₁ ≤ r₂) (hLam_nn : 0 ≤ Lam)
    (S : ℕ → Set (EuclideanSpace ℝ (Fin n))) [∀ k, DecidablePred (· ∈ S k)]
    (hSo : ∀ k, IsOpen (S k)) (hSc : ∀ k, Convex ℝ (S k))
    (hb1 : ∀ k, ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ S k)
    (hb2 : ∀ k, S k ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂)
    (u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (huc : ∀ k, ConvexOn ℝ (S k) (u k)) (hucont : ∀ k, ContinuousOn (u k) (closure (S k)))
    (hunn : ∀ k, ∀ x ∈ S k, 0 ≤ u k x) (hufr : ∀ k, ∀ z ∈ frontier (S k), u k z = 1)
    (hu_le1 : ∀ k, ∀ x ∈ S k, u k x ≤ 1)
    (hMA_hi : ∀ k, TauCeti.mongeAmpereMeasure volume
        (fun x ↦ if x ∈ S k then (u k x : EReal) else ⊤) ≤
      (ENNReal.ofReal Lam) • volume.restrict (S k)) :
    ∀ ε > 0, ∃ δ > 0, ∀ k,
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * r₂),
      ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * r₂),
      ‖x - y‖ < δ →
      |(if x ∈ S k then u k x else 1) - (if y ∈ S k then u k y else 1)| < ε := by
  obtain ⟨C_b, hCb_pos, hCb⟩ := normalizedSection_boundary_modulus (n := n) hn (r₂ := r₂) hLam_nn
  intro ε hε
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set η_b : ℝ := min (1 / 4) ((ε / (4 * C_b)) ^ n / 2)
  have hη_b_pos : 0 < η_b := lt_min (by norm_num) (by positivity)
  have hη_b_le : η_b ≤ 1 / 4 := min_le_left _ _
  have hbdry_small : C_b * (2 * η_b) ^ ((n : ℝ)⁻¹) ≤ ε / 4 := by
    have h1 : 2 * η_b ≤ (ε / (4 * C_b)) ^ n := by
      have := min_le_right (1 / 4) ((ε / (4 * C_b)) ^ n / 2); linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1 (inv_nonneg.mpr hn_pos.le)
    rw [← Real.rpow_natCast (ε / (4 * C_b)) n, ← Real.rpow_mul (by positivity),
      mul_inv_cancel₀ hn_pos.ne', Real.rpow_one] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hCb_pos.le
    have h4 : C_b * (ε / (4 * C_b)) = ε / 4 := by field_simp [hCb_pos.ne']
    linarith
  set δ : ℝ := min (η_b * r₁ / 2) (ε * (η_b * r₁ / 2) / 2)
  refine ⟨δ, by positivity, fun k x _ y _ hxy ↦ ?_⟩
  let μk : EuclideanSpace ℝ (Fin n) → ℝ := minkowskiGauge (S k)
  let ūk : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ if z ∈ S k then u k z else 1
  change |ūk x - ūk y| < ε
  by_cases hboth : 1 - 2 * η_b ≤ μk x ∧ 1 - 2 * η_b ≤ μk y
  · have hgap : ∀ z, 1 - 2 * η_b ≤ μk z → 0 ≤ 1 - ūk z ∧ 1 - ūk z ≤ ε / 4 := fun z hz ↦ by
      by_cases hzS : z ∈ S k
      · simp only [ūk, hzS, ite_true]
        have hμ_ge : 1 / 2 ≤ μk z := by linarith
        have h1 := hCb hr₁ (hSo k) (hSc k) (hb1 k) (hb2 k) (huc k) (hucont k) (hufr k)
          (hMA_hi k) z hzS hμ_ge
        have h2 : 1 - μk z ≤ 2 * η_b := by linarith
        have h3 : (1 - μk z) ^ ((n : ℝ)⁻¹) ≤ (2 * η_b) ^ ((n : ℝ)⁻¹) :=
          Real.rpow_le_rpow (sub_nonneg.mpr
            ((mem_iff_minkowskiGauge_lt_one (hSo k) (hSc k) hr₁ (hb1 k)).mp hzS).le) h2
            (inv_nonneg.mpr hn_pos.le)
        exact ⟨sub_nonneg.mpr (hu_le1 k z hzS),
          h1.trans ((mul_le_mul_of_nonneg_left h3 hCb_pos.le).trans hbdry_small)⟩
      · simp only [ūk, hzS, ite_false, sub_self]; exact ⟨le_rfl, by positivity⟩
    have hx_g := hgap x hboth.1
    have hy_g := hgap y hboth.2
    rw [abs_lt]; constructor <;> linarith
  · have hlip_pt : ∀ a b, μk a < 1 - 2 * η_b → ‖a - b‖ < δ → |ūk a - ūk b| < ε := by
      intro a b ha hab
      set r_loc : ℝ := η_b * r₁ / 2
      have hr_loc : 0 < r_loc := by positivity
      have hball2 : closedBall a (2 * r_loc) ⊆ S k := fun z hz ↦ by
        rw [mem_iff_minkowskiGauge_lt_one (hSo k) (hSc k) hr₁ (hb1 k)]
        have h1 := abs_minkowskiGauge_sub_le (hSc k) hr₁ (hb1 k) z a
        have h2 : ‖z - a‖ ≤ η_b * r₁ := by
          have := mem_closedBall.mp hz
          rw [dist_eq_norm] at this; simp only [r_loc] at this; linarith
        have h3 : (1 / r₁) * ‖z - a‖ ≤ η_b := by
          calc (1 / r₁) * ‖z - a‖ ≤ (1 / r₁) * (η_b * r₁) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = η_b := by field_simp [hr₁.ne']
        have h4 := (abs_le.mp h1).2
        linarith
      have haS : a ∈ S k := hball2 (mem_closedBall_self (by positivity))
      have hb_cb : b ∈ closedBall a r_loc := by
        rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
        exact hab.le.trans (min_le_left _ _)
      have hbS : b ∈ S k := hball2 (closedBall_subset_closedBall (by linarith) hb_cb)
      have hlip := convexOn_lipschitz_on_closedBall (huc k) hr_loc hball2
        (fun z hz ↦ ⟨hunn k z (hball2 hz), hu_le1 k z (hball2 hz)⟩)
        a (mem_closedBall_self hr_loc.le) b hb_cb
      simp only [ūk, haS, hbS, ite_true, sub_zero] at hlip ⊢
      have hlt_d : ‖a - b‖ < ε * r_loc / 2 := lt_of_lt_of_le hab (min_le_right _ _)
      have hmul : (1 / r_loc) * ‖a - b‖ < (1 / r_loc) * (ε * r_loc / 2) :=
        mul_lt_mul_of_pos_left hlt_d (by positivity)
      have hsimp : (1 / r_loc) * (ε * r_loc / 2) = ε / 2 := by field_simp [hr_loc.ne']
      linarith
    push Not at hboth
    by_cases hx_lt : μk x < 1 - 2 * η_b
    · exact hlip_pt x y hx_lt hxy
    · push Not at hx_lt
      have hy_lt : μk y < 1 - 2 * η_b := hboth hx_lt
      rw [abs_sub_comm]
      exact hlip_pt y x hy_lt (by rwa [norm_sub_rev])

/-- Boundary value `u_inf = 1` on `frontier S_inf` for a uniform limit of normalized sections. -/
private lemma normalizedSection_limit_fr_eq_one {n : ℕ} (hn : 1 ≤ n)
    {r₁ r₂ Lam : ℝ} (hr₁ : 0 < r₁) (hr₁r₂ : r₁ ≤ r₂) (hLam_nn : 0 ≤ Lam)
    (S : ℕ → Set (EuclideanSpace ℝ (Fin n))) [∀ m, DecidablePred (· ∈ S m)]
    (hSo : ∀ m, IsOpen (S m)) (hSc : ∀ m, Convex ℝ (S m))
    (hb1 : ∀ m, ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ S m)
    (hb2 : ∀ m, S m ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂)
    (u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (huc : ∀ m, ConvexOn ℝ (S m) (u m)) (hucont : ∀ m, ContinuousOn (u m) (closure (S m)))
    (hufr : ∀ m, ∀ z ∈ frontier (S m), u m z = 1) (hu_le1 : ∀ m, ∀ x ∈ S m, u m x ≤ 1)
    (hMA_hi : ∀ m, TauCeti.mongeAmpereMeasure volume
        (fun x ↦ if x ∈ S m then (u m x : EReal) else ⊤) ≤
      (ENNReal.ofReal Lam) • volume.restrict (S m))
    {S_inf : Set (EuclideanSpace ℝ (Fin n))} (hS_inf_o : IsOpen S_inf) (hS_inf_c : Convex ℝ S_inf)
    (hball₁_inf : ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ S_inf)
    (hball₂_inf : S_inf ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂)
    {u_inf : EuclideanSpace ℝ (Fin n) → ℝ}
    (hμ_unif : TendstoUniformlyOn (fun m x ↦ minkowskiGauge (S m) x) (minkowskiGauge S_inf)
      atTop (closedBall 0 (2 * r₂)))
    (hu_unif : TendstoUniformlyOn (fun m x ↦ if x ∈ S m then u m x else 1) u_inf
      atTop (closedBall 0 (2 * r₂))) :
    ∀ z ∈ frontier S_inf, u_inf z = 1 := by
  have hr₂ : 0 < r₂ := hr₁.trans_le hr₁r₂
  obtain ⟨C_b, hCb_pos, hCb⟩ := normalizedSection_boundary_modulus (n := n) hn (r₂ := r₂) hLam_nn
  intro z hz
  have hz_cb : z ∈ closedBall 0 (2 * r₂) :=
    closure_minimal
      (hball₂_inf.trans ((ball_subset_ball (by linarith)).trans ball_subset_closedBall))
      isClosed_closedBall (frontier_subset_closure hz)
  have hμz : minkowskiGauge S_inf z = 1 :=
    (mem_frontier_iff_minkowskiGauge_eq_one hS_inf_o hS_inf_c hr₁ hball₁_inf).mp hz
  have hpt : Tendsto (fun m ↦ if z ∈ S m then u m z else 1) atTop (𝓝 (u_inf z)) :=
    hu_unif.tendsto_at hz_cb
  have hμ_pt : Tendsto (fun m ↦ minkowskiGauge (S m) z) atTop (𝓝 1) := by
    rw [← hμz]; exact hμ_unif.tendsto_at hz_cb
  have hto1 : Tendsto (fun m ↦ if z ∈ S m then u m z else 1) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    set η : ℝ := min (1 / 2) ((ε / (2 * C_b)) ^ n)
    have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hμ_pt) η hη_pos
    refine ⟨N, fun m hm ↦ ?_⟩
    rw [Real.dist_eq]
    by_cases hzS : z ∈ S m
    · simp only [hzS, ite_true]
      have hdist : |minkowskiGauge (S m) z - 1| < η := by simpa [Real.dist_eq] using hN m hm
      have hμ_lt1 : minkowskiGauge (S m) z < 1 :=
        (mem_iff_minkowskiGauge_lt_one (hSo m) (hSc m) hr₁ (hb1 m)).mp hzS
      have hμ_ge : 1 / 2 ≤ minkowskiGauge (S m) z := by
        have := (abs_lt.mp hdist).1; have := min_le_left (1 / 2) ((ε / (2 * C_b)) ^ n); linarith
      have h1 := hCb hr₁ (hSo m) (hSc m) (hb1 m) (hb2 m) (huc m)
        (hucont m) (hufr m) (hMA_hi m) z hzS hμ_ge
      have h2 : 1 - minkowskiGauge (S m) z ≤ (ε / (2 * C_b)) ^ n := by
        have := (abs_lt.mp hdist).1; have := min_le_right (1 / 2) ((ε / (2 * C_b)) ^ n); linarith
      have h3 := Real.rpow_le_rpow (sub_nonneg.mpr hμ_lt1.le) h2 (inv_nonneg.mpr hn_pos.le)
      rw [← Real.rpow_natCast (ε / (2 * C_b)) n, ← Real.rpow_mul (by positivity),
        mul_inv_cancel₀ hn_pos.ne', Real.rpow_one] at h3
      have h4 : C_b * (1 - minkowskiGauge (S m) z) ^ ((n : ℝ)⁻¹) ≤ ε / 2 := by
        have := mul_le_mul_of_nonneg_left h3 hCb_pos.le
        have heq : C_b * (ε / (2 * C_b)) = ε / 2 := by field_simp [hCb_pos.ne']
        linarith
      have h5 : 0 ≤ 1 - u m z := sub_nonneg.mpr (hu_le1 m z hzS)
      rw [abs_sub_comm, abs_of_nonneg h5]; linarith
    · simp [hzS, hε]
  exact tendsto_nhds_unique hpt hto1

/-- Compactness extraction for a sequence of normalized Aleksandrov Monge–Ampère sections:
passing to a subsequence `ψ`, the Minkowski gauges and continuous extensions `ū_k` converge
uniformly on `closedBall 0 (2 r₂)` to a limit normalized section `S_inf` and convex `u_inf`
satisfying the same boundary value `1`. -/
private lemma normalizedSection_compactness_subseq {n : ℕ} (hn : 1 ≤ n)
    {r₁ r₂ lam Lam : ℝ} (hr₁ : 0 < r₁) (hr₁r₂ : r₁ ≤ r₂) (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (S : ℕ → Set (EuclideanSpace ℝ (Fin n))) [∀ k, DecidablePred (· ∈ S k)]
    (hSo : ∀ k, IsOpen (S k)) (hSc : ∀ k, Convex ℝ (S k))
    (hb1 : ∀ k, ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ S k)
    (hb2 : ∀ k, S k ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂)
    (u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (huc : ∀ k, ConvexOn ℝ (S k) (u k)) (hucont : ∀ k, ContinuousOn (u k) (closure (S k)))
    (hunn : ∀ k, ∀ x ∈ S k, 0 ≤ u k x) (hufr : ∀ k, ∀ z ∈ frontier (S k), u k z = 1)
    (hMA_hi : ∀ k, TauCeti.mongeAmpereMeasure volume
        (fun x ↦ if x ∈ S k then (u k x : EReal) else ⊤) ≤
      (ENNReal.ofReal Lam) • volume.restrict (S k)) :
    ∃ (S_inf : Set (EuclideanSpace ℝ (Fin n))) (u_inf : EuclideanSpace ℝ (Fin n) → ℝ)
      (ψ : ℕ → ℕ), StrictMono ψ ∧ IsOpen S_inf ∧ Convex ℝ S_inf ∧
      ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ S_inf ∧ S_inf ⊆ ball 0 r₂ ∧
      TendstoUniformlyOn (fun m x ↦ minkowskiGauge (S (ψ m)) x) (minkowskiGauge S_inf)
        atTop (closedBall 0 (2 * r₂)) ∧
      TendstoUniformlyOn (fun m x ↦ if x ∈ S (ψ m) then u (ψ m) x else 1) u_inf
        atTop (closedBall 0 (2 * r₂)) ∧
      ContinuousOn u_inf (closedBall 0 (2 * r₂)) ∧
      ConvexOn ℝ S_inf u_inf ∧ (∀ z ∈ frontier S_inf, u_inf z = 1) := by
  have hr₂ : 0 < r₂ := hr₁.trans_le hr₁r₂
  have hLam_nn : 0 ≤ Lam := hlam.le.trans hlamLam
  let μs : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x ↦ minkowskiGauge (S k) x
  have hμ_bd : ∀ k, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * r₂),
      |μs k x| ≤ 2 * r₂ / r₁ := fun k x hx ↦ by
    rw [abs_of_nonneg (minkowskiGauge_nonneg (S k) x)]
    have h1 := minkowskiGauge_le_div hr₁ (hb1 k) x
    exact h1.trans (div_le_div_of_nonneg_right (mem_closedBall_zero_iff.mp hx) hr₁.le)
  have hμ_eq : ∀ ε > 0, ∃ δ > 0, ∀ k,
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * r₂),
      ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * r₂),
      ‖x - y‖ < δ → |μs k x - μs k y| < ε := fun ε hε ↦ by
    refine ⟨ε * r₁, by positivity, fun k x _ y _ hxy ↦ ?_⟩
    have h1 := abs_minkowskiGauge_sub_le (hSc k) hr₁ (hb1 k) x y
    have h2 : (1 / r₁) * ‖x - y‖ < (1 / r₁) * (ε * r₁) :=
      mul_lt_mul_of_pos_left hxy (by positivity)
    have h3 : (1 / r₁) * (ε * r₁) = ε := by field_simp [hr₁.ne']
    linarith
  obtain ⟨μ_inf, φ₁, hφ₁_mono, -, hμ_unif₁⟩ :=
    exists_subseq_tendstoUniformlyOn_closedBall (by positivity) (by positivity) hμ_bd hμ_eq
  let ū : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x ↦ if x ∈ S k then u k x else 1
  have hu_le1 : ∀ k, ∀ x ∈ S k, u k x ≤ 1 := fun k ↦
    convex_le_one_on_normalizedSection hn hr₁ hr₁r₂ (hSo k) (hSc k) (hb1 k) (hb2 k)
      (huc k) (hucont k) (hufr k)
  have hū_bnd : ∀ k, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * r₂), |ū k x| ≤ 1 := by
    intro k x _
    by_cases hx : x ∈ S k
    · simp only [ū, hx, ite_true]
      exact abs_le.mpr ⟨by linarith [hunn k x hx], hu_le1 k x hx⟩
    · simp [ū, hx]
  have hū_eq := normalizedSection_ext_equicont hn hr₁ hr₁r₂ hLam_nn S hSo hSc hb1 hb2 u huc
    hucont hunn hufr hu_le1 hMA_hi
  obtain ⟨u_inf, φ₂, hφ₂_mono, hu_inf_cont_ball, hu_unif₂⟩ :=
    exists_subseq_tendstoUniformlyOn_closedBall (by positivity) zero_le_one
      (fun m ↦ hū_bnd (φ₁ m)) (fun ε hε ↦ by
        obtain ⟨δ, hδ, h⟩ := hū_eq ε hε; exact ⟨δ, hδ, fun m ↦ h (φ₁ m)⟩)
  let ψ : ℕ → ℕ := φ₁ ∘ φ₂
  have hψ_mono : StrictMono ψ := hφ₁_mono.comp hφ₂_mono
  have hμ_unif : TendstoUniformlyOn (fun m x ↦ μs (ψ m) x) μ_inf atTop (closedBall 0 (2 * r₂)) :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
      hφ₂_mono.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp hμ_unif₁ ε hε)
  obtain ⟨S_inf, hS_inf_o, hS_inf_c, hball₁_inf, hball₂_inf, hμ_unif_gauge⟩ :=
    normalizedSection_limit_domain_props hr₁ hr₁r₂
      (fun m ↦ hSc (ψ m)) (fun m ↦ hb1 (ψ m)) (fun m ↦ hb2 (ψ m)) hμ_unif
  have hu_inf_conv : ConvexOn ℝ S_inf u_inf := by
    refine ⟨hS_inf_c, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hz_S : a • x + b • y ∈ S_inf := hS_inf_c hx hy ha hb hab
    have hmem_ev : ∀ w ∈ S_inf, ∀ᶠ m in atTop, w ∈ S (ψ m) := fun w hw ↦ by
      have hw_cb : w ∈ closedBall 0 (2 * r₂) :=
        closedBall_subset_closedBall (by linarith) (ball_subset_closedBall (hball₂_inf hw))
      have hμw : minkowskiGauge S_inf w < 1 :=
        (mem_iff_minkowskiGauge_lt_one hS_inf_o hS_inf_c hr₁ hball₁_inf).mp hw
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hμ_unif_gauge)
        (1 - minkowskiGauge S_inf w) (sub_pos.mpr hμw)] with m hm
      rw [mem_iff_minkowskiGauge_lt_one (hSo (ψ m)) (hSc (ψ m)) hr₁ (hb1 (ψ m))]
      have hd := hm w hw_cb; rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).1]
    have hpt : ∀ w ∈ S_inf, Tendsto (fun m ↦ ū (ψ m) w) atTop (𝓝 (u_inf w)) := fun w hw ↦
      hu_unif₂.tendsto_at
        (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall (hball₂_inf hw)))
    refine le_of_tendsto_of_tendsto (hpt _ hz_S)
      ((tendsto_const_nhds.mul (hpt x hx)).add (tendsto_const_nhds.mul (hpt y hy))) ?_
    filter_upwards [hmem_ev x hx, hmem_ev y hy, hmem_ev _ hz_S] with m hxm hym hzm
    simp only [ū, hxm, hym, hzm, ite_true]
    exact (huc (ψ m)).2 hxm hym ha hb hab
  have hu_inf_fr : ∀ z ∈ frontier S_inf, u_inf z = 1 :=
    normalizedSection_limit_fr_eq_one hn hr₁ hr₁r₂ hLam_nn
      (fun m ↦ S (ψ m)) (fun m ↦ hSo (ψ m)) (fun m ↦ hSc (ψ m)) (fun m ↦ hb1 (ψ m))
      (fun m ↦ hb2 (ψ m)) (fun m ↦ u (ψ m)) (fun m ↦ huc (ψ m)) (fun m ↦ hucont (ψ m))
      (fun m ↦ hufr (ψ m)) (fun m ↦ hu_le1 (ψ m)) (fun m ↦ hMA_hi (ψ m))
      hS_inf_o hS_inf_c hball₁_inf hball₂_inf hμ_unif_gauge hu_unif₂
  exact ⟨S_inf, u_inf, ψ, hψ_mono, hS_inf_o, hS_inf_c, hball₁_inf, hball₂_inf,
    hμ_unif_gauge, hu_unif₂, hu_inf_cont_ball, hu_inf_conv, hu_inf_fr⟩

/-- Helper for `exists_interior_section_buffer`: passes `p_m ∈ frontier (S m)`, `z₀ m ∈ S m`,
and the supporting slopes `ℓ m` to the limit normalized section `(S_inf, u_inf)`. -/
private lemma normalizedSection_limit_support_slope {n : ℕ}
    {r₁ r₂ s : ℝ} (hr₁ : 0 < r₁) (hr₁r₂ : r₁ ≤ r₂) (hs1 : s < 1)
    {S : ℕ → Set (EuclideanSpace ℝ (Fin n))} [∀ m, DecidablePred (· ∈ S m)]
    (hSo : ∀ m, IsOpen (S m)) (hSc : ∀ m, Convex ℝ (S m))
    (hb1 : ∀ m, ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ S m)
    (hb2 : ∀ m, S m ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂)
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hunn : ∀ m, ∀ x ∈ S m, 0 ≤ u m x) (hu_le1 : ∀ m, ∀ x ∈ S m, u m x ≤ 1)
    (hufr : ∀ m, ∀ z ∈ frontier (S m), u m z = 1)
    {S_inf : Set (EuclideanSpace ℝ (Fin n))} (hS_inf_o : IsOpen S_inf) (hS_inf_c : Convex ℝ S_inf)
    (hball₁_inf : ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ S_inf)
    (hball₂_inf : S_inf ⊆ ball 0 r₂)
    {u_inf : EuclideanSpace ℝ (Fin n) → ℝ}
    (hμ_unif_gauge : TendstoUniformlyOn (fun m x ↦ minkowskiGauge (S m) x)
      (minkowskiGauge S_inf) atTop (closedBall 0 (2 * r₂)))
    (hu_unif_σ : TendstoUniformlyOn (fun m x ↦ if x ∈ S m then u m x else 1) u_inf
      atTop (closedBall 0 (2 * r₂)))
    (hu_inf_cont_ball : ContinuousOn u_inf (closedBall 0 (2 * r₂)))
    (hu_inf_fr : ∀ z ∈ frontier S_inf, u_inf z = 1)
    {z₀ p : ℕ → EuclideanSpace ℝ (Fin n)} {z_inf p_inf : EuclideanSpace ℝ (Fin n)}
    (hz₀ : ∀ m, z₀ m ∈ S m) (huz₀ : ∀ m, u m (z₀ m) ≤ s) (hp : ∀ m, p m ∈ frontier (S m))
    (hz_tend : Tendsto z₀ atTop (𝓝 z_inf)) (hp_tend : Tendsto p atTop (𝓝 p_inf))
    {ℓ : ℕ → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ}
    (hℓ : ∀ m, ∀ x ∈ S m, u m (z₀ m) + ℓ m (x - z₀ m) ≤ u m x)
    {err : ℕ → ℝ} (herr_tend : Tendsto err atTop (𝓝 0))
    (hlt : ∀ m, u m (p m) - u m (z₀ m) - ℓ m (p m - z₀ m) < err m) :
    p_inf ∈ frontier S_inf ∧ z_inf ∈ S_inf ∧ u_inf z_inf ≤ s ∧
      ∃ ℓ_inf : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ,
        (∀ x ∈ S_inf, u_inf z_inf + ℓ_inf (x - z_inf) ≤ u_inf x) ∧
        1 ≤ u_inf z_inf + ℓ_inf (p_inf - z_inf) := by
  have hr₂ : 0 < r₂ := hr₁.trans_le hr₁r₂
  let μs : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun m x ↦ minkowskiGauge (S m) x
  let ū : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun m x ↦ if x ∈ S m then u m x else 1
  have hμ_inf_cont : Continuous (minkowskiGauge S_inf) := by
    rw [Metric.continuous_iff]
    intro y ε hε
    refine ⟨ε * r₁, by positivity, fun z hz ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 := abs_minkowskiGauge_sub_le hS_inf_c hr₁ hball₁_inf z y
    rw [dist_eq_norm] at hz
    have h2 : (1 / r₁) * ‖z - y‖ < (1 / r₁) * (ε * r₁) :=
      mul_lt_mul_of_pos_left hz (by positivity)
    have h3 : (1 / r₁) * (ε * r₁) = ε := by field_simp [hr₁.ne']
    linarith
  have hp_inf_fr : p_inf ∈ frontier S_inf := by
    rw [mem_frontier_iff_minkowskiGauge_eq_one hS_inf_o hS_inf_c hr₁ hball₁_inf]
    have hμ_p : Tendsto (fun m ↦ μs m (p m)) atTop (𝓝 (minkowskiGauge S_inf p_inf)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
        ((Metric.tendstoUniformlyOn_iff.mp hμ_unif_gauge) (ε / 2) (by positivity))
      obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hp_tend) (ε * r₁ / 2) (by positivity)
      refine ⟨max N₁ N₂, fun m hm ↦ ?_⟩
      have hpm_cb : p m ∈ closedBall 0 (2 * r₂) := by
        have : p m ∈ closedBall 0 r₂ := closure_minimal
          ((hb2 m).trans ball_subset_closedBall) isClosed_closedBall
          (frontier_subset_closure (hp m))
        exact closedBall_subset_closedBall (by linarith) this
      have h1 : |μs m (p m) - minkowskiGauge S_inf (p m)| < ε / 2 := by
        simpa [Real.dist_eq, abs_sub_comm] using hN₁ m (le_of_max_le_left hm) (p m) hpm_cb
      have h2 : |minkowskiGauge S_inf (p m) - minkowskiGauge S_inf p_inf| < ε / 2 := by
        have hlip := abs_minkowskiGauge_sub_le hS_inf_c hr₁ hball₁_inf (p m) p_inf
        have hd : ‖p m - p_inf‖ < ε * r₁ / 2 := by
          simpa [dist_eq_norm] using hN₂ m (le_of_max_le_right hm)
        have hm2 : (1 / r₁) * ‖p m - p_inf‖ < (1 / r₁) * (ε * r₁ / 2) :=
          mul_lt_mul_of_pos_left hd (by positivity)
        have hsimp : (1 / r₁) * (ε * r₁ / 2) = ε / 2 := by field_simp [hr₁.ne']
        linarith
      rw [Real.dist_eq]
      have htri := abs_sub_le (μs m (p m)) (minkowskiGauge S_inf (p m))
        (minkowskiGauge S_inf p_inf)
      linarith
    have hconst1 : ∀ m, μs m (p m) = 1 := fun m ↦
      (mem_frontier_iff_minkowskiGauge_eq_one (hSo m) (hSc m) hr₁ (hb1 m)).mp (hp m)
    exact tendsto_nhds_unique hμ_p (by simp only [hconst1]; exact tendsto_const_nhds)
  have hz_inf_cl : z_inf ∈ closure S_inf := by
    rw [mem_closure_iff_minkowskiGauge_le_one hS_inf_o hS_inf_c hr₁ hball₁_inf]
    have hμ_z : Tendsto (fun m ↦ μs m (z₀ m)) atTop (𝓝 (minkowskiGauge S_inf z_inf)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
        ((Metric.tendstoUniformlyOn_iff.mp hμ_unif_gauge) (ε / 2) (by positivity))
      obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hz_tend) (ε * r₁ / 2) (by positivity)
      refine ⟨max N₁ N₂, fun m hm ↦ ?_⟩
      have hzm_cb : z₀ m ∈ closedBall 0 (2 * r₂) :=
        closedBall_subset_closedBall (by linarith) (ball_subset_closedBall (hb2 m (hz₀ m)))
      have h1 : |μs m (z₀ m) - minkowskiGauge S_inf (z₀ m)| < ε / 2 := by
        simpa [Real.dist_eq, abs_sub_comm] using hN₁ m (le_of_max_le_left hm) (z₀ m) hzm_cb
      have h2 : |minkowskiGauge S_inf (z₀ m) - minkowskiGauge S_inf z_inf| < ε / 2 := by
        have hlip := abs_minkowskiGauge_sub_le hS_inf_c hr₁ hball₁_inf (z₀ m) z_inf
        have hd : ‖z₀ m - z_inf‖ < ε * r₁ / 2 := by
          simpa [dist_eq_norm] using hN₂ m (le_of_max_le_right hm)
        have hm2 : (1 / r₁) * ‖z₀ m - z_inf‖ < (1 / r₁) * (ε * r₁ / 2) :=
          mul_lt_mul_of_pos_left hd (by positivity)
        have hsimp : (1 / r₁) * (ε * r₁ / 2) = ε / 2 := by field_simp [hr₁.ne']
        linarith
      rw [Real.dist_eq]
      have htri := abs_sub_le (μs m (z₀ m)) (minkowskiGauge S_inf (z₀ m))
        (minkowskiGauge S_inf z_inf)
      linarith
    exact le_of_tendsto hμ_z (Eventually.of_forall fun m ↦
      ((mem_iff_minkowskiGauge_lt_one (hSo m) (hSc m) hr₁ (hb1 m)).mp (hz₀ m)).le)
  have hu_z_tend : Tendsto (fun m ↦ u m (z₀ m)) atTop (𝓝 (u_inf z_inf)) := by
    have heq : (fun m ↦ u m (z₀ m)) = fun m ↦ ū m (z₀ m) := by
      ext m; simp [ū, hz₀ m]
    rw [heq, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
      ((Metric.tendstoUniformlyOn_iff.mp hu_unif_σ) (ε / 2) (by positivity))
    have hz_cb : z_inf ∈ closedBall 0 (2 * r₂) :=
      closure_minimal
        (hball₂_inf.trans ((ball_subset_ball (by linarith)).trans ball_subset_closedBall))
        isClosed_closedBall hz_inf_cl
    obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousOn_iff.mp hu_inf_cont_ball z_inf hz_cb
      (ε / 2) (by positivity)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hz_tend) δ hδ
    refine ⟨max N₁ N₂, fun m hm ↦ ?_⟩
    have hzm_cb : z₀ m ∈ closedBall 0 (2 * r₂) :=
      closedBall_subset_closedBall (by linarith) (ball_subset_closedBall (hb2 m (hz₀ m)))
    have h1 : |ū m (z₀ m) - u_inf (z₀ m)| < ε / 2 := by
      simpa [Real.dist_eq, abs_sub_comm] using hN₁ m (le_of_max_le_left hm) (z₀ m) hzm_cb
    have h2 : |u_inf (z₀ m) - u_inf z_inf| < ε / 2 := by
      simpa [Real.dist_eq] using hδ_cont (z₀ m) hzm_cb (hN₂ m (le_of_max_le_right hm))
    rw [Real.dist_eq]
    linarith [abs_sub_le (ū m (z₀ m)) (u_inf (z₀ m)) (u_inf z_inf)]
  have hu_z_inf : u_inf z_inf ≤ s :=
    le_of_tendsto hu_z_tend (Eventually.of_forall fun m ↦ huz₀ m)
  have hz_inf_S : z_inf ∈ S_inf := by
    by_contra hnot
    have hz_fr : z_inf ∈ frontier S_inf := hS_inf_o.frontier_eq.symm ▸ ⟨hz_inf_cl, hnot⟩
    rw [hu_inf_fr z_inf hz_fr] at hu_z_inf
    linarith
  obtain ⟨ρ, hρ_pos, hball_z⟩ := Metric.isOpen_iff.mp hS_inf_o z_inf hz_inf_S
  have hcb_z : closedBall z_inf (ρ / 2) ⊆ S_inf :=
    (closedBall_subset_ball (half_lt_self hρ_pos)).trans hball_z
  have hball_ev : ∀ᶠ m in atTop, closedBall (z₀ m) (ρ / 4) ⊆ S m := by
    obtain ⟨w₀, hw₀, hmax⟩ := (isCompact_closedBall z_inf (ρ / 2)).exists_isMaxOn
      ⟨z_inf, mem_closedBall_self (by positivity)⟩ hμ_inf_cont.continuousOn
    have hmax_lt1 : minkowskiGauge S_inf w₀ < 1 :=
      (mem_iff_minkowskiGauge_lt_one hS_inf_o hS_inf_c hr₁ hball₁_inf).mp (hcb_z hw₀)
    have hgap : 0 < 1 - minkowskiGauge S_inf w₀ := sub_pos.mpr hmax_lt1
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hμ_unif_gauge) _ hgap,
      Filter.eventually_atTop.mpr ((Metric.tendsto_atTop.mp hz_tend) (ρ / 4) (by positivity))]
      with m hm hz_close x hx
    have hx_cb2 : x ∈ closedBall z_inf (ρ / 2) := by
      rw [mem_closedBall] at hx ⊢
      have := dist_triangle x (z₀ m) z_inf
      linarith
    have hx_cb2r : x ∈ closedBall 0 (2 * r₂) :=
      closedBall_subset_closedBall (by linarith)
        (ball_subset_closedBall (hball₂_inf (hcb_z hx_cb2)))
    rw [mem_iff_minkowskiGauge_lt_one (hSo m) (hSc m) hr₁ (hb1 m)]
    have hd := hm x hx_cb2r
    rw [Real.dist_eq] at hd
    have hμx : minkowskiGauge S_inf x ≤ minkowskiGauge S_inf w₀ := hmax hx_cb2
    linarith [(abs_lt.mp hd).1]
  let g : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (ℓ m).toContinuousLinearMap
  have hg_inner : ∀ m y, ℓ m y = ⟪g m, y⟫_ℝ := fun m y ↦ by
    rw [InnerProductSpace.toDual_symm_apply, LinearMap.coe_toContinuousLinearMap']
  obtain ⟨N_ball, hN_ball⟩ := Filter.eventually_atTop.mp hball_ev
  have hg_bd : ∀ m, ‖g (m + N_ball)‖ ≤ 4 / ρ := fun m ↦ by
    set k := m + N_ball
    by_cases hg0 : g k = 0
    · rw [hg0, norm_zero]; positivity
    · have hpos : 0 < ‖g k‖ := norm_pos_iff.mpr hg0
      set x : EuclideanSpace ℝ (Fin n) := z₀ k + (ρ / (4 * ‖g k‖)) • g k
      have hx_S : x ∈ S k := by
        apply hN_ball k (Nat.le_add_left N_ball m)
        rw [mem_closedBall, dist_eq_norm, show x - z₀ k = (ρ / (4 * ‖g k‖)) • g k by simp [x],
          norm_smul, Real.norm_of_nonneg (by positivity)]
        have : ρ / (4 * ‖g k‖) * ‖g k‖ = ρ / 4 := by field_simp [hpos.ne']
        linarith
      have hsup := hℓ k x hx_S
      rw [hg_inner k, show x - z₀ k = (ρ / (4 * ‖g k‖)) • g k by simp [x],
        real_inner_smul_right, real_inner_self_eq_norm_sq] at hsup
      have h1 : ρ / (4 * ‖g k‖) * ‖g k‖ ^ 2 = (ρ / 4) * ‖g k‖ := by field_simp [hpos.ne']
      have h2 : u k x ≤ 1 := hu_le1 k x hx_S
      have h3 : 0 ≤ u k (z₀ k) := hunn k _ (hz₀ k)
      rw [le_div_iff₀ hρ_pos]
      linarith
  obtain ⟨g_inf, -, φ₄, hφ₄_mono, hg_tend⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (4 / ρ)).isSeqCompact
      (x := fun m ↦ g (m + N_ball)) (fun m ↦ mem_closedBall_zero_iff.mpr (hg_bd m))
  let ℓ_inf : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) g_inf).toLinearMap
  let τ : ℕ → ℕ := fun j ↦ φ₄ j + N_ball
  have hτ_tend : Tendsto τ atTop atTop :=
    (Filter.tendsto_add_atTop_nat N_ball).comp hφ₄_mono.tendsto_atTop
  have hℓ_inf_supp : ∀ x ∈ S_inf, u_inf z_inf + ℓ_inf (x - z_inf) ≤ u_inf x := fun x hx ↦ by
    have hx_cb : x ∈ closedBall 0 (2 * r₂) :=
      closedBall_subset_closedBall (by linarith) (ball_subset_closedBall (hball₂_inf hx))
    have hx_ev : ∀ᶠ j in atTop, x ∈ S (τ j) := by
      have hμx : minkowskiGauge S_inf x < 1 :=
        (mem_iff_minkowskiGauge_lt_one hS_inf_o hS_inf_c hr₁ hball₁_inf).mp hx
      filter_upwards [(hτ_tend.eventually
        ((Metric.tendstoUniformlyOn_iff.mp hμ_unif_gauge)
          (1 - minkowskiGauge S_inf x) (sub_pos.mpr hμx)))] with j hj
      rw [mem_iff_minkowskiGauge_lt_one (hSo (τ j)) (hSc (τ j)) hr₁ (hb1 (τ j))]
      have hd := hj x hx_cb
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).1]
    have hLHS : Tendsto (fun j ↦ u (τ j) (z₀ (τ j)) +
        ⟪g (τ j), x - z₀ (τ j)⟫_ℝ) atTop (𝓝 (u_inf z_inf + ℓ_inf (x - z_inf))) :=
      (hu_z_tend.comp hτ_tend).add (hg_tend.inner (tendsto_const_nhds.sub (hz_tend.comp hτ_tend)))
    have hRHS : Tendsto (fun j ↦ ū (τ j) x) atTop (𝓝 (u_inf x)) :=
      (hu_unif_σ.tendsto_at hx_cb).comp hτ_tend
    refine le_of_tendsto_of_tendsto hLHS hRHS ?_
    filter_upwards [hx_ev] with j hj
    simp only [ū, hj, ite_true, ← hg_inner (τ j)]
    exact hℓ (τ j) x hj
  have hL_p_ge : 1 ≤ u_inf z_inf + ℓ_inf (p_inf - z_inf) := by
    have hLHS : Tendsto (fun j ↦ 1 - u (τ j) (z₀ (τ j)) -
        ⟪g (τ j), p (τ j) - z₀ (τ j)⟫_ℝ) atTop
        (𝓝 (1 - u_inf z_inf - ℓ_inf (p_inf - z_inf))) :=
      (tendsto_const_nhds.sub (hu_z_tend.comp hτ_tend)).sub
        (hg_tend.inner ((hp_tend.comp hτ_tend).sub (hz_tend.comp hτ_tend)))
    have hle : 1 - u_inf z_inf - ℓ_inf (p_inf - z_inf) ≤ 0 := by
      refine le_of_tendsto_of_tendsto hLHS (herr_tend.comp hτ_tend)
        (Eventually.of_forall fun j ↦ ?_)
      have h1 := hlt (τ j)
      rw [hufr (τ j) _ (hp (τ j)), hg_inner (τ j)] at h1
      exact h1.le
    linarith
  exact ⟨hp_inf_fr, hz_inf_S, hu_z_inf, ℓ_inf, hℓ_inf_supp, hL_p_ge⟩

/-- Counterexample datum for `exists_interior_section_buffer`. -/
private structure BadBufferData (n : ℕ) (r₁ r₂ lam Lam s : ℝ) where
  S : Set (EuclideanSpace ℝ (Fin n))
  instS : DecidablePred (· ∈ S)
  hSo : IsOpen S
  hSc : Convex ℝ S
  hb1 : ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ S
  hb2 : S ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂
  u : EuclideanSpace ℝ (Fin n) → ℝ
  huc : ConvexOn ℝ S u
  hucont : ContinuousOn u (closure S)
  hunn : ∀ x ∈ S, 0 ≤ u x
  hufr : ∀ z ∈ frontier S, u z = 1
  hMA_lo : (ENNReal.ofReal lam) • volume.restrict S ≤
    TauCeti.mongeAmpereMeasure volume
      (fun x ↦ @ite _ (x ∈ S) (instS x) (u x : EReal) ⊤)
  hMA_hi : TauCeti.mongeAmpereMeasure volume
      (fun x ↦ @ite _ (x ∈ S) (instS x) (u x : EReal) ⊤) ≤
    (ENNReal.ofReal Lam) • volume.restrict S
  z₀ : EuclideanSpace ℝ (Fin n)
  hz₀ : z₀ ∈ S
  huz₀ : u z₀ ≤ s
  ℓ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ
  hℓ : ∀ x ∈ S, u z₀ + ℓ (x - z₀) ≤ u x
  p : EuclideanSpace ℝ (Fin n)
  hp : p ∈ frontier S
  err : ℝ
  hlt : u p - u z₀ - ℓ (p - z₀) < err

/-- Contradiction from a sequence of `BadBufferData` whose error tends to `0`. -/
private lemma exists_interior_section_buffer_aux {n : ℕ} (hn : 1 ≤ n)
    {r₁ r₂ lam Lam s : ℝ} (hr₁ : 0 < r₁) (hr₁r₂ : r₁ ≤ r₂) (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hs1 : s < 1) (B : ℕ → BadBufferData n r₁ r₂ lam Lam s)
    (herr : Tendsto (fun k ↦ (B k).err) atTop (𝓝 0)) : False := by
  have hr₂ : 0 < r₂ := hr₁.trans_le hr₁r₂
  obtain ⟨S_inf, u_inf, ψ, hψ_mono, hS_inf_o, hS_inf_c, hball₁_inf, hball₂_inf,
    hμ_unif, hu_unif₂, hu_inf_cont_ball, hu_inf_conv, hu_inf_fr⟩ :=
    @normalizedSection_compactness_subseq n hn r₁ r₂ lam Lam hr₁ hr₁r₂ hlam hlamLam
      (fun k ↦ (B k).S) (fun k ↦ (B k).instS) (fun k ↦ (B k).hSo) (fun k ↦ (B k).hSc)
      (fun k ↦ (B k).hb1) (fun k ↦ (B k).hb2) (fun k ↦ (B k).u) (fun k ↦ (B k).huc)
      (fun k ↦ (B k).hucont) (fun k ↦ (B k).hunn) (fun k ↦ (B k).hufr)
      (fun k ↦ (B k).hMA_hi)
  have hu_le1 : ∀ k, ∀ x ∈ (B k).S, (B k).u x ≤ 1 := fun k ↦
    convex_le_one_on_normalizedSection hn hr₁ hr₁r₂ (B k).hSo (B k).hSc (B k).hb1 (B k).hb2
      (B k).huc (B k).hucont (B k).hufr
  have hzp_comp : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin n)) r₂ ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin n)) r₂) :=
    (isCompact_closedBall 0 r₂).prod (isCompact_closedBall 0 r₂)
  obtain ⟨⟨z_inf, p_inf⟩, -, φ₃, hφ₃_mono, hzp_tend⟩ := hzp_comp.isSeqCompact
    (x := fun m ↦ ((B (ψ m)).z₀, (B (ψ m)).p))
    (fun m ↦ ⟨ball_subset_closedBall ((B (ψ m)).hb2 (B (ψ m)).hz₀),
      closure_minimal ((B (ψ m)).hb2.trans ball_subset_closedBall) isClosed_closedBall
        (frontier_subset_closure (B (ψ m)).hp)⟩)
  let σ : ℕ → ℕ := ψ ∘ φ₃
  have hσ_mono : StrictMono σ := hψ_mono.comp hφ₃_mono
  have hz_tend : Tendsto (fun m ↦ (B (σ m)).z₀) atTop (𝓝 z_inf) :=
    continuous_fst.continuousAt.tendsto.comp hzp_tend
  have hp_tend : Tendsto (fun m ↦ (B (σ m)).p) atTop (𝓝 p_inf) :=
    continuous_snd.continuousAt.tendsto.comp hzp_tend
  have hμ_unif_gauge : TendstoUniformlyOn (fun m x ↦ minkowskiGauge (B (σ m)).S x)
      (minkowskiGauge S_inf) atTop (closedBall 0 (2 * r₂)) :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
      hφ₃_mono.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp hμ_unif ε hε)
  have hu_unif_σ : TendstoUniformlyOn
      (fun m x ↦ @ite _ (x ∈ (B (σ m)).S) ((B (σ m)).instS x) ((B (σ m)).u x) 1) u_inf
      atTop (closedBall 0 (2 * r₂)) :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
      hφ₃_mono.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp hu_unif₂ ε hε)
  have hu_inf_cont : ContinuousOn u_inf (closure S_inf) :=
    hu_inf_cont_ball.mono (closure_minimal
      (hball₂_inf.trans ((ball_subset_ball (by linarith)).trans ball_subset_closedBall))
      isClosed_closedBall)
  obtain ⟨hp_inf_fr, hz_inf_S, hu_z_inf, ℓ_inf, hℓ_inf_supp, hL_p_ge⟩ :=
    @normalizedSection_limit_support_slope n r₁ r₂ s hr₁ hr₁r₂ hs1
      (fun m ↦ (B (σ m)).S) (fun m ↦ (B (σ m)).instS)
      (fun m ↦ (B (σ m)).hSo) (fun m ↦ (B (σ m)).hSc)
      (fun m ↦ (B (σ m)).hb1) (fun m ↦ (B (σ m)).hb2) (fun m ↦ (B (σ m)).u)
      (fun m ↦ (B (σ m)).hunn) (fun m ↦ hu_le1 (σ m)) (fun m ↦ (B (σ m)).hufr)
      S_inf hS_inf_o hS_inf_c hball₁_inf hball₂_inf u_inf
      hμ_unif_gauge hu_unif_σ hu_inf_cont_ball hu_inf_fr
      (fun m ↦ (B (σ m)).z₀) (fun m ↦ (B (σ m)).p) z_inf p_inf
      (fun m ↦ (B (σ m)).hz₀) (fun m ↦ (B (σ m)).huz₀) (fun m ↦ (B (σ m)).hp)
      hz_tend hp_tend (fun m ↦ (B (σ m)).ℓ) (fun m ↦ (B (σ m)).hℓ)
      (fun m ↦ (B (σ m)).err) (herr.comp hσ_mono.tendsto_atTop)
      (fun m ↦ (B (σ m)).hlt)
  obtain ⟨hMA_inf_lo, hMA_inf_hi⟩ :=
    @limit_mongeAmpereMeasure_bounds n r₁ r₂ lam Lam hr₁ hlam hlamLam
      (fun m ↦ (B (σ m)).S) (fun m ↦ (B (σ m)).instS) S_inf (Classical.decPred _)
      (fun m ↦ (B (σ m)).hSo) (fun m ↦ (B (σ m)).hSc) (fun m ↦ (B (σ m)).hb1)
      hS_inf_o hS_inf_c hball₁_inf hball₂_inf hμ_unif_gauge
      (fun m ↦ (B (σ m)).u) u_inf (fun m ↦ (B (σ m)).huc)
      (fun m ↦ (B (σ m)).hMA_lo) (fun m ↦ (B (σ m)).hMA_hi)
      hu_unif_σ hu_inf_conv
  have hstrict := @caffarelli_no_interior_contact_to_frontier n hn
    S_inf (Classical.decPred _) r₁ r₂ lam Lam hr₁ hlam hlamLam
    hS_inf_o hS_inf_c hball₁_inf hball₂_inf u_inf
    hu_inf_conv hu_inf_cont hu_inf_fr hMA_inf_lo hMA_inf_hi
    z_inf p_inf hz_inf_S (hu_z_inf.trans_lt hs1) hp_inf_fr ℓ_inf hℓ_inf_supp
  linarith

/-- **Quantitative interior boundary buffer for normalized Aleksandrov Monge–Ampère sections.**
For `n ≥ 1`, `0 < r₁ ≤ r₂`, `0 < lam ≤ Lam`, and `s ∈ (0, 1)`, there exists `c_s > 0` such that
on every normalized section `S` (`ball 0 r₁ ⊆ S ⊆ ball 0 r₂`), every convex `u ∈ C(closure S)` with
`0 ≤ u` on `S`, `u = 1` on `frontier S`, and `lam • volume ≤ MA_u ≤ Lam • volume`, every point
`z₀ ∈ S` with `u z₀ ≤ s`, every supporting slope `ℓ` of `u` at `z₀`, and every `p ∈ frontier S`
satisfy `c_s ≤ u p - u z₀ - ℓ (p - z₀)`. -/
theorem exists_interior_section_buffer {n : ℕ} (hn : 1 ≤ n)
    {r₁ r₂ lam Lam s : ℝ} (hr₁ : 0 < r₁) (hr₁r₂ : r₁ ≤ r₂) (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hs1 : s < 1) :
    ∃ c_s : ℝ, 0 < c_s ∧
      ∀ {S : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ S)]
        (_hSo : IsOpen S) (_hSc : Convex ℝ S)
        (_hball₁ : ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ S)
        (_hball₂ : S ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂)
        {u : EuclideanSpace ℝ (Fin n) → ℝ}
        (_hu_conv : ConvexOn ℝ S u) (_hu_cont : ContinuousOn u (closure S))
        (_hu_nn : ∀ x ∈ S, 0 ≤ u x) (_hu_fr : ∀ z ∈ frontier S, u z = 1)
        (_hMA_lo : (ENNReal.ofReal lam) • volume.restrict S ≤
          TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ S then (u x : EReal) else ⊤))
        (_hMA_hi : TauCeti.mongeAmpereMeasure volume
            (fun x ↦ if x ∈ S then (u x : EReal) else ⊤) ≤
          (ENNReal.ofReal Lam) • volume.restrict S)
        {z₀ : EuclideanSpace ℝ (Fin n)} (_hz₀ : z₀ ∈ S) (_hu_z₀ : u z₀ ≤ s)
        {ℓ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ}
        (_hℓ : ∀ x ∈ S, u z₀ + ℓ (x - z₀) ≤ u x),
        ∀ p ∈ frontier S, c_s ≤ u p - u z₀ - ℓ (p - z₀) := by
  by_contra hnot
  have hseq : ∀ k : ℕ, Nonempty { d : BadBufferData n r₁ r₂ lam Lam s //
      d.err = 1 / ((k : ℝ) + 1) } := fun k ↦ by
    by_contra hnone
    apply hnot
    refine ⟨1 / ((k : ℝ) + 1), by positivity, ?_⟩
    intro S instS hSo hSc hb1 hb2 u huc hucont hunn hufr hlo hhi z₀ hz₀ huz₀ ℓ hℓ p hp
    by_contra hlt
    exact hnone ⟨⟨⟨S, instS, hSo, hSc, hb1, hb2, u, huc, hucont, hunn, hufr, hlo, hhi,
      z₀, hz₀, huz₀, ℓ, hℓ, p, hp, 1 / ((k : ℝ) + 1), not_le.mp hlt⟩, rfl⟩⟩
  let B : ℕ → BadBufferData n r₁ r₂ lam Lam s := fun k ↦ (Classical.choice (hseq k)).1
  have herr : Tendsto (fun k ↦ (B k).err) atTop (𝓝 0) := by
    have heq : (fun k ↦ (B k).err) = fun k : ℕ ↦ 1 / ((k : ℝ) + 1) := by
      ext k; exact (Classical.choice (hseq k)).2
    rw [heq]; exact tendsto_one_div_add_atTop_nhds_zero_nat
  exact exists_interior_section_buffer_aux hn hr₁ hr₁r₂ hlam hlamLam hs1 B herr

/-- **Uniform boundary buffer, quasi-symmetry, and engulfing on `S_s = {x ∈ S | u x ≤ s}`.**
On every normalized Aleksandrov Monge–Ampère section `S` (`ball 0 r₁ ⊆ S ⊆ ball 0 r₂`) with
`lam • volume ≤ MA_u ≤ Lam • volume`, `u ∈ C(closure S)` convex on `S`, `0 ≤ u` on `S`, and
`u = 1` on `frontier S`, there exist universal constants `c_s > 0` and `θ_s > 1` (depending only
on `n, r₁, r₂, lam, Lam, s`) such that for all `x, y, z₀ ∈ S` with `u x, u y, u z₀ ≤ s` and
supporting slopes `ℓ_x, ℓ_y, ℓ_z` of `u` at `x, y, z₀`:
1. `closure (convexSection S u x ℓ_x c_s) ⊆ S`;
2. `u x - u y - ℓ_y (x - y) ≤ θ_s * (u y - u x - ℓ_x (y - x))`;
3. `u z₀ - u x - ℓ_x (z₀ - x) ≤ θ_s * max (u y - u x - ℓ_x (y - x)) (u y - u z₀ - ℓ_z (y - z₀))`. -/
theorem interior_section_uniform_engulfing {n : ℕ} (hn : 1 ≤ n)
    {r₁ r₂ lam Lam s : ℝ} (hr₁ : 0 < r₁) (hr₁r₂ : r₁ ≤ r₂) (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hs1 : s < 1) :
    ∃ (c_s θ_s : ℝ), 0 < c_s ∧ 1 < θ_s ∧
      ∀ {S : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ S)]
        (_hSo : IsOpen S) (_hSc : Convex ℝ S)
        (_hball₁ : ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ S)
        (_hball₂ : S ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂)
        {u : EuclideanSpace ℝ (Fin n) → ℝ}
        (_hu_conv : ConvexOn ℝ S u) (_hu_cont : ContinuousOn u (closure S))
        (_hu_nn : ∀ x ∈ S, 0 ≤ u x) (_hu_fr : ∀ z ∈ frontier S, u z = 1)
        (_hMA_lo : (ENNReal.ofReal lam) • volume.restrict S ≤
          TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ S then (u x : EReal) else ⊤))
        (_hMA_hi : TauCeti.mongeAmpereMeasure volume
            (fun x ↦ if x ∈ S then (u x : EReal) else ⊤) ≤
          (ENNReal.ofReal Lam) • volume.restrict S),
        (∀ {x : EuclideanSpace ℝ (Fin n)}, x ∈ S → u x ≤ s →
          ∀ {ℓ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ}, (∀ w ∈ S, u x + ℓ (w - x) ≤ u w) →
            closure (TauCeti.convexSection S u x ℓ c_s) ⊆ S) ∧
        (∀ {x y z₀ : EuclideanSpace ℝ (Fin n)}, x ∈ S → u x ≤ s → y ∈ S → u y ≤ s →
          z₀ ∈ S → u z₀ ≤ s →
          ∀ {ℓx ℓy ℓz : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ},
            (∀ w ∈ S, u x + ℓx (w - x) ≤ u w) →
            (∀ w ∈ S, u y + ℓy (w - y) ≤ u w) →
            (∀ w ∈ S, u z₀ + ℓz (w - z₀) ≤ u w) →
            (u x - u y - ℓy (x - y) ≤ θ_s * (u y - u x - ℓx (y - x))) ∧
            (u z₀ - u x - ℓx (z₀ - x) ≤
              θ_s * max (u y - u x - ℓx (y - x)) (u y - u z₀ - ℓz (y - z₀)))) := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hr₂ : 0 < r₂ := hr₁.trans_le hr₁r₂
  have hLam_pos : 0 < Lam := hlam.trans_le hlamLam
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := exists_interior_section_buffer hn hr₁ hr₁r₂ hlam hlamLam hs1
  obtain ⟨C_b, hCb_pos, hCb⟩ :=
    normalizedSection_boundary_modulus (n := n) hn (r₂ := r₂) hLam_pos.le
  obtain ⟨C_eng, hC_eng⟩ := TauCeti.exists_convexSection_subset_convexSection
    (E := EuclideanSpace ℝ (Fin n)) volume
  set c_s : ℝ := c₀ / 2
  have hc_s_pos : 0 < c_s := half_pos hc₀_pos
  -- Uniform lower bound on `1 - minkowskiGauge S x` for `u x ≤ s`.
  set δ_s : ℝ := min (1 / 2) (((1 - s) / C_b) ^ n)
  have hδ_s_pos : 0 < δ_s := lt_min (by norm_num) (pow_pos (div_pos (sub_pos.mpr hs1) hCb_pos) n)
  set M_s : ℝ := 1 + (2 / (δ_s * r₁)) * (2 * r₂)
  have hM_s_pos : 0 < M_s := by positivity
  set θ₀ : ℝ := 1 + (C_eng : ℝ) * Lam / lam
  have hθ₀_ge1 : 1 ≤ θ₀ := by
    simp only [θ₀]; linarith [show 0 ≤ (C_eng : ℝ) * Lam / lam by positivity]
  set θ_s : ℝ := max (θ₀ ^ 2 + 1) (4 * θ₀ * M_s / c_s + 1)
  have hθ_s_gt1 : 1 < θ_s := lt_of_lt_of_le (by nlinarith) (le_max_left _ _)
  have hθ₀_le : θ₀ ≤ θ_s := by
    have h1 : θ₀ ≤ θ₀ ^ 2 + 1 := by nlinarith
    exact h1.trans (le_max_left _ _)
  have hθ₀2_le : θ₀ ^ 2 ≤ θ_s := (by linarith : θ₀ ^ 2 ≤ θ₀ ^ 2 + 1).trans (le_max_left _ _)
  refine ⟨c_s, θ_s, hc_s_pos, hθ_s_gt1, ?_⟩
  intro S _ hSo hSc hball₁ hball₂ u hu_conv hu_cont hu_nn hu_fr hMA_lo hMA_hi
  have hSb : Bornology.IsBounded S := isBounded_ball.subset hball₂
  -- Helper 1: Boundary buffer `closure (convexSection S u x ℓ h) ⊆ S` for any `h < c₀`.
  have hbuf : ∀ {x : EuclideanSpace ℝ (Fin n)}, x ∈ S → u x ≤ s →
      ∀ {ℓ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ}, (∀ w ∈ S, u x + ℓ (w - x) ≤ u w) →
      ∀ {h : ℝ}, h < c₀ → closure (TauCeti.convexSection S u x ℓ h) ⊆ S := by
    intro x hx hux ℓ hℓ h hh z hz
    have hz_cl : z ∈ closure S := closure_mono TauCeti.convexSection_subset hz
    by_contra hz_notS
    have hz_fr : z ∈ frontier S := hSo.frontier_eq.symm ▸ ⟨hz_cl, hz_notS⟩
    have hsep : c₀ ≤ u z - u x - ℓ (z - x) :=
      hc₀ hSo hSc hball₁ hball₂ hu_conv hu_cont hu_nn hu_fr hMA_lo hMA_hi hx hux hℓ z hz_fr
    have hℓc : Continuous ℓ := ℓ.continuous_of_finiteDimensional
    have hle : u z - u x - ℓ (z - x) ≤ h := by
      have hcl : IsClosed {w ∈ closure S | u w - u x - ℓ (w - x) ≤ h} := by
        have heq : {w ∈ closure S | u w - u x - ℓ (w - x) ≤ h} =
            closure S ∩ (fun w ↦ u w - u x - ℓ (w - x)) ⁻¹' Iic h := rfl
        rw [heq]
        exact ((hu_cont.sub continuousOn_const).sub
          (hℓc.comp (continuous_id.sub
            continuous_const)).continuousOn).preimage_isClosed_of_isClosed
          isClosed_closure isClosed_Iic
      have hsub : TauCeti.convexSection S u x ℓ h ⊆ {w ∈ closure S | u w - u x - ℓ (w - x) ≤ h} :=
        fun w hw ↦ by
          have hw' := TauCeti.mem_convexSection_iff.mp hw
          exact ⟨subset_closure hw'.1, by linarith [hw'.2]⟩
      exact (closure_minimal hsub hcl hz).2
    linarith
  -- Helper 2: Upper bound `u w - u x - ℓ (w - x) ≤ M_s` for `x, w ∈ S` with `u x ≤ s`.
  have hd_upper : ∀ {x w : EuclideanSpace ℝ (Fin n)}, x ∈ S → u x ≤ s → w ∈ S →
      ∀ {ℓ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ}, (∀ y ∈ S, u x + ℓ (y - x) ≤ u y) →
      u w - u x - ℓ (w - x) ≤ M_s := by
    intro x w hx hux hw ℓ hℓ
    -- First show `1 - minkowskiGauge S x ≥ δ_s`, hence `ball x (δ_s * r₁) ⊆ S`.
    have hμ_le : minkowskiGauge S x ≤ 1 - δ_s := by
      by_cases hhalf : minkowskiGauge S x < 1 / 2
      · linarith [min_le_left (1 / 2) (((1 - s) / C_b) ^ n)]
      · push Not at hhalf
        have h1 := hCb hr₁ hSo hSc hball₁ hball₂ hu_conv hu_cont hu_fr hMA_hi x hx hhalf
        have h2 : (1 - s) / C_b ≤ (1 - minkowskiGauge S x) ^ ((n : ℝ)⁻¹) := by
          rw [div_le_iff₀ hCb_pos]; linarith
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hμ_lt : minkowskiGauge S x < 1 :=
          (mem_iff_minkowskiGauge_lt_one hSo hSc hr₁ hball₁).mp hx
        have h3 := Real.rpow_le_rpow (by positivity) h2 (Nat.cast_nonneg n)
        rw [← Real.rpow_mul (sub_nonneg.mpr hμ_lt.le), inv_mul_cancel₀ hn_pos.ne', Real.rpow_one,
          Real.rpow_natCast] at h3
        have h4 : δ_s ≤ ((1 - s) / C_b) ^ n := min_le_right _ _
        linarith
    have hball_x : ball x (δ_s * r₁) ⊆ S := fun y hy ↦ by
      rw [mem_iff_minkowskiGauge_lt_one hSo hSc hr₁ hball₁]
      have h1 := abs_minkowskiGauge_sub_le hSc hr₁ hball₁ y x
      have h2 : ‖y - x‖ < δ_s * r₁ := by rwa [mem_ball, dist_eq_norm] at hy
      have h3 : (1 / r₁) * ‖y - x‖ < δ_s := by
        calc (1 / r₁) * ‖y - x‖ < (1 / r₁) * (δ_s * r₁) :=
              mul_lt_mul_of_pos_left h2 (by positivity)
          _ = δ_s := by field_simp [hr₁.ne']
      linarith [(abs_le.mp h1).2]
    -- Show `u y ≤ 1` on `S` and bound `|ℓ (w - x)| ≤ (2 / (δ_s * r₁)) * (2 * r₂)`.
    have hu_le1_S : ∀ y ∈ S, u y ≤ 1 :=
      convex_le_one_on_normalizedSection hn hr₁ hr₁r₂ hSo hSc hball₁ hball₂ hu_conv hu_cont hu_fr
    -- Bound `-ℓ (w - x)` using `x - ((δ_s r₁ / 2) / ‖w - x‖) • (w - x) ∈ ball x (δ_s r₁) ⊆ S`.
    have hℓ_neg_le : -ℓ (w - x) ≤ (2 / (δ_s * r₁)) * (2 * r₂) := by
      by_cases hwx : w = x
      · subst hwx; simp only [sub_self, map_zero, neg_zero]; positivity
      · have hnw_pos : 0 < ‖w - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwx)
        set t : ℝ := δ_s * r₁ / (2 * ‖w - x‖)
        have ht_pos : 0 < t := by positivity
        have hy_S : x - t • (w - x) ∈ S := by
          apply hball_x
          rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
            Real.norm_of_nonneg ht_pos.le]
          have : t * ‖w - x‖ = δ_s * r₁ / 2 := by simp only [t]; field_simp [hnw_pos.ne']
          linarith [show 0 < δ_s * r₁ by positivity]
        have hsup := hℓ _ hy_S
        rw [sub_sub_cancel_left, map_neg, map_smul, smul_eq_mul] at hsup
        have hnw_le : ‖w - x‖ ≤ 2 * r₂ := by
          have hw2 : ‖w‖ < r₂ := mem_ball_zero_iff.mp (hball₂ hw)
          have hx2 : ‖x‖ < r₂ := mem_ball_zero_iff.mp (hball₂ hx)
          linarith [norm_sub_le w x]
        have h1 : t * (-ℓ (w - x)) ≤ 1 := by
          have : u (x - t • (w - x)) ≤ 1 := hu_le1_S _ hy_S
          have : 0 ≤ u x := hu_nn x hx
          linarith
        have h2 : -ℓ (w - x) ≤ 1 / t := (le_div_iff₀ ht_pos).mpr (by linarith)
        have h3 : 1 / t = (2 / (δ_s * r₁)) * ‖w - x‖ := by
          simp only [t]; field_simp [hnw_pos.ne', (mul_pos hδ_s_pos hr₁).ne']
        rw [h3] at h2
        exact h2.trans (mul_le_mul_of_nonneg_left hnw_le (by positivity))
    have huw1 : u w ≤ 1 := hu_le1_S w hw
    have hux0 : 0 ≤ u x := hu_nn x hx
    simp only [M_s]; linarith
  -- Helper 3: Engulfing step for small height `< c_s / 2`.
  let lam_nn : ℝ≥0 := ⟨lam, hlam.le⟩
  let Lam_nn : ℝ≥0 := ⟨Lam, hLam_pos.le⟩
  have hlam_enn : (lam_nn : ℝ≥0∞) = ENNReal.ofReal lam :=
    (ENNReal.ofReal_eq_coe_nnreal hlam.le).symm
  have hLam_enn : (Lam_nn : ℝ≥0∞) = ENNReal.ofReal Lam :=
    (ENNReal.ofReal_eq_coe_nnreal hLam_pos.le).symm
  have hlam_r : (lam_nn : ℝ) = lam := rfl
  have hLam_r : (Lam_nn : ℝ) = Lam := rfl
  have hMA_lo_nn : (lam_nn : ℝ≥0∞) • volume.restrict S ≤
      TauCeti.mongeAmpereMeasure volume (fun y ↦ if y ∈ S then (u y : EReal) else ⊤) := by
    rwa [hlam_enn]
  have hMA_hi_nn : TauCeti.mongeAmpereMeasure volume
      (fun y ↦ if y ∈ S then (u y : EReal) else ⊤) ≤ (Lam_nn : ℝ≥0∞) • volume.restrict S := by
    rwa [hLam_enn]
  have heng_small : ∀ {a b : EuclideanSpace ℝ (Fin n)}, a ∈ S → u a ≤ s → b ∈ S →
      ∀ {ℓa ℓb : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ},
        (∀ w ∈ S, u a + ℓa (w - a) ≤ u w) →
        (∀ w ∈ S, u b + ℓb (w - b) ≤ u w) →
      ∀ {h : ℝ}, h < c_s → u b - u a - ℓa (b - a) < h →
        TauCeti.convexSection S u a ℓa h ⊆ TauCeti.convexSection S u b ℓb (θ₀ * h) := by
    intro a b ha hua hb ℓa ℓb hℓa hℓb h hh hba
    have h2h : 2 * h < c₀ := by simp only [c_s] at hh; linarith
    have hcl : closure (TauCeti.convexSection S u a ℓa (2 * h)) ⊆ S := hbuf ha hua hℓa h2h
    have hbdd : Bornology.IsBounded (TauCeti.convexSection S u a ℓa (2 * h)) :=
      hSb.subset TauCeti.convexSection_subset
    have hb_mem : b ∈ TauCeti.convexSection S u a ℓa h :=
      TauCeti.mem_convexSection_iff.mpr ⟨hb, by linarith⟩
    have hsub := hC_eng S u a ℓa h lam_nn Lam_nn hSo hu_conv
      (fun y hy ↦ by rw [← map_sub]; exact hℓa y hy) hbdd hcl (NNReal.coe_pos.mp hlam)
      hMA_lo_nn hMA_hi_nn b hb_mem ℓb (fun z hz ↦ by rw [← map_sub]; exact hℓb z hz)
    have hθ_eq : (1 + (C_eng : ℝ) * (Lam_nn : ℝ) / (lam_nn : ℝ)) * h = θ₀ * h := by
      rw [hLam_r, hlam_r]
    rwa [hθ_eq] at hsub
  refine ⟨?_, ?_⟩
  · intro x hx hux ℓ hℓ
    exact hbuf hx hux hℓ (by simp only [c_s]; linarith : c_s < c₀)
  intro x y z₀ hx hux hy huy hz huz ℓx ℓy ℓz hℓx hℓy hℓz
  set dxy : ℝ := u y - u x - ℓx (y - x)
  set dyx : ℝ := u x - u y - ℓy (x - y)
  set dzy : ℝ := u y - u z₀ - ℓz (y - z₀)
  set dyz : ℝ := u z₀ - u y - ℓy (z₀ - y)
  set dxz : ℝ := u z₀ - u x - ℓx (z₀ - x)
  have hdxy_nn : 0 ≤ dxy := by linarith [hℓx y hy]
  have hdzy_nn : 0 ≤ dzy := by linarith [hℓz y hy]
  -- Part 1: Quasi-symmetry `dyx ≤ θ_s * dxy`.
  have hqsym_small : ∀ {a b : EuclideanSpace ℝ (Fin n)}, a ∈ S → u a ≤ s → b ∈ S →
      ∀ {ℓa ℓb : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ},
        (∀ w ∈ S, u a + ℓa (w - a) ≤ u w) →
        (∀ w ∈ S, u b + ℓb (w - b) ≤ u w) →
      u b - u a - ℓa (b - a) < c_s / 2 →
      u a - u b - ℓb (a - b) ≤ θ₀ * (u b - u a - ℓa (b - a)) := by
    intro a b ha hua hb ℓa ℓb hℓa hℓb hlt
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set δ : ℝ := min (c_s / 4) (ε / θ₀)
    have hδ_pos : 0 < δ := lt_min (by positivity) (div_pos hε (by linarith))
    set h : ℝ := u b - u a - ℓa (b - a) + δ
    have hh_pos : 0 < h := by linarith [hℓa b hb]
    have hh_lt : h < c_s := by
      have := min_le_left (c_s / 4) (ε / θ₀); linarith
    have ha_mem : a ∈ TauCeti.convexSection S u a ℓa h :=
      TauCeti.mem_convexSection_iff.mpr ⟨ha, by simp; linarith⟩
    have ha_in := heng_small ha hua hb hℓa hℓb hh_lt (by simp [h]; linarith) ha_mem
    have h1 := (TauCeti.mem_convexSection_iff.mp ha_in).2
    have h2 : θ₀ * δ ≤ ε := by
      have hle := min_le_right (c_s / 4) (ε / θ₀)
      have := mul_le_mul_of_nonneg_left hle (by linarith : 0 ≤ θ₀)
      rwa [mul_div_cancel₀ ε (by linarith : θ₀ ≠ 0)] at this
    simp only [h] at h1
    linarith
  have hsym : dyx ≤ θ_s * dxy := by
    by_cases hlt : dxy < c_s / 2
    · exact (hqsym_small hx hux hy hℓx hℓy hlt).trans
        (mul_le_mul_of_nonneg_right hθ₀_le hdxy_nn)
    · push Not at hlt
      have hup : dyx ≤ M_s := hd_upper hy huy hx hℓy
      have h1 : 4 * θ₀ * M_s / c_s ≤ θ_s :=
        (by linarith : 4 * θ₀ * M_s / c_s ≤ 4 * θ₀ * M_s / c_s + 1).trans (le_max_right _ _)
      have h2 : M_s ≤ (4 * θ₀ * M_s / c_s) * (c_s / 2) := by
        have : (4 * θ₀ * M_s / c_s) * (c_s / 2) = 2 * θ₀ * M_s := by field_simp [hc_s_pos.ne']; ring
        rw [this]; nlinarith
      exact hup.trans (h2.trans (mul_le_mul h1 hlt (by positivity) (by linarith)))
  -- Part 2: Engulfing `dxz ≤ θ_s * max dxy dzy`.
  have heng : dxz ≤ θ_s * max dxy dzy := by
    set m := max dxy dzy
    have hm_nn : 0 ≤ m := le_trans hdxy_nn (le_max_left _ _)
    by_cases hlt : m < c_s / (4 * θ₀)
    · have hdxy_lt : dxy < c_s / 2 := by
        have h1 : dxy ≤ m := le_max_left _ _
        have h2 : c_s / (4 * θ₀) ≤ c_s / 2 :=
          div_le_div_of_nonneg_left hc_s_pos.le (by norm_num) (by linarith)
        linarith
      have hdzy_lt : dzy < c_s / 2 := by
        have h1 : dzy ≤ m := le_max_right _ _
        have h2 : c_s / (4 * θ₀) ≤ c_s / 2 :=
          div_le_div_of_nonneg_left hc_s_pos.le (by norm_num) (by linarith)
        linarith
      have hdyx_le : dyx ≤ θ₀ * dxy := hqsym_small hx hux hy hℓx hℓy hdxy_lt
      have hdyz_le : dyz ≤ θ₀ * dzy := hqsym_small hz huz hy hℓz hℓy hdzy_lt
      have hmax_lt : max dyx dyz < c_s / 2 := by
        have h1 : max dyx dyz ≤ θ₀ * m := max_le
          (hdyx_le.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)))
          (hdyz_le.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)))
        have h2 : θ₀ * m < c_s / 4 := by
          have := mul_lt_mul_of_pos_left hlt (by linarith : 0 < θ₀)
          have heq : θ₀ * (c_s / (4 * θ₀)) = c_s / 4 := by field_simp [(by linarith : θ₀ ≠ 0)]
          linarith
        linarith
      have hdxz_le : dxz ≤ θ₀ * max dyx dyz := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        set δ : ℝ := min (c_s / 4) (ε / θ₀)
        have hδ_pos : 0 < δ := lt_min (by positivity) (div_pos hε (by linarith))
        set h : ℝ := max dyx dyz + δ
        have hh_lt : h < c_s := by
          have := min_le_left (c_s / 4) (ε / θ₀); linarith
        have hmax_lt_h : max dyx dyz < h := by simp only [h]; linarith
        have hx_in : dyx < h := lt_of_le_of_lt (le_max_left _ _) hmax_lt_h
        have hz_in_h : dyz < h := lt_of_le_of_lt (le_max_right _ _) hmax_lt_h
        have hz_mem : z₀ ∈ TauCeti.convexSection S u y ℓy h :=
          TauCeti.mem_convexSection_iff.mpr ⟨hz, by linarith⟩
        have hz_in := heng_small hy huy hx hℓy hℓx hh_lt hx_in hz_mem
        have h1 := (TauCeti.mem_convexSection_iff.mp hz_in).2
        have h2 : θ₀ * δ ≤ ε := by
          have hle := min_le_right (c_s / 4) (ε / θ₀)
          have := mul_le_mul_of_nonneg_left hle (by linarith : 0 ≤ θ₀)
          rwa [mul_div_cancel₀ ε (by linarith : θ₀ ≠ 0)] at this
        simp only [h] at h1
        linarith
      have hmax_le : max dyx dyz ≤ θ₀ * m := max_le
        (hdyx_le.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)))
        (hdyz_le.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)))
      calc dxz ≤ θ₀ * max dyx dyz := hdxz_le
        _ ≤ θ₀ * (θ₀ * m) := mul_le_mul_of_nonneg_left hmax_le (by linarith)
        _ = θ₀ ^ 2 * m := by ring
        _ ≤ θ_s * m := mul_le_mul_of_nonneg_right hθ₀2_le hm_nn
    · push Not at hlt
      have hup : dxz ≤ M_s := hd_upper hx hux hz hℓx
      have h1 : 4 * θ₀ * M_s / c_s ≤ θ_s :=
        (by linarith : 4 * θ₀ * M_s / c_s ≤ 4 * θ₀ * M_s / c_s + 1).trans (le_max_right _ _)
      have h2 : M_s = (4 * θ₀ * M_s / c_s) * (c_s / (4 * θ₀)) := by
        field_simp [hc_s_pos.ne', (by linarith : θ₀ ≠ 0)]
      calc dxz ≤ M_s := hup
        _ = (4 * θ₀ * M_s / c_s) * (c_s / (4 * θ₀)) := h2
        _ ≤ θ_s * m := mul_le_mul h1 hlt (by positivity) (by linarith)
  exact ⟨hsym, heng⟩

end TauCeti.PDE
