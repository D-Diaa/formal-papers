/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Derivative Transversality Covering and Zero-Dimension Exceptional Sets

This module proves the Pyartli–Hochman derivative transversality sublevel covering lemma
(`Dynamics.exists_sublevel_cover_of_iteratedDeriv_gt`) and deduces that the exceptional parameter
set failing eventual exponential separation under a uniformly bounded family of transversal
$C^{n+1}$ maps has Hausdorff dimension zero (`Dynamics.dimH_transversality_exceptional_eq_zero`),
all proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `Dynamics.exists_sublevel_cover_of_iteratedDeriv_gt`: Pyartli–Hochman sublevel covering lemma
  for $C^{n+1}$ maps on $(a', b')$ satisfying $\max_{p \le n} |f^{(p)}(x)| > c$ and
  $|f^{(p)}(x)| \le M$ on $[a, b]$.
- `Dynamics.dimH_transversality_exceptional_eq_zero`: vanishing Hausdorff dimension of the
  exceptional parameter set for families of transversal $C^{n+1}$ maps of exponential size.

## References

- M. Hochman, *On self-similar sets with overlaps and inverse theorems for entropy*, Annals of
  Mathematics **180** (2014), no. 2, 773–822.
- B. Bárány, K. Simon, and B. Solomyak, *Self-Similar and Self-Affine Sets and Measures*,
  Mathematical Surveys and Monographs **276**, American Mathematical Society, Providence, RI, 2023.
- K. J. Falconer, *Fractal Geometry: Mathematical Foundations and Applications*, 3rd ed., John
  Wiley & Sons, Chichester, 2014, Chapters 2 and 9, ISBN 978-1-119-94239-9, MR3236784.
- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Studies in Advanced
  Mathematics **44**, Cambridge University Press, Cambridge, 1995, Chapter 4, ISBN 0-521-46576-1,
  doi:10.1017/CBO9780511623813.

## Tags

transversality, iterated derivative, sublevel set, Hausdorff dimension, iterated function system
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Dynamics

section PyartliTransversality

private lemma sdiff_Icc_eq_union_Ioo (q p : ℝ × ℝ) :
    Set.Ioo q.1 q.2 \ Set.Icc p.1 p.2 =
      Set.Ioo q.1 (min q.2 p.1) ∪ Set.Ioo (max q.1 p.2) q.2 := by
  ext x
  simp only [Set.mem_sdiff, mem_Ioo, mem_Icc, mem_union, lt_min_iff, max_lt_iff]
  constructor
  · rintro ⟨⟨hx1, hx2⟩, hnot⟩
    by_cases hxp : x < p.1
    · exact Or.inl ⟨hx1, hx2, hxp⟩
    · exact Or.inr ⟨⟨hx1, lt_of_not_ge fun hle ↦ hnot ⟨not_lt.mp hxp, hle⟩⟩, hx2⟩
  · rintro (⟨hx1, hx2, hxp⟩ | ⟨⟨hx1, hxp⟩, hx2⟩)
    · exact ⟨⟨hx1, hx2⟩, fun ⟨h1, _⟩ ↦ hxp.not_ge h1⟩
    · exact ⟨⟨hx1, hx2⟩, fun ⟨_, h2⟩ ↦ hxp.not_ge h2⟩

private lemma exists_disjoint_Ioo_sdiff_biUnion_Icc (α β : ℝ) (S : Finset (ℝ × ℝ))
    (hS : ∀ p ∈ S, p.1 ≤ p.2) :
    ∃ G : Finset (ℝ × ℝ), G.card ≤ S.card + 1 ∧ (∀ q ∈ G, q.1 < q.2) ∧
      (G : Set (ℝ × ℝ)).PairwiseDisjoint (fun q ↦ Set.Ioo q.1 q.2) ∧
      Set.Ioo α β \ (⋃ p ∈ S, Set.Icc p.1 p.2) = ⋃ q ∈ G, Set.Ioo q.1 q.2 := by
  classical
  induction S using Finset.induction with
  | empty =>
    by_cases hαβ : α < β
    · refine ⟨{(α, β)}, by simp, by simp [hαβ], by simp, by simp⟩
    · refine ⟨∅, by simp, by simp, by simp, ?_⟩
      simp [Set.Ioo_eq_empty hαβ]
  | insert p₀ S hp₀ ih =>
    obtain ⟨G, hG_card, _, hG_disj, hG_eq⟩ := ih fun p hp ↦ hS p (Finset.mem_insert_of_mem hp)
    have hp₀_le : p₀.1 ≤ p₀.2 := hS p₀ (Finset.mem_insert_self p₀ S)
    let L : Finset (ℝ × ℝ) := (G.image fun q ↦ (q.1, min q.2 p₀.1)).filter fun r ↦ r.1 < r.2
    let R : Finset (ℝ × ℝ) := (G.image fun q ↦ (max q.1 p₀.2, q.2)).filter fun r ↦ r.1 < r.2
    let G' : Finset (ℝ × ℝ) := L ∪ R
    -- Step 1: Identify the complement of `p₀` inside `⋃ q ∈ G, (q.1, q.2)` with `⋃ q ∈ G', Ioo`.
    have hG'_eq : Set.Ioo α β \ (⋃ p ∈ insert p₀ S, Set.Icc p.1 p.2) =
        ⋃ q ∈ G', Set.Ioo q.1 q.2 := by
      rw [Finset.set_biUnion_insert]
      rw [show Set.Ioo α β \ (Set.Icc p₀.1 p₀.2 ∪ ⋃ p ∈ S, Set.Icc p.1 p.2) =
          (Set.Ioo α β \ ⋃ p ∈ S, Set.Icc p.1 p.2) \ Set.Icc p₀.1 p₀.2 by
        ext x; simp only [Set.mem_sdiff, mem_union]; tauto]
      rw [hG_eq]
      rw [show (⋃ q ∈ G, Set.Ioo q.1 q.2) \ Set.Icc p₀.1 p₀.2 =
          ⋃ q ∈ G, (Set.Ioo q.1 q.2 \ Set.Icc p₀.1 p₀.2) by
        ext x; simp only [Set.mem_sdiff, mem_iUnion, exists_prop]; tauto]
      ext x
      simp only [mem_iUnion, exists_prop, sdiff_Icc_eq_union_Ioo, mem_union, G', Finset.mem_union,
        L, R, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨q, hqG, hxL | hxR⟩
        · exact ⟨(q.1, min q.2 p₀.1), Or.inl ⟨⟨q, hqG, rfl⟩, hxL.1.trans hxL.2⟩, hxL⟩
        · exact ⟨(max q.1 p₀.2, q.2), Or.inr ⟨⟨q, hqG, rfl⟩, hxR.1.trans hxR.2⟩, hxR⟩
      · rintro ⟨r, (⟨⟨q, hqG, rfl⟩, _⟩ | ⟨⟨q, hqG, rfl⟩, _⟩), hxr⟩
        · exact ⟨q, hqG, Or.inl hxr⟩
        · exact ⟨q, hqG, Or.inr hxr⟩
    have hG'_lt : ∀ q ∈ G', q.1 < q.2 := fun q hq ↦ by
      rcases Finset.mem_union.mp hq with hL | hR
      · exact (Finset.mem_filter.mp hL).2
      · exact (Finset.mem_filter.mp hR).2
    -- Step 2: Verify pairwise disjointness of the open gap intervals in `G'`.
    have hG'_disj : (G' : Set (ℝ × ℝ)).PairwiseDisjoint (fun q ↦ Set.Ioo q.1 q.2) := by
      intro r₁ hr₁ r₂ hr₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro x hx₁ hx₂
      have hsrc : ∀ r ∈ G', x ∈ Set.Ioo r.1 r.2 → ∃ q ∈ G, x ∈ Set.Ioo q.1 q.2 ∧
          ((r = (q.1, min q.2 p₀.1) ∧ x < p₀.1) ∨
            (r = (max q.1 p₀.2, q.2) ∧ p₀.2 < x)) := by
        intro r hr hxr
        rcases Finset.mem_union.mp hr with hL | hR
        · rcases Finset.mem_image.mp (Finset.mem_filter.mp hL).1 with ⟨q, hqG, rfl⟩
          exact ⟨q, hqG, ⟨hxr.1, (lt_min_iff.mp hxr.2).1⟩,
            Or.inl ⟨rfl, (lt_min_iff.mp hxr.2).2⟩⟩
        · rcases Finset.mem_image.mp (Finset.mem_filter.mp hR).1 with ⟨q, hqG, rfl⟩
          exact ⟨q, hqG, ⟨(max_lt_iff.mp hxr.1).1, hxr.2⟩,
            Or.inr ⟨rfl, (max_lt_iff.mp hxr.1).2⟩⟩
      obtain ⟨q₁, hq₁G, hxq₁, hc₁⟩ := hsrc r₁ hr₁ hx₁
      obtain ⟨q₂, hq₂G, hxq₂, hc₂⟩ := hsrc r₂ hr₂ hx₂
      have hq_eq : q₁ = q₂ := by
        by_contra hq_ne
        exact Set.disjoint_left.mp (hG_disj hq₁G hq₂G hq_ne) hxq₁ hxq₂
      subst hq_eq
      rcases hc₁ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases hc₂ with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hne rfl
      · linarith
      · linarith
      · exact hne rfl
    -- Step 3: At most one interval `q ∈ G` splits into both left and right pieces.
    have hG'_card : G'.card ≤ G.card + 1 := by
      let B : Finset (ℝ × ℝ) := G.filter fun q ↦ q.1 < p₀.1 ∧ p₀.2 < q.2
      have hB_le1 : B.card ≤ 1 := Finset.card_le_one.mpr fun q₁ hq₁ q₂ hq₂ ↦ by
        by_contra hne
        obtain ⟨hq₁G, h1a, h1b⟩ := Finset.mem_filter.mp hq₁
        obtain ⟨hq₂G, h2a, h2b⟩ := Finset.mem_filter.mp hq₂
        exact Set.disjoint_left.mp (hG_disj hq₁G hq₂G hne)
          (show p₀.1 ∈ Set.Ioo q₁.1 q₁.2 from ⟨h1a, hp₀_le.trans_lt h1b⟩)
          (show p₀.1 ∈ Set.Ioo q₂.1 q₂.2 from ⟨h2a, hp₀_le.trans_lt h2b⟩)
      let f₁ : ℝ × ℝ → ℝ × ℝ := fun q ↦
        if q.1 < min q.2 p₀.1 then (q.1, min q.2 p₀.1) else (max q.1 p₀.2, q.2)
      let f₂ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (max q.1 p₀.2, q.2)
      have hsub : G' ⊆ G.image f₁ ∪ B.image f₂ := fun r hr ↦ by
        rw [Finset.mem_union]
        rcases Finset.mem_union.mp hr with hL | hR
        · obtain ⟨⟨q, hqG, rfl⟩, hlt⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hL).1,
            (Finset.mem_filter.mp hL).2
          refine Or.inl (Finset.mem_image.mpr ⟨q, hqG, ?_⟩)
          dsimp [f₁]; simp only [hlt, ite_true]
        · obtain ⟨⟨q, hqG, rfl⟩, hlt⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hR).1,
            (Finset.mem_filter.mp hR).2
          by_cases hboth : q.1 < min q.2 p₀.1
          · refine Or.inr (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hqG,
              (lt_min_iff.mp hboth).2, (max_lt_iff.mp hlt).2⟩, rfl⟩)
          · refine Or.inl (Finset.mem_image.mpr ⟨q, hqG, ?_⟩)
            dsimp [f₁]; simp only [hboth, ite_false]
      calc G'.card ≤ (G.image f₁ ∪ B.image f₂).card := Finset.card_le_card hsub
        _ ≤ (G.image f₁).card + (B.image f₂).card := Finset.card_union_le _ _
        _ ≤ G.card + B.card := add_le_add Finset.card_image_le Finset.card_image_le
        _ ≤ G.card + 1 := Nat.add_le_add_left hB_le1 G.card
    exact ⟨G', hG'_card.trans (by rw [Finset.card_insert_of_notMem hp₀]; omega),
      hG'_lt, hG'_disj, hG'_eq⟩

private lemma abs_sub_le_step_mul_M {a b M step : ℝ} (hM : 0 ≤ M)
    {f : ℝ → ℝ} (hf_diffAt : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x)
    (hf_deriv_bd : ∀ x ∈ Set.Icc a b, |deriv f x| ≤ M)
    {ak bk x₀ x : ℝ} (ha_ak : a ≤ ak) (hbk_b : bk ≤ b) (hlen : bk - ak ≤ step)
    (hx₀ : x₀ ∈ Set.Icc ak bk) (hx : x ∈ Set.Icc ak bk) :
    |f x - f x₀| ≤ M * step := by
  have hsub_ab : Set.Icc ak bk ⊆ Set.Icc a b :=
    fun y hy ↦ ⟨ha_ak.trans hy.1, hy.2.trans hbk_b⟩
  have hmvt : |f x - f x₀| ≤ M * |x - x₀| := by
    simpa [Real.norm_eq_abs] using (convex_Icc ak bk).norm_image_sub_le_of_norm_deriv_le
      (fun y hy ↦ hf_diffAt y (hsub_ab hy))
      (fun y hy ↦ by simpa [Real.norm_eq_abs] using hf_deriv_bd y (hsub_ab hy)) hx₀ hx
  have hdist : |x - x₀| ≤ step :=
    (abs_sub_le_iff.mpr ⟨by linarith [hx.2, hx₀.1], by linarith [hx₀.2, hx.1]⟩).trans hlen
  exact hmvt.trans (mul_le_mul_of_nonneg_left hdist hM)

private lemma pyartli_gap_cover {a b ak bk ε η r_exp : ℝ}
    {f : ℝ → ℝ} (hf_diffAt : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x)
    (ha_ak : a ≤ ak) (hbk_b : bk ≤ b) (hη0 : 0 < η)
    (hη_sq : η * η = ε) (hη_le : η ≤ r_exp)
    {Sd G : Finset (ℝ × ℝ)}
    (hSd_cov : {x ∈ Set.Icc ak bk | |deriv f x| < η} ⊆ ⋃ q ∈ Sd, Set.Icc q.1 q.2)
    (hG_eq : Set.Ioo ak bk \ (⋃ p ∈ Sd, Set.Icc p.1 p.2) = ⋃ q ∈ G, Set.Ioo q.1 q.2)
    {q : ℝ × ℝ} (hqG : q ∈ G) {x : ℝ} (hxq : x ∈ Set.Ioo q.1 q.2) (hfx : |f x| < ε) :
    let u := sInf {y ∈ Set.Ioo q.1 q.2 | |f y| < ε}
    x ∈ Set.Icc u (u + 2 * r_exp) := by
  intro u
  have hne_q : ({y ∈ Set.Ioo q.1 q.2 | |f y| < ε}).Nonempty := ⟨x, hxq, hfx⟩
  have hbdd_q : BddBelow {y ∈ Set.Ioo q.1 q.2 | |f y| < ε} := ⟨q.1, fun y hy ↦ hy.1.1.le⟩
  refine ⟨csInf_le hbdd_q ⟨hxq, hfx⟩, ?_⟩
  have hsub_le : x - 2 * η ≤ u := le_csInf hne_q fun y ⟨hyq, hfy⟩ ↦ by
    rcases lt_trichotomy y x with hyx | rfl | hxy
    · have hIcc_G : Set.Icc y x ⊆ Set.Ioo q.1 q.2 :=
        fun z hz ↦ ⟨hyq.1.trans_le hz.1, hz.2.trans_lt hxq.2⟩
      have hdiff_sub : Set.Ioo q.1 q.2 ⊆ Set.Ioo ak bk \ ⋃ p ∈ Sd, Set.Icc p.1 p.2 :=
        fun z hz ↦ hG_eq.symm ▸ mem_biUnion hqG hz
      have hIcc_ak : Set.Icc y x ⊆ Set.Icc ak bk :=
        fun z hz ↦ Ioo_subset_Icc_self (hdiff_sub (hIcc_G hz)).1
      have hderiv_ge : ∀ z ∈ Set.Ioo y x, η ≤ |deriv f z| := fun z hz ↦ by
        by_contra! hlt_η
        exact (hdiff_sub (hIcc_G ⟨hz.1.le, hz.2.le⟩)).2
          (hSd_cov ⟨hIcc_ak ⟨hz.1.le, hz.2.le⟩, hlt_η⟩)
      have hIcc_ab : Set.Icc y x ⊆ Set.Icc a b :=
        fun z hz ↦ ⟨ha_ak.trans (hIcc_ak hz).1, (hIcc_ak hz).2.trans hbk_b⟩
      obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope f hyx
        (fun z hz ↦ (hf_diffAt z (hIcc_ab hz)).continuousAt.continuousWithinAt)
        (fun z hz ↦ (hf_diffAt z (hIcc_ab ⟨hz.1.le, hz.2.le⟩)).differentiableWithinAt)
      have hmul_le : η * (x - y) ≤ |f x - f y| := by
        have h1 : deriv f ξ * (x - y) = f x - f y := by
          rw [hξ_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr hyx.ne')]
        rw [← h1, abs_mul, abs_of_nonneg (sub_nonneg.mpr hyx.le)]
        exact mul_le_mul_of_nonneg_right (hderiv_ge ξ hξ) (sub_nonneg.mpr hyx.le)
      have hfx_fy : |f x - f y| < 2 * ε := by
        calc |f x - f y| ≤ |f x| + |f y| := abs_sub _ _
          _ < ε + ε := add_lt_add hfx hfy
          _ = 2 * ε := by ring
      have h2ε : 2 * ε = η * (2 * η) := by linarith [hη_sq]
      have hxy_lt : x - y < 2 * η :=
        (mul_lt_mul_iff_right₀ hη0).mp (h2ε ▸ hmul_le.trans_lt hfx_fy)
      linarith
    · linarith
    · linarith
  linarith

private lemma pyartli_small_step {m Km : ℕ} {Cm εm c M a b a' b' ε : ℝ}
    (hc : 0 < c) (hM : 1 ≤ M) (ha' : a' < a) (hb' : b < b')
    (hIH : ∀ {ak bk ak' bk' : ℝ}, ak ≤ bk → bk - ak ≤ c / (2 * M) → ak' < ak → bk < bk' →
      ∀ {g : ℝ → ℝ}, ContDiffOn ℝ (m + 1 : ℕ) g (Set.Ioo ak' bk') →
      (∀ p ≤ m + 1, ∀ x ∈ Set.Icc ak bk, |iteratedDeriv p g x| ≤ M) →
      (∀ x ∈ Set.Icc ak bk, ∃ p ≤ m, c < |iteratedDeriv p g x|) →
      ∀ {η : ℝ}, 0 < η → η < εm →
      ∃ Sd : Finset (ℝ × ℝ), Sd.card ≤ Km ∧
        (∀ q ∈ Sd, 0 ≤ q.2 - q.1 ∧ q.2 - q.1 ≤ Cm * η ^ ((1 : ℝ) / (2 ^ m : ℝ))) ∧
        {x ∈ Set.Icc ak bk | |g x| < η} ⊆ ⋃ q ∈ Sd, Set.Icc q.1 q.2)
    {f : ℝ → ℝ} (hf_diff : ContDiffOn ℝ (m + 2 : ℕ) f (Set.Ioo a' b'))
    (hf_diffAt : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x)
    (hf_bd : ∀ p ≤ m + 2, ∀ x ∈ Set.Icc a b, |iteratedDeriv p f x| ≤ M)
    (hf_tr : ∀ x ∈ Set.Icc a b, ∃ p ≤ m + 1, c < |iteratedDeriv p f x|)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hε_c2 : ε < c / 2)
    (hη_lt : ε ^ ((1 : ℝ) / 2) < εm)
    {ak bk : ℝ} (ha_ak : a ≤ ak) (hak_bk : ak ≤ bk) (hbk_b : bk ≤ b)
    (hlen_k : bk - ak ≤ c / (2 * M)) :
    ∃ Sk : Finset (ℝ × ℝ), Sk.card ≤ 2 * Km + 3 ∧
      (∀ q ∈ Sk, 0 ≤ q.2 - q.1 ∧
        q.2 - q.1 ≤ max Cm 2 * ε ^ ((1 : ℝ) / (2 ^ (m + 1) : ℝ))) ∧
      {x ∈ Set.Icc ak bk | |f x| < ε} ⊆ ⋃ q ∈ Sk, Set.Icc q.1 q.2 := by
  classical
  let step : ℝ := c / (2 * M)
  let C_len : ℝ := max Cm 2
  let η : ℝ := ε ^ ((1 : ℝ) / 2)
  let r_exp : ℝ := ε ^ ((1 : ℝ) / (2 ^ (m + 1) : ℝ))
  have hη0 : 0 < η := Real.rpow_pos_of_pos hε0 _
  have hr_exp_nn : 0 ≤ r_exp := Real.rpow_nonneg hε0.le _
  by_cases hex : ∃ x₀ ∈ Set.Icc ak bk, |f x₀| < ε
  · obtain ⟨x₀, hx₀, hfx₀⟩ := hex
    -- Step 1: Rule out `p = 0` on `[ak, bk]` so `deriv f` inherits transversality of order `m`.
    have hg_tr : ∀ x ∈ Set.Icc ak bk, ∃ q ≤ m, c < |iteratedDeriv q (deriv f) x| := by
      intro x hx
      have hdiff_le : |f x - f x₀| ≤ c / 2 := by
        have hstep_le := abs_sub_le_step_mul_M (M := M) (by positivity) hf_diffAt
          (fun y hy ↦ by rw [← iteratedDeriv_one]; exact hf_bd 1 (by omega) y hy)
          ha_ak hbk_b hlen_k hx₀ hx
        have hMstep : M * step = c / 2 := by
          dsimp [step]; field_simp [(by positivity : M ≠ 0)]
        linarith [hstep_le, hMstep]
      have hfx_le : |f x| ≤ c := by
        have htri : |f x| ≤ |f x - f x₀| + |f x₀| := by
          simpa [sub_add_cancel] using abs_add_le (f x - f x₀) (f x₀)
        linarith [hdiff_le, hfx₀, hε_c2]
      obtain ⟨p, hp_le, hp_gt⟩ := hf_tr x ⟨ha_ak.trans hx.1, hx.2.trans hbk_b⟩
      cases p with
      | zero => simp only [iteratedDeriv_zero] at hp_gt; linarith
      | succ q => exact ⟨q, Nat.le_of_succ_le_succ hp_le, by rwa [← iteratedDeriv_succ']⟩
    -- Step 2: Apply the induction hypothesis to `deriv f` at threshold `η = ε ^ (1 / 2)`.
    have hf'_diff : ContDiffOn ℝ (m + 1 : ℕ) (deriv f) (Set.Ioo a' b') :=
      hf_diff.deriv_of_isOpen isOpen_Ioo (by norm_cast)
    obtain ⟨Sd, hSd_card, hSd_len, hSd_cov⟩ := hIH hak_bk hlen_k (ha'.trans_le ha_ak)
      (hbk_b.trans_lt hb') hf'_diff
      (fun q hq x hx ↦ by
        rw [← iteratedDeriv_succ']
        exact hf_bd (q + 1) (by omega) x ⟨ha_ak.trans hx.1, hx.2.trans hbk_b⟩)
      hg_tr hη0 hη_lt
    -- Step 3: Cover the open gaps where `|deriv f| ≥ η`, plus the endpoints `ak, bk`.
    obtain ⟨G, hG_card, _, _, hG_eq⟩ := exists_disjoint_Ioo_sdiff_biUnion_Icc ak bk Sd
      fun q hq ↦ sub_nonneg.mp (hSd_len q hq).1
    have hη_le_exp : η ≤ r_exp := by
      refine Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le ?_
      have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_pos m)
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hpow)
    have hη_sq : η * η = ε := by dsimp [η]; rw [← Real.rpow_add hε0]; norm_num
    let Gcov : Finset (ℝ × ℝ) := (G.filter fun q ↦
      ({x ∈ Set.Ioo q.1 q.2 | |f x| < ε}).Nonempty).image fun q ↦
        let u := sInf {x ∈ Set.Ioo q.1 q.2 | |f x| < ε}
        (u, u + 2 * r_exp)
    let Epts : Finset (ℝ × ℝ) := {(ak, ak), (bk, bk)}
    refine ⟨Sd ∪ Gcov ∪ Epts, ?_, ?_, ?_⟩
    · calc (Sd ∪ Gcov ∪ Epts).card
          ≤ (Sd ∪ Gcov).card + Epts.card := Finset.card_union_le _ _
        _ ≤ (Sd.card + Gcov.card) + Epts.card := add_le_add_left (Finset.card_union_le _ _) _
        _ ≤ Sd.card + G.card + 2 := by
            have hGc : Gcov.card ≤ G.card :=
              Finset.card_image_le.trans (Finset.card_filter_le _ _)
            have hEc : Epts.card ≤ 2 := Finset.card_insert_le _ _
            omega
        _ ≤ 2 * Km + 3 := by omega
    · intro q hq
      rcases Finset.mem_union.mp hq with hqSG | hqE
      · rcases Finset.mem_union.mp hqSG with hqSd | hqG
        · obtain ⟨h0, hle⟩ := hSd_len q hqSd
          refine ⟨h0, hle.trans ?_⟩
          have hexp_eq : η ^ ((1 : ℝ) / (2 ^ m : ℝ)) = r_exp := by
            dsimp [η, r_exp]; rw [← Real.rpow_mul hε0.le]; congr 1
            rw [pow_succ']; ring
          rw [hexp_eq]; exact mul_le_mul_of_nonneg_right (le_max_left Cm 2) hr_exp_nn
        · rcases Finset.mem_image.mp hqG with ⟨_, _, rfl⟩
          exact ⟨by dsimp; linarith, by
            dsimp
            have hr_le : 2 * r_exp ≤ C_len * r_exp := by
              nlinarith [le_max_right Cm 2, hr_exp_nn]
            linarith⟩
      · simp only [Epts, Finset.mem_insert, Finset.mem_singleton] at hqE
        rcases hqE with rfl | rfl <;> exact ⟨by simp, by
          simp only [sub_self]; exact mul_nonneg (by positivity) hr_exp_nn⟩
    · rintro x ⟨⟨hakx, hxbk⟩, hfx⟩
      rcases eq_or_lt_of_le hakx with rfl | hakx_lt
      · exact mem_iUnion₂_of_mem (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
          ⟨le_rfl, le_rfl⟩
      rcases eq_or_lt_of_le hxbk with rfl | hxbk_lt
      · exact mem_iUnion₂_of_mem (Finset.mem_union_right _
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) ⟨le_rfl, le_rfl⟩
      by_cases hxSd : x ∈ ⋃ q ∈ Sd, Set.Icc q.1 q.2
      · rcases mem_iUnion₂.mp hxSd with ⟨q, hqSd, hxq⟩
        exact mem_biUnion (Finset.mem_union_left _ (Finset.mem_union_left _ hqSd)) hxq
      · have hxG : x ∈ ⋃ q ∈ G, Set.Ioo q.1 q.2 := hG_eq ▸ ⟨⟨hakx_lt, hxbk_lt⟩, hxSd⟩
        rcases mem_iUnion₂.mp hxG with ⟨q, hqG, hxq⟩
        have hne_q : ({y ∈ Set.Ioo q.1 q.2 | |f y| < ε}).Nonempty := ⟨x, hxq, hfx⟩
        set u := sInf {y ∈ Set.Ioo q.1 q.2 | |f y| < ε}
        have hmem_Gcov : (u, u + 2 * r_exp) ∈ Gcov := Finset.mem_image.mpr
          ⟨q, Finset.mem_filter.mpr ⟨hqG, hne_q⟩, rfl⟩
        exact mem_biUnion (Finset.mem_union_left _ (Finset.mem_union_right _ hmem_Gcov))
          (pyartli_gap_cover hf_diffAt ha_ak hbk_b hη0 hη_sq hη_le_exp hSd_cov hG_eq hqG hxq hfx)
  · push Not at hex
    exact ⟨∅, Nat.zero_le _, by simp, fun x ⟨hx, hfx⟩ ↦ absurd hfx (not_lt.mpr (hex x hx))⟩

private lemma pyartli_ind (n : ℕ) : ∀ {L c M : ℝ}, 0 ≤ L → 0 < c → 1 ≤ M →
    ∃ (K : ℕ) (C_len ε₀ : ℝ), 0 < C_len ∧ 0 < ε₀ ∧
      ∀ {a b a' b' : ℝ}, a ≤ b → b - a ≤ L → a' < a → b < b' →
      ∀ {f : ℝ → ℝ}, ContDiffOn ℝ (n + 1 : ℕ) f (Set.Ioo a' b') →
      (∀ p ≤ n + 1, ∀ x ∈ Set.Icc a b, |iteratedDeriv p f x| ≤ M) →
      (∀ x ∈ Set.Icc a b, ∃ p ≤ n, c < |iteratedDeriv p f x|) →
      ∀ {ε : ℝ}, 0 < ε → ε < ε₀ →
      ∃ S : Finset (ℝ × ℝ), S.card ≤ K ∧
        (∀ q ∈ S, 0 ≤ q.2 - q.1 ∧ q.2 - q.1 ≤ C_len * ε ^ ((1 : ℝ) / (2 ^ n : ℝ))) ∧
        {x ∈ Set.Icc a b | |f x| < ε} ⊆ ⋃ q ∈ S, Set.Icc q.1 q.2 := by
  classical
  induction n with
  | zero =>
    intro L c M _ hc _
    refine ⟨0, 1, c, zero_lt_one, hc,
      fun {a b a' b'} _ _ _ _ {f} _ _ htr {ε} _ hεc ↦ ⟨∅, le_rfl, by simp, fun x ⟨hx, hfx⟩ ↦ ?_⟩⟩
    obtain ⟨p, hp0, hcp⟩ := htr x hx
    obtain rfl : p = 0 := Nat.eq_zero_of_le_zero hp0
    simp only [iteratedDeriv_zero] at hcp; linarith
  | succ m ih =>
    intro L c M hL hc hM
    let step : ℝ := c / (2 * M)
    have hstep_pos : 0 < step := by positivity
    obtain ⟨Km, Cm, εm, hCm_pos, hεm_pos, hIH⟩ := ih hstep_pos.le hc hM
    let Ngrid : ℕ := Nat.floor (L / step) + 1
    let K : ℕ := Ngrid * (2 * Km + 3)
    let C_len : ℝ := max Cm 2
    let ε₀ : ℝ := min 1 (min (c / 2) (εm ^ 2))
    refine ⟨K, C_len, ε₀, lt_of_lt_of_le (by norm_num) (le_max_right Cm 2),
      lt_min zero_lt_one (lt_min (half_pos hc) (sq_pos_of_pos hεm_pos)),
      fun {a b a' b'} hab hba ha' hb' {f} hf_diff hf_bd hf_tr {ε} hε0 hε_lt ↦ ?_⟩
    -- Step 1: Translate threshold `ε < ε₀` to `η = ε ^ (1 / 2) < εm` and verify differentiability.
    have hε1 : ε < 1 := hε_lt.trans_le (min_le_left _ _)
    have hε_c2 : ε < c / 2 := (hε_lt.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
    have hε_sq : ε < εm ^ 2 := (hε_lt.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
    have hη_lt : ε ^ ((1 : ℝ) / 2) < εm := by
      calc ε ^ ((1 : ℝ) / 2) < (εm ^ 2) ^ ((1 : ℝ) / 2) :=
            Real.rpow_lt_rpow hε0.le hε_sq (by norm_num)
        _ = εm := by rw [← Real.rpow_natCast, ← Real.rpow_mul hεm_pos.le]; norm_num
    have hf_diffAt : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x := fun x hx ↦ by
      have hxIoo : x ∈ Set.Ioo a' b' := ⟨ha'.trans_le hx.1, hx.2.trans_lt hb'⟩
      have hd := (hf_diff.differentiableOn_iteratedDerivWithin (m := 0) (by norm_cast; omega)
        isOpen_Ioo.uniqueDiffOn) x hxIoo
      rw [iteratedDerivWithin_zero] at hd
      exact hd.differentiableAt (Ioo_mem_nhds hxIoo.1 hxIoo.2)
    -- Step 2: Partition `[a, b]` into `Ngrid` cells of width `≤ step` and cover each cell.
    let ak_fn : ℕ → ℝ := fun k ↦ a + (k : ℝ) * step
    let bk_fn : ℕ → ℝ := fun k ↦ min b (a + ((k : ℝ) + 1) * step)
    have hstep_sub : ∀ k : ℕ, bk_fn k - ak_fn k ≤ step := fun k ↦ by
      dsimp [ak_fn, bk_fn]; linarith [min_le_right b (a + ((k : ℝ) + 1) * step)]
    have hsub_one : ∀ k : ℕ, a ≤ ak_fn k → ak_fn k ≤ bk_fn k →
        ∃ Sk : Finset (ℝ × ℝ), Sk.card ≤ 2 * Km + 3 ∧
          (∀ q ∈ Sk, 0 ≤ q.2 - q.1 ∧ q.2 - q.1 ≤ C_len * ε ^ ((1 : ℝ) / (2 ^ (m + 1) : ℝ))) ∧
          {x ∈ Set.Icc (ak_fn k) (bk_fn k) | |f x| < ε} ⊆ ⋃ q ∈ Sk, Set.Icc q.1 q.2 :=
      fun k ha_ak hak_bk ↦ pyartli_small_step hc hM ha' hb' hIH hf_diff hf_diffAt hf_bd hf_tr
        hε0 hε1 hε_c2 hη_lt ha_ak hak_bk (min_le_left _ _) (hstep_sub k)
    let S_fn : ℕ → Finset (ℝ × ℝ) := fun k ↦
      if h : a ≤ ak_fn k ∧ ak_fn k ≤ bk_fn k then (hsub_one k h.1 h.2).choose else ∅
    let S : Finset (ℝ × ℝ) := (Finset.range Ngrid).biUnion S_fn
    refine ⟨S, ?_, ?_, ?_⟩
    · calc S.card ≤ ∑ k ∈ Finset.range Ngrid, (S_fn k).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ Finset.range Ngrid, (2 * Km + 3) := Finset.sum_le_sum fun k _ ↦ by
            dsimp [S_fn]; split_ifs with h
            · exact (hsub_one k h.1 h.2).choose_spec.1
            · exact Nat.zero_le _
        _ = K := by simp [K, Finset.sum_const, Finset.card_range, smul_eq_mul]
    · intro q hq
      rcases Finset.mem_biUnion.mp hq with ⟨k, _, hqk⟩
      dsimp [S_fn] at hqk; split_ifs at hqk with h
      · exact (hsub_one k h.1 h.2).choose_spec.2.1 q hqk
      · simp at hqk
    · rintro x ⟨⟨hax, hxb⟩, hfx⟩
      let k : ℕ := Nat.floor ((x - a) / step)
      have hdiv_nn : 0 ≤ (x - a) / step := div_nonneg (sub_nonneg.mpr hax) hstep_pos.le
      have hk_lt : k < Ngrid := by
        have h1 : (x - a) / step ≤ L / step :=
          div_le_div_of_nonneg_right (by linarith) hstep_pos.le
        have h2 : (k : ℝ) < (Nat.floor (L / step) : ℝ) + 1 :=
          ((Nat.floor_le hdiv_nn).trans h1).trans_lt (Nat.lt_floor_add_one _)
        exact Nat.cast_lt.mp (h2.trans_eq (by simp [Ngrid]))
      have hak_le : ak_fn k ≤ x := by
        have h2 := (le_div_iff₀ hstep_pos).mp (Nat.floor_le hdiv_nn)
        dsimp [ak_fn]; linarith
      have hx_le_bk : x ≤ bk_fn k := by
        have h2 := (div_lt_iff₀ hstep_pos).mp (Nat.lt_floor_add_one ((x - a) / step))
        exact le_min hxb (by linarith)
      have ha_ak : a ≤ ak_fn k := by
        linarith [mul_nonneg (Nat.cast_nonneg k) hstep_pos.le]
      have hmem_Sk : x ∈ ⋃ q ∈ S_fn k, Set.Icc q.1 q.2 := by
        have hcond : a ≤ ak_fn k ∧ ak_fn k ≤ bk_fn k := ⟨ha_ak, hak_le.trans hx_le_bk⟩
        have hS_eq : S_fn k = (hsub_one k hcond.1 hcond.2).choose := by simp [S_fn, hcond]
        rw [hS_eq]
        exact (hsub_one k hcond.1 hcond.2).choose_spec.2.2 ⟨⟨hak_le, hx_le_bk⟩, hfx⟩
      rcases mem_iUnion₂.mp hmem_Sk with ⟨q, hqSk, hxq⟩
      exact mem_biUnion (Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt, hqSk⟩) hxq

/-- **Pyartli / Hochman Derivative Transversality Sublevel Covering Lemma**: if $a \le b$,
$a' < a$, $b < b'$, $c > 0$, and $M \ge 1$, there exist constants $K \in \mathbb{N}$,
$C_{\mathrm{len}} > 0$, and $\varepsilon_0 > 0$ depending only on $(a, b, n, c, M)$ such that for
every $f \in C^{n+1}((a', b'))$ satisfying $|f^{(p)}(x)| \le M$ ($p \le n + 1$) and
$\max_{p \le n} |f^{(p)}(x)| > c$ on $[a, b]$, and every $0 < \varepsilon < \varepsilon_0$, the
sublevel set $\{x \in [a, b] : |f(x)| < \varepsilon\}$ is covered by at most $K$ closed intervals
of length at most $C_{\mathrm{len}}\, \varepsilon^{1 / 2^n}$. -/
theorem exists_sublevel_cover_of_iteratedDeriv_gt {a b a' b' c M : ℝ} {n : ℕ}
    (hab : a ≤ b) (ha' : a' < a) (hb' : b < b') (hc : 0 < c) (hM : 1 ≤ M) :
    ∃ (K : ℕ) (C_len ε₀ : ℝ), 0 < C_len ∧ 0 < ε₀ ∧
      ∀ {f : ℝ → ℝ}, ContDiffOn ℝ (n + 1 : ℕ) f (Set.Ioo a' b') →
      (∀ p ≤ n + 1, ∀ x ∈ Set.Icc a b, |iteratedDeriv p f x| ≤ M) →
      (∀ x ∈ Set.Icc a b, ∃ p ≤ n, c < |iteratedDeriv p f x|) →
      ∀ {ε : ℝ}, 0 < ε → ε < ε₀ →
      ∃ S : Finset (ℝ × ℝ), S.card ≤ K ∧
        (∀ q ∈ S, 0 ≤ q.2 - q.1 ∧ q.2 - q.1 ≤ C_len * ε ^ ((1 : ℝ) / (2 ^ n : ℝ))) ∧
        {x ∈ Set.Icc a b | |f x| < ε} ⊆ ⋃ q ∈ S, Set.Icc q.1 q.2 := by
  obtain ⟨K, C_len, ε₀, hC, hε, hP⟩ := pyartli_ind n (sub_nonneg.mpr hab) hc hM
  exact ⟨K, C_len, ε₀, hC, hε, fun {f} hf hbd htr {ε} hε0 hεlt ↦
    hP hab le_rfl ha' hb' hf hbd htr hε0 hεlt⟩

private lemma dimH_exceptional_le {a b a' b' c M B : ℝ} {n K : ℕ} {C_len ε₀ : ℝ}
    (hC : 0 < C_len) (hε₀ : 0 < ε₀) (hB : 1 ≤ B)
    {α : ℕ → Type*} [∀ l, Fintype (α l)]
    (hcard : ∀ l : ℕ, (Fintype.card (α l) : ℝ) ≤ B ^ l)
    {F : ∀ l : ℕ, α l → ℝ → ℝ}
    (hdiff : ∀ l i, ContDiffOn ℝ (n + 1 : ℕ) (F l i) (Set.Ioo a' b'))
    (hbd : ∀ l i, ∀ p ≤ n + 1, ∀ x ∈ Set.Icc a b, |iteratedDeriv p (F l i) x| ≤ M)
    (htr : ∀ l i, ∀ x ∈ Set.Icc a b, ∃ p ≤ n, c < |iteratedDeriv p (F l i) x|)
    (hcov : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ (n + 1 : ℕ) f (Set.Ioo a' b') →
      (∀ p ≤ n + 1, ∀ x ∈ Set.Icc a b, |iteratedDeriv p f x| ≤ M) →
      (∀ x ∈ Set.Icc a b, ∃ p ≤ n, c < |iteratedDeriv p f x|) →
      ∀ {ε : ℝ}, 0 < ε → ε < ε₀ →
      ∃ S : Finset (ℝ × ℝ), S.card ≤ K ∧
        (∀ q ∈ S, 0 ≤ q.2 - q.1 ∧ q.2 - q.1 ≤ C_len * ε ^ ((1 : ℝ) / (2 ^ n : ℝ))) ∧
        {x ∈ Set.Icc a b | |f x| < ε} ⊆ ⋃ q ∈ S, Set.Icc q.1 q.2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {s : ℝ≥0}
    (hcontr : B * δ ^ ((s : ℝ) / (2 ^ n : ℝ)) < 1) :
    dimH {x ∈ Set.Icc a b | ¬ ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ l ≥ N, ∀ i : α l, δ ^ l < |F l i x|} ≤
      s := by
  classical
  let E : Set ℝ :=
    {x ∈ Set.Icc a b | ¬ ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ l ≥ N, ∀ i : α l, δ ^ l < |F l i x|}
  let E_δ : Set ℝ := ⋂ N : ℕ, ⋃ l ≥ N, ⋃ i : α l, {x ∈ Set.Icc a b | |F l i x| ≤ δ ^ l}
  have hE_sub : E ⊆ E_δ := fun x ⟨hxab, hx⟩ ↦ by
    rw [mem_iInter]; intro N
    have hnot : ¬ ∀ l ≥ N, ∀ i : α l, δ ^ l < |F l i x| := fun h ↦ hx ⟨δ, hδ0, N, h⟩
    push Not at hnot; obtain ⟨l, hl, i, hle⟩ := hnot
    exact mem_iUnion₂.mpr ⟨l, hl, mem_iUnion.mpr ⟨i, hxab, hle⟩⟩
  -- Step 1: Cover each sublevel set `{|F l i| ≤ δ ^ l}` for `l ≥ N₀` via `hcov`.
  let ε_of : ℕ → ℝ := fun l ↦ 2 * δ ^ l
  have htend_ε : Tendsto ε_of atTop (𝓝 0) := by
    simpa [ε_of] using (tendsto_pow_atTop_nhds_zero_of_lt_one hδ0.le hδ1).const_mul 2
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htend_ε.eventually (gt_mem_nhds hε₀))
  let covS : ∀ l : ℕ, α l → Finset (ℝ × ℝ) := fun l i ↦
    if hl : N₀ ≤ l then
      (hcov (hdiff l i) (hbd l i) (htr l i) (by positivity) (hN₀ l hl)).choose
    else ∅
  have hcovS_card : ∀ l (hl : N₀ ≤ l) (i : α l), (covS l i).card ≤ K := fun l hl i ↦ by
    dsimp [covS]; simp only [hl, dite_true]
    exact (hcov (hdiff l i) (hbd l i) (htr l i) (by positivity) (hN₀ l hl)).choose_spec.1
  have hcovS_len : ∀ l (hl : N₀ ≤ l) (i : α l), ∀ q ∈ covS l i,
      0 ≤ q.2 - q.1 ∧ q.2 - q.1 ≤ C_len * (ε_of l) ^ ((1 : ℝ) / (2 ^ n : ℝ)) :=
    fun l hl i ↦ by
      dsimp [covS]; simp only [hl, dite_true]
      exact (hcov (hdiff l i) (hbd l i) (htr l i) (by positivity) (hN₀ l hl)).choose_spec.2.1
  have hcovS_sub : ∀ l (hl : N₀ ≤ l) (i : α l),
      {x ∈ Set.Icc a b | |F l i x| ≤ δ ^ l} ⊆ ⋃ q ∈ covS l i, Set.Icc q.1 q.2 := by
    intro l hl i x ⟨hxab, hxle⟩
    dsimp [covS]; simp only [hl, dite_true]
    refine (hcov (hdiff l i) (hbd l i) (htr l i) (by positivity) (hN₀ l hl)).choose_spec.2.2
      ⟨hxab, hxle.trans_lt ?_⟩
    dsimp [ε_of]; linarith [pow_pos hδ0 l]
  -- Step 2: Assemble tail covers of `E` at vanishing radii `r_cov N → 0`.
  let ι_cov : ℕ → Type _ := fun N ↦ Σ (k : ℕ) (i : α (N + N₀ + k)), covS (N + N₀ + k) i
  let sets_cov : ∀ N : ℕ, ι_cov N → Set ℝ := fun _ t ↦ Set.Icc t.2.2.1.1 t.2.2.1.2
  let r_cov : ℕ → ℝ≥0∞ := fun N ↦
    ENNReal.ofReal (C_len * (ε_of (N + N₀)) ^ ((1 : ℝ) / (2 ^ n : ℝ)))
  have hr_tend : Tendsto r_cov atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ ε_of (N + N₀)) atTop (𝓝 0) :=
      htend_ε.comp (tendsto_add_atTop_nat N₀)
    have h2 : Tendsto (fun N : ℕ ↦ C_len * (ε_of (N + N₀)) ^ ((1 : ℝ) / (2 ^ n : ℝ)))
        atTop (𝓝 0) := by
      have hcont : ContinuousAt (fun x : ℝ ↦ C_len * x ^ ((1 : ℝ) / (2 ^ n : ℝ))) 0 :=
        continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr (by positivity)))
      have h3 := hcont.tendsto.comp h1
      have hpow0 : (0 : ℝ) ^ ((1 : ℝ) / (2 ^ n : ℝ)) = 0 := Real.zero_rpow (by positivity)
      simpa [Function.comp_def, hpow0, mul_zero] using h3
    simpa [r_cov, Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h2
  have hμH := MeasureTheory.Measure.hausdorffMeasure_le_liminf_tsum (s : ℝ) E r_cov hr_tend
    sets_cov ?_ ?_
  -- Step 3: Bound the `s`-dimensional diameter sum by a convergent geometric series.
  · let C₀ : ℝ := (K : ℝ) * (C_len * 2 ^ ((1 : ℝ) / (2 ^ n : ℝ))) ^ (s : ℝ)
    let q_rat : ℝ := B * δ ^ ((s : ℝ) / (2 ^ n : ℝ))
    have hq_nn : 0 ≤ q_rat := mul_nonneg (by positivity) (Real.rpow_nonneg hδ0.le _)
    have hC₀_nn : 0 ≤ C₀ := mul_nonneg (Nat.cast_nonneg _)
      (Real.rpow_nonneg (mul_nonneg hC.le (Real.rpow_nonneg (by norm_num) _)) _)
    have hsum_le : ∀ N : ℕ, ∑' t : ι_cov N, ediam (sets_cov N t) ^ (s : ℝ) ≤
        ENNReal.ofReal (C₀ / (1 - q_rat)) := fun N ↦ by
      rw [tsum_sigma']
      have hterm_k : ∀ k : ℕ, ∑' i : α (N + N₀ + k), ∑' q : covS (N + N₀ + k) i,
          ediam (sets_cov N ⟨k, i, q⟩) ^ (s : ℝ) ≤
          ENNReal.ofReal (C₀ * q_rat ^ (N + N₀ + k)) := fun k ↦ by
        have hl : N₀ ≤ N + N₀ + k := by omega
        have hq_bd : ∀ i : α (N + N₀ + k), ∑' q : covS (N + N₀ + k) i,
            ediam (sets_cov N ⟨k, i, q⟩) ^ (s : ℝ) ≤
            ENNReal.ofReal ((K : ℝ) * (C_len * (ε_of (N + N₀ + k)) ^ ((1 : ℝ) / (2 ^ n : ℝ))) ^
              (s : ℝ)) := fun i ↦ by
          rw [tsum_fintype]
          have hq_le : ∀ q : covS (N + N₀ + k) i,
              ediam (sets_cov N ⟨k, i, q⟩) ^ (s : ℝ) ≤
              ENNReal.ofReal ((C_len * (ε_of (N + N₀ + k)) ^ ((1 : ℝ) / (2 ^ n : ℝ))) ^
                (s : ℝ)) := fun q ↦ by
            dsimp [sets_cov]; rw [Real.ediam_Icc]
            refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hcovS_len _ hl i q.1 q.2).2)
              s.coe_nonneg).trans_eq ?_
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) s.coe_nonneg]
          refine (Finset.sum_le_sum fun q _ ↦ hq_le q).trans ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (hcovS_card _ hl i)) (Real.rpow_nonneg (by positivity) _))
        refine (tsum_le_tsum hq_bd).trans ?_
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h_eq : (C_len * (ε_of (N + N₀ + k)) ^ ((1 : ℝ) / (2 ^ n : ℝ))) ^ (s : ℝ) =
            (C_len * 2 ^ ((1 : ℝ) / (2 ^ n : ℝ))) ^ (s : ℝ) *
              (δ ^ ((s : ℝ) / (2 ^ n : ℝ))) ^ (N + N₀ + k) := by
          dsimp [ε_of]
          rw [Real.mul_rpow (by norm_num) (pow_nonneg hδ0.le _), ← mul_assoc C_len,
            Real.mul_rpow (by positivity) (Real.rpow_nonneg (pow_nonneg hδ0.le _) _),
            ← Real.rpow_mul (pow_nonneg hδ0.le _)]
          congr 1
          rw [← Real.rpow_natCast δ, ← Real.rpow_mul hδ0.le,
            ← Real.rpow_natCast (δ ^ ((s : ℝ) / (2 ^ n : ℝ))), ← Real.rpow_mul hδ0.le]
          congr 1; ring
        calc (Fintype.card (α (N + N₀ + k)) : ℝ) *
              ((K : ℝ) * (C_len * (ε_of (N + N₀ + k)) ^ ((1 : ℝ) / (2 ^ n : ℝ))) ^ (s : ℝ))
            ≤ B ^ (N + N₀ + k) *
              ((K : ℝ) * (C_len * (ε_of (N + N₀ + k)) ^ ((1 : ℝ) / (2 ^ n : ℝ))) ^ (s : ℝ)) :=
                mul_le_mul_of_nonneg_right (hcard _) (mul_nonneg (Nat.cast_nonneg _)
                  (Real.rpow_nonneg (by positivity) _))
          _ = C₀ * q_rat ^ (N + N₀ + k) := by
                rw [h_eq]; dsimp [C₀, q_rat]; rw [mul_pow]; ring
      have hsum_k : ∑' k : ℕ, ∑' p : (i : α (N + N₀ + k)) × covS (N + N₀ + k) i,
          ediam (sets_cov N ⟨k, p.1, p.2⟩) ^ (s : ℝ) ≤
          ∑' k : ℕ, ENNReal.ofReal (C₀ * q_rat ^ (N + N₀ + k)) :=
        tsum_le_tsum fun k ↦ by rw [tsum_sigma']; exact hterm_k k
      refine hsum_k.trans ?_
      have htsum_eq : ∑' k : ℕ, ENNReal.ofReal (C₀ * q_rat ^ (N + N₀ + k)) =
          ENNReal.ofReal (∑' k : ℕ, C₀ * q_rat ^ (N + N₀ + k)) := by
        refine (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg hC₀_nn (pow_nonneg hq_nn _))
          ?_).symm
        exact ((summable_geometric_of_lt_one hq_nn hcontr).comp_injective
          (add_right_injective (N + N₀))).mul_left C₀
      rw [htsum_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsub : ∑' k : ℕ, C₀ * q_rat ^ (N + N₀ + k) =
          C₀ * q_rat ^ (N + N₀) * ∑' k : ℕ, q_rat ^ k := by
        have h1 : (fun k : ℕ ↦ C₀ * q_rat ^ (N + N₀ + k)) =
            fun k ↦ C₀ * q_rat ^ (N + N₀) * q_rat ^ k := by
          ext k; rw [pow_add]; ring
        rw [h1, tsum_mul_left]
      rw [hsub, tsum_geometric_of_lt_one hq_nn hcontr, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (by linarith))
      calc C₀ * q_rat ^ (N + N₀) ≤ C₀ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ hq_nn hcontr.le) hC₀_nn
        _ = C₀ := mul_one _
    have hlt_top : μH[(s : ℝ)] E < ⊤ := (hμH.trans ((Filter.liminf_le_liminf
      (Eventually.of_forall hsum_le)).trans_eq (Filter.liminf_const _))).trans_lt
      ENNReal.ofReal_lt_top
    exact dimH_le_of_hausdorffMeasure_ne_top (d := s) hlt_top.ne
  · refine Eventually.of_forall fun N t ↦ ?_
    rw [Real.ediam_Icc]
    have hl : N₀ ≤ N + N₀ + t.1 := by omega
    refine ENNReal.ofReal_le_ofReal ((hcovS_len _ hl t.2.1 _ t.2.2.2).2.trans ?_)
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ (by positivity)) hC.le
    dsimp [ε_of]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hδ0.le hδ1.le (by omega)) (by norm_num)
  · refine Eventually.of_forall fun N x hx ↦ ?_
    have hxE : x ∈ E_δ := hE_sub hx
    rw [mem_iInter] at hxE
    rcases mem_iUnion₂.mp (hxE (N + N₀)) with ⟨l, hl, hxi⟩
    rcases mem_iUnion.mp hxi with ⟨i, hxab_le⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
    have hcov_x := hcovS_sub (N + N₀ + k) (by omega) i hxab_le
    rcases mem_iUnion₂.mp hcov_x with ⟨q, hq, hxq⟩
    exact mem_iUnion.mpr ⟨⟨k, i, ⟨q, hq⟩⟩, hxq⟩

/-- **Zero Hausdorff dimension of the derivative-transversality exceptional set**: if a family of
functions $F_{l, i} \in C^{n+1}((a', b'))$ indexed by finite sets $\alpha_l$ with
$|\alpha_l| \le B^l$ ($1 \le B$) satisfies uniform $C^{n+1}$ bounds $|F_{l, i}^{(p)}| \le M$ and
transversality $\max_{p \le n} |F_{l, i}^{(p)}(x)| > c$ on $[a, b]$, then the exceptional set of
points $x \in [a, b]$ failing $\exists \delta > 0, \exists N, \forall l \ge N, \forall i,
|F_{l, i}(x)| > \delta^l$ has Hausdorff dimension zero. -/
theorem dimH_transversality_exceptional_eq_zero {a b a' b' c M B : ℝ} {n : ℕ}
    (hab : a ≤ b) (ha' : a' < a) (hb' : b < b') (hc : 0 < c) (hM : 1 ≤ M) (hB : 1 ≤ B)
    {α : ℕ → Type*} [∀ l, Fintype (α l)]
    (hcard : ∀ l : ℕ, (Fintype.card (α l) : ℝ) ≤ B ^ l)
    {F : ∀ l : ℕ, α l → ℝ → ℝ}
    (hdiff : ∀ l i, ContDiffOn ℝ (n + 1 : ℕ) (F l i) (Set.Ioo a' b'))
    (hbd : ∀ l i, ∀ p ≤ n + 1, ∀ x ∈ Set.Icc a b, |iteratedDeriv p (F l i) x| ≤ M)
    (htr : ∀ l i, ∀ x ∈ Set.Icc a b, ∃ p ≤ n, c < |iteratedDeriv p (F l i) x|) :
    dimH {x ∈ Set.Icc a b | ¬ ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ l ≥ N, ∀ i : α l, δ ^ l < |F l i x|} =
      0 := by
  obtain ⟨K, C_len, ε₀, hC, hε₀, hcov⟩ :=
    exists_sublevel_cover_of_iteratedDeriv_gt hab ha' hb' hc hM (n := n)
  rw [← nonpos_iff_eq_zero]
  refine ENNReal.le_of_forall_pos_le_add fun s hs _ ↦ ?_
  rw [zero_add]
  let δ : ℝ := min (1 / 2) ((2 * B) ^ (-((2 ^ n : ℝ) / (s : ℝ))))
  have hδ0 : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hBδ : B * δ ^ ((s : ℝ) / (2 ^ n : ℝ)) < 1 := by
    have hδ_le : δ ≤ (2 * B) ^ (-((2 ^ n : ℝ) / (s : ℝ))) := min_le_right _ _
    have hs_pos : (0 : ℝ) < (s : ℝ) := NNReal.coe_pos.mpr hs
    have hpow_le : δ ^ ((s : ℝ) / (2 ^ n : ℝ)) ≤
        ((2 * B) ^ (-((2 ^ n : ℝ) / (s : ℝ)))) ^ ((s : ℝ) / (2 ^ n : ℝ)) :=
      Real.rpow_le_rpow hδ0.le hδ_le (by positivity)
    rw [← Real.rpow_mul (by positivity),
      show (-((2 ^ n : ℝ) / (s : ℝ))) * ((s : ℝ) / (2 ^ n : ℝ)) = -1 by
        field_simp [hs_pos.ne', (by positivity : (2 ^ n : ℝ) ≠ 0)],
      Real.rpow_neg_one] at hpow_le
    have hmul : B * δ ^ ((s : ℝ) / (2 ^ n : ℝ)) ≤ B * (2 * B)⁻¹ :=
      mul_le_mul_of_nonneg_left hpow_le (by positivity)
    have hB_eq : B * (2 * B)⁻¹ = 1 / 2 := by field_simp [(by positivity : B ≠ 0)]
    linarith
  exact dimH_exceptional_le hC hε₀ hB hcard hdiff hbd htr hcov hδ0 hδ1 hBδ

private lemma contDiffOn_sub_const_Ioo (c : ℝ) :
    ContDiffOn ℝ (1 + 1 : ℕ) (fun x : ℝ ↦ x - c) (Set.Ioo (-1) 2) := by
  rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
  refine ⟨(differentiable_id.sub_const c).differentiableOn, fun h ↦ by simp at h, ?_⟩
  have h1 : ContDiffOn ℝ 1 (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioo (-1) 2) := contDiffOn_const
  exact h1.congr fun x hx ↦ by
    rw [derivWithin_of_isOpen isOpen_Ioo hx, deriv_sub_const, deriv_id'']

-- Non-degenerate intended-domain sanity checks on `[0, 1]` with `n = 1`.
example :
    ∃ (K : ℕ) (C_len ε₀ : ℝ), 0 < C_len ∧ 0 < ε₀ ∧
      ∀ {ε : ℝ}, 0 < ε → ε < ε₀ →
        ∃ S : Finset (ℝ × ℝ), S.card ≤ K ∧
          (∀ q ∈ S, 0 ≤ q.2 - q.1 ∧ q.2 - q.1 ≤ C_len * ε ^ ((1 : ℝ) / (2 ^ 1 : ℝ))) ∧
          {x ∈ Set.Icc (0 : ℝ) 1 | |x - 1 / 2| < ε} ⊆ ⋃ q ∈ S, Set.Icc q.1 q.2 := by
  obtain ⟨K, C_len, ε₀, hC, hε, hcov⟩ := exists_sublevel_cover_of_iteratedDeriv_gt
    (a := (0 : ℝ)) (b := 1) (a' := -1) (b' := 2) (c := 1 / 2) (M := 2) (n := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hf_diff : ContDiffOn ℝ (1 + 1 : ℕ) (fun x : ℝ ↦ x - 1 / 2) (Set.Ioo (-1) 2) :=
    contDiffOn_sub_const_Ioo (1 / 2)
  have hf_bd : ∀ p ≤ 1 + 1, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDeriv p (fun x : ℝ ↦ x - 1 / 2) x| ≤ 2 := by
    intro p hp x hx
    rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl
    · simp only [iteratedDeriv_zero]
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    · simp only [iteratedDeriv_one, deriv_sub_const, deriv_id'']
      norm_num
    · rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hconst : deriv (fun y : ℝ ↦ y - 1 / 2) = fun _ ↦ (1 : ℝ) := by
        ext y; simp
      rw [hconst, deriv_const']
      norm_num
  have hf_tr : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ∃ p ≤ 1, (1 / 2 : ℝ) < |iteratedDeriv p (fun x : ℝ ↦ x - 1 / 2) x| :=
    fun x _ ↦ ⟨1, le_rfl, by simp only [iteratedDeriv_one, deriv_sub_const, deriv_id'']; norm_num⟩
  exact ⟨K, C_len, ε₀, hC, hε, fun {ε} hε0 hεlt ↦ hcov hf_diff hf_bd hf_tr hε0 hεlt⟩

example :
    dimH {x ∈ Set.Icc (0 : ℝ) 1 | ¬ ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
      ∀ l ≥ N, ∀ i : Fin (if l = 0 then 1 else 2), δ ^ l < |x - (i : ℝ) / 2|} = 0 := by
  refine dimH_transversality_exceptional_eq_zero
    (a := (0 : ℝ)) (b := 1) (a' := -1) (b' := 2) (c := 1 / 2) (M := 2) (B := 2) (n := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (α := fun l ↦ Fin (if l = 0 then 1 else 2))
    (fun l ↦ by
      cases l with
      | zero => norm_num
      | succ k =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Fintype.card_fin]
        exact_mod_cast (by norm_num : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by norm_num)
          (Nat.succ_pos k)))
    (fun l i ↦ contDiffOn_sub_const_Ioo ((i : ℝ) / 2))
    (fun l i p hp x hx ↦ by
      rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl
      · simp only [iteratedDeriv_zero]
        have hi_nat : (i : ℕ) ≤ 1 := by
          have := i.isLt
          split_ifs at this <;> omega
        have hi : ((i : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hi_nat
        rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hi]
      · simp only [iteratedDeriv_one, deriv_sub_const, deriv_id'']; norm_num
      · rw [iteratedDeriv_succ, iteratedDeriv_one]
        have hconst : deriv (fun y : ℝ ↦ y - (i : ℝ) / 2) = fun _ ↦ (1 : ℝ) := by
          ext y; simp
        rw [hconst, deriv_const']; norm_num)
    (fun l i x _ ↦
      ⟨1, le_rfl, by simp only [iteratedDeriv_one, deriv_sub_const, deriv_id'']; norm_num⟩)

end PyartliTransversality

end Dynamics
