/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Segment
public import PaperLib.Topology.Connected.Continuum
public import TauCeti.Topology.FilledHull

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import PaperLib.Topology.JordanCurve.ArcCrossing
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.Topology.ConnectedComponents

/-!
# Planar Continua: Rectangle Crossing, Horizontal Chords, and Full Continua

This module develops foundational topological and metric results for planar continua, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Continuum form of Maehara's rectangle crossing theorem**: compact connected subsets crossing
   opposite coordinate sides of a closed rectangle intersect (`ℝ × ℝ` and `ℂ`), proved via finite
   metric `r`-chains in preconnected sets and piecewise-linear interpolation inside the rectangle.
2. **Hopf's additive horizontal-chord lemma**: if a planar continuum meets its horizontal translate
   by `u + v` (`0 < u`, `0 < v`), then it meets its translate by `u` or by `v`.
3. **Filled-hull boundary and full-continuum API**: frontier containment in `K` for closed sets in
   locally connected spaces, preservation of compactness, connectedness, and
   `TopologicalSpace.IsContinuum` under `TauCeti.filledHull` in `ℂ`, and the characterization
   `filledHull K = K ↔ IsConnected Kᶜ` for compact subsets `K ⊆ ℂ`.

## Main results

* `TauCeti.inter_nonempty_of_isCompact_isConnected_mem_Icc_prod_Icc`,
  `TauCeti.inter_nonempty_of_isCompact_isConnected_mem_Icc_reProdIm`: continuum forms of Maehara's
  rectangle crossing theorem in `ℝ × ℝ` and `ℂ`, with diagonal intersection and parallel-segment
  sharpness witnesses (`TauCeti.diagonal_antidiagonal_inter_nonempty_Icc_reProdIm`,
  `TauCeti.disjoint_parallel_vertical_segments_Icc_reProdIm`).
* `TauCeti.exists_mem_add_of_mem_add_add`, `TauCeti.exists_inter_translate_of_inter_add`: Hopf's
  additive horizontal-chord lemma in element and translate-intersection forms, with unit-circle
  and disconnected-pair witnesses (`TauCeti.exists_mem_add_unitSphere_one_one`,
  `TauCeti.not_exists_mem_add_pair_disconnected`).
* `TauCeti.frontier_filledHull_subset`, `TauCeti.isCompact_filledHull`,
  `TauCeti.isConnected_filledHull`, `TauCeti.isContinuum_filledHull`,
  `TauCeti.filledHull_eq_self_iff_isConnected_compl`: filled-hull boundary, compactness,
  connectedness, continuum preservation, and full-continuum characterization, with unit-circle and
  unit-disc witnesses (`TauCeti.isContinuum_filledHull_unitSphere`,
  `TauCeti.not_isConnected_compl_unitSphere`, `TauCeti.filledHull_closedUnitBall`).

## References

* L. E. J. Brouwer, *Über Abbildung von Mannigfaltigkeiten*, Math. Ann. **71** (1911), 97–115,
  `doi:10.1007/bf01456931`.
* R. Maehara, *The Jordan Curve Theorem Via the Brouwer Fixed Point Theorem*, Amer. Math.
  Monthly **91** (1984), 641–643, `doi:10.1080/00029890.1984.11971517`.
* G. T. Whyburn, *Topological Analysis*, Princeton University Press, 1964,
  `doi:10.1515/9781400879335`.
* E. E. Moise, *Geometric Topology in Dimensions 2 and 3*, Springer, 1977,
  `doi:10.1007/978-1-4612-9906-6`.
* A. Granas and J. Dugundji, *Fixed Point Theory*, Springer, 2003,
  `doi:10.1007/978-0-387-21593-8`.

## Tags

planar continua, rectangle crossing, horizontal chords, filled hull
-/

public section

namespace TauCeti

open Bornology Complex Function Metric Set Topology

/-! ### 1. Finite metric chains and continuum rectangle crossing -/

section RectangleCrossing

/-- In any pseudometric space, any two points `x, y` of a preconnected subset `S` can be joined by
a finite chain in `S` with consecutive step distances strictly less than `r` (`0 < r`). -/
private lemma exists_metric_chain_of_isPreconnected {X : Type*} [PseudoMetricSpace X] {S : Set X}
    (hS : IsPreconnected S) {r : ℝ} (hr : 0 < r) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    Relation.ReflTransGen (fun u v : X ↦ u ∈ S ∧ v ∈ S ∧ dist u v < r) x y := by
  let R : X → X → Prop := fun u v ↦ u ∈ S ∧ v ∈ S ∧ dist u v < r
  let U : Set X := ⋃ (z : X) (_ : z ∈ S) (_ : Relation.ReflTransGen R x z), ball z r
  let V : Set X := ⋃ (z : X) (_ : z ∈ S) (_ : ¬ Relation.ReflTransGen R x z), ball z r
  have hU_open : IsOpen U := isOpen_biUnion fun z _ ↦ isOpen_iUnion fun _ ↦ isOpen_ball
  have hV_open : IsOpen V := isOpen_biUnion fun z _ ↦ isOpen_iUnion fun _ ↦ isOpen_ball
  have hcov : S ⊆ U ∪ V := fun z hz ↦ by
    by_cases hxz : Relation.ReflTransGen R x z
    · exact Or.inl (mem_iUnion₂.mpr ⟨z, hz, mem_iUnion.mpr ⟨hxz, mem_ball_self hr⟩⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨z, hz, mem_iUnion.mpr ⟨hxz, mem_ball_self hr⟩⟩)
  have hxU : (S ∩ U).Nonempty :=
    ⟨x, hx, mem_iUnion₂.mpr ⟨x, hx, mem_iUnion.mpr ⟨.refl, mem_ball_self hr⟩⟩⟩
  by_contra hxy
  have hyV : (S ∩ V).Nonempty :=
    ⟨y, hy, mem_iUnion₂.mpr ⟨y, hy, mem_iUnion.mpr ⟨hxy, mem_ball_self hr⟩⟩⟩
  obtain ⟨w, hwS, hwU, hwV⟩ := hS U V hU_open hV_open hcov hxU hyV
  rcases mem_iUnion₂.mp hwU with ⟨u, huS, hwU'⟩
  rcases mem_iUnion.mp hwU' with ⟨hxu, hwu⟩
  rcases mem_iUnion₂.mp hwV with ⟨v, hvS, hwV'⟩
  rcases mem_iUnion.mp hwV' with ⟨hxv, hwv⟩
  have hxw : Relation.ReflTransGen R x w :=
    hxu.tail ⟨huS, hwS, by simpa [dist_comm] using mem_ball.mp hwu⟩
  exact hxv (hxw.tail ⟨hwS, hvS, mem_ball.mp hwv⟩)

/-- Connecting consecutive vertices of a metric `r`-chain inside a convex set `C` of a real
seminormed space produces a continuous path in `C` staying inside `Metric.thickening r S`. -/
private lemma exists_joinedIn_inter_thickening_of_chain {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {S C : Set E} (hSC : S ⊆ C) (hC : Convex ℝ C) {r : ℝ} (hr : 0 < r)
    {x y : E} (hx : x ∈ S)
    (hchain : Relation.ReflTransGen (fun u v : E ↦ u ∈ S ∧ v ∈ S ∧ dist u v < r) x y) :
    JoinedIn (C ∩ thickening r S) x y := by
  induction hchain with
  | refl =>
    exact JoinedIn.refl ⟨hSC hx, self_subset_thickening hr S hx⟩
  | @tail u v _ huv ih =>
    rcases huv with ⟨huS, hvS, huv_dist⟩
    have hball_sub : ball u r ⊆ thickening r S := ball_subset_thickening huS r
    have hseg_B : JoinedIn (C ∩ ball u r) u v :=
      ((hC.inter (convex_ball u r)).isPathConnected
        ⟨u, hSC huS, mem_ball_self hr⟩).joinedIn u ⟨hSC huS, mem_ball_self hr⟩
        v ⟨hSC hvS, by simpa [dist_comm] using huv_dist⟩
    exact ih.trans (hseg_B.mono (inter_subset_inter_right C hball_sub))

/-- **Continuum form of Maehara's rectangle crossing theorem (`ℝ × ℝ`)**: let `H, V` be compact
connected subsets of `Set.Icc a b ×ˢ Set.Icc c d` such that `H` meets both vertical sides
`{a} ×ˢ [c, d]` and `{b} ×ˢ [c, d]` while `V` meets both horizontal sides `[a, b] ×ˢ {c}` and
`[a, b] ×ˢ {d}` (`a ≤ b` and `c ≤ d` follow automatically from side membership). Then
`(H ∩ V).Nonempty`. -/
theorem inter_nonempty_of_isCompact_isConnected_mem_Icc_prod_Icc {a b c d : ℝ}
    {H V : Set (ℝ × ℝ)} (hH_comp : IsCompact H) (hH_conn : IsConnected H)
    (hV_comp : IsCompact V) (hV_conn : IsConnected V)
    (hH_sub : H ⊆ Icc a b ×ˢ Icc c d) (hV_sub : V ⊆ Icc a b ×ˢ Icc c d)
    (hHa : ∃ p ∈ H, p.1 = a) (hHb : ∃ p ∈ H, p.1 = b)
    (hVc : ∃ q ∈ V, q.2 = c) (hVd : ∃ q ∈ V, q.2 = d) :
    (H ∩ V).Nonempty := by
  by_contra hempty
  have hdisj : Disjoint H V := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hempty)
  obtain ⟨r, hr_pos, hth_disj⟩ := hdisj.exists_thickenings hH_comp hV_comp.isClosed
  obtain ⟨p₀, hp₀H, hp₀a⟩ := hHa
  obtain ⟨p₁, hp₁H, hp₁b⟩ := hHb
  obtain ⟨q₀, hq₀V, hq₀c⟩ := hVc
  obtain ⟨q₁, hq₁V, hq₁d⟩ := hVd
  let R : Set (ℝ × ℝ) := Icc a b ×ˢ Icc c d
  have hR_conv : Convex ℝ R := (convex_Icc a b).prod (convex_Icc c d)
  have hH_chain := exists_metric_chain_of_isPreconnected hH_conn.isPreconnected hr_pos hp₀H hp₁H
  have hV_chain := exists_metric_chain_of_isPreconnected hV_conn.isPreconnected hr_pos hq₀V hq₁V
  obtain ⟨γ, hγ⟩ := exists_joinedIn_inter_thickening_of_chain hH_sub hR_conv hr_pos hp₀H hH_chain
  obtain ⟨δ, hδ⟩ := exists_joinedIn_inter_thickening_of_chain hV_sub hR_conv hr_pos hq₀V hV_chain
  obtain ⟨s, t, hst⟩ := exists_eq_of_mem_Icc_prod_Icc γ.continuous δ.continuous
    (fun s ↦ (hγ s).1) (fun t ↦ (hδ t).1)
    (by simp [hp₀a]) (by simp [hp₁b]) (by simp [hq₀c]) (by simp [hq₁d])
  exact disjoint_left.mp hth_disj (hγ s).2 (hst ▸ (hδ t).2)

/-- **Continuum form of Maehara's rectangle crossing theorem (`ℂ`)**: let `H, V ⊆ Set.Icc a b ×ℂ
Set.Icc c d` be compact connected subsets of `ℂ` such that `H` meets both `{z | z.re = a}` and
`{z | z.re = b}` while `V` meets both `{z | z.im = c}` and `{z | z.im = d}` (`a ≤ b` and `c ≤ d`
follow automatically from side membership). Then `(H ∩ V).Nonempty`. -/
theorem inter_nonempty_of_isCompact_isConnected_mem_Icc_reProdIm {a b c d : ℝ}
    {H V : Set ℂ} (hH_comp : IsCompact H) (hH_conn : IsConnected H)
    (hV_comp : IsCompact V) (hV_conn : IsConnected V)
    (hH_sub : H ⊆ Icc a b ×ℂ Icc c d) (hV_sub : V ⊆ Icc a b ×ℂ Icc c d)
    (hHa : ∃ z ∈ H, z.re = a) (hHb : ∃ z ∈ H, z.re = b)
    (hVc : ∃ w ∈ V, w.im = c) (hVd : ∃ w ∈ V, w.im = d) :
    (H ∩ V).Nonempty := by
  let e : ℂ ≃ₜ ℝ × ℝ := Complex.equivRealProdCLM.toHomeomorph
  have hH'_comp : IsCompact (e '' H) := hH_comp.image e.continuous
  have hH'_conn : IsConnected (e '' H) := hH_conn.image e e.continuous.continuousOn
  have hV'_comp : IsCompact (e '' V) := hV_comp.image e.continuous
  have hV'_conn : IsConnected (e '' V) := hV_conn.image e e.continuous.continuousOn
  have hH'_sub : e '' H ⊆ Icc a b ×ˢ Icc c d := by
    rintro _ ⟨z, hz, rfl⟩
    exact hH_sub hz
  have hV'_sub : e '' V ⊆ Icc a b ×ˢ Icc c d := by
    rintro _ ⟨w, hw, rfl⟩
    exact hV_sub hw
  obtain ⟨z₀, hz₀, hz₀a⟩ := hHa
  obtain ⟨z₁, hz₁, hz₁b⟩ := hHb
  obtain ⟨w₀, hw₀, hw₀c⟩ := hVc
  obtain ⟨w₁, hw₁, hw₁d⟩ := hVd
  obtain ⟨_, ⟨z, hzH, rfl⟩, ⟨w, hwV, hzw⟩⟩ :=
    inter_nonempty_of_isCompact_isConnected_mem_Icc_prod_Icc hH'_comp hH'_conn hV'_comp hV'_conn
      hH'_sub hV'_sub ⟨e z₀, mem_image_of_mem e hz₀, hz₀a⟩ ⟨e z₁, mem_image_of_mem e hz₁, hz₁b⟩
      ⟨e w₀, mem_image_of_mem e hw₀, hw₀c⟩ ⟨e w₁, mem_image_of_mem e hw₁, hw₁d⟩
  exact ⟨z, hzH, e.injective hzw ▸ hwV⟩

end RectangleCrossing

/-! ### 2. Hopf's additive horizontal-chord lemma -/

section HorizontalChords

/-- **Hopf's additive horizontal-chord lemma (element form)**: if `K ⊆ ℂ` is compact and connected,
`0 < u`, `0 < v`, `z₀ ∈ K`, and `z₀ + ((u + v : ℝ) : ℂ) ∈ K`, then either `∃ z ∈ K, z + (u : ℂ) ∈ K`
or `∃ z ∈ K, z + (v : ℂ) ∈ K`. -/
theorem exists_mem_add_of_mem_add_add {K : Set ℂ} (hK_comp : IsCompact K) (hK_conn : IsConnected K)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) {z₀ : ℂ} (hz₀ : z₀ ∈ K)
    (hz₀_add : z₀ + ((u + v : ℝ) : ℂ) ∈ K) :
    (∃ z ∈ K, z + (u : ℂ) ∈ K) ∨ (∃ z ∈ K, z + (v : ℂ) ∈ K) := by
  -- Step 1: bound `K` by its coordinate extremum rectangle and form `H = K ∪ (K + u + v)` and
  -- `V = K + u`.
  have hne : K.Nonempty := ⟨z₀, hz₀⟩
  obtain ⟨x_min_pt, hx_min_K, hx_min⟩ := hK_comp.exists_isMinOn hne continuous_re.continuousOn
  obtain ⟨x_max_pt, hx_max_K, hx_max⟩ := hK_comp.exists_isMaxOn hne continuous_re.continuousOn
  obtain ⟨y_min_pt, hy_min_K, hy_min⟩ := hK_comp.exists_isMinOn hne continuous_im.continuousOn
  obtain ⟨y_max_pt, hy_max_K, hy_max⟩ := hK_comp.exists_isMaxOn hne continuous_im.continuousOn
  set x₀ := x_min_pt.re
  set x₁ := x_max_pt.re
  set y₀ := y_min_pt.im
  set y₁ := y_max_pt.im
  let τuv : ℂ → ℂ := fun z ↦ z + ((u + v : ℝ) : ℂ)
  let τu : ℂ → ℂ := fun z ↦ z + (u : ℂ)
  have hτuv_cont : Continuous τuv := continuous_id.add continuous_const
  have hτu_cont : Continuous τu := continuous_id.add continuous_const
  let H : Set ℂ := K ∪ τuv '' K
  let V : Set ℂ := τu '' K
  have hH_comp : IsCompact H := hK_comp.union (hK_comp.image hτuv_cont)
  have hH_conn : IsConnected H := by
    refine ⟨hne.mono subset_union_left, hK_conn.isPreconnected.union' ?_
      (hK_conn.isPreconnected.image τuv hτuv_cont.continuousOn)⟩
    exact ⟨z₀ + ((u + v : ℝ) : ℂ), hz₀_add, ⟨z₀, hz₀, rfl⟩⟩
  have hV_comp : IsCompact V := hK_comp.image hτu_cont
  have hV_conn : IsConnected V := hK_conn.image τu hτu_cont.continuousOn
  -- Step 2: verify `H, V ⊆ [x₀, x₁ + u + v] ×ℂ [y₀, y₁]` and opposite-side crossings.
  have hrect_add {r : ℝ} (hr0 : 0 ≤ r) (hruv : r ≤ u + v) {z : ℂ} (hz : z ∈ K) :
      z + (r : ℂ) ∈ Icc x₀ (x₁ + u + v) ×ℂ Icc y₀ y₁ := by
    refine mem_reProdIm.mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp only [add_re, ofReal_re]; linarith [show x₀ ≤ z.re from hx_min hz]
    · simp only [add_re, ofReal_re]; linarith [show z.re ≤ x₁ from hx_max hz]
    · simp only [add_im, ofReal_im, add_zero]; exact hy_min hz
    · simp only [add_im, ofReal_im, add_zero]; exact hy_max hz
  have hH_sub : H ⊆ Icc x₀ (x₁ + u + v) ×ℂ Icc y₀ y₁ := by
    rintro w (hw | ⟨z, hz, rfl⟩)
    · simpa only [ofReal_zero, add_zero] using hrect_add le_rfl (by linarith) hw
    · exact hrect_add (by linarith) le_rfl hz
  have hV_sub : V ⊆ Icc x₀ (x₁ + u + v) ×ℂ Icc y₀ y₁ := by
    rintro _ ⟨z, hz, rfl⟩
    exact hrect_add hu.le (by linarith) hz
  have hHa : ∃ z ∈ H, z.re = x₀ := ⟨x_min_pt, Or.inl hx_min_K, rfl⟩
  have hHb : ∃ z ∈ H, z.re = x₁ + u + v := by
    refine ⟨τuv x_max_pt, Or.inr ⟨x_max_pt, hx_max_K, rfl⟩, ?_⟩
    dsimp only [τuv]; simp only [add_re, ofReal_re]; linarith
  have hVc : ∃ w ∈ V, w.im = y₀ := by
    refine ⟨τu y_min_pt, ⟨y_min_pt, hy_min_K, rfl⟩, ?_⟩
    simp only [τu, add_im, ofReal_im, add_zero, y₀]
  have hVd : ∃ w ∈ V, w.im = y₁ := by
    refine ⟨τu y_max_pt, ⟨y_max_pt, hy_max_K, rfl⟩, ?_⟩
    simp only [τu, add_im, ofReal_im, add_zero, y₁]
  -- Step 3: apply Maehara's rectangle crossing theorem to `H` and `V`.
  obtain ⟨w, hwH, ⟨z₁, hz₁K, rfl⟩⟩ :=
    inter_nonempty_of_isCompact_isConnected_mem_Icc_reProdIm hH_comp hH_conn hV_comp hV_conn
      hH_sub hV_sub hHa hHb hVc hVd
  rcases hwH with hwK | ⟨z₂, hz₂K, hzw⟩
  · exact Or.inl ⟨z₁, hz₁K, hwK⟩
  · refine Or.inr ⟨z₂, hz₂K, ?_⟩
    have heq : z₂ + (v : ℂ) = z₁ := by
      dsimp only [τuv, τu] at hzw
      push_cast at hzw
      linear_combination hzw
    exact heq ▸ hz₁K

/-- **Hopf's additive horizontal-chord lemma (translate-intersection form)**: if `K ⊆ ℂ` is compact
and connected, `0 < u`, `0 < v`, and `K` intersects its horizontal translate by `u + v`, then `K`
intersects its horizontal translate by `u` or by `v`. -/
theorem exists_inter_translate_of_inter_add {K : Set ℂ} (hK_comp : IsCompact K)
    (hK_conn : IsConnected K) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hinter : (K ∩ ((fun z : ℂ ↦ z + ((u + v : ℝ) : ℂ)) '' K)).Nonempty) :
    (K ∩ ((fun z : ℂ ↦ z + (u : ℂ)) '' K)).Nonempty ∨
      (K ∩ ((fun z : ℂ ↦ z + (v : ℂ)) '' K)).Nonempty := by
  obtain ⟨_, hwK, ⟨z₀, hz₀K, rfl⟩⟩ := hinter
  rcases exists_mem_add_of_mem_add_add hK_comp hK_conn hu hv hz₀K hwK with
    ⟨z, hzK, hzu⟩ | ⟨z, hzK, hzv⟩
  · exact Or.inl ⟨z + (u : ℂ), hzu, ⟨z, hzK, rfl⟩⟩
  · exact Or.inr ⟨z + (v : ℂ), hzv, ⟨z, hzK, rfl⟩⟩

end HorizontalChords

/-! ### 3. Filled-hull boundary and full-continuum API -/

section FilledHull

/-- In any locally connected topological space equipped with a bornology, the frontier of the
filled hull of a closed set `K` is contained in `K`. -/
theorem frontier_filledHull_subset {E : Type*} [TopologicalSpace E] [Bornology E]
    [LocallyConnectedSpace E] {K : Set E} (hK : IsClosed K) :
    frontier (filledHull K) ⊆ K := by
  intro x hx
  have hxH : x ∈ filledHull K := hK.isClosed_filledHull.closure_subset hx.1
  by_contra hxK
  have hx_int : x ∈ interior (filledHull K \ K) := by
    rw [hK.isOpen_filledHull_sdiff.interior_eq]
    exact ⟨hxH, hxK⟩
  exact hx.2 (interior_mono sdiff_subset hx_int)

/-- The filled hull of a compact subset `K ⊆ ℂ` is compact. -/
theorem isCompact_filledHull {K : Set ℂ} (hK : IsCompact K) : IsCompact (filledHull K) :=
  Metric.isCompact_of_isClosed_isBounded hK.isClosed.isClosed_filledHull
    (isBounded_filledHull.mpr hK.isBounded)

/-- Helper: if a closed cover `A, B` (`Disjoint A B`) covers `filledHull K` and `K ⊆ A`, then
`filledHull K ⊆ A` whenever `K ⊆ ℂ` is compact. -/
private lemma filledHull_subset_of_isCompact_cover {K A B : Set ℂ} (hK : IsCompact K)
    (hA : IsClosed A) (hB : IsClosed B) (hcov : filledHull K ⊆ A ∪ B) (hdisj : Disjoint A B)
    (hKA : K ⊆ A) : filledHull K ⊆ A := by
  intro z hz
  by_cases hzK : z ∈ K
  · exact hKA hzK
  · set C := connectedComponentIn Kᶜ z
    have hzC : z ∈ C := mem_connectedComponentIn hzK
    have hC_sub_FK : C ⊆ filledHull K := fun w hw ↦
      (mem_filledHull_iff_of_mem_connectedComponentIn hw).mpr hz
    have hC_bdd : IsBounded C := mem_filledHull_iff.mp hz
    have hC_nemp_fr : (frontier C).Nonempty := by
      by_contra hfr_empty
      have hclopen : IsClopen C :=
        isClopen_iff_frontier_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hfr_empty)
      exact NormedSpace.unbounded_univ ℝ ℂ (hclopen.eq_univ ⟨z, hzC⟩ ▸ hC_bdd)
    obtain ⟨p, hp_fr⟩ := hC_nemp_fr
    have hpK : p ∈ K := by
      by_contra hp_notK
      exact frontier_connectedComponentIn_subset_compl hK.isClosed.isOpen_compl z hp_fr hp_notK
    have hclC_sub : closure C ⊆ filledHull K :=
      closure_minimal hC_sub_FK hK.isClosed.isClosed_filledHull
    have hclC_conn : IsPreconnected (closure C) := isPreconnected_connectedComponentIn.closure
    rcases (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_closure).mp
      hclC_conn A B hA hB (hclC_sub.trans hcov) hdisj with hclA | hclB
    · exact hclA (subset_closure hzC)
    · exact False.elim (disjoint_left.mp hdisj (hKA hpK) (hclB hp_fr.1))

/-- The filled hull of a compact connected subset `K ⊆ ℂ` is connected. -/
theorem isConnected_filledHull {K : Set ℂ} (hK_comp : IsCompact K) (hK_conn : IsConnected K) :
    IsConnected (filledHull K) := by
  refine ⟨hK_conn.nonempty.mono subset_filledHull, ?_⟩
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed hK_comp.isClosed.isClosed_filledHull]
  intro A B hA hB hcov hdisj
  rcases (isPreconnected_iff_subset_of_fully_disjoint_closed hK_comp.isClosed).mp
    hK_conn.isPreconnected A B hA hB (subset_filledHull.trans hcov) hdisj with hKA | hKB
  · exact Or.inl (filledHull_subset_of_isCompact_cover hK_comp hA hB hcov hdisj hKA)
  · exact Or.inr (filledHull_subset_of_isCompact_cover hK_comp hB hA (union_comm A B ▸ hcov)
      hdisj.symm hKB)

/-- The filled hull of a planar continuum `K ⊆ ℂ` is again a planar continuum. -/
theorem isContinuum_filledHull {K : Set ℂ} (hK : TopologicalSpace.IsContinuum K) :
    TopologicalSpace.IsContinuum (filledHull K) :=
  ⟨hK.nonempty.mono subset_filledHull, isCompact_filledHull hK.isCompact,
    isConnected_filledHull hK.isCompact hK.isConnected⟩

/-- A compact subset `K ⊆ ℂ` equals its filled hull (`filledHull K = K`, i.e., `K` has no bounded
complementary components) if and only if its complement `Kᶜ` is connected. -/
theorem filledHull_eq_self_iff_isConnected_compl {K : Set ℂ} (hK : IsCompact K) :
    filledHull K = K ↔ IsConnected Kᶜ := by
  refine ⟨fun heq ↦ heq ▸ isConnected_compl_filledHull
    (Complex.rank_real_complex ▸ Cardinal.one_lt_two) hK.isBounded, fun hconn ↦ ?_⟩
  refine filledHull_eq_self hconn.isPreconnected fun hbdd ↦ ?_
  have huniv : K ∪ Kᶜ = univ := union_compl_self K
  exact NormedSpace.unbounded_univ ℝ ℂ (huniv ▸ hK.isBounded.union hbdd)

end FilledHull

/-! ### 4. Concrete witnesses and hypothesis-sharpness examples -/

section Witnesses

private lemma isConnected_unitSphere : IsConnected (sphere (0 : ℂ) 1) :=
  (isPathConnected_sphere (Complex.rank_real_complex ▸ Cardinal.one_lt_two) (0 : ℂ)
    zero_le_one).isConnected

/-- Concrete witness for `TauCeti.inter_nonempty_of_isCompact_isConnected_mem_Icc_reProdIm`:
the main diagonal `[0, 1 + i]` and anti-diagonal `[i, 1]` of `[0, 1] ×ℂ [0, 1]` intersect. -/
theorem diagonal_antidiagonal_inter_nonempty_Icc_reProdIm :
    (segment ℝ (0 : ℂ) (1 + I) ∩ segment ℝ (I : ℂ) 1).Nonempty := by
  have hseg_comp (p q : ℂ) : IsCompact (segment ℝ p q) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image (AffineMap.lineMap_continuous (R := ℝ))
  refine inter_nonempty_of_isCompact_isConnected_mem_Icc_reProdIm
    (a := 0) (b := 1) (c := 0) (d := 1)
    (hseg_comp _ _) ((convex_segment _ _).isConnected ⟨0, left_mem_segment ℝ _ _⟩)
    (hseg_comp _ _) ((convex_segment _ _).isConnected ⟨I, left_mem_segment ℝ _ _⟩)
    ?_ ?_ ⟨0, left_mem_segment ℝ _ _, by simp only [zero_re]⟩
    ⟨1 + I, right_mem_segment ℝ _ _, by simp only [add_re, one_re, I_re, add_zero]⟩
    ⟨1, right_mem_segment ℝ _ _, by simp only [one_im]⟩
    ⟨I, left_mem_segment ℝ _ _, by simp only [I_im]⟩
  · rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    refine mem_reProdIm.mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp only [real_smul, smul_zero, zero_add, add_re, mul_re, add_im, mul_im, ofReal_re,
        ofReal_im, one_re, one_im, I_re, I_im, mul_one, sub_zero, add_zero] <;>
      linarith
  · rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    refine mem_reProdIm.mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp only [real_smul, add_re, mul_re, add_im, mul_im, ofReal_re, ofReal_im,
        I_re, I_im, mul_one, mul_zero, sub_zero, add_zero, zero_add] <;>
      linarith

/-- Hypothesis-sharpness witness: without horizontal spanning (`H` meeting both vertical sides),
two compact connected subsets of `[0, 1] ×ℂ [0, 1]` (two parallel vertical segments) can be
disjoint. -/
theorem disjoint_parallel_vertical_segments_Icc_reProdIm :
    Disjoint (segment ℝ (0 : ℂ) I) (segment ℝ (1 : ℂ) (1 + I)) := by
  refine disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
  rcases hz₁ with ⟨a₁, b₁, _, _, hab₁, rfl⟩
  rcases hz₂ with ⟨a₂, b₂, _, _, hab₂, hEq⟩
  have hre := congrArg Complex.re hEq
  simp only [real_smul, smul_zero, zero_add, add_re, mul_re, ofReal_re, I_re, mul_zero,
    ofReal_im, I_im, mul_one, one_re, sub_self, add_zero] at hre
  linarith

/-- Concrete witness for `TauCeti.exists_mem_add_of_mem_add_add`: the unit circle `S(0, 1) ⊆ ℂ`
admits a horizontal chord of length `2 = 1 + 1` (from `-1` to `1`) and therefore admits a
horizontal chord of length `1`. -/
theorem exists_mem_add_unitSphere_one_one :
    ∃ z ∈ sphere (0 : ℂ) 1, z + (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by
  have hres := exists_mem_add_of_mem_add_add (isCompact_sphere (0 : ℂ) 1) isConnected_unitSphere
    zero_lt_one zero_lt_one (z₀ := -1) (by simp only [mem_sphere_zero_iff_norm, norm_neg, norm_one])
    (by norm_num)
  exact hres.elim id id

/-- Hypothesis-sharpness witness for Hopf's chord lemma: connectedness cannot be dropped, since the
two-point compact set `{-1, 1} ⊆ ℂ` has a horizontal chord of length `2 = 1 + 1` but none of
length `1`. -/
theorem not_exists_mem_add_pair_disconnected :
    ¬ ∃ z ∈ ({-1, 1} : Set ℂ), z + (1 : ℂ) ∈ ({-1, 1} : Set ℂ) := by
  rintro ⟨z, rfl | rfl, h⟩ <;> norm_num at h

/-- Concrete witness for `TauCeti.isContinuum_filledHull`: the filled hull of the unit circle
`S(0, 1) ⊆ ℂ` is a planar continuum. -/
theorem isContinuum_filledHull_unitSphere :
    TopologicalSpace.IsContinuum (filledHull (sphere (0 : ℂ) 1)) :=
  isContinuum_filledHull
    ⟨isConnected_unitSphere.nonempty, isCompact_sphere (0 : ℂ) 1, isConnected_unitSphere⟩

/-- Negative witness for `TauCeti.filledHull_eq_self_iff_isConnected_compl`: the complement of the
unit circle `S(0, 1) ⊆ ℂ` is not connected, because `filledHull (sphere 0 1) ≠ sphere 0 1`. -/
theorem not_isConnected_compl_unitSphere : ¬ IsConnected (sphere (0 : ℂ) 1)ᶜ := by
  rw [← filledHull_eq_self_iff_isConnected_compl (isCompact_sphere (0 : ℂ) 1),
    filledHull_sphere (0 : ℂ) zero_le_one]
  intro heq
  have h0 : (0 : ℂ) ∈ sphere (0 : ℂ) 1 := heq ▸ mem_closedBall_self zero_le_one
  norm_num at h0

/-- Positive witness for `TauCeti.filledHull_eq_self_iff_isConnected_compl`: the closed unit disc
`closedBall 0 1 ⊆ ℂ` equals its filled hull because its complement is connected. -/
theorem filledHull_closedUnitBall : filledHull (closedBall (0 : ℂ) 1) = closedBall (0 : ℂ) 1 :=
  (filledHull_eq_self_iff_isConnected_compl (isCompact_closedBall (0 : ℂ) 1)).mpr
    (isPathConnected_compl_closedBall (Complex.rank_real_complex ▸ Cardinal.one_lt_two) (0 : ℂ)
      1).isConnected

end Witnesses

end TauCeti
