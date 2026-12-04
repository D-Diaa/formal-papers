/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Metric.ThinSpace.Noncompact
public import Mathlib.Analysis.Normed.Group.AddCircle
public import TauCeti.Topology.Connected.Ends.Basic

/-!
# One-Manifold Fiber-Diameter Estimates and Metric Ends of Thin Spaces

This module develops continuous one-manifold fiber-diameter estimates from $C$-neighborhood
approximations and metric-end bounds for $(R, D)$-thin proper geodesic metric spaces, proved
under standard Lean axioms:

- Fiber-diameter estimates for metric spaces lying in the open $C$-neighborhood of a metric
  segment (`4 * C`), metric ray (`4 * C`), metric line in a proper space (`7 * C`), or isometric
  circle $\mathrm{AddCircle}(P)$ (`16 * C`).
- Upper bounds on metric ends (`TauCeti.EndComponents X`) and unbounded path-connected
  components of $X \setminus K$: connectedness at infinity and at most one end when approximated
  by a metric ray, at most two ends when approximated by a metric line, and at most two ends and
  two unbounded complementary path components for any proper geodesic $(R, D)$-thin space.

## Main results

- `PaperLib.Metric.exists_continuous_real_diam_le_of_isMetricSegment_nhd`
- `PaperLib.Metric.exists_continuous_real_diam_le_of_isMetricRay_nhd`
- `PaperLib.Metric.exists_continuous_real_diam_le_of_isMetricLine_nhd`
- `PaperLib.Metric.exists_continuous_oneManifold_diam_le_of_isometry_addCircle_nhd`
- `PaperLib.Metric.connectedAtInfinity_of_isMetricRay_nhd`
- `PaperLib.Metric.natCard_endComponents_le_one_of_isMetricRay_nhd`
- `PaperLib.Metric.natCard_endComponents_le_two_of_isMetricLine_nhd`
- `PaperLib.Metric.IsThinSpace.ncard_unbounded_pathComponents_compl_le_two`
- `PaperLib.Metric.IsThinSpace.natCard_endComponents_le_two`

## References

- M. Gromov, *Filling Riemannian manifolds*, J. Differential Geom. 18 (1983), 1–147,
  doi:10.4310/jdg/1214509283.
- C. Sormani, *Busemann functions on manifolds with lower bounds on Ricci curvature and minimal
  volume growth*, J. Differential Geom. 54 (2000), 547–559, doi:10.4310/jdg/1214460863.
- S. Buyalo and V. Schroeder, *Elements of Asymptotic Geometry*, European Mathematical Society,
  2007, doi:10.4171/036.
- M. Gromov, *Metric Structures for Riemannian and Non-Riemannian Spaces*, Birkhäuser, 2007,
  doi:10.1007/978-0-8176-4583-0.
- P. Papasoglu, *Uryson width and volume*, Geom. Funct. Anal. 30 (2020), 574–587,
  doi:10.1007/s00039-020-00533-5.
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.Metric

open _root_.Metric

/-! ### One-manifold fiber-diameter estimates -/

section WidthEstimates

variable {X : Type*} [MetricSpace X]

private lemma infDist_closedBall_bounds (x₀ x : X) {r : ℝ} (hr : 0 ≤ r) :
    dist x x₀ - r ≤ _root_.Metric.infDist x (_root_.Metric.closedBall x₀ r) ∧
      _root_.Metric.infDist x (_root_.Metric.closedBall x₀ r) ≤ dist x x₀ := by
  refine ⟨(_root_.Metric.le_infDist ⟨x₀, _root_.Metric.mem_closedBall_self hr⟩).2 fun b hb ↦ ?_,
    _root_.Metric.infDist_le_dist_of_mem (_root_.Metric.mem_closedBall_self hr)⟩
  linarith [dist_triangle x b x₀, _root_.Metric.mem_closedBall.1 hb]

private lemma mem_closedBall_of_infDist_eq_zero {x₀ x : X} {r : ℝ} (hr : 0 ≤ r)
    (h0 : _root_.Metric.infDist x (_root_.Metric.closedBall x₀ r) = 0) :
    x ∈ _root_.Metric.closedBall x₀ r :=
  (_root_.Metric.isClosed_closedBall.mem_iff_infDist_zero
    ⟨x₀, _root_.Metric.mem_closedBall_self hr⟩).2 h0

/-- A $C$-neighborhood approximation by a metric segment yields a continuous map to `ℝ` with all
fibers of diameter at most `4 * C`. -/
theorem exists_continuous_real_diam_le_of_isMetricSegment_nhd {C L : ℝ} {l : ℝ → X}
    (hl : IsMetricSegment l L)
    (hnhd : ∀ x : X, _root_.Metric.infDist x (l '' Set.Icc 0 L) < C) :
    ∃ f : X → ℝ, Continuous f ∧ ∀ x₁ x₂ : X, f x₁ = f x₂ → dist x₁ x₂ ≤ 4 * C := by
  refine ⟨fun x ↦ dist x (l 0), continuous_id.dist continuous_const, fun x₁ x₂ hfx ↦ ?_⟩
  obtain ⟨_, hy₁⟩ := hl.nonempty_metricProj x₁
  obtain ⟨t₁, ht₁, rfl⟩ := (mem_metricProj_iff.1 hy₁).1
  obtain ⟨_, hy₂⟩ := hl.nonempty_metricProj x₂
  obtain ⟨t₂, ht₂, rfl⟩ := (mem_metricProj_iff.1 hy₂).1
  have hd₁ : dist x₁ (l t₁) < C := (dist_eq_infDist_of_mem_metricProj hy₁).trans_lt (hnhd x₁)
  have hd₂ : dist x₂ (l t₂) < C := (dist_eq_infDist_of_mem_metricProj hy₂).trans_lt (hnhd x₂)
  have h0₁ : dist (l t₁) (l 0) = t₁ := by
    rw [hl.dist_eq ht₁ ⟨le_rfl, hl.nonneg⟩, sub_zero, abs_of_nonneg ht₁.1]
  have h0₂ : dist (l t₂) (l 0) = t₂ := by
    rw [hl.dist_eq ht₂ ⟨le_rfl, hl.nonneg⟩, sub_zero, abs_of_nonneg ht₂.1]
  have h_abs₁ : |t₁ - dist x₁ (l 0)| < C := by
    rw [← h0₁]; exact (abs_dist_sub_le (l t₁) x₁ (l 0)).trans_lt (by rwa [dist_comm])
  have h_abs₂ : |t₂ - dist x₂ (l 0)| < C := by
    rw [← h0₂]; exact (abs_dist_sub_le (l t₂) x₂ (l 0)).trans_lt (by rwa [dist_comm])
  have ht₁₂ : dist (l t₁) (l t₂) < 2 * C := by
    rw [hl.dist_eq ht₁ ht₂]
    exact abs_lt.2 ⟨by linarith [(abs_lt.1 h_abs₁).1, (abs_lt.1 h_abs₂).2, hfx],
      by linarith [(abs_lt.1 h_abs₁).2, (abs_lt.1 h_abs₂).1, hfx]⟩
  linarith [dist_triangle x₁ (l t₁) x₂, dist_triangle (l t₁) (l t₂) x₂, dist_comm x₂ (l t₂)]

/-- A $C$-neighborhood approximation by a metric ray yields a continuous map to `ℝ` with all
fibers of diameter at most `4 * C`. -/
theorem exists_continuous_real_diam_le_of_isMetricRay_nhd {C : ℝ} {r : ℝ → X}
    (hr : IsMetricRay r) (hnhd : ∀ x : X, _root_.Metric.infDist x (r '' Set.Ici 0) < C) :
    ∃ f : X → ℝ, Continuous f ∧ ∀ x₁ x₂ : X, f x₁ = f x₂ → dist x₁ x₂ ≤ 4 * C := by
  refine ⟨fun x ↦ dist x (r 0), continuous_id.dist continuous_const, fun x₁ x₂ hfx ↦ ?_⟩
  obtain ⟨_, hy₁⟩ := hr.nonempty_metricProj x₁
  obtain ⟨t₁, ht₁, rfl⟩ := (mem_metricProj_iff.1 hy₁).1
  obtain ⟨_, hy₂⟩ := hr.nonempty_metricProj x₂
  obtain ⟨t₂, ht₂, rfl⟩ := (mem_metricProj_iff.1 hy₂).1
  have hd₁ : dist x₁ (r t₁) < C := (dist_eq_infDist_of_mem_metricProj hy₁).trans_lt (hnhd x₁)
  have hd₂ : dist x₂ (r t₂) < C := (dist_eq_infDist_of_mem_metricProj hy₂).trans_lt (hnhd x₂)
  have h0₁ : dist (r t₁) (r 0) = t₁ := by rw [hr.dist_eq ht₁ le_rfl, sub_zero, abs_of_nonneg ht₁]
  have h0₂ : dist (r t₂) (r 0) = t₂ := by rw [hr.dist_eq ht₂ le_rfl, sub_zero, abs_of_nonneg ht₂]
  have h_abs₁ : |t₁ - dist x₁ (r 0)| < C := by
    rw [← h0₁]; exact (abs_dist_sub_le (r t₁) x₁ (r 0)).trans_lt (by rwa [dist_comm])
  have h_abs₂ : |t₂ - dist x₂ (r 0)| < C := by
    rw [← h0₂]; exact (abs_dist_sub_le (r t₂) x₂ (r 0)).trans_lt (by rwa [dist_comm])
  have ht₁₂ : dist (r t₁) (r t₂) < 2 * C := by
    rw [hr.dist_eq ht₁ ht₂]
    exact abs_lt.2 ⟨by linarith [(abs_lt.1 h_abs₁).1, (abs_lt.1 h_abs₂).2, hfx],
      by linarith [(abs_lt.1 h_abs₁).2, (abs_lt.1 h_abs₂).1, hfx]⟩
  linarith [dist_triangle x₁ (r t₁) x₂, dist_triangle (r t₁) (r t₂) x₂, dist_comm x₂ (r t₂)]

private lemma isMetricLine_half_fiber_le {C : ℝ} {l : ℝ → X} (hl : IsMetricLine l)
    (hnhd : ∀ x : X, _root_.Metric.infDist x (Set.range l) < C) {x₁ x₂ : X}
    (hinf : _root_.Metric.infDist x₁ (_root_.Metric.closedBall (l 0) (3 * C)) =
      _root_.Metric.infDist x₂ (_root_.Metric.closedBall (l 0) (3 * C)))
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (hp₁ : l t₁ ∈ metricProj (Set.range l) x₁) (hp₂ : l t₂ ∈ metricProj (Set.range l) x₂) :
    dist x₁ x₂ ≤ 7 * C := by
  have hC : 0 < C := _root_.Metric.infDist_nonneg.trans_lt (hnhd x₁)
  have hb₁ := infDist_closedBall_bounds (l 0) x₁ (by positivity : 0 ≤ 3 * C)
  have hb₂ := infDist_closedBall_bounds (l 0) x₂ (by positivity : 0 ≤ 3 * C)
  have hd1 : dist x₁ (l t₁) < C := (dist_eq_infDist_of_mem_metricProj hp₁).trans_lt (hnhd x₁)
  have hd2 : dist x₂ (l t₂) < C := (dist_eq_infDist_of_mem_metricProj hp₂).trans_lt (hnhd x₂)
  have h0₁ : dist (l t₁) (l 0) = t₁ := by
    rw [hl.isometry.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg ht₁]
  have h0₂ : dist (l t₂) (l 0) = t₂ := by
    rw [hl.isometry.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg ht₂]
  have ha₁ : |t₁ - dist x₁ (l 0)| < C := by
    rw [← h0₁]; exact (abs_dist_sub_le (l t₁) x₁ (l 0)).trans_lt (by rwa [dist_comm])
  have ha₂ : |t₂ - dist x₂ (l 0)| < C := by
    rw [← h0₂]; exact (abs_dist_sub_le (l t₂) x₂ (l 0)).trans_lt (by rwa [dist_comm])
  have hdd : |dist x₁ (l 0) - dist x₂ (l 0)| ≤ 3 * C :=
    abs_le.2 ⟨by linarith [hb₁.1, hb₂.2, hinf], by linarith [hb₁.2, hb₂.1, hinf]⟩
  have ht12 : dist (l t₁) (l t₂) < 5 * C := by
    rw [hl.isometry.dist_eq, Real.dist_eq]
    exact abs_lt.2
      ⟨by linarith [(abs_lt.1 ha₁).1, (abs_lt.1 ha₂).2, (abs_le.1 hdd).2],
       by linarith [(abs_lt.1 ha₁).2, (abs_lt.1 ha₂).1, (abs_le.1 hdd).1]⟩
  linarith [dist_triangle x₁ (l t₁) x₂, dist_triangle (l t₁) (l t₂) x₂, dist_comm x₂ (l t₂)]

/-- A $C$-neighborhood approximation by a metric line in a proper space yields a continuous map
to `ℝ` with all fibers of diameter at most `7 * C`. -/
theorem exists_continuous_real_diam_le_of_isMetricLine_nhd [ProperSpace X] {C : ℝ}
    {l : ℝ → X} (hl : IsMetricLine l)
    (hnhd : ∀ x : X, _root_.Metric.infDist x (Set.range l) < C) :
    ∃ f : X → ℝ, Continuous f ∧ ∀ x₁ x₂ : X, f x₁ = f x₂ → dist x₁ x₂ ≤ 7 * C := by
  classical
  have hC : 0 < C := _root_.Metric.infDist_nonneg.trans_lt (hnhd (l 0))
  let B : Set X := _root_.Metric.closedBall (l 0) (3 * C)
  let Ppos : Set X := {x : X | (metricProj (Set.range l) x ∩ (l '' Set.Ici 0)).Nonempty}
  let Pneg : Set X := {x : X | (metricProj (Set.range l) x ∩ (l '' Set.Iic 0)).Nonempty}
  have hIic_eq : l '' Set.Iic 0 = (fun t ↦ l (-t)) '' Set.Ici 0 := by
    ext y; exact ⟨fun ⟨t, ht, hy⟩ ↦ ⟨-t, Set.mem_Ici.2 (neg_nonneg.2 (Set.mem_Iic.1 ht)),
        by simpa using hy⟩,
      fun ⟨t, ht, hy⟩ ↦ ⟨-t, Set.mem_Iic.2 (neg_nonpos.2 (Set.mem_Ici.1 ht)), hy⟩⟩
  have hPpos_cl : IsClosed Ppos :=
    isClosed_setOf_nonempty_metricProj_inter hl.isMetricRay.isClosed_image hl.isClosed_range
  have hPneg_cl : IsClosed Pneg := by
    rw [show Pneg =
        {x : X | (metricProj (Set.range l) x ∩ ((fun t ↦ l (-t)) '' Set.Ici 0)).Nonempty}
      from by simp only [Pneg, hIic_eq]]
    exact isClosed_setOf_nonempty_metricProj_inter hl.reverse.isMetricRay.isClosed_image
      hl.isClosed_range
  have hcover : Ppos ∪ Pneg = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_univ, iff_true]
    obtain ⟨_, hy⟩ := hl.nonempty_metricProj x
    obtain ⟨t, rfl⟩ := (mem_metricProj_iff.1 hy).1
    rcases le_total 0 t with ht | ht
    · exact Or.inl ⟨l t, hy, t, ht, rfl⟩
    · exact Or.inr ⟨l t, hy, t, ht, rfl⟩
  have hinter_B : ∀ x ∈ Ppos ∩ Pneg, x ∈ B := by
    rintro x ⟨⟨_, hy₁, s₁, hs₁, rfl⟩, ⟨_, hy₂, s₂, hs₂, heq⟩⟩
    have hs₁' : 0 ≤ s₁ := Set.mem_Ici.1 hs₁
    have hs₂' : s₂ ≤ 0 := Set.mem_Iic.1 hs₂
    have hd₁ : dist x (l s₁) < C := (dist_eq_infDist_of_mem_metricProj hy₁).trans_lt (hnhd x)
    have hd₂ : dist x (l s₂) < C :=
      (heq ▸ dist_eq_infDist_of_mem_metricProj hy₂).trans_lt (hnhd x)
    have hd12 : s₁ - s₂ < 2 * C := by
      have heq_abs : |s₁ - s₂| = s₁ - s₂ := abs_of_nonneg (by linarith)
      rw [← heq_abs, ← Real.dist_eq, ← hl.isometry.dist_eq]
      linarith [dist_triangle (l s₁) x (l s₂), dist_comm (l s₁) x]
    have hxB : dist x (l 0) ≤ 3 * C := by
      have hs1_lt : s₁ < 2 * C := by linarith
      have hd0 : dist (l s₁) (l 0) = s₁ := by
        rw [hl.isometry.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hs₁']
      linarith [dist_triangle x (l s₁) (l 0)]
    exact _root_.Metric.mem_closedBall.2 hxB
  let f : X → ℝ := fun x ↦
    if x ∈ Ppos then _root_.Metric.infDist x B else -_root_.Metric.infDist x B
  have hf_cont : Continuous f := by
    have h1 : ContinuousOn f Ppos :=
      (_root_.Metric.continuous_infDist_pt B).continuousOn.congr fun x hx ↦ by simp [f, hx]
    have h2 : ContinuousOn f Pneg :=
      (_root_.Metric.continuous_infDist_pt B).neg.continuousOn.congr fun x hx ↦ by
        dsimp only [f]
        split_ifs with hpos
        · rw [Pi.neg_apply, _root_.Metric.infDist_zero_of_mem (hinter_B x ⟨hpos, hx⟩), neg_zero]
        · rfl
    rw [← continuousOn_univ, ← hcover]
    exact h1.union_of_isClosed h2 hPpos_cl hPneg_cl
  refine ⟨f, hf_cont, fun x₁ x₂ hfx ↦ ?_⟩
  rcases lt_trichotomy (f x₁) 0 with hlt | heq0 | hgt
  · have hx₁ : x₁ ∉ Ppos := fun h ↦ by
      have : 0 ≤ f x₁ := by simpa [f, h] using _root_.Metric.infDist_nonneg
      linarith
    have hx₂ : x₂ ∉ Ppos := fun h ↦ by
      have : 0 ≤ f x₂ := by simpa [f, h] using _root_.Metric.infDist_nonneg
      linarith [hfx]
    have hp₁ := (Set.mem_union _ _ _).1 (hcover ▸ Set.mem_univ x₁) |>.resolve_left hx₁
    have hp₂ := (Set.mem_union _ _ _).1 (hcover ▸ Set.mem_univ x₂) |>.resolve_left hx₂
    obtain ⟨_, hy₁, t₁, ht₁, heq₁⟩ := hp₁
    obtain ⟨_, hy₂, t₂, ht₂, heq₂⟩ := hp₂
    have hinf_eq : _root_.Metric.infDist x₁ B = _root_.Metric.infDist x₂ B := by
      have := hfx; simp only [f, hx₁, hx₂, ↓reduceIte, neg_inj] at this; exact this
    have hrev_range : Set.range (fun t ↦ l (-t)) = Set.range l := by
      ext y; exact ⟨fun ⟨t, h⟩ ↦ ⟨-t, h⟩, fun ⟨t, h⟩ ↦ ⟨-t, by simpa using h⟩⟩
    exact isMetricLine_half_fiber_le hl.reverse (by simpa [hrev_range] using hnhd)
      (by simpa using hinf_eq) (neg_nonneg.2 ht₁) (neg_nonneg.2 ht₂)
      (by simpa [hrev_range, ← heq₁] using hy₁) (by simpa [hrev_range, ← heq₂] using hy₂)
  · have hB : ∀ x : X, f x = 0 → x ∈ B := fun x hx ↦ by
      apply mem_closedBall_of_infDist_eq_zero (by positivity)
      dsimp only [f] at hx
      split_ifs at hx <;> linarith
    have h1 : dist x₁ (l 0) ≤ 3 * C := _root_.Metric.mem_closedBall.1 (hB x₁ heq0)
    have h2 : dist x₂ (l 0) ≤ 3 * C := _root_.Metric.mem_closedBall.1 (hB x₂ (hfx.symm.trans heq0))
    linarith [dist_triangle x₁ (l 0) x₂, dist_comm (l 0) x₂, hC]
  · have hpos : ∀ x : X, 0 < f x → x ∈ Ppos := fun x hx ↦ by
      by_contra hn
      have : f x ≤ 0 := by simpa [f, hn] using neg_nonpos.2 _root_.Metric.infDist_nonneg
      linarith
    obtain ⟨_, hy₁, t₁, ht₁, heq₁⟩ := hpos x₁ hgt
    obtain ⟨_, hy₂, t₂, ht₂, heq₂⟩ := hpos x₂ (hfx ▸ hgt)
    have hinf_eq : _root_.Metric.infDist x₁ B = _root_.Metric.infDist x₂ B := by
      have := hfx; simp only [f, hpos x₁ hgt, hpos x₂ (hfx ▸ hgt), ↓reduceIte] at this; exact this
    exact isMetricLine_half_fiber_le hl hnhd hinf_eq ht₁ ht₂
      (heq₁ ▸ hy₁) (heq₂ ▸ hy₂)

private lemma addCircle_coe_eq_coe_of_Icc {p u v : ℝ} (hp : 0 < p) (hu0 : 0 ≤ u) (hu : u ≤ p)
    (hv0 : 0 ≤ v) (hv : v ≤ p) (heq : (u : AddCircle p) = (v : AddCircle p)) :
    u = v ∨ (u = 0 ∧ v = p) ∨ (u = p ∧ v = 0) := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at heq
  obtain ⟨m, hm⟩ := heq
  have h1 : (m : ℝ) * p = v - u := by simpa [zsmul_eq_mul, neg_add_eq_sub] using hm
  rcases le_or_gt m (-1) with hm1 | hm1
  · have : (m : ℝ) * p ≤ -p := by nlinarith [show (m : ℝ) ≤ -1 by exact_mod_cast hm1]
    exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
  · rcases le_or_gt 1 m with hm2 | _
    · have : p ≤ (m : ℝ) * p := by nlinarith [show (1 : ℝ) ≤ m by exact_mod_cast hm2]
      exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    · have hm0 : m = 0 := by omega
      rw [hm0, Int.cast_zero, zero_mul] at h1
      exact Or.inl (by linarith)

private lemma addCircle_arc_fiber_le {C P : ℝ} (hP_pos : 0 < P)
    {φ : AddCircle P → X} (hφ : Isometry φ)
    (hnhd : ∀ x : X, _root_.Metric.infDist x (Set.range φ) < C) {x y : X}
    (hinf : _root_.Metric.infDist x (_root_.Metric.closedBall (φ 0) (3 * C)) =
      _root_.Metric.infDist y (_root_.Metric.closedBall (φ 0) (3 * C)))
    {tx ty : ℝ} (htx : tx ∈ Set.Icc 0 (P / 2)) (hty : ty ∈ Set.Icc 0 (P / 2))
    (hpx : φ (tx : AddCircle P) ∈ metricProj (Set.range φ) x)
    (hpy : φ (ty : AddCircle P) ∈ metricProj (Set.range φ) y) :
    dist x y ≤ 16 * C := by
  have hC : 0 < C := _root_.Metric.infDist_nonneg.trans_lt (hnhd x)
  have hb₁ := infDist_closedBall_bounds (φ 0) x (by positivity : 0 ≤ 3 * C)
  have hb₂ := infDist_closedBall_bounds (φ 0) y (by positivity : 0 ≤ 3 * C)
  have hdx : dist x (φ (tx : AddCircle P)) < C :=
    (dist_eq_infDist_of_mem_metricProj hpx).trans_lt (hnhd x)
  have hdy : dist y (φ (ty : AddCircle P)) < C :=
    (dist_eq_infDist_of_mem_metricProj hpy).trans_lt (hnhd y)
  have h0x : dist (φ (tx : AddCircle P)) (φ 0) = tx := by
    rw [hφ.dist_eq, dist_eq_norm, sub_zero, (AddCircle.norm_coe_eq_abs_iff P hP_pos.ne').2
      (by rw [abs_of_pos hP_pos, abs_of_nonneg htx.1]; exact htx.2), abs_of_nonneg htx.1]
  have h0y : dist (φ (ty : AddCircle P)) (φ 0) = ty := by
    rw [hφ.dist_eq, dist_eq_norm, sub_zero, (AddCircle.norm_coe_eq_abs_iff P hP_pos.ne').2
      (by rw [abs_of_pos hP_pos, abs_of_nonneg hty.1]; exact hty.2), abs_of_nonneg hty.1]
  have hax : |tx - dist x (φ 0)| < C := by
    rw [← h0x]; exact (abs_dist_sub_le _ _ _).trans_lt (by rwa [dist_comm])
  have hay : |ty - dist y (φ 0)| < C := by
    rw [← h0y]; exact (abs_dist_sub_le _ _ _).trans_lt (by rwa [dist_comm])
  have hdd : |dist x (φ 0) - dist y (φ 0)| ≤ 3 * C :=
    abs_le.2 ⟨by linarith [hb₁.1, hb₂.2, hinf], by linarith [hb₁.2, hb₂.1, hinf]⟩
  have htxy : dist (φ (tx : AddCircle P)) (φ (ty : AddCircle P)) < 5 * C := by
    have hle : |tx - ty| < 5 * C := abs_lt.2
      ⟨by linarith [(abs_lt.1 hax).1, (abs_lt.1 hay).2, (abs_le.1 hdd).2],
       by linarith [(abs_lt.1 hax).2, (abs_lt.1 hay).1, (abs_le.1 hdd).1]⟩
    rw [hφ.dist_eq, dist_eq_norm, ← QuotientAddGroup.mk_sub,
      (AddCircle.norm_coe_eq_abs_iff P hP_pos.ne').2
      (by rw [abs_of_pos hP_pos]; exact abs_le.2 ⟨by linarith [htx.1, hty.2],
        by linarith [htx.2, hty.1]⟩)]
    exact hle
  linarith [dist_triangle x (φ (tx : AddCircle P)) y,
    dist_triangle (φ (tx : AddCircle P)) (φ (ty : AddCircle P)) y,
    dist_comm y (φ (ty : AddCircle P)), hC]

/-- A $C$-neighborhood approximation by an isometric circle `AddCircle P` (`0 < P`) yields a
continuous map to `ℝ` or `AddCircle r` (`0 < r`) with all fibers of diameter at most `16 * C`. -/
theorem exists_continuous_oneManifold_diam_le_of_isometry_addCircle_nhd
    {C P : ℝ} (hP : 0 < P) {φ : AddCircle P → X}
    (hφ : Isometry φ) (hnhd : ∀ x : X, _root_.Metric.infDist x (Set.range φ) < C) :
    (∃ f : X → ℝ, Continuous f ∧ ∀ x₁ x₂ : X, f x₁ = f x₂ → dist x₁ x₂ ≤ 16 * C) ∨
      (∃ r : ℝ, 0 < r ∧ ∃ f : X → AddCircle r, Continuous f ∧
        ∀ x₁ x₂ : X, f x₁ = f x₂ → dist x₁ x₂ ≤ 16 * C) := by
  classical
  have hC : 0 < C := _root_.Metric.infDist_nonneg.trans_lt (hnhd (φ 0))
  have _ : Fact (0 < P) := ⟨hP⟩
  rcases le_or_gt P (12 * C) with hsmall | hlarge
  · refine Or.inl ⟨fun _ ↦ (0 : ℝ), continuous_const, fun x₁ x₂ _ ↦ ?_⟩
    obtain ⟨_, hy₁⟩ :=
      nonempty_metricProj_of_isCompact (isCompact_range hφ.continuous) (Set.range_nonempty φ) x₁
    obtain ⟨z₁, rfl⟩ := (mem_metricProj_iff.1 hy₁).1
    obtain ⟨_, hy₂⟩ :=
      nonempty_metricProj_of_isCompact (isCompact_range hφ.continuous) (Set.range_nonempty φ) x₂
    obtain ⟨z₂, rfl⟩ := (mem_metricProj_iff.1 hy₂).1
    have hd₁ : dist x₁ (φ z₁) < C :=
      (dist_eq_infDist_of_mem_metricProj hy₁).trans_lt (hnhd x₁)
    have hd₂ : dist x₂ (φ z₂) < C :=
      (dist_eq_infDist_of_mem_metricProj hy₂).trans_lt (hnhd x₂)
    have hdz : dist (φ z₁) (φ z₂) ≤ P / 2 := by
      rw [hφ.dist_eq, dist_eq_norm]
      simpa [abs_of_pos hP] using AddCircle.norm_le_half_period P hP.ne' (x := z₁ - z₂)
    linarith [dist_triangle x₁ (φ z₁) x₂, dist_triangle (φ z₁) (φ z₂) x₂,
      dist_comm x₂ (φ z₂), hsmall, hC]
  · refine Or.inr ⟨2 * (P / 2 - 6 * C), by linarith, ?_⟩
    set A : ℝ := P / 2 - 6 * C
    have hA_pos : 0 < A := by dsimp [A]; linarith
    let c₁ : AddCircle P := (0 : AddCircle P)
    let c₂ : AddCircle P := ((P / 2 : ℝ) : AddCircle P)
    let B₁ : Set X := _root_.Metric.closedBall (φ c₁) (3 * C)
    let B₂ : Set X := _root_.Metric.closedBall (φ c₂) (3 * C)
    have hdist_c : dist (φ c₁) (φ c₂) = P / 2 := by
      rw [hφ.dist_eq, dist_comm, dist_eq_norm, show c₂ - c₁ = ((P / 2 : ℝ) : AddCircle P) by
        simp [c₁, c₂]]
      rw [(AddCircle.norm_coe_eq_abs_iff P hP.ne').2
        (by rw [abs_of_pos hP, abs_of_pos (half_pos hP)]), abs_of_pos (half_pos hP)]
    have hsep_B : ∀ u ∈ B₁, ∀ v ∈ B₂, A ≤ dist u v := fun u hu v hv ↦ by
      have hu' : dist u (φ c₁) ≤ 3 * C := _root_.Metric.mem_closedBall.1 hu
      have hv' : dist v (φ c₂) ≤ 3 * C := _root_.Metric.mem_closedBall.1 hv
      dsimp [A]
      linarith [dist_triangle (φ c₁) u (φ c₂), dist_triangle u v (φ c₂), dist_comm u (φ c₁)]
    let coeP : ℝ → AddCircle P := ((↑) : ℝ → AddCircle P)
    let arc₁ : Set X := (φ ∘ coeP) '' Set.Icc 0 (P / 2)
    let arc₂ : Set X := (φ ∘ coeP) '' Set.Icc (P / 2) P
    have harc₁_cmp : IsCompact arc₁ :=
      isCompact_Icc.image (hφ.continuous.comp (by fun_prop : Continuous coeP))
    have harc₂_cmp : IsCompact arc₂ :=
      isCompact_Icc.image (hφ.continuous.comp (by fun_prop : Continuous coeP))
    have hrange_eq : arc₁ ∪ arc₂ = Set.range φ := by
      refine Set.Subset.antisymm (Set.union_subset
        ((Set.image_subset_range _ _).trans (by rintro _ ⟨t, rfl⟩; exact ⟨coeP t, rfl⟩))
        ((Set.image_subset_range _ _).trans (by rintro _ ⟨t, rfl⟩; exact ⟨coeP t, rfl⟩))) ?_
      rintro _ ⟨z, rfl⟩
      set t : ℝ := (AddCircle.equivIco P 0 z : ℝ)
      have ht : t ∈ Set.Ico 0 P := by simpa using (AddCircle.equivIco P 0 z).2
      have htz : (t : AddCircle P) = z := AddCircle.coe_equivIco
      rcases le_or_gt t (P / 2) with hhalf | hhalf
      · exact Or.inl ⟨t, ⟨ht.1, hhalf⟩, by simp [coeP, htz]⟩
      · exact Or.inr ⟨t, ⟨hhalf.le, ht.2.le⟩, by simp [coeP, htz]⟩
    let Q₁ : Set X := {x : X | (metricProj (Set.range φ) x ∩ arc₁).Nonempty}
    let Q₂ : Set X := {x : X | (metricProj (Set.range φ) x ∩ arc₂).Nonempty}
    have hQ₁_cl : IsClosed Q₁ := isClosed_setOf_nonempty_metricProj_inter_of_isCompact harc₁_cmp
      (hrange_eq ▸ Set.subset_union_left)
    have hQ₂_cl : IsClosed Q₂ := isClosed_setOf_nonempty_metricProj_inter_of_isCompact harc₂_cmp
      (hrange_eq ▸ Set.subset_union_right)
    have hQ_cover : Q₁ ∪ Q₂ = Set.univ := by
      ext x; simp only [Set.mem_union, Set.mem_univ, iff_true]
      obtain ⟨y, hy⟩ :=
        nonempty_metricProj_of_isCompact (isCompact_range hφ.continuous) (Set.range_nonempty φ) x
      have hy' : y ∈ arc₁ ∪ arc₂ := hrange_eq ▸ (mem_metricProj_iff.1 hy).1
      rcases hy' with h1 | h2
      · exact Or.inl ⟨y, hy, h1⟩
      · exact Or.inr ⟨y, hy, h2⟩
    have hinter_B : ∀ x ∈ Q₁ ∩ Q₂, x ∈ B₁ ∪ B₂ := by
      rintro x ⟨⟨_, hy₁, t₁, ht₁, heq₁⟩, ⟨_, hy₂, t₂, ht₂, heq₂⟩⟩
      have hy₁' : φ (t₁ : AddCircle P) ∈ metricProj (Set.range φ) x := by
        rw [← heq₁] at hy₁; exact hy₁
      have hy₂' : φ (t₂ : AddCircle P) ∈ metricProj (Set.range φ) x := by
        rw [← heq₂] at hy₂; exact hy₂
      have h1 : dist x (φ (t₁ : AddCircle P)) < C :=
        (dist_eq_infDist_of_mem_metricProj hy₁').trans_lt (hnhd x)
      have h2 : dist x (φ (t₂ : AddCircle P)) < C :=
        (dist_eq_infDist_of_mem_metricProj hy₂').trans_lt (hnhd x)
      have hd12 : dist (φ (t₁ : AddCircle P)) (φ (t₂ : AddCircle P)) < 2 * C := by
        linarith [dist_triangle (φ (t₁ : AddCircle P)) x (φ (t₂ : AddCircle P)),
          dist_comm (φ (t₁ : AddCircle P)) x]
      rw [hφ.dist_eq, dist_eq_norm, ← QuotientAddGroup.mk_sub] at hd12
      rcases le_or_gt (t₂ - t₁) (P / 2) with hdiff | hdiff
      · have hnorm : ‖((t₁ - t₂ : ℝ) : AddCircle P)‖ = t₂ - t₁ := by
          rw [(AddCircle.norm_coe_eq_abs_iff P hP.ne').2
            (by rw [abs_of_pos hP, abs_of_nonpos (by linarith [ht₁.2, ht₂.1])]; linarith),
            abs_of_nonpos (by linarith [ht₁.2, ht₂.1]), neg_sub]
        rw [hnorm] at hd12
        have hd₂ : dist (φ (t₁ : AddCircle P)) (φ c₂) < 2 * C := by
          rw [hφ.dist_eq, dist_eq_norm, show (t₁ : AddCircle P) - c₂ =
            ((t₁ - P / 2 : ℝ) : AddCircle P) by simp [c₂],
            (AddCircle.norm_coe_eq_abs_iff P hP.ne').2
              (by rw [abs_of_pos hP, abs_of_nonpos (by linarith [ht₁.2])]; linarith [ht₁.1]),
            abs_of_nonpos (by linarith [ht₁.2]), neg_sub]
          linarith [ht₂.1]
        exact Or.inr (_root_.Metric.mem_closedBall.2
          (by linarith [dist_triangle x (φ (t₁ : AddCircle P)) (φ c₂)]))
      · have hsub_eq : ((t₁ - t₂ : ℝ) : AddCircle P) = ((P - (t₂ - t₁) : ℝ) : AddCircle P) := by
          rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]; exact ⟨1, by ring⟩
        have hnorm : ‖((t₁ - t₂ : ℝ) : AddCircle P)‖ = P - (t₂ - t₁) := by
          rw [hsub_eq, (AddCircle.norm_coe_eq_abs_iff P hP.ne').2
            (by rw [abs_of_pos hP, abs_of_nonneg (by linarith [ht₁.1, ht₂.2])]; linarith),
            abs_of_nonneg (by linarith [ht₁.1, ht₂.2])]
        rw [hnorm] at hd12
        have hd₁ : dist (φ (t₁ : AddCircle P)) (φ c₁) < 2 * C := by
          rw [hφ.dist_eq, dist_eq_norm, sub_zero, (AddCircle.norm_coe_eq_abs_iff P hP.ne').2
            (by rw [abs_of_pos hP, abs_of_nonneg ht₁.1]; exact ht₁.2), abs_of_nonneg ht₁.1]
          linarith [ht₂.2]
        exact Or.inl (_root_.Metric.mem_closedBall.2
          (by linarith [dist_triangle x (φ (t₁ : AddCircle P)) (φ c₁)]))
    let f : X → AddCircle (2 * A) := fun x ↦
      if x ∈ Q₁ then ((min (_root_.Metric.infDist x B₁) A : ℝ) : AddCircle (2 * A))
      else ((A + min (_root_.Metric.infDist x B₂) A : ℝ) : AddCircle (2 * A))
    have hcoe_2A : Continuous ((↑) : ℝ → AddCircle (2 * A)) := by fun_prop
    have hf_cont : Continuous f := by
      have h1 : ContinuousOn f Q₁ :=
        (hcoe_2A.comp ((_root_.Metric.continuous_infDist_pt B₁).min
          (continuous_const : Continuous fun _ : X ↦ A))).continuousOn.congr
          fun x hx ↦ by simp only [f, hx, ↓reduceIte, Function.comp_apply]
      have h2 : ContinuousOn f Q₂ :=
        (hcoe_2A.comp ((continuous_const : Continuous fun _ : X ↦ A).add
          ((_root_.Metric.continuous_infDist_pt B₂).min
            (continuous_const : Continuous fun _ : X ↦ A)))).continuousOn.congr
          fun x hx ↦ by
            dsimp only [f, Function.comp_apply, Pi.add_apply]
            split_ifs with hq1
            · rcases hinter_B x ⟨hq1, hx⟩ with hb1 | hb2
              · have h0 : _root_.Metric.infDist x B₁ = 0 := _root_.Metric.infDist_zero_of_mem hb1
                have hA2 : A ≤ _root_.Metric.infDist x B₂ := (_root_.Metric.le_infDist ⟨φ c₂,
                  _root_.Metric.mem_closedBall_self (by positivity)⟩).2 fun v hv ↦ by
                  simpa [dist_comm] using hsep_B x hb1 v hv
                rw [h0, min_eq_left hA_pos.le, min_eq_right hA2]
                rw [show ((A + A : ℝ) : AddCircle (2 * A)) = ((2 * A : ℝ) : AddCircle (2 * A))
                  by ring_nf]
                rw [eq_comm, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
                exact ⟨-1, by norm_num⟩
              · have h0 : _root_.Metric.infDist x B₂ = 0 := _root_.Metric.infDist_zero_of_mem hb2
                have hA1 : A ≤ _root_.Metric.infDist x B₁ := (_root_.Metric.le_infDist ⟨φ c₁,
                  _root_.Metric.mem_closedBall_self (by positivity)⟩).2 fun u hu ↦ by
                  simpa [dist_comm] using hsep_B u hu x hb2
                rw [h0, min_eq_left hA_pos.le, add_zero, min_eq_right hA1]
            · rfl
      rw [← continuousOn_univ, ← hQ_cover]
      exact h1.union_of_isClosed h2 hQ₁_cl hQ₂_cl
    refine ⟨f, hf_cont, fun x₁ x₂ hfx ↦ ?_⟩
    have hdist_arc₁ : ∀ x ∈ Q₁, ∀ y ∈ Q₁,
        _root_.Metric.infDist x B₁ = _root_.Metric.infDist y B₁ → dist x y ≤ 16 * C :=
      fun x ⟨_, hyx, tx, htx, heqx⟩ y ⟨_, hyy, ty, hty, heqy⟩ hinf ↦
        addCircle_arc_fiber_le hP hφ hnhd hinf htx hty
          (by rw [← heqx] at hyx; exact hyx) (by rw [← heqy] at hyy; exact hyy)
    have hdist_arc₂ : ∀ x ∈ Q₂, ∀ y ∈ Q₂,
        _root_.Metric.infDist x B₂ = _root_.Metric.infDist y B₂ → dist x y ≤ 16 * C :=
      fun x ⟨_, hyx, tx, htx, heqx⟩ y ⟨_, hyy, ty, hty, heqy⟩ hinf ↦ by
        let ψ : AddCircle P → X := fun z ↦ φ (z + c₂)
        have hψ : Isometry ψ := hφ.comp (isometry_add_right c₂)
        have hrange_ψ : Set.range ψ = Set.range φ := by
          ext z; exact ⟨fun ⟨w, hw⟩ ↦ ⟨w + c₂, hw⟩, fun ⟨w, hw⟩ ↦ ⟨w - c₂, by simp [ψ, hw]⟩⟩
        have hψ0 : ψ 0 = φ c₂ := by simp [ψ]
        have htx' : tx - P / 2 ∈ Set.Icc 0 (P / 2) := ⟨by linarith [htx.1], by linarith [htx.2]⟩
        have hty' : ty - P / 2 ∈ Set.Icc 0 (P / 2) := ⟨by linarith [hty.1], by linarith [hty.2]⟩
        have hpx' : ψ ((tx - P / 2 : ℝ) : AddCircle P) ∈ metricProj (Set.range ψ) x := by
          rw [hrange_ψ]
          have : ψ ((tx - P / 2 : ℝ) : AddCircle P) = (φ ∘ coeP) tx := by
            simp [ψ, c₂, coeP, QuotientAddGroup.mk_sub, sub_add_cancel]
          rw [this, heqx]; exact hyx
        have hpy' : ψ ((ty - P / 2 : ℝ) : AddCircle P) ∈ metricProj (Set.range ψ) y := by
          rw [hrange_ψ]
          have : ψ ((ty - P / 2 : ℝ) : AddCircle P) = (φ ∘ coeP) ty := by
            simp [ψ, c₂, coeP, QuotientAddGroup.mk_sub, sub_add_cancel]
          rw [this, heqy]; exact hyy
        exact addCircle_arc_fiber_le hP hψ (by simpa [hrange_ψ] using hnhd)
          (by simpa [hψ0] using hinf) htx' hty' hpx' hpy'
    let val : X → ℝ := fun x ↦
      if x ∈ Q₁ then min (_root_.Metric.infDist x B₁) A
      else A + min (_root_.Metric.infDist x B₂) A
    have hval_range : ∀ x : X, val x ∈ Set.Icc 0 (2 * A) := fun x ↦ by
      dsimp only [val]; split_ifs
      · exact ⟨le_min _root_.Metric.infDist_nonneg hA_pos.le,
          (min_le_right _ _).trans (by linarith)⟩
      · exact ⟨add_nonneg hA_pos.le (le_min _root_.Metric.infDist_nonneg hA_pos.le),
          by linarith [min_le_right (_root_.Metric.infDist x B₂) A]⟩
    have hf_val : ∀ x : X, f x = ((val x : ℝ) : AddCircle (2 * A)) := fun x ↦ by
      dsimp only [f, val]; split_ifs <;> rfl
    have heq_val := addCircle_coe_eq_coe_of_Icc (by linarith : 0 < 2 * A) (hval_range x₁).1
      (hval_range x₁).2 (hval_range x₂).1 (hval_range x₂).2 (by rw [← hf_val, ← hf_val, hfx])
    have hzero_ball : ∀ x : X, (val x = 0 ∨ val x = 2 * A) → dist x (φ c₁) < 8 * C := by
      intro x hx
      dsimp only [val] at hx
      split_ifs at hx with hq1
      · have hm0 : min (_root_.Metric.infDist x B₁) A = 0 := hx.elim id fun h2A ↦ by
          linarith [min_le_right (_root_.Metric.infDist x B₁) A]
        have hinf0 : _root_.Metric.infDist x B₁ = 0 := by
          rcases min_cases (_root_.Metric.infDist x B₁) A with h | h
          · exact h.1 ▸ hm0
          · linarith
        have hxB : x ∈ B₁ := mem_closedBall_of_infDist_eq_zero (by positivity) hinf0
        linarith [_root_.Metric.mem_closedBall.1 hxB, hC]
      · have hq2 := (Set.mem_union _ _ _).1 (hQ_cover ▸ Set.mem_univ x) |>.resolve_left hq1
        have hmin_ge : 0 ≤ min (_root_.Metric.infDist x B₂) A :=
          le_min _root_.Metric.infDist_nonneg hA_pos.le
        have hmA : min (_root_.Metric.infDist x B₂) A = A := hx.elim
          (fun h0 ↦ by exfalso; linarith)
          (fun h2A ↦ by linarith)
        have hA_le : A ≤ _root_.Metric.infDist x B₂ := min_eq_right_iff.1 hmA
        obtain ⟨_, hyx, tx, htx, heqx⟩ := hq2
        have hyx' : φ (tx : AddCircle P) ∈ metricProj (Set.range φ) x := by
          rw [← heqx] at hyx; exact hyx
        have hdx : dist x (φ (tx : AddCircle P)) < C :=
          (dist_eq_infDist_of_mem_metricProj hyx').trans_lt (hnhd x)
        have hdx_c2 : A ≤ dist x (φ c₂) :=
          hA_le.trans (_root_.Metric.infDist_le_dist_of_mem
            (_root_.Metric.mem_closedBall_self (by positivity)))
        have htx_c2 : dist (φ (tx : AddCircle P)) (φ c₂) = tx - P / 2 := by
          rw [hφ.dist_eq, dist_eq_norm, show (tx : AddCircle P) - c₂ =
            ((tx - P / 2 : ℝ) : AddCircle P) by simp [c₂],
            (AddCircle.norm_coe_eq_abs_iff P hP.ne').2
            (by rw [abs_of_pos hP, abs_of_nonneg (by linarith [htx.1])]; linarith [htx.2]),
            abs_of_nonneg (by linarith [htx.1])]
        have htx_c1 : dist (φ (tx : AddCircle P)) (φ c₁) = P - tx := by
          rw [hφ.dist_eq, dist_eq_norm, sub_zero,
            show (tx : AddCircle P) = ((tx - P : ℝ) : AddCircle P) by
              rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]; exact ⟨-1, by ring⟩,
            (AddCircle.norm_coe_eq_abs_iff P hP.ne').2
            (by rw [abs_of_pos hP, abs_of_nonpos (by linarith [htx.2])]; linarith [htx.1]),
            abs_of_nonpos (by linarith [htx.2]), neg_sub]
        have htx_big : P - tx < 7 * C := by
          dsimp [A] at hdx_c2; linarith [dist_triangle x (φ (tx : AddCircle P)) (φ c₂)]
        linarith [dist_triangle x (φ (tx : AddCircle P)) (φ c₁)]
    have hA_ball : ∀ x : X, val x = A → dist x (φ c₂) < 8 * C := fun x hx ↦ by
      dsimp only [val] at hx
      split_ifs at hx with hq1
      · have hA_le : A ≤ _root_.Metric.infDist x B₁ := min_eq_right_iff.1 hx
        obtain ⟨_, hyx, tx, htx, heqx⟩ := hq1
        have hyx' : φ (tx : AddCircle P) ∈ metricProj (Set.range φ) x := by
          rw [← heqx] at hyx; exact hyx
        have hdx : dist x (φ (tx : AddCircle P)) < C :=
          (dist_eq_infDist_of_mem_metricProj hyx').trans_lt (hnhd x)
        have hdx_c1 : A ≤ dist x (φ c₁) :=
          hA_le.trans (_root_.Metric.infDist_le_dist_of_mem
            (_root_.Metric.mem_closedBall_self (by positivity)))
        have htx_c1 : dist (φ (tx : AddCircle P)) (φ c₁) = tx := by
          rw [hφ.dist_eq, dist_eq_norm, sub_zero, (AddCircle.norm_coe_eq_abs_iff P hP.ne').2
            (by rw [abs_of_pos hP, abs_of_nonneg htx.1]; exact htx.2), abs_of_nonneg htx.1]
        have htx_c2 : dist (φ (tx : AddCircle P)) (φ c₂) = P / 2 - tx := by
          rw [hφ.dist_eq, dist_eq_norm, show (tx : AddCircle P) - c₂ =
            ((tx - P / 2 : ℝ) : AddCircle P) by simp [c₂],
            (AddCircle.norm_coe_eq_abs_iff P hP.ne').2
            (by rw [abs_of_pos hP, abs_of_nonpos (by linarith [htx.2])]; linarith [htx.1]),
            abs_of_nonpos (by linarith [htx.2]), neg_sub]
        have htx_big : P / 2 - tx < 7 * C := by
          dsimp [A] at hdx_c1; linarith [dist_triangle x (φ (tx : AddCircle P)) (φ c₁)]
        linarith [dist_triangle x (φ (tx : AddCircle P)) (φ c₂)]
      · have hm0 : min (_root_.Metric.infDist x B₂) A = 0 := by linarith
        have hinf0 : _root_.Metric.infDist x B₂ = 0 := by
          rcases min_cases (_root_.Metric.infDist x B₂) A with h | h
          · exact h.1 ▸ hm0
          · linarith
        have hxB : x ∈ B₂ := mem_closedBall_of_infDist_eq_zero (by positivity) hinf0
        linarith [_root_.Metric.mem_closedBall.1 hxB, hC]
    rcases heq_val with heq | ⟨h0₁, h2₁⟩ | ⟨h2₁, h0₂⟩
    · by_cases h1 : val x₁ = 0 ∨ val x₁ = 2 * A
      · have d1 := hzero_ball x₁ h1
        have d2 := hzero_ball x₂ (by rwa [← heq])
        linarith [dist_triangle x₁ (φ c₁) x₂, dist_comm (φ c₁) x₂]
      · push Not at h1
        by_cases hA1 : val x₁ = A
        · have d1 := hA_ball x₁ hA1
          have d2 := hA_ball x₂ (heq.symm.trans hA1)
          linarith [dist_triangle x₁ (φ c₂) x₂, dist_comm (φ c₂) x₂]
        · rcases lt_or_gt_of_ne hA1 with hlt | hgt
          · have hq₁ : x₁ ∈ Q₁ := by
              by_contra hn
              have : A ≤ val x₁ := by
                simp only [val, hn, ↓reduceIte]
                linarith [le_min (_root_.Metric.infDist_nonneg (x := x₁) (s := B₂)) hA_pos.le]
              linarith
            have hq₂ : x₂ ∈ Q₁ := by
              by_contra hn
              have : A ≤ val x₂ := by
                simp only [val, hn, ↓reduceIte]
                linarith [le_min (_root_.Metric.infDist_nonneg (x := x₂) (s := B₂)) hA_pos.le]
              linarith
            have hm1 : _root_.Metric.infDist x₁ B₁ < A := by
              have : val x₁ < A := hlt; simp only [val, hq₁, ↓reduceIte] at this
              exact (min_lt_iff.1 this).elim id fun h ↦ absurd h (lt_irrefl A)
            have hm2 : _root_.Metric.infDist x₂ B₁ < A := by
              have : val x₂ < A := heq ▸ hlt; simp only [val, hq₂, ↓reduceIte] at this
              exact (min_lt_iff.1 this).elim id fun h ↦ absurd h (lt_irrefl A)
            have hinf_eq : _root_.Metric.infDist x₁ B₁ = _root_.Metric.infDist x₂ B₁ := by
              have hv := heq; simp only [val, hq₁, hq₂, ↓reduceIte] at hv
              rwa [min_eq_left hm1.le, min_eq_left hm2.le] at hv
            exact hdist_arc₁ x₁ hq₁ x₂ hq₂ hinf_eq
          · have hnq₁ : x₁ ∉ Q₁ := fun hq ↦ by
              have : val x₁ ≤ A := by simp only [val, hq, ↓reduceIte]; exact min_le_right _ _
              linarith
            have hnq₂ : x₂ ∉ Q₁ := fun hq ↦ by
              have : val x₂ ≤ A := by simp only [val, hq, ↓reduceIte]; exact min_le_right _ _
              linarith
            have hq₁ := (Set.mem_union _ _ _).1 (hQ_cover ▸ Set.mem_univ x₁) |>.resolve_left hnq₁
            have hq₂ := (Set.mem_union _ _ _).1 (hQ_cover ▸ Set.mem_univ x₂) |>.resolve_left hnq₂
            have hm1 : _root_.Metric.infDist x₁ B₂ < A := by
              have hlt2A : val x₁ < 2 * A := lt_of_le_of_ne (hval_range x₁).2 h1.2
              simp only [val, hnq₁, ↓reduceIte] at hlt2A
              exact (min_lt_iff.1 (by linarith)).elim id fun h ↦ absurd h (lt_irrefl A)
            have hm2 : _root_.Metric.infDist x₂ B₂ < A := by
              have hlt2A : val x₂ < 2 * A := lt_of_le_of_ne (hval_range x₂).2 (heq ▸ h1.2)
              simp only [val, hnq₂, ↓reduceIte] at hlt2A
              exact (min_lt_iff.1 (by linarith)).elim id fun h ↦ absurd h (lt_irrefl A)
            have hinf_eq : _root_.Metric.infDist x₁ B₂ = _root_.Metric.infDist x₂ B₂ := by
              have hv := heq; simp only [val, hnq₁, hnq₂, ↓reduceIte] at hv
              have hv' :
                  min (_root_.Metric.infDist x₁ B₂) A = min (_root_.Metric.infDist x₂ B₂) A := by
                linarith
              rwa [min_eq_left hm1.le, min_eq_left hm2.le] at hv'
            exact hdist_arc₂ x₁ hq₁ x₂ hq₂ hinf_eq
    · have d1 := hzero_ball x₁ (Or.inl h0₁)
      have d2 := hzero_ball x₂ (Or.inr h2₁)
      linarith [dist_triangle x₁ (φ c₁) x₂, dist_comm (φ c₁) x₂]
    · have d1 := hzero_ball x₁ (Or.inr h2₁)
      have d2 := hzero_ball x₂ (Or.inl h0₂)
      linarith [dist_triangle x₁ (φ c₁) x₂, dist_comm (φ c₁) x₂]

end WidthEstimates

/-! ### Ends of thin metric spaces -/

section MetricEnds

variable {X : Type*} [MetricSpace X]

private lemma exists_nonneg_subset_closedBall {K : Set X} (hK : IsCompact K) (p : X) :
    ∃ M ≥ 0, K ⊆ _root_.Metric.closedBall p M := by
  rcases K.eq_empty_or_nonempty with hemp | _
  · exact ⟨0, le_rfl, hemp ▸ Set.empty_subset _⟩
  · obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall p
    exact ⟨max M 0, le_max_right _ _,
      hM.trans (_root_.Metric.closedBall_subset_closedBall (le_max_left _ _))⟩

private lemma joinedIn_ray_of_isMetricRay {r : ℝ → X} (hr : IsMetricRay r) {M t₁ t₂ : ℝ}
    (hM : 0 ≤ M) (ht₁ : M < t₁) (ht₂ : M < t₂) {K : Set X}
    (hK : K ⊆ _root_.Metric.closedBall (r 0) M) : JoinedIn Kᶜ (r t₁) (r t₂) := by
  let φ : ℝ → ℝ := fun u ↦ (1 - u) * t₁ + u * t₂
  have hφ_maps : Set.MapsTo φ (Set.Icc 0 1) (Set.Ici 0) := fun u hu ↦ by
    have : M < φ u := by
      rcases le_total t₁ t₂ with h | h <;> nlinarith [hu.1, hu.2]
    exact le_trans hM this.le
  refine JoinedIn.ofLine (hr.continuousOn.comp (by fun_prop) hφ_maps)
    (by simp [φ]) (by simp [φ]) ?_
  rintro _ ⟨u, hu, rfl⟩ hxK
  have hMu : M < φ u := by rcases le_total t₁ t₂ with h | h <;> nlinarith [hu.1, hu.2]
  have hd : dist (r (φ u)) (r 0) = φ u := by
    rw [hr.dist_eq (hφ_maps hu) le_rfl, sub_zero, abs_of_nonneg (hφ_maps hu)]
  exact absurd (hd ▸ _root_.Metric.mem_closedBall.1 (hK hxK)) (not_le.2 hMu)

private lemma exists_joinedIn_compl_ray [TauCeti.IsGeodesicSpace X] {r : ℝ → X}
    (hr : IsMetricRay r) {C M : ℝ} (hM : 0 ≤ M) {K : Set X}
    (hK : K ⊆ _root_.Metric.closedBall (r 0) M) {x : X}
    (hdist_x : M + 2 * max C 0 + 1 < dist x (r 0))
    (hnhd : _root_.Metric.infDist x (r '' Set.Ici 0) < C) :
    JoinedIn Kᶜ x (r (M + 1)) := by
  have hC_pos : 0 < C := lt_of_le_of_lt _root_.Metric.infDist_nonneg hnhd
  obtain ⟨_, ⟨t, ht0, rfl⟩, hxt⟩ :=
    (_root_.Metric.infDist_lt_iff ⟨r 0, Set.mem_image_of_mem r (Set.mem_Ici.2 le_rfl)⟩).1 hnhd
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x (r t)
  have hxγ : JoinedIn Kᶜ x (r t) := by
    refine JoinedIn.ofLine hγ.continuousOn hγ.source hγ.target ?_
    rintro _ ⟨u, hu, rfl⟩ hxK
    have hd_u : dist x (γ u) < C := by
      have := hγ.dist_eq 0 (left_mem_Icc.2 zero_le_one) u hu
      rw [zero_sub, abs_neg, abs_of_nonneg hu.1, hγ.source] at this
      calc dist x (γ u) = u * dist x (r t) := this
        _ ≤ dist x (r t) := mul_le_of_le_one_left (dist_nonneg (x := x) (y := r t)) hu.2
        _ < C := by linarith
    have hM_lt : M < dist (γ u) (r 0) := by
      have : max C 0 = C := max_eq_left hC_pos.le
      linarith [dist_triangle x (γ u) (r 0)]
    exact absurd (_root_.Metric.mem_closedBall.1 (hK hxK)) (not_le.2 hM_lt)
  have ht_gt : M < t := by
    have ht_eq : dist (r t) (r 0) = t := by
      rw [hr.dist_eq ht0 le_rfl, sub_zero, abs_of_nonneg ht0]
    have : max C 0 = C := max_eq_left hC_pos.le
    linarith [dist_triangle x (r t) (r 0), dist_comm x (r t)]
  exact hxγ.trans (joinedIn_ray_of_isMetricRay hr hM ht_gt (by linarith) hK)

/-- A proper geodesic space approximated within distance `C` by a metric ray is connected at
infinity (`TauCeti.ConnectedAtInfinity`). -/
theorem connectedAtInfinity_of_isMetricRay_nhd [ProperSpace X]
    [TauCeti.IsGeodesicSpace X] {C : ℝ} {r : ℝ → X}
    (hr : IsMetricRay r) (hnhd : ∀ x : X, _root_.Metric.infDist x (r '' Set.Ici 0) < C) :
    TauCeti.ConnectedAtInfinity X := by
  rw [TauCeti.connectedAtInfinity_iff]
  intro K hK
  obtain ⟨M, hM0, hKM⟩ := exists_nonneg_subset_closedBall hK (r 0)
  refine ⟨_root_.Metric.closedBall (r 0) (M + 2 * max C 0 + 1), isCompact_closedBall _ _,
    hKM.trans (_root_.Metric.closedBall_subset_closedBall (by linarith [le_max_right C 0])),
    fun x hx y hy ↦ ?_⟩
  rw [_root_.Metric.mem_closedBall, not_le] at hx hy
  exact (exists_joinedIn_compl_ray hr hM0 hKM hx (hnhd x)).trans
    (exists_joinedIn_compl_ray hr hM0 hKM hy (hnhd y)).symm

/-- A proper geodesic space approximated within distance `C` by a metric ray has finitely many (at
most one) ends. -/
theorem natCard_endComponents_le_one_of_isMetricRay_nhd [ProperSpace X]
    [TauCeti.IsGeodesicSpace X] {C : ℝ} {r : ℝ → X}
    (hr : IsMetricRay r) (hnhd : ∀ x : X, _root_.Metric.infDist x (r '' Set.Ici 0) < C) :
    Finite (TauCeti.EndComponents X) ∧ Nat.card (TauCeti.EndComponents X) ≤ 1 := by
  have := (connectedAtInfinity_of_isMetricRay_nhd hr hnhd).subsingleton_endComponents
  exact ⟨Finite.of_subsingleton,
    (Nat.card_le_card_of_injective (fun _ ↦ (0 : Fin 1))
      fun _ _ _ ↦ Subsingleton.elim _ _).trans_eq (Nat.card_fin 1)⟩

private lemma exists_joinedIn_compl_line [TauCeti.IsGeodesicSpace X] {l : ℝ → X}
    (hl : IsMetricLine l) {C M : ℝ} (hM : 0 ≤ M) {K : Set X}
    (hK : K ⊆ _root_.Metric.closedBall (l 0) M) {x : X}
    (hdist_x : M + 2 * max C 0 + 1 < dist x (l 0))
    (hnhd : _root_.Metric.infDist x (Set.range l) < C) :
    JoinedIn Kᶜ x (l (M + 1)) ∨ JoinedIn Kᶜ x (l (-(M + 1))) := by
  have hC_pos : 0 < C := lt_of_le_of_lt _root_.Metric.infDist_nonneg hnhd
  obtain ⟨_, ⟨t, rfl⟩, hxt⟩ :=
    (_root_.Metric.infDist_lt_iff ⟨l 0, Set.mem_range_self 0⟩).1 hnhd
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x (l t)
  have hxγ : JoinedIn Kᶜ x (l t) := by
    refine JoinedIn.ofLine hγ.continuousOn hγ.source hγ.target ?_
    rintro _ ⟨u, hu, rfl⟩ hxK
    have hd_u : dist x (γ u) < C := by
      have := hγ.dist_eq 0 (left_mem_Icc.2 zero_le_one) u hu
      rw [zero_sub, abs_neg, abs_of_nonneg hu.1, hγ.source] at this
      calc dist x (γ u) = u * dist x (l t) := this
        _ ≤ dist x (l t) := mul_le_of_le_one_left (dist_nonneg (x := x) (y := l t)) hu.2
        _ < C := by linarith
    have hM_lt : M < dist (γ u) (l 0) := by
      have : max C 0 = C := max_eq_left hC_pos.le
      linarith [dist_triangle x (γ u) (l 0)]
    exact absurd (_root_.Metric.mem_closedBall.1 (hK hxK)) (not_le.2 hM_lt)
  have htabs : M < |t| := by
    have ht_eq : dist (l t) (l 0) = |t| := by rw [hl.isometry.dist_eq, Real.dist_eq, sub_zero]
    have : max C 0 = C := max_eq_left hC_pos.le
    linarith [dist_triangle x (l t) (l 0), dist_comm x (l t)]
  rcases le_total 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0] at htabs
    exact Or.inl (hxγ.trans (joinedIn_ray_of_isMetricRay hl.isMetricRay hM htabs (by linarith) hK))
  · rw [abs_of_nonpos ht0] at htabs
    have hKrev : K ⊆ _root_.Metric.closedBall (l (-0)) M := by simpa only [neg_zero] using hK
    have hj := joinedIn_ray_of_isMetricRay hl.reverse.isMetricRay (t₂ := M + 1) hM htabs
      (by linarith) hKrev
    exact Or.inr (hxγ.trans (by simpa using hj))

private lemma finite_and_natCard_le_two_of_forall_three {α : Type*}
    (h : ∀ a b c : α, a = b ∨ a = c ∨ b = c) : Finite α ∧ Nat.card α ≤ 2 := by
  classical
  by_cases hemp : IsEmpty α
  · exact ⟨inferInstance, by simp [Nat.card_of_isEmpty]⟩
  rw [not_isEmpty_iff] at hemp
  obtain ⟨a⟩ := hemp
  let f : α → Fin 2 := fun x ↦ if x = a then 0 else 1
  have hinj : Function.Injective f := fun x y hxy ↦ by
    rcases h a x y with rfl | rfl | rfl <;> simp_all [f]
  exact ⟨Finite.of_injective f hinj,
    (Nat.card_le_card_of_injective f hinj).trans_eq (Nat.card_fin 2)⟩

/-- A proper geodesic space approximated within distance `C` by a metric line has finitely many
(at most two) ends. -/
theorem natCard_endComponents_le_two_of_isMetricLine_nhd [ProperSpace X]
    [TauCeti.IsGeodesicSpace X] {C : ℝ} {l : ℝ → X}
    (hl : IsMetricLine l) (hnhd : ∀ x : X, _root_.Metric.infDist x (Set.range l) < C) :
    Finite (TauCeti.EndComponents X) ∧ Nat.card (TauCeti.EndComponents X) ≤ 2 := by
  refine finite_and_natCard_le_two_of_forall_three fun e₁ e₂ e₃ ↦ ?_
  by_contra hneq
  push Not at hneq
  rcases hneq with ⟨h12, h13, h23⟩
  have hK_sep : ∀ {a b : TauCeti.EndComponents X}, a ≠ b →
      ∃ K : Set X, ∃ hK : IsCompact K, a.component hK ≠ b.component hK := fun hab ↦ by
    by_contra h; push Not at h; exact hab (TauCeti.EndComponents.ext_component h)
  obtain ⟨K₁₂, hK₁₂, h12c⟩ := hK_sep h12
  obtain ⟨K₁₃, hK₁₃, h13c⟩ := hK_sep h13
  obtain ⟨K₂₃, hK₂₃, h23c⟩ := hK_sep h23
  let K : Set X := K₁₂ ∪ K₁₃ ∪ K₂₃
  have hK : IsCompact K := (hK₁₂.union hK₁₃).union hK₂₃
  have hd12 : e₁.component hK ≠ e₂.component hK := fun heq ↦ h12c <| by
    rw [← e₁.connectedComponentsMap_component hK₁₂ hK (Set.subset_union_left.trans
        Set.subset_union_left),
      ← e₂.connectedComponentsMap_component hK₁₂ hK (Set.subset_union_left.trans
        Set.subset_union_left), heq]
  have hd13 : e₁.component hK ≠ e₃.component hK := fun heq ↦ h13c <| by
    rw [← e₁.connectedComponentsMap_component hK₁₃ hK (Set.subset_union_right.trans
        Set.subset_union_left),
      ← e₃.connectedComponentsMap_component hK₁₃ hK (Set.subset_union_right.trans
        Set.subset_union_left), heq]
  have hd23 : e₂.component hK ≠ e₃.component hK := fun heq ↦ h23c <| by
    rw [← e₂.connectedComponentsMap_component hK₂₃ hK Set.subset_union_right,
      ← e₃.connectedComponentsMap_component hK₂₃ hK Set.subset_union_right, heq]
  obtain ⟨M, hM0, hKM⟩ := exists_nonneg_subset_closedBall hK (l 0)
  let L : Set X := _root_.Metric.closedBall (l 0) (M + 2 * max C 0 + 1)
  have hL : IsCompact L := isCompact_closedBall _ _
  have hKL : K ⊆ L :=
    hKM.trans (_root_.Metric.closedBall_subset_closedBall (by linarith [le_max_right C 0]))
  have hp1 : l (M + 1) ∈ Kᶜ := fun hxK ↦ by
    have hd : dist (l (M + 1)) (l 0) = M + 1 := by
      rw [hl.isometry.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]
    linarith [_root_.Metric.mem_closedBall.1 (hKM hxK)]
  have hp2 : l (-(M + 1)) ∈ Kᶜ := fun hxK ↦ by
    have hd : dist (l (-(M + 1))) (l 0) = M + 1 := by
      rw [hl.isometry.dist_eq, Real.dist_eq, sub_zero, abs_of_nonpos (by linarith)]
      ring
    linarith [_root_.Metric.mem_closedBall.1 (hKM hxK)]
  have hmem_two : ∀ e : TauCeti.EndComponents X,
      e.component hK = ConnectedComponents.mk ⟨l (M + 1), hp1⟩ ∨
        e.component hK = ConnectedComponents.mk ⟨l (-(M + 1)), hp2⟩ := fun e ↦ by
    obtain ⟨U, rfl⟩ := TauCeti.EndComponents.mk_surjective e
    obtain ⟨n, hn⟩ := (U.eventually_disjoint hL).exists
    obtain ⟨x, hxU⟩ := U.nonempty n
    have hxL : x ∉ L := disjoint_left.1 hn hxU
    have hxK : x ∈ Kᶜ := fun hxK ↦ hxL (hKL hxK)
    have hcomp : (TauCeti.EndComponents.mk U).component hK = ConnectedComponents.mk ⟨x, hxK⟩ := by
      rw [TauCeti.EndComponents.component_mk]
      exact U.component_eq_mk_of_mem hK (hn.mono_right hKL) hxU
    rw [_root_.Metric.mem_closedBall, not_le] at hxL
    rw [hcomp]
    rcases exists_joinedIn_compl_line hl hM0 hKM hxL (hnhd x) with hj | hj
    · have hmem : l (M + 1) ∈ connectedComponentIn Kᶜ x :=
        (isPreconnected_range hj.somePath.continuous).subset_connectedComponentIn
          ⟨0, hj.somePath.source⟩ (Set.range_subset_iff.2 hj.somePath_mem) ⟨1, hj.somePath.target⟩
      exact Or.inl ((ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hxK hp1).2
        (connectedComponentIn_eq hmem))
    · have hmem : l (-(M + 1)) ∈ connectedComponentIn Kᶜ x :=
        (isPreconnected_range hj.somePath.continuous).subset_connectedComponentIn
          ⟨0, hj.somePath.source⟩ (Set.range_subset_iff.2 hj.somePath_mem) ⟨1, hj.somePath.target⟩
      exact Or.inr ((ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hxK hp2).2
        (connectedComponentIn_eq hmem))
  rcases hmem_two e₁ with h1 | h1 <;> rcases hmem_two e₂ with h2 | h2 <;>
    rcases hmem_two e₃ with h3 | h3
  · exact hd12 (h1.trans h2.symm)
  · exact hd12 (h1.trans h2.symm)
  · exact hd13 (h1.trans h3.symm)
  · exact hd23 (h2.trans h3.symm)
  · exact hd23 (h2.trans h3.symm)
  · exact hd13 (h1.trans h3.symm)
  · exact hd12 (h1.trans h2.symm)
  · exact hd12 (h1.trans h2.symm)

/-- For any compact subset $K$ of a proper geodesic $(R, D)$-thin metric space $X$, the complement
$X \setminus K$ has finitely many (at most two) unbounded path-connected components. -/
theorem IsThinSpace.ncard_unbounded_pathComponents_compl_le_two [ProperSpace X]
    [TauCeti.IsGeodesicSpace X] {R D : ℝ} (hX : IsThinSpace R D X)
    {K : Set X} (hK : IsCompact K) :
    {S : Set X | (∃ x ∈ Kᶜ, S = pathComponentIn Kᶜ x) ∧ ¬ Bornology.IsBounded S}.Finite ∧
      ({S : Set X | (∃ x ∈ Kᶜ, S = pathComponentIn Kᶜ x) ∧ ¬ Bornology.IsBounded S}).ncard ≤ 2 :=
  by
  by_cases hcmp : CompactSpace X
  · have hemp : {S : Set X | (∃ x ∈ Kᶜ, S = pathComponentIn Kᶜ x) ∧
        ¬ Bornology.IsBounded S} = ∅ := by
      ext S
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
      intro _; exact isCompact_univ.isBounded.subset (Set.subset_univ S)
    rw [hemp]
    exact ⟨Set.finite_empty, by simp⟩
  · have : NoncompactSpace X := ⟨fun h ↦ hcmp ⟨h⟩⟩
    rcases hX.exists_isMetricLine_or_isMetricRay_nhd with ⟨l, hl, hnhd⟩ | ⟨r, hr, hnhd⟩
    · obtain ⟨M, hM0, hKM⟩ := exists_nonneg_subset_closedBall hK (l 0)
      let L : Set X := _root_.Metric.closedBall (l 0) (M + 2 * max D 0 + 1)
      have hsub : {S : Set X | (∃ x ∈ Kᶜ, S = pathComponentIn Kᶜ x) ∧ ¬ Bornology.IsBounded S} ⊆
          {pathComponentIn Kᶜ (l (M + 1)), pathComponentIn Kᶜ (l (-(M + 1)))} := by
        rintro S ⟨⟨x₀, _, rfl⟩, hunb⟩
        have hxL : ∃ x ∈ pathComponentIn Kᶜ x₀, x ∉ L := by
          by_contra hall
          push Not at hall
          exact hunb ((_root_.Metric.isBounded_closedBall).subset hall)
        obtain ⟨x, hx_pc, hxL⟩ := hxL
        rw [_root_.Metric.mem_closedBall, not_le] at hxL
        rw [pathComponentIn_congr hx_pc.symm]
        rcases exists_joinedIn_compl_line hl hM0 hKM hxL (hnhd x) with hj | hj
        · exact Or.inl (pathComponentIn_congr hj.symm)
        · exact Or.inr (pathComponentIn_congr hj.symm)
      exact ⟨(Set.toFinite _).subset hsub,
        (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_insert_le _ _ |>.trans
          (by simp))⟩
    · obtain ⟨M, hM0, hKM⟩ := exists_nonneg_subset_closedBall hK (r 0)
      let L : Set X := _root_.Metric.closedBall (r 0) (M + 2 * max (10 * R) 0 + 1)
      have hsub : {S : Set X | (∃ x ∈ Kᶜ, S = pathComponentIn Kᶜ x) ∧ ¬ Bornology.IsBounded S} ⊆
          {pathComponentIn Kᶜ (r (M + 1))} := by
        rintro S ⟨⟨x₀, _, rfl⟩, hunb⟩
        have hxL : ∃ x ∈ pathComponentIn Kᶜ x₀, x ∉ L := by
          by_contra hall
          push Not at hall
          exact hunb ((_root_.Metric.isBounded_closedBall).subset hall)
        obtain ⟨x, hx_pc, hxL⟩ := hxL
        rw [_root_.Metric.mem_closedBall, not_le] at hxL
        rw [pathComponentIn_congr hx_pc.symm]
        exact Set.mem_singleton_iff.2
          (pathComponentIn_congr (exists_joinedIn_compl_ray hr hM0 hKM hxL (hnhd x)).symm)
      exact ⟨(Set.toFinite _).subset hsub,
        (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
          ((Set.ncard_singleton _).le.trans (by norm_num))⟩

/-- Every proper geodesic $(R, D)$-thin metric space has finitely many (at most two) ends
(`Finite (TauCeti.EndComponents X) ∧ Nat.card (TauCeti.EndComponents X) ≤ 2`). -/
theorem IsThinSpace.natCard_endComponents_le_two [ProperSpace X]
    [TauCeti.IsGeodesicSpace X] {R D : ℝ} (hX : IsThinSpace R D X) :
    Finite (TauCeti.EndComponents X) ∧ Nat.card (TauCeti.EndComponents X) ≤ 2 := by
  by_cases hcmp : CompactSpace X
  · have : IsEmpty (TauCeti.EndComponents X) := TauCeti.isEmpty_endComponents
    exact ⟨inferInstance, by simp [Nat.card_of_isEmpty]⟩
  · have : NoncompactSpace X := ⟨fun h ↦ hcmp ⟨h⟩⟩
    rcases hX.exists_isMetricLine_or_isMetricRay_nhd with ⟨l, hl, hnhd⟩ | ⟨r, hr, hnhd⟩
    · exact natCard_endComponents_le_two_of_isMetricLine_nhd hl hnhd
    · have h1 := natCard_endComponents_le_one_of_isMetricRay_nhd hr hnhd
      exact ⟨h1.1, h1.2.trans (by norm_num)⟩

end MetricEnds

end PaperLib.Metric
