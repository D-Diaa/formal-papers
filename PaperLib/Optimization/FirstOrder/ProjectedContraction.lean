/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Nonconvex.WeaklyConvex
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import TauCeti.Analysis.Convex.Strong

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Open-Domain Nesterov Interpolation, Projected Gradient Contraction, and Normal Cone Graph Closure

Open-domain Baillon–Haddad cocoercivity and Nesterov strong-convexity–smoothness interpolation on
open convex sets and their closures, subspace-reduced contraction of Euclidean projected gradient
steps on arbitrary closed convex sets in finite-dimensional real inner product spaces, graph closure
of the convex normal cone, and nontrivial subspace and step-size sharpness witnesses.

## Main declarations

* `Optimization.div_norm_sub_sq_le_inner_of_isOpen`: open-domain Baillon–Haddad
  cocoercivity `(1 / L) * ‖g x - g y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ` for convex `L`-smooth
  functions on open convex sets `U`.
* `Optimization.nesterov_interpolation_of_isOpen`,
  `Optimization.nesterov_interpolation_of_isOpen_closure`: Nesterov's
  strong-convexity–smoothness interpolation inequality on open convex sets `U` and their closures
  `closure U`.
* `Optimization.norm_metricProj_sub_sq_le_sq_of_strongConvexOn`,
  `Optimization.norm_metricProj_sub_sq_le_of_strongConvexOn`: projected gradient contraction
  `‖metricProj Y (y - β • g y) - yStar‖ ^ 2 ≤ (1 - σ * β) ^ 2 * ‖y - yStar‖ ^ 2` (for
  `0 ≤ β ≤ 2 / (σ + L)`) and `(1 - σ * β) * ‖y - yStar‖ ^ 2` (for `0 < β ≤ 1 / L`) on closed
  convex sets `Y` in finite-dimensional real inner product spaces.
* `Optimization.isClosed_normalCone_graph`: closedness of the graph
  `{p : E × E | p.2 ∈ normalCone Y p.1}` of `normalCone Y`.
* `Optimization.projectedContraction_subspace_witness`,
  `Optimization.not_projectedContraction_of_two_div_lt`,
  `Optimization.not_projectedContraction_linear_of_two_div_lt`: `EuclideanSpace ℝ (Fin 2)`
  1D-segment witness where ambient Baillon–Haddad fails yet projected contraction holds, and
  step-size sharpness witnesses above `2 / (σ + L)`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace

namespace Optimization

open TauCeti
open PaperLib.Optimization (IsLipschitzGradOn)

/-! ### Open-domain Baillon–Haddad cocoercivity and Nesterov interpolation -/

section OpenInterpolation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma bregman_div_le_of_quad_upper_bound_of_mem {U : Set E} {K : ℝ} {φ : E → ℝ}
    {h : E → E} (hφ_conv : ConvexOn ℝ U φ)
    (hφ_deriv : ∀ z ∈ U, HasFDerivAt φ (innerSL ℝ (h z)) z)
    (hφ_ub : ∀ u ∈ U, ∀ v ∈ U, φ v ≤ φ u + ⟪h u, v - u⟫_ℝ + K / 2 * ‖v - u‖ ^ 2)
    (hK : 0 < K) {u v : E} (hu : u ∈ U) (hv : v ∈ U)
    (hw : v - (1 / K) • (h v - h u) ∈ U) :
    1 / (2 * K) * ‖h v - h u‖ ^ 2 ≤ φ v - φ u - ⟪h u, v - u⟫_ℝ := by
  set w : E := v - (1 / K) • (h v - h u)
  have hconv : φ u + ⟪h u, w - u⟫_ℝ ≤ φ w := by
    have hle := (strongConvexOn_zero.2 hφ_conv).add_add_le_of_hasFDerivWithinAt hu hw
      (hφ_deriv u hu).hasFDerivWithinAt
    simpa using hle
  have hdesc : φ w ≤ φ v + ⟪h v, w - v⟫_ℝ + K / 2 * ‖w - v‖ ^ 2 := hφ_ub v hv w hw
  have hwu : w - u = (v - u) - (1 / K) • (h v - h u) := by
    dsimp only [w]
    abel
  have hwv : w - v = -((1 / K) • (h v - h u)) := by
    dsimp only [w]
    abel
  have hinner_u : ⟪h u, w - u⟫_ℝ = ⟪h u, v - u⟫_ℝ - (1 / K) * ⟪h u, h v - h u⟫_ℝ := by
    rw [hwu, inner_sub_right, real_inner_smul_right]
  have hinner_v : ⟪h v, w - v⟫_ℝ = -(1 / K) * ⟪h v, h v - h u⟫_ℝ := by
    rw [hwv, inner_neg_right, real_inner_smul_right]
    ring
  have hsq : ⟪h v, h v - h u⟫_ℝ - ⟪h u, h v - h u⟫_ℝ = ‖h v - h u‖ ^ 2 := by
    rw [← inner_sub_left, real_inner_self_eq_norm_sq]
  have hdiff : ⟪h v, w - v⟫_ℝ - ⟪h u, w - u⟫_ℝ =
      -⟪h u, v - u⟫_ℝ - (1 / K) * ‖h v - h u‖ ^ 2 := by
    rw [hinner_u, hinner_v]
    calc -(1 / K) * ⟪h v, h v - h u⟫_ℝ - (⟪h u, v - u⟫_ℝ - (1 / K) * ⟪h u, h v - h u⟫_ℝ)
        = -⟪h u, v - u⟫_ℝ - (1 / K) * (⟪h v, h v - h u⟫_ℝ - ⟪h u, h v - h u⟫_ℝ) := by ring
      _ = -⟪h u, v - u⟫_ℝ - (1 / K) * ‖h v - h u‖ ^ 2 := by rw [hsq]
  have hnorm : ‖w - v‖ ^ 2 = (1 / K) ^ 2 * ‖h v - h u‖ ^ 2 := by
    rw [hwv, norm_neg, norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 hK.le), mul_pow]
  rw [hnorm] at hdesc
  have hK0 : K ≠ 0 := hK.ne'
  have halg : -(1 / K) * ‖h v - h u‖ ^ 2 + K / 2 * ((1 / K) ^ 2 * ‖h v - h u‖ ^ 2) =
      -(1 / (2 * K) * ‖h v - h u‖ ^ 2) := by
    field_simp
    ring
  linarith

private lemma cocoercive_of_convexOn_of_quad_upper_bound_of_isOpen {U : Set E} {K M : ℝ}
    {φ : E → ℝ} {h : E → E} (hU : IsOpen U) (hφ_conv : ConvexOn ℝ U φ)
    (hφ_deriv : ∀ z ∈ U, HasFDerivAt φ (innerSL ℝ (h z)) z)
    (hφ_ub : ∀ u ∈ U, ∀ v ∈ U, φ v ≤ φ u + ⟪h u, v - u⟫_ℝ + K / 2 * ‖v - u‖ ^ 2)
    (hM : 0 ≤ M) (hh_lip : ∀ u ∈ U, ∀ v ∈ U, ‖h u - h v‖ ≤ M * ‖u - v‖)
    (hK : 0 < K) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    (1 / K) * ‖h x - h y‖ ^ 2 ≤ ⟪h x - h y, x - y⟫_ℝ := by
  by_cases hxy : x = y
  · subst hxy
    simp
  have hseg_sub : segment ℝ x y ⊆ U := hφ_conv.1.segment_subset hx hy
  have hseg_comp : IsCompact (segment ℝ x y) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  obtain ⟨δ, hδ, hthick⟩ := hseg_comp.exists_thickening_subset_open hU hseg_sub
  obtain ⟨N, hN⟩ := exists_nat_gt ((M / (K * δ)) * ‖y - x‖)
  set n : ℕ := N + 1
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hstep_small : (M / (K * (n : ℝ))) * ‖y - x‖ < δ := by
    have hNn : (N : ℝ) < n := by exact_mod_cast Nat.lt_succ_self N
    have hlt_n : (M / (K * δ)) * ‖y - x‖ < n := hN.trans hNn
    have hKδ : 0 < K * δ := mul_pos hK hδ
    have hKn : 0 < K * (n : ℝ) := mul_pos hK hn_pos
    rw [div_mul_eq_mul_div, div_lt_iff₀ hKn]
    have hmul : M * ‖y - x‖ < (n : ℝ) * (K * δ) := by
      rwa [div_mul_eq_mul_div, div_lt_iff₀ hKδ] at hlt_n
    linarith
  let z : ℕ → E := fun k ↦ AffineMap.lineMap x y ((k : ℝ) / n)
  have hz_seg : ∀ k ≤ n, z k ∈ segment ℝ x y := fun k hk ↦ by
    rw [segment_eq_image_lineMap]
    exact ⟨(k : ℝ) / n, ⟨div_nonneg (Nat.cast_nonneg k) hn_pos.le,
      div_le_one_of_le₀ (Nat.cast_le.2 hk) hn_pos.le⟩, rfl⟩
  have hz_mem : ∀ k ≤ n, z k ∈ U := fun k hk ↦ hseg_sub (hz_seg k hk)
  have hz_diff : ∀ k : ℕ, z (k + 1) - z k = (1 / (n : ℝ)) • (y - x) := fun k ↦ by
    dsimp only [z]
    rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module']
    have hcoeff : (((k + 1 : ℕ) : ℝ) / n) - ((k : ℝ) / n) = 1 / (n : ℝ) := by
      push_cast
      ring
    rw [show (((k + 1 : ℕ) : ℝ) / n) • (y - x) + x - (((k : ℝ) / n) • (y - x) + x) =
      ((((k + 1 : ℕ) : ℝ) / n) - ((k : ℝ) / n)) • (y - x) by rw [sub_smul]; abel, hcoeff]
  have hstep_inner : ∀ k < n,
      (1 / K) * ‖h (z (k + 1)) - h (z k)‖ ^ 2 ≤ ⟪h (z (k + 1)) - h (z k), z (k + 1) - z k⟫_ℝ := by
    intro k hk
    have hk0 : k ≤ n := hk.le
    have hk1 : k + 1 ≤ n := hk
    have hnorm_diff : ‖z (k + 1) - z k‖ = (1 / (n : ℝ)) * ‖y - x‖ := by
      rw [hz_diff k, norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 hn_pos.le)]
    have hball_step : ∀ {u v : E}, u ∈ U → v ∈ U → v ∈ segment ℝ x y →
        ‖v - u‖ ≤ (1 / (n : ℝ)) * ‖y - x‖ → v - (1 / K) • (h v - h u) ∈ U := by
      intro u v hu hv hv_seg huv
      refine hthick (Metric.ball_subset_thickening hv_seg δ ?_)
      rw [Metric.mem_ball, dist_eq_norm, show v - (1 / K) • (h v - h u) - v =
        -((1 / K) • (h v - h u)) by abel, norm_neg, norm_smul,
        Real.norm_of_nonneg (one_div_nonneg.2 hK.le)]
      have hlip_uv : (1 / K) * ‖h v - h u‖ ≤ (1 / K) * (M * ‖v - u‖) :=
        mul_le_mul_of_nonneg_left (hh_lip v hv u hu) (one_div_nonneg.2 hK.le)
      have hmul_uv : (1 / K) * (M * ‖v - u‖) ≤ (1 / K) * (M * ((1 / (n : ℝ)) * ‖y - x‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left huv hM) (one_div_nonneg.2 hK.le)
      have heq_bd : (1 / K) * (M * ((1 / (n : ℝ)) * ‖y - x‖)) =
          (M / (K * (n : ℝ))) * ‖y - x‖ := by
        ring
      linarith
    have hw1 : z (k + 1) - (1 / K) • (h (z (k + 1)) - h (z k)) ∈ U :=
      hball_step (hz_mem k hk0) (hz_mem (k + 1) hk1) (hz_seg (k + 1) hk1) hnorm_diff.le
    have hw2 : z k - (1 / K) • (h (z k) - h (z (k + 1))) ∈ U :=
      hball_step (hz_mem (k + 1) hk1) (hz_mem k hk0) (hz_seg k hk0)
        (by rw [norm_sub_rev]; exact hnorm_diff.le)
    have hb1 := bregman_div_le_of_quad_upper_bound_of_mem hφ_conv hφ_deriv hφ_ub hK
      (hz_mem k hk0) (hz_mem (k + 1) hk1) hw1
    have hb2 := bregman_div_le_of_quad_upper_bound_of_mem hφ_conv hφ_deriv hφ_ub hK
      (hz_mem (k + 1) hk1) (hz_mem k hk0) hw2
    rw [norm_sub_rev (h (z k)) (h (z (k + 1)))] at hb2
    have hin : -⟪h (z k), z (k + 1) - z k⟫_ℝ - ⟪h (z (k + 1)), z k - z (k + 1)⟫_ℝ =
        ⟪h (z (k + 1)) - h (z k), z (k + 1) - z k⟫_ℝ := by
      rw [inner_sub_left, show z k - z (k + 1) = -(z (k + 1) - z k) by abel, inner_neg_right]
      ring
    have hK0 : K ≠ 0 := hK.ne'
    have htwo : 1 / (2 * K) * ‖h (z (k + 1)) - h (z k)‖ ^ 2 +
        1 / (2 * K) * ‖h (z (k + 1)) - h (z k)‖ ^ 2 =
        (1 / K) * ‖h (z (k + 1)) - h (z k)‖ ^ 2 := by
      field_simp
      ring
    linarith
  let Δ : ℕ → E := fun k ↦ h (z (k + 1)) - h (z k)
  have htele : ∑ k ∈ Finset.range n, Δ k = h y - h x := by
    have hs := Finset.sum_range_sub (fun k ↦ h (z k)) n
    have hz0 : z 0 = x := by simp [z]
    have hzn : z n = y := by simp [z]
    rwa [hz0, hzn] at hs
  have hrhs_sum : ∑ k ∈ Finset.range n, ⟪Δ k, z (k + 1) - z k⟫_ℝ =
      (1 / (n : ℝ)) * ⟪h y - h x, y - x⟫_ℝ := by
    have hterm : ∀ k ∈ Finset.range n,
        ⟪Δ k, z (k + 1) - z k⟫_ℝ = (1 / (n : ℝ)) * ⟪Δ k, y - x⟫_ℝ := fun k _ ↦ by
      rw [hz_diff k, real_inner_smul_right]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← sum_inner, htele]
  have hcs_sum : ‖h y - h x‖ ^ 2 ≤ (n : ℝ) * ∑ k ∈ Finset.range n, ‖Δ k‖ ^ 2 := by
    have htri : ‖h y - h x‖ ^ 2 ≤ (∑ k ∈ Finset.range n, ‖Δ k‖) ^ 2 := by
      rw [← htele]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    have hcheb := sq_sum_le_card_mul_sum_sq (s := Finset.range n) (f := fun k ↦ ‖Δ k‖)
    simp only [Finset.card_range] at hcheb
    exact htri.trans hcheb
  have hlhs_sum : (1 / (n : ℝ)) * ((1 / K) * ‖h y - h x‖ ^ 2) ≤
      ∑ k ∈ Finset.range n, (1 / K) * ‖Δ k‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hcs_sum
      (mul_nonneg (one_div_nonneg.2 hn_pos.le) (one_div_nonneg.2 hK.le))
    have heq1 : (1 / (n : ℝ)) * (1 / K) * ‖h y - h x‖ ^ 2 =
        (1 / (n : ℝ)) * ((1 / K) * ‖h y - h x‖ ^ 2) := by
      ring
    have heq2 : (1 / (n : ℝ)) * (1 / K) * ((n : ℝ) * ∑ k ∈ Finset.range n, ‖Δ k‖ ^ 2) =
        ∑ k ∈ Finset.range n, (1 / K) * ‖Δ k‖ ^ 2 := by
      rw [← mul_assoc, show (1 / (n : ℝ)) * (1 / K) * (n : ℝ) = 1 / K by field_simp,
        Finset.mul_sum]
    rwa [heq1, heq2] at hmul
  have hsum_le : ∑ k ∈ Finset.range n, (1 / K) * ‖Δ k‖ ^ 2 ≤
      ∑ k ∈ Finset.range n, ⟪Δ k, z (k + 1) - z k⟫_ℝ :=
    Finset.sum_le_sum fun k hk ↦ hstep_inner k (Finset.mem_range.1 hk)
  have hscaled : (1 / (n : ℝ)) * ((1 / K) * ‖h y - h x‖ ^ 2) ≤
      (1 / (n : ℝ)) * ⟪h y - h x, y - x⟫_ℝ :=
    hlhs_sum.trans (hsum_le.trans_eq hrhs_sum)
  have hyx : (1 / K) * ‖h y - h x‖ ^ 2 ≤ ⟪h y - h x, y - x⟫_ℝ :=
    le_of_mul_le_mul_left hscaled (one_div_pos.2 hn_pos)
  rwa [norm_sub_rev (h y) (h x), ← neg_sub (h x) (h y), ← neg_sub x y, inner_neg_neg] at hyx

/-- **Open-domain Baillon–Haddad cocoercivity:** if `U : Set E` is open, `f` is convex on `U`
and `L`-smooth on `U` with gradient `g` (`0 < L`), then
`(1 / L) * ‖g x - g y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ` for all `x, y ∈ U`. -/
theorem div_norm_sub_sq_le_inner_of_isOpen {L : ℝ} {f : E → ℝ} {g : E → E}
    {U : Set E} (h : IsLipschitzGradOn L f g U) (hU : IsOpen U) (hf : ConvexOn ℝ U f)
    (hL : 0 < L) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    (1 / L) * ‖g x - g y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ :=
  cocoercive_of_convexOn_of_quad_upper_bound_of_isOpen hU hf (fun _ hz ↦ h.hasFDerivAt hz)
    (fun _ hu _ hv ↦ h.apply_le_add_inner_add_div_norm_sq hf.1 hu hv)
    h.nonneg (fun _ hu _ hv ↦ h.lipschitz hu hv) hL hx hy

/-- **Open-domain Nesterov interpolation inequality:** if `U : Set E` is open, `f` is `m`-strongly
convex on `U` (`0 ≤ m`) and `L`-smooth on `U` with gradient `g` (`0 < m + L`), then for all
`x, y ∈ U`,
`(m * L / (m + L)) * ‖x - y‖ ^ 2 + (1 / (m + L)) * ‖g x - g y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ`. -/
theorem nesterov_interpolation_of_isOpen {L m : ℝ} {f : E → ℝ} {g : E → E}
    {U : Set E} (h : IsLipschitzGradOn L f g U) (hU : IsOpen U) (hf : StrongConvexOn U m f)
    (hm : 0 ≤ m) (hmL : 0 < m + L) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    (m * L / (m + L)) * ‖x - y‖ ^ 2 + (1 / (m + L)) * ‖g x - g y‖ ^ 2 ≤
      ⟪g x - g y, x - y⟫_ℝ := by
  by_cases hxy : x = y
  · subst hxy
    simp
  have hlow := hf.add_add_le_of_hasFDerivWithinAt hx hy (h.hasFDerivAt hx).hasFDerivWithinAt
  have hupp := h.apply_le_add_inner_add_div_norm_sq hf.1 hx hy
  have hpos : 0 < ‖y - x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hxy)))
  simp only [innerSL_apply_apply] at hlow
  have hm_le_L : m ≤ L := by nlinarith
  rcases hm_le_L.eq_or_lt with rfl | hlt
  · have hm_pos : 0 < m := by linarith
    have hlow2 := hf.add_add_le_of_hasFDerivWithinAt hy hx (h.hasFDerivAt hy).hasFDerivWithinAt
    simp only [innerSL_apply_apply] at hlow2
    rw [norm_sub_rev y x] at hlow
    have hin : ⟪g x - g y, x - y⟫_ℝ = -⟪g x, y - x⟫_ℝ - ⟪g y, x - y⟫_ℝ := by
      rw [inner_sub_left, show y - x = -(x - y) by abel, inner_neg_right]
      ring
    have hmono : m * ‖x - y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ := by linarith
    have hlip : ‖g x - g y‖ ^ 2 ≤ m ^ 2 * ‖x - y‖ ^ 2 := by
      have hl := h.lipschitz hx hy
      have hnn : 0 ≤ m * ‖x - y‖ := mul_nonneg hm (norm_nonneg _)
      nlinarith [norm_nonneg (g x - g y)]
    have hdiv : (1 / (m + m)) * ‖g x - g y‖ ^ 2 ≤ (1 / (m + m)) * (m ^ 2 * ‖x - y‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hlip (by positivity)
    have h2m : m + m ≠ 0 := hmL.ne'
    have hid : (m * m / (m + m)) * ‖x - y‖ ^ 2 + (1 / (m + m)) * (m ^ 2 * ‖x - y‖ ^ 2) =
        m * ‖x - y‖ ^ 2 := by
      field_simp
    linarith
  · set φ : E → ℝ := fun z ↦ f z - m / 2 * ‖z‖ ^ 2
    set hφ : E → E := fun z ↦ g z - m • z
    have hφ_conv : ConvexOn ℝ U φ := strongConvexOn_iff_convex.1 hf
    have hφ_deriv : ∀ z ∈ U, HasFDerivAt φ (innerSL ℝ (hφ z)) z := fun z hz ↦
      hasFDerivAt_sub_half_mul_norm_sq (h.hasFDerivAt hz)
    have hφ_ub : ∀ u ∈ U, ∀ v ∈ U,
        φ v ≤ φ u + ⟪hφ u, v - u⟫_ℝ + (L - m) / 2 * ‖v - u‖ ^ 2 := by
      intro u hu v hv
      have hfu := h.apply_le_add_inner_add_div_norm_sq hf.1 hu hv
      have hnsq : ‖v‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, v - u⟫_ℝ + ‖v - u‖ ^ 2 := by
        simpa only [add_sub_cancel] using norm_add_sq_real u (v - u)
      have hhu : ⟪hφ u, v - u⟫_ℝ = ⟪g u, v - u⟫_ℝ - m * ⟪u, v - u⟫_ℝ := by
        dsimp only [hφ]
        rw [inner_sub_left, real_inner_smul_left]
      dsimp only [φ]
      rw [hnsq, hhu]
      linarith
    have hh_lip : ∀ u ∈ U, ∀ v ∈ U, ‖hφ u - hφ v‖ ≤ (L + m) * ‖u - v‖ := by
      intro u hu v hv
      have hsub : hφ u - hφ v = (g u - g v) - m • (u - v) := by
        dsimp only [hφ]
        rw [smul_sub]
        abel
      rw [hsub]
      have htri : ‖(g u - g v) - m • (u - v)‖ ≤ ‖g u - g v‖ + ‖m • (u - v)‖ :=
        norm_sub_le _ _
      rw [norm_smul, Real.norm_of_nonneg hm] at htri
      linarith [h.lipschitz hu hv]
    have hbh := cocoercive_of_convexOn_of_quad_upper_bound_of_isOpen hU hφ_conv hφ_deriv hφ_ub
      (add_nonneg h.nonneg hm) hh_lip (sub_pos.2 hlt) hx hy
    have hh_sub : hφ x - hφ y = (g x - g y) - m • (x - y) := by
      dsimp only [hφ]
      rw [smul_sub]
      abel
    have hh_norm : ‖hφ x - hφ y‖ ^ 2 =
        ‖g x - g y‖ ^ 2 - 2 * m * ⟪g x - g y, x - y⟫_ℝ + m ^ 2 * ‖x - y‖ ^ 2 := by
      rw [hh_sub, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hm, real_inner_smul_right,
        mul_pow]
      ring
    have hh_in : ⟪hφ x - hφ y, x - y⟫_ℝ = ⟪g x - g y, x - y⟫_ℝ - m * ‖x - y‖ ^ 2 := by
      rw [hh_sub, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hmul_lm : ‖hφ x - hφ y‖ ^ 2 ≤ (L - m) * ⟪hφ x - hφ y, x - y⟫_ℝ := by
      have hmul := mul_le_mul_of_nonneg_left hbh (sub_pos.2 hlt).le
      rwa [← mul_assoc, mul_one_div_cancel (sub_pos.2 hlt).ne', one_mul] at hmul
    rw [hh_norm, hh_in] at hmul_lm
    have hlin : m * L * ‖x - y‖ ^ 2 + ‖g x - g y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ * (m + L) := by
      nlinarith
    have hdiv : (m * L * ‖x - y‖ ^ 2 + ‖g x - g y‖ ^ 2) / (m + L) ≤ ⟪g x - g y, x - y⟫_ℝ :=
      (div_le_iff₀ hmL).2 hlin
    have hne : m + L ≠ 0 := hmL.ne'
    have hlhs : (m * L * ‖x - y‖ ^ 2 + ‖g x - g y‖ ^ 2) / (m + L) =
        (m * L / (m + L)) * ‖x - y‖ ^ 2 + (1 / (m + L)) * ‖g x - g y‖ ^ 2 := by
      field_simp
    rwa [hlhs] at hdiv

/-- **Closure-extended Nesterov interpolation inequality:** if `U : Set E` is open, `f` is
`m`-strongly convex on `U` (`0 ≤ m`) and `L`-smooth on `U` (`0 < m + L`), and `g` is continuous on
`closure U`, then Nesterov's interpolation inequality extends to all `x, y ∈ closure U`. -/
theorem nesterov_interpolation_of_isOpen_closure {L m : ℝ} {f : E → ℝ}
    {g : E → E} {U : Set E} (h : IsLipschitzGradOn L f g U) (hU : IsOpen U)
    (hf : StrongConvexOn U m f) (hm : 0 ≤ m) (hmL : 0 < m + L)
    (hg : ContinuousOn g (closure U)) {x y : E} (hx : x ∈ closure U) (hy : y ∈ closure U) :
    (m * L / (m + L)) * ‖x - y‖ ^ 2 + (1 / (m + L)) * ‖g x - g y‖ ^ 2 ≤
      ⟪g x - g y, x - y⟫_ℝ := by
  let Φ : E × E → ℝ := fun p ↦
    ⟪g p.1 - g p.2, p.1 - p.2⟫_ℝ -
      ((m * L / (m + L)) * ‖p.1 - p.2‖ ^ 2 + (1 / (m + L)) * ‖g p.1 - g p.2‖ ^ 2)
  let S : Set (E × E) := closure U ×ˢ closure U
  have hS_closed : IsClosed S := isClosed_closure.prod isClosed_closure
  have hg1 : ContinuousOn (fun p : E × E ↦ g p.1) S :=
    hg.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
  have hg2 : ContinuousOn (fun p : E × E ↦ g p.2) S :=
    hg.comp continuous_snd.continuousOn (fun _ hp ↦ hp.2)
  have hdiff_x : ContinuousOn (fun p : E × E ↦ p.1 - p.2) S :=
    (continuous_fst.sub continuous_snd).continuousOn
  have hdiff_g : ContinuousOn (fun p : E × E ↦ g p.1 - g p.2) S := hg1.sub hg2
  have hΦ_cont : ContinuousOn Φ S :=
    (hdiff_g.inner hdiff_x).sub
      (((continuousOn_const.mul (hdiff_x.norm.pow 2)).add
        (continuousOn_const.mul (hdiff_g.norm.pow 2))))
  have hclosed_sub : IsClosed (S ∩ Φ ⁻¹' Ici 0) :=
    hΦ_cont.preimage_isClosed_of_isClosed hS_closed isClosed_Ici
  have hsub : U ×ˢ U ⊆ S ∩ Φ ⁻¹' Ici 0 := fun p hp ↦
    ⟨⟨subset_closure hp.1, subset_closure hp.2⟩,
      sub_nonneg.2 (nesterov_interpolation_of_isOpen h hU hf hm hmL hp.1 hp.2)⟩
  have hcl : closure (U ×ˢ U) ⊆ S ∩ Φ ⁻¹' Ici 0 := closure_minimal hsub hclosed_sub
  have hxy_cl : (x, y) ∈ closure (U ×ˢ U) := by
    rw [closure_prod_eq]
    exact ⟨hx, hy⟩
  exact sub_nonneg.1 (hcl hxy_cl).2

end OpenInterpolation

/-! ### Subspace-reduced projected gradient contraction on closed convex sets -/

section ProjectedContraction

private lemma metricProj_eq_metricProj_add_starProjection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Y : Set E} (hY_closed : IsClosed Y)
    (hY_conv : Convex ℝ Y) {yStar : E} (hyStar : yStar ∈ Y) (x : E) :
    let V : Submodule ℝ E := Submodule.span ℝ ((· - yStar) '' Y)
    metricProj Y x = metricProj Y (yStar + V.starProjection (x - yStar)) := by
  intro V
  let xV : E := yStar + V.starProjection (x - yStar)
  set p : E := metricProj Y xV
  have hp_mem : p ∈ Y := metricProj_mem ⟨yStar, hyStar⟩ hY_closed hY_conv xV
  symm
  rw [eq_metricProj_iff ⟨yStar, hyStar⟩ hY_closed hY_conv]
  refine ⟨hp_mem, fun z hz ↦ ?_⟩
  have hzp_V : z - p ∈ V := by
    have hzV : z - yStar ∈ V := Submodule.subset_span ⟨z, hz, rfl⟩
    have hpV : p - yStar ∈ V := Submodule.subset_span ⟨p, hp_mem, rfl⟩
    simpa only [sub_sub_sub_cancel_right] using V.sub_mem hzV hpV
  have horth : ⟪x - xV, z - p⟫_ℝ = 0 := by
    rw [show x - xV = (x - yStar) - V.starProjection (x - yStar) by dsimp only [xV]; abel]
    exact V.starProjection_inner_eq_zero (x - yStar) (z - p) hzp_V
  have hvi : ⟪xV - p, z - p⟫_ℝ ≤ 0 :=
    inner_sub_metricProj_le_zero ⟨yStar, hyStar⟩ hY_closed hY_conv xV hz
  rw [show x - p = (x - xV) + (xV - p) by abel, inner_add_left, horth, zero_add]
  exact hvi

private lemma metricProj_sub_smul_eq_self_of_inner_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Y : Set E} (hY_closed : IsClosed Y)
    (hY_conv : Convex ℝ Y) {yStar : E} (hyStar : yStar ∈ Y) {gStar : E} {β : ℝ} (hβ : 0 ≤ β)
    (hopt : ∀ y ∈ Y, 0 ≤ ⟪gStar, y - yStar⟫_ℝ) :
    metricProj Y (yStar - β • gStar) = yStar := by
  symm
  rw [eq_metricProj_iff ⟨yStar, hyStar⟩ hY_closed hY_conv]
  refine ⟨hyStar, fun z hz ↦ ?_⟩
  rw [show (yStar - β • gStar) - yStar = -(β • gStar) by abel, inner_neg_left,
    real_inner_smul_left, neg_nonpos]
  exact mul_nonneg hβ (hopt z hz)

private lemma norm_metricProj_sub_le_sub_starProjection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Y : Set E} (hY_closed : IsClosed Y)
    (hY_conv : Convex ℝ Y) {yStar : E} (hyStar : yStar ∈ Y) {g : E → E} {β : ℝ} (hβ : 0 ≤ β)
    (hopt : ∀ y ∈ Y, 0 ≤ ⟪g yStar, y - yStar⟫_ℝ) {y : E} (hy : y ∈ Y) :
    let V : Submodule ℝ E := Submodule.span ℝ ((· - yStar) '' Y)
    ‖metricProj Y (y - β • g y) - yStar‖ ≤
      ‖(y - yStar) - β • (V.starProjection (g y) - V.starProjection (g yStar))‖ := by
  intro V
  have h1 : metricProj Y (y - β • g y) =
      metricProj Y (yStar + V.starProjection ((y - β • g y) - yStar)) :=
    metricProj_eq_metricProj_add_starProjection hY_closed hY_conv hyStar (y - β • g y)
  have h2 : yStar = metricProj Y (yStar + V.starProjection ((yStar - β • g yStar) - yStar)) := by
    have hfix := metricProj_sub_smul_eq_self_of_inner_nonneg hY_closed hY_conv hyStar hβ hopt
    have hproj_eq := metricProj_eq_metricProj_add_starProjection hY_closed hY_conv hyStar
      (yStar - β • g yStar)
    exact hfix.symm.trans hproj_eq
  have hlip := (lipschitzWith_one_metricProj Y).dist_le_mul
    (yStar + V.starProjection ((y - β • g y) - yStar))
    (yStar + V.starProjection ((yStar - β • g yStar) - yStar))
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hlip
  have hy_V : V.starProjection (y - yStar) = y - yStar :=
    V.starProjection_eq_self_iff.mpr (Submodule.subset_span ⟨y, hy, rfl⟩)
  have hdiff : (yStar + V.starProjection ((y - β • g y) - yStar)) -
      (yStar + V.starProjection ((yStar - β • g yStar) - yStar)) =
      (y - yStar) - β • (V.starProjection (g y) - V.starProjection (g yStar)) := by
    rw [show (y - β • g y) - yStar = (y - yStar) - β • g y by abel,
      show (yStar - β • g yStar) - yStar = -(β • g yStar) by abel,
      map_sub, map_smul, map_neg, map_smul, hy_V, smul_sub]
    abel
  rw [← h1, ← h2, hdiff] at hlip
  exact hlip

private lemma strongConvexOn_subspace_shift {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Y : Set E} {yStar : E} {σ : ℝ} {f : E → ℝ}
    (hf : StrongConvexOn Y σ f) (V : Submodule ℝ E) :
    StrongConvexOn {v : V | yStar + (v : E) ∈ Y} σ (fun v : V ↦ f (yStar + (v : E))) := by
  refine ⟨fun u hu v hv a b ha hb hab ↦ ?_, fun u hu v hv a b ha hb hab ↦ ?_⟩
  · have hcomb : yStar + ((a • u + b • v : V) : E) =
        a • (yStar + (u : E)) + b • (yStar + (v : E)) := by
      simp only [Submodule.coe_add, Submodule.coe_smul, smul_add]
      have hy : yStar = a • yStar + b • yStar := by
        rw [← add_smul, hab, one_smul]
      nth_rw 1 [hy]
      abel
    rw [Set.mem_ofPred_eq, hcomb]
    exact hf.1 hu hv ha hb hab
  · have hcomb : yStar + ((a • u + b • v : V) : E) =
        a • (yStar + (u : E)) + b • (yStar + (v : E)) := by
      simp only [Submodule.coe_add, Submodule.coe_smul, smul_add]
      have hy : yStar = a • yStar + b • yStar := by
        rw [← add_smul, hab, one_smul]
      nth_rw 1 [hy]
      abel
    have hnorm : ‖u - v‖ = ‖(yStar + (u : E)) - (yStar + (v : E))‖ := by
      have hsub : (yStar + (u : E)) - (yStar + (v : E)) = ((u - v : V) : E) := by
        rw [Submodule.coe_sub]
        abel
      rw [hsub]
      rfl
    dsimp only
    rw [hcomb, hnorm]
    exact hf.2 hu hv ha hb hab

private lemma isLipschitzGradOn_subspace_shift {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Y : Set E} {yStar : E} {L : ℝ}
    {f : E → ℝ} {g : E → E} (hg : IsLipschitzGradOn L f g Y) (V : Submodule ℝ E) :
    IsLipschitzGradOn L (fun v : V ↦ f (yStar + (v : E)))
      (fun v : V ↦ V.orthogonalProjectionOnto (g (yStar + (v : E))))
      {v : V | yStar + (v : E) ∈ Y} := by
  refine PaperLib.Optimization.isLipschitzGradOn_iff.2
    ⟨hg.nonneg, fun v hv ↦ ?_, fun u hu v hv ↦ ?_⟩
  · have haff : HasFDerivAt (fun w : V ↦ yStar + (w : E)) V.subtypeL v :=
      (V.subtypeL.hasFDerivAt (x := v)).const_add yStar
    have hcomp := (hg.hasFDerivAt hv).comp v haff
    refine hcomp.congr_fderiv ?_
    ext w
    simp only [ContinuousLinearMap.comp_apply, V.subtypeL_apply, innerSL_apply_apply,
      Submodule.coe_inner, Submodule.coe_orthogonalProjectionOnto_apply]
    have horth :
        ⟪g (yStar + (v : E)) - V.starProjection (g (yStar + (v : E))), (w : E)⟫_ℝ = 0 :=
      V.starProjection_inner_eq_zero _ _ w.2
    rw [inner_sub_left] at horth
    linarith
  · rw [← map_sub]
    have hproj : ‖V.orthogonalProjectionOnto (g (yStar + (u : E)) - g (yStar + (v : E)))‖ ≤
        ‖g (yStar + (u : E)) - g (yStar + (v : E))‖ :=
      V.norm_orthogonalProjectionOnto_apply_le _
    have hlip : ‖g (yStar + (u : E)) - g (yStar + (v : E))‖ ≤ L * ‖u - v‖ := by
      have hsub : (yStar + (u : E)) - (yStar + (v : E)) = ((u - v : V) : E) := by
        rw [Submodule.coe_sub]
        abel
      have hl := hg.lipschitz hu hv
      rwa [hsub] at hl
    exact hproj.trans hlip

private lemma closure_interior_subspace_shift {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Y : Set E} (hY_closed : IsClosed Y)
    (hY_conv : Convex ℝ Y) {yStar : E} (hyStar : yStar ∈ Y) :
    let V : Submodule ℝ E := Submodule.span ℝ ((· - yStar) '' Y)
    let YV : Set V := {v : V | yStar + (v : E) ∈ Y}
    closure (interior YV) = YV := by
  intro V YV
  have hYV_closed : IsClosed YV :=
    hY_closed.preimage (continuous_const.add continuous_subtype_val)
  have hYV_conv : Convex ℝ YV :=
    (strongConvexOn_subspace_shift (strongConvexOn_zero.2 (convexOn_const (0 : ℝ) hY_conv)) V).1
  have h0_mem : (0 : V) ∈ YV := by simpa [YV] using hyStar
  have hspan : affineSpan ℝ YV = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨u, hu⟩ _
    induction hu using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨z, hz, rfl⟩
      let wz : V := ⟨z - yStar, Submodule.subset_span ⟨z, hz, rfl⟩⟩
      have hwz_mem : wz ∈ YV := by simpa [YV, wz] using hz
      exact subset_affineSpan ℝ YV hwz_mem
    | zero =>
      exact subset_affineSpan ℝ YV h0_mem
    | add x y hx hy ihx ihy =>
      have hadd : (⟨x + y, V.add_mem hx hy⟩ : V) =
          ((⟨x, hx⟩ : V) -ᵥ (0 : V)) +ᵥ (⟨y, hy⟩ : V) := by
        ext
        simp
      rw [hadd]
      exact AffineSubspace.vadd_mem_of_mem_direction
        (AffineSubspace.vsub_mem_direction (ihx trivial) (subset_affineSpan ℝ YV h0_mem))
        (ihy trivial)
    | smul a x hx ihx =>
      have hsmul : (⟨a • x, V.smul_mem a hx⟩ : V) =
          a • ((⟨x, hx⟩ : V) -ᵥ (0 : V)) +ᵥ (0 : V) := by
        ext
        simp
      rw [hsmul]
      exact AffineSubspace.vadd_mem_of_mem_direction
        (Submodule.smul_mem _ a (AffineSubspace.vsub_mem_direction (ihx trivial)
          (subset_affineSpan ℝ YV h0_mem)))
        (subset_affineSpan ℝ YV h0_mem)
  have hint_ne : (interior YV).Nonempty :=
    hYV_conv.interior_nonempty_iff_affineSpan_eq_top.2 hspan
  exact (hYV_conv.closure_interior_eq_closure_of_nonempty_interior hint_ne).trans
    hYV_closed.closure_eq

/-- **Sharp projected gradient contraction:** in a finite-dimensional real inner product space `E`,
let `Y : Set E` be closed and convex, `yStar ∈ Y` satisfy the first-order variational inequality
`∀ y ∈ Y, 0 ≤ ⟪g yStar, y - yStar⟫_ℝ`, `f` be `σ`-strongly convex on `Y` (`0 ≤ σ`) and `L`-smooth
on `Y` with gradient `g` (`0 < L`), and `0 ≤ β ≤ 2 / (σ + L)`. Then for all `y ∈ Y`,
`‖metricProj Y (y - β • g y) - yStar‖ ^ 2 ≤ (1 - σ * β) ^ 2 * ‖y - yStar‖ ^ 2`. -/
theorem norm_metricProj_sub_sq_le_sq_of_strongConvexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Y : Set E} (hY_closed : IsClosed Y)
    {yStar : E} (hyStar : yStar ∈ Y) {σ L β : ℝ} {f : E → ℝ} {g : E → E}
    (hf : StrongConvexOn Y σ f) (hg : IsLipschitzGradOn L f g Y)
    (hσ : 0 ≤ σ) (hL : 0 < L) (hβ0 : 0 ≤ β) (hβ_upper : β ≤ 2 / (σ + L))
    (hopt : ∀ y ∈ Y, 0 ≤ ⟪g yStar, y - yStar⟫_ℝ) {y : E} (hy : y ∈ Y) :
    ‖metricProj Y (y - β • g y) - yStar‖ ^ 2 ≤ (1 - σ * β) ^ 2 * ‖y - yStar‖ ^ 2 := by
  by_cases hy_eq : y = yStar
  · subst hy_eq
    rw [metricProj_sub_smul_eq_self_of_inner_nonneg hY_closed hf.1 hyStar hβ0 hopt]
    simp
  have hlow :=
    hf.add_add_le_of_hasFDerivWithinAt hyStar hy (hg.hasFDerivAt hyStar).hasFDerivWithinAt
  have hupp := hg.apply_le_add_inner_add_div_norm_sq hf.1 hyStar hy
  have hpos : 0 < ‖y - yStar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hy_eq))
  simp only [innerSL_apply_apply] at hlow
  have hσL : σ ≤ L := by nlinarith
  let V : Submodule ℝ E := Submodule.span ℝ ((· - yStar) '' Y)
  let YV : Set V := {v : V | yStar + (v : E) ∈ Y}
  let fV : V → ℝ := fun v ↦ f (yStar + (v : E))
  let gV : V → V := fun v ↦ V.orthogonalProjectionOnto (g (yStar + (v : E)))
  have hfV : StrongConvexOn YV σ fV := strongConvexOn_subspace_shift hf V
  have hgV : IsLipschitzGradOn L fV gV YV := isLipschitzGradOn_subspace_shift hg V
  have hcl : closure (interior YV) = YV :=
    closure_interior_subspace_shift hY_closed hf.1 hyStar
  have hfV_int : StrongConvexOn (interior YV) σ fV :=
    ⟨hfV.1.interior, fun a ha b hb s t hs ht hst ↦
      hfV.2 (interior_subset ha) (interior_subset hb) hs ht hst⟩
  have hgV_int : IsLipschitzGradOn L fV gV (interior YV) := hgV.subset interior_subset
  have hgV_cont : ContinuousOn gV (closure (interior YV)) := by
    rw [hcl]
    exact hgV.continuousOn_grad
  let v : V := ⟨y - yStar, Submodule.subset_span ⟨y, hy, rfl⟩⟩
  have hv_mem : v ∈ closure (interior YV) := by
    rw [hcl]
    simpa [YV, v] using hy
  have h0_mem : (0 : V) ∈ closure (interior YV) := by
    rw [hcl]
    simpa [YV] using hyStar
  have hsum_pos : 0 < σ + L := add_pos_of_nonneg_of_pos hσ hL
  have hnest := nesterov_interpolation_of_isOpen_closure hgV_int isOpen_interior hfV_int hσ
    hsum_pos hgV_cont hv_mem h0_mem
  set d : V := v - 0
  set Δ : V := gV v - gV 0
  have hd_norm : ‖d‖ = ‖y - yStar‖ := by
    dsimp only [d]
    rw [sub_zero]
    rfl
  have hΔ_norm : ‖Δ‖ = ‖V.starProjection (g y) - V.starProjection (g yStar)‖ := by
    dsimp only [Δ, gV, v]
    rw [← map_sub, Submodule.coe_zero, add_zero, add_sub_cancel, ← map_sub]
    change ‖((V.orthogonalProjectionOnto (g y - g yStar) : V) : E)‖ =
      ‖V.starProjection (g y - g yStar)‖
    rw [V.coe_orthogonalProjectionOnto_apply]
  have hΔd_in : ⟪Δ, d⟫_ℝ = ⟪V.starProjection (g y) - V.starProjection (g yStar), y - yStar⟫_ℝ := by
    dsimp only [Δ, d, gV, v]
    rw [sub_zero, Submodule.coe_inner, Submodule.coe_sub,
      V.coe_orthogonalProjectionOnto_apply, V.coe_orthogonalProjectionOnto_apply]
    simp
  rw [hd_norm, hΔ_norm, hΔd_in] at hnest
  have hnest_mul : σ * L * ‖y - yStar‖ ^ 2 +
      ‖V.starProjection (g y) - V.starProjection (g yStar)‖ ^ 2 ≤
      (σ + L) * ⟪V.starProjection (g y) - V.starProjection (g yStar), y - yStar⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_left hnest hsum_pos.le
    have hlhs : (σ + L) * ((σ * L / (σ + L)) * ‖y - yStar‖ ^ 2 +
        (1 / (σ + L)) * ‖V.starProjection (g y) - V.starProjection (g yStar)‖ ^ 2) =
        σ * L * ‖y - yStar‖ ^ 2 + ‖V.starProjection (g y) - V.starProjection (g yStar)‖ ^ 2 := by
      have hne : σ + L ≠ 0 := hsum_pos.ne'
      field_simp
    rwa [hlhs] at hmul
  have hmono : σ * ‖y - yStar‖ ^ 2 ≤
      ⟪V.starProjection (g y) - V.starProjection (g yStar), y - yStar⟫_ℝ := by
    have hv_YV : v ∈ YV := by simpa [YV, v] using hy
    have h0_YV : (0 : V) ∈ YV := by simpa [YV] using hyStar
    have hlow_V := hfV.add_add_le_of_hasFDerivWithinAt h0_YV hv_YV
      (hgV.hasFDerivAt h0_YV).hasFDerivWithinAt
    have hupp_V := hfV.add_add_le_of_hasFDerivWithinAt hv_YV h0_YV
      (hgV.hasFDerivAt hv_YV).hasFDerivWithinAt
    simp only [innerSL_apply_apply] at hlow_V hupp_V
    rw [← hd_norm, ← hΔd_in]
    have hnorm_rev : ‖(0 : V) - v‖ = ‖v - 0‖ := norm_sub_rev 0 v
    rw [hnorm_rev] at hupp_V
    have hin_eq : ⟪gV v - gV 0, v - 0⟫_ℝ = -⟪gV 0, v - 0⟫_ℝ - ⟪gV v, 0 - v⟫_ℝ := by
      rw [inner_sub_left, show (0 : V) - v = -(v - 0) by abel, inner_neg_right]
      ring
    linarith
  have hproj_le := norm_metricProj_sub_le_sub_starProjection hY_closed hf.1 hyStar hβ0 hopt hy
  have hproj_sq : ‖metricProj Y (y - β • g y) - yStar‖ ^ 2 ≤
      ‖(y - yStar) - β • (V.starProjection (g y) - V.starProjection (g yStar))‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hproj_le 2
  have hexp : ‖(y - yStar) - β • (V.starProjection (g y) - V.starProjection (g yStar))‖ ^ 2 =
      ‖y - yStar‖ ^ 2 - 2 * β * ⟪V.starProjection (g y) - V.starProjection (g yStar), y - yStar⟫_ℝ +
        β ^ 2 * ‖V.starProjection (g y) - V.starProjection (g yStar)‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hβ0, real_inner_smul_right,
      real_inner_comm, mul_pow]
    ring
  have hβ_mul : β * (σ + L) ≤ 2 := (le_div_iff₀ hsum_pos).1 hβ_upper
  have hcoeff : 0 ≤ 2 - β * (σ + L) := by linarith
  have h1 : β * (2 - β * (σ + L)) * (σ * ‖y - yStar‖ ^ 2) ≤
      β * (2 - β * (σ + L)) * ⟪V.starProjection (g y) - V.starProjection (g yStar), y - yStar⟫_ℝ :=
    mul_le_mul_of_nonneg_left hmono (mul_nonneg hβ0 hcoeff)
  have h2 : β ^ 2 * (σ * L * ‖y - yStar‖ ^ 2 +
      ‖V.starProjection (g y) - V.starProjection (g yStar)‖ ^ 2) ≤
      β ^ 2 * ((σ + L) * ⟪V.starProjection (g y) - V.starProjection (g yStar), y - yStar⟫_ℝ) :=
    mul_le_mul_of_nonneg_left hnest_mul (sq_nonneg β)
  have h3 : 0 ≤ β ^ 2 * (L - σ) * σ * ‖y - yStar‖ ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg β) (sub_nonneg.2 hσL)) hσ) (sq_nonneg _)
  nlinarith

/-- **Projected gradient contraction (`β ≤ 1 / L`):** in a finite-dimensional real inner product
space `E`, if `Y : Set E` is closed and convex, `yStar ∈ Y` satisfies
`∀ y ∈ Y, 0 ≤ ⟪g yStar, y - yStar⟫_ℝ`, `f` is `σ`-strongly convex on `Y` (`0 ≤ σ`) and `L`-smooth
on `Y` with gradient `g` (`0 < L`), and `0 < β ≤ 1 / L`, then for all `y ∈ Y`,
`‖metricProj Y (y - β • g y) - yStar‖ ^ 2 ≤ (1 - σ * β) * ‖y - yStar‖ ^ 2`. -/
theorem norm_metricProj_sub_sq_le_of_strongConvexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Y : Set E} (hY_closed : IsClosed Y)
    {yStar : E} (hyStar : yStar ∈ Y) {σ L β : ℝ} {f : E → ℝ} {g : E → E}
    (hf : StrongConvexOn Y σ f) (hg : IsLipschitzGradOn L f g Y)
    (hσ : 0 ≤ σ) (hL : 0 < L) (hβ0 : 0 < β) (hβL : β ≤ 1 / L)
    (hopt : ∀ y ∈ Y, 0 ≤ ⟪g yStar, y - yStar⟫_ℝ) {y : E} (hy : y ∈ Y) :
    ‖metricProj Y (y - β • g y) - yStar‖ ^ 2 ≤ (1 - σ * β) * ‖y - yStar‖ ^ 2 := by
  by_cases hy_eq : y = yStar
  · subst hy_eq
    rw [metricProj_sub_smul_eq_self_of_inner_nonneg hY_closed hf.1 hyStar hβ0.le hopt]
    simp
  have hlow :=
    hf.add_add_le_of_hasFDerivWithinAt hyStar hy (hg.hasFDerivAt hyStar).hasFDerivWithinAt
  have hupp := hg.apply_le_add_inner_add_div_norm_sq hf.1 hyStar hy
  have hpos : 0 < ‖y - yStar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hy_eq))
  simp only [innerSL_apply_apply] at hlow
  have hσL : σ ≤ L := by nlinarith
  have hsum_pos : 0 < σ + L := add_pos_of_nonneg_of_pos hσ hL
  have hβ_upper : β ≤ 2 / (σ + L) := by
    have h1L : 1 / L ≤ 2 / (σ + L) := by
      rw [div_le_div_iff₀ hL hsum_pos]
      linarith
    exact hβL.trans h1L
  have hsq := norm_metricProj_sub_sq_le_sq_of_strongConvexOn hY_closed hyStar hf hg hσ hL hβ0.le
    hβ_upper hopt hy
  have hσβ_le : σ * β ≤ 1 := by
    calc σ * β ≤ L * β := mul_le_mul_of_nonneg_right hσL hβ0.le
      _ ≤ L * (1 / L) := mul_le_mul_of_nonneg_left hβL hL.le
      _ = 1 := mul_one_div_cancel hL.ne'
  have hσβ_nn : 0 ≤ σ * β := mul_nonneg hσ hβ0.le
  have hfac : (1 - σ * β) ^ 2 ≤ 1 - σ * β := by nlinarith
  exact hsq.trans (mul_le_mul_of_nonneg_right hfac (sq_nonneg _))

end ProjectedContraction

/-! ### Closed graph and limit preservation for normal cones -/

section NormalConeGraph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For a closed set `Y : Set E`, the graph `{p : E × E | p.2 ∈ normalCone Y p.1}` of the convex
normal cone is closed in `E × E`. -/
theorem isClosed_normalCone_graph {Y : Set E} (hY : IsClosed Y) :
    IsClosed {p : E × E | p.2 ∈ normalCone Y p.1} := by
  have hset : {p : E × E | p.2 ∈ normalCone Y p.1} =
      (Prod.fst ⁻¹' Y) ∩ ⋂ y ∈ Y, {p : E × E | ⟪p.2, y - p.1⟫_ℝ ≤ 0} := by
    ext p
    simp [mem_normalCone_iff]
  rw [hset]
  refine (hY.preimage continuous_fst).inter (isClosed_biInter fun y _ ↦ ?_)
  exact isClosed_le (continuous_snd.inner (continuous_const.sub continuous_fst)) continuous_const

end NormalConeGraph

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_sq_fin2 (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2]
  ring

private lemma isLipschitzGradOn_half_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ} (hL : 0 ≤ L) :
    IsLipschitzGradOn L (fun x : E ↦ (L / 2) * ‖x‖ ^ 2) (fun x : E ↦ L • x) univ := by
  refine PaperLib.Optimization.isLipschitzGradOn_iff.2 ⟨hL, fun x _ ↦ ?_, fun x y _ _ ↦ ?_⟩
  · have hd : HasFDerivAt (fun z : E ↦ (L / 2) * ‖z‖ ^ 2) ((L / 2) • (2 • innerSL ℝ x)) x :=
      ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_smul (L / 2)
    refine hd.congr_fderiv ?_
    ext w
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, innerSL_apply_apply, real_inner_smul_left]
    ring
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg hL]

/-- **Subspace-projected contraction witness on `EuclideanSpace ℝ (Fin 2)`:** on the 1D closed
convex segment `Y = [0, 1] × {0}` with minimizer `yStar = (0, 0)`, the potential
`f(y₀, y₁) = (1 / 2) * y₀ ^ 2 + 2 * y₀ * y₁` is `1`-strongly convex and `3`-smooth on `Y` with
`∀ y ∈ Y, 0 ≤ ⟪g yStar, y - yStar⟫_ℝ`, yet the ambient gradient `g(y₀, y₁) = (y₀ + 2 * y₁, 2 * y₀)`
violates Baillon–Haddad cocoercivity on `Y` (for every `0 < L' < 5`, and in particular `L' = 3`),
while projected gradient descent onto `Y` still satisfies the `(1 - β)` contraction bound for all
`0 < β ≤ 1 / 3`. -/
theorem projectedContraction_subspace_witness :
    let Y : Set (EuclideanSpace ℝ (Fin 2)) := {y | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ y 1 = 0}
    let yStar : EuclideanSpace ℝ (Fin 2) := 0
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (1 / 2 : ℝ) * (y 0) ^ 2 + 2 * (y 0) * (y 1)
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun y ↦ WithLp.toLp 2 ![y 0 + 2 * y 1, 2 * y 0]
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    IsClosed Y ∧ Convex ℝ Y ∧ yStar ∈ Y ∧ StrongConvexOn Y 1 f ∧
      IsLipschitzGradOn 3 f g Y ∧ (∀ y ∈ Y, 0 ≤ ⟪g yStar, y - yStar⟫_ℝ) ∧
      x₁ ∈ Y ∧ ¬ ((1 / 3 : ℝ) * ‖g x₁ - g yStar‖ ^ 2 ≤ ⟪g x₁ - g yStar, x₁ - yStar⟫_ℝ) ∧
      (∀ β : ℝ, 0 < β → β ≤ 1 / 3 → ∀ y ∈ Y,
        ‖metricProj Y (y - β • g y) - yStar‖ ^ 2 ≤ (1 - 1 * β) * ‖y - yStar‖ ^ 2) := by
  intro Y yStar f g x₁
  have hY_eq : Y = ({y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ Icc (0 : ℝ) 1} ∩
      {y : EuclideanSpace ℝ (Fin 2) | y 1 = 0}) := by
    ext y
    simp [Y, and_assoc]
  have hproj0 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
  have hproj1 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
  have hY_closed : IsClosed Y := by
    rw [hY_eq]
    exact (isClosed_Icc.preimage hproj0).inter (isClosed_eq hproj1 continuous_const)
  have hY_conv : Convex ℝ Y := by
    intro u hu v hv a b ha hb hab
    refine ⟨?_, ?_, ?_⟩
    · change 0 ≤ a * u 0 + b * v 0
      nlinarith [hu.1, hv.1]
    · change a * u 0 + b * v 0 ≤ 1
      have h1 : a * u 0 + b * v 0 ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hu.2.1 ha) (mul_le_mul_of_nonneg_left hv.2.1 hb)
      linarith
    · change a * u 1 + b * v 1 = 0
      rw [hu.2.2, hv.2.2, mul_zero, mul_zero, add_zero]
  have hyStar : yStar ∈ Y := ⟨le_rfl, zero_le_one, rfl⟩
  have hf_sc : StrongConvexOn Y 1 f := by
    refine ⟨hY_conv, fun u hu v hv a b ha hb hab ↦ ?_⟩
    dsimp only [f]
    have hcomb1 : (a • u + b • v) 1 = 0 := (hY_conv hu hv ha hb hab).2.2
    have hnorm : ‖u - v‖ ^ 2 = (u 0 - v 0) ^ 2 := by
      rw [norm_sq_fin2]
      simp [hu.2.2, hv.2.2]
    rw [hcomb1, hu.2.2, hv.2.2, hnorm]
    simp only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply, mul_zero, add_zero]
    obtain rfl : b = 1 - a := by linarith
    nlinarith [sq_nonneg (u 0 - v 0)]
  have hg_smooth : IsLipschitzGradOn 3 f g Y := by
    refine PaperLib.Optimization.isLipschitzGradOn_iff.2 ⟨by norm_num, fun x _ ↦ ?_,
      fun u hu v hv ↦ ?_⟩
    · let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
      let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
      have hd0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) p0 x := p0.hasFDerivAt
      have hd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) p1 x := p1.hasFDerivAt
      have hterm1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (y 0) ^ 2)
          ((1 / 2 : ℝ) • ((2 • (x 0) ^ (2 - 1)) • p0)) x :=
        (hd0.pow 2).const_mul (1 / 2 : ℝ)
      have hterm2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * (y 0) * (y 1))
          ((2 * (x 0)) • p1 + (x 1) • (2 • p0)) x :=
        ((hd0.const_mul (2 : ℝ)).mul hd1).congr_fderiv (by ext y; simp)
      refine (hterm1.add hterm2).congr_fderiv ?_
      ext w
      simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, innerSL_apply_apply, inner_fin2,
        p0, p1, PiLp.proj_apply, g, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · have hsq : ‖g u - g v‖ ^ 2 ≤ (3 * ‖u - v‖) ^ 2 := by
        rw [norm_sq_fin2, mul_pow, norm_sq_fin2]
        have hu1 : u 1 = 0 := hu.2.2
        have hv1 : v 1 = 0 := hv.2.2
        have h0 : (g u - g v) 0 = u 0 - v 0 := by
          simp [g, hu1, hv1]
        have h1 : (g u - g v) 1 = 2 * (u 0 - v 0) := by
          simp [g]
          ring
        have hd0 : (u - v) 0 = u 0 - v 0 := rfl
        have hd1 : (u - v) 1 = 0 := by
          simp [hu1, hv1]
        rw [h0, h1, hd0, hd1]
        nlinarith [sq_nonneg (u 0 - v 0)]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).1
        (by simpa [mul_pow] using hsq)
  have hopt : ∀ y ∈ Y, 0 ≤ ⟪g yStar, y - yStar⟫_ℝ := fun y _ ↦ by
    have hg0 : g yStar = 0 := by
      ext i
      fin_cases i <;> simp [g, yStar]
    rw [hg0, inner_zero_left]
  have hx1_mem : x₁ ∈ Y := ⟨by norm_num [x₁], by norm_num [x₁], by simp [x₁]⟩
  have hfail_bh : ¬ ((1 / 3 : ℝ) * ‖g x₁ - g yStar‖ ^ 2 ≤ ⟪g x₁ - g yStar, x₁ - yStar⟫_ℝ) := by
    rw [norm_sq_fin2, inner_fin2]
    have hg0 : g yStar = 0 := by
      ext i
      fin_cases i <;> simp [g, yStar]
    rw [hg0, sub_zero, sub_zero]
    simp only [x₁, g, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  refine ⟨hY_closed, hY_conv, hyStar, hf_sc, hg_smooth, hopt, hx1_mem, hfail_bh,
    fun β hβ0 hβL y hy ↦ ?_⟩
  exact norm_metricProj_sub_sq_le_of_strongConvexOn hY_closed hyStar hf_sc hg_smooth
    zero_le_one (by norm_num) hβ0 hβL hopt hy

/-- **Step-size sharpness witness above `2 / (σ + L)`:** on any nontrivial complete real inner
product space `E` and for any `0 < σ < L` and `β > 2 / (σ + L)`, there exist a closed convex set
`Y : Set E`, `yStar ∈ Y`, and a `σ`-strongly convex, `L`-smooth potential `f` with gradient `g`
satisfying `∀ y ∈ Y, 0 ≤ ⟪g yStar, y - yStar⟫_ℝ`, together with `y ∈ Y` (`y ≠ yStar`) where the
projected gradient step fails the `(1 - σ * β) ^ 2` contraction bound. -/
theorem not_projectedContraction_of_two_div_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E] {σ L β : ℝ}
    (hσ : 0 < σ) (hσL : σ < L) (hβ : 2 / (σ + L) < β) :
    ∃ (Y : Set E) (yStar : E) (f : E → ℝ) (g : E → E),
      IsClosed Y ∧ yStar ∈ Y ∧ StrongConvexOn Y σ f ∧ IsLipschitzGradOn L f g Y ∧
        (∀ y ∈ Y, 0 ≤ ⟪g yStar, y - yStar⟫_ℝ) ∧
        ∃ y ∈ Y, y ≠ yStar ∧
          ¬ (‖metricProj Y (y - β • g y) - yStar‖ ^ 2 ≤ (1 - σ * β) ^ 2 * ‖y - yStar‖ ^ 2) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  let e : E := (‖v‖⁻¹) • v
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  have he_ne : e ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at he_norm
    norm_num at he_norm
  have hL_pos : 0 < L := hσ.trans hσL
  let f : E → ℝ := fun x ↦ (L / 2) * ‖x‖ ^ 2
  let g : E → E := fun x ↦ L • x
  have hf_sc : StrongConvexOn univ σ f :=
    (TauCeti.strongConvexOn_half_mul_norm_sq L).mono hσL.le
  have hg_smooth : IsLipschitzGradOn L f g univ :=
    isLipschitzGradOn_half_mul_norm_sq hL_pos.le
  refine ⟨univ, 0, f, g, isClosed_univ, mem_univ 0, hf_sc, hg_smooth,
    fun y _ ↦ by simp [g], e, mem_univ e, he_ne, ?_⟩
  rw [metricProj_eq_self (mem_univ _), sub_zero, sub_zero]
  have hstep : e - β • g e = (1 - L * β) • e := by
    dsimp only [g]
    rw [smul_smul, mul_comm β L, sub_smul, one_smul]
  rw [hstep, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he_norm, one_pow, mul_one]
  have hsum_pos : 0 < σ + L := add_pos hσ hL_pos
  have hβ_pos : 0 < β := lt_trans (div_pos two_pos hsum_pos) hβ
  have hmul_gt : 2 < (σ + L) * β := (div_lt_iff₀' hsum_pos).1 hβ
  have hdiff_pos : 0 < (L - σ) * β * ((σ + L) * β - 2) :=
    mul_pos (mul_pos (sub_pos.2 hσL) hβ_pos) (sub_pos.2 hmul_gt)
  have hid : (1 - L * β) ^ 2 - (1 - σ * β) ^ 2 = (L - σ) * β * ((σ + L) * β - 2) := by
    ring
  linarith

/-- **Step-size sharpness witness for the linear `(1 - σ * β)` contraction factor:** on any
nontrivial complete real inner product space `E`, for `σ = L = 1` and any `β > 2 / (1 + 1) = 1`,
the projected gradient step on `Y = Set.univ` for `f x = (1 / 2) * ‖x‖ ^ 2` fails the
`(1 - 1 * β) * ‖y - yStar‖ ^ 2` bound. -/
theorem not_projectedContraction_linear_of_two_div_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E] {β : ℝ}
    (hβ : (2 : ℝ) / (1 + 1) < β) :
    ∃ (Y : Set E) (yStar : E) (f : E → ℝ) (g : E → E),
      IsClosed Y ∧ yStar ∈ Y ∧ StrongConvexOn Y 1 f ∧ IsLipschitzGradOn 1 f g Y ∧
        (∀ y ∈ Y, 0 ≤ ⟪g yStar, y - yStar⟫_ℝ) ∧
        ∃ y ∈ Y, y ≠ yStar ∧
          ¬ (‖metricProj Y (y - β • g y) - yStar‖ ^ 2 ≤ (1 - 1 * β) * ‖y - yStar‖ ^ 2) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let f : E → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let g : E → E := fun x ↦ (1 : ℝ) • x
  refine ⟨univ, 0, f, g, isClosed_univ, mem_univ 0,
    TauCeti.strongConvexOn_half_mul_norm_sq 1,
    isLipschitzGradOn_half_mul_norm_sq zero_le_one,
    fun y _ ↦ by simp [g], v, mem_univ v, hv, ?_⟩
  have hβ1 : 1 < β := by linarith
  have hv_pos : 0 < ‖v - 0‖ ^ 2 := by
    rw [sub_zero]
    exact sq_pos_of_pos (norm_pos_iff.2 hv)
  have hrhs_neg : (1 - 1 * β) * ‖v - 0‖ ^ 2 < 0 :=
    mul_neg_of_neg_of_pos (by linarith) hv_pos
  have hlhs_nn : 0 ≤ ‖metricProj univ (v - β • g v) - 0‖ ^ 2 := sq_nonneg _
  linarith

end Witnesses

end Optimization
