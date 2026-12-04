/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Optimization.Conic.ProperCone
public import Mathlib.Analysis.Convex.Cone.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Cone Forward Invariance (Redheffer–Walter) in Real Banach Spaces

This module formalizes the Redheffer–Walter (1975) forward invariance theorem for a closed convex
cone `K : ProperCone ℝ E` with nonempty interior in an arbitrary real normed or Banach space
`E : Type u` (without `[ProperSpace E]`), for both classical `HasDerivAt`/`HasDerivWithinAt`
trajectories and Carathéodory / mild integral trajectories.

## Main declarations

* `ODE.exists_dual_nonneg_eq_zero_pos_interior`: Hahn–Banach separation lemma producing a
  supporting continuous linear functional `f : StrongDual ℝ E` with `0 ≤ f` on `K`, `f y = 0` at
  `y ∈ frontier (K : Set E)`, and `0 < f e` at `e ∈ interior (K : Set E)`.
* `ODE.mem_cone_of_dual_tangent_nonneg`, `ODE.mem_cone_of_dual_tangent_nonneg_within`:
  Redheffer–Walter cone invariance on `[0, T)` for classical `HasDerivAt`/`HasDerivWithinAt`
  solutions of locally Lipschitz non-autonomous vector fields in arbitrary real normed spaces.
* `ODE.mem_cone_of_dual_tangent_nonneg_mild_ae`, `ODE.mem_cone_of_dual_tangent_nonneg_mild`:
  Carathéodory / mild integral cone invariance on `[0, T)` for `L¹`-Carathéodory locally
  Lipschitz vector fields in arbitrary real Banach spaces.
* `ODE.forwardSol_mem_cone_of_dual_tangent_nonneg`, `ODE.existsUnique_sol_cone_of_lipschitz`:
  global existence, uniqueness, and forward cone invariance on `[a, b]` for globally
  `L¹`-Carathéodory-Lipschitz vector fields.
* `ODE.cone_invariance_euclidean_fin_two_witness`, `ODE.cone_invariance_linfty_witness`,
  `ODE.cone_invariance_tangent_sharp`: non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)` and
  on the non-proper infinite-dimensional Banach space `L∞([0, 1])`, plus a boundary-tangency
  sharpness counterexample.

## Source notes

None.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace ODE

universe u

/-! ### Dual supporting functionals and private cone gauge helpers -/

section DualSupport

/-- **Supporting functional lemma for a solid closed convex cone.**
Given a closed convex cone `K : ProperCone ℝ E`, an interior point `e ∈ interior (K : Set E)`,
and a boundary point `y ∈ frontier (K : Set E)`, there exists `f : StrongDual ℝ E` such that
`0 ≤ f x` for all `x ∈ K`, `f y = 0`, and `0 < f e`. -/
theorem exists_dual_nonneg_eq_zero_pos_interior {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : ProperCone ℝ E} {e y : E}
    (he : e ∈ interior (K : Set E)) (hy : y ∈ frontier (K : Set E)) :
    ∃ f : StrongDual ℝ E, (∀ x ∈ K, 0 ≤ f x) ∧ f y = 0 ∧ 0 < f e := by
  have hy_mem : y ∈ K := by
    have hcl : y ∈ closure (K : Set E) := hy.1
    rwa [K.isClosed.closure_eq] at hcl
  have hy_not_int : y ∉ interior (K : Set E) := hy.2
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open K.convex.interior isOpen_interior hy_not_int
  have hcl_int : closure (interior (K : Set E)) = (K : Set E) := by
    rw [K.convex.closure_interior_eq_closure_of_nonempty_interior ⟨e, he⟩, K.isClosed.closure_eq]
  have hle_K : ∀ x ∈ K, f y ≤ f x := by
    have hclosed : IsClosed {x : E | f y ≤ f x} := isClosed_Ici.preimage f.continuous
    have hsub : interior (K : Set E) ⊆ {x : E | f y ≤ f x} := fun b hb ↦ (hf b hb).le
    have hcl_sub : closure (interior (K : Set E)) ⊆ {x : E | f y ≤ f x} :=
      closure_minimal hsub hclosed
    rw [hcl_int] at hcl_sub
    exact fun x hx ↦ hcl_sub hx
  have hfy_le_zero : f y ≤ 0 := by simpa only [map_zero] using hle_K 0 K.zero_mem
  have hfy_nonneg : 0 ≤ f y := by
    have h2 : f y ≤ f ((2 : ℝ) • y) := hle_K ((2 : ℝ) • y) (K.smul_mem hy_mem (by norm_num))
    rw [map_smul, smul_eq_mul] at h2
    linarith
  have hfy : f y = 0 := le_antisymm hfy_le_zero hfy_nonneg
  refine ⟨f, fun x hx ↦ ?_, hfy, ?_⟩
  · simpa only [hfy] using hle_K x hx
  · simpa only [hfy] using hf e he

end DualSupport

section ConeGauge

private lemma eq_top_of_zero_mem_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ProperCone ℝ E} (h0 : (0 : E) ∈ interior (K : Set E)) : (K : Set E) = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro x
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0
  rcases eq_or_ne x 0 with rfl | hx
  · exact K.zero_mem
  have hscaled : ((r / (2 * ‖x‖)) • x) ∈ Metric.ball (0 : E) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    calc r / (2 * ‖x‖) * ‖x‖ = r / 2 := by field_simp [hnx]
      _ < r := half_lt_self hr_pos
  have hmem : (r / (2 * ‖x‖)) • x ∈ K := interior_subset (hr_sub hscaled)
  have hpos : 0 < 2 * ‖x‖ / r := by positivity
  have hback := K.smul_mem hmem hpos.le
  rwa [smul_smul, show (2 * ‖x‖ / r) * (r / (2 * ‖x‖)) = 1 by
    field_simp [hr_pos.ne', norm_ne_zero_iff.mpr hx], one_smul] at hback

private noncomputable def coneGauge {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [Module ℝ E] (K : ProperCone ℝ E) (e x : E) : ℝ :=
  sInf {c : ℝ | x + c • e ∈ K}

private lemma coneGauge_nonempty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ProperCone ℝ E} {e : E} {r : ℝ} (hr : 0 < r) (hball : Metric.closedBall e r ⊆ K)
    (x : E) : (‖x‖ / r) ∈ {c : ℝ | x + c • e ∈ K} := by
  change x + (‖x‖ / r) • e ∈ K
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hball_pt : e + (r / ‖x‖) • x ∈ Metric.closedBall e r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)]
  have hmem := hball hball_pt
  have hscale : 0 ≤ ‖x‖ / r := by positivity
  have hres := K.smul_mem hmem hscale
  rw [smul_add, smul_smul, show (‖x‖ / r) * (r / ‖x‖) = 1 by
    field_simp [hr.ne', norm_ne_zero_iff.mpr hx], one_smul, add_comm] at hres
  exact hres

private lemma coneGauge_bddBelow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ProperCone ℝ E} {e : E} (he : e ∈ interior (K : Set E))
    (h0 : (0 : E) ∉ interior (K : Set E)) (x : E) :
    BddBelow {c : ℝ | x + c • e ∈ K} := by
  have h0_front : (0 : E) ∈ frontier (K : Set E) := by
    rw [K.isClosed.frontier_eq]
    exact ⟨K.zero_mem, h0⟩
  obtain ⟨f₀, hf₀_nn, -, hf₀_e⟩ := exists_dual_nonneg_eq_zero_pos_interior he h0_front
  refine ⟨-f₀ x / f₀ e, fun c hc ↦ ?_⟩
  have hnonneg : 0 ≤ f₀ (x + c • e) := hf₀_nn _ hc
  rw [map_add, map_smul, smul_eq_mul] at hnonneg
  rw [div_le_iff₀ hf₀_e]
  linarith

private lemma coneGauge_mem_cone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ProperCone ℝ E} {e : E} {r : ℝ} (he : e ∈ interior (K : Set E))
    (h0 : (0 : E) ∉ interior (K : Set E)) (hr : 0 < r) (hball : Metric.closedBall e r ⊆ K)
    (x : E) : x + coneGauge K e x • e ∈ K := by
  have hclosed : IsClosed {c : ℝ | x + c • e ∈ K} :=
    K.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const))
  exact hclosed.csInf_mem ⟨‖x‖ / r, coneGauge_nonempty hr hball x⟩ (coneGauge_bddBelow he h0 x)

private lemma coneGauge_le_of_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ProperCone ℝ E} {e : E} (he : e ∈ interior (K : Set E))
    (h0 : (0 : E) ∉ interior (K : Set E)) {x : E} {c : ℝ} (hc : x + c • e ∈ K) :
    coneGauge K e x ≤ c :=
  csInf_le (coneGauge_bddBelow he h0 x) hc

private lemma coneGauge_le_zero_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ProperCone ℝ E} {e : E} {r : ℝ} (he : e ∈ interior (K : Set E))
    (h0 : (0 : E) ∉ interior (K : Set E)) (hr : 0 < r) (hball : Metric.closedBall e r ⊆ K)
    (x : E) : coneGauge K e x ≤ 0 ↔ x ∈ K := by
  constructor
  · intro hle
    have h1 := coneGauge_mem_cone he h0 hr hball x
    have h2 : (-coneGauge K e x) • e ∈ K := K.smul_mem (interior_subset he) (by linarith)
    have hsum := K.add_mem h1 h2
    rwa [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero] at hsum
  · intro hx
    exact coneGauge_le_of_mem he h0 (by simpa only [zero_smul, add_zero] using hx)

private lemma coneGauge_lt_zero_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ProperCone ℝ E} {e : E} {r : ℝ} (he : e ∈ interior (K : Set E))
    (h0 : (0 : E) ∉ interior (K : Set E)) (hr : 0 < r) (hball : Metric.closedBall e r ⊆ K)
    (x : E) : coneGauge K e x < 0 ↔ x ∈ interior (K : Set E) := by
  constructor
  · intro hlt
    set δ : ℝ := -coneGauge K e x
    have hδ : 0 < δ := neg_pos.mpr hlt
    have h1 : x - δ • e ∈ K := by
      simpa only [δ, neg_smul, sub_neg_eq_add] using coneGauge_mem_cone he h0 hr hball x
    refine mem_interior.mpr ⟨Metric.ball x (δ * r), fun z hz ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (mul_pos hδ hr)⟩
    have hz_ball : e + δ⁻¹ • (z - x) ∈ Metric.closedBall e r := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
      have hzx : ‖z - x‖ < δ * r := by simpa only [Metric.mem_ball, dist_eq_norm] using hz
      rw [inv_mul_le_iff₀ hδ]
      exact hzx.le
    have h2 : δ • (e + δ⁻¹ • (z - x)) ∈ K := K.smul_mem (hball hz_ball) hδ.le
    have hadd := K.add_mem h1 h2
    rw [smul_add, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul] at hadd
    rwa [show x - δ • e + (δ • e + (z - x)) = z by abel] at hadd
  · intro hx_int
    have hnhds : (K : Set E) ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx_int
    have htend : Tendsto (fun t : ℝ ↦ x - t • e) (𝓝 (0 : ℝ)) (𝓝 x) := by
      have h1 : Tendsto (fun t : ℝ ↦ t • e) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) • e)) :=
        (tendsto_id (α := ℝ)).smul_const e
      simpa only [zero_smul, sub_zero] using (tendsto_const_nhds (x := x)).sub h1
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp (htend hnhds)
    have hmem : x + (-(δ / 2)) • e ∈ K := by
      have hpt : (δ / 2 : ℝ) ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by positivity)]
        linarith
      have hsub : x - (δ / 2 : ℝ) • e ∈ K := hδ_sub hpt
      rwa [sub_eq_add_neg, ← neg_smul] at hsub
    exact (coneGauge_le_of_mem he h0 hmem).trans_lt (by linarith)

private lemma coneGauge_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ProperCone ℝ E} {e : E} {r : ℝ} (he : e ∈ interior (K : Set E))
    (h0 : (0 : E) ∉ interior (K : Set E)) (hr : 0 < r) (hball : Metric.closedBall e r ⊆ K)
    (x : E) (c : ℝ) : coneGauge K e (x + c • e) = coneGauge K e x - c := by
  refine le_antisymm ?_ ?_
  · have h1 := coneGauge_mem_cone he h0 hr hball x
    have h2 : (x + c • e) + (coneGauge K e x - c) • e ∈ K := by
      rwa [add_assoc, ← add_smul, show c + (coneGauge K e x - c) = coneGauge K e x by ring]
    exact coneGauge_le_of_mem he h0 h2
  · have h1 := coneGauge_mem_cone he h0 hr hball (x + c • e)
    have h2 : x + (coneGauge K e (x + c • e) + c) • e ∈ K := by
      rwa [add_comm (coneGauge K e (x + c • e)) c, add_smul, ← add_assoc]
    linarith [coneGauge_le_of_mem he h0 h2]

private lemma add_coneGauge_smul_mem_frontier {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : ProperCone ℝ E} {e : E} {r : ℝ} (he : e ∈ interior (K : Set E))
    (h0 : (0 : E) ∉ interior (K : Set E)) (hr : 0 < r) (hball : Metric.closedBall e r ⊆ K)
    (x : E) : x + coneGauge K e x • e ∈ frontier (K : Set E) := by
  have hmem : x + coneGauge K e x • e ∈ K := coneGauge_mem_cone he h0 hr hball x
  have hgauge : coneGauge K e (x + coneGauge K e x • e) = 0 := by
    rw [coneGauge_add_smul he h0 hr hball, sub_self]
  have hnot_int : x + coneGauge K e x • e ∉ interior (K : Set E) := by
    rw [← coneGauge_lt_zero_iff he h0 hr hball, hgauge]
    exact lt_irrefl 0
  rw [K.isClosed.frontier_eq]
  exact ⟨hmem, hnot_int⟩

private lemma lipschitzWith_coneGauge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ProperCone ℝ E} {e : E} {r : ℝ} (he : e ∈ interior (K : Set E))
    (h0 : (0 : E) ∉ interior (K : Set E)) (hr : 0 < r) (hball : Metric.closedBall e r ⊆ K) :
    LipschitzWith r⁻¹.toNNReal (coneGauge K e) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hr.le), Real.dist_eq, dist_eq_norm]
  have hbound : ∀ a b : E, coneGauge K e a - coneGauge K e b ≤ r⁻¹ * ‖a - b‖ := by
    intro a b
    have h1 := coneGauge_nonempty hr hball (a - b)
    have h2 := coneGauge_mem_cone he h0 hr hball b
    have hsum := K.add_mem h1 h2
    rw [show (a - b) + (‖a - b‖ / r) • e + (b + coneGauge K e b • e) =
      a + (coneGauge K e b + ‖a - b‖ / r) • e by rw [add_smul]; abel] at hsum
    have hle := coneGauge_le_of_mem he h0 hsum
    linarith [show ‖a - b‖ / r = r⁻¹ * ‖a - b‖ by ring]
  have hyx := hbound y x
  rw [norm_sub_rev] at hyx
  exact abs_le.mpr ⟨by linarith, hbound x y⟩

private lemma exists_normalized_dual_of_coneGauge {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : ProperCone ℝ E} {e : E} {r : ℝ} (he : e ∈ interior (K : Set E))
    (h0 : (0 : E) ∉ interior (K : Set E)) (hr : 0 < r) (hball : Metric.closedBall e r ⊆ K)
    (x : E) : ∃ f : StrongDual ℝ E, (∀ z ∈ K, 0 ≤ f z) ∧
      f (x + coneGauge K e x • e) = 0 ∧ f e = 1 ∧ ‖f‖ ≤ r⁻¹ ∧
      (∀ z : E, -f z ≤ coneGauge K e z) ∧ (-f x = coneGauge K e x) := by
  have hy_front := add_coneGauge_smul_mem_frontier he h0 hr hball x
  obtain ⟨f₀, hf₀_nn, hf₀_y, hf₀_e⟩ := exists_dual_nonneg_eq_zero_pos_interior he hy_front
  let f : StrongDual ℝ E := (f₀ e)⁻¹ • f₀
  have hfe : f e = 1 := by
    change (f₀ e)⁻¹ * f₀ e = 1
    exact inv_mul_cancel₀ hf₀_e.ne'
  have hf_nn : ∀ z ∈ K, 0 ≤ f z := fun z hz ↦ by
    change 0 ≤ (f₀ e)⁻¹ * f₀ z
    exact mul_nonneg (inv_nonneg.mpr hf₀_e.le) (hf₀_nn z hz)
  have hf_y : f (x + coneGauge K e x • e) = 0 := by
    change (f₀ e)⁻¹ * f₀ (x + coneGauge K e x • e) = 0
    rw [hf₀_y, mul_zero]
  have hf_norm : ‖f‖ ≤ r⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hr.le) fun w ↦ ?_
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hplus : e + (r / ‖w‖) • w ∈ Metric.closedBall e r := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hw_pos.ne']
    have hminus : e - (r / ‖w‖) • w ∈ Metric.closedBall e r := by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hw_pos.ne']
    have hp := hf_nn _ (hball hplus)
    have hm := hf_nn _ (hball hminus)
    rw [map_add, map_smul, smul_eq_mul, hfe] at hp
    rw [map_sub, map_smul, smul_eq_mul, hfe] at hm
    have habs : |(r / ‖w‖) * f w| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos (div_pos hr hw_pos), div_mul_eq_mul_div, div_le_one hw_pos] at habs
    have hfw : |f w| ≤ r⁻¹ * ‖w‖ := by
      rw [← div_eq_inv_mul, le_div_iff₀' hr]
      linarith
    simpa only [Real.norm_eq_abs] using hfw
  have hle : ∀ z : E, -f z ≤ coneGauge K e z := fun z ↦ by
    have hnn := hf_nn _ (coneGauge_mem_cone he h0 hr hball z)
    rw [map_add, map_smul, smul_eq_mul, hfe, mul_one] at hnn
    linarith
  have heq : -f x = coneGauge K e x := by
    have h0' := hf_y
    rw [map_add, map_smul, smul_eq_mul, hfe, mul_one] at h0'
    linarith
  exact ⟨f, hf_nn, hf_y, hfe, hf_norm, hle, heq⟩

private lemma exists_closedBall_subset_cone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ProperCone ℝ E} {e : E} (he : e ∈ interior (K : Set E)) :
    ∃ r > 0, Metric.closedBall e r ⊆ K := by
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp isOpen_interior e he
  exact ⟨r₀ / 2, half_pos hr₀, (Metric.closedBall_subset_ball (by linarith)).trans
    (hr₀_sub.trans interior_subset)⟩

end ConeGauge

/-! ### Classical ODE forward cone invariance -/

section ClassicalInvariance

private lemma le_of_left_dini_nonpos {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Set.Icc a b))
    (hdini : ∀ s ∈ Set.Ioc a b, ∀ ε > 0, ∀ δ > 0, ∃ h ∈ Set.Ioo 0 δ, g s - g (s - h) ≤ ε * h) :
    g b ≤ g a := by
  by_contra! hgt
  have hba : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab fun heq ↦ by subst heq; linarith)
  set ε : ℝ := (g b - g a) / (2 * (b - a))
  have hε : 0 < ε := div_pos (sub_pos.mpr hgt) (mul_pos zero_lt_two hba)
  set η : ℝ := (g b - g a) / 2
  have hη : 0 < η := half_pos (sub_pos.mpr hgt)
  let S : Set ℝ := {s ∈ Set.Icc a b | g a + ε * (s - a) + η ≤ g s}
  have hb_mem : b ∈ S := by
    refine ⟨right_mem_Icc.mpr hab, ?_⟩
    have heq : ε * (b - a) + η = g b - g a := by
      dsimp only [ε, η]
      field_simp [hba.ne']
      ring
    linarith
  have hS_closed : IsClosed S := by
    have hcomp : ContinuousOn (fun s ↦ g s - (g a + ε * (s - a) + η)) (Set.Icc a b) :=
      hg.sub (continuousOn_const.add (continuousOn_const.mul
        (continuousOn_id.sub continuousOn_const)) |>.add continuousOn_const)
    have heq : S = {s ∈ Set.Icc a b | (0 : ℝ) ≤ g s - (g a + ε * (s - a) + η)} := by
      ext s; simp only [S, Set.mem_ofPred_eq, sub_nonneg]
    rw [heq]
    exact hcomp.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_bdd : BddBelow S := ⟨a, fun _ hs ↦ hs.1.1⟩
  have hs_mem : sInf S ∈ S := hS_closed.csInf_mem ⟨b, hb_mem⟩ hS_bdd
  have hs_gt : a < sInf S := by
    refine lt_of_le_of_ne hs_mem.1.1 fun heq ↦ ?_
    have := hs_mem.2
    rw [← heq, sub_self, mul_zero, add_zero] at this
    linarith
  obtain ⟨h, hh, hstep⟩ :=
    hdini (sInf S) ⟨hs_gt, hs_mem.1.2⟩ ε hε (sInf S - a) (sub_pos.mpr hs_gt)
  have hnot_mem : sInf S - h ∉ S := fun hmem ↦ by linarith [csInf_le hS_bdd hmem, hh.1]
  have hsub_Icc : sInf S - h ∈ Set.Icc a b :=
    ⟨by linarith [hh.2], by linarith [hh.1, hs_mem.1.2]⟩
  have hlt : g (sInf S - h) < g a + ε * ((sInf S - h) - a) + η := by
    by_contra! hle
    exact hnot_mem ⟨hsub_Icc, hle⟩
  have := hs_mem.2
  linarith

/-- **Redheffer–Walter cone invariance (classical `HasDerivAt` form).**
Let `K : ProperCone ℝ E` have nonempty interior in a real normed space `E : Type u` (with no
properness or finite-dimensionality assumption). If `G` is locally Lipschitz in `x` on bounded
balls uniformly on compact subintervals `[0, b] ⊆ [0, T)`, `u` is continuous on `[0, T)` with
`u 0 ∈ K` and `HasDerivAt u (G t (u t)) t` on `(0, T)`, and `G` satisfies the dual tangency
condition on `frontier (K : Set E)`, then `u t ∈ K` for all `t ∈ [0, T)`. -/
theorem mem_cone_of_dual_tangent_nonneg {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : ProperCone ℝ E} (hK_int : (interior (K : Set E)).Nonempty)
    {T : ℝ} (_hT : 0 < T) {G : ℝ → E → E} {u : ℝ → E}
    (hG_lip : ∀ b ∈ Set.Ioo 0 T, ∀ R > 0, ∃ L : ℝ≥0,
      ∀ t ∈ Set.Icc 0 b, LipschitzOnWith L (G t) (Metric.closedBall 0 R))
    (hu_cont : ContinuousOn u (Set.Ico 0 T))
    (hu0 : u 0 ∈ K)
    (hu_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt u (G t (u t)) t)
    (htan : ∀ t ∈ Set.Ico 0 T, ∀ y ∈ frontier (K : Set E), ∀ f : StrongDual ℝ E,
      (∀ x ∈ K, 0 ≤ f x) → f y = 0 → 0 ≤ f (G t y)) :
    ∀ t ∈ Set.Ico 0 T, u t ∈ K := by
  by_cases h0_int : (0 : E) ∈ interior (K : Set E)
  · intro t _
    change u t ∈ (K : Set E)
    rw [eq_top_of_zero_mem_interior h0_int]
    trivial
  obtain ⟨e, he⟩ := hK_int
  obtain ⟨r, hr, hball⟩ := exists_closedBall_subset_cone he
  have hp_lip := lipschitzWith_coneGauge he h0_int hr hball
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · exact hu0
  by_contra ht_not
  let φ : ℝ → ℝ := fun s ↦ coneGauge K e (u s)
  have hφ_cont : ContinuousOn φ (Set.Icc 0 t) :=
    hp_lip.continuous.comp_continuousOn (hu_cont.mono (Icc_subset_Ico_right ht.2))
  have hφ0 : φ 0 ≤ 0 := (coneGauge_le_zero_iff he h0_int hr hball (u 0)).mpr hu0
  have hφt : 0 < φ t := by
    by_contra! hle
    exact ht_not ((coneGauge_le_zero_iff he h0_int hr hball (u t)).mp hle)
  let A : Set ℝ := {s ∈ Set.Icc 0 t | φ s ≤ 0}
  have hA_closed : IsClosed A :=
    hφ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hA_bdd : BddAbove A := ⟨t, fun _ hs ↦ hs.1.2⟩
  have ht₀_mem : sSup A ∈ A := hA_closed.csSup_mem ⟨0, ⟨left_mem_Icc.mpr ht_pos.le, hφ0⟩⟩ hA_bdd
  have ht₀_lt : sSup A < t := lt_of_le_of_ne ht₀_mem.1.2 fun heq ↦ by
    have := ht₀_mem.2
    rw [heq] at this
    linarith
  have hφ_t₀ : φ (sSup A) = 0 := by
    refine le_antisymm ht₀_mem.2 ?_
    by_contra! hneg
    obtain ⟨δ, hδ, hδ_ball⟩ :=
      Metric.continuousOn_iff.mp hφ_cont (sSup A) ht₀_mem.1 (-φ (sSup A)) (neg_pos.mpr hneg)
    let s' := min t (sSup A + δ / 2)
    have hs'_gt : sSup A < s' := lt_min ht₀_lt (by linarith)
    have hs'_Icc : s' ∈ Set.Icc 0 t := ⟨by linarith [ht₀_mem.1.1], min_le_left _ _⟩
    have hs'_dist : dist s' (sSup A) < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs'_gt)]
      linarith [min_le_right t (sSup A + δ / 2)]
    have hφ_s' : φ s' ≤ 0 := by
      have hsub := hδ_ball s' hs'_Icc hs'_dist
      rw [Real.dist_eq] at hsub
      linarith [(abs_lt.mp hsub).2]
    linarith [le_csSup hA_bdd ⟨hs'_Icc, hφ_s'⟩]
  have hφ_pos : ∀ s ∈ Set.Ioc (sSup A) t, 0 < φ s := fun s hs ↦ by
    by_contra! hle
    have hs_Icc : s ∈ Set.Icc 0 t := ⟨ht₀_mem.1.1.trans hs.1.le, hs.2⟩
    linarith [le_csSup hA_bdd ⟨hs_Icc, hle⟩, hs.1]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hu_cont.mono (Icc_subset_Ico_right ht.2))
  set R : ℝ := max 1 (M + (|coneGauge K e 0| + r⁻¹ * M) * ‖e‖)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨L, hL⟩ := hG_lip t ⟨ht_pos, ht.2⟩ R hR_pos
  set C : ℝ := r⁻¹ * ‖e‖ * (L : ℝ)
  let g : ℝ → ℝ := fun s ↦ φ s * Real.exp (-C * s)
  have hg_cont : ContinuousOn g (Set.Icc (sSup A) t) :=
    (hφ_cont.mono (Icc_subset_Icc_left ht₀_mem.1.1)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hg_le : g t ≤ g (sSup A) := by
    refine le_of_left_dini_nonpos ht₀_lt.le hg_cont fun s hs ε hε δ hδ ↦ ?_
    have hs_Icc : s ∈ Set.Icc 0 t := ⟨ht₀_mem.1.1.trans hs.1.le, hs.2⟩
    have hs_Ioo : s ∈ Set.Ioo 0 T := ⟨ht₀_mem.1.1.trans_lt hs.1, hs.2.trans_lt ht.2⟩
    have hs_Ico : s ∈ Set.Ico 0 T := Ioo_subset_Ico_self hs_Ioo
    have hφs_pos : 0 < φ s := hφ_pos s hs
    obtain ⟨f, hf_nn, hf_y, hfe, hf_norm, hf_le, hf_eq⟩ :=
      exists_normalized_dual_of_coneGauge he h0_int hr hball (u s)
    let y : E := u s + φ s • e
    have hy_front : y ∈ frontier (K : Set E) :=
      add_coneGauge_smul_mem_frontier he h0_int hr hball (u s)
    have htan_s : 0 ≤ f (G s y) := htan s hs_Ico y hy_front f hf_nn hf_y
    have hM_nn : 0 ≤ M := (norm_nonneg (u 0)).trans (hM 0 (left_mem_Icc.mpr ht_pos.le))
    have hus_norm : ‖u s‖ ≤ R := (hM s hs_Icc).trans ((le_add_of_nonneg_right
      (mul_nonneg (by positivity) (norm_nonneg e))).trans (le_max_right _ _))
    have hφs_abs : |φ s| ≤ |coneGauge K e 0| + r⁻¹ * M := by
      have hlip_0 := hp_lip.dist_le_mul (u s) 0
      rw [Real.coe_toNNReal _ (inv_nonneg.mpr hr.le), Real.dist_eq, dist_zero_right] at hlip_0
      have htri : |φ s| ≤ |coneGauge K e 0| + |φ s - coneGauge K e 0| := by
        simpa only [add_sub_cancel] using abs_add_le (coneGauge K e 0) (φ s - coneGauge K e 0)
      exact htri.trans (add_le_add le_rfl (hlip_0.trans
        (mul_le_mul_of_nonneg_left (hM s hs_Icc) (inv_nonneg.mpr hr.le))))
    have hy_norm : ‖y‖ ≤ R := by
      refine (norm_add_le (u s) (φ s • e)).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact (add_le_add (hM s hs_Icc) (mul_le_mul_of_nonneg_right hφs_abs (norm_nonneg e))).trans
        (le_max_right _ _)
    have hlip_s : ‖G s y - G s (u s)‖ ≤ (L : ℝ) * (φ s * ‖e‖) := by
      have hdist := (hL s hs_Icc).dist_le_mul y (mem_closedBall_zero_iff.mpr hy_norm)
        (u s) (mem_closedBall_zero_iff.mpr hus_norm)
      rw [dist_eq_norm, dist_eq_norm, show y - u s = φ s • e by simp [y], norm_smul,
        Real.norm_of_nonneg hφs_pos.le] at hdist
      exact hdist
    have hfG_bound : -f (G s (u s)) ≤ C * φ s := by
      have hsub_le : f (G s y - G s (u s)) ≤ ‖f‖ * ‖G s y - G s (u s)‖ :=
        (le_abs_self _).trans (f.le_opNorm _)
      rw [map_sub] at hsub_le
      have hmul : ‖f‖ * ‖G s y - G s (u s)‖ ≤ r⁻¹ * ((L : ℝ) * (φ s * ‖e‖)) :=
        mul_le_mul hf_norm hlip_s (norm_nonneg _) (inv_nonneg.mpr hr.le)
      linarith [show r⁻¹ * ((L : ℝ) * (φ s * ‖e‖)) = C * φ s by dsimp only [C]; ring]
    let ψ : ℝ → ℝ := fun τ ↦ (-f (u τ)) * Real.exp (-C * τ)
    have hψ_le : ∀ τ : ℝ, ψ τ ≤ g τ := fun τ ↦
      mul_le_mul_of_nonneg_right (hf_le (u τ)) (Real.exp_nonneg _)
    have hψ_eq : ψ s = g s := by simp only [ψ, g, φ, hf_eq]
    have hψ_deriv : HasDerivAt ψ ((-f (G s (u s)) - C * φ s) * Real.exp (-C * s)) s := by
      have h1 : HasDerivAt (fun τ ↦ -f (u τ)) (-f (G s (u s))) s :=
        ((f.hasFDerivAt.comp_hasDerivAt s (hu_deriv s hs_Ioo)).neg).congr_deriv (by simp)
      have h2 : HasDerivAt (fun τ ↦ Real.exp (-C * τ)) (-C * Real.exp (-C * s)) s :=
        ((hasDerivAt_id s).const_mul (-C)).exp.congr_deriv (by simp; ring)
      refine (h1.mul h2).congr_deriv ?_
      rw [hf_eq]
      ring
    have hψ_deriv_nonpos : (-f (G s (u s)) - C * φ s) * Real.exp (-C * s) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hfG_bound) (Real.exp_nonneg _)
    have htend : Tendsto (fun h : ℝ ↦ (ψ s - ψ (s - h)) / h) (𝓝[>] 0)
        (𝓝 ((-f (G s (u s)) - C * φ s) * Real.exp (-C * s))) := by
      have hsl := hasDerivAt_iff_tendsto_slope.mp hψ_deriv
      have hcomp : Tendsto (fun h : ℝ ↦ s - h) (𝓝[>] (0 : ℝ)) (𝓝[≠] s) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have h1 : Tendsto (fun h : ℝ ↦ s - h) (𝓝 (0 : ℝ)) (𝓝 (s - (0 : ℝ))) :=
            (tendsto_const_nhds (x := s)).sub (tendsto_id (α := ℝ))
          simpa only [sub_zero] using h1.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with h hh heq
          exact hh.ne' (sub_eq_self.mp heq)
      have hlim := hsl.comp hcomp
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h _
      simp only [Function.comp_apply, slope_def_field, show s - h - s = -h by ring, div_neg]
      ring
    have hev1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), (ψ s - ψ (s - h)) / h < ε :=
      htend (Iio_mem_nhds (lt_of_le_of_lt hψ_deriv_nonpos hε))
    have hev2 : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Set.Ioo 0 δ :=
      Ioo_mem_nhdsGT hδ
    obtain ⟨h, hh_lt, hh_Ioo⟩ := (hev1.and hev2).exists
    refine ⟨h, hh_Ioo, ?_⟩
    have hdiv : (g s - g (s - h)) / h ≤ (ψ s - ψ (s - h)) / h :=
      div_le_div_of_nonneg_right (by linarith [hψ_eq, hψ_le (s - h)]) hh_Ioo.1.le
    exact (div_le_iff₀ hh_Ioo.1).mp (hdiv.trans hh_lt.le)
  have hgt0 : g (sSup A) = 0 := by simp only [g, hφ_t₀, zero_mul]
  have hgt_pos : 0 < g t := mul_pos hφt (Real.exp_pos _)
  linarith

/-- **Redheffer–Walter cone invariance (`HasDerivWithinAt` form).**
Variant of `ODE.mem_cone_of_dual_tangent_nonneg` assuming right-differentiability on `[0, T)`
within `[0, ∞)`. -/
theorem mem_cone_of_dual_tangent_nonneg_within {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : ProperCone ℝ E} (hK_int : (interior (K : Set E)).Nonempty)
    {T : ℝ} (hT : 0 < T) {G : ℝ → E → E} {u : ℝ → E}
    (hG_lip : ∀ b ∈ Set.Ioo 0 T, ∀ R > 0, ∃ L : ℝ≥0,
      ∀ t ∈ Set.Icc 0 b, LipschitzOnWith L (G t) (Metric.closedBall 0 R))
    (hu_cont : ContinuousOn u (Set.Ico 0 T))
    (hu0 : u 0 ∈ K)
    (hu_deriv : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt u (G t (u t)) (Set.Ici 0) t)
    (htan : ∀ t ∈ Set.Ico 0 T, ∀ y ∈ frontier (K : Set E), ∀ f : StrongDual ℝ E,
      (∀ x ∈ K, 0 ≤ f x) → f y = 0 → 0 ≤ f (G t y)) :
    ∀ t ∈ Set.Ico 0 T, u t ∈ K :=
  mem_cone_of_dual_tangent_nonneg hK_int hT hG_lip hu_cont hu0
    (fun t ht ↦ (hu_deriv t (Ioo_subset_Ico_self ht)).hasDerivAt (Ici_mem_nhds ht.1)) htan

end ClassicalInvariance

/-! ### Carathéodory and mild integral cone invariance -/

section CaratheodoryInvariance

private lemma mem_cone_Icc_of_dual_tangent_nonneg_ae {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {K : ProperCone ℝ E}
    (hK_int : (interior (K : Set E)).Nonempty) {G : ℝ → E → E} {u : ℝ → E} {a b : ℝ}
    (hab : a ≤ b) (hu_cont : ContinuousOn u (Set.Icc a b))
    (hu_int : IntervalIntegrable (fun t ↦ G t (u t)) volume a b)
    (hua : u a ∈ K)
    (hu_eq : ∀ t ∈ Set.Icc a b, u t = u a + ∫ s in a..t, G s (u s))
    (hG_lip : ∀ R > 0, ∃ k : ℝ → ℝ, IntegrableOn k (Set.Icc a b) ∧
      (∀ᵐ t ∂volume.restrict (Set.Icc a b), 0 ≤ k t) ∧
      ∀ᵐ t ∂volume.restrict (Set.Icc a b),
        ∀ x ∈ Metric.closedBall (0 : E) R, ∀ y ∈ Metric.closedBall (0 : E) R,
          ‖G t x - G t y‖ ≤ k t * ‖x - y‖)
    (htan : ∀ᵐ t ∂volume.restrict (Set.Icc a b), ∀ y ∈ frontier (K : Set E),
      ∀ f : StrongDual ℝ E, (∀ x ∈ K, 0 ≤ f x) → f y = 0 → 0 ≤ f (G t y)) :
    ∀ t ∈ Set.Icc a b, u t ∈ K := by
  by_cases h0_int : (0 : E) ∈ interior (K : Set E)
  · intro t _
    change u t ∈ (K : Set E)
    rw [eq_top_of_zero_mem_interior h0_int]
    trivial
  obtain ⟨e, he⟩ := hK_int
  obtain ⟨r, hr, hball⟩ := exists_closedBall_subset_cone he
  have hp_lip := lipschitzWith_coneGauge he h0_int hr hball
  have hu_integrable : IntegrableOn (fun t ↦ G t (u t)) (Set.Icc a b) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hu_int
  have hu_ac_deriv :=
    (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hab
      hu_integrable).mpr hu_eq
  have hu_ac : AbsolutelyContinuousOnInterval u a b := hu_ac_deriv.1
  have hu_deriv : ∀ᵐ s ∂volume.restrict (Set.Icc a b), HasDerivAt u (G s (u s)) s :=
    hu_ac_deriv.2
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
  set R : ℝ := max 1 (M + (|coneGauge K e 0| + r⁻¹ * M) * ‖e‖)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨k, hk_int, hk_nn, hG_k⟩ := hG_lip R hR_pos
  intro t ht
  by_contra ht_not
  have hba : a < t := lt_of_le_of_ne ht.1 fun heq ↦ ht_not (heq ▸ hua)
  let φ : ℝ → ℝ := fun s ↦ coneGauge K e (u s)
  have hφ_cont : ContinuousOn φ (Set.Icc a t) :=
    hp_lip.continuous.comp_continuousOn (hu_cont.mono (Icc_subset_Icc_right ht.2))
  have hφa : φ a ≤ 0 := (coneGauge_le_zero_iff he h0_int hr hball (u a)).mpr hua
  have hφt : 0 < φ t := by
    by_contra! hle
    exact ht_not ((coneGauge_le_zero_iff he h0_int hr hball (u t)).mp hle)
  let A : Set ℝ := {s ∈ Set.Icc a t | φ s ≤ 0}
  have hA_closed : IsClosed A :=
    hφ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hA_bdd : BddAbove A := ⟨t, fun _ hs ↦ hs.1.2⟩
  have ht₀_mem : sSup A ∈ A := hA_closed.csSup_mem ⟨a, ⟨left_mem_Icc.mpr hba.le, hφa⟩⟩ hA_bdd
  have ht₀_lt : sSup A < t := lt_of_le_of_ne ht₀_mem.1.2 fun heq ↦ by
    have := ht₀_mem.2
    rw [heq] at this
    linarith
  have hφ_t₀ : φ (sSup A) = 0 := by
    refine le_antisymm ht₀_mem.2 ?_
    by_contra! hneg
    obtain ⟨δ, hδ, hδ_ball⟩ :=
      Metric.continuousOn_iff.mp hφ_cont (sSup A) ht₀_mem.1 (-φ (sSup A)) (neg_pos.mpr hneg)
    let s' := min t (sSup A + δ / 2)
    have hs'_gt : sSup A < s' := lt_min ht₀_lt (by linarith)
    have hs'_Icc : s' ∈ Set.Icc a t := ⟨ht₀_mem.1.1.trans hs'_gt.le, min_le_left _ _⟩
    have hs'_dist : dist s' (sSup A) < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs'_gt)]
      linarith [min_le_right t (sSup A + δ / 2)]
    have hφ_s' : φ s' ≤ 0 := by
      have hsub := hδ_ball s' hs'_Icc hs'_dist
      rw [Real.dist_eq] at hsub
      linarith [(abs_lt.mp hsub).2]
    linarith [le_csSup hA_bdd ⟨hs'_Icc, hφ_s'⟩]
  have hφ_pos : ∀ s ∈ Set.Ioc (sSup A) t, 0 < φ s := fun s hs ↦ by
    by_contra! hle
    have hs_Icc : s ∈ Set.Icc a t := ⟨ht₀_mem.1.1.trans hs.1.le, hs.2⟩
    linarith [le_csSup hA_bdd ⟨hs_Icc, hle⟩, hs.1]
  have hsub_ab : Set.Icc (sSup A) t ⊆ Set.Icc a b :=
    Icc_subset_Icc ht₀_mem.1.1 ht.2
  have hu_ac_sub : AbsolutelyContinuousOnInterval u (sSup A) t :=
    hu_ac.mono (by rw [uIcc_of_le ht₀_lt.le, uIcc_of_le hab]; exact hsub_ab)
  have hφ_ac : AbsolutelyContinuousOnInterval φ (sSup A) t :=
    hp_lip.comp_absolutelyContinuousOnInterval hu_ac_sub
  have hk_sub : IntegrableOn k (Set.Icc (sSup A) t) := hk_int.mono_set hsub_ab
  have hk_i : IntervalIntegrable k volume (sSup A) t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀_lt.le).mpr hk_sub
  set C : ℝ := r⁻¹ * ‖e‖
  let K_int : ℝ → ℝ := fun s ↦ ∫ τ in (sSup A)..s, k τ
  have hK_ac : AbsolutelyContinuousOnInterval K_int (sSup A) t :=
    hk_i.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  let E_fn : ℝ → ℝ := fun s ↦ Real.exp (-C * K_int s)
  have hE_ac : AbsolutelyContinuousOnInterval E_fn (sSup A) t :=
    (hK_ac.const_mul (-C)).comp_of_contDiffAt (φ := Real.exp) fun _ _ ↦
      Real.contDiff_exp.contDiffAt
  let Φ : ℝ → ℝ := fun s ↦ φ s * E_fn s
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ (sSup A) t := hφ_ac.mul hE_ac
  have hne_t₀ : ∀ᵐ s : ℝ, s ≠ sSup A := by simp [ae_iff, measure_singleton]
  have hd_nonpos : ∀ᵐ s ∂volume.restrict (Set.Icc (sSup A) t), deriv Φ s ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hφ_ac.ae_differentiableAt, hk_i.ae_hasDerivAt_integral,
      (ae_restrict_iff' measurableSet_Icc).mp hu_deriv,
      (ae_restrict_iff' measurableSet_Icc).mp hk_nn,
      (ae_restrict_iff' measurableSet_Icc).mp hG_k,
      (ae_restrict_iff' measurableSet_Icc).mp htan, hne_t₀]
      with s hφ_diff hk_diff hus_d hsk hGlip htan_s hs_ne hs_mem
    have hs_ab : s ∈ Set.Icc a b := hsub_ab hs_mem
    have hs_Ioc : s ∈ Set.Ioc (sSup A) t := ⟨lt_of_le_of_ne hs_mem.1 hs_ne.symm, hs_mem.2⟩
    have hφs_pos : 0 < φ s := hφ_pos s hs_Ioc
    have hφ_d : HasDerivAt φ (deriv φ s) s :=
      (hφ_diff (uIcc_of_le ht₀_lt.le ▸ hs_mem)).hasDerivAt
    have hK_d : HasDerivAt K_int (k s) s :=
      hk_diff (uIcc_of_le ht₀_lt.le ▸ hs_mem) (sSup A) left_mem_uIcc
    have hE_d : HasDerivAt E_fn (-C * k s * E_fn s) s :=
      ((hK_d.const_mul (-C)).exp).congr_deriv (by simp only [E_fn]; ring)
    have hΦ_d : HasDerivAt Φ ((deriv φ s - C * k s * φ s) * E_fn s) s :=
      (hφ_d.mul hE_d).congr_deriv (by ring)
    obtain ⟨f, hf_nn, hf_y, hfe, hf_norm, hf_le, hf_eq⟩ :=
      exists_normalized_dual_of_coneGauge he h0_int hr hball (u s)
    let y : E := u s + φ s • e
    have hy_front : y ∈ frontier (K : Set E) :=
      add_coneGauge_smul_mem_frontier he h0_int hr hball (u s)
    have htan_sy : 0 ≤ f (G s y) := htan_s hs_ab y hy_front f hf_nn hf_y
    have hM_nn : 0 ≤ M := (norm_nonneg (u a)).trans (hM a (left_mem_Icc.mpr hab))
    have hus_norm : ‖u s‖ ≤ R := (hM s hs_ab).trans ((le_add_of_nonneg_right
      (mul_nonneg (by positivity) (norm_nonneg e))).trans (le_max_right _ _))
    have hφs_abs : |φ s| ≤ |coneGauge K e 0| + r⁻¹ * M := by
      have hlip_0 := hp_lip.dist_le_mul (u s) 0
      rw [Real.coe_toNNReal _ (inv_nonneg.mpr hr.le), Real.dist_eq, dist_zero_right] at hlip_0
      have htri : |φ s| ≤ |coneGauge K e 0| + |φ s - coneGauge K e 0| := by
        simpa only [add_sub_cancel] using abs_add_le (coneGauge K e 0) (φ s - coneGauge K e 0)
      exact htri.trans (add_le_add le_rfl (hlip_0.trans
        (mul_le_mul_of_nonneg_left (hM s hs_ab) (inv_nonneg.mpr hr.le))))
    have hy_norm : ‖y‖ ≤ R := by
      refine (norm_add_le (u s) (φ s • e)).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact (add_le_add (hM s hs_ab) (mul_le_mul_of_nonneg_right hφs_abs (norm_nonneg e))).trans
        (le_max_right _ _)
    have hGlip_s : ‖G s y - G s (u s)‖ ≤ k s * (φ s * ‖e‖) := by
      have hle := hGlip hs_ab y (mem_closedBall_zero_iff.mpr hy_norm)
        (u s) (mem_closedBall_zero_iff.mpr hus_norm)
      rwa [show y - u s = φ s • e by simp [y], norm_smul, Real.norm_of_nonneg hφs_pos.le] at hle
    let ψ : ℝ → ℝ := fun τ ↦ φ τ + f (u τ)
    have hψ_min : IsLocalMin ψ s :=
      Filter.Eventually.of_forall fun τ ↦ by
        change φ s + f (u s) ≤ φ τ + f (u τ)
        have hs0 : φ s + f (u s) = 0 := by dsimp only [φ]; linarith [hf_eq]
        have hτ0 : 0 ≤ φ τ + f (u τ) := by linarith [hf_le (u τ)]
        linarith
    have hψ_deriv : HasDerivAt ψ (deriv φ s + f (G s (u s))) s :=
      hφ_d.add (f.hasFDerivAt.comp_hasDerivAt s (hus_d hs_ab))
    have hd_eq : deriv φ s = -f (G s (u s)) := by
      linarith [hψ_min.hasDerivAt_eq_zero hψ_deriv]
    have hsub_le : f (G s y - G s (u s)) ≤ ‖f‖ * ‖G s y - G s (u s)‖ :=
      (le_abs_self _).trans (f.le_opNorm _)
    rw [map_sub] at hsub_le
    have hmul : ‖f‖ * ‖G s y - G s (u s)‖ ≤ r⁻¹ * (k s * (φ s * ‖e‖)) :=
      mul_le_mul hf_norm hGlip_s (norm_nonneg _) (inv_nonneg.mpr hr.le)
    have hderiv_le : deriv φ s ≤ C * k s * φ s := by
      linarith [show r⁻¹ * (k s * (φ s * ‖e‖)) = C * k s * φ s by dsimp only [C]; ring]
    rw [hΦ_d.deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hderiv_le) (Real.exp_nonneg _)
  have hint_le : Φ t - Φ (sSup A) ≤ 0 := by
    rw [← hΦ_ac.integral_deriv_eq_sub, ← intervalIntegral.integral_zero (a := sSup A) (b := t)]
    exact intervalIntegral.integral_mono_ae_restrict ht₀_lt.le hΦ_ac.intervalIntegrable_deriv
      intervalIntegrable_const hd_nonpos
  have hΦ_t₀ : Φ (sSup A) = 0 := by simp only [Φ, hφ_t₀, zero_mul]
  have hΦ_t : 0 < Φ t := mul_pos hφt (Real.exp_pos _)
  linarith

/-- **Redheffer–Walter cone invariance (Carathéodory / mild integral form, a.e. tangency).**
Let `K : ProperCone ℝ E` have nonempty interior in a real Banach space `E : Type u` (no
properness assumption). If `G` has an `L¹` local Lipschitz weight on bounded balls over `[0, b]`,
`u` solves the mild integral equation `u t = u 0 + ∫ s in 0..t, G s (u s)` on `[0, T)` with
`u 0 ∈ K`, and `G` satisfies the dual tangency condition for almost every `t ∈ [0, T)`, then
`u t ∈ K` for all `t ∈ [0, T)`. -/
theorem mem_cone_of_dual_tangent_nonneg_mild_ae {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {K : ProperCone ℝ E}
    (hK_int : (interior (K : Set E)).Nonempty) {T : ℝ} (_hT : 0 < T) {G : ℝ → E → E}
    {u : ℝ → E}
    (hG_lip : ∀ b ∈ Set.Ioo 0 T, ∀ R > 0, ∃ k : ℝ → ℝ, IntegrableOn k (Set.Icc 0 b) ∧
      (∀ᵐ t ∂volume.restrict (Set.Icc 0 b), 0 ≤ k t) ∧
      ∀ᵐ t ∂volume.restrict (Set.Icc 0 b),
        ∀ x ∈ Metric.closedBall (0 : E) R, ∀ y ∈ Metric.closedBall (0 : E) R,
          ‖G t x - G t y‖ ≤ k t * ‖x - y‖)
    (hu_cont : ContinuousOn u (Set.Ico 0 T))
    (hu_int : ∀ b ∈ Set.Ioo 0 T, IntervalIntegrable (fun t ↦ G t (u t)) volume 0 b)
    (hu0 : u 0 ∈ K)
    (hu_eq : ∀ b ∈ Set.Ioo 0 T, ∀ t ∈ Set.Icc 0 b, u t = u 0 + ∫ s in (0 : ℝ)..t, G s (u s))
    (htan : ∀ᵐ t ∂volume.restrict (Set.Ico 0 T), ∀ y ∈ frontier (K : Set E),
      ∀ f : StrongDual ℝ E, (∀ x ∈ K, 0 ≤ f x) → f y = 0 → 0 ≤ f (G t y)) :
    ∀ t ∈ Set.Ico 0 T, u t ∈ K := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · exact hu0
  have ht_Ioo : t ∈ Set.Ioo 0 T := ⟨ht_pos, ht.2⟩
  exact mem_cone_Icc_of_dual_tangent_nonneg_ae hK_int ht_pos.le
    (hu_cont.mono (Icc_subset_Ico_right ht.2)) (hu_int t ht_Ioo) hu0 (hu_eq t ht_Ioo)
    (hG_lip t ht_Ioo) (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Ico_right ht.2) htan)
    t (right_mem_Icc.mpr ht_pos.le)

/-- **Redheffer–Walter cone invariance (Carathéodory / mild integral form).**
Pointwise-in-time version of `ODE.mem_cone_of_dual_tangent_nonneg_mild_ae`. -/
theorem mem_cone_of_dual_tangent_nonneg_mild {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {K : ProperCone ℝ E}
    (hK_int : (interior (K : Set E)).Nonempty) {T : ℝ} (hT : 0 < T) {G : ℝ → E → E}
    {u : ℝ → E}
    (hG_lip : ∀ b ∈ Set.Ioo 0 T, ∀ R > 0, ∃ k : ℝ → ℝ, IntegrableOn k (Set.Icc 0 b) ∧
      (∀ᵐ t ∂volume.restrict (Set.Icc 0 b), 0 ≤ k t) ∧
      ∀ᵐ t ∂volume.restrict (Set.Icc 0 b),
        ∀ x ∈ Metric.closedBall (0 : E) R, ∀ y ∈ Metric.closedBall (0 : E) R,
          ‖G t x - G t y‖ ≤ k t * ‖x - y‖)
    (hu_cont : ContinuousOn u (Set.Ico 0 T))
    (hu_int : ∀ b ∈ Set.Ioo 0 T, IntervalIntegrable (fun t ↦ G t (u t)) volume 0 b)
    (hu0 : u 0 ∈ K)
    (hu_eq : ∀ b ∈ Set.Ioo 0 T, ∀ t ∈ Set.Icc 0 b, u t = u 0 + ∫ s in (0 : ℝ)..t, G s (u s))
    (htan : ∀ t ∈ Set.Ico 0 T, ∀ y ∈ frontier (K : Set E), ∀ f : StrongDual ℝ E,
      (∀ x ∈ K, 0 ≤ f x) → f y = 0 → 0 ≤ f (G t y)) :
    ∀ t ∈ Set.Ico 0 T, u t ∈ K :=
  mem_cone_of_dual_tangent_nonneg_mild_ae hK_int hT hG_lip hu_cont hu_int hu0 hu_eq
    (ae_restrict_of_forall_mem measurableSet_Ico htan)

/-- **Forward cone invariance for global `L¹`-Carathéodory-Lipschitz solutions.** -/
theorem forwardSol_mem_cone_of_dual_tangent_nonneg {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {K : ProperCone ℝ E}
    (hK_int : (interior (K : Set E)).Nonempty) {G : ℝ → E → E} {a b : ℝ} {k : ℝ → ℝ}
    (hG : IsCaratheodoryLipschitzOn G a b k)
    (htan : ∀ᵐ t ∂volume.restrict (Set.Icc a b), ∀ y ∈ frontier (K : Set E),
      ∀ f : StrongDual ℝ E, (∀ x ∈ K, 0 ≤ f x) → f y = 0 → 0 ≤ f (G t y))
    {x₀ : E} (hx₀ : x₀ ∈ K) :
    ∀ t ∈ Set.Icc a b, hG.forwardSol x₀ t ∈ K := by
  have hcont := hG.continuousOn_forwardSol x₀
  have hint : IntervalIntegrable (fun t ↦ G t (hG.forwardSol x₀ t)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hG.le).mpr (hG.integrableOn_comp hcont)
  have hinit : hG.forwardSol x₀ a ∈ K := by simpa only [hG.forwardSol_initial] using hx₀
  have heq : ∀ t ∈ Set.Icc a b,
      hG.forwardSol x₀ t = hG.forwardSol x₀ a + ∫ s in a..t, G s (hG.forwardSol x₀ s) := by
    intro t ht
    rw [hG.forwardSol_initial]
    exact hG.forwardSol_eq_add_intervalIntegral x₀ t ht
  have hlip : ∀ R > 0, ∃ k' : ℝ → ℝ, IntegrableOn k' (Set.Icc a b) ∧
      (∀ᵐ t ∂volume.restrict (Set.Icc a b), 0 ≤ k' t) ∧
      ∀ᵐ t ∂volume.restrict (Set.Icc a b),
        ∀ x ∈ Metric.closedBall (0 : E) R, ∀ y ∈ Metric.closedBall (0 : E) R,
          ‖G t x - G t y‖ ≤ k' t * ‖x - y‖ :=
    fun _ _ ↦ ⟨k, hG.integrableOn_bound, hG.ae_nonneg,
      hG.ae_lipschitz.mono fun _ ht x _ y _ ↦ ht x y⟩
  exact mem_cone_Icc_of_dual_tangent_nonneg_ae hK_int hG.le hcont hint hinit heq hlip htan

/-- **Global Carathéodory existence, uniqueness, and cone invariance on `[a, b]`.**
Every `L¹`-Carathéodory-Lipschitz vector field `G` satisfying the dual tangency condition a.e. on
`[a, b]` admits a unique mild solution starting at `x₀ ∈ K`, and this solution stays in `K`
throughout `[a, b]`. -/
theorem existsUnique_sol_cone_of_lipschitz {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {K : ProperCone ℝ E}
    (hK_int : (interior (K : Set E)).Nonempty) {G : ℝ → E → E} {a b : ℝ} {k : ℝ → ℝ}
    (hG : IsCaratheodoryLipschitzOn G a b k)
    (htan : ∀ᵐ t ∂volume.restrict (Set.Icc a b), ∀ y ∈ frontier (K : Set E),
      ∀ f : StrongDual ℝ E, (∀ x ∈ K, 0 ≤ f x) → f y = 0 → 0 ≤ f (G t y))
    {x₀ : E} (hx₀ : x₀ ∈ K) :
    ∃ u : ℝ → E, ContinuousOn u (Set.Icc a b) ∧
      (∀ t ∈ Set.Icc a b, u t = x₀ + ∫ s in a..t, G s (u s)) ∧
      (∀ t ∈ Set.Icc a b, u t ∈ K) ∧
      (∀ v : ℝ → E, ContinuousOn v (Set.Icc a b) →
        (∀ t ∈ Set.Icc a b, v t = x₀ + ∫ s in a..t, G s (v s)) → Set.EqOn v u (Set.Icc a b)) :=
  ⟨hG.forwardSol x₀, hG.continuousOn_forwardSol x₀, hG.forwardSol_eq_add_intervalIntegral x₀,
    forwardSol_mem_cone_of_dual_tangent_nonneg hK_int hG htan hx₀,
    fun _ hv_cont hv_eq ↦ hG.eqOn_forwardSol_of_eq_add_intervalIntegral hv_cont hv_eq⟩

end CaratheodoryInvariance

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`.**
The nonlinear, merely locally Lipschitz system `u₀' = -u₀`, `u₁' = u₀²` starting on the boundary
`![1, 0] ∈ frontier (ProperCone.nonnegOrthant (Fin 2))` satisfies all hypotheses of
`ODE.mem_cone_of_dual_tangent_nonneg` and remains in the nonnegative orthant on `[0, 1)`. -/
theorem cone_invariance_euclidean_fin_two_witness :
    let K : ProperCone ℝ (EuclideanSpace ℝ (Fin 2)) := ProperCone.nonnegOrthant (Fin 2)
    let G : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ x ↦ WithLp.toLp 2 ![-x.ofLp 0, (x.ofLp 0) ^ 2]
    let u : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ WithLp.toLp 2 ![Real.exp (-t), (1 - Real.exp (-2 * t)) / 2]
    (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty ∧
      (∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ R > 0, ∃ L : ℝ≥0,
        ∀ t ∈ Set.Icc (0 : ℝ) b, LipschitzOnWith L (G t) (Metric.closedBall 0 R)) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ y ∈ frontier (K : Set (EuclideanSpace ℝ (Fin 2))),
        ∀ f : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)),
        (∀ x ∈ K, 0 ≤ f x) → f y = 0 → 0 ≤ f (G t y)) ∧
      u 0 ∈ frontier (K : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1, u t ∈ K) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt u (G t (u t)) t) := by
  intro K G u
  have hK_int : (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty := by
    refine ⟨WithLp.toLp 2 ![1, 1], (ProperCone.mem_interior_nonnegOrthant_iff).mpr fun i ↦ ?_⟩
    fin_cases i <;> norm_num
  have hu0_mem : u 0 ∈ K := by
    rw [ProperCone.mem_nonnegOrthant_iff]
    intro i; fin_cases i <;> simp [u]
  have hu0_front : u 0 ∈ frontier (K : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [K.isClosed.frontier_eq]
    refine ⟨hu0_mem, ?_⟩
    rw [ProperCone.mem_interior_nonnegOrthant_iff]
    push Not
    exact ⟨1, by simp [u]⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hu_eq : u = fun t ↦ Real.exp (-t) • e₀ + ((1 - Real.exp (-2 * t)) / 2) • e₁ := by
    ext t i
    fin_cases i <;> simp [u, e₀, e₁]
  have hu_cont : ContinuousOn u (Set.Ico (0 : ℝ) 1) := by
    rw [hu_eq]
    refine Continuous.continuousOn ?_
    exact ((Real.continuous_exp.comp continuous_neg).smul continuous_const).add
      ((((continuous_const.sub (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).div_const 2)).smul continuous_const)
  have hu_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt u (G t (u t)) t := by
    intro t _
    have h0 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
      ((hasDerivAt_id t).neg.exp).congr_deriv (by simp)
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - Real.exp (-2 * s)) / 2) ((Real.exp (-t)) ^ 2) t := by
      have hd : HasDerivAt (fun s : ℝ ↦ (1 - Real.exp (-2 * s)) / 2)
          ((0 - -2 * Real.exp (-2 * t)) / 2) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub
          (((hasDerivAt_id t).const_mul (-2)).exp.congr_deriv (by simp; ring))).div_const 2
      refine hd.congr_deriv ?_
      rw [← Real.exp_nat_mul]
      ring_nf
    have hsum : HasDerivAt (fun s ↦ Real.exp (-s) • e₀ + ((1 - Real.exp (-2 * s)) / 2) • e₁)
        ((-Real.exp (-t)) • e₀ + ((Real.exp (-t)) ^ 2) • e₁) t :=
      (h0.smul_const e₀).add (h1.smul_const e₁)
    rw [hu_eq]
    refine hsum.congr_deriv ?_
    ext i
    fin_cases i <;> simp [G, e₀, e₁]
  have hG_lip : ∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ R > 0, ∃ L : ℝ≥0,
      ∀ t ∈ Set.Icc (0 : ℝ) b, LipschitzOnWith L (G t) (Metric.closedBall 0 R) := by
    intro b _ R hR
    let L : ℝ≥0 := ⟨1 + 2 * R, by positivity⟩
    refine ⟨L, fun t _ ↦ LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    have hxR : |x.ofLp 0| ≤ R := by
      have h0 : ‖x.ofLp 0‖ ≤ ‖x‖ := PiLp.norm_apply_le x 0
      exact (Real.norm_eq_abs _ ▸ h0).trans (mem_closedBall_zero_iff.mp hx)
    have hyR : |y.ofLp 0| ≤ R := by
      have h0 : ‖y.ofLp 0‖ ≤ ‖y‖ := PiLp.norm_apply_le y 0
      exact (Real.norm_eq_abs _ ▸ h0).trans (mem_closedBall_zero_iff.mp hy)
    have hdiff : ‖x.ofLp 0 - y.ofLp 0‖ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) 0
    have hsq : |(x.ofLp 0) ^ 2 - (y.ofLp 0) ^ 2| ≤ 2 * R * ‖x - y‖ := by
      rw [show (x.ofLp 0) ^ 2 - (y.ofLp 0) ^ 2 = (x.ofLp 0 + y.ofLp 0) * (x.ofLp 0 - y.ofLp 0)
        by ring, abs_mul]
      refine mul_le_mul ((abs_add_le _ _).trans (by linarith)) ?_ (abs_nonneg _) (by positivity)
      simpa only [Real.norm_eq_abs] using hdiff
    have hnorm : ‖G t x - G t y‖ ≤ ‖(G t x - G t y).ofLp 0‖ + ‖(G t x - G t y).ofLp 1‖ := by
      have hsq_le : ‖G t x - G t y‖ ^ 2 ≤
          (‖(G t x - G t y).ofLp 0‖ + ‖(G t x - G t y).ofLp 1‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_two]
        nlinarith [norm_nonneg ((G t x - G t y).ofLp 0), norm_nonneg ((G t x - G t y).ofLp 1)]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_le
    rw [dist_eq_norm, dist_eq_norm]
    change ‖G t x - G t y‖ ≤ (1 + 2 * R) * ‖x - y‖
    refine hnorm.trans ?_
    have h0' : ‖(G t x - G t y).ofLp 0‖ ≤ ‖x - y‖ := by
      have heq : (G t x - G t y).ofLp 0 = -(x.ofLp 0 - y.ofLp 0) := by
        simp only [G, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero]
        ring
      rw [heq, norm_neg]
      exact hdiff
    have h1' : ‖(G t x - G t y).ofLp 1‖ ≤ 2 * R * ‖x - y‖ := by
      simpa [G, Real.norm_eq_abs] using hsq
    linarith
  have htan : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ y ∈ frontier (K : Set (EuclideanSpace ℝ (Fin 2))),
      ∀ f : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)),
      (∀ x ∈ K, 0 ≤ f x) → f y = 0 → 0 ≤ f (G t y) := by
    intro t _ y hy f hf_nn hf_y
    have he₀ : e₀ ∈ K := by
      rw [ProperCone.mem_nonnegOrthant_iff]
      intro i; fin_cases i <;> simp [e₀]
    have he₁ : e₁ ∈ K := by
      rw [ProperCone.mem_nonnegOrthant_iff]
      intro i; fin_cases i <;> simp [e₁]
    have hy_mem : y ∈ K := (K.isClosed.frontier_eq ▸ hy).1
    have hy0_nn : 0 ≤ y.ofLp 0 := (ProperCone.mem_nonnegOrthant_iff.mp hy_mem) 0
    have hy1_nn : 0 ≤ y.ofLp 1 := (ProperCone.mem_nonnegOrthant_iff.mp hy_mem) 1
    have hy_not_int : y ∉ interior (K : Set (EuclideanSpace ℝ (Fin 2))) := hy.2
    rw [ProperCone.mem_interior_nonnegOrthant_iff] at hy_not_int
    push Not at hy_not_int
    have hy_decomp : y = y.ofLp 0 • e₀ + y.ofLp 1 • e₁ := by
      ext i; fin_cases i <;> simp [e₀, e₁]
    have hfy_decomp : y.ofLp 0 * f e₀ + y.ofLp 1 * f e₁ = 0 := by
      calc y.ofLp 0 * f e₀ + y.ofLp 1 * f e₁ = f (y.ofLp 0 • e₀ + y.ofLp 1 • e₁) := by
            simp only [map_add, map_smul, smul_eq_mul]
        _ = f y := by rw [← hy_decomp]
        _ = 0 := hf_y
    have hG_decomp : G t y = (-y.ofLp 0) • e₀ + ((y.ofLp 0) ^ 2) • e₁ := by
      ext i; fin_cases i <;> simp [G, e₀, e₁]
    rw [hG_decomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hfe₀_nn : 0 ≤ f e₀ := hf_nn e₀ he₀
    have hfe₁_nn : 0 ≤ f e₁ := hf_nn e₁ he₁
    have hterm0 : 0 ≤ (-y.ofLp 0) * f e₀ := by
      rcases eq_or_lt_of_le hy0_nn with hy0_eq | hy0_pos
      · simp [← hy0_eq]
      · have hzero : f e₀ = 0 := by
          nlinarith [mul_nonneg hy1_nn hfe₁_nn]
        simp [hzero]
    have hterm1 : 0 ≤ (y.ofLp 0) ^ 2 * f e₁ := mul_nonneg (sq_nonneg _) hfe₁_nn
    linarith
  exact ⟨hK_int, hG_lip, htan, hu0_front,
    mem_cone_of_dual_tangent_nonneg hK_int zero_lt_one hG_lip hu_cont hu0_mem hu_deriv htan,
    hu_deriv⟩

/-- **Infinite-dimensional non-proper Banach space witness in `L∞([0, 1])`.**
On `E := MeasureTheory.Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))`:
1. `E` is NOT a `ProperSpace` (hence finite-dimensional Nagumo theorems do not apply);
2. the positive cone `K = {v : E | 0 ≤ v}` is a `ProperCone ℝ E` with nonempty interior
   (containing the constant function `1`);
3. the discontinuous-in-time nonlocal Carathéodory ODE
   `G t v := (1 + (Set.Icc (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t) • ((∫ x, v x ∂μ) • e - v)`
   starting at the boundary datum `x₀ = 1_[1/2, 1] ∈ frontier K` admits a unique global solution `u`
   on `[0, 1]` satisfying `u t ∈ K` for all `t ∈ [0, 1]`. -/
theorem cone_invariance_linfty_witness :
    let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let E := MeasureTheory.Lp ℝ ⊤ μ
    let e : E := MemLp.toLp (fun _ ↦ (1 : ℝ)) (memLp_const (1 : ℝ))
    let x₀ : E := MemLp.toLp ((Set.Icc (1 / 2 : ℝ) 1).indicator fun _ ↦ (1 : ℝ))
      ((memLp_const (1 : ℝ)).indicator measurableSet_Icc.nullMeasurableSet)
    let G : ℝ → E → E := fun t v ↦
      (1 + (Set.Icc (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t) • ((∫ x, v x ∂μ) • e - v)
    (¬ ProperSpace E) ∧
      ∃ K : ProperCone ℝ E, (∀ v : E, v ∈ K ↔ 0 ≤ v) ∧
        (interior (K : Set E)).Nonempty ∧
        x₀ ∈ frontier (K : Set E) ∧
        (∃ L : ℝ, 0 ≤ L ∧ IsCaratheodoryLipschitzOn G 0 1 (fun _ ↦ L)) ∧
        (∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), ∀ y ∈ frontier (K : Set E),
          ∀ f : StrongDual ℝ E, (∀ x ∈ K, 0 ≤ f x) → f y = 0 → 0 ≤ f (G t y)) ∧
        ∃ u : ℝ → E,
          ContinuousOn u (Set.Icc (0 : ℝ) 1) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, u t = x₀ + ∫ s in (0 : ℝ)..t, G s (u s)) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, u t ∈ K) ∧
          (∀ w : ℝ → E, ContinuousOn w (Set.Icc (0 : ℝ) 1) →
            (∀ t ∈ Set.Icc (0 : ℝ) 1, w t = x₀ + ∫ s in (0 : ℝ)..t, G s (w s)) →
            Set.EqOn w u (Set.Icc (0 : ℝ) 1)) := by
  intro μ E e x₀ G
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hnot_proper : ¬ ProperSpace E := by
    intro hprop
    let A : ℕ → Set ℝ := fun n ↦ Set.Ico (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))
    have hA_meas : ∀ n, MeasurableSet (A n) := fun _ ↦ measurableSet_Ico
    have hA_sub : ∀ n, A n ⊆ Set.Icc (0 : ℝ) 1 := fun n x hx ↦ by
      refine ⟨le_trans (by positivity) hx.1, hx.2.le.trans ?_⟩
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    have hA_disj : Pairwise fun m n ↦ Disjoint (A m) (A n) := by
      intro m n hmn
      wlog hlt : m < n generalizing m n
      · exact (this hmn.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt) hmn.symm)).symm
      rw [Set.disjoint_left]
      intro x hxm hxn
      have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 2) :=
        one_div_le_one_div_of_le (by positivity)
          (by linarith [show (m : ℝ) + 1 ≤ n by exact_mod_cast hlt])
      linarith [hxm.1, hxn.2]
    let g : ℕ → E := fun n ↦
      MemLp.toLp ((A n).indicator fun _ ↦ (1 : ℝ))
        ((memLp_const (1 : ℝ)).indicator (hA_meas n).nullMeasurableSet)
    have hg_ball : ∀ n, g n ∈ Metric.closedBall (0 : E) 1 := by
      intro n
      rw [Metric.mem_closedBall, dist_zero_right, Lp.norm_def]
      refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
      have h_eq : eLpNorm (⇑(g n)) ⊤ μ = eLpNorm ((A n).indicator fun _ ↦ (1 : ℝ)) ⊤ μ :=
        eLpNorm_congr_ae (MemLp.coeFn_toLp _)
      rw [h_eq,
        eLpNorm_exponent_top ((memLp_const (1 : ℝ)).aestronglyMeasurable.indicator (hA_meas n))]
      · have hbd : ∀ᵐ x ∂μ, ‖(A n).indicator (fun _ ↦ (1 : ℝ)) x‖ ≤ (1 : ℝ) :=
          Eventually.of_forall fun x ↦ by by_cases hx : x ∈ A n <;> simp [hx]
        exact eLpNormEssSup_le_of_ae_bound hbd
      · exact ⊤
    have hg_sep : ∀ {m n : ℕ}, m ≠ n → 1 ≤ dist (g m) (g n) := by
      intro m n hmn
      rw [dist_eq_norm, Lp.norm_def]
      have hpos_m : 0 < μ (A m) := by
        have hlt : (1 : ℝ) / ((m : ℝ) + 2) < 1 / ((m : ℝ) + 1) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        rw [Measure.restrict_apply (hA_meas m), Set.inter_eq_left.mpr (hA_sub m), Real.volume_Ico]
        exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)
      have hAE : ∀ᵐ x ∂μ, x ∈ A m → ‖(g m - g n) x‖ₑ = 1 := by
        have hm := MemLp.coeFn_toLp
          ((memLp_const (p := ⊤) (μ := μ) (1 : ℝ)).indicator (hA_meas m).nullMeasurableSet)
        have hn := MemLp.coeFn_toLp
          ((memLp_const (p := ⊤) (μ := μ) (1 : ℝ)).indicator (hA_meas n).nullMeasurableSet)
        filter_upwards [Lp.coeFn_sub (g m) (g n), hm, hn] with x hsub hmx hnx hx
        have hnot : x ∉ A n := Set.disjoint_left.mp (hA_disj hmn) hx
        rw [hsub, Pi.sub_apply, hmx, hnx, Set.indicator_of_mem hx, Set.indicator_of_notMem hnot,
          sub_zero, Real.eNorm_eq_ofReal_abs, abs_one, ENNReal.ofReal_one]
      have hle_sup : (1 : ℝ≥0∞) ≤ eLpNorm (⇑(g m - g n)) ⊤ μ := by
        rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
        by_contra! hlt
        have hzero : μ {x | x ∈ A m ∧ 1 ≤ ‖(g m - g n) x‖ₑ} = 0 := by
          have hsub : {x | x ∈ A m ∧ 1 ≤ ‖(g m - g n) x‖ₑ} ⊆
              {x | ¬‖(g m - g n) x‖ₑ ≤ eLpNormEssSup (⇑(g m - g n)) μ} :=
            fun x hx ↦ not_le_of_gt (hlt.trans_le hx.2)
          exact measure_mono_null hsub (ae_iff.mp ae_le_eLpNormEssSup)
        have hfull : μ (A m) = μ {x | x ∈ A m ∧ 1 ≤ ‖(g m - g n) x‖ₑ} := by
          refine measure_congr ?_
          filter_upwards [hAE] with x hx
          exact ⟨fun hxm ↦ ⟨hxm, (hx hxm).ge⟩, fun h ↦ h.1⟩
        rw [← hfull] at hzero
        exact hpos_m.ne' hzero
      simpa only [ENNReal.toReal_one] using
        ENNReal.toReal_mono (Lp.eLpNorm_ne_top (g m - g n)) hle_sup
    obtain ⟨_, _, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : E) 1).tendsto_subseq hg_ball
    have hcauchy := hφ_lim.cauchySeq
    rw [Metric.cauchySeq_iff] at hcauchy
    obtain ⟨N, hN⟩ := hcauchy (1 / 2) (by norm_num)
    have hsep := hg_sep (hφ_mono.injective.ne (Nat.lt_succ_self N).ne)
    have hlt := hN N le_rfl (N + 1) (Nat.le_succ N)
    dsimp only [Function.comp_apply] at hlt
    linarith
  let K : ProperCone ℝ E :=
    { carrier := {v : E | 0 ≤ v}
      add_mem' := fun {a b} ha hb ↦ by change 0 ≤ a + b; exact add_nonneg ha hb
      zero_mem' := show (0 : E) ≤ 0 from le_rfl
      smul_mem' := fun c {v} hv ↦ by
        change 0 ≤ (c : ℝ) • v
        have hv' : 0 ≤ v := hv
        rw [← Lp.coeFn_nonneg] at hv' ⊢
        filter_upwards [Lp.coeFn_smul (c : ℝ) v, hv'] with x hsmul hx
        rw [hsmul, Pi.smul_apply, smul_eq_mul]
        exact mul_nonneg c.2 hx
      isClosed' := isClosed_Ici }
  have hK_mem : ∀ v : E, v ∈ K ↔ 0 ≤ v := fun _ ↦ Iff.rfl
  have he_int : e ∈ interior (K : Set E) := by
    refine mem_interior.mpr ⟨Metric.ball e (1 / 2), fun v hv ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩
    rw [SetLike.mem_coe, hK_mem, ← Lp.coeFn_nonneg]
    have hnorm_lt : ‖v - e‖ < 1 / 2 := by simpa only [Metric.mem_ball, dist_eq_norm] using hv
    have hAE : ∀ᵐ x ∂μ, ‖(v - e) x‖ ≤ ‖v - e‖ := by
      have hle := eNorm_ae_le_eLpNormEssSup (⇑(v - e)) μ
      rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable _)] at hle
      filter_upwards [hle] with x hx
      rw [← ENNReal.ofReal_le_ofReal_iff (norm_nonneg _), ofReal_norm, Lp.norm_def]
      exact hx.trans (ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (v - e))).ge
    filter_upwards [hAE, Lp.coeFn_sub v e, MemLp.coeFn_toLp (memLp_const (1 : ℝ))]
      with x hx hsub heq
    rw [hsub, Pi.sub_apply, heq, Real.norm_eq_abs] at hx
    simp only [Pi.zero_apply]
    linarith [(abs_le.mp hx).1, hnorm_lt]
  have hK_int : (interior (K : Set E)).Nonempty := ⟨e, he_int⟩
  have hI_add : ∀ v w : E, ∫ x, (v + w) x ∂μ = (∫ x, v x ∂μ) + ∫ x, w x ∂μ := fun v w ↦ by
    have hv := (Lp.memLp v).integrable le_top
    have hw := (Lp.memLp w).integrable le_top
    simpa only [Pi.add_apply] using (integral_congr_ae (Lp.coeFn_add v w)).trans
      (integral_add hv hw)
  let I : E →L[ℝ] ℝ :=
    { toFun := fun v ↦ ∫ x, v x ∂μ
      map_add' := hI_add
      map_smul' := fun c v ↦ by
        simpa only [smul_eq_mul, Pi.smul_apply, RingHom.id_apply] using
          (integral_congr_ae (Lp.coeFn_smul c v)).trans (integral_smul c (⇑v))
      cont := by
        refine AddMonoidHomClass.continuous_of_bound
          (AddMonoidHom.mk' (fun v : E ↦ ∫ x, v x ∂μ) hI_add) (μ.real Set.univ) fun v ↦ ?_
        have hAE : ∀ᵐ x ∂μ, ‖v x‖ ≤ ‖v‖ := by
          have hle := eNorm_ae_le_eLpNormEssSup (⇑v) μ
          rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable v)] at hle
          filter_upwards [hle] with x hx
          rw [← ENNReal.ofReal_le_ofReal_iff (norm_nonneg _), ofReal_norm, Lp.norm_def]
          exact hx.trans (ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top v)).ge
        have h1 : ‖(AddMonoidHom.mk' (fun v : E ↦ ∫ x, v x ∂μ) hI_add) v‖ ≤ ∫ x, ‖v x‖ ∂μ :=
          norm_integral_le_integral_norm _
        have h2 : ∫ x, ‖v x‖ ∂μ ≤ ∫ _ : ℝ, ‖v‖ ∂μ :=
          integral_mono_ae ((Lp.memLp v).integrable le_top).norm (integrable_const ‖v‖) hAE
        simpa only [integral_const, smul_eq_mul, mul_comm (μ.real Set.univ)] using h1.trans h2 }
  have hx₀_mem : x₀ ∈ K := by
    rw [hK_mem, ← Lp.coeFn_nonneg]
    have hx₀_ae : x₀ =ᵐ[μ] (Set.Icc (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) :=
      MemLp.coeFn_toLp ((memLp_const (1 : ℝ)).indicator measurableSet_Icc.nullMeasurableSet)
    filter_upwards [hx₀_ae] with x hx
    rw [hx]
    by_cases hxI : x ∈ Set.Icc (1 / 2 : ℝ) 1
    · rw [Set.indicator_of_mem hxI]
      exact zero_le_one
    · rw [Set.indicator_of_notMem hxI]
      exact le_rfl
  have hx₀_front : x₀ ∈ frontier (K : Set E) := by
    rw [K.isClosed.frontier_eq]
    refine ⟨hx₀_mem, ?_⟩
    intro hx₀_int
    obtain ⟨U, hU_sub, hU_open, hx₀_U⟩ := mem_interior.mp hx₀_int
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀_U
    have hδ_sub : Metric.ball x₀ δ ⊆ (K : Set E) := hδ_ball.trans hU_sub
    let z : E := x₀ - (δ / 2) • e
    have hz_ball : z ∈ Metric.ball x₀ δ := by
      rw [Metric.mem_ball, dist_eq_norm, show z - x₀ = -((δ / 2) • e) by simp [z], norm_neg,
        norm_smul, Real.norm_of_nonneg (by positivity)]
      have he_le : ‖e‖ ≤ 1 := by
        rw [Lp.norm_def]
        refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
        have h_eq : eLpNorm (⇑e) ⊤ μ = eLpNorm (fun _ : ℝ ↦ (1 : ℝ)) ⊤ μ :=
          eLpNorm_congr_ae (MemLp.coeFn_toLp _)
        rw [h_eq, eLpNorm_exponent_top (memLp_const (1 : ℝ)).aestronglyMeasurable]
        · exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun _ ↦ by norm_num)
        · exact ⊤
      nlinarith
    have hz_nn : 0 ≤ᵐ[μ] z := (Lp.coeFn_nonneg z).mpr ((hK_mem z).mp (hδ_sub hz_ball))
    have hhalf : 0 < μ (Set.Ico (0 : ℝ) (1 / 2)) := by
      rw [Measure.restrict_apply measurableSet_Ico,
        Set.inter_eq_left.mpr (Ico_subset_Icc_self.trans (Icc_subset_Icc_right (by norm_num))),
        Real.volume_Ico]
      norm_num
    have hcontra : μ (Set.Ico (0 : ℝ) (1 / 2)) = 0 := by
      refine measure_mono_null (s := Set.Ico (0 : ℝ) (1 / 2))
        (t := {x | ¬ (0 ≤ z x ∧ z x = x₀ x - (δ / 2) * 1 ∧
          x₀ x = (Set.Icc (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x)}) ?_ ?_
      · intro x hx
        simp only [Set.mem_ofPred_eq, not_and]
        intro hzx hzeq hx₀eq
        have hnot : x ∉ Set.Icc (1 / 2 : ℝ) 1 := fun hmem ↦ by linarith [hx.2, hmem.1]
        rw [hx₀eq, Set.indicator_of_notMem hnot] at hzeq
        linarith
      · have h1 := hz_nn
        have h2 := Lp.coeFn_sub x₀ ((δ / 2) • e)
        have h3 := Lp.coeFn_smul (δ / 2) e
        have h4 : (e : ℝ → ℝ) =ᵐ[μ] fun _ ↦ (1 : ℝ) := MemLp.coeFn_toLp _
        have h5 : (x₀ : ℝ → ℝ) =ᵐ[μ] (Set.Icc (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) :=
          MemLp.coeFn_toLp _
        refine ae_iff.mp ?_
        filter_upwards [h1, h2, h3, h4, h5] with x hz_x hsub_x hsmul_x he_x hx₀_x
        refine ⟨hz_x, ?_, hx₀_x⟩
        dsimp only [z]
        rw [hsub_x, Pi.sub_apply, hsmul_x, Pi.smul_apply, he_x, smul_eq_mul]
    exact hhalf.ne' hcontra
  have hIw : ∀ z : E, (∫ x, z x ∂μ) = I z := fun _ ↦ rfl
  let L : ℝ := 2 * (‖I‖ * ‖e‖ + 1)
  have hG_cara : IsCaratheodoryLipschitzOn G 0 1 (fun _ ↦ L) := by
    refine ⟨zero_le_one, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ by positivity, ?_, ?_, ?_⟩
    · intro v
      have hmeas : Measurable
          (fun t : ℝ ↦ 1 + (Set.Icc (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t) :=
        measurable_const.add (measurable_const.indicator measurableSet_Icc)
      simpa only [G, hIw] using hmeas.aestronglyMeasurable.smul_const (I v • e - v)
    · have hI0 : I 0 = 0 := map_zero I
      have h0_eq : (fun t : ℝ ↦ G t 0) = 0 := by
        ext t; simp [G, hIw, hI0]
      rw [h0_eq]
      exact integrableOn_zero
    · refine Eventually.of_forall fun t v w ↦ ?_
      have hc : ‖1 + (Set.Icc (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t‖ ≤ 2 := by
        rw [Real.norm_eq_abs, Set.indicator_apply]
        split_ifs <;> norm_num
      have hlin : (I v • e - v) - (I w • e - w) = I (v - w) • e - (v - w) := by
        rw [map_sub, sub_smul]; abel
      calc ‖G t v - G t w‖
        _ = ‖1 + (Set.Icc (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t‖ *
              ‖(I v • e - v) - (I w • e - w)‖ := by
            simp only [G, hIw]; rw [← smul_sub, norm_smul]
        _ ≤ 2 * (‖I (v - w) • e‖ + ‖v - w‖) := by
            gcongr; rw [hlin]; exact norm_sub_le _ _
        _ ≤ 2 * (‖I‖ * ‖v - w‖ * ‖e‖ + 1 * ‖v - w‖) := by
            rw [one_mul ‖v - w‖]
            gcongr
            rw [norm_smul]
            exact mul_le_mul_of_nonneg_right (I.le_opNorm _) (norm_nonneg _)
        _ = L * ‖v - w‖ := by dsimp only [L]; ring
  have htan : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), ∀ y ∈ frontier (K : Set E),
      ∀ f : StrongDual ℝ E, (∀ x ∈ K, 0 ≤ f x) → f y = 0 → 0 ≤ f (G t y) := by
    refine Eventually.of_forall fun t y hy f hf_nn hf_y ↦ ?_
    have hy_mem : y ∈ K := (K.isClosed.frontier_eq ▸ hy).1
    have hy_nn : 0 ≤ᵐ[μ] y := (Lp.coeFn_nonneg y).mpr ((hK_mem y).mp hy_mem)
    have hIy_nn : 0 ≤ I y := integral_nonneg_of_ae hy_nn
    have hfe_nn : 0 ≤ f e := hf_nn e (interior_subset he_int)
    have hcoeff : 0 ≤ 1 + (Set.Icc (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t := by
      rw [Set.indicator_apply]; split_ifs <;> norm_num
    simp only [G, hIw, map_smul, map_sub, smul_eq_mul, hf_y, sub_zero]
    exact mul_nonneg hcoeff (mul_nonneg hIy_nn hfe_nn)
  obtain ⟨u, hu_cont, hu_eq, hu_cone, hu_uniq⟩ :=
    existsUnique_sol_cone_of_lipschitz hK_int hG_cara htan hx₀_mem
  exact ⟨hnot_proper, K, hK_mem, hK_int, hx₀_front, ⟨L, by positivity, hG_cara⟩, htan,
    u, hu_cont, hu_eq, hu_cone, hu_uniq⟩

/-- **Boundary-tangency sharpness witness.**
On `ℝ` with the closed positive cone `K = ProperCone.positive ℝ ℝ = [0, ∞)`, if the boundary
tangency condition fails (`f (G t y) < 0` at `y = 0`), then forward cone invariance fails even
for a constant smooth vector field `G t x = -1`. -/
theorem cone_invariance_tangent_sharp :
    let K : ProperCone ℝ ℝ := ProperCone.positive ℝ ℝ
    let G : ℝ → ℝ → ℝ := fun _ _ ↦ -1
    let u : ℝ → ℝ := fun t ↦ -t
    (interior (K : Set ℝ)).Nonempty ∧
      (∀ t : ℝ, ∀ x y : ℝ, dist (G t x) (G t y) ≤ 0 * dist x y) ∧
      ContinuousOn u (Set.Ico (0 : ℝ) 1) ∧
      u 0 ∈ K ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt u (G t (u t)) t) ∧
      (∃ (y : ℝ) (f : StrongDual ℝ ℝ), y ∈ frontier (K : Set ℝ) ∧
        (∀ x ∈ K, 0 ≤ f x) ∧ f y = 0 ∧ f (G 0 y) < 0) ∧
      ¬ (∀ t ∈ Set.Ico (0 : ℝ) 1, u t ∈ K) := by
  intro K G u
  have hK_int : (interior (K : Set ℝ)).Nonempty := by
    refine ⟨1, mem_interior.mpr ⟨Metric.ball (1 : ℝ) (1 / 2), fun x hx ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩⟩
    rw [SetLike.mem_coe, ProperCone.mem_positive]
    rw [Metric.mem_ball, Real.dist_eq] at hx
    linarith [(abs_lt.mp hx).1]
  have hu0 : u 0 ∈ K := by simp [K, u]
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt u (G t (u t)) t := fun t _ ↦
    (hasDerivAt_id t).neg.congr_deriv (by simp [G])
  have hsharp : ∃ (y : ℝ) (f : StrongDual ℝ ℝ), y ∈ frontier (K : Set ℝ) ∧
      (∀ x ∈ K, 0 ≤ f x) ∧ f y = 0 ∧ f (G 0 y) < 0 := by
    refine ⟨0, ContinuousLinearMap.id ℝ ℝ, ?_, fun x hx ↦ ?_, rfl, by simp [G]⟩
    · rw [K.isClosed.frontier_eq]
      refine ⟨K.zero_mem, ?_⟩
      intro h0
      obtain ⟨U, hU_sub, hU_open, h0_U⟩ := mem_interior.mp h0
      obtain ⟨δ, hδ, hδ_ball⟩ := Metric.isOpen_iff.mp hU_open 0 h0_U
      have hsub : Metric.ball (0 : ℝ) δ ⊆ (K : Set ℝ) := hδ_ball.trans hU_sub
      have hmem : -δ / 2 ∈ K := hsub (by rw [Metric.mem_ball, dist_zero_right,
        Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith)
      rw [ProperCone.mem_positive] at hmem
      linarith
    · simpa [K] using hx
  have hnot : ¬ (∀ t ∈ Set.Ico (0 : ℝ) 1, u t ∈ K) := by
    intro h
    have hhalf : u (1 / 2) ∈ K := h (1 / 2) ⟨by norm_num, by norm_num⟩
    change (0 : ℝ) ≤ u (1 / 2) at hhalf
    norm_num [u] at hhalf
  exact ⟨hK_int, fun _ _ _ ↦ by simp [G], continuous_neg.continuousOn, hu0, hderiv, hsharp, hnot⟩

end Witnesses

end ODE
