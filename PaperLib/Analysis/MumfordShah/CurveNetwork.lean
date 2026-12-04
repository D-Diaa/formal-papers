/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Topology.JordanCurve.Path

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Planar $C^1$ Curve Networks, Local Singularities, and Loose Ends

Local $C^1$ geometric point classifications (`MeasureTheory.IsC1RegularArcPoint`,
`MeasureTheory.IsC1LooseEnd`, `MeasureTheory.IsC1TripleJunction`) and finite $C^1$ curve-network
decompositions (`MeasureTheory.IsMSC1Network`) for planar sets $K \subset \mathbb{C}$, aimed at the
regularity theory of planar Mumford–Shah minimizers.

## Main declarations

- **Local $C^1$ classifications & disjointness**: `MeasureTheory.IsC1RegularArcPoint`,
  `MeasureTheory.isC1RegularArcPoint_def`, `MeasureTheory.IsC1RegularArcPoint.mem`,
  `MeasureTheory.IsC1LooseEnd`, `MeasureTheory.isC1LooseEnd_def`,
  `MeasureTheory.IsC1LooseEnd.mem`, `MeasureTheory.IsC1TripleJunction`,
  `MeasureTheory.isC1TripleJunction_def`, `MeasureTheory.IsC1TripleJunction.mem`,
  and `MeasureTheory.IsC1RegularArcPoint.not_isC1LooseEnd`.
- **Similarity invariance**: `isC1RegularArcPoint_translate_iff`, `isC1LooseEnd_translate_iff`,
  `isC1TripleJunction_translate_iff`, `isC1RegularArcPoint_mul_left_iff`,
  `isC1LooseEnd_mul_left_iff`, `isC1TripleJunction_mul_left_iff`,
  `isC1RegularArcPoint_rotate_iff`, `isC1LooseEnd_rotate_iff`, `isC1TripleJunction_rotate_iff`.
- **Finite $C^1$ curve networks**: `MeasureTheory.IsMSC1Network`, `MeasureTheory.isMSC1Network_def`,
  and `MeasureTheory.IsMSC1Network.exists_isC1LooseEnd_of_no_jordanCurve`.
- **Witnesses**: `isC1LooseEnd_unitSegment_zero`, `isC1LooseEnd_unitSegment_one`,
  `isMSC1Network_unitSegment`, `not_exists_isJordanCurve_subset_unitSegment`,
  `isC1RegularArcPoint_unitSphere`, `isMSC1Network_unitSphere`, `not_isC1LooseEnd_unitSphere`,
  and `not_isMSC1Network_singleton`.
-/

public section

namespace MeasureTheory

open Metric Set Topology

/-! ### Local $C^1$ geometric point classifications -/

/-- A point `x` of `K ⊆ ℂ` is a **$C^1$ regular arc point** if `K` coincides inside some open ball
`Metric.ball x r` with the interior of an embedded $C^1$ arc `γ : [-1, 1] → ℂ` having nonvanishing
derivative, `γ 0 = x`, and endpoints outside `Metric.ball x r`. -/
def IsC1RegularArcPoint (K : Set ℂ) (x : ℂ) : Prop :=
  x ∈ K ∧ ∃ r > 0, ∃ γ : ℝ → ℂ,
    ContDiffOn ℝ 1 γ (Icc (-1) 1) ∧ InjOn γ (Icc (-1) 1) ∧
    (∀ t ∈ Icc (-1) 1, deriv γ t ≠ 0) ∧ γ 0 = x ∧ γ (-1) ∉ ball x r ∧ γ 1 ∉ ball x r ∧
    γ '' Ioo (-1) 1 ⊆ K ∧ K ∩ ball x r ⊆ γ '' Ioo (-1) 1

/-- Definitional unfolding of `MeasureTheory.IsC1RegularArcPoint`. -/
theorem isC1RegularArcPoint_def {K : Set ℂ} {x : ℂ} :
    IsC1RegularArcPoint K x ↔ x ∈ K ∧ ∃ r > 0, ∃ γ : ℝ → ℂ,
      ContDiffOn ℝ 1 γ (Icc (-1) 1) ∧ InjOn γ (Icc (-1) 1) ∧
      (∀ t ∈ Icc (-1) 1, deriv γ t ≠ 0) ∧ γ 0 = x ∧ γ (-1) ∉ ball x r ∧ γ 1 ∉ ball x r ∧
      γ '' Ioo (-1) 1 ⊆ K ∧ K ∩ ball x r ⊆ γ '' Ioo (-1) 1 := Iff.rfl

/-- A $C^1$ regular arc point of `K` belongs to `K`. -/
theorem IsC1RegularArcPoint.mem {K : Set ℂ} {x : ℂ} (h : IsC1RegularArcPoint K x) : x ∈ K := h.1

/-- A point `x` of `K ⊆ ℂ` is a **$C^1$ loose end** if `K` coincides inside some open ball
`Metric.ball x r` with a half-open embedded $C^1$ arc `γ : [0, 1] → ℂ` starting at `γ 0 = x`
with nonvanishing derivative and far endpoint `γ 1 ∉ Metric.ball x r`. -/
def IsC1LooseEnd (K : Set ℂ) (x : ℂ) : Prop :=
  x ∈ K ∧ ∃ r > 0, ∃ γ : ℝ → ℂ,
    ContDiffOn ℝ 1 γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧ (∀ t ∈ Icc 0 1, deriv γ t ≠ 0) ∧
    γ 0 = x ∧ γ 1 ∉ ball x r ∧ γ '' Ico 0 1 ⊆ K ∧ K ∩ ball x r ⊆ γ '' Ico 0 1

/-- Definitional unfolding of `MeasureTheory.IsC1LooseEnd`. -/
theorem isC1LooseEnd_def {K : Set ℂ} {x : ℂ} :
    IsC1LooseEnd K x ↔ x ∈ K ∧ ∃ r > 0, ∃ γ : ℝ → ℂ,
      ContDiffOn ℝ 1 γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧ (∀ t ∈ Icc 0 1, deriv γ t ≠ 0) ∧
      γ 0 = x ∧ γ 1 ∉ ball x r ∧ γ '' Ico 0 1 ⊆ K ∧ K ∩ ball x r ⊆ γ '' Ico 0 1 := Iff.rfl

/-- A $C^1$ loose end of `K` belongs to `K`. -/
theorem IsC1LooseEnd.mem {K : Set ℂ} {x : ℂ} (h : IsC1LooseEnd K x) : x ∈ K := h.1

/-- A point `x` of `K ⊆ ℂ` is a **$C^1$ triple junction** if `K` coincides inside some open ball
`Metric.ball x r` with the union of three embedded $C^1$ half-arcs `γ 0, γ 1, γ 2 : [0, 1] → ℂ`
starting at `x`, meeting pairwise only at `x`, exiting `ball x r`, and having unit tangent vectors
at `x` with pairwise real inner product `-1 / 2` ($120^\circ$). -/
def IsC1TripleJunction (K : Set ℂ) (x : ℂ) : Prop :=
  x ∈ K ∧ ∃ r > 0, ∃ γ : Fin 3 → ℝ → ℂ,
    (∀ i, ContDiffOn ℝ 1 (γ i) (Icc 0 1)) ∧ (∀ i, InjOn (γ i) (Icc 0 1)) ∧
    (∀ i, ∀ t ∈ Icc 0 1, deriv (γ i) t ≠ 0) ∧ (∀ i, γ i 0 = x) ∧ (∀ i, γ i 1 ∉ ball x r) ∧
    (∀ i j, i ≠ j → Disjoint (γ i '' Ioc 0 1) (γ j '' Ioc 0 1)) ∧
    (∀ i j, i ≠ j → inner ℝ (‖deriv (γ i) 0‖⁻¹ • deriv (γ i) 0)
      (‖deriv (γ j) 0‖⁻¹ • deriv (γ j) 0) = -(1 / 2 : ℝ)) ∧
    (⋃ i, γ i '' Ico 0 1) ⊆ K ∧ K ∩ ball x r ⊆ ⋃ i, γ i '' Ico 0 1

/-- Definitional unfolding of `MeasureTheory.IsC1TripleJunction`. -/
theorem isC1TripleJunction_def {K : Set ℂ} {x : ℂ} :
    IsC1TripleJunction K x ↔ x ∈ K ∧ ∃ r > 0, ∃ γ : Fin 3 → ℝ → ℂ,
      (∀ i, ContDiffOn ℝ 1 (γ i) (Icc 0 1)) ∧ (∀ i, InjOn (γ i) (Icc 0 1)) ∧
      (∀ i, ∀ t ∈ Icc 0 1, deriv (γ i) t ≠ 0) ∧ (∀ i, γ i 0 = x) ∧ (∀ i, γ i 1 ∉ ball x r) ∧
      (∀ i j, i ≠ j → Disjoint (γ i '' Ioc 0 1) (γ j '' Ioc 0 1)) ∧
      (∀ i j, i ≠ j → inner ℝ (‖deriv (γ i) 0‖⁻¹ • deriv (γ i) 0)
        (‖deriv (γ j) 0‖⁻¹ • deriv (γ j) 0) = -(1 / 2 : ℝ)) ∧
      (⋃ i, γ i '' Ico 0 1) ⊆ K ∧ K ∩ ball x r ⊆ ⋃ i, γ i '' Ico 0 1 := Iff.rfl

/-- A $C^1$ triple junction of `K` belongs to `K`. -/
theorem IsC1TripleJunction.mem {K : Set ℂ} {x : ℂ} (h : IsC1TripleJunction K x) : x ∈ K := h.1

/-! ### Translation, scaling, and rotation invariance -/

private lemma deriv_affine_of_deriv_ne_zero {γ : ℝ → ℂ} {t : ℝ} (h : deriv γ t ≠ 0) (u c : ℂ) :
    deriv (fun s ↦ u * γ s + c) t = u * deriv γ t := by
  have hdiff : DifferentiableAt ℝ γ t := by
    by_contra hnd; exact h (deriv_zero_of_not_differentiableAt hnd)
  have hmul : HasDerivAt (fun s ↦ u * γ s) (u * deriv γ t) t :=
    (ContinuousLinearMap.mul ℝ ℂ u).hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt
  rw [deriv_add_const, hmul.deriv]

private lemma mem_ball_affine_iff {u c x z : ℂ} {r : ℝ} (hu : u ≠ 0) :
    u * z + c ∈ ball (u * x + c) (‖u‖ * r) ↔ z ∈ ball x r := by
  simp only [mem_ball, dist_eq_norm, add_sub_add_right_eq_sub, ← mul_sub, norm_mul]
  exact mul_lt_mul_iff_right₀ (norm_pos_iff.mpr hu)

private lemma inner_mul_left_unit {u a b : ℂ} (hu : ‖u‖ = 1) :
    inner ℝ (u * a) (u * b) = inner ℝ a b := by
  simp only [Complex.inner]
  have hconj : starRingEnd ℂ u * u = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp
  calc (u * b * starRingEnd ℂ (u * a)).re
      = (b * (starRingEnd ℂ u * u) * starRingEnd ℂ a).re := by rw [map_mul]; ring_nf
    _ = (b * starRingEnd ℂ a).re := by rw [hconj, mul_one]

private lemma unit_tangent_mul_left (u v : ℂ) :
    ‖u * v‖⁻¹ • (u * v) = (‖u‖⁻¹ • u) * (‖v‖⁻¹ • v) := by
  simp only [Complex.real_smul, norm_mul, mul_inv]; push_cast; ring

private lemma isC1RegularArcPoint_affine {K : Set ℂ} {x u c : ℂ} (hu : u ≠ 0)
    (h : IsC1RegularArcPoint K x) :
    IsC1RegularArcPoint ((fun z ↦ u * z + c) '' K) (u * x + c) := by
  rcases h with ⟨hx, r, hr, γ, hC1, hinj, hderiv, h0, hm1, h1, hsub, hloc⟩
  refine ⟨⟨x, hx, rfl⟩, ‖u‖ * r, mul_pos (norm_pos_iff.mpr hu) hr, fun t ↦ u * γ t + c,
    (contDiffOn_const.mul hC1).add contDiffOn_const,
    fun s hs t ht hst ↦ hinj hs ht (mul_left_cancel₀ hu (add_right_cancel hst)),
    fun t ht ↦ (deriv_affine_of_deriv_ne_zero (hderiv t ht) u c).symm ▸
      mul_ne_zero hu (hderiv t ht),
    by simp [h0], by rwa [mem_ball_affine_iff hu], by rwa [mem_ball_affine_iff hu],
    by rintro _ ⟨t, ht, rfl⟩; exact ⟨γ t, hsub ⟨t, ht, rfl⟩, rfl⟩,
    by rintro _ ⟨⟨z, hz, rfl⟩, hball⟩
       obtain ⟨t, ht, rfl⟩ := hloc ⟨hz, (mem_ball_affine_iff hu).mp hball⟩; exact ⟨t, ht, rfl⟩⟩

private lemma isC1LooseEnd_affine {K : Set ℂ} {x u c : ℂ} (hu : u ≠ 0) (h : IsC1LooseEnd K x) :
    IsC1LooseEnd ((fun z ↦ u * z + c) '' K) (u * x + c) := by
  rcases h with ⟨hx, r, hr, γ, hC1, hinj, hderiv, h0, h1, hsub, hloc⟩
  refine ⟨⟨x, hx, rfl⟩, ‖u‖ * r, mul_pos (norm_pos_iff.mpr hu) hr, fun t ↦ u * γ t + c,
    (contDiffOn_const.mul hC1).add contDiffOn_const,
    fun s hs t ht hst ↦ hinj hs ht (mul_left_cancel₀ hu (add_right_cancel hst)),
    fun t ht ↦ (deriv_affine_of_deriv_ne_zero (hderiv t ht) u c).symm ▸
      mul_ne_zero hu (hderiv t ht),
    by simp [h0], by rwa [mem_ball_affine_iff hu],
    by rintro _ ⟨t, ht, rfl⟩; exact ⟨γ t, hsub ⟨t, ht, rfl⟩, rfl⟩,
    by rintro _ ⟨⟨z, hz, rfl⟩, hball⟩
       obtain ⟨t, ht, rfl⟩ := hloc ⟨hz, (mem_ball_affine_iff hu).mp hball⟩; exact ⟨t, ht, rfl⟩⟩

private lemma isC1TripleJunction_affine {K : Set ℂ} {x u c : ℂ} (hu : u ≠ 0)
    (h : IsC1TripleJunction K x) :
    IsC1TripleJunction ((fun z ↦ u * z + c) '' K) (u * x + c) := by
  rcases h with ⟨hx, r, hr, γ, hC1, hinj, hderiv, h0, h1, hdisj, hang, hsub, hloc⟩
  have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hu1 : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
      inv_mul_cancel₀ hunorm.ne']
  refine ⟨⟨x, hx, rfl⟩, ‖u‖ * r, mul_pos hunorm hr, fun i t ↦ u * γ i t + c,
    fun i ↦ (contDiffOn_const.mul (hC1 i)).add contDiffOn_const,
    fun i s hs t ht hst ↦ hinj i hs ht (mul_left_cancel₀ hu (add_right_cancel hst)),
    fun i t ht ↦ (deriv_affine_of_deriv_ne_zero (hderiv i t ht) u c).symm ▸
      mul_ne_zero hu (hderiv i t ht),
    fun i ↦ by simp [h0 i], fun i ↦ by rw [mem_ball_affine_iff hu]; exact h1 i,
    fun i j hij ↦ disjoint_left.mpr fun _ ⟨s, hs, hs'⟩ ⟨t, ht, ht'⟩ ↦
      disjoint_left.mp (hdisj i j hij) ⟨s, hs, rfl⟩
        ⟨t, ht, mul_left_cancel₀ hu (add_right_cancel (ht'.trans hs'.symm))⟩,
    fun i j hij ↦ by
      rw [deriv_affine_of_deriv_ne_zero (hderiv i 0 ⟨le_rfl, zero_le_one⟩),
        deriv_affine_of_deriv_ne_zero (hderiv j 0 ⟨le_rfl, zero_le_one⟩),
        unit_tangent_mul_left, unit_tangent_mul_left, inner_mul_left_unit hu1]
      exact hang i j hij,
    by rintro _ ⟨_, ⟨i, rfl⟩, t, ht, rfl⟩
       exact ⟨γ i t, hsub (mem_iUnion.mpr ⟨i, ⟨t, ht, rfl⟩⟩), rfl⟩,
    by rintro _ ⟨⟨z, hz, rfl⟩, hball⟩
       obtain ⟨_, ⟨i, rfl⟩, t, ht, rfl⟩ := hloc ⟨hz, (mem_ball_affine_iff hu).mp hball⟩
       exact mem_iUnion.mpr ⟨i, ⟨t, ht, rfl⟩⟩⟩

private lemma affine_iff_of_forward {P : Set ℂ → ℂ → Prop}
    (hforw : ∀ {K : Set ℂ} {x u c : ℂ}, u ≠ 0 → P K x → P ((fun z ↦ u * z + c) '' K) (u * x + c))
    {K : Set ℂ} {x u c : ℂ} (hu : u ≠ 0) :
    P ((fun z ↦ u * z + c) '' K) (u * x + c) ↔ P K x := by
  refine ⟨fun h ↦ ?_, hforw hu⟩
  have h' := hforw (inv_ne_zero hu) (c := -(u⁻¹ * c)) h
  have hK : (fun z ↦ u⁻¹ * z + -(u⁻¹ * c)) '' ((fun z ↦ u * z + c) '' K) = K := by
    ext z; simp only [mem_image]
    exact ⟨by rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; convert hw using 1; field_simp; ring,
      fun hz ↦ ⟨u * z + c, ⟨z, hz, rfl⟩, by field_simp; ring⟩⟩
  have hx : u⁻¹ * (u * x + c) + -(u⁻¹ * c) = x := by field_simp; ring
  rwa [hK, hx] at h'

/-- Translation invariance of `MeasureTheory.IsC1RegularArcPoint`. -/
theorem isC1RegularArcPoint_translate_iff (K : Set ℂ) (x c : ℂ) :
    IsC1RegularArcPoint ((· + c) '' K) (x + c) ↔ IsC1RegularArcPoint K x := by
  simpa using
    affine_iff_of_forward isC1RegularArcPoint_affine (K := K) (x := x) (c := c) one_ne_zero

/-- Translation invariance of `MeasureTheory.IsC1LooseEnd`. -/
theorem isC1LooseEnd_translate_iff (K : Set ℂ) (x c : ℂ) :
    IsC1LooseEnd ((· + c) '' K) (x + c) ↔ IsC1LooseEnd K x := by
  simpa using affine_iff_of_forward isC1LooseEnd_affine (K := K) (x := x) (c := c) one_ne_zero

/-- Translation invariance of `MeasureTheory.IsC1TripleJunction`. -/
theorem isC1TripleJunction_translate_iff (K : Set ℂ) (x c : ℂ) :
    IsC1TripleJunction ((· + c) '' K) (x + c) ↔ IsC1TripleJunction K x := by
  simpa using affine_iff_of_forward isC1TripleJunction_affine (K := K) (x := x) (c := c) one_ne_zero

/-- Nonzero complex scaling and rotation invariance of `MeasureTheory.IsC1RegularArcPoint`. -/
theorem isC1RegularArcPoint_mul_left_iff {K : Set ℂ} {x u : ℂ} (hu : u ≠ 0) :
    IsC1RegularArcPoint ((u * ·) '' K) (u * x) ↔ IsC1RegularArcPoint K x := by
  simpa using affine_iff_of_forward isC1RegularArcPoint_affine (K := K) (x := x) (c := 0) hu

/-- Nonzero complex scaling and rotation invariance of `MeasureTheory.IsC1LooseEnd`. -/
theorem isC1LooseEnd_mul_left_iff {K : Set ℂ} {x u : ℂ} (hu : u ≠ 0) :
    IsC1LooseEnd ((u * ·) '' K) (u * x) ↔ IsC1LooseEnd K x := by
  simpa using affine_iff_of_forward isC1LooseEnd_affine (K := K) (x := x) (c := 0) hu

/-- Nonzero complex scaling and rotation invariance of `MeasureTheory.IsC1TripleJunction`. -/
theorem isC1TripleJunction_mul_left_iff {K : Set ℂ} {x u : ℂ} (hu : u ≠ 0) :
    IsC1TripleJunction ((u * ·) '' K) (u * x) ↔ IsC1TripleJunction K x := by
  simpa using affine_iff_of_forward isC1TripleJunction_affine (K := K) (x := x) (c := 0) hu

/-- Rotation invariance of `MeasureTheory.IsC1RegularArcPoint` by a unit complex number. -/
@[simp] theorem isC1RegularArcPoint_rotate_iff (K : Set ℂ) (x : ℂ) (u : Circle) :
    IsC1RegularArcPoint (((u : ℂ) * ·) '' K) ((u : ℂ) * x) ↔ IsC1RegularArcPoint K x :=
  isC1RegularArcPoint_mul_left_iff (Circle.coe_ne_zero u)

/-- Rotation invariance of `MeasureTheory.IsC1LooseEnd` by a unit complex number. -/
@[simp] theorem isC1LooseEnd_rotate_iff (K : Set ℂ) (x : ℂ) (u : Circle) :
    IsC1LooseEnd (((u : ℂ) * ·) '' K) ((u : ℂ) * x) ↔ IsC1LooseEnd K x :=
  isC1LooseEnd_mul_left_iff (Circle.coe_ne_zero u)

/-- Rotation invariance of `MeasureTheory.IsC1TripleJunction` by a unit complex number. -/
@[simp] theorem isC1TripleJunction_rotate_iff (K : Set ℂ) (x : ℂ) (u : Circle) :
    IsC1TripleJunction (((u : ℂ) * ·) '' K) ((u : ℂ) * x) ↔ IsC1TripleJunction K x :=
  isC1TripleJunction_mul_left_iff (Circle.coe_ne_zero u)

/-! ### Regular arc points cannot be loose ends -/

/-- A $C^1$ regular arc point of `K` cannot simultaneously be a $C^1$ loose end of `K`. -/
theorem IsC1RegularArcPoint.not_isC1LooseEnd {K : Set ℂ} {x : ℂ}
    (hreg : IsC1RegularArcPoint K x) : ¬ IsC1LooseEnd K x := by
  rintro ⟨_, r₂, hr₂, β, hβC1, hβinj, _, hβ0, _, _, hβloc⟩
  rcases hreg with ⟨_, _, _, α, hαC1, hαinj, _, hα0, _, _, hαsub, _⟩
  have hαat0 : ContinuousAt α 0 :=
    hαC1.continuousOn.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨δ₀, hδ₀pos, hδ₀⟩ := Metric.mem_nhds_iff.mp <|
    hαat0.preimage_mem_nhds (by rw [hα0]; exact Metric.ball_mem_nhds x hr₂)
  set δ : ℝ := min (1 / 2) (δ₀ / 2)
  have hδpos : 0 < δ := lt_min (by norm_num) (half_pos hδ₀pos)
  have hδlt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hα_in_β : ∀ t ∈ Icc (-δ) δ, α t ∈ β '' Icc 0 1 := fun t ht ↦
    image_mono Ico_subset_Icc_self <| hβloc
      ⟨hαsub ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩, hδ₀ <| by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        exact ⟨by linarith [ht.1, min_le_right (1 / 2) (δ₀ / 2)],
          by linarith [ht.2, min_le_right (1 / 2) (δ₀ / 2)]⟩⟩
  have : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  let e : Icc (0 : ℝ) 1 ≃ₜ β '' Icc (0 : ℝ) 1 :=
    Continuous.homeoOfEquivCompactToT2 (f := hβinj.bijOn_image.equiv β)
      (hβC1.continuousOn.mapsToRestrict hβinj.bijOn_image.mapsTo)
  let clamp : ℝ → Icc (-δ) δ := fun t ↦
    ⟨max (-δ) (min δ t), ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩⟩
  let G : ℝ → ℝ := fun t ↦ (e.symm ⟨α (clamp t), hα_in_β _ (clamp t).2⟩ : ℝ)
  have hG_cont : Continuous G := continuous_subtype_val.comp <| e.symm.continuous.comp <|
    Continuous.subtype_mk ((hαC1.continuousOn.mono
      (Icc_subset_Icc (by linarith) (by linarith))).domRestrict.comp
      (Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _)) _
  have hβG : ∀ t ∈ Icc (-δ) δ, β (G t) = α t := fun t ht ↦ by
    have h1 := congrArg Subtype.val (e.apply_symm_apply ⟨α (clamp t), hα_in_β _ (clamp t).2⟩)
    change β (G t) = α (clamp t) at h1
    rwa [show (clamp t : ℝ) = t by simp [clamp, min_eq_right ht.2, max_eq_right ht.1]] at h1
  have hG0 : G 0 = 0 := hβinj (e.symm _).2 ⟨le_rfl, zero_le_one⟩
    (by rw [hβG 0 ⟨by linarith, by linarith⟩, hα0, hβ0])
  have hG_pos : ∀ t ∈ Icc (-δ) δ, t ≠ 0 → 0 < G t := fun t ht ht0 ↦
    lt_of_le_of_ne (e.symm _).2.1 fun hzero ↦ ht0 <| hαinj
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨by norm_num, by norm_num⟩
      (by rw [← hβG t ht, ← hzero, hβ0, hα0])
  have hm_pos : 0 < min (G (-δ)) (G δ) := lt_min (hG_pos (-δ) ⟨le_rfl, by linarith⟩ (by linarith))
    (hG_pos δ ⟨by linarith, le_rfl⟩ hδpos.ne')
  obtain ⟨s₁, hs₁, hGs₁⟩ := intermediate_value_Icc' (show -δ ≤ 0 by linarith) hG_cont.continuousOn
    (show min (G (-δ)) (G δ) ∈ Icc (G 0) (G (-δ)) by rw [hG0]; exact ⟨hm_pos.le, min_le_left _ _⟩)
  obtain ⟨s₂, hs₂, hGs₂⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ δ by linarith)
    hG_cont.continuousOn
    (show min (G (-δ)) (G δ) ∈ Icc (G 0) (G δ) by rw [hG0]; exact ⟨hm_pos.le, min_le_right _ _⟩)
  exact (lt_trans (lt_of_le_of_ne hs₁.2 fun h0 ↦ by subst h0; linarith [hGs₁, hG0])
    (lt_of_le_of_ne hs₂.1 fun h0 ↦ by subst h0; linarith [hGs₂, hG0])).ne <|
    hαinj ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩ ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩ <|
      by rw [← hβG s₁ ⟨hs₁.1, by linarith [hs₁.2]⟩, ← hβG s₂ ⟨by linarith [hs₂.1], hs₂.2⟩,
        hGs₁, hGs₂]

/-! ### Finite $C^1$ curve-network decomposition -/

/-- A planar set `K ⊆ ℂ` is a **finite $C^1$ curve network** if it is the union of a finite vertex
set `V`, finitely many $C^1$ arcs `γ i : [0, 1] → ℂ` with nonvanishing derivatives, injective
interiors disjoint from `V` and from one another, and endpoints in `V`, and finitely many $C^1$
Jordan loops `L j`, such that every vertex `v ∈ V` is either a $C^1$ loose end of `K` or is
incident to at least two half-arc ends. -/
def IsMSC1Network (K : Set ℂ) : Prop :=
  ∃ (V : Finset ℂ) (m : ℕ) (γ : Fin m → ℝ → ℂ) (k : ℕ) (L : Fin k → Set ℂ),
    K = (V : Set ℂ) ∪ (⋃ i, γ i '' Icc 0 1) ∪ (⋃ j, L j) ∧
    (∀ i, ContDiffOn ℝ 1 (γ i) (Icc 0 1)) ∧ (∀ i, ∀ t ∈ Icc 0 1, deriv (γ i) t ≠ 0) ∧
    (∀ i, InjOn (γ i) (Ioo 0 1)) ∧ (∀ i, γ i 0 ∈ V ∧ γ i 1 ∈ V) ∧
    (∀ i, Disjoint (γ i '' Ioo 0 1) (V : Set ℂ)) ∧
    (∀ i j, i ≠ j → Disjoint (γ i '' Ioo 0 1) (γ j '' Ioo 0 1)) ∧
    (∀ j, TauCeti.IsJordanCurve (L j) ∧ ∀ x ∈ L j, IsC1RegularArcPoint (L j) x) ∧
    (∀ v ∈ V, IsC1LooseEnd K v ∨
      2 ≤ (Finset.univ.filter fun e : Fin m × Bool ↦ cond e.2 (γ e.1 1) (γ e.1 0) = v).card)

/-- Definitional unfolding of `MeasureTheory.IsMSC1Network`. -/
theorem isMSC1Network_def {K : Set ℂ} :
    IsMSC1Network K ↔ ∃ (V : Finset ℂ) (m : ℕ) (γ : Fin m → ℝ → ℂ) (k : ℕ) (L : Fin k → Set ℂ),
      K = (V : Set ℂ) ∪ (⋃ i, γ i '' Icc 0 1) ∪ (⋃ j, L j) ∧
      (∀ i, ContDiffOn ℝ 1 (γ i) (Icc 0 1)) ∧ (∀ i, ∀ t ∈ Icc 0 1, deriv (γ i) t ≠ 0) ∧
      (∀ i, InjOn (γ i) (Ioo 0 1)) ∧ (∀ i, γ i 0 ∈ V ∧ γ i 1 ∈ V) ∧
      (∀ i, Disjoint (γ i '' Ioo 0 1) (V : Set ℂ)) ∧
      (∀ i j, i ≠ j → Disjoint (γ i '' Ioo 0 1) (γ j '' Ioo 0 1)) ∧
      (∀ j, TauCeti.IsJordanCurve (L j) ∧ ∀ x ∈ L j, IsC1RegularArcPoint (L j) x) ∧
      (∀ v ∈ V, IsC1LooseEnd K v ∨
        2 ≤ (Finset.univ.filter fun e : Fin m × Bool ↦ cond e.2 (γ e.1 1) (γ e.1 0) = v).card) :=
  Iff.rfl

/-! ### Private combinatorial and topological helpers for the loose-end theorem -/

private lemma exists_simple_cycle_of_two_le_deg {α : Type*} [Fintype α] [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (hdeg : ∀ v : α, 2 ≤ (Finset.univ.filter (G.Adj v)).card) :
    ∃ (n : ℕ) (hn : 3 ≤ n) (c : Fin n → α), Function.Injective c ∧
      ∀ r : Fin n, G.Adj (c r) (c ⟨(r.1 + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
  classical
  let P : ℕ → Prop := fun k ↦ ∃ l : List α, l.length = k ∧ l ≠ [] ∧ l.Nodup ∧ l.IsChain G.Adj
  have hP1 : P 1 := let ⟨v₀⟩ := ‹Nonempty α›
    ⟨[v₀], rfl, List.cons_ne_nil _ _, List.nodup_singleton _, List.isChain_singleton _⟩
  set M : ℕ := Nat.findGreatest P (Fintype.card α)
  rcases Nat.findGreatest_spec (Fintype.card_pos (α := α)) hP1 with
    ⟨l, hl_len, hl_ne, hl_nodup, hl_chain⟩
  cases l with
  | nil => exact absurd rfl hl_ne
  | cons v rest =>
    obtain ⟨w, hvw, hw_ne_second⟩ :
        ∃ w : α, G.Adj v w ∧ (∀ u tail, rest = u :: tail → w ≠ u) := by
      cases rest with
      | nil =>
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by linarith [hdeg v])
        exact ⟨w, (Finset.mem_filter.mp hw).2, fun _ _ h ↦ nomatch h⟩
      | cons u tail =>
        obtain ⟨w, hw, hwu⟩ := Finset.exists_mem_ne (by linarith [hdeg v]) u
        exact ⟨w, (Finset.mem_filter.mp hw).2, fun _ _ h ↦ by cases h; exact hwu⟩
    have hw_mem : w ∈ v :: rest := by
      by_contra hnotmem
      have hnodup' : (w :: v :: rest).Nodup := List.nodup_cons.mpr ⟨hnotmem, hl_nodup⟩
      have hlen' : (w :: v :: rest).length = M + 1 := by simp [M, hl_len]
      exact Nat.findGreatest_is_greatest (Nat.lt_succ_self M)
        (hlen' ▸ hnodup'.length_le_card : M + 1 ≤ Fintype.card α)
        ⟨w :: v :: rest, hlen', List.cons_ne_nil _ _, hnodup',
          List.isChain_cons_cons.mpr ⟨hvw.symm, hl_chain⟩⟩
    let L := v :: rest; let j : ℕ := L.idxOf w
    have hj_lt : j < L.length := List.idxOf_lt_length_of_mem hw_mem
    have hLj : L[j]'hj_lt = w := List.getElem_idxOf hj_lt
    have hj_ne0 : j ≠ 0 := fun h0 ↦ G.ne_of_adj hvw (by simpa [L, h0] using hLj)
    have hj_ne1 : j ≠ 1 := fun h1 ↦ by
      cases rest with
      | nil => simp [L] at hj_lt; omega
      | cons u tail => exact hw_ne_second u tail rfl (show u = w by simpa [L, h1] using hLj).symm
    refine ⟨j + 1, by omega, fun r ↦ L[r.1]'(by omega),
      fun r₁ r₂ heq ↦ Fin.ext ((List.Nodup.getElem_inj_iff hl_nodup).mp heq), fun r ↦ ?_⟩
    by_cases hrj : r.1 < j
    · simp only [Nat.mod_eq_of_lt (show r.1 + 1 < j + 1 by omega)]
      exact List.isChain_iff_getElem.mp hl_chain r.1 (by change r.1 + 1 < L.length; omega)
    · have hr_eq : r.1 = j := by omega
      simp only [hr_eq, Nat.mod_self, hLj]; exact hvw.symm

private lemma continuousOn_Icc_piecewise {n : ℕ} {Φ : ℝ → ℂ}
    (hseg : ∀ r : Fin n, ContinuousOn Φ (Icc (r : ℝ) ((r : ℝ) + 1))) :
    ContinuousOn Φ (Icc 0 (n : ℝ)) := by
  suffices h : ∀ k : ℕ, k ≤ n → ContinuousOn Φ (Icc 0 (k : ℝ)) from h n le_rfl
  intro k hk; induction k with
  | zero => rw [Nat.cast_zero, Icc_self]; exact continuousOn_singleton _ _
  | succ k ih =>
    have hsub : Icc (0 : ℝ) ((k + 1 : ℕ) : ℝ) =
        Icc (0 : ℝ) (k : ℝ) ∪ Icc (k : ℝ) ((k : ℝ) + 1) := by
      ext t; simp only [mem_Icc, mem_union, Nat.cast_add, Nat.cast_one]
      exact ⟨fun ⟨h0, hle⟩ ↦ (le_total t k).imp (fun h ↦ ⟨h0, h⟩) (fun h ↦ ⟨h, hle⟩),
        fun h ↦ h.elim (fun ⟨h0, htk⟩ ↦ ⟨h0, by linarith⟩)
          (fun ⟨hkt, hle⟩ ↦ ⟨by linarith [Nat.cast_nonneg (α := ℝ) k], hle⟩)⟩
    rw [hsub]
    exact (ih (Nat.le_of_succ_le hk)).union_of_isClosed (hseg ⟨k, hk⟩) isClosed_Icc isClosed_Icc

private lemma arc_inj_or_endpoints {V : Finset ℂ} {γ : ℝ → ℂ}
    (hinj : InjOn γ (Ioo 0 1)) (hends : γ 0 ∈ V ∧ γ 1 ∈ V)
    (hdisj : Disjoint (γ '' Ioo 0 1) (V : Set ℂ))
    {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) (hst : γ s = γ t) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  have hnot : ∀ u ∈ Ioo (0 : ℝ) 1, γ u ∉ (V : Set ℂ) :=
    fun u hu hmem ↦ disjoint_left.mp hdisj ⟨u, hu, rfl⟩ hmem
  rcases eq_or_lt_of_le hs.1 with rfl | hs0 <;> rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · exact Or.inl rfl
  · rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact absurd (hst ▸ hends.1) (hnot t ⟨ht0, ht1⟩)
  · rcases eq_or_lt_of_le hs.2 with rfl | hs1
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact absurd (hst.symm ▸ hends.1) (hnot s ⟨hs0, hs1⟩)
  · rcases eq_or_lt_of_le hs.2 with rfl | hs1 <;> rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · exact Or.inl rfl
    · exact absurd (hst ▸ hends.2) (hnot t ⟨ht0, ht1⟩)
    · exact absurd (hst.symm ▸ hends.2) (hnot s ⟨hs0, hs1⟩)
    · exact Or.inl (hinj ⟨hs0, hs1⟩ ⟨ht0, ht1⟩ hst)

private noncomputable def arcToPath {γ : ℝ → ℂ} (hcont : ContinuousOn γ (Icc 0 1)) :
    Path (γ 0) (γ 1) where
  toFun t := γ t
  continuous_toFun := hcont.comp_continuous continuous_subtype_val (fun t ↦ t.2)
  source' := rfl
  target' := rfl

private lemma range_arcToPath {γ : ℝ → ℂ} (hcont : ContinuousOn γ (Icc 0 1)) :
    range (arcToPath hcont) = γ '' Icc 0 1 := by
  ext z; simp only [mem_range, mem_image, arcToPath, Path.coe_mk_mk]
  exact ⟨fun ⟨t, h⟩ ↦ ⟨t.1, t.2, h⟩, fun ⟨t, ht, h⟩ ↦ ⟨⟨t, ht⟩, h⟩⟩

private lemma exists_jordanCurve_of_cycle {K : Set ℂ} {V : Finset ℂ} {m n : ℕ}
    {γ : Fin m → ℝ → ℂ} {c : Fin n → V} (hn3 : 3 ≤ n) (hc_inj : Function.Injective c)
    (hVsub : (V : Set ℂ) ⊆ K) (hArcSub : ∀ i, γ i '' Icc 0 1 ⊆ K)
    (hC1 : ∀ i, ContDiffOn ℝ 1 (γ i) (Icc 0 1)) (hInjIcc : ∀ i, InjOn (γ i) (Icc 0 1))
    (hdisjV : ∀ i, Disjoint (γ i '' Ioo 0 1) (V : Set ℂ))
    (hdisjArc : ∀ i j, i ≠ j → Disjoint (γ i '' Ioo 0 1) (γ j '' Ioo 0 1))
    (edgeIdx : Fin n → Fin m)
    (hedge : ∀ r : Fin n,
      (γ (edgeIdx r) 0 = c r ∧ γ (edgeIdx r) 1 = c ⟨(r.1 + 1) % n, Nat.mod_lt _ (by omega)⟩) ∨
      (γ (edgeIdx r) 0 = c ⟨(r.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ ∧ γ (edgeIdx r) 1 = c r)) :
    ∃ Γ : Set ℂ, TauCeti.IsJordanCurve Γ ∧ Γ ⊆ K := by
  classical
  let nxt : Fin n → Fin n := fun r ↦ ⟨(r.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
  have hedge_inj : Function.Injective edgeIdx := fun r₁ r₂ hEq ↦ by
    by_contra hne_r
    have hpairs : c r₁ = c r₂ ∨ (c r₁ = c (nxt r₂) ∧ c (nxt r₁) = c r₂) := by
      rcases hedge r₁ with ⟨a0, a1⟩ | ⟨a0, a1⟩ <;> rcases hedge r₂ with ⟨b0, b1⟩ | ⟨b0, b1⟩ <;>
        rw [hEq] at a0 a1
      · exact Or.inl (Subtype.ext (a0.symm.trans b0))
      · exact Or.inr ⟨Subtype.ext (a0.symm.trans b0), Subtype.ext (a1.symm.trans b1)⟩
      · exact Or.inr ⟨Subtype.ext (a1.symm.trans b1), Subtype.ext (a0.symm.trans b0)⟩
      · exact Or.inl (Subtype.ext (a1.symm.trans b1))
    rcases hpairs with h0 | ⟨h01, h10⟩
    · exact hne_r (hc_inj h0)
    · have e1 : r₁.1 = (r₂.1 + 1) % n := congrArg Fin.val (hc_inj h01)
      have e2 : (r₁.1 + 1) % n = r₂.1 := congrArg Fin.val (hc_inj h10)
      have hmod : ∀ a < n, (a + 1) % n = if a + 1 < n then a + 1 else 0 := fun a ha ↦ by
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · exact (show a + 1 = n by omega) ▸ Nat.mod_self n
      rw [hmod r₂.1 r₂.2] at e1; rw [hmod r₁.1 r₁.2] at e2; split_ifs at e1 e2 <;> omega
  let orient : Fin n → ℝ → ℝ := fun r t ↦
    if γ (edgeIdx r) 0 = c r ∧ γ (edgeIdx r) 1 = c (nxt r) then t else 1 - t
  let seg : Fin n → ℝ → ℂ := fun r t ↦ γ (edgeIdx r) (orient r t)
  have hseg0 : ∀ r, seg r 0 = (c r : ℂ) := fun r ↦ by
    simp only [seg, orient]
    split_ifs with h <;> [exact h.1; simpa using ((hedge r).resolve_left h).2]
  have hseg1 : ∀ r, seg r 1 = (c (nxt r) : ℂ) := fun r ↦ by
    simp only [seg, orient]
    split_ifs with h <;> [exact h.2; simpa using ((hedge r).resolve_left h).1]
  have horient_Icc : ∀ r u, u ∈ Icc (0 : ℝ) 1 → orient r u ∈ Icc (0 : ℝ) 1 := fun r u hu ↦ by
    simp only [orient]; split_ifs <;> [exact hu; exact ⟨by linarith [hu.2], by linarith [hu.1]⟩]
  have horient_Ioo : ∀ r u, u ∈ Ioo (0 : ℝ) 1 → orient r u ∈ Ioo (0 : ℝ) 1 := fun r u hu ↦ by
    simp only [orient]; split_ifs <;> [exact hu; exact ⟨by linarith [hu.2], by linarith [hu.1]⟩]
  have horient_inj : ∀ r, Function.Injective (orient r) := fun r s t hst ↦ by
    simp only [orient] at hst; split_ifs at hst <;> linarith
  let Φ : ℝ → ℂ := fun t ↦
    if hr : ⌊t⌋.toNat < n then seg ⟨⌊t⌋.toNat, hr⟩ (t - (⌊t⌋.toNat : ℝ)) else (c ⟨0, by omega⟩ : ℂ)
  have hΦ_eq_seg : ∀ r : Fin n, ∀ t ∈ Icc (r : ℝ) ((r : ℝ) + 1), Φ t = seg r (t - r) :=
    fun r t ht ↦ by
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · have hfl : ⌊(r : ℝ) + 1⌋.toNat = r.1 + 1 := by
          rw [show (r : ℝ) + 1 = ((r.1 + 1 : ℕ) : ℝ) by push_cast; ring,
            Int.floor_natCast, Int.toNat_natCast]
        simp only [Φ, hfl, add_sub_cancel_left]; split_ifs with hr1
        · rw [show ((r : ℝ) + 1) - ((r.1 + 1 : ℕ) : ℝ) = 0 by push_cast; ring, hseg0, hseg1]
          simp [nxt, Nat.mod_eq_of_lt hr1]
        · rw [hseg1]; simp [nxt, show r.1 + 1 = n by omega]
      · have hfl : ⌊t⌋.toNat = r.1 := by
          rw [Int.floor_eq_iff.mpr ⟨by exact_mod_cast ht.1, by exact_mod_cast hlt⟩,
            Int.toNat_natCast]
        simp [Φ, hfl, r.2]
  have hΦ_cont : ContinuousOn Φ (Icc 0 (n : ℝ)) := continuousOn_Icc_piecewise fun r ↦ by
    have horient_cont : Continuous (orient r) := by
      simp only [orient]
      split_ifs <;> [exact continuous_id; exact continuous_const.sub continuous_id]
    exact (((hC1 (edgeIdx r)).continuousOn.comp horient_cont.continuousOn (horient_Icc r)).comp
      (continuousOn_id.sub continuousOn_const)
      (fun t ht ↦ ⟨by change 0 ≤ t - (r : ℝ); linarith [ht.1],
        by change t - (r : ℝ) ≤ 1; linarith [ht.2]⟩)).congr (hΦ_eq_seg r)
  have hΦ_closed : Φ 0 = Φ (n : ℝ) := by
    rw [show Φ 0 = (c ⟨0, by omega⟩ : ℂ) by
      simpa [hseg0] using hΦ_eq_seg ⟨0, by omega⟩ 0 ⟨by simp, by simp⟩]
    simp [Φ]
  have hfl_lt : ∀ x ∈ Ico (0 : ℝ) (n : ℝ),
      ⌊x⌋.toNat < n ∧ (⌊x⌋.toNat : ℝ) ≤ x ∧ x < (⌊x⌋.toNat : ℝ) + 1 := fun x hx ↦ by
    have hcast : ((⌊x⌋.toNat : ℕ) : ℝ) = (⌊x⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hx.1)
    exact ⟨by exact_mod_cast (show ((⌊x⌋.toNat : ℕ) : ℝ) < n from
        hcast ▸ lt_of_le_of_lt (Int.floor_le x) hx.2),
      hcast ▸ Int.floor_le x, hcast ▸ Int.lt_floor_add_one x⟩
  have hΦ_inj : InjOn Φ (Ico 0 (n : ℝ)) := fun s hs t ht hst ↦ by
    obtain ⟨hrs, hs_le, hs_lt⟩ := hfl_lt s hs; obtain ⟨hrt, ht_le, ht_lt⟩ := hfl_lt t ht
    let r₁ : Fin n := ⟨⌊s⌋.toNat, hrs⟩; let r₂ : Fin n := ⟨⌊t⌋.toNat, hrt⟩
    let u₁ : ℝ := s - (r₁ : ℝ); let u₂ : ℝ := t - (r₂ : ℝ)
    have hseg_eq : seg r₁ u₁ = seg r₂ u₂ := by simpa [Φ, r₁, r₂, u₁, u₂, hrs, hrt] using hst
    have hnotV : ∀ (r : Fin n) (u : ℝ), 0 < u → u < 1 → seg r u ∉ (V : Set ℂ) :=
      fun r u h0 h1 ↦ disjoint_left.mp (hdisjV (edgeIdx r)) ⟨_, horient_Ioo r u ⟨h0, h1⟩, rfl⟩
    rcases eq_or_lt_of_le (show 0 ≤ u₁ by linarith) with hu10 | hu1pos <;>
      rcases eq_or_lt_of_le (show 0 ≤ u₂ by linarith) with hu20 | hu2pos
    · rw [← hu10, ← hu20, hseg0, hseg0] at hseg_eq
      linarith [congrArg (fun x : Fin n ↦ (x : ℝ)) (hc_inj (Subtype.ext hseg_eq))]
    · exact absurd (by rw [← hseg_eq, ← hu10, hseg0]; exact (c r₁).2)
        (hnotV r₂ u₂ hu2pos (by linarith))
    · exact absurd (by rw [hseg_eq, ← hu20, hseg0]; exact (c r₂).2)
        (hnotV r₁ u₁ hu1pos (by linarith))
    · have hr_eq : r₁ = r₂ := by
        by_contra hne_r
        exact disjoint_left.mp (hdisjArc (edgeIdx r₁) (edgeIdx r₂) (hedge_inj.ne hne_r))
          ⟨_, horient_Ioo r₁ u₁ ⟨hu1pos, by linarith⟩, rfl⟩
          ⟨_, horient_Ioo r₂ u₂ ⟨hu2pos, by linarith⟩, hseg_eq.symm⟩
      have hu_eq := horient_inj r₂ <| hInjIcc (edgeIdx r₂)
        (horient_Icc r₂ u₁ ⟨hu1pos.le, by linarith⟩)
        (horient_Icc r₂ u₂ ⟨hu2pos.le, by linarith⟩) (hr_eq ▸ hseg_eq)
      linarith [congrArg (fun x : Fin n ↦ (x : ℝ)) hr_eq]
  refine ⟨Φ '' Icc 0 (n : ℝ), TauCeti.isJordanCurve_image_Icc (by positivity)
    hΦ_cont hΦ_closed hΦ_inj, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · simpa [Φ] using hVsub (c ⟨0, by omega⟩).2
  · obtain ⟨hr, hle, hlt1⟩ := hfl_lt t ⟨ht.1, hlt⟩
    simpa [Φ, hr] using hArcSub _ ⟨_, horient_Icc ⟨⌊t⌋.toNat, hr⟩ _ ⟨by linarith, by linarith⟩, rfl⟩

/-- **Curve-Network Loose-End Theorem.** Every nonempty finite $C^1$ curve network `K ⊆ ℂ` that
contains no Jordan curve must possess a $C^1$ loose end. -/
theorem IsMSC1Network.exists_isC1LooseEnd_of_no_jordanCurve {K : Set ℂ}
    (hnet : IsMSC1Network K) (hne : K.Nonempty)
    (hno : ¬ ∃ Γ : Set ℂ, TauCeti.IsJordanCurve Γ ∧ Γ ⊆ K) :
    ∃ p ∈ K, IsC1LooseEnd K p := by
  classical
  by_contra hnoLoose; push Not at hnoLoose
  rcases hnet with ⟨V, m, γ, k, L, hK, hC1, _, hinj, hends, hdisjV, hdisjArc, hL, hV⟩
  have hVsub : (V : Set ℂ) ⊆ K := hK ▸ subset_union_of_subset_left subset_union_left _
  have hArcSub : ∀ i, γ i '' Icc 0 1 ⊆ K := fun i ↦ hK ▸ subset_union_of_subset_left
    (subset_union_of_subset_right (subset_iUnion (fun i ↦ γ i '' Icc 0 1) i) _) _
  have hLSub : ∀ j, L j ⊆ K := fun j ↦ hK ▸ subset_union_of_subset_right (subset_iUnion L j) _
  -- Step 1 & 2: No Jordan loops (`k = 0`) and `V` is nonempty.
  have hk0 : k = 0 := by
    by_contra hk; exact hno ⟨L ⟨0, Nat.pos_of_ne_zero hk⟩, (hL _).1, hLSub _⟩
  have hVne : V.Nonempty := by
    by_contra hVe; rw [Finset.not_nonempty_iff_eq_empty] at hVe
    have hm0 : m = 0 := by
      by_contra hm; have := (hends ⟨0, Nat.pos_of_ne_zero hm⟩).1; simp [hVe] at this
    obtain ⟨z, hz⟩ := hne; rw [hK] at hz
    rcases hz with (hz | ⟨_, ⟨i, rfl⟩, _⟩) | ⟨_, ⟨j, rfl⟩, _⟩
    · simp [hVe] at hz
    · subst hm0; exact Fin.elim0 i
    · subst hk0; exact Fin.elim0 j
  -- Step 3: No self-loops (`γ i 0 ≠ γ i 1`), so each arc is injective on `[0, 1]`.
  have hnoLoop : ∀ i : Fin m, γ i 0 ≠ γ i 1 := fun i heq ↦ by
    let p : Path (γ i 0) (γ i 0) := (arcToPath (hC1 i).continuousOn).cast rfl heq
    refine hno ⟨range p, TauCeti.isJordanCurve_range_of_eq_or_eq_endpoints p fun s t hst ↦ ?_,
      by simpa [p, range_arcToPath] using hArcSub i⟩
    exact (arc_inj_or_endpoints (hinj i) (hends i) (hdisjV i) s.2 t.2 hst).imp Subtype.ext
      (fun h ↦ h.imp (fun ⟨a, b⟩ ↦ ⟨Subtype.ext a, Subtype.ext b⟩)
        (fun ⟨a, b⟩ ↦ ⟨Subtype.ext a, Subtype.ext b⟩))
  have hInjIcc : ∀ i : Fin m, InjOn (γ i) (Icc 0 1) := fun i s hs t ht hst ↦ by
    rcases arc_inj_or_endpoints (hinj i) (hends i) (hdisjV i) hs ht hst with
      h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact absurd hst (hnoLoop i)
    · exact absurd hst.symm (hnoLoop i)
  -- Step 4: No parallel arcs sharing endpoints.
  have hnoParallel : ∀ i j : Fin m, i ≠ j →
      ¬ ((γ i 0 = γ j 0 ∧ γ i 1 = γ j 1) ∨ (γ i 0 = γ j 1 ∧ γ i 1 = γ j 0)) := by
    intro i j hij hsame
    let p₁ : Path (γ i 0) (γ i 1) := arcToPath (hC1 i).continuousOn
    have hp₁_inj : Function.Injective p₁ := fun s t hst ↦ Subtype.ext (hInjIcc i s.2 t.2 hst)
    have hp₁_rng : range p₁ = γ i '' Icc 0 1 := range_arcToPath (hC1 i).continuousOn
    have hex_p₂ : ∃ p₂ : Path (γ i 0) (γ i 1),
        Function.Injective p₂ ∧ range p₂ = γ j '' Icc 0 1 := by
      rcases hsame with ⟨h00, h11⟩ | ⟨h01, h10⟩
      · exact ⟨(arcToPath (hC1 j).continuousOn).cast h00 h11,
          fun s t hst ↦ Subtype.ext (hInjIcc j s.2 t.2 hst),
          by simpa using range_arcToPath (hC1 j).continuousOn⟩
      · refine ⟨((arcToPath (hC1 j).continuousOn).symm).cast h01 h10, fun s t hst ↦ ?_,
          by simpa [Path.symm_range] using range_arcToPath (hC1 j).continuousOn⟩
        have h := hInjIcc j (unitInterval.symm s).2 (unitInterval.symm t).2 hst
        simp only [unitInterval.coe_symm_eq] at h; exact Subtype.ext (by linarith)
    obtain ⟨p₂, hp₂_inj, hp₂_rng⟩ := hex_p₂
    have hmeet : range p₁ ∩ range p₂ = {γ i 0, γ i 1} := by
      refine Subset.antisymm ?_ (by
        rintro _ (rfl | rfl) <;> [exact ⟨⟨0, by simp [p₁, arcToPath]⟩, ⟨0, p₂.source⟩⟩;
          exact ⟨⟨1, by simp [p₁, arcToPath]⟩, ⟨1, p₂.target⟩⟩])
      rw [hp₁_rng, hp₂_rng]; rintro _ ⟨⟨s, hs, rfl⟩, ⟨t, ht, hst⟩⟩
      rcases eq_or_lt_of_le hs.1 with rfl | hs0; · exact Or.inl rfl
      rcases eq_or_lt_of_le hs.2 with rfl | hs1; · exact Or.inr rfl
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · exact absurd (hst ▸ (hends j).1) (disjoint_left.mp (hdisjV i) ⟨s, ⟨hs0, hs1⟩, rfl⟩)
      rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · exact absurd (hst ▸ (hends j).2) (disjoint_left.mp (hdisjV i) ⟨s, ⟨hs0, hs1⟩, rfl⟩)
      exact absurd ⟨t, ⟨ht0, ht1⟩, hst⟩ (disjoint_left.mp (hdisjArc i j hij) ⟨s, ⟨hs0, hs1⟩, rfl⟩)
    exact hno ⟨range p₁ ∪ range p₂,
      TauCeti.isJordanCurve_range_union_range_of_inter_eq_pair hp₁_inj hp₂_inj hmeet,
      by rw [hp₁_rng, hp₂_rng]; exact union_subset (hArcSub i) (hArcSub j)⟩
  -- Step 5: Simple graph on `V` with minimum degree `≥ 2`, giving a cycle and a Jordan curve.
  let G : SimpleGraph V :=
    { Adj := fun u v ↦ ∃ i : Fin m, (γ i 0 = u ∧ γ i 1 = v) ∨ (γ i 0 = v ∧ γ i 1 = u)
      symm := ⟨fun _ _ ⟨i, h⟩ ↦ ⟨i, h.symm⟩⟩
      loopless := ⟨fun _ ⟨i, h⟩ ↦ h.elim (fun ⟨h0, h1⟩ ↦ hnoLoop i (h0.trans h1.symm))
        (fun ⟨h0, h1⟩ ↦ hnoLoop i (h0.trans h1.symm))⟩ }
  have hdeg : ∀ u : V, 2 ≤ (Finset.univ.filter (G.Adj u)).card := fun u ↦ by
    have h2 := (hV u.1 u.2).resolve_left (hnoLoose u.1 (hVsub u.2))
    let f : Fin m × Bool → V := fun e ↦
      ⟨cond e.2 (γ e.1 0) (γ e.1 1), by cases e.2 <;> [exact (hends e.1).2; exact (hends e.1).1]⟩
    refine h2.trans (Finset.card_le_card_of_injOn f (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ hf ↦ ?_))
    · have heu : cond e.2 (γ e.1 1) (γ e.1 0) = u.1 := (Finset.mem_filter.mp he).2
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.1, ?_⟩)
      cases hb : e.2 <;> simp only [hb, Bool.cond_false, Bool.cond_true] at heu
      · exact Or.inl ⟨heu, by simp [f, hb]⟩
      · exact Or.inr ⟨by simp [f, hb], heu⟩
    · have h1u : cond e₁.2 (γ e₁.1 1) (γ e₁.1 0) = u.1 := (Finset.mem_filter.mp he₁).2
      have h2u : cond e₂.2 (γ e₂.1 1) (γ e₂.1 0) = u.1 := (Finset.mem_filter.mp he₂).2
      have hother := congrArg Subtype.val hf
      by_cases hi : e₁.1 = e₂.1
      · cases hb1 : e₁.2 <;> cases hb2 : e₂.2 <;>
          simp only [hb1, hb2, Bool.cond_false, Bool.cond_true] at h1u h2u
        · exact Prod.ext hi (hb1.trans hb2.symm)
        · exact absurd (hi ▸ h1u |>.trans h2u.symm) (hnoLoop e₂.1)
        · exact absurd (h2u.trans (hi ▸ h1u).symm) (hnoLoop e₂.1)
        · exact Prod.ext hi (hb1.trans hb2.symm)
      · cases hb1 : e₁.2 <;> cases hb2 : e₂.2 <;>
          simp only [hb1, hb2, Bool.cond_false, Bool.cond_true, f] at h1u h2u hother
        · exact absurd (Or.inl ⟨h1u.trans h2u.symm, hother⟩) (hnoParallel _ _ hi)
        · exact absurd (Or.inr ⟨h1u.trans h2u.symm, hother⟩) (hnoParallel _ _ hi)
        · exact absurd (Or.inr ⟨hother, h1u.trans h2u.symm⟩) (hnoParallel _ _ hi)
        · exact absurd (Or.inl ⟨hother, h1u.trans h2u.symm⟩) (hnoParallel _ _ hi)
  have : Nonempty V := ⟨⟨hVne.choose, hVne.choose_spec⟩⟩
  obtain ⟨n, hn3, c, hc_inj, hc_adj⟩ := exists_simple_cycle_of_two_le_deg G hdeg
  exact hno (exists_jordanCurve_of_cycle hn3 hc_inj hVsub hArcSub hC1 hInjIcc
    hdisjV hdisjArc (fun r ↦ (hc_adj r).choose) (fun r ↦ (hc_adj r).choose_spec))

/-! ### Positive and negative witnesses on `ℂ` -/

/-- The left endpoint `0` of the unit segment `[0, 1] ⊂ ℂ` is a $C^1$ loose end. -/
theorem isC1LooseEnd_unitSegment_zero :
    IsC1LooseEnd (Complex.ofReal '' Icc (0 : ℝ) 1) 0 := by
  refine ⟨⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩, 1, one_pos, Complex.ofReal,
    Complex.ofRealCLM.contDiff.contDiffOn, Complex.ofReal_injective.injOn,
    fun t _ ↦ by
      rw [(show HasDerivAt Complex.ofReal 1 t by simpa using (hasDerivAt_id t).ofReal_comp).deriv]
      exact one_ne_zero,
    by simp, by simp [mem_ball], image_mono Ico_subset_Icc_self, fun _ ⟨⟨t, ht, h⟩, hb⟩ ↦ ?_⟩
  subst h; rw [mem_ball, dist_eq_norm, sub_zero, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ht.1] at hb
  exact ⟨t, ⟨ht.1, hb⟩, rfl⟩

/-- The right endpoint `1` of the unit segment `[0, 1] ⊂ ℂ` is a $C^1$ loose end. -/
theorem isC1LooseEnd_unitSegment_one :
    IsC1LooseEnd (Complex.ofReal '' Icc (0 : ℝ) 1) 1 := by
  have h1 := isC1LooseEnd_affine (u := (-1 : ℂ)) (c := 1) (by norm_num)
    isC1LooseEnd_unitSegment_zero
  have hset : (fun z : ℂ ↦ (-1 : ℂ) * z + 1) '' (Complex.ofReal '' Icc (0 : ℝ) 1) =
      Complex.ofReal '' Icc (0 : ℝ) 1 := by
    ext z; simp only [mem_image, mem_Icc]
    exact ⟨fun ⟨_, ⟨t, ht, rfl⟩, h⟩ ↦
        ⟨1 - t, ⟨by linarith, by linarith⟩, by rw [← h]; push_cast; ring⟩,
      fun ⟨t, ht, h⟩ ↦
        ⟨((1 - t : ℝ) : ℂ), ⟨1 - t, ⟨by linarith, by linarith⟩, rfl⟩, by rw [← h]; push_cast; ring⟩⟩
  rw [hset] at h1; simpa using h1

/-- The unit segment `[0, 1] ⊂ ℂ` is a finite $C^1$ curve network. -/
theorem isMSC1Network_unitSegment :
    IsMSC1Network (Complex.ofReal '' Icc (0 : ℝ) 1) := by
  refine ⟨{(0 : ℂ), 1}, 1, fun _ ↦ Complex.ofReal, 0, Fin.elim0, ?_,
    fun _ ↦ Complex.ofRealCLM.contDiff.contDiffOn,
    fun _ t _ ↦ by
      rw [(show HasDerivAt Complex.ofReal 1 t by simpa using (hasDerivAt_id t).ofReal_comp).deriv]
      exact one_ne_zero,
    fun _ ↦ Complex.ofReal_injective.injOn, fun _ ↦ by simp, ?_,
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij, fun j ↦ Fin.elim0 j, ?_⟩
  · ext z; simp only [Finset.coe_insert, Finset.coe_singleton, iUnion_of_empty, union_empty,
      mem_union, mem_insert_iff, mem_singleton_iff, mem_iUnion, mem_image, mem_Icc]
    exact ⟨fun ⟨t, ht, h⟩ ↦ Or.inr ⟨0, t, ht, h⟩,
      fun h ↦ h.elim (fun h01 ↦ h01.elim (fun h0 ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [h0]⟩)
        (fun h1 ↦ ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [h1]⟩)) (fun ⟨_, t, ht, h⟩ ↦ ⟨t, ht, h⟩)⟩
  · intro _; refine disjoint_left.mpr ?_; rintro _ ⟨t, ht, rfl⟩ hv
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hv
    exact hv.elim (fun h0 ↦ ht.1.ne' (Complex.ofReal_eq_zero.mp h0))
      (fun h1 ↦ ht.2.ne (Complex.ofReal_injective (by simpa using h1)))
  · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    exact hv.elim (fun h ↦ Or.inl (h ▸ isC1LooseEnd_unitSegment_zero))
      (fun h ↦ Or.inl (h ▸ isC1LooseEnd_unitSegment_one))

/-- The unit segment `[0, 1] ⊂ ℂ` contains no Jordan curve. -/
theorem not_exists_isJordanCurve_subset_unitSegment :
    ¬ ∃ Γ : Set ℂ, TauCeti.IsJordanCurve Γ ∧ Γ ⊆ Complex.ofReal '' Icc (0 : ℝ) 1 := by
  rintro ⟨Γ, hΓ, hsub⟩
  obtain ⟨e⟩ := TauCeti.isJordanCurve_iff.mp hΓ
  let f : Circle → ℝ := fun u ↦ (TauCeti.jordanParam e u).re
  have hf_cont : Continuous f := Complex.continuous_re.comp (TauCeti.continuous_jordanParam e)
  have hf_inj : Function.Injective f := fun u v huv ↦ TauCeti.jordanParam_injective e <| by
    obtain ⟨s, -, hs⟩ := hsub (e.symm u).2; obtain ⟨t, -, ht⟩ := hsub (e.symm v).2
    have hsu : TauCeti.jordanParam e u = (s : ℂ) := by simpa using hs.symm
    have htv : TauCeti.jordanParam e v = (t : ℂ) := by simpa using ht.symm
    rw [hsu, htv, show s = t by
      rw [← Complex.ofReal_re s, ← Complex.ofReal_re t, ← hsu, ← htv]; exact huv]
  have hpi : Circle.exp Real.pi = (-1 : Circle) := Subtype.ext (by simp [Complex.exp_pi_mul_I])
  have h1_ne : f (Circle.exp 0) ≠ f (Circle.exp Real.pi) := fun h ↦
    Circle.neg_ne_self (1 : Circle) (by rw [← hpi, ← Circle.exp_zero]; exact (hf_inj h).symm)
  suffices h : ∀ F : Circle → ℝ, Continuous F → Function.Injective F →
      F (Circle.exp 0) < F (Circle.exp Real.pi) → False by
    rcases lt_or_gt_of_ne h1_ne with hlt | hgt
    · exact h f hf_cont hf_inj hlt
    · exact h (fun u ↦ -f u) hf_cont.neg (neg_injective.comp hf_inj) (neg_lt_neg hgt)
  intro F hFc hFi hlt
  set mid : ℝ := (F (Circle.exp 0) + F (Circle.exp Real.pi)) / 2 with hmid
  have hIVT : ∀ g : ℝ → ℝ, Continuous g → g 0 = F (Circle.exp 0) →
      g Real.pi = F (Circle.exp Real.pi) → ∃ θ ∈ Ioo 0 Real.pi, g θ = mid := fun g hg h0 hp ↦ by
    obtain ⟨θ, hθ, h⟩ := intermediate_value_Icc Real.pi_pos.le hg.continuousOn
      (show mid ∈ Icc (g 0) (g Real.pi) by rw [h0, hp]; exact ⟨by linarith, by linarith⟩)
    exact ⟨θ, ⟨lt_of_le_of_ne hθ.1 fun e ↦ by subst e; linarith,
      lt_of_le_of_ne hθ.2 fun e ↦ by subst e; linarith⟩, h⟩
  obtain ⟨θ₁, hθ₁, h1⟩ := hIVT (fun θ ↦ F (Circle.exp θ)) (hFc.comp Circle.exp.continuous) rfl rfl
  obtain ⟨θ₂, hθ₂, h2⟩ := hIVT (fun θ ↦ F (Circle.exp (-θ)))
    (hFc.comp (Circle.exp.continuous.comp continuous_neg)) (by simp)
    (by congr 1; exact Subtype.ext (by simp [Complex.exp_pi_mul_I]))
  have him : Real.sin θ₁ = Real.sin (-θ₂) := by
    have := congrArg (fun u : Circle ↦ (u : ℂ).im) (hFi (h1.trans h2.symm))
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at this; exact this
  rw [Real.sin_neg] at him
  linarith [Real.sin_pos_of_pos_of_lt_pi hθ₁.1 hθ₁.2, Real.sin_pos_of_pos_of_lt_pi hθ₂.1 hθ₂.2]

private lemma isC1RegularArcPoint_unitSphere_one :
    IsC1RegularArcPoint (sphere (0 : ℂ) 1) 1 := by
  have hexit : ∀ s : ℝ, |s| = 2 → Complex.exp ((s : ℂ) * Complex.I) ∉ ball (1 : ℂ) 1 := by
    intro s hs hmem; rw [mem_ball, dist_eq_norm] at hmem
    have hcos : Real.cos s ≤ 0 := by
      rw [← Real.cos_abs, hs]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [Real.pi_lt_four])
        (by linarith [Real.pi_gt_three])
    have habs := Complex.abs_re_le_norm (Complex.exp ((s : ℂ) * Complex.I) - 1)
    rw [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
      abs_of_nonpos (by linarith)] at habs; linarith
  refine ⟨by simp, 1, one_pos, fun t : ℝ ↦ Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I),
    (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul contDiff_id)).mul contDiff_const)).contDiffOn,
    ?_, ?_, by simp, hexit (2 * (-1)) (by norm_num), hexit (2 * 1) (by norm_num),
    by rintro _ ⟨t, -, rfl⟩
       simpa [mem_sphere_iff_norm] using Complex.norm_exp_ofReal_mul_I (2 * t), ?_⟩
  · intro s hs t ht hst
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hst
    have hre : 2 * s = 2 * t + (k : ℝ) * (2 * Real.pi) := by
      simpa [mul_assoc, Complex.I_mul_I] using congrArg (fun z : ℂ ↦ (z * (-Complex.I)).re) hk
    have hk0 : k = 0 := Int.abs_lt_one_iff.mp <| by
      have hlt : |(k : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
        rw [show (k : ℝ) * (2 * Real.pi) = 2 * s - 2 * t by linarith, abs_lt]
        exact ⟨by linarith [hs.1, ht.2, Real.pi_gt_three],
          by linarith [hs.2, ht.1, Real.pi_gt_three]⟩
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hlt
      exact_mod_cast (by nlinarith [Real.pi_gt_three] : |(k : ℝ)| < 1)
    subst hk0; simp only [Int.cast_zero, zero_mul, add_zero] at hre; linarith
  · intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ ((2 * s : ℝ) : ℂ) * Complex.I) ((2 : ℂ) * Complex.I) t := by
      simpa using (((hasDerivAt_id t).const_mul (2 : ℝ)).ofReal_comp).mul_const Complex.I
    rw [(show HasDerivAt (fun s : ℝ ↦ Complex.exp (((2 * s : ℝ) : ℂ) * Complex.I))
        (Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I) * ((2 : ℂ) * Complex.I)) t by
      simpa [Function.comp_def, mul_comm] using! (Complex.hasDerivAt_exp _).scomp t h1).deriv]
    exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  · rintro z ⟨hz, hball⟩
    have hznorm : ‖z‖ = 1 := by simpa [mem_sphere_iff_norm] using hz
    let θ : ℝ := Complex.arg z
    have hcos_pos : 0 < Real.cos θ := by
      have hre : Real.cos θ = z.re := by
        rw [Complex.cos_arg (norm_ne_zero_iff.mp (by rw [hznorm]; exact one_ne_zero)),
          hznorm, div_one]
      rw [mem_ball, dist_eq_norm] at hball
      have habs := Complex.abs_re_le_norm (z - 1)
      rw [Complex.sub_re, Complex.one_re, ← hre] at habs; linarith [neg_le_abs (Real.cos θ - 1)]
    have hθ_lt2 : |θ| < 2 := lt_trans (by
      by_contra hle; push Not at hle
      have := Real.cos_nonpos_of_pi_div_two_le_of_le hle
        (by linarith [Complex.abs_arg_le_pi z, Real.pi_pos])
      rw [Real.cos_abs] at this; linarith) (by linarith [Real.pi_lt_four])
    refine ⟨θ / 2, ⟨by linarith [(abs_lt.mp hθ_lt2).1], by linarith [(abs_lt.mp hθ_lt2).2]⟩, ?_⟩
    dsimp only; rw [show (2 * (θ / 2) : ℝ) = θ by ring]
    simpa [hznorm] using Complex.norm_mul_exp_arg_mul_I z

/-- Every point of the unit circle `Metric.sphere (0 : ℂ) 1` is a $C^1$ regular arc point. -/
theorem isC1RegularArcPoint_unitSphere {x : ℂ} (hx : x ∈ sphere (0 : ℂ) 1) :
    IsC1RegularArcPoint (sphere (0 : ℂ) 1) x := by
  have hxnorm : ‖x‖ = 1 := by simpa [mem_sphere_iff_norm] using hx
  have hxne : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hxnorm]; exact one_ne_zero)
  have himg : (x * ·) '' sphere (0 : ℂ) 1 = sphere (0 : ℂ) 1 := by
    ext z; simp only [mem_image, mem_sphere_iff_norm, sub_zero]
    exact ⟨by rintro ⟨w, hw, rfl⟩; rw [norm_mul, hxnorm, hw, one_mul],
      fun hz ↦ ⟨z / x, by rw [norm_div, hz, hxnorm, div_one], mul_div_cancel₀ z hxne⟩⟩
  simpa [himg] using (isC1RegularArcPoint_mul_left_iff hxne).mpr isC1RegularArcPoint_unitSphere_one

/-- The unit circle `Metric.sphere (0 : ℂ) 1` is a finite $C^1$ curve network. -/
theorem isMSC1Network_unitSphere : IsMSC1Network (sphere (0 : ℂ) 1) :=
  ⟨∅, 0, Fin.elim0, 1, fun _ ↦ sphere (0 : ℂ) 1, by ext z; simp,
    fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
    fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
    fun _ ↦ ⟨TauCeti.isJordanCurve_sphere 0 one_pos, fun _ hx ↦ isC1RegularArcPoint_unitSphere hx⟩,
    fun _ hv ↦ by simp at hv⟩

/-- The unit circle `Metric.sphere (0 : ℂ) 1` has no $C^1$ loose ends. -/
theorem not_isC1LooseEnd_unitSphere (x : ℂ) : ¬ IsC1LooseEnd (sphere (0 : ℂ) 1) x := fun h ↦
  (isC1RegularArcPoint_unitSphere h.mem).not_isC1LooseEnd h

/-- A singleton `{x} ⊂ ℂ` is not a finite $C^1$ curve network. -/
theorem not_isMSC1Network_singleton (x : ℂ) : ¬ IsMSC1Network ({x} : Set ℂ) := fun hnet ↦ by
  obtain ⟨_, -, _, _, _, β, _, hβinj, _, _, _, hβsub, _⟩ :=
    hnet.exists_isC1LooseEnd_of_no_jordanCurve (singleton_nonempty x)
      fun ⟨_, hJC, hsub⟩ ↦ hJC.not_subsingleton (subsingleton_singleton.anti hsub)
  exact absurd (hβinj ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩
    ((hβsub ⟨0, ⟨le_rfl, zero_lt_one⟩, rfl⟩).trans
      (hβsub ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩).symm)) (by norm_num)

end MeasureTheory
