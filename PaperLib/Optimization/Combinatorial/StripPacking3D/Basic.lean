/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Prod
public import Mathlib.Order.Interval.Set.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Fintype.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Three-Dimensional Axis-Parallel Cuboid Strip Packing

This module develops the foundational geometric, measure-theoretic, compactness, and algorithmic
infrastructure for fixed-orientation axis-parallel three-dimensional cuboid strip packing under
standard Lean axioms:

1. **Axis-parallel cuboid packings and invariances**: `IsCuboidPacking`, `AdmitsCuboidPacking`,
   `closedCuboid`, `openCuboid`, equivalence with closed-cuboid containment and open-interior
   disjointness in `ℝ × ℝ × ℝ`, and monotonicity, anisotropic scaling, index transport, and
   vertical layer stacking.
2. **Volume lower bound, vertical stacking, and compactness attainment**: Lebesgue product-measure
   volume lower bound, constructive vertical-stacking packing on finite index types, and exact
   compactness attainment and bounds for `optStripPackingHeight` (`OPT_3DSP`).
3. **Rational strip instances, binary encodings, and polynomial-time vertical stacking**: canonical
   prefix-free binary encodings (`encodeCuboid`, `encodeStripInstance`, `encodePlacement3D`,
   `encodeStripPacking`) via `Turing.MultiTapeTM.{encRat, encPair, encList}`, valid rational strip
   instances and realized heights, and the deterministic polynomial-time vertical-stacking
   algorithm `stackAlgo`.

## Main definitions

- `PaperLib.Optimization.StripPacking3D.activeSet`,
  `PaperLib.Optimization.StripPacking3D.activeFinset`: active positive-dimension cuboid indices.
- `PaperLib.Optimization.StripPacking3D.IsCuboidPacking`,
  `PaperLib.Optimization.StripPacking3D.AdmitsCuboidPacking`: fixed-orientation axis-parallel
  cuboid packing feasibility inside `[0, W] × [0, D] × [0, H]`.
- `PaperLib.Optimization.StripPacking3D.closedCuboid`,
  `PaperLib.Optimization.StripPacking3D.openCuboid`: closed and open cuboids in `ℝ × ℝ × ℝ`.
- `PaperLib.Optimization.StripPacking3D.optStripPackingHeightBase`,
  `PaperLib.Optimization.StripPacking3D.optStripPackingHeight`: optimal strip packing height
  `OPT_3DSP`.
- `PaperLib.Optimization.StripPacking3D.encodeCuboid`,
  `PaperLib.Optimization.StripPacking3D.encodeStripInstance`,
  `PaperLib.Optimization.StripPacking3D.encodePlacement3D`,
  `PaperLib.Optimization.StripPacking3D.encodeStripPacking`: injective binary encodings of
  rational cuboid instances and placement lists.
- `PaperLib.Optimization.StripPacking3D.IsStripInstance`,
  `PaperLib.Optimization.StripPacking3D.realizedStripHeight`,
  `PaperLib.Optimization.StripPacking3D.IsStripPacking`,
  `PaperLib.Optimization.StripPacking3D.optStripPackingHeightList`: rational strip instance
  predicates and realized heights.
- `PaperLib.Optimization.StripPacking3D.stackAlgo`: deterministic linear-scan vertical-stacking
  algorithm on rational strip instances.

## Main results

- `PaperLib.Optimization.StripPacking3D.isCuboidPacking_iff_open_disjoint`: characterization of
  axis-parallel cuboid packings via closed containment and open-interior disjointness.
- `PaperLib.Optimization.StripPacking3D.sum_volume_le_of_isCuboidPacking`: three-dimensional
  Lebesgue volume lower bound.
- `PaperLib.Optimization.StripPacking3D.isCuboidPacking_verticalStack`: constructive vertical
  stacking packing on any finite index type.
- `PaperLib.Optimization.StripPacking3D.admitsCuboidPacking_optStripPackingHeight`: exact
  compactness attainment of `optStripPackingHeight` alongside volume, single-item, singleton, and
  bijection-invariance results.
- `PaperLib.Optimization.StripPacking3D.stackAlgo_computableInPolyTime`,
  `PaperLib.Optimization.StripPacking3D.stackAlgo_valid`: deterministic polynomial-time
  computability and height guarantees for `stackAlgo`.

## References

* B. Korte and J. Vygen, *Combinatorial Optimization: Theory and Algorithms*, Algorithms and
  Combinatorics, Vol. 21, Springer, Berlin, 2012, `doi:10.1007/3-540-29297-7`.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics, Springer, New York,
  2002, `doi:10.1007/978-1-4613-0039-7`.
* P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge University Press, 1995,
  `doi:10.1017/cbo9780511623813`.
-/

public section

namespace PaperLib.Optimization.StripPacking3D

/-! ### 1. Cuboid Packings, Interior Disjointness, and Geometric Invariances -/

/-- Active index set of dimension families `(w, d, h)`: indices with strictly positive width,
depth, and height. -/
@[expose] def activeSet {I : Type*} (w d h : I → ℝ) : Set I :=
  {i : I | 0 < w i ∧ 0 < d i ∧ 0 < h i}

/-- Membership characterization for `activeSet`. -/
@[simp] lemma mem_activeSet {I : Type*} {w d h : I → ℝ} {i : I} :
    i ∈ activeSet w d h ↔ 0 < w i ∧ 0 < d i ∧ 0 < h i := Iff.rfl

/-- Active index finset for a `[Fintype I]` index type. -/
@[expose] noncomputable def activeFinset {I : Type*} [Fintype I] (w d h : I → ℝ) : Finset I := by
  classical
  exact Finset.univ.filter fun i => 0 < w i ∧ 0 < d i ∧ 0 < h i

/-- Membership characterization for `activeFinset`. -/
@[simp] lemma mem_activeFinset {I : Type*} [Fintype I] {w d h : I → ℝ} {i : I} :
    i ∈ activeFinset w d h ↔ i ∈ activeSet w d h := by
  classical
  simp [activeFinset, activeSet]

/-- Fixed-orientation axis-parallel cuboid packing of `(w, d, h)` inside
`[0, W] × [0, D] × [0, H]`. -/
@[expose] def IsCuboidPacking {I : Type*} (w d h : I → ℝ) (W D H : ℝ)
    (x y z : I → ℝ) : Prop :=
  0 ≤ W ∧ 0 ≤ D ∧ 0 ≤ H ∧
  (∀ i ∈ activeSet w d h,
    0 ≤ x i ∧ x i + w i ≤ W ∧
    0 ≤ y i ∧ y i + d i ≤ D ∧
    0 ≤ z i ∧ z i + h i ≤ H) ∧
  (∀ i ∈ activeSet w d h, ∀ j ∈ activeSet w d h, i ≠ j →
    x i + w i ≤ x j ∨ x j + w j ≤ x i ∨
    y i + d i ≤ y j ∨ y j + d j ≤ y i ∨
    z i + h i ≤ z j ∨ z j + h j ≤ z i)

/-- Existence of an axis-parallel cuboid packing of `(w, d, h)` inside
`[0, W] × [0, D] × [0, H]`. -/
@[expose] def AdmitsCuboidPacking {I : Type*} (w d h : I → ℝ) (W D H : ℝ) : Prop :=
  ∃ x y z : I → ℝ, IsCuboidPacking w d h W D H x y z

/-- Closed cuboid `[x_i, x_i + w_i] × [y_i, y_i + d_i] × [z_i, z_i + h_i]` in `ℝ × ℝ × ℝ`. -/
@[expose] def closedCuboid {I : Type*} (w d h x y z : I → ℝ) (i : I) : Set (ℝ × ℝ × ℝ) :=
  Set.Icc (x i) (x i + w i) ×ˢ Set.Icc (y i) (y i + d i) ×ˢ Set.Icc (z i) (z i + h i)

/-- Open cuboid `(x_i, x_i + w_i) × (y_i, y_i + d_i) × (z_i, z_i + h_i)` in `ℝ × ℝ × ℝ`. -/
@[expose] def openCuboid {I : Type*} (w d h x y z : I → ℝ) (i : I) : Set (ℝ × ℝ × ℝ) :=
  Set.Ioo (x i) (x i + w i) ×ˢ Set.Ioo (y i) (y i + d i) ×ˢ Set.Ioo (z i) (z i + h i)

/-- Every packing in `[0, W] × [0, D] × [0, H]` enforces `0 ≤ W, D, H` and single-cuboid bounds
`w i ≤ W`, `d i ≤ D`, `h i ≤ H` for every active index `i`. -/
theorem single_cuboid_bounds_of_isCuboidPacking {I : Type*} {w d h : I → ℝ} {W D H : ℝ}
    {x y z : I → ℝ} (hp : IsCuboidPacking w d h W D H x y z) :
    0 ≤ W ∧ 0 ≤ D ∧ 0 ≤ H ∧
      ∀ i ∈ activeSet w d h, w i ≤ W ∧ d i ≤ D ∧ h i ≤ H := by
  refine ⟨hp.1, hp.2.1, hp.2.2.1, fun i hi => ?_⟩
  obtain ⟨hx0, hxW, hy0, hyD, hz0, hzH⟩ := hp.2.2.2.1 i hi
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma Ioo_disjoint_iff_le {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    Disjoint (Set.Ioo a₁ b₁) (Set.Ioo a₂ b₂) ↔ b₁ ≤ a₂ ∨ b₂ ≤ a₁ := by
  constructor
  · intro hdisj
    by_contra hnot
    push Not at hnot
    have hlt : max a₁ a₂ < min b₁ b₂ := lt_min (max_lt h₁ hnot.1) (max_lt hnot.2 h₂)
    set p := (max a₁ a₂ + min b₁ b₂) / 2 with hp
    have hlo : max a₁ a₂ < p := by linarith [hp, hlt]
    have hhi : p < min b₁ b₂ := by linarith [hp, hlt]
    have hp1 : p ∈ Set.Ioo a₁ b₁ :=
      ⟨(le_max_left a₁ a₂).trans_lt hlo, hhi.trans_le (min_le_left _ _)⟩
    have hp2 : p ∈ Set.Ioo a₂ b₂ :=
      ⟨(le_max_right a₁ a₂).trans_lt hlo, hhi.trans_le (min_le_right _ _)⟩
    exact Set.disjoint_left.mp hdisj hp1 hp2
  · intro hle
    rw [Set.disjoint_left]
    intro p hp1 hp2
    rcases hle with h | h <;> linarith [hp1.1, hp1.2, hp2.1, hp2.2]

private lemma prod_openCuboid_disjoint_iff {x₁ y₁ z₁ w₁ d₁ h₁ x₂ y₂ z₂ w₂ d₂ h₂ : ℝ}
    (hw₁ : 0 < w₁) (hd₁ : 0 < d₁) (hh₁ : 0 < h₁)
    (hw₂ : 0 < w₂) (hd₂ : 0 < d₂) (hh₂ : 0 < h₂) :
    Disjoint (Set.Ioo x₁ (x₁ + w₁) ×ˢ Set.Ioo y₁ (y₁ + d₁) ×ˢ Set.Ioo z₁ (z₁ + h₁))
        (Set.Ioo x₂ (x₂ + w₂) ×ˢ Set.Ioo y₂ (y₂ + d₂) ×ˢ Set.Ioo z₂ (z₂ + h₂)) ↔
      x₁ + w₁ ≤ x₂ ∨ x₂ + w₂ ≤ x₁ ∨
      y₁ + d₁ ≤ y₂ ∨ y₂ + d₂ ≤ y₁ ∨
      z₁ + h₁ ≤ z₂ ∨ z₂ + h₂ ≤ z₁ := by
  rw [Set.disjoint_prod, Set.disjoint_prod,
    Ioo_disjoint_iff_le (by linarith) (by linarith),
    Ioo_disjoint_iff_le (by linarith) (by linarith),
    Ioo_disjoint_iff_le (by linarith) (by linarith)]
  tauto

/-- Characterization of axis-parallel cuboid packings via closed-cuboid containment in
`[0, W] × [0, D] × [0, H]` and pairwise open-interior disjointness. -/
theorem isCuboidPacking_iff_open_disjoint {I : Type*} {w d h : I → ℝ} {W D H : ℝ}
    (hW : 0 ≤ W) (hD : 0 ≤ D) (hH : 0 ≤ H) (x y z : I → ℝ) :
    IsCuboidPacking w d h W D H x y z ↔
      (∀ i ∈ activeSet w d h,
        closedCuboid w d h x y z i ⊆ Set.Icc 0 W ×ˢ Set.Icc 0 D ×ˢ Set.Icc 0 H) ∧
      (∀ i ∈ activeSet w d h, ∀ j ∈ activeSet w d h, i ≠ j →
        Disjoint (openCuboid w d h x y z i) (openCuboid w d h x y z j)) := by
  constructor
  · intro hp
    refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_⟩
    · obtain ⟨hx0, hxW, hy0, hyD, hz0, hzH⟩ := hp.2.2.2.1 i hi
      exact Set.prod_mono (Set.Icc_subset_Icc hx0 hxW)
        (Set.prod_mono (Set.Icc_subset_Icc hy0 hyD) (Set.Icc_subset_Icc hz0 hzH))
    · have ⟨hwi, hdi, hhi⟩ := hi
      have ⟨hwj, hdj, hhj⟩ := hj
      exact (prod_openCuboid_disjoint_iff hwi hdi hhi hwj hdj hhj).2 (hp.2.2.2.2 i hi j hj hij)
  · rintro ⟨hsub, hdisj⟩
    refine ⟨hW, hD, hH, fun i hi => ?_, fun i hi j hj hij => ?_⟩
    · have ⟨hwi, hdi, hhi⟩ := hi
      have hsub_i := hsub i hi
      have hleft : (x i, y i, z i) ∈ Set.Icc 0 W ×ˢ Set.Icc 0 D ×ˢ Set.Icc 0 H :=
        hsub_i ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩
      have hright : (x i + w i, y i + d i, z i + h i) ∈
          Set.Icc 0 W ×ˢ Set.Icc 0 D ×ˢ Set.Icc 0 H :=
        hsub_i ⟨⟨by linarith, le_rfl⟩, ⟨by linarith, le_rfl⟩, ⟨by linarith, le_rfl⟩⟩
      exact ⟨hleft.1.1, hright.1.2, hleft.2.1.1, hright.2.1.2, hleft.2.2.1, hright.2.2.2⟩
    · have ⟨hwi, hdi, hhi⟩ := hi
      have ⟨hwj, hdj, hhj⟩ := hj
      exact (prod_openCuboid_disjoint_iff hwi hdi hhi hwj hdj hhj).1 (hdisj i hi j hj hij)

/-- Container monotonicity: enlarging `W`, `D`, `H` preserves any packing. -/
theorem IsCuboidPacking.mono {I : Type*} {w d h : I → ℝ} {W D H W' D' H' : ℝ}
    {x y z : I → ℝ} (hp : IsCuboidPacking w d h W D H x y z)
    (hW : W ≤ W') (hD : D ≤ D') (hH : H ≤ H') :
    IsCuboidPacking w d h W' D' H' x y z := by
  refine ⟨hp.1.trans hW, hp.2.1.trans hD, hp.2.2.1.trans hH, fun i hi => ?_, hp.2.2.2.2⟩
  obtain ⟨hx0, hxW, hy0, hyD, hz0, hzH⟩ := hp.2.2.2.1 i hi
  exact ⟨hx0, hxW.trans hW, hy0, hyD.trans hD, hz0, hzH.trans hH⟩

/-- Container monotonicity for `AdmitsCuboidPacking`. -/
theorem AdmitsCuboidPacking.mono {I : Type*} {w d h : I → ℝ} {W D H W' D' H' : ℝ}
    (ha : AdmitsCuboidPacking w d h W D H) (hW : W ≤ W') (hD : D ≤ D') (hH : H ≤ H') :
    AdmitsCuboidPacking w d h W' D' H' :=
  let ⟨x, y, z, hp⟩ := ha
  ⟨x, y, z, hp.mono hW hD hH⟩

/-- Anisotropic scaling equivalence for axis-parallel cuboid packings. -/
theorem isCuboidPacking_scale_iff {I : Type*} {w d h : I → ℝ} {W D H α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (x y z : I → ℝ) :
    IsCuboidPacking w d h W D H x y z ↔
      IsCuboidPacking (fun i => α * w i) (fun i => β * d i) (fun i => γ * h i)
        (α * W) (β * D) (γ * H) (fun i => α * x i) (fun i => β * y i) (fun i => γ * z i) := by
  have hact : activeSet (fun i => α * w i) (fun i => β * d i) (fun i => γ * h i) =
      activeSet w d h := by
    ext i
    simp [activeSet, mul_pos_iff_of_pos_left hα, mul_pos_iff_of_pos_left hβ,
      mul_pos_iff_of_pos_left hγ]
  have mul_le_cancel_x : ∀ a b : ℝ, α * a ≤ α * b ↔ a ≤ b := fun _ _ => mul_le_mul_iff_right₀ hα
  have mul_le_cancel_y : ∀ a b : ℝ, β * a ≤ β * b ↔ a ≤ b := fun _ _ => mul_le_mul_iff_right₀ hβ
  have mul_le_cancel_z : ∀ a b : ℝ, γ * a ≤ γ * b ↔ a ≤ b := fun _ _ => mul_le_mul_iff_right₀ hγ
  simp only [IsCuboidPacking, hact]
  constructor
  · rintro ⟨hW, hD, hH, hbox, hsep⟩
    refine ⟨mul_nonneg hα.le hW, mul_nonneg hβ.le hD, mul_nonneg hγ.le hH, fun i hi => ?_,
      fun i hi j hj hij => ?_⟩
    · obtain ⟨hx0, hxW, hy0, hyD, hz0, hzH⟩ := hbox i hi
      exact ⟨mul_nonneg hα.le hx0, by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hxW hα.le,
        mul_nonneg hβ.le hy0, by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hyD hβ.le,
        mul_nonneg hγ.le hz0, by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hzH hγ.le⟩
    · rcases hsep i hi j hj hij with h | h | h | h | h | h
      · exact Or.inl (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left h hα.le)
      · exact Or.inr (Or.inl (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left h hα.le))
      · exact Or.inr (Or.inr (Or.inl (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left h hβ.le)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left h hβ.le))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left h hγ.le)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left h hγ.le)))))
  · rintro ⟨hW, hD, hH, hbox, hsep⟩
    refine ⟨(mul_nonneg_iff_of_pos_left hα).mp hW, (mul_nonneg_iff_of_pos_left hβ).mp hD,
      (mul_nonneg_iff_of_pos_left hγ).mp hH, fun i hi => ?_, fun i hi j hj hij => ?_⟩
    · obtain ⟨hx0, hxW, hy0, hyD, hz0, hzH⟩ := hbox i hi
      rw [← mul_add] at hxW hyD hzH
      exact ⟨(mul_nonneg_iff_of_pos_left hα).mp hx0, (mul_le_cancel_x _ _).mp hxW,
        (mul_nonneg_iff_of_pos_left hβ).mp hy0, (mul_le_cancel_y _ _).mp hyD,
        (mul_nonneg_iff_of_pos_left hγ).mp hz0, (mul_le_cancel_z _ _).mp hzH⟩
    · rcases hsep i hi j hj hij with h | h | h | h | h | h
      · rw [← mul_add] at h; exact Or.inl ((mul_le_cancel_x _ _).mp h)
      · rw [← mul_add] at h; exact Or.inr (Or.inl ((mul_le_cancel_x _ _).mp h))
      · rw [← mul_add] at h; exact Or.inr (Or.inr (Or.inl ((mul_le_cancel_y _ _).mp h)))
      · rw [← mul_add] at h; exact Or.inr (Or.inr (Or.inr (Or.inl ((mul_le_cancel_y _ _).mp h))))
      · rw [← mul_add] at h
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((mul_le_cancel_z _ _).mp h)))))
      · rw [← mul_add] at h
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((mul_le_cancel_z _ _).mp h)))))

/-- Anisotropic scaling equivalence for `AdmitsCuboidPacking`. -/
theorem admitsCuboidPacking_scale_iff {I : Type*} {w d h : I → ℝ} {W D H α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    AdmitsCuboidPacking w d h W D H ↔
      AdmitsCuboidPacking (fun i => α * w i) (fun i => β * d i) (fun i => γ * h i)
        (α * W) (β * D) (γ * H) := by
  constructor
  · rintro ⟨x, y, z, hp⟩
    exact ⟨fun i => α * x i, fun i => β * y i, fun i => γ * z i,
      (isCuboidPacking_scale_iff hα hβ hγ x y z).1 hp⟩
  · rintro ⟨x, y, z, hp⟩
    refine ⟨fun i => α⁻¹ * x i, fun i => β⁻¹ * y i, fun i => γ⁻¹ * z i, ?_⟩
    have hp' := (isCuboidPacking_scale_iff (inv_pos.mpr hα) (inv_pos.mpr hβ) (inv_pos.mpr hγ)
      x y z).1 hp
    have hw : (fun i => α⁻¹ * (α * w i)) = w :=
      funext fun i => by rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
    have hd : (fun i => β⁻¹ * (β * d i)) = d :=
      funext fun i => by rw [← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul]
    have hh : (fun i => γ⁻¹ * (γ * h i)) = h :=
      funext fun i => by rw [← mul_assoc, inv_mul_cancel₀ hγ.ne', one_mul]
    rwa [hw, hd, hh, inv_mul_cancel_left₀ hα.ne', inv_mul_cancel_left₀ hβ.ne',
      inv_mul_cancel_left₀ hγ.ne'] at hp'

/-- Index transport along an injective map preserves cuboid packings. -/
theorem IsCuboidPacking.comp_injective {I J : Type*} {w d h : I → ℝ} {W D H : ℝ}
    {x y z : I → ℝ} (hp : IsCuboidPacking w d h W D H x y z)
    {f : J → I} (hf : Function.Injective f) :
    IsCuboidPacking (w ∘ f) (d ∘ f) (h ∘ f) W D H (x ∘ f) (y ∘ f) (z ∘ f) := by
  refine ⟨hp.1, hp.2.1, hp.2.2.1, fun j hj => hp.2.2.2.1 (f j) hj,
    fun j₁ hj₁ j₂ hj₂ hne => hp.2.2.2.2 (f j₁) hj₁ (f j₂) hj₂ (fun h => hne (hf h))⟩

/-- Index transport along a bijection preserves `AdmitsCuboidPacking`. -/
theorem admitsCuboidPacking_equiv_iff {I J : Type*} {w d h : I → ℝ} {W D H : ℝ}
    (e : J ≃ I) :
    AdmitsCuboidPacking w d h W D H ↔ AdmitsCuboidPacking (w ∘ e) (d ∘ e) (h ∘ e) W D H := by
  constructor
  · rintro ⟨x, y, z, hp⟩
    exact ⟨x ∘ e, y ∘ e, z ∘ e, hp.comp_injective e.injective⟩
  · rintro ⟨x, y, z, hp⟩
    refine ⟨x ∘ e.symm, y ∘ e.symm, z ∘ e.symm, ?_⟩
    have hp' := hp.comp_injective e.symm.injective
    simpa [Function.comp_assoc] using hp'

/-- Vertical layer stacking of two packings on `I₁` and `I₂` into
`[0, W] × [0, D] × [0, H₁ + H₂]`. -/
theorem IsCuboidPacking.sum_stack {I₁ I₂ : Type*}
    {w₁ d₁ h₁ : I₁ → ℝ} {w₂ d₂ h₂ : I₂ → ℝ} {W D H₁ H₂ : ℝ}
    {x₁ y₁ z₁ : I₁ → ℝ} {x₂ y₂ z₂ : I₂ → ℝ}
    (hp₁ : IsCuboidPacking w₁ d₁ h₁ W D H₁ x₁ y₁ z₁)
    (hp₂ : IsCuboidPacking w₂ d₂ h₂ W D H₂ x₂ y₂ z₂) :
    IsCuboidPacking (Sum.elim w₁ w₂) (Sum.elim d₁ d₂) (Sum.elim h₁ h₂) W D (H₁ + H₂)
      (Sum.elim x₁ x₂) (Sum.elim y₁ y₂) (Sum.elim z₁ fun j => z₂ j + H₁) := by
  refine ⟨hp₁.1, hp₁.2.1, add_nonneg hp₁.2.2.1 hp₂.2.2.1, ?_, ?_⟩
  · intro i hi
    rcases i with i₁ | i₂
    · obtain ⟨hx0, hxW, hy0, hyD, hz0, hzH⟩ := hp₁.2.2.2.1 i₁ hi
      simp only [Sum.elim_inl]
      exact ⟨hx0, hxW, hy0, hyD, hz0, by linarith [hp₂.2.2.1]⟩
    · obtain ⟨hx0, hxW, hy0, hyD, hz0, hzH⟩ := hp₂.2.2.2.1 i₂ hi
      simp only [Sum.elim_inr]
      exact ⟨hx0, hxW, hy0, hyD, by linarith [hp₁.2.2.1], by linarith⟩
  · intro i hi j hj hij
    rcases i with i₁ | i₂ <;> rcases j with j₁ | j₂
    · exact hp₁.2.2.2.2 i₁ hi j₁ hj (fun h => hij (congrArg Sum.inl h))
    · obtain ⟨_, _, _, _, _, hzH⟩ := hp₁.2.2.2.1 i₁ hi
      obtain ⟨_, _, _, _, hz0, _⟩ := hp₂.2.2.2.1 j₂ hj
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp; linarith)))))
    · obtain ⟨_, _, _, _, hz0, _⟩ := hp₂.2.2.2.1 i₂ hi
      obtain ⟨_, _, _, _, _, hzH⟩ := hp₁.2.2.2.1 j₁ hj
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp; linarith)))))
    · rcases hp₂.2.2.2.2 i₂ hi j₂ hj (fun h => hij (congrArg Sum.inr h)) with
        h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp; linarith)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp; linarith)))))

/-! ### 2. Volume Lower Bound, Vertical Stacking, and Compactness Attainment -/

/-- Three-dimensional Lebesgue volume lower bound: for any finite subset `S` of active cuboids in
a packing in `[0, W] × [0, D] × [0, H]`, the total cuboid volume is at most `W * D * H`. -/
theorem sum_volume_le_of_isCuboidPacking {I : Type*} {w d h : I → ℝ} {W D H : ℝ}
    {x y z : I → ℝ} (hp : IsCuboidPacking w d h W D H x y z)
    (S : Finset I) (hS : ∀ i ∈ S, i ∈ activeSet w d h) :
    ∑ i ∈ S, w i * d i * h i ≤ W * D * H := by
  have hW := hp.1
  have hD := hp.2.1
  have hH := hp.2.2.1
  obtain ⟨hsub, hdisj⟩ := (isCuboidPacking_iff_open_disjoint hW hD hH x y z).1 hp
  let Q : Set (ℝ × ℝ × ℝ) := Set.Icc 0 W ×ˢ Set.Icc 0 D ×ˢ Set.Icc 0 H
  have hmeas : ∀ i ∈ S, MeasurableSet (openCuboid w d h x y z i) := fun _ _ =>
    measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)
  have hdisjS : Set.PairwiseDisjoint (S : Set I) (openCuboid w d h x y z) := fun i hi j hj hij =>
    hdisj i (hS i hi) j (hS j hj) hij
  have hunion_sub : (⋃ i ∈ S, openCuboid w d h x y z i) ⊆ Q := by
    refine Set.iUnion₂_subset fun i hi => ?_
    refine Set.Subset.trans ?_ (hsub i (hS i hi))
    exact Set.prod_mono Set.Ioo_subset_Icc_self
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  have hvol_union : (∑ i ∈ S, MeasureTheory.volume (openCuboid w d h x y z i)) ≤
      MeasureTheory.volume Q := by
    rw [← MeasureTheory.measure_biUnion_finset hdisjS (fun i hi => hmeas i hi)]
    exact MeasureTheory.measure_mono hunion_sub
  have hvol_cub : ∀ i ∈ S,
      MeasureTheory.volume (openCuboid w d h x y z i) = ENNReal.ofReal (w i * d i * h i) := by
    intro i hi
    obtain ⟨hwi, hdi, hhi⟩ := hS i hi
    rw [openCuboid, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
      MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
      Real.volume_Ioo, Real.volume_Ioo, Real.volume_Ioo]
    simp only [add_sub_cancel_left]
    rw [← ENNReal.ofReal_mul hdi.le, ← ENNReal.ofReal_mul hwi.le, mul_assoc]
  have hvol_Q : MeasureTheory.volume Q = ENNReal.ofReal (W * D * H) := by
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
      MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
      Real.volume_Icc, Real.volume_Icc, Real.volume_Icc]
    simp only [sub_zero]
    rw [← ENNReal.ofReal_mul hD, ← ENNReal.ofReal_mul hW, mul_assoc]
  have hsum_eq : (∑ i ∈ S, MeasureTheory.volume (openCuboid w d h x y z i)) =
      ENNReal.ofReal (∑ i ∈ S, w i * d i * h i) := by
    rw [Finset.sum_congr rfl hvol_cub, ENNReal.ofReal_sum_of_nonneg]
    intro i hi
    obtain ⟨hwi, hdi, hhi⟩ := hS i hi
    positivity
  rw [hsum_eq, hvol_Q] at hvol_union
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol_union

/-- Vertical stacking height coordinate along an enumeration `e : Fin n ≃ I`. -/
@[expose] noncomputable def verticalStackZ {I : Type*} {n : ℕ} (w d h : I → ℝ)
    (e : Fin n ≃ I) (i : I) : ℝ := by
  classical
  exact ∑ j : Fin n, if j.val < (e.symm i).val ∧ e j ∈ activeSet w d h then h (e j) else 0

/-- Constructive vertical-stacking packing on a finite index type `I`. -/
theorem isCuboidPacking_verticalStack {I : Type*} [Fintype I] (w d h : I → ℝ)
    {W D : ℝ} (hW : 0 ≤ W) (hD : 0 ≤ D)
    (hWD : ∀ i ∈ activeSet w d h, w i ≤ W ∧ d i ≤ D) (e : Fin (Fintype.card I) ≃ I) :
    IsCuboidPacking w d h W D (∑ i ∈ activeFinset w d h, h i)
      (fun _ => 0) (fun _ => 0) (verticalStackZ w d h e) := by
  classical
  set Hstack := ∑ i ∈ activeFinset w d h, h i
  have hHstack : 0 ≤ Hstack := Finset.sum_nonneg fun i hi => (mem_activeFinset.mp hi).2.2.le
  have hH_eq : Hstack = ∑ k : Fin (Fintype.card I),
      if e k ∈ activeSet w d h then h (e k) else 0 := by
    have hact_eq : Hstack = ∑ i : I, if i ∈ activeSet w d h then h i else 0 := by
      dsimp only [Hstack]
      rw [activeFinset, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ activeSet w d h
      · have hxp := mem_activeSet.mp hx
        simp only [hx, hxp.1, hxp.2.1, hxp.2.2, and_self, ↓reduceIte]
      · have hxp : ¬ (0 < w x ∧ 0 < d x ∧ 0 < h x) := fun h => hx (mem_activeSet.mpr h)
        simp only [hx, hxp, ↓reduceIte]
    rw [hact_eq]
    exact (Fintype.sum_equiv e (fun k => if e k ∈ activeSet w d h then h (e k) else 0)
      (fun i => if i ∈ activeSet w d h then h i else 0) fun _ => rfl).symm
  refine ⟨hW, hD, hHstack, fun i hi => ?_, fun i hi j hj hij => ?_⟩
  · have ⟨hwi, hdi, hhi⟩ := hi
    obtain ⟨hwiW, hdiD⟩ := hWD i hi
    have hz0 : 0 ≤ verticalStackZ w d h e i := Finset.sum_nonneg fun k _ => by
      split_ifs with hk
      · exact hk.2.2.2.le
      · exact le_rfl
    have hsum_le : verticalStackZ w d h e i + h i ≤ Hstack := by
      rw [verticalStackZ, hH_eq]
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun k : Fin (Fintype.card I) => if e k ∈ activeSet w d h then h (e k) else 0)
        (Finset.mem_univ (e.symm i))
      rw [← hsplit, e.apply_symm_apply]
      simp only [hi, ↓reduceIte, add_comm (h i)]
      have hsub := Finset.add_sum_erase Finset.univ
        (fun k : Fin (Fintype.card I) =>
          if k.val < (e.symm i).val ∧ e k ∈ activeSet w d h then h (e k) else 0)
        (Finset.mem_univ (e.symm i))
      rw [← hsub]
      simp only [lt_irrefl, false_and, ↓reduceIte, zero_add]
      refine add_le_add_left (Finset.sum_le_sum fun k _ => ?_) (h i)
      split_ifs with h1 h2 h3
      · exact le_rfl
      · exact absurd h1.2 h2
      · exact h3.2.2.le
      · exact le_rfl
    exact ⟨le_rfl, by linarith, le_rfl, by linarith, hz0, hsum_le⟩
  · have hne : e.symm i ≠ e.symm j := fun h => hij (e.symm.injective h)
    have hlt_or : (e.symm i).val < (e.symm j).val ∨ (e.symm j).val < (e.symm i).val :=
      lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
    have hstep : ∀ a ∈ activeSet w d h, ∀ b ∈ activeSet w d h,
        (e.symm a).val < (e.symm b).val →
        verticalStackZ w d h e a + h a ≤ verticalStackZ w d h e b := by
      intro a ha b _ hab
      rw [verticalStackZ, verticalStackZ]
      have hsplit_b := Finset.add_sum_erase Finset.univ
        (fun k : Fin (Fintype.card I) =>
          if k.val < (e.symm b).val ∧ e k ∈ activeSet w d h then h (e k) else 0)
        (Finset.mem_univ (e.symm a))
      rw [← hsplit_b, e.apply_symm_apply]
      simp only [hab, ha, and_self, ↓reduceIte, add_comm (h a)]
      have hsplit_a := Finset.add_sum_erase Finset.univ
        (fun k : Fin (Fintype.card I) =>
          if k.val < (e.symm a).val ∧ e k ∈ activeSet w d h then h (e k) else 0)
        (Finset.mem_univ (e.symm a))
      rw [← hsplit_a]
      simp only [lt_irrefl, false_and, ↓reduceIte, zero_add]
      refine add_le_add_left (Finset.sum_le_sum fun k _ => ?_) (h a)
      split_ifs with h1 h2 h3
      · exact le_rfl
      · exact absurd ⟨h1.1.trans hab, h1.2⟩ h2
      · exact h3.2.2.2.le
      · exact le_rfl
    rcases hlt_or with hlt | hlt
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hstep i hi j hj hlt)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hstep j hj i hi hlt)))))

/-- Optimal three-dimensional strip packing height for base `[0, W] × [0, D]`. -/
@[expose] noncomputable def optStripPackingHeightBase {I : Type*} (w d h : I → ℝ)
    (W D : ℝ) : ℝ :=
  sInf {H : ℝ | AdmitsCuboidPacking w d h W D H}

/-- Optimal three-dimensional strip packing height `OPT_3DSP(w, d, h)` for unit base
`[0, 1] × [0, 1]`. -/
@[expose] noncomputable def optStripPackingHeight {I : Type*} (w d h : I → ℝ) : ℝ :=
  optStripPackingHeightBase w d h 1 1

private lemma admitsCuboidPacking_bddBelow {I : Type*} (w d h : I → ℝ) (W D : ℝ) :
    BddBelow {H : ℝ | AdmitsCuboidPacking w d h W D H} :=
  ⟨0, fun _ ⟨_, _, _, hp⟩ => hp.2.2.1⟩

/-- Feasibility criterion: a finite collection of cuboids admits a packing in
`[0, 1] × [0, 1] × [0, H]` for some `H` iff every active cuboid has `w i ≤ 1` and `d i ≤ 1`. -/
theorem admitsCuboidPacking_nonempty_iff {I : Type*} [Finite I] (w d h : I → ℝ) :
    {H : ℝ | AdmitsCuboidPacking w d h 1 1 H}.Nonempty ↔
      ∀ i ∈ activeSet w d h, w i ≤ 1 ∧ d i ≤ 1 := by
  classical
  cases nonempty_fintype I
  constructor
  · rintro ⟨H, x, y, z, hp⟩ i hi
    have hbounds := (single_cuboid_bounds_of_isCuboidPacking hp).2.2.2 i hi
    exact ⟨hbounds.1, hbounds.2.1⟩
  · intro hWD
    let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
    exact ⟨_, _, _, _, isCuboidPacking_verticalStack w d h zero_le_one zero_le_one hWD e.symm⟩

/-- Nonnegativity of `optStripPackingHeight`. -/
theorem optStripPackingHeight_nonneg {I : Type*} (w d h : I → ℝ) :
    0 ≤ optStripPackingHeight w d h := by
  by_cases hne : {H : ℝ | AdmitsCuboidPacking w d h 1 1 H}.Nonempty
  · exact le_csInf hne fun _ ⟨_, _, _, hp⟩ => hp.2.2.1
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [optStripPackingHeight, optStripPackingHeightBase, hne]

/-- Optimality lower bound: `optStripPackingHeight w d h ≤ H` for every feasible height `H`. -/
theorem optStripPackingHeight_le_of_admits {I : Type*} {w d h : I → ℝ} {H : ℝ}
    (ha : AdmitsCuboidPacking w d h 1 1 H) :
    optStripPackingHeight w d h ≤ H :=
  csInf_le (admitsCuboidPacking_bddBelow w d h 1 1) ha

/-- Exact compactness attainment: whenever every active cuboid satisfies `w i ≤ 1` and `d i ≤ 1`,
`optStripPackingHeight w d h` is attained by an axis-parallel cuboid packing. -/
theorem admitsCuboidPacking_optStripPackingHeight {I : Type*} [Finite I] (w d h : I → ℝ)
    (hWD : ∀ i ∈ activeSet w d h, w i ≤ 1 ∧ d i ≤ 1) :
    AdmitsCuboidPacking w d h 1 1 (optStripPackingHeight w d h) := by
  classical
  cases nonempty_fintype I
  by_cases hEmpty : activeFinset w d h = ∅
  · have hzero : AdmitsCuboidPacking w d h 1 1 0 := by
      refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, zero_le_one, zero_le_one, le_rfl,
        fun i hi => ?_, fun i hi => ?_⟩ <;>
        exact False.elim (by
          have : i ∈ activeFinset w d h := mem_activeFinset.mpr hi
          rw [hEmpty] at this; exact Finset.notMem_empty i this)
    have hle : optStripPackingHeight w d h ≤ 0 := optStripPackingHeight_le_of_admits hzero
    have heq : optStripPackingHeight w d h = 0 :=
      le_antisymm hle (optStripPackingHeight_nonneg w d h)
    rwa [heq]
  · let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
    set Hstack := ∑ i ∈ activeFinset w d h, h i
    have hstack_pack := isCuboidPacking_verticalStack w d h zero_le_one zero_le_one hWD e.symm
    have hHstack_pos : 0 < Hstack := by
      obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
      have hpos_all : ∀ i ∈ activeFinset w d h, 0 ≤ h i := fun i hi =>
        (mem_activeFinset.mp hi).2.2.le
      exact lt_of_lt_of_le (mem_activeFinset.mp hi₀).2.2
        (Finset.single_le_sum hpos_all hi₀)
    let Act := {i : I // i ∈ activeSet w d h}
    have hAct_ne : Nonempty Act := by
      obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
      exact ⟨⟨i₀, mem_activeFinset.mp hi₀⟩⟩
    let M : Set ((Act → ℝ) × (Act → ℝ) × (Act → ℝ)) :=
      (Set.univ.pi fun _ => Set.Icc 0 1) ×ˢ
      ((Set.univ.pi fun _ => Set.Icc 0 1) ×ˢ
       (Set.univ.pi fun _ => Set.Icc 0 Hstack))
    have hM_compact : IsCompact M :=
      (isCompact_univ_pi fun _ => isCompact_Icc).prod
        ((isCompact_univ_pi fun _ => isCompact_Icc).prod
          (isCompact_univ_pi fun _ => isCompact_Icc))
    let K : Set ((Act → ℝ) × (Act → ℝ) × (Act → ℝ)) :=
      {p | p ∈ M ∧
        (∀ a : Act, p.1 a + w a.1 ≤ 1 ∧ p.2.1 a + d a.1 ≤ 1 ∧ p.2.2 a + h a.1 ≤ Hstack) ∧
        (∀ a b : Act, a ≠ b →
          p.1 a + w a.1 ≤ p.1 b ∨ p.1 b + w b.1 ≤ p.1 a ∨
          p.2.1 a + d a.1 ≤ p.2.1 b ∨ p.2.1 b + d b.1 ≤ p.2.1 a ∨
          p.2.2 a + h a.1 ≤ p.2.2 b ∨ p.2.2 b + h b.1 ≤ p.2.2 a)}
    have hK_closed : IsClosed K := by
      have hM_closed : IsClosed M := hM_compact.isClosed
      have hbox_closed : IsClosed {p : (Act → ℝ) × (Act → ℝ) × (Act → ℝ) |
          ∀ a : Act, p.1 a + w a.1 ≤ 1 ∧ p.2.1 a + d a.1 ≤ 1 ∧ p.2.2 a + h a.1 ≤ Hstack} := by
        rw [show {p : (Act → ℝ) × (Act → ℝ) × (Act → ℝ) |
            ∀ a : Act, p.1 a + w a.1 ≤ 1 ∧ p.2.1 a + d a.1 ≤ 1 ∧ p.2.2 a + h a.1 ≤ Hstack} =
            ⋂ a : Act,
              ({p | p.1 a + w a.1 ≤ 1} ∩ {p | p.2.1 a + d a.1 ≤ 1} ∩
                {p | p.2.2 a + h a.1 ≤ Hstack}) by ext p; simp [and_assoc]]
        refine isClosed_iInter fun a => ((isClosed_le ?_ continuous_const).inter
          (isClosed_le ?_ continuous_const)).inter (isClosed_le ?_ continuous_const)
        · exact (continuous_apply a).comp continuous_fst |>.add continuous_const
        · exact (continuous_apply a).comp
            (continuous_fst.comp continuous_snd) |>.add continuous_const
        · exact (continuous_apply a).comp
            (continuous_snd.comp continuous_snd) |>.add continuous_const
      have hsep_closed : IsClosed {p : (Act → ℝ) × (Act → ℝ) × (Act → ℝ) |
          ∀ a b : Act, a ≠ b →
            p.1 a + w a.1 ≤ p.1 b ∨ p.1 b + w b.1 ≤ p.1 a ∨
            p.2.1 a + d a.1 ≤ p.2.1 b ∨ p.2.1 b + d b.1 ≤ p.2.1 a ∨
            p.2.2 a + h a.1 ≤ p.2.2 b ∨ p.2.2 b + h b.1 ≤ p.2.2 a} := by
        have hpair : ∀ a b : Act, IsClosed {p : (Act → ℝ) × (Act → ℝ) × (Act → ℝ) |
            p.1 a + w a.1 ≤ p.1 b ∨ p.1 b + w b.1 ≤ p.1 a ∨
            p.2.1 a + d a.1 ≤ p.2.1 b ∨ p.2.1 b + d b.1 ≤ p.2.1 a ∨
            p.2.2 a + h a.1 ≤ p.2.2 b ∨ p.2.2 b + h b.1 ≤ p.2.2 a} := fun a b =>
          (isClosed_le ((continuous_apply a).comp continuous_fst |>.add continuous_const)
            ((continuous_apply b).comp continuous_fst)).union <|
          (isClosed_le ((continuous_apply b).comp continuous_fst |>.add continuous_const)
            ((continuous_apply a).comp continuous_fst)).union <|
          (isClosed_le
            ((continuous_apply a).comp (continuous_fst.comp continuous_snd) |>.add continuous_const)
            ((continuous_apply b).comp (continuous_fst.comp continuous_snd))).union <|
          (isClosed_le
            ((continuous_apply b).comp (continuous_fst.comp continuous_snd) |>.add continuous_const)
            ((continuous_apply a).comp (continuous_fst.comp continuous_snd))).union <|
          (isClosed_le
            ((continuous_apply a).comp (continuous_snd.comp continuous_snd) |>.add continuous_const)
            ((continuous_apply b).comp (continuous_snd.comp continuous_snd))).union
          (isClosed_le
            ((continuous_apply b).comp (continuous_snd.comp continuous_snd) |>.add continuous_const)
            ((continuous_apply a).comp (continuous_snd.comp continuous_snd)))
        rw [show {p : (Act → ℝ) × (Act → ℝ) × (Act → ℝ) |
            ∀ a b : Act, a ≠ b →
              p.1 a + w a.1 ≤ p.1 b ∨ p.1 b + w b.1 ≤ p.1 a ∨
              p.2.1 a + d a.1 ≤ p.2.1 b ∨ p.2.1 b + d b.1 ≤ p.2.1 a ∨
              p.2.2 a + h a.1 ≤ p.2.2 b ∨ p.2.2 b + h b.1 ≤ p.2.2 a} =
            ⋂ a : Act, ⋂ b : Act, ⋂ _ : a ≠ b,
              {p : (Act → ℝ) × (Act → ℝ) × (Act → ℝ) |
                p.1 a + w a.1 ≤ p.1 b ∨ p.1 b + w b.1 ≤ p.1 a ∨
                p.2.1 a + d a.1 ≤ p.2.1 b ∨ p.2.1 b + d b.1 ≤ p.2.1 a ∨
                p.2.2 a + h a.1 ≤ p.2.2 b ∨ p.2.2 b + h b.1 ≤ p.2.2 a} by
          ext p
          simp only [Set.mem_ofPred_eq, Set.mem_iInter]]
        exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ => hpair a b
      exact hM_closed.inter (hbox_closed.inter hsep_closed)
    have hK_compact : IsCompact K :=
      hM_compact.of_isClosed_subset hK_closed fun _ hp => hp.1
    have hK_ne : K.Nonempty := by
      refine ⟨(fun _ => 0, fun _ => 0, fun a => verticalStackZ w d h e.symm a.1), ?_⟩
      refine ⟨⟨fun _ _ => ⟨le_rfl, zero_le_one⟩, fun _ _ => ⟨le_rfl, zero_le_one⟩, fun a _ => ?_⟩,
        fun a => ?_, fun a b hab => ?_⟩
      · have hb := hstack_pack.2.2.2.1 a.1 a.2
        exact ⟨hb.2.2.2.2.1, le_trans (by linarith [a.2.2.2]) hb.2.2.2.2.2⟩
      · have hb := hstack_pack.2.2.2.1 a.1 a.2
        exact ⟨hb.2.1, hb.2.2.2.1, hb.2.2.2.2.2⟩
      · exact hstack_pack.2.2.2.2 a.1 a.2 b.1 b.2 (fun h => hab (Subtype.ext h))
    let F : (Act → ℝ) × (Act → ℝ) × (Act → ℝ) → ℝ := fun p =>
      Finset.univ.sup' Finset.univ_nonempty fun a => p.2.2 a + h a.1
    have hF_cont : Continuous F := by
      have hsup : ∀ (s : Finset Act) (hs : s.Nonempty),
          Continuous (fun p : (Act → ℝ) × (Act → ℝ) × (Act → ℝ) =>
            s.sup' hs fun a => p.2.2 a + h a.1) := by
        intro s hs
        induction s using Finset.induction with
        | empty => exact absurd hs Finset.not_nonempty_empty
        | @insert a s ha ih =>
          by_cases hs' : s.Nonempty
          · have hrew :
                (fun p : (Act → ℝ) × (Act → ℝ) × (Act → ℝ) =>
                  (insert a s).sup' hs fun b => p.2.2 b + h b.1) =
                fun p => max (p.2.2 a + h a.1) (s.sup' hs' fun b => p.2.2 b + h b.1) := by
              funext p
              refine le_antisymm ?_ ?_
              · refine Finset.sup'_le _ _ fun b hb => ?_
                rcases Finset.mem_insert.mp hb with rfl | hbs
                · exact le_max_left _ _
                · exact (Finset.le_sup' (f := fun b => p.2.2 b + h b.1) hbs).trans
                    (le_max_right _ _)
              · exact max_le
                  (Finset.le_sup' (f := fun b => p.2.2 b + h b.1) (Finset.mem_insert_self a s))
                  (Finset.sup'_le _ _ fun b hbs =>
                    Finset.le_sup' (f := fun b => p.2.2 b + h b.1) (Finset.mem_insert_of_mem hbs))
            rw [hrew]
            exact Continuous.max
              (((continuous_apply a).comp
                (continuous_snd.comp continuous_snd)).add continuous_const)
              (ih hs')
          · have hs_empty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
            have hrew :
                (fun p : (Act → ℝ) × (Act → ℝ) × (Act → ℝ) =>
                  (insert a s).sup' hs fun b => p.2.2 b + h b.1) =
                fun p => p.2.2 a + h a.1 := by
              funext p; subst hs_empty; simp
            rw [hrew]
            exact ((continuous_apply a).comp (continuous_snd.comp continuous_snd)).add
              continuous_const
      exact hsup Finset.univ Finset.univ_nonempty
    obtain ⟨pStar, hpStarK, hpStarMin⟩ := hK_compact.exists_isMinOn hK_ne hF_cont.continuousOn
    set HStar := F pStar
    let xStar : I → ℝ := fun i => if hi : i ∈ activeSet w d h then pStar.1 ⟨i, hi⟩ else 0
    let yStar : I → ℝ := fun i => if hi : i ∈ activeSet w d h then pStar.2.1 ⟨i, hi⟩ else 0
    let zStar : I → ℝ := fun i => if hi : i ∈ activeSet w d h then pStar.2.2 ⟨i, hi⟩ else 0
    have hHStar_nonneg : 0 ≤ HStar := by
      obtain ⟨a₀⟩ := hAct_ne
      have h1 : pStar.2.2 a₀ + h a₀.1 ≤ HStar :=
        Finset.le_sup' (f := fun a => pStar.2.2 a + h a.1) (Finset.mem_univ a₀)
      have h2 := hpStarK.1.2.2 a₀ (Set.mem_univ a₀)
      linarith [h2.1, a₀.2.2.2]
    have hpackStar : IsCuboidPacking w d h 1 1 HStar xStar yStar zStar := by
      refine ⟨zero_le_one, zero_le_one, hHStar_nonneg, fun i hi => ?_, fun i hi j hj hij => ?_⟩
      · have hm1 := hpStarK.1.1 ⟨i, hi⟩ (Set.mem_univ _)
        have hm2 := hpStarK.1.2.1 ⟨i, hi⟩ (Set.mem_univ _)
        have hm3 := hpStarK.1.2.2 ⟨i, hi⟩ (Set.mem_univ _)
        have hbx := hpStarK.2.1 ⟨i, hi⟩
        have hF_le : pStar.2.2 ⟨i, hi⟩ + h i ≤ HStar :=
          Finset.le_sup' (f := fun a => pStar.2.2 a + h a.1) (Finset.mem_univ ⟨i, hi⟩)
        simp only [xStar, yStar, zStar, hi, ↓reduceDIte]
        exact ⟨hm1.1, hbx.1, hm2.1, hbx.2.1, hm3.1, hF_le⟩
      · simp only [xStar, yStar, zStar, hi, hj, ↓reduceDIte]
        exact hpStarK.2.2 ⟨i, hi⟩ ⟨j, hj⟩ (fun h => hij (congrArg Subtype.val h))
    have hopt_le : optStripPackingHeight w d h ≤ HStar :=
      optStripPackingHeight_le_of_admits ⟨xStar, yStar, zStar, hpackStar⟩
    have hle_opt : HStar ≤ optStripPackingHeight w d h := by
      refine le_csInf ⟨Hstack, _, _, _, hstack_pack⟩ ?_
      rintro H ⟨x, y, z, hp⟩
      by_cases hHH : H ≤ Hstack
      · let q : (Act → ℝ) × (Act → ℝ) × (Act → ℝ) :=
          (fun a => x a.1, fun a => y a.1, fun a => z a.1)
        have hqK : q ∈ K := by
          refine ⟨⟨fun a _ => ?_, fun a _ => ?_, fun a _ => ?_⟩, fun a => ?_, fun a b hab => ?_⟩
          · have hb := hp.2.2.2.1 a.1 a.2; exact ⟨hb.1, le_trans (by linarith [a.2.1]) hb.2.1⟩
          · have hb := hp.2.2.2.1 a.1 a.2
            exact ⟨hb.2.2.1, le_trans (by linarith [a.2.2.1]) hb.2.2.2.1⟩
          · have hb := hp.2.2.2.1 a.1 a.2
            exact ⟨hb.2.2.2.2.1, (le_trans (by linarith [a.2.2.2]) hb.2.2.2.2.2).trans hHH⟩
          · have hb := hp.2.2.2.1 a.1 a.2
            exact ⟨hb.2.1, hb.2.2.2.1, hb.2.2.2.2.2.trans hHH⟩
          · exact hp.2.2.2.2 a.1 a.2 b.1 b.2 (fun h => hab (Subtype.ext h))
        have hFq : F q ≤ H := Finset.sup'_le _ _ fun a _ => (hp.2.2.2.1 a.1 a.2).2.2.2.2.2
        exact (hpStarMin hqK).trans hFq
      · have hHStar_le_stack : HStar ≤ Hstack :=
          Finset.sup'_le _ _ fun a _ => (hpStarK.2.1 a).2.2
        linarith
    have heq : optStripPackingHeight w d h = HStar := le_antisymm hopt_le hle_opt
    exact heq ▸ ⟨xStar, yStar, zStar, hpackStar⟩

/-- Volume lower bound, single-item height lower bound, and singleton exact formula for
`optStripPackingHeight`. -/
theorem optStripPackingHeight_bounds {I : Type*} [Fintype I] (w d h : I → ℝ)
    (hWD : ∀ i ∈ activeSet w d h, w i ≤ 1 ∧ d i ≤ 1) :
    (∑ i ∈ activeFinset w d h, w i * d i * h i ≤ optStripPackingHeight w d h) ∧
      (∀ i ∈ activeSet w d h, h i ≤ optStripPackingHeight w d h) ∧
      ((activeFinset w d h).card ≤ 1 →
        optStripPackingHeight w d h = ∑ i ∈ activeFinset w d h, h i) := by
  classical
  obtain ⟨x, y, z, hp⟩ := admitsCuboidPacking_optStripPackingHeight w d h hWD
  refine ⟨?_, ?_, ?_⟩
  · have hvol := sum_volume_le_of_isCuboidPacking hp (activeFinset w d h)
      (fun i hi => mem_activeFinset.mp hi)
    simpa using hvol
  · intro i hi
    exact (single_cuboid_bounds_of_isCuboidPacking hp).2.2.2 i hi |>.2.2
  · intro hcard
    let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
    have hstack := isCuboidPacking_verticalStack w d h zero_le_one zero_le_one hWD e.symm
    have hle : optStripPackingHeight w d h ≤ ∑ i ∈ activeFinset w d h, h i :=
      optStripPackingHeight_le_of_admits ⟨_, _, _, hstack⟩
    have hge : ∑ i ∈ activeFinset w d h, h i ≤ optStripPackingHeight w d h := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
      · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]
        exact optStripPackingHeight_nonneg w d h
      · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
        rw [hi₀, Finset.sum_singleton]
        have hi₀_act : i₀ ∈ activeSet w d h := mem_activeFinset.mp (by rw [hi₀]; simp)
        exact (single_cuboid_bounds_of_isCuboidPacking hp).2.2.2 i₀ hi₀_act |>.2.2
    exact le_antisymm hle hge

/-- Bijection invariance of `optStripPackingHeightBase`. -/
theorem optStripPackingHeightBase_equiv {I J : Type*} (w d h : I → ℝ) (W D : ℝ) (e : J ≃ I) :
    optStripPackingHeightBase (w ∘ e) (d ∘ e) (h ∘ e) W D =
      optStripPackingHeightBase w d h W D := by
  simp only [optStripPackingHeightBase]
  congr 1
  ext H
  exact (admitsCuboidPacking_equiv_iff e).symm

/-- Horizontal base-scaling invariance of `optStripPackingHeightBase`. -/
theorem optStripPackingHeightBase_scale_base {I : Type*} (w d h : I → ℝ) {W D α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    optStripPackingHeightBase (fun i => α * w i) (fun i => β * d i) h (α * W) (β * D) =
      optStripPackingHeightBase w d h W D := by
  simp only [optStripPackingHeightBase]
  congr 1
  ext H
  have hs := admitsCuboidPacking_scale_iff (I := I) (w := w) (d := d) (h := h)
    (W := W) (D := D) (H := H) hα hβ zero_lt_one
  simp only [one_mul] at hs
  exact hs.symm

/-- Bijection invariance of `optStripPackingHeight`. -/
theorem optStripPackingHeight_equiv {I J : Type*} (w d h : I → ℝ) (e : J ≃ I) :
    optStripPackingHeight (w ∘ e) (d ∘ e) (h ∘ e) = optStripPackingHeight w d h :=
  optStripPackingHeightBase_equiv w d h 1 1 e

/-! ### 3. Rational Strip Instances, Binary Encodings, and Polynomial-Time Vertical Stacking -/

/-- Canonical injective binary encoding of a rational cuboid `(w, d, h) : ℚ × ℚ × ℚ`. -/
abbrev encodeCuboid : (ℚ × ℚ × ℚ) ↪ List Bool :=
  Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encRat
    (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encRat Turing.MultiTapeTM.encRat)

/-- Canonical injective binary encoding of a rational strip instance `L : List (ℚ × ℚ × ℚ)`. -/
abbrev encodeStripInstance : List (ℚ × ℚ × ℚ) ↪ List Bool :=
  Turing.MultiTapeTM.encList encodeCuboid

/-- Canonical injective binary encoding of a rational placement `(x, y, z) : ℚ × ℚ × ℚ`. -/
abbrev encodePlacement3D : (ℚ × ℚ × ℚ) ↪ List Bool :=
  Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encRat
    (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encRat Turing.MultiTapeTM.encRat)

/-- Canonical injective binary encoding of a rational placement list `P : List (ℚ × ℚ × ℚ)`. -/
abbrev encodeStripPacking : List (ℚ × ℚ × ℚ) ↪ List Bool :=
  Turing.MultiTapeTM.encList encodePlacement3D

/-- Real-cast width function on `Fin L.length` for a rational cuboid list `L`. -/
@[expose] def instW (L : List (ℚ × ℚ × ℚ)) (k : Fin L.length) : ℝ := (L[k].1 : ℝ)

/-- Real-cast depth function on `Fin L.length` for a rational cuboid list `L`. -/
@[expose] def instD (L : List (ℚ × ℚ × ℚ)) (k : Fin L.length) : ℝ := (L[k].2.1 : ℝ)

/-- Real-cast height function on `Fin L.length` for a rational cuboid list `L`. -/
@[expose] def instH (L : List (ℚ × ℚ × ℚ)) (k : Fin L.length) : ℝ := (L[k].2.2 : ℝ)

/-- Unfolding lemma for `instW`. -/
@[simp] theorem instW_apply (L : List (ℚ × ℚ × ℚ)) (k : Fin L.length) :
    instW L k = (L[k].1 : ℝ) := rfl

/-- Unfolding lemma for `instD`. -/
@[simp] theorem instD_apply (L : List (ℚ × ℚ × ℚ)) (k : Fin L.length) :
    instD L k = (L[k].2.1 : ℝ) := rfl

/-- Unfolding lemma for `instH`. -/
@[simp] theorem instH_apply (L : List (ℚ × ℚ × ℚ)) (k : Fin L.length) :
    instH L k = (L[k].2.2 : ℝ) := rfl

/-- Real-cast `x`-coordinate function on `Fin m` extracted from a placement list `P`. -/
@[expose] def packX (P : List (ℚ × ℚ × ℚ)) {m : ℕ} (k : Fin m) : ℝ :=
  ((P.getD k.val (0, 0, 0)).1 : ℝ)

/-- Real-cast `y`-coordinate function on `Fin m` extracted from a placement list `P`. -/
@[expose] def packY (P : List (ℚ × ℚ × ℚ)) {m : ℕ} (k : Fin m) : ℝ :=
  ((P.getD k.val (0, 0, 0)).2.1 : ℝ)

/-- Real-cast `z`-coordinate function on `Fin m` extracted from a placement list `P`. -/
@[expose] def packZ (P : List (ℚ × ℚ × ℚ)) {m : ℕ} (k : Fin m) : ℝ :=
  ((P.getD k.val (0, 0, 0)).2.2 : ℝ)

/-- Unfolding lemma for `packX`. -/
@[simp] theorem packX_apply (P : List (ℚ × ℚ × ℚ)) {m : ℕ} (k : Fin m) :
    packX P k = ((P.getD k.val (0, 0, 0)).1 : ℝ) := rfl

/-- Unfolding lemma for `packY`. -/
@[simp] theorem packY_apply (P : List (ℚ × ℚ × ℚ)) {m : ℕ} (k : Fin m) :
    packY P k = ((P.getD k.val (0, 0, 0)).2.1 : ℝ) := rfl

/-- Unfolding lemma for `packZ`. -/
@[simp] theorem packZ_apply (P : List (ℚ × ℚ × ℚ)) {m : ℕ} (k : Fin m) :
    packZ P k = ((P.getD k.val (0, 0, 0)).2.2 : ℝ) := rfl

/-- Validity predicate for a rational strip instance `L` bounded by `hmax > 0`:
every cuboid has width and depth in `(0, 1]` and height in `(0, hmax]`. -/
@[expose] def IsStripInstance (L : List (ℚ × ℚ × ℚ)) (hmax : ℝ) : Prop :=
  0 < hmax ∧ ∀ c ∈ L,
    0 < (c.1 : ℝ) ∧ (c.1 : ℝ) ≤ 1 ∧
    0 < (c.2.1 : ℝ) ∧ (c.2.1 : ℝ) ≤ 1 ∧
    0 < (c.2.2 : ℝ) ∧ (c.2.2 : ℝ) ≤ hmax

/-- Realized strip height `H_pack(L, P)` of a placement list `P` for `L`. -/
@[expose] def realizedStripHeight (L P : List (ℚ × ℚ × ℚ)) : ℝ :=
  (List.zip L P).foldl
    (fun acc cp =>
      if 0 < cp.1.1 ∧ 0 < cp.1.2.1 ∧ 0 < cp.1.2.2 then
        max acc ((cp.2.2.2 : ℝ) + (cp.1.2.2 : ℝ))
      else acc)
    0

/-- Validity of a rational strip packing output `P` for `L`: `|P| = |L|` and `(packX P, packY P,
packZ P)` forms an axis-parallel cuboid packing of `L` in `[0, 1] × [0, 1] × [0, H_pack(L, P)]`. -/
@[expose] def IsStripPacking (L P : List (ℚ × ℚ × ℚ)) : Prop :=
  P.length = L.length ∧
  IsCuboidPacking (instW L) (instD L) (instH L) 1 1 (realizedStripHeight L P)
    (packX P) (packY P) (packZ P)

/-- Optimal strip packing height `OPT_3DSP(L)` of a rational cuboid list `L`. -/
@[expose] noncomputable def optStripPackingHeightList (L : List (ℚ × ℚ × ℚ)) : ℝ :=
  optStripPackingHeight (instW L) (instD L) (instH L)

/-- Unfolding lemma for `optStripPackingHeightList`. -/
@[simp] theorem optStripPackingHeightList_eq (L : List (ℚ × ℚ × ℚ)) :
    optStripPackingHeightList L = optStripPackingHeight (instW L) (instD L) (instH L) := rfl

/-- Unit-base specialization for `optStripPackingHeight`. -/
@[simp] theorem optStripPackingHeight_eq {I : Type*} (w d h : I → ℝ) :
    optStripPackingHeight w d h = optStripPackingHeightBase w d h 1 1 := rfl

private lemma foldl_realizedStripHeight_ge_init (pairs : List ((ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ)))
    (acc : ℝ) :
    acc ≤ pairs.foldl
      (fun a cp => if 0 < cp.1.1 ∧ 0 < cp.1.2.1 ∧ 0 < cp.1.2.2 then
        max a ((cp.2.2.2 : ℝ) + (cp.1.2.2 : ℝ)) else a) acc := by
  induction pairs generalizing acc with
  | nil => exact le_rfl
  | cons p ps ih =>
    simp only [List.foldl_cons]
    split_ifs
    · exact (le_max_left _ _).trans (ih _)
    · exact ih acc

private lemma foldl_realizedStripHeight_le (pairs : List ((ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ)))
    (acc B : ℝ) (hacc : acc ≤ B)
    (hB : ∀ cp ∈ pairs, 0 < cp.1.1 → 0 < cp.1.2.1 → 0 < cp.1.2.2 →
      (cp.2.2.2 : ℝ) + (cp.1.2.2 : ℝ) ≤ B) :
    pairs.foldl
      (fun a cp => if 0 < cp.1.1 ∧ 0 < cp.1.2.1 ∧ 0 < cp.1.2.2 then
        max a ((cp.2.2.2 : ℝ) + (cp.1.2.2 : ℝ)) else a) acc ≤ B := by
  induction pairs generalizing acc with
  | nil => exact hacc
  | cons p ps ih =>
    simp only [List.foldl_cons]
    split_ifs with hact
    · exact ih _ (max_le hacc (hB p List.mem_cons_self hact.1 hact.2.1 hact.2.2))
        (fun cp hcp => hB cp (List.mem_cons_of_mem _ hcp))
    · exact ih acc hacc (fun cp hcp => hB cp (List.mem_cons_of_mem _ hcp))

private lemma le_foldl_realizedStripHeight_of_mem (pairs : List ((ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ)))
    (acc : ℝ) {cp : (ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ)} (hmem : cp ∈ pairs)
    (h1 : 0 < cp.1.1) (h2 : 0 < cp.1.2.1) (h3 : 0 < cp.1.2.2) :
    (cp.2.2.2 : ℝ) + (cp.1.2.2 : ℝ) ≤ pairs.foldl
      (fun a p => if 0 < p.1.1 ∧ 0 < p.1.2.1 ∧ 0 < p.1.2.2 then
        max a ((p.2.2.2 : ℝ) + (p.1.2.2 : ℝ)) else a) acc := by
  induction pairs generalizing acc with
  | nil => simp at hmem
  | cons p ps ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · simp only [h1, h2, h3, and_self, ↓reduceIte]
      exact (le_max_right _ _).trans (foldl_realizedStripHeight_ge_init ps _)
    · exact ih _ hmem'

/-- Nonnegativity of `realizedStripHeight`. -/
theorem realizedStripHeight_nonneg (L P : List (ℚ × ℚ × ℚ)) :
    0 ≤ realizedStripHeight L P :=
  foldl_realizedStripHeight_ge_init (List.zip L P) 0

/-- Upper-bound characterization of `realizedStripHeight`. -/
theorem realizedStripHeight_le_iff (L P : List (ℚ × ℚ × ℚ)) {B : ℝ} (hB0 : 0 ≤ B) :
    realizedStripHeight L P ≤ B ↔
      ∀ (k : ℕ) (hkL : k < L.length) (hkP : k < P.length),
        0 < L[k].1 → 0 < L[k].2.1 → 0 < L[k].2.2 →
          (P[k].2.2 : ℝ) + (L[k].2.2 : ℝ) ≤ B := by
  constructor
  · intro hle k hkL hkP h1 h2 h3
    have hmem : (L[k], P[k]) ∈ List.zip L P := by
      have hk : k < (List.zip L P).length := by simp [hkL, hkP]
      have hget : (List.zip L P)[k] = (L[k], P[k]) := List.getElem_zip
      rw [← hget]
      exact List.getElem_mem hk
    exact (le_foldl_realizedStripHeight_of_mem (List.zip L P) 0 hmem h1 h2 h3).trans hle
  · intro hbound
    refine foldl_realizedStripHeight_le (List.zip L P) 0 B hB0 fun cp hcp h1 h2 h3 => ?_
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hcp
    have hkL : k < L.length := lt_of_lt_of_le hk (by simp)
    have hkP : k < P.length := lt_of_lt_of_le hk (by simp)
    have hzip : (List.zip L P)[k] = (L[k], P[k]) := List.getElem_zip
    rw [hzip] at hget
    rw [← hget] at h1 h2 h3 ⊢
    exact hbound k hkL hkP h1 h2 h3

/-- Basic properties of valid strip instances: every index is active, `0 ≤ OPT_3DSP(L) ≤
∑ h_k ≤ |L| * hmax`, and every valid strip packing output has height at least `OPT_3DSP(L)`. -/
theorem stripInstance_props {L : List (ℚ × ℚ × ℚ)} {hmax : ℝ}
    (hvalid : IsStripInstance L hmax) :
    (∀ k : Fin L.length, k ∈ activeSet (instW L) (instD L) (instH L)) ∧
    0 ≤ optStripPackingHeightList L ∧
    optStripPackingHeightList L ≤ (∑ k : Fin L.length, instH L k) ∧
    (∑ k : Fin L.length, instH L k) ≤ (L.length : ℝ) * hmax ∧
    (∀ P, IsStripPacking L P → optStripPackingHeightList L ≤ realizedStripHeight L P) := by
  have hact : ∀ k : Fin L.length, k ∈ activeSet (instW L) (instD L) (instH L) := fun k => by
    have hk := hvalid.2 L[k] (List.getElem_mem k.isLt)
    exact ⟨hk.1, hk.2.2.1, hk.2.2.2.2.1⟩
  have hWD : ∀ k ∈ activeSet (instW L) (instD L) (instH L), instW L k ≤ 1 ∧ instD L k ≤ 1 :=
    fun k _ =>
      let hk := hvalid.2 L[k] (List.getElem_mem k.isLt)
      ⟨hk.2.1, hk.2.2.2.1⟩
  let eFin : Fin (Fintype.card (Fin L.length)) ≃ Fin L.length :=
    (Fin.castOrderIso (Fintype.card_fin L.length)).toEquiv
  have hstack := isCuboidPacking_verticalStack (instW L) (instD L) (instH L)
    zero_le_one zero_le_one hWD eFin
  have hsum_act : (∑ k ∈ activeFinset (instW L) (instD L) (instH L), instH L k) =
      ∑ k : Fin L.length, instH L k := by
    classical
    have hsub : activeFinset (instW L) (instD L) (instH L) = Finset.univ := by
      ext k; simpa using hact k
    rw [hsub]
  have hopt_le : optStripPackingHeightList L ≤ ∑ k : Fin L.length, instH L k := by
    rw [← hsum_act]
    exact optStripPackingHeight_le_of_admits ⟨_, _, _, hstack⟩
  have hsum_le : (∑ k : Fin L.length, instH L k) ≤ (L.length : ℝ) * hmax := by
    calc (∑ k : Fin L.length, instH L k)
        ≤ ∑ _k : Fin L.length, hmax := Finset.sum_le_sum fun k _ =>
          (hvalid.2 L[k] (List.getElem_mem k.isLt)).2.2.2.2.2
      _ = (L.length : ℝ) * hmax := by simp
  refine ⟨hact, optStripPackingHeight_nonneg _ _ _, hopt_le, hsum_le, fun P hP => ?_⟩
  exact optStripPackingHeight_le_of_admits ⟨packX P, packY P, packZ P, hP.2⟩

/-- Single step of the vertical-stacking scan on rational cuboids. -/
@[expose] def stackStep (st : ℚ × List (ℚ × ℚ × ℚ)) (c : ℚ × ℚ × ℚ) :
    ℚ × List (ℚ × ℚ × ℚ) :=
  (if decide (0 < c.1) && decide (0 < c.2.1) && decide (0 < c.2.2) then st.1 + c.2.2 else st.1,
    ((0 : ℚ), (0 : ℚ), st.1) :: st.2)

/-- Deterministic linear-scan vertical-stacking algorithm `A_stack`. -/
@[expose] def stackAlgo (L : List (ℚ × ℚ × ℚ)) : List (ℚ × ℚ × ℚ) :=
  (L.foldl stackStep (0, [])).2.reverse

section StackAlgoPolyTime

open Turing.MultiTapeTM ComputableInPolyTime

private lemma rat_add_den_le (a b : ℚ) : (a + b).den ≤ a.den * b.den := by
  have hdvd : (a + b).den ∣ a.den * b.den :=
    Int.natCast_dvd_natCast.mp (by simpa [Rat.add_def', Rat.mkRat_eq_divInt] using Rat.den_dvd _ _)
  exact Nat.le_of_dvd (Nat.mul_pos a.den_pos b.den_pos) hdvd

private lemma rat_abs_eq_div (q : ℚ) : |q| = (q.num.natAbs : ℚ) / (q.den : ℚ) := by
  nth_rw 1 [← Rat.num_div_den q]
  rw [abs_div, Nat.abs_cast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private lemma length_encRat_foldl_add_le (l : List ℚ) :
    (encRat (l.foldl (· + ·) 0)).length ≤ 7 * (encList encRat l).length + 6 := by
  have hbounds : ∀ (xs : List ℚ),
      (xs.foldl (· + ·) 0).den ≤ 2 ^ (encList encRat xs).length ∧
      (xs.foldl (· + ·) 0).num.natAbs ≤
        (xs.foldl (· + ·) 0).den * (xs.map fun q => q.num.natAbs).sum := by
    intro xs
    have hsum_eq :
        ∀ (ys : List ℚ) (acc : ℚ), ys.foldl (· + ·) acc = acc + ys.foldl (· + ·) 0 := by
      intro ys
      induction ys with
      | nil => intro acc; simp
      | cons y ys ih =>
          intro acc
          simp only [List.foldl_cons, zero_add]
          rw [ih (acc + y), ih y, add_assoc]
    induction xs with
    | nil => simp
    | cons x xs ih =>
        obtain ⟨hden_xs, hnum_xs⟩ := ih
        have hstep : (x :: xs).foldl (· + ·) 0 = x + xs.foldl (· + ·) 0 := by
          rw [List.foldl_cons, zero_add, hsum_eq]
        rw [hstep]
        set S := xs.foldl (· + ·) 0
        constructor
        · have h1 := rat_add_den_le x S
          have h2 : x.den < 2 ^ (encRat x).length := den_lt_two_pow_length_encRat x
          have h3 : x.den * S.den ≤ 2 ^ (encRat x).length * 2 ^ (encList encRat xs).length :=
            Nat.mul_le_mul h2.le hden_xs
          have h4 : (encRat x).length + (encList encRat xs).length ≤
              (encList encRat (x :: xs)).length := by
            simp only [encList_cons, List.length_append, length_frame]; omega
          calc (x + S).den ≤ x.den * S.den := h1
            _ ≤ 2 ^ ((encRat x).length + (encList encRat xs).length) := by rw [pow_add]; exact h3
            _ ≤ 2 ^ (encList encRat (x :: xs)).length := Nat.pow_le_pow_right (by omega) h4
        · have hrat_le : (|(x + S : ℚ)| : ℚ) ≤ |x| + |S| := abs_add_le x S
          have hx_le : |x| ≤ (x.num.natAbs : ℚ) := by
            rw [rat_abs_eq_div]
            exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast x.den_pos)
          have hS_le : |S| ≤ (((xs.map fun q => q.num.natAbs).sum : ℕ) : ℚ) := by
            rw [rat_abs_eq_div, div_le_iff₀ (by exact_mod_cast S.den_pos)]
            have hmul : (S.num.natAbs : ℚ) ≤
                ((S.den * (xs.map fun q => q.num.natAbs).sum : ℕ) : ℚ) := by
              exact_mod_cast hnum_xs
            rw [Nat.cast_mul] at hmul
            linarith
          have htot :
              |(x + S : ℚ)| ≤
                ((x.num.natAbs + (xs.map fun q => q.num.natAbs).sum : ℕ) : ℚ) := by
            rw [Nat.cast_add]; linarith
          rw [rat_abs_eq_div, div_le_iff₀ (by exact_mod_cast (x + S).den_pos)] at htot
          have : ((x + S).num.natAbs : ℚ) ≤
              ((x + S).den * (x.num.natAbs + (xs.map fun q => q.num.natAbs).sum) : ℕ) := by
            rw [Nat.cast_mul, mul_comm]; exact htot
          exact_mod_cast this
  obtain ⟨hden, hnum⟩ := hbounds l
  set L := (encList encRat l).length
  have hsum_num : (l.map fun q => q.num.natAbs).sum ≤ 2 ^ (2 * L) := by
    have heach : ∀ q ∈ l, q.num.natAbs ≤ 2 ^ L := fun q hq => by
      have h1 := natAbs_num_lt_two_pow_length_encRat q
      have h2 := SizedListEncoding.length_elem_le (encA := encRat) (encL := encList encRat) l q hq
      exact h1.le.trans (Nat.pow_le_pow_right (by omega) h2)
    have hlen : l.length ≤ L :=
      SizedListEncoding.length_le (encA := encRat) (encL := encList encRat) l
    calc (l.map fun q => q.num.natAbs).sum
        ≤ l.length * 2 ^ L := by
          simpa [smul_eq_mul] using List.sum_le_length_nsmul (l.map fun q => q.num.natAbs) (2 ^ L)
            (fun n hn => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hn; exact heach q hq)
      _ ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul_right _ (hlen.trans (Nat.lt_two_pow_self.le))
      _ = 2 ^ (2 * L) := by rw [← pow_add, two_mul]
  have hnum_pow : (l.foldl (· + ·) 0).num.natAbs ≤ 2 ^ (3 * L) := by
    calc (l.foldl (· + ·) 0).num.natAbs
        ≤ (l.foldl (· + ·) 0).den * (l.map fun q => q.num.natAbs).sum := hnum
      _ ≤ 2 ^ L * 2 ^ (2 * L) := Nat.mul_le_mul hden hsum_num
      _ = 2 ^ (3 * L) := by rw [← pow_add]; congr 1; omega
  have hsz_den : (l.foldl (· + ·) 0).den.size ≤ L + 1 :=
    Nat.size_le.mpr (hden.trans_lt (Nat.pow_lt_pow_right (by omega) (by omega)))
  have hsz_num : (l.foldl (· + ·) 0).num.natAbs.size ≤ 3 * L + 1 :=
    Nat.size_le.mpr (hnum_pow.trans_lt (Nat.pow_lt_pow_right (by omega) (by omega)))
  rw [length_encRat]
  omega

private lemma length_encList_rat_map_le (xs : List (ℚ × ℚ × ℚ)) :
    (encList encRat (xs.map fun c =>
      if decide (0 < c.1) && decide (0 < c.2.1) && decide (0 < c.2.2) then c.2.2 else 0)).length ≤
      (encList encodeCuboid xs).length + 12 * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, encList_cons, List.length_append, length_frame, length_encPair,
      List.length_cons]
    split_ifs
    · omega
    · have h0 : (encRat 0).length ≤ 6 := by decide
      omega

private lemma length_encList_prefix_le {α : Type*} (enc : α ↪ List Bool) :
    ∀ {xs ys : List α}, xs <+: ys → (encList enc xs).length ≤ (encList enc ys).length := by
  intro xs ys hpre
  obtain ⟨zs, rfl⟩ := hpre
  simp

private lemma length_encPlacement3D_zero_zero (z : ℚ) :
    (encodePlacement3D (0, 0, z)).length ≤ 2 * (encRat z).length + 30 := by
  simp only [length_encPair]
  have h0 : (encRat 0).length ≤ 6 := by decide
  omega

private lemma stackStep_computable :
    ComputableInPolyTime (fun p : (ℚ × List (ℚ × ℚ × ℚ)) × (ℚ × ℚ × ℚ) => stackStep p.1 p.2)
      (encPair (encPair encRat encodeStripPacking) encodeCuboid)
      (encPair encRat encodeStripPacking) := by
  have h0 : ComputableInPolyTime (fun _ : (ℚ × List (ℚ × ℚ × ℚ)) × (ℚ × ℚ × ℚ) => (0 : ℚ))
      (encPair (encPair encRat encodeStripPacking) encodeCuboid) encRat := const 0
  have h1 : ComputableInPolyTime (fun p : (ℚ × List (ℚ × ℚ × ℚ)) × (ℚ × ℚ × ℚ) => p.2.1)
      (encPair (encPair encRat encodeStripPacking) encodeCuboid) encRat :=
    (fst encRat (encPair encRat encRat)).comp (snd _ _)
  have h2 : ComputableInPolyTime (fun p : (ℚ × List (ℚ × ℚ × ℚ)) × (ℚ × ℚ × ℚ) => p.2.2.1)
      (encPair (encPair encRat encodeStripPacking) encodeCuboid) encRat :=
    (fst encRat encRat).comp ((snd encRat (encPair encRat encRat)).comp (snd _ _))
  have h3 : ComputableInPolyTime (fun p : (ℚ × List (ℚ × ℚ × ℚ)) × (ℚ × ℚ × ℚ) => p.2.2.2)
      (encPair (encPair encRat encodeStripPacking) encodeCuboid) encRat :=
    (snd encRat encRat).comp ((snd encRat (encPair encRat encRat)).comp (snd _ _))
  have hst1 : ComputableInPolyTime (fun p : (ℚ × List (ℚ × ℚ × ℚ)) × (ℚ × ℚ × ℚ) => p.1.1)
      (encPair (encPair encRat encodeStripPacking) encodeCuboid) encRat :=
    (fst encRat encodeStripPacking).comp (fst _ _)
  have hst2 : ComputableInPolyTime (fun p : (ℚ × List (ℚ × ℚ × ℚ)) × (ℚ × ℚ × ℚ) => p.1.2)
      (encPair (encPair encRat encodeStripPacking) encodeCuboid) encodeStripPacking :=
    (snd encRat encodeStripPacking).comp (fst _ _)
  have hc1 := rat_lt' h0 h1
  have hc2 := rat_lt' h0 h2
  have hc3 := rat_lt' h0 h3
  have hcond := bool_and' (bool_and' hc1 hc2) hc3
  have hznew := ite hcond (rat_add' hst1 h3) hst1
  have hpt := h0.prod (h0.prod hst1)
  have hlist := (cons encodePlacement3D).comp (hpt.prod hst2)
  dsimp only [stackStep]
  exact hznew.prod hlist

/-- Polynomial-time computability of the vertical-stacking algorithm `stackAlgo` relative to
`(encodeStripInstance, encodeStripPacking)`. -/
theorem stackAlgo_computableInPolyTime :
    ComputableInPolyTime stackAlgo encodeStripInstance encodeStripPacking := by
  let actH : (ℚ × ℚ × ℚ) → ℚ := fun c =>
    if decide (0 < c.1) && decide (0 < c.2.1) && decide (0 < c.2.2) then c.2.2 else 0
  let inv (L : List (ℚ × ℚ × ℚ)) (consumed : List (ℚ × ℚ × ℚ))
      (st : ℚ × List (ℚ × ℚ × ℚ)) : Prop :=
    ∃ zs : List ℚ,
      (∀ z ∈ zs, ∃ pre : List (ℚ × ℚ × ℚ), pre <+: L ∧
        z = (pre.map actH).foldl (· + ·) 0) ∧
      zs.length = consumed.length ∧
      st.2 = zs.map (fun z => ((0 : ℚ), (0 : ℚ), z)) ∧
      st.1 = (consumed.map actH).foldl (· + ·) 0
  have hspec : ComputableInPolyTime (fun L : List (ℚ × ℚ × ℚ) => L.foldl stackStep (0, []))
      encodeStripInstance (encPair encRat encodeStripPacking) ∧
      ∀ L, inv L L (L.foldl stackStep (0, [])) := by
    refine foldl_spec (encA := encodeCuboid) (encB := encPair encRat encodeStripPacking)
      (encL := encodeStripInstance) id' (const (0, [])) stackStep_computable inv ?_ ?_
      (size := fun L => 2 * (91 * (encodeStripInstance L).length + 6) + 1 +
        ((encodeStripInstance L).length *
          (2 * (2 * (91 * (encodeStripInstance L).length + 6) + 30) + 1)))
      ?_ ?_
    · intro L
      exact ⟨[], fun _ h => by simp at h, rfl, rfl, rfl⟩
    · intro L consumed st val hpre ⟨zs, hzs_mem, hzs_len, hst2, hst1⟩
      refine ⟨st.1 :: zs, ?_, by simp [hzs_len], ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact ⟨consumed, (List.prefix_append consumed [val]).trans hpre, hst1⟩
        · exact hzs_mem z hz'
      · simp [stackStep, hst2]
      · simp only [stackStep, actH, List.map_append, List.map_cons, List.map_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil, hst1]
        split_ifs <;> simp
    · have hpb : Cslib.PolynomiallyBounded
          (fun n => 2 * (91 * n + 6) + 1 + n * (2 * (2 * (91 * n + 6) + 30) + 1)) := by
        fun_prop
      exact PolyBounded.of_polynomiallyBounded (fun L => (encodeStripInstance L).length) hpb
    · intro L consumed st hpre ⟨zs, hzs_mem, hzs_len, hst2, hst1⟩
      have hz_bound : ∀ z, (∃ pre : List (ℚ × ℚ × ℚ), pre <+: L ∧
          z = (pre.map actH).foldl (· + ·) 0) →
          (encRat z).length ≤ 91 * (encodeStripInstance L).length + 6 := by
        rintro z ⟨pre, hpreL, rfl⟩
        have h1 := length_encRat_foldl_add_le (pre.map actH)
        dsimp only [actH] at h1 ⊢
        have h2 := length_encList_rat_map_le pre
        have h3 : pre.length ≤ (encList encodeCuboid pre).length :=
          SizedListEncoding.length_le (encA := encodeCuboid) (encL := encodeStripInstance) pre
        have h4 : (encList encodeCuboid pre).length ≤ (encodeStripInstance L).length :=
          length_encList_prefix_le encodeCuboid hpreL
        omega
      have hst1_bound : (encRat st.1).length ≤ 91 * (encodeStripInstance L).length + 6 :=
        hz_bound st.1 ⟨consumed, hpre, hst1⟩
      have hzs_len_le : zs.length ≤ (encodeStripInstance L).length := by
        rw [hzs_len]
        exact (hpre.length_le).trans
          (SizedListEncoding.length_le (encA := encodeCuboid) (encL := encodeStripInstance) L)
      have hlist_bound : (encodeStripPacking st.2).length ≤
          (encodeStripInstance L).length *
            (2 * (2 * (91 * (encodeStripInstance L).length + 6) + 30) + 1) := by
        rw [hst2]
        have hflat : ∀ (ws : List ℚ),
            (∀ z ∈ ws, (encRat z).length ≤ 91 * (encodeStripInstance L).length + 6) →
            (encList encodePlacement3D (ws.map fun z => ((0 : ℚ), (0 : ℚ), z))).length ≤
              ws.length * (2 * (2 * (91 * (encodeStripInstance L).length + 6) + 30) + 1) := by
          intro ws hws
          induction ws with
          | nil => simp
          | cons w ws ih =>
            simp only [List.map_cons, encList_cons, List.length_append, length_frame,
              List.length_cons]
            have hw1 := hws w List.mem_cons_self
            have hw2 := length_encPlacement3D_zero_zero w
            have ih' := ih (fun z hz => hws z (List.mem_cons_of_mem _ hz))
            have hmul :
                (ws.length + 1) *
                  (2 * (2 * (91 * (encodeStripInstance L).length + 6) + 30) + 1) =
                ws.length *
                  (2 * (2 * (91 * (encodeStripInstance L).length + 6) + 30) + 1) +
                (2 * (2 * (91 * (encodeStripInstance L).length + 6) + 30) + 1) :=
              Nat.succ_mul _ _
            omega
        exact (hflat zs (fun z hz => hz_bound z (hzs_mem z hz))).trans
          (Nat.mul_le_mul_right _ hzs_len_le)
      simp only [length_encPair]
      omega
  have hsnd : ComputableInPolyTime (fun L : List (ℚ × ℚ × ℚ) => (L.foldl stackStep (0, [])).2)
      encodeStripInstance encodeStripPacking :=
    (snd encRat encodeStripPacking).comp hspec.1
  exact (listReverse encodePlacement3D).comp hsnd

end StackAlgoPolyTime

private lemma stackAlgo_foldl_eq (L : List (ℚ × ℚ × ℚ)) (z₀ : ℚ) (acc : List (ℚ × ℚ × ℚ)) :
    let res := L.foldl stackStep (z₀, acc)
    res.1 = z₀ + ((L.map fun c =>
      if decide (0 < c.1) && decide (0 < c.2.1) && decide (0 < c.2.2)
      then c.2.2 else 0).sum) ∧
    res.2.reverse = acc.reverse ++ (List.finRange L.length).map fun k =>
      ((0 : ℚ), (0 : ℚ), z₀ + ((L.take k.val).map fun c =>
        if decide (0 < c.1) && decide (0 < c.2.1) && decide (0 < c.2.2)
        then c.2.2 else 0).sum) := by
  induction L generalizing z₀ acc with
  | nil => simp [List.finRange_zero]
  | cons c cs ih =>
    simp only [List.foldl_cons, stackStep, List.map_cons, List.sum_cons, List.length_cons,
      List.finRange_succ]
    have hrec := ih
      (if decide (0 < c.1) && decide (0 < c.2.1) && decide (0 < c.2.2) then z₀ + c.2.2 else z₀)
      (((0 : ℚ), (0 : ℚ), z₀) :: acc)
    refine ⟨?_, ?_⟩
    · rw [hrec.1]
      split_ifs <;> simp [add_assoc]
    · rw [hrec.2, List.reverse_cons, List.append_assoc, List.singleton_append]
      congr 1
      simp only [List.map_map, Function.comp_def, Fin.val_zero, List.take_zero,
        List.map_nil, List.sum_nil, add_zero]
      congr 1
      apply List.map_congr_left
      intro k _
      simp only [Fin.val_succ, List.take_succ_cons, List.map_cons, List.sum_cons]
      split_ifs <;> simp [add_assoc]

/-- Exact specification of `stackAlgo` on valid strip instances: `stackAlgo L` is a valid strip
packing output with `realizedStripHeight L (stackAlgo L) = ∑ k, instH L k ≤ |L| * hmax`, and when
`|L| ≤ 1` it matches `optStripPackingHeightList L`. -/
theorem stackAlgo_valid {L : List (ℚ × ℚ × ℚ)} {hmax : ℝ}
    (hvalid : IsStripInstance L hmax) :
    IsStripPacking L (stackAlgo L) ∧
    realizedStripHeight L (stackAlgo L) = (∑ k : Fin L.length, instH L k) ∧
    (∑ k : Fin L.length, instH L k) ≤ (L.length : ℝ) * hmax ∧
    (L.length ≤ 1 → realizedStripHeight L (stackAlgo L) = optStripPackingHeightList L) := by
  classical
  have hspec := stackAlgo_foldl_eq L 0 []
  have hstack_eq : stackAlgo L = (List.finRange L.length).map fun k =>
      ((0 : ℚ), (0 : ℚ), ((L.take k.val).map fun c =>
        if decide (0 < c.1) && decide (0 < c.2.1) && decide (0 < c.2.2)
        then c.2.2 else 0).sum) := by
    simpa [stackAlgo] using hspec.2
  have hlen : (stackAlgo L).length = L.length := by
    rw [hstack_eq, List.length_map, List.length_finRange]
  have hprops := stripInstance_props hvalid
  have hact := hprops.1
  have hsum_cast : ∀ r ≤ L.length,
      (((((L.take r).map fun c =>
        if decide (0 < c.1) && decide (0 < c.2.1) && decide (0 < c.2.2)
        then c.2.2 else (0 : ℚ))).sum : ℚ) : ℝ) =
      ∑ j : Fin L.length,
        if j.val < r ∧ j ∈ activeSet (instW L) (instD L) (instH L)
        then instH L j else 0 := by
    intro r hr
    have hact_take : ∀ c ∈ L.take r,
        (if decide (0 < c.1) && decide (0 < c.2.1) && decide (0 < c.2.2)
          then c.2.2 else (0 : ℚ)) = c.2.2 := by
      intro c hc
      have hvc := hvalid.2 c (List.mem_of_mem_take hc)
      have h1 : 0 < c.1 := by exact_mod_cast hvc.1
      have h2 : 0 < c.2.1 := by exact_mod_cast hvc.2.2.1
      have h3 : 0 < c.2.2 := by exact_mod_cast hvc.2.2.2.2.1
      simp [h1, h2, h3]
    have htake_eq : L.take r =
        (List.finRange r).map (fun j : Fin r => L[j.val]'(lt_of_lt_of_le j.isLt hr)) := by
      apply List.ext_getElem <;> simp [min_eq_left hr]
    rw [List.map_congr_left hact_take, htake_eq, List.map_map, Function.comp_def,
      ← Fin.sum_univ_def, Rat.cast_sum]
    have hrhs :
        (∑ j : Fin L.length,
          if j.val < r ∧ j ∈ activeSet (instW L) (instD L) (instH L)
          then instH L j else 0) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin L.length => j.val < r), instH L j := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd h1.1 h2
      · exact absurd ⟨h2, hact j⟩ h1
      · rfl
    rw [hrhs]
    refine Finset.sum_bij (fun j _ => ⟨j.val, lt_of_lt_of_le j.isLt hr⟩) ?_ ?_ ?_ ?_
    · intro j _
      simp [j.isLt]
    · intro j₁ _ j₂ _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro j hj
      rw [Finset.mem_filter] at hj
      exact ⟨⟨j.val, hj.2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro j _
      rfl
  let eFin : Fin (Fintype.card (Fin L.length)) ≃ Fin L.length :=
    (Fin.castOrderIso (Fintype.card_fin L.length)).toEquiv
  have hz_eq : packZ (stackAlgo L) = verticalStackZ (instW L) (instD L) (instH L) eFin := by
    ext k
    have hk : k.val < (stackAlgo L).length := by rw [hlen]; exact k.isLt
    simp only [packZ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    simp only [hstack_eq, List.getElem_map, List.getElem_finRange]
    refine (hsum_cast k.val k.isLt.le).trans ?_
    rw [verticalStackZ]
    exact (Fintype.sum_equiv eFin
      (fun j => if j.val < (eFin.symm k).val ∧ eFin j ∈ activeSet (instW L) (instD L) (instH L)
        then instH L (eFin j) else 0)
      (fun j => if j.val < k.val ∧ j ∈ activeSet (instW L) (instD L) (instH L)
        then instH L j else 0)
      fun j => by simp [eFin]).symm
  have hxy_eq :
      packX (stackAlgo L) = (fun _ : Fin L.length => (0 : ℝ)) ∧
      packY (stackAlgo L) = (fun _ : Fin L.length => (0 : ℝ)) := by
    constructor <;> ext k <;>
    · have hk : k.val < (stackAlgo L).length := by rw [hlen]; exact k.isLt
      simp only [packX, packY, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
        Option.getD_some]
      simp [hstack_eq]
  have hrealized : realizedStripHeight L (stackAlgo L) = ∑ k : Fin L.length, instH L k := by
    have hsum_nonneg : 0 ≤ ∑ k : Fin L.length, instH L k :=
      Finset.sum_nonneg fun k _ => (hact k).2.2.le
    refine le_antisymm ?_ ?_
    · rw [realizedStripHeight_le_iff _ _ hsum_nonneg]
      intro k hkL hkP _ _ _
      have hz_k : ((stackAlgo L)[k].2.2 : ℝ) = packZ (stackAlgo L) ⟨k, hkL⟩ := by
        simp [packZ, List.getD_eq_getElem?_getD, hkP]
      rw [hz_k, hz_eq]
      have hWD : ∀ j ∈ activeSet (instW L) (instD L) (instH L),
          instW L j ≤ 1 ∧ instD L j ≤ 1 :=
        fun j _ => let hj := hvalid.2 L[j] (List.getElem_mem j.isLt); ⟨hj.2.1, hj.2.2.2.1⟩
      have hstack := isCuboidPacking_verticalStack (instW L) (instD L) (instH L)
        zero_le_one zero_le_one hWD eFin
      have hsub : activeFinset (instW L) (instD L) (instH L) = Finset.univ := by
        ext j; simpa using hact j
      have hb := (hstack.2.2.2.1 ⟨k, hkL⟩ (hact ⟨k, hkL⟩)).2.2.2.2.2
      rwa [hsub] at hb
    · by_cases hL : L.length = 0
      · have hempty : IsEmpty (Fin L.length) := ⟨fun k => by have := k.isLt; omega⟩
        rw [Finset.univ_eq_empty_iff.mpr hempty, Finset.sum_empty]
        exact realizedStripHeight_nonneg L (stackAlgo L)
      · let m := L.length - 1
        have hm_lt : m < L.length := Nat.sub_lt (Nat.pos_of_ne_zero hL) Nat.one_pos
        let klast : Fin L.length := ⟨m, hm_lt⟩
        have hmem : (L[klast.val], (stackAlgo L)[klast.val]) ∈ List.zip L (stackAlgo L) := by
          have hkzip : klast.val < (List.zip L (stackAlgo L)).length := by
            simp [hlen, klast, hm_lt]
          have hget := List.getElem_zip (l := L) (l' := stackAlgo L) (i := klast.val) (h := hkzip)
          rw [← hget]
          exact List.getElem_mem hkzip
        have hvk := hvalid.2 L[klast.val] (List.getElem_mem klast.isLt)
        have hle := le_foldl_realizedStripHeight_of_mem (List.zip L (stackAlgo L)) 0 hmem
          (by exact_mod_cast hvk.1) (by exact_mod_cast hvk.2.2.1)
          (by exact_mod_cast hvk.2.2.2.2.1)
        have hz_last : ((stackAlgo L)[klast.val].2.2 : ℝ) = packZ (stackAlgo L) klast := by
          simp [packZ, List.getD_eq_getElem?_getD, hlen, klast.isLt]
        rw [hz_last, hz_eq] at hle
        have hsum_last : verticalStackZ (instW L) (instD L) (instH L) eFin klast +
            instH L klast = ∑ j : Fin L.length, instH L j := by
          rw [verticalStackZ]
          have hrew := Fintype.sum_equiv eFin
            (fun j => if j.val < (eFin.symm klast).val ∧
              eFin j ∈ activeSet (instW L) (instD L) (instH L) then instH L (eFin j) else 0)
            (fun j => if j.val < m ∧ j ∈ activeSet (instW L) (instD L) (instH L)
              then instH L j else 0)
            fun j => by simp [eFin, klast]
          rw [hrew]
          have hsplit := Finset.add_sum_erase Finset.univ
            (fun j : Fin L.length =>
              if j.val < m ∧ j ∈ activeSet (instW L) (instD L) (instH L)
              then instH L j else 0)
            (Finset.mem_univ klast)
          rw [← hsplit]
          simp only [klast, lt_irrefl, false_and, ↓reduceIte, zero_add, add_comm]
          have hsum_erase :
              ∑ j ∈ Finset.univ.erase klast,
                (if j.val < m ∧ j ∈ activeSet (instW L) (instD L) (instH L)
                  then instH L j else 0) =
              ∑ j ∈ Finset.univ.erase klast, instH L j := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hj_ne : j ≠ klast := (Finset.mem_erase.mp hj).1
            have hj_lt : j.val < m := by
              have h1 : j.val < L.length := j.isLt
              have h2 : j.val ≠ m := fun h => hj_ne (Fin.ext h)
              omega
            simp only [hj_lt, hact j, and_self, ↓reduceIte]
          rw [hsum_erase]
          exact Finset.add_sum_erase Finset.univ (instH L) (Finset.mem_univ klast)
        rw [realizedStripHeight, ← hsum_last]
        simpa [instH] using hle
  have hWD : ∀ j ∈ activeSet (instW L) (instD L) (instH L), instW L j ≤ 1 ∧ instD L j ≤ 1 :=
    fun j _ => let hj := hvalid.2 L[j] (List.getElem_mem j.isLt); ⟨hj.2.1, hj.2.2.2.1⟩
  have hstack := isCuboidPacking_verticalStack (instW L) (instD L) (instH L)
    zero_le_one zero_le_one hWD eFin
  have hsub : activeFinset (instW L) (instD L) (instH L) = Finset.univ := by
    ext j; simpa using hact j
  have hpack : IsStripPacking L (stackAlgo L) := by
    refine ⟨hlen, ?_⟩
    rw [hxy_eq.1, hxy_eq.2, hz_eq, hrealized, ← hsub]
    exact hstack
  refine ⟨hpack, hrealized, hprops.2.2.2.1, fun hlen1 => ?_⟩
  have hcard : (activeFinset (instW L) (instD L) (instH L)).card ≤ 1 := by
    rw [hsub, Finset.card_univ, Fintype.card_fin]; exact hlen1
  have hbds := (optStripPackingHeight_bounds (instW L) (instD L) (instH L) hWD).2.2 hcard
  rw [hsub] at hbds
  rw [hrealized, ← hbds, optStripPackingHeightList]

end PaperLib.Optimization.StripPacking3D
