/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Convex.Zonotope
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.Dual

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Extreme-Point and Supporting-Hyperplane Characterizations of Zonotopes

This module develops the Minkowski segment-sum decomposition and the extreme-point and
strict-supporting-hyperplane vertex characterizations of convex polytopes and zonotopes in real
inner product spaces under standard Lean axioms:

- **Minkowski segment-sum decomposition** (`Convex.zonotope_eq_sum_convexHull_pair`,
  `Convex.zonotope_eq_sum_segment`): `zonotope s v = ∑ i ∈ s, convexHull ℝ ({0, v i} : Set E)`.
- **Strict supporting normals and polytope extreme points** (`Convex.isStrictSupportingNormal`,
  `Convex.isStrictSupportingNormal_iff_mem_extremePoints_of_isPolytope`,
  `Convex.isExposed_singleton_iff_mem_extremePoints_of_isPolytope`): in a finite-dimensional real
  inner product space, `x ∈ P` is an extreme point of a polytope `P` iff `P` admits a strict
  supporting normal at `x` (equivalently, `{x}` is an exposed face of `P`).
- **Zonotope vertex characterization** (`Convex.extremePoints_zonotope_subset_subsetSums`,
  `Convex.isStrictSupportingNormal_zonotope_sum_iff`,
  `Convex.sum_filter_isStrictSupportingNormal_zonotope_iff`,
  `Convex.sum_filter_mem_extremePoints_zonotope_iff`, `Convex.mem_extremePoints_zonotope_iff`,
  `Convex.zero_mem_extremePoints_zonotope_iff`, `Convex.sum_mem_extremePoints_zonotope_iff`):
  for nonzero generators `(v i)_{i ∈ s}`, a subset sum `∑ i ∈ t, v i` (`t ⊆ s`) is an extreme
  point of `zonotope s v` iff some `w ∈ E` satisfies `0 < ⟪w, v i⟫` on `t` and `⟪w, v i⟫ < 0` on
  `s \ t`.
- **Planar hexagon and zero-generator witnesses** (`Convex.hexagonGenerators`,
  `Convex.mem_extremePoints_zonotope_hexagonGenerators_iff`, `Convex.hexagon_zonotope_witness`,
  `Convex.zonotope_zero_generator_sharpness_witness`).
-/

public section

open Function Set Finset
open scoped Pointwise RealInnerProductSpace

namespace Convex

/-! ### Minkowski segment-sum decomposition of zonotopes -/

section MinkowskiSegmentSum

/-- Every zonotope `zonotope s v` equals the finite Minkowski sum
`∑ i ∈ s, convexHull ℝ ({0, v i} : Set E)` of two-point convex hulls. -/
theorem zonotope_eq_sum_convexHull_pair {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset ι) (v : ι → E) :
    zonotope s v = ∑ i ∈ s, convexHull ℝ ({0, v i} : Set E) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [zonotope_empty, Finset.sum_empty]; rfl
  | insert a s ha ih =>
    have hunion : zonotope (insert a s) v = zonotope {a} v + zonotope s v :=
      Finset.insert_eq a s ▸ zonotope_union (Finset.disjoint_singleton_left.mpr ha)
    rw [hunion, zonotope_singleton, ← convexHull_pair, Finset.sum_insert ha, ih]

/-- Every zonotope `zonotope s v` equals the finite Minkowski sum `∑ i ∈ s, segment ℝ 0 (v i)` of
generator segments from the origin. -/
theorem zonotope_eq_sum_segment {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset ι) (v : ι → E) :
    zonotope s v = ∑ i ∈ s, segment ℝ 0 (v i) := by
  simpa only [convexHull_pair] using zonotope_eq_sum_convexHull_pair s v

end MinkowskiSegmentSum

/-! ### Strict supporting normals and polytope extreme points -/

section StrictSupportingNormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A vector `w : E` is a **strict supporting normal** to `P : Set E` at `x : E` if `x ∈ P` and
`⟪w, y⟫ < ⟪w, x⟫` for every `y ∈ P` distinct from `x`. -/
def isStrictSupportingNormal (P : Set E) (x w : E) : Prop :=
  x ∈ P ∧ ∀ y ∈ P, y ≠ x → ⟪w, y⟫ < ⟪w, x⟫

/-- Definitional unfolding of `Convex.isStrictSupportingNormal`. -/
theorem isStrictSupportingNormal_def (P : Set E) (x w : E) :
    isStrictSupportingNormal P x w = (x ∈ P ∧ ∀ y ∈ P, y ≠ x → ⟪w, y⟫ < ⟪w, x⟫) := by rfl

/-- Characterization of `Convex.isStrictSupportingNormal`. -/
@[simp, grind =]
theorem isStrictSupportingNormal_iff {P : Set E} {x w : E} :
    isStrictSupportingNormal P x w ↔ x ∈ P ∧ ∀ y ∈ P, y ≠ x → ⟪w, y⟫ < ⟪w, x⟫ := by rfl

private lemma inner_le_of_isStrictSupportingNormal {P : Set E} {x w : E}
    (h : isStrictSupportingNormal P x w) {y : E} (hy : y ∈ P) : ⟪w, y⟫ ≤ ⟪w, x⟫ := by
  rcases eq_or_ne y x with rfl | hyx
  · exact le_rfl
  · exact (h.2 y hy hyx).le

/-- If `w` is a strict supporting normal to `P` at `x`, then `{x}` is an exposed face of `P`. -/
theorem isStrictSupportingNormal.isExposed_singleton {P : Set E} {x w : E}
    (h : isStrictSupportingNormal P x w) : IsExposed ℝ P {x} := fun _ ↦ by
  refine ⟨InnerProductSpace.toDualMap ℝ E w, Set.Subset.antisymm ?_ ?_⟩
  · rintro y rfl
    exact ⟨h.1, fun z hz ↦ by
      simpa only [InnerProductSpace.toDualMap_apply_apply] using
        inner_le_of_isStrictSupportingNormal h hz⟩
  · rintro y ⟨hyP, hmax⟩
    rw [Set.mem_singleton_iff]; by_contra hyx
    have h1 : ⟪w, x⟫ ≤ ⟪w, y⟫ := by
      simpa only [InnerProductSpace.toDualMap_apply_apply] using hmax x h.1
    exact absurd (h.2 y hyP hyx) (not_lt.mpr h1)

/-- Every point admitting a strict supporting normal to `P` is an extreme point of `P`. -/
theorem isStrictSupportingNormal.mem_extremePoints {P : Set E} {x w : E}
    (h : isStrictSupportingNormal P x w) : x ∈ P.extremePoints ℝ :=
  isExtreme_singleton.mp h.isExposed_singleton.isExtreme

private lemma notMem_convexHull_erase_of_mem_extremePoints [DecidableEq E] {S : Finset E} {x : E}
    (hx : x ∈ (convexHull ℝ (S : Set E)).extremePoints ℝ) :
    x ∉ convexHull ℝ ((S.erase x : Finset E) : Set E) := by
  intro hxQ
  obtain ⟨c, hc0, hc1, hcx⟩ := Finset.mem_convexHull'.mp hxQ
  obtain ⟨s₀, hs₀, hcs₀_ne⟩ : ∃ s₀ ∈ S.erase x, c s₀ ≠ 0 := by
    by_contra! hzero; exact one_ne_zero (hc1.symm.trans (Finset.sum_eq_zero hzero))
  have hs₀_pos : 0 < c s₀ := lt_of_le_of_ne (hc0 s₀ hs₀) hcs₀_ne.symm
  have hs₀_le : c s₀ ≤ 1 := hc1 ▸ Finset.single_le_sum hc0 hs₀
  have hsplit : c s₀ + ∑ y ∈ (S.erase x).erase s₀, c y = 1 :=
    (Finset.add_sum_erase (S.erase x) c hs₀).trans hc1
  have hvec : c s₀ • s₀ + ∑ y ∈ (S.erase x).erase s₀, c y • y = x :=
    (Finset.add_sum_erase (S.erase x) (fun y ↦ c y • y) hs₀).trans hcx
  rcases eq_or_lt_of_le hs₀_le with hcs₀_eq | hcs₀_lt
  · have hrest : ∑ y ∈ (S.erase x).erase s₀, c y = 0 := by linarith
    have hzero_rest : ∀ y ∈ (S.erase x).erase s₀, c y = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y hy ↦ hc0 y (Finset.erase_subset _ _ hy)).mp hrest
    rw [hcs₀_eq, one_smul, Finset.sum_eq_zero fun y hy ↦ by rw [hzero_rest y hy, zero_smul],
      add_zero] at hvec
    exact (Finset.mem_erase.mp hs₀).1 hvec
  · have h1m_pos : 0 < 1 - c s₀ := sub_pos.mpr hcs₀_lt
    let w : E → ℝ := fun y ↦ if y = s₀ then 0 else c y / (1 - c s₀)
    have hw0 : ∀ y ∈ S.erase x, 0 ≤ w y := fun y hy ↦ by
      dsimp only [w]; split_ifs
      · exact le_rfl
      · exact div_nonneg (hc0 y hy) h1m_pos.le
    have hws₀ : w s₀ = 0 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have hwy : ∀ y ∈ (S.erase x).erase s₀, w y = c y / (1 - c s₀) := fun y hy ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hy).1
    have hw1 : ∑ y ∈ S.erase x, w y = 1 := by
      rw [← Finset.add_sum_erase (S.erase x) w hs₀, hws₀, zero_add, Finset.sum_congr rfl hwy,
        ← Finset.sum_div, (by linarith : ∑ y ∈ (S.erase x).erase s₀, c y = 1 - c s₀),
        div_self h1m_pos.ne']
    let y₀ : E := ∑ y ∈ S.erase x, w y • y
    have hy₀P : y₀ ∈ convexHull ℝ (S : Set E) :=
      convexHull_mono (Finset.coe_subset.mpr (Finset.erase_subset _ _))
        (Finset.mem_convexHull'.mpr ⟨w, hw0, hw1, rfl⟩)
    have hs₀P : s₀ ∈ convexHull ℝ (S : Set E) :=
      subset_convexHull ℝ (S : Set E) (Finset.mem_coe.mpr (Finset.erase_subset _ _ hs₀))
    have hcombo : c s₀ • s₀ + (1 - c s₀) • y₀ = x := by
      rw [Finset.smul_sum,
        ← Finset.add_sum_erase (S.erase x) (fun y ↦ (1 - c s₀) • (w y • y)) hs₀,
        hws₀, zero_smul, smul_zero, zero_add]
      have hrest_vec : ∑ y ∈ (S.erase x).erase s₀, (1 - c s₀) • (w y • y) =
          ∑ y ∈ (S.erase x).erase s₀, c y • y := Finset.sum_congr rfl fun y hy ↦ by
        rw [hwy y hy, smul_smul, mul_div_cancel₀ _ h1m_pos.ne']
      rw [hrest_vec, hvec]
    exact (Finset.mem_erase.mp hs₀).1 ((mem_extremePoints.mp hx).2 s₀ hs₀P y₀ hy₀P
      ⟨c s₀, 1 - c s₀, hs₀_pos, h1m_pos, add_sub_cancel _ _, hcombo⟩).1

/-- In a finite-dimensional real inner product space, a point `x` of a convex polytope `P` admits
a strict supporting normal if and only if `x` is an extreme point of `P`. -/
theorem isStrictSupportingNormal_iff_mem_extremePoints_of_isPolytope
    [FiniteDimensional ℝ E] {P : Set E} (hP : IsPolytope P) {x : E} :
    (∃ w : E, isStrictSupportingNormal P x w) ↔ x ∈ P.extremePoints ℝ := by
  classical
  refine ⟨fun ⟨w, hw⟩ ↦ hw.mem_extremePoints, fun hx ↦ ?_⟩
  obtain ⟨S, rfl⟩ := isPolytope_iff.mp hP
  have hxS : x ∈ S := Finset.mem_coe.mp (extremePoints_convexHull_subset hx)
  let Q : Set E := convexHull ℝ ((S.erase x : Finset E) : Set E)
  have hQ_closed : IsClosed Q := (S.erase x).finite_toSet.isCompact_convexHull ℝ |>.isClosed
  obtain ⟨f, u, v, hfx, huv, hfQ⟩ :=
    geometric_hahn_banach_compact_closed (convex_singleton x) isCompact_singleton
      (convex_convexHull ℝ _) hQ_closed
      (disjoint_singleton_left.mpr (notMem_convexHull_erase_of_mem_extremePoints hx))
  let w : E := -((InnerProductSpace.toDual ℝ E).symm f)
  have hwQ : ∀ q ∈ Q, ⟪w, q⟫ < ⟪w, x⟫ := fun q hq ↦ by
    have h1 : f x < u := hfx x (Set.mem_singleton x)
    have h2 : v < f q := hfQ q hq
    simp only [w, inner_neg_left, InnerProductSpace.toDual_symm_apply]; linarith
  refine ⟨w, hx.1, fun y hy hyx ↦ ?_⟩
  by_cases hne : (S.erase x).Nonempty
  · have hy_join : y ∈ convexJoin ℝ {x} Q := by
      rwa [← Finset.insert_erase hxS, Finset.coe_insert,
        convexHull_insert (Finset.coe_nonempty.mpr hne)] at hy
    rw [convexJoin_singleton_left, Set.mem_iUnion₂] at hy_join
    obtain ⟨q, hqQ, hyseg⟩ := hy_join
    rw [segment_eq_image] at hyseg
    obtain ⟨t, ⟨ht0, _⟩, rfl⟩ := hyseg
    have ht_pos : 0 < t := lt_of_le_of_ne ht0 fun h0 ↦ hyx (by simp [← h0])
    have hlt : ⟪w, q⟫ < ⟪w, x⟫ := hwQ q hqQ
    rw [inner_add_right, inner_smul_right, inner_smul_right]; nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hS : S = {x} := by simpa [hne] using (Finset.insert_erase hxS).symm
    exact absurd (by simpa [hS, convexHull_singleton] using hy) hyx

/-- In a finite-dimensional real inner product space, `{x}` is an exposed face of a convex
polytope `P` if and only if `x` is an extreme point of `P`. -/
theorem isExposed_singleton_iff_mem_extremePoints_of_isPolytope
    [FiniteDimensional ℝ E] {P : Set E} (hP : IsPolytope P) {x : E} :
    IsExposed ℝ P {x} ↔ x ∈ P.extremePoints ℝ := by
  refine ⟨fun hexp ↦ hexp.isExtreme.mem_extremePoints, fun hx ↦ ?_⟩
  obtain ⟨w, hw⟩ := (isStrictSupportingNormal_iff_mem_extremePoints_of_isPolytope hP).mpr hx
  exact hw.isExposed_singleton

end StrictSupportingNormal

/-! ### Extreme points and strict supporting normals of zonotopes -/

section ZonotopeVertices

/-- Every extreme point of a zonotope `zonotope s v` is a zero–one subset sum in
`subsetSums s v`. -/
theorem extremePoints_zonotope_subset_subsetSums {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset ι) (v : ι → E) :
    (zonotope s v).extremePoints ℝ ⊆ subsetSums s v := by
  rw [zonotope_eq_convexHull_subsetSums]; exact extremePoints_convexHull_subset

/-- For nonzero generators `(v i)_{i ∈ s}` and `t ⊆ s`, a vector `w` is a strict supporting
normal to `zonotope s v` at `∑ i ∈ t, v i` if and only if `0 < ⟪w, v i⟫` for all `i ∈ t` and
`⟪w, v i⟫ < 0` for all `i ∈ s \ t`. -/
theorem isStrictSupportingNormal_zonotope_sum_iff {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [DecidableEq ι] (s : Finset ι) (v : ι → E)
    (hv : ∀ i ∈ s, v i ≠ 0) {t : Finset ι} (ht : t ⊆ s) (w : E) :
    isStrictSupportingNormal (zonotope s v) (∑ i ∈ t, v i) w ↔
      (∀ i ∈ t, 0 < ⟪w, v i⟫) ∧ (∀ i ∈ s \ t, ⟪w, v i⟫ < 0) := by
  rw [isStrictSupportingNormal_iff]
  constructor
  · rintro ⟨_, hlt⟩
    refine ⟨fun i hit ↦ ?_, fun i hist ↦ ?_⟩
    · let y : E := ∑ j ∈ t.erase i, v j
      have hyZ : y ∈ zonotope s v :=
        subsetSums_subset_zonotope s v ⟨t.erase i, (Finset.erase_subset i t).trans ht, rfl⟩
      have hy_eq : y = (∑ j ∈ t, v j) - v i :=
        eq_sub_of_add_eq (Finset.sum_erase_add t v hit)
      have hy_ne : y ≠ ∑ j ∈ t, v j := fun heq ↦
        hv i (ht hit) (sub_eq_self.mp (hy_eq ▸ heq))
      have hinner := hlt y hyZ hy_ne
      rw [hy_eq, inner_sub_right] at hinner; linarith
    · obtain ⟨his, hit⟩ := Finset.mem_sdiff.mp hist
      let y : E := ∑ j ∈ insert i t, v j
      have hyZ : y ∈ zonotope s v :=
        subsetSums_subset_zonotope s v ⟨insert i t, Finset.insert_subset_iff.mpr ⟨his, ht⟩, rfl⟩
      have hy_eq : y = (∑ j ∈ t, v j) + v i := (Finset.sum_insert hit).trans (add_comm _ _)
      have hy_ne : y ≠ ∑ j ∈ t, v j := fun heq ↦ hv i his (add_eq_left.mp (hy_eq ▸ heq))
      have hinner := hlt y hyZ hy_ne
      rw [hy_eq, inner_add_right] at hinner; linarith
  · rintro ⟨hpos, hneg⟩
    refine ⟨subsetSums_subset_zonotope s v ⟨t, ht, rfl⟩, fun y hyZ hy_ne ↦ ?_⟩
    obtain ⟨c, hc, rfl⟩ := mem_zonotope_iff.mp hyZ
    have hdiff : ⟪w, ∑ i ∈ t, v i⟫ - ⟪w, ∑ i ∈ s, c i • v i⟫ =
        (∑ i ∈ t, (1 - c i) * ⟪w, v i⟫) + ∑ i ∈ s \ t, c i * (-⟪w, v i⟫) := by
      rw [inner_sum, inner_sum]; simp_rw [inner_smul_right]
      rw [← Finset.sum_sdiff ht (f := fun i ↦ c i * ⟪w, v i⟫)]
      have h1 : (∑ i ∈ t, ⟪w, v i⟫) - ∑ i ∈ t, c i * ⟪w, v i⟫ =
          ∑ i ∈ t, (1 - c i) * ⟪w, v i⟫ := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ (one_sub_mul (c i) ⟪w, v i⟫).symm
      have h2 : -(∑ i ∈ s \ t, c i * ⟪w, v i⟫) = ∑ i ∈ s \ t, c i * (-⟪w, v i⟫) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ (mul_neg (c i) ⟪w, v i⟫).symm
      linarith
    have hnn₁ : ∀ i ∈ t, 0 ≤ (1 - c i) * ⟪w, v i⟫ := fun i hit ↦
      mul_nonneg (sub_nonneg.mpr (hc i (ht hit)).2) (hpos i hit).le
    have hnn₂ : ∀ i ∈ s \ t, 0 ≤ c i * (-⟪w, v i⟫) := fun i hist ↦
      mul_nonneg (hc i (Finset.sdiff_subset hist)).1 (neg_nonneg.mpr (hneg i hist).le)
    have hnonneg₁ : 0 ≤ ∑ i ∈ t, (1 - c i) * ⟪w, v i⟫ := Finset.sum_nonneg hnn₁
    have hnonneg₂ : 0 ≤ ∑ i ∈ s \ t, c i * (-⟪w, v i⟫) := Finset.sum_nonneg hnn₂
    by_contra! hle
    have hsum_zero₁ : ∑ i ∈ t, (1 - c i) * ⟪w, v i⟫ = 0 := by linarith
    have hsum_zero₂ : ∑ i ∈ s \ t, c i * (-⟪w, v i⟫) = 0 := by linarith
    have hc_one : ∀ i ∈ t, c i = 1 := fun i hit ↦ by
      rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnn₁).mp hsum_zero₁ i hit) with
        h1c | hwv
      · linarith
      · exact absurd hwv (hpos i hit).ne'
    have hc_zero : ∀ i ∈ s \ t, c i = 0 := fun i hist ↦ by
      rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnn₂).mp hsum_zero₂ i hist) with
        hci | hwv
      · exact hci
      · exact absurd (neg_eq_zero.mp hwv) (hneg i hist).ne
    apply hy_ne
    rw [← Finset.sum_sdiff ht (f := fun i ↦ c i • v i),
      Finset.sum_eq_zero fun i hist ↦ by rw [hc_zero i hist, zero_smul], zero_add]
    exact Finset.sum_congr rfl fun i hit ↦ by rw [hc_one i hit, one_smul]

/-- For nonzero generators `(v i)_{i ∈ s}` and `t ⊆ s`, `zonotope s v` admits a strict supporting
normal at `∑ i ∈ t, v i` if and only if there exists `w : E` satisfying `0 < ⟪w, v i⟫` for all
`i ∈ t` and `⟪w, v i⟫ < 0` for all `i ∈ s \ t`. -/
theorem sum_filter_isStrictSupportingNormal_zonotope_iff {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq ι]
    (s : Finset ι) (v : ι → E) (hv : ∀ i ∈ s, v i ≠ 0) {t : Finset ι} (ht : t ⊆ s) :
    (∃ w : E, isStrictSupportingNormal (zonotope s v) (∑ i ∈ t, v i) w) ↔
      ∃ w : E, (∀ i ∈ t, 0 < ⟪w, v i⟫) ∧ (∀ i ∈ s \ t, ⟪w, v i⟫ < 0) :=
  exists_congr (isStrictSupportingNormal_zonotope_sum_iff s v hv ht)

/-- For nonzero generators `(v i)_{i ∈ s}` in a finite-dimensional real inner product space and
`t ⊆ s`, `∑ i ∈ t, v i` is an extreme point of `zonotope s v` if and only if there exists `w : E`
satisfying `0 < ⟪w, v i⟫` for all `i ∈ t` and `⟪w, v i⟫ < 0` for all `i ∈ s \ t`. -/
theorem sum_filter_mem_extremePoints_zonotope_iff {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [DecidableEq ι] (s : Finset ι) (v : ι → E) (hv : ∀ i ∈ s, v i ≠ 0)
    {t : Finset ι} (ht : t ⊆ s) :
    (∑ i ∈ t, v i) ∈ (zonotope s v).extremePoints ℝ ↔
      ∃ w : E, (∀ i ∈ t, 0 < ⟪w, v i⟫) ∧ (∀ i ∈ s \ t, ⟪w, v i⟫ < 0) := by
  rw [← isStrictSupportingNormal_iff_mem_extremePoints_of_isPolytope (isPolytope_zonotope s v)]
  exact sum_filter_isStrictSupportingNormal_zonotope_iff s v hv ht

/-- In a finite-dimensional real inner product space, a point `x : E` is an extreme point of
`zonotope s v` if and only if `x = ∑ i ∈ t, v i` for some `t ⊆ s` whose generators can be
strictly separated from the nonzero generators in `s \ t` by a linear functional `⟪w, ·⟫`. -/
theorem mem_extremePoints_zonotope_iff {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (s : Finset ι) (v : ι → E) (x : E) :
    x ∈ (zonotope s v).extremePoints ℝ ↔
      ∃ t ⊆ s, (∑ i ∈ t, v i = x) ∧
        ∃ w : E, (∀ i ∈ t, 0 < ⟪w, v i⟫) ∧ (∀ i ∈ s, i ∉ t → v i ≠ 0 → ⟪w, v i⟫ < 0) := by
  classical
  let s₀ : Finset ι := s.filter fun i ↦ v i ≠ 0
  have hz_eq : zonotope s₀ v = zonotope s v := by
    refine Set.Subset.antisymm (zonotope_mono (Finset.filter_subset _ s)) ?_
    rintro y ⟨c, hc, rfl⟩
    refine ⟨c, fun i hi ↦ hc i (Finset.filter_subset _ s hi), ?_⟩
    have hzero : ∑ i ∈ s.filter (fun i ↦ ¬ v i ≠ 0), c i • v i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [not_not.mp (Finset.mem_filter.mp hi).2, smul_zero]
    rw [← Finset.sum_filter_add_sum_filter_not s (fun i ↦ v i ≠ 0) (fun i ↦ c i • v i),
      hzero, add_zero]
  have hv₀ : ∀ i ∈ s₀, v i ≠ 0 := fun i hi ↦ (Finset.mem_filter.mp hi).2
  constructor
  · intro hx
    rw [← hz_eq] at hx
    obtain ⟨t, ht₀, rfl⟩ := extremePoints_zonotope_subset_subsetSums s₀ v hx
    obtain ⟨w, hpos, hneg⟩ :=
      (sum_filter_mem_extremePoints_zonotope_iff s₀ v hv₀ ht₀).mp hx
    exact ⟨t, ht₀.trans (Finset.filter_subset _ s), rfl, w, hpos, fun i his hit hvi ↦
      hneg i (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨his, hvi⟩, hit⟩)⟩
  · rintro ⟨t, hts, rfl, w, hpos, hneg⟩
    have ht₀ : t ⊆ s₀ := fun i hit ↦ Finset.mem_filter.mpr ⟨hts hit, fun hvi ↦ by
      have hlt : 0 < ⟪w, v i⟫ := hpos i hit
      rw [hvi, inner_zero_right] at hlt; exact lt_irrefl 0 hlt⟩
    rw [← hz_eq]
    refine (sum_filter_mem_extremePoints_zonotope_iff s₀ v hv₀ ht₀).mpr ⟨w, hpos, fun i hi ↦ ?_⟩
    obtain ⟨his₀, hit⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨his, hvi⟩ := Finset.mem_filter.mp his₀
    exact hneg i his hit hvi

/-- The origin `0 : E` is an extreme point of `zonotope s v` if and only if all nonzero
generators `{v i | i ∈ s, v i ≠ 0}` lie in an open half-space `{y | ⟪w, y⟫ < 0}`. -/
theorem zero_mem_extremePoints_zonotope_iff {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (s : Finset ι) (v : ι → E) :
    (0 : E) ∈ (zonotope s v).extremePoints ℝ ↔
      ∃ w : E, ∀ i ∈ s, v i ≠ 0 → ⟪w, v i⟫ < 0 := by
  classical
  rw [mem_extremePoints_zonotope_iff]
  constructor
  · rintro ⟨t, hts, hsum, w, hpos, hneg⟩
    refine ⟨w, fun i his hvi ↦ ?_⟩
    by_cases hit : i ∈ t
    · have h0 : ∑ j ∈ t, ⟪w, v j⟫ = 0 := by rw [← inner_sum, hsum, inner_zero_right]
      have hterm : ⟪w, v i⟫ = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦ (hpos j hj).le).mp h0 i hit
      exact absurd hterm (hpos i hit).ne'
    · exact hneg i his hit hvi
  · rintro ⟨w, hw⟩
    exact ⟨∅, Finset.empty_subset s, Finset.sum_empty, w,
      fun _ h ↦ absurd h (Finset.notMem_empty _), fun i his _ hvi ↦ hw i his hvi⟩

/-- The full generator sum `∑ i ∈ s, v i` is an extreme point of `zonotope s v` if and only if
all nonzero generators `{v i | i ∈ s, v i ≠ 0}` lie in an open half-space `{y | 0 < ⟪w, y⟫}`. -/
theorem sum_mem_extremePoints_zonotope_iff {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (s : Finset ι) (v : ι → E) :
    (∑ i ∈ s, v i) ∈ (zonotope s v).extremePoints ℝ ↔
      ∃ w : E, ∀ i ∈ s, v i ≠ 0 → 0 < ⟪w, v i⟫ := by
  classical
  rw [mem_extremePoints_zonotope_iff]
  constructor
  · rintro ⟨t, hts, hsum, w, hpos, hneg⟩
    refine ⟨w, fun i his hvi ↦ ?_⟩
    by_cases hit : i ∈ t
    · exact hpos i hit
    · have hsdiff : ∑ j ∈ s \ t, v j = 0 :=
        add_right_cancel (((Finset.sum_sdiff hts (f := v)).trans hsum.symm).trans
          (zero_add _).symm)
      have h0 : ∑ j ∈ s \ t, ⟪w, v j⟫ = 0 := by rw [← inner_sum, hsdiff, inner_zero_right]
      have hneg' : ∀ j ∈ s \ t, 0 ≤ -⟪w, v j⟫ := fun j hj ↦ by
        obtain ⟨hjs, hjt⟩ := Finset.mem_sdiff.mp hj
        by_cases hvj : v j = 0
        · simp [hvj]
        · exact neg_nonneg.mpr (hneg j hjs hjt hvj).le
      have hsum_neg : ∑ j ∈ s \ t, -⟪w, v j⟫ = 0 := by
        rw [Finset.sum_neg_distrib, h0, neg_zero]
      have hterm : -⟪w, v i⟫ = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hneg').mp hsum_neg i (Finset.mem_sdiff.mpr ⟨his, hit⟩)
      have hlt : ⟪w, v i⟫ < 0 := hneg i his hit hvi
      linarith
  · rintro ⟨w, hw⟩
    let t : Finset ι := s.filter fun i ↦ v i ≠ 0
    have hzero : ∑ i ∈ s.filter (fun i ↦ ¬ v i ≠ 0), v i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ not_not.mp (Finset.mem_filter.mp hi).2
    have hsum_t : ∑ i ∈ t, v i = ∑ i ∈ s, v i := by
      rw [← Finset.sum_filter_add_sum_filter_not s (fun i ↦ v i ≠ 0) v, hzero, add_zero]
    exact ⟨t, Finset.filter_subset _ s, hsum_t, w,
      fun i hit ↦ hw i (Finset.mem_filter.mp hit).1 (Finset.mem_filter.mp hit).2,
      fun i his hit hvi ↦ absurd (Finset.mem_filter.mpr ⟨his, hvi⟩) hit⟩

end ZonotopeVertices

/-! ### Concrete 2D hexagon zonotope and zero-generator sharpness witnesses -/

section Witnesses

/-- Three planar generator vectors `(1, 0)`, `(1, 2)`, and `(0, 1)` in
`EuclideanSpace ℝ (Fin 2)` generating a centrally symmetric hexagon zonotope. -/
def hexagonGenerators : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[1, 0], !₂[1, 2], !₂[0, 1]]

/-- Definitional unfolding of `Convex.hexagonGenerators`. -/
theorem hexagonGenerators_def :
    hexagonGenerators = ![!₂[1, 0], !₂[1, 2], !₂[0, 1]] := by rfl

/-- Evaluation of `Convex.hexagonGenerators` at index `i : Fin 3`. -/
@[simp, grind =]
theorem hexagonGenerators_apply (i : Fin 3) :
    hexagonGenerators i = ![!₂[1, 0], !₂[1, 2], !₂[0, 1]] i := by rfl

/-- Every generator in `Convex.hexagonGenerators` is nonzero. -/
theorem hexagonGenerators_ne_zero (i : Fin 3) : hexagonGenerators i ≠ 0 := by
  fin_cases i <;> intro h
  · have h0 := congrArg (· 0) h; simp [hexagonGenerators_apply] at h0
  · have h0 := congrArg (· 0) h; simp [hexagonGenerators_apply] at h0
  · have h1 := congrArg (· 1) h; simp [hexagonGenerators_apply] at h1

private lemma inner_finTwo (w : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    ⟪w, !₂[a, b]⟫ = a * w 0 + b * w 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]

private lemma inner_hexagonGenerators (w : EuclideanSpace ℝ (Fin 2)) :
    ⟪w, hexagonGenerators 0⟫ = w 0 ∧
      ⟪w, hexagonGenerators 1⟫ = w 0 + 2 * w 1 ∧
      ⟪w, hexagonGenerators 2⟫ = w 1 := by
  have h0 : hexagonGenerators 0 = !₂[1, 0] := by simp [hexagonGenerators_apply]
  have h1 : hexagonGenerators 1 = !₂[1, 2] := by simp [hexagonGenerators_apply]
  have h2 : hexagonGenerators 2 = !₂[0, 1] := by simp [hexagonGenerators_apply]
  rw [h0, h1, h2, inner_finTwo, inner_finTwo, inner_finTwo]
  refine ⟨by ring, by ring, by ring⟩

private lemma hexagon_check_signs (t : Finset (Fin 3)) (a b : ℝ)
    (h0 : ((0 : Fin 3) ∈ t ∧ 0 < a) ∨ ((0 : Fin 3) ∉ t ∧ a < 0))
    (h1 : ((1 : Fin 3) ∈ t ∧ 0 < a + 2 * b) ∨ ((1 : Fin 3) ∉ t ∧ a + 2 * b < 0))
    (h2 : ((2 : Fin 3) ∈ t ∧ 0 < b) ∨ ((2 : Fin 3) ∉ t ∧ b < 0)) :
    ∃ w : EuclideanSpace ℝ (Fin 2),
      (∀ i ∈ t, 0 < ⟪w, hexagonGenerators i⟫) ∧
        (∀ i ∈ (Finset.univ : Finset (Fin 3)) \ t, ⟪w, hexagonGenerators i⟫ < 0) := by
  obtain ⟨hw0, hw1, hw2⟩ := inner_hexagonGenerators !₂[a, b]
  have ha0 : (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) 0 = a := rfl
  have hb1 : (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) 1 = b := rfl
  refine ⟨!₂[a, b], fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · fin_cases i <;> dsimp
    · exact hw0 ▸ ha0 ▸ h0.elim And.right (fun hc ↦ absurd hi hc.1)
    · exact hw1 ▸ ha0 ▸ hb1 ▸ h1.elim And.right (fun hc ↦ absurd hi hc.1)
    · exact hw2 ▸ hb1 ▸ h2.elim And.right (fun hc ↦ absurd hi hc.1)
  · obtain ⟨_, hit⟩ := Finset.mem_sdiff.mp hi
    fin_cases i <;> dsimp
    · exact hw0 ▸ ha0 ▸ h0.elim (fun hc ↦ absurd hc.1 hit) And.right
    · exact hw1 ▸ ha0 ▸ hb1 ▸ h1.elim (fun hc ↦ absurd hc.1 hit) And.right
    · exact hw2 ▸ hb1 ▸ h2.elim (fun hc ↦ absurd hc.1 hit) And.right

private lemma hexagon_normal_witness (t : Finset (Fin 3))
    (ht1 : t ≠ {1}) (ht02 : t ≠ {0, 2}) :
    ∃ w : EuclideanSpace ℝ (Fin 2),
      (∀ i ∈ t, 0 < ⟪w, hexagonGenerators i⟫) ∧
        (∀ i ∈ (Finset.univ : Finset (Fin 3)) \ t, ⟪w, hexagonGenerators i⟫ < 0) := by
  by_cases h0 : (0 : Fin 3) ∈ t <;> by_cases h1 : (1 : Fin 3) ∈ t <;>
    by_cases h2 : (2 : Fin 3) ∈ t
  · exact hexagon_check_signs t 1 1 (.inl ⟨h0, by norm_num⟩) (.inl ⟨h1, by norm_num⟩)
      (.inl ⟨h2, by norm_num⟩)
  · exact hexagon_check_signs t 3 (-1) (.inl ⟨h0, by norm_num⟩) (.inl ⟨h1, by norm_num⟩)
      (.inr ⟨h2, by norm_num⟩)
  · exfalso; apply ht02; ext i; fin_cases i <;> simp [h0, h1, h2]
  · exact hexagon_check_signs t 2 (-3) (.inl ⟨h0, by norm_num⟩) (.inr ⟨h1, by norm_num⟩)
      (.inr ⟨h2, by norm_num⟩)
  · exact hexagon_check_signs t (-1) 1 (.inr ⟨h0, by norm_num⟩) (.inl ⟨h1, by norm_num⟩)
      (.inl ⟨h2, by norm_num⟩)
  · exfalso; apply ht1; ext i; fin_cases i <;> simp [h0, h1, h2]
  · exact hexagon_check_signs t (-3) 1 (.inr ⟨h0, by norm_num⟩) (.inr ⟨h1, by norm_num⟩)
      (.inl ⟨h2, by norm_num⟩)
  · exact hexagon_check_signs t (-1) (-1) (.inr ⟨h0, by norm_num⟩) (.inr ⟨h1, by norm_num⟩)
      (.inr ⟨h2, by norm_num⟩)

/-- Classification of extreme subset sums of `Convex.hexagonGenerators`:
`∑ i ∈ t, hexagonGenerators i` is an extreme point of
`zonotope Finset.univ hexagonGenerators` if and only if `t ≠ {1}` and `t ≠ {0, 2}`. -/
theorem mem_extremePoints_zonotope_hexagonGenerators_iff (t : Finset (Fin 3)) :
    (∑ i ∈ t, hexagonGenerators i) ∈
        (zonotope Finset.univ hexagonGenerators).extremePoints ℝ ↔
      t ≠ {1} ∧ t ≠ {0, 2} := by
  rw [sum_filter_mem_extremePoints_zonotope_iff Finset.univ hexagonGenerators
    (fun i _ ↦ hexagonGenerators_ne_zero i) (Finset.subset_univ t)]
  constructor
  · rintro ⟨w, hpos, hneg⟩
    obtain ⟨hw0, hw1, hw2⟩ := inner_hexagonGenerators w
    refine ⟨?_, ?_⟩
    · rintro rfl
      have hlt0 := hneg 0 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ 0, by simp⟩)
      have hgt1 := hpos 1 (Finset.mem_singleton.mpr rfl)
      have hlt2 := hneg 2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ 2, by simp⟩)
      linarith
    · rintro rfl
      have hgt0 := hpos 0 (by simp)
      have hlt1 := hneg 1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ 1, by simp⟩)
      have hgt2 := hpos 2 (by simp)
      linarith
  · rintro ⟨ht1, ht02⟩; exact hexagon_normal_witness t ht1 ht02

/-- Concrete 2D hexagon zonotope witness: the zonotope generated by `(1, 0)`, `(1, 2)`, and
`(0, 1)` in `EuclideanSpace ℝ (Fin 2)` has `6` extreme points `(0, 0)`, `(1, 0)`, `(2, 2)`,
`(2, 3)`, `(1, 3)`, `(0, 1)`, while the remaining `2` zero–one subset sums `(1, 2)` and `(1, 1)`
are distinct interior points lying on open segments between extreme points of the zonotope. -/
theorem hexagon_zonotope_witness :
    let Z := zonotope (Finset.univ : Finset (Fin 3)) hexagonGenerators
    let verts : Finset (EuclideanSpace ℝ (Fin 2)) :=
      {0, !₂[1, 0], !₂[2, 2], !₂[2, 3], !₂[1, 3], !₂[0, 1]}
    verts.card = 6 ∧ (∀ x ∈ verts, x ∈ Z.extremePoints ℝ) ∧
      (!₂[1, 2] ∈ subsetSums Finset.univ hexagonGenerators ∧
        !₂[1, 1] ∈ subsetSums Finset.univ hexagonGenerators ∧
        (!₂[1, 2] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[1, 1] ∧
        !₂[1, 2] ∈ openSegment ℝ (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) !₂[2, 3] ∧
        !₂[1, 1] ∈ openSegment ℝ (0 : EuclideanSpace ℝ (Fin 2)) !₂[2, 2] ∧
        !₂[1, 2] ∉ Z.extremePoints ℝ ∧ !₂[1, 1] ∉ Z.extremePoints ℝ) := by
  dsimp only
  have hpair : ∀ {a b : Fin 3} (hne : a ≠ b) (p : EuclideanSpace ℝ (Fin 2)),
      hexagonGenerators a 0 + hexagonGenerators b 0 = p 0 →
      hexagonGenerators a 1 + hexagonGenerators b 1 = p 1 →
      ∑ i ∈ ({a, b} : Finset (Fin 3)), hexagonGenerators i = p := by
    intro a b hne p h0 h1; rw [Finset.sum_pair hne]; ext j; fin_cases j <;> assumption
  have hsum_0 : ∑ i ∈ ({0} : Finset (Fin 3)), hexagonGenerators i = !₂[1, 0] := by
    simp [hexagonGenerators_apply]
  have hsum_1 : ∑ i ∈ ({1} : Finset (Fin 3)), hexagonGenerators i = !₂[1, 2] := by
    simp [hexagonGenerators_apply]
  have hsum_2 : ∑ i ∈ ({2} : Finset (Fin 3)), hexagonGenerators i = !₂[0, 1] := by
    simp [hexagonGenerators_apply]
  have hsum_01 : ∑ i ∈ ({0, 1} : Finset (Fin 3)), hexagonGenerators i = !₂[2, 2] :=
    hpair (by decide) !₂[2, 2] (by simp [hexagonGenerators_apply]; norm_num)
      (by simp [hexagonGenerators_apply])
  have hsum_012 : ∑ i ∈ (Finset.univ : Finset (Fin 3)), hexagonGenerators i = !₂[2, 3] := by
    rw [Fin.sum_univ_three]; ext j; fin_cases j <;> (simp [hexagonGenerators_apply]; norm_num)
  have hsum_12 : ∑ i ∈ ({1, 2} : Finset (Fin 3)), hexagonGenerators i = !₂[1, 3] :=
    hpair (by decide) !₂[1, 3] (by simp [hexagonGenerators_apply])
      (by simp [hexagonGenerators_apply]; norm_num)
  have hsum_02 : ∑ i ∈ ({0, 2} : Finset (Fin 3)), hexagonGenerators i = !₂[1, 1] :=
    hpair (by decide) !₂[1, 1] (by simp [hexagonGenerators_apply])
      (by simp [hexagonGenerators_apply])
  have hv_mem : ∀ (t : Finset (Fin 3)) (p : EuclideanSpace ℝ (Fin 2)),
      t ≠ {1} → t ≠ {0, 2} → ∑ i ∈ t, hexagonGenerators i = p →
      p ∈ (zonotope Finset.univ hexagonGenerators).extremePoints ℝ := by
    rintro t p ht1 ht02 rfl
    exact (mem_extremePoints_zonotope_hexagonGenerators_iff t).mpr ⟨ht1, ht02⟩
  have hcard : ({0, !₂[1, 0], !₂[2, 2], !₂[2, 3], !₂[1, 3], !₂[0, 1]} :
      Finset (EuclideanSpace ℝ (Fin 2))).card = 6 := by
    rw [Finset.card_insert_of_notMem (by simp [PiLp.ext_iff, Fin.forall_fin_two]),
      Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
      Finset.card_singleton]
  refine ⟨hcard, ?_, ⟨{1}, Finset.subset_univ _, hsum_1⟩,
      ⟨{0, 2}, Finset.subset_univ _, hsum_02⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hv_mem ∅ 0 (by decide) (by decide) Finset.sum_empty
    · exact hv_mem {0} !₂[1, 0] (by decide) (by decide) hsum_0
    · exact hv_mem {0, 1} !₂[2, 2] (by decide) (by decide) hsum_01
    · exact hv_mem Finset.univ !₂[2, 3] (by decide) (by decide) hsum_012
    · exact hv_mem {1, 2} !₂[1, 3] (by decide) (by decide) hsum_12
    · exact hv_mem {2} !₂[0, 1] (by decide) (by decide) hsum_2
  · intro h; have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h; norm_num at this
  · refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext j; fin_cases j <;> simp; norm_num
  · refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext j; fin_cases j <;> simp
  · rw [← hsum_1, mem_extremePoints_zonotope_hexagonGenerators_iff]; exact fun ⟨h, _⟩ ↦ h rfl
  · rw [← hsum_02, mem_extremePoints_zonotope_hexagonGenerators_iff]; exact fun ⟨_, h⟩ ↦ h rfl

/-- Sharpness witness for `v i ≠ 0`: when a generator vanishes (`v 1 = 0`), a subset sum
`∑ i ∈ t, v i` can be an extreme point of `zonotope s v` and admit a strict supporting normal
even though no vector `w` satisfies `(∀ i ∈ t, 0 < ⟪w, v i⟫) ∧ (∀ i ∈ s \ t, ⟪w, v i⟫ < 0)`
(both for `t = {0}` and for `t = {0, 1}`). -/
theorem zonotope_zero_generator_sharpness_witness :
    let s : Finset (Fin 2) := Finset.univ
    let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 0], 0]
    let t₁ : Finset (Fin 2) := {0}
    let t₂ : Finset (Fin 2) := Finset.univ
    (∑ i ∈ t₁, v i) ∈ (zonotope s v).extremePoints ℝ ∧
      (∃ w : EuclideanSpace ℝ (Fin 2),
        isStrictSupportingNormal (zonotope s v) (∑ i ∈ t₁, v i) w) ∧
      (¬ ∃ w : EuclideanSpace ℝ (Fin 2),
        (∀ i ∈ t₁, 0 < ⟪w, v i⟫) ∧ (∀ i ∈ s \ t₁, ⟪w, v i⟫ < 0)) ∧
      (∑ i ∈ t₂, v i) ∈ (zonotope s v).extremePoints ℝ ∧
      (∃ w : EuclideanSpace ℝ (Fin 2),
        isStrictSupportingNormal (zonotope s v) (∑ i ∈ t₂, v i) w) ∧
      (¬ ∃ w : EuclideanSpace ℝ (Fin 2),
        (∀ i ∈ t₂, 0 < ⟪w, v i⟫) ∧ (∀ i ∈ s \ t₂, ⟪w, v i⟫ < 0)) := by
  dsimp only
  let s : Finset (Fin 2) := Finset.univ
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 0], 0]
  have hsum₁ : ∑ i ∈ ({0} : Finset (Fin 2)), v i = !₂[1, 0] := by simp [v]
  have hsum₂ : ∑ i ∈ (Finset.univ : Finset (Fin 2)), v i = !₂[1, 0] := by
    rw [Fin.sum_univ_two]; simp [v]
  have hnormal : isStrictSupportingNormal (zonotope s v) !₂[1, 0] !₂[1, 0] := by
    refine ⟨subsetSums_subset_zonotope s v ⟨{0}, Finset.subset_univ _, hsum₁⟩,
      fun y hy hy_ne ↦ ?_⟩
    obtain ⟨c, hc, rfl⟩ := mem_zonotope_iff.mp hy
    have hc0_lt : c 0 < 1 := lt_of_le_of_ne (hc 0 (Finset.mem_univ 0)).2 fun h1 ↦ hy_ne (by
      rw [Fin.sum_univ_two, h1, one_smul]; simp [v])
    have hinner_y : ⟪(!₂[1, 0] : EuclideanSpace ℝ (Fin 2)), ∑ i ∈ s, c i • v i⟫ = c 0 := by
      rw [Fin.sum_univ_two]
      simp only [PiLp.inner_apply, Fin.sum_univ_two, v, RCLike.inner_apply, conj_trivial]
      norm_num
    have hinner_x :
        ⟪(!₂[1, 0] : EuclideanSpace ℝ (Fin 2)), (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))⟫ = 1 := by
      simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]; norm_num
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsum₁]; exact hnormal.mem_extremePoints
  · rw [hsum₁]; exact ⟨!₂[1, 0], hnormal⟩
  · rintro ⟨w, _, hneg⟩
    have hlt : ⟪w, v 1⟫ < 0 := hneg 1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ 1, by simp⟩)
    rw [show v 1 = 0 from rfl, inner_zero_right] at hlt; exact lt_irrefl 0 hlt
  · rw [hsum₂]; exact hnormal.mem_extremePoints
  · rw [hsum₂]; exact ⟨!₂[1, 0], hnormal⟩
  · rintro ⟨w, hpos, _⟩
    have hlt : 0 < ⟪w, v 1⟫ := hpos 1 (Finset.mem_univ 1)
    rw [show v 1 = 0 from rfl, inner_zero_right] at hlt; exact lt_irrefl 0 hlt

end Witnesses

end Convex
