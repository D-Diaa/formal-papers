/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Convex.ConvexPosition.Basic
public import Mathlib.Analysis.Convex.Intrinsic

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.OpenSimplex

/-!
# Carathéodory Non-Convexity Witnesses and Spherical Convex Position

This module establishes Carathéodory simplex-witness theorems for finite point configurations in
`EuclideanSpace ℝ (Fin d)` together with inner-product criteria for spherical configurations:

1. **Carathéodory witness simplices and non-convexity certificates**:
   `EuclideanSpace.exists_subset_affineIndependent_mem_intrinsicInterior_convexHull`,
   `EuclideanSpace.exists_card_le_add_two_not_isInConvexPositionSet`,
   `EuclideanSpace.IsInGeneralPositionSet.exists_card_eq_add_one_mem_interior_convexHull`,
   `EuclideanSpace.IsInGeneralPositionSet.mem_interior_convexHull_iff_mem_convexHull_erase`,
   `EuclideanSpace.IsInGeneralPositionSet.exists_mem_interior_convexHull`,
   `EuclideanSpace.IsInGeneralPositionSet.exists_card_eq_add_two_not_isInConvexPositionSet`.
2. **Spherical and circular position criteria**:
   `EuclideanSpace.isInConvexPositionSet_of_norm_eq` (any finite set of points of equal Euclidean
   norm in `EuclideanSpace ℝ (Fin d)` is in convex position) and
   `EuclideanSpace.isInGeneralPositionSet_fin_two_of_norm_eq` (any finite set of points of equal
   Euclidean norm in `EuclideanSpace ℝ (Fin 2)` is in general position).

## Main declarations

* `EuclideanSpace.affineSpan_eq_top_of_card_eq_add_one`
* `EuclideanSpace.intrinsicInterior_eq_interior_of_affineSpan_eq_top`
* `EuclideanSpace.exists_subset_affineIndependent_mem_intrinsicInterior_convexHull`
* `EuclideanSpace.exists_card_le_add_two_not_isInConvexPositionSet`
* `EuclideanSpace.IsInGeneralPositionSet.exists_card_eq_add_one_mem_interior_convexHull`
* `EuclideanSpace.IsInGeneralPositionSet.mem_interior_convexHull_iff_mem_convexHull_erase`
* `EuclideanSpace.IsInGeneralPositionSet.exists_mem_interior_convexHull`
* `EuclideanSpace.IsInGeneralPositionSet.exists_card_eq_add_two_not_isInConvexPositionSet`
* `EuclideanSpace.isInConvexPositionSet_of_norm_eq`
* `EuclideanSpace.affineIndependent_of_norm_eq_of_card_le_three`
* `EuclideanSpace.isInGeneralPositionSet_fin_two_of_norm_eq`
-/

public section

namespace EuclideanSpace

open Set Finset PaperLib.EuclideanSpace

section CaratheodoryWitness

variable {d : ℕ}

/-- Any affinely independent finite set of `d + 1` points in `EuclideanSpace ℝ (Fin d)` spans the
entire space affinely. -/
theorem affineSpan_eq_top_of_card_eq_add_one
    {W : Finset (EuclideanSpace ℝ (Fin d))}
    (haff : AffineIndependent ℝ (fun x : (W : Set (EuclideanSpace ℝ (Fin d))) ↦
      (x : EuclideanSpace ℝ (Fin d))))
    (hcard : W.card = d + 1) :
    affineSpan ℝ (W : Set (EuclideanSpace ℝ (Fin d))) = ⊤ := by
  have hfin : Fintype.card (W : Set (EuclideanSpace ℝ (Fin d))) = d + 1 := by
    simpa using hcard
  have hrank : Module.finrank ℝ (affineSpan ℝ (W : Set (EuclideanSpace ℝ (Fin d)))).direction =
      d := by
    rw [direction_affineSpan]
    have hrange : Set.range
        (fun x : (W : Set (EuclideanSpace ℝ (Fin d))) ↦ (x : EuclideanSpace ℝ (Fin d))) =
        (W : Set (EuclideanSpace ℝ (Fin d))) := Subtype.range_coe
    rw [← hrange]
    exact haff.finrank_vectorSpan hfin
  have hdir : (affineSpan ℝ (W : Set (EuclideanSpace ℝ (Fin d)))).direction = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hrank.trans (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
  ext x
  simp only [AffineSubspace.mem_top, iff_true]
  rw [← vsub_vadd x p₀]
  exact AffineSubspace.vadd_mem_of_mem_direction (hdir ▸ Submodule.mem_top)
    (subset_affineSpan ℝ _ hp₀)

/-- If the affine span of a set `s` in `EuclideanSpace ℝ (Fin d)` is `⊤`, then its intrinsic
interior coincides with its topological interior. -/
theorem intrinsicInterior_eq_interior_of_affineSpan_eq_top
    {s : Set (EuclideanSpace ℝ (Fin d))}
    (hspan : affineSpan ℝ s = ⊤) :
    intrinsicInterior ℝ s = interior s := by
  have hcoe : (affineSpan ℝ s : Set (EuclideanSpace ℝ (Fin d))) = Set.univ :=
    Set.ext fun x ↦ by simp [hspan]
  let e : affineSpan ℝ s ≃ₜ EuclideanSpace ℝ (Fin d) :=
    (Homeomorph.setCongr hcoe).trans (Homeomorph.Set.univ _)
  have he : (e : affineSpan ℝ s → EuclideanSpace ℝ (Fin d)) = Subtype.val := rfl
  rw [intrinsicInterior, ← he, e.image_interior]
  congr 1
  ext x
  simp [e]

/-- By Carathéodory's theorem, if `x` lies in the convex hull of a finite set `S` in
`EuclideanSpace ℝ (Fin d)`, then `x` lies in the intrinsic interior of the convex hull of an
affinely independent subset `W ⊆ S` of cardinality at most `d + 1`. -/
theorem exists_subset_affineIndependent_mem_intrinsicInterior_convexHull
    {S : Finset (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ W ⊆ S, W.card ≤ d + 1 ∧
      AffineIndependent ℝ
        (fun y : (W : Set (EuclideanSpace ℝ (Fin d))) ↦ (y : EuclideanSpace ℝ (Fin d))) ∧
      x ∈ intrinsicInterior ℝ (convexHull ℝ (W : Set (EuclideanSpace ℝ (Fin d)))) := by
  classical
  obtain ⟨ι, _, z, w, hzS, hz_aff, hw_pos, hw_sum, rfl⟩ :=
    eq_pos_convex_span_of_mem_convexHull hx
  let W : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image z
  have hWS : W ⊆ S := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, -, rfl⟩
    exact Finset.mem_coe.mp (hzS (Set.mem_range_self i))
  have hW_coe : (W : Set (EuclideanSpace ℝ (Fin d))) = Set.range z := by
    ext y
    simp [W]
  have hcard : W.card ≤ d + 1 := by
    have hle : Fintype.card ι ≤ d + 1 := by
      have hr := hz_aff.card_le_finrank_succ
      have hle_top : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ d :=
        (Submodule.finrank_le _).trans (finrank_euclideanSpace_fin (𝕜 := ℝ)).le
      omega
    exact Finset.card_image_le.trans (by simpa using hle)
  have hW_aff : AffineIndependent ℝ
      (fun y : (W : Set (EuclideanSpace ℝ (Fin d))) ↦ (y : EuclideanSpace ℝ (Fin d))) := by
    let emb : (W : Set (EuclideanSpace ℝ (Fin d))) ↪ ι :=
      ⟨fun y ↦ (Finset.mem_image.mp (Finset.mem_coe.mp y.2)).choose, by
        intro y₁ y₂ h
        have h1 := (Finset.mem_image.mp (Finset.mem_coe.mp y₁.2)).choose_spec.2
        have h2 := (Finset.mem_image.mp (Finset.mem_coe.mp y₂.2)).choose_spec.2
        exact Subtype.ext (h1.symm.trans ((congr_arg z h).trans h2))⟩
    have hcomp : (z ∘ emb) =
        (fun y : (W : Set (EuclideanSpace ℝ (Fin d))) ↦ (y : EuclideanSpace ℝ (Fin d))) := by
      ext y k
      exact congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v k)
        (Finset.mem_image.mp (Finset.mem_coe.mp y.2)).choose_spec.2
    rw [← hcomp]
    exact hz_aff.comp_embedding emb
  have hint : (∑ i : ι, w i • z i) ∈
      intrinsicInterior ℝ (convexHull ℝ (Set.range z)) := by
    rw [hz_aff.mem_intrinsicInterior_convexHull_iff]
    refine ⟨w, hw_pos, hw_sum, ?_⟩
    rw [Finset.univ.affineCombination_eq_linear_combination z w hw_sum]
  exact ⟨W, hWS, hcard, hW_aff, hW_coe ▸ hint⟩

/-- Every finite point set in `EuclideanSpace ℝ (Fin d)` that is not in convex position contains
a subset of cardinality at most `d + 2` that is not in convex position. -/
theorem exists_card_le_add_two_not_isInConvexPositionSet
    {P : Finset (EuclideanSpace ℝ (Fin d))} (hP : ¬ IsInConvexPositionSet P) :
    ∃ Q ⊆ P, Q.card ≤ d + 2 ∧ ¬ IsInConvexPositionSet Q := by
  classical
  rw [isInConvexPositionSet_iff_notMem_convexHull_erase] at hP
  push Not at hP
  obtain ⟨p, hpP, hpconv⟩ := hP
  obtain ⟨W, hWP, hWcard, -, hpW⟩ :=
    exists_subset_affineIndependent_mem_intrinsicInterior_convexHull hpconv
  have hp_notMem_W : p ∉ W := fun hpW' ↦ (Finset.mem_erase.mp (hWP hpW')).1 rfl
  let Q := insert p W
  have hQP : Q ⊆ P := Finset.insert_subset_iff.mpr ⟨hpP, hWP.trans (Finset.erase_subset p P)⟩
  have hQcard : Q.card ≤ d + 2 := by
    rw [Finset.card_insert_of_notMem hp_notMem_W]
    omega
  have hQnc : ¬ IsInConvexPositionSet Q := by
    rw [isInConvexPositionSet_iff_notMem_convexHull_erase]
    push Not
    refine ⟨p, Finset.mem_insert_self p W, ?_⟩
    have herase : Q.erase p = W := Finset.erase_insert hp_notMem_W
    rw [herase]
    exact intrinsicInterior_subset hpW
  exact ⟨Q, hQP, hQcard, hQnc⟩

/-- Under general position in `EuclideanSpace ℝ (Fin d)`, if `p ∈ P` lies in
`convexHull ℝ (P.erase p)`, then there exists a subset `W ⊆ P.erase p` of cardinality `d + 1`
such that `p ∈ interior (convexHull ℝ W)` (and hence `p ∈ interior (convexHull ℝ P)`). -/
theorem IsInGeneralPositionSet.exists_card_eq_add_one_mem_interior_convexHull
    {P : Finset (EuclideanSpace ℝ (Fin d))} (hgp : IsInGeneralPositionSet P)
    {p : EuclideanSpace ℝ (Fin d)} (hpP : p ∈ P)
    (hpconv : p ∈ convexHull ℝ
      ((P.erase p : Finset (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ W ⊆ P.erase p, W.card = d + 1 ∧
      AffineIndependent ℝ
        (fun y : (W : Set (EuclideanSpace ℝ (Fin d))) ↦ (y : EuclideanSpace ℝ (Fin d))) ∧
      p ∈ interior (convexHull ℝ (W : Set (EuclideanSpace ℝ (Fin d)))) := by
  classical
  obtain ⟨W, hWP, hWcard, hWaff, hpW⟩ :=
    exists_subset_affineIndependent_mem_intrinsicInterior_convexHull hpconv
  have hp_notMem_W : p ∉ W := fun hpW' ↦ (Finset.mem_erase.mp (hWP hpW')).1 rfl
  have hWcard_eq : W.card = d + 1 := by
    by_contra hne
    have hle_d : W.card ≤ d := by omega
    let W' := insert p W
    have hW'P : W' ⊆ P := Finset.insert_subset_iff.mpr ⟨hpP, hWP.trans (Finset.erase_subset p P)⟩
    have hW'card : W'.card ≤ d + 1 := by
      rw [Finset.card_insert_of_notMem hp_notMem_W]
      omega
    have hW'aff := isInGeneralPositionSet_iff.mp hgp W' hW'P hW'card
    have hpW_hull : p ∈ convexHull ℝ (W : Set (EuclideanSpace ℝ (Fin d))) :=
      intrinsicInterior_subset hpW
    rw [Finset.convexHull_eq, Set.mem_ofPred_eq] at hpW_hull
    obtain ⟨w, -, hw_sum, hcomb⟩ := hpW_hull
    rw [Finset.centerMass_eq_of_sum_1 W id hw_sum] at hcomb
    simp only [id_eq] at hcomb
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ if z = p then (-1 : ℝ) else w z
    let c : ↥W' → ℝ := fun x ↦ f x
    have hfp : f p = -1 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have hc_sum : ∑ x : ↥W', c x = 0 := by
      have hsort : ∑ x : ↥W', c x = ∑ z ∈ W', f z := Finset.sum_coe_sort W' f
      rw [hsort, Finset.sum_insert hp_notMem_W, hfp]
      have hrest : ∑ z ∈ W, f z = ∑ z ∈ W, w z :=
        Finset.sum_congr rfl fun z hz ↦
          ite_eq_right_iff.mpr fun hzp ↦ absurd (hzp ▸ hz) hp_notMem_W
      rw [hrest, hw_sum]
      linarith
    have hc_comb : Finset.univ.weightedVSub
        (fun x : ↥W' ↦ (x : EuclideanSpace ℝ (Fin d))) c = 0 := by
      rw [Finset.univ.weightedVSub_eq_linear_combination hc_sum]
      have hsort :
          ∑ x : ↥W', c x • (x : EuclideanSpace ℝ (Fin d)) = ∑ z ∈ W', f z • z :=
        Finset.sum_coe_sort W' (fun z ↦ f z • z)
      rw [hsort, Finset.sum_insert hp_notMem_W, hfp, neg_one_smul]
      have hrest : ∑ z ∈ W, f z • z = ∑ z ∈ W, w z • z :=
        Finset.sum_congr rfl fun z hz ↦ by
          congr 1
          exact ite_eq_right_iff.mpr fun hzp ↦ absurd (hzp ▸ hz) hp_notMem_W
      rw [hrest, hcomb, neg_add_cancel]
    have hzero := hW'aff Finset.univ c hc_sum hc_comb
      ⟨p, Finset.mem_coe.mpr (Finset.mem_insert_self p W)⟩ (Finset.mem_univ _)
    change f p = 0 at hzero
    linarith
  have hspan : affineSpan ℝ (convexHull ℝ (W : Set (EuclideanSpace ℝ (Fin d)))) = ⊤ := by
    rw [affineSpan_convexHull]
    exact affineSpan_eq_top_of_card_eq_add_one hWaff hWcard_eq
  rw [intrinsicInterior_eq_interior_of_affineSpan_eq_top hspan] at hpW
  exact ⟨W, hWP, hWcard_eq, hWaff, hpW⟩

private lemma exists_decomposition_of_mem_convexHull
    [DecidableEq (EuclideanSpace ℝ (Fin d))]
    {P : Finset (EuclideanSpace ℝ (Fin d))} {p x : EuclideanSpace ℝ (Fin d)}
    (hpP : p ∈ P) (hx : x ∈ convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin d)))) (hxp : x ≠ p) :
    ∃ y ∈ convexHull ℝ
        ((P.erase p : Finset (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))),
      ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ x = (1 - a) • p + a • y := by
  rw [Finset.convexHull_eq, Set.mem_ofPred_eq] at hx
  obtain ⟨w, hw_nonneg, hw_sum, hcomb⟩ := hx
  rw [Finset.centerMass_eq_of_sum_1 P id hw_sum] at hcomb
  simp only [id_eq] at hcomb
  have hP_eq : P = insert p (P.erase p) := (Finset.insert_erase hpP).symm
  have hnot : p ∉ P.erase p := Finset.notMem_erase p P
  have hw_split : w p + ∑ z ∈ P.erase p, w z = 1 := by
    conv_lhs => rw [← Finset.sum_insert (f := w) hnot, ← hP_eq]
    exact hw_sum
  have hcomb_split : w p • p + ∑ z ∈ P.erase p, w z • z = x := by
    conv_lhs => rw [← Finset.sum_insert (f := fun z ↦ w z • z) hnot, ← hP_eq]
    exact hcomb
  let a : ℝ := ∑ z ∈ P.erase p, w z
  have ha_nonneg : 0 ≤ a :=
    Finset.sum_nonneg fun z hz ↦ hw_nonneg z (Finset.erase_subset p P hz)
  have ha_pos : 0 < a := by
    refine lt_of_le_of_ne ha_nonneg fun ha₀ ↦ ?_
    have ha0' : ∑ z ∈ P.erase p, w z = 0 := ha₀.symm
    have hwz0 : ∀ z ∈ P.erase p, w z = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun z hz ↦
        hw_nonneg z (Finset.erase_subset p P hz)).mp ha0'
    have hwp1 : w p = 1 := by linarith
    have hsum_zero_erase : ∑ z ∈ P.erase p, w z • z = 0 :=
      Finset.sum_eq_zero fun z hz ↦ by rw [hwz0 z hz, zero_smul]
    have hx_eq : x = p := by
      calc x = w p • p + ∑ z ∈ P.erase p, w z • z := hcomb_split.symm
        _ = (1 : ℝ) • p + (0 : EuclideanSpace ℝ (Fin d)) := by rw [hwp1, hsum_zero_erase]
        _ = p := by simp
    exact hxp hx_eq
  have ha_le : a ≤ 1 := by
    have hwp_nonneg : 0 ≤ w p := hw_nonneg p hpP
    linarith
  let y : EuclideanSpace ℝ (Fin d) := a⁻¹ • ∑ z ∈ P.erase p, w z • z
  refine ⟨y, ?_, a, ha_pos, ha_le, ?_⟩
  · rw [Finset.convexHull_eq, Set.mem_ofPred_eq]
    refine ⟨fun z ↦ a⁻¹ * w z, fun z hz ↦ ?_, ?_, ?_⟩
    · exact mul_nonneg (inv_nonneg.mpr ha_pos.le) (hw_nonneg z (Finset.erase_subset p P hz))
    · rw [← Finset.mul_sum]
      exact inv_mul_cancel₀ ha_pos.ne'
    · rw [Finset.centerMass_eq_of_sum_1 _ id (by
        rw [← Finset.mul_sum]
        exact inv_mul_cancel₀ ha_pos.ne')]
      simp only [id_eq, mul_smul, ← Finset.smul_sum, y]
  · have hwp_eq : 1 - a = w p := by linarith
    have hay : a • y = ∑ z ∈ P.erase p, w z • z := smul_inv_smul₀ ha_pos.ne' _
    rw [hwp_eq, hay, hcomb_split]

/-- Under general position in positive dimension `0 < d`, a point `p ∈ P` lies in
`interior (convexHull ℝ P)` if and only if `p ∈ convexHull ℝ (P.erase p)`. -/
theorem IsInGeneralPositionSet.mem_interior_convexHull_iff_mem_convexHull_erase
    {P : Finset (EuclideanSpace ℝ (Fin d))} (hgp : IsInGeneralPositionSet P)
    (hd : 0 < d) {p : EuclideanSpace ℝ (Fin d)} (hpP : p ∈ P) :
    p ∈ interior (convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin d)))) ↔
      p ∈ convexHull ℝ
        ((P.erase p : Finset (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  constructor
  · intro hp_int
    obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp_int)
    let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    have hv_norm : ‖v‖ = 1 := by simp [v]
    have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hv_norm
    let t : ℝ := r / 2
    have ht_pos : 0 < t := by positivity
    have ht_lt : t < r := div_lt_self hr_pos one_lt_two
    have hmem1 : p + t • v ∈ convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin d))) := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht_pos, hv_norm, mul_one]
      exact ht_lt
    have hmem2 : p - t • v ∈ convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin d))) := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_pos ht_pos, hv_norm, mul_one]
      exact ht_lt
    have hne1 : p + t • v ≠ p := fun h ↦ by
      have htv : t • v = 0 := add_left_cancel (h.trans (add_zero p).symm)
      rcases smul_eq_zero.mp htv with htz | hvz
      · linarith
      · exact hv_ne hvz
    have hne2 : p - t • v ≠ p := fun h ↦ by
      have htv : -(t • v) = 0 := add_left_cancel ((sub_eq_add_neg p _).symm.trans
        (h.trans (add_zero p).symm))
      rcases smul_eq_zero.mp (neg_eq_zero.mp htv) with htz | hvz
      · linarith
      · exact hv_ne hvz
    obtain ⟨y₁, hy₁, a₁, ha₁_pos, -, hxy₁⟩ :=
      exists_decomposition_of_mem_convexHull hpP hmem1 hne1
    obtain ⟨y₂, hy₂, a₂, ha₂_pos, -, hxy₂⟩ :=
      exists_decomposition_of_mem_convexHull hpP hmem2 hne2
    let A : ℝ := a₁ + a₂
    have hA_pos : 0 < A := by positivity
    have hcomb : (a₁ / A) • y₁ + (a₂ / A) • y₂ = p := by
      have hsum : ((1 - a₁) • p + a₁ • y₁) + ((1 - a₂) • p + a₂ • y₂) =
          (p + t • v) + (p - t • v) := by
        rw [← hxy₁, ← hxy₂]
      have h2p : (p + t • v) + (p - t • v) = (2 : ℝ) • p := by
        rw [two_smul]
        abel
      have hAp : A • p = a₁ • y₁ + a₂ • y₂ := by
        have h1 : ((1 - a₁) • p + (1 - a₂) • p) + (a₁ • y₁ + a₂ • y₂) = (2 : ℝ) • p := by
          calc ((1 - a₁) • p + (1 - a₂) • p) + (a₁ • y₁ + a₂ • y₂)
              = ((1 - a₁) • p + a₁ • y₁) + ((1 - a₂) • p + a₂ • y₂) := by abel
            _ = (2 : ℝ) • p := hsum.trans h2p
        have h2 : (1 - a₁) • p + (1 - a₂) • p = (2 - A) • p := by
          rw [← add_smul]
          congr 1
          ring
        rw [h2, sub_smul, two_smul] at h1
        calc A • p = (p + p) - ((p + p) - A • p) := by abel
          _ = (p + p) - ((p + p) - (a₁ • y₁ + a₂ • y₂)) := by
              congr 1
              calc (p + p) - A • p
                  = ((p + p) - A • p + (a₁ • y₁ + a₂ • y₂)) - (a₁ • y₁ + a₂ • y₂) := by abel
                _ = (p + p) - (a₁ • y₁ + a₂ • y₂) := by rw [h1]
          _ = a₁ • y₁ + a₂ • y₂ := by abel
      calc (a₁ / A) • y₁ + (a₂ / A) • y₂
          = A⁻¹ • (a₁ • y₁ + a₂ • y₂) := by
            rw [smul_add, smul_smul, smul_smul]
            simp [div_eq_inv_mul]
        _ = A⁻¹ • (A • p) := by rw [← hAp]
        _ = p := inv_smul_smul₀ hA_pos.ne' p
    have hmem_p : (a₁ / A) • y₁ + (a₂ / A) • y₂ ∈ convexHull ℝ
        ((P.erase p : Finset (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) := by
      refine (convex_convexHull ℝ _) hy₁ hy₂ (by positivity) (by positivity) ?_
      calc a₁ / A + a₂ / A = (a₁ + a₂) / A := (add_div a₁ a₂ A).symm
        _ = 1 := div_self hA_pos.ne'
    exact hcomb ▸ hmem_p
  · intro hpconv
    obtain ⟨W, hWP, -, -, hpW⟩ :=
      IsInGeneralPositionSet.exists_card_eq_add_one_mem_interior_convexHull hgp hpP hpconv
    exact interior_mono (convexHull_mono (Finset.coe_subset.mpr
      (hWP.trans (Finset.erase_subset p P)))) hpW

/-- If `P : Finset (EuclideanSpace ℝ (Fin d))` is in general position and not in convex position,
then `0 < d`, `d + 2 ≤ P.card`, and there exists `p ∈ P` with `p ∈ interior (convexHull ℝ P)`. -/
theorem IsInGeneralPositionSet.exists_mem_interior_convexHull
    {P : Finset (EuclideanSpace ℝ (Fin d))} (hgp : IsInGeneralPositionSet P)
    (hnc : ¬ IsInConvexPositionSet P) :
    0 < d ∧ d + 2 ≤ P.card ∧
      ∃ p ∈ P, p ∈ interior (convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin d)))) := by
  classical
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact absurd (isInConvexPositionSet_fin_zero P) hnc
    · exact hd
  rw [isInConvexPositionSet_iff_notMem_convexHull_erase] at hnc
  push Not at hnc
  obtain ⟨p, hpP, hpconv⟩ := hnc
  obtain ⟨W, hWP, hWcard, -, hpW⟩ :=
    IsInGeneralPositionSet.exists_card_eq_add_one_mem_interior_convexHull hgp hpP hpconv
  have hp_notMem_W : p ∉ W := fun hpW' ↦ (Finset.mem_erase.mp (hWP hpW')).1 rfl
  have hcard : d + 2 ≤ P.card := by
    have hsub : insert p W ⊆ P :=
      Finset.insert_subset_iff.mpr ⟨hpP, hWP.trans (Finset.erase_subset p P)⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hp_notMem_W, hWcard] at hle
    exact hle
  have hp_int : p ∈ interior (convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin d)))) :=
    interior_mono (convexHull_mono (Finset.coe_subset.mpr
      (hWP.trans (Finset.erase_subset p P)))) hpW
  exact ⟨hd, hcard, p, hpP, hp_int⟩

/-- Under general position in `EuclideanSpace ℝ (Fin d)`, every finite point set `P` that is not
in convex position contains a subset `Q ⊆ P` of exact cardinality `d + 2` that is not in convex
position. -/
theorem IsInGeneralPositionSet.exists_card_eq_add_two_not_isInConvexPositionSet
    {P : Finset (EuclideanSpace ℝ (Fin d))} (hgp : IsInGeneralPositionSet P)
    (hnc : ¬ IsInConvexPositionSet P) :
    ∃ Q ⊆ P, Q.card = d + 2 ∧ ¬ IsInConvexPositionSet Q := by
  classical
  rw [isInConvexPositionSet_iff_notMem_convexHull_erase] at hnc
  push Not at hnc
  obtain ⟨p, hpP, hpconv⟩ := hnc
  obtain ⟨W, hWP, hWcard, -, hpW⟩ :=
    IsInGeneralPositionSet.exists_card_eq_add_one_mem_interior_convexHull hgp hpP hpconv
  have hp_notMem_W : p ∉ W := fun hpW' ↦ (Finset.mem_erase.mp (hWP hpW')).1 rfl
  let Q := insert p W
  have hQP : Q ⊆ P := Finset.insert_subset_iff.mpr ⟨hpP, hWP.trans (Finset.erase_subset p P)⟩
  have hQcard : Q.card = d + 2 := by
    rw [Finset.card_insert_of_notMem hp_notMem_W, hWcard]
  have hQnc : ¬ IsInConvexPositionSet Q := by
    rw [isInConvexPositionSet_iff_notMem_convexHull_erase]
    push Not
    refine ⟨p, Finset.mem_insert_self p W, ?_⟩
    rw [Finset.erase_insert hp_notMem_W]
    exact interior_subset hpW
  exact ⟨Q, hQP, hQcard, hQnc⟩

end CaratheodoryWitness

section SphericalCriteria

variable {d : ℕ}

/-- Any finite set of points of equal Euclidean norm in `EuclideanSpace ℝ (Fin d)` is in convex
position. -/
theorem isInConvexPositionSet_of_norm_eq
    {P : Finset (EuclideanSpace ℝ (Fin d))} {r : ℝ}
    (hr : ∀ p ∈ P, ‖p‖ = r) :
    IsInConvexPositionSet P := by
  classical
  rw [isInConvexPositionSet_iff_notMem_convexHull_erase]
  intro p hpP hpconv
  rw [Finset.convexHull_eq, Set.mem_ofPred_eq] at hpconv
  obtain ⟨w, hw_nonneg, hw_sum, hcomb⟩ := hpconv
  rw [Finset.centerMass_eq_of_sum_1 _ id hw_sum] at hcomb
  have hp_norm : ‖p‖ = r := hr p hpP
  have hsum_zero : ∑ q ∈ P.erase p, w q * (r ^ 2 - inner ℝ q p) = 0 := by
    have hinner_eq : ∑ q ∈ P.erase p, w q * inner ℝ q p = r ^ 2 := by
      calc ∑ q ∈ P.erase p, w q * inner ℝ q p
          = inner ℝ (∑ q ∈ P.erase p, w q • id q) p := by
            rw [sum_inner]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [real_inner_smul_left, id_eq]
        _ = inner ℝ p p := by rw [hcomb]
        _ = ‖p‖ ^ 2 := real_inner_self_eq_norm_sq p
        _ = r ^ 2 := by rw [hp_norm]
    calc ∑ q ∈ P.erase p, w q * (r ^ 2 - inner ℝ q p)
        = (∑ q ∈ P.erase p, w q) * r ^ 2 - ∑ q ∈ P.erase p, w q * inner ℝ q p := by
          simp_rw [mul_sub]
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = 1 * r ^ 2 - r ^ 2 := by rw [hw_sum, hinner_eq]
      _ = 0 := by ring
  have hnonneg : ∀ q ∈ P.erase p, 0 ≤ w q * (r ^ 2 - inner ℝ q p) := by
    intro q hq
    refine mul_nonneg (hw_nonneg q hq) ?_
    have hq_norm : ‖q‖ = r := hr q (Finset.erase_subset p P hq)
    have hcs : inner ℝ q p ≤ r ^ 2 := by
      calc inner ℝ q p ≤ ‖q‖ * ‖p‖ := real_inner_le_norm q p
        _ = r ^ 2 := by rw [hq_norm, hp_norm, sq]
    linarith
  obtain ⟨q₀, hq₀_mem, hq₀_ne⟩ : ∃ q₀ ∈ P.erase p, w q₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : ∑ q ∈ P.erase p, w q = 0 := Finset.sum_eq_zero hall
    linarith
  have hterm : w q₀ * (r ^ 2 - inner ℝ q₀ p) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero q₀ hq₀_mem
  have hinner_q₀ : inner ℝ q₀ p = r ^ 2 := by
    rcases mul_eq_zero.mp hterm with hw0 | hdiff0
    · exact absurd hw0 hq₀_ne
    · linarith
  have hq₀_norm : ‖q₀‖ = r := hr q₀ (Finset.erase_subset p P hq₀_mem)
  have hdist_sq : ‖q₀ - p‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hq₀_norm, hp_norm, hinner_q₀]
    ring
  have hsub_zero : q₀ - p = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hdist_sq)
  exact (Finset.mem_erase.mp hq₀_mem).1 (sub_eq_zero.mp hsub_zero)

private lemma affineIndependent_two_of_ne
    {a b : EuclideanSpace ℝ (Fin d)} (hab : a ≠ b) :
    AffineIndependent ℝ ![a, b] := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw_sum hw_comb
  rw [Finset.univ.weightedVSub_eq_linear_combination hw_sum] at hw_comb
  have hw01 : w 0 + w 1 = 0 := by simpa [Fin.sum_univ_two] using hw_sum
  have hcomb01 : w 0 • a + w 1 • b = 0 := by simpa [Fin.sum_univ_two] using hw_comb
  have hw1_eq : w 1 = -w 0 := by linarith
  have hab_eq : w 0 • (a - b) = 0 := by
    calc w 0 • (a - b) = w 0 • a + (-w 0) • b := by rw [smul_sub, neg_smul, sub_eq_add_neg]
      _ = w 0 • a + w 1 • b := by rw [hw1_eq]
      _ = 0 := hcomb01
  have hw0 : w 0 = 0 := (smul_eq_zero.mp hab_eq).resolve_right (sub_ne_zero.mpr hab)
  have hw1 : w 1 = 0 := by linarith
  intro i
  fin_cases i <;> simp [hw0, hw1]

private lemma affineIndependent_three_of_norm_eq
    {a b c : EuclideanSpace ℝ (Fin d)} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {r : ℝ} (ha : ‖a‖ = r) (hb : ‖b‖ = r) (hc : ‖c‖ = r) :
    AffineIndependent ℝ ![a, b, c] := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw_sum hw_comb
  rw [Finset.univ.weightedVSub_eq_linear_combination hw_sum] at hw_comb
  have hw012 : w 0 + w 1 + w 2 = 0 := by
    simpa [Fin.sum_univ_three, add_assoc] using hw_sum
  have hcomb012 : w 0 • a + w 1 • b + w 2 • c = 0 := by
    simpa [Fin.sum_univ_three, add_assoc] using hw_comb
  have h_ac : w 0 • a + w 2 • c = -(w 1 • b) := by
    calc w 0 • a + w 2 • c
        = (w 0 • a + w 1 • b + w 2 • c) - w 1 • b := by abel
      _ = 0 - w 1 • b := by rw [hcomb012]
      _ = -(w 1 • b) := zero_sub _
  have hinner_ac : 2 * inner ℝ a c = 2 * r ^ 2 - ‖a - c‖ ^ 2 := by
    have hns : ‖a - c‖ ^ 2 = ‖a‖ ^ 2 - 2 * inner ℝ a c + ‖c‖ ^ 2 := norm_sub_sq_real a c
    rw [ha, hc] at hns
    linarith
  have hnorm_lhs : ‖w 0 • a + w 2 • c‖ ^ 2 = w 1 ^ 2 * r ^ 2 - w 0 * w 2 * ‖a - c‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      ha, hc, real_inner_smul_left, real_inner_smul_right]
    have h1 : 2 * (w 0 * (w 2 * inner ℝ a c)) = w 0 * w 2 * (2 * inner ℝ a c) := by ring
    rw [h1, hinner_ac]
    have hw_eq : w 0 + w 2 = -w 1 := by linarith
    calc (|w 0| * r) ^ 2 + (w 0 * w 2 * (2 * r ^ 2 - ‖a - c‖ ^ 2)) + (|w 2| * r) ^ 2
        = (w 0 ^ 2 + 2 * w 0 * w 2 + w 2 ^ 2) * r ^ 2 - w 0 * w 2 * ‖a - c‖ ^ 2 := by
          simp only [mul_pow, sq_abs]
          ring
      _ = (w 0 + w 2) ^ 2 * r ^ 2 - w 0 * w 2 * ‖a - c‖ ^ 2 := by ring
      _ = (-w 1) ^ 2 * r ^ 2 - w 0 * w 2 * ‖a - c‖ ^ 2 := by rw [hw_eq]
      _ = w 1 ^ 2 * r ^ 2 - w 0 * w 2 * ‖a - c‖ ^ 2 := by ring
  have hnorm_rhs : ‖-(w 1 • b)‖ ^ 2 = w 1 ^ 2 * r ^ 2 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, hb, mul_pow, sq_abs]
  have hprod_zero : w 0 * w 2 * ‖a - c‖ ^ 2 = 0 := by
    have heq : w 1 ^ 2 * r ^ 2 - w 0 * w 2 * ‖a - c‖ ^ 2 = w 1 ^ 2 * r ^ 2 := by
      rw [← hnorm_lhs, h_ac, hnorm_rhs]
    linarith
  have hac_norm : ‖a - c‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hac))
  have hw0_or_hw2 : w 0 = 0 ∨ w 2 = 0 :=
    mul_eq_zero.mp ((mul_eq_zero.mp hprod_zero).resolve_right hac_norm)
  rcases hw0_or_hw2 with hw0 | hw2
  · have hw2_eq : w 2 = -w 1 := by linarith
    have hbc_eq : w 1 • (b - c) = 0 := by
      calc w 1 • (b - c) = w 1 • b + (-w 1) • c := by
            rw [smul_sub, neg_smul, sub_eq_add_neg]
        _ = 0 • a + w 1 • b + w 2 • c := by rw [zero_smul, zero_add, ← hw2_eq]
        _ = w 0 • a + w 1 • b + w 2 • c := by simp [hw0]
        _ = 0 := hcomb012
    have hw1 : w 1 = 0 := (smul_eq_zero.mp hbc_eq).resolve_right (sub_ne_zero.mpr hbc)
    have hw2 : w 2 = 0 := by linarith
    intro i
    fin_cases i <;> simp [hw0, hw1, hw2]
  · have hw1_eq : w 1 = -w 0 := by linarith
    have hab_eq : w 0 • (a - b) = 0 := by
      calc w 0 • (a - b) = w 0 • a + (-w 0) • b := by
            rw [smul_sub, neg_smul, sub_eq_add_neg]
        _ = w 0 • a + w 1 • b + 0 • c := by rw [zero_smul, add_zero, ← hw1_eq]
        _ = w 0 • a + w 1 • b + w 2 • c := by simp [hw2]
        _ = 0 := hcomb012
    have hw0 : w 0 = 0 := (smul_eq_zero.mp hab_eq).resolve_right (sub_ne_zero.mpr hab)
    have hw1 : w 1 = 0 := by linarith
    intro i
    fin_cases i <;> simp [hw0, hw1, hw2]

/-- Any finite set of points of equal Euclidean norm in `EuclideanSpace ℝ (Fin d)` has every
subset of cardinality at most `3` affinely independent over `ℝ`. -/
theorem affineIndependent_of_norm_eq_of_card_le_three
    {P : Finset (EuclideanSpace ℝ (Fin d))} {r : ℝ}
    (hr : ∀ p ∈ P, ‖p‖ = r) {s : Finset (EuclideanSpace ℝ (Fin d))}
    (hsP : s ⊆ P) (hscard : s.card ≤ 3) :
    AffineIndependent ℝ
      (fun x : (s : Set (EuclideanSpace ℝ (Fin d))) ↦ (x : EuclideanSpace ℝ (Fin d))) := by
  rcases Nat.lt_trichotomy s.card 2 with hlt2 | heq2 | hgt2
  · have hsub : Subsingleton (s : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [← Fintype.card_le_one_iff_subsingleton]
      have hcard : Fintype.card (s : Set (EuclideanSpace ℝ (Fin d))) = s.card :=
        Fintype.card_coe s
      omega
    exact affineIndependent_of_subsingleton ℝ _
  · let e : Fin 2 ≃ (s : Set (EuclideanSpace ℝ (Fin d))) :=
      (Fin.castOrderIso heq2.symm).toEquiv.trans s.equivFin.symm
    rw [← affineIndependent_equiv e]
    let p : Fin 2 → EuclideanSpace ℝ (Fin d) := fun i ↦ (e i : EuclideanSpace ℝ (Fin d))
    have hinj : Function.Injective p := Subtype.coe_injective.comp e.injective
    have hp_eq : p = ![p 0, p 1] := by
      ext i k
      fin_cases i <;> rfl
    change AffineIndependent ℝ p
    rw [hp_eq]
    exact affineIndependent_two_of_ne (hinj.ne (by decide))
  · have heq3 : s.card = 3 := by omega
    let e : Fin 3 ≃ (s : Set (EuclideanSpace ℝ (Fin d))) :=
      (Fin.castOrderIso heq3.symm).toEquiv.trans s.equivFin.symm
    rw [← affineIndependent_equiv e]
    let p : Fin 3 → EuclideanSpace ℝ (Fin d) := fun i ↦ (e i : EuclideanSpace ℝ (Fin d))
    have hinj : Function.Injective p := Subtype.coe_injective.comp e.injective
    have hp_eq : p = ![p 0, p 1, p 2] := by
      ext i k
      fin_cases i <;> rfl
    change AffineIndependent ℝ p
    rw [hp_eq]
    exact affineIndependent_three_of_norm_eq
      (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))
      (hr (p 0) (hsP (e 0).2)) (hr (p 1) (hsP (e 1).2)) (hr (p 2) (hsP (e 2).2))

/-- Every finite set of points of equal Euclidean norm in `EuclideanSpace ℝ (Fin 2)` is in general
position. -/
theorem isInGeneralPositionSet_fin_two_of_norm_eq
    {P : Finset (EuclideanSpace ℝ (Fin 2))} {r : ℝ}
    (hr : ∀ p ∈ P, ‖p‖ = r) :
    IsInGeneralPositionSet P :=
  isInGeneralPositionSet_iff.mpr fun _ hsP hscard ↦
    affineIndependent_of_norm_eq_of_card_le_three hr hsP hscard

end SphericalCriteria

end EuclideanSpace
