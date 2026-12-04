/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import PaperLib.Geometry.EuclideanConeSurface.ConvexPolyhedral

import Mathlib.Analysis.Convex.Topology
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Extrinsic 3D Convex Polyhedra and Boundary Hausdorff Area Bounds

This module develops concrete non-degenerate extrinsic $3$-dimensional convex polyhedra,
collinearity obstructions, and $2$-dimensional Euclidean Hausdorff surface-area bounds for
extrinsic realizations (`PolyhedralSurface.RealizesPolyhedralSphere`) under standard Lean axioms.

## Main definitions

- `PaperLib.PolyhedralSurface.unitSimplexBody3`: standard $3$-dimensional unit simplex
  $\mathrm{conv}\{0, e_0, e_1, e_2\} \subset \mathbb{R}^3$ as a `ConvexBody`.

## Main results

- `PaperLib.PolyhedralSurface.unitSimplexBody3_coe`,
  `PaperLib.PolyhedralSurface.isPolytope_unitSimplexBody3`,
  `PaperLib.PolyhedralSurface.mem_unitSimplexBody3_iff`,
  `PaperLib.PolyhedralSurface.mem_interior_unitSimplexBody3_iff`,
  `PaperLib.PolyhedralSurface.nonempty_interior_unitSimplexBody3`,
  `PaperLib.PolyhedralSurface.unitSimplexBody3_not_collinear`,
  `PaperLib.PolyhedralSurface.unitSimplexBody3_isExtrinsicConvexPolyhedron`: polytope structure,
  half-space and interior coordinate characterizations, nonempty interior, non-collinearity, and
  `IsExtrinsicConvexPolyhedron` for `unitSimplexBody3`.
- `PaperLib.PolyhedralSurface.not_realizesPolyhedralSphere_of_collinear`: no collinear convex
  body in $\mathbb{R}^3$ can realize an intrinsic convex polyhedral sphere.
- `PaperLib.PolyhedralSurface.frontier_euclideanHausdorffMeasure_le_of_oneLipschitz_homeo`,
  `PaperLib.PolyhedralSurface.euclideanHausdorffMeasure_eq_of_surfaceArea_eq`: $1$-Lipschitz
  boundary Hausdorff area upper bound and exact extended-real area lifting from positive finite
  boundary measure.
- `PaperLib.PolyhedralSurface.frontier_euclideanHausdorffMeasure_pos_of_nonempty_interior`,
  `PaperLib.PolyhedralSurface.frontier_euclideanHausdorffMeasure_lt_top_of_nonempty_interior`,
  `PaperLib.PolyhedralSurface.RealizesPolyhedralSphere.frontier_euclideanHausdorffMeasure_le`,
  `PaperLib.PolyhedralSurface.RealizesPolyhedralSphere.euclideanHausdorffMeasure_eq_frontier`,
  `PaperLib.PolyhedralSurface.RealizesPolyhedralSphere.surfaceArea_pos`: positivity and finiteness
  of $2$-dimensional Euclidean boundary Hausdorff measure for $3$-dimensional convex bodies,
  extended-real surface-area identification on $3$-dimensional realizations, and strict positivity
  of intrinsic surface area across all extrinsic realizations.

## References

- A. D. Alexandrov, *Convex Polyhedra*, Springer-Verlag, Berlin, 2005 [1950],
  DOI `10.1007/b137434`, ISBN `978-3-540-23158-5`.
- R. Schneider, *Convex Bodies: The Brunn--Minkowski Theory*, 2nd expanded ed., Encyclopedia of
  Mathematics and its Applications, vol. 151, Cambridge University Press, Cambridge, 2014,
  DOI `10.1017/cbo9781139003858`, ISBN `978-1-107-60101-7`.
-/

public section

universe u

open Set Metric Topology BigOperators MeasureTheory
open scoped EuclideanGeometry ENNReal

namespace PaperLib.PolyhedralSurface

open _root_.PolyhedralSurface

/-! ### 1. Standard Unit 3-Simplex as an Extrinsic Convex Polyhedron -/

private lemma vectorSpan_eq_top_of_nonempty_interior
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hint : (interior S).Nonempty) :
    vectorSpan ℝ S = ⊤ := by
  rcases hint with ⟨x, hx⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  rw [eq_top_iff]
  intro v _
  set c : ℝ := r / (2 * (‖v‖ + 1))
  have hc : 0 < c := div_pos hr (by positivity)
  have hxv : x + c • v ∈ S := by
    apply interior_subset (hball _)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hc.le]
    have h1 : c * ‖v‖ ≤ c * (‖v‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hc.le
    have h2 : c * (‖v‖ + 1) = r / 2 := by
      dsimp [c]
      field_simp
    linarith
  have hmem := Submodule.smul_mem (vectorSpan ℝ S) c⁻¹
    (by
      simpa [vsub_eq_sub, add_sub_cancel_left] using
        vsub_mem_vectorSpan ℝ hxv (interior_subset hx))
  rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at hmem

/-- Concrete $3$-dimensional standard unit simplex $\mathrm{conv}\{0, e_0, e_1, e_2\} \subset
\mathbb{R}^3$ as a `ConvexBody`. -/
noncomputable def unitSimplexBody3 : ConvexBody (EuclideanSpace ℝ (Fin 3)) where
  carrier := convexHull ℝ ({0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
    EuclideanSpace.single 2 1} : Set (EuclideanSpace ℝ (Fin 3)))
  convex' := convex_convexHull ℝ _
  isCompact' := by
    let verts : Finset (EuclideanSpace ℝ (Fin 3)) :=
      {0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1}
    simpa only [verts, Finset.coe_insert, Finset.coe_singleton] using
      verts.finite_toSet.isCompact_convexHull ℝ
  nonempty' := ⟨0, subset_convexHull ℝ _ (by simp)⟩

/-- Underlying set characterization of `unitSimplexBody3`. -/
@[simp]
theorem unitSimplexBody3_coe :
    (unitSimplexBody3 : Set (EuclideanSpace ℝ (Fin 3))) =
      convexHull ℝ ({0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
        EuclideanSpace.single 2 1} : Set (EuclideanSpace ℝ (Fin 3))) := by
  rfl

/-- `unitSimplexBody3` is a convex polytope in $\mathbb{R}^3$. -/
theorem isPolytope_unitSimplexBody3 :
    Convex.IsPolytope (unitSimplexBody3 : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [unitSimplexBody3_coe]
  simpa only [Finset.coe_insert, Finset.coe_singleton] using
    Convex.isPolytope_convexHull_finset
      ({0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
        EuclideanSpace.single 2 1} : Finset (EuclideanSpace ℝ (Fin 3)))

/-- Half-space coordinate characterization of `unitSimplexBody3`: $x \in \Delta^3$ if and only
if $x_j \ge 0$ for each $j \in \mathrm{Fin}\,3$ and $\sum_{j=0}^2 x_j \le 1$. -/
theorem mem_unitSimplexBody3_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ unitSimplexBody3 ↔ (∀ j : Fin 3, 0 ≤ x j) ∧ ∑ j : Fin 3, x j ≤ 1 := by
  constructor
  · intro hx
    let H : Set (EuclideanSpace ℝ (Fin 3)) := {y | (∀ j : Fin 3, 0 ≤ y j) ∧ ∑ j : Fin 3, y j ≤ 1}
    have hH_conv : Convex ℝ H := by
      intro y hy z hz a b ha hb hab
      refine ⟨fun j ↦ add_nonneg (mul_nonneg ha (hy.1 j)) (mul_nonneg hb (hz.1 j)), ?_⟩
      calc
        ∑ j : Fin 3, (a • y + b • z) j
            = a * (∑ j : Fin 3, y j) + b * (∑ j : Fin 3, z j) := by
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
                ← Finset.mul_sum]
        _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hy.2 ha)
              (mul_le_mul_of_nonneg_left hz.2 hb)
        _ = 1 := by linarith
    have hsub : ({0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
        EuclideanSpace.single 2 1} : Set (EuclideanSpace ℝ (Fin 3))) ⊆ H := by
      intro v hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact ⟨fun _ ↦ le_rfl, by simp⟩
      · refine ⟨fun j ↦ ?_, by simp⟩
        fin_cases j <;> simp
      · refine ⟨fun j ↦ ?_, by simp⟩
        fin_cases j <;> simp
      · refine ⟨fun j ↦ ?_, by simp⟩
        fin_cases j <;> simp
    have hhull : (unitSimplexBody3 : Set (EuclideanSpace ℝ (Fin 3))) ⊆ H := by
      rw [unitSimplexBody3_coe]
      exact convexHull_min hsub hH_conv
    exact hhull (SetLike.mem_coe.mpr hx)
  · rintro ⟨hnonneg, hsum⟩
    let w : Fin 4 → ℝ := ![1 - (x 0 + x 1 + x 2), x 0, x 1, x 2]
    let pts : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
      ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1]
    have hsum3 : x 0 + x 1 + x 2 ≤ 1 := by
      simpa [Fin.sum_univ_three, add_assoc] using hsum
    have hw_sum : ∑ i : Fin 4, w i = 1 := by
      rw [Fin.sum_univ_four]
      dsimp [w]
      ring
    have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ w i := fun i _ ↦ by
      fin_cases i
      · dsimp [w]; linarith
      · exact hnonneg 0
      · exact hnonneg 1
      · exact hnonneg 2
    have hpts_mem : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
        pts i ∈ (unitSimplexBody3 : Set (EuclideanSpace ℝ (Fin 3))) := fun i _ ↦ by
      rw [unitSimplexBody3_coe]
      apply subset_convexHull ℝ _
      fin_cases i <;> simp [pts]
    have hcomb : (Finset.univ : Finset (Fin 4)).centerMass w pts ∈
        (unitSimplexBody3 : Set (EuclideanSpace ℝ (Fin 3))) :=
      unitSimplexBody3.convex.centerMass_mem hw_nonneg (by rw [hw_sum]; exact zero_lt_one) hpts_mem
    have heq : (Finset.univ : Finset (Fin 4)).centerMass w pts = x := by
      rw [Finset.centerMass, hw_sum, inv_one, one_smul, Fin.sum_univ_four]
      ext j
      fin_cases j <;> simp [w, pts]
    rw [heq] at hcomb
    exact SetLike.mem_coe.mp hcomb

/-- Coordinate characterization of the interior of `unitSimplexBody3`. -/
theorem mem_interior_unitSimplexBody3_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ interior (unitSimplexBody3 : Set (EuclideanSpace ℝ (Fin 3))) ↔
      (∀ j : Fin 3, 0 < x j) ∧ ∑ j : Fin 3, x j < 1 := by
  constructor
  · intro hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    refine ⟨fun j ↦ ?_, ?_⟩
    · have hpt : x - (r / 2) • EuclideanSpace.single j (1 : ℝ) ∈
          (unitSimplexBody3 : Set (EuclideanSpace ℝ (Fin 3))) := by
        apply interior_subset (hball _)
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (by positivity), PiLp.norm_single, norm_one, mul_one]
        linarith
      have hmem := (mem_unitSimplexBody3_iff.mp (SetLike.mem_coe.mp hpt)).1 j
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
        ↓reduceIte, mul_one] at hmem
      linarith
    · have hpt : x + (r / 2) • EuclideanSpace.single 0 (1 : ℝ) ∈
          (unitSimplexBody3 : Set (EuclideanSpace ℝ (Fin 3))) := by
        apply interior_subset (hball _)
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity), PiLp.norm_single, norm_one, mul_one]
        linarith
      have hmem := (mem_unitSimplexBody3_iff.mp (SetLike.mem_coe.mp hpt)).2
      rw [Fin.sum_univ_three] at hmem ⊢
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
        Fin.isValue] at hmem
      norm_num at hmem
      linarith
  · rintro ⟨hpos, hsum⟩
    let U : Set (EuclideanSpace ℝ (Fin 3)) :=
      {y | (∀ j : Fin 3, 0 < y j) ∧ ∑ j : Fin 3, y j < 1}
    have hU_eq : U = (⋂ j : Fin 3, (fun y : EuclideanSpace ℝ (Fin 3) ↦ y j) ⁻¹' Ioi 0) ∩
        ((fun y : EuclideanSpace ℝ (Fin 3) ↦ ∑ j : Fin 3, y j) ⁻¹' Iio 1) := by
      ext y
      simp [U]
    have hU_open : IsOpen U := by
      rw [hU_eq]
      refine IsOpen.inter (isOpen_iInter_of_finite fun j ↦ ?_) ?_
      · exact isOpen_Ioi.preimage (EuclideanSpace.proj j).continuous
      · exact isOpen_Iio.preimage (by fun_prop)
    have hU_sub : U ⊆ (unitSimplexBody3 : Set (EuclideanSpace ℝ (Fin 3))) := fun y hy ↦
      SetLike.mem_coe.mpr (mem_unitSimplexBody3_iff.mpr ⟨fun j ↦ (hy.1 j).le, hy.2.le⟩)
    exact mem_interior.mpr ⟨U, hU_sub, hU_open, ⟨hpos, hsum⟩⟩

/-- `unitSimplexBody3` has nonempty interior in $\mathbb{R}^3$ (witnessed by its barycenter). -/
theorem nonempty_interior_unitSimplexBody3 :
    (interior (unitSimplexBody3 : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty := by
  let c : EuclideanSpace ℝ (Fin 3) := (1 / 4 : ℝ) •
    (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1 + EuclideanSpace.single 2 1)
  refine ⟨c, mem_interior_unitSimplexBody3_iff.mpr ⟨fun j ↦ ?_, ?_⟩⟩
  · fin_cases j <;> simp [c]
  · rw [Fin.sum_univ_three]
    simp only [c, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, PiLp.single_apply, Fin.isValue]
    norm_num

/-- `unitSimplexBody3` is not collinear in $\mathbb{R}^3$. -/
theorem unitSimplexBody3_not_collinear :
    ¬ Collinear ℝ (unitSimplexBody3 : Set (EuclideanSpace ℝ (Fin 3))) := by
  intro hcol
  have hle := collinear_iff_finrank_le_one.mp hcol
  rw [vectorSpan_eq_top_of_nonempty_interior nonempty_interior_unitSimplexBody3,
    finrank_top, finrank_euclideanSpace_fin] at hle
  omega

/-- The standard $3$-simplex `unitSimplexBody3` is an `IsExtrinsicConvexPolyhedron`. -/
theorem unitSimplexBody3_isExtrinsicConvexPolyhedron :
    IsExtrinsicConvexPolyhedron unitSimplexBody3 :=
  isExtrinsicConvexPolyhedron_iff.mpr ⟨isPolytope_unitSimplexBody3, unitSimplexBody3_not_collinear⟩

/-! ### 2. Non-Collinearity Obstruction and 2D Euclidean Hausdorff Area Bounds -/

/-- Any collinear convex body `K` in $\mathbb{R}^3$ cannot satisfy
`RealizesPolyhedralSphere K P`. -/
theorem not_realizesPolyhedralSphere_of_collinear
    {K : ConvexBody (EuclideanSpace ℝ (Fin 3))}
    (hcol : Collinear ℝ (K : Set (EuclideanSpace ℝ (Fin 3))))
    (P : ConvexPolyhedralSphere.{u}) :
    ¬ RealizesPolyhedralSphere K P := by
  intro hR
  rw [realizesPolyhedralSphere_def] at hR
  have hle :
      Module.finrank ℝ (affineSpan ℝ (K : Set (EuclideanSpace ℝ (Fin 3)))).direction ≤ 1 := by
    rw [direction_affineSpan]
    exact collinear_iff_finrank_le_one.mp hcol
  rcases hR with ⟨hint, _⟩ | ⟨hdim2, _⟩
  · rw [direction_affineSpan, vectorSpan_eq_top_of_nonempty_interior hint, finrank_top,
      finrank_euclideanSpace_fin] at hle
    omega
  · omega

/-- For any `1`-Lipschitz homeomorphism `e : P ≃ₜ frontier K`, the $2$-dimensional Euclidean
Hausdorff measure of `frontier K` is bounded above by `μHE[2] (Set.univ : Set P)`. -/
theorem frontier_euclideanHausdorffMeasure_le_of_oneLipschitz_homeo
    {K : ConvexBody (EuclideanSpace ℝ (Fin 3))} {P : ConvexPolyhedralSphere.{u}}
    (e : P ≃ₜ frontier (K : Set (EuclideanSpace ℝ (Fin 3))))
    (hLip : ∀ x y : P, dist (e x : EuclideanSpace ℝ (Fin 3)) (e y) ≤ dist x y) :
    μHE[2] (frontier (K : Set (EuclideanSpace ℝ (Fin 3)))) ≤ μHE[2] (Set.univ : Set P) := by
  let f : P → EuclideanSpace ℝ (Fin 3) := fun x ↦ (e x).1
  have hf_lip : LipschitzWith 1 f :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul]
      exact hLip x y
  have hf_img : f '' (Set.univ : Set P) = frontier (K : Set (EuclideanSpace ℝ (Fin 3))) := by
    ext y
    simp only [Set.mem_image, Set.mem_univ, true_and, f]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ (e x).2, fun hy ↦ ⟨e.symm ⟨y, hy⟩, by simp⟩⟩
  have hH : μH[2] (frontier (K : Set (EuclideanSpace ℝ (Fin 3)))) ≤ μH[2] (Set.univ : Set P) := by
    rw [← hf_img]
    simpa using hf_lip.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 2) (Set.univ : Set P)
  rw [TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure 2,
    TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure 2]
  simp only [smul_apply, smul_eq_mul, Nat.cast_ofNat]
  gcongr

/-- Whenever `0 < μHE[2] (frontier K) < ⊤`, the real-valued area equality
`P.surfaceArea = (μHE[2] (frontier K)).toReal` lifts to exact extended-real equality
`μHE[2] (Set.univ : Set P) = μHE[2] (frontier K)`. -/
theorem euclideanHausdorffMeasure_eq_of_surfaceArea_eq
    {K : ConvexBody (EuclideanSpace ℝ (Fin 3))} {P : ConvexPolyhedralSphere.{u}}
    (hpos : 0 < μHE[2] (frontier (K : Set (EuclideanSpace ℝ (Fin 3)))))
    (hlt : μHE[2] (frontier (K : Set (EuclideanSpace ℝ (Fin 3)))) < ⊤)
    (harea : P.surfaceArea = (μHE[2] (frontier (K : Set (EuclideanSpace ℝ (Fin 3))))).toReal) :
    μHE[2] (Set.univ : Set P) = μHE[2] (frontier (K : Set (EuclideanSpace ℝ (Fin 3)))) := by
  rw [ConvexPolyhedralSphere.surfaceArea_def] at harea
  have hP_ne_top : μHE[2] (Set.univ : Set P) ≠ ⊤ := by
    intro htop
    have hreal_pos : 0 < (μHE[2] (frontier (K : Set (EuclideanSpace ℝ (Fin 3))))).toReal :=
      ENNReal.toReal_pos hpos.ne' hlt.ne
    rw [htop, ENNReal.toReal_top] at harea
    linarith
  exact (ENNReal.toReal_eq_toReal_iff' hP_ne_top hlt.ne).mp harea

/-- Every $3$-dimensional `ConvexBody` in $\mathbb{R}^3$ with nonempty interior has strictly
positive $2$-dimensional Euclidean boundary Hausdorff measure. -/
theorem frontier_euclideanHausdorffMeasure_pos_of_nonempty_interior
    {K : ConvexBody (EuclideanSpace ℝ (Fin 3))}
    (hint : (interior (K : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty) :
    0 < μHE[2] (frontier (K : Set (EuclideanSpace ℝ (Fin 3)))) := by
  rcases hint with ⟨x, hx⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hsub : Metric.ball x r ⊆ (K : Set (EuclideanSpace ℝ (Fin 3))) :=
    hball.trans interior_subset
  have hball_int : (interior (Metric.ball x r)).Nonempty :=
    ⟨x, by rw [(isOpen_ball (x := x) (ε := r)).interior_eq]; exact Metric.mem_ball_self hr⟩
  have hmono : μHE[2] (frontier (Metric.ball x r)) ≤
      μHE[2] (frontier (K : Set (EuclideanSpace ℝ (Fin 3)))) :=
    frontierArea_le_of_subset (convex_ball x r) K.convex hball_int K.isCompact.isBounded hsub
  have hperim : μHE[2] (frontier (Metric.ball x r)) =
      TauCeti.perimeter volume (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
        (Metric.ball x r) := by
    simpa [finrank_euclideanSpace_fin] using
      ((convex_ball x r).perimeter_eq_euclideanHausdorffMeasure_frontier isOpen_ball).symm
  have hball_eq :
      TauCeti.perimeter volume (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
          (Metric.ball x r) =
        (3 : ℝ≥0∞) * ENNReal.ofReal (r ^ 2) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    simpa [finrank_euclideanSpace_fin] using TauCeti.perimeter_ball hr (c := x)
  have hvol_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr one_pos)
  have hpos_ball : 0 < μHE[2] (frontier (Metric.ball x r)) := by
    rw [hperim, hball_eq]
    have hr2 : (0 : ℝ≥0∞) < ENNReal.ofReal (r ^ 2) := ENNReal.ofReal_pos.mpr (sq_pos_of_pos hr)
    positivity
  exact hpos_ball.trans_le hmono

/-- Every $3$-dimensional `ConvexBody` in $\mathbb{R}^3$ with nonempty interior has finite
$2$-dimensional Euclidean boundary Hausdorff measure. -/
theorem frontier_euclideanHausdorffMeasure_lt_top_of_nonempty_interior
    {K : ConvexBody (EuclideanSpace ℝ (Fin 3))}
    (hint : (interior (K : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty) :
    μHE[2] (frontier (K : Set (EuclideanSpace ℝ (Fin 3)))) < ⊤ := by
  have hclosure : closure (interior (K : Set (EuclideanSpace ℝ (Fin 3)))) =
      (K : Set (EuclideanSpace ℝ (Fin 3))) :=
    (K.convex.closure_interior_eq_closure_of_nonempty_interior hint).trans K.isClosed.closure_eq
  have hfrontier : frontier (interior (K : Set (EuclideanSpace ℝ (Fin 3)))) =
      frontier (K : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [frontier, frontier, hclosure, interior_interior, K.isClosed.closure_eq]
  rw [← hfrontier]
  simpa [finrank_euclideanSpace_fin] using
    K.convex.interior.euclideanHausdorffMeasure_frontier_lt_top_of_isOpen isOpen_interior
      (K.isCompact.isBounded.subset interior_subset)

/-- On the $3$-dimensional regime `(interior K).Nonempty`, `RealizesPolyhedralSphere K P` implies
`μHE[2] (frontier K) ≤ μHE[2] (Set.univ : Set P)`. -/
theorem RealizesPolyhedralSphere.frontier_euclideanHausdorffMeasure_le
    {K : ConvexBody (EuclideanSpace ℝ (Fin 3))} {P : ConvexPolyhedralSphere.{u}}
    (hR : RealizesPolyhedralSphere K P)
    (hint : (interior (K : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty) :
    μHE[2] (frontier (K : Set (EuclideanSpace ℝ (Fin 3)))) ≤ μHE[2] (Set.univ : Set P) := by
  rw [realizesPolyhedralSphere_def] at hR
  rcases hR with ⟨_, e, _, hLip, _, _, _⟩ | ⟨hdim2, _⟩
  · exact frontier_euclideanHausdorffMeasure_le_of_oneLipschitz_homeo e hLip
  · have htop : Module.finrank ℝ
        (affineSpan ℝ (K : Set (EuclideanSpace ℝ (Fin 3)))).direction = 3 := by
      rw [direction_affineSpan, vectorSpan_eq_top_of_nonempty_interior hint, finrank_top,
        finrank_euclideanSpace_fin]
    omega

/-- On the $3$-dimensional regime `(interior K).Nonempty`, `RealizesPolyhedralSphere K P` forces
exact extended-real equality `μHE[2] (Set.univ : Set P) = μHE[2] (frontier K)`. -/
theorem RealizesPolyhedralSphere.euclideanHausdorffMeasure_eq_frontier
    {K : ConvexBody (EuclideanSpace ℝ (Fin 3))} {P : ConvexPolyhedralSphere.{u}}
    (hR : RealizesPolyhedralSphere K P)
    (hint : (interior (K : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty) :
    μHE[2] (Set.univ : Set P) = μHE[2] (frontier (K : Set (EuclideanSpace ℝ (Fin 3)))) :=
  euclideanHausdorffMeasure_eq_of_surfaceArea_eq
    (frontier_euclideanHausdorffMeasure_pos_of_nonempty_interior hint)
    (frontier_euclideanHausdorffMeasure_lt_top_of_nonempty_interior hint)
    (hR.surfaceArea_eq_frontierArea_of_nonempty_interior hint)

/-- Every extrinsic polyhedral realization `RealizesPolyhedralSphere K P` (whether $3$-dimensional
or planar) has strictly positive intrinsic surface area `0 < P.surfaceArea`. -/
theorem RealizesPolyhedralSphere.surfaceArea_pos
    {K : ConvexBody (EuclideanSpace ℝ (Fin 3))} {P : ConvexPolyhedralSphere.{u}}
    (hR : RealizesPolyhedralSphere K P) :
    0 < P.surfaceArea := by
  rw [realizesPolyhedralSphere_def] at hR
  rcases hR with ⟨hint, _, _, _, _, _, harea⟩ | ⟨_, _, K₂, hne₂, _, hint₂, _, _, ⟨f⟩⟩
  · rw [harea]
    exact ENNReal.toReal_pos
      (frontier_euclideanHausdorffMeasure_pos_of_nonempty_interior hint).ne'
      (frontier_euclideanHausdorffMeasure_lt_top_of_nonempty_interior hint).ne
  · have hfr : Nonempty (frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2)))) := hne₂
    rw [ConvexPolyhedralSphere.surfaceArea_eq_two_mul_volume_of_planarDouble K₂ f]
    have hvol_pos : 0 < volume (K₂ : Set (EuclideanSpace ℝ (Fin 2))) :=
      (isOpen_interior.measure_pos volume hint₂).trans_le (measure_mono interior_subset)
    have hvol_lt : volume (K₂ : Set (EuclideanSpace ℝ (Fin 2))) < ⊤ :=
      K₂.isCompact.measure_lt_top
    exact mul_pos two_pos (ENNReal.toReal_pos hvol_pos.ne' hvol_lt.ne)

-- Non-vacuity and sharpness witnesses under standard Lean axioms.
example :
    IsExtrinsicConvexPolyhedron unitSimplexBody3 ∧
      (interior (unitSimplexBody3 : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty ∧
      0 < μHE[2] (frontier (unitSimplexBody3 : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      μHE[2] (frontier (unitSimplexBody3 : Set (EuclideanSpace ℝ (Fin 3)))) < ⊤ :=
  ⟨unitSimplexBody3_isExtrinsicConvexPolyhedron, nonempty_interior_unitSimplexBody3,
    frontier_euclideanHausdorffMeasure_pos_of_nonempty_interior nonempty_interior_unitSimplexBody3,
    frontier_euclideanHausdorffMeasure_lt_top_of_nonempty_interior
      nonempty_interior_unitSimplexBody3⟩

example (P : ConvexPolyhedralSphere.{0}) :
    ¬ RealizesPolyhedralSphere (ConvexBody.singleton (0 : EuclideanSpace ℝ (Fin 3))) P :=
  not_realizesPolyhedralSphere_of_collinear
    (by rw [ConvexBody.coe_singleton]; exact collinear_singleton ℝ 0) P

end PaperLib.PolyhedralSurface
