module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.Simplex
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.Incenter.Basic

import PaperLib.Geometry.Euclidean.Tetrahedron
import Mathlib.Geometry.Euclidean.Angle.Incenter
import Mathlib.Geometry.Euclidean.Simplex
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.Triangle

/-!
# Simplex Incenter, Contact Simplex, and Euler's Inequality

This module develops signed-distance containment criteria, the contact simplex (pedal simplex of
incircle/insphere touchpoints), Euler's inequality in arbitrary dimensions, and triangle contact
angles and sine formulas for `Affine.Simplex` and `Affine.Triangle`.

## Main declarations

* **Signed-distance and containment API**:
  - `PaperLib.Affine.Simplex.signedInfDist_affineCombination_height`,
    `PaperLib.Affine.Simplex.sum_inv_height_mul_signedInfDist_eq_one`,
    `PaperLib.Affine.Simplex.mem_closedInterior_iff_forall_signedInfDist_nonneg`,
    `PaperLib.Affine.Simplex.mem_interior_iff_forall_signedInfDist_pos`,
    `PaperLib.Affine.Simplex.dist_le_circumradius_of_mem_closedInterior`,
    `PaperLib.Affine.Simplex.le_inradius_of_closedBall_inter_subset_closedInterior`,
    `PaperLib.Affine.Simplex.le_inradius_of_sphere_inter_subset_closedInterior`,
    `PaperLib.Affine.Simplex.sum_excenterWeights_empty_smul_vsub_eq_zero`,
    `PaperLib.Affine.Simplex.sum_excenterWeights_empty_mul_dist_sq`.
* **Contact simplex**:
  - `PaperLib.Affine.Simplex.incenter_vsub_touchpoint_eq_inradius_div_height_smul`,
    `PaperLib.Affine.Simplex.inner_incenter_vsub_touchpoint_vsub_incenter_of_ne`,
    `PaperLib.Affine.Simplex.inner_incenter_vsub_touchpoint_self_vsub_incenter`,
    `PaperLib.Affine.Simplex.affineIndependent_touchpoint_empty`,
    `PaperLib.Affine.Simplex.contactSimplex`, `PaperLib.Affine.Simplex.contactSimplex_def`,
    `PaperLib.Affine.contactSimplex_points`, `PaperLib.Affine.Simplex.contactSimplex_map`,
    `PaperLib.Affine.Simplex.contactSimplex_reindex`,
    `PaperLib.Affine.Simplex.affineSpan_range_contactSimplex`,
    `PaperLib.Affine.Simplex.contactSimplex_circumcenter`,
    `PaperLib.Affine.Simplex.contactSimplex_circumradius`,
    `PaperLib.Affine.Simplex.contactSimplex_circumsphere`,
    `PaperLib.Affine.Simplex.incenter_eq_affineCombination_contactSimplex`,
    `PaperLib.Affine.Simplex.incenter_mem_interior_contactSimplex`.
* **Euler's inequality for simplices**:
  - `PaperLib.Affine.Simplex.dist_incenter_circumcenter_sq_add_mul_inradius_sq_le_circumradius_sq`,
    `PaperLib.Affine.Simplex.mul_inradius_le_circumradius`,
    `PaperLib.Affine.Simplex.inradius_le_circumradius`,
    `PaperLib.Affine.Simplex.inradius_lt_circumradius`.
* **Triangle contact angles, sine formula, and concrete witness**:
  - `PaperLib.Affine.Triangle.angle_contactSimplex`,
    `PaperLib.Affine.Triangle.inradius_div_circumradius_eq_sin`,
    `PaperLib.Affine.Triangle.equilateralTriangle2DVertices`,
    `PaperLib.Affine.Triangle.equilateralTriangle2D`,
    `PaperLib.Affine.Triangle.two_mul_inradius_equilateralTriangle2D`,
    `PaperLib.Affine.Triangle.angle_contactSimplex_equilateralTriangle2D`.
-/

public section

open EuclideanGeometry Affine
open Affine.Simplex
open scoped EuclideanGeometry Finset RealInnerProductSpace

namespace PaperLib.Affine.Simplex

section SignedDistContainment

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- For any affine combination of the vertices of an $n$-simplex ($n \ge 1$) with weights summing
to $1$, the signed distance to the $i$-th opposite face equals $w_i \cdot h_i$. -/
theorem signedInfDist_affineCombination_height {n : ℕ} [NeZero n] (s : Simplex ℝ P n)
    (i : Fin (n + 1)) {w : Fin (n + 1) → ℝ} (hw : ∑ j, w j = 1) :
    s.signedInfDist i (Finset.univ.affineCombination ℝ s.points w) = w i * s.height i := by
  rw [s.signedInfDist_affineCombination i hw, height, altitudeFoot, dist_eq_norm_vsub V]

/-- For every point in the affine span of an $n$-simplex ($n \ge 1$), the height-normalized
signed distances to the facets sum to $1$. -/
theorem sum_inv_height_mul_signedInfDist_eq_one {n : ℕ} [NeZero n] (s : Simplex ℝ P n) {x : P}
    (hx : x ∈ affineSpan ℝ (Set.range s.points)) :
    ∑ i, (s.height i)⁻¹ * s.signedInfDist i x = 1 := by
  obtain ⟨w, hw, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hx
  have hterm : ∀ i, (s.height i)⁻¹ *
      s.signedInfDist i (Finset.univ.affineCombination ℝ s.points w) = w i := by
    intro i
    rw [signedInfDist_affineCombination_height s i hw, mul_comm (w i),
      inv_mul_cancel_left₀ (s.height_pos i).ne']
  simp_rw [hterm, hw]

/-- A point belongs to the closed interior of an $n$-simplex ($n \ge 1$) if and only if it lies
in the affine span of the vertices and has nonnegative signed distance to every facet. -/
theorem mem_closedInterior_iff_forall_signedInfDist_nonneg {n : ℕ} [NeZero n] (s : Simplex ℝ P n)
    {x : P} :
    x ∈ s.closedInterior ↔
      x ∈ affineSpan ℝ (Set.range s.points) ∧ ∀ i, 0 ≤ s.signedInfDist i x := by
  constructor
  · intro hx
    have hx_span : x ∈ affineSpan ℝ (Set.range s.points) := s.closedInterior_subset_affineSpan hx
    obtain ⟨w, hw, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hx_span
    rw [s.affineCombination_mem_closedInterior_iff hw] at hx
    refine ⟨hx_span, fun i ↦ ?_⟩
    rw [signedInfDist_affineCombination_height s i hw]
    exact mul_nonneg (hx i).1 (s.height_pos i).le
  · rintro ⟨hx_span, hpos⟩
    obtain ⟨w, hw, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hx_span
    rw [s.affineCombination_mem_closedInterior_iff hw]
    have hw_nonneg : ∀ i, 0 ≤ w i := by
      intro i
      have hi := hpos i
      rw [signedInfDist_affineCombination_height s i hw] at hi
      exact nonneg_of_mul_nonneg_left hi (s.height_pos i)
    refine fun i ↦ ⟨hw_nonneg i, ?_⟩
    calc
      w i ≤ ∑ j, w j := Finset.single_le_sum (fun j _ ↦ hw_nonneg j) (Finset.mem_univ i)
      _ = 1 := hw

/-- A point belongs to the open interior of an $n$-simplex ($n \ge 1$) if and only if it lies
in the affine span of the vertices and has strictly positive signed distance to every facet. -/
theorem mem_interior_iff_forall_signedInfDist_pos {n : ℕ} [NeZero n] (s : Simplex ℝ P n) {x : P} :
    x ∈ s.interior ↔ x ∈ affineSpan ℝ (Set.range s.points) ∧ ∀ i, 0 < s.signedInfDist i x := by
  constructor
  · intro hx
    have hx_span : x ∈ affineSpan ℝ (Set.range s.points) :=
      s.closedInterior_subset_affineSpan (s.interior_subset_closedInterior hx)
    obtain ⟨w, hw, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hx_span
    rw [s.affineCombination_mem_interior_iff hw] at hx
    refine ⟨hx_span, fun i ↦ ?_⟩
    rw [signedInfDist_affineCombination_height s i hw]
    exact mul_pos (hx i).1 (s.height_pos i)
  · rintro ⟨hx_span, hpos⟩
    obtain ⟨w, hw, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hx_span
    rw [s.affineCombination_mem_interior_iff hw]
    have hw_pos : ∀ i, 0 < w i := by
      intro i
      have hi := hpos i
      rw [signedInfDist_affineCombination_height s i hw] at hi
      exact pos_of_mul_pos_left hi (s.height_pos i).le
    refine fun i ↦ ⟨hw_pos i, ?_⟩
    obtain ⟨j, hji⟩ := exists_ne i
    calc
      w i < ∑ k, w k :=
        Finset.single_lt_sum hji (Finset.mem_univ i) (Finset.mem_univ j) (hw_pos j)
          (fun k _ _ ↦ (hw_pos k).le)
      _ = 1 := hw

/-- Every point in the closed interior of a simplex lies at distance at most the circumradius from
the circumcenter. -/
theorem dist_le_circumradius_of_mem_closedInterior {n : ℕ} (s : Simplex ℝ P n) {x : P}
    (hx : x ∈ s.closedInterior) : dist x s.circumcenter ≤ s.circumradius := by
  rcases hx with ⟨w, hw, hw01, rfl⟩
  rw [dist_eq_norm_vsub V,
    Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw s.circumcenter,
    Finset.weightedVSubOfPoint_apply, vadd_vsub]
  calc
    ‖∑ i, w i • (s.points i -ᵥ s.circumcenter)‖
      ≤ ∑ i, ‖w i • (s.points i -ᵥ s.circumcenter)‖ := norm_sum_le _ _
    _ = ∑ i, w i * s.circumradius := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (hw01 i).1, ← dist_eq_norm_vsub V,
        s.dist_circumcenter_eq_circumradius i]
    _ = s.circumradius := by rw [← Finset.sum_mul, hw, one_mul]

private lemma signedInfDist_vadd_unit_altitude {n : ℕ} [NeZero n] (s : Simplex ℝ P n)
    (i : Fin (n + 1)) (p : P) (t : ℝ) :
    s.signedInfDist i
        ((t • ((s.height i)⁻¹ • (s.points i -ᵥ s.altitudeFoot i))) +ᵥ p) =
      s.signedInfDist i p + t := by
  have hi_val : s.signedInfDist i (s.points i) = s.height i := by
    rw [s.signedInfDist_apply_self, height, altitudeFoot, dist_eq_norm_vsub V]
  have hfoot_val : s.signedInfDist i (s.altitudeFoot i) = 0 := by
    refine AffineSubspace.signedInfDist_apply_of_mem _ ?_
    rw [← range_faceOpposite_points]
    exact s.altitudeFoot_mem_affineSpan_faceOpposite i
  have hlin_alt :
      (s.signedInfDist i).contLinear (s.points i -ᵥ s.altitudeFoot i) = s.height i := by
    have h1 := congrArg (s.signedInfDist i) (vsub_vadd (s.points i) (s.altitudeFoot i))
    rw [ContinuousAffineMap.map_vadd, hfoot_val, vadd_eq_add, add_zero] at h1
    exact h1.trans hi_val
  rw [ContinuousAffineMap.map_vadd, map_smul, map_smul, hlin_alt, smul_eq_mul, smul_eq_mul,
    inv_mul_cancel₀ (s.height_pos i).ne', mul_one, vadd_eq_add, add_comm]

/-- If a closed ball intersected with the affine span of an $n$-simplex ($n \ge 1$) is contained in
the closed interior, then its radius is at most the inradius. -/
theorem le_inradius_of_closedBall_inter_subset_closedInterior {n : ℕ} [NeZero n]
    (s : Simplex ℝ P n) {p : P} (hp : p ∈ affineSpan ℝ (Set.range s.points)) {r : ℝ}
    (hr : Metric.closedBall p r ∩ affineSpan ℝ (Set.range s.points) ⊆ s.closedInterior) :
    r ≤ s.inradius := by
  by_cases hr0 : 0 ≤ r
  · have hle : ∀ i : Fin (n + 1), r ≤ s.signedInfDist i p := by
      intro i
      let u : V := (s.height i)⁻¹ • (s.points i -ᵥ s.altitudeFoot i)
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (s.height_pos i).le),
          ← dist_eq_norm_vsub V, ← height, inv_mul_cancel₀ (s.height_pos i).ne']
      have hu_dir : u ∈ (affineSpan ℝ (Set.range s.points)).direction :=
        Submodule.smul_mem _ _ <|
          AffineSubspace.vsub_mem_direction (s.mem_affineSpan_range i)
            (s.altitudeFoot_mem_affineSpan i)
      let q : P := (-r) • u +ᵥ p
      have hq_ball : q ∈ Metric.closedBall p r := by
        rw [Metric.mem_closedBall, dist_vadd_left, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg hr0, hu_norm, mul_one]
      have hq_span : q ∈ affineSpan ℝ (Set.range s.points) :=
        AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ _ hu_dir) hp
      have hq_in : q ∈ s.closedInterior := hr ⟨hq_ball, hq_span⟩
      have hsd := ((mem_closedInterior_iff_forall_signedInfDist_nonneg s).mp hq_in).2 i
      have hcalc : s.signedInfDist i q = s.signedInfDist i p - r := by
        simpa [q, u, sub_eq_add_neg] using signedInfDist_vadd_unit_altitude s i p (-r)
      linarith
    have hsum_pos : 0 < ∑ i, s.excenterWeightsUnnorm ∅ i := s.sum_excenterWeightsUnnorm_empty_pos
    have hsum_le : r * ∑ i, (s.height i)⁻¹ ≤ 1 := by
      calc
        r * ∑ i, (s.height i)⁻¹ = ∑ i, (s.height i)⁻¹ * r := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ ≤ ∑ i, (s.height i)⁻¹ * s.signedInfDist i p :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hle i) (inv_nonneg.mpr (s.height_pos i).le)
        _ = 1 := sum_inv_height_mul_signedInfDist_eq_one s hp
    have hinv_pos : 0 < ∑ i, (s.height i)⁻¹ := by
      simpa [excenterWeightsUnnorm_empty_apply] using hsum_pos
    have hinr : s.inradius = (∑ i, (s.height i)⁻¹)⁻¹ := by
      rw [inradius_eq_abs_inv_sum]
      simp_rw [excenterWeightsUnnorm_empty_apply]
      rw [abs_of_pos (inv_pos.mpr hinv_pos)]
    rw [hinr, inv_eq_one_div, le_div_iff₀ hinv_pos]
    exact hsum_le
  · linarith [s.inradius_pos]

/-- If a sphere intersected with the affine span of an $n$-simplex ($n \ge 1$) is contained in the
closed interior, then its radius is at most the inradius. -/
theorem le_inradius_of_sphere_inter_subset_closedInterior {n : ℕ} [NeZero n]
    (s : Simplex ℝ P n) {p : P} (hp : p ∈ affineSpan ℝ (Set.range s.points)) {r : ℝ}
    (hr : Metric.sphere p r ∩ affineSpan ℝ (Set.range s.points) ⊆ s.closedInterior) :
    r ≤ s.inradius := by
  by_cases hr0 : 0 < r
  · refine le_inradius_of_closedBall_inter_subset_closedInterior s hp fun q ⟨hq_ball, hq_span⟩ ↦ ?_
    have hdist_le : dist q p ≤ r := Metric.mem_closedBall.mp hq_ball
    obtain ⟨u, d, hu_dir, hu_norm, hd0, hdr, hq_eq⟩ :
        ∃ (u : V) (d : ℝ), u ∈ (affineSpan ℝ (Set.range s.points)).direction ∧ ‖u‖ = 1 ∧
          0 ≤ d ∧ d ≤ r ∧ q = d • u +ᵥ p := by
      by_cases hqp : q = p
      · obtain ⟨j, hj0⟩ := exists_ne (0 : Fin (n + 1))
        let v : V := s.points j -ᵥ s.points 0
        have hv0 : v ≠ 0 := vsub_ne_zero.mpr (s.independent.injective.ne hj0)
        have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        refine ⟨‖v‖⁻¹ • v, 0, Submodule.smul_mem _ _ ?_, ?_, le_rfl, hr0.le, ?_⟩
        · exact AffineSubspace.vsub_mem_direction (s.mem_affineSpan_range j)
            (s.mem_affineSpan_range 0)
        · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_norm.le),
            inv_mul_cancel₀ hv_norm.ne']
        · simp [hqp]
      · let d : ℝ := dist q p
        have hd_pos : 0 < d := dist_pos.mpr hqp
        have hd_norm : ‖q -ᵥ p‖ = d := by rw [← dist_eq_norm_vsub V]
        refine ⟨d⁻¹ • (q -ᵥ p), d, Submodule.smul_mem _ _ ?_, ?_, hd_pos.le, hdist_le, ?_⟩
        · exact AffineSubspace.vsub_mem_direction hq_span hp
        · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), hd_norm,
            inv_mul_cancel₀ hd_pos.ne']
        · rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul, vsub_vadd]
    let a : P := r • u +ᵥ p
    let b : P := (-r) • u +ᵥ p
    have ha_in : a ∈ s.closedInterior := by
      refine hr ⟨?_, ?_⟩
      · rw [Metric.mem_sphere, dist_vadd_left, norm_smul, Real.norm_of_nonneg hr0.le, hu_norm,
          mul_one]
      · exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ _ hu_dir) hp
    have hb_in : b ∈ s.closedInterior := by
      refine hr ⟨?_, ?_⟩
      · rw [Metric.mem_sphere, dist_vadd_left, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg hr0.le, hu_norm, mul_one]
      · exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ _ hu_dir) hp
    let t : ℝ := (r + d) / (2 * r)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hq_line : AffineMap.lineMap b a t = q := by
      rw [AffineMap.lineMap_apply, hq_eq]
      have hab : a -ᵥ b = (2 * r) • u := by
        simp only [a, b, vadd_vsub_vadd_cancel_right, ← sub_smul]
        congr 1
        ring
      rw [hab, smul_smul]
      dsimp [b]
      rw [vadd_vadd, ← add_smul]
      congr 1
      have hcoeff : t * (2 * r) + (-r) = d := by
        dsimp [t]
        field_simp [hr0.ne']
        ring
      rw [hcoeff]
    rw [mem_closedInterior_iff_forall_signedInfDist_nonneg s]
    refine ⟨hq_span, fun i ↦ ?_⟩
    have ha_sd := ((mem_closedInterior_iff_forall_signedInfDist_nonneg s).mp ha_in).2 i
    have hb_sd := ((mem_closedInterior_iff_forall_signedInfDist_nonneg s).mp hb_in).2 i
    have hmap : s.signedInfDist i q =
        t * s.signedInfDist i a + (1 - t) * s.signedInfDist i b := by
      rw [← hq_line, ← ContinuousAffineMap.coe_toAffineMap, AffineMap.apply_lineMap,
        AffineMap.lineMap_apply_ring']
      ring
    rw [hmap]
    exact add_nonneg (mul_nonneg ht0 ha_sd) (mul_nonneg (sub_nonneg.mpr ht1) hb_sd)
  · linarith [s.inradius_pos]

/-- The incenter barycentric weights balance the displacement vectors from the incenter to the
vertices of an $n$-simplex ($n \ge 1$). -/
theorem sum_excenterWeights_empty_smul_vsub_eq_zero {n : ℕ} [NeZero n] (s : Simplex ℝ P n) :
    ∑ i, s.excenterWeights ∅ i • (s.points i -ᵥ s.incenter) = 0 := by
  have hw := s.excenterExists_empty.sum_excenterWeights_eq_one
  rw [Finset.sum_smul_vsub_const_eq_affineCombination_vsub _ _ _ _ hw,
    ← s.incenter_eq_affineCombination, vsub_self]

/-- Huygens--Steiner identity for the incenter weights: for any point $p$, the
incenter-weighted sum of squared distances from the vertices to $p$ splits as
$d(I, p)^2 + \sum_i w_i d(p_i, I)^2$. -/
theorem sum_excenterWeights_empty_mul_dist_sq {n : ℕ} [NeZero n] (s : Simplex ℝ P n) (p : P) :
    ∑ i, s.excenterWeights ∅ i * dist (s.points i) p ^ 2 =
      dist s.incenter p ^ 2 + ∑ i, s.excenterWeights ∅ i * dist (s.points i) s.incenter ^ 2 := by
  have hw := s.excenterExists_empty.sum_excenterWeights_eq_one
  have hsplit : ∀ i : Fin (n + 1),
      dist (s.points i) p ^ 2 =
        dist (s.points i) s.incenter ^ 2 +
          2 * ⟪s.points i -ᵥ s.incenter, s.incenter -ᵥ p⟫ +
          dist s.incenter p ^ 2 := by
    intro i
    rw [dist_eq_norm_vsub V (s.points i) p,
      ← vsub_add_vsub_cancel (s.points i) s.incenter p, norm_add_sq_real,
      ← dist_eq_norm_vsub V (s.points i) s.incenter, ← dist_eq_norm_vsub V s.incenter p]
  simp_rw [hsplit, mul_add, Finset.sum_add_distrib]
  have hcross :
      ∑ i, s.excenterWeights ∅ i * (2 * ⟪s.points i -ᵥ s.incenter, s.incenter -ᵥ p⟫) = 0 := by
    calc
      ∑ i, s.excenterWeights ∅ i * (2 * ⟪s.points i -ᵥ s.incenter, s.incenter -ᵥ p⟫)
        = 2 * ∑ i, ⟪s.excenterWeights ∅ i • (s.points i -ᵥ s.incenter), s.incenter -ᵥ p⟫ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [real_inner_smul_left]
          ring
      _ = 2 * ⟪∑ i, s.excenterWeights ∅ i • (s.points i -ᵥ s.incenter), s.incenter -ᵥ p⟫ := by
          rw [sum_inner]
      _ = 0 := by rw [sum_excenterWeights_empty_smul_vsub_eq_zero s, inner_zero_left, mul_zero]
  have hconst : ∑ i, s.excenterWeights ∅ i * dist s.incenter p ^ 2 = dist s.incenter p ^ 2 := by
    rw [← Finset.sum_mul, hw, one_mul]
  rw [hcross, add_zero, hconst, add_comm]

end SignedDistContainment

/-! ### Contact simplex -/

section ContactSimplex

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- For each facet $i$ of an $n$-simplex ($n \ge 1$), the inward normal from the touchpoint to the
incenter equals $(r / h_i) (p_i -_{\mathrm{v}} q_i)$, where $q_i$ is the altitude foot. -/
theorem incenter_vsub_touchpoint_eq_inradius_div_height_smul {n : ℕ} [NeZero n]
    (s : Simplex ℝ P n) (i : Fin (n + 1)) :
    s.incenter -ᵥ s.touchpoint ∅ i =
      (s.inradius / s.height i) • (s.points i -ᵥ s.altitudeFoot i) := by
  let u : V := s.incenter -ᵥ s.touchpoint ∅ i
  let v : V := s.points i -ᵥ s.altitudeFoot i
  have hface_dir :
      vectorSpan ℝ (s.points '' {i}ᶜ) =
        (affineSpan ℝ (Set.range (s.faceOpposite i).points)).direction := by
    rw [direction_affineSpan, range_faceOpposite_points]
  have hu_perp : u ∈ (vectorSpan ℝ (s.points '' {i}ᶜ))ᗮ := by
    rw [hface_dir]
    exact vsub_orthogonalProjection_mem_direction_orthogonal
      (affineSpan ℝ (Set.range (s.faceOpposite i).points)) s.incenter
  have hu_span : u ∈ vectorSpan ℝ (Set.range s.points) :=
    vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan s.incenter_mem_affineSpan_range
      (s.touchpoint_mem_affineSpan_simplex ∅ i)
  have hu_mem : u ∈ (s.altitude i).direction := by
    rw [s.direction_altitude, Submodule.mem_inf]
    exact ⟨hu_perp, hu_span⟩
  have hv_perp : v ∈ (vectorSpan ℝ (s.points '' {i}ᶜ))ᗮ := by
    rw [hface_dir]
    exact vsub_orthogonalProjection_mem_direction_orthogonal
      (affineSpan ℝ (Set.range (s.faceOpposite i).points)) (s.points i)
  have hv_span : v ∈ vectorSpan ℝ (Set.range s.points) :=
    vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan (s.mem_affineSpan_range i)
      (s.altitudeFoot_mem_affineSpan i)
  have hv_mem : v ∈ (s.altitude i).direction := by
    rw [s.direction_altitude, Submodule.mem_inf]
    exact ⟨hv_perp, hv_span⟩
  have hv_ne : (⟨v, hv_mem⟩ : (s.altitude i).direction) ≠ 0 := by
    intro h0
    have hv0 : v = 0 := congrArg Subtype.val h0
    exact s.ne_altitudeFoot i (vsub_eq_zero_iff_eq.mp hv0)
  have hspan_top : Submodule.span ℝ {(⟨v, hv_mem⟩ : (s.altitude i).direction)} = ⊤ :=
    Submodule.eq_top_of_finrank_eq <| by
      rw [finrank_span_singleton hv_ne, s.finrank_direction_altitude i]
  have hu_span : (⟨u, hu_mem⟩ : (s.altitude i).direction) ∈
      Submodule.span ℝ {(⟨v, hv_mem⟩ : (s.altitude i).direction)} := by
    rw [hspan_top]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hu_span
  have hcv : c • v = u := congrArg Subtype.val hc
  have htouch_sd : s.signedInfDist i (s.touchpoint ∅ i) = 0 := by
    refine AffineSubspace.signedInfDist_apply_of_mem _ ?_
    rw [← range_faceOpposite_points]
    exact s.touchpoint_mem_affineSpan ∅ i
  have hfoot_sd : s.signedInfDist i (s.altitudeFoot i) = 0 := by
    refine AffineSubspace.signedInfDist_apply_of_mem _ ?_
    rw [← range_faceOpposite_points]
    exact s.altitudeFoot_mem_affineSpan_faceOpposite i
  have hu_sd : (s.signedInfDist i).contLinear u = s.inradius := by
    have h1 := congrArg (s.signedInfDist i) (vsub_vadd s.incenter (s.touchpoint ∅ i))
    rw [ContinuousAffineMap.map_vadd, htouch_sd, vadd_eq_add, add_zero,
      s.signedInfDist_incenter i] at h1
    exact h1
  have hv_sd : (s.signedInfDist i).contLinear v = s.height i := by
    have h1 := congrArg (s.signedInfDist i) (vsub_vadd (s.points i) (s.altitudeFoot i))
    rw [ContinuousAffineMap.map_vadd, hfoot_sd, vadd_eq_add, add_zero,
      s.signedInfDist_apply_self] at h1
    rw [h1, height, altitudeFoot, dist_eq_norm_vsub V]
  have hc_eq : c = s.inradius / s.height i := by
    have h1 := congrArg (s.signedInfDist i).contLinear hcv
    rw [map_smul, smul_eq_mul, hv_sd, hu_sd] at h1
    exact eq_div_of_mul_eq (s.height_pos i).ne' h1
  change u = (s.inradius / s.height i) • v
  rw [← hcv, hc_eq]

/-- For distinct indices $i \ne j$, the inner product of the inward normal at the $i$-th touchpoint
with $p_j -_{\mathrm{v}} I$ equals $-r^2$. -/
theorem inner_incenter_vsub_touchpoint_vsub_incenter_of_ne {n : ℕ} [NeZero n] (s : Simplex ℝ P n)
    {i j : Fin (n + 1)} (hij : i ≠ j) :
    ⟪s.incenter -ᵥ s.touchpoint ∅ i, s.points j -ᵥ s.incenter⟫ = -(s.inradius ^ 2) := by
  have hdecomp :
      s.points j -ᵥ s.incenter =
        (s.points j -ᵥ s.touchpoint ∅ i) - (s.incenter -ᵥ s.touchpoint ∅ i) :=
    (vsub_sub_vsub_cancel_right (s.points j) s.incenter (s.touchpoint ∅ i)).symm
  have horth : ⟪s.incenter -ᵥ s.touchpoint ∅ i, s.points j -ᵥ s.touchpoint ∅ i⟫ = 0 := by
    refine Submodule.inner_left_of_mem_orthogonal
      (K := (affineSpan ℝ (Set.range (s.faceOpposite i).points)).direction) ?_ ?_
    · exact AffineSubspace.vsub_mem_direction
        (s.points_mem_affineSpan_faceOpposite.mpr hij.symm)
        (s.touchpoint_mem_affineSpan ∅ i)
    · exact vsub_orthogonalProjection_mem_direction_orthogonal
        (affineSpan ℝ (Set.range (s.faceOpposite i).points)) s.incenter
  rw [hdecomp, inner_sub_right, horth, zero_sub, real_inner_self_eq_norm_sq,
    ← dist_eq_norm_vsub V, s.dist_incenter i]

/-- For every index $i$, the inner product of the inward normal at the $i$-th touchpoint with
$p_i -_{\mathrm{v}} I$ equals $r h_i - r^2$. -/
theorem inner_incenter_vsub_touchpoint_self_vsub_incenter {n : ℕ} [NeZero n] (s : Simplex ℝ P n)
    (i : Fin (n + 1)) :
    ⟪s.incenter -ᵥ s.touchpoint ∅ i, s.points i -ᵥ s.incenter⟫ =
      s.inradius * s.height i - s.inradius ^ 2 := by
  have hdecomp :
      s.points i -ᵥ s.incenter =
        ((s.points i -ᵥ s.altitudeFoot i) + (s.altitudeFoot i -ᵥ s.touchpoint ∅ i)) -
          (s.incenter -ᵥ s.touchpoint ∅ i) := by
    rw [vsub_add_vsub_cancel, vsub_sub_vsub_cancel_right]
  have horth : ⟪s.incenter -ᵥ s.touchpoint ∅ i, s.altitudeFoot i -ᵥ s.touchpoint ∅ i⟫ = 0 := by
    refine Submodule.inner_left_of_mem_orthogonal
      (K := (affineSpan ℝ (Set.range (s.faceOpposite i).points)).direction) ?_ ?_
    · exact AffineSubspace.vsub_mem_direction
        (s.altitudeFoot_mem_affineSpan_faceOpposite i)
        (s.touchpoint_mem_affineSpan ∅ i)
    · exact vsub_orthogonalProjection_mem_direction_orthogonal
        (affineSpan ℝ (Set.range (s.faceOpposite i).points)) s.incenter
  have halt : ⟪s.incenter -ᵥ s.touchpoint ∅ i, s.points i -ᵥ s.altitudeFoot i⟫ =
      s.inradius * s.height i := by
    rw [incenter_vsub_touchpoint_eq_inradius_div_height_smul s i, real_inner_smul_left,
      real_inner_self_eq_norm_sq, ← dist_eq_norm_vsub V, ← height]
    have hh : s.height i ≠ 0 := (s.height_pos i).ne'
    field_simp [hh]
  rw [hdecomp, inner_sub_right, inner_add_right, halt, horth, add_zero,
    real_inner_self_eq_norm_sq, ← dist_eq_norm_vsub V, s.dist_incenter i]

/-- The insphere touchpoints of any $n$-simplex ($n \ge 1$) are affinely independent. -/
theorem affineIndependent_touchpoint_empty {n : ℕ} [NeZero n] (s : Simplex ℝ P n) :
    AffineIndependent ℝ (s.touchpoint ∅) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw_sum hw_vsub i
  have hu_sum : ∑ k, w k • (s.incenter -ᵥ s.touchpoint ∅ k) = 0 := by
    have h0 : ∑ k, w k • (s.touchpoint ∅ k -ᵥ s.incenter) = 0 := by
      rw [← Finset.weightedVSubOfPoint_apply,
        ← Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw_sum s.incenter,
        hw_vsub]
    calc
      ∑ k, w k • (s.incenter -ᵥ s.touchpoint ∅ k)
        = -∑ k, w k • (s.touchpoint ∅ k -ᵥ s.incenter) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← smul_neg, neg_vsub_eq_vsub_rev]
      _ = 0 := by rw [h0, neg_zero]
  have hinner : ⟪∑ k, w k • (s.incenter -ᵥ s.touchpoint ∅ k), s.points i -ᵥ s.incenter⟫ = 0 := by
    rw [hu_sum, inner_zero_left]
  rw [sum_inner] at hinner
  have hsplit :
      ∑ k, ⟪w k • (s.incenter -ᵥ s.touchpoint ∅ k), s.points i -ᵥ s.incenter⟫ =
        w i * (s.inradius * s.height i) - (∑ k, w k) * s.inradius ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hself :
        ⟪w i • (s.incenter -ᵥ s.touchpoint ∅ i), s.points i -ᵥ s.incenter⟫ =
          w i * (s.inradius * s.height i - s.inradius ^ 2) := by
      rw [real_inner_smul_left, inner_incenter_vsub_touchpoint_self_vsub_incenter s i]
    have hother :
        ∑ k ∈ Finset.univ.erase i,
          ⟪w k • (s.incenter -ᵥ s.touchpoint ∅ k), s.points i -ᵥ s.incenter⟫ =
          (∑ k ∈ Finset.univ.erase i, w k) * (-(s.inradius ^ 2)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [real_inner_smul_left,
        inner_incenter_vsub_touchpoint_vsub_incenter_of_ne s (Finset.ne_of_mem_erase hk)]
    rw [hself, hother, ← Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)]
    ring
  rw [hsplit, hw_sum, zero_mul, sub_zero] at hinner
  have hpos : s.inradius * s.height i ≠ 0 := (mul_pos s.inradius_pos (s.height_pos i)).ne'
  exact (mul_eq_zero.mp hinner).resolve_right hpos

/-- The contact (Gergonne / pedal) simplex of an $n$-simplex ($n \ge 1$), whose vertices are the
$n + 1$ insphere touchpoints on the facets of $s$. -/
@[expose] noncomputable def contactSimplex {n : ℕ} [NeZero n] (s : Simplex ℝ P n) : Simplex ℝ P n :=
  ⟨s.touchpoint ∅, affineIndependent_touchpoint_empty s⟩

/-- Definitional unfolding of `PaperLib.Affine.Simplex.contactSimplex`. -/
theorem contactSimplex_def {n : ℕ} [NeZero n] (s : Simplex ℝ P n) :
    contactSimplex s = ⟨s.touchpoint ∅, affineIndependent_touchpoint_empty s⟩ :=
  rfl

/-- The vertices of `s.contactSimplex` are `s.touchpoint ∅`. -/
@[simp, grind =]
theorem contactSimplex_points {n : ℕ} [NeZero n] (s : Simplex ℝ P n) :
    (contactSimplex s).points = s.touchpoint ∅ :=
  rfl

/-- Applying an affine isometry commutes with taking the contact simplex. -/
@[simp]
theorem contactSimplex_map {V₂ P₂ : Type*} [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂]
    [MetricSpace P₂] [NormedAddTorsor V₂ P₂] {n : ℕ} [NeZero n] (s : Simplex ℝ P n)
    (f : P →ᵃⁱ[ℝ] P₂) :
    contactSimplex (s.map f.toAffineMap f.injective) =
      (contactSimplex s).map f.toAffineMap f.injective := by
  ext i
  exact s.excenterExists_empty.touchpoint_map f i

/-- Reindexing a simplex commutes with taking the contact simplex. -/
@[simp]
theorem contactSimplex_reindex {m n : ℕ} [NeZero m] [NeZero n] (s : Simplex ℝ P n)
    (e : Fin (n + 1) ≃ Fin (m + 1)) :
    contactSimplex (s.reindex e) = (contactSimplex s).reindex e := by
  ext i
  simp [touchpoint_reindex]

/-- The contact simplex spans the same affine subspace as the original $n$-simplex ($n \ge 1$). -/
theorem affineSpan_range_contactSimplex {n : ℕ} [NeZero n] (s : Simplex ℝ P n) :
    affineSpan ℝ (Set.range (contactSimplex s).points) = affineSpan ℝ (Set.range s.points) := by
  have hle :
      affineSpan ℝ (Set.range (contactSimplex s).points) ≤ affineSpan ℝ (Set.range s.points) := by
    rw [affineSpan_le, Set.range_subset_iff]
    intro i
    exact s.touchpoint_mem_affineSpan_simplex ∅ i
  have hcard : Fintype.card (Fin (n + 1)) =
      Module.finrank ℝ (affineSpan ℝ (Set.range s.points)).direction + 1 := by
    rw [Fintype.card_fin, direction_affineSpan,
      s.independent.finrank_vectorSpan (Fintype.card_fin _)]
  exact (contactSimplex s).independent.affineSpan_eq_of_le_of_card_eq_finrank_add_one hle hcard

/-- The circumcenter of the contact simplex equals the incenter of the original simplex. -/
@[simp]
theorem contactSimplex_circumcenter {n : ℕ} [NeZero n] (s : Simplex ℝ P n) :
    (contactSimplex s).circumcenter = s.incenter := by
  refine ((contactSimplex s).eq_circumcenter_of_dist_eq (p := s.incenter) (r := s.inradius) ?_
    fun i ↦ ?_).symm
  · rw [affineSpan_range_contactSimplex s]
    exact s.incenter_mem_affineSpan_range
  · rw [contactSimplex_points, dist_comm]
    exact s.dist_incenter i

/-- The circumradius of the contact simplex equals the inradius of the original simplex. -/
@[simp]
theorem contactSimplex_circumradius {n : ℕ} [NeZero n] (s : Simplex ℝ P n) :
    (contactSimplex s).circumradius = s.inradius := by
  refine ((contactSimplex s).eq_circumradius_of_dist_eq (p := s.incenter) (r := s.inradius) ?_
    fun i ↦ ?_).symm
  · rw [affineSpan_range_contactSimplex s]
    exact s.incenter_mem_affineSpan_range
  · rw [contactSimplex_points, dist_comm]
    exact s.dist_incenter i

/-- The circumsphere of the contact simplex equals the insphere of the original simplex. -/
@[simp]
theorem contactSimplex_circumsphere {n : ℕ} [NeZero n] (s : Simplex ℝ P n) :
    (contactSimplex s).circumsphere = s.insphere := by
  ext
  · exact contactSimplex_circumcenter s
  · exact contactSimplex_circumradius s

/-- The incenter is the affine combination of the contact simplex vertices with weights
`s.excenterWeights ∅`. -/
theorem incenter_eq_affineCombination_contactSimplex {n : ℕ} [NeZero n] (s : Simplex ℝ P n) :
    Finset.univ.affineCombination ℝ (contactSimplex s).points (s.excenterWeights ∅) =
      s.incenter := by
  have hw := s.excenterExists_empty.sum_excenterWeights_eq_one
  have hsum_pos : 0 < ∑ j, s.excenterWeightsUnnorm ∅ j := s.sum_excenterWeightsUnnorm_empty_pos
  have hinr : s.inradius = (∑ j, s.excenterWeightsUnnorm ∅ j)⁻¹ := by
    rw [inradius_eq_abs_inv_sum, abs_of_pos (inv_pos.mpr hsum_pos)]
  have hw_eq : ∀ i, s.excenterWeights ∅ i = s.inradius * (s.height i)⁻¹ := by
    intro i
    rw [excenterWeights, Pi.smul_apply, smul_eq_mul, excenterWeightsUnnorm_empty_apply, hinr]
  have hvsub : ∑ i, s.excenterWeights ∅ i • ((contactSimplex s).points i -ᵥ s.incenter) = 0 := by
    have hneg : ∑ i, s.excenterWeights ∅ i • (s.incenter -ᵥ s.touchpoint ∅ i) = 0 := by
      calc
        ∑ i, s.excenterWeights ∅ i • (s.incenter -ᵥ s.touchpoint ∅ i)
          = ∑ i, (s.inradius ^ 2) •
              ((s.height i)⁻¹ ^ 2 • (s.points i -ᵥ s.altitudeFoot i)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hw_eq i, incenter_vsub_touchpoint_eq_inradius_div_height_smul s i, smul_smul,
              smul_smul]
            congr 1
            ring
        _ = (s.inradius ^ 2) • ∑ i, (s.height i)⁻¹ ^ 2 • (s.points i -ᵥ s.altitudeFoot i) := by
            rw [← Finset.smul_sum]
        _ = 0 := by rw [s.sum_inv_height_sq_smul_vsub_eq_zero, smul_zero]
    calc
      ∑ i, s.excenterWeights ∅ i • ((contactSimplex s).points i -ᵥ s.incenter)
        = -∑ i, s.excenterWeights ∅ i • (s.incenter -ᵥ s.touchpoint ∅ i) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← smul_neg, neg_vsub_eq_vsub_rev, contactSimplex_points]
      _ = 0 := by rw [hneg, neg_zero]
  rw [← vsub_eq_zero_iff_eq, ← Finset.sum_smul_vsub_const_eq_affineCombination_vsub _ _ _ _ hw]
  exact hvsub

/-- The incenter lies in the open interior of the contact simplex. -/
theorem incenter_mem_interior_contactSimplex {n : ℕ} [NeZero n] (s : Simplex ℝ P n) :
    s.incenter ∈ (contactSimplex s).interior := by
  have hw := s.excenterExists_empty.sum_excenterWeights_eq_one
  rw [← incenter_eq_affineCombination_contactSimplex s,
    (contactSimplex s).affineCombination_mem_interior_iff hw]
  intro i
  refine ⟨s.excenterWeights_empty_pos i, ?_⟩
  obtain ⟨j, hji⟩ := exists_ne i
  calc
    s.excenterWeights ∅ i < ∑ k, s.excenterWeights ∅ k :=
      Finset.single_lt_sum hji (Finset.mem_univ i) (Finset.mem_univ j)
        (s.excenterWeights_empty_pos j) (fun k _ _ ↦ (s.excenterWeights_empty_pos k).le)
    _ = 1 := hw

end ContactSimplex

/-! ### Euler's inequality for simplices -/

section EulerInequality

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- **Euler's inequality for $n$-simplices** ($n \ge 1$):
$d(I, O)^2 + n^2 r^2 \le R^2$. -/
theorem dist_incenter_circumcenter_sq_add_mul_inradius_sq_le_circumradius_sq
    {n : ℕ} [NeZero n] (s : Simplex ℝ P n) :
    dist s.incenter s.circumcenter ^ 2 + (n : ℝ) ^ 2 * s.inradius ^ 2 ≤ s.circumradius ^ 2 := by
  let w : Fin (n + 1) → ℝ := s.excenterWeights ∅
  have hw_sum : ∑ i, w i = 1 := s.excenterExists_empty.sum_excenterWeights_eq_one
  have hw_pos : ∀ i, 0 < w i := s.excenterWeights_empty_pos
  have hsum_pos : 0 < ∑ j, s.excenterWeightsUnnorm ∅ j := s.sum_excenterWeightsUnnorm_empty_pos
  have hinr : s.inradius = (∑ j, s.excenterWeightsUnnorm ∅ j)⁻¹ := by
    rw [inradius_eq_abs_inv_sum, abs_of_pos (inv_pos.mpr hsum_pos)]
  have hw_eq : ∀ i, w i = s.inradius * (s.height i)⁻¹ := fun i ↦ by
    rw [show w i = s.excenterWeights ∅ i from rfl, excenterWeights, Pi.smul_apply, smul_eq_mul,
      excenterWeightsUnnorm_empty_apply, hinr]
  have hh_eq : ∀ i, s.height i = s.inradius / w i := fun i ↦ by
    have h := hw_eq i
    rw [eq_div_iff (hw_pos i).ne']
    have hh0 : s.height i ≠ 0 := (s.height_pos i).ne'
    calc
      s.height i * w i = s.inradius * ((s.height i)⁻¹ * s.height i) := by
        rw [h]; ring
      _ = s.inradius := by rw [inv_mul_cancel₀ hh0, mul_one]
  have hinr_lt_height : ∀ i, s.inradius < s.height i := by
    intro i
    obtain ⟨j, hji⟩ := exists_ne i
    have hlt : (s.height i)⁻¹ < ∑ k, (s.height k)⁻¹ :=
      Finset.single_lt_sum hji (Finset.mem_univ i) (Finset.mem_univ j)
        (inv_pos.mpr (s.height_pos j)) (fun k _ _ ↦ inv_nonneg.mpr (s.height_pos k).le)
    have hinv_eq : (s.inradius)⁻¹ = ∑ k, (s.height k)⁻¹ := by
      rw [hinr, inv_inv]
      simp_rw [excenterWeightsUnnorm_empty_apply]
    rw [← hinv_eq] at hlt
    exact (inv_lt_inv₀ (s.height_pos i) s.inradius_pos).mp hlt
  have hdist_ge : ∀ i, s.height i - s.inradius ≤ dist (s.points i) s.incenter := by
    intro i
    let u : V := (s.height i)⁻¹ • (s.points i -ᵥ s.altitudeFoot i)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (s.height_pos i).le),
        ← dist_eq_norm_vsub V, ← height, inv_mul_cancel₀ (s.height_pos i).ne']
    have hfoot_orth : ⟪u, s.touchpoint ∅ i -ᵥ s.altitudeFoot i⟫ = 0 := by
      refine Submodule.inner_left_of_mem_orthogonal
        (K := (affineSpan ℝ (Set.range (s.faceOpposite i).points)).direction) ?_ ?_
      · exact AffineSubspace.vsub_mem_direction (s.touchpoint_mem_affineSpan ∅ i)
          (s.altitudeFoot_mem_affineSpan_faceOpposite i)
      · exact Submodule.smul_mem _ _ <|
          vsub_orthogonalProjection_mem_direction_orthogonal
            (affineSpan ℝ (Set.range (s.faceOpposite i).points)) (s.points i)
    have hinner_val : ⟪u, s.points i -ᵥ s.incenter⟫ = s.height i - s.inradius := by
      have hdecomp :
          s.points i -ᵥ s.incenter =
            (s.points i -ᵥ s.altitudeFoot i) - (s.incenter -ᵥ s.touchpoint ∅ i) -
              (s.touchpoint ∅ i -ᵥ s.altitudeFoot i) := by
        calc
          s.points i -ᵥ s.incenter
            = (s.points i -ᵥ s.touchpoint ∅ i) - (s.incenter -ᵥ s.touchpoint ∅ i) :=
              (vsub_sub_vsub_cancel_right _ _ _).symm
          _ = ((s.points i -ᵥ s.altitudeFoot i) - (s.touchpoint ∅ i -ᵥ s.altitudeFoot i)) -
                (s.incenter -ᵥ s.touchpoint ∅ i) := by
              rw [← vsub_sub_vsub_cancel_right (s.points i) (s.touchpoint ∅ i)
                (s.altitudeFoot i)]
          _ = _ := by abel
      have hu_alt : ⟪u, s.points i -ᵥ s.altitudeFoot i⟫ = s.height i := by
        rw [show u = (s.height i)⁻¹ • (s.points i -ᵥ s.altitudeFoot i) from rfl,
          real_inner_smul_left, real_inner_self_eq_norm_sq, ← dist_eq_norm_vsub V, ← height,
          sq, inv_mul_cancel_left₀ (s.height_pos i).ne']
      have hu_touch : ⟪u, s.incenter -ᵥ s.touchpoint ∅ i⟫ = s.inradius := by
        rw [incenter_vsub_touchpoint_eq_inradius_div_height_smul s i, real_inner_smul_right,
          hu_alt, div_mul_cancel₀ _ (s.height_pos i).ne']
      rw [hdecomp, inner_sub_right, inner_sub_right, hu_alt, hu_touch, hfoot_orth, sub_zero]
    calc
      s.height i - s.inradius = ⟪u, s.points i -ᵥ s.incenter⟫ := hinner_val.symm
      _ ≤ ‖u‖ * ‖s.points i -ᵥ s.incenter‖ := real_inner_le_norm _ _
      _ = dist (s.points i) s.incenter := by rw [hu_norm, one_mul, dist_eq_norm_vsub V]
  have hsq_ge : ∀ i, (s.height i - s.inradius) ^ 2 ≤ dist (s.points i) s.incenter ^ 2 := by
    intro i
    have hnonneg : 0 ≤ s.height i - s.inradius := sub_nonneg.mpr (hinr_lt_height i).le
    exact pow_le_pow_left₀ hnonneg (hdist_ge i) 2
  have hcs : ((n : ℝ) + 1) ^ 2 ≤ ∑ i : Fin (n + 1), (w i)⁻¹ := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (n + 1)))
      (fun i ↦ Real.sqrt (w i)) (fun i ↦ (Real.sqrt (w i))⁻¹)
    have hleft :
        ∑ i : Fin (n + 1), Real.sqrt (w i) * (Real.sqrt (w i))⁻¹ = (n : ℝ) + 1 := by
      have h1 : ∀ i : Fin (n + 1), Real.sqrt (w i) * (Real.sqrt (w i))⁻¹ = 1 := fun i ↦
        mul_inv_cancel₀ (Real.sqrt_pos.mpr (hw_pos i)).ne'
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, Nat.cast_add, Nat.cast_one]
    have hright1 : ∑ i : Fin (n + 1), Real.sqrt (w i) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (hw_pos _).le, hw_sum]
    have hright2 : ∑ i : Fin (n + 1), (Real.sqrt (w i))⁻¹ ^ 2 = ∑ i : Fin (n + 1), (w i)⁻¹ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inv_pow, Real.sq_sqrt (hw_pos i).le]
    rw [hleft, hright1, hright2, one_mul] at h
    exact h
  have hsum_sq_ge : (n : ℝ) ^ 2 * s.inradius ^ 2 ≤
      ∑ i, w i * dist (s.points i) s.incenter ^ 2 := by
    have h1 : ∑ i, w i * (s.height i - s.inradius) ^ 2 ≤
        ∑ i, w i * dist (s.points i) s.incenter ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hsq_ge i) (hw_pos i).le
    have hterm : ∀ i, w i * (s.height i - s.inradius) ^ 2 =
        s.inradius ^ 2 * ((w i)⁻¹ - 2 + w i) := by
      intro i
      rw [hh_eq i]
      have hwi : w i ≠ 0 := (hw_pos i).ne'
      field_simp [hwi]
      ring
    have h2 : ∑ i, w i * (s.height i - s.inradius) ^ 2 =
        s.inradius ^ 2 * ((∑ i, (w i)⁻¹) - 2 * ((n : ℝ) + 1) + 1) := by
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hw_sum,
        Nat.cast_add, Nat.cast_one]
      ring
    have h3 : (n : ℝ) ^ 2 ≤ (∑ i, (w i)⁻¹) - 2 * ((n : ℝ) + 1) + 1 := by linarith
    calc
      (n : ℝ) ^ 2 * s.inradius ^ 2 = s.inradius ^ 2 * (n : ℝ) ^ 2 := mul_comm _ _
      _ ≤ s.inradius ^ 2 * ((∑ i, (w i)⁻¹) - 2 * ((n : ℝ) + 1) + 1) :=
        mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ = ∑ i, w i * (s.height i - s.inradius) ^ 2 := h2.symm
      _ ≤ ∑ i, w i * dist (s.points i) s.incenter ^ 2 := h1
  have hhuygens := sum_excenterWeights_empty_mul_dist_sq s s.circumcenter
  have hlhs : ∑ i, w i * dist (s.points i) s.circumcenter ^ 2 = s.circumradius ^ 2 := by
    simp_rw [s.dist_circumcenter_eq_circumradius, ← Finset.sum_mul, hw_sum, one_mul]
  change ∑ i, w i * dist (s.points i) s.circumcenter ^ 2 =
    dist s.incenter s.circumcenter ^ 2 + ∑ i, w i * dist (s.points i) s.incenter ^ 2 at hhuygens
  linarith

/-- For any $n$-simplex ($n \ge 1$), $n r \le R$. -/
theorem mul_inradius_le_circumradius {n : ℕ} [NeZero n] (s : Simplex ℝ P n) :
    (n : ℝ) * s.inradius ≤ s.circumradius := by
  have heul := dist_incenter_circumcenter_sq_add_mul_inradius_sq_le_circumradius_sq s
  have hsq : ((n : ℝ) * s.inradius) ^ 2 ≤ s.circumradius ^ 2 := by
    have hd : 0 ≤ dist s.incenter s.circumcenter ^ 2 := sq_nonneg _
    nlinarith
  nlinarith [mul_nonneg (Nat.cast_nonneg n) s.inradius_pos.le, s.circumradius_nonneg]

/-- For any $n$-simplex ($n \ge 1$), $r \le R$. -/
theorem inradius_le_circumradius {n : ℕ} [NeZero n] (s : Simplex ℝ P n) :
    s.inradius ≤ s.circumradius := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr NeZero.one_le
  calc
    s.inradius = 1 * s.inradius := (one_mul _).symm
    _ ≤ (n : ℝ) * s.inradius := mul_le_mul_of_nonneg_right hn1 s.inradius_pos.le
    _ ≤ s.circumradius := mul_inradius_le_circumradius s

/-- For any $n$-simplex with $n \ge 2$, the inradius is strictly less than the circumradius. -/
theorem inradius_lt_circumradius {n : ℕ} [Nat.AtLeastTwo n] (s : Simplex ℝ P n) :
    s.inradius < s.circumradius := by
  have hn2 : (1 : ℝ) < n := by
    have : 2 ≤ n := Nat.AtLeastTwo.prop
    exact_mod_cast (by omega : 1 < n)
  calc
    s.inradius = 1 * s.inradius := (one_mul _).symm
    _ < (n : ℝ) * s.inradius := mul_lt_mul_of_pos_right hn2 s.inradius_pos
    _ ≤ s.circumradius := mul_inradius_le_circumradius s

end EulerInequality

end PaperLib.Affine.Simplex

/-! ### Triangle contact angles, sine formula, and concrete witness -/

namespace PaperLib.Affine.Triangle

open Affine Affine.Simplex PaperLib.Affine.Simplex

section ContactAndSine

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

private lemma not_collinear_points {t : Triangle ℝ P} {i₁ i₂ i₃ : Fin 3}
    (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    ¬ Collinear ℝ ({t.points i₁, t.points i₂, t.points i₃} : Set P) := by
  have hind : AffineIndependent ℝ ![t.points i₁, t.points i₂, t.points i₃] := by
    convert t.independent.comp_embedding
      ⟨![i₁, i₂, i₃], fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩
    ext k
    fin_cases k <;> rfl
  exact affineIndependent_iff_not_collinear_set.mp hind

private lemma fin_three_eq_triple {i₁ i₂ i₃ : Fin 3} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃)
    (h₂₃ : i₂ ≠ i₃) (k : Fin 3) : k = i₁ ∨ k = i₂ ∨ k = i₃ := by
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;> fin_cases k <;> simp_all

private lemma angle_touchpoint_incenter_touchpoint (t : Triangle ℝ P) {i₁ i₂ i₃ : Fin 3}
    (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    ∠ (t.touchpoint ∅ i₂) t.incenter (t.touchpoint ∅ i₃) =
      Real.pi - ∠ (t.points i₂) (t.points i₁) (t.points i₃) := by
  let A := t.points i₁
  let B := t.points i₂
  let C := t.points i₃
  let E := t.touchpoint ∅ i₂
  let F := t.touchpoint ∅ i₃
  let I := t.incenter
  let r := t.inradius
  have hr_pos : 0 < r := t.inradius_pos
  have hSbtwF : Sbtw ℝ A F B := t.sbtw_touchpoint_empty h₁₃ h₁₂ h₂₃.symm
  have hSbtwE : Sbtw ℝ A E C := t.sbtw_touchpoint_empty h₁₂ h₁₃ h₂₃
  have hA_opp3 : A ∈ affineSpan ℝ (Set.range (t.faceOpposite i₃).points) :=
    t.points_mem_affineSpan_faceOpposite.mpr h₁₃
  have hA_opp2 : A ∈ affineSpan ℝ (Set.range (t.faceOpposite i₂).points) :=
    t.points_mem_affineSpan_faceOpposite.mpr h₁₂
  have hAFI : ∠ A F I = Real.pi / 2 :=
    (t.isTangentAt_insphere_touchpoint i₃).angle_eq_pi_div_two hA_opp3
  have hAEI : ∠ A E I = Real.pi / 2 :=
    (t.isTangentAt_insphere_touchpoint i₂).angle_eq_pi_div_two hA_opp2
  have hAF_orth : ⟪A -ᵥ F, I -ᵥ F⟫ = 0 :=
    (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mpr hAFI
  have hAE_orth : ⟪A -ᵥ E, I -ᵥ E⟫ = 0 :=
    (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mpr hAEI
  have hFI : dist F I = r := by rw [dist_comm]; exact t.dist_incenter i₃
  have hEI : dist E I = r := by rw [dist_comm]; exact t.dist_incenter i₂
  have hAI_sq_F : dist A I ^ 2 = dist A F ^ 2 + r ^ 2 := by
    rw [← hFI]; exact dist_sq_of_inner_eq_zero hAF_orth
  have hAI_sq_E : dist A I ^ 2 = dist A E ^ 2 + r ^ 2 := by
    rw [← hEI]; exact dist_sq_of_inner_eq_zero hAE_orth
  have hAF_eq_AE : dist A F = dist A E :=
    (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by linarith)
  have hAF_pos : 0 < dist A F := dist_pos.mpr hSbtwF.ne_left.symm
  have hAI_pos : 0 < dist A I := dist_pos.mpr (t.incenter_ne_point i₁).symm
  have hFAI : ∠ F A I = ∠ B A C / 2 := by
    rw [hSbtwF.angle_eq_left I, t.angle_incenter_eq_angle_div_two h₁₂ h₁₃ h₂₃]
  have hFAE : ∠ F A E = ∠ B A C := by
    rw [hSbtwF.angle_eq_left E, hSbtwE.angle_eq_right B]
  have hcos_half : Real.cos (∠ B A C / 2) = dist A F / dist A I := by
    rw [← hFAI, angle, InnerProductGeometry.cos_angle]
    have hinner : ⟪F -ᵥ A, I -ᵥ A⟫ = dist A F ^ 2 := by
      have hdecomp : I -ᵥ A = (I -ᵥ F) + (F -ᵥ A) := (vsub_add_vsub_cancel I F A).symm
      have h0 : ⟪F -ᵥ A, I -ᵥ F⟫ = 0 := by
        rw [← neg_vsub_eq_vsub_rev A F, inner_neg_left, hAF_orth, neg_zero]
      rw [hdecomp, inner_add_right, h0, zero_add, real_inner_self_eq_norm_sq,
        ← dist_eq_norm_vsub V, dist_comm F A]
    rw [hinner, ← dist_eq_norm_vsub V F A, ← dist_eq_norm_vsub V I A, dist_comm F A, dist_comm I A]
    field_simp [hAF_pos.ne', hAI_pos.ne']
  have hAF_sq : dist A F ^ 2 = dist A I ^ 2 * Real.cos (∠ B A C / 2) ^ 2 := by
    rw [hcos_half, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hAI_pos.ne')]
  have hr_sq : r ^ 2 = dist A I ^ 2 * Real.sin (∠ B A C / 2) ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq (∠ B A C / 2)
    nlinarith [hAI_sq_F, hAF_sq]
  have hcos_double : Real.cos (∠ B A C) = 1 - 2 * Real.sin (∠ B A C / 2) ^ 2 := by
    have hc := Real.cos_two_mul (∠ B A C / 2)
    have hs := Real.sin_sq_add_cos_sq (∠ B A C / 2)
    rw [show 2 * (∠ B A C / 2) = ∠ B A C by ring] at hc
    linarith
  have hcos_double' : 1 + Real.cos (∠ B A C) = 2 * Real.cos (∠ B A C / 2) ^ 2 := by
    have hs := Real.sin_sq_add_cos_sq (∠ B A C / 2)
    linarith
  have hFE_sq_A : dist F E ^ 2 = 2 * r ^ 2 * (1 - Real.cos (Real.pi - ∠ B A C)) := by
    have hlaw := EuclideanGeometry.law_cos F A E
    simp_rw [← pow_two] at hlaw
    rw [dist_comm F A, dist_comm E A, ← hAF_eq_AE, hFAE] at hlaw
    have hstep1 : dist F E ^ 2 = 2 * dist A F ^ 2 * (1 - Real.cos (∠ B A C)) := by
      linarith
    rw [hstep1, hAF_sq, hcos_double, Real.cos_pi_sub]
    calc
      2 * (dist A I ^ 2 * Real.cos (∠ B A C / 2) ^ 2) *
          (1 - (1 - 2 * Real.sin (∠ B A C / 2) ^ 2))
        = 2 * (dist A I ^ 2 * Real.sin (∠ B A C / 2) ^ 2) *
            (2 * Real.cos (∠ B A C / 2) ^ 2) := by ring
      _ = 2 * r ^ 2 * (1 + Real.cos (∠ B A C)) := by rw [← hr_sq, ← hcos_double']
      _ = 2 * r ^ 2 * (1 - -Real.cos (∠ B A C)) := by ring
  have hFE_sq_I : dist F E ^ 2 = 2 * r ^ 2 * (1 - Real.cos (∠ E I F)) := by
    have hlaw := EuclideanGeometry.law_cos F I E
    simp_rw [← pow_two] at hlaw
    rw [hFI, hEI, angle_comm F I E] at hlaw
    linarith
  have hcos_eq : Real.cos (∠ E I F) = Real.cos (Real.pi - ∠ B A C) := by
    have hr2 : 2 * r ^ 2 ≠ 0 := by positivity
    have hsub : 2 * r ^ 2 * (Real.cos (∠ E I F) - Real.cos (Real.pi - ∠ B A C)) = 0 := by
      linarith [hFE_sq_A, hFE_sq_I]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hr2)
  refine Real.injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩ ?_ hcos_eq
  exact ⟨sub_nonneg.mpr (angle_le_pi _ _ _), sub_le_self _ (angle_nonneg _ _ _)⟩

private lemma two_mul_angle_contactSimplex_le_pi (t : Triangle ℝ P) {i₁ i₂ i₃ : Fin 3}
    (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    2 * ∠ ((contactSimplex t).points i₂) ((contactSimplex t).points i₁)
      ((contactSimplex t).points i₃) ≤ Real.pi := by
  let w : Fin 3 → ℝ := t.excenterWeights ∅
  let I : P := t.incenter
  let x : V := (contactSimplex t).points i₁ -ᵥ I
  let y : V := (contactSimplex t).points i₂ -ᵥ I
  let z : V := (contactSimplex t).points i₃ -ᵥ I
  have hw_pos : ∀ k, 0 < w k := t.excenterWeights_empty_pos
  have hvsub : ∑ k : Fin 3, w k • ((contactSimplex t).points k -ᵥ I) = 0 := by
    have hcomb := incenter_eq_affineCombination_contactSimplex t
    rw [← vsub_eq_zero_iff_eq,
      ← Finset.sum_smul_vsub_const_eq_affineCombination_vsub _ _ _ _
        t.excenterExists_empty.sum_excenterWeights_eq_one] at hcomb
    exact hcomb
  have hsum3 : w i₁ • x + w i₂ • y + w i₃ • z = 0 := by
    have hsplit : ∑ k : Fin 3, w k • ((contactSimplex t).points k -ᵥ I) =
        w i₁ • x + w i₂ • y + w i₃ • z := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h₁₂.symm, Finset.mem_univ i₂⟩)]
      have hsingle : (Finset.univ.erase i₁).erase i₂ = {i₃} := by
        ext k
        simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_singleton, and_true]
        rcases fin_three_eq_triple h₁₂ h₁₃ h₂₃ k with rfl | rfl | rfl
        · simp [h₁₃]
        · simp [h₂₃]
        · simp [h₁₃.symm, h₂₃.symm]
      rw [hsingle, Finset.sum_singleton, add_assoc]
    rwa [hsplit] at hvsub
  let a : ℝ := w i₂ / w i₁
  let b : ℝ := w i₃ / w i₁
  have ha : 0 < a := div_pos (hw_pos i₂) (hw_pos i₁)
  have hb : 0 < b := div_pos (hw_pos i₃) (hw_pos i₁)
  have hx_eq : x = -(a • y + b • z) := by
    have hw1 : w i₁ ≠ 0 := (hw_pos i₁).ne'
    apply smul_right_injective V hw1
    calc
      w i₁ • x = -(w i₂ • y + w i₃ • z) :=
        eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact hsum3)
      _ = w i₁ • (-(a • y + b • z)) := by
        rw [smul_neg, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hw1,
          mul_div_cancel₀ _ hw1]
  have hx_norm : ‖x‖ = t.inradius := by
    rw [← dist_eq_norm_vsub V, contactSimplex_points, dist_comm]; exact t.dist_incenter i₁
  have hy_norm : ‖y‖ = t.inradius := by
    rw [← dist_eq_norm_vsub V, contactSimplex_points, dist_comm]; exact t.dist_incenter i₂
  have hz_norm : ‖z‖ = t.inradius := by
    rw [← dist_eq_norm_vsub V, contactSimplex_points, dist_comm]; exact t.dist_incenter i₃
  have hnorm_x_sq : ‖x‖ ^ 2 = ‖a • y + b • z‖ ^ 2 := by rw [hx_eq, norm_neg]
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le,
    real_inner_smul_left, real_inner_smul_right, hx_norm, hy_norm, hz_norm] at hnorm_x_sq
  have hyz : 2 * a * b * ⟪y, z⟫ = (1 - a ^ 2 - b ^ 2) * t.inradius ^ 2 := by
    linarith [hnorm_x_sq]
  have hdiff1 :
      (contactSimplex t).points i₂ -ᵥ (contactSimplex t).points i₁ = (1 + a) • y + b • z := by
    rw [← vsub_sub_vsub_cancel_right _ _ I]
    change y - x = (1 + a) • y + b • z
    rw [hx_eq, sub_neg_eq_add, add_smul, one_smul]
    abel
  have hdiff2 :
      (contactSimplex t).points i₃ -ᵥ (contactSimplex t).points i₁ = a • y + (1 + b) • z := by
    rw [← vsub_sub_vsub_cancel_right _ _ I]
    change z - x = a • y + (1 + b) • z
    rw [hx_eq, sub_neg_eq_add, add_smul, one_smul]
    abel
  have hinner_diff :
      2 * a * b * ⟪(contactSimplex t).points i₂ -ᵥ (contactSimplex t).points i₁,
          (contactSimplex t).points i₃ -ᵥ (contactSimplex t).points i₁⟫ =
        (1 + a + b) * a * b * ‖y + z‖ ^ 2 := by
    have hzy : ⟪z, y⟫ = ⟪y, z⟫ := (real_inner_comm z y).symm
    rw [hdiff1, hdiff2, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hzy, hy_norm, hz_norm,
      norm_add_sq_real, hy_norm, hz_norm]
    linear_combination ((1 + a) * (1 + b) + a * b - (1 + a + b)) * hyz
  have hnonneg : 0 ≤ ⟪(contactSimplex t).points i₂ -ᵥ (contactSimplex t).points i₁,
      (contactSimplex t).points i₃ -ᵥ (contactSimplex t).points i₁⟫ := by
    have hrhs : 0 ≤ (1 + a + b) * a * b * ‖y + z‖ ^ 2 := by positivity
    have hab : 0 < 2 * a * b := by positivity
    nlinarith [hinner_diff, hrhs]
  have hle : ∠ ((contactSimplex t).points i₂) ((contactSimplex t).points i₁)
      ((contactSimplex t).points i₃) ≤ Real.pi / 2 := by
    rw [angle, InnerProductGeometry.angle, Real.arccos_le_pi_div_two]
    exact div_nonneg hnonneg (by positivity)
  linarith

/-- Each interior angle of the contact triangle of $t$ equals $(\pi - \alpha) / 2$, where $\alpha$
is the corresponding interior angle of $t$. -/
theorem angle_contactSimplex (t : Triangle ℝ P) {i₁ i₂ i₃ : Fin 3}
    (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    ∠ ((contactSimplex t).points i₂) ((contactSimplex t).points i₁) ((contactSimplex t).points i₃) =
      (Real.pi - ∠ (t.points i₂) (t.points i₁) (t.points i₃)) / 2 := by
  let S : AffineSubspace ℝ P := affineSpan ℝ (Set.range t.points)
  let t' : Triangle ℝ S := t.restrict S le_rfl
  have : Fact (Module.finrank ℝ S.direction = 2) :=
    ⟨by rw [direction_affineSpan]; exact t.independent.finrank_vectorSpan (Fintype.card_fin 3)⟩
  have hcent :
      ∠ (t'.touchpoint ∅ i₂) t'.incenter (t'.touchpoint ∅ i₃) =
        2 * ∠ (t'.touchpoint ∅ i₂) (t'.touchpoint ∅ i₁) (t'.touchpoint ∅ i₃) := by
    refine Sphere.angle_center_eq_two_mul_angle_of_two_mul_angle_le_pi
      (t'.touchpoint_mem_insphere i₂) (t'.touchpoint_mem_insphere i₁)
      (t'.touchpoint_mem_insphere i₃) (t'.touchpoint_empty_injective.ne h₁₂)
      (t'.touchpoint_empty_injective.ne h₁₃) ?_
    have hle := two_mul_angle_contactSimplex_le_pi t h₁₂ h₁₃ h₂₃
    simpa [t', ← S.angle_coe, t.excenterExists_empty.touchpoint_restrict] using hle
  have hcent' :
      ∠ (t.touchpoint ∅ i₂) t.incenter (t.touchpoint ∅ i₃) =
        2 * ∠ ((contactSimplex t).points i₂) ((contactSimplex t).points i₁)
          ((contactSimplex t).points i₃) := by
    simpa [t', ← S.angle_coe, t.excenterExists_empty.touchpoint_restrict,
      t.incenter_restrict] using hcent
  rw [angle_touchpoint_incenter_touchpoint t h₁₂ h₁₃ h₂₃] at hcent'
  linarith

/-- The inradius-to-circumradius ratio of any Euclidean triangle expressed in terms of the sines
of its three interior angles:
$$r / R = \frac{2 \sin A \sin B \sin C}{\sin A + \sin B + \sin C}.$$ -/
theorem inradius_div_circumradius_eq_sin (t : Triangle ℝ P) :
    t.inradius / t.circumradius =
      (2 * Real.sin (∠ (t.points 1) (t.points 0) (t.points 2)) *
        Real.sin (∠ (t.points 2) (t.points 1) (t.points 0)) *
        Real.sin (∠ (t.points 0) (t.points 2) (t.points 1))) /
      (Real.sin (∠ (t.points 1) (t.points 0) (t.points 2)) +
        Real.sin (∠ (t.points 2) (t.points 1) (t.points 0)) +
        Real.sin (∠ (t.points 0) (t.points 2) (t.points 1))) := by
  let A := ∠ (t.points 1) (t.points 0) (t.points 2)
  let B := ∠ (t.points 2) (t.points 1) (t.points 0)
  let C := ∠ (t.points 0) (t.points 2) (t.points 1)
  have hsinA : 0 < Real.sin A :=
    sin_pos_of_not_collinear (not_collinear_points (t := t) (by decide) (by decide) (by decide))
  have hsinB : 0 < Real.sin B :=
    sin_pos_of_not_collinear (not_collinear_points (t := t) (by decide) (by decide) (by decide))
  have hsinC : 0 < Real.sin C :=
    sin_pos_of_not_collinear (not_collinear_points (t := t) (by decide) (by decide) (by decide))
  have hR_pos : 0 < t.circumradius := t.circumradius_pos
  have ha : dist (t.points 1) (t.points 2) = 2 * t.circumradius * Real.sin A := by
    have h := t.dist_div_sin_angle_eq_two_mul_circumradius (i₁ := 1) (i₂ := 0) (i₃ := 2)
      (by decide) (by decide) (by decide)
    exact (div_eq_iff hsinA.ne').mp h
  have hb : dist (t.points 2) (t.points 0) = 2 * t.circumradius * Real.sin B := by
    have h := t.dist_div_sin_angle_eq_two_mul_circumradius (i₁ := 2) (i₂ := 1) (i₃ := 0)
      (by decide) (by decide) (by decide)
    exact (div_eq_iff hsinB.ne').mp h
  have hc : dist (t.points 0) (t.points 1) = 2 * t.circumradius * Real.sin C := by
    have h := t.dist_div_sin_angle_eq_two_mul_circumradius (i₁ := 0) (i₂ := 2) (i₃ := 1)
      (by decide) (by decide) (by decide)
    exact (div_eq_iff hsinC.ne').mp h
  have hf0 : (t.faceOpposite 0).volume = dist (t.points 1) (t.points 2) := by
    rw [Simplex.volume_eq_dist, Simplex.faceOpposite_point_eq_point_succAbove,
      Simplex.faceOpposite_point_eq_point_succAbove]
    rfl
  have hf1 : (t.faceOpposite 1).volume = dist (t.points 2) (t.points 0) := by
    rw [Simplex.volume_eq_dist, Simplex.faceOpposite_point_eq_point_succAbove,
      Simplex.faceOpposite_point_eq_point_succAbove, dist_comm]
    rfl
  have hf2 : (t.faceOpposite 2).volume = dist (t.points 0) (t.points 1) := by
    rw [Simplex.volume_eq_dist, Simplex.faceOpposite_point_eq_point_succAbove,
      Simplex.faceOpposite_point_eq_point_succAbove]
    rfl
  have hsum_face : ∑ i : Fin 3, (t.faceOpposite i).volume =
      2 * t.circumradius * (Real.sin A + Real.sin B + Real.sin C) := by
    rw [Fin.sum_univ_three, hf0, hf1, hf2, ha, hb, hc]
    ring
  have hvol : t.volume = 2 * t.circumradius ^ 2 * Real.sin A * Real.sin B * Real.sin C := by
    have hv := t.volume_eq_mul_sin (i₁ := 1) (i₂ := 0) (i₃ := 2)
      (by decide) (by decide) (by decide)
    rw [dist_comm (t.points 1) (t.points 0), dist_comm (t.points 0) (t.points 2), hc, hb] at hv
    calc
      t.volume = 2⁻¹ * (2 * t.circumradius * Real.sin C) * (2 * t.circumradius * Real.sin B) *
          Real.sin A := hv
      _ = 2 * t.circumradius ^ 2 * Real.sin A * Real.sin B * Real.sin C := by ring
  have hinr := t.inradius_eq_mul_volume_div_sum_faceVolume
  rw [hinr, hvol, hsum_face]
  dsimp only [A, B, C]
  norm_num
  have hsin_sum :
      Real.sin (∠ (t.points 1) (t.points 0) (t.points 2)) +
        Real.sin (∠ (t.points 2) (t.points 1) (t.points 0)) +
        Real.sin (∠ (t.points 0) (t.points 2) (t.points 1)) ≠ 0 := by
    dsimp only [A, B, C] at hsinA hsinB hsinC
    positivity
  field_simp [hR_pos.ne', hsin_sum]

end ContactAndSine

/-! ### Concrete planar equilateral triangle witness -/

section Witness

/-- Vertices $(0, 0), (1, 0), (1/2, \sqrt{3}/2)$ of the unit equilateral triangle in
$\mathbb{R}^2$. -/
@[expose] noncomputable def equilateralTriangle2DVertices : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[0, 0], !₂[1, 0], !₂[1 / 2, Real.sqrt 3 / 2]]

/-- Definitional unfolding of `PaperLib.Affine.Triangle.equilateralTriangle2DVertices`. -/
theorem equilateralTriangle2DVertices_def :
    equilateralTriangle2DVertices = ![!₂[0, 0], !₂[1, 0], !₂[1 / 2, Real.sqrt 3 / 2]] :=
  rfl

/-- Evaluation of `equilateralTriangle2DVertices` at index `0`. -/
@[simp, grind =]
theorem equilateralTriangle2DVertices_zero :
    equilateralTriangle2DVertices 0 = !₂[0, 0] :=
  rfl

/-- Evaluation of `equilateralTriangle2DVertices` at index `1`. -/
@[simp, grind =]
theorem equilateralTriangle2DVertices_one :
    equilateralTriangle2DVertices 1 = !₂[1, 0] :=
  rfl

/-- Evaluation of `equilateralTriangle2DVertices` at index `2`. -/
@[simp, grind =]
theorem equilateralTriangle2DVertices_two :
    equilateralTriangle2DVertices 2 = !₂[1 / 2, Real.sqrt 3 / 2] :=
  rfl

/-- The three vertices of `equilateralTriangle2DVertices` are affinely independent over
$\mathbb{R}$. -/
theorem affineIndependent_equilateralTriangle2DVertices :
    AffineIndependent ℝ equilateralTriangle2DVertices := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0, Fintype.linearIndependent_iff]
  intro g hg i
  have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    ext ⟨x, hx⟩
    fin_cases x
    · exact (hx rfl).elim
    · simp
    · simp
  change ∑ x ∈ (Finset.univ : Finset {x : Fin 3 // x ≠ 0}),
    g x • (equilateralTriangle2DVertices x -ᵥ equilateralTriangle2DVertices 0) = 0 at hg
  rw [huniv, Finset.sum_pair (by decide)] at hg
  have hc0 : g ⟨1, by decide⟩ + g ⟨2, by decide⟩ * (1 / 2) = 0 := by
    simpa [equilateralTriangle2DVertices, vsub_eq_sub] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
  have hc1 : g ⟨2, by decide⟩ * (Real.sqrt 3 / 2) = 0 := by
    simpa [equilateralTriangle2DVertices, vsub_eq_sub] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
  have hs3 : 0 < Real.sqrt 3 / 2 := by positivity
  have hg2 : g ⟨2, by decide⟩ = 0 := by nlinarith
  have hg1 : g ⟨1, by decide⟩ = 0 := by nlinarith
  rcases i with ⟨x, hx⟩
  fin_cases x
  · exact (hx rfl).elim
  · exact hg1
  · exact hg2

/-- The concrete unit equilateral triangle in $\mathbb{R}^2$ with vertices
$(0, 0), (1, 0), (1/2, \sqrt{3}/2)$. -/
@[expose] noncomputable def equilateralTriangle2D : Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨equilateralTriangle2DVertices, affineIndependent_equilateralTriangle2DVertices⟩

/-- Definitional unfolding of `PaperLib.Affine.Triangle.equilateralTriangle2D`. -/
theorem equilateralTriangle2D_def :
    equilateralTriangle2D =
      ⟨equilateralTriangle2DVertices, affineIndependent_equilateralTriangle2DVertices⟩ :=
  rfl

/-- The vertex family of `equilateralTriangle2D` is `equilateralTriangle2DVertices`. -/
@[simp, grind =]
theorem equilateralTriangle2D_points :
    equilateralTriangle2D.points = equilateralTriangle2DVertices :=
  rfl

/-- `equilateralTriangle2D` is equilateral with all side lengths equal to $1$. -/
theorem equilateral_equilateralTriangle2D : equilateralTriangle2D.Equilateral := by
  refine ⟨1, fun i j hij ↦ ?_⟩
  have hsq :
      dist (equilateralTriangle2D.points i) (equilateralTriangle2D.points j) ^ 2 = 1 ^ 2 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    all_goals try exact (hij rfl).elim
    all_goals
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        equilateralTriangle2D_points, equilateralTriangle2DVertices_zero,
        equilateralTriangle2DVertices_one, equilateralTriangle2DVertices_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs]
      nlinarith [h3]
  exact (sq_eq_sq₀ dist_nonneg zero_le_one).mp hsq

/-- For `equilateralTriangle2D`, Euler's inequality holds with equality:
$2 r = R$. -/
theorem two_mul_inradius_equilateralTriangle2D :
    2 * equilateralTriangle2D.inradius = equilateralTriangle2D.circumradius := by
  have heq := equilateral_equilateralTriangle2D
  have hA : ∠ (equilateralTriangle2D.points 1) (equilateralTriangle2D.points 0)
      (equilateralTriangle2D.points 2) = Real.pi / 3 :=
    Affine.Simplex.Equilateral.angle_eq_pi_div_three heq (by decide) (by decide) (by decide)
  have hB : ∠ (equilateralTriangle2D.points 2) (equilateralTriangle2D.points 1)
      (equilateralTriangle2D.points 0) = Real.pi / 3 :=
    Affine.Simplex.Equilateral.angle_eq_pi_div_three heq (by decide) (by decide) (by decide)
  have hC : ∠ (equilateralTriangle2D.points 0) (equilateralTriangle2D.points 2)
      (equilateralTriangle2D.points 1) = Real.pi / 3 :=
    Affine.Simplex.Equilateral.angle_eq_pi_div_three heq (by decide) (by decide) (by decide)
  have hratio := inradius_div_circumradius_eq_sin equilateralTriangle2D
  rw [hA, hB, hC, Real.sin_pi_div_three] at hratio
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hR : equilateralTriangle2D.circumradius ≠ 0 := equilateralTriangle2D.circumradius_pos.ne'
  have hhalf : equilateralTriangle2D.inradius / equilateralTriangle2D.circumradius = 1 / 2 := by
    rw [hratio]
    field_simp [h3]
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
    nlinarith [hs3]
  exact (div_eq_iff hR).mp hhalf |> fun h ↦ by linarith

/-- The contact triangle of `equilateralTriangle2D` has interior angle $\pi / 3$ at index `0`. -/
theorem angle_contactSimplex_equilateralTriangle2D :
    ∠ ((contactSimplex equilateralTriangle2D).points 1)
      ((contactSimplex equilateralTriangle2D).points 0)
      ((contactSimplex equilateralTriangle2D).points 2) = Real.pi / 3 := by
  rw [angle_contactSimplex equilateralTriangle2D (by decide) (by decide) (by decide),
    Affine.Simplex.Equilateral.angle_eq_pi_div_three equilateral_equilateralTriangle2D
      (by decide) (by decide) (by decide)]
  ring

end Witness

end PaperLib.Affine.Triangle
