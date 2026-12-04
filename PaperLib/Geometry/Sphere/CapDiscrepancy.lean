/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Sphere.Cap
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Geometry.Sphere.CapMeasure
import PaperLib.Geometry.Sphere.LinearIsometry
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Spherical Cap Discrepancy and Exact Cap Measures on the 2-Sphere

This module defines the spherical cap discrepancy of a finite point configuration on the unit
sphere `Metric.sphere (0 : E) 1` of a finite-dimensional real inner product space `E`, establishes
its basic API and linear-isometry invariance, computes the exact measure of closed and open
spherical caps on `S² ⊆ EuclideanSpace ℝ (Fin 3)`, and evaluates the discrepancy on concrete
singleton and antipodal-pair witnesses. All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Cap measure invariance and slice nullity**: for any linear isometric equivalence
   `e : E ≃ₗᵢ[ℝ] F`, `TauCeti.Probability.uniformSphereMeasure` preserves closed and open spherical
   caps (`PaperLib.Metric.uniformSphereMeasure_closedSphericalCap_map`,
   `PaperLib.Metric.uniformSphereMeasure_openSphericalCap_map`), yielding rotational invariance
   on `sphere (0 : E) 1`. In dimension `d ≥ 2`, every affine slice `{x | ⟪v, x⟫ = t}` (`v ≠ 0`)
   has uniform sphere measure zero (`PaperLib.Metric.uniformSphereMeasure_inner_eq_const`), so
   open and closed spherical caps have equal uniform measure.
2. **Spherical cap discrepancy**: for a finite subset `P : Finset (sphere (0 : E) 1)`,
   `PaperLib.Metric.capDiscrepancyAt P w t` is the absolute difference between the empirical cap
   frequency `|P ∩ C(w, t)| / |P|` and `(uniformSphereMeasure E (C(w, t))).toReal` (set to `0`
   when `P = ∅`), and `PaperLib.Metric.sphericalCapDiscrepancy P` is its supremum over
   `(w, t) ∈ sphere (0 : E) 1 × [-1, 1]` (set to `0` when `P = ∅`). It takes values in `[0, 1]`,
   dominates `capDiscrepancyAt P w t` for all `t : ℝ`, admits universal upper-bound and witness
   lower-bound principles, and is invariant under `E ≃ₗᵢ[ℝ] F`.
3. **Exact `S²` cap measure formula**: on `EuclideanSpace ℝ (Fin 3)`, the centered symmetric Beta
   parameter `(3 - 1) / 2 = 1` gives `betaMeasure 1 1 = uniformMeasure 0 1`, whence both closed and
   open spherical caps at threshold `t ∈ [-1, 1]` have uniform measure `(1 - t) / 2`
   (`PaperLib.Metric.uniformSphereMeasure_closedSphericalCap_fin3`,
   `PaperLib.Metric.uniformSphereMeasure_openSphericalCap_fin3`).
4. **Concrete witnesses and sharpness**: in dimension `d ≥ 2`, every singleton `{p}` has
   discrepancy `1` (`PaperLib.Metric.sphericalCapDiscrepancy_singleton`,
   `PaperLib.Metric.sphericalCapDiscrepancy_singleton_fin3`), whereas on `S⁰ ⊆ ℝ¹` (`d = 1`) a
   singleton has discrepancy `1 / 2` (`PaperLib.Metric.sphericalCapDiscrepancy_singleton_fin1`),
   showing `d ≥ 2` is sharp. On `S² ⊆ ℝ³`, every antipodal pair `{p, -p}` has discrepancy `1 / 2`
   (`PaperLib.Metric.sphericalCapDiscrepancy_pair_neg_fin3`).

## Main definitions

* `PaperLib.Metric.capDiscrepancyAt`: pointwise spherical cap discrepancy at `(w, t)`.
* `PaperLib.Metric.sphericalCapDiscrepancy`: global spherical cap discrepancy over
  `sphere (0 : E) 1 × [-1, 1]`.

## Main results

* `PaperLib.Metric.uniformSphereMeasure_closedSphericalCap_map`,
  `PaperLib.Metric.uniformSphereMeasure_openSphericalCap_map`,
  `PaperLib.Metric.uniformSphereMeasure_closedSphericalCap_eq_of_mem_sphere`,
  `PaperLib.Metric.uniformSphereMeasure_openSphericalCap_eq_of_mem_sphere`,
  `PaperLib.Metric.uniformSphereMeasure_inner_eq_const`,
  `PaperLib.Metric.uniformSphereMeasure_openSphericalCap_eq_closedSphericalCap_of_ne_zero`:
  linear-isometry and rotational invariance, affine slice nullity, and open/closed cap measure
  equality.
* `PaperLib.Metric.capDiscrepancyAt_def`, `PaperLib.Metric.capDiscrepancyAt_of_nonempty`,
  `PaperLib.Metric.capDiscrepancyAt_eq_of_decidable`, `PaperLib.Metric.capDiscrepancyAt_empty`,
  `PaperLib.Metric.capDiscrepancyAt_nonneg`, `PaperLib.Metric.capDiscrepancyAt_le_one`,
  `PaperLib.Metric.capDiscrepancyAt_eq_zero_of_le_neg_one`,
  `PaperLib.Metric.capDiscrepancyAt_eq_zero_of_one_lt`,
  `PaperLib.Metric.capDiscrepancyAt_map_linearIsometryEquiv`: pointwise spherical cap discrepancy
  API and orthogonal invariance.
* `PaperLib.Metric.sphericalCapDiscrepancy_def`, `PaperLib.Metric.sphericalCapDiscrepancy_empty`,
  `PaperLib.Metric.sphericalCapDiscrepancy_nonneg`,
  `PaperLib.Metric.sphericalCapDiscrepancy_le_one`,
  `PaperLib.Metric.capDiscrepancyAt_le_sphericalCapDiscrepancy`,
  `PaperLib.Metric.sphericalCapDiscrepancy_le_of_forall`,
  `PaperLib.Metric.le_sphericalCapDiscrepancy_of_mem`,
  `PaperLib.Metric.sphericalCapDiscrepancy_map_linearIsometryEquiv`,
  `PaperLib.Metric.sphericalCapDiscrepancy_image_linearIsometryEquiv`: spherical cap discrepancy
  supremum API and orthogonal invariance.
* `PaperLib.Metric.uniformSphereMeasure_closedSphericalCap_fin3_eq_ofReal`,
  `PaperLib.Metric.uniformSphereMeasure_closedSphericalCap_fin3`,
  `PaperLib.Metric.uniformSphereMeasure_openSphericalCap_fin3_eq_ofReal`,
  `PaperLib.Metric.uniformSphereMeasure_openSphericalCap_fin3`: exact `(1 - t) / 2` formula for
  closed and open spherical caps on `S²`.
* `PaperLib.Metric.sphericalCapDiscrepancy_singleton`,
  `PaperLib.Metric.sphericalCapDiscrepancy_singleton_fin3`,
  `PaperLib.Metric.sphericalCapDiscrepancy_pair_neg_fin3`,
  `PaperLib.Metric.sphericalCapDiscrepancy_singleton_fin1`: concrete discrepancy evaluations and
  `d ≥ 2` sharpness witness.

## References

* J. Beck and W. W. L. Chen, *Irregularities of Distribution*, Cambridge University Press, 1987,
  `doi:10.1017/cbo9780511565984`.
* J. Beck, *Sums of distances between points on a sphere - an application of the theory of
  irregularities of distribution to discrete Geometry*, Mathematika 31 (1984), 33–41,
  `doi:10.1112/s0025579300010639`.
* K. B. Stolarsky, *Sums of distances between points on a sphere. II*, Proceedings of the American
  Mathematical Society 41 (1973), 575–582, `doi:10.1090/s0002-9939-1973-0333995-9`.
* S. V. Borodachov, D. P. Hardin, and E. B. Saff, *Discrete Energy on Rectifiable Sets*, Springer
  Monographs in Mathematics, Springer, 2019, `doi:10.1007/978-0-387-84808-2`.
* F. Dai and Y. Xu, *Approximation Theory and Harmonic Analysis on Spheres and Balls*, Springer,
  2013, `doi:10.1007/978-1-4614-6660-4`, `ISBN 978-1-4614-6659-8`.
* C. Aistleitner, J. S. Brauchart, and J. Dick, *Point sets on the sphere S² with small spherical
  cap discrepancy*, Discrete & Computational Geometry 48 (2012), 990–1024,
  `doi:10.1007/s00454-012-9451-3`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set
open scoped RealInnerProductSpace

/-! ### 1. Cap Measure Invariance and Affine Slice Nullity -/

namespace PaperLib.Metric

section CapPreimage

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma preimage_unitSphereEquiv_closedSphericalCap (e : E ≃ₗᵢ[ℝ] F) (a : E) (t : ℝ) :
    e.unitSphereEquiv ⁻¹' closedSphericalCap (e a) t = closedSphericalCap a t := by
  ext x
  simp only [mem_preimage, mem_closedSphericalCap,
    LinearIsometryEquiv.coe_unitSphereEquiv_apply, e.inner_map_map]

private lemma preimage_unitSphereEquiv_openSphericalCap (e : E ≃ₗᵢ[ℝ] F) (a : E) (t : ℝ) :
    e.unitSphereEquiv ⁻¹' openSphericalCap (e a) t = openSphericalCap a t := by
  ext x
  simp only [mem_preimage, mem_openSphericalCap,
    LinearIsometryEquiv.coe_unitSphereEquiv_apply, e.inner_map_map]

end CapPreimage

section CapMeasureInvariance

open TauCeti.Probability

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

private lemma map_unitSphereEquiv_uniformSphereMeasure (e : E ≃ₗᵢ[ℝ] F) :
    (uniformSphereMeasure E).map e.unitSphereEquiv = uniformSphereMeasure F := by
  have hfn : (Subtype.map e fun x hx ↦ by simpa using hx :
      sphere (0 : E) 1 → sphere (0 : F) 1) = e.unitSphereEquiv :=
    funext fun x ↦ Subtype.ext (LinearIsometryEquiv.coe_unitSphereEquiv_apply e x).symm
  simpa only [hfn] using e.map_uniformSphereMeasure

/-- Uniform sphere measure of a closed spherical cap is invariant under linear isometric
equivalences `e : E ≃ₗᵢ[ℝ] F`. -/
theorem uniformSphereMeasure_closedSphericalCap_map (e : E ≃ₗᵢ[ℝ] F) (a : E) (t : ℝ) :
    uniformSphereMeasure F (closedSphericalCap (e a) t) =
      uniformSphereMeasure E (closedSphericalCap a t) := by
  have hmeas : Measurable (e.unitSphereEquiv : sphere (0 : E) 1 → sphere (0 : F) 1) :=
    e.isometry_unitSphereEquiv.continuous.measurable
  rw [← map_unitSphereEquiv_uniformSphereMeasure e,
    Measure.map_apply hmeas (isClosed_closedSphericalCap (e a) t).measurableSet,
    preimage_unitSphereEquiv_closedSphericalCap]

/-- Uniform sphere measure of an open spherical cap is invariant under linear isometric
equivalences `e : E ≃ₗᵢ[ℝ] F`. -/
theorem uniformSphereMeasure_openSphericalCap_map (e : E ≃ₗᵢ[ℝ] F) (a : E) (t : ℝ) :
    uniformSphereMeasure F (openSphericalCap (e a) t) =
      uniformSphereMeasure E (openSphericalCap a t) := by
  have hmeas : Measurable (e.unitSphereEquiv : sphere (0 : E) 1 → sphere (0 : F) 1) :=
    e.isometry_unitSphereEquiv.continuous.measurable
  rw [← map_unitSphereEquiv_uniformSphereMeasure e,
    Measure.map_apply hmeas (isOpen_openSphericalCap (e a) t).measurableSet,
    preimage_unitSphereEquiv_openSphericalCap]

/-- Rotational invariance of closed spherical cap measures on `sphere (0 : E) 1`: any two unit
directions give the same uniform sphere measure at threshold `t`. -/
theorem uniformSphereMeasure_closedSphericalCap_eq_of_mem_sphere {w₁ w₂ : E}
    (hw₁ : w₁ ∈ sphere (0 : E) 1) (hw₂ : w₂ ∈ sphere (0 : E) 1) (t : ℝ) :
    uniformSphereMeasure E (closedSphericalCap w₁ t) =
      uniformSphereMeasure E (closedSphericalCap w₂ t) := by
  obtain ⟨e, he⟩ :=
    LinearIsometryEquiv.exists_linearIsometryEquiv_sphere_apply_eq (𝕜 := ℝ) hw₁ hw₂
  rw [← he, uniformSphereMeasure_closedSphericalCap_map]

/-- Rotational invariance of open spherical cap measures on `sphere (0 : E) 1`: any two unit
directions give the same uniform sphere measure at threshold `t`. -/
theorem uniformSphereMeasure_openSphericalCap_eq_of_mem_sphere {w₁ w₂ : E}
    (hw₁ : w₁ ∈ sphere (0 : E) 1) (hw₂ : w₂ ∈ sphere (0 : E) 1) (t : ℝ) :
    uniformSphereMeasure E (openSphericalCap w₁ t) =
      uniformSphereMeasure E (openSphericalCap w₂ t) := by
  obtain ⟨e, he⟩ :=
    LinearIsometryEquiv.exists_linearIsometryEquiv_sphere_apply_eq (𝕜 := ℝ) hw₁ hw₂
  rw [← he, uniformSphereMeasure_openSphericalCap_map]

/-- In dimension `d ≥ 2`, every affine inner-product slice `{x | ⟪v, x⟫ = t}` orthogonal to a
nonzero vector `v` has uniform sphere measure zero. -/
theorem uniformSphereMeasure_inner_eq_const (hd : 2 ≤ Module.finrank ℝ E) {v : E} (hv : v ≠ 0)
    (t : ℝ) :
    uniformSphereMeasure E {x : sphere (0 : E) 1 | ⟪v, (x : E)⟫ = t} = 0 := by
  have hmeas : Measurable (fun u : sphere (0 : E) 1 ↦ ⟪v, (u : E)⟫) := by fun_prop
  have hset : {x : sphere (0 : E) 1 | ⟪v, (x : E)⟫ = t} =
      (fun u : sphere (0 : E) 1 ↦ ⟪v, (u : E)⟫) ⁻¹' {t} := rfl
  rw [hset, ← Measure.map_apply hmeas (measurableSet_singleton t),
    map_inner_uniformSphereMeasure hd v,
    Measure.map_apply (by fun_prop) (measurableSet_singleton t)]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hpre : (fun y : ℝ ↦ ‖v‖ * (-1 + 2 * y)) ⁻¹' {t} = {(t / ‖v‖ + 1) / 2} := by
    ext y
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro hy
      have h1 : -1 + 2 * y = t / ‖v‖ := (eq_div_iff hv_pos.ne').mpr (by linarith)
      linarith
    · intro hy
      rw [hy]
      field_simp [hv_pos.ne']
      ring
  rw [hpre, betaMeasure_eq_withDensity_ofReal, withDensity_apply _ (measurableSet_singleton _),
    Measure.restrict_singleton, measure_singleton, zero_smul, lintegral_zero_measure]

/-- In dimension `d ≥ 2`, open and closed spherical caps in any nonzero direction `v` at any
threshold `t` have the same uniform sphere measure. -/
theorem uniformSphereMeasure_openSphericalCap_eq_closedSphericalCap_of_ne_zero
    (hd : 2 ≤ Module.finrank ℝ E) {v : E} (hv : v ≠ 0) (t : ℝ) :
    uniformSphereMeasure E (openSphericalCap v t) =
      uniformSphereMeasure E (closedSphericalCap v t) := by
  have hsub : openSphericalCap v t ⊆ closedSphericalCap v t :=
    openSphericalCap_subset_closedSphericalCap v t
  have hdiff : closedSphericalCap v t \ openSphericalCap v t =
      {x : sphere (0 : E) 1 | ⟪v, (x : E)⟫ = t} := by
    ext x
    simp only [mem_sdiff, mem_closedSphericalCap, mem_openSphericalCap,
      not_lt, mem_ofPred_eq, real_inner_comm (x : E) v]
    exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩
  refine le_antisymm (measure_mono hsub) ?_
  calc uniformSphereMeasure E (closedSphericalCap v t)
      = uniformSphereMeasure E
          (openSphericalCap v t ∪
            (closedSphericalCap v t \ openSphericalCap v t)) := by
          rw [Set.union_sdiff_cancel hsub]
    _ ≤ uniformSphereMeasure E (openSphericalCap v t) +
          uniformSphereMeasure E (closedSphericalCap v t \ openSphericalCap v t) :=
        measure_union_le _ _
    _ = uniformSphereMeasure E (openSphericalCap v t) := by
        rw [hdiff, uniformSphereMeasure_inner_eq_const hd hv t, add_zero]

end CapMeasureInvariance

/-! ### 2. Spherical Cap Discrepancy -/

private lemma nontrivial_of_sphere_nonempty {E : Type*} [NormedAddCommGroup E]
    {P : Finset (sphere (0 : E) 1)} (hP : P.Nonempty) : Nontrivial E := by
  obtain ⟨x, _⟩ := hP
  exact ⟨⟨(x : E), 0, ne_zero_of_mem_sphere one_ne_zero x⟩⟩

section Discrepancy

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- Local discrepancy of a finite point set `P` on `sphere (0 : E) 1` at the closed spherical cap
in direction `w` and height threshold `t`, guarded to return `0` when `P` is empty. -/
@[expose] def capDiscrepancyAt (P : Finset (sphere (0 : E) 1)) (w : sphere (0 : E) 1)
    (t : ℝ) : ℝ := by
  classical
  exact if P.Nonempty then
    |((P.filter (· ∈ closedSphericalCap (w : E) t)).card : ℝ) / (P.card : ℝ) -
      (TauCeti.Probability.uniformSphereMeasure E (closedSphericalCap (w : E) t)).toReal|
  else 0

/-- Definitional unfolding of `PaperLib.Metric.capDiscrepancyAt`. -/
theorem capDiscrepancyAt_def (P : Finset (sphere (0 : E) 1)) (w : sphere (0 : E) 1) (t : ℝ) :
    capDiscrepancyAt P w t = by
      classical
      exact if P.Nonempty then
        |((P.filter (· ∈ closedSphericalCap (w : E) t)).card : ℝ) / (P.card : ℝ) -
          (TauCeti.Probability.uniformSphereMeasure E (closedSphericalCap (w : E) t)).toReal|
      else 0 :=
  rfl

/-- Unfolding `PaperLib.Metric.capDiscrepancyAt` when `P` is nonempty. -/
theorem capDiscrepancyAt_of_nonempty {P : Finset (sphere (0 : E) 1)} (hP : P.Nonempty)
    (w : sphere (0 : E) 1) (t : ℝ) :
    capDiscrepancyAt P w t = by
      classical
      exact |((P.filter (· ∈ closedSphericalCap (w : E) t)).card : ℝ) / (P.card : ℝ) -
        (TauCeti.Probability.uniformSphereMeasure E
          (closedSphericalCap (w : E) t)).toReal| := by
  classical
  rw [capDiscrepancyAt_def]
  simp only [hP, ↓reduceIte]

/-- Unfolding `PaperLib.Metric.capDiscrepancyAt` for a nonempty finset using an arbitrary
`DecidablePred` instance for membership in the closed spherical cap. -/
theorem capDiscrepancyAt_eq_of_decidable {P : Finset (sphere (0 : E) 1)} (hP : P.Nonempty)
    (w : sphere (0 : E) 1) (t : ℝ) [DecidablePred (· ∈ closedSphericalCap (w : E) t)] :
    capDiscrepancyAt P w t =
      |((P.filter (· ∈ closedSphericalCap (w : E) t)).card : ℝ) / (P.card : ℝ) -
        (TauCeti.Probability.uniformSphereMeasure E (closedSphericalCap (w : E) t)).toReal| := by
  rw [capDiscrepancyAt_of_nonempty hP]
  congr 4
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

/-- For the empty configuration, `PaperLib.Metric.capDiscrepancyAt` is `0`. -/
@[simp]
theorem capDiscrepancyAt_empty (w : sphere (0 : E) 1) (t : ℝ) :
    capDiscrepancyAt (∅ : Finset (sphere (0 : E) 1)) w t = 0 := by
  classical
  simp [capDiscrepancyAt_def]

/-- `PaperLib.Metric.capDiscrepancyAt` is always nonnegative. -/
theorem capDiscrepancyAt_nonneg (P : Finset (sphere (0 : E) 1)) (w : sphere (0 : E) 1) (t : ℝ) :
    0 ≤ capDiscrepancyAt P w t := by
  classical
  rw [capDiscrepancyAt_def]
  split_ifs
  · exact abs_nonneg _
  · exact le_rfl

/-- `PaperLib.Metric.capDiscrepancyAt` is always at most `1`. -/
theorem capDiscrepancyAt_le_one (P : Finset (sphere (0 : E) 1)) (w : sphere (0 : E) 1) (t : ℝ) :
    capDiscrepancyAt P w t ≤ 1 := by
  classical
  rw [capDiscrepancyAt_def]
  split_ifs with hP
  · have : Nontrivial E := nontrivial_of_sphere_nonempty hP
    have hcard_pos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr hP.card_pos
    have hfreq_nonneg :
        0 ≤ ((P.filter (· ∈ closedSphericalCap (w : E) t)).card : ℝ) / (P.card : ℝ) := by
      positivity
    have hfreq_le :
        ((P.filter (· ∈ closedSphericalCap (w : E) t)).card : ℝ) / (P.card : ℝ) ≤ 1 := by
      rw [div_le_one hcard_pos]
      exact_mod_cast Finset.card_filter_le P (· ∈ closedSphericalCap (w : E) t)
    have hmeas_nonneg :
        0 ≤ (TauCeti.Probability.uniformSphereMeasure E
          (closedSphericalCap (w : E) t)).toReal :=
      ENNReal.toReal_nonneg
    have hmeas_le :
        (TauCeti.Probability.uniformSphereMeasure E
          (closedSphericalCap (w : E) t)).toReal ≤ 1 := by
      have hm := measure_mono (μ := TauCeti.Probability.uniformSphereMeasure E)
        (Set.subset_univ (closedSphericalCap (w : E) t))
      rw [measure_univ] at hm
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hm
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact zero_le_one

/-- For `t ≤ -1`, the closed spherical cap covers the entire sphere, so `capDiscrepancyAt`
vanishes. -/
theorem capDiscrepancyAt_eq_zero_of_le_neg_one (P : Finset (sphere (0 : E) 1))
    (w : sphere (0 : E) 1) {t : ℝ} (ht : t ≤ -1) :
    capDiscrepancyAt P w t = 0 := by
  classical
  rcases P.eq_empty_or_nonempty with rfl | hP
  · simp
  · have : Nontrivial E := nontrivial_of_sphere_nonempty hP
    rw [capDiscrepancyAt_of_nonempty hP, closedSphericalCap_eq_univ_of_le_neg_one w ht,
      measure_univ, ENNReal.toReal_one]
    simp [hP.card_pos.ne']

/-- For `1 < t`, the closed spherical cap is empty, so `capDiscrepancyAt` vanishes. -/
theorem capDiscrepancyAt_eq_zero_of_one_lt (P : Finset (sphere (0 : E) 1))
    (w : sphere (0 : E) 1) {t : ℝ} (ht : 1 < t) :
    capDiscrepancyAt P w t = 0 := by
  classical
  rcases P.eq_empty_or_nonempty with rfl | hP
  · simp
  · rw [capDiscrepancyAt_of_nonempty hP, closedSphericalCap_eq_empty_of_one_lt w ht,
      measure_empty, ENNReal.toReal_zero]
    simp

/-- `PaperLib.Metric.capDiscrepancyAt` is invariant under linear isometric equivalences
`e : E ≃ₗᵢ[ℝ] F`. -/
@[simp]
theorem capDiscrepancyAt_map_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F)
    (P : Finset (sphere (0 : E) 1)) (w : sphere (0 : E) 1) (t : ℝ) :
    capDiscrepancyAt (P.map e.unitSphereEquiv.toEmbedding) (e.unitSphereEquiv w) t =
      capDiscrepancyAt P w t := by
  classical
  rcases P.eq_empty_or_nonempty with rfl | hP
  · simp
  · have hPm : (P.map e.unitSphereEquiv.toEmbedding).Nonempty := hP.map
    rw [capDiscrepancyAt_of_nonempty hPm, capDiscrepancyAt_of_nonempty hP, Finset.card_map]
    have hfilter :
        (P.map e.unitSphereEquiv.toEmbedding).filter
            (· ∈ closedSphericalCap ((e.unitSphereEquiv w : sphere (0 : F) 1) : F) t) =
          (P.filter (· ∈ closedSphericalCap (w : E) t)).map
            e.unitSphereEquiv.toEmbedding := by
      rw [Finset.filter_map]
      congr 1
      ext x
      simp only [Function.comp_apply, Equiv.coe_toEmbedding, mem_closedSphericalCap,
        LinearIsometryEquiv.coe_unitSphereEquiv_apply, e.inner_map_map]
    have hmeas :
        TauCeti.Probability.uniformSphereMeasure F
            (closedSphericalCap ((e.unitSphereEquiv w : sphere (0 : F) 1) : F) t) =
          TauCeti.Probability.uniformSphereMeasure E (closedSphericalCap (w : E) t) := by
      rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply]
      exact uniformSphereMeasure_closedSphericalCap_map e (w : E) t
    rw [hfilter, Finset.card_map, hmeas]

/-- The spherical cap discrepancy of a finite point set `P` on `sphere (0 : E) 1`, defined as the
supremum of `capDiscrepancyAt P w t` over all `(w, t) ∈ sphere (0 : E) 1 × [-1, 1]` when `P` is
nonempty, and `0` when `P` is empty. -/
@[expose] def sphericalCapDiscrepancy (P : Finset (sphere (0 : E) 1)) : ℝ :=
  if P.Nonempty then
    ⨆ p : sphere (0 : E) 1 × Set.Icc (-1 : ℝ) 1, capDiscrepancyAt P p.1 p.2
  else 0

/-- Definitional unfolding of `PaperLib.Metric.sphericalCapDiscrepancy`. -/
theorem sphericalCapDiscrepancy_def (P : Finset (sphere (0 : E) 1)) :
    sphericalCapDiscrepancy P =
      if P.Nonempty then
        ⨆ p : sphere (0 : E) 1 × Set.Icc (-1 : ℝ) 1, capDiscrepancyAt P p.1 p.2
      else 0 :=
  rfl

/-- The spherical cap discrepancy of the empty configuration is `0`. -/
@[simp]
theorem sphericalCapDiscrepancy_empty :
    sphericalCapDiscrepancy (∅ : Finset (sphere (0 : E) 1)) = 0 := by
  simp [sphericalCapDiscrepancy_def]

/-- `PaperLib.Metric.sphericalCapDiscrepancy` is always nonnegative. -/
theorem sphericalCapDiscrepancy_nonneg (P : Finset (sphere (0 : E) 1)) :
    0 ≤ sphericalCapDiscrepancy P := by
  rw [sphericalCapDiscrepancy_def]
  split_ifs
  · exact Real.iSup_nonneg fun p ↦ capDiscrepancyAt_nonneg P p.1 p.2
  · exact le_rfl

/-- `PaperLib.Metric.sphericalCapDiscrepancy` is always at most `1`. -/
theorem sphericalCapDiscrepancy_le_one (P : Finset (sphere (0 : E) 1)) :
    sphericalCapDiscrepancy P ≤ 1 := by
  rw [sphericalCapDiscrepancy_def]
  split_ifs
  · exact Real.iSup_le (fun p ↦ capDiscrepancyAt_le_one P p.1 p.2) zero_le_one
  · exact zero_le_one

private lemma bddAbove_range_capDiscrepancyAt (P : Finset (sphere (0 : E) 1)) :
    BddAbove (Set.range fun p : sphere (0 : E) 1 × Set.Icc (-1 : ℝ) 1 ↦
      capDiscrepancyAt P p.1 p.2) :=
  ⟨1, Set.forall_mem_range.mpr fun p ↦ capDiscrepancyAt_le_one P p.1 p.2⟩

/-- For any finite configuration `P`, direction `w`, and threshold `t : ℝ`,
`capDiscrepancyAt P w t ≤ sphericalCapDiscrepancy P`. -/
theorem capDiscrepancyAt_le_sphericalCapDiscrepancy (P : Finset (sphere (0 : E) 1))
    (w : sphere (0 : E) 1) (t : ℝ) :
    capDiscrepancyAt P w t ≤ sphericalCapDiscrepancy P := by
  rcases P.eq_empty_or_nonempty with rfl | hP
  · simp
  · rcases lt_or_ge t (-1) with ht_lo | ht_lo
    · rw [capDiscrepancyAt_eq_zero_of_le_neg_one P w ht_lo.le]
      exact sphericalCapDiscrepancy_nonneg P
    · rcases le_or_gt t 1 with ht_hi | ht_hi
      · rw [sphericalCapDiscrepancy_def]
        simp only [hP, ↓reduceIte]
        exact le_ciSup (bddAbove_range_capDiscrepancyAt P) (w, ⟨t, ⟨ht_lo, ht_hi⟩⟩)
      · rw [capDiscrepancyAt_eq_zero_of_one_lt P w ht_hi]
        exact sphericalCapDiscrepancy_nonneg P

/-- Upper-bound introduction principle for `PaperLib.Metric.sphericalCapDiscrepancy`: if `P` is
nonempty, `0 ≤ B`, and `capDiscrepancyAt P w t ≤ B` for every `w` and `t ∈ [-1, 1]`, then
`sphericalCapDiscrepancy P ≤ B`. -/
theorem sphericalCapDiscrepancy_le_of_forall {P : Finset (sphere (0 : E) 1)} (hP : P.Nonempty)
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ w : sphere (0 : E) 1, ∀ t ∈ Set.Icc (-1 : ℝ) 1, capDiscrepancyAt P w t ≤ B) :
    sphericalCapDiscrepancy P ≤ B := by
  rw [sphericalCapDiscrepancy_def]
  simp only [hP, ↓reduceIte]
  exact Real.iSup_le (fun p ↦ h p.1 p.2.1 p.2.2) hB

/-- Lower-bound witness principle for `PaperLib.Metric.sphericalCapDiscrepancy`: any bound
`B ≤ capDiscrepancyAt P w t` with `t ∈ [-1, 1]` yields `B ≤ sphericalCapDiscrepancy P`. -/
theorem le_sphericalCapDiscrepancy_of_mem {P : Finset (sphere (0 : E) 1)}
    {w : sphere (0 : E) 1} {t B : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1)
    (hB : B ≤ capDiscrepancyAt P w t) :
    B ≤ sphericalCapDiscrepancy P := by
  rcases P.eq_empty_or_nonempty with rfl | hP
  · simpa using hB
  · rw [sphericalCapDiscrepancy_def]
    simp only [hP, ↓reduceIte]
    exact hB.trans (le_ciSup (bddAbove_range_capDiscrepancyAt P) (w, ⟨t, ht⟩))

/-- `PaperLib.Metric.sphericalCapDiscrepancy` is invariant under linear isometric equivalences
`e : E ≃ₗᵢ[ℝ] F` acting via `e.unitSphereEquiv`. -/
@[simp]
theorem sphericalCapDiscrepancy_map_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F)
    (P : Finset (sphere (0 : E) 1)) :
    sphericalCapDiscrepancy (P.map e.unitSphereEquiv.toEmbedding) = sphericalCapDiscrepancy P := by
  rcases P.eq_empty_or_nonempty with rfl | hP
  · simp
  · have hPm : (P.map e.unitSphereEquiv.toEmbedding).Nonempty := hP.map
    refine le_antisymm ?_ ?_
    · refine sphericalCapDiscrepancy_le_of_forall hPm (sphericalCapDiscrepancy_nonneg P)
        fun w' t _ ↦ ?_
      have hw : e.unitSphereEquiv (e.unitSphereEquiv.symm w') = w' :=
        e.unitSphereEquiv.apply_symm_apply w'
      rw [← hw, capDiscrepancyAt_map_linearIsometryEquiv]
      exact capDiscrepancyAt_le_sphericalCapDiscrepancy P (e.unitSphereEquiv.symm w') t
    · refine sphericalCapDiscrepancy_le_of_forall hP (sphericalCapDiscrepancy_nonneg _)
        fun w t _ ↦ ?_
      rw [← capDiscrepancyAt_map_linearIsometryEquiv e P w t]
      exact capDiscrepancyAt_le_sphericalCapDiscrepancy _ (e.unitSphereEquiv w) t

/-- `Finset.image` form of linear-isometry invariance for
`PaperLib.Metric.sphericalCapDiscrepancy`. -/
theorem sphericalCapDiscrepancy_image_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F)
    [DecidableEq (sphere (0 : F) 1)] (P : Finset (sphere (0 : E) 1)) :
    sphericalCapDiscrepancy (P.image e.unitSphereEquiv) = sphericalCapDiscrepancy P := by
  have himg : P.image e.unitSphereEquiv = P.map e.unitSphereEquiv.toEmbedding := by
    ext x
    simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding]
  rw [himg, sphericalCapDiscrepancy_map_linearIsometryEquiv]

end Discrepancy

/-! ### 3. Exact Spherical Cap Measures on `S² ⊆ EuclideanSpace ℝ (Fin 3)` -/

section Fin3CapMeasure

open TauCeti.Probability

/-- Exact `ℝ≥0∞`-valued measure of a closed spherical cap on `S² ⊆ EuclideanSpace ℝ (Fin 3)`:
for every unit vector `w` and `t ∈ [-1, 1]`,
`uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) (closedSphericalCap w t)` equals
`ENNReal.ofReal ((1 - t) / 2)`. -/
theorem uniformSphereMeasure_closedSphericalCap_fin3_eq_ofReal
    (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
        (closedSphericalCap (w : EuclideanSpace ℝ (Fin 3)) t) =
      ENNReal.ofReal ((1 - t) / 2) := by
  have hmeas : Measurable (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      ⟪(w : EuclideanSpace ℝ (Fin 3)), (u : EuclideanSpace ℝ (Fin 3))⟫) := by fun_prop
  have hset : closedSphericalCap (w : EuclideanSpace ℝ (Fin 3)) t =
      (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ⟪(w : EuclideanSpace ℝ (Fin 3)), (u : EuclideanSpace ℝ (Fin 3))⟫) ⁻¹' Ici t := by
    ext u
    simp only [mem_closedSphericalCap, mem_preimage, mem_Ici, real_inner_comm]
  have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  have hpre : (fun y : ℝ ↦ (1 : ℝ) * (-1 + 2 * y)) ⁻¹' Ici t = Ici ((t + 1) / 2) := by
    ext y
    simp only [mem_preimage, mem_Ici]
    constructor <;> intro hy <;> linarith
  rw [hset, ← Measure.map_apply hmeas measurableSet_Ici,
    map_inner_uniformSphereMeasure hd (w : EuclideanSpace ℝ (Fin 3)),
    finrank_euclideanSpace_fin, norm_eq_of_mem_sphere w,
    show (((3 : ℕ) : ℝ) - 1) / 2 = 1 by norm_num, betaMeasure_one_one,
    Measure.map_apply (by fun_prop) measurableSet_Ici, hpre,
    uniformMeasure_Ici zero_lt_one (by linarith [ht.1])]
  congr 1
  ring

/-- Exact real-valued measure of a closed spherical cap on `S² ⊆ EuclideanSpace ℝ (Fin 3)`:
for every unit vector `w` and `t ∈ [-1, 1]`,
`(uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) (closedSphericalCap w t)).toReal` equals
`(1 - t) / 2`. -/
theorem uniformSphereMeasure_closedSphericalCap_fin3
    (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
        (closedSphericalCap (w : EuclideanSpace ℝ (Fin 3)) t)).toReal =
      (1 - t) / 2 := by
  rw [uniformSphereMeasure_closedSphericalCap_fin3_eq_ofReal w ht,
    ENNReal.toReal_ofReal (by linarith [ht.2])]

/-- Exact `ℝ≥0∞`-valued measure of an open spherical cap on `S² ⊆ EuclideanSpace ℝ (Fin 3)`:
for every unit vector `w` and `t ∈ [-1, 1]`,
`uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) (openSphericalCap w t)` equals
`ENNReal.ofReal ((1 - t) / 2)`. -/
theorem uniformSphereMeasure_openSphericalCap_fin3_eq_ofReal
    (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
        (openSphericalCap (w : EuclideanSpace ℝ (Fin 3)) t) =
      ENNReal.ofReal ((1 - t) / 2) := by
  have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  rw [uniformSphereMeasure_openSphericalCap_eq_closedSphericalCap_of_ne_zero hd
      (ne_zero_of_mem_sphere one_ne_zero w) t,
    uniformSphereMeasure_closedSphericalCap_fin3_eq_ofReal w ht]

/-- Exact real-valued measure of an open spherical cap on `S² ⊆ EuclideanSpace ℝ (Fin 3)`:
for every unit vector `w` and `t ∈ [-1, 1]`,
`(uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) (openSphericalCap w t)).toReal = (1 - t) / 2`. -/
theorem uniformSphereMeasure_openSphericalCap_fin3
    (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
        (openSphericalCap (w : EuclideanSpace ℝ (Fin 3)) t)).toReal =
      (1 - t) / 2 := by
  rw [uniformSphereMeasure_openSphericalCap_fin3_eq_ofReal w ht,
    ENNReal.toReal_ofReal (by linarith [ht.2])]

end Fin3CapMeasure

/-! ### 4. Concrete Witnesses and Dimension Sharpness -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- In dimension `d ≥ 2`, every singleton configuration `{p}` on `sphere (0 : E) 1` has
spherical cap discrepancy `1`. -/
theorem sphericalCapDiscrepancy_singleton (hd : 2 ≤ Module.finrank ℝ E) (p : sphere (0 : E) 1) :
    sphericalCapDiscrepancy ({p} : Finset (sphere (0 : E) 1)) = 1 := by
  classical
  refine le_antisymm (sphericalCapDiscrepancy_le_one _) ?_
  refine le_sphericalCapDiscrepancy_of_mem (w := p) (t := 1) ⟨by norm_num, le_rfl⟩ ?_
  have hne : ({p} : Finset (sphere (0 : E) 1)).Nonempty := Finset.singleton_nonempty p
  rw [capDiscrepancyAt_of_nonempty hne, closedSphericalCap_one,
    TauCeti.Probability.uniformSphereMeasure_singleton hd p, ENNReal.toReal_zero]
  simp [Finset.filter_singleton]

/-- On `S² ⊆ EuclideanSpace ℝ (Fin 3)`, every singleton `{p}` has spherical cap discrepancy `1`. -/
theorem sphericalCapDiscrepancy_singleton_fin3
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphericalCapDiscrepancy ({p} : Finset (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) = 1 :=
  sphericalCapDiscrepancy_singleton (by rw [finrank_euclideanSpace_fin]; norm_num) p

private lemma ne_neg_of_mem_sphere {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (p : sphere (0 : V) 1) : p ≠ -p := by
  intro h
  have hp0 : (p : V) = 0 :=
    (smul_eq_zero.mp <| two_smul ℝ (p : V) ▸
      eq_neg_iff_add_eq_zero.mp (congrArg Subtype.val h)).resolve_left two_ne_zero
  have hnorm := norm_eq_of_mem_sphere p
  rw [hp0, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- On `S² ⊆ EuclideanSpace ℝ (Fin 3)`, every antipodal pair `{p, -p}` has spherical cap
discrepancy `1 / 2`. -/
theorem sphericalCapDiscrepancy_pair_neg_fin3
    [DecidableEq (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)]
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphericalCapDiscrepancy ({p, -p} : Finset (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) =
      1 / 2 := by
  classical
  let P : Finset (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := {p, -p}
  have hp_ne : p ≠ -p := ne_neg_of_mem_sphere p
  have hP_ne : P.Nonempty := ⟨p, Finset.mem_insert_self _ _⟩
  have hP_card : P.card = 2 := Finset.card_pair hp_ne
  refine le_antisymm ?_ ?_
  · -- Step 1: Upper bound `D({p, -p}; w, t) ≤ 1 / 2` across the 4 cap-membership cases.
    refine sphericalCapDiscrepancy_le_of_forall hP_ne (by norm_num) fun w t ht ↦ ?_
    rw [capDiscrepancyAt_of_nonempty hP_ne, hP_card,
      uniformSphereMeasure_closedSphericalCap_fin3 w ht]
    by_cases hp_mem : p ∈ closedSphericalCap (w : EuclideanSpace ℝ (Fin 3)) t <;>
      by_cases hnp_mem : -p ∈ closedSphericalCap (w : EuclideanSpace ℝ (Fin 3)) t
    · have hfilter : P.filter (· ∈ closedSphericalCap (w : EuclideanSpace ℝ (Fin 3)) t) = P := by
        simp only [P, Finset.filter_insert, Finset.filter_singleton, hp_mem, hnp_mem, ↓reduceIte]
      have hp_le : t ≤ ⟪(p : EuclideanSpace ℝ (Fin 3)), (w : EuclideanSpace ℝ (Fin 3))⟫ :=
        mem_closedSphericalCap.mp hp_mem
      have hnp_le : t ≤ -⟪(p : EuclideanSpace ℝ (Fin 3)), (w : EuclideanSpace ℝ (Fin 3))⟫ := by
        simpa [mem_closedSphericalCap, coe_neg_sphere, inner_neg_left] using hnp_mem
      rw [hfilter, hP_card]
      exact abs_le.mpr ⟨by linarith [ht.1], by linarith⟩
    · have hfilter : P.filter (· ∈ closedSphericalCap (w : EuclideanSpace ℝ (Fin 3)) t) = {p} := by
        simp only [P, Finset.filter_insert, Finset.filter_singleton, hp_mem, hnp_mem, ↓reduceIte]
        rfl
      rw [hfilter, Finset.card_singleton]
      exact abs_le.mpr ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
    · simp only [P, Finset.filter_insert, Finset.filter_singleton, hp_mem, hnp_mem, ↓reduceIte,
        Finset.card_singleton]
      exact abs_le.mpr ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
    · simp only [P, Finset.filter_insert, Finset.filter_singleton, hp_mem, hnp_mem, ↓reduceIte,
        Finset.card_empty, Nat.cast_zero, zero_div, zero_sub]
      have hp_lt : ⟪(p : EuclideanSpace ℝ (Fin 3)), (w : EuclideanSpace ℝ (Fin 3))⟫ < t :=
        lt_of_not_ge (by simpa [mem_closedSphericalCap] using hp_mem)
      have hnp_lt : -⟪(p : EuclideanSpace ℝ (Fin 3)), (w : EuclideanSpace ℝ (Fin 3))⟫ < t :=
        lt_of_not_ge (by simpa [mem_closedSphericalCap, coe_neg_sphere, inner_neg_left] using
          hnp_mem)
      exact abs_le.mpr ⟨by linarith, by linarith [ht.2]⟩
  · -- Step 2: Matching lower bound at `(w, t) = (p, 1)`.
    refine le_sphericalCapDiscrepancy_of_mem (w := p) (t := 1) ⟨by norm_num, le_rfl⟩ ?_
    rw [capDiscrepancyAt_of_nonempty hP_ne, hP_card,
      uniformSphereMeasure_closedSphericalCap_fin3 p ⟨by norm_num, le_rfl⟩,
      closedSphericalCap_one]
    simp [P, Finset.filter_insert, Finset.filter_singleton, hp_ne.symm]

/-- Sharpness witness for `d ≥ 2` in `PaperLib.Metric.sphericalCapDiscrepancy_singleton`: on
`S⁰ ⊆ EuclideanSpace ℝ (Fin 1)`, every singleton `{p}` has spherical cap discrepancy `1 / 2`
rather than `1`. -/
theorem sphericalCapDiscrepancy_singleton_fin1
    (p : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    sphericalCapDiscrepancy ({p} : Finset (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)) = 1 / 2 := by
  classical
  let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1))
  -- Step 1: Identify `S⁰ = {p, -p}` and compute `σ {p} = σ {-p} = 1 / 2`.
  have sq_zero_eq_one (u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
      ((u : EuclideanSpace ℝ (Fin 1)) 0) ^ 2 = 1 := by
    have h := norm_eq_of_mem_sphere u
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
      Real.sqrt_sq (abs_nonneg _), abs_eq zero_le_one] at h
    rcases h with h1 | h1 <;> simp [h1]
  have hcoord : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, x = p ∨ x = -p := by
    intro x
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp
        ((sq_zero_eq_one x).trans (sq_zero_eq_one p).symm) with h | h
    · left; ext i; rw [Fin.eq_zero i, h]
    · right; ext i; rw [Fin.eq_zero i, coe_neg_sphere]; simpa using h
  have hp_ne : p ≠ -p := ne_neg_of_mem_sphere p
  have hneg_meas : σ {-p} = σ {p} := by
    let f : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
      LinearIsometryEquiv.neg ℝ
    have hfn : (Subtype.map f fun x hx ↦ by simpa using hx :
        sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) =
        fun x ↦ -x :=
      funext fun _ ↦ Subtype.ext rfl
    have hmap : σ.map (fun x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦ -x) = σ := by
      simpa [σ, hfn] using f.map_uniformSphereMeasure
    have hpre : (fun x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦ -x) ⁻¹' {p} = {-p} := by
      ext x; simp
    rw [← hpre, ← Measure.map_apply continuous_neg.measurable (measurableSet_singleton p), hmap]
  have huniv : ({p} : Set (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)) ∪ {-p} = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true]; exact hcoord x
  have hσ_sum : σ {p} + σ {p} = 1 := by
    have hσ_univ : σ Set.univ = 1 := measure_univ
    rw [← huniv, measure_union (Set.disjoint_singleton.mpr hp_ne) (measurableSet_singleton (-p)),
      hneg_meas] at hσ_univ
    exact hσ_univ
  have hσ_p : σ {p} = 1 / 2 := by
    have h2 : (2 : ENNReal) * σ {p} = 1 := by rw [two_mul, hσ_sum]
    rw [ENNReal.eq_div_iff (by norm_num) ENNReal.ofNat_ne_top]
    exact h2
  have hσ_np : σ {-p} = 1 / 2 := hneg_meas.trans hσ_p
  have hP_ne : ({p} : Finset (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)).Nonempty :=
    Finset.singleton_nonempty p
  have hinner_one : ⟪(p : EuclideanSpace ℝ (Fin 1)), (p : EuclideanSpace ℝ (Fin 1))⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p, one_pow]
  -- Step 2: Upper and lower bounds over `(w, t) ∈ S⁰ × [-1, 1]`.
  refine le_antisymm ?_ ?_
  · refine sphericalCapDiscrepancy_le_of_forall hP_ne (by norm_num) fun w t ht ↦ ?_
    rw [capDiscrepancyAt_of_nonempty hP_ne]
    by_cases ht1 : t ≤ -1
    · have hle : t = -1 := le_antisymm ht1 ht.1
      subst hle
      rw [closedSphericalCap_eq_univ_of_le_neg_one w le_rfl, measure_univ, ENNReal.toReal_one]
      simp
    · have hgt : -1 < t := lt_of_not_ge ht1
      have hcap_w : ∀ a : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
          (a = p ∨ a = -p) →
          closedSphericalCap (a : EuclideanSpace ℝ (Fin 1)) t = {a} := by
        rintro a (rfl | rfl)
        · ext x
          rcases hcoord x with rfl | rfl
          · simp [mem_closedSphericalCap, ht.2]
          · simp only [mem_closedSphericalCap, coe_neg_sphere, inner_neg_left, hinner_one,
              Set.mem_singleton_iff]
            exact ⟨fun hle ↦ by linarith [hgt], fun h ↦ False.elim (hp_ne h.symm)⟩
        · ext x
          rcases hcoord x with rfl | rfl
          · simp only [mem_closedSphericalCap, coe_neg_sphere, inner_neg_right, hinner_one,
              Set.mem_singleton_iff]
            exact ⟨fun hle ↦ by linarith [hgt], fun h ↦ False.elim (hp_ne h)⟩
          · simp [mem_closedSphericalCap, coe_neg_sphere, ht.2]
      rcases hcoord w with rfl | rfl
      · rw [hcap_w w (Or.inl rfl), hσ_p]
        simp [Finset.filter_singleton]
        norm_num
      · rw [hcap_w (-p) (Or.inr rfl), hσ_np]
        simp [Finset.filter_singleton, hp_ne]
  · refine le_sphericalCapDiscrepancy_of_mem (w := p) (t := 1) ⟨by norm_num, le_rfl⟩ ?_
    rw [capDiscrepancyAt_of_nonempty hP_ne, closedSphericalCap_one, hσ_p]
    simp [Finset.filter_singleton]
    norm_num

end Witnesses

end PaperLib.Metric
