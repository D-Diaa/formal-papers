module

public import PaperLib.Geometry.CirclePacking.Basic
public import PaperLib.Geometry.CirclePacking.Mobius
public import PaperLib.Geometry.Packing.HyperbolicPackingAngles
public import PaperLib.Geometry.Packing.PerronPackingRadii
public import PaperLib.Geometry.Packing.HyperbolicDiskGeometry

import Mathlib.Topology.Order.IntermediateValue
import PaperLib.Combinatorics.StructuralDecomposition.NearTriangulation

/-!
# Developing Circle Packings and Möbius Invariance of Planar Map Orientation

This module establishes:

1. **Möbius invariance of counterclockwise planar map orientation**:
   `respectsPlanarMapOrientation_diskMobius`, via the exact characterization of strict cyclic
   order on a Euclidean circle by `IsPosOrientedTriple` and homotopy invariance under `diskMobius`.
2. **Developing circle packings**: `IsDevelopingPacking M d_out s c r`, its `diskMobius`
   invariance, its uniqueness up to a unique `diskMobius` automorphism
   (`isDevelopingPacking_unique_mobius`), and the `3`-vertex base case
   (`exists_isDevelopingPacking_card_three`).

## Main declarations

* `PaperLib.CirclePacking.respectsPlanarMapOrientation_diskMobius`: `diskMobius` preserves
  `PlanarPacking.RespectsPlanarMapOrientation`.
* `PaperLib.CirclePacking.IsDevelopingPacking`: developing map of hyperbolic circle packing disks.
* `PaperLib.CirclePacking.isDevelopingPacking_unique_mobius`: uniqueness of developing packings up
  to a unique `diskMobius` automorphism.
* `PaperLib.CirclePacking.exists_isDevelopingPacking_card_three`: `3`-vertex base case for
  developing circle packings.
-/

public section

open SimpleGraph Equiv Equiv.Perm PlanarPacking

namespace PaperLib.CirclePacking

/-! ### 1. Circle Orientation and Möbius Invariance of `RespectsPlanarMapOrientation` -/

section CircleOrientation

private lemma unitDir_eq_exp_mul_I (z : ℂ) (hz : z ≠ 0) :
    unitDir z = Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  have hne : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  rw [unitDir_def, ite_eq_right hz]
  apply mul_left_cancel₀ hne
  rw [mul_div_cancel₀ _ hne, h]

/-- Expresses `unitDir z₂ / unitDir z₁` as `exp (i * ccwAngle z₁ z₂)`. -/
lemma unitDir_div_eq_exp_ccwAngle {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    unitDir z₂ / unitDir z₁ = Complex.exp ((ccwAngle z₁ z₂ : ℂ) * Complex.I) := by
  have hdiv : unitDir z₂ / unitDir z₁ = unitDir (z₂ / z₁) := by
    rw [unitDir_def, ite_eq_right hz₂, unitDir_def, ite_eq_right hz₁, unitDir_def,
      ite_eq_right (div_ne_zero hz₂ hz₁), norm_div]
    push_cast
    have h1 : (‖z₁‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz₁
    have h2 : (‖z₂‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz₂
    field_simp [h1, h2]
  rw [hdiv, unitDir_eq_exp_mul_I _ (div_ne_zero hz₂ hz₁), ccwAngle_def]
  split_ifs with h
  · rfl
  · push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Exact formula for `Im (conj (z₁ - z₀) * (z₂ - z₀))` for three points on a circle of center `a`
and radius `r > 0`. -/
private lemma im_conj_sub_of_sphere {a z₀ z₁ z₂ : ℂ} {r : ℝ} (hr : 0 < r)
    (h0 : z₀ ∈ Metric.sphere a r) (h1 : z₁ ∈ Metric.sphere a r) (h2 : z₂ ∈ Metric.sphere a r) :
    (starRingEnd ℂ (z₁ - z₀) * (z₂ - z₀)).im =
      4 * r ^ 2 * Real.sin (ccwAngle (z₀ - a) (z₁ - a) / 2) *
        Real.sin (ccwAngle (z₀ - a) (z₂ - a) / 2) *
        Real.sin ((ccwAngle (z₀ - a) (z₂ - a) - ccwAngle (z₀ - a) (z₁ - a)) / 2) := by
  have hn0 : ‖z₀ - a‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using h0
  have hn1 : ‖z₁ - a‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using h1
  have hn2 : ‖z₂ - a‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using h2
  have hne0 : z₀ - a ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hne1 : z₁ - a ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hne2 : z₂ - a ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  set u := unitDir (z₀ - a)
  set φ₁ := ccwAngle (z₀ - a) (z₁ - a)
  set φ₂ := ccwAngle (z₀ - a) (z₂ - a)
  have hu_norm : ‖u‖ = 1 := norm_unitDir _
  have hu_ne : u ≠ 0 := unitDir_ne_zero _
  have hz0 : z₀ - a = (r : ℂ) * u := by rw [← hn0, norm_mul_unitDir]
  have hz1 : z₁ - a = (r : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I) * u := by
    have h := unitDir_div_eq_exp_ccwAngle hne0 hne1
    have h1u : unitDir (z₁ - a) = Complex.exp ((φ₁ : ℂ) * Complex.I) * u := by
      rw [← h, div_mul_cancel₀ _ hu_ne]
    calc z₁ - a = (r : ℂ) * unitDir (z₁ - a) := by rw [← hn1, norm_mul_unitDir]
      _ = (r : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I) * u := by rw [h1u]; ring
  have hz2 : z₂ - a = (r : ℂ) * Complex.exp ((φ₂ : ℂ) * Complex.I) * u := by
    have h := unitDir_div_eq_exp_ccwAngle hne0 hne2
    have h2u : unitDir (z₂ - a) = Complex.exp ((φ₂ : ℂ) * Complex.I) * u := by
      rw [← h, div_mul_cancel₀ _ hu_ne]
    calc z₂ - a = (r : ℂ) * unitDir (z₂ - a) := by rw [← hn2, norm_mul_unitDir]
      _ = (r : ℂ) * Complex.exp ((φ₂ : ℂ) * Complex.I) * u := by rw [h2u]; ring
  have hsub1 : z₁ - z₀ = (r : ℂ) * u * (Complex.exp ((φ₁ : ℂ) * Complex.I) - 1) := by
    have : z₁ - z₀ = (z₁ - a) - (z₀ - a) := by ring
    rw [this, hz1, hz0]; ring
  have hsub2 : z₂ - z₀ = (r : ℂ) * u * (Complex.exp ((φ₂ : ℂ) * Complex.I) - 1) := by
    have : z₂ - z₀ = (z₂ - a) - (z₀ - a) := by ring
    rw [this, hz2, hz0]; ring
  have hu_conj : starRingEnd ℂ u * u = 1 := by
    rw [mul_comm, Complex.mul_conj', hu_norm]; norm_num
  have hprod : starRingEnd ℂ (z₁ - z₀) * (z₂ - z₀) =
      ((r ^ 2 : ℝ) : ℂ) *
        (Complex.exp (-(φ₁ : ℂ) * Complex.I) - 1) * (Complex.exp ((φ₂ : ℂ) * Complex.I) - 1) := by
    rw [hsub1, hsub2]
    have hce : starRingEnd ℂ (Complex.exp ((φ₁ : ℂ) * Complex.I)) =
        Complex.exp (-(φ₁ : ℂ) * Complex.I) := by
      rw [← Complex.exp_conj]; simp
    simp only [map_mul, map_sub, map_one, Complex.conj_ofReal, hce]
    calc ((r : ℂ) * starRingEnd ℂ u * (Complex.exp (-(φ₁ : ℂ) * Complex.I) - 1)) *
            ((r : ℂ) * u * (Complex.exp ((φ₂ : ℂ) * Complex.I) - 1))
        = (r : ℂ) ^ 2 * (starRingEnd ℂ u * u) *
            (Complex.exp (-(φ₁ : ℂ) * Complex.I) - 1) *
            (Complex.exp ((φ₂ : ℂ) * Complex.I) - 1) := by ring
      _ = ((r ^ 2 : ℝ) : ℂ) *
            (Complex.exp (-(φ₁ : ℂ) * Complex.I) - 1) *
            (Complex.exp ((φ₂ : ℂ) * Complex.I) - 1) := by
          rw [hu_conj, mul_one]; push_cast; ring
  have hexp_im :
      ((Complex.exp (-(φ₁ : ℂ) * Complex.I) - 1) * (Complex.exp ((φ₂ : ℂ) * Complex.I) - 1)).im =
      Real.sin (φ₂ - φ₁) + Real.sin φ₁ - Real.sin φ₂ := by
    have hmul : (Complex.exp (-(φ₁ : ℂ) * Complex.I) - 1) *
        (Complex.exp ((φ₂ : ℂ) * Complex.I) - 1) =
        Complex.exp (((φ₂ - φ₁ : ℝ) : ℂ) * Complex.I) -
        Complex.exp (-(φ₁ : ℂ) * Complex.I) - Complex.exp ((φ₂ : ℂ) * Complex.I) + 1 := by
      have h1 : Complex.exp (-(φ₁ : ℂ) * Complex.I) * Complex.exp ((φ₂ : ℂ) * Complex.I) =
          Complex.exp (((φ₂ - φ₁ : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination h1
    rw [hmul]
    simp only [Complex.add_im, Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im,
      show -(φ₁ : ℂ) * Complex.I = ((-φ₁ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Real.sin_neg]
    ring
  have htrig : Real.sin (φ₂ - φ₁) + Real.sin φ₁ - Real.sin φ₂ =
      4 * Real.sin (φ₁ / 2) * Real.sin (φ₂ / 2) * Real.sin ((φ₂ - φ₁) / 2) := by
    have h1 : Real.sin φ₁ = 2 * Real.sin (φ₁ / 2) * Real.cos (φ₁ / 2) := by
      simpa [two_mul] using Real.sin_two_mul (φ₁ / 2)
    have h2 : Real.sin φ₂ = 2 * Real.sin (φ₂ / 2) * Real.cos (φ₂ / 2) := by
      simpa [two_mul] using Real.sin_two_mul (φ₂ / 2)
    have h3 : Real.sin (φ₂ - φ₁) = 2 * Real.sin ((φ₂ - φ₁) / 2) * Real.cos ((φ₂ - φ₁) / 2) := by
      simpa [two_mul] using Real.sin_two_mul ((φ₂ - φ₁) / 2)
    have hsub_s : Real.sin ((φ₂ - φ₁) / 2) =
        Real.sin (φ₂ / 2) * Real.cos (φ₁ / 2) - Real.cos (φ₂ / 2) * Real.sin (φ₁ / 2) := by
      rw [show (φ₂ - φ₁) / 2 = φ₂ / 2 - φ₁ / 2 by ring, Real.sin_sub]
    have hsub_c : Real.cos ((φ₂ - φ₁) / 2) =
        Real.cos (φ₂ / 2) * Real.cos (φ₁ / 2) + Real.sin (φ₂ / 2) * Real.sin (φ₁ / 2) := by
      rw [show (φ₂ - φ₁) / 2 = φ₂ / 2 - φ₁ / 2 by ring, Real.cos_sub]
    have hc1 : Real.cos (φ₁ / 2) ^ 2 + Real.sin (φ₁ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    have hc2 : Real.cos (φ₂ / 2) ^ 2 + Real.sin (φ₂ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    rw [h1, h2, h3, hsub_s, hsub_c]
    linear_combination
      2 * Real.sin (φ₂ / 2) * Real.cos (φ₂ / 2) * hc1 -
      2 * Real.sin (φ₁ / 2) * Real.cos (φ₁ / 2) * hc2
  rw [hprod, mul_assoc, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    hexp_im, htrig]
  ring

/-- Three points `z₀, z₁, z₂` on a circle `Metric.sphere a r` (`r > 0`) with `z₀ ≠ z₁` and
`z₀ ≠ z₂` are positively oriented iff `ccwAngle (z₀ - a) (z₁ - a) < ccwAngle (z₀ - a) (z₂ - a)`. -/
lemma isPosOrientedTriple_iff_ccwAngle_of_sphere {a z₀ z₁ z₂ : ℂ} {r : ℝ} (hr : 0 < r)
    (h0 : z₀ ∈ Metric.sphere a r) (h1 : z₁ ∈ Metric.sphere a r) (h2 : z₂ ∈ Metric.sphere a r)
    (h01 : z₀ ≠ z₁) (h02 : z₀ ≠ z₂) :
    IsPosOrientedTriple z₀ z₁ z₂ ↔
      ccwAngle (z₀ - a) (z₁ - a) < ccwAngle (z₀ - a) (z₂ - a) := by
  have hn0 : ‖z₀ - a‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using h0
  have hn1 : ‖z₁ - a‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using h1
  have hn2 : ‖z₂ - a‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using h2
  have hne0 : z₀ - a ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hne1 : z₁ - a ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hne2 : z₂ - a ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hpos_of_ne : ∀ z : ℂ, z ∈ Metric.sphere a r → z₀ ≠ z → 0 < ccwAngle (z₀ - a) (z - a) := by
    intro z hz hne
    have hnn := ccwAngle_nonneg (z₀ - a) (z - a)
    refine lt_of_le_of_ne hnn fun heq ↦ hne ?_
    have hzn : ‖z - a‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have hzne : z - a ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hdiv := unitDir_div_eq_exp_ccwAngle hne0 hzne
    rw [← heq] at hdiv
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hdiv
    have hu : unitDir (z - a) = unitDir (z₀ - a) := (div_eq_one_iff_eq (unitDir_ne_zero _)).mp hdiv
    have hsub : z - a = z₀ - a := by
      calc z - a = (r : ℂ) * unitDir (z - a) := by rw [← hzn, norm_mul_unitDir]
        _ = (r : ℂ) * unitDir (z₀ - a) := by rw [hu]
        _ = z₀ - a := by rw [← hn0, norm_mul_unitDir]
    exact (sub_left_inj.mp hsub).symm
  have hφ1_pos : 0 < ccwAngle (z₀ - a) (z₁ - a) := hpos_of_ne z₁ h1 h01
  have hφ2_pos : 0 < ccwAngle (z₀ - a) (z₂ - a) := hpos_of_ne z₂ h2 h02
  have hφ1_lt : ccwAngle (z₀ - a) (z₁ - a) < 2 * Real.pi := ccwAngle_lt_two_pi _ _
  have hφ2_lt : ccwAngle (z₀ - a) (z₂ - a) < 2 * Real.pi := ccwAngle_lt_two_pi _ _
  have hs1 : 0 < Real.sin (ccwAngle (z₀ - a) (z₁ - a) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs2 : 0 < Real.sin (ccwAngle (z₀ - a) (z₂ - a) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcoef : 0 < 4 * r ^ 2 * Real.sin (ccwAngle (z₀ - a) (z₁ - a) / 2) *
      Real.sin (ccwAngle (z₀ - a) (z₂ - a) / 2) := by positivity
  rw [isPosOrientedTriple_def, im_conj_sub_of_sphere hr h0 h1 h2]
  constructor
  · intro hpos
    have hs12 : 0 < Real.sin ((ccwAngle (z₀ - a) (z₂ - a) - ccwAngle (z₀ - a) (z₁ - a)) / 2) :=
      pos_of_mul_pos_right hpos hcoef.le
    by_contra hle
    push Not at hle
    have hnonpos :
        Real.sin ((ccwAngle (z₀ - a) (z₂ - a) - ccwAngle (z₀ - a) (z₁ - a)) / 2) ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
    linarith
  · intro hlt
    have hs12 : 0 < Real.sin ((ccwAngle (z₀ - a) (z₂ - a) - ccwAngle (z₀ - a) (z₁ - a)) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    exact mul_pos hcoef hs12

private lemma im_conj_sub_ne_zero_of_sphere {a z₀ z₁ z₂ : ℂ} {r : ℝ} (hr : 0 < r)
    (h0 : z₀ ∈ Metric.sphere a r) (h1 : z₁ ∈ Metric.sphere a r) (h2 : z₂ ∈ Metric.sphere a r)
    (h01 : z₀ ≠ z₁) (h02 : z₀ ≠ z₂) (h12 : z₁ ≠ z₂) :
    (starRingEnd ℂ (z₁ - z₀) * (z₂ - z₀)).im ≠ 0 := by
  have hn1 : ‖z₁ - a‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using h1
  have hn2 : ‖z₂ - a‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using h2
  have hne0 : z₀ - a ≠ 0 := norm_ne_zero_iff.mp (by
    have : ‖z₀ - a‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using h0
    linarith)
  have hne1 : z₁ - a ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hne2 : z₂ - a ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  rcases lt_trichotomy (ccwAngle (z₀ - a) (z₁ - a)) (ccwAngle (z₀ - a) (z₂ - a)) with
      hlt | heq | hgt
  · have hpos := (isPosOrientedTriple_iff_ccwAngle_of_sphere hr h0 h1 h2 h01 h02).mpr hlt
    rw [isPosOrientedTriple_def] at hpos
    exact hpos.ne'
  · exfalso; apply h12
    have h1d := unitDir_div_eq_exp_ccwAngle hne0 hne1
    have h2d := unitDir_div_eq_exp_ccwAngle hne0 hne2
    rw [heq, ← h2d] at h1d
    have hu : unitDir (z₁ - a) = unitDir (z₂ - a) :=
      (div_left_inj₀ (unitDir_ne_zero _)).mp h1d
    have hsub : z₁ - a = z₂ - a := by
      calc z₁ - a = (r : ℂ) * unitDir (z₁ - a) := by rw [← hn1, norm_mul_unitDir]
        _ = (r : ℂ) * unitDir (z₂ - a) := by rw [hu]
        _ = z₂ - a := by rw [← hn2, norm_mul_unitDir]
    exact sub_left_inj.mp hsub
  · have hpos := (isPosOrientedTriple_iff_ccwAngle_of_sphere hr h0 h2 h1 h02 h01).mpr hgt
    have hneg : (starRingEnd ℂ (z₁ - z₀) * (z₂ - z₀)).im =
        -(starRingEnd ℂ (z₂ - z₀) * (z₁ - z₀)).im := by
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    rw [isPosOrientedTriple_def] at hpos
    linarith

/-- `diskMobius θ w` preserves `IsPosOrientedTriple` for any three distinct points on a circle
`Metric.sphere a r ⊆ closedUnitDisk`. -/
lemma diskMobius_preserves_isPosOrientedTriple_sphere (θ : ℝ) {w a z₀ z₁ z₂ : ℂ} {r : ℝ}
    (hw : ‖w‖ < 1) (hr : 0 < r) (ha : ‖a‖ + r ≤ 1)
    (h0 : z₀ ∈ Metric.sphere a r) (h1 : z₁ ∈ Metric.sphere a r) (h2 : z₂ ∈ Metric.sphere a r)
    (h01 : z₀ ≠ z₁) (h02 : z₀ ≠ z₂) (h12 : z₁ ≠ z₂) :
    IsPosOrientedTriple (diskMobius θ w z₀) (diskMobius θ w z₁) (diskMobius θ w z₂) ↔
      IsPosOrientedTriple z₀ z₁ z₂ := by
  have hle1 : ∀ z, z ∈ Metric.sphere a r → ‖z‖ ≤ 1 := fun z hz ↦ by
    rw [Metric.mem_sphere, dist_eq_norm] at hz
    have : ‖z‖ ≤ ‖z - a‖ + ‖a‖ := by simpa using norm_add_le (z - a) a
    linarith
  let g : ℝ → ℂ → ℂ := fun t z ↦ diskMobius (t * θ) ((t : ℂ) * w) z
  let f : ℝ → ℝ := fun t ↦ (starRingEnd ℂ (g t z₁ - g t z₀) * (g t z₂ - g t z₀)).im
  have hnorm_tw : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(t : ℂ) * w‖ < 1 := fun t ht ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    have : t * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg w)
    linarith
  have hg_cont : ∀ z, ‖z‖ ≤ 1 → ContinuousOn (fun t : ℝ ↦ g t z) (Set.Icc (0 : ℝ) 1) := by
    intro z hz
    have hden_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        1 + starRingEnd ℂ ((t : ℂ) * w) * z ≠ 0 :=
      fun t ht ↦ one_add_conj_mul_ne_zero (hnorm_tw t ht) hz
    have h1 : ContinuousOn (fun t : ℝ ↦
        Complex.exp (((t * θ : ℝ) : ℂ) * Complex.I) *
          ((z + (t : ℂ) * w) / (1 + starRingEnd ℂ ((t : ℂ) * w) * z))) (Set.Icc (0 : ℝ) 1) := by
      refine ContinuousOn.mul (by fun_prop) (ContinuousOn.div (by fun_prop) ?_ hden_ne)
      exact continuousOn_const.add
        ((Complex.continuous_conj.continuousOn.comp (by fun_prop) (Set.mapsTo_univ _ _)).mul
          continuousOn_const)
    simpa only [g, diskMobius_def, rotateComplex_def] using h1
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
    have hc0 := hg_cont z₀ (hle1 z₀ h0)
    have hc1 := hg_cont z₁ (hle1 z₁ h1)
    have hc2 := hg_cont z₂ (hle1 z₂ h2)
    refine Complex.continuous_im.continuousOn.comp ?_ (Set.mapsTo_univ _ _)
    exact (Complex.continuous_conj.continuousOn.comp (hc1.sub hc0) (Set.mapsTo_univ _ _)).mul
      (hc2.sub hc0)
  have hf_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0 := by
    intro t ht
    have htw := hnorm_tw t ht
    have hsp : ∀ z, z ∈ Metric.sphere a r →
        g t z ∈ Metric.sphere (diskMobiusCenter (t * θ) ((t : ℂ) * w) a r)
          (diskMobiusRadius ((t : ℂ) * w) a r) :=
      fun z hz ↦ (diskMobius_mem_sphere_iff (t * θ) htw (hle1 z hz) hr.le ha).mpr hz
    have hinj : ∀ u v, u ∈ Metric.sphere a r → v ∈ Metric.sphere a r → u ≠ v → g t u ≠ g t v := by
      intro u v hu hv huv heq
      apply huv
      have h := congrArg (diskMobius (-(t * θ)) (-rotateComplex (t * θ) ((t : ℂ) * w))) heq
      rwa [diskMobius_inv_left (t * θ) htw (hle1 u hu),
        diskMobius_inv_left (t * θ) htw (hle1 v hv)] at h
    exact im_conj_sub_ne_zero_of_sphere (diskMobiusRadius_pos htw hr ha)
      (hsp z₀ h0) (hsp z₁ h1) (hsp z₂ h2)
      (hinj z₀ z₁ h0 h1 h01) (hinj z₀ z₂ h0 h2 h02) (hinj z₁ z₂ h1 h2 h12)
  have hf0 : f 0 = (starRingEnd ℂ (z₁ - z₀) * (z₂ - z₀)).im := by
    simp [f, g, diskMobius_def]
  have hf1 : f 1 = (starRingEnd ℂ (diskMobius θ w z₁ - diskMobius θ w z₀) *
      (diskMobius θ w z₂ - diskMobius θ w z₀)).im := by
    simp [f, g]
  have hsign : ∀ t₁ t₂ : ℝ, t₁ ∈ Set.Icc (0 : ℝ) 1 → t₂ ∈ Set.Icc (0 : ℝ) 1 →
      0 < f t₁ → 0 < f t₂ := by
    intro t₁ t₂ ht₁ ht₂ hpos1
    by_contra hle2
    push Not at hle2
    have hneg2 : f t₂ < 0 := lt_of_le_of_ne hle2 (hf_ne t₂ ht₂)
    rcases le_total t₁ t₂ with h12' | h21'
    · have h0mem : (0 : ℝ) ∈ Set.Icc (f t₂) (f t₁) := ⟨hneg2.le, hpos1.le⟩
      obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' h12'
        (hf_cont.mono (Set.Icc_subset_Icc ht₁.1 ht₂.2)) h0mem
      exact hf_ne t ⟨ht₁.1.trans ht.1, ht.2.trans ht₂.2⟩ hft
    · have h0mem : (0 : ℝ) ∈ Set.Icc (f t₂) (f t₁) := ⟨hneg2.le, hpos1.le⟩
      obtain ⟨t, ht, hft⟩ := intermediate_value_Icc h21'
        (hf_cont.mono (Set.Icc_subset_Icc ht₂.1 ht₁.2)) h0mem
      exact hf_ne t ⟨ht₂.1.trans ht.1, ht.2.trans ht₁.2⟩ hft
  rw [isPosOrientedTriple_def, isPosOrientedTriple_def, ← hf0, ← hf1]
  exact ⟨fun h ↦ hsign 1 0 ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ h,
    fun h ↦ hsign 0 1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h⟩

/-- Unique tangency point of two externally tangent closed disks lies on both spheres and is mapped
by `diskMobius θ w` to the tangency point of the image disks. -/
lemma diskMobius_tangentPoint (θ : ℝ) {w a b : ℂ} {r_a r_b : ℝ}
    (hw : ‖w‖ < 1) (hra : 0 < r_a) (hrb : 0 < r_b)
    (ha : ‖a‖ + r_a ≤ 1) (hb : ‖b‖ + r_b ≤ 1) (htan : dist a b = r_a + r_b) :
    diskMobius θ w (a + (r_a : ℂ) * unitDir (b - a)) =
      diskMobiusCenter θ w a r_a +
        (diskMobiusRadius w a r_a : ℂ) *
          unitDir (diskMobiusCenter θ w b r_b - diskMobiusCenter θ w a r_a) := by
  set q := a + (r_a : ℂ) * unitDir (b - a)
  set a' := diskMobiusCenter θ w a r_a
  set b' := diskMobiusCenter θ w b r_b
  set r_a' := diskMobiusRadius w a r_a
  set r_b' := diskMobiusRadius w b r_b
  have hba_ne : b - a ≠ 0 := by
    rw [dist_eq_norm, norm_sub_rev] at htan
    exact norm_ne_zero_iff.mp (by linarith)
  have hqa : dist q a = r_a := by
    rw [dist_eq_norm]; simp [q, hra.le]
  have hqb : dist q b = r_b := by
    have hnorm : ‖b - a‖ = r_a + r_b := by rwa [dist_eq_norm, norm_sub_rev] at htan
    have hsub : q - b = -(r_b : ℂ) * unitDir (b - a) := by
      have hba : b - a = ((r_a + r_b : ℝ) : ℂ) * unitDir (b - a) := by
        rw [← hnorm, norm_mul_unitDir]
      have hqb' : q - b = (r_a : ℂ) * unitDir (b - a) - (b - a) := by dsimp only [q]; ring
      rw [Complex.ofReal_add] at hba
      linear_combination hqb' - hba
    rw [dist_eq_norm, hsub, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hrb.le, norm_unitDir, mul_one]
  have hq_le1 : ‖q‖ ≤ 1 := by
    have : ‖q‖ ≤ ‖q - a‖ + ‖a‖ := by simpa using norm_add_le (q - a) a
    rw [← dist_eq_norm, hqa] at this; linarith
  have hq'_a : dist (diskMobius θ w q) a' ≤ r_a' := by
    have := (diskMobius_mem_closedBall_iff θ hw hq_le1 hra.le ha).mpr
      (Metric.mem_closedBall.mpr hqa.le)
    exact Metric.mem_closedBall.mp this
  have hq'_b : dist (diskMobius θ w q) b' ≤ r_b' := by
    have := (diskMobius_mem_closedBall_iff θ hw hq_le1 hrb.le hb).mpr
      (Metric.mem_closedBall.mpr hqb.le)
    exact Metric.mem_closedBall.mp this
  have htan' : dist a' b' = r_a' + r_b' := diskMobius_extTangent θ hw hra hrb ha hb htan
  have hra' : 0 < r_a' := diskMobiusRadius_pos hw hra ha
  have hrb' : 0 < r_b' := diskMobiusRadius_pos hw hrb hb
  have htri : dist a' b' ≤ dist a' (diskMobius θ w q) + dist (diskMobius θ w q) b' :=
    dist_triangle _ _ _
  rw [_root_.dist_comm a' (diskMobius θ w q)] at htri
  have hq'_a_eq : ‖diskMobius θ w q - a'‖ = r_a' := by
    rw [← dist_eq_norm]; linarith
  have hq'_b_eq : ‖b' - diskMobius θ w q‖ = r_b' := by
    rw [← dist_eq_norm, _root_.dist_comm]; linarith
  have hba'_norm : ‖b' - a'‖ = r_a' + r_b' := by rwa [dist_eq_norm, norm_sub_rev] at htan'
  set u := diskMobius θ w q - a'
  set v := b' - diskMobius θ w q
  have huv : u + v = b' - a' := by dsimp only [u, v]; ring
  have hpar : (starRingEnd ℂ u * v).re = r_a' * r_b' := by
    have hsq : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * (starRingEnd ℂ u * v).re := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    rw [huv, hba'_norm, hq'_a_eq, hq'_b_eq] at hsq; linarith
  have hdiff_sq : ‖(r_b' : ℂ) * u - (r_a' : ℂ) * v‖ ^ 2 = 0 := by
    have h1 : ‖(r_b' : ℂ) * u - (r_a' : ℂ) * v‖ ^ 2 =
        r_b' ^ 2 * ‖u‖ ^ 2 + r_a' ^ 2 * ‖v‖ ^ 2 - 2 * r_a' * r_b' * (starRingEnd ℂ u * v).re := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.conj_im]; ring
    rw [h1, hq'_a_eq, hq'_b_eq, hpar]; ring
  have hrel : (r_b' : ℂ) * u = (r_a' : ℂ) * v :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
  have hsum : ((r_a' + r_b' : ℝ) : ℂ) * u = (r_a' : ℂ) * (b' - a') := by
    push_cast
    calc ((r_a' : ℂ) + r_b') * u = (r_a' : ℂ) * u + (r_b' : ℂ) * u := by ring
      _ = (r_a' : ℂ) * u + (r_a' : ℂ) * v := by rw [hrel]
      _ = (r_a' : ℂ) * (u + v) := by ring
      _ = (r_a' : ℂ) * (b' - a') := by rw [huv]
  have hne : ((r_a' + r_b' : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (add_pos hra' hrb').ne'
  have hu_eq : u = (r_a' : ℂ) * unitDir (b' - a') := by
    apply mul_left_cancel₀ hne
    rw [hsum]
    calc (r_a' : ℂ) * (b' - a') = (r_a' : ℂ) * (((r_a' + r_b' : ℝ) : ℂ) * unitDir (b' - a')) := by
          rw [← hba'_norm, norm_mul_unitDir]
      _ = ((r_a' + r_b' : ℝ) : ℂ) * ((r_a' : ℂ) * unitDir (b' - a')) := by ring
  calc diskMobius θ w q = a' + u := by dsimp only [u]; ring
    _ = a' + (r_a' : ℂ) * unitDir (b' - a') := by rw [hu_eq]

/-- For a boundary horocycle `(a, r)` with `‖a‖ + r = 1` and `0 < r < 1`, `diskMobius θ w` maps
its tangency point `unitDir a ∈ ∂𝔻` to `unitDir (diskMobiusCenter θ w a r)`. -/
lemma diskMobius_unitDir_of_boundary (θ : ℝ) {w a : ℂ} {r : ℝ}
    (hw : ‖w‖ < 1) (hr : 0 < r) (hr1 : r < 1) (ha : ‖a‖ + r = 1) :
    diskMobius θ w (unitDir a) = unitDir (diskMobiusCenter θ w a r) := by
  have hnorm_a : ‖a‖ = 1 - r := by linarith
  have ha_ne : a ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hu_mem_cb : unitDir a ∈ Metric.closedBall a r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : unitDir a - a = (r : ℂ) * unitDir a := by
      calc unitDir a - a = (1 : ℂ) * unitDir a - ((1 - r : ℝ) : ℂ) * unitDir a := by
            rw [one_mul, ← hnorm_a, norm_mul_unitDir]
        _ = (r : ℂ) * unitDir a := by push_cast; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, norm_unitDir, mul_one]
  set a' := diskMobiusCenter θ w a r
  set r' := diskMobiusRadius w a r
  have ha'_eq : ‖a'‖ + r' = 1 :=
    (diskMobiusCenter_norm_add_radius_eq_one_iff θ hw hr.le ha.le).mpr ha
  have hr'_pos : 0 < r' := diskMobiusRadius_pos hw hr ha.le
  have hr'_lt1 : r' < 1 := by
    by_cases ha'0 : a' = 0
    · exfalso
      have hr'1 : r' = 1 := by rw [ha'0, norm_zero, zero_add] at ha'_eq; exact ha'_eq
      have hne_ball : (-unitDir a : ℂ) ∉ Metric.closedBall a r := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hsub : -unitDir a - a = -(((2 - r : ℝ) : ℂ) * unitDir a) := by
          calc -unitDir a - a = -(1 : ℂ) * unitDir a - ((1 - r : ℝ) : ℂ) * unitDir a := by
                rw [← hnorm_a, norm_mul_unitDir]; ring
            _ = -(((2 - r : ℝ) : ℂ) * unitDir a) := by push_cast; ring
        rw [hsub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
          norm_unitDir, mul_one]
        linarith
      have hcb : diskMobius θ w '' Metric.closedBall a r = Metric.closedBall a' r' :=
        image_diskMobius_closedBall θ hw hr.le ha.le
      rw [ha'0, hr'1] at hcb
      have hmem2 : diskMobius θ w (-unitDir a) ∈ Metric.closedBall (0 : ℂ) 1 :=
        diskMobius_mem_closedUnitDisk θ hw (by simp)
      rw [← hcb] at hmem2
      obtain ⟨z, hz, heq⟩ := hmem2
      have hzle : ‖z‖ ≤ 1 := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hz
        have : ‖z‖ ≤ ‖z - a‖ + ‖a‖ := by simpa using norm_add_le (z - a) a
        linarith
      have hzeq : z = -unitDir a := by
        have := congrArg (diskMobius (-θ) (-rotateComplex θ w)) heq
        rwa [diskMobius_inv_left θ hw hzle,
          diskMobius_inv_left θ hw (by simp : ‖-unitDir a‖ ≤ 1)] at this
      exact hne_ball (hzeq ▸ hz)
    · have : 0 < ‖a'‖ := norm_pos_iff.mpr ha'0
      linarith
  have ha'_norm : ‖a'‖ = 1 - r' := by linarith
  have ha'_ne : a' ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  set z' := diskMobius θ w (unitDir a)
  have hz'_norm : ‖z'‖ = 1 :=
    mem_unitCircle.mp (diskMobius_mem_unitCircle θ hw (mem_unitCircle.mpr (norm_unitDir a)))
  have hz'_cb : dist z' a' ≤ r' :=
    Metric.mem_closedBall.mp
      ((diskMobius_mem_closedBall_iff θ hw (by rw [norm_unitDir]) hr.le ha.le).mpr hu_mem_cb)
  have hre : (starRingEnd ℂ z' * a').re ≥ 1 - r' := by
    have hsq : ‖z' - a'‖ ^ 2 = ‖z'‖ ^ 2 + ‖a'‖ ^ 2 - 2 * (starRingEnd ℂ z' * a').re := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    have hle : ‖z' - a'‖ ^ 2 ≤ r' ^ 2 := by
      rw [← dist_eq_norm]; nlinarith [dist_nonneg (x := z') (y := a')]
    rw [hz'_norm, ha'_norm] at hsq
    nlinarith
  have hdiff_sq : ‖z' - unitDir a'‖ ^ 2 = 0 := by
    have ha'_u : a' = ((1 - r' : ℝ) : ℂ) * unitDir a' := by rw [← ha'_norm, norm_mul_unitDir]
    have hre_u : (1 - r') * (starRingEnd ℂ z' * unitDir a').re = (starRingEnd ℂ z' * a').re := by
      conv_rhs => rw [ha'_u]
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.conj_im]; ring
    have hre_ge1 : 1 ≤ (starRingEnd ℂ z' * unitDir a').re := by nlinarith
    have hsq : ‖z' - unitDir a'‖ ^ 2 =
        ‖z'‖ ^ 2 + ‖unitDir a'‖ ^ 2 - 2 * (starRingEnd ℂ z' * unitDir a').re := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    rw [hz'_norm, norm_unitDir] at hsq
    have hnn : 0 ≤ ‖z' - unitDir a'‖ ^ 2 := sq_nonneg _
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))

/-- `diskMobius θ w` preserves `RespectsPlanarMapOrientation` for any `DiskCirclePacking` of a
`2`-vertex-connected planar map `(M, d_out)`. -/
theorem respectsPlanarMapOrientation_diskMobius {V : Type*} {G : SimpleGraph V}
    {M : PlanarMap G} {d_out : G.Dart} {c : V → ℂ} {r : V → ℝ}
    (hp : DiskCirclePacking G {v | onOuter M d_out v} c r)
    (hor : RespectsPlanarMapOrientation M d_out c) (θ : ℝ) {w : ℂ} (hw : ‖w‖ < 1) :
    RespectsPlanarMapOrientation M d_out (fun v ↦ diskMobiusCenter θ w (c v) (r v)) := by
  set c' := fun v ↦ diskMobiusCenter θ w (c v) (r v)
  set r' := fun v ↦ diskMobiusRadius w (c v) (r v)
  have hle : ∀ v, ‖c v‖ + r v ≤ 1 := fun v ↦ hp.norm_add_r_le_one v
  have hrp : ∀ v, 0 < r v := fun v ↦ hp.r_pos v
  have hrp' : ∀ v, 0 < r' v := fun v ↦ diskMobiusRadius_pos hw (hrp v) (hle v)
  have htan : ∀ {u v}, G.Adj u v → dist (c u) (c v) = r u + r v :=
    fun hadj ↦ (hp.adj_iff_tangent hadj.ne).mp hadj
  constructor
  · intro d d' hfst hne1 hne2
    set v := d.fst
    have hfst_rot : (M.rot d).fst = v := M.rot_fst d
    have hfst_d' : d'.fst = v := hfst
    have hv_ne : ∀ u, G.Adj v u → c u - c v ≠ 0 := fun u hadj ↦ by
      have ht := htan hadj; rw [dist_eq_norm, norm_sub_rev] at ht
      exact norm_ne_zero_iff.mp (by linarith [hrp v, hrp u])
    have hv_ne' : ∀ u, G.Adj v u → c' u - c' v ≠ 0 := fun u hadj ↦ by
      have ht := diskMobius_extTangent θ hw (hrp v) (hrp u) (hle v) (hle u) (htan hadj)
      rw [dist_eq_norm, norm_sub_rev] at ht
      exact norm_ne_zero_iff.mp (by linarith [hrp' v, hrp' u])
    let q : V → ℂ := fun u ↦ c v + (r v : ℂ) * unitDir (c u - c v)
    let q' : V → ℂ := fun u ↦ c' v + (r' v : ℂ) * unitDir (c' u - c' v)
    have hq_sp : ∀ u, q u ∈ Metric.sphere (c v) (r v) := fun u ↦ by
      rw [Metric.mem_sphere, dist_eq_norm]; simp [q, (hrp v).le]
    have hq'_sp : ∀ u, q' u ∈ Metric.sphere (c' v) (r' v) := fun u ↦ by
      rw [Metric.mem_sphere, dist_eq_norm]; simp [q', (hrp' v).le]
    have hq_map : ∀ u, G.Adj v u → diskMobius θ w (q u) = q' u := fun u hadj ↦
      diskMobius_tangentPoint θ hw (hrp v) (hrp u) (hle v) (hle u) (htan hadj)
    have hq_inj : ∀ u₁ u₂, G.Adj v u₁ → G.Adj v u₂ → u₁ ≠ u₂ → q u₁ ≠ q u₂ := by
      intro u₁ u₂ h1 h2 hne heq
      have hsub : q u₁ - c v = (r v : ℂ) * unitDir (c u₁ - c v) := by simp [q]
      have hsub2 : q u₂ - c v = (r v : ℂ) * unitDir (c u₂ - c v) := by simp [q]
      have hu_eq : unitDir (c u₁ - c v) = unitDir (c u₂ - c v) := by
        have := congrArg (· - c v) heq
        rw [hsub, hsub2] at this
        exact mul_left_cancel₀ (by exact_mod_cast (hrp v).ne') this
      have hdist12 : dist (c u₁) (c u₂) = |r u₁ - r u₂| := by
        have ht1 := htan h1; rw [dist_eq_norm, norm_sub_rev] at ht1
        have ht2 := htan h2; rw [dist_eq_norm, norm_sub_rev] at ht2
        have hd : c u₁ - c u₂ = ((r u₁ - r u₂ : ℝ) : ℂ) * unitDir (c u₁ - c v) := by
          have e1 : c u₁ - c v = ((r v + r u₁ : ℝ) : ℂ) * unitDir (c u₁ - c v) := by
            rw [← ht1, norm_mul_unitDir]
          have e2 : c u₂ - c v = ((r v + r u₂ : ℝ) : ℂ) * unitDir (c u₁ - c v) := by
            rw [hu_eq, ← ht2, norm_mul_unitDir]
          rw [Complex.ofReal_add] at e1 e2
          rw [Complex.ofReal_sub]
          linear_combination e1 - e2
        rw [dist_eq_norm, hd, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_unitDir, mul_one]
      have hge := (disjoint_ball_iff (hrp u₁) (hrp u₂)).mp (hp.disjoint_ball hne)
      have habs : |r u₁ - r u₂| < r u₁ + r u₂ :=
        abs_lt.mpr ⟨by linarith [hrp u₁], by linarith [hrp u₂]⟩
      linarith
    have hadj0 : G.Adj v d.snd := d.adj
    have hadj1 : G.Adj v (M.rot d).snd := hfst_rot ▸ (M.rot d).adj
    have hadj2 : G.Adj v d'.snd := hfst_d' ▸ d'.adj
    have hne01 : d.snd ≠ (M.rot d).snd := fun h ↦ by
      have hd_eq : M.rot d = d := Dart.ext _ _ (Prod.ext hfst_rot h.symm)
      have hsc := M.sameCycle_of_fst_eq d d' hfst.symm
      obtain ⟨k, hk⟩ := hsc
      have hinv_eq : M.rot⁻¹ d = d := M.rot.injective (by simp [hd_eq])
      have hfix : ∀ n : ℤ, (M.rot ^ n) d = d := fun n ↦
        Int.induction_on n (by simp)
          (fun m ih ↦ by rw [zpow_add_one, Perm.mul_apply, hd_eq, ih])
          (fun m ih ↦ by rw [zpow_sub_one, Perm.mul_apply, hinv_eq, ih])
      exact hne1 (hk.symm.trans (hfix k))
    have hne02 : d.snd ≠ d'.snd := fun h ↦ hne1 (Dart.ext _ _ (Prod.ext hfst h.symm))
    have hne12 : (M.rot d).snd ≠ d'.snd := fun h ↦
      hne2 (Dart.ext _ _ (Prod.ext (hfst.trans hfst_rot.symm) h.symm))
    have hccw_q : ∀ u₁ u₂, G.Adj v u₁ → G.Adj v u₂ →
        ccwAngle (q u₁ - c v) (q u₂ - c v) = ccwAngle (c u₁ - c v) (c u₂ - c v) := by
      intro u₁ u₂ h1 h2
      have h1e : q u₁ - c v = ((r v / ‖c u₁ - c v‖ : ℝ) : ℂ) * (c u₁ - c v) := by
        simp only [q, add_sub_cancel_left, unitDir_def, ite_eq_right (hv_ne u₁ h1)]
        push_cast; ring
      have h2e : q u₂ - c v = ((r v / ‖c u₂ - c v‖ : ℝ) : ℂ) * (c u₂ - c v) := by
        simp only [q, add_sub_cancel_left, unitDir_def, ite_eq_right (hv_ne u₂ h2)]
        push_cast; ring
      rw [h1e, h2e, ccwAngle_pos_smul (div_pos (hrp v) (norm_pos_iff.mpr (hv_ne u₁ h1)))
        (div_pos (hrp v) (norm_pos_iff.mpr (hv_ne u₂ h2)))]
    have hccw_q' : ∀ u₁ u₂, G.Adj v u₁ → G.Adj v u₂ →
        ccwAngle (q' u₁ - c' v) (q' u₂ - c' v) = ccwAngle (c' u₁ - c' v) (c' u₂ - c' v) :=
      fun u₁ u₂ h1 h2 ↦ by
        have h1e : q' u₁ - c' v = ((r' v / ‖c' u₁ - c' v‖ : ℝ) : ℂ) * (c' u₁ - c' v) := by
          simp only [q', add_sub_cancel_left, unitDir_def, ite_eq_right (hv_ne' u₁ h1)]
          push_cast; ring
        have h2e : q' u₂ - c' v = ((r' v / ‖c' u₂ - c' v‖ : ℝ) : ℂ) * (c' u₂ - c' v) := by
          simp only [q', add_sub_cancel_left, unitDir_def, ite_eq_right (hv_ne' u₂ h2)]
          push_cast; ring
        rw [h1e, h2e, ccwAngle_pos_smul (div_pos (hrp' v) (norm_pos_iff.mpr (hv_ne' u₁ h1)))
          (div_pos (hrp' v) (norm_pos_iff.mpr (hv_ne' u₂ h2)))]
    have hq'_inj : ∀ u₁ u₂, G.Adj v u₁ → G.Adj v u₂ → u₁ ≠ u₂ → q' u₁ ≠ q' u₂ := by
      intro u₁ u₂ h1 h2 hne heq
      rw [← hq_map u₁ h1, ← hq_map u₂ h2] at heq
      have hle_q : ∀ u, ‖q u‖ ≤ 1 := fun u ↦ by
        have hsp := hq_sp u; rw [Metric.mem_sphere, dist_eq_norm] at hsp
        have : ‖q u‖ ≤ ‖q u - c v‖ + ‖c v‖ := by simpa using norm_add_le (q u - c v) (c v)
        linarith [hle v]
      have h := congrArg (diskMobius (-θ) (-rotateComplex θ w)) heq
      rw [diskMobius_inv_left θ hw (hle_q u₁), diskMobius_inv_left θ hw (hle_q u₂)] at h
      exact hq_inj u₁ u₂ h1 h2 hne h
    have hlt := hor.rot_ccw hfst hne1 hne2
    rw [← hccw_q d.snd (M.rot d).snd hadj0 hadj1, ← hccw_q d.snd d'.snd hadj0 hadj2] at hlt
    have hpos := (isPosOrientedTriple_iff_ccwAngle_of_sphere (hrp v) (hq_sp d.snd)
      (hq_sp (M.rot d).snd) (hq_sp d'.snd) (hq_inj _ _ hadj0 hadj1 hne01)
      (hq_inj _ _ hadj0 hadj2 hne02)).mpr hlt
    have hpos' := (diskMobius_preserves_isPosOrientedTriple_sphere θ hw (hrp v) (hle v)
      (hq_sp d.snd) (hq_sp (M.rot d).snd) (hq_sp d'.snd) (hq_inj _ _ hadj0 hadj1 hne01)
      (hq_inj _ _ hadj0 hadj2 hne02) (hq_inj _ _ hadj1 hadj2 hne12)).mpr hpos
    rw [hq_map d.snd hadj0, hq_map (M.rot d).snd hadj1, hq_map d'.snd hadj2] at hpos'
    have hlt' := (isPosOrientedTriple_iff_ccwAngle_of_sphere (hrp' v) (hq'_sp d.snd)
      (hq'_sp (M.rot d).snd) (hq'_sp d'.snd) (hq'_inj _ _ hadj0 hadj1 hne01)
      (hq'_inj _ _ hadj0 hadj2 hne02)).mp hpos'
    rwa [hccw_q' d.snd (M.rot d).snd hadj0 hadj1, hccw_q' d.snd d'.snd hadj0 hadj2] at hlt'
  · intro d d' hsf hsf' hne1 hne2
    have hout0 : onOuter M d_out d.fst := ⟨d, hsf, rfl⟩
    have hout1 : onOuter M d_out (M.facePerm d).fst :=
      ⟨M.facePerm d, hsf.trans ⟨1, by rw [zpow_one]⟩, rfl⟩
    have hout2 : onOuter M d_out d'.fst := ⟨d', hsf', rfl⟩
    have hlt := hor.outer_ccw hsf hsf' hne1 hne2
    have hu_inj : ∀ u₁ u₂, onOuter M d_out u₁ → onOuter M d_out u₂ → u₁ ≠ u₂ →
        unitDir (c u₁) ≠ unitDir (c u₂) := by
      intro u₁ u₂ h1 h2 hne heq
      have h1a := hp.boundary_tangent h1
      have h2a := hp.boundary_tangent h2
      have hdist : dist (c u₁) (c u₂) = |r u₁ - r u₂| := by
        have e1 : c u₁ = ((1 - r u₁ : ℝ) : ℂ) * unitDir (c u₁) := by
          have : ‖c u₁‖ = 1 - r u₁ := by linarith
          rw [← this, norm_mul_unitDir]
        have e2 : c u₂ = ((1 - r u₂ : ℝ) : ℂ) * unitDir (c u₁) := by
          have : ‖c u₂‖ = 1 - r u₂ := by linarith
          rw [heq, ← this, norm_mul_unitDir]
        have hsub : c u₁ - c u₂ = ((r u₂ - r u₁ : ℝ) : ℂ) * unitDir (c u₁) := by
          rw [Complex.ofReal_sub] at e1 e2 ⊢
          linear_combination e1 - e2
        rw [dist_eq_norm, hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_unitDir,
          mul_one, abs_sub_comm]
      have hge := (disjoint_ball_iff (hrp u₁) (hrp u₂)).mp (hp.disjoint_ball hne)
      have habs : |r u₁ - r u₂| < r u₁ + r u₂ :=
        abs_lt.mpr ⟨by linarith [hrp u₁], by linarith [hrp u₂]⟩
      linarith
    have hne_u01 : unitDir (c d.fst) ≠ unitDir (c (M.facePerm d).fst) :=
      hu_inj _ _ hout0 hout1 (by rw [M.facePerm_fst]; exact d.adj.ne)
    have hr_lt1 : ∀ u, onOuter M d_out u → r u < 1 := by
      intro u hu
      have h1a := hp.boundary_tangent hu
      have hne_u : ∃ v, u ≠ v := by
        by_cases h : u = d.fst
        · exact ⟨(M.facePerm d).fst, by rw [h, M.facePerm_fst]; exact d.adj.ne⟩
        · exact ⟨d.fst, h⟩
      obtain ⟨v, huv⟩ := hne_u
      have hge := (disjoint_ball_iff (hrp u) (hrp v)).mp (hp.disjoint_ball huv)
      have htri : dist (c u) (c v) ≤ ‖c u‖ + ‖c v‖ := by
        rw [dist_eq_norm]; exact norm_sub_le _ _
      linarith [hle v, hrp v]
    have hne_u02 : unitDir (c d.fst) ≠ unitDir (c d'.fst) := fun heq ↦ by
      rw [← heq] at hlt
      have h0 : ccwAngle (unitDir (c d.fst)) (unitDir (c d.fst)) = 0 := by
        simp [ccwAngle_def, div_self (unitDir_ne_zero _)]
      linarith [ccwAngle_nonneg (unitDir (c d.fst)) (unitDir (c (M.facePerm d).fst))]
    have hne_u12 : unitDir (c (M.facePerm d).fst) ≠ unitDir (c d'.fst) := fun heq ↦ by
      rw [heq] at hlt; exact lt_irrefl _ hlt
    have hsp0 : unitDir (c d.fst) ∈ Metric.sphere (0 : ℂ) 1 := by simp
    have hsp1 : unitDir (c (M.facePerm d).fst) ∈ Metric.sphere (0 : ℂ) 1 := by simp
    have hsp2 : unitDir (c d'.fst) ∈ Metric.sphere (0 : ℂ) 1 := by simp
    have hpos := (isPosOrientedTriple_iff_ccwAngle_of_sphere one_pos hsp0 hsp1 hsp2
      hne_u01 hne_u02).mpr (by simpa using hlt)
    have hpos' := (diskMobius_preserves_isPosOrientedTriple_sphere θ hw one_pos (by simp)
      hsp0 hsp1 hsp2 hne_u01 hne_u02 hne_u12).mpr hpos
    have hm0 := diskMobius_unitDir_of_boundary θ hw (hrp _) (hr_lt1 _ hout0)
      (hp.boundary_tangent hout0)
    have hm1 := diskMobius_unitDir_of_boundary θ hw (hrp _) (hr_lt1 _ hout1)
      (hp.boundary_tangent hout1)
    have hm2 := diskMobius_unitDir_of_boundary θ hw (hrp _) (hr_lt1 _ hout2)
      (hp.boundary_tangent hout2)
    rw [hm0, hm1, hm2] at hpos'
    have hsp' : ∀ u, unitDir (c' u) ∈ Metric.sphere (0 : ℂ) 1 := fun _ ↦ by simp
    have hinj_m : ∀ z₁ z₂ : ℂ, ‖z₁‖ ≤ 1 → ‖z₂‖ ≤ 1 → z₁ ≠ z₂ →
        diskMobius θ w z₁ ≠ diskMobius θ w z₂ := fun z₁ z₂ h1 h2 hne heq ↦ hne (by
      have h := congrArg (diskMobius (-θ) (-rotateComplex θ w)) heq
      rwa [diskMobius_inv_left θ hw h1, diskMobius_inv_left θ hw h2] at h)
    have hne01' : unitDir (c' d.fst) ≠ unitDir (c' (M.facePerm d).fst) := by
      rw [← hm0, ← hm1]; exact hinj_m _ _ (by simp) (by simp) hne_u01
    have hne02' : unitDir (c' d.fst) ≠ unitDir (c' d'.fst) := by
      rw [← hm0, ← hm2]; exact hinj_m _ _ (by simp) (by simp) hne_u02
    have hlt' := (isPosOrientedTriple_iff_ccwAngle_of_sphere one_pos (hsp' _) (hsp' _) (hsp' _)
      hne01' hne02').mp hpos'
    simpa using hlt'

end CircleOrientation

/-! ### 2. Developing Circle Packings and Möbius Rigidity -/

section DevelopingPacking

/-- A developing circle packing of a planar map `(M, d_out)` for hyperbolic radius parameters
`s : V → [0, 1)` assigns to each vertex `v` a disk `B(c v, r v) ⊆ closedUnitDisk` with
`diskParam (c v) (r v) = s v`, externally tangent along every edge of `G`, and positively oriented
(`IsPosOrientedTriple`) on every inner triangle. -/
structure IsDevelopingPacking {V : Type*} {G : SimpleGraph V}
    (M : PlanarMap G) (d_out : G.Dart) (s : V → ℝ) (c : V → ℂ) (r : V → ℝ) : Prop where
  /-- Every disk has strictly positive Euclidean radius. -/
  r_pos : ∀ v, 0 < r v
  /-- Every closed disk lies inside the closed unit disk `closedUnitDisk`. -/
  norm_add_r_le_one : ∀ v, ‖c v‖ + r v ≤ 1
  /-- Every disk has hyperbolic parameter `s v`. -/
  param_eq : ∀ v, diskParam (c v) (r v) = s v
  /-- Adjacent vertices have externally tangent disks. -/
  tangent : ∀ ⦃u v⦄, G.Adj u v → dist (c u) (c v) = r u + r v
  /-- Every inner triangle `(d.fst, d.snd, (M.rot d).snd)` is positively oriented. -/
  pos_inner : ∀ d : G.Dart, ¬ M.SameFace d.symm d_out →
    IsPosOrientedTriple (c d.fst) (c d.snd) (c (M.rot d).snd)

/-- For any dart `d` whose reversal `d.symm` lies on an inner triangle of `(M, d_out)`, the two
heads `d.snd` and `(M.rot d).snd` are adjacent in `G`, and `(M.facePerm (M.rot d)).snd = d.snd`. -/
lemma inner_adj_rot_snd {V : Type*} {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    (hT : IsTriangulationWithBoundary M d_out) {d : G.Dart}
    (hinner : ¬ M.SameFace d.symm d_out) :
    G.Adj d.snd (M.rot d).snd ∧ (M.facePerm (M.rot d)).snd = d.snd := by
  have htri : (M.facePerm ^ 3) d.symm = d.symm := hT.inner_face_triangle hinner
  have hfp0 : M.facePerm d.symm = M.rot d := by simp [PlanarMap.facePerm_def]
  have hfp2 : M.facePerm (M.facePerm (M.rot d)) = d.symm := by
    rw [← hfp0]
    simpa [pow_succ', Perm.mul_apply] using htri
  have hsnd : (M.facePerm (M.rot d)).snd = d.snd := by
    rw [← M.facePerm_fst (M.facePerm (M.rot d)), hfp2]
    rfl
  have hfst : (M.facePerm (M.rot d)).fst = (M.rot d).snd := M.facePerm_fst (M.rot d)
  have hadj : G.Adj (M.rot d).snd d.snd := hfst ▸ hsnd ▸ (M.facePerm (M.rot d)).adj
  exact ⟨hadj.symm, hsnd⟩

/-- `diskMobius θ w` (`‖w‖ < 1`) preserves `IsDevelopingPacking M d_out s`. -/
theorem IsDevelopingPacking.diskMobius {V : Type*} {G : SimpleGraph V}
    {M : PlanarMap G} {d_out : G.Dart} {s : V → ℝ} {c : V → ℂ} {r : V → ℝ}
    (hT : IsTriangulationWithBoundary M d_out)
    (hdev : IsDevelopingPacking M d_out s c r) (θ : ℝ) {w : ℂ} (hw : ‖w‖ < 1) :
    IsDevelopingPacking M d_out s
      (fun v ↦ diskMobiusCenter θ w (c v) (r v)) (fun v ↦ diskMobiusRadius w (c v) (r v)) where
  r_pos v := diskMobiusRadius_pos hw (hdev.r_pos v) (hdev.norm_add_r_le_one v)
  norm_add_r_le_one v :=
    diskMobiusCenter_norm_add_radius_le_one θ hw (hdev.r_pos v).le (hdev.norm_add_r_le_one v)
  param_eq v := by
    rw [diskParam_diskMobius θ hw (hdev.r_pos v) (hdev.norm_add_r_le_one v), hdev.param_eq v]
  tangent _ _ hadj :=
    diskMobius_extTangent θ hw (hdev.r_pos _) (hdev.r_pos _)
      (hdev.norm_add_r_le_one _) (hdev.norm_add_r_le_one _) (hdev.tangent hadj)
  pos_inner d hinner := by
    have hadj01 : G.Adj d.fst d.snd := d.adj
    have hadj02 : G.Adj d.fst (M.rot d).snd := (M.rot_fst d) ▸ (M.rot d).adj
    have hadj12 : G.Adj d.snd (M.rot d).snd := (inner_adj_rot_snd hT hinner).1
    exact diskMobius_preserves_isPosOrientedTriple θ hw
      (hdev.r_pos d.fst) (hdev.r_pos d.snd) (hdev.r_pos (M.rot d).snd)
      (hdev.norm_add_r_le_one d.fst) (hdev.norm_add_r_le_one d.snd)
      (hdev.norm_add_r_le_one (M.rot d).snd)
      (hdev.tangent hadj01) (hdev.tangent hadj12) (hdev.tangent hadj02.symm)
      (hdev.pos_inner d hinner)

/-- **Möbius rigidity of developing packings**: any two developing packings of a finite
triangulation with boundary `(M, d_out)` for the same hyperbolic radius parameters `s` differ by a
disk Möbius automorphism `diskMobius θ w` (`‖w‖ < 1`), uniquely determined on `closedUnitDisk`. -/
theorem isDevelopingPacking_unique_mobius {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {d_out : G.Dart} (hT : IsTriangulationWithBoundary M d_out)
    {s : V → ℝ} {c₁ c₂ : V → ℂ} {r₁ r₂ : V → ℝ}
    (h1 : IsDevelopingPacking M d_out s c₁ r₁)
    (h2 : IsDevelopingPacking M d_out s c₂ r₂) :
    ∃ (θ : ℝ) (w : ℂ), ‖w‖ < 1 ∧
      (∀ v, c₂ v = diskMobiusCenter θ w (c₁ v) (r₁ v) ∧
        r₂ v = diskMobiusRadius w (c₁ v) (r₁ v)) ∧
      (∀ θ' w', ‖w'‖ < 1 →
        (∀ v, c₂ v = diskMobiusCenter θ' w' (c₁ v) (r₁ v) ∧
          r₂ v = diskMobiusRadius w' (c₁ v) (r₁ v)) →
        ∀ z : ℂ, ‖z‖ ≤ 1 → diskMobius θ' w' z = diskMobius θ w z) := by
  let _ : Finite G.Dart := M.finite_dart
  obtain ⟨θ, w, hw, hfst_c, hfst_r, hsnd_c, hsnd_r⟩ :=
    exists_diskMobius_of_tangent_pair
      (h1.r_pos d_out.fst) (h1.r_pos d_out.snd)
      (h1.norm_add_r_le_one d_out.fst) (h1.norm_add_r_le_one d_out.snd)
      (h1.tangent d_out.adj)
      (h2.r_pos d_out.fst) (h2.r_pos d_out.snd)
      (h2.norm_add_r_le_one d_out.fst) (h2.norm_add_r_le_one d_out.snd)
      (h2.tangent d_out.adj)
      ((h1.param_eq d_out.fst).trans (h2.param_eq d_out.fst).symm)
      ((h1.param_eq d_out.snd).trans (h2.param_eq d_out.snd).symm)
  set c₁' : V → ℂ := fun v ↦ diskMobiusCenter θ w (c₁ v) (r₁ v)
  set r₁' : V → ℝ := fun v ↦ diskMobiusRadius w (c₁ v) (r₁ v)
  have h1' : IsDevelopingPacking M d_out s c₁' r₁' := h1.diskMobius hT θ hw
  let Agree : V → Prop := fun v ↦ c₂ v = c₁' v ∧ r₂ v = r₁' v
  have hstep_fwd : ∀ d : G.Dart, ¬ M.SameFace d.symm d_out →
      Agree d.fst → Agree d.snd → Agree (M.rot d).snd := by
    intro d hinner ⟨hc0, hr0⟩ ⟨hc1, hr1⟩
    set w₂ := (M.rot d).snd
    have hadj02 : G.Adj d.fst w₂ := (M.rot_fst d) ▸ (M.rot d).adj
    have hadj12 : G.Adj d.snd w₂ := (inner_adj_rot_snd hT hinner).1
    obtain ⟨_, _, huniq⟩ := existsUnique_third_disk
      (h1'.r_pos d.fst) (h1'.r_pos d.snd)
      (h1'.norm_add_r_le_one d.fst) (h1'.norm_add_r_le_one d.snd)
      (h1'.tangent d.adj)
      (h1'.param_eq w₂ ▸ diskParam_nonneg (h1'.r_pos w₂) (h1'.norm_add_r_le_one w₂))
      (h1'.param_eq w₂ ▸ diskParam_lt_one (h1'.r_pos w₂) (h1'.norm_add_r_le_one w₂))
    have hp1 : (c₁' w₂, r₁' w₂) = (c₂ w₂, r₂ w₂) := by
      have hA := huniq (c₁' w₂, r₁' w₂) ⟨h1'.r_pos w₂, h1'.norm_add_r_le_one w₂, h1'.param_eq w₂,
        h1'.tangent hadj02, h1'.tangent hadj12, h1'.pos_inner d hinner⟩
      have hB := huniq (c₂ w₂, r₂ w₂) ⟨h2.r_pos w₂, h2.norm_add_r_le_one w₂, h2.param_eq w₂,
        by rw [← hc0, ← hr0]; exact h2.tangent hadj02,
        by rw [← hc1, ← hr1]; exact h2.tangent hadj12,
        by rw [← hc0, ← hc1]; exact h2.pos_inner d hinner⟩
      exact hA.trans hB.symm
    exact ⟨(congrArg Prod.fst hp1).symm, (congrArg Prod.snd hp1).symm⟩
  have hstep_bwd : ∀ d : G.Dart, ¬ M.SameFace d d_out →
      Agree d.fst → Agree d.snd → Agree (M.rot⁻¹ d).snd := by
    intro d hnot ⟨hc0, hr0⟩ ⟨hc1, hr1⟩
    set e := M.rot⁻¹ d
    have he_rot : M.rot e = d := Equiv.apply_symm_apply M.rot d
    have he_fst : e.fst = d.fst := by rw [← M.rot_fst e, he_rot]
    have he_inner : ¬ M.SameFace e.symm d_out := fun hsf ↦ hnot (by
      have hfp : M.facePerm e.symm = d := by simpa [PlanarMap.facePerm_def] using he_rot
      exact (M.sameFace_symm ⟨1, by rw [zpow_one]; exact hfp⟩).trans hsf)
    set w₂ := e.snd
    have hadj02 : G.Adj d.fst w₂ := he_fst ▸ e.adj
    have hadj12 : G.Adj d.snd w₂ := by
      have := (inner_adj_rot_snd hT he_inner).1
      rw [he_rot] at this
      exact this.symm
    obtain ⟨_, _, huniq⟩ := existsUnique_third_disk
      (h1'.r_pos d.snd) (h1'.r_pos d.fst)
      (h1'.norm_add_r_le_one d.snd) (h1'.norm_add_r_le_one d.fst)
      (h1'.tangent d.adj.symm)
      (h1'.param_eq w₂ ▸ diskParam_nonneg (h1'.r_pos w₂) (h1'.norm_add_r_le_one w₂))
      (h1'.param_eq w₂ ▸ diskParam_lt_one (h1'.r_pos w₂) (h1'.norm_add_r_le_one w₂))
    have hor1' : IsPosOrientedTriple (c₁' d.snd) (c₁' d.fst) (c₁' w₂) := by
      have hpos := h1'.pos_inner e he_inner
      rw [he_fst, he_rot] at hpos
      exact (isPosOrientedTriple_cyc _ _ _).mp ((isPosOrientedTriple_cyc _ _ _).mp hpos)
    have hor2 : IsPosOrientedTriple (c₂ d.snd) (c₂ d.fst) (c₂ w₂) := by
      have hpos := h2.pos_inner e he_inner
      rw [he_fst, he_rot] at hpos
      exact (isPosOrientedTriple_cyc _ _ _).mp ((isPosOrientedTriple_cyc _ _ _).mp hpos)
    have hp1 : (c₁' w₂, r₁' w₂) = (c₂ w₂, r₂ w₂) := by
      have hA := huniq (c₁' w₂, r₁' w₂) ⟨h1'.r_pos w₂, h1'.norm_add_r_le_one w₂, h1'.param_eq w₂,
        h1'.tangent hadj12, h1'.tangent hadj02, hor1'⟩
      have hB := huniq (c₂ w₂, r₂ w₂) ⟨h2.r_pos w₂, h2.norm_add_r_le_one w₂, h2.param_eq w₂,
        by rw [← hc1, ← hr1]; exact h2.tangent hadj12,
        by rw [← hc0, ← hr0]; exact h2.tangent hadj02,
        by rw [← hc0, ← hc1]; exact hor2⟩
      exact hA.trans hB.symm
    exact ⟨(congrArg Prod.fst hp1).symm, (congrArg Prod.snd hp1).symm⟩
  -- At most one dart at a given vertex has its reversal on d_out
  have hunique_outer_symm : ∀ d₁ d₂ : G.Dart, d₁.fst = d₂.fst →
      M.SameFace d₁.symm d_out → M.SameFace d₂.symm d_out → d₁ = d₂ := by
    intro d₁ d₂ hfst hs1 hs2
    have hfp1 : M.SameFace (M.facePerm d₁.symm) d_out :=
      (M.sameFace_symm ⟨1, by rw [zpow_one]⟩).trans hs1
    have hfp2 : M.SameFace (M.facePerm d₂.symm) d_out :=
      (M.sameFace_symm ⟨1, by rw [zpow_one]⟩).trans hs2
    have hfst' : (M.facePerm d₁.symm).fst = (M.facePerm d₂.symm).fst := by
      rw [M.facePerm_fst, M.facePerm_fst]; exact hfst
    have heq := M.eq_of_sameFace_of_fst_eq hT.isVertexConnected_two (hfp1.trans hfp2.symm) hfst'
    have hsym := M.facePerm.injective heq
    simpa using congrArg Dart.symm hsym
  -- Star propagation: if Agree d.fst and Agree d.snd, then Agree u for every neighbor u of d.fst
  have hstar : ∀ d : G.Dart, Agree d.fst → Agree d.snd → ∀ u, G.Adj d.fst u → Agree u := by
    intro d ha0 ha1 u hadj
    let e : G.Dart := ⟨(d.fst, u), hadj⟩
    have hsc : M.rot.SameCycle d e := M.sameCycle_of_fst_eq d e rfl
    have hper : d ∈ Function.periodicPts M.rot :=
      M.rot.injective.mem_periodicPts d
    set L := Function.minimalPeriod M.rot d
    have hL_pos : 0 < L := Function.minimalPeriod_pos_of_mem_periodicPts hper
    have hL_eq : (M.rot ^ L) d = d := by
      rw [Perm.coe_pow]; exact Function.iterate_minimalPeriod
    obtain ⟨n_raw, hn_raw⟩ := hsc.exists_nat_pow_eq
    set n := n_raw % L
    have hn_lt : n < L := Nat.mod_lt _ hL_pos
    have hn_eq : (M.rot ^ n) d = e := by
      have hmod : ∀ q r : ℕ, (M.rot ^ (L * q + r)) d = (M.rot ^ r) d := fun q r ↦ by
        induction q with
        | zero => simp
        | succ q ih =>
          rw [show L * (q + 1) + r = (L * q + r) + L by ring, pow_add, Perm.mul_apply, hL_eq, ih]
      have hdiv := hmod (n_raw / L) (n_raw % L)
      rw [Nat.div_add_mod, hn_raw] at hdiv
      exact hdiv.symm
    have hfst_pow : ∀ k : ℕ, ((M.rot ^ k) d).fst = d.fst := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Perm.mul_apply, M.rot_fst, ih]
    by_cases hbad : ∃ i < n, M.SameFace ((M.rot ^ i) d).symm d_out
    · obtain ⟨i₀, hi₀_lt, hi₀_sf⟩ := hbad
      -- Propagate backward from L down to n
      have hbwd : ∀ m : ℕ, m ≤ L - n → Agree ((M.rot ^ (L - m)) d).snd := by
        intro m hm
        induction m with
        | zero => simpa [hL_eq] using ha1
        | succ m ih =>
          have hstep_le : m ≤ L - n := by omega
          have hprev := ih hstep_le
          set dj := (M.rot ^ (L - m)) d
          have hdj_prev : M.rot⁻¹ dj = (M.rot ^ (L - (m + 1))) d := by
            apply M.rot.injective
            rw [show M.rot (M.rot⁻¹ dj) = dj by simp]
            dsimp only [dj]
            rw [← Perm.mul_apply, ← pow_succ', show L - (m + 1) + 1 = L - m by omega]
          have hdj_not : ¬ M.SameFace dj d_out := by
            intro hsf_dj
            have hsf_prev : M.SameFace ((M.rot ^ (L - (m + 1))) d).symm d_out := by
              have hfp : M.facePerm ((M.rot ^ (L - (m + 1))) d).symm = dj := by
                simp only [PlanarMap.facePerm_def, Perm.mul_apply, dartSymmPerm_apply,
                  Dart.symm_symm]
                rw [← hdj_prev]; simp
              have hstep : M.SameFace ((M.rot ^ (L - (m + 1))) d).symm dj :=
                ⟨1, by rw [zpow_one]; exact hfp⟩
              exact hstep.trans hsf_dj
            have heq := hunique_outer_symm ((M.rot ^ (L - (m + 1))) d) ((M.rot ^ i₀) d)
              ((hfst_pow _).trans (hfst_pow _).symm) hsf_prev hi₀_sf
            have hmin : L - (m + 1) = i₀ := by
              have h2 : M.rot^[L - (m + 1)] d = M.rot^[i₀] d := by
                simpa [Perm.coe_pow] using heq
              exact Function.iterate_injOn_Iio_minimalPeriod (by change L - (m + 1) < L; omega)
                (by change i₀ < L; omega) h2
            omega
          have hres := hstep_bwd dj hdj_not (by rwa [hfst_pow]) hprev
          rwa [hdj_prev] at hres
      have hfinal := hbwd (L - n) le_rfl
      rw [show L - (L - n) = n by omega, hn_eq] at hfinal
      exact hfinal
    · push Not at hbad
      -- Propagate forward from 0 up to n
      have hfwd : ∀ k : ℕ, k ≤ n → Agree ((M.rot ^ k) d).snd := by
        intro k hk
        induction k with
        | zero => simpa using ha1
        | succ k ih =>
          have hres := hstep_fwd ((M.rot ^ k) d) (hbad k (by omega))
            (by rwa [hfst_pow]) (ih (by omega))
          simpa [pow_succ', Perm.mul_apply] using hres
      have hfinal := hfwd n le_rfl
      rwa [hn_eq] at hfinal
  -- Walk induction using 2-vertex-connectivity (hence connectivity)
  have hwalk_all : ∀ v : V, Agree v ∧ ∀ u, G.Adj v u → Agree u := by
    intro v
    have hconn : G.Connected := hT.isVertexConnected_two.connected (by decide)
    obtain ⟨p⟩ := hconn d_out.fst v
    have hbase : Agree d_out.fst ∧ ∀ u, G.Adj d_out.fst u → Agree u := by
      have h0 : Agree d_out.fst := ⟨hfst_c.symm, hfst_r.symm⟩
      have h1 : Agree d_out.snd := ⟨hsnd_c.symm, hsnd_r.symm⟩
      exact ⟨h0, hstar d_out h0 h1⟩
    have hind : ∀ {a b : V} (q : G.Walk a b),
        (Agree a ∧ ∀ u, G.Adj a u → Agree u) → (Agree b ∧ ∀ u, G.Adj b u → Agree u) := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons a b c hab q ih =>
        intro ⟨ha, hanbr⟩
        apply ih
        have hb : Agree b := hanbr b hab
        exact ⟨hb, hstar ⟨(b, a), hab.symm⟩ hb ha⟩
    exact hind p hbase
  refine ⟨θ, w, hw, fun v ↦ (hwalk_all v).1, ?_⟩
  intro θ' w' hw' hagree z hz
  exact eq_of_diskMobius_eq_on_tangent_pair hw' hw
    (h1.r_pos d_out.fst) (h1.r_pos d_out.snd)
    (h1.norm_add_r_le_one d_out.fst) (h1.norm_add_r_le_one d_out.snd)
    (h1.tangent d_out.adj)
    ((hagree d_out.fst).1.symm.trans hfst_c.symm)
    ((hagree d_out.fst).2.symm.trans hfst_r.symm)
    ((hagree d_out.snd).1.symm.trans hsnd_c.symm)
    ((hagree d_out.snd).2.symm.trans hsnd_r.symm) z hz

/-- Base case (`Nat.card V = 3`): every `3`-vertex triangulation with boundary admits a developing
circle packing for any `s : V → [0, 1)`. -/
theorem exists_isDevelopingPacking_card_three {V : Type*} [Finite V] {G : SimpleGraph V}
    (M : PlanarMap G) (d_out : G.Dart) (hT : IsTriangulationWithBoundary M d_out)
    (hcard : Nat.card V = 3) {s : V → ℝ} (hs : ∀ v, 0 ≤ s v ∧ s v < 1) :
    ∃ (c : V → ℂ) (r : V → ℝ), IsDevelopingPacking M d_out s c r := by
  classical
  let _ := Fintype.ofFinite V
  let _ : Finite G.Dart := M.finite_dart
  obtain ⟨m, hm3, hper, _, hc_inj, hc_adj, hsame⟩ :=
    M.exists_faceCycle_enum hT.isVertexConnected_two d_out
  have hm_le : m ≤ 3 := by
    have h1 := Fintype.card_le_of_injective _ hc_inj
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard] at h1
    exact h1
  have hm_eq : m = 3 := le_antisymm hm_le hm3
  subst hm_eq
  let v₀ : V := d_out.fst
  let v₁ : V := (M.facePerm d_out).fst
  let v₂ : V := ((M.facePerm ^ 2) d_out).fst
  have hv₁_eq : v₁ = d_out.snd := M.facePerm_fst d_out
  have hne01 : v₀ ≠ v₁ := fun h ↦ by
    have : (⟨0, by decide⟩ : Fin 3) = ⟨1, by decide⟩ := hc_inj (by simpa [v₀, v₁] using h)
    exact absurd this (by decide)
  have hne02 : v₀ ≠ v₂ := fun h ↦ by
    have : (⟨0, by decide⟩ : Fin 3) = ⟨2, by decide⟩ := hc_inj (by simpa [v₀, v₂] using h)
    exact absurd this (by decide)
  have hne12 : v₁ ≠ v₂ := fun h ↦ by
    have : (⟨1, by decide⟩ : Fin 3) = ⟨2, by decide⟩ := hc_inj (by simpa [v₁, v₂] using h)
    exact absurd this (by decide)
  have hsurj : ∀ v : V, v = v₀ ∨ v = v₁ ∨ v = v₂ := by
    have hbij : Function.Bijective (fun i : Fin 3 ↦ ((M.facePerm ^ i.1) d_out).fst) :=
      (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨hc_inj, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard]⟩
    intro v
    obtain ⟨⟨i, hi⟩, hvi⟩ := hbij.2 v
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · left; simpa [v₀] using hvi.symm
    · right; left; simpa [v₁] using hvi.symm
    · right; right; simpa [v₂] using hvi.symm
  -- Place v₀ and v₁ as the canonical tangent pair, and v₂ via existsUnique_third_disk
  set r₀ := canonPairRad (s v₀)
  set r₁ := canonPairRad (s v₁)
  have hr₀_pos : 0 < r₀ := canonPairRad_pos (hs v₀).1 (hs v₀).2
  have hr₁_pos : 0 < r₁ := canonPairRad_pos (hs v₁).1 (hs v₁).2
  have hr₀_le : r₀ ≤ 1 / 2 := canonPairRad_le_half (hs v₀).1
  have hr₁_le : r₁ ≤ 1 / 2 := canonPairRad_le_half (hs v₁).1
  have ha₀ : ‖(r₀ : ℂ)‖ + r₀ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]; linarith
  have ha₁ : ‖-(r₁ : ℂ)‖ + r₁ ≤ 1 := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hr₁_pos.le]; linarith
  have htan01 : dist (r₀ : ℂ) (-(r₁ : ℂ)) = r₀ + r₁ := by
    rw [dist_eq_norm, sub_neg_eq_add, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  obtain ⟨⟨c₂, r₂⟩, ⟨hr₂_pos, ha₂, hpar₂, ht02, ht12, hor012⟩, _⟩ :=
    existsUnique_third_disk hr₀_pos hr₁_pos ha₀ ha₁ htan01 (hs v₂).1 (hs v₂).2
  let c : V → ℂ := fun v ↦ if v = v₀ then (r₀ : ℂ) else if v = v₁ then -(r₁ : ℂ) else c₂
  let r : V → ℝ := fun v ↦ if v = v₀ then r₀ else if v = v₁ then r₁ else r₂
  have hc0 : c v₀ = (r₀ : ℂ) := by simp [c]
  have hc1 : c v₁ = -(r₁ : ℂ) := by simp [c, hne01.symm]
  have hc2 : c v₂ = c₂ := by simp [c, hne02.symm, hne12.symm]
  have hr0 : r v₀ = r₀ := by simp [r]
  have hr1 : r v₁ = r₁ := by simp [r, hne01.symm]
  have hr2 : r v₂ = r₂ := by simp [r, hne02.symm, hne12.symm]
  refine ⟨c, r, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    rcases hsurj v with rfl | rfl | rfl
    · rwa [hr0]
    · rwa [hr1]
    · rwa [hr2]
  · intro v
    rcases hsurj v with rfl | rfl | rfl
    · rwa [hc0, hr0]
    · rwa [hc1, hr1]
    · rwa [hc2, hr2]
  · intro v
    rcases hsurj v with rfl | rfl | rfl
    · rw [hc0, hr0]; exact diskParam_canonPair_pos (hs v₀).1 (hs v₀).2
    · rw [hc1, hr1]; exact diskParam_canonPair_neg (hs v₁).1 (hs v₁).2
    · rw [hc2, hr2]; exact hpar₂
  · intro u v hadj
    have huv : u ≠ v := hadj.ne
    rcases hsurj u with rfl | rfl | rfl <;> rcases hsurj v with rfl | rfl | rfl
    · exact absurd rfl huv
    · rw [hc0, hc1, hr0, hr1]; exact htan01
    · rw [hc0, hc2, hr0, hr2]; exact ht02
    · rw [hc1, hc0, hr1, hr0, _root_.dist_comm, add_comm]; exact htan01
    · exact absurd rfl huv
    · rw [hc1, hc2, hr1, hr2]; exact ht12
    · rw [hc2, hc0, hr2, hr0, _root_.dist_comm, add_comm]; exact ht02
    · rw [hc2, hc1, hr2, hr1, _root_.dist_comm, add_comm]; exact ht12
    · exact absurd rfl huv
  · intro d hinner
    -- Since only 3 vertices exist, d.symm not on d_out means d IS on d_out!
    have hd_out : M.SameFace d_out d := by
      have h0 : d_out.fst = v₀ ∧ d_out.snd = v₁ := ⟨rfl, hv₁_eq.symm⟩
      have h1 : (M.facePerm d_out).fst = v₁ ∧ (M.facePerm d_out).snd = v₂ :=
        ⟨rfl, by rw [← M.facePerm_fst]; rfl⟩
      have h2 : ((M.facePerm ^ 2) d_out).fst = v₂ ∧ ((M.facePerm ^ 2) d_out).snd = v₀ :=
        ⟨rfl, by
          rw [← M.facePerm_fst, ← Perm.mul_apply,
            show M.facePerm * M.facePerm ^ 2 = M.facePerm ^ 3 by rw [pow_succ' M.facePerm 2], hper]⟩
      have hneq_d : d.fst ≠ d.snd := d.adj.ne
      rcases hsurj d.fst with hf | hf | hf <;> rcases hsurj d.snd with hs' | hs' | hs'
      · exact absurd (hf.trans hs'.symm) hneq_d
      · have : d = d_out := Dart.ext _ _ (Prod.ext (hf.trans h0.1.symm) (hs'.trans h0.2.symm))
        exact this ▸ M.sameFace_refl d_out
      · exfalso; apply hinner
        have : d.symm = (M.facePerm ^ 2) d_out :=
          Dart.ext _ _ (Prod.ext (hs'.trans h2.1.symm) (hf.trans h2.2.symm))
        rw [this]
        exact M.sameFace_symm (hsame _ |>.mpr ⟨⟨2, by decide⟩, rfl⟩)
      · exfalso; apply hinner
        have : d.symm = d_out := Dart.ext _ _ (Prod.ext (hs'.trans h0.1.symm) (hf.trans h0.2.symm))
        rw [this]; exact M.sameFace_refl d_out
      · exact absurd (hf.trans hs'.symm) hneq_d
      · have : d = M.facePerm d_out :=
          Dart.ext _ _ (Prod.ext (hf.trans h1.1.symm) (hs'.trans h1.2.symm))
        rw [this]; exact hsame _ |>.mpr ⟨⟨1, by decide⟩, rfl⟩
      · have : d = (M.facePerm ^ 2) d_out :=
          Dart.ext _ _ (Prod.ext (hf.trans h2.1.symm) (hs'.trans h2.2.symm))
        rw [this]; exact hsame _ |>.mpr ⟨⟨2, by decide⟩, rfl⟩
      · exfalso; apply hinner
        have : d.symm = M.facePerm d_out :=
          Dart.ext _ _ (Prod.ext (hs'.trans h1.1.symm) (hf.trans h1.2.symm))
        rw [this]; exact M.sameFace_symm (hsame _ |>.mpr ⟨⟨1, by decide⟩, rfl⟩)
      · exact absurd (hf.trans hs'.symm) hneq_d
    obtain ⟨⟨i, hi⟩, hdi⟩ := (hsame d).mp hd_out
    have hrot_ne : (M.rot d).snd ≠ d.fst := by
      have := (M.rot d).adj.ne.symm; rwa [M.rot_fst] at this
    have hrot_ne2 : (M.rot d).snd ≠ d.snd := (inner_adj_rot_snd hT hinner).1.ne'
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · have hdf : d.fst = v₀ := by rw [← hdi]; rfl
      have hds : d.snd = v₁ := by rw [← hdi]; exact hv₁_eq.symm
      have hdr : (M.rot d).snd = v₂ := by
        rcases hsurj (M.rot d).snd with h | h | h
        · exact absurd (h.trans hdf.symm) hrot_ne
        · exact absurd (h.trans hds.symm) hrot_ne2
        · exact h
      rw [hdf, hds, hdr, hc0, hc1, hc2]; exact hor012
    · have hdf : d.fst = v₁ := by rw [← hdi]; rfl
      have hds : d.snd = v₂ := by rw [← hdi]; rw [← M.facePerm_fst]; rfl
      have hdr : (M.rot d).snd = v₀ := by
        rcases hsurj (M.rot d).snd with h | h | h
        · exact h
        · exact absurd (h.trans hdf.symm) hrot_ne
        · exact absurd (h.trans hds.symm) hrot_ne2
      rw [hdf, hds, hdr, hc0, hc1, hc2]
      exact (isPosOrientedTriple_cyc _ _ _).mp hor012
    · have hdf : d.fst = v₂ := by rw [← hdi]
      have hds : d.snd = v₀ := by
        rw [← hdi]
        change ((M.facePerm ^ 2) d_out).snd = v₀
        rw [← M.facePerm_fst, ← Perm.mul_apply,
          show M.facePerm * M.facePerm ^ 2 = M.facePerm ^ 3 by rw [pow_succ' M.facePerm 2], hper]
      have hdr : (M.rot d).snd = v₁ := by
        rcases hsurj (M.rot d).snd with h | h | h
        · exact absurd (h.trans hds.symm) hrot_ne2
        · exact h
        · exact absurd (h.trans hdf.symm) hrot_ne
      rw [hdf, hds, hdr, hc0, hc1, hc2]
      exact (isPosOrientedTriple_cyc _ _ _).mp ((isPosOrientedTriple_cyc _ _ _).mp hor012)

end DevelopingPacking

end PaperLib.CirclePacking
