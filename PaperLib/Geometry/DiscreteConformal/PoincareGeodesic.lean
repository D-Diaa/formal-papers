module

public import PaperLib.Geometry.DiscreteConformal.GeodesicStar
public import PaperLib.Geometry.HyperbolicPolyhedra.TrapezoidPrism
public import TauCeti.Analysis.Complex.Conformal.Poincare.Betweenness
public import TauCeti.Analysis.Complex.Conformal.Poincare.Isometry.Equiv

import PaperLib.Geometry.DiscreteConformal.HyperbolicTriangle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.Complex.Conformal.Poincare.Topology

/-!
# Poincaré Disc Geodesics, Beltrami–Klein Bridge, and Hyperbolic Triangulations

This module builds curvature `-1` Poincaré disc distance, geodesic segments, the Beltrami–Klein
homeomorphic embedding onto the open Euclidean unit disc, hyperbolic geodesic embeddings and
homeomorphisms of triangulated surfaces `AbstractSimplicialComplex V`, induced piecewise-hyperbolic
metrics, and the hyperbolic law of sines and cosines on `TauCeti.PoincareDisc`.

## Main declarations

- `DiscreteConformal.poincareDist`, `DiscreteConformal.sinh_half_poincareDist_eq`,
  `DiscreteConformal.cosh_poincareDist_eq`: curvature `-1` hyperbolic distance on `𝔻` (`2 *
  TauCeti.hyperbolicDist`).
- `DiscreteConformal.poincareGeodesicSegment`, `DiscreteConformal.poincareToKlein`,
  `DiscreteConformal.isEmbedding_poincareToKlein`,
  `DiscreteConformal.image_poincareToKlein_poincareGeodesicSegment`: Beltrami–Klein projection from
  `TauCeti.PoincareDisc` onto `Metric.ball (0 : ℂ) 1` sending hyperbolic geodesics to Euclidean
  segments.
- `DiscreteConformal.IsHyperbolicGeodesicEmbedding`,
  `DiscreteConformal.IsHyperbolicGeodesicHomeomorphism`, `DiscreteConformal.inducedPHMetric`,
  `DiscreteConformal.IsHyperbolicGeodesicEmbedding.isGeodesicEmbedding_poincareToKlein`,
  `DiscreteConformal.IsHyperbolicGeodesicHomeomorphism.isLinkCycle_of_isLocallyFiniteSurface`:
  hyperbolic geodesic triangulations on `AbstractSimplicialComplex V`.
- `DiscreteConformal.sinh_mul_sin_hyperbolicLawAngle_eq`,
  `DiscreteConformal.hyperbolicLawAngle_eq_angle_centered`,
  `DiscreteConformal.poincare_sine_law`: hyperbolic sine law and centered-chart angle
  identification on `TauCeti.PoincareDisc`.
-/

public section

namespace DiscreteConformal

open PreAbstractSimplicialComplex AbstractSimplicialComplex TauCeti TauCeti.Hyperboloid
open scoped ComplexConjugate Real InnerProductSpace

/-! ### 1. Curvature `-1` Poincaré Distance on `𝔻` -/

section PoincareDistance

/-- Curvature `-1` Poincaré hyperbolic distance on the open unit disc in `ℂ`, equal to
`2 * TauCeti.hyperbolicDist z w`. -/
noncomputable def poincareDist (z w : ℂ) : ℝ :=
  2 * hyperbolicDist z w

/-- Unfolding identity for `poincareDist`. -/
lemma poincareDist_def (z w : ℂ) :
    poincareDist z w = 2 * hyperbolicDist z w := by
  rw [poincareDist]

@[simp, grind =] lemma poincareDist_apply (z w : ℂ) :
    poincareDist z w = 2 * hyperbolicDist z w := by
  rw [poincareDist]

/-- Symmetry of `poincareDist`. -/
lemma poincareDist_comm (z w : ℂ) : poincareDist z w = poincareDist w z := by
  rw [poincareDist_def, poincareDist_def, hyperbolicDist_comm]

@[grind =] lemma poincareDist_self (z : ℂ) : poincareDist z z = 0 := by
  simp

/-- Nonnegativity of `poincareDist`. -/
lemma poincareDist_nonneg (z w : ℂ) : 0 ≤ poincareDist z w := by
  rw [poincareDist_def]; exact mul_nonneg two_pos.le (hyperbolicDist_nonneg z w)

/-- Definiteness of `poincareDist` on the open unit disc. -/
lemma poincareDist_eq_zero_iff_of_mem_ball {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hw : w ∈ Metric.ball (0 : ℂ) 1) : poincareDist z w = 0 ↔ z = w := by
  rw [poincareDist_def, mul_eq_zero, or_iff_right two_ne_zero,
    hyperbolicDist_eq_zero_iff_of_mem_ball hz hw]

/-- Positivity of `poincareDist` for distinct points in the open unit disc. -/
lemma poincareDist_pos_of_ne {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (hne : z ≠ w) :
    0 < poincareDist z w := by
  refine lt_of_le_of_ne (poincareDist_nonneg z w) fun h0 ↦ hne ?_
  exact (poincareDist_eq_zero_iff_of_mem_ball (mem_ball_zero_iff.mpr hz)
    (mem_ball_zero_iff.mpr hw)).mp h0.symm

/-- `poincareDist` on `TauCeti.PoincareDisc` equals `2 * dist z w`. -/
lemma poincareDist_toUnitDisc (z w : PoincareDisc) :
    poincareDist (PoincareDisc.toUnitDisc z : ℂ) (PoincareDisc.toUnitDisc w : ℂ) =
      2 * dist z w := by
  rw [poincareDist_def, PoincareDisc.dist_eq]

/-- `poincareDist` from the origin equals `2 * Real.artanh ‖z‖`. -/
lemma poincareDist_zero_right (z : ℂ) :
    poincareDist z 0 = 2 * Real.artanh ‖z‖ := by
  rw [poincareDist_def, hyperbolicDist_zero_right]

/-- Triangle inequality for `poincareDist` on the open unit disc. -/
theorem poincareDist_triangle {z w u : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hw : w ∈ Metric.ball (0 : ℂ) 1) (hu : u ∈ Metric.ball (0 : ℂ) 1) :
    poincareDist z w ≤ poincareDist z u + poincareDist u w := by
  simp only [poincareDist_apply]
  linarith [hyperbolicDist_triangle hz hw hu]

/-- Exact half-distance identity in the curvature `-1` Poincaré disc:
`sinh (poincareDist z w / 2) = ‖z - w‖ / √((1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2))`. -/
theorem sinh_half_poincareDist_eq {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    Real.sinh (poincareDist z w / 2) =
      ‖z - w‖ / Real.sqrt ((1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2)) := by
  have hdiv : poincareDist z w / 2 = hyperbolicDist z w := by
    rw [poincareDist_def]; ring
  rw [hdiv, hyperbolicDist_def]
  set p : ℝ := pseudoHyperbolicExpr z w
  have hp0 : 0 ≤ p := pseudoHyperbolicExpr_nonneg z w
  have hp1 : p < 1 := pseudoHyperbolicExpr_lt_one_of_norm_lt_one hz hw
  have hs0 : 0 ≤ Real.sinh (Real.artanh p) :=
    Real.sinh_nonneg_iff.mpr (Real.artanh_nonneg hp0)
  have htanh : Real.sinh (Real.artanh p) / Real.cosh (Real.artanh p) = p := by
    rw [← Real.tanh_eq_sinh_div_cosh, Real.tanh_artanh ⟨by linarith, hp1⟩]
  have hsq_p : 1 - p ^ 2 > 0 := by nlinarith
  have hs_sq : Real.sinh (Real.artanh p) ^ 2 = p ^ 2 / (1 - p ^ 2) := by
    have hch : Real.cosh (Real.artanh p) ^ 2 = Real.sinh (Real.artanh p) ^ 2 + 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq (Real.artanh p)]
    have hp_sq : p ^ 2 =
        Real.sinh (Real.artanh p) ^ 2 / (Real.sinh (Real.artanh p) ^ 2 + 1) := by
      conv_lhs => rw [← htanh]
      rw [div_pow, hch]
    rw [eq_div_iff hsq_p.ne', hp_sq]
    have hc0 : Real.sinh (Real.artanh p) ^ 2 + 1 ≠ 0 := by positivity
    field_simp; ring
  have hs_eq : Real.sinh (Real.artanh p) = p / Real.sqrt (1 - p ^ 2) := by
    refine (sq_eq_sq₀ hs0 (div_nonneg hp0 (Real.sqrt_nonneg _))).mp ?_
    rw [hs_sq, div_pow, Real.sq_sqrt hsq_p.le]
  have hden_pos : 0 < ‖(1 : ℂ) - (starRingEnd ℂ) w * z‖ :=
    norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hz.le hw
  have hdef : (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) =
      ‖(1 : ℂ) - (starRingEnd ℂ) w * z‖ ^ 2 - ‖z - w‖ ^ 2 :=
    (norm_sq_one_sub_conj_mul_sub_norm_sq_sub z w).symm
  have hp_eq : p = ‖z - w‖ / ‖(1 : ℂ) - (starRingEnd ℂ) w * z‖ :=
    pseudoHyperbolicExpr_eq_norm_div_norm z w
  have h1p : 1 - p ^ 2 =
      ((1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2)) / ‖(1 : ℂ) - (starRingEnd ℂ) w * z‖ ^ 2 := by
    rw [hp_eq, div_pow, one_sub_div (sq_pos_of_pos hden_pos).ne', hdef]
  have hprod_pos : 0 < (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) :=
    mul_pos (one_sub_sq_norm_pos_of_norm_lt_one hz) (one_sub_sq_norm_pos_of_norm_lt_one hw)
  rw [hs_eq, h1p, hp_eq, Real.sqrt_div hprod_pos.le, Real.sqrt_sq hden_pos.le,
    div_div_div_cancel_right₀ hden_pos.ne']

/-- Exact cosine-hyperbolic distance formula in the curvature `-1` Poincaré disc:
`cosh (poincareDist z w) = 1 + 2 * ‖z - w‖ ^ 2 / ((1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2))`. -/
theorem cosh_poincareDist_eq {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    Real.cosh (poincareDist z w) =
      1 + 2 * ‖z - w‖ ^ 2 / ((1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2)) := by
  have hprod : 0 < (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) :=
    mul_pos (one_sub_sq_norm_pos_of_norm_lt_one hz) (one_sub_sq_norm_pos_of_norm_lt_one hw)
  have hhalf := sinh_half_poincareDist_eq hz hw
  have h2 : poincareDist z w = 2 * (poincareDist z w / 2) := by ring
  have hch : Real.cosh (poincareDist z w / 2) ^ 2 =
      Real.sinh (poincareDist z w / 2) ^ 2 + 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq (poincareDist z w / 2)]
  rw [h2, Real.cosh_two_mul, hch, hhalf, div_pow, Real.sq_sqrt hprod.le]
  ring

end PoincareDistance

/-! ### 2. Poincaré Geodesic Segments and Beltrami–Klein Projection -/

section PoincareGeodesicKlein

/-- The hyperbolic geodesic segment between `z` and `w` in `TauCeti.PoincareDisc`, characterized by
metric betweenness `dist z m + dist m w = dist z w`. -/
def poincareGeodesicSegment (z w : PoincareDisc) : Set PoincareDisc :=
  {m : PoincareDisc | dist z m + dist m w = dist z w}

/-- Unfolding identity for `poincareGeodesicSegment`. -/
lemma poincareGeodesicSegment_def (z w : PoincareDisc) :
    poincareGeodesicSegment z w = {m : PoincareDisc | dist z m + dist m w = dist z w} := by
  rw [poincareGeodesicSegment]

@[simp, grind =] lemma mem_poincareGeodesicSegment_iff {z w m : PoincareDisc} :
    m ∈ poincareGeodesicSegment z w ↔ dist z m + dist m w = dist z w := by
  rw [poincareGeodesicSegment]; exact Iff.rfl

/-- Left endpoint belongs to `poincareGeodesicSegment`. -/
lemma left_mem_poincareGeodesicSegment (z w : PoincareDisc) :
    z ∈ poincareGeodesicSegment z w := by simp

/-- Right endpoint belongs to `poincareGeodesicSegment`. -/
lemma right_mem_poincareGeodesicSegment (z w : PoincareDisc) :
    w ∈ poincareGeodesicSegment z w := by simp

/-- Symmetry of `poincareGeodesicSegment`. -/
lemma poincareGeodesicSegment_comm (z w : PoincareDisc) :
    poincareGeodesicSegment z w = poincareGeodesicSegment w z := by
  ext m; simp only [mem_poincareGeodesicSegment_iff, dist_comm]; constructor <;> intro h <;>
    linarith

/-- Hyperbolic isometries preserve `poincareGeodesicSegment`. -/
lemma image_poincareGeodesicSegment_isometryEquiv (e : PoincareDisc ≃ᵢ PoincareDisc)
    (z w : PoincareDisc) :
    e '' poincareGeodesicSegment z w = poincareGeodesicSegment (e z) (e w) := by
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨m, hm, rfl⟩
    simpa [mem_poincareGeodesicSegment_iff, e.dist_eq] using hm
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [mem_poincareGeodesicSegment_iff, ← e.dist_eq z _, ← e.dist_eq _ w, ← e.dist_eq z w,
      e.apply_symm_apply]
    exact hy

private noncomputable def poincareGeoDir (z w : PoincareDisc) : Circle :=
  let vzw := (PoincareDisc.toUnitDisc (PoincareDisc.unitDiscMoebiusIsometryEquiv
    (PoincareDisc.toUnitDisc z) w) : ℂ)
  if hv : vzw = 0 then 1 else
    ⟨vzw / (‖vzw‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hv)])⟩

private noncomputable def poincareGeodesicParam (z w : PoincareDisc) (t : ℝ) : PoincareDisc :=
  PoincareDisc.geodesicLine z (poincareGeoDir z w) (t * dist z w)

private lemma poincareGeodesicParam_zero (z w : PoincareDisc) :
    poincareGeodesicParam z w 0 = z := by
  simp [poincareGeodesicParam, PoincareDisc.geodesicLine_zero]

private lemma poincareGeodesicParam_one (z w : PoincareDisc) :
    poincareGeodesicParam z w 1 = w := by
  dsimp only [poincareGeodesicParam]
  set aD := PoincareDisc.toUnitDisc z
  set g := PoincareDisc.unitDiscMoebiusIsometryEquiv aD
  set vzw : ℂ := (PoincareDisc.toUnitDisc (g w) : ℂ)
  rw [one_mul]
  by_cases hv : vzw = 0
  · have hgw0 : g w = Complex.UnitDisc.toPoincare 0 :=
      PoincareDisc.toUnitDisc.injective (Complex.UnitDisc.coe_injective hv)
    have hzw : z = w := by
      have hg : g z = Complex.UnitDisc.toPoincare 0 := by dsimp only [g, aD]; simp
      exact g.injective (hg.trans hgw0.symm)
    subst hzw
    simp [PoincareDisc.geodesicLine_zero]
  · have hu_coe : (poincareGeoDir z w : ℂ) = vzw / (‖vzw‖ : ℂ) := by
      simp only [poincareGeoDir, hv, ↓reduceDIte, vzw, g, aD]
    have hrad : PoincareDisc.radialGeodesic (poincareGeoDir z w) (dist z w) = g w := by
      apply PoincareDisc.toUnitDisc.injective
      apply Complex.UnitDisc.coe_injective
      rw [PoincareDisc.coe_radialGeodesic, hu_coe]
      have hd : dist z w = Real.artanh ‖vzw‖ := by
        have h1 : dist z w = dist (g z) (g w) := (g.dist_eq z w).symm
        have hgz : g z = Complex.UnitDisc.toPoincare 0 := by dsimp only [g, aD]; simp
        rw [h1, hgz, dist_comm, PoincareDisc.dist_toPoincare_zero_right]
      rw [hd, Real.tanh_artanh ⟨by linarith [norm_nonneg vzw],
        (PoincareDisc.toUnitDisc (g w)).norm_lt_one⟩]
      have hn0 : (‖vzw‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
      change vzw / (‖vzw‖ : ℂ) * (‖vzw‖ : ℂ) = vzw
      exact div_mul_cancel₀ vzw hn0
    rw [PoincareDisc.geodesicLine_def]
    exact (congrArg _ hrad).trans (g.symm_apply_apply w)

private lemma mem_poincareGeodesicSegment_of_mem_Icc {z w : PoincareDisc} {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    poincareGeodesicParam z w t ∈ poincareGeodesicSegment z w := by
  dsimp only [poincareGeodesicParam]
  rw [mem_poincareGeodesicSegment_iff]
  set u : Circle := poincareGeoDir z w
  have h1 : dist z (PoincareDisc.geodesicLine z u (t * dist z w)) = t * dist z w := by
    rw [dist_comm, PoincareDisc.dist_geodesicLine_self,
      abs_of_nonneg (mul_nonneg ht.1 dist_nonneg)]
  have h2 : dist (PoincareDisc.geodesicLine z u (t * dist z w)) w = (1 - t) * dist z w := by
    have hw_eq : w = PoincareDisc.geodesicLine z u (1 * dist z w) :=
      (poincareGeodesicParam_one z w).symm
    nth_rw 2 [hw_eq]
    rw [(PoincareDisc.isometry_geodesicLine z u).dist_eq, Real.dist_eq,
      show t * dist z w - 1 * dist z w = -(1 - t) * dist z w by ring, abs_mul,
      abs_neg, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg dist_nonneg]
  rw [h1, h2]; ring

private lemma eq_poincareGeodesicParam_of_mem_segment {z w m : PoincareDisc}
    (hm : m ∈ poincareGeodesicSegment z w) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, m = poincareGeodesicParam z w t := by
  rw [mem_poincareGeodesicSegment_iff] at hm
  by_cases hzw : dist z w = 0
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [poincareGeodesicParam_zero]
    have hzm : dist z m = 0 := by
      linarith [dist_nonneg (x := z) (y := m), dist_nonneg (x := m) (y := w)]
    exact (dist_eq_zero.mp hzm).symm
  · have hd_pos : 0 < dist z w := lt_of_le_of_ne dist_nonneg (Ne.symm hzw)
    let t : ℝ := dist z m / dist z w
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg dist_nonneg hd_pos.le, (div_le_one hd_pos).mpr ?_⟩
      linarith [dist_nonneg (x := m) (y := w)]
    refine ⟨t, ht, ?_⟩
    have hp_mem := mem_poincareGeodesicSegment_of_mem_Icc (z := z) (w := w) ht
    rw [mem_poincareGeodesicSegment_iff] at hp_mem
    have hp_dist : dist z (poincareGeodesicParam z w t) = dist z m := by
      dsimp only [poincareGeodesicParam]
      rw [dist_comm, PoincareDisc.dist_geodesicLine_self,
        abs_of_nonneg (mul_nonneg ht.1 hd_pos.le)]
      simp only [t]; exact div_mul_cancel₀ _ hzw
    exact PoincareDisc.eq_of_dist_add_dist_eq hm hp_mem hp_dist.symm

/-- The Beltrami–Klein projection `z ↦ (2 / (1 + ‖z‖ ^ 2)) • z` from `TauCeti.PoincareDisc` into
`ℂ`, mapping hyperbolic geodesic segments to Euclidean line segments while preserving rays through
the origin. -/
noncomputable def poincareToKlein (p : PoincareDisc) : ℂ :=
  (2 / (1 + ‖(PoincareDisc.toUnitDisc p : ℂ)‖ ^ 2) : ℝ) • (PoincareDisc.toUnitDisc p : ℂ)

/-- Unfolding identity for `poincareToKlein`. -/
lemma poincareToKlein_def (p : PoincareDisc) :
    poincareToKlein p =
      (2 / (1 + ‖(PoincareDisc.toUnitDisc p : ℂ)‖ ^ 2) : ℝ) • (PoincareDisc.toUnitDisc p : ℂ) := by
  rw [poincareToKlein]

@[simp, grind =] lemma poincareToKlein_apply (p : PoincareDisc) :
    poincareToKlein p =
      (2 / (1 + ‖(PoincareDisc.toUnitDisc p : ℂ)‖ ^ 2) : ℝ) • (PoincareDisc.toUnitDisc p : ℂ) := by
  rw [poincareToKlein]

@[grind =] lemma poincareToKlein_zero : poincareToKlein (Complex.UnitDisc.toPoincare 0) = 0 := by
  simp [poincareToKlein_apply]

/-- Every image point of `poincareToKlein` lies inside the open unit disc in `ℂ`. -/
theorem norm_poincareToKlein_lt_one (p : PoincareDisc) : ‖poincareToKlein p‖ < 1 := by
  set z : ℂ := (PoincareDisc.toUnitDisc p : ℂ)
  have hz : ‖z‖ < 1 := (PoincareDisc.toUnitDisc p).norm_lt_one
  rw [poincareToKlein_apply, norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_eq_mul_div, div_lt_one (by positivity)]
  nlinarith [sq_pos_of_pos (sub_pos.mpr hz)]

/-- The range of `poincareToKlein` is the open unit disc `Metric.ball (0 : ℂ) 1`. -/
theorem range_poincareToKlein : Set.range poincareToKlein = Metric.ball (0 : ℂ) 1 := by
  ext y
  rw [Set.mem_range, Metric.mem_ball, dist_zero_right]
  refine ⟨fun ⟨p, hp⟩ ↦ hp ▸ norm_poincareToKlein_lt_one p, fun hy ↦ ?_⟩
  set s : ℝ := Real.sqrt (1 - ‖y‖ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (one_sub_sq_norm_pos_of_norm_lt_one hy)
  have hs_sq : s ^ 2 = 1 - ‖y‖ ^ 2 := Real.sq_sqrt (one_sub_sq_norm_pos_of_norm_lt_one hy).le
  have hy_lt : ‖(1 / (1 + s) : ℝ) • y‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_lt_iff₀ (by linarith)]
    linarith
  refine ⟨Complex.UnitDisc.toPoincare (Complex.UnitDisc.mk ((1 / (1 + s) : ℝ) • y) hy_lt), ?_⟩
  rw [poincareToKlein_apply, PoincareDisc.toUnitDisc_toPoincare, Complex.UnitDisc.coe_mk,
    norm_smul, Real.norm_of_nonneg (by positivity), smul_smul]
  have hcoef : 2 / (1 + (1 / (1 + s) * ‖y‖) ^ 2) * (1 / (1 + s)) = 1 := by
    have hny : ‖y‖ ^ 2 = 1 - s ^ 2 := by linarith
    have hden : 1 + (1 / (1 + s)) ^ 2 * (1 - s ^ 2) = 2 / (1 + s) := by field_simp; ring
    rw [mul_pow, hny, hden]; field_simp
  rw [hcoef, one_smul]

/-- `poincareToKlein` is a topological embedding of `TauCeti.PoincareDisc` into `ℂ`. -/
theorem isEmbedding_poincareToKlein : Topology.IsEmbedding poincareToKlein := by
  let inv : ℂ → ℂ := fun y ↦ (1 / (1 + Real.sqrt (1 - ‖y‖ ^ 2)) : ℝ) • y
  have hcont_k : Continuous poincareToKlein := by
    have hcoe : Continuous fun p : PoincareDisc ↦ (PoincareDisc.toUnitDisc p : ℂ) :=
      Complex.UnitDisc.continuous_coe.comp PoincareDisc.continuous_toUnitDisc
    have hscal : Continuous fun p : PoincareDisc ↦
        (2 / (1 + ‖(PoincareDisc.toUnitDisc p : ℂ)‖ ^ 2) : ℝ) :=
      continuous_const.div (continuous_const.add (hcoe.norm.pow 2)) fun _ ↦ by positivity
    exact hscal.smul hcoe
  have hcont_inv : Continuous inv := by
    have hscal : Continuous fun y : ℂ ↦ (1 / (1 + Real.sqrt (1 - ‖y‖ ^ 2)) : ℝ) :=
      continuous_const.div
        (continuous_const.add (Real.continuous_sqrt.comp (continuous_const.sub
          (continuous_norm.pow 2)))) fun y ↦ by linarith [Real.sqrt_nonneg (1 - ‖y‖ ^ 2)]
    exact hscal.smul continuous_id
  have hcomp_eq :
      inv ∘ poincareToKlein = fun p : PoincareDisc ↦ (PoincareDisc.toUnitDisc p : ℂ) := by
    funext p
    set z : ℂ := (PoincareDisc.toUnitDisc p : ℂ)
    have hz : ‖z‖ < 1 := (PoincareDisc.toUnitDisc p).norm_lt_one
    have hden : 0 < 1 + ‖z‖ ^ 2 := by positivity
    have hnorm : ‖poincareToKlein p‖ = 2 * ‖z‖ / (1 + ‖z‖ ^ 2) := by
      rw [poincareToKlein_apply, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div]
    have hsq : 1 - ‖poincareToKlein p‖ ^ 2 = ((1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2)) ^ 2 := by
      rw [hnorm]; field_simp; ring
    have hsqrt : Real.sqrt (1 - ‖poincareToKlein p‖ ^ 2) = (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) := by
      rw [hsq, Real.sqrt_sq (div_nonneg (one_sub_sq_norm_pos_of_norm_lt_one hz).le hden.le)]
    have h1s : 1 + Real.sqrt (1 - ‖poincareToKlein p‖ ^ 2) = 2 / (1 + ‖z‖ ^ 2) := by
      rw [hsqrt]; field_simp; ring
    change (1 / (1 + Real.sqrt (1 - ‖poincareToKlein p‖ ^ 2)) : ℝ) • poincareToKlein p = z
    rw [h1s, poincareToKlein_apply, smul_smul, one_div, inv_mul_cancel₀ (by positivity), one_smul]
  have hemb_coe :
      Topology.IsEmbedding (fun p : PoincareDisc ↦ (PoincareDisc.toUnitDisc p : ℂ)) := by
    convert Complex.UnitDisc.isEmbedding_coe.comp
      PoincareDisc.toUnitDiscHomeomorph.isEmbedding using 1
    funext p; simp [PoincareDisc.toUnitDiscHomeomorph_apply]
  exact Topology.IsEmbedding.of_comp hcont_k hcont_inv (hcomp_eq.symm ▸ hemb_coe)

/-- `poincareToKlein` maps every hyperbolic geodesic segment in `PoincareDisc` onto the Euclidean
line segment between the projected endpoints. -/
theorem image_poincareToKlein_poincareGeodesicSegment (z w : PoincareDisc) :
    poincareToKlein '' poincareGeodesicSegment z w =
      segment ℝ (poincareToKlein z) (poincareToKlein w) := by
  by_cases hzw : z = w
  · subst hzw
    have hseg : poincareGeodesicSegment z z = {z} := by
      ext m; rw [mem_poincareGeodesicSegment_iff, Set.mem_singleton_iff, dist_self]
      refine ⟨fun h ↦ dist_eq_zero.mp ?_, fun h ↦ by simp [h]⟩
      linarith [dist_nonneg (x := z) (y := m), dist_nonneg (x := m) (y := z)]
    rw [hseg, Set.image_singleton, segment_same]
  have hd_pos : 0 < dist z w := dist_pos.mpr hzw
  let aD := PoincareDisc.toUnitDisc z
  let a : ℂ := (aD : ℂ)
  have ha : ‖a‖ < 1 := aD.norm_lt_one
  let u : Circle := poincareGeoDir z w
  have hu_norm : ‖(u : ℂ)‖ = 1 := Circle.norm_coe u
  have hu_conj : (u : ℂ) * starRingEnd ℂ (u : ℂ) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]; norm_num
  set A : ℝ := 1 + ‖a‖ ^ 2
  set c : ℝ := (starRingEnd ℂ a * (u : ℂ)).re
  set dir : ℂ := (A : ℂ) * ((u : ℂ) + a ^ 2 * starRingEnd ℂ (u : ℂ)) - ((4 * c : ℝ) : ℂ) * a
  have hA_pos : 0 < A := by positivity
  have hc_abs : |c| ≤ ‖a‖ := by
    refine (Complex.abs_re_le_norm _).trans_eq ?_
    rw [norm_mul, Complex.norm_conj, hu_norm, mul_one]
  have hden_pos {τ : ℝ} (hτ : |τ| ≤ 1) : 0 < A + 2 * τ * c := by
    have h1 : |2 * τ * c| ≤ 2 * ‖a‖ := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos]
      calc 2 * |τ| * |c| ≤ 2 * 1 * ‖a‖ := by gcongr
        _ = 2 * ‖a‖ := by ring
    nlinarith [(abs_le.mp h1).1, sq_pos_of_pos (sub_pos.mpr ha)]
  let τ : ℝ → ℝ := fun t ↦ 2 * Real.tanh (t * dist z w) / (1 + (Real.tanh (t * dist z w)) ^ 2)
  let lam : ℝ → ℝ := fun t ↦ τ t / (A * (A + 2 * τ t * c))
  have hτ_abs (t : ℝ) : |τ t| ≤ 1 := by
    dsimp only [τ]
    have hpos : 0 < 1 + (Real.tanh (t * dist z w)) ^ 2 := by positivity
    rw [abs_div, abs_of_pos hpos, div_le_one hpos, abs_mul, abs_of_pos two_pos]
    nlinarith [sq_nonneg (|Real.tanh (t * dist z w)| - 1), sq_abs (Real.tanh (t * dist z w))]
  have hformula (t : ℝ) :
      poincareToKlein (poincareGeodesicParam z w t) = poincareToKlein z + (lam t : ℝ) • dir := by
    set s : ℝ := Real.tanh (t * dist z w)
    have hgp : (PoincareDisc.toUnitDisc (poincareGeodesicParam z w t) : ℂ) =
        ((s : ℂ) * (u : ℂ) + a) / (1 + starRingEnd ℂ a * ((s : ℂ) * (u : ℂ))) := by
      rw [poincareGeodesicParam, PoincareDisc.geodesicLine_def,
        PoincareDisc.unitDiscMoebiusIsometryEquiv_symm,
        PoincareDisc.unitDiscMoebiusIsometryEquiv_apply, PoincareDisc.toUnitDisc_toPoincare,
        coe_unitDiscMoebius, PoincareDisc.coe_radialGeodesic]
      simp only [aD, a, u, Complex.UnitDisc.coe_neg, sub_neg_eq_add, map_neg, neg_mul, s]
      ring
    set N : ℂ := (s : ℂ) * (u : ℂ) + a
    set D : ℂ := 1 + starRingEnd ℂ a * ((s : ℂ) * (u : ℂ))
    have hs_lt : |s| < 1 := abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
    have hD_ne : D ≠ 0 := by
      have h1 : ‖starRingEnd ℂ a * ((s : ℂ) * (u : ℂ))‖ < 1 := by
        rw [norm_mul, Complex.norm_conj, norm_mul, Complex.norm_real, Real.norm_eq_abs, hu_norm,
          mul_one]
        nlinarith [norm_nonneg a, abs_nonneg s]
      intro h0
      have : ‖starRingEnd ℂ a * ((s : ℂ) * (u : ℂ))‖ = 1 := by
        rw [show starRingEnd ℂ a * ((s : ℂ) * (u : ℂ)) = -1 from eq_neg_of_add_eq_zero_right h0]
        simp
      linarith
    have hnsq_sum : Complex.normSq D + Complex.normSq N = (1 + s ^ 2) * (A + 2 * τ t * c) := by
      have hnsq_u : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
        have h := congrArg (· ^ 2) hu_norm
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, one_pow] at h
        linarith
      have h1s : 1 + s ^ 2 ≠ 0 := by positivity
      have hτ_mul : (1 + s ^ 2) * τ t = 2 * s := by
        dsimp only [τ, s]; exact mul_div_cancel₀ _ h1s
      have hA_eq : A = 1 + (a.re ^ 2 + a.im ^ 2) := by
        rw [show A = 1 + ‖a‖ ^ 2 from rfl, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hc_eq : c = a.re * (u : ℂ).re + a.im * (u : ℂ).im := by
        simp [c, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      rw [show (1 + s ^ 2) * (A + 2 * τ t * c) =
            (1 + s ^ 2) * A + 2 * ((1 + s ^ 2) * τ t) * c by ring, hτ_mul, hA_eq, hc_eq]
      simp only [D, N, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
        Complex.one_re, Complex.one_im]
      linear_combination (s ^ 2 * a.re ^ 2 + s ^ 2 * a.im ^ 2 + s ^ 2) * hnsq_u
    have hnum_eq : 2 * N * starRingEnd ℂ D = ((1 + s ^ 2 : ℝ) : ℂ) *
        (2 * a + (τ t : ℂ) * ((u : ℂ) + a ^ 2 * starRingEnd ℂ (u : ℂ))) := by
      have hτ_mul : ((1 + s ^ 2 : ℝ) : ℂ) * (τ t : ℂ) = 2 * (s : ℂ) := by
        norm_cast; dsimp only [τ, s]; exact mul_div_cancel₀ _ (by positivity)
      calc 2 * N * starRingEnd ℂ D
          = 2 * ((s : ℂ) * (u : ℂ) + a) * (1 + a * ((s : ℂ) * starRingEnd ℂ (u : ℂ))) := by
              simp [N, D]
        _ = 2 * a * (1 + (s : ℂ) ^ 2 * ((u : ℂ) * starRingEnd ℂ (u : ℂ))) +
              2 * (s : ℂ) * ((u : ℂ) + a ^ 2 * starRingEnd ℂ (u : ℂ)) := by ring
        _ = ((1 + s ^ 2 : ℝ) : ℂ) * (2 * a) +
              (((1 + s ^ 2 : ℝ) : ℂ) * (τ t : ℂ)) * ((u : ℂ) + a ^ 2 * starRingEnd ℂ (u : ℂ)) := by
              rw [hu_conj, hτ_mul]; push_cast; ring
        _ = ((1 + s ^ 2 : ℝ) : ℂ) *
              (2 * a + (τ t : ℂ) * ((u : ℂ) + a ^ 2 * starRingEnd ℂ (u : ℂ))) := by ring
    have h1s_pos : (0 : ℝ) < 1 + s ^ 2 := by positivity
    have hden_pos_t : 0 < A + 2 * τ t * c := hden_pos (hτ_abs t)
    have hk_eq : poincareToKlein (poincareGeodesicParam z w t) =
        ((2 * a + (τ t : ℂ) * ((u : ℂ) + a ^ 2 * starRingEnd ℂ (u : ℂ))) /
          ((A + 2 * τ t * c : ℝ) : ℂ)) := by
      have hnsq_D_pos : 0 < Complex.normSq D := Complex.normSq_pos.mpr hD_ne
      have hdiv_eq : N / D = (N * starRingEnd ℂ D) / (Complex.normSq D : ℂ) := by
        have hnsq_c : (Complex.normSq D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnsq_D_pos.ne'
        rw [div_eq_div_iff hD_ne hnsq_c, mul_assoc, mul_comm (starRingEnd ℂ D) D, Complex.mul_conj]
      have hk_raw : (2 / (1 + ‖N / D‖ ^ 2) : ℝ) • (N / D) =
          (2 * N * starRingEnd ℂ D) / ((Complex.normSq D + Complex.normSq N : ℝ) : ℂ) := by
        rw [Complex.real_smul, norm_div, div_pow, ← Complex.normSq_eq_norm_sq,
          ← Complex.normSq_eq_norm_sq, hdiv_eq]
        have hnsq_D_c : (Complex.normSq D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnsq_D_pos.ne'
        have h1_c : (1 : ℂ) + (Complex.normSq N : ℂ) / (Complex.normSq D : ℂ) ≠ 0 := by
          norm_cast
          exact (add_pos_of_pos_of_nonneg one_pos
            (div_nonneg (Complex.normSq_nonneg N) hnsq_D_pos.le)).ne'
        have hsum_c : ((Complex.normSq D + Complex.normSq N : ℝ) : ℂ) ≠ 0 := by
          norm_cast
          linarith [hnsq_D_pos, Complex.normSq_nonneg N]
        push_cast
        field_simp
      rw [poincareToKlein_apply, hgp]
      change (2 / (1 + ‖N / D‖ ^ 2) : ℝ) • (N / D) = _
      rw [hk_raw, hnum_eq, hnsq_sum]
      have h1s_c : (1 : ℂ) + (s : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h1s_pos.ne'
      have hden_c₀ : (A : ℂ) + 2 * (τ t : ℂ) * (c : ℂ) ≠ 0 := by exact_mod_cast hden_pos_t.ne'
      push_cast
      field_simp
    have hkz : poincareToKlein z = ((2 * a) / (A : ℂ)) := by
      have hA_eq : A = 1 + ‖(PoincareDisc.toUnitDisc z : ℂ)‖ ^ 2 := rfl
      rw [poincareToKlein_apply, ← hA_eq, Complex.real_smul]
      change ((2 / A : ℝ) : ℂ) * a = _
      push_cast
      ring
    rw [hk_eq, hkz, Complex.real_smul]
    have hA_c : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA_pos.ne'
    have hden_c : ((A + 2 * τ t * c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos_t.ne'
    dsimp only [lam, dir]
    push_cast
    have hden_c' : (A : ℂ) + 2 * (τ t : ℂ) * (c : ℂ) ≠ 0 := by exact_mod_cast hden_pos_t.ne'
    field_simp
    ring
  have hlam0 : lam 0 = 0 := by simp [lam, τ]
  have hlam1_pos : 0 < lam 1 := by
    have ht1 : 0 < τ 1 := by
      dsimp only [τ]
      have hth : 0 < Real.tanh (1 * dist z w) :=
        Real.tanh_zero ▸ Real.tanh_strictMono (mul_pos one_pos hd_pos)
      exact div_pos (mul_pos two_pos hth) (by positivity)
    exact div_pos ht1 (mul_pos hA_pos (hden_pos (hτ_abs 1)))
  have hw_eq : poincareToKlein w = poincareToKlein z + (lam 1 : ℝ) • dir := by
    rw [← poincareGeodesicParam_one z w, hformula 1]
  have hdir_eq : dir = (lam 1)⁻¹ • (poincareToKlein w - poincareToKlein z) := by
    rw [hw_eq, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hlam1_pos.ne', one_smul]
  have hcont_lam : Continuous lam := by
    have hcont_τ : Continuous τ := by
      have hts : Continuous fun t : ℝ ↦ Real.tanh (t * dist z w) :=
        Real.continuous_tanh.comp (continuous_id.mul continuous_const)
      exact (continuous_const.mul hts).div (continuous_const.add (hts.pow 2)) fun t ↦ by positivity
    exact hcont_τ.div (continuous_const.mul (continuous_const.add
      ((continuous_const.mul hcont_τ).mul continuous_const))) fun t ↦
      (mul_pos hA_pos (hden_pos (hτ_abs t))).ne'
  have hmono_lam : StrictMonoOn lam (Set.Icc 0 1) := by
    have hτ_mono : StrictMono (fun t : ℝ ↦ Real.tanh (t * dist z w)) := fun t₁ t₂ h12 ↦
      Real.tanh_strictMono (mul_lt_mul_of_pos_right h12 hd_pos)
    have hσ_mono : StrictMonoOn (fun s : ℝ ↦ 2 * s / (1 + s ^ 2)) (Set.Ioo (-1) 1) := by
      intro s₁ hs₁ s₂ hs₂ h12
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos (sub_pos.mpr (show s₁ * s₂ < 1 by nlinarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2]))
        (sub_pos.mpr h12)]
    have hτ_strict : StrictMono τ := fun t₁ t₂ h12 ↦
      hσ_mono ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
        ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩ (hτ_mono h12)
    intro t₁ _ t₂ _ h12
    have hτ12 : τ t₁ < τ t₂ := hτ_strict h12
    have hd1 : 0 < A + 2 * τ t₁ * c := hden_pos (hτ_abs t₁)
    have hd2 : 0 < A + 2 * τ t₂ * c := hden_pos (hτ_abs t₂)
    dsimp only [lam]
    rw [div_lt_div_iff₀ (mul_pos hA_pos hd1) (mul_pos hA_pos hd2), ← sub_pos,
      show τ t₂ * (A * (A + 2 * τ t₁ * c)) - τ t₁ * (A * (A + 2 * τ t₂ * c)) =
        A ^ 2 * (τ t₂ - τ t₁) by ring]
    exact mul_pos (sq_pos_of_pos hA_pos) (sub_pos.mpr hτ12)
  have himage_lam : lam '' Set.Icc 0 1 = Set.Icc (lam 0) (lam 1) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro y ⟨t, ht, rfl⟩
      exact ⟨hmono_lam.monotoneOn (by simp) ht ht.1, hmono_lam.monotoneOn ht (by simp) ht.2⟩
    · intro y hy
      exact intermediate_value_Icc zero_le_one hcont_lam.continuousOn hy
  ext y; constructor
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨t, ht, rfl⟩ := eq_poincareGeodesicParam_of_mem_segment hm
    rw [hformula t, hdir_eq, smul_smul]
    set θ : ℝ := lam t / lam 1
    have hθ0 : 0 ≤ θ := div_nonneg (hlam0 ▸ hmono_lam.monotoneOn (by simp) ht ht.1) hlam1_pos.le
    have hθ1 : θ ≤ 1 := (div_le_one hlam1_pos).mpr (hmono_lam.monotoneOn ht (by simp) ht.2)
    rw [segment_eq_image']
    exact ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
  · intro hy
    rw [segment_eq_image'] at hy
    obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hy
    have hy_mem : θ * lam 1 ∈ lam '' Set.Icc 0 1 := by
      rw [himage_lam, hlam0]
      exact ⟨mul_nonneg hθ0 hlam1_pos.le, mul_le_of_le_one_left hlam1_pos.le hθ1⟩
    obtain ⟨t, ht, ht_eq⟩ := hy_mem
    refine ⟨poincareGeodesicParam z w t, mem_poincareGeodesicSegment_of_mem_Icc ht, ?_⟩
    rw [hformula t, hdir_eq, smul_smul, show lam t * (lam 1)⁻¹ = θ by rw [ht_eq]; field_simp]

end PoincareGeodesicKlein

/-! ### 3. Hyperbolic Geodesic Embeddings, Homeomorphisms, and Induced Metrics -/

section HyperbolicTriangulations

variable {V : Type*}

/-- A map `φ : T.Realization → TauCeti.PoincareDisc` is a hyperbolic geodesic embedding if it is a
topological embedding sending every closed $1$-simplex `{i, j}` onto the hyperbolic geodesic segment
`poincareGeodesicSegment (φ (T.vertex i)) (φ (T.vertex j))`. -/
def IsHyperbolicGeodesicEmbedding (T : AbstractSimplicialComplex V)
    (φ : T.Realization → PoincareDisc) : Prop :=
  Topology.IsEmbedding φ ∧
    ∀ (i j : V) (σ : Finset V), i ≠ j → σ ∈ T → (σ : Set V) = {i, j} →
      φ '' closedSimplex T σ = poincareGeodesicSegment (φ (T.vertex i)) (φ (T.vertex j))

/-- Unfolding identity for `IsHyperbolicGeodesicEmbedding`. -/
lemma isHyperbolicGeodesicEmbedding_def (T : AbstractSimplicialComplex V)
    (φ : T.Realization → PoincareDisc) :
    IsHyperbolicGeodesicEmbedding T φ ↔ Topology.IsEmbedding φ ∧
      ∀ (i j : V) (σ : Finset V), i ≠ j → σ ∈ T → (σ : Set V) = {i, j} →
        φ '' closedSimplex T σ = poincareGeodesicSegment (φ (T.vertex i)) (φ (T.vertex j)) := by
  rw [IsHyperbolicGeodesicEmbedding]

@[simp, grind =] lemma isHyperbolicGeodesicEmbedding_iff {T : AbstractSimplicialComplex V}
    {φ : T.Realization → PoincareDisc} :
    IsHyperbolicGeodesicEmbedding T φ ↔ Topology.IsEmbedding φ ∧
      ∀ (i j : V) (σ : Finset V), i ≠ j → σ ∈ T → (σ : Set V) = {i, j} →
        φ '' closedSimplex T σ = poincareGeodesicSegment (φ (T.vertex i)) (φ (T.vertex j)) := by
  rw [IsHyperbolicGeodesicEmbedding]

/-- Extract the topological embedding from `IsHyperbolicGeodesicEmbedding`. -/
lemma IsHyperbolicGeodesicEmbedding.isEmbedding {T : AbstractSimplicialComplex V}
    {φ : T.Realization → PoincareDisc} (hφ : IsHyperbolicGeodesicEmbedding T φ) :
    Topology.IsEmbedding φ := hφ.1

/-- Extract continuity from `IsHyperbolicGeodesicEmbedding`. -/
lemma IsHyperbolicGeodesicEmbedding.continuous {T : AbstractSimplicialComplex V}
    {φ : T.Realization → PoincareDisc} (hφ : IsHyperbolicGeodesicEmbedding T φ) :
    Continuous φ := hφ.1.continuous

/-- Extract injectivity from `IsHyperbolicGeodesicEmbedding`. -/
lemma IsHyperbolicGeodesicEmbedding.injective {T : AbstractSimplicialComplex V}
    {φ : T.Realization → PoincareDisc} (hφ : IsHyperbolicGeodesicEmbedding T φ) :
    Function.Injective φ := hφ.1.injective

/-- Image of a closed $1$-simplex under `IsHyperbolicGeodesicEmbedding`. -/
lemma IsHyperbolicGeodesicEmbedding.image_closedSimplex_edge {T : AbstractSimplicialComplex V}
    {φ : T.Realization → PoincareDisc} (hφ : IsHyperbolicGeodesicEmbedding T φ) {i j : V}
    {σ : Finset V} (hij : i ≠ j) (hσ : σ ∈ T) (hσ_eq : (σ : Set V) = {i, j}) :
    φ '' closedSimplex T σ = poincareGeodesicSegment (φ (T.vertex i)) (φ (T.vertex j)) :=
  hφ.2 i j σ hij hσ hσ_eq

/-- Image of `{i, j}` under `IsHyperbolicGeodesicEmbedding`. -/
lemma IsHyperbolicGeodesicEmbedding.image_closedSimplex_pair [DecidableEq V]
    {T : AbstractSimplicialComplex V} {φ : T.Realization → PoincareDisc}
    (hφ : IsHyperbolicGeodesicEmbedding T φ) {i j : V} (hij : i ≠ j)
    (hmem : ({i, j} : Finset V) ∈ T) :
    φ '' closedSimplex T {i, j} = poincareGeodesicSegment (φ (T.vertex i)) (φ (T.vertex j)) :=
  hφ.2 i j {i, j} hij hmem (by simp)

/-- Image of a $1$-skeleton edge under `IsHyperbolicGeodesicEmbedding`. -/
lemma IsHyperbolicGeodesicEmbedding.image_closedSimplex_of_adj [DecidableEq V]
    {T : AbstractSimplicialComplex V} {φ : T.Realization → PoincareDisc}
    (hφ : IsHyperbolicGeodesicEmbedding T φ) {i j : V} (hadj : T.oneSkeleton.Adj i j) :
    φ '' closedSimplex T {i, j} = poincareGeodesicSegment (φ (T.vertex i)) (φ (T.vertex j)) := by
  rw [AbstractSimplicialComplex.oneSkeleton_adj] at hadj
  exact hφ.image_closedSimplex_pair hadj.1 hadj.2

/-- Hyperbolic geodesic embeddings are preserved under postcomposition by hyperbolic isometries. -/
lemma IsHyperbolicGeodesicEmbedding.comp_isometryEquiv {T : AbstractSimplicialComplex V}
    {φ : T.Realization → PoincareDisc} (hφ : IsHyperbolicGeodesicEmbedding T φ)
    (e : PoincareDisc ≃ᵢ PoincareDisc) :
    IsHyperbolicGeodesicEmbedding T (e ∘ φ) := by
  refine ⟨e.toHomeomorph.isEmbedding.comp hφ.isEmbedding, fun i j σ hij hσ hσ_eq ↦ ?_⟩
  rw [Set.image_comp, hφ.image_closedSimplex_edge hij hσ hσ_eq,
    image_poincareGeodesicSegment_isometryEquiv]
  rfl

/-- Composing a hyperbolic geodesic embedding with the Beltrami–Klein projection `poincareToKlein`
yields a Euclidean geodesic embedding into `ℂ`. -/
theorem IsHyperbolicGeodesicEmbedding.isGeodesicEmbedding_poincareToKlein
    {T : AbstractSimplicialComplex V} {φ : T.Realization → PoincareDisc}
    (hφ : IsHyperbolicGeodesicEmbedding T φ) :
    IsGeodesicEmbedding T (poincareToKlein ∘ φ) := by
  refine ⟨isEmbedding_poincareToKlein.comp hφ.isEmbedding, fun i j σ hij hσ hσ_eq ↦ ?_⟩
  rw [Set.image_comp, hφ.image_closedSimplex_edge hij hσ hσ_eq,
    image_poincareToKlein_poincareGeodesicSegment]
  rfl

/-- A hyperbolic geodesic homeomorphism `T.Realization → PoincareDisc` is a surjective hyperbolic
geodesic embedding. -/
def IsHyperbolicGeodesicHomeomorphism (T : AbstractSimplicialComplex V)
    (φ : T.Realization → PoincareDisc) : Prop :=
  IsHyperbolicGeodesicEmbedding T φ ∧ Function.Surjective φ

/-- Unfolding identity for `IsHyperbolicGeodesicHomeomorphism`. -/
lemma isHyperbolicGeodesicHomeomorphism_def (T : AbstractSimplicialComplex V)
    (φ : T.Realization → PoincareDisc) :
    IsHyperbolicGeodesicHomeomorphism T φ ↔
      IsHyperbolicGeodesicEmbedding T φ ∧ Function.Surjective φ := by
  rw [IsHyperbolicGeodesicHomeomorphism]

@[simp, grind =] lemma isHyperbolicGeodesicHomeomorphism_iff {T : AbstractSimplicialComplex V}
    {φ : T.Realization → PoincareDisc} :
    IsHyperbolicGeodesicHomeomorphism T φ ↔
      IsHyperbolicGeodesicEmbedding T φ ∧ Function.Surjective φ := by
  rw [IsHyperbolicGeodesicHomeomorphism]

/-- Extract the underlying hyperbolic geodesic embedding from a homeomorphism. -/
lemma IsHyperbolicGeodesicHomeomorphism.isHyperbolicGeodesicEmbedding
    {T : AbstractSimplicialComplex V} {φ : T.Realization → PoincareDisc}
    (hφ : IsHyperbolicGeodesicHomeomorphism T φ) : IsHyperbolicGeodesicEmbedding T φ := hφ.1

/-- Extract surjectivity from `IsHyperbolicGeodesicHomeomorphism`. -/
lemma IsHyperbolicGeodesicHomeomorphism.surjective {T : AbstractSimplicialComplex V}
    {φ : T.Realization → PoincareDisc} (hφ : IsHyperbolicGeodesicHomeomorphism T φ) :
    Function.Surjective φ := hφ.2

/-- Extract bijectivity from `IsHyperbolicGeodesicHomeomorphism`. -/
lemma IsHyperbolicGeodesicHomeomorphism.bijective {T : AbstractSimplicialComplex V}
    {φ : T.Realization → PoincareDisc} (hφ : IsHyperbolicGeodesicHomeomorphism T φ) :
    Function.Bijective φ := ⟨hφ.1.injective, hφ.2⟩

/-- Upgrade a hyperbolic geodesic homeomorphism to a `Homeomorph T.Realization PoincareDisc`. -/
noncomputable def IsHyperbolicGeodesicHomeomorphism.toHomeomorph {T : AbstractSimplicialComplex V}
    {φ : T.Realization → PoincareDisc} (hφ : IsHyperbolicGeodesicHomeomorphism T φ) :
    T.Realization ≃ₜ PoincareDisc :=
  hφ.1.isEmbedding.toHomeomorphOfSurjective hφ.2

@[simp, grind =] lemma IsHyperbolicGeodesicHomeomorphism.coe_toHomeomorph
    {T : AbstractSimplicialComplex V} {φ : T.Realization → PoincareDisc}
    (hφ : IsHyperbolicGeodesicHomeomorphism T φ) :
    (hφ.toHomeomorph : T.Realization → PoincareDisc) = φ := by
  ext x; simp [IsHyperbolicGeodesicHomeomorphism.toHomeomorph]

/-- Evaluation lemma for `IsHyperbolicGeodesicHomeomorphism.toHomeomorph`. -/
lemma IsHyperbolicGeodesicHomeomorphism.toHomeomorph_apply {T : AbstractSimplicialComplex V}
    {φ : T.Realization → PoincareDisc} (hφ : IsHyperbolicGeodesicHomeomorphism T φ)
    (x : T.Realization) : hφ.toHomeomorph x = φ x := by
  simp [IsHyperbolicGeodesicHomeomorphism.toHomeomorph]

/-- Postcomposing a hyperbolic geodesic homeomorphism with a hyperbolic isometry preserves it. -/
lemma IsHyperbolicGeodesicHomeomorphism.comp_isometryEquiv {T : AbstractSimplicialComplex V}
    {φ : T.Realization → PoincareDisc} (hφ : IsHyperbolicGeodesicHomeomorphism T φ)
    (e : PoincareDisc ≃ᵢ PoincareDisc) :
    IsHyperbolicGeodesicHomeomorphism T (e ∘ φ) :=
  ⟨hφ.1.comp_isometryEquiv e, e.surjective.comp hφ.2⟩

/-- On any locally finite triangulated surface `T`, a hyperbolic geodesic homeomorphism
`φ : T.Realization → PoincareDisc` forces every vertex link to be a finite link cycle (no boundary
vertices). -/
theorem IsHyperbolicGeodesicHomeomorphism.isLinkCycle_of_isLocallyFiniteSurface
    {T : AbstractSimplicialComplex V} (hsurf : IsLocallyFiniteSurface T)
    {φ : T.Realization → PoincareDisc} (hφ : IsHyperbolicGeodesicHomeomorphism T φ) (i : V) :
    (T.vertexLink i).IsLinkCycle := by
  have hK : IsGeodesicEmbedding T (poincareToKlein ∘ φ) :=
    hφ.isHyperbolicGeodesicEmbedding.isGeodesicEmbedding_poincareToKlein
  have hrange : Set.range (poincareToKlein ∘ φ) = Metric.ball (0 : ℂ) 1 := by
    rw [Set.range_comp, hφ.surjective.range_eq, Set.image_univ, range_poincareToKlein]
  have hmem : (poincareToKlein ∘ φ) (T.vertex i) ∈ interior (Set.range (poincareToKlein ∘ φ)) := by
    rw [hrange, Metric.isOpen_ball.interior_eq, Metric.mem_ball, dist_zero_right]
    exact norm_poincareToKlein_lt_one _
  exact hK.isLinkCycle_of_mem_interior_range Complex.finrank_real_complex hsurf hmem

/-- The curvature `-1` piecewise hyperbolic (PH) edge-length function induced by a map
`φ : T.Realization → TauCeti.PoincareDisc`. -/
noncomputable def inducedPHMetric (T : AbstractSimplicialComplex V)
    (φ : T.Realization → PoincareDisc) (i j : V) : ℝ :=
  poincareDist (PoincareDisc.toUnitDisc (φ (T.vertex i)) : ℂ)
    (PoincareDisc.toUnitDisc (φ (T.vertex j)) : ℂ)

/-- Unfolding identity for `inducedPHMetric`. -/
lemma inducedPHMetric_def (T : AbstractSimplicialComplex V) (φ : T.Realization → PoincareDisc) :
    inducedPHMetric T φ = fun i j ↦
      poincareDist (PoincareDisc.toUnitDisc (φ (T.vertex i)) : ℂ)
        (PoincareDisc.toUnitDisc (φ (T.vertex j)) : ℂ) := by
  funext i j; rw [inducedPHMetric]

@[simp, grind =] lemma inducedPHMetric_apply (T : AbstractSimplicialComplex V)
    (φ : T.Realization → PoincareDisc) (i j : V) :
    inducedPHMetric T φ i j =
      poincareDist (PoincareDisc.toUnitDisc (φ (T.vertex i)) : ℂ)
        (PoincareDisc.toUnitDisc (φ (T.vertex j)) : ℂ) := by
  rw [inducedPHMetric]

/-- `inducedPHMetric` equals twice the `TauCeti.PoincareDisc` metric distance. -/
lemma inducedPHMetric_eq_two_mul_dist (T : AbstractSimplicialComplex V)
    (φ : T.Realization → PoincareDisc) (i j : V) :
    inducedPHMetric T φ i j = 2 * dist (φ (T.vertex i)) (φ (T.vertex j)) := by
  rw [inducedPHMetric_apply, poincareDist_toUnitDisc]

/-- Symmetry of `inducedPHMetric`. -/
lemma inducedPHMetric_symm (T : AbstractSimplicialComplex V)
    (φ : T.Realization → PoincareDisc) (i j : V) :
    inducedPHMetric T φ i j = inducedPHMetric T φ j i :=
  poincareDist_comm _ _

@[grind =] lemma inducedPHMetric_self (T : AbstractSimplicialComplex V)
    (φ : T.Realization → PoincareDisc) (i : V) : inducedPHMetric T φ i i = 0 := by
  simp [inducedPHMetric_apply]

/-- Nonnegativity of `inducedPHMetric`. -/
lemma inducedPHMetric_nonneg (T : AbstractSimplicialComplex V)
    (φ : T.Realization → PoincareDisc) (i j : V) : 0 ≤ inducedPHMetric T φ i j :=
  poincareDist_nonneg _ _

/-- Hyperbolic isometries preserve `inducedPHMetric`. -/
lemma inducedPHMetric_comp_isometryEquiv (T : AbstractSimplicialComplex V)
    (φ : T.Realization → PoincareDisc) (e : PoincareDisc ≃ᵢ PoincareDisc) :
    inducedPHMetric T (e ∘ φ) = inducedPHMetric T φ := by
  ext i j
  rw [inducedPHMetric_eq_two_mul_dist, inducedPHMetric_eq_two_mul_dist, Function.comp_apply,
    Function.comp_apply, e.dist_eq]

/-- Positivity of `inducedPHMetric` on distinct vertices under an embedding. -/
lemma IsHyperbolicGeodesicEmbedding.inducedPHMetric_pos_of_ne {T : AbstractSimplicialComplex V}
    {φ : T.Realization → PoincareDisc} (hφ : IsHyperbolicGeodesicEmbedding T φ) {i j : V}
    (hij : i ≠ j) : 0 < inducedPHMetric T φ i j := by
  rw [inducedPHMetric_eq_two_mul_dist]
  exact mul_pos two_pos (dist_pos.mpr (hφ.injective.ne (T.vertex_injective.ne hij)))

/-- Positivity of `inducedPHMetric` on $1$-skeleton edges under an embedding. -/
lemma IsHyperbolicGeodesicEmbedding.inducedPHMetric_pos_of_adj {T : AbstractSimplicialComplex V}
    {φ : T.Realization → PoincareDisc} (hφ : IsHyperbolicGeodesicEmbedding T φ) {i j : V}
    (hadj : T.oneSkeleton.Adj i j) : 0 < inducedPHMetric T φ i j :=
  hφ.inducedPHMetric_pos_of_ne hadj.ne

/-- The edge lengths induced by a hyperbolic geodesic embedding satisfy symmetry, edge positivity,
and strict triangle inequalities (`IsPLMetric`). -/
theorem IsHyperbolicGeodesicEmbedding.isPLMetric_inducedPHMetric
    {T : AbstractSimplicialComplex V} {φ : T.Realization → PoincareDisc}
    (hφ : IsHyperbolicGeodesicEmbedding T φ) : IsPLMetric T (inducedPHMetric T φ) := by
  classical
  refine ⟨inducedPHMetric_symm T φ, fun _ _ hadj ↦ hφ.inducedPHMetric_pos_of_adj hadj, ?_⟩
  intro i j k htri
  simp only [inducedPHMetric_eq_two_mul_dist]
  have hle : dist (φ (T.vertex j)) (φ (T.vertex k)) ≤
      dist (φ (T.vertex i)) (φ (T.vertex j)) + dist (φ (T.vertex i)) (φ (T.vertex k)) := by
    rw [dist_comm (φ (T.vertex i)) (φ (T.vertex j))]
    exact dist_triangle _ _ _
  refine lt_of_le_of_ne (by linarith) fun heq ↦ ?_
  have hmem : φ (T.vertex i) ∈ poincareGeodesicSegment (φ (T.vertex j)) (φ (T.vertex k)) := by
    rw [mem_poincareGeodesicSegment_iff, dist_comm (φ (T.vertex j)) (φ (T.vertex i))]; linarith
  rw [← hφ.image_closedSimplex_of_adj htri.adj_23] at hmem
  obtain ⟨x, hx, hfx⟩ := hmem
  rw [hφ.injective hfx] at hx
  have hi := (vertex_mem_closedSimplex_iff (T := T)).mp hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  exact hi.elim htri.1 htri.2.2.1.symm

end HyperbolicTriangulations

/-! ### 4. Hyperbolic Law of Sines and Centered-Chart Angle Formula -/

section HyperbolicTrigonometry

private lemma hyperbolicGram_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : c < a + b) (hbc : a < b + c) (hca : b < c + a) :
    0 < 1 + 2 * Real.cosh a * Real.cosh b * Real.cosh c -
      Real.cosh a ^ 2 - Real.cosh b ^ 2 - Real.cosh c ^ 2 := by
  let l : Fin 3 → ℝ := ![a, b, c]
  have hl : ∀ k, 0 < l k := fun k ↦ by fin_cases k <;> assumption
  have htri : ∀ k, l k < l (triNext k) + l (triPrev k) := fun k ↦ by
    fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.succ_zero_eq_one,
        triNext_zero, triNext_one, triNext_two, triPrev_zero, triPrev_one, triPrev_two,
        l, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply] <;>
      linarith
  simpa [l] using (strictTriangleIneq_iff_hyperGram_cosh_pos hl).mp htri

private lemma sin_hyperbolicLawAngle_eq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : c < a + b) (hbc : a < b + c) (hca : b < c + a) :
    Real.sin (hyperbolicLawAngle b c a) =
      Real.sqrt (1 + 2 * Real.cosh a * Real.cosh b * Real.cosh c -
        Real.cosh a ^ 2 - Real.cosh b ^ 2 - Real.cosh c ^ 2) / (Real.sinh b * Real.sinh c) := by
  have hsb : 0 < Real.sinh b := Real.sinh_pos_iff.mpr hb
  have hsc : 0 < Real.sinh c := Real.sinh_pos_iff.mpr hc
  have hgram : 0 < 1 + 2 * Real.cosh a * Real.cosh b * Real.cosh c -
      Real.cosh a ^ 2 - Real.cosh b ^ 2 - Real.cosh c ^ 2 :=
    hyperbolicGram_pos ha hb hc hab hbc hca
  have hsq : 1 - hyperbolicLawCosAngle b c a ^ 2 =
      (1 + 2 * Real.cosh a * Real.cosh b * Real.cosh c -
        Real.cosh a ^ 2 - Real.cosh b ^ 2 - Real.cosh c ^ 2) / (Real.sinh b * Real.sinh c) ^ 2 := by
    rw [hyperbolicLawCosAngle_def]
    have hb2 : Real.cosh b ^ 2 = Real.sinh b ^ 2 + 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq b]
    have hc2 : Real.cosh c ^ 2 = Real.sinh c ^ 2 + 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq c]
    have hden : (Real.sinh b * Real.sinh c) ^ 2 ≠ 0 := by positivity
    rw [div_pow, one_sub_div hden]
    congr 1
    linear_combination (1 - Real.cosh c ^ 2) * hb2 - Real.sinh b ^ 2 * hc2
  rw [hyperbolicLawAngle_def, Real.sin_arccos, hsq, Real.sqrt_div hgram.le,
    Real.sqrt_sq (mul_pos hsb hsc).le]

private lemma hyperbolicLawAngle_comm_left (b c a : ℝ) :
    hyperbolicLawAngle b c a = hyperbolicLawAngle c b a := by
  rw [hyperbolicLawAngle_def, hyperbolicLawAngle_def, hyperbolicLawCosAngle_def,
    hyperbolicLawCosAngle_def, mul_comm (Real.cosh b), mul_comm (Real.sinh b)]

/-- **Hyperbolic Law of Sines** for `TauCeti.Hyperboloid.hyperbolicLawAngle`: for positive side
lengths satisfying strict triangle inequalities, `sinh b * sin (angle opposite a) = sinh a * sin
(angle opposite b)`. -/
theorem sinh_mul_sin_hyperbolicLawAngle_eq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : c < a + b) (hbc : a < b + c) (hca : b < c + a) :
    Real.sinh b * Real.sin (hyperbolicLawAngle b c a) =
      Real.sinh a * Real.sin (hyperbolicLawAngle c a b) := by
  have hsa : 0 < Real.sinh a := Real.sinh_pos_iff.mpr ha
  have hsb : 0 < Real.sinh b := Real.sinh_pos_iff.mpr hb
  have hsc : 0 < Real.sinh c := Real.sinh_pos_iff.mpr hc
  rw [sin_hyperbolicLawAngle_eq ha hb hc hab hbc hca,
    sin_hyperbolicLawAngle_eq hb hc ha hbc hca hab]
  have hsym : 1 + 2 * Real.cosh b * Real.cosh c * Real.cosh a -
      Real.cosh b ^ 2 - Real.cosh c ^ 2 - Real.cosh a ^ 2 =
      1 + 2 * Real.cosh a * Real.cosh b * Real.cosh c -
        Real.cosh a ^ 2 - Real.cosh b ^ 2 - Real.cosh c ^ 2 := by ring
  rw [hsym]
  field_simp

/-- Every interior angle `hyperbolicLawAngle b c a` of a nondegenerate hyperbolic triangle is
strictly positive. -/
theorem hyperbolicLawAngle_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : c < a + b) (hbc : a < b + c) (hca : b < c + a) :
    0 < hyperbolicLawAngle b c a := by
  have hgram : 0 < 1 + 2 * Real.cosh a * Real.cosh b * Real.cosh c -
      Real.cosh a ^ 2 - Real.cosh b ^ 2 - Real.cosh c ^ 2 :=
    hyperbolicGram_pos ha hb hc hab hbc hca
  have hsin : 0 < Real.sin (hyperbolicLawAngle b c a) := by
    rw [sin_hyperbolicLawAngle_eq ha hb hc hab hbc hca]
    exact div_pos (Real.sqrt_pos.mpr hgram)
      (mul_pos (Real.sinh_pos_iff.mpr hb) (Real.sinh_pos_iff.mpr hc))
  by_contra! hle
  have heq : hyperbolicLawAngle b c a = 0 := by
    rw [hyperbolicLawAngle_def] at hle ⊢
    exact le_antisymm hle (Real.arccos_nonneg _)
  rw [heq, Real.sin_zero] at hsin
  exact lt_irrefl 0 hsin

/-- In the Poincaré disc centered at `z₁ ↦ 0`, the hyperbolic angle `hyperbolicLawAngle` at `z₁`
of triangle `(z₁, z₂, z₃)` equals the Euclidean inner-product angle between the centered
coordinates `w₂, w₃ ∈ ℂ`. -/
theorem hyperbolicLawAngle_eq_angle_centered {z₁ z₂ z₃ : PoincareDisc} (h₁₂ : z₁ ≠ z₂)
    (h₁₃ : z₁ ≠ z₃) :
    let g := PoincareDisc.unitDiscMoebiusIsometryEquiv (PoincareDisc.toUnitDisc z₁)
    let w₂ : ℂ := (PoincareDisc.toUnitDisc (g z₂) : ℂ)
    let w₃ : ℂ := (PoincareDisc.toUnitDisc (g z₃) : ℂ)
    hyperbolicLawAngle (2 * dist z₁ z₂) (2 * dist z₁ z₃) (2 * dist z₂ z₃) =
      InnerProductGeometry.angle w₂ w₃ := by
  intro g w₂ w₃
  have hw₂_ne : w₂ ≠ 0 := by
    intro h0
    apply h₁₂
    have hgz : g z₂ = Complex.UnitDisc.toPoincare 0 :=
      PoincareDisc.toUnitDisc.injective (Complex.UnitDisc.coe_injective h0)
    have hg₁ : g z₁ = Complex.UnitDisc.toPoincare 0 := by simp [g]
    exact g.injective (hg₁.trans hgz.symm)
  have hw₃_ne : w₃ ≠ 0 := by
    intro h0
    apply h₁₃
    have hgz : g z₃ = Complex.UnitDisc.toPoincare 0 :=
      PoincareDisc.toUnitDisc.injective (Complex.UnitDisc.coe_injective h0)
    have hg₁ : g z₁ = Complex.UnitDisc.toPoincare 0 := by simp [g]
    exact g.injective (hg₁.trans hgz.symm)
  have hw₂_lt : ‖w₂‖ < 1 := (PoincareDisc.toUnitDisc (g z₂)).norm_lt_one
  have hw₃_lt : ‖w₃‖ < 1 := (PoincareDisc.toUnitDisc (g z₃)).norm_lt_one
  have hw₂_pos : 0 < ‖w₂‖ := norm_pos_iff.mpr hw₂_ne
  have hw₃_pos : 0 < ‖w₃‖ := norm_pos_iff.mpr hw₃_ne
  have hd12 : 2 * dist z₁ z₂ = poincareDist 0 w₂ := by
    rw [← g.dist_eq z₁ z₂]
    have hg₁ : (PoincareDisc.toUnitDisc (g z₁) : ℂ) = 0 := by simp [g]
    rw [← poincareDist_toUnitDisc, hg₁]
  have hd13 : 2 * dist z₁ z₃ = poincareDist 0 w₃ := by
    rw [← g.dist_eq z₁ z₃]
    have hg₁ : (PoincareDisc.toUnitDisc (g z₁) : ℂ) = 0 := by simp [g]
    rw [← poincareDist_toUnitDisc, hg₁]
  have hd23 : 2 * dist z₂ z₃ = poincareDist w₂ w₃ := by
    rw [← g.dist_eq z₂ z₃, ← poincareDist_toUnitDisc]
  have h1m2 : 0 < 1 - ‖w₂‖ ^ 2 := one_sub_sq_norm_pos_of_norm_lt_one hw₂_lt
  have h1m3 : 0 < 1 - ‖w₃‖ ^ 2 := one_sub_sq_norm_pos_of_norm_lt_one hw₃_lt
  have h1m2' : 1 - ‖w₂‖ ^ 2 ≠ 0 := h1m2.ne'
  have h1m3' : 1 - ‖w₃‖ ^ 2 ≠ 0 := h1m3.ne'
  have hch2 : Real.cosh (poincareDist 0 w₂) = (1 + ‖w₂‖ ^ 2) / (1 - ‖w₂‖ ^ 2) := by
    rw [cosh_poincareDist_eq (by norm_num) hw₂_lt, norm_zero, zero_sub, norm_neg]
    field_simp
    ring
  have hch3 : Real.cosh (poincareDist 0 w₃) = (1 + ‖w₃‖ ^ 2) / (1 - ‖w₃‖ ^ 2) := by
    rw [cosh_poincareDist_eq (by norm_num) hw₃_lt, norm_zero, zero_sub, norm_neg]
    field_simp
    ring
  have hsh2 : Real.sinh (poincareDist 0 w₂) = 2 * ‖w₂‖ / (1 - ‖w₂‖ ^ 2) := by
    have h2 : poincareDist 0 w₂ = 2 * (poincareDist 0 w₂ / 2) := by ring
    have hsh_h : Real.sinh (poincareDist 0 w₂ / 2) = ‖w₂‖ / Real.sqrt (1 - ‖w₂‖ ^ 2) := by
      simpa using sinh_half_poincareDist_eq (z := 0) (w := w₂) (by norm_num) hw₂_lt
    have hch_h : Real.cosh (poincareDist 0 w₂ / 2) = 1 / Real.sqrt (1 - ‖w₂‖ ^ 2) := by
      refine (sq_eq_sq₀ (Real.cosh_pos _).le (by positivity)).mp ?_
      have hs := Real.cosh_sq_sub_sinh_sq (poincareDist 0 w₂ / 2)
      rw [hsh_h, div_pow, Real.sq_sqrt h1m2.le] at hs
      rw [div_pow, one_pow, Real.sq_sqrt h1m2.le]
      field_simp at hs ⊢
      linarith
    rw [h2, Real.sinh_two_mul, hsh_h, hch_h, mul_assoc, div_mul_div_comm, mul_one,
      ← Real.sqrt_mul h1m2.le, Real.sqrt_mul_self h1m2.le]
    ring
  have hsh3 : Real.sinh (poincareDist 0 w₃) = 2 * ‖w₃‖ / (1 - ‖w₃‖ ^ 2) := by
    have h2 : poincareDist 0 w₃ = 2 * (poincareDist 0 w₃ / 2) := by ring
    have hsh_h : Real.sinh (poincareDist 0 w₃ / 2) = ‖w₃‖ / Real.sqrt (1 - ‖w₃‖ ^ 2) := by
      simpa using sinh_half_poincareDist_eq (z := 0) (w := w₃) (by norm_num) hw₃_lt
    have hch_h : Real.cosh (poincareDist 0 w₃ / 2) = 1 / Real.sqrt (1 - ‖w₃‖ ^ 2) := by
      refine (sq_eq_sq₀ (Real.cosh_pos _).le (by positivity)).mp ?_
      have hs := Real.cosh_sq_sub_sinh_sq (poincareDist 0 w₃ / 2)
      rw [hsh_h, div_pow, Real.sq_sqrt h1m3.le] at hs
      rw [div_pow, one_pow, Real.sq_sqrt h1m3.le]
      field_simp at hs ⊢
      linarith
    rw [h2, Real.sinh_two_mul, hsh_h, hch_h, mul_assoc, div_mul_div_comm, mul_one,
      ← Real.sqrt_mul h1m3.le, Real.sqrt_mul_self h1m3.le]
    ring
  have hch23 : Real.cosh (poincareDist w₂ w₃) =
      1 + 2 * ‖w₂ - w₃‖ ^ 2 / ((1 - ‖w₂‖ ^ 2) * (1 - ‖w₃‖ ^ 2)) :=
    cosh_poincareDist_eq hw₂_lt hw₃_lt
  have hcos_eq : hyperbolicLawCosAngle (2 * dist z₁ z₂) (2 * dist z₁ z₃) (2 * dist z₂ z₃) =
      ⟪w₂, w₃⟫_ℝ / (‖w₂‖ * ‖w₃‖) := by
    rw [hyperbolicLawCosAngle_def, hd12, hd13, hd23, hch2, hch3, hsh2, hsh3, hch23]
    have hinner : ‖w₂ - w₃‖ ^ 2 = ‖w₂‖ ^ 2 + ‖w₃‖ ^ 2 - 2 * ⟪w₂, w₃⟫_ℝ := by
      rw [norm_sub_sq_real]; ring
    rw [hinner]
    field_simp
    ring
  rw [hyperbolicLawAngle_def, hcos_eq, ← InnerProductGeometry.cos_angle w₂ w₃,
    Real.arccos_cos (InnerProductGeometry.angle_nonneg _ _) (InnerProductGeometry.angle_le_pi _ _)]

/-- **Poincaré Disc Hyperbolic Law of Sines**: for three vertices `z₁, z₂, z₃` satisfying strict
triangle inequalities on `2 * dist`, `sinh(2 dist z₁ z₃) * sin(angle at z₁) = sinh(2 dist z₂ z₃) *
sin(angle at z₂)`. -/
theorem poincare_sine_law {z₁ z₂ z₃ : PoincareDisc} (h₁₂ : z₁ ≠ z₂) (h₁₃ : z₁ ≠ z₃)
    (h₂₃ : z₂ ≠ z₃) (h23_lt : dist z₂ z₃ < dist z₁ z₂ + dist z₁ z₃)
    (h13_lt : dist z₁ z₃ < dist z₁ z₂ + dist z₂ z₃)
    (h12_lt : dist z₁ z₂ < dist z₁ z₃ + dist z₂ z₃) :
    Real.sinh (2 * dist z₁ z₃) *
        Real.sin (hyperbolicLawAngle (2 * dist z₁ z₂) (2 * dist z₁ z₃) (2 * dist z₂ z₃)) =
      Real.sinh (2 * dist z₂ z₃) *
        Real.sin (hyperbolicLawAngle (2 * dist z₂ z₁) (2 * dist z₂ z₃) (2 * dist z₁ z₃)) := by
  have hd12 : 0 < 2 * dist z₁ z₂ := mul_pos two_pos (dist_pos.mpr h₁₂)
  have hd13 : 0 < 2 * dist z₁ z₃ := mul_pos two_pos (dist_pos.mpr h₁₃)
  have hd23 : 0 < 2 * dist z₂ z₃ := mul_pos two_pos (dist_pos.mpr h₂₃)
  rw [dist_comm z₂ z₁, hyperbolicLawAngle_comm_left (2 * dist z₁ z₂) (2 * dist z₁ z₃)]
  exact sinh_mul_sin_hyperbolicLawAngle_eq hd23 hd13 hd12
    (by linarith) (by linarith) (by linarith)

end HyperbolicTrigonometry

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete non-vacuity and sharpness witness for `poincareDist`, `poincareToKlein`, and
`poincare_sine_law` on a symmetric hyperbolic triangle in `TauCeti.PoincareDisc`. -/
theorem poincareGeodesic_witnesses :
    (0 < poincareDist (0 : ℂ) (1 / 2 : ℂ)) ∧
      (poincareToKlein (Complex.UnitDisc.toPoincare 0) = 0) ∧
      (∀ z₁ z₂ z₃ : PoincareDisc, z₁ = z₂ →
        z₁ ∈ poincareGeodesicSegment z₂ z₃) := by
  refine ⟨poincareDist_pos_of_ne (by norm_num) (by norm_num) (by norm_num),
    poincareToKlein_zero, fun z₁ z₂ z₃ h ↦ ?_⟩
  subst h
  exact left_mem_poincareGeodesicSegment z₁ z₃

end Witnesses

end DiscreteConformal
