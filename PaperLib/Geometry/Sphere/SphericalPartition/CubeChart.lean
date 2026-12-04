module

public import PaperLib.Geometry.Sphere.Cap
public import Mathlib.Topology.MetricSpace.Antilipschitz
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Geometry.Sphere.CapMeasure
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Chordal Cap Upper Bounds and Coordinate Cube-Face Radial Charts

Quantitative chordal cap surface-measure bounds on the unit sphere `Metric.sphere 0 1` of
`EuclideanSpace ℝ (Fin d)` equipped with `TauCeti.Probability.uniformSphereMeasure`, together with
the bi-Lipschitz, topological, null-overlap, and two-sided Lebesgue measure comparison theory of
radial projection from the `2 * (m + 1)` coordinate faces of `[-1, 1]^(m + 1)` onto `S^m`:

1. **Chordal cap measure upper bound and automatic diameter lower bound (`2 ≤ d`)**: comparing the
   dilated radial cone `(0, 1 + r) • C` with the unit cone `(0, 1) • C` plus the outer ball
   `ball z (2 * r)` yields the cap upper bound
   `(uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real {y | dist y z ≤ r} ≤ 2 ^ d * r ^ (d - 1)`
   (and the corresponding `< r` estimate) for all `0 ≤ r` without Gamma estimates. Consequently,
   every subset `V` of the unit sphere with positive outer normalized surface measure satisfies
   `2 ^ (-d / (d - 1)) * (σ.real V) ^ (1 / (d - 1)) ≤ Metric.diam V`.
2. **Coordinate cube-face radial charts**: for `i : Fin (m + 1)` and `s ∈ {1, -1}`, inserting `s`
   at coordinate `i` via `PaperLib.MeasureTheory.cubeFaceEmbed` and normalizing radially onto the
   unit sphere defines `PaperLib.MeasureTheory.cubeFaceSphereMap`, which is globally
   `(2 * √m)`-Lipschitz, bi-Lipschitz on `PaperLib.MeasureTheory.cubeSet m = [-1, 1]^m` with lower
   factor `(2 * (m + 1))⁻¹`, injective, and an open topological and Borel measurable embedding onto
   `{y | 0 < s * y i}`.
3. **Sphere covering, disjoint open interiors, and hyperplane/overlap nullity**: the `2 * (m + 1)`
   closed face charts cover `Metric.sphere 0 1`, open face interiors `cubeOpen m = (-1, 1)^m` are
   pairwise disjoint across distinct `(i, s)`, every affine coordinate hyperplane `{w | w j = c}`
   maps into a proper equator of `uniformSphereMeasure` zero when `1 ≤ m`, and distinct closed
   faces have `uniformSphereMeasure`-null intersection.
4. **Two-sided radial-cone Lebesgue measure comparison**: sandwiching the open radial cone over
   `cubeFaceSphereMap i hs '' E` between truncated pyramids of heights `(√(m + 1))⁻¹` and `1` and
   integrating cross-sections via Fubini gives explicit dimensional constants
   `0 < cubeFaceMeasureLowerConst m ≤ cubeFaceMeasureUpperConst m` comparing `σ.real` of the
   spherical image with `volume.real E` for every measurable `E ⊆ cubeSet m`.

## Main declarations

* `PaperLib.MeasureTheory.uniformSphereMeasure_real_dist_le`,
  `PaperLib.MeasureTheory.uniformSphereMeasure_real_dist_lt`,
  `PaperLib.MeasureTheory.diam_ge_of_uniformSphereMeasure_real_pos`: chordal cap upper bounds and
  automatic diameter lower bound on `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` for `2 ≤ d`.
* `PaperLib.MeasureTheory.cubeSet`, `PaperLib.MeasureTheory.cubeOpen`,
  `PaperLib.MeasureTheory.cubeFaceEmbed`, `PaperLib.MeasureTheory.cubeFaceSphereMap`: closed/open
  unit cubes in `Fin m → ℝ`, coordinate face embedding into `EuclideanSpace ℝ (Fin (m + 1))`, and
  radial projection chart onto `S^m`.
* `PaperLib.MeasureTheory.one_le_norm_cubeFaceEmbed`,
  `PaperLib.MeasureTheory.norm_cubeFaceEmbed_le_sqrt`,
  `PaperLib.MeasureTheory.norm_inv_norm_smul_sub_le_two_mul`,
  `PaperLib.MeasureTheory.lipschitzWith_cubeFaceSphereMap`,
  `PaperLib.MeasureTheory.lipschitzOnWith_cubeFaceSphereMap`,
  `PaperLib.MeasureTheory.antilipschitzWith_domRestrict_cubeFaceSphereMap`,
  `PaperLib.MeasureTheory.injective_cubeFaceSphereMap`,
  `PaperLib.MeasureTheory.isOpenEmbedding_cubeFaceSphereMap`,
  `PaperLib.MeasureTheory.measurableEmbedding_cubeFaceSphereMap`: norm, Lipschitz, bi-Lipschitz,
  and embedding properties of `cubeFaceSphereMap`.
* `PaperLib.MeasureTheory.iUnion_cubeFaceSphereMap_cubeSet`,
  `PaperLib.MeasureTheory.cubeFaceSphereMap_cubeOpen_inter_eq_empty`,
  `PaperLib.MeasureTheory.uniformSphereMeasure_cubeFaceSphereMap_coord_eq`,
  `PaperLib.MeasureTheory.uniformSphereMeasure_cubeFaceSphereMap_cubeSet_inter_eq_zero`: sphere
  covering, open-face disjointness, affine hyperplane nullity, and null boundary overlaps.
* `PaperLib.MeasureTheory.cubeFaceMeasureLowerConst`,
  `PaperLib.MeasureTheory.cubeFaceMeasureUpperConst`,
  `PaperLib.MeasureTheory.uniformSphereMeasure_real_cubeFaceSphereMap_ge`,
  `PaperLib.MeasureTheory.uniformSphereMeasure_real_cubeFaceSphereMap_le`,
  `PaperLib.MeasureTheory.uniformSphereMeasure_real_cubeFaceSphereMap_le_of_subset`,
  `PaperLib.MeasureTheory.exists_cubeFaceSphereMap_measure_real_bounds`: two-sided Lebesgue measure
  comparison on `cubeSet m`.
* `PaperLib.MeasureTheory.cubeFaceSphereMap_circle_sanity`,
  `PaperLib.MeasureTheory.cubeFaceSphereMap_twoSphere_sanity`: concrete benchmark checks on `S¹`
  and `S²`.
-/

public section

noncomputable section

open MeasureTheory Metric Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace PaperLib.MeasureTheory

/-! ### Part 1: Chordal Cap Measure Upper Bounds and Automatic Diameter Lower Bound -/

section ChordalCapBounds

/-- Closed chordal cap upper bound on the unit sphere of `ℝ^d` (`2 ≤ d`): for every point `z` on the
unit sphere and every radius `0 ≤ r`, the normalized surface measure of `{y | dist y z ≤ r}` is at
most `2 ^ d * r ^ (d - 1)`. -/
theorem uniformSphereMeasure_real_dist_le {d : ℕ} (hd : 2 ≤ d)
    (z : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {r : ℝ} (hr : 0 ≤ r) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real
        {y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | dist y z ≤ r} ≤
      (2 : ℝ) ^ d * r ^ (d - 1) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hE_nt : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let σ : Measure (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  let C : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := {y | dist y z ≤ r}
  rcases hr.eq_or_lt with rfl | hr_pos
  · have hC : C = {z} := by
      ext y
      simp only [C, mem_ofPred_eq, mem_singleton_iff, dist_le_zero]
    have hzero : σ C = 0 := by
      rw [hC]
      exact uniformSphereMeasure_singleton (by omega) z
    have hpow : (0 : ℝ) ^ (d - 1) = 0 := zero_pow (by omega)
    change σ.real C ≤ (2 : ℝ) ^ d * (0 : ℝ) ^ (d - 1)
    rw [measureReal_def, hzero, hpow, mul_zero, ENNReal.toReal_zero]
  · rcases lt_or_ge 1 r with hr_gt | _hr_le
    · have hprob : σ.real C ≤ 1 := by
        calc σ.real C ≤ σ.real univ := measureReal_mono (subset_univ C) (measure_ne_top σ univ)
          _ = 1 := by simp [σ, measureReal_def]
      have h2d : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
      have hrd : (1 : ℝ) ≤ r ^ (d - 1) := one_le_pow₀ hr_gt.le
      exact hprob.trans (by nlinarith)
    · have hC_meas : MeasurableSet C :=
        (isClosed_le (continuous_id.dist continuous_const) continuous_const).measurableSet
      let A : Set (EuclideanSpace ℝ (Fin d)) :=
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d)) '' C
      have h1r_pos : 0 < 1 + r := by linarith
      have hcone1 : volume (Ioo (0 : ℝ) 1 • A) =
          σ C * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
        volume_Ioo_smul_sphere_eq hC_meas
      have hsmul_Ioo : (1 + r) • Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) (1 + r) := by
        ext t
        simp only [Set.mem_smul_set, smul_eq_mul, mem_Ioo]
        constructor
        · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
          exact ⟨mul_pos h1r_pos hu0, by nlinarith⟩
        · rintro ⟨ht0, ht1⟩
          refine ⟨t / (1 + r), ⟨div_pos ht0 h1r_pos, (div_lt_one h1r_pos).mpr ht1⟩, ?_⟩
          field_simp [h1r_pos.ne']
      have hcone_scale : volume (Ioo (0 : ℝ) (1 + r) • A) =
          ENNReal.ofReal ((1 + r) ^ d) *
            (σ C * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
        have h1 : Ioo (0 : ℝ) (1 + r) • A = (1 + r) • (Ioo (0 : ℝ) 1 • A) := by
          rw [← smul_assoc, hsmul_Ioo]
        rw [h1, Measure.addHaar_smul volume (1 + r), hfin, abs_pow, abs_of_pos h1r_pos, hcone1]
      have hsub : Ioo (0 : ℝ) (1 + r) • A ⊆
          (Ioo (0 : ℝ) 1 • A) ∪ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ∪
            ball (z : EuclideanSpace ℝ (Fin d)) (2 * r) := by
        rintro x ⟨t, ⟨ht0, ht1r⟩, _, ⟨y, hyC, rfl⟩, rfl⟩
        rcases lt_trichotomy t 1 with ht_lt | rfl | ht_gt
        · exact Or.inl (Or.inl ⟨t, ⟨ht0, ht_lt⟩, (y : EuclideanSpace ℝ (Fin d)),
            ⟨y, hyC, rfl⟩, rfl⟩)
        · exact Or.inl (Or.inr (by simp))
        · right
          rw [mem_ball, dist_eq_norm]
          have hyz : ‖(y : EuclideanSpace ℝ (Fin d)) - (z : EuclideanSpace ℝ (Fin d))‖ ≤ r := by
            simpa only [C, mem_ofPred_eq, Subtype.dist_eq, dist_eq_norm] using hyC
          have hsplit : t • (y : EuclideanSpace ℝ (Fin d)) - (z : EuclideanSpace ℝ (Fin d)) =
              (t - 1) • (y : EuclideanSpace ℝ (Fin d)) +
                ((y : EuclideanSpace ℝ (Fin d)) - (z : EuclideanSpace ℝ (Fin d))) := by
            rw [sub_smul, one_smul]
            abel
          calc ‖t • (y : EuclideanSpace ℝ (Fin d)) - (z : EuclideanSpace ℝ (Fin d))‖
              ≤ ‖(t - 1) • (y : EuclideanSpace ℝ (Fin d))‖ +
                  ‖(y : EuclideanSpace ℝ (Fin d)) - (z : EuclideanSpace ℝ (Fin d))‖ :=
                hsplit ▸ norm_add_le _ _
            _ = (t - 1) + ‖(y : EuclideanSpace ℝ (Fin d)) - (z : EuclideanSpace ℝ (Fin d))‖ := by
                rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_of_mem_sphere y, mul_one]
            _ < r + r := by linarith
            _ = 2 * r := by ring
      have hsph_zero : volume (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) = 0 :=
        Measure.addHaar_sphere volume 0 1
      have hball_vol : volume (ball (z : EuclideanSpace ℝ (Fin d)) (2 * r)) =
          ENNReal.ofReal ((2 * r) ^ d) * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
        rw [Measure.addHaar_ball volume (z : EuclideanSpace ℝ (Fin d)) (by positivity), hfin]
      have hvol_le : ENNReal.ofReal ((1 + r) ^ d) *
            (σ C * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ≤
          σ C * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) +
            ENNReal.ofReal ((2 * r) ^ d) * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
        calc ENNReal.ofReal ((1 + r) ^ d) *
              (σ C * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1))
            = volume (Ioo (0 : ℝ) (1 + r) • A) := hcone_scale.symm
          _ ≤ volume ((Ioo (0 : ℝ) 1 • A) ∪ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ∪
                ball (z : EuclideanSpace ℝ (Fin d)) (2 * r)) := measure_mono hsub
          _ ≤ volume ((Ioo (0 : ℝ) 1 • A) ∪ sphere (0 : EuclideanSpace ℝ (Fin d)) 1) +
                volume (ball (z : EuclideanSpace ℝ (Fin d)) (2 * r)) := measure_union_le _ _
          _ ≤ volume (Ioo (0 : ℝ) 1 • A) + volume (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) +
                volume (ball (z : EuclideanSpace ℝ (Fin d)) (2 * r)) := by
              gcongr
              exact measure_union_le _ _
          _ = σ C * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) +
                ENNReal.ofReal ((2 * r) ^ d) *
                  volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
              rw [hsph_zero, add_zero, hcone1, hball_vol]
      have hω_pos : 0 < volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
        measure_ball_pos volume _ one_pos
      have hω_top : volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ⊤ := measure_ball_lt_top.ne
      have hcancel : ENNReal.ofReal ((1 + r) ^ d) * σ C ≤
          σ C + ENNReal.ofReal ((2 * r) ^ d) := by
        rw [← ENNReal.mul_le_mul_iff_left hω_pos.ne' hω_top]
        simpa only [mul_assoc, add_mul] using hvol_le
      have hreal_ineq : (1 + r) ^ d * σ.real C ≤ σ.real C + (2 * r) ^ d := by
        have htopR : σ C + ENNReal.ofReal ((2 * r) ^ d) ≠ ⊤ :=
          ENNReal.add_ne_top.mpr ⟨measure_ne_top σ C, ENNReal.ofReal_ne_top⟩
        have ht := ENNReal.toReal_mono htopR hcancel
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
          ENNReal.toReal_add (measure_ne_top σ C) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (by positivity)] at ht
        simpa only [measureReal_def] using ht
      have hbern : 1 + (d : ℝ) * r ≤ (1 + r) ^ d :=
        one_add_mul_le_pow (by linarith) d
      have hd_cast : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have h2r_le : 2 * r ≤ (1 + r) ^ d - 1 := by nlinarith
      have hprod : (2 * r) * σ.real C ≤ (2 * r) * ((2 * r) ^ (d - 1)) := by
        have hpow_split : (2 * r) ^ d = (2 * r) * (2 * r) ^ (d - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ d by omega), pow_succ']
        calc (2 * r) * σ.real C
            ≤ ((1 + r) ^ d - 1) * σ.real C :=
              mul_le_mul_of_nonneg_right h2r_le measureReal_nonneg
          _ ≤ (2 * r) ^ d := by linarith
          _ = (2 * r) * (2 * r) ^ (d - 1) := hpow_split
      have hle1 : σ.real C ≤ (2 * r) ^ (d - 1) :=
        le_of_mul_le_mul_left hprod (by positivity)
      calc σ.real C
          ≤ (2 * r) ^ (d - 1) := hle1
        _ = (2 : ℝ) ^ (d - 1) * r ^ (d - 1) := mul_pow 2 r (d - 1)
        _ ≤ (2 : ℝ) ^ d * r ^ (d - 1) := by
            gcongr
            · norm_num
            · omega

/-- Open chordal cap upper bound on the unit sphere of `ℝ^d` (`2 ≤ d`): for every point `z` on the
unit sphere and every radius `0 ≤ r`, the normalized surface measure of `{y | dist y z < r}` is at
most `2 ^ d * r ^ (d - 1)`. -/
theorem uniformSphereMeasure_real_dist_lt {d : ℕ} (hd : 2 ≤ d)
    (z : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {r : ℝ} (hr : 0 ≤ r) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real
        {y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | dist y z < r} ≤
      (2 : ℝ) ^ d * r ^ (d - 1) := by
  have hsub : {y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | dist y z < r} ⊆
      {y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | dist y z ≤ r} :=
    fun _ (hy : dist _ z < r) ↦ show dist _ z ≤ r from le_of_lt hy
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (uniformSphereMeasure_real_dist_le hd z
    hr)

/-- Automatic chordal diameter lower bound on the unit sphere of `ℝ^d` (`2 ≤ d`): every subset `V`
with positive outer normalized surface measure satisfies
`2 ^ (-d / (d - 1)) * (σ.real V) ^ (1 / (d - 1)) ≤ Metric.diam V`. -/
theorem diam_ge_of_uniformSphereMeasure_real_pos {d : ℕ} (hd : 2 ≤ d)
    {V : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hV : 0 < (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real V) :
    (2 : ℝ) ^ (-(d : ℝ) / ((d : ℝ) - 1)) *
        ((uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real V) ^ ((1 : ℝ) / ((d : ℝ) - 1)) ≤
      Metric.diam V := by
  let σ := uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  have hV_ne : V.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, measureReal_empty] at hV
    exact lt_irrefl 0 hV
  obtain ⟨z, hz⟩ := hV_ne
  have hV_bdd : Bornology.IsBounded V := by
    have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    exact isCompact_univ.isBounded.subset (subset_univ V)
  set r : ℝ := Metric.diam V
  have hr_nn : 0 ≤ r := Metric.diam_nonneg
  have hsub : V ⊆ {y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | dist y z ≤ r} := fun y hy ↦
    Metric.dist_le_diam_of_mem hV_bdd hy hz
  have hmeas_le : σ.real V ≤ (2 : ℝ) ^ d * r ^ (d - 1) :=
    (measureReal_mono hsub (measure_ne_top σ _)).trans
      (uniformSphereMeasure_real_dist_le hd z hr_nn)
  have hd_cast : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1_pos : 0 < (d : ℝ) - 1 := by linarith
  have hp_pos : 0 < (1 : ℝ) / ((d : ℝ) - 1) := div_pos one_pos hd1_pos
  have hrpow := Real.rpow_le_rpow hV.le hmeas_le hp_pos.le
  rw [Real.mul_rpow (by positivity) (pow_nonneg hr_nn _)] at hrpow
  have hr_simp : (r ^ (d - 1)) ^ ((1 : ℝ) / ((d : ℝ) - 1)) = r := by
    have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [← Real.rpow_natCast r (d - 1), hcast, ← Real.rpow_mul hr_nn,
      mul_one_div_cancel hd1_pos.ne', Real.rpow_one]
  have h2_simp : ((2 : ℝ) ^ d) ^ ((1 : ℝ) / ((d : ℝ) - 1)) =
      (2 : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)) := by
    rw [← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_mul zero_le_two, mul_one_div]
  rw [hr_simp, h2_simp] at hrpow
  have hmul := mul_le_mul_of_nonneg_left hrpow
    (Real.rpow_nonneg zero_le_two (-(d : ℝ) / ((d : ℝ) - 1)))
  have h2_cancel : (2 : ℝ) ^ (-(d : ℝ) / ((d : ℝ) - 1)) *
      (2 : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)) = 1 := by
    rw [← Real.rpow_add two_pos, neg_div, neg_add_cancel, Real.rpow_zero]
  simpa only [← mul_assoc, h2_cancel, one_mul] using hmul

end ChordalCapBounds

/-! ### Part 2: Closed and Open Cubes and Coordinate Cube-Face Radial Charts -/

section CubeFaceChart

/-- The closed unit cube `[-1, 1]^m` in `Fin m → ℝ`. -/
def cubeSet (m : ℕ) : Set (Fin m → ℝ) :=
  {w : Fin m → ℝ | ∀ j, w j ∈ Icc (-1 : ℝ) 1}

theorem cubeSet_def (m : ℕ) :
    cubeSet m = {w : Fin m → ℝ | ∀ j, w j ∈ Icc (-1 : ℝ) 1} := by
  rfl

@[simp, grind =]
theorem mem_cubeSet {m : ℕ} {w : Fin m → ℝ} :
    w ∈ cubeSet m ↔ ∀ j, w j ∈ Icc (-1 : ℝ) 1 := by
  rfl

/-- The open unit cube `(-1, 1)^m` in `Fin m → ℝ`. -/
def cubeOpen (m : ℕ) : Set (Fin m → ℝ) :=
  {w : Fin m → ℝ | ∀ j, w j ∈ Ioo (-1 : ℝ) 1}

theorem cubeOpen_def (m : ℕ) :
    cubeOpen m = {w : Fin m → ℝ | ∀ j, w j ∈ Ioo (-1 : ℝ) 1} := by
  rfl

@[simp, grind =]
theorem mem_cubeOpen {m : ℕ} {w : Fin m → ℝ} :
    w ∈ cubeOpen m ↔ ∀ j, w j ∈ Ioo (-1 : ℝ) 1 := by
  rfl

/-- The open cube `cubeOpen m` is contained in the closed cube `cubeSet m`. -/
theorem cubeOpen_subset_cubeSet (m : ℕ) : cubeOpen m ⊆ cubeSet m := by
  intro w hw j
  exact Ioo_subset_Icc_self (hw j)

private theorem cubeSet_eq_pi (m : ℕ) :
    cubeSet m = univ.pi fun _ : Fin m ↦ Icc (-1 : ℝ) 1 := by
  ext w
  simp only [cubeSet, mem_ofPred_eq, mem_univ_pi]

private theorem cubeOpen_eq_pi (m : ℕ) :
    cubeOpen m = univ.pi fun _ : Fin m ↦ Ioo (-1 : ℝ) 1 := by
  ext w
  simp only [cubeOpen, mem_ofPred_eq, mem_univ_pi]

/-- The closed cube `cubeSet m` is compact. -/
theorem isCompact_cubeSet (m : ℕ) : IsCompact (cubeSet m) := by
  rw [cubeSet_eq_pi]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- The closed cube `cubeSet m` is closed. -/
theorem isClosed_cubeSet (m : ℕ) : IsClosed (cubeSet m) :=
  (isCompact_cubeSet m).isClosed

/-- The closed cube `cubeSet m` is Borel measurable. -/
theorem measurableSet_cubeSet (m : ℕ) : MeasurableSet (cubeSet m) :=
  (isClosed_cubeSet m).measurableSet

/-- The open cube `cubeOpen m` is open. -/
theorem isOpen_cubeOpen (m : ℕ) : IsOpen (cubeOpen m) := by
  rw [cubeOpen_eq_pi]
  exact isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo

/-- The open cube `cubeOpen m` is Borel measurable. -/
theorem measurableSet_cubeOpen (m : ℕ) : MeasurableSet (cubeOpen m) :=
  (isOpen_cubeOpen m).measurableSet

/-- The Lebesgue measure of `cubeSet m = [-1, 1]^m` equals `2 ^ m`. -/
theorem volume_cubeSet (m : ℕ) :
    (volume : Measure (Fin m → ℝ)) (cubeSet m) = (2 : ℝ≥0∞) ^ m := by
  rw [cubeSet_eq_pi, volume_pi_pi]
  simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- The real-valued Lebesgue measure of `cubeSet m = [-1, 1]^m` equals `2 ^ m`. -/
theorem volume_real_cubeSet (m : ℕ) :
    (volume : Measure (Fin m → ℝ)).real (cubeSet m) = (2 : ℝ) ^ m := by
  rw [measureReal_def, volume_cubeSet, ENNReal.toReal_pow, ENNReal.toReal_ofNat]

/-- Coordinate face embedding `Fin m → ℝ` into `EuclideanSpace ℝ (Fin (m + 1))` inserting `s` at
coordinate `i` and placing `w` in the remaining coordinates via `Fin.insertNth`. -/
def cubeFaceEmbed {m : ℕ} (i : Fin (m + 1)) (s : ℝ) (w : Fin m → ℝ) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (i.insertNth s w)

theorem cubeFaceEmbed_def {m : ℕ} (i : Fin (m + 1)) (s : ℝ) (w : Fin m → ℝ) :
    cubeFaceEmbed i s w = (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (i.insertNth s w) := by
  rfl

@[simp, grind =]
theorem cubeFaceEmbed_apply_same {m : ℕ} (i : Fin (m + 1)) (s : ℝ) (w : Fin m → ℝ) :
    cubeFaceEmbed i s w i = s := by
  simp [cubeFaceEmbed]

@[simp, grind =]
theorem cubeFaceEmbed_apply_succAbove {m : ℕ} (i : Fin (m + 1)) (s : ℝ) (w : Fin m → ℝ)
    (j : Fin m) :
    cubeFaceEmbed i s w (i.succAbove j) = w j := by
  simp [cubeFaceEmbed]

/-- Squared Euclidean norm of `cubeFaceEmbed i s w`. -/
theorem norm_sq_cubeFaceEmbed {m : ℕ} (i : Fin (m + 1)) (s : ℝ) (w : Fin m → ℝ) :
    ‖cubeFaceEmbed i s w‖ ^ 2 = s ^ 2 + ∑ j : Fin m, (w j) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succAbove _ i]
  simp [Real.norm_eq_abs, sq_abs]

/-- The absolute value `|s|` bounds `‖cubeFaceEmbed i s w‖` from below for all `w`. -/
theorem abs_le_norm_cubeFaceEmbed {m : ℕ} (i : Fin (m + 1)) (s : ℝ) (w : Fin m → ℝ) :
    |s| ≤ ‖cubeFaceEmbed i s w‖ := by
  have hsum : 0 ≤ ∑ j : Fin m, (w j) ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg (w j)
  have hsq : |s| ^ 2 ≤ ‖cubeFaceEmbed i s w‖ ^ 2 := by
    rw [sq_abs, norm_sq_cubeFaceEmbed]
    linarith
  exact (sq_le_sq₀ (abs_nonneg s) (norm_nonneg _)).mp hsq

/-- Whenever `|s| = 1`, `1 ≤ ‖cubeFaceEmbed i s w‖` for every `w : Fin m → ℝ`. -/
theorem one_le_norm_cubeFaceEmbed_of_abs_eq_one {m : ℕ} (i : Fin (m + 1)) {s : ℝ} (hs : |s| = 1)
    (w : Fin m → ℝ) :
    1 ≤ ‖cubeFaceEmbed i s w‖ := by
  simpa only [hs] using abs_le_norm_cubeFaceEmbed i s w

/-- Whenever `s = 1 ∨ s = -1`, `1 ≤ ‖cubeFaceEmbed i s w‖` for every `w : Fin m → ℝ`. -/
theorem one_le_norm_cubeFaceEmbed {m : ℕ} (i : Fin (m + 1)) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (w : Fin m → ℝ) :
    1 ≤ ‖cubeFaceEmbed i s w‖ := by
  refine one_le_norm_cubeFaceEmbed_of_abs_eq_one i ?_ w
  rcases hs with rfl | rfl <;> norm_num

/-- Whenever `|s| = 1` and every coordinate of `w` lies in `[-1, 1]`,
`‖cubeFaceEmbed i s w‖ ≤ √(m + 1)`. -/
theorem norm_cubeFaceEmbed_le_sqrt_of_abs_eq_one {m : ℕ} (i : Fin (m + 1)) {s : ℝ} (hs : |s| = 1)
    {w : Fin m → ℝ} (hw : ∀ j, w j ∈ Icc (-1 : ℝ) 1) :
    ‖cubeFaceEmbed i s w‖ ≤ Real.sqrt ((m : ℝ) + 1) := by
  have hs2 : s ^ 2 = 1 := by
    rw [← sq_abs, hs, one_pow]
  have hsum : ∑ j : Fin m, (w j) ^ 2 ≤ m := by
    calc ∑ j : Fin m, (w j) ^ 2
        ≤ ∑ _ : Fin m, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
          have hj := hw j
          nlinarith [hj.1, hj.2]
      _ = m := by simp
  rw [← Real.sqrt_sq (norm_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [norm_sq_cubeFaceEmbed, hs2]
  linarith

/-- Whenever `s = 1 ∨ s = -1` and `w ∈ cubeSet m`, `‖cubeFaceEmbed i s w‖ ≤ √(m + 1)`. -/
theorem norm_cubeFaceEmbed_le_sqrt {m : ℕ} (i : Fin (m + 1)) {s : ℝ} (hs : s = 1 ∨ s = -1)
    {w : Fin m → ℝ} (hw : w ∈ cubeSet m) :
    ‖cubeFaceEmbed i s w‖ ≤ Real.sqrt ((m : ℝ) + 1) := by
  refine norm_cubeFaceEmbed_le_sqrt_of_abs_eq_one i ?_ hw
  rcases hs with rfl | rfl <;> norm_num

/-- Euclidean distance between `cubeFaceEmbed i s w₁` and `cubeFaceEmbed i s w₂` is at most
`√m * dist w₁ w₂`. -/
theorem norm_cubeFaceEmbed_sub_le {m : ℕ} (i : Fin (m + 1)) (s : ℝ) (w₁ w₂ : Fin m → ℝ) :
    ‖cubeFaceEmbed i s w₁ - cubeFaceEmbed i s w₂‖ ≤ Real.sqrt m * dist w₁ w₂ := by
  have hsq : ‖cubeFaceEmbed i s w₁ - cubeFaceEmbed i s w₂‖ ^ 2 ≤
      (Real.sqrt m * dist w₁ w₂) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succAbove _ i, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg m)]
    have hi : ‖(cubeFaceEmbed i s w₁ - cubeFaceEmbed i s w₂) i‖ ^ 2 = 0 := by simp
    rw [hi, zero_add]
    calc ∑ j : Fin m, ‖(cubeFaceEmbed i s w₁ - cubeFaceEmbed i s w₂) (i.succAbove j)‖ ^ 2
        ≤ ∑ _ : Fin m, dist w₁ w₂ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          have hj : ‖(cubeFaceEmbed i s w₁ - cubeFaceEmbed i s w₂) (i.succAbove j)‖ =
              dist (w₁ j) (w₂ j) := by
            simp [Real.dist_eq]
          rw [hj]
          exact pow_le_pow_left₀ dist_nonneg (dist_le_pi_dist w₁ w₂ j) 2
      _ = (m : ℝ) * dist w₁ w₂ ^ 2 := by simp
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg m) dist_nonneg)).mp hsq

/-- `cubeFaceEmbed i s` is `√m`-Lipschitz from `Fin m → ℝ` to `EuclideanSpace ℝ (Fin (m + 1))`. -/
theorem lipschitzWith_cubeFaceEmbed {m : ℕ} (i : Fin (m + 1)) (s : ℝ) :
    LipschitzWith (Real.toNNReal (Real.sqrt m)) (cubeFaceEmbed i s) := by
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg m), dist_eq_norm]
  exact norm_cubeFaceEmbed_sub_le i s w₁ w₂

/-- `cubeFaceEmbed i s` is continuous. -/
theorem continuous_cubeFaceEmbed {m : ℕ} (i : Fin (m + 1)) (s : ℝ) :
    Continuous (cubeFaceEmbed i s) :=
  (lipschitzWith_cubeFaceEmbed i s).continuous

/-- Radial normalization `u ↦ ‖u‖⁻¹ • u` is `2`-Lipschitz outside the unit ball `{u | 1 ≤ ‖u‖}`. -/
theorem norm_inv_norm_smul_sub_le_two_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E} (hu : 1 ≤ ‖u‖) (hv : 1 ≤ ‖v‖) :
    ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ≤ 2 * ‖u - v‖ := by
  have hu_pos : 0 < ‖u‖ := zero_lt_one.trans_le hu
  have hv_pos : 0 < ‖v‖ := zero_lt_one.trans_le hv
  have hsplit : ‖u‖⁻¹ • u - ‖v‖⁻¹ • v = ‖u‖⁻¹ • (u - v) + (‖u‖⁻¹ - ‖v‖⁻¹) • v := by
    rw [smul_sub, sub_smul]
    abel
  have h1 : ‖‖u‖⁻¹ • (u - v)‖ ≤ ‖u - v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hu)
  have h2 : ‖(‖u‖⁻¹ - ‖v‖⁻¹) • v‖ ≤ ‖u - v‖ := by
    have hdiff : |(‖u‖⁻¹ - ‖v‖⁻¹)| * ‖v‖ = |‖v‖ - ‖u‖| / ‖u‖ := by
      have hid : (‖u‖⁻¹ - ‖v‖⁻¹) * ‖v‖ = (‖v‖ - ‖u‖) / ‖u‖ := by
        field_simp [hu_pos.ne', hv_pos.ne']
      calc |(‖u‖⁻¹ - ‖v‖⁻¹)| * ‖v‖
          = |(‖u‖⁻¹ - ‖v‖⁻¹) * ‖v‖| := by rw [abs_mul, abs_of_pos hv_pos]
        _ = |(‖v‖ - ‖u‖) / ‖u‖| := by rw [hid]
        _ = |‖v‖ - ‖u‖| / ‖u‖ := by rw [abs_div, abs_of_pos hu_pos]
    rw [norm_smul, Real.norm_eq_abs, hdiff]
    calc |‖v‖ - ‖u‖| / ‖u‖
        ≤ |‖v‖ - ‖u‖| / 1 := div_le_div_of_nonneg_left (abs_nonneg _) one_pos hu
      _ = |‖u‖ - ‖v‖| := by rw [div_one, abs_sub_comm]
      _ ≤ ‖u - v‖ := abs_norm_sub_norm_le u v
  calc ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖
      ≤ ‖‖u‖⁻¹ • (u - v)‖ + ‖(‖u‖⁻¹ - ‖v‖⁻¹) • v‖ := hsplit ▸ norm_add_le _ _
    _ ≤ ‖u - v‖ + ‖u - v‖ := add_le_add h1 h2
    _ = 2 * ‖u - v‖ := (two_mul _).symm

/-- Radial projection of the `(i, s)`-face embedding onto the unit sphere of
`EuclideanSpace ℝ (Fin (m + 1))` for `s = 1 ∨ s = -1`. -/
def cubeFaceSphereMap {m : ℕ} (i : Fin (m + 1)) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (w : Fin m → ℝ) : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
  ⟨‖cubeFaceEmbed i s w‖⁻¹ • cubeFaceEmbed i s w, by
    have hu : 1 ≤ ‖cubeFaceEmbed i s w‖ := one_le_norm_cubeFaceEmbed i hs w
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (by positivity)]⟩

theorem cubeFaceSphereMap_def {m : ℕ} (i : Fin (m + 1)) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (w : Fin m → ℝ) :
    cubeFaceSphereMap i hs w =
      ⟨‖cubeFaceEmbed i s w‖⁻¹ • cubeFaceEmbed i s w, by
        have hu : 1 ≤ ‖cubeFaceEmbed i s w‖ := one_le_norm_cubeFaceEmbed i hs w
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
          inv_mul_cancel₀ (by positivity)]⟩ := by
  rfl

@[simp, grind =]
theorem coe_cubeFaceSphereMap {m : ℕ} (i : Fin (m + 1)) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (w : Fin m → ℝ) :
    (cubeFaceSphereMap i hs w : EuclideanSpace ℝ (Fin (m + 1))) =
      ‖cubeFaceEmbed i s w‖⁻¹ • cubeFaceEmbed i s w := by
  rfl

/-- Coordinate `i` of `cubeFaceSphereMap i hs w` equals `s / ‖cubeFaceEmbed i s w‖`. -/
@[grind =]
theorem cubeFaceSphereMap_apply_same {m : ℕ} (i : Fin (m + 1)) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (w : Fin m → ℝ) :
    (cubeFaceSphereMap i hs w : EuclideanSpace ℝ (Fin (m + 1))) i =
      s / ‖cubeFaceEmbed i s w‖ := by
  simp [div_eq_inv_mul]

/-- Coordinate `i.succAbove j` of `cubeFaceSphereMap i hs w` equals
`w j / ‖cubeFaceEmbed i s w‖`. -/
@[grind =]
theorem cubeFaceSphereMap_apply_succAbove {m : ℕ} (i : Fin (m + 1)) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (w : Fin m → ℝ) (j : Fin m) :
    (cubeFaceSphereMap i hs w : EuclideanSpace ℝ (Fin (m + 1))) (i.succAbove j) =
      w j / ‖cubeFaceEmbed i s w‖ := by
  simp [div_eq_inv_mul]

private theorem sign_mul_cubeFaceSphereMap_apply_same {m : ℕ} (i : Fin (m + 1)) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (w : Fin m → ℝ) :
    s * (cubeFaceSphereMap i hs w : EuclideanSpace ℝ (Fin (m + 1))) i =
      ‖cubeFaceEmbed i s w‖⁻¹ := by
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [cubeFaceSphereMap_apply_same, ← mul_div_assoc, hs2, one_div]

private theorem sign_mul_cubeFaceSphereMap_pos {m : ℕ} (i : Fin (m + 1)) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (w : Fin m → ℝ) :
    0 < s * (cubeFaceSphereMap i hs w : EuclideanSpace ℝ (Fin (m + 1))) i := by
  rw [sign_mul_cubeFaceSphereMap_apply_same]
  exact inv_pos.mpr (zero_lt_one.trans_le (one_le_norm_cubeFaceEmbed i hs w))

/-- Chordal distance bound for `cubeFaceSphereMap i hs`:
`dist (cubeFaceSphereMap i hs w₁) (cubeFaceSphereMap i hs w₂) ≤ (2 * √m) * dist w₁ w₂`. -/
theorem dist_cubeFaceSphereMap_le {m : ℕ} (i : Fin (m + 1)) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (w₁ w₂ : Fin m → ℝ) :
    dist (cubeFaceSphereMap i hs w₁) (cubeFaceSphereMap i hs w₂) ≤
      (2 * Real.sqrt m) * dist w₁ w₂ := by
  rw [Subtype.dist_eq, dist_eq_norm, coe_cubeFaceSphereMap, coe_cubeFaceSphereMap]
  calc ‖‖cubeFaceEmbed i s w₁‖⁻¹ • cubeFaceEmbed i s w₁ -
          ‖cubeFaceEmbed i s w₂‖⁻¹ • cubeFaceEmbed i s w₂‖
      ≤ 2 * ‖cubeFaceEmbed i s w₁ - cubeFaceEmbed i s w₂‖ :=
        norm_inv_norm_smul_sub_le_two_mul (one_le_norm_cubeFaceEmbed i hs w₁)
          (one_le_norm_cubeFaceEmbed i hs w₂)
    _ ≤ 2 * (Real.sqrt m * dist w₁ w₂) :=
        mul_le_mul_of_nonneg_left (norm_cubeFaceEmbed_sub_le i s w₁ w₂) zero_le_two
    _ = (2 * Real.sqrt m) * dist w₁ w₂ := (mul_assoc _ _ _).symm

/-- `cubeFaceSphereMap i hs` is globally `(2 * √m)`-Lipschitz on `Fin m → ℝ`. -/
theorem lipschitzWith_cubeFaceSphereMap {m : ℕ} (i : Fin (m + 1)) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    LipschitzWith (Real.toNNReal (2 * Real.sqrt m)) (cubeFaceSphereMap i hs) := by
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity)]
  exact dist_cubeFaceSphereMap_le i hs w₁ w₂

/-- `cubeFaceSphereMap i hs` is `(2 * √m)`-Lipschitz on `cubeSet m`. -/
theorem lipschitzOnWith_cubeFaceSphereMap {m : ℕ} (i : Fin (m + 1)) {s : ℝ}
    (hs : s = 1 ∨ s = -1) :
    LipschitzOnWith (Real.toNNReal (2 * Real.sqrt m)) (cubeFaceSphereMap i hs) (cubeSet m) :=
  (lipschitzWith_cubeFaceSphereMap i hs).lipschitzOnWith

/-- `cubeFaceSphereMap i hs` is continuous on `Fin m → ℝ`. -/
theorem continuous_cubeFaceSphereMap {m : ℕ} (i : Fin (m + 1)) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    Continuous (cubeFaceSphereMap i hs) :=
  (lipschitzWith_cubeFaceSphereMap i hs).continuous

/-- Inverse bi-Lipschitz distance bound for `cubeFaceSphereMap i hs` on `cubeSet m`: for all
`w₁, w₂ ∈ cubeSet m`,
`dist w₁ w₂ ≤ 2 * (m + 1) * dist (cubeFaceSphereMap i hs w₁) (cubeFaceSphereMap i hs w₂)`. -/
theorem dist_le_mul_dist_cubeFaceSphereMap {m : ℕ} (i : Fin (m + 1)) {s : ℝ}
    (hs : s = 1 ∨ s = -1) {w₁ w₂ : Fin m → ℝ} (hw₁ : w₁ ∈ cubeSet m) (hw₂ : w₂ ∈ cubeSet m) :
    dist w₁ w₂ ≤
      (2 * ((m : ℝ) + 1)) * dist (cubeFaceSphereMap i hs w₁) (cubeFaceSphereMap i hs w₂) := by
  set u₁ := cubeFaceEmbed i s w₁
  set u₂ := cubeFaceEmbed i s w₂
  set y₁ : EuclideanSpace ℝ (Fin (m + 1)) :=
    (cubeFaceSphereMap i hs w₁ : EuclideanSpace ℝ (Fin (m + 1)))
  set y₂ : EuclideanSpace ℝ (Fin (m + 1)) :=
    (cubeFaceSphereMap i hs w₂ : EuclideanSpace ℝ (Fin (m + 1)))
  have hu₁_ge : 1 ≤ ‖u₁‖ := one_le_norm_cubeFaceEmbed i hs w₁
  have hu₂_ge : 1 ≤ ‖u₂‖ := one_le_norm_cubeFaceEmbed i hs w₂
  have hu₁_le : ‖u₁‖ ≤ Real.sqrt ((m : ℝ) + 1) := norm_cubeFaceEmbed_le_sqrt i hs hw₁
  have hu₂_le : ‖u₂‖ ≤ Real.sqrt ((m : ℝ) + 1) := norm_cubeFaceEmbed_le_sqrt i hs hw₂
  have hu₁_eq : u₁ = ‖u₁‖ • y₁ := by
    simp only [y₁, coe_cubeFaceSphereMap, u₁, smul_inv_smul₀ (zero_lt_one.trans_le hu₁_ge).ne']
  have hu₂_eq : u₂ = ‖u₂‖ • y₂ := by
    simp only [y₂, coe_cubeFaceSphereMap, u₂, smul_inv_smul₀ (zero_lt_one.trans_le hu₂_ge).ne']
  have hw_le_u : dist w₁ w₂ ≤ ‖u₁ - u₂‖ := by
    refine (dist_pi_le_iff (norm_nonneg (u₁ - u₂))).mpr fun j ↦ ?_
    have hj : dist (w₁ j) (w₂ j) = ‖(u₁ - u₂) (i.succAbove j)‖ := by
      simp [u₁, u₂, Real.dist_eq]
    rw [hj]
    exact PiLp.norm_apply_le (u₁ - u₂) (i.succAbove j)
  have hnorm_diff : |‖u₁‖ - ‖u₂‖| ≤ ((m : ℝ) + 1) * ‖y₁ - y₂‖ := by
    have hinv₁ : s * y₁ i = ‖u₁‖⁻¹ := sign_mul_cubeFaceSphereMap_apply_same i hs w₁
    have hinv₂ : s * y₂ i = ‖u₂‖⁻¹ := sign_mul_cubeFaceSphereMap_apply_same i hs w₂
    have hid : ‖u₁‖ - ‖u₂‖ = ‖u₁‖ * ‖u₂‖ * (s * (y₂ i - y₁ i)) := by
      have hsub_inv : s * (y₂ i - y₁ i) = ‖u₂‖⁻¹ - ‖u₁‖⁻¹ := by
        rw [mul_sub, hinv₂, hinv₁]
      rw [hsub_inv]
      field_simp [(zero_lt_one.trans_le hu₁_ge).ne', (zero_lt_one.trans_le hu₂_ge).ne']
    have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hyi_le : |y₂ i - y₁ i| ≤ ‖y₁ - y₂‖ := by
      rw [abs_sub_comm]
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (y₁ - y₂) i
    have hprod_le : ‖u₁‖ * ‖u₂‖ ≤ (m : ℝ) + 1 := by
      calc ‖u₁‖ * ‖u₂‖
          ≤ Real.sqrt ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1) :=
            mul_le_mul hu₁_le hu₂_le (norm_nonneg _) (by positivity)
        _ = (m : ℝ) + 1 := Real.mul_self_sqrt (by positivity)
    have habs : |‖u₁‖ - ‖u₂‖| = (‖u₁‖ * ‖u₂‖) * |y₂ i - y₁ i| := by
      rw [hid, abs_mul (‖u₁‖ * ‖u₂‖), abs_mul s, hs_abs, one_mul,
        abs_of_nonneg (mul_nonneg (norm_nonneg u₁) (norm_nonneg u₂))]
    rw [habs]
    exact mul_le_mul hprod_le hyi_le (abs_nonneg _) (by positivity)
  have hsqrt_le : Real.sqrt ((m : ℝ) + 1) ≤ (m : ℝ) + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hy₂_norm : ‖y₂‖ = 1 := norm_eq_of_mem_sphere (cubeFaceSphereMap i hs w₂)
  have hu_le : ‖u₁ - u₂‖ ≤ (2 * ((m : ℝ) + 1)) * ‖y₁ - y₂‖ := by
    have hsplit : u₁ - u₂ = ‖u₁‖ • (y₁ - y₂) + (‖u₁‖ - ‖u₂‖) • y₂ := by
      rw [smul_sub, sub_smul, ← hu₁_eq, ← hu₂_eq]
      abel
    calc ‖u₁ - u₂‖
        ≤ ‖‖u₁‖ • (y₁ - y₂)‖ + ‖(‖u₁‖ - ‖u₂‖) • y₂‖ := hsplit ▸ norm_add_le _ _
      _ = ‖u₁‖ * ‖y₁ - y₂‖ + |‖u₁‖ - ‖u₂‖| := by
          rw [norm_smul, Real.norm_of_nonneg (norm_nonneg u₁), norm_smul, Real.norm_eq_abs,
            hy₂_norm, mul_one]
      _ ≤ ((m : ℝ) + 1) * ‖y₁ - y₂‖ + ((m : ℝ) + 1) * ‖y₁ - y₂‖ :=
          add_le_add (mul_le_mul_of_nonneg_right (hu₁_le.trans hsqrt_le) (norm_nonneg _)) hnorm_diff
      _ = (2 * ((m : ℝ) + 1)) * ‖y₁ - y₂‖ := by ring
  simpa only [Subtype.dist_eq, dist_eq_norm, y₁, y₂] using hw_le_u.trans hu_le

/-- The domain restriction of `cubeFaceSphereMap i hs` to `cubeSet m` is
`2 * (m + 1)`-anti-Lipschitz (hence bi-Lipschitz). -/
theorem antilipschitzWith_domRestrict_cubeFaceSphereMap {m : ℕ} (i : Fin (m + 1)) {s : ℝ}
    (hs : s = 1 ∨ s = -1) :
    AntilipschitzWith (Real.toNNReal (2 * ((m : ℝ) + 1)))
      ((cubeSet m).domRestrict (cubeFaceSphereMap i hs)) := by
  refine AntilipschitzWith.of_le_mul_dist fun w₁ w₂ ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity), Subtype.dist_eq, domRestrict_apply, domRestrict_apply]
  exact dist_le_mul_dist_cubeFaceSphereMap i hs w₁.2 w₂.2

private def cubeFaceUnproj {m : ℕ} (i : Fin (m + 1)) (s : ℝ)
    (y : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) : Fin m → ℝ :=
  fun j ↦ (y : EuclideanSpace ℝ (Fin (m + 1))) (i.succAbove j) /
    (s * (y : EuclideanSpace ℝ (Fin (m + 1))) i)

private theorem cubeFaceUnproj_cubeFaceSphereMap {m : ℕ} (i : Fin (m + 1)) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (w : Fin m → ℝ) :
    cubeFaceUnproj i s (cubeFaceSphereMap i hs w) = w := by
  ext j
  have hne : ‖cubeFaceEmbed i s w‖ ≠ 0 :=
    (zero_lt_one.trans_le (one_le_norm_cubeFaceEmbed i hs w)).ne'
  simp only [cubeFaceUnproj, sign_mul_cubeFaceSphereMap_apply_same,
    cubeFaceSphereMap_apply_succAbove]
  field_simp [hne]

private theorem cubeFaceSphereMap_cubeFaceUnproj {m : ℕ} (i : Fin (m + 1)) {s : ℝ}
    (hs : s = 1 ∨ s = -1) {y : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1}
    (hy : 0 < s * (y : EuclideanSpace ℝ (Fin (m + 1))) i) :
    cubeFaceSphereMap i hs (cubeFaceUnproj i s y) = y := by
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hembed : cubeFaceEmbed i s (cubeFaceUnproj i s y) =
      (s * (y : EuclideanSpace ℝ (Fin (m + 1))) i)⁻¹ •
        (y : EuclideanSpace ℝ (Fin (m + 1))) := by
    ext k
    refine i.succAboveCases ?_ (fun j ↦ ?_) k
    · simp only [cubeFaceEmbed_apply_same, PiLp.smul_apply, smul_eq_mul]
      exact (eq_inv_mul_iff_mul_eq₀ hy.ne').mpr
        (by linear_combination ((y : EuclideanSpace ℝ (Fin (m + 1))) i) * hs2)
    · simp [cubeFaceUnproj, div_eq_inv_mul]
  have hnorm : ‖cubeFaceEmbed i s (cubeFaceUnproj i s y)‖ =
      (s * (y : EuclideanSpace ℝ (Fin (m + 1))) i)⁻¹ := by
    rw [hembed, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy.le), norm_eq_of_mem_sphere y,
      mul_one]
  ext1
  rw [coe_cubeFaceSphereMap, hnorm, hembed, inv_inv, smul_inv_smul₀ hy.ne']

/-- `cubeFaceSphereMap i hs` is injective on all of `Fin m → ℝ`. -/
theorem injective_cubeFaceSphereMap {m : ℕ} (i : Fin (m + 1)) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    Function.Injective (cubeFaceSphereMap i hs) :=
  Function.LeftInverse.injective (cubeFaceUnproj_cubeFaceSphereMap i hs)

/-- `cubeFaceSphereMap i hs` is an open topological embedding from `Fin m → ℝ` onto the open
coordinate hemisphere `{y | 0 < s * y i}` of the unit sphere. -/
theorem isOpenEmbedding_cubeFaceSphereMap {m : ℕ} (i : Fin (m + 1)) {s : ℝ}
    (hs : s = 1 ∨ s = -1) :
    Topology.IsOpenEmbedding (cubeFaceSphereMap i hs) := by
  let U : Set (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    {y | 0 < s * (y : EuclideanSpace ℝ (Fin (m + 1))) i}
  have hU_open : IsOpen U := by
    have hcont : Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
        s * (y : EuclideanSpace ℝ (Fin (m + 1))) i :=
      continuous_const.mul ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val)
    exact isOpen_lt continuous_const hcont
  let e : (Fin m → ℝ) ≃ₜ U :=
    { toFun := fun w ↦ ⟨cubeFaceSphereMap i hs w, sign_mul_cubeFaceSphereMap_pos i hs w⟩
      invFun := fun y ↦ cubeFaceUnproj i s y.1
      left_inv := fun w ↦ cubeFaceUnproj_cubeFaceSphereMap i hs w
      right_inv := fun y ↦ Subtype.ext (cubeFaceSphereMap_cubeFaceUnproj i hs y.2)
      continuous_toFun := (continuous_cubeFaceSphereMap i hs).subtype_mk _
      continuous_invFun := by
        refine continuous_pi fun j ↦ Continuous.div ?_ ?_ fun y ↦ y.2.ne'
        · exact (EuclideanSpace.proj (i.succAbove j)).continuous.comp
            (continuous_subtype_val.comp continuous_subtype_val)
        · exact continuous_const.mul ((EuclideanSpace.proj i).continuous.comp
            (continuous_subtype_val.comp continuous_subtype_val)) }
  exact hU_open.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

/-- `cubeFaceSphereMap i hs` is a Borel measurable embedding from `Fin m → ℝ` into the unit
sphere. -/
theorem measurableEmbedding_cubeFaceSphereMap {m : ℕ} (i : Fin (m + 1)) {s : ℝ}
    (hs : s = 1 ∨ s = -1) :
    MeasurableEmbedding (cubeFaceSphereMap i hs) :=
  (isOpenEmbedding_cubeFaceSphereMap i hs).measurableEmbedding

end CubeFaceChart

/-! ### Part 3: Sphere Cover, Disjoint Open Interiors, and Null Overlaps -/

section CoverAndNullOverlaps

/-- The `2 * (m + 1)` closed cube-face charts `cubeFaceSphereMap i (±1) '' cubeSet m` cover the
entire unit sphere of `EuclideanSpace ℝ (Fin (m + 1))`. -/
theorem iUnion_cubeFaceSphereMap_cubeSet (m : ℕ) :
    (⋃ i : Fin (m + 1),
      (cubeFaceSphereMap i (Or.inl rfl) '' cubeSet m) ∪
        (cubeFaceSphereMap i (Or.inr rfl) '' cubeSet m)) = Set.univ := by
  refine eq_univ_of_forall fun y ↦ ?_
  obtain ⟨i, -, hi_max⟩ := Finset.exists_max_image Finset.univ
    (fun k : Fin (m + 1) ↦ |(y : EuclideanSpace ℝ (Fin (m + 1))) k|) ⟨0, Finset.mem_univ 0⟩
  have hyi_ne : (y : EuclideanSpace ℝ (Fin (m + 1))) i ≠ 0 := by
    intro h0
    have hall : ∀ k : Fin (m + 1), (y : EuclideanSpace ℝ (Fin (m + 1))) k = 0 := fun k ↦ by
      have hk := hi_max k (Finset.mem_univ k)
      rw [h0, abs_zero, abs_nonpos_iff] at hk
      exact hk
    have hy0 : (y : EuclideanSpace ℝ (Fin (m + 1))) = 0 := by ext k; exact hall k
    have hnorm := norm_eq_of_mem_sphere y
    simp [hy0] at hnorm
  rw [mem_iUnion]
  refine ⟨i, ?_⟩
  rcases lt_or_gt_of_ne hyi_ne with hy_neg | hy_pos
  · right
    have hs_pos : 0 < (-1 : ℝ) * (y : EuclideanSpace ℝ (Fin (m + 1))) i := by linarith
    refine ⟨cubeFaceUnproj i (-1) y, ?_, cubeFaceSphereMap_cubeFaceUnproj i (Or.inr rfl) hs_pos⟩
    intro j
    have hj_le : |(y : EuclideanSpace ℝ (Fin (m + 1))) (i.succAbove j)| ≤
        |(y : EuclideanSpace ℝ (Fin (m + 1))) i| := hi_max _ (Finset.mem_univ _)
    have hdiv : |cubeFaceUnproj i (-1) y j| ≤ 1 := by
      rw [cubeFaceUnproj, abs_div, abs_mul, abs_neg, abs_one, one_mul]
      exact (div_le_one (abs_pos.mpr hyi_ne)).mpr hj_le
    exact abs_le.mp hdiv
  · left
    have hs_pos : 0 < (1 : ℝ) * (y : EuclideanSpace ℝ (Fin (m + 1))) i := by linarith
    refine ⟨cubeFaceUnproj i 1 y, ?_, cubeFaceSphereMap_cubeFaceUnproj i (Or.inl rfl) hs_pos⟩
    intro j
    have hj_le : |(y : EuclideanSpace ℝ (Fin (m + 1))) (i.succAbove j)| ≤
        |(y : EuclideanSpace ℝ (Fin (m + 1))) i| := hi_max _ (Finset.mem_univ _)
    have hdiv : |cubeFaceUnproj i 1 y j| ≤ 1 := by
      rw [cubeFaceUnproj, abs_div, abs_mul, abs_one, one_mul]
      exact (div_le_one (abs_pos.mpr hyi_ne)).mpr hj_le
    exact abs_le.mp hdiv

private theorem abs_apply_lt_abs_apply_same_of_mem_cubeOpen {m : ℕ} {i : Fin (m + 1)} {s : ℝ}
    (hs : s = 1 ∨ s = -1) {w : Fin m → ℝ} (hw : w ∈ cubeOpen m) {k : Fin (m + 1)} (hk : k ≠ i) :
    |(cubeFaceSphereMap i hs w : EuclideanSpace ℝ (Fin (m + 1))) k| <
      |(cubeFaceSphereMap i hs w : EuclideanSpace ℝ (Fin (m + 1))) i| := by
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hu_pos : 0 < ‖cubeFaceEmbed i s w‖ :=
    zero_lt_one.trans_le (one_le_norm_cubeFaceEmbed i hs w)
  have hwj : |w j| < 1 := abs_lt.mpr (hw j)
  rw [cubeFaceSphereMap_apply_succAbove, cubeFaceSphereMap_apply_same, abs_div, abs_div,
    abs_norm, hs_abs]
  exact div_lt_div_of_pos_right hwj hu_pos

/-- Distinct cube faces `(i₁, s₁) ≠ (i₂, s₂)` have disjoint open face interiors on the unit
sphere. -/
theorem cubeFaceSphereMap_cubeOpen_inter_eq_empty {m : ℕ} {i₁ i₂ : Fin (m + 1)} {s₁ s₂ : ℝ}
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) (hne : i₁ ≠ i₂ ∨ s₁ ≠ s₂) :
    (cubeFaceSphereMap i₁ hs₁ '' cubeOpen m) ∩ (cubeFaceSphereMap i₂ hs₂ '' cubeOpen m) = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr ?_
  rintro y ⟨⟨w₁, hw₁, hy₁⟩, ⟨w₂, hw₂, hy₂⟩⟩
  by_cases hi : i₁ = i₂
  · subst hi
    have hs_ne : s₁ ≠ s₂ := hne.resolve_left (not_not.mpr rfl)
    have h1 : 0 < s₁ * (y : EuclideanSpace ℝ (Fin (m + 1))) i₁ :=
      hy₁ ▸ sign_mul_cubeFaceSphereMap_pos i₁ hs₁ w₁
    have h2 : 0 < s₂ * (y : EuclideanSpace ℝ (Fin (m + 1))) i₁ :=
      hy₂ ▸ sign_mul_cubeFaceSphereMap_pos i₁ hs₂ w₂
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
    · exact hs_ne rfl
    · linarith
    · linarith
    · exact hs_ne rfl
  · have hlt₁ : |(y : EuclideanSpace ℝ (Fin (m + 1))) i₂| <
        |(y : EuclideanSpace ℝ (Fin (m + 1))) i₁| :=
      hy₁ ▸ abs_apply_lt_abs_apply_same_of_mem_cubeOpen hs₁ hw₁ (Ne.symm hi)
    have hlt₂ : |(y : EuclideanSpace ℝ (Fin (m + 1))) i₁| <
        |(y : EuclideanSpace ℝ (Fin (m + 1))) i₂| :=
      hy₂ ▸ abs_apply_lt_abs_apply_same_of_mem_cubeOpen hs₂ hw₂ hi
    exact lt_asymm hlt₁ hlt₂

/-- For `1 ≤ m` (`dim ≥ 2`), the image of any affine coordinate hyperplane `{w | w j = c}` under
`cubeFaceSphereMap i hs` lies in a proper equator and therefore has `uniformSphereMeasure` zero. -/
theorem uniformSphereMeasure_cubeFaceSphereMap_coord_eq {m : ℕ} (hm : 1 ≤ m) (i : Fin (m + 1))
    {s : ℝ} (hs : s = 1 ∨ s = -1) (j : Fin m) (c : ℝ) :
    uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1)))
        (cubeFaceSphereMap i hs '' {w : Fin m → ℝ | w j = c}) = 0 := by
  let n : EuclideanSpace ℝ (Fin (m + 1)) :=
    EuclideanSpace.single (i.succAbove j) 1 - (c * s) • EuclideanSpace.single i 1
  have hn_ne : n ≠ 0 := by
    intro h0
    have hval : ⟪EuclideanSpace.single (i.succAbove j) (1 : ℝ), n⟫ = 0 := by simp [h0]
    have hcalc : ⟪EuclideanSpace.single (i.succAbove j) (1 : ℝ), n⟫ = 1 := by
      rw [EuclideanSpace.inner_single_left]
      simp [n, i.succAbove_ne j]
    linarith
  have hsub : cubeFaceSphereMap i hs '' {w : Fin m → ℝ | w j = c} ⊆
      {y : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 |
        ⟪n, (y : EuclideanSpace ℝ (Fin (m + 1)))⟫ = 0} := by
    rintro _ ⟨w, (hw : w j = c), rfl⟩
    have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [mem_ofPred_eq]
    simp only [n, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    rw [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left,
      RCLike.conj_to_real, one_mul, one_mul, cubeFaceSphereMap_apply_succAbove,
      cubeFaceSphereMap_apply_same, hw]
    have hmul : c * s * (s / ‖cubeFaceEmbed i s w‖) = c / ‖cubeFaceEmbed i s w‖ := by
      rw [← mul_div_assoc, mul_assoc, hs2, mul_one]
    rw [hmul, sub_self]
  have heq_zero : uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1)))
      {y : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 |
        ⟪n, (y : EuclideanSpace ℝ (Fin (m + 1)))⟫ = 0} = 0 :=
    uniformSphereMeasure_inner_eq_zero (by rw [finrank_euclideanSpace_fin]; omega) hn_ne
  exact measure_mono_null hsub heq_zero

/-- For `1 ≤ m`, the boundary `cubeSet m \ cubeOpen m` of a cube face maps to a set of
`uniformSphereMeasure` zero. -/
theorem uniformSphereMeasure_cubeFaceSphereMap_cubeSet_diff_cubeOpen {m : ℕ} (hm : 1 ≤ m)
    (i : Fin (m + 1)) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1)))
        (cubeFaceSphereMap i hs '' (cubeSet m \ cubeOpen m)) = 0 := by
  have hsub_dom : cubeSet m \ cubeOpen m ⊆
      ⋃ j : Fin m, ({w : Fin m → ℝ | w j = 1} ∪ {w : Fin m → ℝ | w j = -1}) := by
    rintro w ⟨hw_closed, hw_not_open⟩
    rw [mem_cubeOpen, not_forall] at hw_not_open
    obtain ⟨j, hj_not⟩ := hw_not_open
    have hj_cc := hw_closed j
    rw [mem_iUnion]
    refine ⟨j, ?_⟩
    rcases eq_or_lt_of_le hj_cc.2 with h1 | hlt1
    · exact Or.inl h1
    · right
      rcases eq_or_lt_of_le hj_cc.1 with hm1 | hgt
      · exact hm1.symm
      · exact absurd ⟨hgt, hlt1⟩ hj_not
  have himg_sub : cubeFaceSphereMap i hs '' (cubeSet m \ cubeOpen m) ⊆
      ⋃ j : Fin m,
        ((cubeFaceSphereMap i hs '' {w : Fin m → ℝ | w j = 1}) ∪
          (cubeFaceSphereMap i hs '' {w : Fin m → ℝ | w j = -1})) := by
    refine (image_mono hsub_dom).trans ?_
    rw [image_iUnion]
    exact iUnion_mono fun j ↦ (image_union _ _ _).subset
  refine measure_mono_null himg_sub ?_
  refine measure_iUnion_null_iff.mpr fun j ↦ measure_union_null ?_ ?_
  · exact uniformSphereMeasure_cubeFaceSphereMap_coord_eq hm i hs j 1
  · exact uniformSphereMeasure_cubeFaceSphereMap_coord_eq hm i hs j (-1)

/-- For `1 ≤ m` and distinct face pairs `(i₁, s₁) ≠ (i₂, s₂)`, the intersection of the two closed
spherical faces has `uniformSphereMeasure` zero. -/
theorem uniformSphereMeasure_cubeFaceSphereMap_cubeSet_inter_eq_zero {m : ℕ} (hm : 1 ≤ m)
    {i₁ i₂ : Fin (m + 1)} {s₁ s₂ : ℝ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (hne : i₁ ≠ i₂ ∨ s₁ ≠ s₂) :
    uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1)))
        ((cubeFaceSphereMap i₁ hs₁ '' cubeSet m) ∩
          (cubeFaceSphereMap i₂ hs₂ '' cubeSet m)) = 0 := by
  have hsub : (cubeFaceSphereMap i₁ hs₁ '' cubeSet m) ∩
        (cubeFaceSphereMap i₂ hs₂ '' cubeSet m) ⊆
      (cubeFaceSphereMap i₁ hs₁ '' (cubeSet m \ cubeOpen m)) ∪
        (cubeFaceSphereMap i₂ hs₂ '' (cubeSet m \ cubeOpen m)) := by
    rintro y ⟨⟨w₁, hw₁, hy₁⟩, ⟨w₂, hw₂, hy₂⟩⟩
    by_cases hw₁o : w₁ ∈ cubeOpen m
    · by_cases hw₂o : w₂ ∈ cubeOpen m
      · exfalso
        have hmem : y ∈ (cubeFaceSphereMap i₁ hs₁ '' cubeOpen m) ∩
            (cubeFaceSphereMap i₂ hs₂ '' cubeOpen m) :=
          ⟨⟨w₁, hw₁o, hy₁⟩, ⟨w₂, hw₂o, hy₂⟩⟩
        rw [cubeFaceSphereMap_cubeOpen_inter_eq_empty hs₁ hs₂ hne] at hmem
        exact hmem
      · exact Or.inr ⟨w₂, ⟨hw₂, hw₂o⟩, hy₂⟩
    · exact Or.inl ⟨w₁, ⟨hw₁, hw₁o⟩, hy₁⟩
  exact measure_mono_null hsub (measure_union_null
    (uniformSphereMeasure_cubeFaceSphereMap_cubeSet_diff_cubeOpen hm i₁ hs₁)
    (uniformSphereMeasure_cubeFaceSphereMap_cubeSet_diff_cubeOpen hm i₂ hs₂))

end CoverAndNullOverlaps

/-! ### Part 4: Two-Sided Lebesgue Measure Comparison via Radial Cones -/

section MeasureComparison

/-- Explicit lower dimensional constant `(√(m + 1))⁻¹ ^ (m + 1) / ((m + 1) * ω_{m+1})` in the
Lebesgue-to-sphere measure comparison on `cubeSet m`. -/
def cubeFaceMeasureLowerConst (m : ℕ) : ℝ :=
  (Real.sqrt ((m : ℝ) + 1))⁻¹ ^ (m + 1) /
    (((m : ℝ) + 1) * (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).real (ball 0 1))

theorem cubeFaceMeasureLowerConst_def (m : ℕ) :
    cubeFaceMeasureLowerConst m =
      (Real.sqrt ((m : ℝ) + 1))⁻¹ ^ (m + 1) /
        (((m : ℝ) + 1) *
          (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).real (ball 0 1)) := by
  rfl

/-- Explicit upper dimensional constant `1 / ((m + 1) * ω_{m+1})` in the Lebesgue-to-sphere
measure comparison on `cubeSet m`. -/
def cubeFaceMeasureUpperConst (m : ℕ) : ℝ :=
  1 / (((m : ℝ) + 1) * (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).real (ball 0 1))

theorem cubeFaceMeasureUpperConst_def (m : ℕ) :
    cubeFaceMeasureUpperConst m =
      1 / (((m : ℝ) + 1) *
        (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).real (ball 0 1)) := by
  rfl

/-- `cubeFaceMeasureLowerConst m` is strictly positive for every `m : ℕ`. -/
theorem cubeFaceMeasureLowerConst_pos (m : ℕ) : 0 < cubeFaceMeasureLowerConst m := by
  have hω : 0 < (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  rw [cubeFaceMeasureLowerConst_def]
  positivity

/-- `cubeFaceMeasureUpperConst m` is strictly positive for every `m : ℕ`. -/
theorem cubeFaceMeasureUpperConst_pos (m : ℕ) : 0 < cubeFaceMeasureUpperConst m := by
  have hω : 0 < (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  rw [cubeFaceMeasureUpperConst_def]
  positivity

/-- `cubeFaceMeasureLowerConst m ≤ cubeFaceMeasureUpperConst m` for every `m : ℕ`. -/
theorem cubeFaceMeasureLowerConst_le_upperConst (m : ℕ) :
    cubeFaceMeasureLowerConst m ≤ cubeFaceMeasureUpperConst m := by
  have hω : 0 < (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hsqrt : 1 ≤ Real.sqrt ((m : ℝ) + 1) :=
    Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hpow : (Real.sqrt ((m : ℝ) + 1))⁻¹ ^ (m + 1) ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hsqrt)
  rw [cubeFaceMeasureLowerConst_def, cubeFaceMeasureUpperConst_def]
  exact div_le_div_of_nonneg_right hpow (by positivity)

private def signedCoordPerm {m : ℕ} (i : Fin (m + 1)) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    (ℝ × (Fin m → ℝ)) ≃ᵐ EuclideanSpace ℝ (Fin (m + 1)) :=
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  (((Homeomorph.mulRight₀ s hs_ne).toMeasurableEquiv.prodCongr (MeasurableEquiv.refl _)).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i).symm).trans
    (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ))

private theorem signedCoordPerm_apply {m : ℕ} (i : Fin (m + 1)) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (p : ℝ × (Fin m → ℝ)) :
    signedCoordPerm i hs p =
      (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (i.insertNth (p.1 * s) p.2) :=
  rfl

private theorem measurePreserving_signedCoordPerm {m : ℕ} (i : Fin (m + 1)) {s : ℝ}
    (hs : s = 1 ∨ s = -1) :
    MeasurePreserving (signedCoordPerm i hs)
      ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) volume := by
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hmul : MeasurePreserving (Homeomorph.mulRight₀ s hs_ne).toMeasurableEquiv
      (volume : Measure ℝ) (volume : Measure ℝ) := by
    refine ⟨(Homeomorph.mulRight₀ s hs_ne).toMeasurableEquiv.measurable, ?_⟩
    change (volume : Measure ℝ).map (fun x : ℝ ↦ x * s) = volume
    rcases hs with rfl | rfl
    · rw [show (fun x : ℝ ↦ x * 1) = id from funext mul_one, Measure.map_id]
    · rw [show (fun x : ℝ ↦ x * (-1)) = Neg.neg from funext fun x ↦ by ring]
      exact Measure.map_neg_eq_self (volume : Measure ℝ)
  have hprod : MeasurePreserving
      ((Homeomorph.mulRight₀ s hs_ne).toMeasurableEquiv.prodCongr
        (MeasurableEquiv.refl (Fin m → ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
    hmul.prod (MeasurePreserving.id (volume : Measure (Fin m → ℝ)))
  have hpi : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i).symm
      ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ)))
      (volume : Measure (Fin (m + 1) → ℝ)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)) i).symm
  exact (PiLp.volume_preserving_toLp (Fin (m + 1))).comp (hpi.comp hprod)

private def facePyramid {m : ℕ} (i : Fin (m + 1)) (s R : ℝ) (E : Set (Fin m → ℝ)) :
    Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  {x | ∃ t ∈ Ioo (0 : ℝ) R, ∃ w ∈ E, x = t • cubeFaceEmbed i s w}

private theorem volume_facePyramid {m : ℕ} (i : Fin (m + 1)) {s : ℝ} (hs : s = 1 ∨ s = -1)
    {R : ℝ} (hR : 0 ≤ R) {E : Set (Fin m → ℝ)} (hE : MeasurableSet E) :
    volume (facePyramid i s R E) =
      ENNReal.ofReal (R ^ (m + 1) / ((m : ℝ) + 1)) * (volume : Measure (Fin m → ℝ)) E := by
  let Γ := signedCoordPerm i hs
  have hΓ_mp := measurePreserving_signedCoordPerm i hs
  let Q : Set (ℝ × (Fin m → ℝ)) := {p | p.1 ∈ Ioo (0 : ℝ) R ∧ p.1⁻¹ • p.2 ∈ E}
  have hQ_meas : MeasurableSet Q :=
    (measurableSet_Ioo.preimage measurable_fst).inter
      (hE.preimage (measurable_fst.inv.smul measurable_snd))
  have hpre : Γ ⁻¹' facePyramid i s R E = Q := by
    ext ⟨t, z⟩
    simp only [mem_preimage, facePyramid, Q, mem_ofPred_eq]
    constructor
    · rintro ⟨r, hr, w, hw, heq⟩
      have heq_coord : ∀ k, Γ (t, z) k = (r • cubeFaceEmbed i s w) k :=
        fun k ↦ congrArg (fun v : EuclideanSpace ℝ (Fin (m + 1)) ↦ v k) heq
      have ht_eq : t = r := by
        have h1 := heq_coord i
        simp only [Γ, signedCoordPerm_apply, EuclideanSpace.equiv,
          PiLp.coe_symm_continuousLinearEquiv, Fin.insertNth_apply_same, PiLp.smul_apply,
          cubeFaceEmbed_apply_same, smul_eq_mul] at h1
        have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
        exact mul_right_cancel₀ hs_ne h1
      subst ht_eq
      have hz_eq : z = t • w := by
        ext j
        have h2 := heq_coord (i.succAbove j)
        simpa [Γ, signedCoordPerm_apply, EuclideanSpace.equiv] using h2
      rw [hz_eq, inv_smul_smul₀ hr.1.ne']
      exact ⟨hr, hw⟩
    · rintro ⟨ht, hw⟩
      refine ⟨t, ht, t⁻¹ • z, hw, ?_⟩
      ext k
      refine i.succAboveCases ?_ (fun j ↦ ?_) k
      · simp [Γ, signedCoordPerm_apply, EuclideanSpace.equiv]
      · simp only [Γ, signedCoordPerm_apply, EuclideanSpace.equiv,
          PiLp.coe_symm_continuousLinearEquiv, Fin.insertNth_apply_succAbove, PiLp.smul_apply,
          cubeFaceEmbed_apply_succAbove, Pi.smul_apply, smul_eq_mul]
        exact (mul_inv_cancel_left₀ ht.1.ne' (z j)).symm
  have hvol_eq : volume (facePyramid i s R E) =
      ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) Q := by
    rw [← hΓ_mp.map_eq, Γ.map_apply, hpre]
  rw [hvol_eq, Measure.prod_apply hQ_meas]
  have hslice : ∀ t : ℝ, (volume : Measure (Fin m → ℝ)) (Prod.mk t ⁻¹' Q) =
      (Ioo (0 : ℝ) R).indicator
        (fun t ↦ ENNReal.ofReal (t ^ m) * (volume : Measure (Fin m → ℝ)) E) t := by
    intro t
    by_cases ht : t ∈ Ioo (0 : ℝ) R
    · rw [indicator_of_mem ht]
      have hset : Prod.mk t ⁻¹' Q = t • E := by
        ext z
        simp only [mem_preimage, Q, mem_ofPred_eq, ht, true_and, Set.mem_smul_set]
        exact ⟨fun hz ↦ ⟨t⁻¹ • z, hz, smul_inv_smul₀ ht.1.ne' z⟩,
          by rintro ⟨w, hw, rfl⟩; rwa [inv_smul_smul₀ ht.1.ne']⟩
      rw [hset, Measure.addHaar_smul volume t, Module.finrank_fin_fun ℝ, abs_pow,
        abs_of_pos ht.1]
    · rw [indicator_of_notMem ht]
      have hset : Prod.mk t ⁻¹' Q = ∅ := by
        ext z
        simp only [mem_preimage, Q, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        exact fun ht_in _ ↦ absurd ht_in ht
      simp [hset]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Ioo, lintegral_mul_const _ (by fun_prop),
    lintegral_ofReal_pow_Ioo m hR]

/-- Lower Lebesgue-to-sphere measure bound on `cubeSet m`: for every Borel measurable
`E ⊆ cubeSet m`,
`cubeFaceMeasureLowerConst m * volume.real E ≤ σ.real (cubeFaceSphereMap i hs '' E)`. -/
theorem uniformSphereMeasure_real_cubeFaceSphereMap_ge {m : ℕ} (i : Fin (m + 1)) {s : ℝ}
    (hs : s = 1 ∨ s = -1) {E : Set (Fin m → ℝ)} (hE_meas : MeasurableSet E)
    (hE_sub : E ⊆ cubeSet m) :
    cubeFaceMeasureLowerConst m * (volume : Measure (Fin m → ℝ)).real E ≤
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1)))).real
        (cubeFaceSphereMap i hs '' E) := by
  let V := EuclideanSpace ℝ (Fin (m + 1))
  let σ := uniformSphereMeasure V
  let S_E : Set (sphere (0 : V) 1) := cubeFaceSphereMap i hs '' E
  have hSE_meas : MeasurableSet S_E :=
    (measurableEmbedding_cubeFaceSphereMap i hs).measurableSet_image.mpr hE_meas
  set R : ℝ := (Real.sqrt ((m : ℝ) + 1))⁻¹
  have hsqrt_pos : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hR_pos : 0 < R := inv_pos.mpr hsqrt_pos
  have hsub : facePyramid i s R E ⊆ Ioo (0 : ℝ) 1 • (((↑) : sphere (0 : V) 1 → V) '' S_E) := by
    rintro _ ⟨t, ⟨ht0, htR⟩, w, hwE, rfl⟩
    have hu_ge : 1 ≤ ‖cubeFaceEmbed i s w‖ := one_le_norm_cubeFaceEmbed i hs w
    have hu_le : ‖cubeFaceEmbed i s w‖ ≤ Real.sqrt ((m : ℝ) + 1) :=
      norm_cubeFaceEmbed_le_sqrt i hs (hE_sub hwE)
    refine ⟨t * ‖cubeFaceEmbed i s w‖, ⟨by positivity, ?_⟩,
      (cubeFaceSphereMap i hs w : V), ⟨cubeFaceSphereMap i hs w, ⟨w, hwE, rfl⟩, rfl⟩, ?_⟩
    · calc t * ‖cubeFaceEmbed i s w‖
          ≤ t * Real.sqrt ((m : ℝ) + 1) := mul_le_mul_of_nonneg_left hu_le ht0.le
        _ < R * Real.sqrt ((m : ℝ) + 1) := mul_lt_mul_of_pos_right htR hsqrt_pos
        _ = 1 := inv_mul_cancel₀ hsqrt_pos.ne'
    · dsimp only
      rw [coe_cubeFaceSphereMap, smul_smul,
        mul_inv_cancel_right₀ (zero_lt_one.trans_le hu_ge).ne']
  have hineq : ENNReal.ofReal (R ^ (m + 1) / ((m : ℝ) + 1)) *
        (volume : Measure (Fin m → ℝ)) E ≤
      σ S_E * volume (ball (0 : V) 1) := by
    rw [← volume_facePyramid i hs hR_pos.le hE_meas, ← volume_Ioo_smul_sphere_eq hSE_meas]
    exact measure_mono hsub
  have hω_pos : 0 < (volume : Measure V).real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have htopR : σ S_E * volume (ball (0 : V) 1) ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top σ S_E) measure_ball_lt_top.ne
  have hreal := ENNReal.toReal_mono htopR hineq
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
  simp only [← measureReal_def] at hreal
  rw [cubeFaceMeasureLowerConst_def, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc R ^ (m + 1) * (volume : Measure (Fin m → ℝ)).real E
      = (R ^ (m + 1) / ((m : ℝ) + 1) * (volume : Measure (Fin m → ℝ)).real E) *
          ((m : ℝ) + 1) := by field_simp
    _ ≤ (σ.real S_E * (volume : Measure V).real (ball 0 1)) * ((m : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hreal (by positivity)
    _ = σ.real S_E * (((m : ℝ) + 1) * (volume : Measure V).real (ball 0 1)) := by ring

/-- Upper Lebesgue-to-sphere measure bound: for every Borel measurable `E : Set (Fin m → ℝ)` of
finite Lebesgue measure,
`σ.real (cubeFaceSphereMap i hs '' E) ≤ cubeFaceMeasureUpperConst m * volume.real E`. -/
theorem uniformSphereMeasure_real_cubeFaceSphereMap_le {m : ℕ} (i : Fin (m + 1)) {s : ℝ}
    (hs : s = 1 ∨ s = -1) {E : Set (Fin m → ℝ)} (hE_meas : MeasurableSet E)
    (hE_fin : (volume : Measure (Fin m → ℝ)) E ≠ ⊤) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1)))).real
        (cubeFaceSphereMap i hs '' E) ≤
      cubeFaceMeasureUpperConst m * (volume : Measure (Fin m → ℝ)).real E := by
  let V := EuclideanSpace ℝ (Fin (m + 1))
  let σ := uniformSphereMeasure V
  let S_E : Set (sphere (0 : V) 1) := cubeFaceSphereMap i hs '' E
  have hSE_meas : MeasurableSet S_E :=
    (measurableEmbedding_cubeFaceSphereMap i hs).measurableSet_image.mpr hE_meas
  have hsub : Ioo (0 : ℝ) 1 • (((↑) : sphere (0 : V) 1 → V) '' S_E) ⊆ facePyramid i s 1 E := by
    rintro _ ⟨r, ⟨hr0, hr1⟩, _, ⟨_, ⟨w, hwE, rfl⟩, rfl⟩, rfl⟩
    have hu_ge : 1 ≤ ‖cubeFaceEmbed i s w‖ := one_le_norm_cubeFaceEmbed i hs w
    refine ⟨r * ‖cubeFaceEmbed i s w‖⁻¹, ⟨by positivity, ?_⟩, w, hwE, ?_⟩
    · calc r * ‖cubeFaceEmbed i s w‖⁻¹ ≤ r * 1 :=
            mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hu_ge) hr0.le
        _ < 1 := by linarith
    · dsimp only
      rw [coe_cubeFaceSphereMap, smul_smul]
  have hineq : σ S_E * volume (ball (0 : V) 1) ≤
      ENNReal.ofReal ((1 : ℝ) ^ (m + 1) / ((m : ℝ) + 1)) * (volume : Measure (Fin m → ℝ)) E := by
    rw [← volume_Ioo_smul_sphere_eq hSE_meas, ← volume_facePyramid i hs zero_le_one hE_meas]
    exact measure_mono hsub
  have hω_pos : 0 < (volume : Measure V).real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have htopR : ENNReal.ofReal ((1 : ℝ) ^ (m + 1) / ((m : ℝ) + 1)) *
      (volume : Measure (Fin m → ℝ)) E ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE_fin
  have hreal := ENNReal.toReal_mono htopR hineq
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, one_pow,
    ENNReal.toReal_ofReal (by positivity)] at hreal
  simp only [← measureReal_def] at hreal
  rw [cubeFaceMeasureUpperConst_def, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc σ.real S_E * (((m : ℝ) + 1) * (volume : Measure V).real (ball 0 1))
      = (σ.real S_E * (volume : Measure V).real (ball 0 1)) * ((m : ℝ) + 1) := by ring
    _ ≤ (1 / ((m : ℝ) + 1) * (volume : Measure (Fin m → ℝ)).real E) * ((m : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hreal (by positivity)
    _ = 1 * (volume : Measure (Fin m → ℝ)).real E := by field_simp

/-- Upper Lebesgue-to-sphere measure bound on `cubeSet m`: for every Borel measurable
`E ⊆ cubeSet m`,
`σ.real (cubeFaceSphereMap i hs '' E) ≤ cubeFaceMeasureUpperConst m * volume.real E`. -/
theorem uniformSphereMeasure_real_cubeFaceSphereMap_le_of_subset {m : ℕ} (i : Fin (m + 1))
    {s : ℝ} (hs : s = 1 ∨ s = -1) {E : Set (Fin m → ℝ)} (hE_meas : MeasurableSet E)
    (hE_sub : E ⊆ cubeSet m) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1)))).real
        (cubeFaceSphereMap i hs '' E) ≤
      cubeFaceMeasureUpperConst m * (volume : Measure (Fin m → ℝ)).real E := by
  refine uniformSphereMeasure_real_cubeFaceSphereMap_le i hs hE_meas ?_
  refine ne_top_of_le_ne_top ?_ (measure_mono hE_sub)
  rw [volume_cubeSet]
  exact ENNReal.pow_ne_top ENNReal.ofNat_ne_top

/-- Two-sided Lebesgue measure comparison on `cubeSet m`: there exist dimensional constants
`0 < c_m ≤ C_m` such that for every face `(i, s)` and every Borel measurable `E ⊆ cubeSet m`,
`c_m * volume.real E ≤ σ.real (cubeFaceSphereMap i hs '' E) ≤ C_m * volume.real E`. -/
theorem exists_cubeFaceSphereMap_measure_real_bounds (m : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ (i : Fin (m + 1)) {s : ℝ} (hs : s = 1 ∨ s = -1) ⦃E : Set (Fin m → ℝ)⦄,
        MeasurableSet E → E ⊆ cubeSet m →
          c * (volume : Measure (Fin m → ℝ)).real E ≤
            (uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1)))).real
              (cubeFaceSphereMap i hs '' E) ∧
          (uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1)))).real
            (cubeFaceSphereMap i hs '' E) ≤
            C * (volume : Measure (Fin m → ℝ)).real E := by
  exact ⟨cubeFaceMeasureLowerConst m, cubeFaceMeasureUpperConst m,
    cubeFaceMeasureLowerConst_pos m, cubeFaceMeasureLowerConst_le_upperConst m,
    fun i s hs E hE_meas hE_sub ↦
      ⟨uniformSphereMeasure_real_cubeFaceSphereMap_ge (s := s) (E := E) i hs hE_meas hE_sub,
        uniformSphereMeasure_real_cubeFaceSphereMap_le_of_subset (s := s) (E := E) i hs
          hE_meas hE_sub⟩⟩

end MeasureComparison

/-! ### Part 5: Concrete Sanity Checks on `S¹` (`m = 1`) and `S²` (`m = 2`) -/

section SanityChecks

/-- Concrete sanity check on `S¹ ⊆ ℝ²` (`m = 1`): `cubeFaceSphereMap 0 (+1)` maps `0` to the basis
vector `e₀`, separates opposite open faces, and maps `cubeSet 1 = [-1, 1]` to an arc whose
normalized measure lies strictly between `1 / 8` and `1 / 3`. -/
theorem cubeFaceSphereMap_circle_sanity :
    (cubeFaceSphereMap (0 : Fin 2) (Or.inl rfl) 0 : EuclideanSpace ℝ (Fin 2)) =
        EuclideanSpace.single 0 1 ∧
      (cubeFaceSphereMap (0 : Fin 2) (Or.inl rfl) '' cubeOpen 1) ∩
        (cubeFaceSphereMap (0 : Fin 2) (Or.inr rfl) '' cubeOpen 1) = ∅ ∧
      (1 / 8 : ℝ) <
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).real
          (cubeFaceSphereMap (0 : Fin 2) (Or.inl rfl) '' cubeSet 1) ∧
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).real
        (cubeFaceSphereMap (0 : Fin 2) (Or.inl rfl) '' cubeSet 1) < 1 / 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext k
    fin_cases k
    · have hnorm : ‖cubeFaceEmbed (0 : Fin 2) 1 0‖ = 1 := by
        have hsq := norm_sq_cubeFaceEmbed (0 : Fin 2) 1 0
        simp only [one_pow, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Finset.sum_const_zero, add_zero] at hsq
        nlinarith [norm_nonneg (cubeFaceEmbed (0 : Fin 2) 1 0)]
      change (cubeFaceSphereMap (0 : Fin 2) (Or.inl rfl) 0 : EuclideanSpace ℝ (Fin 2)) 0 =
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0
      rw [cubeFaceSphereMap_apply_same, hnorm, div_one, PiLp.single_apply]
      simp
    · change (cubeFaceSphereMap (0 : Fin 2) (Or.inl rfl) 0 : EuclideanSpace ℝ (Fin 2))
          ((0 : Fin 2).succAbove 0) = (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1
      rw [cubeFaceSphereMap_apply_succAbove, Pi.zero_apply, zero_div, PiLp.single_apply]
      simp
  · exact cubeFaceSphereMap_cubeOpen_inter_eq_empty (Or.inl rfl) (Or.inr rfl)
      (Or.inr (by norm_num))
  · have hge := uniformSphereMeasure_real_cubeFaceSphereMap_ge (m := 1) (0 : Fin 2) (Or.inl rfl)
      (measurableSet_cubeSet 1) Subset.rfl
    have hball : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (ball 0 1) = Real.pi := by
      rw [measureReal_def, EuclideanSpace.volume_ball_fin_two]
      simp [Real.pi_pos.le]
    change cubeFaceMeasureLowerConst 1 * (volume : Measure (Fin 1 → ℝ)).real (cubeSet 1) ≤
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).real
        (cubeFaceSphereMap (0 : Fin 2) (Or.inl rfl) '' cubeSet 1) at hge
    rw [volume_real_cubeSet, cubeFaceMeasureLowerConst_def, hball] at hge
    have hsqrt : (Real.sqrt (((1 : ℕ) : ℝ) + 1))⁻¹ ^ 2 = 1 / 2 := by
      rw [inv_pow, Real.sq_sqrt (by positivity)]
      norm_num
    rw [hsqrt] at hge
    have hlhs : ((1 / 2 : ℝ) / ((((1 : ℕ) : ℝ) + 1) * Real.pi)) * (2 : ℝ) ^ 1 =
        1 / (2 * Real.pi) := by
      push_cast
      field_simp [Real.pi_pos.ne']
      ring
    rw [hlhs] at hge
    have hpi : (1 / 8 : ℝ) < 1 / (2 * Real.pi) :=
      (div_lt_div_iff₀ (by norm_num) (by positivity)).mpr (by linarith [Real.pi_lt_four])
    exact hpi.trans_le hge
  · have hfin : (volume : Measure (Fin 1 → ℝ)) (cubeSet 1) ≠ ⊤ := by
      rw [volume_cubeSet]; norm_num
    have hle := uniformSphereMeasure_real_cubeFaceSphereMap_le (m := 1) (0 : Fin 2) (Or.inl rfl)
      (measurableSet_cubeSet 1) hfin
    have hball : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (ball 0 1) = Real.pi := by
      rw [measureReal_def, EuclideanSpace.volume_ball_fin_two]
      simp [Real.pi_pos.le]
    change (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).real
        (cubeFaceSphereMap (0 : Fin 2) (Or.inl rfl) '' cubeSet 1) ≤
      cubeFaceMeasureUpperConst 1 * (volume : Measure (Fin 1 → ℝ)).real (cubeSet 1) at hle
    rw [volume_real_cubeSet, cubeFaceMeasureUpperConst_def, hball] at hle
    have hrhs : (1 / ((((1 : ℕ) : ℝ) + 1) * Real.pi)) * (2 : ℝ) ^ 1 = 1 / Real.pi := by
      push_cast
      field_simp [Real.pi_pos.ne']
      ring
    rw [hrhs] at hle
    have hpi : 1 / Real.pi < 1 / 3 :=
      (div_lt_div_iff₀ Real.pi_pos (by norm_num)).mpr (by linarith [Real.pi_gt_three])
    exact hle.trans_lt hpi

/-- Concrete sanity check on `S² ⊆ ℝ³` (`m = 2`, `d = 3`): the positive face chart maps `cubeSet 2`
to a spherical patch of positive measure `< 1`, sends the coordinate line `{w | w 0 = 0}` to a null
set, and the automatic diameter lower bound gives `1 / 4 ≤ Metric.diam` for every open hemisphere
on `S²`. -/
theorem cubeFaceSphereMap_twoSphere_sanity :
    0 < (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).real
          (cubeFaceSphereMap (0 : Fin 3) (Or.inl rfl) '' cubeSet 2) ∧
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).real
          (cubeFaceSphereMap (0 : Fin 3) (Or.inl rfl) '' cubeSet 2) < 1 ∧
      uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
          (cubeFaceSphereMap (0 : Fin 3) (Or.inl rfl) '' {w : Fin 2 → ℝ | w 0 = 0}) = 0 ∧
      (1 / 4 : ℝ) ≤
        Metric.diam (Metric.openHemisphere (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hge := uniformSphereMeasure_real_cubeFaceSphereMap_ge (0 : Fin 3) (Or.inl rfl)
      (measurableSet_cubeSet 2) Subset.rfl
    have hpos : 0 < cubeFaceMeasureLowerConst 2 *
        (volume : Measure (Fin 2 → ℝ)).real (cubeSet 2) := by
      rw [volume_real_cubeSet]
      exact mul_pos (cubeFaceMeasureLowerConst_pos 2) (by norm_num)
    exact hpos.trans_le hge
  · have hfin : (volume : Measure (Fin 2 → ℝ)) (cubeSet 2) ≠ ⊤ := by
      rw [volume_cubeSet]; norm_num
    have hle := uniformSphereMeasure_real_cubeFaceSphereMap_le (0 : Fin 3) (Or.inl rfl)
      (measurableSet_cubeSet 2) hfin
    have hball : (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (ball 0 1) =
        Real.pi * 4 / 3 := by
      rw [measureReal_def, EuclideanSpace.volume_ball_fin_three]
      simp [ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
    change (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).real
        (cubeFaceSphereMap (0 : Fin 3) (Or.inl rfl) '' cubeSet 2) ≤
      cubeFaceMeasureUpperConst 2 * (volume : Measure (Fin 2 → ℝ)).real (cubeSet 2) at hle
    rw [volume_real_cubeSet, cubeFaceMeasureUpperConst_def, hball] at hle
    have hlt : (1 / ((((2 : ℕ) : ℝ) + 1) * (Real.pi * 4 / 3))) * (2 : ℝ) ^ 2 < 1 := by
      have h2 : (1 / ((((2 : ℕ) : ℝ) + 1) * (Real.pi * 4 / 3))) * (2 : ℝ) ^ 2 =
          1 / Real.pi := by
        push_cast
        field_simp [Real.pi_pos.ne']
        ring
      rw [h2]
      exact (div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
    exact hle.trans_lt hlt
  · exact uniformSphereMeasure_cubeFaceSphereMap_coord_eq (by omega) (0 : Fin 3) (Or.inl rfl) 0 0
  · set e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
    have he₀ : e₀ ≠ 0 := by
      intro h
      have hval : ⟪EuclideanSpace.single (0 : Fin 3) (1 : ℝ), e₀⟫ = 0 := by simp [h]
      have hcalc : ⟪EuclideanSpace.single (0 : Fin 3) (1 : ℝ), e₀⟫ = 1 := by
        rw [EuclideanSpace.inner_single_left]
        simp [e₀]
      linarith
    have hmeas : (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).real
        (Metric.openHemisphere e₀) = 1 / 2 := by
      rw [measureReal_def, uniformSphereMeasure_openHemisphere
        (by rw [finrank_euclideanSpace_fin]; omega) he₀]
      norm_num
    have hdiam := diam_ge_of_uniformSphereMeasure_real_pos (d := 3) (by omega)
      (V := Metric.openHemisphere e₀) (by rw [hmeas]; norm_num)
    rw [hmeas] at hdiam
    have hval : (2 : ℝ) ^ (-((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 1)) *
        (1 / 2 : ℝ) ^ ((1 : ℝ) / (((3 : ℕ) : ℝ) - 1)) = 1 / 4 := by
      push_cast
      have h1 : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
      rw [h1, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
      norm_num
    rwa [hval] at hdiam

end SanityChecks

end PaperLib.MeasureTheory
