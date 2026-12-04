module

public import PaperLib.Geometry.Euclidean.DirectionalCone
public import PaperLib.Geometry.Sphere.CapVolume
public import PaperLib.Geometry.SpherePacking.KissingNumber
public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation

import PaperLib.Geometry.Sphere.Covering
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Directional Cone Coverings, Strict Kissing-Number Bounds, and Voronoi Cell Diameters

This module combines Euclidean ball-packing volume bounds, Householder reflections, and
orthogonal cone projections to establish finite directional cone coverings of Euclidean space
with explicit exponential cardinality bounds, measure lower bounds on ball-cone intersections,
and uniform Voronoi cell radius and diameter bounds under acute directional cone coverings:

1. **Strict kissing-number bound (`EuclideanGeometry.kissingNumber_lt_three_pow`)**: in every
   dimension `d : ℕ`, inserting the center sphere into a maximal unit kissing configuration
   around `0` yields `kissingNumber d + 1 ≤ 3 ^ d`, hence `kissingNumber d < 3 ^ d`.
2. **Directional cone coverings (`Metric.exists_finset_directionalCone_cover`,
   `Metric.exists_finset_directionalCone_cover_pi_div_eight`)**: for any `d ≥ 1` and half-angle
   `θ ∈ (0, π]`, a maximal strictly `2 * sin (θ / 2)`-separated subset of the unit sphere yields
   a nonempty finite unit-vector cover `C` of `EuclideanSpace ℝ (Fin d)` by directional cones
   at arbitrary apex `x` with `(C.card : ℝ) ≤ (1 + 2 / (2 * sin (θ / 2))) ^ d`; specializing to
   `θ = π / 8` gives `C.card ≤ 7 ^ d`.
3. **Ball-cone measure lower bound (`Metric.volume_ball_inter_directionalCone_ge`)**: invariance of
   `volume.real (ball x R ∩ directionalCone x u θ)` under translations and Householder reflections
   between unit vectors shows every unit-direction cone captures at least a `1 / C.card` share
   of `volume.real (ball x R)` for any unit cone cover `C`.
4. **Voronoi cell radius and diameter bounds (`Metric.exists_dist_le_of_directionalCone_cover`,
   `Metric.voronoiCell_dist_le_of_directionalCone_cover`,
   `Metric.diam_voronoiCell_le_of_directionalCone_cover`)**: in any real inner product space `E`,
   if cones of half-angle `0 ≤ θ < π / 4` cover `E` around `x` and each cone contains a site
   `s i ∈ S \ {x}`, then every `y ∈ voronoiCell S x` satisfies `dist y x ≤ M / (2 * cos (2 * θ))`
   and `diam (voronoiCell S x) ≤ M / cos (2 * θ)` (in particular `≤ √2 * M` at `θ = π / 8`),
   with explicit sharpness counterexamples at `θ = π / 4` on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `EuclideanGeometry.kissingNumber_lt_three_pow`: strict upper bound `kissingNumber d < 3 ^ d`.
* `Metric.exists_finset_directionalCone_cover`,
  `Metric.exists_finset_directionalCone_cover_pi_div_eight`: finite unit-vector directional cone
  coverings with cardinality bounds `(1 + 2 / (2 * sin (θ / 2))) ^ d` and `7 ^ d`.
* `Metric.volume_ball_inter_directionalCone_eq`, `Metric.volume_ball_inter_directionalCone_ge`,
  `Metric.volume_ball_inter_directionalCone_pi_div_eight_ge`: isometry invariance and lower
  volume bounds for ball-cone intersections.
* `EuclideanGeometry.norm_mul_norm_mul_cos_two_mul_le_inner`,
  `EuclideanGeometry.norm_le_div_two_mul_cos_of_mem_directionalCone`: inner-product and Voronoi
  distance estimates for pairs of points sharing an acute directional cone.
* `Metric.exists_dist_le_of_directionalCone_cover`,
  `Metric.voronoiCell_dist_le_of_directionalCone_cover`,
  `Metric.voronoiCell_dist_le_sup'_of_directionalCone_cover`,
  `Metric.diam_voronoiCell_le_of_directionalCone_cover`,
  `Metric.diam_voronoiCell_le_sup'_of_directionalCone_cover`,
  `Metric.diam_voronoiCell_le_pi_div_eight_of_directionalCone_cover`: Voronoi cell distance and
  diameter bounds under directional cone coverings.
* `Metric.exists_voronoiCell_diam_le_pi_div_eight_euclideanFinTwo`,
  `Metric.exists_unbounded_voronoiCell_at_pi_div_four_euclideanFinTwo`,
  `Metric.exists_voronoiCell_diam_gt_at_pi_div_four_euclideanFinTwo`: non-vacuity and sharpness
  witnesses on `EuclideanSpace ℝ (Fin 2)`.
-/

public section

open MeasureTheory Metric Real Set
open scoped InnerProductSpace

/-! ### Packing Volume Helper and Strict Kissing-Number Bound -/

private theorem card_finset_le_ratio_pow_of_pairwise_dist {d : ℕ} {r R : ℝ}
    (hr : 0 < r) (hR : 0 ≤ R) {x : EuclideanSpace ℝ (Fin d)}
    {F : Finset (EuclideanSpace ℝ (Fin d))}
    (hpair : (F : Set (EuclideanSpace ℝ (Fin d))).Pairwise fun y₁ y₂ ↦ 2 * r ≤ dist y₁ y₂)
    (hdist : ∀ y ∈ F, dist x y ≤ R) :
    (F.card : ℝ) ≤ ((R + r) / r) ^ d := by
  have hRr : 0 < R + r := by linarith
  have hdisj : (F : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint fun y ↦ ball y r :=
    fun y₁ hy₁ y₂ hy₂ hne ↦ Metric.ball_disjoint_ball <| by
      linarith [hpair hy₁ hy₂ hne]
  have hsub : (⋃ y ∈ F, ball y r) ⊆ ball x (R + r) := by
    intro z hz
    rcases Set.mem_iUnion₂.mp hz with ⟨y, hyF, hzy⟩
    rw [mem_ball] at hzy ⊢
    linarith [dist_triangle z y x, dist_comm x y, hdist y hyF]
  have hvol_le : volume.real (⋃ y ∈ F, ball y r) ≤ volume.real (ball x (R + r)) :=
    measureReal_mono hsub measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)
    (fun _ _ ↦ measure_ball_lt_top.ne)] at hvol_le
  have hball_eq : ∀ z : EuclideanSpace ℝ (Fin d), ∀ ρ > 0,
      volume.real (ball z ρ) = unitBallVolume d * ρ ^ d := fun z ρ hρ ↦ by
    rw [Measure.real_def, Measure.addHaar_ball_center, ← Measure.real_def,
      volume_real_ball_euclideanSpace_of_pos d hρ]
  simp_rw [hball_eq _ r hr, hball_eq x (R + r) hRr, Finset.sum_const, nsmul_eq_mul] at hvol_le
  have hvol_pos : 0 < unitBallVolume d := unitBallVolume_pos d
  rw [div_pow, le_div_iff₀ (pow_pos hr d)]
  nlinarith

namespace EuclideanGeometry

/-- In every dimension `d : ℕ`, the Euclidean kissing number satisfies
`kissingNumber d < 3 ^ d`. -/
theorem kissingNumber_lt_three_pow (d : ℕ) : kissingNumber d < 3 ^ d := by
  obtain ⟨S, hS_fin, hS_card, hS_kiss⟩ := exists_isKissingConfiguration_ncard_eq_kissingNumber d
  have hpack := hS_kiss.insert_isSpherePacking
  let F₀ : Finset (EuclideanSpace ℝ (Fin d)) := hS_fin.toFinset
  have h0_notMem : (0 : EuclideanSpace ℝ (Fin d)) ∉ F₀ := by
    intro h0
    have h0S : (0 : EuclideanSpace ℝ (Fin d)) ∈ S := hS_fin.mem_toFinset.mp h0
    have hd0 := hS_kiss.dist_eq h0S
    rw [dist_self] at hd0
    linarith
  let F : Finset (EuclideanSpace ℝ (Fin d)) := insert 0 F₀
  have hF_card : F.card = S.ncard + 1 := by
    rw [Finset.card_insert_of_notMem h0_notMem, ← Set.ncard_coe_finset, hS_fin.coe_toFinset]
  have hF_sub : (F : Set (EuclideanSpace ℝ (Fin d))) ⊆ insert 0 S := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy0
    · exact Set.mem_insert 0 S
    · exact Set.mem_insert_of_mem 0 (hS_fin.mem_toFinset.mp hy0)
  have hpair : (F : Set (EuclideanSpace ℝ (Fin d))).Pairwise fun y₁ y₂ ↦ 2 * 1 ≤ dist y₁ y₂ :=
    hpack.2.mono hF_sub
  have hdist : ∀ y ∈ F, dist (0 : EuclideanSpace ℝ (Fin d)) y ≤ 2 := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy0
    · simp
    · simpa using (hS_kiss.dist_eq (hS_fin.mem_toFinset.mp hy0)).le
  have hle := card_finset_le_ratio_pow_of_pairwise_dist zero_lt_one (by norm_num) hpair hdist
  have hpow : (((2 : ℝ) + 1) / 1) ^ d = ((3 ^ d : ℕ) : ℝ) := by
    norm_num
  rw [hpow, hF_card] at hle
  have hnat : S.ncard + 1 ≤ 3 ^ d := by exact_mod_cast hle
  omega

end EuclideanGeometry

/-! ### Finite Directional Cone Coverings on Euclidean Space -/

namespace Metric

/-- For any positive dimension `d ≥ 1` and half-angle `θ ∈ (0, π]`, there exists a nonempty
finite set `C` of unit vectors in `EuclideanSpace ℝ (Fin d)` whose directional cones of half-angle
`θ` cover the entire space at every apex `x`, with
`(C.card : ℝ) ≤ (1 + 2 / (2 * Real.sin (θ / 2))) ^ d`. -/
theorem exists_finset_directionalCone_cover {d : ℕ} (hd : 1 ≤ d) {θ : ℝ}
    (hθ : θ ∈ Set.Ioc 0 Real.pi) :
    ∃ C : Finset (EuclideanSpace ℝ (Fin d)),
      (∀ u ∈ C, ‖u‖ = 1) ∧ C.Nonempty ∧
        (∀ x : EuclideanSpace ℝ (Fin d),
          (⋃ u ∈ C, EuclideanGeometry.directionalCone x u θ) = Set.univ) ∧
        (C.card : ℝ) ≤ (1 + 2 / (2 * Real.sin (θ / 2))) ^ d := by
  let ρ : ℝ := 2 * Real.sin (θ / 2)
  have hθ2_pos : 0 < θ / 2 := half_pos hθ.1
  have hθ2_le : θ / 2 ≤ Real.pi / 2 := by linarith [hθ.2]
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi hθ2_pos (lt_of_le_of_lt hθ2_le (half_lt_self Real.pi_pos))
  have hρ_pos : 0 < ρ := mul_pos two_pos hsin_pos
  have hratio : (1 + ρ / 2) / (ρ / 2) = 1 + 2 / ρ := by
    field_simp [hρ_pos.ne']
    ring
  let IsSep : Finset (EuclideanSpace ℝ (Fin d)) → Prop := fun F ↦
    (∀ u ∈ F, ‖u‖ = 1) ∧
      (F : Set (EuclideanSpace ℝ (Fin d))).Pairwise fun u v ↦ ρ < dist u v
  have hcard_le : ∀ F : Finset (EuclideanSpace ℝ (Fin d)),
      IsSep F → (F.card : ℝ) ≤ (1 + 2 / ρ) ^ d := by
    intro F hF
    have hpair : (F : Set (EuclideanSpace ℝ (Fin d))).Pairwise
        fun u v ↦ 2 * (ρ / 2) ≤ dist u v :=
      fun u hu v hv hne ↦ by
        rw [show 2 * (ρ / 2) = ρ by ring]
        exact (hF.2 hu hv hne).le
    have hdist : ∀ u ∈ F, dist (0 : EuclideanSpace ℝ (Fin d)) u ≤ 1 := by
      intro u hu
      rw [dist_zero_left, hF.1 u hu]
    simpa only [hratio] using
      card_finset_le_ratio_pow_of_pairwise_dist (half_pos hρ_pos) zero_le_one hpair hdist
  let cardSet : Set ℕ := { n : ℕ | ∃ F : Finset (EuclideanSpace ℝ (Fin d)), F.card = n ∧ IsSep F }
  have hbdd : BddAbove cardSet :=
    ⟨⌊(1 + 2 / ρ) ^ d⌋₊, fun _ ⟨F, hFc, hFs⟩ ↦ hFc ▸ Nat.le_floor (hcard_le F hFs)⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have h1_mem : (1 : ℕ) ∈ cardSet := by
    refine ⟨{e₀}, Finset.card_singleton e₀, ?_, by simp⟩
    intro u hu
    rw [Finset.mem_singleton] at hu
    exact hu ▸ he₀_norm
  obtain ⟨C, hC_card, hC_sep⟩ := Nat.sSup_mem ⟨1, h1_mem⟩ hbdd
  have hC_ne : C.Nonempty := by
    rw [← Finset.card_pos, hC_card]
    exact lt_of_lt_of_le Nat.zero_lt_one (le_csSup hbdd h1_mem)
  have hmax : ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 → ∃ u ∈ C, dist v u ≤ ρ := by
    intro v hv
    by_contra! hfar
    have hv_notMem : v ∉ C := fun hvC ↦ by
      have hlt := hfar v hvC
      rw [dist_self] at hlt
      linarith
    have hins_sep : IsSep (insert v C) := by
      refine ⟨?_, ?_⟩
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | huC
        · exact hv
        · exact hC_sep.1 u huC
      · rw [Finset.coe_insert]
        refine hC_sep.2.insert fun u huC _ ↦ ⟨hfar u huC, ?_⟩
        rw [dist_comm]
        exact hfar u huC
    have hins_mem : (insert v C).card ∈ cardSet := ⟨insert v C, rfl, hins_sep⟩
    have hle_sup := le_csSup hbdd hins_mem
    rw [Finset.card_insert_of_notMem hv_notMem, hC_card] at hle_sup
    omega
  refine ⟨C, hC_sep.1, hC_ne, ?_, hcard_le C hC_sep⟩
  intro x
  ext y
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  by_cases hyx : y = x
  · subst hyx
    obtain ⟨u, huC⟩ := hC_ne
    exact ⟨u, huC, EuclideanGeometry.self_mem_directionalCone y u θ⟩
  · let r : ℝ := ‖y - x‖
    have hr_pos : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
    let v : EuclideanSpace ℝ (Fin d) := r⁻¹ • (y - x)
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_pos.ne']
    obtain ⟨u, huC, hdist_vu⟩ := hmax v hv_norm
    have hu_norm : ‖u‖ = 1 := hC_sep.1 u huC
    have hchord : 2 * Real.sin (InnerProductGeometry.angle v u / 2) ≤ 2 * Real.sin (θ / 2) := by
      rw [← InnerProductGeometry.norm_sub_eq_two_mul_sin_half_angle hv_norm hu_norm, ← dist_eq_norm]
      exact hdist_vu
    have hsin_le : Real.sin (InnerProductGeometry.angle v u / 2) ≤ Real.sin (θ / 2) := by
      linarith
    have hang_mem : InnerProductGeometry.angle v u / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [InnerProductGeometry.angle_nonneg v u, Real.pi_pos],
       by linarith [InnerProductGeometry.angle_le_pi v u]⟩
    have hθ2_mem : θ / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], hθ2_le⟩
    have hang_half_le : InnerProductGeometry.angle v u / 2 ≤ θ / 2 :=
      (Real.strictMonoOn_sin.le_iff_le hang_mem hθ2_mem).mp hsin_le
    have hang_le : InnerProductGeometry.angle v u ≤ θ := by linarith
    have hcos_le : Real.cos θ ≤ ⟪u, v⟫_ℝ := by
      have h1 : Real.cos θ ≤ Real.cos (InnerProductGeometry.angle v u) :=
        Real.antitoneOn_cos
          ⟨InnerProductGeometry.angle_nonneg v u, InnerProductGeometry.angle_le_pi v u⟩
          ⟨hθ.1.le, hθ.2⟩ hang_le
      rwa [← InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hv_norm hu_norm,
        real_inner_comm] at h1
    refine ⟨u, huC, ?_⟩
    rw [EuclideanGeometry.mem_directionalCone_iff]
    have hmul := mul_le_mul_of_nonneg_left hcos_le hr_pos.le
    rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul] at hmul
    exact hmul

/-- In every positive dimension `d ≥ 1`, `EuclideanSpace ℝ (Fin d)` admits a nonempty finite
unit-vector covering `C` by directional cones of half-angle `π / 8` with cardinality
`C.card ≤ 7 ^ d`. -/
theorem exists_finset_directionalCone_cover_pi_div_eight {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : Finset (EuclideanSpace ℝ (Fin d)),
      (∀ u ∈ C, ‖u‖ = 1) ∧ C.Nonempty ∧
        (∀ x : EuclideanSpace ℝ (Fin d),
          (⋃ u ∈ C, EuclideanGeometry.directionalCone x u (Real.pi / 8)) = Set.univ) ∧
        C.card ≤ 7 ^ d := by
  have hθ : Real.pi / 8 ∈ Set.Ioc 0 Real.pi :=
    ⟨div_pos Real.pi_pos (by norm_num), by linarith [Real.pi_pos]⟩
  obtain ⟨C, hC_unit, hC_ne, hC_cov, hC_card⟩ := exists_finset_directionalCone_cover hd hθ
  have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hsqrt_add : Real.sqrt (2 + Real.sqrt 2) ≤ 17 / 9 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  have hsin_lb : 1 / 3 ≤ 2 * Real.sin (Real.pi / 16) := by
    have hsin16 : 2 * Real.sin (Real.pi / 16) = Real.sqrt (2 - Real.sqrt (2 + Real.sqrt 2)) := by
      rw [Real.sin_pi_div_sixteen]
      ring
    rw [hsin16]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hsin_pos : 0 < 2 * Real.sin (Real.pi / 16) := lt_of_lt_of_le (by norm_num) hsin_lb
  have hbase_le : 1 + 2 / (2 * Real.sin (Real.pi / 16)) ≤ 7 := by
    have hdiv : 2 / (2 * Real.sin (Real.pi / 16)) ≤ 6 := by
      rw [div_le_iff₀ hsin_pos]
      linarith
    linarith
  have hpow_le : (1 + 2 / (2 * Real.sin (Real.pi / 16))) ^ d ≤ (7 : ℝ) ^ d :=
    pow_le_pow_left₀ (by positivity) hbase_le d
  rw [show (Real.pi / 8) / 2 = Real.pi / 16 by ring] at hC_card
  exact ⟨C, hC_unit, hC_ne, hC_cov, by exact_mod_cast hC_card.trans hpow_le⟩

/-! ### Ball-Cone Intersection Volumes via Translations and Reflections -/

/-- In `EuclideanSpace ℝ (Fin d)`, the real Lebesgue volume of `ball x R ∩ directionalCone x u θ`
depends neither on the center `x` nor on the choice of unit axis `u` (`‖u‖ = 1`). -/
theorem volume_ball_inter_directionalCone_eq {d : ℕ} {x y u v : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (R θ : ℝ) :
    volume.real (ball x R ∩ EuclideanGeometry.directionalCone x u θ) =
      volume.real (ball y R ∩ EuclideanGeometry.directionalCone y v θ) := by
  have htrans : ∀ (z w : EuclideanSpace ℝ (Fin d)),
      volume.real (ball z R ∩ EuclideanGeometry.directionalCone z w θ) =
        volume.real (ball 0 R ∩ EuclideanGeometry.directionalCone 0 w θ) := by
    intro z w
    let τ : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d) :=
      AffineIsometryEquiv.vaddConst ℝ z
    have hmeas : MeasurableSet (ball z R ∩ EuclideanGeometry.directionalCone z w θ) :=
      isOpen_ball.measurableSet.inter
        (EuclideanGeometry.isClosed_directionalCone z w θ).measurableSet
    have hpre : τ ⁻¹' (ball z R ∩ EuclideanGeometry.directionalCone z w θ) =
        ball 0 R ∩ EuclideanGeometry.directionalCone 0 w θ := by
      ext p
      simp only [Set.mem_preimage, Set.mem_inter_iff, mem_ball, dist_eq_norm,
        EuclideanGeometry.mem_directionalCone_iff, τ, AffineIsometryEquiv.coe_vaddConst,
        vadd_eq_add, add_sub_cancel_right, sub_zero]
    rw [← hpre]
    exact (τ.measurePreserving.measureReal_preimage hmeas.nullMeasurableSet).symm
  rw [htrans x u, htrans y v]
  let T : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    Submodule.reflection (ℝ ∙ (u - v))ᗮ
  have hTu : T u = v := Submodule.reflection_sub (hu.trans hv.symm)
  have hmeas0 : MeasurableSet (ball (0 : EuclideanSpace ℝ (Fin d)) R ∩
      EuclideanGeometry.directionalCone 0 v θ) :=
    isOpen_ball.measurableSet.inter (EuclideanGeometry.isClosed_directionalCone 0 v θ).measurableSet
  have hpreT : T ⁻¹' (ball 0 R ∩ EuclideanGeometry.directionalCone 0 v θ) =
      ball 0 R ∩ EuclideanGeometry.directionalCone 0 u θ := by
    ext p
    simp only [Set.mem_preimage, Set.mem_inter_iff, mem_ball, dist_zero_right, T.norm_map,
      EuclideanGeometry.mem_directionalCone_iff, sub_zero, ← hTu, T.inner_map_map]
  rw [← hpreT]
  exact T.measurePreserving.measureReal_preimage hmeas0.nullMeasurableSet

/-- If a nonempty finite set `C` of unit vectors covers `EuclideanSpace ℝ (Fin d)` by directional
cones of half-angle `θ` at `0`, then every unit-direction cone at `x` captures at least a
`1 / C.card` fraction of the volume of `ball x R`. -/
theorem volume_ball_inter_directionalCone_ge {d : ℕ}
    {C : Finset (EuclideanSpace ℝ (Fin d))} (hC_ne : C.Nonempty) (hC_unit : ∀ v ∈ C, ‖v‖ = 1)
    {θ : ℝ} (hC_cov : (⋃ v ∈ C, EuclideanGeometry.directionalCone 0 v θ) = Set.univ)
    (x : EuclideanSpace ℝ (Fin d)) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (R : ℝ) :
    volume.real (ball x R) / (C.card : ℝ) ≤
      volume.real (ball x R ∩ EuclideanGeometry.directionalCone x u θ) := by
  have hball_eq : ball (0 : EuclideanSpace ℝ (Fin d)) R =
      ⋃ v ∈ C, (ball 0 R ∩ EuclideanGeometry.directionalCone 0 v θ) := by
    rw [← Set.inter_iUnion₂, hC_cov, Set.inter_univ]
  have hsubadd : volume.real (⋃ v ∈ C, (ball 0 R ∩ EuclideanGeometry.directionalCone 0 v θ)) ≤
      ∑ v ∈ C, volume.real (ball 0 R ∩ EuclideanGeometry.directionalCone 0 v θ) :=
    measureReal_biUnion_finset_le C _
  rw [← hball_eq] at hsubadd
  have hsum : ∑ v ∈ C, volume.real (ball 0 R ∩ EuclideanGeometry.directionalCone 0 v θ) =
      (C.card : ℝ) * volume.real (ball x R ∩ EuclideanGeometry.directionalCone x u θ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    exact volume_ball_inter_directionalCone_eq (hC_unit v hv) hu R θ
  have hcenter : volume.real (ball x R) = volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) R) := by
    rw [Measure.real_def, Measure.addHaar_ball_center, ← Measure.real_def]
  have hcard_pos : (0 : ℝ) < C.card := Nat.cast_pos.mpr hC_ne.card_pos
  rw [div_le_iff₀ hcard_pos, mul_comm, ← hsum, hcenter]
  exact hsubadd

/-- For `d ≥ 1`, every directional cone of half-angle `π / 8` around a unit vector `u` captures at
least `7 ^ (-d)` of the Lebesgue volume of `ball x R` in `EuclideanSpace ℝ (Fin d)`. -/
theorem volume_ball_inter_directionalCone_pi_div_eight_ge {d : ℕ} (hd : 1 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (R : ℝ) :
    volume.real (ball x R) / (7 : ℝ) ^ d ≤
      volume.real (ball x R ∩ EuclideanGeometry.directionalCone x u (Real.pi / 8)) := by
  obtain ⟨C, hC_unit, hC_ne, hC_cov, hC_card⟩ := exists_finset_directionalCone_cover_pi_div_eight hd
  have hcard_pos : (0 : ℝ) < C.card := Nat.cast_pos.mpr hC_ne.card_pos
  have hle : (C.card : ℝ) ≤ (7 : ℝ) ^ d := by exact_mod_cast hC_card
  have h1 : volume.real (ball x R) / (7 : ℝ) ^ d ≤ volume.real (ball x R) / (C.card : ℝ) :=
    div_le_div_of_nonneg_left ENNReal.toReal_nonneg hcard_pos hle
  exact h1.trans (volume_ball_inter_directionalCone_ge hC_ne hC_unit (hC_cov 0) x hu R)

end Metric

/-! ### Inner-Product Cone-Pair Bounds and Voronoi Cell Diameters -/

namespace EuclideanGeometry

section ConePairInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_orthComplProj_le_mul_sin {u v : E} (hu : ‖u‖ = 1) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ Real.pi / 2) (hv : v ∈ directionalCone 0 u θ) :
    ‖orthComplProj u v‖ ≤ ‖v‖ * Real.sin θ := by
  rw [mem_directionalCone_iff, sub_zero] at hv
  have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos], hθ⟩
  have hsin_nn : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (hθ.trans (half_le_self Real.pi_pos.le))
  have hsq_inner : (‖v‖ * Real.cos θ) ^ 2 ≤ ⟪u, v⟫_ℝ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (norm_nonneg v) hcos_nn) hv 2
  have hpyth := norm_sq_eq_inner_sq_add_norm_orthComplProj_sq hu v
  have hsq_proj : ‖orthComplProj u v‖ ^ 2 ≤ (‖v‖ * Real.sin θ) ^ 2 := by
    have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    nlinarith [norm_nonneg v]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg v) hsin_nn)).mp hsq_proj

/-- Any two vectors `v, w` lying in the same directional cone `directionalCone 0 u θ` (`‖u‖ = 1`,
`θ ∈ [0, π / 2]`) satisfy `‖v‖ * ‖w‖ * Real.cos (2 * θ) ≤ ⟪v, w⟫_ℝ`. -/
theorem norm_mul_norm_mul_cos_two_mul_le_inner {u v w : E} (hu : ‖u‖ = 1) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 (Real.pi / 2))
    (hv : v ∈ directionalCone 0 u θ) (hw : w ∈ directionalCone 0 u θ) :
    ‖v‖ * ‖w‖ * Real.cos (2 * θ) ≤ ⟪v, w⟫_ℝ := by
  have hv_inner : ‖v‖ * Real.cos θ ≤ ⟪u, v⟫_ℝ := by
    simpa [mem_directionalCone_iff] using hv
  have hw_inner : ‖w‖ * Real.cos θ ≤ ⟪u, w⟫_ℝ := by
    simpa [mem_directionalCone_iff] using hw
  have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have hsin_nn : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans (half_le_self Real.pi_pos.le))
  have hv_orth := norm_orthComplProj_le_mul_sin hu hθ.1 hθ.2 hv
  have hw_orth := norm_orthComplProj_le_mul_sin hu hθ.1 hθ.2 hw
  have hdecomp : ⟪v, w⟫_ℝ =
      ⟪u, v⟫_ℝ * ⟪u, w⟫_ℝ + ⟪orthComplProj u v, orthComplProj u w⟫_ℝ := by
    have hvw : ⟪v, w⟫_ℝ =
        ⟪⟪u, v⟫_ℝ • u + orthComplProj u v, ⟪u, w⟫_ℝ • u + orthComplProj u w⟫_ℝ := by
      rw [inner_smul_add_orthComplProj_of_norm_eq_one hu v,
        inner_smul_add_orthComplProj_of_norm_eq_one hu w]
    rw [hvw, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one,
      inner_orthComplProj_right, inner_orthComplProj_left]
    ring
  have hpar_le : ‖v‖ * ‖w‖ * Real.cos θ ^ 2 ≤ ⟪u, v⟫_ℝ * ⟪u, w⟫_ℝ := by
    calc ‖v‖ * ‖w‖ * Real.cos θ ^ 2
        = (‖v‖ * Real.cos θ) * (‖w‖ * Real.cos θ) := by ring
      _ ≤ ⟪u, v⟫_ℝ * ⟪u, w⟫_ℝ :=
          mul_le_mul hv_inner hw_inner (mul_nonneg (norm_nonneg w) hcos_nn)
            ((mul_nonneg (norm_nonneg v) hcos_nn).trans hv_inner)
  have hperp_le : ‖orthComplProj u v‖ * ‖orthComplProj u w‖ ≤ ‖v‖ * ‖w‖ * Real.sin θ ^ 2 := by
    calc ‖orthComplProj u v‖ * ‖orthComplProj u w‖
        ≤ (‖v‖ * Real.sin θ) * (‖w‖ * Real.sin θ) :=
          mul_le_mul hv_orth hw_orth (norm_nonneg _) (mul_nonneg (norm_nonneg v) hsin_nn)
      _ = ‖v‖ * ‖w‖ * Real.sin θ ^ 2 := by ring
  have hcs : -(‖orthComplProj u v‖ * ‖orthComplProj u w‖) ≤
      ⟪orthComplProj u v, orthComplProj u w⟫_ℝ :=
    neg_le_of_abs_le (abs_real_inner_le_norm _ _)
  rw [hdecomp, Real.cos_two_mul']
  linarith

/-- If `y` and `s ≠ x` lie in the same acute directional cone `directionalCone x u θ`
(`‖u‖ = 1`, `0 ≤ θ < π / 4`) and `dist y x ≤ dist y s`, then
`dist y x ≤ dist x s / (2 * Real.cos (2 * θ))`. -/
theorem norm_le_div_two_mul_cos_of_mem_directionalCone {x y s u : E} (hu : ‖u‖ = 1) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 4)
    (hy_cone : y ∈ directionalCone x u θ) (hs_cone : s ∈ directionalCone x u θ)
    (hsx : s ≠ x) (hdist : dist y x ≤ dist y s) :
    dist y x ≤ dist x s / (2 * Real.cos (2 * θ)) := by
  have hy0 : y - x ∈ directionalCone 0 u θ := by simpa [mem_directionalCone_iff] using hy_cone
  have hs0 : s - x ∈ directionalCone 0 u θ := by simpa [mem_directionalCone_iff] using hs_cone
  have hinner := norm_mul_norm_mul_cos_two_mul_le_inner hu ⟨hθ0, by linarith [Real.pi_pos]⟩ hy0 hs0
  have hcos_pos : 0 < Real.cos (2 * θ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsq : ‖y - x‖ ^ 2 ≤ ‖(y - x) - (s - x)‖ ^ 2 := by
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg hdist 2
  rw [norm_sub_sq_real (y - x) (s - x)] at hsq
  have h2_inner_le : 2 * ⟪y - x, s - x⟫_ℝ ≤ ‖s - x‖ ^ 2 := by linarith
  have hw_pos : 0 < ‖s - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hsx)
  rw [dist_eq_norm, dist_eq_norm, norm_sub_rev x s, le_div_iff₀ (mul_pos two_pos hcos_pos)]
  have hmul_le : ‖y - x‖ * (2 * Real.cos (2 * θ)) * ‖s - x‖ ≤ ‖s - x‖ * ‖s - x‖ := by
    calc ‖y - x‖ * (2 * Real.cos (2 * θ)) * ‖s - x‖
        = 2 * (‖y - x‖ * ‖s - x‖ * Real.cos (2 * θ)) := by ring
      _ ≤ 2 * ⟪y - x, s - x⟫_ℝ := mul_le_mul_of_nonneg_left hinner zero_le_two
      _ ≤ ‖s - x‖ ^ 2 := h2_inner_le
      _ = ‖s - x‖ * ‖s - x‖ := sq _
  exact le_of_mul_le_mul_right hmul_le hw_pos

end ConePairInner

end EuclideanGeometry

/-! ### Voronoi Cell Distance and Diameter Bounds from Cone Coverings -/

namespace Metric

section VoronoiConeCover

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If directional cones `directionalCone x (u i) θ` of half-angle `0 ≤ θ < π / 4` cover `E` and
each cone contains a site `s i ∈ S \ {x}`, then every point `y ∈ voronoiCell S x` satisfies
`dist y x ≤ dist x (s i) / (2 * Real.cos (2 * θ))` for some cone index `i`. -/
theorem exists_dist_le_of_directionalCone_cover {ι : Sort*}
    {S : Set E} {x : E} {u : ι → E} {θ : ℝ} (hu : ∀ i, ‖u i‖ = 1)
    (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 4)
    (hcov : (⋃ i, EuclideanGeometry.directionalCone x (u i) θ) = Set.univ)
    {s : ι → E} (hs : ∀ i, s i ∈ S ∧ s i ≠ x ∧ s i ∈ EuclideanGeometry.directionalCone x (u i) θ)
    {y : E} (hy : y ∈ voronoiCell S x) :
    ∃ i, dist y x ≤ dist x (s i) / (2 * Real.cos (2 * θ)) := by
  have hy_cov : y ∈ ⋃ i, EuclideanGeometry.directionalCone x (u i) θ := hcov.symm ▸ Set.mem_univ y
  rcases Set.mem_iUnion.mp hy_cov with ⟨i, hi⟩
  exact ⟨i, EuclideanGeometry.norm_le_div_two_mul_cos_of_mem_directionalCone (hu i) hθ0 hθ hi
    (hs i).2.2 (hs i).2.1 (mem_voronoiCell_iff.mp hy (s i) (hs i).1)⟩

/-- Supremum-over-indices distance bound for `voronoiCell S x` under a finite directional cone
covering of half-angle `0 ≤ θ < π / 4`. -/
theorem voronoiCell_dist_le_of_directionalCone_cover {ι : Type*} [Finite ι]
    {S : Set E} {x : E} {u : ι → E} {θ : ℝ} (hu : ∀ i, ‖u i‖ = 1)
    (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 4)
    (hcov : (⋃ i, EuclideanGeometry.directionalCone x (u i) θ) = Set.univ)
    {s : ι → E} (hs : ∀ i, s i ∈ S ∧ s i ≠ x ∧ s i ∈ EuclideanGeometry.directionalCone x (u i) θ)
    {y : E} (hy : y ∈ voronoiCell S x) :
    dist y x ≤ (⨆ i, dist x (s i)) / (2 * Real.cos (2 * θ)) := by
  obtain ⟨i, hi⟩ := exists_dist_le_of_directionalCone_cover hu hθ0 hθ hcov hs hy
  have hcos_pos : 0 < Real.cos (2 * θ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hle_sup : dist x (s i) ≤ ⨆ j, dist x (s j) :=
    le_ciSup (Set.finite_range (fun j ↦ dist x (s j))).bddAbove i
  exact hi.trans (div_le_div_of_nonneg_right hle_sup (mul_pos two_pos hcos_pos).le)

/-- `Finset.sup'` form of the Voronoi cell radius bound under a directional cone covering of
half-angle `0 ≤ θ < π / 4`. -/
theorem voronoiCell_dist_le_sup'_of_directionalCone_cover {ι : Type*} [Fintype ι]
    (hne : (Finset.univ : Finset ι).Nonempty)
    {S : Set E} {x : E} {u : ι → E} {θ : ℝ} (hu : ∀ i, ‖u i‖ = 1)
    (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 4)
    (hcov : (⋃ i, EuclideanGeometry.directionalCone x (u i) θ) = Set.univ)
    {s : ι → E} (hs : ∀ i, s i ∈ S ∧ s i ≠ x ∧ s i ∈ EuclideanGeometry.directionalCone x (u i) θ)
    {y : E} (hy : y ∈ voronoiCell S x) :
    dist y x ≤ Finset.univ.sup' hne (fun i ↦ dist x (s i)) / (2 * Real.cos (2 * θ)) := by
  obtain ⟨i, hi⟩ := exists_dist_le_of_directionalCone_cover hu hθ0 hθ hcov hs hy
  have hcos_pos : 0 < Real.cos (2 * θ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hle_sup : dist x (s i) ≤ Finset.univ.sup' hne (fun j ↦ dist x (s j)) :=
    Finset.le_sup' (fun j ↦ dist x (s j)) (Finset.mem_univ i)
  exact hi.trans (div_le_div_of_nonneg_right hle_sup (mul_pos two_pos hcos_pos).le)

/-- Diameter bound for `voronoiCell S x` under a finite directional cone covering of half-angle
`0 ≤ θ < π / 4`: `diam (voronoiCell S x) ≤ (⨆ i, dist x (s i)) / Real.cos (2 * θ)`. -/
theorem diam_voronoiCell_le_of_directionalCone_cover {ι : Type*} [Finite ι]
    {S : Set E} {x : E} {u : ι → E} {θ : ℝ} (hu : ∀ i, ‖u i‖ = 1)
    (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 4)
    (hcov : (⋃ i, EuclideanGeometry.directionalCone x (u i) θ) = Set.univ)
    {s : ι → E} (hs : ∀ i, s i ∈ S ∧ s i ≠ x ∧ s i ∈ EuclideanGeometry.directionalCone x (u i) θ) :
    diam (voronoiCell S x) ≤ (⨆ i, dist x (s i)) / Real.cos (2 * θ) := by
  have hcos_pos : 0 < Real.cos (2 * θ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hx_cov : x ∈ ⋃ i, EuclideanGeometry.directionalCone x (u i) θ := hcov.symm ▸ Set.mem_univ x
  obtain ⟨i₀, _⟩ := Set.mem_iUnion.mp hx_cov
  have hsup_nn : 0 ≤ ⨆ i, dist x (s i) :=
    dist_nonneg.trans (le_ciSup (Set.finite_range (fun j ↦ dist x (s j))).bddAbove i₀)
  refine diam_le_of_forall_dist_le (div_nonneg hsup_nn hcos_pos.le) fun y₁ hy₁ y₂ hy₂ ↦ ?_
  have h1 := voronoiCell_dist_le_of_directionalCone_cover hu hθ0 hθ hcov hs hy₁
  have h2 := voronoiCell_dist_le_of_directionalCone_cover hu hθ0 hθ hcov hs hy₂
  calc dist y₁ y₂ ≤ dist y₁ x + dist x y₂ := dist_triangle y₁ x y₂
    _ = dist y₁ x + dist y₂ x := by rw [dist_comm x y₂]
    _ ≤ (⨆ i, dist x (s i)) / (2 * Real.cos (2 * θ)) +
          (⨆ i, dist x (s i)) / (2 * Real.cos (2 * θ)) := add_le_add h1 h2
    _ = (⨆ i, dist x (s i)) / Real.cos (2 * θ) := by
          field_simp [hcos_pos.ne']
          ring

/-- `Finset.sup'` diameter bound for `voronoiCell S x` under a directional cone covering of
half-angle `0 ≤ θ < π / 4`. -/
theorem diam_voronoiCell_le_sup'_of_directionalCone_cover {ι : Type*} [Fintype ι]
    (hne : (Finset.univ : Finset ι).Nonempty)
    {S : Set E} {x : E} {u : ι → E} {θ : ℝ} (hu : ∀ i, ‖u i‖ = 1)
    (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 4)
    (hcov : (⋃ i, EuclideanGeometry.directionalCone x (u i) θ) = Set.univ)
    {s : ι → E} (hs : ∀ i, s i ∈ S ∧ s i ≠ x ∧ s i ∈ EuclideanGeometry.directionalCone x (u i) θ) :
    diam (voronoiCell S x) ≤
      Finset.univ.sup' hne (fun i ↦ dist x (s i)) / Real.cos (2 * θ) := by
  have hcos_pos : 0 < Real.cos (2 * θ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have ⟨i₀, hi₀⟩ := hne
  have hsup_nn : 0 ≤ Finset.univ.sup' hne (fun i ↦ dist x (s i)) :=
    dist_nonneg.trans (Finset.le_sup' (fun i ↦ dist x (s i)) hi₀)
  refine diam_le_of_forall_dist_le (div_nonneg hsup_nn hcos_pos.le) fun y₁ hy₁ y₂ hy₂ ↦ ?_
  have h1 := voronoiCell_dist_le_sup'_of_directionalCone_cover hne hu hθ0 hθ hcov hs hy₁
  have h2 := voronoiCell_dist_le_sup'_of_directionalCone_cover hne hu hθ0 hθ hcov hs hy₂
  calc dist y₁ y₂ ≤ dist y₁ x + dist x y₂ := dist_triangle y₁ x y₂
    _ = dist y₁ x + dist y₂ x := by rw [dist_comm x y₂]
    _ ≤ Finset.univ.sup' hne (fun i ↦ dist x (s i)) / (2 * Real.cos (2 * θ)) +
          Finset.univ.sup' hne (fun i ↦ dist x (s i)) / (2 * Real.cos (2 * θ)) := add_le_add h1 h2
    _ = Finset.univ.sup' hne (fun i ↦ dist x (s i)) / Real.cos (2 * θ) := by
          field_simp [hcos_pos.ne']
          ring

/-- Specialization of `diam_voronoiCell_le_sup'_of_directionalCone_cover` at half-angle
`θ = π / 8`: `diam (voronoiCell S x) ≤ Real.sqrt 2 * Finset.univ.sup' hne (fun i ↦ dist x (s i))`.
-/
theorem diam_voronoiCell_le_pi_div_eight_of_directionalCone_cover {ι : Type*} [Fintype ι]
    (hne : (Finset.univ : Finset ι).Nonempty)
    {S : Set E} {x : E} {u : ι → E} (hu : ∀ i, ‖u i‖ = 1)
    (hcov : (⋃ i, EuclideanGeometry.directionalCone x (u i) (Real.pi / 8)) = Set.univ)
    {s : ι → E}
    (hs : ∀ i, s i ∈ S ∧ s i ≠ x ∧ s i ∈ EuclideanGeometry.directionalCone x (u i) (Real.pi / 8)) :
    diam (voronoiCell S x) ≤ Real.sqrt 2 * Finset.univ.sup' hne (fun i ↦ dist x (s i)) := by
  have hle := diam_voronoiCell_le_sup'_of_directionalCone_cover hne hu (by positivity)
    (by linarith [Real.pi_pos]) hcov hs
  have hcos : Real.cos (2 * (Real.pi / 8)) = Real.sqrt 2 / 2 := by
    rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four]
  rw [hcos] at hle
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  refine hle.trans_eq ?_
  field_simp [hsqrt_ne]
  rw [Real.sq_sqrt zero_le_two]

end VoronoiConeCover

/-! ### Non-Vacuity and Sharpness Witnesses on `ℝ²` -/

section ConeCoveringWitnesses

private noncomputable def axisCrossFour : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => EuclideanSpace.single 0 1
  | 1 => EuclideanSpace.single 1 1
  | 2 => -EuclideanSpace.single 0 1
  | 3 => -EuclideanSpace.single 1 1

private lemma axisCrossFour_norm (i : Fin 4) : ‖axisCrossFour i‖ = 1 := by
  fin_cases i <;> simp [axisCrossFour, PiLp.norm_single]

private lemma axisCrossFour_cover :
    (⋃ i, EuclideanGeometry.directionalCone 0 (axisCrossFour i) (Real.pi / 4)) = Set.univ := by
  ext y
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true, EuclideanGeometry.mem_directionalCone_iff,
    sub_zero, Real.cos_pi_div_four]
  have hy_sq : ‖y‖ ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
  have hinner0 : ⟪axisCrossFour 0, y⟫_ℝ = y 0 := by
    simp [axisCrossFour, EuclideanSpace.inner_single_left]
  have hinner1 : ⟪axisCrossFour 1, y⟫_ℝ = y 1 := by
    simp [axisCrossFour, EuclideanSpace.inner_single_left]
  have hinner2 : ⟪axisCrossFour 2, y⟫_ℝ = -y 0 := by
    simp [axisCrossFour, EuclideanSpace.inner_single_left]
  have hinner3 : ⟪axisCrossFour 3, y⟫_ℝ = -y 1 := by
    simp [axisCrossFour, EuclideanSpace.inner_single_left]
  have hmax : (‖y‖ * (Real.sqrt 2 / 2)) ^ 2 ≤ max (|y 0|) (|y 1|) ^ 2 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have ha0 : (y 0) ^ 2 ≤ max (|y 0|) (|y 1|) ^ 2 := by
      rw [← sq_abs (y 0)]
      exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
    have ha1 : (y 1) ^ 2 ≤ max (|y 0|) (|y 1|) ^ 2 := by
      rw [← sq_abs (y 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
    nlinarith [hy_sq, hsq]
  have hle_max : ‖y‖ * (Real.sqrt 2 / 2) ≤ max (|y 0|) (|y 1|) :=
    (sq_le_sq₀ (mul_nonneg (norm_nonneg y) (by positivity)) (le_max_of_le_left (abs_nonneg _))).mp
      hmax
  rcases le_total (|y 0|) (|y 1|) with h01 | h10
  · rw [max_eq_right h01] at hle_max
    rcases le_total 0 (y 1) with hy1 | hy1
    · rw [abs_of_nonneg hy1] at hle_max
      exact ⟨1, hinner1.symm ▸ hle_max⟩
    · rw [abs_of_nonpos hy1] at hle_max
      exact ⟨3, hinner3.symm ▸ hle_max⟩
  · rw [max_eq_left h10] at hle_max
    rcases le_total 0 (y 0) with hy0 | hy0
    · rw [abs_of_nonneg hy0] at hle_max
      exact ⟨0, hinner0.symm ▸ hle_max⟩
    · rw [abs_of_nonpos hy0] at hle_max
      exact ⟨2, hinner2.symm ▸ hle_max⟩

/-- Active non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: using a finite unit-vector cover
`C` at half-angle `π / 8` and setting `S = insert 0 C`, all hypotheses of
`diam_voronoiCell_le_pi_div_eight_of_directionalCone_cover` hold jointly with `0 ∈ S`, `S`
nontrivial, `voronoiCell S 0` nontrivial, and `diam (voronoiCell S 0) ≤ Real.sqrt 2`. -/
theorem exists_voronoiCell_diam_le_pi_div_eight_euclideanFinTwo :
    ∃ S : Set (EuclideanSpace ℝ (Fin 2)),
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ S ∧ S.Nontrivial ∧
        (voronoiCell S 0).Nontrivial ∧ diam (voronoiCell S 0) ≤ Real.sqrt 2 := by
  obtain ⟨C, hC_unit, hC_ne, hC_cov, _⟩ :=
    exists_finset_directionalCone_cover_pi_div_eight (d := 2) (by decide)
  let S : Set (EuclideanSpace ℝ (Fin 2)) := insert 0 (C : Set (EuclideanSpace ℝ (Fin 2)))
  obtain ⟨u₀, hu₀⟩ := hC_ne
  have hu₀_norm : ‖u₀‖ = 1 := hC_unit u₀ hu₀
  have hS_nontriv : S.Nontrivial := ⟨0, Set.mem_insert 0 _, u₀, Set.mem_insert_of_mem 0 hu₀,
    fun h ↦ by simp [← h] at hu₀_norm⟩
  have hy_mem : (1 / 4 : ℝ) • u₀ ∈ voronoiCell S 0 := by
    rw [mem_voronoiCell_iff]
    rintro z (rfl | hzC)
    · exact le_rfl
    · have hz_norm : ‖z‖ = 1 := hC_unit z hzC
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num), hu₀_norm, mul_one,
        dist_eq_norm]
      have htri : ‖z‖ ≤ ‖z - (1 / 4 : ℝ) • u₀‖ + ‖(1 / 4 : ℝ) • u₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (z - (1 / 4 : ℝ) • u₀) ((1 / 4 : ℝ) • u₀)
      rw [norm_sub_rev, hz_norm, norm_smul, Real.norm_of_nonneg (by norm_num), hu₀_norm] at htri
      linarith
  have hcell_nontriv : (voronoiCell S 0).Nontrivial :=
    ⟨0, self_mem_voronoiCell S 0, (1 / 4 : ℝ) • u₀, hy_mem, fun h ↦ by
      have hn := congrArg norm h
      rw [norm_zero, norm_smul, Real.norm_of_nonneg (by norm_num), hu₀_norm] at hn
      norm_num at hn⟩
  let ι := { u : EuclideanSpace ℝ (Fin 2) // u ∈ C }
  let hne : (Finset.univ : Finset ι).Nonempty := ⟨⟨u₀, hu₀⟩, Finset.mem_univ _⟩
  let u : ι → EuclideanSpace ℝ (Fin 2) := fun i ↦ i.1
  have hu : ∀ i, ‖u i‖ = 1 := fun i ↦ hC_unit i.1 i.2
  have hcov_ι : (⋃ i : ι, EuclideanGeometry.directionalCone 0 (u i) (Real.pi / 8)) = Set.univ := by
    ext y
    have hy := Set.ext_iff.mp (hC_cov 0) y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true] at hy ⊢
    rcases hy with ⟨v, hv, hy⟩
    exact ⟨⟨v, hv⟩, hy⟩
  have hs : ∀ i : ι, u i ∈ S ∧ u i ≠ 0 ∧
      u i ∈ EuclideanGeometry.directionalCone 0 (u i) (Real.pi / 8) := fun i ↦
    ⟨Set.mem_insert_of_mem 0 i.2, fun h ↦ by simpa [h] using hu i, by
      simpa using EuclideanGeometry.add_smul_self_mem_directionalCone (hu i) 0 (Real.pi / 8)
        zero_le_one⟩
  have hdiam := diam_voronoiCell_le_pi_div_eight_of_directionalCone_cover hne hu hcov_ι hs
  have hsup_eq : Finset.univ.sup' hne (fun i : ι ↦ dist (0 : EuclideanSpace ℝ (Fin 2)) (u i)) ≤
      1 := by
    refine Finset.sup'_le hne _ fun i _ ↦ ?_
    rw [dist_zero_left, hu i]
  refine ⟨S, Set.mem_insert 0 _, hS_nontriv, hcell_nontriv, ?_⟩
  exact hdiam.trans (mul_le_of_le_one_right (Real.sqrt_nonneg 2) hsup_eq)

private noncomputable def diagPairFinFour : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  | 1 => EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  | 2 => -(EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)
  | 3 => -(EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)

private lemma diagPairFinFour_norm (i : Fin 4) : ‖diagPairFinFour i‖ = Real.sqrt 2 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_right]
  have hp_sq : ‖e₀ + e₁‖ ^ 2 = 2 := by
    rw [norm_add_sq_real, he₀_norm, he₁_norm, he₀₁]
    norm_num
  have hp_norm : ‖e₀ + e₁‖ = Real.sqrt 2 :=
    ((Real.sqrt_eq_iff_eq_sq (by norm_num) (norm_nonneg _)).mpr hp_sq.symm).symm
  fin_cases i <;> simp only [diagPairFinFour, norm_neg] <;> exact hp_norm

private lemma diagPairFinFour_ne_zero (i : Fin 4) : diagPairFinFour i ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [diagPairFinFour_norm i]; exact (Real.sqrt_pos.mpr zero_lt_two).ne')

private lemma diagPairFinFour_mem_directionalCone (i : Fin 4) :
    diagPairFinFour i ∈ EuclideanGeometry.directionalCone 0 (axisCrossFour i) (Real.pi / 4) := by
  rw [EuclideanGeometry.mem_directionalCone_iff, sub_zero, diagPairFinFour_norm i,
    Real.cos_pi_div_four]
  have hsq2 : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by nlinarith [Real.sq_sqrt zero_le_two]
  rw [hsq2]
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_right]
  have he₁₀ : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm, he₀₁]
  fin_cases i <;>
    simp only [diagPairFinFour, axisCrossFour, inner_add_right, inner_neg_left, inner_neg_right,
      real_inner_self_eq_norm_sq] <;>
    change _ ≤ _ <;>
    nlinarith [he₀_norm, he₁_norm, he₀₁, he₁₀]

/-- Sharpness counterexample at `θ = π / 4` in `EuclideanSpace ℝ (Fin 2)`: four cones of
half-angle `π / 4` along `±e₀, ±e₁` cover `ℝ²` and each contains a nonzero site of `S` at
distance `√2` from `0`, yet `voronoiCell S 0` is unbounded. -/
theorem exists_unbounded_voronoiCell_at_pi_div_four_euclideanFinTwo :
    ∃ (S : Set (EuclideanSpace ℝ (Fin 2))) (u s : Fin 4 → EuclideanSpace ℝ (Fin 2)),
      (∀ i, ‖u i‖ = 1) ∧
      (⋃ i, EuclideanGeometry.directionalCone 0 (u i) (Real.pi / 4)) = Set.univ ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ S ∧
      (∀ i, s i ∈ S ∧ s i ≠ 0 ∧ s i ∈ EuclideanGeometry.directionalCone 0 (u i) (Real.pi / 4)) ∧
      (∀ R : ℝ, ∃ y ∈ voronoiCell S 0, R < dist y 0) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let p : EuclideanSpace ℝ (Fin 2) := e₀ + e₁
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {0, p, -p}
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_right]
  have he₁₀ : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm, he₀₁]
  refine ⟨S, axisCrossFour, diagPairFinFour, axisCrossFour_norm, axisCrossFour_cover,
    Set.mem_insert 0 _, ?_, ?_⟩
  · intro i
    refine ⟨?_, diagPairFinFour_ne_zero i, diagPairFinFour_mem_directionalCone i⟩
    fin_cases i <;> simp [S, p, e₀, e₁, diagPairFinFour]
  · intro R
    let t : ℝ := max 0 R + 1
    let d : EuclideanSpace ℝ (Fin 2) := e₀ - e₁
    have hd_norm : ‖d‖ = Real.sqrt 2 := by
      have hsq : ‖d‖ ^ 2 = 2 := by
        rw [norm_sub_sq_real, he₀_norm, he₁_norm, he₀₁]
        norm_num
      exact ((Real.sqrt_eq_iff_eq_sq (by norm_num) (norm_nonneg d)).mpr hsq.symm).symm
    have hdp : ⟪d, p⟫_ℝ = 0 := by
      simp [d, p, inner_sub_left, inner_add_right, he₀_norm, he₁_norm, he₀₁, he₁₀]
    let y : EuclideanSpace ℝ (Fin 2) := t • d
    refine ⟨y, ?_, ?_⟩
    · rw [mem_voronoiCell_iff]
      rintro z (rfl | rfl | rfl)
      · exact le_rfl
      · rw [dist_zero_right, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
          norm_sub_sq_real, real_inner_smul_left, hdp]
        nlinarith [sq_nonneg ‖p‖]
      · rw [dist_zero_right, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
          sub_neg_eq_add, norm_add_sq_real, real_inner_smul_left, hdp]
        nlinarith [sq_nonneg ‖p‖]
    · have ht_pos : 0 < t := by positivity
      have h1 : 1 ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt one_le_two
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le, hd_norm]
      nlinarith [le_max_right (0 : ℝ) R]

/-- Sharpness counterexample for the `√2` diameter bound on a bounded Voronoi cell at `θ = π / 4`:
using the four cones `±e₀, ±e₁` in `ℝ²` and sites `s i = ±(1, 1)` inside `S`, `voronoiCell S 0` is
bounded yet `Real.sqrt 2 * Finset.univ.sup' hne (fun i ↦ dist 0 (s i)) < diam (voronoiCell S 0)`. -/
theorem exists_voronoiCell_diam_gt_at_pi_div_four_euclideanFinTwo :
    ∃ (S : Set (EuclideanSpace ℝ (Fin 2))) (u s : Fin 4 → EuclideanSpace ℝ (Fin 2)),
      (∀ i, ‖u i‖ = 1) ∧
      (⋃ i, EuclideanGeometry.directionalCone 0 (u i) (Real.pi / 4)) = Set.univ ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ S ∧
      (∀ i, s i ∈ S ∧ s i ≠ 0 ∧ s i ∈ EuclideanGeometry.directionalCone 0 (u i) (Real.pi / 4)) ∧
      Bornology.IsBounded (voronoiCell S 0) ∧
      Real.sqrt 2 * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ dist 0 (s i)) <
        diam (voronoiCell S 0) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let p : EuclideanSpace ℝ (Fin 2) := e₀ + e₁
  let d : EuclideanSpace ℝ (Fin 2) := e₀ - e₁
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {0, p, -p, (5 : ℝ) • d, (-5 : ℝ) • d}
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_right]
  have he₁₀ : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm, he₀₁]
  have hp_norm : ‖p‖ = Real.sqrt 2 := by
    have hsq : ‖p‖ ^ 2 = 2 := by
      rw [norm_add_sq_real, he₀_norm, he₁_norm, he₀₁]; norm_num
    exact ((Real.sqrt_eq_iff_eq_sq (by norm_num) (norm_nonneg p)).mpr hsq.symm).symm
  have hd_norm : ‖d‖ = Real.sqrt 2 := by
    have hsq : ‖d‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, he₀_norm, he₁_norm, he₀₁]; norm_num
    exact ((Real.sqrt_eq_iff_eq_sq (by norm_num) (norm_nonneg d)).mpr hsq.symm).symm
  have hdp : ⟪d, p⟫_ℝ = 0 := by
    simp [d, p, inner_sub_left, inner_add_right, he₀_norm, he₁_norm, he₀₁, he₁₀]
  have hbd : Bornology.IsBounded (voronoiCell S 0) := by
    refine (isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 4)).subset
      fun y hy ↦ ?_
    rw [mem_closedBall, dist_zero_right]
    have hyp : ‖y‖ ^ 2 ≤ ‖y - p‖ ^ 2 := by
      simpa only [dist_eq_norm, sub_zero] using
        pow_le_pow_left₀ dist_nonneg (mem_voronoiCell_iff.mp hy p (by simp [S])) 2
    have hynp : ‖y‖ ^ 2 ≤ ‖y - (-p)‖ ^ 2 := by
      simpa only [dist_eq_norm, sub_zero] using
        pow_le_pow_left₀ dist_nonneg (mem_voronoiCell_iff.mp hy (-p) (by simp [S])) 2
    have hyd : ‖y‖ ^ 2 ≤ ‖y - (5 : ℝ) • d‖ ^ 2 := by
      simpa only [dist_eq_norm, sub_zero] using
        pow_le_pow_left₀ dist_nonneg (mem_voronoiCell_iff.mp hy ((5 : ℝ) • d) (by simp [S])) 2
    have hynd : ‖y‖ ^ 2 ≤ ‖y - (-5 : ℝ) • d‖ ^ 2 := by
      simpa only [dist_eq_norm, sub_zero] using
        pow_le_pow_left₀ dist_nonneg (mem_voronoiCell_iff.mp hy ((-5 : ℝ) • d) (by simp [S])) 2
    rw [norm_sub_sq_real] at hyp hynp hyd hynd
    rw [norm_neg] at hynp
    have hp_sq : ‖p‖ ^ 2 = 2 := by rw [hp_norm, Real.sq_sqrt zero_le_two]
    have hd_sq : ‖d‖ ^ 2 = 2 := by rw [hd_norm, Real.sq_sqrt zero_le_two]
    have hsum_p : |y 0 + y 1| ≤ 1 := by
      have h1 : ⟪y, p⟫_ℝ = y 0 + y 1 := by
        simp [p, inner_add_right, e₀, e₁, EuclideanSpace.inner_single_right]
      have h2 : ⟪y, -p⟫_ℝ = -(y 0 + y 1) := by rw [inner_neg_right, h1]
      rw [abs_le]
      constructor <;> nlinarith [hp_sq]
    have hsum_d : |y 0 - y 1| ≤ 5 := by
      have h1 : ⟪y, (5 : ℝ) • d⟫_ℝ = 5 * (y 0 - y 1) := by
        simp [d, real_inner_smul_right, inner_sub_right, e₀, e₁, EuclideanSpace.inner_single_right]
      have h2 : ⟪y, (-5 : ℝ) • d⟫_ℝ = -(5 * (y 0 - y 1)) := by
        simp [d, real_inner_smul_right, inner_sub_right, e₀, e₁, EuclideanSpace.inner_single_right]
      have hd5_sq : ‖(5 : ℝ) • d‖ ^ 2 = 50 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow, hd_sq]; norm_num
      have hdn5_sq : ‖(-5 : ℝ) • d‖ ^ 2 = 50 := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num), mul_pow, hd_sq]
        norm_num
      rw [abs_le]
      constructor <;> nlinarith [hd5_sq, hdn5_sq]
    have hy_coord : ‖y‖ ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
    have hy_le16 : ‖y‖ ^ 2 ≤ 4 ^ 2 := by
      have ha : (y 0 + y 1) ^ 2 ≤ 1 ^ 2 := by
        rw [← sq_abs (y 0 + y 1)]
        exact pow_le_pow_left₀ (abs_nonneg _) hsum_p 2
      have hb : (y 0 - y 1) ^ 2 ≤ 5 ^ 2 := by
        rw [← sq_abs (y 0 - y 1)]
        exact pow_le_pow_left₀ (abs_nonneg _) hsum_d 2
      nlinarith [hy_coord]
    exact (sq_le_sq₀ (norm_nonneg y) (by norm_num)).mp hy_le16
  refine ⟨S, axisCrossFour, diagPairFinFour, axisCrossFour_norm, axisCrossFour_cover,
    Set.mem_insert 0 _, ?_, hbd, ?_⟩
  · intro i
    refine ⟨?_, diagPairFinFour_ne_zero i, diagPairFinFour_mem_directionalCone i⟩
    fin_cases i <;> simp [S, p, e₀, e₁, diagPairFinFour]
  · let y₁ : EuclideanSpace ℝ (Fin 2) := (5 / 2 : ℝ) • d
    let y₂ : EuclideanSpace ℝ (Fin 2) := (-5 / 2 : ℝ) • d
    have hy_mem : ∀ c : ℝ, |c| ≤ 5 / 2 → c • d ∈ voronoiCell S 0 := by
      intro c hc
      rw [mem_voronoiCell_iff]
      have hc2 : c ^ 2 ≤ (c - 5) ^ 2 ∧ c ^ 2 ≤ (c + 5) ^ 2 := by
        rcases abs_le.mp hc with ⟨hc1, hc2⟩
        constructor <;> nlinarith
      rintro z (rfl | rfl | rfl | rfl | rfl)
      · exact le_rfl
      · rw [dist_zero_right, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
          norm_sub_sq_real, real_inner_smul_left, hdp]
        nlinarith [sq_nonneg ‖p‖]
      · rw [dist_zero_right, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
          sub_neg_eq_add, norm_add_sq_real, real_inner_smul_left, hdp]
        nlinarith [sq_nonneg ‖p‖]
      · rw [dist_zero_right, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
          show c • d - (5 : ℝ) • d = (c - 5) • d by module, norm_smul, norm_smul, mul_pow,
          mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
        exact mul_le_mul_of_nonneg_right hc2.1 (sq_nonneg _)
      · rw [dist_zero_right, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
          show c • d - (-5 : ℝ) • d = (c + 5) • d by module, norm_smul, norm_smul, mul_pow,
          mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
        exact mul_le_mul_of_nonneg_right hc2.2 (sq_nonneg _)
    have hy₁_mem : y₁ ∈ voronoiCell S 0 := hy_mem (5 / 2) (by norm_num)
    have hy₂_mem : y₂ ∈ voronoiCell S 0 := hy_mem (-5 / 2) (by norm_num)
    have hdiam_ge : 5 * Real.sqrt 2 ≤ diam (voronoiCell S 0) := by
      have hle := dist_le_diam_of_mem hbd hy₁_mem hy₂_mem
      have hdist_eq : dist y₁ y₂ = 5 * Real.sqrt 2 := by
        rw [dist_eq_norm, show y₁ - y₂ = (5 : ℝ) • d by simp [y₁, y₂]; module,
          norm_smul, Real.norm_of_nonneg (by norm_num), hd_norm]
      linarith
    have hsup_eq :
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ dist 0 (diagPairFinFour i)) =
          Real.sqrt 2 := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun i _ ↦ ?_
        rw [dist_zero_left, diagPairFinFour_norm i]
      · have h0 : dist (0 : EuclideanSpace ℝ (Fin 2)) (diagPairFinFour 0) = Real.sqrt 2 := by
          rw [dist_zero_left, diagPairFinFour_norm 0]
        exact h0 ▸ Finset.le_sup' (fun i ↦ dist (0 : EuclideanSpace ℝ (Fin 2)) (diagPairFinFour i))
          (Finset.mem_univ 0)
    rw [hsup_eq]
    nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_pos.mpr zero_lt_two]

end ConeCoveringWitnesses

end Metric

end
