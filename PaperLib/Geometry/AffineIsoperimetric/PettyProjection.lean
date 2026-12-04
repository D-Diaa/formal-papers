module

public import PaperLib.Geometry.Convex.ProjectionBody
public import PaperLib.Geometry.Convex.SmoothBody
public import PaperLib.Geometry.Symmetrization.Basic

import PaperLib.Geometry.Symmetrization.DenseRounding
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Petty's Projection Inequality

This module proves Petty's projection inequality for convex bodies with nonempty interior in any
finite-dimensional real inner product space `E`, establishes full affine (`\mathrm{GL}(E)` and
translation) invariance of Petty's projection product, evaluates the explicit maximizing bound in
dimension three (`(4 / 3) ^ 3`), and exhibits two-dimensional positive and strict-inequality
witnesses (Euclidean unit disk vs centered square `[-1, 1]^2`).

The proof proceeds completely under standard Lean axioms and requires zero boundary smoothness:
1. **Minkowski segment-sum volume identity**: for every `K : ConvexBody E` and `w : E`,
   `volume.real ((K : Set E) + segment ℝ 0 w) = volume.real (K : Set E) + K.projArea w` via
   orthogonal line-section Fubini integration.
2. **Steiner inclusion for polar projection bodies**: for every `K : ConvexBody E` with nonempty
   interior and direction `u : E`, fiberwise segment-sum averaging gives
   `Set.steinerSymmetral u (K.polarProjectionBody hK) ⊆ (K.steinerSymmetral u).polarProjectionBody`,
   whence Steiner symmetrization never decreases `volume.real (K.polarProjectionBody hK)`.
3. **Petty's projection inequality**: combining iterated Steiner volume monotonicity with
   Bianchi–Klain–Lutwak–Yang–Zhang dense Steiner rounding and inner ball-sandwiching yields the
   sharp Euclidean-ball upper bound for `volume.real (Π*(K)) * volume.real K ^ (n - 1)`.

## Main declarations

- `ConvexBody.volume_add_segment_eq_add_projArea`,
  `ConvexBody.volume_add_segment_eq_add_projArea_sub`: exact Minkowski segment-sum volume formulas
  in terms of `ConvexBody.projArea`.
- `ConvexBody.interior_steinerSymmetral_nonempty`,
  `ConvexBody.interior_iteratedSteinerSymmetral_nonempty`,
  `ConvexBody.projArea_steinerSymmetral_le_avg`,
  `ConvexBody.steinerSymmetral_polarProjectionBody_subset`,
  `ConvexBody.steinerSymmetral_polarProjectionBody_le`,
  `ConvexBody.volume_polarProjectionBody_le_steinerSymmetral`,
  `ConvexBody.volume_polarProjectionBody_le_iteratedSteinerSymmetral`: Steiner inclusion and volume
  monotonicity of polar projection bodies.
- `ConvexBody.interior_closedBall_nonempty`,
  `ConvexBody.interior_map_linearEquiv_nonempty`,
  `ConvexBody.polarProjectionBody_anti`,
  `ConvexBody.polarProjectionBody_vadd`, `ConvexBody.projArea_map_linearEquiv`,
  `ConvexBody.polarProjectionBody_map_linearEquiv`,
  `ConvexBody.volume_polarProjectionBody_mul_volume_pow_vadd`,
  `ConvexBody.volume_polarProjectionBody_mul_volume_pow_smul`,
  `ConvexBody.volume_polarProjectionBody_mul_volume_pow_map_linearEquiv`,
  `ConvexBody.volume_polarProjectionBody_mul_volume_pow_le`,
  `ConvexBody.polarProjectionBody_closedBall`,
  `ConvexBody.volume_polarProjectionBody_mul_volume_pow_unitBall`,
  `ConvexBody.volume_polarProjectionBody_mul_volume_pow_le_div_pow`: affine invariance and Petty's
  projection inequality in arbitrary dimension.
- `ConvexBody.projArea_unitBall_euclideanFinThree`,
  `ConvexBody.polarProjectionBody_unitBall_euclideanFinThree`,
  `ConvexBody.volume_polarProjectionBody_mul_volume_sq_unitBall_finThree`,
  `ConvexBody.volume_polarProjectionBody_mul_volume_sq_le_finThree`: explicit three-dimensional
  unit-ball evaluation `(4 / 3) ^ 3` and sharp Petty bound.
- `ConvexBody.volume_polarProjectionBody_mul_volume_unitBall_finTwo`,
  `ConvexBody.volume_polarProjectionBody_mul_volume_le_finTwo`,
  `ConvexBody.interior_unitSquareEuclideanFinTwo_nonempty`,
  `ConvexBody.projArea_unitSquareEuclideanFinTwo`,
  `ConvexBody.volume_unitSquareEuclideanFinTwo`,
  `ConvexBody.volume_polarProjectionBody_unitSquareEuclideanFinTwo`,
  `ConvexBody.volume_polarProjectionBody_mul_volume_unitSquareEuclideanFinTwo`,
  `ConvexBody.volume_polarProjectionBody_mul_volume_unitSquare_lt_unitBall_finTwo`: two-dimensional
  positive and strict-inequality witnesses (`π ^ 2 / 4` on the unit disk vs `2` on `[-1, 1]^2`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal InnerProductSpace Pointwise Topology

namespace ConvexBody

/-! ### Line-section helpers and Minkowski segment-sum volume identity -/

section SegmentSumVolume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma segment_zero_eq_image_Icc (w : E) :
    segment ℝ (0 : E) w = (fun s : ℝ ↦ s • w) '' Icc 0 1 := by
  ext x
  rw [segment_eq_image]
  simp

private lemma segment_zero_eq_image_Icc_norm {w : E} (hw : w ≠ 0) :
    segment ℝ (0 : E) w = (fun r : ℝ ↦ r • (‖w‖⁻¹ • w)) '' Icc 0 ‖w‖ := by
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [segment_zero_eq_image_Icc]
  ext x
  simp only [mem_image, mem_Icc]
  constructor
  · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
    refine ⟨s * ‖w‖, ⟨mul_nonneg hs0 hpos.le, mul_le_of_le_one_left hpos.le hs1⟩, ?_⟩
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
  · rintro ⟨r, ⟨hr0, hrw⟩, rfl⟩
    refine ⟨r / ‖w‖, ⟨div_nonneg hr0 hpos.le, (div_le_one hpos).mpr hrw⟩, ?_⟩
    rw [div_eq_mul_inv, mul_smul]

private lemma isCompact_segment_zero (w : E) : IsCompact (segment ℝ (0 : E) w) := by
  rw [segment_zero_eq_image_Icc]
  exact isCompact_Icc.image (continuous_id.smul continuous_const)

private lemma isCompact_lineSection_of_norm_eq_one {S : Set E} (hS : IsCompact S) {e : E}
    (he : ‖e‖ = 1) (y : (ℝ ∙ e)ᗮ) : IsCompact {t : ℝ | (y : E) + t • e ∈ S} := by
  have hiso : Isometry (fun t : ℝ ↦ (y : E) + t • e) :=
    Isometry.of_dist_eq fun s t ↦ by
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, he, mul_one,
        Real.norm_eq_abs, Real.dist_eq]
  exact hiso.isClosedEmbedding.isCompact_preimage hS

private lemma convex_lineSection_of_convex {S : Set E} (hS : Convex ℝ S) (e : E)
    (y : (ℝ ∙ e)ᗮ) : Convex ℝ {t : ℝ | (y : E) + t • e ∈ S} := by
  intro s hs t ht a b ha hb hab
  have hcomb : (y : E) + (a * s + b * t) • e =
      a • ((y : E) + s • e) + b • ((y : E) + t • e) := by
    calc (y : E) + (a * s + b * t) • e
        = (a + b) • (y : E) + (a * s + b * t) • e := by rw [hab, one_smul]
      _ = a • ((y : E) + s • e) + b • ((y : E) + t • e) := by module
  change (y : E) + (a * s + b * t) • e ∈ S
  rw [hcomb]
  exact hS hs ht ha hb hab

private lemma exists_Icc_of_isCompact_convex_nonempty {I : Set ℝ} (hIc : IsCompact I)
    (hIv : Convex ℝ I) (hIne : I.Nonempty) : ∃ a b : ℝ, a ≤ b ∧ I = Icc a b := by
  obtain ⟨a, ha, hamin⟩ := hIc.exists_isLeast hIne
  obtain ⟨b, hb, hbmax⟩ := hIc.exists_isGreatest hIne
  exact ⟨a, b, hamin hb, Subset.antisymm (fun _ hx ↦ ⟨hamin hx, hbmax hx⟩)
    ((hIv.isConnected hIne).Icc_subset ha hb)⟩

private lemma Icc_add_Icc_eq {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    Icc a b + Icc c d = Icc (a + c) (b + d) := by
  ext x
  constructor
  · rintro ⟨u, ⟨hu1, hu2⟩, v, ⟨hv1, hv2⟩, rfl⟩
    exact ⟨add_le_add hu1 hv1, add_le_add hu2 hv2⟩
  · rintro ⟨hx1, hx2⟩
    refine ⟨min b (x - c), ⟨le_min hab (by linarith), min_le_left _ _⟩,
      x - min b (x - c), ⟨?_, ?_⟩, add_sub_cancel _ _⟩
    · rcases le_total b (x - c) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    · rcases le_total b (x - c) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith [hcd]

section FiniteDimensionalSegment

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma volume_real_eq_integral_sections {S : Set E} (hS : IsCompact S) {e : E}
    (he : ‖e‖ = 1) :
    Integrable (fun y : (ℝ ∙ e)ᗮ ↦ volume.real {t : ℝ | (y : E) + t • e ∈ S}) volume ∧
      volume.real S = ∫ y : (ℝ ∙ e)ᗮ, volume.real {t : ℝ | (y : E) + t • e ∈ S} := by
  have hmeas :=
    TauCeti.aemeasurable_volume_lineSection e he hS.isClosed.measurableSet.nullMeasurableSet
  have hvol :=
    TauCeti.volume_eq_lintegral_volume_lineSection e he hS.isClosed.measurableSet.nullMeasurableSet
  have hlt : ∫⁻ y : (ℝ ∙ e)ᗮ, volume {t : ℝ | (y : E) + t • e ∈ S} ≠ ∞ :=
    hvol ▸ hS.measure_lt_top.ne
  refine ⟨integrable_toReal_of_lintegral_ne_top hmeas hlt, ?_⟩
  rw [measureReal_def, hvol, ← integral_toReal hmeas (ae_lt_top' hmeas hlt)]
  rfl

/-- **Minkowski segment-sum volume identity**: for every convex body `K : ConvexBody E` and vector
`w : E`, adding the line segment `segment ℝ 0 w` increases the volume of `K` by `K.projArea w`. -/
theorem volume_add_segment_eq_add_projArea (K : ConvexBody E) (w : E) :
    volume.real ((K : Set E) + segment ℝ (0 : E) w) =
      volume.real (K : Set E) + K.projArea w := by
  by_cases hw : w = 0
  · subst hw
    simp [segment_same]
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  set e : E := ‖w‖⁻¹ • w
  have he : ‖e‖ = 1 := norm_smul_inv_norm hw
  have hw_eq : w = ‖w‖ • e := (smul_inv_smul₀ hnorm_pos.ne' w).symm
  let P : Set (ℝ ∙ e)ᗮ := Subtype.val ⁻¹' ((ℝ ∙ e)ᗮ.starProjection '' (K : Set E))
  have hP_eq_img : P = (fun x : E ↦ (⟨(ℝ ∙ e)ᗮ.starProjection x,
      Submodule.starProjection_apply_mem _ x⟩ : (ℝ ∙ e)ᗮ)) '' (K : Set E) := by
    ext y
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, Subtype.ext hxy⟩,
      fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, congrArg Subtype.val hxy⟩⟩
  have hP_cpt : IsCompact P := by
    rw [hP_eq_img]
    exact K.isCompact.image ((ℝ ∙ e)ᗮ.starProjection.continuous.subtype_mk _)
  have hsum_cpt : IsCompact ((K : Set E) + segment ℝ (0 : E) w) :=
    K.isCompact.add (isCompact_segment_zero w)
  obtain ⟨hIK, hvolK⟩ := volume_real_eq_integral_sections K.isCompact he
  obtain ⟨hIsum, hvolSum⟩ := volume_real_eq_integral_sections hsum_cpt he
  have hmem_P_iff : ∀ y : (ℝ ∙ e)ᗮ, y ∈ P ↔
      {t : ℝ | (y : E) + t • e ∈ (K : Set E)}.Nonempty := by
    intro y
    constructor
    · rintro ⟨x, hx, hxy⟩
      have hdiff : x - (y : E) ∈ ℝ ∙ e := by
        rw [← hxy]
        have hsub := (ℝ ∙ e)ᗮ.sub_starProjection_mem_orthogonal x
        rwa [Submodule.orthogonal_orthogonal] at hsub
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hdiff
      refine ⟨t, ?_⟩
      change (y : E) + t • e ∈ (K : Set E)
      rwa [show (y : E) + t • e = x by rw [ht]; abel]
    · rintro ⟨t, ht⟩
      refine ⟨(y : E) + t • e, ht, ?_⟩
      rw [map_add, map_smul, Submodule.starProjection_eq_self_iff.mpr y.2,
        Submodule.starProjection_orthogonalComplement_singleton_eq_zero, smul_zero, add_zero]
  have hsect_sum : ∀ y : (ℝ ∙ e)ᗮ,
      {t : ℝ | (y : E) + t • e ∈ (K : Set E) + segment ℝ (0 : E) w} =
        {t : ℝ | (y : E) + t • e ∈ (K : Set E)} + Icc 0 ‖w‖ := by
    intro y
    ext t
    rw [segment_zero_eq_image_Icc_norm hw]
    constructor
    · rintro ⟨x, hx, _, ⟨r, hr, rfl⟩, hxeq⟩
      have hxeq' : x + r • e = (y : E) + t • e := hxeq
      have hx_line : (y : E) + (t - r) • e = x := by
        calc (y : E) + (t - r) • e = ((y : E) + t • e) - r • e := by module
          _ = (x + r • e) - r • e := by rw [← hxeq']
          _ = x := add_sub_cancel_right x (r • e)
      exact ⟨t - r, by change (y : E) + (t - r) • e ∈ (K : Set E); rwa [hx_line],
        r, hr, sub_add_cancel t r⟩
    · rintro ⟨s, hs, r, hr, rfl⟩
      refine ⟨(y : E) + s • e, hs, r • e, ⟨r, hr, rfl⟩, ?_⟩
      module
  let g : (ℝ ∙ e)ᗮ → ℝ := P.indicator (fun _ ↦ ‖w‖)
  have hg_int : Integrable g volume :=
    (integrableOn_const hP_cpt.measure_lt_top.ne).integrable_indicator hP_cpt.isClosed.measurableSet
  have hpointwise : ∀ y : (ℝ ∙ e)ᗮ,
      volume.real {t : ℝ | (y : E) + t • e ∈ (K : Set E) + segment ℝ (0 : E) w} =
        volume.real {t : ℝ | (y : E) + t • e ∈ (K : Set E)} + g y := by
    intro y
    rw [hsect_sum y]
    by_cases hy : y ∈ P
    · obtain ⟨a, b, hab, hIcc⟩ := exists_Icc_of_isCompact_convex_nonempty
        (isCompact_lineSection_of_norm_eq_one K.isCompact he y)
        (convex_lineSection_of_convex K.convex e y) ((hmem_P_iff y).mp hy)
      dsimp only [g]
      rw [indicator_of_mem hy, hIcc, Icc_add_Icc_eq hab hnorm_pos.le, add_zero,
        measureReal_def, measureReal_def, Real.volume_Icc, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
      ring
    · have hempty : {t : ℝ | (y : E) + t • e ∈ (K : Set E)} = ∅ :=
        not_nonempty_iff_eq_empty.mp (mt (hmem_P_iff y).mpr hy)
      dsimp only [g]
      rw [indicator_of_notMem hy, hempty, empty_add, measureReal_empty, add_zero]
  have hint_g : ∫ y : (ℝ ∙ e)ᗮ, g y = K.projArea w := by
    dsimp only [g]
    rw [integral_indicator_const _ hP_cpt.isClosed.measurableSet, smul_eq_mul, mul_comm]
    have hpe : K.projArea e = volume.real P := by
      rw [projArea_def, he, one_mul]
    conv_rhs => rw [hw_eq, projArea_smul, abs_of_pos hnorm_pos, hpe]
  rw [hvolSum, show (fun y : (ℝ ∙ e)ᗮ ↦
      volume.real {t : ℝ | (y : E) + t • e ∈ (K : Set E) + segment ℝ (0 : E) w}) =
      (fun y : (ℝ ∙ e)ᗮ ↦ volume.real {t : ℝ | (y : E) + t • e ∈ (K : Set E)} + g y) from
      funext hpointwise, integral_add hIK hg_int, ← hvolK, hint_g]

/-- Translated segment-sum volume identity: for every convex body `K : ConvexBody E` and endpoints
`a, b : E`, `volume.real ((K : Set E) + segment ℝ a b) = volume.real (K : Set E) +
K.projArea (b - a)`. -/
theorem volume_add_segment_eq_add_projArea_sub (K : ConvexBody E) (a b : E) :
    volume.real ((K : Set E) + segment ℝ a b) =
      volume.real (K : Set E) + K.projArea (b - a) := by
  have hseg : segment ℝ a b = a +ᵥ segment ℝ (0 : E) (b - a) := by
    rw [segment_eq_image, segment_eq_image]
    ext x
    simp only [mem_vadd_set, mem_image, smul_zero, zero_add, vadd_eq_add]
    refine ⟨fun ⟨t, ht, htx⟩ ↦ ⟨t • (b - a), ⟨t, ht, rfl⟩, by rw [← htx]; module⟩,
      fun ⟨_, ⟨t, ht, rfl⟩, htx⟩ ↦ ⟨t, ht, by rw [← htx]; module⟩⟩
  have hvadd : (K : Set E) + (a +ᵥ segment ℝ (0 : E) (b - a)) =
      a +ᵥ ((K : Set E) + segment ℝ (0 : E) (b - a)) := by
    ext x
    constructor
    · rintro ⟨y, hy, _, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨y + z, ⟨y, hy, z, hz, rfl⟩, by change a + (y + z) = y + (a + z); abel⟩
    · rintro ⟨_, ⟨y, hy, z, hz, rfl⟩, rfl⟩
      exact ⟨y, hy, a + z, ⟨z, hz, rfl⟩, by change y + (a + z) = a + (y + z); abel⟩
  rw [hseg, hvadd, measureReal_def, measure_vadd, ← measureReal_def,
    volume_add_segment_eq_add_projArea]

end FiniteDimensionalSegment

end SegmentSumVolume

/-! ### Steiner inclusion and volume monotonicity of `polarProjectionBody` -/

section SteinerPolarProjectionBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Steiner symmetrization preserves nonemptiness of the interior of a convex body. -/
theorem interior_steinerSymmetral_nonempty {K : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) (u : E) :
    (interior (K.steinerSymmetral u : Set E)).Nonempty := by
  have hpos : 0 < volume.real (K : Set E) :=
    ENNReal.toReal_pos (K.convex.addHaar_pos_iff_interior_nonempty.mpr hK).ne'
      K.isCompact.measure_lt_top.ne
  rw [← K.volume_steinerSymmetral u] at hpos
  have hv : 0 < volume (K.steinerSymmetral u : Set E) := pos_iff_ne_zero.mpr fun h0 ↦ by
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos
  exact (K.steinerSymmetral u).convex.addHaar_pos_iff_interior_nonempty.mp hv

/-- Iterated Steiner symmetrization preserves nonemptiness of the interior at every step. -/
theorem interior_iteratedSteinerSymmetral_nonempty {K : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) (u : ℕ → E) (m : ℕ) :
    (interior (K.iteratedSteinerSymmetral u m : Set E)).Nonempty := by
  induction m with
  | zero => exact hK
  | succ k ih => exact interior_steinerSymmetral_nonempty ih (u k)

private lemma sub_le_volume_real_of_isCompact_convex {F : Set ℝ} (hFc : IsCompact F)
    (hFv : Convex ℝ F) {p q : ℝ} (hp : p ∈ F) (hq : q ∈ F) :
    p - q ≤ volume.real F := by
  obtain ⟨c, d, hcd, rfl⟩ := exists_Icc_of_isCompact_convex_nonempty hFc hFv ⟨p, hp⟩
  rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hcd)]
  linarith [hp.1, hp.2, hq.1, hq.2]

/-- **Fiberwise projection-area averaging under Steiner symmetrization**: for a unit vector `u`,
any vector `v ∈ (ℝ ∙ u)ᗮ`, and heights `t₁, t₂ : ℝ`, the projection area of `K.steinerSymmetral u`
along `v + ((t₁ - t₂) / 2) • u` never exceeds the average of `K.projArea (v + t₁ • u)` and
`K.projArea (v + t₂ • u)`. -/
theorem projArea_steinerSymmetral_le_avg (K : ConvexBody E) {u v : E}
    (hu : ‖u‖ = 1) (hv : v ∈ (ℝ ∙ u)ᗮ) (t₁ t₂ : ℝ) :
    (K.steinerSymmetral u).projArea (v + ((t₁ - t₂) / 2) • u) ≤
      (1 / 2) * K.projArea (v + t₁ • u) + (1 / 2) * K.projArea (v + t₂ • u) := by
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (hu ▸ one_ne_zero)
  have huv : ⟪u, v⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv
  set L : ℝ := (t₁ - t₂) / 2
  let A₀ : Set E := (K.steinerSymmetral u : Set E) + segment ℝ (0 : E) (v + L • u)
  let A₁ : Set E := (K : Set E) + segment ℝ (0 : E) (v + t₁ • u)
  let A₂ : Set E := (K : Set E) + segment ℝ (0 : E) (v + t₂ • u)
  have hA₀_cpt : IsCompact A₀ :=
    (K.steinerSymmetral u).isCompact.add (isCompact_segment_zero _)
  have hA₁_cpt : IsCompact A₁ := K.isCompact.add (isCompact_segment_zero _)
  have hA₂_cpt : IsCompact A₂ := K.isCompact.add (isCompact_segment_zero _)
  have hA₀_conv : Convex ℝ A₀ := (K.steinerSymmetral u).convex.add (convex_segment _ _)
  have hA₁_conv : Convex ℝ A₁ := K.convex.add (convex_segment _ _)
  have hA₂_conv : Convex ℝ A₂ := K.convex.add (convex_segment _ _)
  obtain ⟨hI₀, hvol₀⟩ := volume_real_eq_integral_sections hA₀_cpt hu
  obtain ⟨hI₁, hvol₁⟩ := volume_real_eq_integral_sections hA₁_cpt hu
  obtain ⟨hI₂, hvol₂⟩ := volume_real_eq_integral_sections hA₂_cpt hu
  have hvol_ineq : volume.real A₀ ≤ (1 / 2) * volume.real A₁ + (1 / 2) * volume.real A₂ := by
    rw [hvol₀, hvol₁, hvol₂, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hI₁.const_mul _) (hI₂.const_mul _)]
    refine integral_mono hI₀ ((hI₁.const_mul _).add (hI₂.const_mul _)) fun z ↦ ?_
    let F₀ : Set ℝ := {r : ℝ | (z : E) + r • u ∈ A₀}
    let F₁ : Set ℝ := {r : ℝ | (z : E) + r • u ∈ A₁}
    let F₂ : Set ℝ := {r : ℝ | (z : E) + r • u ∈ A₂}
    change volume.real F₀ ≤ (1 / 2) * volume.real F₁ + (1 / 2) * volume.real F₂
    rcases F₀.eq_empty_or_nonempty with hF₀_emp | hF₀_ne
    · rw [hF₀_emp, measureReal_empty]
      linarith [measureReal_nonneg (μ := volume) (s := F₁),
        measureReal_nonneg (μ := volume) (s := F₂)]
    have hF₀_cpt : IsCompact F₀ := isCompact_lineSection_of_norm_eq_one hA₀_cpt hu z
    have hF₀_conv : Convex ℝ F₀ := convex_lineSection_of_convex hA₀_conv u z
    obtain ⟨r_lo, r_hi, hr_le, hF₀_Icc⟩ :=
      exists_Icc_of_isCompact_convex_nonempty hF₀_cpt hF₀_conv hF₀_ne
    have hunpack : ∀ {r : ℝ}, r ∈ F₀ →
        ∃ s ∈ Icc (0 : ℝ) 1, ∃ a b : ℝ,
          ((z : E) - s • v) + a • u ∈ (K : Set E) ∧
          ((z : E) - s • v) + b • u ∈ (K : Set E) ∧
          r = (a - b) / 2 + s * L := by
      intro r hr
      rcases hr with ⟨p, hp, q, hq, hpq⟩
      rw [segment_zero_eq_image_Icc] at hq
      rcases hq with ⟨s, hs, rfl⟩
      rw [coe_steinerSymmetral, Set.mem_steinerSymmetral_iff_midpoint hu_ne K.isCompact K.convex]
        at hp
      rcases hp with ⟨x₁, hx₁, x₂, hx₂, hproj, rfl⟩
      set w₀ : E := EuclideanGeometry.orthComplProj u x₁
      set a : ℝ := ⟪u, x₁⟫_ℝ
      set b : ℝ := ⟪u, x₂⟫_ℝ
      have hx₁_eq : w₀ + a • u = x₁ := by
        simpa [w₀, a, add_comm] using
          EuclideanGeometry.inner_smul_add_orthComplProj_of_norm_eq_one hu x₁
      have hx₂_eq : w₀ + b • u = x₂ := by
        have h := EuclideanGeometry.inner_smul_add_orthComplProj_of_norm_eq_one hu x₂
        rwa [← hproj, add_comm] at h
      have hw₀_inner : ⟪u, w₀⟫_ℝ = 0 := by
        dsimp [w₀]; exact EuclideanGeometry.inner_orthComplProj_right u x₁
      have hrefl_x₂ : EuclideanGeometry.orthReflection u x₂ = w₀ - b • u := by
        rw [← hx₂_eq, map_add,
          EuclideanGeometry.orthReflection_eq_self_of_inner_eq_zero hw₀_inner,
          map_smul, EuclideanGeometry.orthReflection_self, smul_neg, sub_eq_add_neg]
      have hp_eq : (1 / 2 : ℝ) • (x₁ + EuclideanGeometry.orthReflection u x₂) =
          w₀ + ((a - b) / 2) • u := by
        rw [← hx₁_eq, hrefl_x₂]
        calc (1 / 2 : ℝ) • ((w₀ + a • u) + (w₀ - b • u))
            = w₀ + ((1 / 2 : ℝ) * (a - b)) • u := by module
          _ = w₀ + ((a - b) / 2) • u := by ring_nf
      have hpq' : (w₀ + s • v) + ((a - b) / 2 + s * L) • u = (z : E) + r • u := by
        calc (w₀ + s • v) + ((a - b) / 2 + s * L) • u
            = (w₀ + ((a - b) / 2) • u) + s • (v + L • u) := by module
          _ = (z : E) + r • u := by rw [← hp_eq]; exact hpq
      have huz : ⟪u, (z : E)⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.2
      have hr_eq : r = (a - b) / 2 + s * L := by
        have hin := congrArg (⟪u, ·⟫_ℝ) hpq'
        simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu,
          one_pow, mul_one, hw₀_inner, huv, huz, mul_zero, zero_add] at hin
        exact hin.symm
      have hw₀_eq : w₀ = (z : E) - s • v := by
        rw [hr_eq] at hpq'
        have hcancel := add_right_cancel hpq'
        calc w₀ = (w₀ + s • v) - s • v := (add_sub_cancel_right w₀ (s • v)).symm
          _ = (z : E) - s • v := by rw [hcancel]
      exact ⟨s, hs, a, b, by rwa [← hw₀_eq, hx₁_eq], by rwa [← hw₀_eq, hx₂_eq], hr_eq⟩
    have hmem_F : ∀ {s c t : ℝ}, s ∈ Icc (0 : ℝ) 1 →
        ((z : E) - s • v) + c • u ∈ (K : Set E) →
        (z : E) + (c + s * t) • u ∈ (K : Set E) + segment ℝ (0 : E) (v + t • u) := by
      intro s c t hs hc
      refine ⟨((z : E) - s • v) + c • u, hc, s • (v + t • u), ?_, ?_⟩
      · rw [segment_zero_eq_image_Icc]
        exact ⟨s, hs, rfl⟩
      · module
    have hr_hi_mem : r_hi ∈ F₀ := hF₀_Icc.symm ▸ ⟨hr_le, le_rfl⟩
    have hr_lo_mem : r_lo ∈ F₀ := hF₀_Icc.symm ▸ ⟨le_rfl, hr_le⟩
    obtain ⟨s₁, hs₁, a₁, b₁, ha₁, hb₁, hr_hi_eq⟩ := hunpack hr_hi_mem
    obtain ⟨s₂, hs₂, a₂, b₂, ha₂, hb₂, hr_lo_eq⟩ := hunpack hr_lo_mem
    have hdiff₁ : (a₁ + s₁ * t₁) - (a₂ + s₂ * t₁) ≤ volume.real F₁ :=
      sub_le_volume_real_of_isCompact_convex
        (isCompact_lineSection_of_norm_eq_one hA₁_cpt hu z)
        (convex_lineSection_of_convex hA₁_conv u z)
        (hmem_F hs₁ ha₁) (hmem_F hs₂ ha₂)
    have hdiff₂ : (b₂ + s₂ * t₂) - (b₁ + s₁ * t₂) ≤ volume.real F₂ :=
      sub_le_volume_real_of_isCompact_convex
        (isCompact_lineSection_of_norm_eq_one hA₂_cpt hu z)
        (convex_lineSection_of_convex hA₂_conv u z)
        (hmem_F hs₂ hb₂) (hmem_F hs₁ hb₁)
    have hvolF₀ : volume.real F₀ = r_hi - r_lo := by
      rw [hF₀_Icc, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hr_le)]
    have halg : r_hi - r_lo =
        (1 / 2) * ((a₁ + s₁ * t₁) - (a₂ + s₂ * t₁)) +
          (1 / 2) * ((b₂ + s₂ * t₂) - (b₁ + s₁ * t₂)) := by
      rw [hr_hi_eq, hr_lo_eq]
      dsimp [L]
      ring
    linarith
  dsimp only [A₀, A₁, A₂] at hvol_ineq
  rw [volume_add_segment_eq_add_projArea, volume_add_segment_eq_add_projArea,
    volume_add_segment_eq_add_projArea, K.volume_steinerSymmetral u] at hvol_ineq
  linarith

/-- **Steiner inclusion for polar projection bodies (set form)**: for any convex body
`K : ConvexBody E` with nonempty interior and any direction `u : E`, the Steiner symmetral of
`K.polarProjectionBody hK` is contained in `(K.steinerSymmetral u).polarProjectionBody`. -/
theorem steinerSymmetral_polarProjectionBody_subset (K : ConvexBody E)
    (hK : (interior (K : Set E)).Nonempty) (u : E) :
    Set.steinerSymmetral u (K.polarProjectionBody hK : Set E) ⊆
      ((K.steinerSymmetral u).polarProjectionBody
        (K.interior_steinerSymmetral_nonempty hK u) : Set E) := by
  by_cases hu : u = 0
  · subst hu
    intro x hx
    rw [Set.steinerSymmetral_zero] at hx
    simpa [steinerSymmetral_zero] using hx
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set e : E := ‖u‖⁻¹ • u
  have he : ‖e‖ = 1 := norm_smul_inv_norm hu
  have he_ne : e ≠ 0 := norm_ne_zero_iff.mp (he ▸ one_ne_zero)
  have hinv_ne : ‖u‖⁻¹ ≠ 0 := inv_ne_zero hnorm_pos.ne'
  rw [← Set.steinerSymmetral_smul_left hinv_ne u (K.polarProjectionBody hK).isCompact
    (K.polarProjectionBody hK).convex]
  intro x hx
  rw [Set.mem_steinerSymmetral_iff_midpoint he_ne (K.polarProjectionBody hK).isCompact
    (K.polarProjectionBody hK).convex] at hx
  rcases hx with ⟨x₁, hx₁, x₂, hx₂, hproj, rfl⟩
  rw [SetLike.mem_coe, mem_polarProjectionBody] at hx₁ hx₂ ⊢
  rw [← K.steinerSymmetral_smul_left hinv_ne u]
  set v : E := EuclideanGeometry.orthComplProj e x₁
  set t₁ : ℝ := ⟪e, x₁⟫_ℝ
  set t₂ : ℝ := ⟪e, x₂⟫_ℝ
  have hv_mem : v ∈ (ℝ ∙ e)ᗮ :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (EuclideanGeometry.inner_orthComplProj_right e x₁)
  have hx₁_eq : x₁ = v + t₁ • e := by
    simpa [v, t₁, add_comm] using
      (EuclideanGeometry.inner_smul_add_orthComplProj_of_norm_eq_one he x₁).symm
  have hx₂_eq : x₂ = v + t₂ • e := by
    have h := (EuclideanGeometry.inner_smul_add_orthComplProj_of_norm_eq_one he x₂).symm
    rwa [← hproj, add_comm] at h
  have hrefl_x₂ : EuclideanGeometry.orthReflection e x₂ = v - t₂ • e := by
    rw [hx₂_eq, map_add,
      EuclideanGeometry.orthReflection_eq_self_of_inner_eq_zero
        (EuclideanGeometry.inner_orthComplProj_right e x₁),
      map_smul, EuclideanGeometry.orthReflection_self, smul_neg, sub_eq_add_neg]
  have hmid_eq : (1 / 2 : ℝ) • (x₁ + EuclideanGeometry.orthReflection e x₂) =
      v + ((t₁ - t₂) / 2) • e := by
    rw [hx₁_eq, hrefl_x₂]
    calc (1 / 2 : ℝ) • ((v + t₁ • e) + (v - t₂ • e))
        = v + ((1 / 2 : ℝ) * (t₁ - t₂)) • e := by module
      _ = v + ((t₁ - t₂) / 2) • e := by ring_nf
  rw [hmid_eq]
  have havg := K.projArea_steinerSymmetral_le_avg he hv_mem t₁ t₂
  rw [← hx₁_eq, ← hx₂_eq] at havg
  linarith

/-- **Steiner inclusion for polar projection bodies (`ConvexBody` order form)**:
`(K.polarProjectionBody hK).steinerSymmetral u ≤ (K.steinerSymmetral u).polarProjectionBody _`. -/
theorem steinerSymmetral_polarProjectionBody_le (K : ConvexBody E)
    (hK : (interior (K : Set E)).Nonempty) (u : E) :
    (K.polarProjectionBody hK).steinerSymmetral u ≤
      (K.steinerSymmetral u).polarProjectionBody
        (K.interior_steinerSymmetral_nonempty hK u) :=
  K.steinerSymmetral_polarProjectionBody_subset hK u

/-- **Steiner volume monotonicity of polar projection bodies**: Steiner symmetrizing a convex body
`K` along any direction `u : E` never decreases the volume of its polar projection body. -/
theorem volume_polarProjectionBody_le_steinerSymmetral (K : ConvexBody E)
    (hK : (interior (K : Set E)).Nonempty) (u : E) :
    volume.real (K.polarProjectionBody hK : Set E) ≤
      volume.real ((K.steinerSymmetral u).polarProjectionBody
        (K.interior_steinerSymmetral_nonempty hK u) : Set E) := by
  rw [← (K.polarProjectionBody hK).volume_steinerSymmetral u]
  exact measureReal_mono (K.steinerSymmetral_polarProjectionBody_le hK u)
    ((K.steinerSymmetral u).polarProjectionBody _).isCompact.measure_lt_top.ne

/-- **Iterated Steiner volume monotonicity of polar projection bodies**: along any sequence of
directions `u : ℕ → E`, `volume.real (K.polarProjectionBody hK)` never exceeds
`volume.real ((K.iteratedSteinerSymmetral u m).polarProjectionBody _)`. -/
theorem volume_polarProjectionBody_le_iteratedSteinerSymmetral (K : ConvexBody E)
    (hK : (interior (K : Set E)).Nonempty) (u : ℕ → E) (m : ℕ) :
    volume.real (K.polarProjectionBody hK : Set E) ≤
      volume.real ((K.iteratedSteinerSymmetral u m).polarProjectionBody
        (K.interior_iteratedSteinerSymmetral_nonempty hK u m) : Set E) := by
  induction m with
  | zero => exact le_rfl
  | succ k ih =>
    exact ih.trans
      ((K.iteratedSteinerSymmetral u k).volume_polarProjectionBody_le_steinerSymmetral
        (K.interior_iteratedSteinerSymmetral_nonempty hK u k) (u k))

end SteinerPolarProjectionBody

/-! ### Affine invariance and Petty's projection inequality -/

section PettyProjectionInequality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Every closed ball of strictly positive radius has nonempty interior. -/
theorem interior_closedBall_nonempty (x : E) {r : ℝ} (hr : 0 < r) :
    (interior (closedBall x _ hr.le : Set E)).Nonempty :=
  ⟨x, interior_maximal (by rw [coe_closedBall]; exact Metric.ball_subset_closedBall)
    Metric.isOpen_ball (Metric.mem_ball_self hr)⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- Mapping a convex body with nonempty interior by a linear equivalence preserves nonemptiness of
its interior. -/
theorem interior_map_linearEquiv_nonempty {K : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) (T : E ≃ₗ[ℝ] E) :
    (interior (K.map T.toLinearMap.toContinuousLinearMap : Set E)).Nonempty := by
  let hhomeo : E ≃ₜ E := T.toContinuousLinearEquiv.toHomeomorph
  obtain ⟨x, hx⟩ := hK
  refine ⟨hhomeo x, ?_⟩
  rw [coe_map]
  have himg : (T.toLinearMap.toContinuousLinearMap : E → E) = hhomeo := rfl
  rw [himg, ← hhomeo.image_interior]
  exact ⟨x, hx, rfl⟩

/-- Antitonicity of `ConvexBody.polarProjectionBody` with respect to convex-body inclusion. -/
theorem polarProjectionBody_anti {K L : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) (hL : (interior (L : Set E)).Nonempty)
    (hKL : K ≤ L) :
    L.polarProjectionBody hL ≤ K.polarProjectionBody hK := by
  intro x hx
  rw [mem_polarProjectionBody] at hx ⊢
  exact (projArea_mono hKL x).trans hx

/-- Translating a convex body by a singleton `singleton v + K` leaves its polar projection body
unchanged. -/
theorem polarProjectionBody_vadd (K : ConvexBody E) (hK : (interior (K : Set E)).Nonempty)
    (v : E) :
    (singleton v + K).polarProjectionBody (by
        obtain ⟨x, hx⟩ := hK
        refine ⟨v + x, interior_maximal ?_ (isOpen_interior.vadd v)
          (mem_vadd_set.mpr ⟨x, hx, rfl⟩)⟩
        rw [coe_add, coe_singleton, Set.singleton_add]
        rintro _ ⟨y, hy, rfl⟩
        exact ⟨y, interior_subset hy, rfl⟩) =
      K.polarProjectionBody hK := by
  ext x
  simp [projArea_vadd]

/-- **Linear transformation law for `ConvexBody.projArea`**: for any linear equivalence
`T : E ≃ₗ[ℝ] E`, `(K.map T).projArea u = |det T| * K.projArea (T.symm u)`. -/
theorem projArea_map_linearEquiv (K : ConvexBody E) (T : E ≃ₗ[ℝ] E) (u : E) :
    (K.map T.toLinearMap.toContinuousLinearMap).projArea u =
      |LinearMap.det T.toLinearMap| * K.projArea (T.symm u) := by
  have hseg : T '' segment ℝ (0 : E) (T.symm u) = segment ℝ (0 : E) u := by
    rw [segment_zero_eq_image_Icc, segment_zero_eq_image_Icc]
    ext x
    simp only [mem_image]
    exact ⟨fun ⟨_, ⟨s, hs, rfl⟩, hx⟩ ↦
        ⟨s, hs, by rw [← hx, map_smul, T.apply_symm_apply]⟩,
      fun ⟨s, hs, hx⟩ ↦
        ⟨s • T.symm u, ⟨s, hs, rfl⟩, by rw [map_smul, T.apply_symm_apply, hx]⟩⟩
  have hset : (K.map T.toLinearMap.toContinuousLinearMap : Set E) + segment ℝ (0 : E) u =
      T.toLinearMap '' ((K : Set E) + segment ℝ (0 : E) (T.symm u)) := by
    rw [coe_map, LinearMap.coe_toContinuousLinearMap', ← hseg]
    ext x
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, map_add T a b⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨T a, ⟨a, ha, rfl⟩, T b, ⟨b, hb, rfl⟩, (map_add T a b).symm⟩
  have hvol_map : ∀ S : Set E,
      volume.real (T.toLinearMap '' S) = |LinearMap.det T.toLinearMap| * volume.real S := by
    intro S
    rw [measureReal_def, measureReal_def, Measure.addHaar_image_linearMap,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  have h1 := volume_add_segment_eq_add_projArea
    (K.map T.toLinearMap.toContinuousLinearMap) u
  rw [hset, hvol_map, volume_add_segment_eq_add_projArea, mul_add] at h1
  have h2 : volume.real (K.map T.toLinearMap.toContinuousLinearMap : Set E) =
      |LinearMap.det T.toLinearMap| * volume.real (K : Set E) := by
    rw [coe_map, LinearMap.coe_toContinuousLinearMap']
    exact hvol_map (K : Set E)
  linarith

/-- **Linear transformation law for `ConvexBody.polarProjectionBody`**: for any linear equivalence
`T : E ≃ₗ[ℝ] E`, `(K.map T).polarProjectionBody` equals
`|det T|⁻¹ • (K.polarProjectionBody hK).map T`. -/
theorem polarProjectionBody_map_linearEquiv (K : ConvexBody E)
    (hK : (interior (K : Set E)).Nonempty) (T : E ≃ₗ[ℝ] E) :
    (K.map T.toLinearMap.toContinuousLinearMap).polarProjectionBody
        (interior_map_linearEquiv_nonempty hK T) =
      (|LinearMap.det T.toLinearMap|⁻¹) •
        (K.polarProjectionBody hK).map T.toLinearMap.toContinuousLinearMap := by
  have hdet_ne : LinearMap.det T.toLinearMap ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  have habs_pos : 0 < |LinearMap.det T.toLinearMap| := abs_pos.mpr hdet_ne
  apply ConvexBody.ext
  ext x
  rw [coe_polarProjectionBody, Set.mem_ofPred_eq, projArea_map_linearEquiv, coe_smul, coe_map,
    mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero habs_pos.ne'), inv_inv]
  constructor
  · intro hx
    refine ⟨T.symm (|LinearMap.det T.toLinearMap| • x), ?_, ?_⟩
    · rw [coe_polarProjectionBody, Set.mem_ofPred_eq, map_smul, projArea_smul,
        abs_of_pos habs_pos]
      exact hx
    · change T (T.symm (|LinearMap.det T.toLinearMap| • x)) = |LinearMap.det T.toLinearMap| • x
      exact T.apply_symm_apply _
  · rintro ⟨y, hy, hyx⟩
    have hy_eq : T.symm x = |LinearMap.det T.toLinearMap|⁻¹ • y := by
      have hTy : T y = |LinearMap.det T.toLinearMap| • x := hyx
      apply T.injective
      rw [T.apply_symm_apply, map_smul, hTy, inv_smul_smul₀ habs_pos.ne']
    rw [hy_eq, projArea_smul, abs_of_pos (inv_pos.mpr habs_pos),
      ← mul_assoc, mul_inv_cancel₀ habs_pos.ne', one_mul]
    exact mem_polarProjectionBody.mp hy

/-- Translation invariance of Petty's projection product `vol(Π*(K)) * vol(K)^(n - 1)`. -/
theorem volume_polarProjectionBody_mul_volume_pow_vadd (K : ConvexBody E)
    (hK : (interior (K : Set E)).Nonempty) (v : E) :
    volume.real ((singleton v + K).polarProjectionBody (by
        obtain ⟨x, hx⟩ := hK
        refine ⟨v + x, interior_maximal ?_ (isOpen_interior.vadd v)
          (mem_vadd_set.mpr ⟨x, hx, rfl⟩)⟩
        rw [coe_add, coe_singleton, Set.singleton_add]
        rintro _ ⟨y, hy, rfl⟩
        exact ⟨y, interior_subset hy, rfl⟩) : Set E) *
      volume.real ((singleton v + K : ConvexBody E) : Set E) ^ (finrank ℝ E - 1) =
    volume.real (K.polarProjectionBody hK : Set E) *
      volume.real (K : Set E) ^ (finrank ℝ E - 1) := by
  rw [K.polarProjectionBody_vadd hK v]
  congr 2
  have hvadd : ((singleton v + K : ConvexBody E) : Set E) = v +ᵥ (K : Set E) := by
    rw [coe_add, coe_singleton, Set.singleton_add]
    rfl
  rw [hvadd, measureReal_def, measure_vadd, ← measureReal_def]

private lemma volume_real_smul_set (c : ℝ) (S : Set E) :
    volume.real (c • S) = |c| ^ finrank ℝ E * volume.real S := by
  rw [measureReal_def, measureReal_def, Measure.addHaar_smul volume c S,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), abs_pow]

/-- Nonzero scalar dilation invariance of Petty's projection product in positive dimension. -/
theorem volume_polarProjectionBody_mul_volume_pow_smul (K : ConvexBody E)
    (hK : (interior (K : Set E)).Nonempty) {c : ℝ} (hc : c ≠ 0) :
    volume.real ((c • K).polarProjectionBody (by
        obtain ⟨x, hx⟩ := hK
        refine ⟨c • x, ?_⟩
        rw [coe_smul, interior_smul₀ hc]
        exact smul_mem_smul_set hx) : Set E) *
      volume.real ((c • K : ConvexBody E) : Set E) ^ (finrank ℝ E - 1) =
    volume.real (K.polarProjectionBody hK : Set E) *
      volume.real (K : Set E) ^ (finrank ℝ E - 1) := by
  rw [K.polarProjectionBody_smul hK hc, coe_smul, coe_smul,
    volume_real_smul_set, volume_real_smul_set]
  have habs_inv : |(|c|⁻¹ ^ (finrank ℝ E - 1))| ^ finrank ℝ E =
      (|c| ^ (finrank ℝ E * (finrank ℝ E - 1)))⁻¹ := by
    rw [abs_of_pos (pow_pos (inv_pos.mpr (abs_pos.mpr hc)) _), inv_pow, inv_pow, ← pow_mul,
      mul_comm]
  rw [habs_inv, mul_pow, ← pow_mul]
  have hpow_ne : |c| ^ (finrank ℝ E * (finrank ℝ E - 1)) ≠ 0 :=
    pow_ne_zero _ (abs_ne_zero.mpr hc)
  calc (|c| ^ (finrank ℝ E * (finrank ℝ E - 1)))⁻¹ *
        volume.real (K.polarProjectionBody hK : Set E) *
        (|c| ^ (finrank ℝ E * (finrank ℝ E - 1)) *
          volume.real (K : Set E) ^ (finrank ℝ E - 1))
      = ((|c| ^ (finrank ℝ E * (finrank ℝ E - 1)))⁻¹ *
          |c| ^ (finrank ℝ E * (finrank ℝ E - 1))) *
          (volume.real (K.polarProjectionBody hK : Set E) *
            volume.real (K : Set E) ^ (finrank ℝ E - 1)) := by ring
    _ = volume.real (K.polarProjectionBody hK : Set E) *
          volume.real (K : Set E) ^ (finrank ℝ E - 1) := by
          rw [inv_mul_cancel₀ hpow_ne, one_mul]

/-- **Full `\mathrm{GL}(E)` invariance of Petty's projection product** in positive dimension: for
every linear equivalence `T : E ≃ₗ[ℝ] E`, mapping `K` by `T` preserves
`volume.real (Π*(K)) * volume.real K ^ (finrank ℝ E - 1)`. -/
theorem volume_polarProjectionBody_mul_volume_pow_map_linearEquiv [Nontrivial E]
    (K : ConvexBody E) (hK : (interior (K : Set E)).Nonempty) (T : E ≃ₗ[ℝ] E) :
    volume.real ((K.map T.toLinearMap.toContinuousLinearMap).polarProjectionBody
        (interior_map_linearEquiv_nonempty hK T) : Set E) *
      volume.real (K.map T.toLinearMap.toContinuousLinearMap : Set E) ^ (finrank ℝ E - 1) =
    volume.real (K.polarProjectionBody hK : Set E) *
      volume.real (K : Set E) ^ (finrank ℝ E - 1) := by
  have hd_pos : 0 < finrank ℝ E := Module.finrank_pos
  have hdet_ne : LinearMap.det T.toLinearMap ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  set D : ℝ := |LinearMap.det T.toLinearMap|
  have hD_pos : 0 < D := abs_pos.mpr hdet_ne
  have hvol_map : ∀ S : Set E, volume.real (T.toLinearMap '' S) = D * volume.real S := by
    intro S
    rw [measureReal_def, measureReal_def, Measure.addHaar_image_linearMap,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hD_pos.le]
  rw [K.polarProjectionBody_map_linearEquiv hK T, coe_smul, coe_map, coe_map,
    LinearMap.coe_toContinuousLinearMap', volume_real_smul_set,
    hvol_map, hvol_map, abs_of_pos (inv_pos.mpr hD_pos), inv_pow, mul_pow]
  have hpow_split : D ^ finrank ℝ E = D * D ^ (finrank ℝ E - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd_pos, pow_succ']
  have hD_pow_ne : D ^ (finrank ℝ E - 1) ≠ 0 := pow_ne_zero _ hD_pos.ne'
  rw [hpow_split]
  field_simp [hD_pos.ne', hD_pow_ne]

/-- **Petty's projection inequality**: for every convex body `K : ConvexBody E` with nonempty
interior in a finite-dimensional real inner product space `E`, the scale- and affine-invariant
product `volume.real (Π*(K)) * volume.real K ^ (finrank ℝ E - 1)` is bounded above by its value on
the Euclidean unit closed ball `closedBall 0 1`. -/
theorem volume_polarProjectionBody_mul_volume_pow_le (K : ConvexBody E)
    (hK : (interior (K : Set E)).Nonempty) :
    volume.real (K.polarProjectionBody hK : Set E) *
      volume.real (K : Set E) ^ (finrank ℝ E - 1) ≤
    volume.real ((closedBall (0 : E) 1 zero_le_one).polarProjectionBody
        (interior_closedBall_nonempty 0 zero_lt_one) : Set E) *
      volume.real (closedBall (0 : E) 1 zero_le_one : Set E) ^ (finrank ℝ E - 1) := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hdim : finrank ℝ E = 0 := Module.finrank_zero_of_subsingleton
    have hK_univ : (K.polarProjectionBody hK : Set E) = univ :=
      eq_univ_of_forall fun x ↦ by
        rw [Subsingleton.elim x 0, SetLike.mem_coe, mem_polarProjectionBody, projArea_zero_right]
        exact zero_le_one
    have hB_univ : ((closedBall (0 : E) 1 zero_le_one).polarProjectionBody
        (interior_closedBall_nonempty 0 zero_lt_one) : Set E) = univ :=
      eq_univ_of_forall fun x ↦ by
        rw [Subsingleton.elim x 0, SetLike.mem_coe, mem_polarProjectionBody, projArea_zero_right]
        exact zero_le_one
    rw [hdim, Nat.zero_sub, pow_zero, pow_zero, mul_one, mul_one, hK_univ, hB_univ]
  have hd_pos : 0 < finrank ℝ E := Module.finrank_pos
  let B : ConvexBody E := closedBall (0 : E) 1 zero_le_one
  have hB_int : (interior (B : Set E)).Nonempty := interior_closedBall_nonempty 0 zero_lt_one
  have hvolK_pos : 0 < volume.real (K : Set E) :=
    ENNReal.toReal_pos (K.convex.addHaar_pos_iff_interior_nonempty.mpr hK).ne'
      K.isCompact.measure_lt_top.ne
  have hvolB_pos : 0 < volume.real (B : Set E) :=
    ENNReal.toReal_pos (B.convex.addHaar_pos_iff_interior_nonempty.mpr hB_int).ne'
      B.isCompact.measure_lt_top.ne
  set r : ℝ := K.volumeRadius
  have hr_pos : 0 < r := by
    change 0 < K.volumeRadius
    rw [volumeRadius_def]
    have hvolB_eq : volume.real (Metric.closedBall (0 : E) 1) = volume.real (B : Set E) := by
      dsimp [B]; rw [coe_closedBall]
    rw [hvolB_eq]
    exact Real.rpow_pos_of_pos (div_pos hvolK_pos hvolB_pos) _
  let K₁ : ConvexBody E := r⁻¹ • K
  have hK₁_int : (interior (K₁ : Set E)).Nonempty := by
    obtain ⟨x, hx⟩ := hK
    refine ⟨r⁻¹ • x, ?_⟩
    rw [coe_smul, interior_smul₀ (inv_ne_zero hr_pos.ne')]
    exact smul_mem_smul_set hx
  have hK₁_vr : K₁.volumeRadius = 1 := by
    dsimp [K₁]
    rw [volumeRadius_smul_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_pos.ne']
  have hK₁_vol : volume.real (K₁ : Set E) = volume.real (Metric.closedBall (0 : E) 1) := by
    have hvr := hK₁_vr
    rw [volumeRadius_def] at hvr
    have hpow := congrArg (fun x : ℝ ↦ x ^ finrank ℝ E) hvr
    have hvol1_ne : volume.real (Metric.closedBall (0 : E) 1) ≠ 0 := by
      have hvolB_eq : volume.real (Metric.closedBall (0 : E) 1) = volume.real (B : Set E) := by
        dsimp [B]; rw [coe_closedBall]
      rw [hvolB_eq]; exact hvolB_pos.ne'
    rw [Real.rpow_inv_natCast_pow (div_nonneg measureReal_nonneg measureReal_nonneg) hd_pos.ne',
      one_pow, div_eq_one_iff_eq hvol1_ne] at hpow
    exact hpow
  have hprod_eq : volume.real (K₁.polarProjectionBody hK₁_int : Set E) *
      volume.real (K₁ : Set E) ^ (finrank ℝ E - 1) =
    volume.real (K.polarProjectionBody hK : Set E) *
      volume.real (K : Set E) ^ (finrank ℝ E - 1) :=
    K.volume_polarProjectionBody_mul_volume_pow_smul hK (inv_ne_zero hr_pos.ne')
  rw [← hprod_eq]
  have hvol_B_eq : volume.real (K₁ : Set E) = volume.real (B : Set E) := by
    rw [hK₁_vol]; dsimp [B]; rw [coe_closedBall]
  rw [hvol_B_eq]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hvolB_pos.le _)
  have hbound_eps : ∀ ε ∈ Ioo (0 : ℝ) 1,
      volume.real (K₁.polarProjectionBody hK₁_int : Set E) ≤
        ((1 - ε)⁻¹) ^ (finrank ℝ E * (finrank ℝ E - 1)) *
          volume.real (B.polarProjectionBody hB_int : Set E) := by
    rintro ε ⟨hε0, hε1⟩
    have hsub_pos : 0 < 1 - ε := sub_pos.mpr hε1
    obtain ⟨m, u, _, hlow, _⟩ :=
      exists_iteratedSteinerSymmetral_sandwich_of_dense dense_univ hK₁_vol hε0 hε1
    have hstep1 := K₁.volume_polarProjectionBody_le_iteratedSteinerSymmetral hK₁_int u m
    have hsmul_B : closedBall (0 : E) _ (sub_nonneg.mpr hε1.le) = (1 - ε) • B := by
      apply ConvexBody.ext
      ext x
      rw [coe_closedBall, coe_smul]
      dsimp [B]
      rw [coe_closedBall, mem_smul_set_iff_inv_smul_mem₀ hsub_pos.ne', mem_closedBall_zero_iff,
        mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsub_pos.le),
        inv_mul_le_iff₀ hsub_pos, mul_one]
    have hlow' : (1 - ε) • B ≤ K₁.iteratedSteinerSymmetral u m := hsmul_B ▸ hlow
    have hinner_int : (interior (((1 - ε) • B : ConvexBody E) : Set E)).Nonempty := by
      rw [← hsmul_B]; exact interior_closedBall_nonempty 0 hsub_pos
    have hanti := polarProjectionBody_anti hinner_int
      (K₁.interior_iteratedSteinerSymmetral_nonempty hK₁_int u m) hlow'
    have hstep2 : volume.real
        ((K₁.iteratedSteinerSymmetral u m).polarProjectionBody
          (K₁.interior_iteratedSteinerSymmetral_nonempty hK₁_int u m) : Set E) ≤
        volume.real (((1 - ε) • B).polarProjectionBody hinner_int : Set E) :=
      measureReal_mono hanti
        (((1 - ε) • B).polarProjectionBody hinner_int).isCompact.measure_lt_top.ne
    have hsmul_polar : ((1 - ε) • B).polarProjectionBody hinner_int =
        (|1 - ε|⁻¹ ^ (finrank ℝ E - 1)) • B.polarProjectionBody hB_int := by
      convert B.polarProjectionBody_smul hB_int hsub_pos.ne'
    rw [hsmul_polar, abs_of_pos hsub_pos, coe_smul, volume_real_smul_set,
      abs_of_pos (pow_pos (inv_pos.mpr hsub_pos) _), ← pow_mul, mul_comm (finrank ℝ E - 1)]
      at hstep2
    exact hstep1.trans hstep2
  have htend : Tendsto (fun ε : ℝ ↦
      ((1 - ε)⁻¹) ^ (finrank ℝ E * (finrank ℝ E - 1)) *
        volume.real (B.polarProjectionBody hB_int : Set E))
      (𝓝[>] 0) (𝓝 (volume.real (B.polarProjectionBody hB_int : Set E))) := by
    have hcont : ContinuousAt (fun ε : ℝ ↦
        ((1 - ε)⁻¹) ^ (finrank ℝ E * (finrank ℝ E - 1)) *
          volume.real (B.polarProjectionBody hB_int : Set E)) 0 := by
      refine ContinuousAt.mul (ContinuousAt.pow ?_ _) continuousAt_const
      exact ContinuousAt.inv₀ (continuousAt_const.sub continuousAt_id) (by norm_num)
    have hval : ((1 - (0 : ℝ))⁻¹) ^ (finrank ℝ E * (finrank ℝ E - 1)) *
        volume.real (B.polarProjectionBody hB_int : Set E) =
        volume.real (B.polarProjectionBody hB_int : Set E) := by simp
    simpa [hval] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend (by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    exact hbound_eps ε hε)

/-- Explicit description of the polar projection body of a closed ball of positive radius `r > 0`:
it is the centered closed ball of radius `(r ^ (d - 1) * ω_{d - 1})⁻¹`. -/
theorem polarProjectionBody_closedBall (x : E) {r : ℝ} (hr : 0 < r) :
    (closedBall x _ hr.le).polarProjectionBody (interior_closedBall_nonempty x hr) =
      closedBall (0 : E) _ (inv_nonneg.mpr (mul_nonneg (pow_nonneg hr.le _)
        (div_nonneg (Real.rpow_nonneg Real.pi_pos.le _)
          (Real.Gamma_pos_of_pos (by positivity)).le)) :
        0 ≤ (r ^ (finrank ℝ E - 1) *
          (Real.pi ^ (((finrank ℝ E - 1 : ℕ) : ℝ) / 2) /
            Real.Gamma (((finrank ℝ E - 1 : ℕ) : ℝ) / 2 + 1)))⁻¹) := by
  set c : ℝ := r ^ (finrank ℝ E - 1) *
    (Real.pi ^ (((finrank ℝ E - 1 : ℕ) : ℝ) / 2) /
      Real.Gamma (((finrank ℝ E - 1 : ℕ) : ℝ) / 2 + 1))
  have hc_pos : 0 < c := mul_pos (pow_pos hr _)
    (div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by positivity)))
  apply ConvexBody.ext
  ext u
  rw [coe_polarProjectionBody, Set.mem_ofPred_eq, projArea_closedBall x hr.le u, coe_closedBall,
    mem_closedBall_zero_iff]
  change ‖u‖ * c ≤ 1 ↔ ‖u‖ ≤ c⁻¹
  rw [← le_div_iff₀ hc_pos, one_div]

/-- Explicit Gamma-function evaluation of Petty's projection product on the unit closed ball in a
finite-dimensional real inner product space `E`:
`vol(Π*(B_E)) * vol(B_E)^(d - 1) = (ω_d / ω_{d - 1}) ^ d` with `d = finrank ℝ E`. -/
theorem volume_polarProjectionBody_mul_volume_pow_unitBall :
    volume.real ((closedBall (0 : E) 1 zero_le_one).polarProjectionBody
        (interior_closedBall_nonempty 0 zero_lt_one) : Set E) *
      volume.real (closedBall (0 : E) 1 zero_le_one : Set E) ^ (finrank ℝ E - 1) =
    ((Real.pi ^ ((finrank ℝ E : ℝ) / 2) / Real.Gamma ((finrank ℝ E : ℝ) / 2 + 1)) /
      (Real.pi ^ (((finrank ℝ E - 1 : ℕ) : ℝ) / 2) /
        Real.Gamma (((finrank ℝ E - 1 : ℕ) : ℝ) / 2 + 1))) ^ finrank ℝ E := by
  rcases eq_or_ne (finrank ℝ E) 0 with hd0 | hd_ne
  · have : Subsingleton E := Module.finrank_zero_iff.mp hd0
    have hK_univ : ((closedBall (0 : E) 1 zero_le_one).polarProjectionBody
        (interior_closedBall_nonempty 0 zero_lt_one) : Set E) = univ :=
      eq_univ_of_forall fun x ↦ by
        rw [Subsingleton.elim x 0, SetLike.mem_coe, mem_polarProjectionBody, projArea_zero_right]
        exact zero_le_one
    rw [hd0, Nat.zero_sub, pow_zero, pow_zero, mul_one, hK_univ, measureReal_def,
      TauCeti.volume_eq_one_of_subsingleton univ_nonempty, ENNReal.toReal_one]
  have hd_pos : 0 < finrank ℝ E := Nat.pos_of_ne_zero hd_ne
  set ω_d : ℝ := Real.pi ^ ((finrank ℝ E : ℝ) / 2) / Real.Gamma ((finrank ℝ E : ℝ) / 2 + 1)
  set ω_dm1 : ℝ := Real.pi ^ (((finrank ℝ E - 1 : ℕ) : ℝ) / 2) /
    Real.Gamma (((finrank ℝ E - 1 : ℕ) : ℝ) / 2 + 1)
  have hω_dm1_pos : 0 < ω_dm1 := div_pos (Real.rpow_pos_of_pos Real.pi_pos _)
    (Real.Gamma_pos_of_pos (by positivity))
  have hvol_cb : ∀ {R : ℝ} (hR : 0 ≤ R),
      volume.real (closedBall (0 : E) _ hR : Set E) = R ^ finrank ℝ E * ω_d := by
    intro R hR
    rw [coe_closedBall, Measure.addHaar_real_closedBall volume (0 : E) hR,
      TauCeti.volume_real_unitBall]
  rw [polarProjectionBody_closedBall 0 zero_lt_one, hvol_cb, hvol_cb zero_le_one]
  change (1 ^ (finrank ℝ E - 1) * ω_dm1)⁻¹ ^ finrank ℝ E * ω_d *
      (1 ^ finrank ℝ E * ω_d) ^ (finrank ℝ E - 1) =
    (ω_d / ω_dm1) ^ finrank ℝ E
  have hpow_split : ω_d * ω_d ^ (finrank ℝ E - 1) = ω_d ^ finrank ℝ E := by
    conv_rhs => rw [← Nat.sub_add_cancel hd_pos, pow_succ']
  calc (1 ^ (finrank ℝ E - 1) * ω_dm1)⁻¹ ^ finrank ℝ E * ω_d *
        (1 ^ finrank ℝ E * ω_d) ^ (finrank ℝ E - 1)
      = ω_dm1⁻¹ ^ finrank ℝ E * (ω_d * ω_d ^ (finrank ℝ E - 1)) := by
          rw [one_pow, one_pow, one_mul, one_mul, mul_assoc]
    _ = (ω_d * ω_dm1⁻¹) ^ finrank ℝ E := by
          rw [hpow_split, mul_comm, ← mul_pow]
    _ = (ω_d / ω_dm1) ^ finrank ℝ E := by
          rw [div_eq_mul_inv]

/-- **Explicit Gamma-function form of Petty's projection inequality**: for every convex body
`K : ConvexBody E` with nonempty interior in dimension `d = finrank ℝ E`,
`vol(Π*(K)) * vol(K)^(d - 1) ≤ (ω_d / ω_{d - 1}) ^ d`. -/
theorem volume_polarProjectionBody_mul_volume_pow_le_div_pow (K : ConvexBody E)
    (hK : (interior (K : Set E)).Nonempty) :
    volume.real (K.polarProjectionBody hK : Set E) *
      volume.real (K : Set E) ^ (finrank ℝ E - 1) ≤
    ((Real.pi ^ ((finrank ℝ E : ℝ) / 2) / Real.Gamma ((finrank ℝ E : ℝ) / 2 + 1)) /
      (Real.pi ^ (((finrank ℝ E - 1 : ℕ) : ℝ) / 2) /
        Real.Gamma (((finrank ℝ E - 1 : ℕ) : ℝ) / 2 + 1))) ^ finrank ℝ E :=
  (K.volume_polarProjectionBody_mul_volume_pow_le hK).trans_eq
    volume_polarProjectionBody_mul_volume_pow_unitBall

end PettyProjectionInequality

/-! ### Explicit three-dimensional evaluation and Petty bound -/

section DimensionThree

/-- In `EuclideanSpace ℝ (Fin 3)`, the projection area of the closed unit ball along any vector `u`
equals `π * ‖u‖`. -/
theorem projArea_unitBall_euclideanFinThree (u : EuclideanSpace ℝ (Fin 3)) :
    (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 zero_le_one).projArea u = Real.pi * ‖u‖ := by
  rw [projArea_closedBall 0 zero_le_one u, finrank_euclideanSpace_fin]
  norm_num [Real.Gamma_two]
  ring

/-- In `EuclideanSpace ℝ (Fin 3)`, the polar projection body of the closed unit ball is the
centered closed ball of radius `π⁻¹`. -/
theorem polarProjectionBody_unitBall_euclideanFinThree :
    (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 zero_le_one).polarProjectionBody
        (interior_closedBall_nonempty 0 zero_lt_one) =
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) _ (inv_nonneg.mpr Real.pi_pos.le) := by
  apply ConvexBody.ext
  ext x
  rw [coe_polarProjectionBody, Set.mem_ofPred_eq, projArea_unitBall_euclideanFinThree,
    coe_closedBall, mem_closedBall_zero_iff, mul_comm, ← le_div_iff₀ Real.pi_pos, one_div]

/-- **Explicit three-dimensional Petty constant**: on the unit closed ball `B` in
`EuclideanSpace ℝ (Fin 3)`, `volume.real (Π*(B)) * volume.real B ^ 2 = (4 / 3) ^ 3`. -/
theorem volume_polarProjectionBody_mul_volume_sq_unitBall_finThree :
    volume.real ((closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 zero_le_one).polarProjectionBody
        (interior_closedBall_nonempty 0 zero_lt_one) : Set (EuclideanSpace ℝ (Fin 3))) *
      volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 zero_le_one :
        Set (EuclideanSpace ℝ (Fin 3))) ^ 2 =
    (4 / 3 : ℝ) ^ 3 := by
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [polarProjectionBody_unitBall_euclideanFinThree, coe_closedBall, coe_closedBall,
    measureReal_def, measureReal_def, EuclideanSpace.volume_closedBall_fin_three,
    EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_pos.le),
    ENNReal.toReal_ofReal zero_le_one, ENNReal.toReal_ofReal (by positivity)]
  field_simp [hpi_ne]

/-- **Petty's projection inequality in `ℝ³`**: for every convex body
`K : ConvexBody (EuclideanSpace ℝ (Fin 3))` with nonempty interior,
`volume.real (Π*(K)) * volume.real K ^ 2 ≤ (4 / 3) ^ 3`. -/
theorem volume_polarProjectionBody_mul_volume_sq_le_finThree
    (K : ConvexBody (EuclideanSpace ℝ (Fin 3)))
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty) :
    volume.real (K.polarProjectionBody hK : Set (EuclideanSpace ℝ (Fin 3))) *
      volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) ^ 2 ≤
    (4 / 3 : ℝ) ^ 3 := by
  have hpetty := K.volume_polarProjectionBody_mul_volume_pow_le hK
  rw [finrank_euclideanSpace_fin] at hpetty
  exact hpetty.trans_eq volume_polarProjectionBody_mul_volume_sq_unitBall_finThree

end DimensionThree

/-! ### Two-dimensional positive and strict-inequality witnesses -/

section PlanarWitnesses

/-- Positive witness in `EuclideanSpace ℝ (Fin 2)`: on the closed unit disk `B`,
`volume.real (Π*(B)) * volume.real B = π ^ 2 / 4`. -/
theorem volume_polarProjectionBody_mul_volume_unitBall_finTwo :
    volume.real ((closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one).polarProjectionBody
        (interior_closedBall_nonempty 0 zero_lt_one) : Set (EuclideanSpace ℝ (Fin 2))) *
      volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one :
        Set (EuclideanSpace ℝ (Fin 2))) =
    Real.pi ^ 2 / 4 := by
  have hpolar : (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one).polarProjectionBody
      (interior_closedBall_nonempty 0 zero_lt_one) =
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) _ (by norm_num : (0 : ℝ) ≤ 1 / 2) :=
    polarProjectionBody_unitBall_euclideanFinTwo
  rw [hpolar, coe_closedBall, coe_closedBall, measureReal_def, measureReal_def,
    EuclideanSpace.volume_closedBall_fin_two, EuclideanSpace.volume_closedBall_fin_two,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal zero_le_one,
    ENNReal.toReal_ofReal Real.pi_pos.le]
  ring

/-- **Petty's projection inequality in `ℝ²`**: for every convex body
`K : ConvexBody (EuclideanSpace ℝ (Fin 2))` with nonempty interior,
`volume.real (Π*(K)) * volume.real K ≤ π ^ 2 / 4`. -/
theorem volume_polarProjectionBody_mul_volume_le_finTwo
    (K : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty) :
    volume.real (K.polarProjectionBody hK : Set (EuclideanSpace ℝ (Fin 2))) *
      volume.real (K : Set (EuclideanSpace ℝ (Fin 2))) ≤
    Real.pi ^ 2 / 4 := by
  have hpetty := K.volume_polarProjectionBody_mul_volume_pow_le hK
  rw [finrank_euclideanSpace_fin, show 2 - 1 = 1 from rfl, pow_one, pow_one] at hpetty
  exact hpetty.trans_eq volume_polarProjectionBody_mul_volume_unitBall_finTwo

/-- The centered square `unitSquareEuclideanFinTwo = [-1, 1]^2` has nonempty interior. -/
theorem interior_unitSquareEuclideanFinTwo_nonempty :
    (interior (unitSquareEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty := by
  refine ⟨0, interior_maximal ?_ (Metric.isOpen_ball (x := 0) (ε := 1))
    (Metric.mem_ball_self zero_lt_one)⟩
  intro x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  have h0 : |x 0| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x 0)
  have h1 : |x 1| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x 1)
  exact mem_unitSquareEuclideanFinTwo.mpr
    ⟨abs_le.mp (h0.trans hx.le), abs_le.mp (h1.trans hx.le)⟩

/-- Exact volume of `unitSquareEuclideanFinTwo = [-1, 1]^2` in `EuclideanSpace ℝ (Fin 2)`:
`volume.real ([-1, 1]^2) = 4`. -/
theorem volume_unitSquareEuclideanFinTwo :
    volume.real (unitSquareEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) = 4 := by
  have hmp : MeasurePreserving (@WithLp.toLp 2 (Fin 2 → ℝ)) := PiLp.volume_preserving_toLp (Fin 2)
  have hpre : (@WithLp.toLp 2 (Fin 2 → ℝ)) ⁻¹'
      (unitSquareEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) =
      Icc (fun _ : Fin 2 ↦ (-1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)) := by
    ext f
    simp only [mem_preimage, SetLike.mem_coe, mem_unitSquareEuclideanFinTwo, mem_Icc, Pi.le_def]
    exact ⟨fun ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩ ↦
        ⟨fun i ↦ by fin_cases i <;> assumption, fun i ↦ by fin_cases i <;> assumption⟩,
      fun ⟨ha, hb⟩ ↦ ⟨⟨ha 0, hb 0⟩, ⟨ha 1, hb 1⟩⟩⟩
  rw [measureReal_def, ← hmp.measure_preimage
    unitSquareEuclideanFinTwo.isClosed.measurableSet.nullMeasurableSet,
    hpre, Real.volume_Icc_pi_toReal (fun _ ↦ by norm_num)]
  norm_num

/-- Exact projection area of the planar square `unitSquareEuclideanFinTwo = [-1, 1]^2`: for every
`u : EuclideanSpace ℝ (Fin 2)`, `unitSquareEuclideanFinTwo.projArea u = 2 * (|u 0| + |u 1|)`. -/
theorem projArea_unitSquareEuclideanFinTwo (u : EuclideanSpace ℝ (Fin 2)) :
    unitSquareEuclideanFinTwo.projArea u = 2 * (|u 0| + |u 1|) := by
  by_cases hu : u = 0
  · subst hu; simp
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set e : EuclideanSpace ℝ (Fin 2) := ‖u‖⁻¹ • u
  have he : ‖e‖ = 1 := norm_smul_inv_norm hu
  let J : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(e 1), e 0]
  have hJ_orth : J ∈ (ℝ ∙ e)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, PiLp.inner_apply, Fin.sum_univ_two]
    simp [J]; ring
  have hJ_norm : ‖J‖ = 1 := by
    have hsq : ‖J‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have he_sq : ‖e‖ ^ 2 = 1 := by rw [he, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at he_sq
      simp only [J, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, abs_neg,
        sq_abs] at he_sq ⊢
      linarith
    nlinarith [norm_nonneg J]
  let j : (ℝ ∙ e)ᗮ := ⟨J, hJ_orth⟩
  have hj_norm : ‖j‖ = 1 := hJ_norm
  have hdim : finrank ℝ (ℝ ∙ e)ᗮ = 1 := by
    rw [Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one
      (norm_ne_zero_iff.mp (he ▸ one_ne_zero)), finrank_euclideanSpace_fin]
  set R : ℝ := |e 0| + |e 1|
  have hR_nonneg : 0 ≤ R := by positivity
  let P : Set (ℝ ∙ e)ᗮ :=
    Subtype.val ⁻¹' ((ℝ ∙ e)ᗮ.starProjection ''
      (unitSquareEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))))
  have hP_eq : P = Metric.closedBall (0 : (ℝ ∙ e)ᗮ) R := by
    ext y
    rw [mem_closedBall_zero_iff]
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, y = t • j := by
      obtain ⟨t, ht⟩ := exists_smul_eq_of_finrank_eq_one hdim
        (norm_ne_zero_iff.mp (hj_norm ▸ one_ne_zero)) y
      exact ⟨t, ht.symm⟩
    rw [norm_smul, hj_norm, mul_one, Real.norm_eq_abs]
    constructor
    · rintro ⟨x, hx, hxy⟩
      have hin : ⟪J, x⟫_ℝ = t := by
        have hxy' : (ℝ ∙ e)ᗮ.starProjection x = t • J := hxy
        have hsub : x - t • J ∈ ℝ ∙ e := by
          rw [← hxy']
          have hs := (ℝ ∙ e)ᗮ.sub_starProjection_mem_orthogonal x
          rwa [Submodule.orthogonal_orthogonal] at hs
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hsub
        have hx_eq : x = t • J + c • e := by
          calc x = t • J + (x - t • J) := (add_sub_cancel _ _).symm
            _ = t • J + c • e := by rw [← hc]
        rw [hx_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hJ_norm,
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp hJ_orth]
        ring
      rw [← hin, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [J, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
      have hx0 : |x 0| ≤ 1 := abs_le.mpr (mem_unitSquareEuclideanFinTwo.mp hx).1
      have hx1 : |x 1| ≤ 1 := abs_le.mpr (mem_unitSquareEuclideanFinTwo.mp hx).2
      calc |x 0 * -e 1 + x 1 * e 0|
          ≤ |x 0 * -e 1| + |x 1 * e 0| := abs_add_le _ _
        _ = |x 0| * |e 1| + |x 1| * |e 0| := by simp [abs_mul]
        _ ≤ 1 * |e 1| + 1 * |e 0| :=
            add_le_add (mul_le_mul_of_nonneg_right hx0 (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hx1 (abs_nonneg _))
        _ = R := by dsimp [R]; ring
    · intro ht
      let s₀ : ℝ := if 0 ≤ -e 1 then 1 else -1
      let s₁ : ℝ := if 0 ≤ e 0 then 1 else -1
      let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![s₀, s₁]
      have hs₀_abs : |s₀| = 1 := by dsimp [s₀]; split_ifs <;> norm_num
      have hs₁_abs : |s₁| = 1 := by dsimp [s₁]; split_ifs <;> norm_num
      have hv_mem : v ∈ unitSquareEuclideanFinTwo := by
        refine mem_unitSquareEuclideanFinTwo.mpr ⟨abs_le.mp ?_, abs_le.mp ?_⟩
        · simp [v, hs₀_abs]
        · simp [v, hs₁_abs]
      have hJv : ⟪J, v⟫_ℝ = R := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp only [J, v, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
          conj_trivial]
        have h0 : s₀ * -e 1 = |e 1| := by
          dsimp [s₀]; split_ifs with h
          · rw [one_mul, ← abs_neg, abs_of_nonneg h]
          · push Not at h
            have he1_pos : 0 < e 1 := by linarith
            rw [neg_one_mul, neg_neg, abs_of_pos he1_pos]
        have h1 : s₁ * e 0 = |e 0| := by
          dsimp [s₁]; split_ifs with h
          · rw [one_mul, abs_of_nonneg h]
          · push Not at h
            rw [neg_one_mul, abs_of_neg h]
        rw [h0, h1]; dsimp [R]; ring
      have hR_pos : 0 < R := by
        by_contra hle
        have h0 : e 0 = 0 :=
          abs_eq_zero.mp (by dsimp [R] at hle; linarith [abs_nonneg (e 0), abs_nonneg (e 1)])
        have h1 : e 1 = 0 :=
          abs_eq_zero.mp (by dsimp [R] at hle; linarith [abs_nonneg (e 0), abs_nonneg (e 1)])
        have he0 : e = 0 := by ext i; fin_cases i <;> assumption
        exact norm_ne_zero_iff.mp (he ▸ one_ne_zero) he0
      let α : ℝ := (t / R + 1) / 2
      have hα0 : 0 ≤ α := by
        dsimp [α]; have := (abs_le.mp ht).1
        have hdiv : -1 ≤ t / R := (le_div_iff₀ hR_pos).mpr (by linarith)
        linarith
      have hα1 : 0 ≤ 1 - α := by
        dsimp [α]; have := (abs_le.mp ht).2
        have hdiv : t / R ≤ 1 := (div_le_one hR_pos).mpr this
        linarith
      let x : EuclideanSpace ℝ (Fin 2) := α • v + (1 - α) • (-v)
      have hx_mem : x ∈ unitSquareEuclideanFinTwo :=
        unitSquareEuclideanFinTwo.convex hv_mem
          (isOriginSymmetric_unitSquareEuclideanFinTwo.neg_mem hv_mem) hα0 hα1 (by ring)
      have hJx : ⟪J, x⟫_ℝ = t := by
        have hx_smul : x = (t / R) • v := by
          dsimp [x, α]
          calc ((t / R + 1) / 2) • v + (1 - (t / R + 1) / 2) • (-v)
              = ((t / R + 1) / 2 - (1 - (t / R + 1) / 2)) • v := by module
            _ = (t / R) • v := by ring_nf
        rw [hx_smul, real_inner_smul_right, hJv, div_mul_cancel₀ t hR_pos.ne']
      refine ⟨x, hx_mem, ?_⟩
      have hproj_in_orth : (ℝ ∙ e)ᗮ.starProjection x ∈ (ℝ ∙ e)ᗮ :=
        Submodule.starProjection_apply_mem _ x
      obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hdim
        (norm_ne_zero_iff.mp (hj_norm ▸ one_ne_zero))
        ⟨(ℝ ∙ e)ᗮ.starProjection x, hproj_in_orth⟩
      have hc_val : (ℝ ∙ e)ᗮ.starProjection x = c • J :=
        (congrArg Subtype.val hc).symm
      have hc_eq_t : c = t := by
        have hsub_mem : x - (ℝ ∙ e)ᗮ.starProjection x ∈ ℝ ∙ e := by
          have hs := (ℝ ∙ e)ᗮ.sub_starProjection_mem_orthogonal x
          rwa [Submodule.orthogonal_orthogonal] at hs
        obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hsub_mem
        have hx_decomp : x = c • J + k • e := by
          rw [hc_val] at hk
          calc x = c • J + (x - c • J) := (add_sub_cancel _ _).symm
            _ = c • J + k • e := by rw [← hk]
        have hin := hJx
        rw [hx_decomp, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hJ_norm,
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp hJ_orth] at hin
        linarith
      rw [hc_val, hc_eq_t]
      rfl
  have hpe : unitSquareEuclideanFinTwo.projArea e = 2 * R := by
    rw [projArea_def, he, one_mul]
    change volume.real P = 2 * R
    rw [hP_eq, TauCeti.volume_real_closedBall_of_finrank_eq_one hdim 0 hR_nonneg]
  have hu_eq : u = ‖u‖ • e := (smul_inv_smul₀ hnorm_pos.ne' u).symm
  conv_lhs => rw [hu_eq, projArea_smul, abs_of_pos hnorm_pos, hpe]
  dsimp [R, e]
  rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hnorm_pos)]
  field_simp [hnorm_pos.ne']

/-- Exact volume of the polar projection body of `unitSquareEuclideanFinTwo = [-1, 1]^2`
(the planar cross-polytope `{x | |x 0| + |x 1| ≤ 1 / 2}`): `volume.real (Π*([-1, 1]^2)) = 1 / 2`. -/
theorem volume_polarProjectionBody_unitSquareEuclideanFinTwo :
    volume.real (unitSquareEuclideanFinTwo.polarProjectionBody
      interior_unitSquareEuclideanFinTwo_nonempty : Set (EuclideanSpace ℝ (Fin 2))) = 1 / 2 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := ![![1 / 4, -1 / 4], ![1 / 4, 1 / 4]]
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := Matrix.toLin b b M
  have hf_apply : ∀ y : EuclideanSpace ℝ (Fin 2),
      (f y) 0 = (y 0 - y 1) / 4 ∧ (f y) 1 = (y 0 + y 1) / 4 := by
    intro y
    have hy_repr : ∀ i : Fin 2, b.repr y i = y i := fun i ↦ by
      simp [b, EuclideanSpace.basisFun_repr]
    have hfy : ∀ i : Fin 2, (f y) i = M.mulVec (b.repr y) i := fun i ↦ by
      have hlin := Matrix.toLin_apply b b M y
      change (Matrix.toLin b b M y) i = _
      rw [hlin, Fin.sum_univ_two]
      fin_cases i <;>
        simp [b, EuclideanSpace.basisFun_apply]
    constructor
    · rw [hfy 0]
      change ∑ j : Fin 2, M 0 j * b.repr y j = (y 0 - y 1) / 4
      rw [Fin.sum_univ_two, hy_repr 0, hy_repr 1]
      simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · rw [hfy 1]
      change ∑ j : Fin 2, M 1 j * b.repr y j = (y 0 + y 1) / 4
      rw [Fin.sum_univ_two, hy_repr 0, hy_repr 1]
      simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  have himg : f '' (unitSquareEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) =
      (unitSquareEuclideanFinTwo.polarProjectionBody
        interior_unitSquareEuclideanFinTwo_nonempty : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext x
    rw [SetLike.mem_coe, mem_polarProjectionBody, projArea_unitSquareEuclideanFinTwo]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨hy0, hy1⟩ := mem_unitSquareEuclideanFinTwo.mp hy
      obtain ⟨hf0, hf1⟩ := hf_apply y
      rw [hf0, hf1, abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have h1 : |y 0 - y 1| + |y 0 + y 1| ≤ 2 := by
        obtain ⟨hy0a, hy0b⟩ := hy0
        obtain ⟨hy1a, hy1b⟩ := hy1
        rcases le_total 0 (y 0 - y 1) with hsub | hsub <;>
          rcases le_total 0 (y 0 + y 1) with hadd | hadd
        · rw [abs_of_nonneg hsub, abs_of_nonneg hadd]; linarith
        · rw [abs_of_nonneg hsub, abs_of_nonpos hadd]; linarith
        · rw [abs_of_nonpos hsub, abs_of_nonneg hadd]; linarith
        · rw [abs_of_nonpos hsub, abs_of_nonpos hadd]; linarith
      linarith
    · intro hx
      let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 * (x 0 + x 1), 2 * (x 1 - x 0)]
      have hy0_eq : y 0 = 2 * (x 0 + x 1) := rfl
      have hy1_eq : y 1 = 2 * (x 1 - x 0) := rfl
      refine ⟨y, ?_, ?_⟩
      · refine mem_unitSquareEuclideanFinTwo.mpr ⟨abs_le.mp ?_, abs_le.mp ?_⟩
        · rw [hy0_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith [abs_add_le (x 0) (x 1)]
        · rw [hy1_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith [abs_sub (x 1) (x 0)]
      · ext i
        obtain ⟨hf0, hf1⟩ := hf_apply y
        fin_cases i
        · change (f y) 0 = x 0
          rw [hf0, hy0_eq, hy1_eq]; ring
        · change (f y) 1 = x 1
          rw [hf1, hy0_eq, hy1_eq]; ring
  have hdet : LinearMap.det f = 1 / 8 := by
    rw [← LinearMap.det_toMatrix b, LinearMap.toMatrix_toLin b b M, Matrix.det_fin_two]
    simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  rw [← himg, measureReal_def, Measure.addHaar_image_linearMap, hdet,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ← measureReal_def,
    volume_unitSquareEuclideanFinTwo, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
  norm_num

/-- Petty's projection product on the planar square `unitSquareEuclideanFinTwo = [-1, 1]^2`
equals `2`. -/
theorem volume_polarProjectionBody_mul_volume_unitSquareEuclideanFinTwo :
    volume.real (unitSquareEuclideanFinTwo.polarProjectionBody
        interior_unitSquareEuclideanFinTwo_nonempty : Set (EuclideanSpace ℝ (Fin 2))) *
      volume.real (unitSquareEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) = 2 := by
  rw [volume_polarProjectionBody_unitSquareEuclideanFinTwo, volume_unitSquareEuclideanFinTwo]
  norm_num

/-- **Strict-inequality witness for Petty's projection inequality in `ℝ²`**: the centered square
`unitSquareEuclideanFinTwo = [-1, 1]^2` achieves Petty projection product `2`, strictly below the
Euclidean unit-disk maximum `π ^ 2 / 4 > 9 / 4 > 2`. -/
theorem volume_polarProjectionBody_mul_volume_unitSquare_lt_unitBall_finTwo :
    volume.real (unitSquareEuclideanFinTwo.polarProjectionBody
        interior_unitSquareEuclideanFinTwo_nonempty : Set (EuclideanSpace ℝ (Fin 2))) *
      volume.real (unitSquareEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) <
    volume.real ((closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one).polarProjectionBody
        (interior_closedBall_nonempty 0 zero_lt_one) : Set (EuclideanSpace ℝ (Fin 2))) *
      volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [volume_polarProjectionBody_mul_volume_unitSquareEuclideanFinTwo,
    volume_polarProjectionBody_mul_volume_unitBall_finTwo]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  nlinarith

end PlanarWitnesses

end ConvexBody

end

end
