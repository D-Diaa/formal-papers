/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Planar Polar Coordinates, `L²(ℝ²)` Unitary Equivalence, and Product Bases

Develops the polar-coordinate measure and Hilbert-space infrastructure on
`EuclideanSpace ℝ (Fin 2)`:

1. **Polar measures and parametrization**: the radial measure `r dr` on `(0, ∞)`
   (`radialMeasure`), the angular measure `dθ` on `(0, 2π)` (`angleMeasure`), and the map
   `polarPoint2 r θ = (r cos θ, r sin θ)`.
2. **Polar integration and `L²` unitary equivalence**: the change-of-variables formula
   `integral_euclideanTwo_eq_polar` and the isometric isomorphism
   `polarL2Equiv : Lp ℂ 2 volume ≃ₗᵢ[ℂ] Lp ℂ 2 (radialMeasure.prod angleMeasure)`.
3. **Product orthonormal Hilbert basis completeness**: given an orthonormal basis `φ` of
   `Lp ℂ 2 angleMeasure` (indexed by a countable type `ι₂`) and radial orthonormal bases `f m`
   of `Lp ℂ 2 radialMeasure`, the tensor-product functions `(r, θ) ↦ f m n r * φ m θ` form a
   complete orthonormal Hilbert basis `polarProdHilbertBasis` (and `euclideanTwoPolarHilbertBasis`
   on `L²(ℝ²)`).

## Main declarations

* `PaperLib.MeasureTheory.Integral.radialMeasure`,
  `PaperLib.MeasureTheory.Integral.angleMeasure`,
  `PaperLib.MeasureTheory.Integral.polarPoint2`,
  `PaperLib.MeasureTheory.Integral.integral_euclideanTwo_eq_polar`,
  `PaperLib.MeasureTheory.Integral.polarL2Equiv`,
  `PaperLib.MeasureTheory.Integral.coeFn_polarL2Equiv`,
  `PaperLib.MeasureTheory.Integral.polarProdHilbertBasis`,
  `PaperLib.MeasureTheory.Integral.coeFn_polarProdHilbertBasis`,
  `PaperLib.MeasureTheory.Integral.euclideanTwoPolarHilbertBasis`,
  `PaperLib.MeasureTheory.Integral.ae_polar_euclideanTwoPolarHilbertBasis`.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal NNReal Topology InnerProductSpace

namespace PaperLib.MeasureTheory.Integral

/-- The radial measure `r dr` on `(0, ∞)`. -/
def radialMeasure : Measure ℝ :=
  (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun r ↦ ENNReal.ofReal r)

/-- Definitional expansion of `radialMeasure`. -/
theorem radialMeasure_def :
    radialMeasure = (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun r ↦ ENNReal.ofReal r) :=
  (rfl)

/-- The angular Lebesgue measure `dθ` restricted to `(0, 2π)`. -/
def angleMeasure : Measure ℝ :=
  volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))

/-- Definitional expansion of `angleMeasure`. -/
theorem angleMeasure_def :
    angleMeasure = volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi)) :=
  (rfl)

/-- Polar coordinate parameterization `(r, θ) ↦ (r cos θ, r sin θ)` into
`EuclideanSpace ℝ (Fin 2)`. -/
def polarPoint2 (r θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]

/-- Definitional expansion of `polarPoint2`. -/
theorem polarPoint2_def (r θ : ℝ) :
    polarPoint2 r θ = WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ] :=
  (rfl)

@[simp]
theorem polarPoint2_apply_zero (r θ : ℝ) : polarPoint2 r θ 0 = r * Real.cos θ := by
  rw [polarPoint2_def]; rfl

@[simp]
theorem polarPoint2_apply_one (r θ : ℝ) : polarPoint2 r θ 1 = r * Real.sin θ := by
  rw [polarPoint2_def]; rfl

@[fun_prop]
theorem continuous_polarPoint2 : Continuous (fun p : ℝ × ℝ ↦ polarPoint2 p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i <;> fun_prop

instance : SigmaFinite radialMeasure := by
  rw [radialMeasure_def]
  exact SigmaFinite.withDensity_of_ne_top' (fun _ ↦ ENNReal.ofReal_ne_top)

instance : SigmaFinite angleMeasure := by
  rw [angleMeasure_def]
  infer_instance

/-- Almost every point under `radialMeasure` is strictly positive. -/
theorem ae_pos_radialMeasure : ∀ᵐ r ∂radialMeasure, 0 < r := by
  rw [radialMeasure_def, ae_withDensity_iff (by fun_prop)]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr _
  exact hr

/-- Almost every angle under `angleMeasure` lies in `(0, 2π)`. -/
theorem ae_mem_Ioo_angleMeasure : ∀ᵐ θ ∂angleMeasure, θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) :=
  ae_restrict_mem measurableSet_Ioo

private def pairToEuclid2 : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  (MeasurableEquiv.finTwoArrow.symm).trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma pairToEuclid2_apply (q : ℝ × ℝ) :
    pairToEuclid2 q = WithLp.toLp 2 ![q.1, q.2] := by
  ext i; fin_cases i <;> rfl

private lemma volume_preserving_pairToEuclid2 :
    MeasurePreserving pairToEuclid2 (volume : Measure (ℝ × ℝ))
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm).comp
    (volume_preserving_finTwoArrow ℝ).symm

private lemma pairToEuclid2_polarCoord_symm (p : ℝ × ℝ) :
    pairToEuclid2 (polarCoord.symm p) = polarPoint2 p.1 p.2 := by
  rw [pairToEuclid2_apply, polarCoord_symm_apply, polarPoint2_def]

private def shiftAngle1 (θ : ℝ) : ℝ :=
  if θ < Real.pi then θ else θ - 2 * Real.pi

private def unshiftAngle1 (θ : ℝ) : ℝ :=
  if 0 < θ then θ else θ + 2 * Real.pi

private def shiftAngle (p : ℝ × ℝ) : ℝ × ℝ := (p.1, shiftAngle1 p.2)

private def unshiftAngle (p : ℝ × ℝ) : ℝ × ℝ := (p.1, unshiftAngle1 p.2)

private lemma polarCoord_symm_shiftAngle (p : ℝ × ℝ) :
    polarCoord.symm (shiftAngle p) = polarCoord.symm p := by
  rcases p with ⟨r, θ⟩
  dsimp only [shiftAngle, shiftAngle1]
  split_ifs with h
  · rfl
  · simp [polarCoord_symm_apply, Real.cos_sub_two_pi, Real.sin_sub_two_pi]

private lemma polarPoint2_shiftAngle (p : ℝ × ℝ) :
    polarPoint2 (shiftAngle p).1 (shiftAngle p).2 = polarPoint2 p.1 p.2 := by
  rw [← pairToEuclid2_polarCoord_symm, polarCoord_symm_shiftAngle, pairToEuclid2_polarCoord_symm]

private lemma measurable_shiftAngle1 : Measurable shiftAngle1 :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_id
    (measurable_id.sub measurable_const)

private lemma measurable_unshiftAngle1 : Measurable unshiftAngle1 :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_id
    (measurable_id.add measurable_const)

private lemma ae_snd_ne_pi :
    ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi))),
      p.2 ≠ Real.pi := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.2 ≠ Real.pi} :=
    (measurableSet_eq_fun measurable_snd measurable_const).compl
  rw [Measure.ae_prod_iff_ae_ae hmeas]
  exact Filter.Eventually.of_forall fun _ ↦ ae_restrict_of_ae ((volume : Measure ℝ).ae_ne Real.pi)

private lemma measurePreserving_shiftAngle1 :
    MeasurePreserving shiftAngle1
      (volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi)))
      (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) := by
  refine ⟨measurable_shiftAngle1, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_shiftAngle1 hs,
    Measure.restrict_apply (measurable_shiftAngle1 hs), Measure.restrict_apply hs]
  have hsplit1 : (s ∩ Set.Ioo (-Real.pi) Real.pi) =
      (s ∩ Set.Ioo (0 : ℝ) Real.pi) ∪ (s ∩ Set.Ioo (-Real.pi) 0) ∪ (s ∩ {(0 : ℝ)}) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
    refine ⟨fun ⟨hxs, hlo, hhi⟩ ↦ ?_, ?_⟩
    · rcases lt_trichotomy x 0 with hx | rfl | hx
      · exact Or.inl (Or.inr ⟨hxs, hlo, hx⟩)
      · exact Or.inr ⟨hxs, rfl⟩
      · exact Or.inl (Or.inl ⟨hxs, hx, hhi⟩)
    · rintro ((⟨hxs, hx, hhi⟩ | ⟨hxs, hlo, hx⟩) | ⟨hxs, rfl⟩) <;>
        exact ⟨hxs, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsplit2 : (shiftAngle1 ⁻¹' s ∩ Set.Ioo (0 : ℝ) (2 * Real.pi)) =
      (s ∩ Set.Ioo (0 : ℝ) Real.pi) ∪
        ((fun θ : ℝ ↦ θ - 2 * Real.pi) ⁻¹' (s ∩ Set.Ioo (-Real.pi) 0)) ∪
        (shiftAngle1 ⁻¹' s ∩ {Real.pi}) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_union, Set.mem_Ioo,
      Set.mem_singleton_iff, shiftAngle1]
    refine ⟨fun ⟨hxs, hlo, hhi⟩ ↦ ?_, ?_⟩
    · rcases lt_trichotomy x Real.pi with hx | rfl | hx
      · rw [ite_eq_left hx] at hxs; exact Or.inl (Or.inl ⟨hxs, hlo, hx⟩)
      · exact Or.inr ⟨hxs, rfl⟩
      · rw [ite_eq_right (not_lt.mpr hx.le)] at hxs
        exact Or.inl (Or.inr ⟨hxs, by linarith, by linarith⟩)
    · rintro ((⟨hxs, hlo, hhi⟩ | ⟨hxs, hlo, hhi⟩) | ⟨hxs, rfl⟩)
      · rw [ite_eq_left hhi]; exact ⟨hxs, hlo, by linarith [Real.pi_pos]⟩
      · rw [ite_eq_right (by linarith)]; exact ⟨hxs, by linarith [Real.pi_pos], by linarith⟩
      · exact ⟨hxs, Real.pi_pos, by linarith [Real.pi_pos]⟩
  have h0_zero : volume (s ∩ {(0 : ℝ)}) = 0 :=
    measure_mono_null Set.inter_subset_right (by simp)
  have hpi_zero : volume (shiftAngle1 ⁻¹' s ∩ {Real.pi}) = 0 :=
    measure_mono_null Set.inter_subset_right (by simp)
  have hdisj1 : Disjoint (s ∩ Set.Ioo (0 : ℝ) Real.pi) (s ∩ Set.Ioo (-Real.pi) 0) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ by linarith [hx1.2.1, hx2.2.2]
  have hdisj2 : Disjoint (s ∩ Set.Ioo (0 : ℝ) Real.pi)
      ((fun θ : ℝ ↦ θ - 2 * Real.pi) ⁻¹' (s ∩ Set.Ioo (-Real.pi) 0)) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ by linarith [hx1.2.2, hx2.2.1]
  have htrans : volume ((fun θ : ℝ ↦ θ - 2 * Real.pi) ⁻¹' (s ∩ Set.Ioo (-Real.pi) 0)) =
      volume (s ∩ Set.Ioo (-Real.pi) 0) :=
    (measurePreserving_sub_right (volume : Measure ℝ) (2 * Real.pi)).measure_preimage
      (hs.inter measurableSet_Ioo).nullMeasurableSet
  have hsplit1' : volume (s ∩ Set.Ioo (-Real.pi) Real.pi) =
      volume ((s ∩ Set.Ioo (0 : ℝ) Real.pi) ∪ (s ∩ Set.Ioo (-Real.pi) 0)) := by
    rw [hsplit1, measure_union (Set.disjoint_left.mpr fun _ hx h0 ↦ by
        have h0' := Set.mem_singleton_iff.mp h0.2
        rcases hx with hx | hx <;> linarith [hx.2.1, hx.2.2, h0'])
      (hs.inter (measurableSet_singleton 0)), h0_zero, add_zero]
  have hsplit2' : volume (shiftAngle1 ⁻¹' s ∩ Set.Ioo (0 : ℝ) (2 * Real.pi)) =
      volume ((s ∩ Set.Ioo (0 : ℝ) Real.pi) ∪
        ((fun θ : ℝ ↦ θ - 2 * Real.pi) ⁻¹' (s ∩ Set.Ioo (-Real.pi) 0))) := by
    rw [hsplit2, measure_union (Set.disjoint_left.mpr fun _ hx hpi ↦ by
        have hpi' := Set.mem_singleton_iff.mp hpi.2
        rcases hx with hx | hx <;> linarith [hx.2.1, hx.2.2, hpi'])
      ((hs.preimage measurable_shiftAngle1).inter (measurableSet_singleton Real.pi)),
      hpi_zero, add_zero]
  have hmeas_sub : MeasurableSet
      ((fun θ : ℝ ↦ θ - 2 * Real.pi) ⁻¹' (s ∩ Set.Ioo (-Real.pi) 0)) :=
    (hs.inter measurableSet_Ioo).preimage (measurable_id.sub measurable_const)
  rw [hsplit1', hsplit2', measure_union hdisj2 hmeas_sub,
    measure_union hdisj1 (hs.inter measurableSet_Ioo), htrans]

private lemma measurePreserving_shiftAngle :
    MeasurePreserving shiftAngle
      (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)))
      (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi)) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict]
  exact (MeasurePreserving.id _).prod measurePreserving_shiftAngle1

private lemma radialMeasure_prod_angleMeasure_eq :
    radialMeasure.prod angleMeasure =
      (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi))).withDensity
        (fun p ↦ ENNReal.ofReal p.1) := by
  rw [radialMeasure_def, angleMeasure_def, MeasureTheory.prod_withDensity_left (by fun_prop),
    Measure.prod_restrict, ← Measure.volume_eq_prod]

private lemma measurePreserving_polarPoint2 :
    MeasurePreserving (fun p : ℝ × ℝ ↦ polarPoint2 p.1 p.2)
      (radialMeasure.prod angleMeasure)
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨continuous_polarPoint2.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply continuous_polarPoint2.measurable hs,
    radialMeasure_prod_angleMeasure_eq,
    withDensity_apply _ (continuous_polarPoint2.measurable hs)]
  have hlint : ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi),
      ENNReal.ofReal p.1 * s.indicator 1 (polarPoint2 p.1 p.2) =
      ∫⁻ p in (fun p : ℝ × ℝ ↦ polarPoint2 p.1 p.2) ⁻¹' s,
        ENNReal.ofReal p.1
        ∂(volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi))) := by
    rw [← lintegral_indicator (continuous_polarPoint2.measurable hs)]
    refine lintegral_congr fun p ↦ ?_
    by_cases hp : polarPoint2 p.1 p.2 ∈ s
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (show p ∈ _ from hp), Pi.one_apply, mul_one]
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (show p ∉ _ from hp), mul_zero]
  rw [← hlint]
  have hshift : ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi),
      ENNReal.ofReal p.1 * s.indicator 1 (polarPoint2 p.1 p.2) =
      ∫⁻ p in polarCoord.target,
        ENNReal.ofReal p.1 * s.indicator 1 (pairToEuclid2 (polarCoord.symm p)) := by
    have hmeas : Measurable (fun p : ℝ × ℝ ↦
        ENNReal.ofReal p.1 * s.indicator 1 (pairToEuclid2 (polarCoord.symm p))) :=
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1).mul
        ((measurable_const.indicator hs).comp
          (pairToEuclid2.measurable.comp continuous_polarCoord_symm.measurable))
    rw [polarCoord_target, ← measurePreserving_shiftAngle.lintegral_comp hmeas]
    refine lintegral_congr fun p ↦ ?_
    rw [pairToEuclid2_polarCoord_symm, polarPoint2_shiftAngle]; rfl
  rw [hshift]
  have hpol := lintegral_comp_polarCoord_symm (fun q ↦ s.indicator 1 (pairToEuclid2 q))
  simp only [smul_eq_mul] at hpol
  have hmp2 := volume_preserving_pairToEuclid2.lintegral_comp
    (f := s.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)) (measurable_const.indicator hs)
  rw [hpol, hmp2, lintegral_indicator hs]
  simp

private def euclid2ToPolar (x : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ :=
  unshiftAngle (polarCoord (pairToEuclid2.symm x))

private lemma measurable_euclid2ToPolar : Measurable euclid2ToPolar := by
  refine (measurable_fst.prodMk (measurable_unshiftAngle1.comp measurable_snd)).comp ?_
  have hpc : Measurable (polarCoord : ℝ × ℝ → ℝ × ℝ) :=
    Measurable.prodMk (by fun_prop)
      (Complex.measurable_arg.comp Complex.equivRealProdCLM.symm.continuous.measurable)
  exact hpc.comp pairToEuclid2.symm.measurable

private lemma polarPoint2_comp_euclid2ToPolar_ae :
    (fun p : ℝ × ℝ ↦ polarPoint2 p.1 p.2) ∘ euclid2ToPolar =ᵐ[volume] id := by
  have hsrc : ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume,
      pairToEuclid2.symm x ∈ polarCoord.source := by
    have h1 := ae_eq_univ.mp polarCoord_source_ae_eq_univ
    rw [ae_iff]
    exact (volume_preserving_pairToEuclid2.symm.measure_preimage
      polarCoord.open_source.measurableSet.compl.nullMeasurableSet).trans h1
  filter_upwards [hsrc] with x hx
  simp only [Function.comp_apply, id_eq, euclid2ToPolar]
  have hpt : polarPoint2 (unshiftAngle (polarCoord (pairToEuclid2.symm x))).1
      (unshiftAngle (polarCoord (pairToEuclid2.symm x))).2 =
      pairToEuclid2 (polarCoord.symm (polarCoord (pairToEuclid2.symm x))) := by
    rw [pairToEuclid2_polarCoord_symm]
    rcases polarCoord (pairToEuclid2.symm x) with ⟨r, θ⟩
    dsimp only [unshiftAngle, unshiftAngle1]
    split_ifs with h
    · rfl
    · rw [polarPoint2_def, polarPoint2_def, Real.cos_add_two_pi, Real.sin_add_two_pi]
  rw [hpt, polarCoord.left_inv hx, MeasurableEquiv.apply_symm_apply]

private lemma euclid2ToPolar_comp_polarPoint2_ae :
    euclid2ToPolar ∘ (fun p : ℝ × ℝ ↦ polarPoint2 p.1 p.2) =ᵐ[radialMeasure.prod angleMeasure]
      id := by
  rw [radialMeasure_prod_angleMeasure_eq]
  change ∀ᵐ p ∂((volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi))).withDensity
      (fun p ↦ ENNReal.ofReal p.1)), euclid2ToPolar (polarPoint2 p.1 p.2) = p
  rw [ae_withDensity_iff (by fun_prop)]
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo), ae_snd_ne_pi] with
    ⟨r, θ⟩ ⟨hr, hθ0, hθ2pi⟩ hpi _
  simp only [euclid2ToPolar]
  have hshift_mem : shiftAngle (r, θ) ∈ polarCoord.target := by
    refine ⟨hr, ?_, ?_⟩
    · dsimp only [shiftAngle, shiftAngle1]
      split_ifs with h
      · linarith [Real.pi_pos]
      · linarith [lt_of_le_of_ne (not_lt.mp h) (Ne.symm hpi)]
    · dsimp only [shiftAngle, shiftAngle1]
      split_ifs with h
      · exact h
      · linarith
  have hinv : polarCoord (pairToEuclid2.symm (polarPoint2 r θ)) = shiftAngle (r, θ) := by
    rw [← polarPoint2_shiftAngle (r, θ), ← pairToEuclid2_polarCoord_symm,
      MeasurableEquiv.symm_apply_apply, polarCoord.right_inv hshift_mem]
  rw [hinv]
  dsimp only [unshiftAngle, unshiftAngle1, shiftAngle, shiftAngle1]
  by_cases h1 : θ < Real.pi
  · rw [ite_eq_left h1, ite_eq_left hθ0]
  · rw [ite_eq_right h1, ite_eq_right (by linarith : ¬0 < θ - 2 * Real.pi)]
    exact Prod.ext rfl (by ring)

private lemma measurePreserving_euclid2ToPolar :
    MeasurePreserving euclid2ToPolar
      (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (radialMeasure.prod angleMeasure) := by
  refine ⟨measurable_euclid2ToPolar, ?_⟩
  rw [← measurePreserving_polarPoint2.map_eq,
    Measure.map_map measurable_euclid2ToPolar continuous_polarPoint2.measurable,
    Measure.map_congr euclid2ToPolar_comp_polarPoint2_ae, Measure.map_id]

/-- **Polar coordinate integration on `EuclideanSpace ℝ (Fin 2)`**: for any integrable function
`f : EuclideanSpace ℝ (Fin 2) → E`,
`∫ x, f x = ∫ p in Set.Ioi 0 ×ˢ Set.Ioo 0 (2π), p.1 • f (polarPoint2 p.1 p.2)`. -/
theorem integral_euclideanTwo_eq_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin 2) → E) (hf : Integrable f volume) :
    ∫ x, f x =
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi),
        p.1 • f (polarPoint2 p.1 p.2) := by
  have hmap : ∫ x, f x = ∫ p, f (polarPoint2 p.1 p.2) ∂(radialMeasure.prod angleMeasure) := by
    rw [← measurePreserving_polarPoint2.map_eq,
      integral_map continuous_polarPoint2.measurable.aemeasurable
        (measurePreserving_polarPoint2.map_eq.symm ▸ hf.aestronglyMeasurable)]
  rw [hmap, radialMeasure_prod_angleMeasure_eq,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ ?_
  rw [ENNReal.toReal_ofReal hp.1.le]

/-- **Polar coordinate unitary equivalence on `L²(ℝ²)`**:
`Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ≃ₗᵢ[ℂ]`
`Lp ℂ 2 (radialMeasure.prod angleMeasure)`, given a.e. by
`(polarL2Equiv f) (r, θ) = f (polarPoint2 r θ)`. -/
def polarL2Equiv :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (radialMeasure.prod angleMeasure) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ measurePreserving_polarPoint2
    measurePreserving_euclid2ToPolar polarPoint2_comp_euclid2ToPolar_ae

/-- Pointwise a.e. action of `polarL2Equiv`: `(polarL2Equiv f) (r, θ) = f (polarPoint2 r θ)`. -/
theorem coeFn_polarL2Equiv (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    ⇑(polarL2Equiv f) =ᵐ[radialMeasure.prod angleMeasure] fun p ↦ f (polarPoint2 p.1 p.2) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ measurePreserving_polarPoint2
    measurePreserving_euclid2ToPolar polarPoint2_comp_euclid2ToPolar_ae f

private lemma memLp_mul_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β}
    {u : α → ℂ} {v : β → ℂ} (hu : MemLp u 2 μ) (hv : MemLp v 2 ν) :
    MemLp (fun p : α × β ↦ u p.1 * v p.2) 2 (μ.prod ν) := by
  have hm : AEStronglyMeasurable (fun p : α × β ↦ u p.1 * v p.2) (μ.prod ν) :=
    (hu.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (hv.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
  have hu_sq : Integrable (fun x ↦ ‖u x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hv_sq : Integrable (fun y ↦ ‖v y‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  refine (hu_sq.mul_prod hv_sq).congr (ae_of_all _ fun p ↦ ?_)
  simp [mul_pow]

private noncomputable def prodPureLp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β}
    (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν) : Lp ℂ 2 (μ.prod ν) :=
  (memLp_mul_prod (Lp.memLp u) (Lp.memLp v)).toLp _

private lemma coeFn_prodPureLp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β}
    (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν) :
    ⇑(prodPureLp u v) =ᵐ[μ.prod ν] fun p ↦ u p.1 * v p.2 :=
  MemLp.coeFn_toLp _

private lemma inner_prodPureLp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]
    (u₁ u₂ : Lp ℂ 2 μ) (v₁ v₂ : Lp ℂ 2 ν) :
    ⟪prodPureLp u₁ v₁, prodPureLp u₂ v₂⟫_ℂ = ⟪u₁, u₂⟫_ℂ * ⟪v₁, v₂⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  have hae : (fun p : α × β ↦ ⟪prodPureLp u₁ v₁ p, prodPureLp u₂ v₂ p⟫_ℂ) =ᵐ[μ.prod ν]
      fun p : α × β ↦ (starRingEnd ℂ (u₁ p.1) * u₂ p.1) *
        (starRingEnd ℂ (v₁ p.2) * v₂ p.2) := by
    filter_upwards [coeFn_prodPureLp u₁ v₁, coeFn_prodPureLp u₂ v₂] with p hp1 hp2
    rw [hp1, hp2, RCLike.inner_apply, map_mul]
    ring
  rw [integral_congr_ae hae, MeasureTheory.integral_prod_mul
    (f := fun x : α ↦ starRingEnd ℂ (u₁ x) * u₂ x)
    (g := fun y : β ↦ starRingEnd ℂ (v₁ y) * v₂ y)]
  congr 1 <;> exact integral_congr_ae (ae_of_all _ fun _ ↦ by
    dsimp only; rw [RCLike.inner_apply, mul_comm])

private lemma orthogonal_prodPureLp_eq_bot {α β ι₁ ι₂ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [SigmaFinite μ] [SigmaFinite ν] [Countable ι₂]
    (φ : HilbertBasis ι₂ ℂ (Lp ℂ 2 ν)) (f : ι₂ → HilbertBasis ι₁ ℂ (Lp ℂ 2 μ)) :
    (Submodule.span ℂ (Set.range fun nm : ι₁ × ι₂ ↦ prodPureLp (f nm.2 nm.1) (φ nm.2)))ᗮ =
      ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro w hw
  rw [Submodule.mem_orthogonal] at hw
  let w₀ := (Lp.aestronglyMeasurable w).mk w
  have hw₀_meas : StronglyMeasurable w₀ := (Lp.aestronglyMeasurable w).stronglyMeasurable_mk
  have hw₀_ae : (w : α × β → ℂ) =ᵐ[μ.prod ν] w₀ := (Lp.aestronglyMeasurable w).ae_eq_mk
  have hw_mem : MemLp w₀ 2 (μ.prod ν) := (Lp.memLp w).ae_eq hw₀_ae
  have hw_sq_int : Integrable (fun p : α × β ↦ ‖w₀ p‖ ^ 2) (μ.prod ν) :=
    (memLp_two_iff_integrable_sq_norm hw_mem.aestronglyMeasurable).mp hw_mem
  have hw_slice_int : ∀ᵐ x ∂μ, Integrable (fun y : β ↦ ‖w₀ (x, y)‖ ^ 2) ν :=
    hw_sq_int.prod_right_ae
  have hw_slice_mem : ∀ᵐ x ∂μ, MemLp (fun y : β ↦ w₀ (x, y)) 2 ν := by
    filter_upwards [hw_slice_int] with x hx
    have hm : AEStronglyMeasurable (fun y : β ↦ w₀ (x, y)) ν :=
      (hw₀_meas.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    exact (memLp_two_iff_integrable_sq_norm hm).mpr hx
  have hslice_zero : ∀ m : ι₂, ∀ᵐ x ∂μ,
      ∫ y : β, starRingEnd ℂ (φ m y) * w₀ (x, y) ∂ν = 0 := by
    intro m
    let φ₀ := (Lp.aestronglyMeasurable (φ m)).mk (φ m)
    have hφ₀_meas : StronglyMeasurable φ₀ := (Lp.aestronglyMeasurable (φ m)).stronglyMeasurable_mk
    have hφ₀_ae : (φ m : β → ℂ) =ᵐ[ν] φ₀ := (Lp.aestronglyMeasurable (φ m)).ae_eq_mk
    let h_m : α → ℂ := fun x ↦ ∫ y : β, starRingEnd ℂ (φ₀ y) * w₀ (x, y) ∂ν
    have hh_meas : AEStronglyMeasurable h_m μ := by
      have hsm : StronglyMeasurable (fun p : α × β ↦ starRingEnd ℂ (φ₀ p.2) * w₀ p) :=
        (Complex.continuous_conj.comp_stronglyMeasurable
          (hφ₀_meas.comp_measurable measurable_snd)).mul hw₀_meas
      exact hsm.integral_prod_right.aestronglyMeasurable
    have hh_bound : ∀ᵐ x ∂μ, ‖h_m x‖ ^ 2 ≤ ∫ y : β, ‖w₀ (x, y)‖ ^ 2 ∂ν := by
      filter_upwards [hw_slice_mem] with x hwx
      let wx : Lp ℂ 2 ν := hwx.toLp (fun y ↦ w₀ (x, y))
      have hinner_eq : h_m x = ⟪φ m, wx⟫_ℂ := by
        rw [MeasureTheory.L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hφ₀_ae, MemLp.coeFn_toLp hwx] with y hy1 hy2
        rw [hy1, hy2, RCLike.inner_apply, mul_comm]
      have hcs : ‖h_m x‖ ≤ ‖φ m‖ * ‖wx‖ := by
        rw [hinner_eq]; exact norm_inner_le_norm (φ m) wx
      have hφ_one : ‖φ m‖ = 1 := φ.orthonormal.1 m
      rw [hφ_one, one_mul] at hcs
      have hwx_sq : ‖wx‖ ^ 2 = ∫ y : β, ‖w₀ (x, y)‖ ^ 2 ∂ν := by
        have h1 := congrArg (RCLike.re : ℂ → ℝ) (MeasureTheory.L2.inner_def wx wx)
        rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re] at h1
        rw [h1, ← integral_re (L2.integrable_inner wx wx)]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp hwx] with y hy
        rw [hy, inner_self_eq_norm_sq]
      rw [← hwx_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) hcs 2
    have hh_sq_int : Integrable (fun x ↦ ‖h_m x‖ ^ 2) μ := by
      refine hw_sq_int.integral_prod_left.mono' (hh_meas.norm.pow 2) ?_
      filter_upwards [hh_bound] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hx
    have hh_mem : MemLp h_m 2 μ := (memLp_two_iff_integrable_sq_norm hh_meas).mpr hh_sq_int
    set H_m : Lp ℂ 2 μ := hh_mem.toLp h_m
    have hH_orth : ∀ n : ι₁, ⟪f m n, H_m⟫_ℂ = 0 := fun n ↦ by
      have hw_nm := hw (prodPureLp (f m n) (φ m)) (Submodule.subset_span ⟨(n, m), rfl⟩)
      have hint_prod : Integrable
          (fun p : α × β ↦ starRingEnd ℂ (f m n p.1) * (starRingEnd ℂ (φ₀ p.2) * w₀ p))
          (μ.prod ν) := by
        have hint_L2 := L2.integrable_inner (𝕜 := ℂ) (prodPureLp (f m n) (φ m)) w
        refine hint_L2.congr ?_
        have hφ_prod : (fun p : α × β ↦ φ m p.2) =ᵐ[μ.prod ν] fun p ↦ φ₀ p.2 :=
          Measure.quasiMeasurePreserving_snd.ae_eq_comp hφ₀_ae
        filter_upwards [coeFn_prodPureLp (f m n) (φ m), hw₀_ae, hφ_prod] with p hp1 hp2 hp3
        rw [hp1, hp2, hp3, RCLike.inner_apply, map_mul]
        ring
      rw [MeasureTheory.L2.inner_def] at hw_nm ⊢
      have h1 : (∫ x, ⟪f m n x, H_m x⟫_ℂ ∂μ) =
          ∫ x, starRingEnd ℂ (f m n x) * h_m x ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp hh_mem] with x hx
        rw [show hh_mem.toLp h_m = H_m from rfl] at hx
        rw [hx, RCLike.inner_apply, mul_comm]
      have h2 : ∫ x, starRingEnd ℂ (f m n x) * h_m x ∂μ =
          ∫ p : α × β, starRingEnd ℂ (f m n p.1) * (starRingEnd ℂ (φ₀ p.2) * w₀ p) ∂(μ.prod ν) := by
        rw [integral_prod _ hint_prod]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        exact (integral_const_mul _ _).symm
      rw [h1, h2, ← hw_nm]
      refine integral_congr_ae ?_
      have hφ_prod : (fun p : α × β ↦ φ m p.2) =ᵐ[μ.prod ν] fun p ↦ φ₀ p.2 :=
        Measure.quasiMeasurePreserving_snd.ae_eq_comp hφ₀_ae
      filter_upwards [coeFn_prodPureLp (f m n) (φ m), hw₀_ae, hφ_prod] with p hp1 hp2 hp3
      rw [hp1, hp2, hp3, RCLike.inner_apply, map_mul]
      ring
    have hH_zero : H_m = 0 := by
      apply (f m).repr.injective
      ext n
      rw [(f m).repr_apply_apply, hH_orth n, map_zero]
      simp
    have hhm_zero : h_m =ᵐ[μ] 0 := by
      filter_upwards [MemLp.coeFn_toLp hh_mem, Lp.coeFn_zero ℂ 2 μ] with x hx1 hx2
      rw [show hh_mem.toLp h_m = H_m from rfl, hH_zero] at hx1
      exact hx1.symm.trans hx2
    filter_upwards [hhm_zero] with x hxm
    have hφ_prod_ae : (fun y : β ↦ starRingEnd ℂ (φ m y) * w₀ (x, y)) =ᵐ[ν]
        fun y ↦ starRingEnd ℂ (φ₀ y) * w₀ (x, y) := by
      filter_upwards [hφ₀_ae] with y hy
      rw [hy]
    rw [integral_congr_ae hφ_prod_ae]
    exact hxm
  have hslice_all : ∀ᵐ x ∂μ,
      MemLp (fun y : β ↦ w₀ (x, y)) 2 ν ∧
      ∀ m : ι₂, ∫ y : β, starRingEnd ℂ (φ m y) * w₀ (x, y) ∂ν = 0 := by
    filter_upwards [hw_slice_mem, ae_all_iff.mpr hslice_zero] with x hx1 hx2
    exact ⟨hx1, hx2⟩
  have hx_zero : ∀ᵐ x ∂μ, ∫ y : β, ‖w₀ (x, y)‖ ^ 2 ∂ν = 0 := by
    filter_upwards [hslice_all] with x ⟨hwx, hxm⟩
    set wx : Lp ℂ 2 ν := hwx.toLp (fun y ↦ w₀ (x, y))
    have hwx_orth : ∀ m : ι₂, ⟪φ m, wx⟫_ℂ = 0 := fun m ↦ by
      rw [MeasureTheory.L2.inner_def]
      have hae : (fun y : β ↦ ⟪φ m y, wx y⟫_ℂ) =ᵐ[ν]
          fun y ↦ starRingEnd ℂ (φ m y) * w₀ (x, y) := by
        filter_upwards [MemLp.coeFn_toLp hwx] with y hy
        rw [show hwx.toLp (fun y ↦ w₀ (x, y)) = wx from rfl] at hy
        rw [hy, RCLike.inner_apply, mul_comm]
      rw [integral_congr_ae hae, hxm m]
    have hwx_zero : wx = 0 := by
      apply φ.repr.injective
      ext m
      rw [φ.repr_apply_apply, hwx_orth m, map_zero]
      simp
    have hae_w0 : (fun y : β ↦ w₀ (x, y)) =ᵐ[ν] 0 := by
      filter_upwards [MemLp.coeFn_toLp hwx, Lp.coeFn_zero ℂ 2 ν] with y hy1 hy2
      rw [show hwx.toLp (fun y ↦ w₀ (x, y)) = wx from rfl, hwx_zero] at hy1
      exact hy1.symm.trans hy2
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae_w0] with y hy
    simp [hy]
  have hnorm_sq : ‖w‖ ^ 2 = 0 := by
    have h1 := congrArg (RCLike.re : ℂ → ℝ) (MeasureTheory.L2.inner_def w w)
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re] at h1
    rw [h1, ← integral_re (L2.integrable_inner w w)]
    have h2 : ∫ p : α × β, RCLike.re ⟪w p, w p⟫_ℂ ∂(μ.prod ν) =
        ∫ p : α × β, ‖w₀ p‖ ^ 2 ∂(μ.prod ν) := by
      refine integral_congr_ae ?_
      filter_upwards [hw₀_ae] with p hp
      rw [hp, inner_self_eq_norm_sq]
    rw [h2, integral_prod _ hw_sq_int]
    exact integral_eq_zero_of_ae hx_zero
  rw [← norm_eq_zero]
  nlinarith [norm_nonneg w]

private lemma orthonormal_prodPureLp {ι₁ ι₂ : Type*}
    (φ : HilbertBasis ι₂ ℂ (Lp ℂ 2 angleMeasure))
    (f : ι₂ → HilbertBasis ι₁ ℂ (Lp ℂ 2 radialMeasure)) :
    Orthonormal ℂ (fun nm : ι₁ × ι₂ ↦ prodPureLp (f nm.2 nm.1) (φ nm.2)) :=
  ⟨fun ⟨n, m⟩ ↦ by
      have h := inner_prodPureLp (f m n) (f m n) (φ m) (φ m)
      simp_rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at h
      rw [(f m).orthonormal.1 n, φ.orthonormal.1 m] at h
      have hre := congrArg (RCLike.re : ℂ → ℝ) h
      rw [← RCLike.ofReal_pow, RCLike.ofReal_re] at hre
      norm_num at hre
      rcases hre with h1 | h1
      · exact h1
      · linarith [norm_nonneg (prodPureLp (f m n) (φ m))],
    by
      rintro ⟨n₁, m₁⟩ ⟨n₂, m₂⟩ hne
      rw [inner_prodPureLp]
      by_cases hm : m₁ = m₂
      · subst hm
        have hn : n₁ ≠ n₂ := fun h ↦ hne (by subst h; rfl)
        rw [(f m₁).orthonormal.2 hn, zero_mul]
      · rw [φ.orthonormal.2 hm, mul_zero]⟩

/-- **Product orthonormal Hilbert basis of `Lp ℂ 2 (radialMeasure.prod angleMeasure)`**:
given any orthonormal basis `φ` of `Lp ℂ 2 angleMeasure` indexed by a countable type `ι₂` and
for each `m : ι₂` an orthonormal basis `f m` of `Lp ℂ 2 radialMeasure`, the product functions
`(r, θ) ↦ f m n r * φ m θ` form a complete orthonormal Hilbert basis. -/
def polarProdHilbertBasis {ι₁ ι₂ : Type*} [Countable ι₂]
    (φ : HilbertBasis ι₂ ℂ (Lp ℂ 2 angleMeasure))
    (f : ι₂ → HilbertBasis ι₁ ℂ (Lp ℂ 2 radialMeasure)) :
    HilbertBasis (ι₁ × ι₂) ℂ (Lp ℂ 2 (radialMeasure.prod angleMeasure)) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (orthonormal_prodPureLp φ f)
    (orthogonal_prodPureLp_eq_bot φ f)

/-- Element-level a.e. characterization of `polarProdHilbertBasis`. -/
theorem coeFn_polarProdHilbertBasis {ι₁ ι₂ : Type*} [Countable ι₂]
    (φ : HilbertBasis ι₂ ℂ (Lp ℂ 2 angleMeasure))
    (f : ι₂ → HilbertBasis ι₁ ℂ (Lp ℂ 2 radialMeasure)) (n : ι₁) (m : ι₂) :
    ⇑(polarProdHilbertBasis φ f (n, m)) =ᵐ[radialMeasure.prod angleMeasure]
      fun p ↦ f m n p.1 * φ m p.2 := by
  have hcoe : polarProdHilbertBasis φ f (n, m) = prodPureLp (f m n) (φ m) := by
    rw [polarProdHilbertBasis]
    exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot
      (v := fun nm : ι₁ × ι₂ ↦ prodPureLp (f nm.2 nm.1) (φ nm.2))
      (orthonormal_prodPureLp φ f) (orthogonal_prodPureLp_eq_bot φ f)) (n, m)
  rw [hcoe]
  exact coeFn_prodPureLp (f m n) (φ m)

/-- **Polar product Hilbert basis of `L²(ℝ²)`**: pulling `polarProdHilbertBasis φ f` back across
`polarL2Equiv.symm` yields a complete orthonormal Hilbert basis of
`Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))`. -/
def euclideanTwoPolarHilbertBasis {ι₁ ι₂ : Type*} [Countable ι₂]
    (φ : HilbertBasis ι₂ ℂ (Lp ℂ 2 angleMeasure))
    (f : ι₂ → HilbertBasis ι₁ ℂ (Lp ℂ 2 radialMeasure)) :
    HilbertBasis (ι₁ × ι₂) ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :=
  (polarProdHilbertBasis φ f).mapₗᵢ polarL2Equiv.symm

/-- Polar-coordinate a.e. characterization of `euclideanTwoPolarHilbertBasis`. -/
theorem ae_polar_euclideanTwoPolarHilbertBasis {ι₁ ι₂ : Type*} [Countable ι₂]
    (φ : HilbertBasis ι₂ ℂ (Lp ℂ 2 angleMeasure))
    (f : ι₂ → HilbertBasis ι₁ ℂ (Lp ℂ 2 radialMeasure)) (n : ι₁) (m : ι₂) :
    ∀ᵐ p ∂(radialMeasure.prod angleMeasure),
      euclideanTwoPolarHilbertBasis φ f (n, m) (polarPoint2 p.1 p.2) = f m n p.1 * φ m p.2 := by
  have h1 := coeFn_polarL2Equiv (euclideanTwoPolarHilbertBasis φ f (n, m))
  have h2 := coeFn_polarProdHilbertBasis φ f n m
  have h3 : polarL2Equiv (euclideanTwoPolarHilbertBasis φ f (n, m)) =
      polarProdHilbertBasis φ f (n, m) := by
    rw [euclideanTwoPolarHilbertBasis, HilbertBasis.mapₗᵢ_apply, polarL2Equiv.apply_symm_apply]
  rw [h3] at h1
  filter_upwards [h1, h2] with p hp1 hp2
  exact hp1.symm.trans hp2

end PaperLib.MeasureTheory.Integral
