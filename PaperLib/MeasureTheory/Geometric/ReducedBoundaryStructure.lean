/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BoundedVariation.BVCaccioppoliPerimeter
public import TauCeti.MeasureTheory.Covering.EssentialBoundary

import PaperLib.Analysis.Calculus.WhitneyC1Extension
import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.OneDim
import PaperLib.Geometry.MeasureTheory.EssentialBoundary
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
import TauCeti.Analysis.BoundedVariation.BlowUp
import TauCeti.Analysis.BoundedVariation.LowerDensityEstimates
import TauCeti.MeasureTheory.Function.Lusin

/-!
# Density Sets, Federer's Theorem, and De Giorgi's $C^1$ Structure Theorem

This module develops the geometric structure of reduced boundaries under standard Lean axioms:
1. Lebesgue density level sets `PaperLib.MeasureTheory.densitySet μ s t` and their relationship
   with the essential interior, essential exterior, and essential boundary.
2. Equivalence between closed-ball and open-ball Lebesgue density (in both `ℝ≥0∞` and `ℝ`) on
   finite-dimensional real inner product spaces of dimension `≥ 1`.
3. **Federer's Theorem** for sets of locally finite perimeter in dimension `≥ 2`:
   `∂* E ⊆ E^(1/2) ∩ Ω`, `E^(1/2) ⊆ ∂^e E`, and `μHE[n - 1] ((∂^e E ∩ Ω) \ ∂* E) = 0`.
4. **De Giorgi's $C^1$ Structure Theorem** for the reduced boundary in all dimensions `≥ 1`:
   `∂* E = (⋃ i, C i) ∪ N` with `μHE[n - 1] N = 0`, where each `C i ⊆ ∂* E` is compact and lies
   in the regular zero-level set of a globally `ContDiff ℝ 1` function `f : E → ℝ` whose Fréchet
   derivative on `C i` is `innerSL ℝ (outerNormal volume Ω s x)` and is nonvanishing on an open
   neighborhood `U ⊇ C i`.

## Main definitions

- `PaperLib.MeasureTheory.densitySet`: the set of points at which `s` has `μ`-density `t`.

## Main results

- `PaperLib.MeasureTheory.densitySet_def`, `PaperLib.MeasureTheory.mem_densitySet`,
  `PaperLib.MeasureTheory.densitySet_congr_ae`,
  `PaperLib.MeasureTheory.densitySet_zero_eq_essentialExterior`,
  `PaperLib.MeasureTheory.densitySet_one_eq_essentialInterior`,
  `PaperLib.MeasureTheory.densitySet_subset_essentialBoundary`,
  `PaperLib.MeasureTheory.densitySet_half_subset_essentialBoundary`: basic API for density level
  sets and identification with essential interior/exterior/boundary.
- `PaperLib.MeasureTheory.hasDensityAt_volume_iff_ball`,
  `PaperLib.MeasureTheory.hasDensityAt_volume_iff_real_ball`: open-ball Lebesgue density
  equivalences on finite-dimensional real inner product spaces of dimension `≥ 1`.
- `PaperLib.MeasureTheory.reducedBoundary_subset_densitySet_half_inter`,
  `PaperLib.MeasureTheory.federer_theorem_locallyFinitePerimeter`,
  `PaperLib.MeasureTheory.federer_theorem`,
  `PaperLib.MeasureTheory.federer_theorem_finitePerimeter`: Federer's theorem for sets of
  locally finite and finite perimeter.
- `PaperLib.MeasureTheory.deGiorgi_reducedBoundary_c1_structure_with_normal`,
  `PaperLib.MeasureTheory.deGiorgi_reducedBoundary_c1_structure`,
  `PaperLib.MeasureTheory.deGiorgi_reducedBoundary_c1_structure_of_finitePerimeter`: De Giorgi's
  $C^1$ structure theorem for the reduced boundary.
- `PaperLib.MeasureTheory.densitySet_half_ball_fin_two`,
  `PaperLib.MeasureTheory.harmonicAlternatingIntervals_not_locallyFinitePerimeter`: unit-ball
  density-`1 / 2` evaluation and locally-finite-perimeter non-example.

## References

* L. Ambrosio, N. Fusco, and D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford University Press, 2000, `doi:10.1093/oso/9780198502456.001.0001`.
* E. De Giorgi, "Su una teoria generale della misura $(r - 1)$-dimensionale in uno spazio ad
  $r$ dimensioni", *Ann. Mat. Pura Appl.* (4) **36** (1954), 191–213,
  `doi:10.1007/bf02412838`.
* H. Federer, *Geometric Measure Theory*, Springer, 1969,
  `doi:10.1007/978-3-642-62010-2`.
* F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, Cambridge University
  Press, 2012, `doi:10.1017/cbo9781139108133`.
-/

public section

open Set Filter Metric Module MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Topology InnerProductSpace symmDiff Pointwise

namespace PaperLib.MeasureTheory

open PaperLib.Geometry.MeasureTheory

/-! ### Density level sets -/

section DensitySet

variable {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]

/-- The set of points at which `s` has `μ`-density `t`. -/
def densitySet (μ : Measure α) (s : Set α) (t : ℝ≥0∞) : Set α :=
  {x | TauCeti.HasDensityAt μ s x t}

/-- Definitional unfolding of `densitySet`. -/
theorem densitySet_def (μ : Measure α) (s : Set α) (t : ℝ≥0∞) :
    densitySet μ s t = {x | TauCeti.HasDensityAt μ s x t} := by
  rfl

/-- Membership characterization for `densitySet`. -/
@[simp]
theorem mem_densitySet {μ : Measure α} {s : Set α} {t : ℝ≥0∞} {x : α} :
    x ∈ densitySet μ s t ↔ TauCeti.HasDensityAt μ s x t := by
  rfl

/-- `densitySet` depends only on the `μ`-almost everywhere equivalence class of `s`. -/
theorem densitySet_congr_ae {μ : Measure α} {s s' : Set α} {t : ℝ≥0∞} (h : s =ᵐ[μ] s') :
    densitySet μ s t = densitySet μ s' t := by
  ext x
  exact TauCeti.hasDensityAt_congr_ae h

/-- The density-`0` set equals the essential exterior. -/
theorem densitySet_zero_eq_essentialExterior (μ : Measure α) (s : Set α) :
    densitySet μ s 0 = TauCeti.essentialExterior μ s := by
  ext x
  simp [TauCeti.mem_essentialExterior]

/-- The density-`1` set equals the essential interior. -/
theorem densitySet_one_eq_essentialInterior (μ : Measure α) (s : Set α) :
    densitySet μ s 1 = TauCeti.essentialInterior μ s := by
  ext x
  simp [TauCeti.mem_essentialInterior]

/-- Every intermediate density set (`t ≠ 0`, `t ≠ 1`) is contained in the essential boundary. -/
theorem densitySet_subset_essentialBoundary (μ : Measure α) (s : Set α) {t : ℝ≥0∞}
    (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    densitySet μ s t ⊆ TauCeti.essentialBoundary μ s := by
  intro x hx
  rw [TauCeti.mem_essentialBoundary, TauCeti.mem_essentialInterior, TauCeti.mem_essentialExterior]
  exact ⟨fun h1 ↦ ht1 (hx.unique h1), fun h0 ↦ ht0 (hx.unique h0)⟩

/-- The density-`1 / 2` set is contained in the essential boundary. -/
theorem densitySet_half_subset_essentialBoundary (μ : Measure α) (s : Set α) :
    densitySet μ s (1 / 2) ⊆ TauCeti.essentialBoundary μ s := by
  refine densitySet_subset_essentialBoundary μ s ?_ ?_
  · exact ENNReal.div_ne_zero.mpr ⟨one_ne_zero, by norm_num⟩
  · intro h
    have h2 : (1 : ℝ≥0∞) = 2 := by
      have := congr_arg (· * (2 : ℝ≥0∞)) h
      rw [ENNReal.div_mul_cancel (by norm_num) (by norm_num), one_mul] at this
      exact this
    norm_num at h2

end DensitySet

/-! ### Open-ball Lebesgue density equivalence -/

section OpenBallDensity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma volume_inter_ball_eq_inter_closedBall (h1 : 1 ≤ finrank ℝ E) (s : Set E) (x : E)
    {r : ℝ} : volume (s ∩ ball x r) = volume (s ∩ closedBall x r) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  have hsph : volume (sphere x r) = 0 := Measure.addHaar_sphere volume x r
  apply le_antisymm
  · exact measure_mono (inter_subset_inter_right s ball_subset_closedBall)
  · have hsub : s ∩ closedBall x r ⊆ (s ∩ ball x r) ∪ sphere x r := by
      rintro y ⟨hys, hyc⟩
      rcases eq_or_lt_of_le (mem_closedBall.mp hyc) with heq | hlt
      · exact Or.inr (mem_sphere.mpr heq)
      · exact Or.inl ⟨hys, mem_ball.mpr hlt⟩
    calc volume (s ∩ closedBall x r)
        ≤ volume ((s ∩ ball x r) ∪ sphere x r) := measure_mono hsub
      _ ≤ volume (s ∩ ball x r) + volume (sphere x r) := measure_union_le _ _
      _ = volume (s ∩ ball x r) := by rw [hsph, add_zero]

private lemma volume_ball_eq_closedBall (h1 : 1 ≤ finrank ℝ E) (x : E) (r : ℝ) :
    volume (ball x r) = volume (closedBall x r) := by
  simpa using volume_inter_ball_eq_inter_closedBall h1 univ x (r := r)

/-- On a finite-dimensional real inner product space of dimension `≥ 1`, `TauCeti.HasDensityAt`
with respect to `volume` is equivalent to the open-ball density limit. -/
theorem hasDensityAt_volume_iff_ball (h1 : 1 ≤ finrank ℝ E) {s : Set E} {x : E} {t : ℝ≥0∞} :
    TauCeti.HasDensityAt (volume : Measure E) s x t ↔
      Tendsto (fun r ↦ volume (s ∩ ball x r) / volume (ball x r)) (𝓝[>] 0) (𝓝 t) := by
  rw [TauCeti.hasDensityAt_iff]
  refine tendsto_congr' (Eventually.of_forall fun r ↦ ?_)
  dsimp only
  rw [volume_inter_ball_eq_inter_closedBall h1 s x, volume_ball_eq_closedBall h1 x r]

/-- Real-valued open-ball density characterization on a finite-dimensional real inner product
space of dimension `≥ 1`. -/
theorem hasDensityAt_volume_iff_real_ball (h1 : 1 ≤ finrank ℝ E) {s : Set E} {x : E}
    {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.HasDensityAt (volume : Measure E) s x (ENNReal.ofReal t) ↔
      Tendsto (fun r ↦ volume.real (s ∩ ball x r) / volume.real (ball x r))
        (𝓝[>] 0) (𝓝 t) := by
  rw [hasDensityAt_volume_iff_ball h1]
  have heq : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (volume (s ∩ ball x r) / volume (ball x r)).toReal =
        volume.real (s ∩ ball x r) / volume.real (ball x r) := by
    filter_upwards [self_mem_nhdsWithin] with r _
    rw [ENNReal.toReal_div, measureReal_def, measureReal_def]
  have hof : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (volume.real (s ∩ ball x r) / volume.real (ball x r)) =
        volume (s ∩ ball x r) / volume (ball x r) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    have hb_pos : 0 < volume (ball x r) := isOpen_ball.measure_pos volume (nonempty_ball.mpr hr')
    have hb_top : volume (ball x r) ≠ ∞ := measure_ball_lt_top.ne
    have hsb_top : volume (s ∩ ball x r) ≠ ∞ :=
      ne_top_of_le_ne_top hb_top (measure_mono inter_subset_right)
    have hdiv_top : volume (s ∩ ball x r) / volume (ball x r) ≠ ∞ :=
      ENNReal.div_ne_top hsb_top hb_pos.ne'
    rw [measureReal_def, measureReal_def, ← ENNReal.toReal_div]
    exact ENNReal.ofReal_toReal hdiv_top
  constructor
  · intro h
    have h1' := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h
    rw [ENNReal.toReal_ofReal ht] at h1'
    exact h1'.congr' heq
  · intro h
    exact (ENNReal.tendsto_ofReal h).congr' hof

end OpenBallDensity

/-! ### Federer's theorem -/

section Federer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- In dimension `≥ 2`, the reduced boundary is contained in the density-`1 / 2` set intersected
with `Ω`. -/
theorem reducedBoundary_subset_densitySet_half_inter (hn : 2 ≤ finrank ℝ E)
    (Ω : Opens E) (s : Set E) :
    TauCeti.reducedBoundary volume Ω s ⊆ densitySet volume s (1 / 2) ∩ Ω := fun _ hx ↦
  ⟨TauCeti.hasDensityAt_of_mem_reducedBoundary hn hx, TauCeti.reducedBoundary_subset hx⟩

/-- **Federer's Theorem** for sets of locally finite perimeter on an open set `Ω`:
`∂* s ⊆ s^(1/2) ∩ Ω`, `s^(1/2) ⊆ ∂^e s`, and `μHE[n - 1] ((∂^e s ∩ Ω) \ ∂* s) = 0`. -/
theorem federer_theorem_locallyFinitePerimeter (hn : 2 ≤ finrank ℝ E)
    {Ω : Opens E} {s : Set E} (hs : HasLocallyFinitePerimeterOn volume Ω s) :
    TauCeti.reducedBoundary volume Ω s ⊆ densitySet volume s (1 / 2) ∩ Ω ∧
      densitySet volume s (1 / 2) ⊆ TauCeti.essentialBoundary volume s ∧
      μHE[finrank ℝ E - 1]
        ((TauCeti.essentialBoundary volume s ∩ Ω) \ TauCeti.reducedBoundary volume Ω s) = 0 :=
  ⟨reducedBoundary_subset_densitySet_half_inter hn Ω s,
    densitySet_half_subset_essentialBoundary volume s,
    hs.euclideanHausdorffMeasure_essentialBoundary_sdiff_reducedBoundary hn⟩

/-- **Federer's Theorem** on the whole space `Ω = ⊤`. -/
theorem federer_theorem (hn : 2 ≤ finrank ℝ E) {s : Set E}
    (hs : HasLocallyFinitePerimeterOn volume (⊤ : Opens E) s) :
    TauCeti.reducedBoundary volume (⊤ : Opens E) s ⊆ densitySet volume s (1 / 2) ∧
      densitySet volume s (1 / 2) ⊆ TauCeti.essentialBoundary volume s ∧
      μHE[finrank ℝ E - 1]
        (TauCeti.essentialBoundary volume s \
          TauCeti.reducedBoundary volume (⊤ : Opens E) s) = 0 := by
  obtain ⟨h1, h2, h3⟩ := federer_theorem_locallyFinitePerimeter hn hs
  exact ⟨h1.trans inter_subset_left, h2, by simpa using h3⟩

/-- **Federer's Theorem** specialized to sets of finite perimeter on `Ω`. -/
theorem federer_theorem_finitePerimeter (hn : 2 ≤ finrank ℝ E)
    {Ω : Opens E} {s : Set E} (hs : HasFinitePerimeterOn volume Ω s) :
    TauCeti.reducedBoundary volume Ω s ⊆ densitySet volume s (1 / 2) ∩ Ω ∧
      densitySet volume s (1 / 2) ⊆ TauCeti.essentialBoundary volume s ∧
      μHE[finrank ℝ E - 1]
        ((TauCeti.essentialBoundary volume s ∩ Ω) \ TauCeti.reducedBoundary volume Ω s) = 0 :=
  federer_theorem_locallyFinitePerimeter hn hs.hasLocallyFinitePerimeterOn

end Federer

/-! ### De Giorgi's $C^1$ structure theorem -/

section DeGiorgiStructure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Generalized cone estimate: if `y` has lower density at scale `ε * ‖y - x‖` and the blow-up
symmetric difference at `x` of scale `‖y - x‖` is smaller than `ε^n / C`, then
`|⟪y - x, ν_x⟫_ℝ| ≤ 2 * ε * ‖y - x‖`. -/
private lemma abs_inner_sub_outerNormal_le_two_mul_eps_norm {Ω : Opens E} {s : Set E} {C : ℝ≥0}
    {x y : E} {r ε : ℝ} (hxy : r = ‖y - x‖) (hr : 0 < r) (hε_le : ε ≤ 1)
    (hy_in : ENNReal.ofReal ((ε * r) ^ finrank ℝ E) ≤ C * volume (s ∩ ball y (ε * r)))
    (hy_out : ENNReal.ofReal ((ε * r) ^ finrank ℝ E) ≤ C * volume (ball y (ε * r) \ s))
    (hblow : (C : ℝ≥0∞) * volume ((((fun w ↦ x + r • w) ⁻¹' s) ∆
      {w : E | ⟪w, TauCeti.outerNormal volume Ω s x⟫_ℝ < 0}) ∩ closedBall 0 2) <
      ENNReal.ofReal (ε ^ finrank ℝ E))
    (hx_mem : x ∈ TauCeti.reducedBoundary volume Ω s) :
    |⟪y - x, TauCeti.outerNormal volume Ω s x⟫_ℝ| ≤ 2 * ε * r := by
  set ν := TauCeti.outerNormal volume Ω s x
  have hν1 : ‖ν‖ = 1 := TauCeti.norm_outerNormal hx_mem
  have hr_pow : ENNReal.ofReal (r ^ finrank ℝ E) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (pow_pos hr _)).ne'
  let Δ := (((fun w ↦ x + r • w) ⁻¹' s) ∆ {w : E | ⟪w, ν⟫_ℝ < 0}) ∩ closedBall 0 2
  have hvol_img : volume ((fun w : E ↦ x + r • w) '' Δ) =
      ENNReal.ofReal (r ^ finrank ℝ E) * volume Δ := by
    have himg : (fun w : E ↦ x + r • w) '' Δ = (fun z ↦ z + (-x)) ⁻¹' (r • Δ) := by
      ext z; constructor
      · rintro ⟨w, hw, rfl⟩
        simpa [add_comm x (r • w)] using Set.smul_mem_smul_set hw
      · rintro ⟨w, hw, hwz⟩
        refine ⟨w, hw, ?_⟩
        have hz : z - x = r • w := by simpa [sub_eq_add_neg] using hwz.symm
        simpa [add_comm] using (eq_add_of_sub_eq hz).symm
    rw [himg, measure_preimage_add_right, Measure.addHaar_smul volume, abs_of_pos (pow_pos hr _)]
  have hpow_eq : ENNReal.ofReal ((ε * r) ^ finrank ℝ E) =
      ENNReal.ofReal (r ^ finrank ℝ E) * ENNReal.ofReal (ε ^ finrank ℝ E) := by
    rw [← ENNReal.ofReal_mul (pow_nonneg hr.le _), ← mul_pow, mul_comm]
  have hcb2 {z : E} (hzB : z ∈ ball y (ε * r)) :
      r⁻¹ • (z - x) ∈ closedBall (0 : E) 2 ∧ |⟪z - y, ν⟫_ℝ| ≤ ε * r := by
    have hzy : ‖z - y‖ < ε * r := by simpa [dist_eq_norm] using hzB
    refine ⟨?_, (abs_real_inner_le_norm (z - y) ν).trans (by simpa [hν1] using hzy.le)⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact (inv_mul_le_iff₀ hr).mpr <| by
      calc ‖z - x‖ = ‖(z - y) + (y - x)‖ := by congr 1; abel
        _ ≤ ‖z - y‖ + ‖y - x‖ := norm_add_le _ _
        _ ≤ ε * r + r := by linarith [hxy]
        _ ≤ r * 2 := by nlinarith
  rw [abs_le]
  constructor
  · by_contra! hlt
    have hsub : ball y (ε * r) \ s ⊆ (fun w ↦ x + r • w) '' Δ := fun z ⟨hzB, hzs⟩ ↦ by
      obtain ⟨hcb, hin⟩ := hcb2 hzB
      refine ⟨r⁻¹ • (z - x), ⟨Or.inr ⟨?_, by simpa [smul_inv_smul₀ hr.ne'] using hzs⟩, hcb⟩,
        by simp [smul_inv_smul₀ hr.ne']⟩
      rw [mem_ofPred_eq, real_inner_smul_left, show z - x = (y - x) + (z - y) by abel,
        inner_add_left]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr hr) (by linarith [abs_le.mp hin])
    have hle := hy_out.trans (mul_le_mul_right (measure_mono hsub) (C : ℝ≥0∞))
    rw [hvol_img, hpow_eq, ← mul_assoc, mul_comm (C : ℝ≥0∞), mul_assoc] at hle
    exact not_lt_of_ge ((ENNReal.mul_le_mul_iff_right hr_pow ENNReal.ofReal_ne_top).mp hle) hblow
  · by_contra! hgt
    have hsub : s ∩ ball y (ε * r) ⊆ (fun w ↦ x + r • w) '' Δ := fun z ⟨hzs, hzB⟩ ↦ by
      obtain ⟨hcb, hin⟩ := hcb2 hzB
      refine ⟨r⁻¹ • (z - x), ⟨Or.inl ⟨by simpa [smul_inv_smul₀ hr.ne'] using hzs, ?_⟩, hcb⟩,
        by simp [smul_inv_smul₀ hr.ne']⟩
      rw [mem_ofPred_eq, not_lt, real_inner_smul_left, show z - x = (y - x) + (z - y) by abel,
        inner_add_left]
      exact mul_nonneg (inv_nonneg.mpr hr.le) (by linarith [abs_le.mp hin])
    have hle := hy_in.trans (mul_le_mul_right (measure_mono hsub) (C : ℝ≥0∞))
    rw [hvol_img, hpow_eq, ← mul_assoc, mul_comm (C : ℝ≥0∞), mul_assoc] at hle
    exact not_lt_of_ge ((ENNReal.mul_le_mul_iff_right hr_pow ENNReal.ofReal_ne_top).mp hle) hblow

/-- Dyadic scaling comparison for the blow-up symmetric difference inside `closedBall 0 2`. -/
private lemma volume_blowup_symmDiff_le_of_le {s : Set E} {x ν : E} {r t : ℝ}
    (hr : 0 < r) (hrt : r ≤ t) (ht2r : t ≤ 2 * r) :
    volume ((((fun w ↦ x + r • w) ⁻¹' s) ∆ {w : E | ⟪w, ν⟫_ℝ < 0}) ∩ closedBall 0 2) ≤
      ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) *
        volume ((((fun w ↦ x + t • w) ⁻¹' s) ∆ {w : E | ⟪w, ν⟫_ℝ < 0}) ∩ closedBall 0 2) := by
  have ht : 0 < t := lt_of_lt_of_le hr hrt
  set Δr := (((fun w ↦ x + r • w) ⁻¹' s) ∆ {w : E | ⟪w, ν⟫_ℝ < 0}) ∩ closedBall 0 2
  set Δt := (((fun w ↦ x + t • w) ⁻¹' s) ∆ {w : E | ⟪w, ν⟫_ℝ < 0}) ∩ closedBall 0 2
  have hsub : (r / t) • Δr ⊆ Δt := by
    rintro _ ⟨w, ⟨hwΔ, hwcb⟩, rfl⟩
    have hrt_pos : 0 < r / t := div_pos hr ht
    have hrt_le1 : r / t ≤ 1 := (div_le_one ht).mpr hrt
    have hsmul : x + t • ((r / t) • w) = x + r • w := by
      rw [smul_smul, mul_div_cancel₀ _ ht.ne']
    have hinner : ⟪(r / t) • w, ν⟫_ℝ < 0 ↔ ⟪w, ν⟫_ℝ < 0 := by
      rw [real_inner_smul_left]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hrt_pos h⟩
    refine ⟨?_, ?_⟩
    · rcases hwΔ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by simpa [hsmul] using h1, by simpa [hinner] using h2⟩
      · exact Or.inr ⟨by simpa [hinner] using h1, by simpa [hsmul] using h2⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hrt_pos.le]
      have hw2 : ‖w‖ ≤ 2 := mem_closedBall_zero_iff.mp hwcb
      nlinarith [norm_nonneg w]
  have hvol : ENNReal.ofReal ((r / t) ^ finrank ℝ E) * volume Δr ≤ volume Δt := by
    have h1 := measure_mono (μ := (volume : Measure E)) hsub
    rwa [Measure.addHaar_smul volume, abs_of_pos (pow_pos (div_pos hr ht) _)] at h1
  have htr_le : (t / r) ^ finrank ℝ E ≤ (2 : ℝ) ^ finrank ℝ E := by
    gcongr
    exact (div_le_iff₀ hr).mpr (by linarith)
  have hmul := mul_le_mul_right hvol (ENNReal.ofReal ((t / r) ^ finrank ℝ E))
  have hcancel : ENNReal.ofReal ((t / r) ^ finrank ℝ E) * ENNReal.ofReal ((r / t) ^ finrank ℝ E) =
      1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, div_mul_div_cancel₀ hr.ne',
      div_self ht.ne', one_pow, ENNReal.ofReal_one]
  rw [← mul_assoc, hcancel, one_mul] at hmul
  exact hmul.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal htr_le) _)

/-- Every positive real `r < (1/2)^J` lies in a dyadic interval `((1/2)^(j+1), (1/2)^j]` with
`j ≥ J`. -/
private lemma exists_dyadic_ge {r : ℝ} {J : ℕ} (hr : 0 < r) (hrJ : r < (2 : ℝ)⁻¹ ^ J) :
    ∃ j : ℕ, J ≤ j ∧ (2 : ℝ)⁻¹ ^ (j + 1) < r ∧ r ≤ (2 : ℝ)⁻¹ ^ j := by
  have htend : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hex : ∃ k : ℕ, (2 : ℝ)⁻¹ ^ k < r := (htend.eventually (gt_mem_nhds hr)).exists
  let k₀ : ℕ := Nat.find hex
  have hk₀_lt : (2 : ℝ)⁻¹ ^ k₀ < r := Nat.find_spec hex
  have hk₀_gt : J < k₀ := by
    by_contra hle
    push Not at hle
    have hpow : (2 : ℝ)⁻¹ ^ J ≤ (2 : ℝ)⁻¹ ^ k₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
    linarith
  refine ⟨k₀ - 1, by omega, ?_, ?_⟩
  · rwa [Nat.sub_add_cancel (by omega)]
  · by_contra hgt
    push Not at hgt
    exact Nat.find_min hex (show k₀ - 1 < k₀ by omega) hgt

omit [MeasurableSpace E] [BorelSpace E] in
/-- Compact exhaustion of an open subset `Ω` of a finite-dimensional normed space `E`. -/
private lemma exists_compact_exhaustion_opens (Ω : Opens E) :
    ∃ K : ℕ → Set E, (∀ k, IsCompact (K k) ∧ K k ⊆ (Ω : Set E)) ∧
      (Ω : Set E) = ⋃ k, K k := by
  by_cases hne : ((Ω : Set E)ᶜ).Nonempty
  · refine ⟨fun k ↦ closedBall 0 (k : ℝ) ∩ {x : E | (k + 1 : ℝ)⁻¹ ≤ infDist x (Ω : Set E)ᶜ},
      fun k ↦ ⟨?_, ?_⟩, ?_⟩
    · refine (isCompact_closedBall (0 : E) (k : ℝ)).inter_right ?_
      exact isClosed_le continuous_const (continuous_infDist_pt _)
    · intro x hx
      by_contra hxΩ
      have h0 : infDist x (Ω : Set E)ᶜ = 0 := infDist_zero_of_mem hxΩ
      have hpos : (0 : ℝ) < (k + 1 : ℝ)⁻¹ := by positivity
      have hle : (k + 1 : ℝ)⁻¹ ≤ infDist x (Ω : Set E)ᶜ := hx.2
      linarith
    · ext x; constructor
      · intro hxΩ
        have hpos : 0 < infDist x (Ω : Set E)ᶜ := by
          have hne0 : infDist x (Ω : Set E)ᶜ ≠ 0 := by
            intro h0
            exact ((Ω.isOpen.isClosed_compl.mem_iff_infDist_zero hne).mpr h0) hxΩ
          exact lt_of_le_of_ne infDist_nonneg hne0.symm
        obtain ⟨k₁, hk₁⟩ := exists_nat_ge ‖x‖
        obtain ⟨k₂, hk₂⟩ := exists_nat_gt (infDist x (Ω : Set E)ᶜ)⁻¹
        let k : ℕ := max k₁ k₂
        refine mem_iUnion.mpr ⟨k, ?_, ?_⟩
        · rw [mem_closedBall_zero_iff]
          exact hk₁.trans (by exact_mod_cast le_max_left k₁ k₂)
        · change (k + 1 : ℝ)⁻¹ ≤ infDist x (Ω : Set E)ᶜ
          have hk2' : (infDist x (Ω : Set E)ᶜ)⁻¹ < (k + 1 : ℝ) := by
            have : (k₂ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right k₁ k₂
            linarith
          exact (inv_le_comm₀ (show (0 : ℝ) < (k : ℝ) + 1 by positivity) hpos).mpr hk2'.le
      · intro hx
        rcases mem_iUnion.mp hx with ⟨k, hx⟩
        by_contra hxΩ
        have h0 : infDist x (Ω : Set E)ᶜ = 0 := infDist_zero_of_mem hxΩ
        have hpos : (0 : ℝ) < (k + 1 : ℝ)⁻¹ := by positivity
        have hle : (k + 1 : ℝ)⁻¹ ≤ infDist x (Ω : Set E)ᶜ := hx.2
        linarith
  · rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hne
    refine ⟨fun k ↦ closedBall (0 : E) (k : ℝ),
      fun k ↦ ⟨isCompact_closedBall 0 (k : ℝ), by rw [hne]; exact subset_univ _⟩, ?_⟩
    rw [hne]
    ext x
    simp only [mem_univ, mem_iUnion, mem_closedBall_zero_iff, true_iff]
    exact exists_nat_ge ‖x‖

/-- Measurability of `x ↦ volume (s ∩ ball x ρ)` for measurable `s` and fixed `ρ`. -/
private lemma measurable_volume_inter_ball {s : Set E} (hs : MeasurableSet s) (ρ : ℝ) :
    Measurable (fun x : E ↦ volume (s ∩ ball x ρ)) := by
  let M : Set (E × E) := {p : E × E | p.2 ∈ s ∧ dist p.2 p.1 < ρ}
  have hM : MeasurableSet M :=
    (hs.preimage measurable_snd).inter
      (measurableSet_lt (continuous_snd.dist continuous_fst).measurable measurable_const)
  have hfun : (fun x : E ↦ volume (s ∩ ball x ρ)) =
      fun x : E ↦ ∫⁻ y : E, M.indicator (1 : E × E → ℝ≥0∞) (x, y) ∂volume := by
    ext x
    have hsec : (fun y : E ↦ M.indicator (1 : E × E → ℝ≥0∞) (x, y)) =
        (s ∩ ball x ρ).indicator (1 : E → ℝ≥0∞) := by
      ext y
      by_cases hy : y ∈ s ∩ ball x ρ
      · have hyM : (x, y) ∈ M := ⟨hy.1, mem_ball.mp hy.2⟩
        simp [hy, hyM]
      · have hy' : (x, y) ∉ M := by simpa [M, mem_ball] using hy
        simp [hy, hy']
    rw [hsec, lintegral_indicator_one (hs.inter isOpen_ball.measurableSet)]
  rw [hfun]
  exact (measurable_const.indicator hM).lintegral_prod_right'

/-- Measurability of the blow-up symmetric difference volume at scale `r` for measurable `s` and
measurable normal field `ν`. -/
private lemma measurable_blowup_symmDiff_toReal {s : Set E} (hs : MeasurableSet s)
    {ν : E → E} (hν : Measurable ν) (r : ℝ) :
    Measurable (fun x : E ↦ (volume ((((fun w ↦ x + r • w) ⁻¹' s) ∆
      {w : E | ⟪w, ν x⟫_ℝ < 0}) ∩ closedBall 0 2)).toReal) := by
  let S₁ : Set (E × E) := (fun p : E × E ↦ p.1 + r • p.2) ⁻¹' s
  let S₂ : Set (E × E) := {p : E × E | ⟪p.2, ν p.1⟫_ℝ < 0}
  let M : Set (E × E) := (S₁ ∆ S₂) ∩ (univ ×ˢ closedBall (0 : E) 2)
  have hS₁ : MeasurableSet S₁ :=
    hs.preimage (continuous_fst.add (continuous_const.smul continuous_snd)).measurable
  have hS₂ : MeasurableSet S₂ :=
    measurableSet_lt (continuous_inner.measurable.comp (measurable_snd.prodMk
      (hν.comp measurable_fst))) measurable_const
  have hM : MeasurableSet M :=
    (hS₁.symmDiff hS₂).inter (MeasurableSet.univ.prod isClosed_closedBall.measurableSet)
  have hfun : (fun x : E ↦ volume ((((fun w ↦ x + r • w) ⁻¹' s) ∆
        {w : E | ⟪w, ν x⟫_ℝ < 0}) ∩ closedBall 0 2)) =
      fun x : E ↦ ∫⁻ w : E, M.indicator (1 : E × E → ℝ≥0∞) (x, w) ∂volume := by
    ext x
    set T := (((fun w ↦ x + r • w) ⁻¹' s) ∆ {w : E | ⟪w, ν x⟫_ℝ < 0}) ∩ closedBall (0 : E) 2
    have hT : MeasurableSet T := by
      have h1 : MeasurableSet ((fun w : E ↦ x + r • w) ⁻¹' s) :=
        hs.preimage (continuous_const.add (continuous_const.smul continuous_id)).measurable
      have h2 : MeasurableSet {w : E | ⟪w, ν x⟫_ℝ < 0} :=
        measurableSet_lt (continuous_inner.comp (continuous_id.prodMk continuous_const)).measurable
          measurable_const
      exact (h1.symmDiff h2).inter isClosed_closedBall.measurableSet
    have hsec : (fun w : E ↦ M.indicator (1 : E × E → ℝ≥0∞) (x, w)) =
        T.indicator (1 : E → ℝ≥0∞) := by
      ext w
      have hmem : (x, w) ∈ M ↔ w ∈ T := by
        simp [M, S₁, S₂, T, Set.mem_symmDiff]
      by_cases hw : w ∈ T
      · simp [hw, hmem.mpr hw]
      · simp [hw, show (x, w) ∉ M from fun h ↦ hw (hmem.mp h)]
    rw [hsec, lintegral_indicator_one hT]
  exact ENNReal.measurable_toReal.comp
    (by rw [hfun]; exact (measurable_const.indicator hM).lintegral_prod_right')

/-- Core `finrank ℝ E = 1` case of De Giorgi's $C^1$ structure theorem. -/
private lemma deGiorgi_c1_structure_of_finrank_eq_one (h1 : finrank ℝ E = 1)
    (Ω : Opens E) (s : Set E) :
    ∃ (C : ℕ → Set E) (N : Set E),
      TauCeti.reducedBoundary volume Ω s = (⋃ i, C i) ∪ N ∧
      μHE[finrank ℝ E - 1] N = 0 ∧
      ∀ i, IsCompact (C i) ∧ C i ⊆ TauCeti.reducedBoundary volume Ω s ∧
        ∃ (U : Set E) (f : E → ℝ), IsOpen U ∧ C i ⊆ U ∧
          ContDiff ℝ 1 f ∧ C i ⊆ f ⁻¹' {0} ∧
          (∀ x ∈ C i, HasFDerivAt f (innerSL ℝ (TauCeti.outerNormal volume Ω s x)) x) ∧
          (∀ x ∈ U, fderiv ℝ f x ≠ 0) := by
  have hcnt := TauCeti.countable_reducedBoundary_of_finrank_eq_one h1 Ω s
  rcases (TauCeti.reducedBoundary volume Ω s).eq_empty_or_nonempty with he | hne
  · refine ⟨fun _ ↦ ∅, ∅, by simp [he], by simp, fun _ ↦ ?_⟩
    refine ⟨isCompact_empty, empty_subset _, ∅, 0, isOpen_empty, Subset.rfl, contDiff_const,
      empty_subset _, fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩
  · obtain ⟨p, hp⟩ := hcnt.exists_eq_range hne
    refine ⟨fun i ↦ {p i}, ∅, ?_, by simp, fun i ↦ ?_⟩
    · rw [hp, union_empty, iUnion_singleton_eq_range]
    · have hpi : p i ∈ TauCeti.reducedBoundary volume Ω s := by
        rw [hp]; exact mem_range_self i
      set ν := TauCeti.outerNormal volume Ω s (p i)
      have hν1 : ‖ν‖ = 1 := TauCeti.norm_outerNormal hpi
      let f : E → ℝ := fun x ↦ ⟪ν, x - p i⟫_ℝ
      have hf_has : ∀ x, HasFDerivAt f (innerSL ℝ ν) x := fun x ↦ by
        have hsub : HasFDerivAt (fun y : E ↦ y - p i) (ContinuousLinearMap.id ℝ E) x :=
          (hasFDerivAt_id x).sub_const (p i)
        simpa [f, Function.comp_def] using (innerSL ℝ ν).hasFDerivAt.comp x hsub
      have hf_c1 : ContDiff ℝ 1 f :=
        (innerSL ℝ ν).contDiff.comp (contDiff_id.sub contDiff_const)
      refine ⟨isCompact_singleton, singleton_subset_iff.mpr hpi, univ, f, isOpen_univ,
        subset_univ _, hf_c1, ?_, ?_, ?_⟩
      · intro x hx
        rcases mem_singleton_iff.mp hx with rfl
        simp [f]
      · intro x hx
        rcases mem_singleton_iff.mp hx with rfl
        exact hf_has (p i)
      · intro x _ hzero
        rw [(hf_has x).fderiv] at hzero
        have hsq : ⟪ν, ν⟫_ℝ = 0 := by
          have := congr_arg (fun L : E →L[ℝ] ℝ ↦ L ν) hzero
          simpa using this
        have hν0 : ν = 0 := inner_self_eq_zero.mp hsq
        simp [hν0] at hν1

/-- Core `2 ≤ finrank ℝ E` case of De Giorgi's $C^1$ structure theorem for measurable `s`. -/
private lemma deGiorgi_c1_structure_of_finrank_ge_two_measurable (hn : 2 ≤ finrank ℝ E)
    {Ω : Opens E} {s : Set E} (hs_meas : MeasurableSet s) :
    ∃ (C : ℕ → Set E) (N : Set E),
      TauCeti.reducedBoundary volume Ω s = (⋃ i, C i) ∪ N ∧
      μHE[finrank ℝ E - 1] N = 0 ∧
      ∀ i, IsCompact (C i) ∧ C i ⊆ TauCeti.reducedBoundary volume Ω s ∧
        ∃ (U : Set E) (f : E → ℝ), IsOpen U ∧ C i ⊆ U ∧
          ContDiff ℝ 1 f ∧ C i ⊆ f ⁻¹' {0} ∧
          (∀ x ∈ C i, HasFDerivAt f (innerSL ℝ (TauCeti.outerNormal volume Ω s x)) x) ∧
          (∀ x ∈ U, fderiv ℝ f x ≠ 0) := by
  classical
  set R := TauCeti.reducedBoundary volume Ω s
  set νB := TauCeti.outerNormalBorel volume Ω s
  have hR_meas : MeasurableSet R := TauCeti.measurableSet_reducedBoundary_measurability
  have hνB_meas : Measurable νB := TauCeti.measurable_outerNormalBorel
  set q := NNReal.conjExponent (finrank ℝ E)
  have hp : NNReal.HolderConjugate (finrank ℝ E) q := .conjExponent (by exact_mod_cast hn)
  let C₀ : ℝ≥0 :=
    ((1 + 2) * finrank ℝ E * eLpNormLESNormFDerivOneConst (volume : Measure E) q) ^ finrank ℝ E
  let Cconst : ℝ≥0 := C₀ + 1
  have hC_pos : (0 : ℝ) < (Cconst : ℝ) := by
    have : (0 : ℝ≥0) < Cconst := add_pos_of_nonneg_of_pos zero_le zero_lt_one
    exact_mod_cast this
  -- Step 1: Compact exhaustion of `Ω` and rational-to-real uniform lower density sets `A k m`.
  obtain ⟨K₀, hK₀, hΩ_eq⟩ := exists_compact_exhaustion_opens Ω
  let A (k m : ℕ) : Set E :=
    (R ∩ K₀ k) ∩
      ⋂ (ρ : ℚ) (_ : (0 : ℝ) < ρ ∧ (ρ : ℝ) ≤ (m + 1 : ℝ)⁻¹),
        {x : E | ENNReal.ofReal ((ρ : ℝ) ^ finrank ℝ E) ≤ Cconst * volume (s ∩ ball x ρ) ∧
          ENNReal.ofReal ((ρ : ℝ) ^ finrank ℝ E) ≤ Cconst * volume (ball x ρ \ s)}
  have hA_meas (k m : ℕ) : MeasurableSet (A k m) := by
    refine (hR_meas.inter (hK₀ k).1.measurableSet).inter ?_
    refine MeasurableSet.iInter fun ρ ↦ MeasurableSet.iInter fun _ ↦ ?_
    have h1 : Measurable (fun x : E ↦ (Cconst : ℝ≥0∞) * volume (s ∩ ball x ρ)) :=
      measurable_const.mul (measurable_volume_inter_ball hs_meas ρ)
    have h2 : Measurable (fun x : E ↦ (Cconst : ℝ≥0∞) * volume (ball x ρ \ s)) := by
      have hdiff : (fun x : E ↦ (Cconst : ℝ≥0∞) * volume (ball x ρ \ s)) =
          fun x : E ↦ (Cconst : ℝ≥0∞) * volume (sᶜ ∩ ball x ρ) := by
        ext x; rw [Set.sdiff_eq, inter_comm]
      rw [hdiff]
      exact measurable_const.mul (measurable_volume_inter_ball hs_meas.compl ρ)
    exact (measurableSet_le measurable_const h1).inter (measurableSet_le measurable_const h2)
  have hA_sub (k m : ℕ) : A k m ⊆ R ∩ K₀ k := inter_subset_left
  have hA_real (k m : ℕ) {x : E} (hx : x ∈ A k m) {ρ : ℝ}
      (hρ : ρ ∈ Ioc (0 : ℝ) ((m + 1 : ℝ)⁻¹)) :
      ENNReal.ofReal (ρ ^ finrank ℝ E) ≤ Cconst * volume (s ∩ ball x ρ) ∧
        ENNReal.ofReal (ρ ^ finrank ℝ E) ≤ Cconst * volume (ball x ρ \ s) := by
    have hq_approx : ∀ n : ℕ, ∃ r : ℚ,
        max (ρ / 2) (ρ - (n + 1 : ℝ)⁻¹) < (r : ℝ) ∧ (r : ℝ) < ρ := fun n ↦
      exists_rat_btwn (max_lt (half_lt_self hρ.1) (sub_lt_self ρ (by positivity)))
    choose rq hrq_gt hrq_lt using hq_approx
    have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((rq n : ℝ) ^ finrank ℝ E))
        atTop (𝓝 (ENNReal.ofReal (ρ ^ finrank ℝ E))) := by
      have hsub_tend : Tendsto (fun n : ℕ ↦ ρ - (n + 1 : ℝ)⁻¹) atTop (𝓝 ρ) := by
        have h0 : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) := by
          simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        simpa using tendsto_const_nhds.sub h0
      have hrq_tend : Tendsto (fun n : ℕ ↦ (rq n : ℝ)) atTop (𝓝 ρ) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le hsub_tend tendsto_const_nhds
          (fun n ↦ (le_max_right _ _).trans (hrq_gt n).le) (fun n ↦ (hrq_lt n).le)
      exact ENNReal.tendsto_ofReal (hrq_tend.pow (finrank ℝ E))
    have hbound : ∀ n : ℕ,
        ENNReal.ofReal ((rq n : ℝ) ^ finrank ℝ E) ≤ Cconst * volume (s ∩ ball x ρ) ∧
        ENNReal.ofReal ((rq n : ℝ) ^ finrank ℝ E) ≤ Cconst * volume (ball x ρ \ s) := fun n ↦ by
      have hr_pos : (0 : ℝ) < rq n :=
        lt_of_lt_of_le (half_pos hρ.1) ((le_max_left _ _).trans (hrq_gt n).le)
      have hr_le : (rq n : ℝ) ≤ (m + 1 : ℝ)⁻¹ := (hrq_lt n).le.trans hρ.2
      have hmem := mem_iInter.mp (mem_iInter.mp hx.2 (rq n)) ⟨hr_pos, hr_le⟩
      have hball : ball x (rq n) ⊆ ball x ρ := ball_subset_ball (hrq_lt n).le
      exact ⟨hmem.1.trans (mul_le_mul_right (measure_mono (inter_subset_inter_right s hball)) _),
        hmem.2.trans (mul_le_mul_right (measure_mono (sdiff_subset_sdiff_left hball)) _)⟩
    exact ⟨le_of_tendsto htend (Eventually.of_forall fun n ↦ (hbound n).1),
      le_of_tendsto htend (Eventually.of_forall fun n ↦ (hbound n).2)⟩
  have hR_cov : R ⊆ ⋃ (k : ℕ) (m : ℕ), A k m := by
    intro x hx
    have hxΩ : x ∈ (Ω : Set E) := TauCeti.reducedBoundary_subset hx
    rw [hΩ_eq] at hxΩ
    obtain ⟨k, hxk⟩ := mem_iUnion.mp hxΩ
    have hlow1 := TauCeti.eventually_ofReal_pow_le_mul_measure_inter_ball hp hx one_lt_two
    have hlow2 := TauCeti.eventually_ofReal_pow_le_mul_measure_ball_sdiff hp hx one_lt_two
    obtain ⟨δ, hδ, hδ_ev⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hlow1.and hlow2)
    obtain ⟨m, hm⟩ := exists_nat_gt δ⁻¹
    have hm_lt : (m + 1 : ℝ)⁻¹ < δ := by
      have h1 : δ⁻¹ < (m + 1 : ℝ) := by linarith
      exact (inv_lt_comm₀ (show (0 : ℝ) < (m : ℝ) + 1 by positivity) hδ).mpr h1
    refine mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨m, ⟨hx, hxk⟩, ?_⟩⟩
    refine mem_iInter.mpr fun ρ ↦ mem_iInter.mpr fun hρ ↦ ?_
    obtain ⟨h1', h2'⟩ := hδ_ev ⟨hρ.1, hρ.2.trans_lt hm_lt⟩
    have hC_le : (((1 + 2) * finrank ℝ E *
        eLpNormLESNormFDerivOneConst (volume : Measure E) q : ℝ≥0) : ℝ≥0∞) ^ finrank ℝ E ≤
        Cconst := by
      rw [← ENNReal.coe_pow]
      exact ENNReal.coe_le_coe.mpr le_self_add
    exact ⟨h1'.trans (mul_le_mul_left hC_le _), h2'.trans (mul_le_mul_left hC_le _)⟩
  -- Step 2: Dyadic blow-up discrepancy functions `F j` and pointwise convergence to `0` on `R`.
  let F : ℕ → E → ℝ := fun j x ↦
    (volume ((((fun w ↦ x + (2 : ℝ)⁻¹ ^ j • w) ⁻¹' s) ∆
      {w : E | ⟪w, νB x⟫_ℝ < 0}) ∩ closedBall 0 2)).toReal
  have hF_meas (j : ℕ) : Measurable (F j) :=
    measurable_blowup_symmDiff_toReal hs_meas hνB_meas ((2 : ℝ)⁻¹ ^ j)
  have hF_tend {x : E} (hx : x ∈ R) : Tendsto (fun j ↦ F j x) atTop (𝓝 0) := by
    have hr_tend : Tendsto (fun j : ℕ ↦ (2 : ℝ)⁻¹ ^ j) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
        (Eventually.of_forall fun j ↦ show (0 : ℝ) < (2 : ℝ)⁻¹ ^ j by positivity)
    have hvol_tend := (TauCeti.tendsto_measure_preimage_add_smul_symmDiff_setOf_inner_lt_inter
      hn hx (isCompact_closedBall 0 2)).comp hr_tend
    have htoReal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hvol_tend
    have hνx : νB x = TauCeti.outerNormal volume Ω s x := TauCeti.outerNormalBorel_of_mem hx
    simpa [F, Function.comp_def, hνx] using htoReal
  -- Step 3: Egorov + Lusin extraction of compact sets `K k m l ⊆ A k m`.
  have hex_compact (k m l : ℕ) :
      ∃ K ⊆ A k m, IsCompact K ∧
        μHE[finrank ℝ E - 1] (A k m \ K) < ENNReal.ofReal ((l + 1 : ℝ)⁻¹) ∧
        ContinuousOn (TauCeti.outerNormal volume Ω s) K ∧
        TendstoUniformlyOn F (fun _ ↦ (0 : ℝ)) atTop K := by
    let μ : Measure E := μHE[finrank ℝ E - 1].restrict (A k m)
    have hA_fin : μHE[finrank ℝ E - 1] (A k m) < ∞ :=
      lt_of_le_of_lt (measure_mono (hA_sub k m))
        (TauCeti.euclideanHausdorffMeasure_reducedBoundary_inter_lt_top s (hK₀ k).1 (hK₀ k).2)
    have : IsFiniteMeasure μ := ⟨by simpa [μ] using hA_fin⟩
    let ε : ℝ := (l + 1 : ℝ)⁻¹
    have hε3_pos : 0 < ε / 3 := by positivity
    have hEgorov_ae : ∀ᵐ x ∂μ, Tendsto (fun j ↦ F j x) atTop (𝓝 ((fun _ ↦ (0 : ℝ)) x)) := by
      filter_upwards [ae_restrict_mem (hA_meas k m)] with x hx
      exact hF_tend (hA_sub k m hx).1
    obtain ⟨T₁, hT₁_meas, hT₁_le, hT₁_unif⟩ :=
      tendstoUniformlyOn_of_ae_tendsto' (μ := μ)
        (fun j ↦ (hF_meas j).stronglyMeasurable.aestronglyMeasurable) hEgorov_ae
        (ENNReal.ofReal_pos.mpr hε3_pos)
    obtain ⟨F₂, hF₂_sub, hF₂_closed, hF₂_lt, hF₂_cont⟩ :=
      hνB_meas.exists_isClosed_measure_sdiff_lt_continuousOn (μ := μ)
        (hA_meas k m).nullMeasurableSet (measure_ne_top μ _) (ENNReal.ofReal_pos.mpr hε3_pos).ne'
    have hF₂_diff_meas : MeasurableSet (F₂ \ T₁) := hF₂_closed.measurableSet.diff hT₁_meas
    obtain ⟨K, hK_sub, hK_closed, hK_lt⟩ :=
      hF₂_diff_meas.exists_isClosed_sdiff_lt (μ := μ) (measure_ne_top μ _)
        (ENNReal.ofReal_pos.mpr hε3_pos).ne'
    have hK_sub_A : K ⊆ A k m := hK_sub.trans (sdiff_subset.trans hF₂_sub)
    have hK_compact : IsCompact K :=
      (hK₀ k).1.of_isClosed_subset hK_closed
        (hK_sub_A.trans ((hA_sub k m).trans inter_subset_right))
    have hK_cont : ContinuousOn (TauCeti.outerNormal volume Ω s) K := by
      refine (hF₂_cont.mono (hK_sub.trans sdiff_subset)).congr fun x hx ↦ ?_
      exact (TauCeti.outerNormalBorel_of_mem (hA_sub k m (hK_sub_A hx)).1).symm
    have hK_unif : TendstoUniformlyOn F (fun _ ↦ (0 : ℝ)) atTop K :=
      hT₁_unif.mono (hK_sub.trans (fun _ hx ↦ hx.2))
    have hdiff_sub : A k m \ K ⊆ (A k m \ F₂) ∪ T₁ ∪ ((F₂ \ T₁) \ K) := by
      intro x ⟨hxA, hxK⟩
      by_cases hxF₂ : x ∈ F₂
      · by_cases hxT₁ : x ∈ T₁
        · exact Or.inl (Or.inr hxT₁)
        · exact Or.inr ⟨⟨hxF₂, hxT₁⟩, hxK⟩
      · exact Or.inl (Or.inl ⟨hxA, hxF₂⟩)
    have hμ_eq : μHE[finrank ℝ E - 1] (A k m \ K) = μ (A k m \ K) := by
      rw [Measure.restrict_apply ((hA_meas k m).diff hK_closed.measurableSet),
        inter_eq_left.mpr sdiff_subset]
    have hμ_lt : μ (A k m \ K) < ENNReal.ofReal ε := by
      have h1 : μ (A k m \ K) ≤ μ (A k m \ F₂) + μ T₁ + μ ((F₂ \ T₁) \ K) :=
        (measure_mono hdiff_sub).trans ((measure_union_le _ _).trans
          (add_le_add_left (measure_union_le _ _) _))
      have hsum : ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) =
          ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add hε3_pos.le hε3_pos.le,
          ← ENNReal.ofReal_add (by positivity) hε3_pos.le]
        congr 1; ring
      have hlt1 : μ (A k m \ F₂) + μ T₁ < ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) :=
        ENNReal.add_lt_add_of_lt_of_le (measure_ne_top μ T₁) hF₂_lt hT₁_le
      have hlt2 : μ (A k m \ F₂) + μ T₁ + μ ((F₂ \ T₁) \ K) <
          ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) :=
        ENNReal.add_lt_add hlt1 hK_lt
      exact lt_of_le_of_lt h1 (hsum ▸ hlt2)
    exact ⟨K, hK_sub_A, hK_compact, hμ_eq.symm ▸ hμ_lt, hK_cont, hK_unif⟩
  choose K hK_sub_A hK_compact hK_meas_lt hK_cont hK_unif using hex_compact
  -- Step 4: Whitney `C^1` zero-level extension on each compact piece `K k m l`.
  have hK_c1 (k m l : ℕ) :
      ∃ (U : Set E) (f : E → ℝ), IsOpen U ∧ K k m l ⊆ U ∧
        ContDiff ℝ 1 f ∧ K k m l ⊆ f ⁻¹' {0} ∧
        (∀ x ∈ K k m l, HasFDerivAt f (innerSL ℝ (TauCeti.outerNormal volume Ω s x)) x) ∧
        (∀ x ∈ U, fderiv ℝ f x ≠ 0) := by
    have hg_ne : ∀ x ∈ K k m l, TauCeti.outerNormal volume Ω s x ≠ 0 := fun x hx h0 ↦ by
      have hnorm := TauCeti.norm_outerNormal (hA_sub k m (hK_sub_A k m l hx)).1
      simp [h0] at hnorm
    have horth : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ K k m l, ∀ y ∈ K k m l, ‖y - x‖ < δ →
        |⟪TauCeti.outerNormal volume Ω s x, y - x⟫_ℝ| ≤ ε * ‖y - x‖ := by
      intro ε hε
      let ε' : ℝ := min (ε / 2) 1
      have hε'_pos : 0 < ε' := lt_min (half_pos hε) zero_lt_one
      have hε'_le1 : ε' ≤ 1 := min_le_right _ _
      have h2ε'_le : 2 * ε' ≤ ε := by linarith [min_le_left (ε / 2) 1]
      let η : ℝ := ε' ^ finrank ℝ E / ((Cconst : ℝ) * (2 : ℝ) ^ finrank ℝ E)
      have hη_pos : 0 < η := by positivity
      have hunif_ev := (Metric.tendstoUniformlyOn_iff.mp (hK_unif k m l)) η hη_pos
      obtain ⟨J, hJ⟩ := eventually_atTop.mp hunif_ev
      let δ : ℝ := min ((m + 1 : ℝ)⁻¹) ((2 : ℝ)⁻¹ ^ J)
      refine ⟨δ, lt_min (by positivity) (by positivity), fun x hx y hy hxy ↦ ?_⟩
      rcases eq_or_ne x y with rfl | hne
      · simp
      set r := ‖y - x‖
      have hr_pos : 0 < r := norm_sub_pos_iff.mpr hne.symm
      have hr_lt_m : r < (m + 1 : ℝ)⁻¹ := lt_of_lt_of_le hxy (min_le_left _ _)
      have hr_lt_J : r < (2 : ℝ)⁻¹ ^ J := lt_of_lt_of_le hxy (min_le_right _ _)
      have hεr_mem : ε' * r ∈ Ioc (0 : ℝ) ((m + 1 : ℝ)⁻¹) :=
        ⟨mul_pos hε'_pos hr_pos, by nlinarith⟩
      obtain ⟨hy_in, hy_out⟩ := hA_real k m (hK_sub_A k m l hy) hεr_mem
      obtain ⟨j, hjJ, hj_lt, hj_le⟩ := exists_dyadic_ge hr_pos hr_lt_J
      have hF_lt : F j x < η := by
        have hdist := hJ j hjJ x hx
        rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg ENNReal.toReal_nonneg] at hdist
        exact hdist
      have hvol_fin : volume ((((fun w ↦ x + (2 : ℝ)⁻¹ ^ j • w) ⁻¹' s) ∆
          {w : E | ⟪w, νB x⟫_ℝ < 0}) ∩ closedBall 0 2) ≠ ∞ :=
        ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono inter_subset_right)
      have hxR : x ∈ R := (hA_sub k m (hK_sub_A k m l hx)).1
      have hν_eq : νB x = TauCeti.outerNormal volume Ω s x := TauCeti.outerNormalBorel_of_mem hxR
      have hdyad : volume ((((fun w ↦ x + r • w) ⁻¹' s) ∆
          {w : E | ⟪w, TauCeti.outerNormal volume Ω s x⟫_ℝ < 0}) ∩ closedBall 0 2) ≤
          ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) * ENNReal.ofReal (F j x) := by
        rw [ENNReal.ofReal_toReal hvol_fin, hν_eq]
        exact volume_blowup_symmDiff_le_of_le hr_pos hj_le
          (by have : (2 : ℝ)⁻¹ ^ j = 2 * (2 : ℝ)⁻¹ ^ (j + 1) := by rw [pow_succ]; ring
              linarith)
      have hblow : (Cconst : ℝ≥0∞) * volume ((((fun w ↦ x + r • w) ⁻¹' s) ∆
          {w : E | ⟪w, TauCeti.outerNormal volume Ω s x⟫_ℝ < 0}) ∩ closedBall 0 2) <
          ENNReal.ofReal (ε' ^ finrank ℝ E) := by
        calc (Cconst : ℝ≥0∞) * volume ((((fun w ↦ x + r • w) ⁻¹' s) ∆
              {w : E | ⟪w, TauCeti.outerNormal volume Ω s x⟫_ℝ < 0}) ∩ closedBall 0 2)
            ≤ (Cconst : ℝ≥0∞) *
                (ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) * ENNReal.ofReal (F j x)) :=
              mul_le_mul_right hdyad _
          _ = ENNReal.ofReal ((Cconst : ℝ) * (2 : ℝ) ^ finrank ℝ E * F j x) := by
              rw [← ENNReal.ofReal_coe_nnreal, ← mul_assoc,
                ← ENNReal.ofReal_mul hC_pos.le, ← ENNReal.ofReal_mul (by positivity)]
          _ < ENNReal.ofReal (ε' ^ finrank ℝ E) := by
              apply (ENNReal.ofReal_lt_ofReal_iff (pow_pos hε'_pos _)).mpr
              have hden : 0 < (Cconst : ℝ) * (2 : ℝ) ^ finrank ℝ E := by positivity
              have := (lt_div_iff₀ hden).mp hF_lt
              linarith
      have hcone := abs_inner_sub_outerNormal_le_two_mul_eps_norm rfl hr_pos hε'_le1
        hy_in hy_out hblow hxR
      rw [real_inner_comm]
      exact hcone.trans (by nlinarith)
    obtain ⟨U, f, hU_open, hK_U, hf_c1, hf_zero, hf_fd, _, hf_ne⟩ :=
      Calculus.exists_contDiff_one_zero_level_of_compact (hK_compact k m l) (hK_cont k m l)
        hg_ne horth
    exact ⟨U, f, hU_open, hK_U, hf_c1, fun x hx ↦ hf_zero x hx, hf_fd, hf_ne⟩
  -- Step 5: Countable re-indexing of `{K k m l}` and `μHE[n - 1]`-nullity of the remainder `N`.
  let dec (i : ℕ) : ℕ × ℕ × ℕ :=
    ((Nat.unpair i).1, (Nat.unpair (Nat.unpair i).2).1, (Nat.unpair (Nat.unpair i).2).2)
  let C : ℕ → Set E := fun i ↦ K (dec i).1 (dec i).2.1 (dec i).2.2
  let N : Set E := R \ ⋃ i, C i
  have hC_sub_R : ∀ i, C i ⊆ R := fun i ↦
    (hK_sub_A _ _ _).trans ((hA_sub _ _).trans inter_subset_left)
  have hR_eq : R = (⋃ i, C i) ∪ N := by
    rw [union_sdiff_cancel (iUnion_subset hC_sub_R)]
  have hN_null : μHE[finrank ℝ E - 1] N = 0 := by
    have hN_sub : N ⊆ ⋃ (k : ℕ) (m : ℕ), A k m \ ⋃ l : ℕ, K k m l := by
      intro x ⟨hxR, hxC⟩
      rcases mem_iUnion.mp (hR_cov hxR) with ⟨k, hx⟩
      rcases mem_iUnion.mp hx with ⟨m, hxm⟩
      refine mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨m, hxm, fun hxl ↦ hxC ?_⟩⟩
      rcases mem_iUnion.mp hxl with ⟨l, hxl⟩
      let i : ℕ := Nat.pair k (Nat.pair m l)
      exact mem_iUnion.mpr ⟨i, by simpa [C, dec, i] using hxl⟩
    have hAm_null (k m : ℕ) : μHE[finrank ℝ E - 1] (A k m \ ⋃ l : ℕ, K k m l) = 0 := by
      refine le_antisymm ?_ zero_le
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      rw [zero_add]
      obtain ⟨l, hl⟩ := exists_nat_gt (ε : ℝ)⁻¹
      have hε_pos : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
      have hl_lt : (l + 1 : ℝ)⁻¹ < (ε : ℝ) := by
        have : (ε : ℝ)⁻¹ < (l + 1 : ℝ) := by linarith
        exact (inv_lt_comm₀ (show (0 : ℝ) < (l : ℝ) + 1 by positivity) hε_pos).mpr this
      have hsub : A k m \ ⋃ j : ℕ, K k m j ⊆ A k m \ K k m l :=
        sdiff_subset_sdiff_right (subset_iUnion (fun j ↦ K k m j) l)
      calc μHE[finrank ℝ E - 1] (A k m \ ⋃ j : ℕ, K k m j)
          ≤ μHE[finrank ℝ E - 1] (A k m \ K k m l) := measure_mono hsub
        _ ≤ ENNReal.ofReal ((l + 1 : ℝ)⁻¹) := (hK_meas_lt k m l).le
        _ ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal hl_lt.le
        _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
    exact measure_mono_null hN_sub
      (measure_iUnion_null fun k ↦ measure_iUnion_null fun m ↦ hAm_null k m)
  refine ⟨C, N, hR_eq, hN_null, fun i ↦ ⟨hK_compact _ _ _, hC_sub_R i, hK_c1 _ _ _⟩⟩

/-- **De Giorgi's $C^1$ Structure Theorem** (strong form with prescribed normal):
for any set `s` of locally finite perimeter on an open set `Ω` in a finite-dimensional real inner
product space `E` of dimension `≥ 1`, the reduced boundary decomposes as `(⋃ i, C i) ∪ N` with
`μHE[n - 1] N = 0`, where each `C i ⊆ ∂* s` is compact and lies in the regular zero-level set of
a globally `ContDiff ℝ 1` function `f` whose Fréchet derivative on `C i` is
`innerSL ℝ (TauCeti.outerNormal volume Ω s x)` and is nonvanishing on an open neighborhood
`U ⊇ C i`. -/
theorem deGiorgi_reducedBoundary_c1_structure_with_normal (h1 : 1 ≤ finrank ℝ E)
    {Ω : Opens E} {s : Set E} (hs : HasLocallyFinitePerimeterOn volume Ω s) :
    ∃ (C : ℕ → Set E) (N : Set E),
      TauCeti.reducedBoundary volume Ω s = (⋃ i, C i) ∪ N ∧
      μHE[finrank ℝ E - 1] N = 0 ∧
      ∀ i, IsCompact (C i) ∧ C i ⊆ TauCeti.reducedBoundary volume Ω s ∧
        ∃ (U : Set E) (f : E → ℝ), IsOpen U ∧ C i ⊆ U ∧
          ContDiff ℝ 1 f ∧ C i ⊆ f ⁻¹' {0} ∧
          (∀ x ∈ C i, HasFDerivAt f (innerSL ℝ (TauCeti.outerNormal volume Ω s x)) x) ∧
          (∀ x ∈ U, fderiv ℝ f x ≠ 0) := by
  rcases eq_or_lt_of_le h1 with h1eq | h2lt
  · exact deGiorgi_c1_structure_of_finrank_eq_one h1eq.symm Ω s
  · let s' : Set E := toMeasurable volume (s ∩ Ω)
    have hs'_meas : MeasurableSet s' := measurableSet_toMeasurable volume (s ∩ Ω)
    have hs'_ae_vol : s' =ᵐ[volume] s ∩ Ω :=
      (hs.nullMeasurableSet_inter).toMeasurable_ae_eq
    have hs'_ae : s' =ᵐ[volume.restrict Ω] s := by
      have h1' : s' =ᵐ[volume.restrict Ω] s ∩ Ω :=
        ae_restrict_of_ae hs'_ae_vol
      have h2' : (s ∩ Ω : Set E) =ᵐ[volume.restrict Ω] s := by
        filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx⟩⟩
      exact h1'.trans h2'
    have hR_eq : TauCeti.reducedBoundary volume Ω s' = TauCeti.reducedBoundary volume Ω s :=
      TauCeti.reducedBoundary_congr_ae hs'_ae
    have hν_eq : TauCeti.outerNormal volume Ω s' = TauCeti.outerNormal volume Ω s :=
      TauCeti.outerNormal_congr_ae hs'_ae
    simpa only [hR_eq, hν_eq] using
      deGiorgi_c1_structure_of_finrank_ge_two_measurable (by omega) (Ω := Ω) hs'_meas

/-- **De Giorgi's $C^1$ Structure Theorem** for the reduced boundary of a set of locally finite
perimeter in dimension `≥ 1`. -/
theorem deGiorgi_reducedBoundary_c1_structure (h1 : 1 ≤ finrank ℝ E)
    {Ω : Opens E} {s : Set E} (hs : HasLocallyFinitePerimeterOn volume Ω s) :
    ∃ (C : ℕ → Set E) (N : Set E),
      TauCeti.reducedBoundary volume Ω s = (⋃ i, C i) ∪ N ∧
      μHE[finrank ℝ E - 1] N = 0 ∧
      ∀ i, IsCompact (C i) ∧ C i ⊆ TauCeti.reducedBoundary volume Ω s ∧
        ∃ (U : Set E) (f : E → ℝ), IsOpen U ∧ C i ⊆ U ∧
          ContDiff ℝ 1 f ∧ C i ⊆ f ⁻¹' {0} ∧
          ∀ x ∈ U, fderiv ℝ f x ≠ 0 := by
  obtain ⟨C, N, hR, hN, hC⟩ := deGiorgi_reducedBoundary_c1_structure_with_normal h1 hs
  refine ⟨C, N, hR, hN, fun i ↦ ?_⟩
  obtain ⟨hcomp, hsub, U, f, hU, hCU, hfc1, hf0, _, hfne⟩ := hC i
  exact ⟨hcomp, hsub, U, f, hU, hCU, hfc1, hf0, hfne⟩

/-- **De Giorgi's $C^1$ Structure Theorem** specialized to sets of finite perimeter. -/
theorem deGiorgi_reducedBoundary_c1_structure_of_finitePerimeter (h1 : 1 ≤ finrank ℝ E)
    {Ω : Opens E} {s : Set E} (hs : HasFinitePerimeterOn volume Ω s) :
    ∃ (C : ℕ → Set E) (N : Set E),
      TauCeti.reducedBoundary volume Ω s = (⋃ i, C i) ∪ N ∧
      μHE[finrank ℝ E - 1] N = 0 ∧
      ∀ i, IsCompact (C i) ∧ C i ⊆ TauCeti.reducedBoundary volume Ω s ∧
        ∃ (U : Set E) (f : E → ℝ), IsOpen U ∧ C i ⊆ U ∧
          ContDiff ℝ 1 f ∧ C i ⊆ f ⁻¹' {0} ∧
          ∀ x ∈ U, fderiv ℝ f x ≠ 0 :=
  deGiorgi_reducedBoundary_c1_structure h1 hs.hasLocallyFinitePerimeterOn

end DeGiorgiStructure

/-! ### Unit ball and alternating interval examples -/

section Examples

/-- The unit open ball in `ℝ²` has finite perimeter, reduced boundary equal to the unit circle,
and density-`1 / 2` set equal to the unit circle. -/
theorem densitySet_half_ball_fin_two :
    HasFinitePerimeterOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))
        (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))
        (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = sphere 0 1 ∧
      densitySet (volume : Measure (EuclideanSpace ℝ (Fin 2)))
        (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (1 / 2) = sphere 0 1 := by
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hfp : HasFinitePerimeterOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))
      (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    hasFinitePerimeterOn_ball volume 0 zero_lt_one
  have hrb : TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))
      (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = sphere 0 1 :=
    TauCeti.reducedBoundary_ball (by omega) 0 zero_lt_one
  refine ⟨hfp, hrb, subset_antisymm ?_ ?_⟩
  · exact (densitySet_half_subset_essentialBoundary volume _).trans
      (TauCeti.essentialBoundary_subset_frontier.trans frontier_ball_subset_sphere)
  · rw [← hrb]
    exact (reducedBoundary_subset_densitySet_half_inter (by omega) ⊤ _).trans inter_subset_left

/-- The harmonic alternating intervals fail to have locally finite perimeter on `ℝ`. -/
theorem harmonicAlternatingIntervals_not_locallyFinitePerimeter :
    ¬ HasLocallyFinitePerimeterOn volume (⊤ : Opens ℝ) harmonicAlternatingIntervals :=
  not_hasLocallyFinitePerimeterOn_harmonicAlternatingIntervals

end Examples

end PaperLib.MeasureTheory
