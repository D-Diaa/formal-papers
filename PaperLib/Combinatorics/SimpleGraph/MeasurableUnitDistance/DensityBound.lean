module

public import PaperLib.Combinatorics.SimpleGraph.MeasurableUnitDistance.Defs

import PaperLib.Combinatorics.SimpleGraph.MeasurableUnitDistance.SincCertificate
import PaperLib.Combinatorics.SimpleGraph.MeasurableUnitDistance.SphereAutocorrelation
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Upper-Density Bounds and the Seven-Color Measurable Lower Bound in Dimension Three

This module establishes centered-cube upper-density bounds for Lebesgue-measurable
unit-distance-avoiding subsets of `EuclideanSpace ℝ (Fin d)` unconditionally in Lean under standard
axioms (`propext`, `Classical.choice`, `Quot.sound`), culminating in the three-dimensional
Fourier-analytic linear-programming density bound
`PaperLib.MeasureTheory.oliveiraFilho_vallentin_maxUnitAvoidingDensity_three`
(`maxUnitAvoidingDensity 3 ≤ 165609 / 1000000`, proved via the certified single-triple dual sinc
bound `maxUnitAvoidingDensity 3 ≤ 33 / 200`) and the seven-color measurable chromatic lower bound
`(7 : ℕ∞) ≤ measurableUnitChromaticNumber 3`.

1. **General dimension-`d ≥ 1` elementary upper bound**:
   shifting any unit-distance-avoiding set by a unit coordinate vector
   `EuclideanSpace.single ⟨0, hd⟩ 1` produces a disjoint copy inside a cube expanded by `1`,
   giving `PaperLib.MeasureTheory.upperCubeDensity_le_half_of_isIndepSet` and
   `PaperLib.MeasureTheory.maxUnitAvoidingDensity_le_half`.
2. **One-dimensional exact density, positive density in all dimensions `d ≥ 1`, and sharpness**:
   - `PaperLib.MeasureTheory.oneDimEvenFloorSet` (`{x | Even ⌊x 0⌋}`) is Borel measurable and
     unit-distance-avoiding with `upperCubeDensity oneDimEvenFloorSet = 1 / 2`, yielding
     `PaperLib.MeasureTheory.maxUnitAvoidingDensity_one : maxUnitAvoidingDensity 1 = 1 / 2`.
   - `PaperLib.MeasureTheory.periodicOpenBallPacking d`
     (`⋃ z : Fin d → ℤ, Metric.ball (2z) (1 / 2)`) is Borel measurable and unit-distance-avoiding
     with positive upper cube density for every `d ≥ 1`
     (`PaperLib.MeasureTheory.maxUnitAvoidingDensity_pos`) and exact density `π / 48` in `ℝ³`
     (`PaperLib.MeasureTheory.upperCubeDensity_periodicOpenBallPacking_three`).
   - `PaperLib.MeasureTheory.exists_measurableSet_not_isIndepSet_upperCubeDensity_eq_one` exhibits
     `Set.univ` as a Borel witness of upper density `1` when unit-distance avoidance is omitted.
3. **Conditional covering and coloring obstructions**:
   `PaperLib.MeasureTheory.not_exists_conull_indep_of_mul_lt_one` and
   `PaperLib.MeasureTheory.not_admitsLebesgueProperUnitColoring_of_mul_lt_one`.
4. **Unconditional three-dimensional density bound and seven-color lower bound**:
   combining `PaperLib.Real.threeDimDualSincKernel_nonneg`
   (`(17 / 200, 167 / 200, 16 / 200, 2 / 7)`) with
   `PaperLib.MeasureTheory.upperCubeDensity_le_of_dualSincCertificate_three` yields
   `maxUnitAvoidingDensity 3 ≤ 33 / 200 = 0.165 ≤ 165609 / 1000000`
   (`PaperLib.MeasureTheory.oliveiraFilho_vallentin_maxUnitAvoidingDensity_three`), implying
   `PaperLib.MeasureTheory.maxUnitAvoidingDensity_three_lt_one_sixth`,
   `PaperLib.MeasureTheory.not_exists_conull_indep_three_of_le_six`,
   `PaperLib.MeasureTheory.not_admitsLebesgueProperUnitColoring_three_of_le_six`, and
   `PaperLib.MeasureTheory.seven_le_measurableUnitChromaticNumber_three`.

## Main declarations

- `PaperLib.MeasureTheory.upperCubeDensity_le_half_of_isIndepSet`,
  `PaperLib.MeasureTheory.maxUnitAvoidingDensity_le_half`
- `PaperLib.MeasureTheory.oneDimEvenFloorSet`,
  `PaperLib.MeasureTheory.upperCubeDensity_oneDimEvenFloorSet`,
  `PaperLib.MeasureTheory.maxUnitAvoidingDensity_one`
- `PaperLib.MeasureTheory.periodicOpenBallPacking`,
  `PaperLib.MeasureTheory.upperCubeDensity_periodicOpenBallPacking_pos`,
  `PaperLib.MeasureTheory.upperCubeDensity_periodicOpenBallPacking_three`,
  `PaperLib.MeasureTheory.maxUnitAvoidingDensity_pos`,
  `PaperLib.MeasureTheory.exists_measurableSet_not_isIndepSet_upperCubeDensity_eq_one`
- `PaperLib.MeasureTheory.not_exists_conull_indep_of_mul_lt_one`,
  `PaperLib.MeasureTheory.not_admitsLebesgueProperUnitColoring_of_mul_lt_one`
- `PaperLib.MeasureTheory.oliveiraFilho_vallentin_maxUnitAvoidingDensity_three`
- `PaperLib.MeasureTheory.maxUnitAvoidingDensity_three_lt_one_sixth`,
  `PaperLib.MeasureTheory.not_exists_conull_indep_three_of_le_six`,
  `PaperLib.MeasureTheory.not_admitsLebesgueProperUnitColoring_three_of_le_six`,
  `PaperLib.MeasureTheory.seven_le_measurableUnitChromaticNumber_three`

## Formalization notes

None.

## References

- F. M. de Oliveira Filho and F. Vallentin (2010), *Fourier analysis, linear programming, and
  densities of distance avoiding sets in $\mathbb{R}^n$*, J. Eur. Math. Soc. 12, 1417–1428,
  Table 3.1.
-/

public section

open MeasureTheory
open scoped ENNReal Filter Function Topology

namespace PaperLib.MeasureTheory

/-! ### 1. General elementary upper bound `1 / 2` in every positive dimension -/

section GeneralUpperBound

private theorem cubeRatio_nonneg_of_pos {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d))) {L : ℝ}
    (hL : 0 ≤ L) :
    0 ≤ (volume (B ∩ centeredClosedCube d L)).toReal / (2 * L) ^ d :=
  div_nonneg ENNReal.toReal_nonneg (pow_nonneg (by positivity) d)

private theorem isCoboundedUnder_le_cubeRatio_local {d : ℕ}
    (B : Set (EuclideanSpace ℝ (Fin d))) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun L : ℝ ↦ (volume (B ∩ centeredClosedCube d L)).toReal / (2 * L) ^ d) :=
  Filter.IsCoboundedUnder.of_frequently_ge
    ((Filter.eventually_atTop.mpr ⟨0, fun _ hL ↦ cubeRatio_nonneg_of_pos B hL⟩).frequently)

private theorem isBoundedUnder_le_cubeRatio_local {d : ℕ}
    (B : Set (EuclideanSpace ℝ (Fin d))) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun L : ℝ ↦ (volume (B ∩ centeredClosedCube d L)).toReal / (2 * L) ^ d) :=
  ⟨1, Filter.eventually_map.mpr <| Filter.eventually_atTop.mpr ⟨1, fun L hL ↦ by
    have hpos : 0 < (2 * L) ^ d := pow_pos (by linarith) d
    dsimp only
    rw [div_le_one hpos]
    have hvol : volume (B ∩ centeredClosedCube d L) ≤ ENNReal.ofReal ((2 * L) ^ d) :=
      (measure_mono Set.inter_subset_right).trans (volume_centeredClosedCube (by linarith)).le
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol).trans_eq
      (ENNReal.toReal_ofReal hpos.le)⟩⟩

private theorem tendsto_add_one_div_self :
    Filter.Tendsto (fun L : ℝ ↦ (L + 1) / L) Filter.atTop (𝓝 (1 : ℝ)) := by
  have h1 : Filter.Tendsto (fun L : ℝ ↦ 1 + L⁻¹) Filter.atTop (𝓝 (1 + 0 : ℝ)) :=
    tendsto_const_nhds.add tendsto_inv_atTop_zero
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with L hL
  have hL0 : L ≠ 0 := by linarith
  field_simp

private theorem tendsto_sub_const_div_two_mul (c : ℝ) :
    Filter.Tendsto (fun L : ℝ ↦ (L - c) / (2 * L)) Filter.atTop (𝓝 (1 / 2 : ℝ)) := by
  have h1 : Filter.Tendsto (fun L : ℝ ↦ (1 / 2 : ℝ) - (c / 2) * L⁻¹)
      Filter.atTop (𝓝 ((1 / 2 : ℝ) - (c / 2) * 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
  rw [mul_zero, sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with L hL
  have hL0 : L ≠ 0 := by linarith
  field_simp

private theorem tendsto_add_const_div_two_mul (c : ℝ) :
    Filter.Tendsto (fun L : ℝ ↦ (L + c) / (2 * L)) Filter.atTop (𝓝 (1 / 2 : ℝ)) := by
  simpa [sub_neg_eq_add] using tendsto_sub_const_div_two_mul (-c)

/-- **Elementary upper bound in Lean with standard axioms**: for every positive dimension `d ≥ 1`,
every Lebesgue-measurable unit-distance-avoiding subset of `ℝ^d` has centered-cube upper density at
most `1 / 2`, obtained by shifting along a unit coordinate vector. -/
theorem upperCubeDensity_le_half_of_isIndepSet {d : ℕ} (hd : 1 ≤ d)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hmeas : NullMeasurableSet B volume)
    (hindep : (SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin d))).IsIndepSet B) :
    upperCubeDensity B ≤ 1 / 2 := by
  obtain ⟨M, hM_sub, hM_meas, hM_ae⟩ := hmeas.exists_measurable_subset_ae_eq
  have hM_indep : (SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin d))).IsIndepSet M :=
    hindep.mono hM_sub
  rw [upperCubeDensity_congr_ae hM_ae.symm]
  let j₀ : Fin d := ⟨0, hd⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j₀ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    simp [e₀]
  have he₀_coord : ∀ j : Fin d, -1 ≤ e₀ j ∧ e₀ j ≤ 1 := by
    intro j
    by_cases hj : j = j₀
    · simp [e₀, hj]
    · simp [e₀, hj]
  have hratio_le : ∀ᶠ L : ℝ in Filter.atTop,
      (volume (M ∩ centeredClosedCube d L)).toReal / (2 * L) ^ d ≤
        (1 / 2 : ℝ) * ((L + 1) / L) ^ d := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with L hL
    let S₁ : Set (EuclideanSpace ℝ (Fin d)) := M ∩ centeredClosedCube d L
    let S₂ : Set (EuclideanSpace ℝ (Fin d)) := (fun x ↦ x + (-e₀)) ⁻¹' S₁
    have hS₁_meas : MeasurableSet S₁ := hM_meas.inter (measurableSet_centeredClosedCube d L)
    have hS₂_meas : MeasurableSet S₂ :=
      (continuous_id.add continuous_const).measurable hS₁_meas
    have hdisj : Disjoint S₁ S₂ := by
      refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      have hdist : dist x (x + (-e₀)) = 1 := by
        rw [dist_eq_norm, sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg, norm_neg, he₀_norm]
      have hne : x ≠ x + (-e₀) := by
        intro heq
        rw [← heq, dist_self] at hdist
        exact zero_ne_one hdist
      exact hM_indep hx₁.1 hx₂.1 hne hdist
    have hsub₁ : S₁ ⊆ centeredClosedCube d (L + 1) := by
      intro x hx
      rw [mem_centeredClosedCube_iff]
      intro j
      have hxj := (mem_centeredClosedCube_iff.mp hx.2) j
      exact ⟨by linarith [hxj.1], by linarith [hxj.2]⟩
    have hsub₂ : S₂ ⊆ centeredClosedCube d (L + 1) := by
      intro x hx
      rw [mem_centeredClosedCube_iff]
      intro j
      have hcoord := (mem_centeredClosedCube_iff.mp hx.2) j
      have hxj : (x + (-e₀)) j = x j - e₀ j := by simp [sub_eq_add_neg]
      rw [hxj] at hcoord
      obtain ⟨he1, he2⟩ := he₀_coord j
      exact ⟨by linarith [hcoord.1], by linarith [hcoord.2]⟩
    have hvol₂ : volume S₂ = volume S₁ := measure_preimage_add_right volume (-e₀) S₁
    have hvol_union : volume S₁ + volume S₁ ≤ ENNReal.ofReal ((2 * (L + 1)) ^ d) := by
      calc
        volume S₁ + volume S₁ = volume S₁ + volume S₂ := by rw [hvol₂]
        _ = volume (S₁ ∪ S₂) := (measure_union hdisj hS₂_meas).symm
        _ ≤ volume (centeredClosedCube d (L + 1)) := measure_mono (Set.union_subset hsub₁ hsub₂)
        _ = ENNReal.ofReal ((2 * (L + 1)) ^ d) := volume_centeredClosedCube (by linarith)
    have hS₁_lt_top : volume S₁ < ⊤ :=
      (measure_mono Set.inter_subset_right).trans_lt <|
        by rw [volume_centeredClosedCube (by linarith)]; exact ENNReal.ofReal_lt_top
    have hreal_le : 2 * (volume S₁).toReal ≤ (2 * (L + 1)) ^ d := by
      have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_union
      rw [ENNReal.toReal_add hS₁_lt_top.ne hS₁_lt_top.ne, ← two_mul,
        ENNReal.toReal_ofReal (pow_nonneg (by linarith) d)] at hmono
      exact hmono
    have hLpos : 0 < (2 * L) ^ d := pow_pos (by linarith) d
    rw [div_le_iff₀ hLpos]
    calc
      (volume S₁).toReal = (2 * (volume S₁).toReal) / 2 := by ring
      _ ≤ (2 * (L + 1)) ^ d / 2 := div_le_div_of_nonneg_right hreal_le (by positivity)
      _ = (1 / 2 : ℝ) * ((L + 1) / L) ^ d * (2 * L) ^ d := by
        have : L ≠ 0 := by linarith
        rw [div_pow, mul_pow, mul_pow]
        field_simp
  have hlim : Filter.Tendsto (fun L : ℝ ↦ (1 / 2 : ℝ) * ((L + 1) / L) ^ d)
      Filter.atTop (𝓝 (1 / 2 : ℝ)) := by
    have h := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (tendsto_add_one_div_self.pow d)
    simpa only [one_pow, mul_one] using h
  rw [upperCubeDensity_def]
  refine le_of_le_of_eq ?_ hlim.limsup_eq
  exact Filter.limsup_le_limsup hratio_le (isCoboundedUnder_le_cubeRatio_local M)
    hlim.isBoundedUnder_le

/-- **Elementary universal density bound in Lean with standard axioms**: for every positive
dimension `d ≥ 1`, `maxUnitAvoidingDensity d ≤ 1 / 2`. -/
theorem maxUnitAvoidingDensity_le_half {d : ℕ} (hd : 1 ≤ d) :
    maxUnitAvoidingDensity d ≤ 1 / 2 := by
  rw [maxUnitAvoidingDensity_def]
  refine csSup_le ?_ ?_
  · exact ⟨0, ∅, MeasurableSet.empty.nullMeasurableSet, Set.pairwise_empty _,
      (upperCubeDensity_empty d).symm⟩
  · rintro r ⟨B, hmeas, hindep, rfl⟩
    exact upperCubeDensity_le_half_of_isIndepSet hd hmeas hindep

end GeneralUpperBound

/-! ### 2. Exact one-dimensional value `m_1(ℝ^1) = 1 / 2` -/

section OneDimensionalExact

/-- The periodic half-open strip union `{x ∈ ℝ¹ | Even ⌊x 0⌋}` of alternating unit intervals
`[2k, 2k + 1)`. -/
def oneDimEvenFloorSet : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | Even ⌊x 0⌋}

/-- Definitional expansion of `PaperLib.MeasureTheory.oneDimEvenFloorSet`. -/
theorem oneDimEvenFloorSet_def :
    oneDimEvenFloorSet = {x : EuclideanSpace ℝ (Fin 1) | Even ⌊x 0⌋} := by rfl

/-- Membership equivalence for `PaperLib.MeasureTheory.oneDimEvenFloorSet`. -/
@[simp, grind =]
theorem mem_oneDimEvenFloorSet_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ oneDimEvenFloorSet ↔ Even ⌊x 0⌋ := Iff.rfl

/-- `PaperLib.MeasureTheory.oneDimEvenFloorSet` is Borel measurable. -/
theorem measurableSet_oneDimEvenFloorSet : MeasurableSet oneDimEvenFloorSet := by
  have heq : oneDimEvenFloorSet =
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ ⌊x 0⌋) ⁻¹' {z : ℤ | Even z} := rfl
  rw [heq]
  exact MeasurableSet.preimage (MeasurableSet.of_discrete)
    (Int.measurable_floor.comp (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable)

/-- `PaperLib.MeasureTheory.oneDimEvenFloorSet` is unit-distance-avoiding in `ℝ¹`. -/
theorem isIndepSet_unitDistGraph_oneDimEvenFloorSet :
    (SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin 1))).IsIndepSet oneDimEvenFloorSet := by
  intro x hx y hy _ hdist
  rw [SimpleGraph.unitDistGraph_adj] at hdist
  have hdist_eq : |x 0 - y 0| = 1 := by
    have hnorm : dist x y = |x 0 - y 0| := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    rwa [hnorm] at hdist
  rw [abs_eq (by positivity)] at hdist_eq
  rcases hx with ⟨a, ha⟩
  rcases hy with ⟨b, hb⟩
  rcases hdist_eq with hsub | hsub
  · have hyx : y 0 = x 0 - 1 := by linarith
    rw [hyx, Int.floor_sub_one] at hb
    omega
  · have hyx : y 0 = x 0 + 1 := by linarith
    rw [hyx, Int.floor_add_one] at hb
    omega

private theorem volume_oneDimStrip (a b : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ico a b} = ENNReal.ofReal (b - a) := by
  have heq : {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ico a b} =
      (@WithLp.ofLp 2 (Fin 1 → ℝ)) ⁻¹' (Set.univ.pi fun _ : Fin 1 ↦ Set.Ico a b) := by
    ext x
    constructor
    · intro hx i _
      rw [Fin.eq_zero i]
      exact hx
    · intro hx
      exact hx 0 trivial
  rw [heq, (PiLp.volume_preserving_ofLp (Fin 1)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet,
    volume_pi_pi, Fin.prod_univ_one, Real.volume_Ico]

/-- Exact centered-cube upper density of `PaperLib.MeasureTheory.oneDimEvenFloorSet` in `ℝ¹`:
`1 / 2`. -/
theorem upperCubeDensity_oneDimEvenFloorSet :
    upperCubeDensity oneDimEvenFloorSet = 1 / 2 := by
  refine le_antisymm
    (upperCubeDensity_le_half_of_isIndepSet (le_refl 1)
      measurableSet_oneDimEvenFloorSet.nullMeasurableSet
      isIndepSet_unitDistGraph_oneDimEvenFloorSet) ?_
  let strip : ℤ → Set (EuclideanSpace ℝ (Fin 1)) :=
    fun k ↦ {x | x 0 ∈ Set.Ico (2 * (k : ℝ)) (2 * (k : ℝ) + 1)}
  have hstrip_meas : ∀ k : ℤ, MeasurableSet (strip k) := fun k ↦
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable measurableSet_Ico
  have hstrip_disj : Pairwise (Disjoint on strip) := by
    intro k₁ k₂ hne
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    have h1 : ⌊x 0⌋ = 2 * k₁ := Int.floor_eq_iff.mpr ⟨by exact_mod_cast hx₁.1,
      by exact_mod_cast hx₁.2⟩
    have h2 : ⌊x 0⌋ = 2 * k₂ := Int.floor_eq_iff.mpr ⟨by exact_mod_cast hx₂.1,
      by exact_mod_cast hx₂.2⟩
    omega
  have hstrip_sub : ∀ k : ℤ, strip k ⊆ oneDimEvenFloorSet := fun k x hx ↦ by
    have hfl : ⌊x 0⌋ = 2 * k := Int.floor_eq_iff.mpr ⟨by exact_mod_cast hx.1,
      by exact_mod_cast hx.2⟩
    rw [mem_oneDimEvenFloorSet_iff, hfl]
    exact ⟨k, by ring⟩
  have hstrip_vol : ∀ k : ℤ, volume (strip k) = 1 := fun k ↦ by
    rw [volume_oneDimStrip (2 * (k : ℝ)) (2 * (k : ℝ) + 1)]
    norm_num
  have hratio_ge : ∀ᶠ L : ℝ in Filter.atTop,
      (L - 2) / (2 * L) ≤
        (volume (oneDimEvenFloorSet ∩ centeredClosedCube 1 L)).toReal / (2 * L) ^ 1 := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with L hL
    let m : ℕ := ⌊L / 2⌋₊
    let I : Finset ℤ := Finset.Ico (-(m : ℤ)) (m : ℤ)
    let U : Set (EuclideanSpace ℝ (Fin 1)) := ⋃ k ∈ I, strip k
    have hm_le : (m : ℝ) ≤ L / 2 := Nat.floor_le (by positivity)
    have hU_sub : U ⊆ oneDimEvenFloorSet ∩ centeredClosedCube 1 L := by
      rintro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨k, hkI, hxk⟩
      refine ⟨hstrip_sub k hxk, mem_centeredClosedCube_iff.mpr fun j ↦ ?_⟩
      rw [Fin.eq_zero j]
      have hk_ge : -(m : ℤ) ≤ k := (Finset.mem_Ico.mp hkI).1
      have hk_lt : k < (m : ℤ) := (Finset.mem_Ico.mp hkI).2
      have hk_geR : -(m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
      have hk_leR : (k : ℝ) ≤ (m : ℝ) - 1 := by
        have hlt : k ≤ (m : ℤ) - 1 := by omega
        exact_mod_cast hlt
      exact ⟨by linarith [hxk.1], by linarith [hxk.2]⟩
    have hI_card : I.card = 2 * m := by
      simp only [I, Int.card_Ico]
      omega
    have hvol_U : volume U = ((2 * m : ℕ) : ℝ≥0∞) := by
      rw [measure_biUnion_finset (fun k₁ _ k₂ _ hne ↦ hstrip_disj hne) fun k _ ↦ hstrip_meas k]
      simp [hstrip_vol, hI_card]
    have hvol_le : volume U ≤ volume (oneDimEvenFloorSet ∩ centeredClosedCube 1 L) :=
      measure_mono hU_sub
    have hfin : volume (oneDimEvenFloorSet ∩ centeredClosedCube 1 L) < ⊤ :=
      (measure_mono Set.inter_subset_right).trans_lt <|
        by rw [volume_centeredClosedCube (by linarith)]; exact ENNReal.ofReal_lt_top
    have hreal_ge :
        (2 * m : ℝ) ≤ (volume (oneDimEvenFloorSet ∩ centeredClosedCube 1 L)).toReal := by
      have hm := ENNReal.toReal_mono hfin.ne hvol_le
      rw [hvol_U, ENNReal.toReal_natCast] at hm
      exact_mod_cast hm
    have hm_gt : L / 2 - 1 < (m : ℝ) := by linarith [Nat.lt_floor_add_one (L / 2)]
    have hLpos : 0 < 2 * L := by linarith
    rw [pow_one]
    exact div_le_div_of_nonneg_right (by linarith) hLpos.le
  have hlim : Filter.Tendsto (fun L : ℝ ↦ (L - 2) / (2 * L)) Filter.atTop (𝓝 (1 / 2 : ℝ)) :=
    tendsto_sub_const_div_two_mul 2
  rw [upperCubeDensity_def]
  refine le_of_eq_of_le hlim.limsup_eq.symm ?_
  exact Filter.limsup_le_limsup hratio_ge hlim.isCoboundedUnder_le
    (isBoundedUnder_le_cubeRatio_local oneDimEvenFloorSet)

/-- **Exact one-dimensional maximum unit-avoiding density in Lean with standard axioms**:
`maxUnitAvoidingDensity 1 = 1 / 2`. -/
@[simp, grind =]
theorem maxUnitAvoidingDensity_one : maxUnitAvoidingDensity 1 = 1 / 2 :=
  le_antisymm (maxUnitAvoidingDensity_le_half (le_refl 1))
    (upperCubeDensity_oneDimEvenFloorSet ▸
      upperCubeDensity_le_maxUnitAvoidingDensity measurableSet_oneDimEvenFloorSet.nullMeasurableSet
        isIndepSet_unitDistGraph_oneDimEvenFloorSet)

end OneDimensionalExact

/-! ### 3. Periodic open-ball packing, positive density, and hypothesis sharpness -/

section PositiveDensityAndSharpness

private noncomputable def twiceIntCenter (d : ℕ) (z : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j ↦ 2 * (z j : ℝ))

private theorem two_le_dist_twiceIntCenter {d : ℕ} {z z' : Fin d → ℤ} (hne : z ≠ z') :
    2 ≤ dist (twiceIntCenter d z) (twiceIntCenter d z') := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  have hdiff_ne : z j - z' j ≠ 0 := sub_ne_zero.mpr hj
  have habs_int : (1 : ℤ) ≤ |z j - z' j| := Int.one_le_abs hdiff_ne
  have habs_real : (1 : ℝ) ≤ |(z j : ℝ) - (z' j : ℝ)| := by exact_mod_cast habs_int
  have hcoord : 2 ≤ ‖(twiceIntCenter d z - twiceIntCenter d z') j‖ := by
    have heq : (twiceIntCenter d z - twiceIntCenter d z') j =
        2 * ((z j : ℝ) - (z' j : ℝ)) := by
      simp [twiceIntCenter, mul_sub]
    rw [heq, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  exact hcoord.trans (by
    rw [dist_eq_norm]
    simpa [Real.norm_eq_abs] using
      PiLp.norm_apply_le (twiceIntCenter d z - twiceIntCenter d z') j)

/-- The `2ℤ^d`-periodic open-ball packing `⋃ z : Fin d → ℤ, B(2z, 1/2)` in `ℝ^d`. -/
noncomputable def periodicOpenBallPacking (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ z : Fin d → ℤ, Metric.ball (WithLp.toLp 2 fun j ↦ 2 * (z j : ℝ)) (1 / 2)

/-- Definitional expansion of `PaperLib.MeasureTheory.periodicOpenBallPacking`. -/
theorem periodicOpenBallPacking_def (d : ℕ) :
    periodicOpenBallPacking d =
      ⋃ z : Fin d → ℤ, Metric.ball (WithLp.toLp 2 fun j ↦ 2 * (z j : ℝ)) (1 / 2) := by rfl

/-- Membership equivalence for `PaperLib.MeasureTheory.periodicOpenBallPacking`. -/
@[grind =]
theorem mem_periodicOpenBallPacking_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ periodicOpenBallPacking d ↔
      ∃ z : Fin d → ℤ, x ∈ Metric.ball (WithLp.toLp 2 fun j ↦ 2 * (z j : ℝ)) (1 / 2) :=
  Set.mem_iUnion

/-- `PaperLib.MeasureTheory.periodicOpenBallPacking d` is Borel measurable in every dimension
`d`. -/
theorem measurableSet_periodicOpenBallPacking (d : ℕ) :
    MeasurableSet (periodicOpenBallPacking d) :=
  MeasurableSet.iUnion fun _ ↦ measurableSet_ball

/-- `PaperLib.MeasureTheory.periodicOpenBallPacking d` is unit-distance-avoiding in every
dimension `d`. -/
theorem isIndepSet_unitDistGraph_periodicOpenBallPacking (d : ℕ) :
    (SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin d))).IsIndepSet
      (periodicOpenBallPacking d) := by
  intro x hx y hy _ hdist
  rw [SimpleGraph.unitDistGraph_adj] at hdist
  rcases mem_periodicOpenBallPacking_iff.mp hx with ⟨z, hxz⟩
  rcases mem_periodicOpenBallPacking_iff.mp hy with ⟨z', hyz'⟩
  change x ∈ Metric.ball (twiceIntCenter d z) (1 / 2) at hxz
  change y ∈ Metric.ball (twiceIntCenter d z') (1 / 2) at hyz'
  rw [Metric.mem_ball] at hxz hyz'
  by_cases heq : z = z'
  · subst heq
    have hlt : dist x y < 1 := by
      calc
        dist x y ≤ dist x (twiceIntCenter d z) + dist (twiceIntCenter d z) y := dist_triangle _ _ _
        _ = dist x (twiceIntCenter d z) + dist y (twiceIntCenter d z) := by rw [dist_comm y _]
        _ < 1 / 2 + 1 / 2 := add_lt_add hxz hyz'
        _ = 1 := by norm_num
    exact hlt.ne hdist
  · have hcc : 2 ≤ dist (twiceIntCenter d z) (twiceIntCenter d z') :=
      two_le_dist_twiceIntCenter heq
    have htri1 : dist (twiceIntCenter d z) (twiceIntCenter d z') ≤
        dist (twiceIntCenter d z) x + dist x (twiceIntCenter d z') := dist_triangle _ _ _
    have htri2 : dist x (twiceIntCenter d z') ≤ dist x y + dist y (twiceIntCenter d z') :=
      dist_triangle _ _ _
    have hcomm : dist (twiceIntCenter d z) x = dist x (twiceIntCenter d z) := dist_comm _ _
    have hlt : 1 < dist x y := by linarith
    exact hlt.ne' hdist

private theorem pairwiseDisjoint_twiceIntBall (d : ℕ) :
    Pairwise (Disjoint on fun z : Fin d → ℤ ↦ Metric.ball (twiceIntCenter d z) (1 / 2)) := by
  intro z z' hne
  refine Set.disjoint_left.mpr fun x hx hx' ↦ ?_
  rw [Metric.mem_ball] at hx hx'
  have hcc : 2 ≤ dist (twiceIntCenter d z) (twiceIntCenter d z') :=
    two_le_dist_twiceIntCenter hne
  have hlt : dist (twiceIntCenter d z) (twiceIntCenter d z') < 1 := by
    calc
      dist (twiceIntCenter d z) (twiceIntCenter d z')
          ≤ dist (twiceIntCenter d z) x + dist x (twiceIntCenter d z') := dist_triangle _ _ _
      _ = dist x (twiceIntCenter d z) + dist x (twiceIntCenter d z') := by rw [dist_comm _ x]
      _ < 1 / 2 + 1 / 2 := add_lt_add hx hx'
      _ = 1 := by norm_num
  linarith

private theorem twiceIntBall_volume_formula {d : ℕ} (hd : 1 ≤ d) (z : Fin d → ℤ) :
    volume (Metric.ball (twiceIntCenter d z) (1 / 2)) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ d * (√Real.pi ^ d / Real.Gamma (d / 2 + 1))) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  rw [EuclideanSpace.volume_ball (Fin d) (twiceIntCenter d z) (1 / 2), Fintype.card_fin,
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]

private theorem twiceIntBall_volume_pos (d : ℕ) :
    0 < (1 / 2 : ℝ) ^ d * (√Real.pi ^ d / Real.Gamma (d / 2 + 1)) := by
  have : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  positivity

private theorem abs_coord_sub_lt_of_mem_twiceIntBall {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    {z : Fin d → ℤ} (hx : x ∈ Metric.ball (twiceIntCenter d z) (1 / 2)) (j : Fin d) :
    |x j - 2 * (z j : ℝ)| < 1 / 2 := by
  have hle : |x j - 2 * (z j : ℝ)| ≤ dist x (twiceIntCenter d z) := by
    rw [dist_eq_norm]
    simpa [twiceIntCenter, Real.norm_eq_abs] using PiLp.norm_apply_le (x - twiceIntCenter d z) j
  exact hle.trans_lt (Metric.mem_ball.mp hx)

private theorem lowerBound_upperCubeDensity_periodicOpenBallPacking {d : ℕ} (hd : 1 ≤ d) :
    (1 / 2 : ℝ) ^ d * ((1 / 2 : ℝ) ^ d * (√Real.pi ^ d / Real.Gamma (d / 2 + 1))) ≤
      upperCubeDensity (periodicOpenBallPacking d) := by
  let v : ℝ := (1 / 2 : ℝ) ^ d * (√Real.pi ^ d / Real.Gamma (d / 2 + 1))
  have hv_pos : 0 < v := twiceIntBall_volume_pos d
  have hratio_ge : ∀ᶠ L : ℝ in Filter.atTop,
      ((L - 3) / (2 * L)) ^ d * v ≤
        (volume (periodicOpenBallPacking d ∩ centeredClosedCube d L)).toReal / (2 * L) ^ d := by
    filter_upwards [Filter.eventually_ge_atTop (3 : ℝ)] with L hL
    let m : ℕ := ⌊(L - 1) / 2⌋₊
    let F : Finset (Fin d → ℤ) :=
      Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (-(m : ℤ)) (m : ℤ)
    let U : Set (EuclideanSpace ℝ (Fin d)) :=
      ⋃ z ∈ F, Metric.ball (twiceIntCenter d z) (1 / 2)
    have hm_le : (m : ℝ) ≤ (L - 1) / 2 := Nat.floor_le (by linarith)
    have hU_sub : U ⊆ periodicOpenBallPacking d ∩ centeredClosedCube d L := by
      intro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨z, hzF, hxz⟩
      refine ⟨mem_periodicOpenBallPacking_iff.mpr ⟨z, hxz⟩,
        mem_centeredClosedCube_iff.mpr fun j ↦ ?_⟩
      have hcoord := abs_coord_sub_lt_of_mem_twiceIntBall hxz j
      have hzI := Fintype.mem_piFinset.mp hzF j
      have hz_ge : -(m : ℝ) ≤ (z j : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hzI).1
      have hz_le : (z j : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hzI).2.le
      rw [abs_sub_lt_iff] at hcoord
      exact ⟨by linarith [hcoord.2], by linarith [hcoord.1]⟩
    have hF_card : F.card = (2 * m) ^ d := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      simp only [Int.card_Ico]
      omega
    have hvol_U : volume U = ENNReal.ofReal ((2 * (m : ℝ)) ^ d * v) := by
      rw [measure_biUnion_finset (fun z₁ _ z₂ _ hne ↦ pairwiseDisjoint_twiceIntBall d hne)
        fun _ _ ↦ measurableSet_ball]
      simp_rw [twiceIntBall_volume_formula hd]
      rw [Finset.sum_const, hF_card, nsmul_eq_mul, ← ENNReal.ofReal_natCast, Nat.cast_pow,
        Nat.cast_mul, Nat.cast_ofNat, ← ENNReal.ofReal_mul (by positivity)]
    have hvol_le : volume U ≤ volume (periodicOpenBallPacking d ∩ centeredClosedCube d L) :=
      measure_mono hU_sub
    have hfin : volume (periodicOpenBallPacking d ∩ centeredClosedCube d L) < ⊤ :=
      (measure_mono Set.inter_subset_right).trans_lt <|
        by rw [volume_centeredClosedCube (by linarith)]; exact ENNReal.ofReal_lt_top
    have hreal_ge : (2 * (m : ℝ)) ^ d * v ≤
        (volume (periodicOpenBallPacking d ∩ centeredClosedCube d L)).toReal := by
      have hm := ENNReal.toReal_mono hfin.ne hvol_le
      rwa [hvol_U, ENNReal.toReal_ofReal (by positivity)] at hm
    have hm_gt : (L - 3) / 2 < (m : ℝ) := by
      have h1 := Nat.lt_floor_add_one ((L - 1) / 2)
      change (L - 1) / 2 < (m : ℝ) + 1 at h1
      linarith
    have hpow_le : (L - 3) ^ d ≤ (2 * (m : ℝ)) ^ d :=
      pow_le_pow_left₀ (by linarith) (by linarith) d
    have hLpos : 0 < (2 * L) ^ d := pow_pos (by linarith) d
    rw [div_pow, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hpow_le hv_pos.le).trans hreal_ge) hLpos.le
  have hlim : Filter.Tendsto (fun L : ℝ ↦ ((L - 3) / (2 * L)) ^ d * v)
      Filter.atTop (𝓝 ((1 / 2 : ℝ) ^ d * v)) :=
    ((tendsto_sub_const_div_two_mul 3).pow d).mul tendsto_const_nhds
  rw [upperCubeDensity_def]
  refine le_of_eq_of_le hlim.limsup_eq.symm ?_
  exact Filter.limsup_le_limsup hratio_ge hlim.isCoboundedUnder_le
    (isBoundedUnder_le_cubeRatio_local (periodicOpenBallPacking d))

/-- Positivity of the centered-cube upper density of
`PaperLib.MeasureTheory.periodicOpenBallPacking d` for every positive dimension `d ≥ 1`. -/
theorem upperCubeDensity_periodicOpenBallPacking_pos {d : ℕ} (hd : 1 ≤ d) :
    0 < upperCubeDensity (periodicOpenBallPacking d) :=
  lt_of_lt_of_le (mul_pos (pow_pos (by norm_num) d) (twiceIntBall_volume_pos d))
    (lowerBound_upperCubeDensity_periodicOpenBallPacking hd)

/-- **Exact 3D periodic open-ball packing density in Lean with standard axioms**:
`upperCubeDensity (periodicOpenBallPacking 3) = Real.pi / 48`. -/
theorem upperCubeDensity_periodicOpenBallPacking_three :
    upperCubeDensity (periodicOpenBallPacking 3) = Real.pi / 48 := by
  have hvol_three : (1 / 2 : ℝ) ^ 3 * (√Real.pi ^ 3 / Real.Gamma ((3 : ℕ) / 2 + 1)) =
      Real.pi / 6 := by
    have h1 := twiceIntBall_volume_formula (d := 3) (by decide) 0
    have h2 : volume (Metric.ball (twiceIntCenter 3 0) (1 / 2)) =
        ENNReal.ofReal (Real.pi / 6) := by
      rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    rw [h1] at h2
    have hle := congrArg ENNReal.toReal h2
    rwa [ENNReal.toReal_ofReal (twiceIntBall_volume_pos 3).le,
      ENNReal.toReal_ofReal (by positivity)] at hle
  refine le_antisymm ?_ ?_
  · have hratio_le : ∀ᶠ L : ℝ in Filter.atTop,
        (volume (periodicOpenBallPacking 3 ∩ centeredClosedCube 3 L)).toReal / (2 * L) ^ 3 ≤
          ((L + 3) / (2 * L)) ^ 3 * (Real.pi / 6) := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with L hL
      let m : ℕ := ⌊(L + 1) / 2⌋₊
      let F : Finset (Fin 3 → ℤ) :=
        Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-(m : ℤ)) (m : ℤ)
      let U : Set (EuclideanSpace ℝ (Fin 3)) :=
        ⋃ z ∈ F, Metric.ball (twiceIntCenter 3 z) (1 / 2)
      have hsub : periodicOpenBallPacking 3 ∩ centeredClosedCube 3 L ⊆ U := by
        rintro x ⟨hxP, hxQ⟩
        rcases mem_periodicOpenBallPacking_iff.mp hxP with ⟨z, hxz⟩
        refine Set.mem_iUnion₂.mpr ⟨z, Fintype.mem_piFinset.mpr fun j ↦ ?_, hxz⟩
        have hcoord := abs_coord_sub_lt_of_mem_twiceIntBall hxz j
        have hxQ_j := (mem_centeredClosedCube_iff.mp hxQ) j
        rw [abs_sub_lt_iff] at hcoord
        have hm_gt : (L + 1) / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one ((L + 1) / 2)
        have hz_lt_int : z j < (m : ℤ) + 1 := by
          exact_mod_cast (by linarith [hcoord.1, hxQ_j.2] : (z j : ℝ) < (m : ℝ) + 1)
        have hz_gt_int : -((m : ℤ) + 1) < z j := by
          exact_mod_cast (by linarith [hcoord.2, hxQ_j.1] : -((m : ℝ) + 1) < (z j : ℝ))
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hF_card : F.card = (2 * m + 1) ^ 3 := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        congr 1
        simp only [Int.card_Icc]
        omega
      have hvol_U : volume U = ENNReal.ofReal (((2 * (m : ℝ) + 1) ^ 3) * (Real.pi / 6)) := by
        rw [measure_biUnion_finset (fun z₁ _ z₂ _ hne ↦ pairwiseDisjoint_twiceIntBall 3 hne)
          fun _ _ ↦ measurableSet_ball]
        simp_rw [twiceIntBall_volume_formula (d := 3) (by decide), hvol_three]
        rw [Finset.sum_const, hF_card, nsmul_eq_mul, ← ENNReal.ofReal_natCast, Nat.cast_pow,
          Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
          ← ENNReal.ofReal_mul (by positivity)]
      have hvol_le : volume (periodicOpenBallPacking 3 ∩ centeredClosedCube 3 L) ≤ volume U :=
        measure_mono hsub
      have hreal_le : (volume (periodicOpenBallPacking 3 ∩ centeredClosedCube 3 L)).toReal ≤
          (2 * (m : ℝ) + 1) ^ 3 * (Real.pi / 6) := by
        have hm := ENNReal.toReal_mono (hvol_U ▸ ENNReal.ofReal_ne_top) hvol_le
        rwa [hvol_U, ENNReal.toReal_ofReal (by positivity)] at hm
      have hm_le : (m : ℝ) ≤ (L + 1) / 2 := Nat.floor_le (by linarith)
      have hpow_le : (2 * (m : ℝ) + 1) ^ 3 ≤ (L + 3) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 3
      have hLpos : 0 < (2 * L) ^ 3 := pow_pos (by linarith) 3
      rw [div_pow, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (hreal_le.trans (mul_le_mul_of_nonneg_right hpow_le (by positivity))) hLpos.le
    have hlim : Filter.Tendsto (fun L : ℝ ↦ ((L + 3) / (2 * L)) ^ 3 * (Real.pi / 6))
        Filter.atTop (𝓝 ((1 / 2 : ℝ) ^ 3 * (Real.pi / 6))) :=
      ((tendsto_add_const_div_two_mul 3).pow 3).mul tendsto_const_nhds
    have hlim' : Filter.Tendsto (fun L : ℝ ↦ ((L + 3) / (2 * L)) ^ 3 * (Real.pi / 6))
        Filter.atTop (𝓝 (Real.pi / 48)) := by
      convert hlim using 2
      ring
    rw [upperCubeDensity_def]
    refine le_of_le_of_eq ?_ hlim'.limsup_eq
    exact Filter.limsup_le_limsup hratio_le
      (isCoboundedUnder_le_cubeRatio_local (periodicOpenBallPacking 3))
      hlim'.isBoundedUnder_le
  · have hlb := lowerBound_upperCubeDensity_periodicOpenBallPacking (d := 3) (by decide)
    rw [hvol_three] at hlb
    linarith

/-- **Positivity base case in Lean with standard axioms**: `0 < maxUnitAvoidingDensity d` for every
positive dimension `d ≥ 1` (and in particular `0 < maxUnitAvoidingDensity 3`). -/
theorem maxUnitAvoidingDensity_pos {d : ℕ} (hd : 1 ≤ d) :
    0 < maxUnitAvoidingDensity d :=
  lt_of_lt_of_le (upperCubeDensity_periodicOpenBallPacking_pos hd)
    (upperCubeDensity_le_maxUnitAvoidingDensity
      (measurableSet_periodicOpenBallPacking d).nullMeasurableSet
      (isIndepSet_unitDistGraph_periodicOpenBallPacking d))

/-- **Hypothesis-sharpness witness in Lean with standard axioms**: omitting unit-distance avoidance
allows Borel sets of centered-cube upper density `1` (namely `Set.univ`) in every positive
dimension `d ≥ 1`. -/
theorem exists_measurableSet_not_isIndepSet_upperCubeDensity_eq_one {d : ℕ} (hd : 1 ≤ d) :
    ∃ B : Set (EuclideanSpace ℝ (Fin d)),
      MeasurableSet B ∧
      ¬(SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin d))).IsIndepSet B ∧
      upperCubeDensity B = 1 := by
  refine ⟨Set.univ, MeasurableSet.univ, ?_, upperCubeDensity_univ d⟩
  intro hindep
  let j₀ : Fin d := ⟨0, hd⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j₀ (1 : ℝ)
  have hnorm : ‖e₀‖ = 1 := by
    simp [e₀]
  have hdist : dist (0 : EuclideanSpace ℝ (Fin d)) e₀ = 1 := by
    rw [dist_zero_left, hnorm]
  have hne : (0 : EuclideanSpace ℝ (Fin d)) ≠ e₀ := by
    intro heq
    rw [heq, dist_self] at hdist
    exact zero_ne_one hdist
  exact hindep (Set.mem_univ 0) (Set.mem_univ e₀) hne hdist

end PositiveDensityAndSharpness

/-! ### 4. Conditional covering and coloring obstructions in Lean with standard axioms -/

section ConditionalObstructions

/-- **Conditional conull-covering obstruction in Lean with standard axioms**: whenever
`k * maxUnitAvoidingDensity d < 1`, no `k` Lebesgue-measurable unit-distance-avoiding subsets of
`ℝ^d` can cover `ℝ^d` up to a null set. -/
theorem not_exists_conull_indep_of_mul_lt_one {d k : ℕ}
    (hlt : (k : ℝ) * maxUnitAvoidingDensity d < 1)
    (C : Fin k → Set (EuclideanSpace ℝ (Fin d)))
    (hmeas : ∀ i, NullMeasurableSet (C i) volume)
    (hind : ∀ i, (SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin d))).IsIndepSet (C i)) :
    volume (⋃ i, C i)ᶜ ≠ 0 := by
  intro huniv
  have h1 : 1 ≤ (k : ℝ) * maxUnitAvoidingDensity d :=
    one_le_mul_maxUnitAvoidingDensity_of_conull_indep hmeas hind huniv
  linarith

/-- **Conditional coloring obstruction in Lean with standard axioms**: whenever
`k * maxUnitAvoidingDensity d < 1`, `ℝ^d` admits no Lebesgue-measurable proper `k`-coloring. -/
theorem not_admitsLebesgueProperUnitColoring_of_mul_lt_one {d k : ℕ}
    (hlt : (k : ℝ) * maxUnitAvoidingDensity d < 1) :
    ¬AdmitsLebesgueProperUnitColoring d k := by
  intro hadm
  rcases admitsLebesgueProperUnitColoring_iff.mp hadm with ⟨c, hc⟩
  obtain ⟨hc₁, hc₂⟩ := isLebesgueProperUnitColoring_iff.mp hc
  let C : Fin k → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦ c ⁻¹' {i}
  have hmeas : ∀ i, NullMeasurableSet (C i) volume := hc₂
  have hind : ∀ i, (SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin d))).IsIndepSet (C i) := by
    intro i x hx y hy _ hadj
    exact hc₁ hadj (hx.trans hy.symm)
  have hcov : (⋃ i, C i)ᶜ = ∅ := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false, not_not, C]
    exact ⟨c x, rfl⟩
  have huniv : volume (⋃ i, C i)ᶜ = 0 := by rw [hcov, measure_empty]
  exact not_exists_conull_indep_of_mul_lt_one hlt C hmeas hind huniv

end ConditionalObstructions

/-! ### 5. Unconditional 3D density bound and 7-color lower bound -/

section OliveiraFilhoVallentin

/-- **Three-dimensional measurable unit-distance-avoiding density bound in Lean with standard
axioms**: every Lebesgue-measurable unit-distance-avoiding subset of `ℝ³` has centered-cube upper
density at most `33 / 200 = 0.165 ≤ 165609 / 1000000` (proving unconditionally the `0.165609`
bound of de Oliveira Filho and Vallentin, *J. Eur. Math. Soc.* 12 (2010), 1417–1428, Table 3.1).
-/
theorem oliveiraFilho_vallentin_maxUnitAvoidingDensity_three :
    maxUnitAvoidingDensity 3 ≤ 165609 / 1000000 := by
  have hle : maxUnitAvoidingDensity 3 ≤ 33 / 200 := by
    rw [maxUnitAvoidingDensity_def]
    refine csSup_le ?_ ?_
    · exact ⟨0, ∅, MeasurableSet.empty.nullMeasurableSet, Set.pairwise_empty _,
        (upperCubeDensity_empty 3).symm⟩
    · rintro r ⟨B, hmeas, hindep, rfl⟩
      have hpos : ∀ s : ℝ, 0 ≤ (17 / 200 : ℝ) + (167 / 200 : ℝ) * Real.sinc s +
          (16 / 200 : ℝ) * (2 * Real.sinc ((2 / 7 : ℝ) * s) -
            Real.sinc (2 * (2 / 7 : ℝ) * s)) := by
        intro s
        have hnn := PaperLib.Real.threeDimDualSincKernel_nonneg s
        rw [PaperLib.Real.threeDimDualSincKernel_def] at hnn
        simpa only [show (2 : ℝ) * (2 / 7 : ℝ) * s = (4 / 7 : ℝ) * s by ring] using hnn
      have hbound := upperCubeDensity_le_of_dualSincCertificate_three
        (c0p := 17 / 200) (w1 := 167 / 200) (alpha := 16 / 200) (t := 2 / 7)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hpos hmeas hindep
      linarith
  linarith

private theorem mul_lt_one_of_le_six_of_lt {k : ℕ} (hk : k ≤ 6) {m : ℝ}
    (hm0 : 0 ≤ m) (hm : m < 1 / 6) : (k : ℝ) * m < 1 := by
  have hk_real : (k : ℝ) ≤ 6 := by exact_mod_cast hk
  nlinarith

/-- Strict `1 / 6` upper bound on the maximum measurable unit-distance-avoiding density in `ℝ³`. -/
theorem maxUnitAvoidingDensity_three_lt_one_sixth :
    maxUnitAvoidingDensity 3 < 1 / 6 := by
  linarith [oliveiraFilho_vallentin_maxUnitAvoidingDensity_three]

/-- No `k ≤ 6` Lebesgue-measurable unit-distance-avoiding subsets of `ℝ³` can have a conull
union. -/
theorem not_exists_conull_indep_three_of_le_six {k : ℕ} (hk : k ≤ 6)
    (C : Fin k → Set (EuclideanSpace ℝ (Fin 3)))
    (hmeas : ∀ i, NullMeasurableSet (C i) volume)
    (hind : ∀ i, (SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin 3))).IsIndepSet (C i)) :
    volume (⋃ i, C i)ᶜ ≠ 0 :=
  not_exists_conull_indep_of_mul_lt_one
    (mul_lt_one_of_le_six_of_lt hk (maxUnitAvoidingDensity_nonneg 3)
      maxUnitAvoidingDensity_three_lt_one_sixth)
    C hmeas hind

/-- Three-dimensional Euclidean space `ℝ³` admits no Lebesgue-measurable proper `k`-coloring for
any `k ≤ 6`. -/
theorem not_admitsLebesgueProperUnitColoring_three_of_le_six {k : ℕ} (hk : k ≤ 6) :
    ¬AdmitsLebesgueProperUnitColoring 3 k :=
  not_admitsLebesgueProperUnitColoring_of_mul_lt_one
    (mul_lt_one_of_le_six_of_lt hk (maxUnitAvoidingDensity_nonneg 3)
      maxUnitAvoidingDensity_three_lt_one_sixth)

/-- **Seven-color measurable chromatic lower bound in `ℝ³`**: `(7 : ℕ∞) ≤ χ_m(ℝ³)`. -/
theorem seven_le_measurableUnitChromaticNumber_three :
    (7 : ℕ∞) ≤ measurableUnitChromaticNumber 3 := by
  by_contra hlt
  rw [not_le] at hlt
  have hle : measurableUnitChromaticNumber 3 ≤ ((6 : ℕ) : ℕ∞) := by
    rw [show (7 : ℕ∞) = ((6 : ℕ) : ℕ∞) + 1 from rfl,
      ENat.lt_add_one_iff (ENat.natCast_ne_top 6)] at hlt
    exact hlt
  rw [measurableUnitChromaticNumber_le_iff] at hle
  exact not_admitsLebesgueProperUnitColoring_three_of_le_six (le_refl 6) hle

end OliveiraFilhoVallentin

end PaperLib.MeasureTheory
