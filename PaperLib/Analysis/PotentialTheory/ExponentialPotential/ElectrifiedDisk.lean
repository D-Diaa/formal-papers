module

public import PaperLib.Analysis.PotentialTheory.ExponentialPotential.PlanarPotential
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Copson's Electrified Disk and Unique 2D Coulomb Energy Minimization

Copson's electrified disk density `(2 π √(1 - ‖x‖²))⁻¹` on the open unit disk `Metric.ball 0 1` in
`EuclideanSpace ℝ (Fin 2)`, its associated probability measure `electrifiedDiskMeasure`, constant
2D Coulomb potential `π / 2` throughout the closed unit disk `Metric.closedBall 0 1`, strict
positive definiteness of the 2D Coulomb energy on finite Borel measures of finite energy, unique
minimization of the 2D Coulomb energy among probability measures on `Metric.closedBall 0 1`, and
weak lower semicontinuity of `coulombEnergyENNReal` on `ProbabilityMeasure`.

## Main declarations

* **Copson's electrified disk measure**: `electrifiedDiskDensity`, `electrifiedDiskMeasure`,
  `isProbabilityMeasure_electrifiedDiskMeasure`, `electrifiedDiskMeasure_compl_closedBall`,
  `electrifiedDiskMeasure_singleton`, `electrifiedDiskMeasure_map_isometry`.
* **Constant Coulomb potential & energy on `Metric.closedBall 0 1`**:
  `coulombPotentialENNReal_electrifiedDiskMeasure`, `coulombPotential_electrifiedDiskMeasure`,
  `coulombEnergyENNReal_electrifiedDiskMeasure`.
* **Strict positive definiteness, unique minimization, and lower semicontinuity**:
  `coulombBilinearENNReal_lt_top`, `coulombEnergy_strict_posDef`,
  `coulombEnergyENNReal_le_of_supported_closedBall`,
  `coulombEnergyENNReal_eq_iff_eq_electrifiedDiskMeasure`,
  `lowerSemicontinuous_coulombEnergyENNReal`.
* **Non-vacuity witnesses**: `coulombPotentialENNReal_electrifiedDiskMeasure_zero`,
  `coulombEnergyENNReal_ne_electrifiedDiskMeasure_of_dirac`.

## References

* E. T. Copson, *On the problem of the electrified disc*, Proc. Edinburgh Math. Soc. 8 (1947),
  14–19 (DOI: `10.1017/s0013091500027644`).
* N. S. Landkof, *Foundations of Modern Potential Theory*, Springer, 1972
  (DOI: `10.1007/978-3-642-65183-0`).
* T. Ransford, *Potential Theory in the Complex Plane*, Cambridge University Press, 1995
  (DOI: `10.1017/cbo9780511623776`).
* A. Alfonsi and A. Schied, *Capacitary Measures for Completely Monotone Kernels via Singular
  Control*, SIAM J. Control Optim. 51 (2013), 1758–1780 (DOI: `10.1137/120862223`).
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped Real ENNReal RealInnerProductSpace

namespace PaperLib.ExponentialPotential

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### Copson's electrified disk density and probability measure -/

/-- Copson's electrified disk density `(2 π √(1 - ‖x‖²))⁻¹` on `‖x‖ < 1`, and `0` outside. -/
def electrifiedDiskDensity (x : E2) : ℝ :=
  if ‖x‖ < 1 then (2 * π * Real.sqrt (1 - ‖x‖ ^ 2))⁻¹ else 0

/-- Definitional unfolding of `electrifiedDiskDensity`. -/
theorem electrifiedDiskDensity_def (x : E2) :
    electrifiedDiskDensity x = if ‖x‖ < 1 then (2 * π * Real.sqrt (1 - ‖x‖ ^ 2))⁻¹ else 0 := by
  rw [electrifiedDiskDensity]

/-- Nonnegativity of `electrifiedDiskDensity`. -/
theorem electrifiedDiskDensity_nonneg (x : E2) : 0 ≤ electrifiedDiskDensity x := by
  rw [electrifiedDiskDensity_def]; split_ifs <;> positivity

/-- Value of `electrifiedDiskDensity` inside the open unit disk. -/
@[simp, grind =]
theorem electrifiedDiskDensity_of_norm_lt {x : E2} (hx : ‖x‖ < 1) :
    electrifiedDiskDensity x = (2 * π * Real.sqrt (1 - ‖x‖ ^ 2))⁻¹ := by
  simp [electrifiedDiskDensity_def, hx]

/-- Vanishing of `electrifiedDiskDensity` outside the open unit disk. -/
@[simp, grind =]
theorem electrifiedDiskDensity_of_one_le_norm {x : E2} (hx : 1 ≤ ‖x‖) :
    electrifiedDiskDensity x = 0 := by
  simp [electrifiedDiskDensity_def, not_lt.mpr hx]

/-- Linear isometries preserve `electrifiedDiskDensity`. -/
theorem electrifiedDiskDensity_map_isometry (T : E2 ≃ₗᵢ[ℝ] E2) (x : E2) :
    electrifiedDiskDensity (T x) = electrifiedDiskDensity x := by
  rw [electrifiedDiskDensity_def, electrifiedDiskDensity_def, T.norm_map]

/-- Measurability of `electrifiedDiskDensity`. -/
@[fun_prop]
theorem measurable_electrifiedDiskDensity : Measurable electrifiedDiskDensity := by
  change Measurable (fun x : E2 ↦ if ‖x‖ < 1 then (2 * π * Real.sqrt (1 - ‖x‖ ^ 2))⁻¹ else 0)
  exact Measurable.ite (measurableSet_lt continuous_norm.measurable measurable_const)
    ((measurable_const.mul (Real.continuous_sqrt.measurable.comp
      (measurable_const.sub (continuous_norm.measurable.pow_const 2)))).inv) measurable_const

/-- Copson's electrified disk measure on `EuclideanSpace ℝ (Fin 2)`. -/
def electrifiedDiskMeasure : Measure E2 :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (electrifiedDiskDensity x))

/-- Definitional unfolding of `electrifiedDiskMeasure`. -/
theorem electrifiedDiskMeasure_def : electrifiedDiskMeasure =
    volume.withDensity (fun x ↦ ENNReal.ofReal (electrifiedDiskDensity x)) := by
  rw [electrifiedDiskMeasure]

/-- `electrifiedDiskMeasure` assigns zero mass to `(Metric.closedBall 0 1)ᶜ`. -/
theorem electrifiedDiskMeasure_compl_closedBall :
    electrifiedDiskMeasure (Metric.closedBall (0 : E2) 1)ᶜ = 0 := by
  rw [electrifiedDiskMeasure_def, withDensity_apply _ measurableSet_closedBall.compl]
  refine (setLIntegral_congr_fun measurableSet_closedBall.compl fun x hx ↦ ?_).trans lintegral_zero
  rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
  simp [electrifiedDiskDensity_of_one_le_norm hx.le]

/-- `electrifiedDiskMeasure` assigns zero mass to every singleton. -/
@[simp, grind =]
theorem electrifiedDiskMeasure_singleton (x : E2) : electrifiedDiskMeasure {x} = 0 := by
  rw [electrifiedDiskMeasure_def, withDensity_apply _ (measurableSet_singleton x),
    Measure.restrict_eq_zero.mpr (measure_singleton x), lintegral_zero_measure]

/-- `electrifiedDiskMeasure` is a probability measure on `EuclideanSpace ℝ (Fin 2)`. -/
instance isProbabilityMeasure_electrifiedDiskMeasure :
    IsProbabilityMeasure electrifiedDiskMeasure := ⟨by
  rw [electrifiedDiskMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hfn : (fun x : E2 ↦ ENNReal.ofReal (electrifiedDiskDensity x)) =
      (Metric.ball (0 : E2) 1).indicator
        (fun x ↦ ENNReal.ofReal (2 * π)⁻¹ * ENNReal.ofReal (Real.sqrt (1 ^ 2 - ‖x‖ ^ 2))⁻¹) := by
    ext x; by_cases hx : ‖x‖ < 1
    · rw [electrifiedDiskDensity_of_norm_lt hx,
        Set.indicator_of_mem (by simpa [Metric.mem_ball] using hx),
        ← ENNReal.ofReal_mul (by positivity), one_pow, mul_inv]
    · rw [electrifiedDiskDensity_of_one_le_norm (not_lt.mp hx),
        Set.indicator_of_notMem (by simpa [Metric.mem_ball] using hx), ENNReal.ofReal_zero]
  rw [hfn, lintegral_indicator Metric.isOpen_ball.measurableSet,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_inv_sqrt_sub_sq_ball one_pos,
    ← ENNReal.ofReal_mul (by positivity), mul_one, inv_mul_cancel₀ (by positivity),
    ENNReal.ofReal_one]⟩

/-- Linear isometries preserve `electrifiedDiskMeasure`. -/
theorem electrifiedDiskMeasure_map_isometry (T : E2 ≃ₗᵢ[ℝ] E2) :
    electrifiedDiskMeasure.map T = electrifiedDiskMeasure := by
  ext s hs
  rw [Measure.map_apply T.continuous.measurable hs, electrifiedDiskMeasure_def,
    withDensity_apply _ (T.continuous.measurable hs), withDensity_apply _ hs,
    ← lintegral_indicator (T.continuous.measurable hs), ← lintegral_indicator hs,
    ← T.symm.measurePreserving.lintegral_comp_emb T.symm.toHomeomorph.measurableEmbedding]
  congr 1 with x; by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem (show T.symm x ∈ T ⁻¹' s by simp [hx]), Set.indicator_of_mem hx,
      electrifiedDiskDensity_map_isometry]
  · rw [Set.indicator_of_notMem (show T.symm x ∉ T ⁻¹' s by simp [hx]), Set.indicator_of_notMem hx]

/-! ### Constant Coulomb potential and energy on the closed unit disk -/

private lemma Ioo_union_Ioo_ae_eq {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b) :
    Ioo a m ∪ Ioo m b =ᵐ[volume] Ioo a b := by
  have hdiff : Ioo a b \ {m} = Ioo a m ∪ Ioo m b := by
    ext t; simp only [Set.mem_sdiff, mem_Ioo, mem_union, mem_singleton_iff]
    exact ⟨fun ⟨⟨h1, h2⟩, hne⟩ ↦ (lt_or_gt_of_ne hne).imp (fun h ↦ ⟨h1, h⟩) (fun h ↦ ⟨h, h2⟩),
      fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨⟨h1, lt_of_lt_of_le h2 hmb⟩, h2.ne⟩)
        (fun ⟨h1, h2⟩ ↦ ⟨⟨lt_of_le_of_lt ham h1, h2⟩, h1.ne'⟩)⟩
  rw [← hdiff]
  exact sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (measure_singleton m))

private lemma lintegral_inv_sqrt_sq_sub_sq_Ioo {L : ℝ} (hL : 0 < L) :
    ∫⁻ t in Ioo (-L) L, ENNReal.ofReal (Real.sqrt (L ^ 2 - t ^ 2))⁻¹ = ENNReal.ofReal π := by
  have h := lintegral_Ioo_of_hasDerivAt (by linarith : -L ≤ L)
    (F := fun t ↦ Real.arcsin (t / L)) (f := fun t ↦ (Real.sqrt (L ^ 2 - t ^ 2))⁻¹)
    (fun _ _ ↦ by positivity) (fun t ht ↦ by
      have hne1 : t / L ≠ -1 := fun heq ↦ by rw [div_eq_iff hL.ne'] at heq; linarith [ht.1]
      have hne2 : t / L ≠ 1 := fun heq ↦ by rw [div_eq_iff hL.ne'] at heq; linarith [ht.2]
      refine ((Real.hasDerivAt_arcsin hne1 hne2).comp t
        ((hasDerivAt_id t).div_const L)).congr_deriv ?_
      have hsq : L * Real.sqrt (1 - (t / L) ^ 2) = Real.sqrt (L ^ 2 - t ^ 2) := by
        calc L * Real.sqrt (1 - (t / L) ^ 2)
            = Real.sqrt (L ^ 2) * Real.sqrt (1 - (t / L) ^ 2) := by rw [Real.sqrt_sq hL.le]
          _ = Real.sqrt (L ^ 2 * (1 - (t / L) ^ 2)) := (Real.sqrt_mul (sq_nonneg L) _).symm
          _ = _ := by congr 1; field_simp [hL.ne']
      rw [one_div, one_div, ← mul_inv, mul_comm, hsq])
    (Real.continuous_arcsin.comp (continuous_id.div_const L)).continuousOn
  rw [h, div_self hL.ne', neg_div, div_self hL.ne', Real.arcsin_one, Real.arcsin_neg,
    Real.arcsin_one]; congr 1; ring

private lemma ray_integral_electrifiedDisk {r θ : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hθ : 0 < 1 - r ^ 2 * Real.sin θ ^ 2) :
    ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (electrifiedDiskDensity (polarVec ρ θ + polarVec r 0)) =
      ENNReal.ofReal (2 * π)⁻¹ * ∫⁻ t in Ioo (r * Real.cos θ)
        (Real.sqrt (1 - r ^ 2 * Real.sin θ ^ 2)),
          ENNReal.ofReal (Real.sqrt ((1 - r ^ 2 * Real.sin θ ^ 2) - t ^ 2))⁻¹ := by
  let L := Real.sqrt (1 - r ^ 2 * Real.sin θ ^ 2); let m := r * Real.cos θ
  have hL_pos : 0 < L := Real.sqrt_pos.mpr hθ
  have hL_sq : L ^ 2 = 1 - r ^ 2 * Real.sin θ ^ 2 := Real.sq_sqrt hθ.le
  have hm_ge : -L ≤ m := (abs_le.mp (by
    have hsq : m ^ 2 ≤ L ^ 2 := by
      rw [hL_sq]; dsimp only [m]; nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg r]
    simpa [abs_of_pos hL_pos] using sq_le_sq.mp hsq)).1
  have hnorm_sq : ∀ ρ : ℝ,
      ‖polarVec ρ θ + polarVec r 0‖ ^ 2 = (ρ + m) ^ 2 + r ^ 2 * Real.sin θ ^ 2 := fun ρ ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
    simp only [PiLp.add_apply, Real.norm_eq_abs, sq_abs, polarVec_apply_zero, polarVec_apply_one,
      Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero, m]
    linear_combination (ρ ^ 2 - r ^ 2) * Real.cos_sq_add_sin_sq θ
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_indicator measurableSet_Ioo, ← lintegral_add_right_eq_self _ (-m)]
  congr 1 with t
  have hcond : t + -m ∈ Ioi (0 : ℝ) ∧ ‖polarVec (t + -m) θ + polarVec r 0‖ < 1 ↔ t ∈ Ioo m L := by
    constructor
    · rintro ⟨ht1, ht2⟩
      have hlt : t ^ 2 < L ^ 2 := by
        have h1 : ‖polarVec (t + -m) θ + polarVec r 0‖ ^ 2 < 1 := by
          nlinarith [norm_nonneg (polarVec (t + -m) θ + polarVec r 0)]
        rw [hnorm_sq] at h1; linarith [hL_sq]
      exact ⟨by linarith [mem_Ioi.mp ht1],
        (abs_lt.mp (by simpa [abs_of_pos hL_pos] using sq_lt_sq.mp hlt)).2⟩
    · rintro ⟨ht1, ht2⟩; refine ⟨by rw [mem_Ioi]; linarith, ?_⟩
      have h1 : ‖polarVec (t + -m) θ + polarVec r 0‖ ^ 2 < 1 ^ 2 := by
        rw [hnorm_sq]; nlinarith [hL_sq, hm_ge]
      simpa [abs_of_nonneg (norm_nonneg _)] using sq_lt_sq.mp h1
  by_cases ht : t ∈ Ioo m L
  · obtain ⟨h1, h2⟩ := hcond.mpr ht
    rw [Set.indicator_of_mem h1, Set.indicator_of_mem ht, electrifiedDiskDensity_of_norm_lt h2,
      mul_inv, ENNReal.ofReal_mul (by positivity), hnorm_sq]
    congr 4; linarith
  · rw [Set.indicator_of_notMem ht]; by_cases h1 : t + -m ∈ Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem h1,
        electrifiedDiskDensity_of_one_le_norm (not_lt.mp fun h2 ↦ ht (hcond.mp ⟨h1, h2⟩)),
        ENNReal.ofReal_zero]
    · rw [Set.indicator_of_notMem h1]

private lemma chord_integral_electrifiedDisk {r θ : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hθ : 0 < 1 - r ^ 2 * Real.sin θ ^ 2) :
    (∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (electrifiedDiskDensity (polarVec ρ θ + polarVec r 0))) +
      (∫⁻ ρ in Ioi (0 : ℝ),
        ENNReal.ofReal (electrifiedDiskDensity (polarVec ρ (θ - π) + polarVec r 0))) =
      ENNReal.ofReal (1 / 2) := by
  let L := Real.sqrt (1 - r ^ 2 * Real.sin θ ^ 2); let m := r * Real.cos θ
  have hL_pos : 0 < L := Real.sqrt_pos.mpr hθ
  have hL_sq : L ^ 2 = 1 - r ^ 2 * Real.sin θ ^ 2 := Real.sq_sqrt hθ.le
  have hm_bounds : -L ≤ m ∧ m ≤ L := abs_le.mp (by
    have hsq : m ^ 2 ≤ L ^ 2 := by
      rw [hL_sq]; dsimp only [m]; nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg r]
    simpa [abs_of_pos hL_pos] using sq_le_sq.mp hsq)
  have h1 : ∫⁻ ρ in Ioi (0 : ℝ),
      ENNReal.ofReal (electrifiedDiskDensity (polarVec ρ θ + polarVec r 0)) =
      ENNReal.ofReal (2 * π)⁻¹ *
        ∫⁻ t in Ioo m L, ENNReal.ofReal (Real.sqrt (L ^ 2 - t ^ 2))⁻¹ := by
    simpa only [hL_sq] using ray_integral_electrifiedDisk hr0 hr1 hθ
  have hθ' : 0 < 1 - r ^ 2 * Real.sin (θ - π) ^ 2 := by rwa [Real.sin_sub_pi, neg_sq]
  have h2 : ∫⁻ ρ in Ioi (0 : ℝ),
      ENNReal.ofReal (electrifiedDiskDensity (polarVec ρ (θ - π) + polarVec r 0)) =
      ENNReal.ofReal (2 * π)⁻¹ *
        ∫⁻ t in Ioo (-m) L, ENNReal.ofReal (Real.sqrt (L ^ 2 - t ^ 2))⁻¹ := by
    have h := ray_integral_electrifiedDisk hr0 hr1 hθ'
    rw [Real.cos_sub_pi, Real.sin_sub_pi, mul_neg, neg_sq] at h; simpa only [hL_sq] using h
  have hneg : ∫⁻ t in Ioo (-m) L, ENNReal.ofReal (Real.sqrt (L ^ 2 - t ^ 2))⁻¹ =
      ∫⁻ t in Ioo (-L) m, ENNReal.ofReal (Real.sqrt (L ^ 2 - t ^ 2))⁻¹ := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
      ← (Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp_emb
        (Homeomorph.neg ℝ).measurableEmbedding]
    congr 1 with t
    change (Ioo (-m) L).indicator (fun t ↦ ENNReal.ofReal (Real.sqrt (L ^ 2 - t ^ 2))⁻¹) (-t) = _
    by_cases ht : t ∈ Ioo (-L) m
    · rw [Set.indicator_of_mem (show -t ∈ Ioo (-m) L from ⟨by linarith [ht.2], by linarith [ht.1]⟩),
        Set.indicator_of_mem ht, neg_sq]
    · rw [Set.indicator_of_notMem (show -t ∉ Ioo (-m) L from fun h ↦ ht ⟨by linarith [h.2],
        by linarith [h.1]⟩), Set.indicator_of_notMem ht]
  have hdisj : Disjoint (Ioo (-L) m) (Ioo m L) :=
    Set.disjoint_left.mpr fun _ a b ↦ not_lt.mpr a.2.le b.1
  rw [h1, h2, hneg, ← mul_add, add_comm, ← lintegral_union measurableSet_Ioo hdisj,
    Measure.restrict_congr_set (Ioo_union_Ioo_ae_eq hm_bounds.1 hm_bounds.2),
    lintegral_inv_sqrt_sq_sub_sq_Ioo hL_pos, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp [Real.pi_ne_zero]

private lemma coulombPotentialENNReal_electrifiedDiskMeasure_axis {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) :
    coulombPotentialENNReal electrifiedDiskMeasure (polarVec r 0) = ENNReal.ofReal (π / 2) := by
  let x₀ := polarVec r 0; have hmk := measurable_coulombKernelENNReal_right x₀
  have hwd := lintegral_withDensity_eq_lintegral_mul (volume : Measure E2)
    (f := fun x ↦ ENNReal.ofReal (electrifiedDiskDensity x))
    (g := fun y ↦ coulombKernelENNReal x₀ y)
    (ENNReal.measurable_ofReal.comp measurable_electrifiedDiskDensity) hmk
  rw [coulombPotentialENNReal_def, electrifiedDiskMeasure_def]
  change (∫⁻ y, (fun y ↦ coulombKernelENNReal x₀ y) y ∂
    volume.withDensity (fun x ↦ ENNReal.ofReal (electrifiedDiskDensity x))) = _
  rw [hwd]
  change (∫⁻ y, ENNReal.ofReal (electrifiedDiskDensity y) * coulombKernelENNReal x₀ y) = _
  rw [← lintegral_add_right_eq_self _ x₀]
  have hmeas_g : Measurable (fun y : E2 ↦
      ENNReal.ofReal (electrifiedDiskDensity (y + x₀)) * coulombKernelENNReal x₀ (y + x₀)) :=
    (ENNReal.measurable_ofReal.comp (measurable_electrifiedDiskDensity.comp
      (measurable_id.add_const x₀))).mul (hmk.comp (measurable_id.add_const x₀))
  rw [lintegral_polar hmeas_g]
  have hcancel : ∀ ρ ∈ Ioi (0 : ℝ), ENNReal.ofReal ρ * ∫⁻ θ in Ioo (-π) π,
        ENNReal.ofReal (electrifiedDiskDensity (polarVec ρ θ + x₀)) *
          coulombKernelENNReal x₀ (polarVec ρ θ + x₀) =
      ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (electrifiedDiskDensity (polarVec ρ θ + x₀)) := by
    intro ρ hρ; rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    rw [coulombKernelENNReal_def, sub_add_cancel_right, norm_neg,
      norm_polarVec_of_nonneg (mem_Ioi.mp hρ).le, ← mul_assoc, mul_comm (ENNReal.ofReal ρ),
      mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hρ).ne' ENNReal.ofReal_ne_top,
      mul_one]
  have hmeas_p : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (electrifiedDiskDensity (polarVec p.1 p.2 + x₀))) :=
    ENNReal.measurable_ofReal.comp
      (measurable_electrifiedDiskDensity.comp (continuous_polarVec.measurable.add_const x₀))
  rw [setLIntegral_congr_fun measurableSet_Ioi hcancel,
    lintegral_lintegral_swap (f := fun ρ θ ↦
      ENNReal.ofReal (electrifiedDiskDensity (polarVec ρ θ + x₀))) hmeas_p.aemeasurable]
  have hshift : ∫⁻ θ in Ioo (-π) 0,
      ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (electrifiedDiskDensity (polarVec ρ θ + x₀)) =
      ∫⁻ θ in Ioo 0 π,
      ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (electrifiedDiskDensity (polarVec ρ (θ - π) + x₀)) := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
      ← lintegral_add_right_eq_self _ (-π)]
    congr 1 with θ
    have hmem : θ + -π ∈ Ioo (-π) 0 ↔ θ ∈ Ioo 0 π := by
      simp only [mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    by_cases hθ : θ ∈ Ioo 0 π
    · rw [Set.indicator_of_mem (hmem.mpr hθ), Set.indicator_of_mem hθ, ← sub_eq_add_neg]
    · rw [Set.indicator_of_notMem (mt hmem.mp hθ), Set.indicator_of_notMem hθ]
  have hmeas_ray : Measurable (fun θ : ℝ ↦
      ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (electrifiedDiskDensity (polarVec ρ θ + x₀))) :=
    Measurable.lintegral_prod_right' (hmeas_p.comp (measurable_snd.prodMk measurable_fst))
  have hdisj : Disjoint (Ioo (-π) 0) (Ioo 0 π) :=
    Set.disjoint_left.mpr fun _ a b ↦ not_lt.mpr a.2.le b.1
  rw [← Measure.restrict_congr_set (Ioo_union_Ioo_ae_eq (neg_nonpos.mpr Real.pi_pos.le)
      Real.pi_pos.le), lintegral_union measurableSet_Ioo hdisj,
    hshift, add_comm, ← lintegral_add_left hmeas_ray]
  have hae : ∀ᵐ θ ∂(volume.restrict (Ioo (0 : ℝ) π)),
      (∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (electrifiedDiskDensity (polarVec ρ θ + x₀))) +
      (∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (electrifiedDiskDensity (polarVec ρ (θ - π) + x₀))) =
      ENNReal.ofReal (1 / 2) := by
    have hne : ∀ᵐ θ ∂volume, θ ≠ π / 2 :=
      ae_iff.mpr (by simp [measure_singleton (μ := volume) (π / 2)])
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Ioo] with θ hθne hθ
    refine chord_integral_electrifiedDisk hr0 hr1 ?_
    have hsin_lt : Real.sin θ < 1 := lt_of_le_of_ne (Real.sin_le_one θ) fun heq ↦ hθne
      (Real.strictAntiOn_cos.injOn ⟨hθ.1.le, hθ.2.le⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        (by rw [Real.cos_pi_div_two]; nlinarith [Real.sin_sq_add_cos_sq θ]))
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    nlinarith [sq_nonneg r, show r ^ 2 ≤ 1 by nlinarith]
  rw [lintegral_congr_ae hae, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
    sub_zero, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- Constant 2D Coulomb potential of Copson's electrified disk measure on
`Metric.closedBall 0 1`. -/
theorem coulombPotentialENNReal_electrifiedDiskMeasure {x : E2}
    (hx : x ∈ Metric.closedBall (0 : E2) 1) :
    coulombPotentialENNReal electrifiedDiskMeasure x = ENNReal.ofReal (π / 2) := by
  let T := rotateToPosX x
  calc coulombPotentialENNReal electrifiedDiskMeasure x
      = ∫⁻ y, coulombKernelENNReal (T x) (T y) ∂electrifiedDiskMeasure := by
        rw [coulombPotentialENNReal_def]
        exact lintegral_congr fun y ↦ (coulombKernelENNReal_map_isometry T x y).symm
    _ = ∫⁻ y, coulombKernelENNReal (polarVec ‖x‖ 0) y ∂(electrifiedDiskMeasure.map T) := by
        rw [show T x = polarVec ‖x‖ 0 from rotateToPosX_apply_self x,
          lintegral_map (measurable_coulombKernelENNReal_right _) T.continuous.measurable]
    _ = coulombPotentialENNReal electrifiedDiskMeasure (polarVec ‖x‖ 0) := by
        rw [electrifiedDiskMeasure_map_isometry T, coulombPotentialENNReal_def]
    _ = ENNReal.ofReal (π / 2) := coulombPotentialENNReal_electrifiedDiskMeasure_axis
        (norm_nonneg x) (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)

/-- Real-valued 2D Coulomb potential of Copson's electrified disk measure on `closedBall 0 1`. -/
theorem coulombPotential_electrifiedDiskMeasure {x : E2}
    (hx : x ∈ Metric.closedBall (0 : E2) 1) :
    coulombPotential electrifiedDiskMeasure x = π / 2 := by
  have hval := coulombPotentialENNReal_electrifiedDiskMeasure hx
  rw [coulombPotential_eq_toReal (electrifiedDiskMeasure_singleton x)
    (hval ▸ ENNReal.ofReal_lt_top), hval, ENNReal.toReal_ofReal (by positivity)]

private lemma coulombBilinearENNReal_electrifiedDiskMeasure_of_supported {μ : Measure E2}
    [IsProbabilityMeasure μ] (hsupp : μ (Metric.closedBall (0 : E2) 1)ᶜ = 0) :
    coulombBilinearENNReal μ electrifiedDiskMeasure = ENNReal.ofReal (π / 2) := by
  rw [coulombBilinearENNReal_def]
  simp_rw [← coulombPotentialENNReal_def]
  rw [lintegral_congr_ae ((ae_iff.mpr hsupp).mono fun _ hx ↦
    coulombPotentialENNReal_electrifiedDiskMeasure hx), lintegral_const, measure_univ, mul_one]

/-- The 2D Coulomb energy of Copson's electrified disk measure equals `π / 2`. -/
theorem coulombEnergyENNReal_electrifiedDiskMeasure :
    coulombEnergyENNReal electrifiedDiskMeasure = ENNReal.ofReal (π / 2) := by
  rw [coulombEnergyENNReal_eq_bilinear]
  exact coulombBilinearENNReal_electrifiedDiskMeasure_of_supported
    electrifiedDiskMeasure_compl_closedBall

/-! ### Strict positive definiteness, unique minimization, and lower semicontinuity -/

private lemma coulombKernelENNReal_eq_gaussian (x y : E2) :
    coulombKernelENNReal x y = ENNReal.ofReal (2 / Real.sqrt π) *
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s ^ 2 * ‖x - y‖ ^ 2)) := by
  have hpi : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  by_cases hxy : x = y
  · subst hxy
    simp only [coulombKernelENNReal_self, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
      Real.exp_zero, ENNReal.ofReal_one, lintegral_const, Measure.restrict_apply_univ,
      Real.volume_Ioi, one_mul]
    exact (ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne').symm
  · have hpos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
    have heq : (fun s : ℝ ↦ ENNReal.ofReal (Real.exp (-s ^ 2 * ‖x - y‖ ^ 2))) =
        fun s ↦ ENNReal.ofReal (Real.exp (-‖x - y‖ ^ 2 * s ^ 2)) := by ext s; congr 2; ring
    rw [coulombKernelENNReal_of_ne hxy, heq, ← ofReal_integral_eq_lintegral_ofReal
        (integrable_exp_neg_mul_sq (sq_pos_of_pos hpos)).integrableOn
        (ae_of_all _ fun _ ↦ Real.exp_nonneg _),
      integral_gaussian_Ioi (‖x - y‖ ^ 2), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq hpos.le]
    field_simp [hpi.ne', hpos.ne']

private lemma integrable_exp_neg_mul_norm_sq_2D {b : ℝ} (hb : 0 < b) :
    Integrable (fun ξ : E2 ↦ Real.exp (-b * ‖ξ‖ ^ 2)) volume := by
  have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (ι := Fin 2) (b := (b : ℂ)) (by rw [Complex.ofReal_re]; exact hb) 0 0
  refine hc.norm.congr (ae_of_all _ fun ξ ↦ ?_)
  simp [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]

private lemma gaussian_kernel_fourier {s : ℝ} (hs : 0 < s) (x y : E2) :
    Real.exp (-s ^ 2 * ‖x - y‖ ^ 2) = (4 * π * s ^ 2)⁻¹ *
      ∫ ξ : E2, Real.exp (-(4 * s ^ 2)⁻¹ * ‖ξ‖ ^ 2) * Real.cos ⟪x - y, ξ⟫ := by
  let b : ℂ := ((4 * s ^ 2)⁻¹ : ℝ)
  have hb : 0 < b.re := by dsimp only [b]; rw [Complex.ofReal_re]; positivity
  have hF := GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (ι := Fin 2) hb Complex.I (x - y)
  have hLHS : (∫ v : E2, Complex.exp (-b * ↑‖v‖ ^ 2 + Complex.I * ↑⟪x - y, v⟫)) =
      ∫ ξ : E2, ((Real.exp (-(4 * s ^ 2)⁻¹ * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
        Complex.exp (⟪x - y, ξ⟫ * Complex.I) := by
    congr 1 with ξ; rw [Complex.exp_add, Complex.ofReal_exp]
    congr 1
    · congr 1; push_cast [b]; ring
    · congr 1; ring
  have hRHS : ((π : ℂ) / b) ^ (Fintype.card (Fin 2) / 2 : ℂ) *
      Complex.exp (Complex.I ^ 2 * ↑‖x - y‖ ^ 2 / (4 * b)) =
      ((4 * π * s ^ 2 * Real.exp (-s ^ 2 * ‖x - y‖ ^ 2) : ℝ) : ℂ) := by
    rw [show (Fintype.card (Fin 2) / 2 : ℂ) = 1 by norm_num, Complex.cpow_one, Complex.I_sq]
    have h1 : (π : ℂ) / b = ((4 * π * s ^ 2 : ℝ) : ℂ) := by
      dsimp only [b]; push_cast; field_simp [hs.ne']
    have h2 : (-1 : ℂ) * ↑‖x - y‖ ^ 2 / (4 * b) = ((-s ^ 2 * ‖x - y‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [b]; push_cast; field_simp [hs.ne']
    rw [h1, h2, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  have hint : Integrable (fun ξ : E2 ↦ ((Real.exp (-(4 * s ^ 2)⁻¹ * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
      Complex.exp (⟪x - y, ξ⟫ * Complex.I)) volume :=
    (integrable_exp_neg_mul_norm_sq_2D (b := (4 * s ^ 2)⁻¹) (by positivity)).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun ξ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
          Complex.norm_exp_ofReal_mul_I, mul_one])
  have hre := congrArg Complex.re (hLHS ▸ hRHS ▸ hF)
  rw [Complex.ofReal_re, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint] at hre
  have hre_fn : (fun ξ : E2 ↦ Complex.reCLM (((Real.exp (-(4 * s ^ 2)⁻¹ * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
      Complex.exp (⟪x - y, ξ⟫ * Complex.I))) =
      fun ξ ↦ Real.exp (-(4 * s ^ 2)⁻¹ * ‖ξ‖ ^ 2) * Real.cos ⟪x - y, ξ⟫ := by
    ext ξ
    rw [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.exp_ofReal_mul_I_re]
  rw [hre_fn] at hre; rw [hre]; field_simp [show 4 * π * s ^ 2 ≠ 0 by positivity]

private def gaussBilin (s : ℝ) (μ ν : Measure E2) : ℝ :=
  ∫ x, ∫ y, Real.exp (-s ^ 2 * ‖x - y‖ ^ 2) ∂ν ∂μ

private lemma norm_exp_neg_sq_le (s : ℝ) (x y : E2) :
    ‖Real.exp (-s ^ 2 * ‖x - y‖ ^ 2)‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
  nlinarith [sq_nonneg s, sq_nonneg ‖x - y‖]

private lemma integrable_exp_neg_sq_right (s : ℝ) (x : E2) (ν : Measure E2) [IsFiniteMeasure ν] :
    Integrable (fun y ↦ Real.exp (-s ^ 2 * ‖x - y‖ ^ 2)) ν :=
  (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun y ↦ norm_exp_neg_sq_le s x y)

private lemma norm_integral_exp_neg_sq_le (s : ℝ) (x : E2) (ν : Measure E2) [IsFiniteMeasure ν] :
    ‖∫ y, Real.exp (-s ^ 2 * ‖x - y‖ ^ 2) ∂ν‖ ≤ (ν Set.univ).toReal := by
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Real.exp_nonneg _)]
  exact (integral_mono (integrable_exp_neg_sq_right s x ν) (integrable_const 1) fun y ↦
    (Real.norm_of_nonneg (Real.exp_nonneg _)) ▸ norm_exp_neg_sq_le s x y).trans_eq
    (by rw [integral_const, Measure.real, smul_eq_mul, mul_one])

private lemma continuous_gaussBilin (μ ν : Measure E2) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Continuous (fun s : ℝ ↦ gaussBilin s μ ν) :=
  continuous_of_dominated (bound := fun _ ↦ (ν Set.univ).toReal)
    (fun s ↦ Continuous.aestronglyMeasurable (continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
      (fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop))
      (fun x ↦ ae_of_all _ fun y ↦ norm_exp_neg_sq_le s x y) (integrable_const 1)
      (ae_of_all _ fun _ ↦ by fun_prop)))
    (fun s ↦ ae_of_all _ fun x ↦ norm_integral_exp_neg_sq_le s x ν) (integrable_const _)
    (ae_of_all _ fun x ↦ continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
      (fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop))
      (fun s ↦ ae_of_all _ fun y ↦ norm_exp_neg_sq_le s x y) (integrable_const 1)
      (ae_of_all _ fun _ ↦ by fun_prop))

private lemma charFun_re_im (ρ : Measure E2) [IsFiniteMeasure ρ] (ξ : E2) :
    (charFun ρ ξ).re = (∫ x, Real.cos ⟪x, ξ⟫ ∂ρ) ∧
      (charFun ρ ξ).im = (∫ x, Real.sin ⟪x, ξ⟫ ∂ρ) := by
  have hint : Integrable (fun x : E2 ↦ Complex.exp (⟪x, ξ⟫ * Complex.I)) ρ :=
    (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun x ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  exact ⟨by rw [charFun_apply, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
            congr 1 with x; exact Complex.exp_ofReal_mul_I_re _,
    by rw [charFun_apply, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
       congr 1 with x; exact Complex.exp_ofReal_mul_I_im _⟩

private lemma norm_charFun_le (ρ : Measure E2) (ξ : E2) :
    ‖charFun ρ ξ‖ ≤ (ρ Set.univ).toReal :=
  (norm_integral_le_integral_norm _).trans_eq (by
    simp_rw [Complex.norm_exp_ofReal_mul_I]
    rw [integral_const, Measure.real, smul_eq_mul, mul_one])

private lemma gaussBilin_eq_charFun {s : ℝ} (hs : 0 < s) (μ ν : Measure E2)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    gaussBilin s μ ν = (4 * π * s ^ 2)⁻¹ * ∫ ξ : E2, Real.exp (-(4 * s ^ 2)⁻¹ * ‖ξ‖ ^ 2) *
      ((charFun μ ξ).re * (charFun ν ξ).re + (charFun μ ξ).im * (charFun ν ξ).im) := by
  let G : E2 → ℝ := fun ξ ↦ Real.exp (-(4 * s ^ 2)⁻¹ * ‖ξ‖ ^ 2)
  have hG : Integrable G volume := integrable_exp_neg_mul_norm_sq_2D (by positivity)
  have hcos_bd : ∀ u ξ : E2, ‖G ξ * Real.cos ⟪u, ξ⟫‖ ≤ G ξ := fun u ξ ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)
  rw [gaussBilin]; simp_rw [gaussian_kernel_fourier hs, integral_const_mul]; congr 1
  have hstep1 : ∀ x, (∫ y, ∫ ξ, Real.exp (-(4 * s ^ 2)⁻¹ * ‖ξ‖ ^ 2) * Real.cos ⟪x - y, ξ⟫ ∂volume
      ∂ν) = ∫ ξ, ∫ y, G ξ * Real.cos ⟪x - y, ξ⟫ ∂ν ∂volume := fun x ↦
    integral_integral_swap (((integrable_const (1 : ℝ)).mul_prod hG).congr
      (ae_of_all _ fun _ ↦ one_mul _) |>.mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun ⟨y, ξ⟩ ↦ hcos_bd (x - y) ξ))
  simp_rw [hstep1]; rw [integral_integral_swap]
  · congr 1 with ξ
    have hc : ∀ ρ : Measure E2, [IsFiniteMeasure ρ] →
        Integrable (fun u : E2 ↦ Real.cos ⟪u, ξ⟫) ρ := fun ρ _ ↦
      (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
        (ae_of_all _ fun _ ↦ Real.abs_cos_le_one _)
    have hs_i : ∀ ρ : Measure E2, [IsFiniteMeasure ρ] →
        Integrable (fun u : E2 ↦ Real.sin ⟪u, ξ⟫) ρ := fun ρ _ ↦
      (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
        (ae_of_all _ fun _ ↦ Real.abs_sin_le_one _)
    have hinner : ∀ x, (∫ y, G ξ * Real.cos ⟪x - y, ξ⟫ ∂ν) =
        G ξ * (charFun ν ξ).re * Real.cos ⟪x, ξ⟫ + G ξ * (charFun ν ξ).im * Real.sin ⟪x, ξ⟫ := by
      intro x; simp_rw [show ∀ y, G ξ * Real.cos ⟪x - y, ξ⟫ =
        G ξ * Real.cos ⟪x, ξ⟫ * Real.cos ⟪y, ξ⟫ + G ξ * Real.sin ⟪x, ξ⟫ * Real.sin ⟪y, ξ⟫ from
        fun y ↦ by rw [inner_sub_left, Real.cos_sub]; ring]
      rw [integral_add ((hc ν).const_mul _) ((hs_i ν).const_mul _), integral_const_mul,
        integral_const_mul, ← (charFun_re_im ν ξ).1, ← (charFun_re_im ν ξ).2]; ring
    simp_rw [hinner]
    rw [integral_add ((hc μ).const_mul _) ((hs_i μ).const_mul _), integral_const_mul,
      integral_const_mul, ← (charFun_re_im μ ξ).1, ← (charFun_re_im μ ξ).2]; ring
  · refine ((integrable_const (ν Set.univ).toReal).mul_prod hG).mono'
      (Continuous.aestronglyMeasurable (continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
        (fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop))
        (fun ⟨x, ξ⟩ ↦ ae_of_all _ fun y ↦ (hcos_bd (x - y) ξ).trans
          (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖ξ‖,
            show (0 : ℝ) < (4 * s ^ 2)⁻¹ by positivity])))
        (integrable_const 1) (ae_of_all _ fun _ ↦ by fun_prop)))
      (ae_of_all _ fun ⟨x, ξ⟩ ↦ by
        calc ‖∫ y, G ξ * Real.cos ⟪x - y, ξ⟫ ∂ν‖
            ≤ ∫ y, ‖G ξ * Real.cos ⟪x - y, ξ⟫‖ ∂ν := norm_integral_le_integral_norm _
          _ ≤ ∫ _ : E2, G ξ ∂ν := integral_mono
              ((integrable_const (G ξ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
                (ae_of_all _ fun y ↦ hcos_bd (x - y) ξ)).norm (integrable_const _)
              fun y ↦ hcos_bd (x - y) ξ
          _ = (ν Set.univ).toReal * G ξ := by rw [integral_const, Measure.real, smul_eq_mul])

private lemma coulombBilinearENNReal_eq_gaussBilin (μ ν : Measure E2)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    coulombBilinearENNReal μ ν = ENNReal.ofReal (2 / Real.sqrt π) *
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (gaussBilin s μ ν) := by
  rw [coulombBilinearENNReal_def]; simp_rw [coulombKernelENNReal_eq_gaussian]
  rw [lintegral_congr fun x ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; congr 1
  have hm : Measurable (fun p : (E2 × E2) × ℝ ↦
      ENNReal.ofReal (Real.exp (-p.2 ^ 2 * ‖p.1.1 - p.1.2‖ ^ 2))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (((continuous_pow 2).measurable.comp measurable_snd).neg.mul
        (((continuous_norm.comp (continuous_fst.sub continuous_snd)).pow 2).measurable.comp
          measurable_fst)))
  rw [← lintegral_prod _ (Measurable.lintegral_prod_right' hm).aemeasurable,
    lintegral_lintegral_swap hm.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  have hm_s : Measurable (fun z : E2 × E2 ↦
      ENNReal.ofReal (Real.exp (-s ^ 2 * ‖z.1 - z.2‖ ^ 2))) :=
    hm.comp (measurable_id.prodMk measurable_const)
  rw [lintegral_prod _ hm_s.aemeasurable]
  have hint_x : Integrable (fun x ↦ ∫ y, Real.exp (-s ^ 2 * ‖x - y‖ ^ 2) ∂ν) μ :=
    (integrable_const (ν Set.univ).toReal).mono'
      (Continuous.aestronglyMeasurable (continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
        (fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop))
        (fun x ↦ ae_of_all _ fun y ↦ norm_exp_neg_sq_le s x y) (integrable_const 1)
        (ae_of_all _ fun _ ↦ by fun_prop)))
      (ae_of_all _ fun x ↦ norm_integral_exp_neg_sq_le s x ν)
  rw [gaussBilin, ofReal_integral_eq_lintegral_ofReal hint_x
    (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ Real.exp_nonneg _)]
  exact lintegral_congr fun x ↦ (ofReal_integral_eq_lintegral_ofReal
    (integrable_exp_neg_sq_right s x ν) (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).symm

private lemma gaussBilin_diff_eq {s : ℝ} (hs : 0 < s) (μ ν : Measure E2)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    gaussBilin s μ μ - 2 * gaussBilin s μ ν + gaussBilin s ν ν = (4 * π * s ^ 2)⁻¹ * ∫ ξ : E2,
      Real.exp (-(4 * s ^ 2)⁻¹ * ‖ξ‖ ^ 2) * ‖charFun μ ξ - charFun ν ξ‖ ^ 2 := by
  rw [gaussBilin_eq_charFun hs μ μ, gaussBilin_eq_charFun hs μ ν, gaussBilin_eq_charFun hs ν ν]
  have hint_r : ∀ (ρ₁ ρ₂ : Measure E2) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂],
      Integrable (fun ξ : E2 ↦ Real.exp (-(4 * s ^ 2)⁻¹ * ‖ξ‖ ^ 2) *
        ((charFun ρ₁ ξ).re * (charFun ρ₂ ξ).re + (charFun ρ₁ ξ).im * (charFun ρ₂ ξ).im)) volume :=
    fun ρ₁ ρ₂ _ _ ↦ ((integrable_exp_neg_mul_norm_sq_2D (b := (4 * s ^ 2)⁻¹)
      (by positivity)).const_mul (2 * ((ρ₁ Set.univ).toReal * (ρ₂ Set.univ).toReal))).mono'
      (Continuous.aestronglyMeasurable (by
        have := Complex.continuous_re.comp (continuous_charFun (μ := ρ₁))
        have := Complex.continuous_re.comp (continuous_charFun (μ := ρ₂))
        have := Complex.continuous_im.comp (continuous_charFun (μ := ρ₁))
        have := Complex.continuous_im.comp (continuous_charFun (μ := ρ₂))
        fun_prop)) (ae_of_all _ fun ξ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _), mul_comm (2 * _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
      have h1 : |(charFun ρ₁ ξ).re * (charFun ρ₂ ξ).re| ≤
          (ρ₁ Set.univ).toReal * (ρ₂ Set.univ).toReal := by
        rw [abs_mul]; exact mul_le_mul ((Complex.abs_re_le_norm _).trans (norm_charFun_le ρ₁ ξ))
          ((Complex.abs_re_le_norm _).trans (norm_charFun_le ρ₂ ξ)) (abs_nonneg _)
          ENNReal.toReal_nonneg
      have h2 : |(charFun ρ₁ ξ).im * (charFun ρ₂ ξ).im| ≤
          (ρ₁ Set.univ).toReal * (ρ₂ Set.univ).toReal := by
        rw [abs_mul]; exact mul_le_mul ((Complex.abs_im_le_norm _).trans (norm_charFun_le ρ₁ ξ))
          ((Complex.abs_im_le_norm _).trans (norm_charFun_le ρ₂ ξ)) (abs_nonneg _)
          ENNReal.toReal_nonneg
      linarith [abs_add_le ((charFun ρ₁ ξ).re * (charFun ρ₂ ξ).re)
        ((charFun ρ₁ ξ).im * (charFun ρ₂ ξ).im)])
  calc _ = (4 * π * s ^ 2)⁻¹ * ((∫ ξ, Real.exp (-(4 * s ^ 2)⁻¹ * ‖ξ‖ ^ 2) *
          ((charFun μ ξ).re * (charFun μ ξ).re + (charFun μ ξ).im * (charFun μ ξ).im)) -
        2 * (∫ ξ, Real.exp (-(4 * s ^ 2)⁻¹ * ‖ξ‖ ^ 2) *
          ((charFun μ ξ).re * (charFun ν ξ).re + (charFun μ ξ).im * (charFun ν ξ).im)) +
        (∫ ξ, Real.exp (-(4 * s ^ 2)⁻¹ * ‖ξ‖ ^ 2) *
          ((charFun ν ξ).re * (charFun ν ξ).re + (charFun ν ξ).im * (charFun ν ξ).im))) := by ring
    _ = _ := by
        congr 1
        have hsub_int := integral_sub (hint_r μ μ) ((hint_r μ ν).const_mul 2)
        have hadd_int := integral_add
          (f := fun ξ : E2 ↦ Real.exp (-(4 * s ^ 2)⁻¹ * ‖ξ‖ ^ 2) *
            ((charFun μ ξ).re * (charFun μ ξ).re + (charFun μ ξ).im * (charFun μ ξ).im) -
            2 * (Real.exp (-(4 * s ^ 2)⁻¹ * ‖ξ‖ ^ 2) *
              ((charFun μ ξ).re * (charFun ν ξ).re + (charFun μ ξ).im * (charFun ν ξ).im)))
          ((hint_r μ μ).sub ((hint_r μ ν).const_mul 2)) (hint_r ν ν)
        rw [← integral_const_mul, ← hsub_int, ← hadd_int]
        refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
        dsimp only
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [Complex.sub_re, Complex.sub_im]; ring

private lemma coulombEnergy_add_eq (μ ν : Measure E2) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    coulombEnergyENNReal μ + coulombEnergyENNReal ν = 2 * coulombBilinearENNReal μ ν +
      ENNReal.ofReal (2 / Real.sqrt π) * ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (gaussBilin s μ μ - 2 * gaussBilin s μ ν + gaussBilin s ν ν) := by
  have hm1 : Measurable (fun s : ℝ ↦ ENNReal.ofReal (gaussBilin s μ μ)) :=
    ENNReal.measurable_ofReal.comp (continuous_gaussBilin μ μ).measurable
  have hm2 : Measurable (fun s : ℝ ↦ (2 : ℝ≥0∞) * ENNReal.ofReal (gaussBilin s μ ν)) :=
    (ENNReal.measurable_ofReal.comp (continuous_gaussBilin μ ν).measurable).const_mul 2
  rw [coulombEnergyENNReal_eq_bilinear, coulombEnergyENNReal_eq_bilinear,
    coulombBilinearENNReal_eq_gaussBilin μ μ, coulombBilinearENNReal_eq_gaussBilin ν ν,
    coulombBilinearENNReal_eq_gaussBilin μ ν, ← mul_add, mul_left_comm, ← mul_add,
    ← lintegral_const_mul' (2 : ℝ≥0∞) _ (by norm_num), ← lintegral_add_left hm1,
    ← lintegral_add_left hm2]
  congr 1; refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have hnn : ∀ ρ₁ ρ₂ : Measure E2, 0 ≤ gaussBilin s ρ₁ ρ₂ := fun _ _ ↦
    integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ Real.exp_nonneg _
  have hdiff_nn : 0 ≤ gaussBilin s μ μ - 2 * gaussBilin s μ ν + gaussBilin s ν ν := by
    rw [gaussBilin_diff_eq hs μ ν]
    exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (hnn μ μ) (hnn ν ν),
    ← ENNReal.ofReal_add (mul_nonneg zero_le_two (hnn μ ν)) hdiff_nn]
  congr 1; ring

/-- Finiteness of the bilinear 2D Coulomb interaction between finite-energy finite measures. -/
theorem coulombBilinearENNReal_lt_top {μ ν : Measure E2} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : coulombEnergyENNReal μ < ⊤) (hν : coulombEnergyENNReal ν < ⊤) :
    coulombBilinearENNReal μ ν < ⊤ := by
  have h2 : 2 * coulombBilinearENNReal μ ν ≤ coulombEnergyENNReal μ + coulombEnergyENNReal ν := by
    rw [coulombEnergy_add_eq μ ν]; exact le_self_add
  exact lt_of_le_of_lt (le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0∞) ≤ 2))
    (lt_of_le_of_lt h2 (ENNReal.add_lt_top.mpr ⟨hμ, hν⟩))

/-- Strict positive definiteness of the 2D Coulomb energy on finite Borel measures of finite
Coulomb energy. -/
theorem coulombEnergy_strict_posDef {μ ν : Measure E2} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : coulombEnergyENNReal μ < ⊤) (hν : coulombEnergyENNReal ν < ⊤) :
    0 ≤ (coulombEnergyENNReal μ).toReal - 2 * (coulombBilinearENNReal μ ν).toReal +
        (coulombEnergyENNReal ν).toReal ∧
      ((coulombEnergyENNReal μ).toReal - 2 * (coulombBilinearENNReal μ ν).toReal +
        (coulombEnergyENNReal ν).toReal = 0 ↔ μ = ν) := by
  have hμν := coulombBilinearENNReal_lt_top hμ hν; have hQ_eq := coulombEnergy_add_eq μ ν
  have hmeas_diff : Measurable (fun s : ℝ ↦
      ENNReal.ofReal (gaussBilin s μ μ - 2 * gaussBilin s μ ν + gaussBilin s ν ν)) :=
    ENNReal.measurable_ofReal.comp ((((continuous_gaussBilin μ μ).sub
      ((continuous_gaussBilin μ ν).const_mul 2)).add (continuous_gaussBilin ν ν)).measurable)
  have hQ_lt : ∫⁻ s in Ioi (0 : ℝ),
      ENNReal.ofReal (gaussBilin s μ μ - 2 * gaussBilin s μ ν + gaussBilin s ν ν) < ⊤ := by
    by_contra htop; push Not at htop
    exact (ENNReal.add_lt_top.mpr ⟨hμ, hν⟩).ne (by
      rw [hQ_eq, top_le_iff.mp htop,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne', add_top])
  have hQ_real : (coulombEnergyENNReal μ).toReal - 2 * (coulombBilinearENNReal μ ν).toReal +
      (coulombEnergyENNReal ν).toReal =
      (ENNReal.ofReal (2 / Real.sqrt π) * ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (gaussBilin s μ μ - 2 * gaussBilin s μ ν + gaussBilin s ν ν)).toReal := by
    have hto := congrArg ENNReal.toReal hQ_eq
    rw [ENNReal.toReal_add hμ.ne hν.ne, ENNReal.toReal_add
      (ENNReal.mul_ne_top (by norm_num) hμν.ne)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQ_lt.ne), ENNReal.toReal_mul,
      show (2 : ℝ≥0∞).toReal = 2 by norm_num] at hto; linarith
  refine ⟨by rw [hQ_real]; exact ENNReal.toReal_nonneg, ⟨fun hzero ↦ ?_, fun heq ↦ by
    subst heq; rw [coulombEnergyENNReal_eq_bilinear]; ring⟩⟩
  rw [hQ_real, ENNReal.toReal_eq_zero_iff] at hzero
  have hzero' : ∫⁻ s in Ioi (0 : ℝ),
      ENNReal.ofReal (gaussBilin s μ μ - 2 * gaussBilin s μ ν + gaussBilin s ν ν) = 0 :=
    hzero.elim
      (fun h ↦ (mul_eq_zero.mp h).resolve_left (ENNReal.ofReal_pos.mpr (by positivity)).ne')
      (fun h ↦ False.elim ((ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQ_lt.ne) h))
  have : NeZero (volume.restrict (Ioi (0 : ℝ))) := ⟨fun h0 ↦ by
    have := congrArg (fun m : Measure ℝ ↦ m Set.univ) h0; simp [Real.volume_Ioi] at this⟩
  obtain ⟨s, hs0, hs_zero⟩ :=
    ((ae_restrict_mem measurableSet_Ioi).and ((lintegral_eq_zero_iff hmeas_diff).mp hzero')).exists
  have hs0' : 0 < s := mem_Ioi.mp hs0
  have hdiff_nn : 0 ≤ gaussBilin s μ μ - 2 * gaussBilin s μ ν + gaussBilin s ν ν := by
    rw [gaussBilin_diff_eq hs0' μ ν]
    exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)
  have hdiff0 : gaussBilin s μ μ - 2 * gaussBilin s μ ν + gaussBilin s ν ν = 0 :=
    le_antisymm (ENNReal.ofReal_eq_zero.mp hs_zero) hdiff_nn
  rw [gaussBilin_diff_eq hs0' μ ν, mul_eq_zero] at hdiff0
  have hint0 := hdiff0.resolve_left (by positivity : (4 * π * s ^ 2)⁻¹ ≠ 0)
  have hcont_cf : Continuous (fun ξ : E2 ↦
      Real.exp (-(4 * s ^ 2)⁻¹ * ‖ξ‖ ^ 2) * ‖charFun μ ξ - charFun ν ξ‖ ^ 2) :=
    (by fun_prop : Continuous fun ξ : E2 ↦ Real.exp (-(4 * s ^ 2)⁻¹ * ‖ξ‖ ^ 2)).mul
      (((continuous_charFun (μ := μ)).sub (continuous_charFun (μ := ν))).norm.pow 2)
  have hint_cf : Integrable (fun ξ : E2 ↦
      Real.exp (-(4 * s ^ 2)⁻¹ * ‖ξ‖ ^ 2) * ‖charFun μ ξ - charFun ν ξ‖ ^ 2) volume := by
    refine ((integrable_exp_neg_mul_norm_sq_2D (b := (4 * s ^ 2)⁻¹) (by positivity)).const_mul
      (((μ Set.univ).toReal + (ν Set.univ).toReal) ^ 2)).mono' hcont_cf.aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    have htri := (norm_sub_le (charFun μ ξ) (charFun ν ξ)).trans
      (add_le_add (norm_charFun_le μ ξ) (norm_charFun_le ν ξ))
    nlinarith [norm_nonneg (charFun μ ξ - charFun ν ξ)]
  have hall_ξ := (hcont_cf.ae_eq_iff_eq (μ := volume) continuous_const).mp
    ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ by positivity) hint_cf).mp hint0)
  exact Measure.ext_of_charFun (funext fun ξ ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (congrFun hall_ξ ξ)).resolve_left (Real.exp_pos _).ne'))))

/-- Lower bound for 2D Coulomb energy among probability measures supported on `closedBall 0 1`. -/
theorem coulombEnergyENNReal_le_of_supported_closedBall {μ : Measure E2} [IsProbabilityMeasure μ]
    (hsupp : μ (Metric.closedBall (0 : E2) 1)ᶜ = 0) :
    ENNReal.ofReal (π / 2) ≤ coulombEnergyENNReal μ := by
  by_cases htop : coulombEnergyENNReal μ = ⊤
  · rw [htop]; exact le_top
  · have hμ : coulombEnergyENNReal μ < ⊤ := lt_top_iff_ne_top.mpr htop
    have hpd := (coulombEnergy_strict_posDef hμ
      (coulombEnergyENNReal_electrifiedDiskMeasure ▸ ENNReal.ofReal_lt_top)).1
    rw [coulombBilinearENNReal_electrifiedDiskMeasure_of_supported hsupp,
      coulombEnergyENNReal_electrifiedDiskMeasure, ENNReal.toReal_ofReal (by positivity)] at hpd
    rw [← ENNReal.ofReal_toReal hμ.ne]; exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Uniqueness of Copson's electrified disk measure as the minimizer of the 2D Coulomb energy
among probability measures supported on `Metric.closedBall 0 1`. -/
theorem coulombEnergyENNReal_eq_iff_eq_electrifiedDiskMeasure {μ : Measure E2}
    [IsProbabilityMeasure μ] (hsupp : μ (Metric.closedBall (0 : E2) 1)ᶜ = 0) :
    coulombEnergyENNReal μ = ENNReal.ofReal (π / 2) ↔ μ = electrifiedDiskMeasure := by
  refine ⟨fun heq ↦ (coulombEnergy_strict_posDef (heq ▸ ENNReal.ofReal_lt_top)
    (coulombEnergyENNReal_electrifiedDiskMeasure ▸ ENNReal.ofReal_lt_top)).2.mp ?_,
    fun h ↦ h ▸ coulombEnergyENNReal_electrifiedDiskMeasure⟩
  rw [heq, coulombBilinearENNReal_electrifiedDiskMeasure_of_supported hsupp,
    coulombEnergyENNReal_electrifiedDiskMeasure, ENNReal.toReal_ofReal (by positivity)]; ring

/-- Weak lower semicontinuity of the 2D Coulomb energy on `ProbabilityMeasure`. -/
theorem lowerSemicontinuous_coulombEnergyENNReal :
    LowerSemicontinuous (fun μ : ProbabilityMeasure E2 ↦ coulombEnergyENNReal μ.toMeasure) := by
  let K : ℕ → BoundedContinuousFunction (E2 × E2) ℝ := fun n ↦
    BoundedContinuousFunction.mkOfBound
      ⟨fun p ↦ (‖p.1 - p.2‖ + ((n : ℝ) + 1)⁻¹)⁻¹,
        ((continuous_norm.comp (continuous_fst.sub continuous_snd)).add continuous_const).inv₀
          fun p ↦ (add_pos_of_nonneg_of_pos (norm_nonneg _) (by positivity)).ne'⟩
      ((n : ℝ) + 1) fun p q ↦ by
        have hle : ∀ r : E2 × E2, 0 ≤ (‖r.1 - r.2‖ + ((n : ℝ) + 1)⁻¹)⁻¹ ∧
            (‖r.1 - r.2‖ + ((n : ℝ) + 1)⁻¹)⁻¹ ≤ (n : ℝ) + 1 := fun r ↦
          ⟨by positivity, (inv_anti₀ (by positivity)
            (le_add_of_nonneg_left (norm_nonneg _))).trans_eq (inv_inv _)⟩
        rw [Real.dist_eq, abs_le]; dsimp only [ContinuousMap.coe_mk]
        constructor <;> linarith [hle p, hle q]
  have hK_mono : Monotone (fun n p ↦ ENNReal.ofReal (K n p)) := fun m n hmn p ↦
    ENNReal.ofReal_le_ofReal (inv_anti₀ (add_pos_of_nonneg_of_pos (norm_nonneg _) (by positivity))
      (add_le_add_right (inv_anti₀ (by positivity) (by gcongr)) _))
  have hK_sup : ∀ p : E2 × E2, coulombKernelENNReal p.1 p.2 = ⨆ n, ENNReal.ofReal (K n p) :=
    fun p ↦ le_antisymm (by
      by_cases h : p.1 = p.2
      · rw [h, coulombKernelENNReal_self, top_le_iff, eq_top_iff]
        refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
        obtain ⟨n, hn⟩ := exists_nat_gt c.toReal
        calc c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hc.ne_top).symm
          _ ≤ ENNReal.ofReal (K n p) := ENNReal.ofReal_le_ofReal (by simp [K, h, inv_inv]; linarith)
          _ ≤ ⨆ n, ENNReal.ofReal (K n p) := le_iSup (fun n ↦ ENNReal.ofReal (K n p)) n
      · have hpos : 0 < ‖p.1 - p.2‖ := norm_sub_pos_iff.mpr h
        rw [coulombKernelENNReal_of_ne h]
        have hlim : Tendsto (fun n : ℕ ↦ (‖p.1 - p.2‖ + ((n : ℝ) + 1)⁻¹)⁻¹) atTop
            (𝓝 ‖p.1 - p.2‖⁻¹) := by
          have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using
            ((tendsto_const_nhds (x := ‖p.1 - p.2‖)).add h0).inv₀ (by simpa using hpos.ne')
        exact le_of_tendsto_of_tendsto' (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim)
          tendsto_const_nhds fun n ↦ le_iSup (fun n ↦ ENNReal.ofReal (K n p)) n)
      (iSup_le fun n ↦ by
        rw [coulombKernelENNReal_def]; by_cases h : p.1 = p.2
        · rw [h, sub_self, norm_zero, ENNReal.ofReal_zero, ENNReal.inv_zero]; exact le_top
        · rw [← ENNReal.ofReal_inv_of_pos (norm_sub_pos_iff.mpr h)]
          exact ENNReal.ofReal_le_ofReal (inv_anti₀ (norm_sub_pos_iff.mpr h)
            (le_add_of_nonneg_right (by positivity))))
  have hrep : (fun μ : ProbabilityMeasure E2 ↦ coulombEnergyENNReal μ.toMeasure) =
      fun μ ↦ ⨆ n, ENNReal.ofReal (∫ p, K n p ∂(μ.prod μ).toMeasure) := by
    ext μ; rw [coulombEnergyENNReal_eq_bilinear, coulombBilinearENNReal_def,
      ← lintegral_prod _ measurable_coulombKernelENNReal.aemeasurable]; simp_rw [hK_sup]
    have hmK : ∀ n, Measurable (fun p : E2 × E2 ↦ ENNReal.ofReal (K n p)) := fun n ↦
      ENNReal.measurable_ofReal.comp (K n).continuous.measurable
    rw [lintegral_iSup hmK hK_mono]
    congr 1; ext n; change _ = ENNReal.ofReal (∫ p, K n p ∂(μ.toMeasure.prod μ.toMeasure))
    rw [ofReal_integral_eq_lintegral_ofReal ((K n).integrable _)
      (ae_of_all _ fun _ ↦ inv_nonneg.mpr (add_nonneg (norm_nonneg _) (by positivity)))]
  rw [hrep]; refine lowerSemicontinuous_iSup fun n ↦ Continuous.lowerSemicontinuous ?_
  exact ENNReal.continuous_ofReal.comp
    ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction (K n)).comp
      (ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id)))

/-! ### Non-vacuity witnesses -/

/-- Positive non-vacuity witness: Copson's electrified disk potential at `0` equals `π / 2`. -/
theorem coulombPotentialENNReal_electrifiedDiskMeasure_zero :
    coulombPotentialENNReal electrifiedDiskMeasure 0 = ENNReal.ofReal (π / 2) :=
  coulombPotentialENNReal_electrifiedDiskMeasure (by simp [Metric.mem_closedBall])

/-- Non-minimizer witness: `Measure.dirac 0` is a probability measure supported on
`Metric.closedBall 0 1` that strictly exceeds the minimum 2D Coulomb energy `π / 2` and hence is
distinct from `electrifiedDiskMeasure`. -/
theorem coulombEnergyENNReal_ne_electrifiedDiskMeasure_of_dirac :
    coulombEnergyENNReal (Measure.dirac (0 : E2)) ≠ ENNReal.ofReal (π / 2) ∧
      Measure.dirac (0 : E2) ≠ electrifiedDiskMeasure := by
  have hne : coulombEnergyENNReal (Measure.dirac (0 : E2)) ≠ ENNReal.ofReal (π / 2) := by
    rw [coulombEnergyENNReal_dirac_zero]; exact ENNReal.top_ne_ofReal
  have hsupp : (Measure.dirac (0 : E2)) (Metric.closedBall (0 : E2) 1)ᶜ = 0 := by
    simp [Metric.mem_closedBall]
  exact ⟨hne, mt (coulombEnergyENNReal_eq_iff_eq_electrifiedDiskMeasure hsupp).mpr hne⟩

end PaperLib.ExponentialPotential
