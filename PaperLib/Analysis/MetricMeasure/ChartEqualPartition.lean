module

public import PaperLib.Analysis.MetricMeasure.EqualMeasurePartition
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Hausdorff
import TauCeti.MeasureTheory.Covering.HausdorffDensity

/-!
# Bi-Lipschitz Chart and Symmetric-Sector Equal-Measure Partitions

This module provides general metric-measure infrastructure for constructing diameter-bounded
equal-measure partitions via bi-Lipschitz charts from the unit cube `[-1, 1]^D`.

All results are proved under standard Lean axioms.

## Main declarations

* `MetricMeasure.closedBall_bounds_of_zonal_integral`,
  `MetricMeasure.real_closedBall_of_zonal_integral`,
  `MetricMeasure.volume_unitCube_abs_eq_one_eq_zero`,
  `MetricMeasure.hasBoxVolumeBounds_of_zonal_ball_bounds`: transfer of two-sided zonal integral
  formulas to Ahlfors-type closed-ball bounds and `MetricMeasure.HasBoxVolumeBounds` via
  `D`-dimensional Hausdorff measure.
* `MetricMeasure.measurable_ite_of_continuousOn_isOpen`, `MetricMeasure.sector_partition_of_coords`,
  `MetricMeasure.exists_equalMeasure_partition_of_charts`,
  `MetricMeasure.exists_equalMeasure_partition_of_symm_chart`: gluing of coordinate-sector box
  partitions sharing a common top corner into global equal-measure `N`-partitions of diameter
  `O(N ^ (-1 / D))`, including symmetric chart transport.
* `MetricMeasure.cubeToKVec`, `MetricMeasure.KVecToCube`, `MetricMeasure.KVecToCube_cubeToKVec`,
  `MetricMeasure.cubeToKVec_KVecToCube`, `MetricMeasure.dist_cubeToKVec_le`,
  `MetricMeasure.dist_KVecToCube_le`, `MetricMeasure.swapMatrix`: explicit bi-Lipschitz
  homeomorphisms between `[-1, 1]^(β * n)` and closed unit polydiscs in `Fin n → K`,
  perturbation bounds, and coordinate swap matrices.
-/

public section

noncomputable section

open Metric MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace MetricMeasure

/-! ### 1. Zonal Ball Bounds and Hausdorff Box-Volume Transfer -/

/-- Two-sided polynomial ball-volume bounds `c₁ r^D ≤ μ(B(x,r)) ≤ c₂ r^D` on `(0, π/2]` from
a zonal integral formula with weight `sin^a θ cos^b θ` (`D = a + 1 ≥ 1`). -/
theorem closedBall_bounds_of_zonal_integral {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) {D a b : ℕ} (hD : 1 ≤ D) (ha : D = a + 1)
    {C_zonal : ℝ} (hC : 0 < C_zonal)
    (hzonal : ∀ (x : X) {r : ℝ}, r ∈ Set.Icc (0 : ℝ) (Real.pi / 2) →
      μ.real (Metric.closedBall x r) =
        C_zonal * ∫ θ in (0 : ℝ)..r, Real.sin θ ^ a * Real.cos θ ^ b) :
    let c₁ := C_zonal * ((2 / Real.pi) ^ a * (Real.sqrt 2 / 2) ^ b / ((D : ℝ) * (2 : ℝ) ^ D))
    let c₂ := C_zonal / (D : ℝ)
    0 < c₁ ∧ 0 < c₂ ∧
      ∀ (x : X) {r : ℝ}, 0 < r → r ≤ Real.pi / 2 →
        c₁ * r ^ D ≤ μ.real (Metric.closedBall x r) ∧
          μ.real (Metric.closedBall x r) ≤ c₂ * r ^ D := by
  intro c₁ c₂
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  refine ⟨by positivity, by positivity, fun x r hr0 hrpi ↦ ?_⟩
  rw [hzonal x ⟨hr0.le, hrpi⟩]
  have hsc : Continuous fun θ : ℝ ↦ Real.sin θ ^ a * Real.cos θ ^ b := by fun_prop
  have hpow : Continuous fun θ : ℝ ↦ θ ^ a := by fun_prop
  have hpow_int : ∀ t : ℝ, ∫ θ in (0 : ℝ)..t, θ ^ a = t ^ D / (D : ℝ) := fun t ↦ by
    rw [integral_pow, zero_pow (by omega), sub_zero, ha]; push_cast; rfl
  have hupper : ∫ θ in (0 : ℝ)..r, Real.sin θ ^ a * Real.cos θ ^ b ≤ r ^ D / (D : ℝ) := by
    rw [← hpow_int r]
    refine intervalIntegral.integral_mono_on hr0.le (hsc.intervalIntegrable 0 r)
      (hpow.intervalIntegrable 0 r) fun θ hθ ↦ ?_
    have hs0 := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hc0 := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.trans hrpi⟩
    simpa only [one_pow, mul_one] using mul_le_mul (pow_le_pow_left₀ hs0 (Real.sin_le hθ.1) a)
      (pow_le_pow_left₀ hc0 (Real.cos_le_one θ) b) (pow_nonneg hc0 b) (pow_nonneg hθ.1 a)
  have hlower : ((2 / Real.pi) ^ a * (Real.sqrt 2 / 2) ^ b / ((D : ℝ) * (2 : ℝ) ^ D)) * r ^ D ≤
      ∫ θ in (0 : ℝ)..r, Real.sin θ ^ a * Real.cos θ ^ b := by
    let k : ℝ := (2 / Real.pi) ^ a * (Real.sqrt 2 / 2) ^ b
    have hr2 : 0 < r / 2 := half_pos hr0
    have hsplit : ∫ θ in (0 : ℝ)..r, Real.sin θ ^ a * Real.cos θ ^ b =
        (∫ θ in (0 : ℝ)..(r / 2), Real.sin θ ^ a * Real.cos θ ^ b) +
          ∫ θ in (r / 2)..r, Real.sin θ ^ a * Real.cos θ ^ b :=
      (intervalIntegral.integral_add_adjacent_intervals (hsc.intervalIntegrable 0 (r / 2))
        (hsc.intervalIntegrable (r / 2) r)).symm
    have hnn2 : 0 ≤ ∫ θ in (r / 2)..r, Real.sin θ ^ a * Real.cos θ ^ b :=
      intervalIntegral.integral_nonneg (half_le_self hr0.le) fun θ hθ ↦ mul_nonneg
        (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (hr2.le.trans hθ.1)
          (by linarith [hθ.2, Real.pi_pos])) a)
        (pow_nonneg (Real.cos_nonneg_of_mem_Icc
          ⟨by linarith [hr2.le.trans hθ.1, Real.pi_pos], hθ.2.trans hrpi⟩) b)
    have hhalf :
        k * ((r / 2) ^ D / (D : ℝ)) ≤
          ∫ θ in (0 : ℝ)..(r / 2), Real.sin θ ^ a * Real.cos θ ^ b := by
      rw [← hpow_int (r / 2), ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hr2.le
        ((continuous_const.mul hpow).intervalIntegrable 0 (r / 2))
        (hsc.intervalIntegrable 0 (r / 2)) fun θ hθ ↦ ?_
      have hθ4 : θ ≤ Real.pi / 4 := by linarith [hθ.2, hrpi]
      have hθ2 : θ ≤ Real.pi / 2 := by linarith [hθ4, Real.pi_pos]
      have hcos : Real.sqrt 2 / 2 ≤ Real.cos θ := by
        rw [← Real.cos_pi_div_four]
        exact Real.cos_le_cos_of_nonneg_of_le_pi hθ.1 (by linarith [hθ4, Real.pi_pos]) hθ4
      calc k * θ ^ a = ((2 / Real.pi) * θ) ^ a * (Real.sqrt 2 / 2) ^ b := by
            dsimp [k]; rw [mul_pow]; ring
        _ ≤ Real.sin θ ^ a * Real.cos θ ^ b := mul_le_mul
            (pow_le_pow_left₀ (mul_nonneg (by positivity) hθ.1) (Real.mul_le_sin hθ.1 hθ2) a)
            (pow_le_pow_left₀ (by positivity) hcos b) (by positivity)
            (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1
              (by linarith [hθ2, Real.pi_pos])) a)
    linarith [hsplit, hnn2, hhalf,
      show (k / ((D : ℝ) * (2 : ℝ) ^ D)) * r ^ D = k * ((r / 2) ^ D / (D : ℝ)) from by
        rw [div_pow]; ring]
  exact ⟨by dsimp [c₁]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlower hC.le,
    (mul_le_mul_of_nonneg_left hupper hC.le).trans_eq (by dsimp [c₂]; ring)⟩

/-- Express `μ.real (Metric.closedBall y r)` as an interval integral from a zonal integral formula
on `[0, π/2]`. -/
theorem real_closedBall_of_zonal_integral {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X)
    {a b : ℕ} {C_zonal : ℝ}
    (hzonal : ∀ (y : X) {f : ℝ → ℝ}, Measurable f →
      (∃ C : ℝ, ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), |f θ| ≤ C) →
      ∫ x, f (dist y x) ∂μ =
        C_zonal * ∫ θ in (0 : ℝ)..(Real.pi / 2), f θ * Real.sin θ ^ a * Real.cos θ ^ b)
    (y : X) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    μ.real (Metric.closedBall y r) =
      C_zonal * ∫ θ in (0 : ℝ)..r, Real.sin θ ^ a * Real.cos θ ^ b := by
  classical
  let f : ℝ → ℝ := Set.indicator (Set.Iic r) fun _ ↦ (1 : ℝ)
  have hL : ∫ x, f (dist y x) ∂μ = μ.real (Metric.closedBall y r) := by
    rw [show (fun x ↦ f (dist y x)) = (Metric.closedBall y r).indicator (fun _ ↦ 1) from by
      ext x; simp only [f, Set.indicator_apply, Set.mem_Iic, Metric.mem_closedBall, dist_comm y x],
      MeasureTheory.integral_indicator measurableSet_closedBall,
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
  have hint_fg : IntervalIntegrable (fun θ ↦ f θ * Real.sin θ ^ a * Real.cos θ ^ b) volume 0
      (Real.pi / 2) := by
    rw [show (fun θ ↦ f θ * Real.sin θ ^ a * Real.cos θ ^ b) =
        (Set.Iic r).indicator (fun θ ↦ Real.sin θ ^ a * Real.cos θ ^ b) from by
      ext θ; simp [f, Set.indicator_apply],
      intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
    exact (((Real.continuous_sin.pow a).mul (Real.continuous_cos.pow b)).intervalIntegrable
      0 _).1.indicator measurableSet_Iic
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hint_fg.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le hr.1 hr.2)))
    (hint_fg.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hr.1 hr.2)
      Set.right_mem_uIcc))).symm
  have hI1 : ∫ θ in (0 : ℝ)..r, f θ * Real.sin θ ^ a * Real.cos θ ^ b =
      ∫ θ in (0 : ℝ)..r, Real.sin θ ^ a * Real.cos θ ^ b := by
    rw [intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hr.1]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ by simp [f, hθ.2]
  have hI2 : ∫ θ in r..(Real.pi / 2), f θ * Real.sin θ ^ a * Real.cos θ ^ b = 0 := by
    rw [intervalIntegral.integral_of_le hr.2]
    exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun θ hθ ↦ by
      simp [f, not_le.mpr hθ.1]
  rw [← hL, hzonal y (measurable_const.indicator measurableSet_Iic)
    ⟨1, fun θ _ ↦ by by_cases hθ : θ ≤ r <;> simp [hθ]⟩, hsplit, hI1, hI2, add_zero]

private lemma volume_real_coordBox {D : ℕ} {u v : Fin D → ℝ} (huv : ∀ i, u i ≤ v i) :
    (volume : Measure (Fin D → ℝ)).real (coordBox u v) = ∏ i, (v i - u i) := by
  have hpi : coordBox u v = Set.Icc u v := by
    ext x; simp only [mem_coordBox_iff, Set.mem_Icc, Pi.le_def]
    exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩, fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩⟩
  rw [Measure.real, hpi, Real.volume_Icc_pi_toReal huv]

private lemma volume_unitCube_hyperplane_eq_zero {D : ℕ} (i : Fin D) (c : ℝ) :
    (volume : Measure (Fin D → ℝ)) { u ∈ unitCube D | u i = c } = 0 := by
  by_cases hc : c ∈ Set.Icc (-1 : ℝ) 1
  · let a := Function.update (fun _ : Fin D ↦ (-1 : ℝ)) i c
    let b := Function.update (fun _ : Fin D ↦ (1 : ℝ)) i c
    have hab : ∀ j, a j ≤ b j := fun j ↦ by by_cases hj : j = i <;> simp [a, b, hj]
    have hsub : { u ∈ unitCube D | u i = c } ⊆ coordBox a b := fun u ⟨hu, huc⟩ ↦ by
      rw [mem_coordBox_iff]; intro j; by_cases hj : j = i
      · subst hj; simp [a, b, huc]
      · simpa [a, b, hj] using mem_unitCube_iff.mp hu j
    have hreal : (volume : Measure (Fin D → ℝ)).real (coordBox a b) = 0 := by
      rw [volume_real_coordBox hab]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [a, b])
    exact measure_mono_null hsub (by
      simpa [Measure.real, ENNReal.ofReal_toReal (isCompact_coordBox a b).measure_lt_top.ne] using
        congrArg ENNReal.ofReal hreal)
  · rw [show { u ∈ unitCube D | u i = c } = ∅ from by
      ext u; simp only [Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hu huc; exact hc (huc ▸ (mem_unitCube_iff.mp hu) i), measure_empty]

/-- The boundary faces `{u ∈ unitCube D | ∃ i, |u i| = 1}` have Lebesgue measure zero. -/
theorem volume_unitCube_abs_eq_one_eq_zero (D : ℕ) :
    (volume : Measure (Fin D → ℝ)) { u ∈ unitCube D | ∃ i : Fin D, |u i| = 1 } = 0 := by
  refine measure_mono_null (fun u ⟨hu, i, hi⟩ ↦ Set.mem_iUnion.mpr ⟨i, ?_⟩)
    (measure_iUnion_null fun i ↦ measure_union_null
      (volume_unitCube_hyperplane_eq_zero i 1) (volume_unitCube_hyperplane_eq_zero i (-1)))
  rcases abs_eq zero_le_one |>.mp hi with h1 | h1 <;> [exact Or.inl ⟨hu, h1⟩; exact Or.inr ⟨hu, h1⟩]

private lemma measure_le_hausdorffMeasure_of_ball_upper {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {D : ℕ} {c₂ r₀ : ℝ} (hc₂ : 0 < c₂) (hr₀ : 0 < r₀)
    (hball : ∀ (x : X) {r : ℝ}, 0 < r → r ≤ r₀ → μ.real (Metric.closedBall x r) ≤ c₂ * r ^ D)
    (A : Set X) : μ A ≤ ENNReal.ofReal c₂ * μH[(D : ℝ)] A := by
  have hc_hi : 0 < c₂ / (2 : ℝ) ^ D := by positivity
  let c : ℝ≥0∞ := ENNReal.ofReal (c₂ / (2 : ℝ) ^ D)
  have hres := Measure.measure_le_mul_hausdorffMeasure μ (ENNReal.ofReal_ne_zero_iff.mpr hc_hi)
    ENNReal.ofReal_ne_top (A := A) (c := c) fun x _ ↦
      Filter.eventually_of_mem (Ioo_mem_nhdsGT hr₀) fun r hr ↦ by
        rw [← ENNReal.ofReal_toReal (measure_lt_top μ _).ne]
        refine (ENNReal.ofReal_le_ofReal (hball x hr.1 hr.2.le)).trans_eq ?_
        rw [ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (mul_nonneg zero_le_two hr.1.le),
          ← ENNReal.ofReal_mul hc_hi.le]
        congr 1; rw [mul_pow]; field_simp
  rwa [show (2 : ℝ≥0∞) ^ (D : ℝ) * c = ENNReal.ofReal c₂ from by
    dsimp [c]; rw [ENNReal.rpow_natCast, show (2 : ℝ≥0∞) ^ D = ENNReal.ofReal ((2 : ℝ) ^ D) from by
        rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_mul (pow_nonneg zero_le_two D)]; congr 1; field_simp] at hres

/-- Transfer two-sided Ahlfors-type closed-ball bounds along a bi-Lipschitz chart on `unitCube D`
to `HasBoxVolumeBounds` for the pushforward measure `(μ.restrict S).map ψ`. -/
theorem hasBoxVolumeBounds_of_zonal_ball_bounds {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [μ.OuterRegular]
    {D : ℕ} {c₁ c₂ r₀ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hr₀ : 0 < r₀)
    (hball : ∀ (x : X) {r : ℝ}, 0 < r → r ≤ r₀ →
      c₁ * r ^ D ≤ μ.real (Metric.closedBall x r) ∧
        μ.real (Metric.closedBall x r) ≤ c₂ * r ^ D)
    {S : Set X}
    {L₁ L₂ : ℝ≥0} (hL₂ : 0 < L₂)
    (φ : (Fin D → ℝ) → X) (hφ_lip : LipschitzOnWith L₁ φ (unitCube D))
    (hφ_anti : ∀ u ∈ unitCube D, ∀ v ∈ unitCube D, dist u v ≤ (L₂ : ℝ) * dist (φ u) (φ v))
    (ψ : X → (Fin D → ℝ)) (hψm : Measurable ψ)
    (hψu : ∀ x ∈ S, ψ x ∈ unitCube D) (hφψ : ∀ x ∈ S, φ (ψ x) = x)
    (hnull : (volume : Measure (Fin D → ℝ)) { u ∈ unitCube D | φ u ∉ S } = 0) :
    HasBoxVolumeBounds D ((c₁ / (2 : ℝ) ^ D) / (L₂ : ℝ) ^ D) (c₂ * (L₁ : ℝ) ^ D)
      ((μ.restrict S).map ψ) := by
  have hc_lo : 0 < c₁ / (2 : ℝ) ^ D := by positivity
  have hcoe_pow : ∀ r : ℝ≥0, (r : ℝ≥0∞) ^ (D : ℝ) = ENNReal.ofReal ((r : ℝ) ^ D) := fun r ↦ by
    rw [ENNReal.rpow_natCast, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_pow r.2 D).symm
  have hH_upper := measure_le_hausdorffMeasure_of_ball_upper μ hc₂ hr₀ fun x {r} hr0 hr ↦
    (hball x hr0 hr).2
  have hH_lower : ∀ A : Set X, ENNReal.ofReal (c₁ / (2 : ℝ) ^ D) * μH[(D : ℝ)] A ≤ μ A :=
    fun A ↦ Measure.mul_hausdorffMeasure_le_measure μ (by positivity) fun x _ ↦
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hr₀) fun r hr ↦ by
        rw [← ENNReal.ofReal_toReal (measure_lt_top μ _).ne]
        refine le_trans ?_ (ENNReal.ofReal_le_ofReal (hball x hr.1 hr.2.le).1)
        rw [ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (mul_nonneg zero_le_two hr.1.le),
          ← ENNReal.ofReal_mul hc_lo.le]
        exact le_of_eq (by congr 1; rw [mul_pow]; field_simp)).frequently
  have hψ_lip : LipschitzOnWith L₂ ψ S := by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy
    simpa only [hφψ x hx, hφψ y hy] using hφ_anti (ψ x) (hψu x hx) (ψ y) (hψu y hy)
  rw [hasBoxVolumeBounds_iff]; intro u v huv
  have hBsub := coordBox_subset_unitCube (fun i ↦ (huv i).1) (fun i ↦ (huv i).2.2)
  have hprod_nn : 0 ≤ ∏ i : Fin D, (v i - u i) :=
    Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (huv i).2.1
  have hvolB : (volume : Measure (Fin D → ℝ)) (coordBox u v) =
      ENNReal.ofReal (∏ i, (v i - u i)) := by
    rw [← ENNReal.ofReal_toReal (isCompact_coordBox u v).measure_lt_top.ne,
      ← volume_real_coordBox fun i ↦ (huv i).2.1]; rfl
  have hHB : μH[(D : ℝ)] (coordBox u v) = (volume : Measure (Fin D → ℝ)) (coordBox u v) := by
    rw [show (D : ℝ) = (Fintype.card (Fin D) : ℝ) by simp, MeasureTheory.hausdorffMeasure_pi_real]
  set A : Set X := S ∩ ψ ⁻¹' coordBox u v
  have hmap_real : ((μ.restrict S).map ψ).real (coordBox u v) = μ.real A := by
    simp only [Measure.real, Measure.map_apply hψm (measurableSet_coordBox u v),
      Measure.restrict_apply (hψm (measurableSet_coordBox u v))]
    congr 2; ext x; simp [A, and_comm]
  refine ⟨?_, ?_⟩
  · have hB_cov : coordBox u v ⊆ ψ '' A ∪ { w ∈ unitCube D | φ w ∉ S } := fun w hw ↦ by
      by_cases hφS : φ w ∈ S
      · have hψφ : ψ (φ w) = w := dist_eq_zero.mp (le_antisymm
          ((hφ_anti _ (hψu _ hφS) _ (hBsub hw)).trans_eq
            (by rw [hφψ (φ w) hφS, dist_self, mul_zero])) dist_nonneg)
        exact Or.inl ⟨φ w, ⟨hφS, by rwa [Set.mem_preimage, hψφ]⟩, hψφ⟩
      · exact Or.inr ⟨hBsub hw, hφS⟩
    have hvol_le : (volume : Measure (Fin D → ℝ)) (coordBox u v) ≤
        (L₂ : ℝ≥0∞) ^ (D : ℝ) * μH[(D : ℝ)] A := by
      calc (volume : Measure (Fin D → ℝ)) (coordBox u v)
          ≤ (volume : Measure (Fin D → ℝ)) (ψ '' A) +
              (volume : Measure (Fin D → ℝ)) { w ∈ unitCube D | φ w ∉ S } :=
            (measure_mono hB_cov).trans (measure_union_le _ _)
        _ = μH[(D : ℝ)] (ψ '' A) := by
            rw [hnull, add_zero, show (D : ℝ) = (Fintype.card (Fin D) : ℝ) by simp,
              MeasureTheory.hausdorffMeasure_pi_real]
        _ ≤ (L₂ : ℝ≥0∞) ^ (D : ℝ) * μH[(D : ℝ)] A :=
            (hψ_lip.mono Set.inter_subset_left).hausdorffMeasure_image_le (by positivity)
    have hE_prod : ENNReal.ofReal (((c₁ / (2 : ℝ) ^ D) / (L₂ : ℝ) ^ D) * ∏ i, (v i - u i)) ≤
        μ A := by
      have hL2_inv : ENNReal.ofReal (((c₁ / (2 : ℝ) ^ D) / (L₂ : ℝ) ^ D) * ∏ i, (v i - u i)) =
          ENNReal.ofReal (c₁ / (2 : ℝ) ^ D) * ((L₂ : ℝ≥0∞) ^ (D : ℝ))⁻¹ *
            (volume : Measure (Fin D → ℝ)) (coordBox u v) := by
        rw [hvolB, hcoe_pow L₂, ← ENNReal.ofReal_inv_of_pos (pow_pos (NNReal.coe_pos.mpr hL₂) D),
          ← ENNReal.ofReal_mul hc_lo.le, ← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv]
      calc _ = _ := hL2_inv
        _ ≤ ENNReal.ofReal (c₁ / (2 : ℝ) ^ D) * ((L₂ : ℝ≥0∞) ^ (D : ℝ))⁻¹ *
              ((L₂ : ℝ≥0∞) ^ (D : ℝ) * μH[(D : ℝ)] A) := by gcongr
        _ = ENNReal.ofReal (c₁ / (2 : ℝ) ^ D) * μH[(D : ℝ)] A := by
            rw [mul_assoc, ← mul_assoc _ _ (μH[(D : ℝ)] A), ENNReal.inv_mul_cancel
              (by rw [ENNReal.rpow_natCast]; exact pow_ne_zero D (ENNReal.coe_ne_zero.mpr hL₂.ne'))
              (by rw [ENNReal.rpow_natCast]; exact ENNReal.pow_ne_top ENNReal.coe_ne_top), one_mul]
        _ ≤ μ A := hH_lower A
    have hE_real := ENNReal.toReal_mono (measure_lt_top μ _).ne hE_prod
    rwa [ENNReal.toReal_ofReal (mul_nonneg (by positivity) hprod_nn), ← Measure.real,
      ← hmap_real] at hE_real
  · have hE : μ A ≤ ENNReal.ofReal ((c₂ * (L₁ : ℝ) ^ D) * ∏ i, (v i - u i)) :=
      calc μ A ≤ μ (φ '' coordBox u v) := measure_mono fun x ⟨hxS, hxB⟩ ↦ ⟨ψ x, hxB, hφψ x hxS⟩
        _ ≤ ENNReal.ofReal c₂ * μH[(D : ℝ)] (φ '' coordBox u v) := hH_upper _
        _ ≤ ENNReal.ofReal c₂ * ((L₁ : ℝ≥0∞) ^ (D : ℝ) * μH[(D : ℝ)] (coordBox u v)) := by
            gcongr; exact (hφ_lip.mono hBsub).hausdorffMeasure_image_le (by positivity)
        _ = ENNReal.ofReal ((c₂ * (L₁ : ℝ) ^ D) * ∏ i, (v i - u i)) := by
            rw [hHB, hvolB, hcoe_pow L₁, ← mul_assoc, ← ENNReal.ofReal_mul hc₂.le,
              ← ENNReal.ofReal_mul (mul_nonneg hc₂.le (pow_nonneg (NNReal.coe_nonneg L₁) D))]
    rw [hmap_real, Measure.real]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) hE

/-! ### 2. Sector Partition Gluing via Common Top Corner -/

/-- A function equal to a continuous-on function on an open set `U` and constant outside `U` is
measurable on Borel spaces. -/
theorem measurable_ite_of_continuousOn_isOpen {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {U : Set X} (hU : IsOpen U) [DecidablePred (· ∈ U)] {f : X → Y}
    (hf : ContinuousOn f U) (y₀ : Y) :
    Measurable fun x ↦ if x ∈ U then f x else y₀ := by
  classical
  intro s hs
  have hUm : MeasurableSet U := hU.measurableSet
  have himg : MeasurableSet ((Subtype.val : U → X) '' ((U.domRestrict f) ⁻¹' s)) :=
    (MeasurableEmbedding.subtype_coe hUm).measurableSet_image.mpr
      ((continuousOn_iff_continuous_domRestrict.mp hf).measurable hs)
  rw [show (fun x ↦ if x ∈ U then f x else y₀) ⁻¹' s =
      ((Subtype.val : U → X) '' ((U.domRestrict f) ⁻¹' s)) ∪ if y₀ ∈ s then Uᶜ else ∅ from by
    ext x; by_cases hx : x ∈ U
    · simp only [Set.mem_preimage, hx, ↓reduceIte, Set.mem_union]
      exact ⟨fun hfx ↦ Or.inl ⟨⟨x, hx⟩, hfx, rfl⟩,
        fun h ↦ h.elim (fun ⟨_, hfy, ha⟩ ↦ by subst ha; exact hfy)
          (fun hc ↦ by split_ifs at hc <;> contradiction)⟩
    · by_cases hy : y₀ ∈ s <;> simp [hx, hy]]
  exact himg.union (by by_cases hy : y₀ ∈ s <;> simp [hy, hUm.compl])

/-- Partition a measurable space into `d` disjoint measurable sectors by taking the least index
attaining the coordinatewise maximum of `f : X → Fin d → ℝ`. -/
theorem sector_partition_of_coords {X : Type*} [MeasurableSpace X] {d : ℕ} (hd : 1 ≤ d)
    (f : X → Fin d → ℝ) (hfm : ∀ i, Measurable (fun x ↦ f x i)) :
    let S : Fin d → Set X := fun k ↦ { x | (∀ j < k, f x j < f x k) ∧ (∀ j, f x j ≤ f x k) }
    let T : Fin d → Set X := fun k ↦ { x | ∀ j, f x j ≤ f x k }
    (∀ k, MeasurableSet (S k)) ∧ (∀ k, MeasurableSet (T k)) ∧
      Pairwise (Function.onFun Disjoint S) ∧ (⋃ k, S k) = Set.univ ∧ (∀ k, S k ⊆ T k) := by
  intro S T; have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k₁ k₂ hne ↦ ?_, Set.eq_univ_iff_forall.mpr fun x ↦ ?_,
    fun _ _ h ↦ h.2⟩
  · rw [show S k = (⋂ j : Fin d, { x | j < k → f x j < f x k }) ∩
        (⋂ j : Fin d, { x | f x j ≤ f x k }) from by ext x; simp [S]]
    refine (MeasurableSet.iInter fun j ↦ ?_).inter
      (MeasurableSet.iInter fun j ↦ measurableSet_le (hfm j) (hfm k))
    by_cases hjk : j < k <;> simp [hjk, measurableSet_lt (hfm j) (hfm k)]
  · rw [show T k = ⋂ j : Fin d, { x | f x j ≤ f x k } from by ext x; simp [T]]
    exact MeasurableSet.iInter fun j ↦ measurableSet_le (hfm j) (hfm k)
  · rw [Function.onFun, Set.disjoint_left]; intro x hx₁ hx₂
    rcases lt_or_gt_of_ne hne with h | h
    · exact not_lt_of_ge (hx₁.2 k₂) (hx₂.1 k₁ h)
    · exact not_lt_of_ge (hx₂.2 k₁) (hx₁.1 k₂ h)
  · obtain ⟨k₀, _, hk₀⟩ := Finset.exists_max_image Finset.univ (f x) Finset.univ_nonempty
    let M : Finset (Fin d) := Finset.univ.filter fun j ↦ ∀ i, f x i ≤ f x j
    have hMne : M.Nonempty := ⟨k₀, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun i ↦ hk₀ i (Finset.mem_univ _)⟩⟩
    let k := M.min' hMne; have hkM := (Finset.mem_filter.mp (M.min'_mem hMne)).2
    refine Set.mem_iUnion.mpr ⟨k, fun j hj ↦ ?_, hkM⟩
    by_contra hle; push Not at hle
    exact not_lt_of_ge (M.min'_le j (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun i ↦ (hkM i).trans hle⟩)) hj

/-- Glue box partitions on `d` congruent sectors sharing a common top corner `φ k (fun _ ↦ 1) = p₀`
into an equal-measure `N`-partition with diameter `O(N ^ (-1 / D))`. -/
theorem exists_equalMeasure_partition_of_charts {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {D d : ℕ} (hD : 1 ≤ D) (hd : 1 ≤ d)
    {c_lo c_hi diam_univ : ℝ} (hc_lo : 0 < c_lo) (hc_hi : 0 < c_hi) (hdiam : 0 < diam_univ)
    (hdist_le : ∀ x y : X, dist x y ≤ diam_univ)
    (S : Fin d → Set X) (hSm : ∀ k, MeasurableSet (S k))
    (hSd : Pairwise (Function.onFun Disjoint S)) (hSu : (⋃ k, S k) = Set.univ)
    (hSvol : ∀ k, μ.real (S k) = 1 / (d : ℝ))
    {L₁ : ℝ≥0} (hL₁ : 0 < L₁)
    (φ : Fin d → (Fin D → ℝ) → X) (hφ_lip : ∀ k, LipschitzOnWith L₁ (φ k) (unitCube D))
    (ψ : Fin d → X → (Fin D → ℝ)) (hψm : ∀ k, Measurable (ψ k))
    (hψu : ∀ k, ∀ x ∈ S k, ψ k x ∈ unitCube D)
    (hφψ : ∀ k, ∀ x ∈ S k, φ k (ψ k x) = x)
    (hBox : ∀ k, HasBoxVolumeBounds D c_lo c_hi ((μ.restrict (S k)).map (ψ k)))
    (hp₀ : ∃ p₀ : X, ∀ k, φ k (fun _ ↦ 1) = p₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ∃ A : Fin N → Set X,
        (∀ j, MeasurableSet (A j)) ∧
        Pairwise (Function.onFun Disjoint A) ∧
        (⋃ j, A j) = Set.univ ∧
        (∀ j, μ.real (A j) = 1 / (N : ℝ)) ∧
        (∀ j, Metric.diam (A j) ≤ C * (N : ℝ) ^ (-(1 / (D : ℝ)))) := by
  have hc_le : c_lo ≤ c_hi := by
    have hbox0 := (hasBoxVolumeBounds_iff.mp (hBox ⟨0, hd⟩)) (fun _ ↦ -1) (fun _ ↦ 1)
      (fun _ ↦ ⟨le_rfl, by norm_num, le_rfl⟩)
    exact le_of_mul_le_mul_right (hbox0.1.trans hbox0.2) (Finset.prod_pos fun _ _ ↦ by norm_num)
  let C_box : ℝ := boxSplitConst D c_lo c_hi 1
  have hC_box : 0 < C_box := boxSplitConst_pos hc_lo hc_le
  have h2d_pos : (0 : ℝ) < (2 * d : ℝ) := by positivity
  let C : ℝ := max (diam_univ * (2 * d : ℝ) ^ (1 / (D : ℝ)))
    (2 * (L₁ : ℝ) * C_box * (2 * d : ℝ) ^ (1 / (D : ℝ)))
  refine ⟨C, lt_max_of_lt_left (by positivity), fun N hN ↦ ?_⟩
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  by_cases hsmall : N < 2 * d
  · obtain ⟨A, hAm, _, hAd, hAu, hAvol, hAdiam⟩ := sliceUnionIntoEqualParts_of_sum μ hD hN hN S hSm
      hSd (Metric.isBounded_iff.mpr ⟨diam_univ, fun x _ y _ ↦ hdist_le x y⟩)
      ψ hψm hψu hc_hi (fun k u v huv ↦ ((hasBoxVolumeBounds_iff.mp (hBox k)) u v huv).2)
      (by simp [hSvol, hd_pos.ne', hN_pos.ne'])
    refine ⟨A, hAm, hAd, hAu.trans hSu, hAvol, fun j ↦ ?_⟩
    have hr := Real.one_le_rpow
      ((one_le_div hN_pos).mpr ((Nat.cast_le.mpr hsmall.le).trans_eq (by push_cast; rfl)))
      (show 0 ≤ 1 / (D : ℝ) by positivity)
    rw [div_eq_mul_inv, Real.mul_rpow h2d_pos.le (inv_nonneg.mpr hN_pos.le),
      Real.inv_rpow hN_pos.le, ← Real.rpow_neg hN_pos.le] at hr
    calc Metric.diam (A j) ≤ diam_univ :=
          (hAdiam j).trans (Metric.diam_le_of_forall_dist_le hdiam.le fun x _ y _ ↦ hdist_le x y)
      _ ≤ diam_univ * ((2 * d : ℝ) ^ (1 / (D : ℝ)) * (N : ℝ) ^ (-(1 / (D : ℝ)))) :=
          le_mul_of_one_le_right hdiam.le hr
      _ ≤ C * (N : ℝ) ^ (-(1 / (D : ℝ))) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hlarge : 2 * d ≤ N := not_lt.mp hsmall
    set m : ℕ := N / d; set q : ℕ := N % d
    have hm1 : 1 ≤ m := by have : 2 ≤ m := (Nat.le_div_iff_mul_le hd).mpr (by linarith); omega
    have hq : q < d := Nat.mod_lt N hd
    have hNm : m * d + q = N := by simpa [mul_comm] using Nat.div_add_mod N d
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    let a0 : Fin D → ℝ := fun _ ↦ -1; let b0 : Fin D → ℝ := fun _ ↦ 1
    let w : Fin m → ℝ := fun j ↦ if j.1 + 1 < m then 1 / (N : ℝ) else (1 + (q : ℝ) / d) / (N : ℝ)
    have hν_real : ∀ k : Fin d,
        ((μ.restrict (S k)).map (ψ k)).real (coordBox a0 b0) = 1 / (d : ℝ) := fun k ↦ by
      rw [show coordBox a0 b0 = unitCube D from coordBox_negOne_one D, Measure.real,
        Measure.map_apply (hψm k) (measurableSet_unitCube D),
        Measure.restrict_apply ((hψm k) (measurableSet_unitCube D)),
        show ψ k ⁻¹' unitCube D ∩ S k = S k from by ext x; exact ⟨(·.2), fun hx ↦ ⟨hψu k x hx, hx⟩⟩,
        ← Measure.real, hSvol k]
    have hw_sum : ∀ k : Fin d, ∑ j : Fin m, w j =
        ((μ.restrict (S k)).map (ψ k)).real (coordBox a0 b0) := fun k ↦ by
      rw [hν_real k, ← Equiv.sum_comp (finCongr (Nat.sub_add_cancel hm1)), Fin.sum_univ_castSucc]
      change (∑ j : Fin (m - 1), w ⟨j.1, by omega⟩) + w ⟨m - 1, Nat.sub_lt hm1 Nat.one_pos⟩ = _
      rw [Finset.sum_congr rfl fun j _ ↦ show w ⟨j.1, by omega⟩ = 1 / (N : ℝ) from by
          dsimp [w]; exact ite_eq_left_iff.mpr fun h ↦ by omega,
        show w ⟨m - 1, Nat.sub_lt hm1 Nat.one_pos⟩ = (1 + (q : ℝ) / d) / (N : ℝ) from by
          dsimp [w]; exact ite_eq_right_iff.mpr fun h ↦ by omega,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_sub hm1, Nat.cast_one]
      have hcast_N : (m : ℝ) * (d : ℝ) + (q : ℝ) = (N : ℝ) := by exact_mod_cast hNm
      field_simp [hd_pos.ne', hN_pos.ne']; linarith
    have hw_bounds : ∀ (k : Fin d) (j : Fin m),
        1 / 2 * (((μ.restrict (S k)).map (ψ k)).real (coordBox a0 b0) / (m : ℝ)) ≤ w j ∧
          w j ≤ 2 * (((μ.restrict (S k)).map (ψ k)).real (coordBox a0 b0) / (m : ℝ)) := fun k j ↦ by
      rw [hν_real k]
      have hq_lt : (q : ℝ) < (d : ℝ) := by exact_mod_cast hq
      have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      have hcast_N : (N : ℝ) = (m : ℝ) * (d : ℝ) + (q : ℝ) := by exact_mod_cast hNm.symm
      have hdm_le_N : (d : ℝ) * (m : ℝ) ≤ (N : ℝ) := by nlinarith
      have hN_le_2dm : (N : ℝ) ≤ 2 * ((d : ℝ) * (m : ℝ)) := by
        nlinarith [le_mul_of_one_le_right hd_pos.le (by exact_mod_cast hm1 : (1 : ℝ) ≤ m)]
      have h1N_lb : 1 / 2 * ((1 / (d : ℝ)) / (m : ℝ)) ≤ 1 / (N : ℝ) := by
        rw [show 1 / 2 * ((1 / (d : ℝ)) / (m : ℝ)) = (2 * ((d : ℝ) * (m : ℝ)))⁻¹ by ring, one_div]
        exact inv_anti₀ hN_pos hN_le_2dm
      have h1N_ub : 1 / (N : ℝ) ≤ 2 * ((1 / (d : ℝ)) / (m : ℝ)) :=
        (one_div_le_one_div_of_le (by positivity) hdm_le_N).trans (by
          rw [show (1 / (d : ℝ)) / (m : ℝ) = 1 / ((d : ℝ) * (m : ℝ)) by ring]
          linarith [show (0 : ℝ) ≤ 1 / ((d : ℝ) * (m : ℝ)) by positivity])
      dsimp [w]; split_ifs
      · exact ⟨h1N_lb, h1N_ub⟩
      · have hqd1 : (q : ℝ) / d ≤ 1 := (div_le_one hd_pos).mpr hq_lt.le
        exact ⟨h1N_lb.trans (div_le_div_of_nonneg_right
            (le_add_of_nonneg_right (by positivity)) hN_pos.le),
          (div_le_div_of_nonneg_right (by linarith) hN_pos.le).trans
            ((div_le_div_of_nonneg_left zero_le_two (by positivity) hdm_le_N).trans_eq (by ring))⟩
    choose B u v hpart_k using fun k : Fin d ↦
      exists_boxPartition_of_weights hD hc_lo hc_le (hBox k) a0 b0
        (fun _ ↦ ⟨le_rfl, by norm_num, le_rfl⟩)
        (fun i j ↦ show b0 i - a0 i ≤ (1 : ℝ) * (b0 j - a0 j) from by simp [a0, b0])
        m hm1 w (hw_sum k) (hw_bounds k)
    let jlast : Fin m := ⟨m - 1, Nat.sub_lt hm1 Nat.one_pos⟩
    let S_last : Fin d → Set X := fun k ↦ S k ∩ (ψ k)⁻¹' (B k jlast)
    have hS_last_upper : ∀ (k : Fin d) (u' v' : Fin D → ℝ),
        (∀ i, -1 ≤ u' i ∧ u' i ≤ v' i ∧ v' i ≤ 1) →
        ((μ.restrict (S_last k)).map (ψ k)).real (coordBox u' v') ≤ c_hi * ∏ i, (v' i - u' i) :=
      fun k u' v' huv' ↦ (ENNReal.toReal_mono ((measure_lt_top _ _).ne) (by
        rw [Measure.map_apply (hψm k) (measurableSet_coordBox u' v'),
          Measure.map_apply (hψm k) (measurableSet_coordBox u' v')]
        exact Measure.restrict_mono Set.inter_subset_left le_rfl _)).trans
          ((hasBoxVolumeBounds_iff.mp (hBox k)) u' v' huv').2
    have hS_last_sum : ∑ k : Fin d, μ.real (S_last k) = ((d + q : ℕ) : ℝ) / (N : ℝ) := by
      have hvol_k : ∀ k, μ.real (S_last k) = (1 + (q : ℝ) / d) / (N : ℝ) := fun k ↦ by
        rw [show μ.real (S_last k) = ((μ.restrict (S k)).map (ψ k)).real (B k jlast) from by
          rw [Measure.real, Measure.real, Measure.map_apply (hψm k) ((hpart_k k).1 jlast),
            Measure.restrict_apply ((hψm k) ((hpart_k k).1 jlast))]
          congr 2; ext x; simp [S_last, and_comm], (hpart_k k).2.2.2.1 jlast]
        dsimp [w, jlast]; exact ite_eq_right_iff.mpr fun h ↦ by omega
      rw [Finset.sum_congr rfl fun k _ ↦ hvol_k k, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      push_cast; field_simp [hd_pos.ne', hN_pos.ne']
    obtain ⟨A_last, hALm, hALsub, hALd, hALu, hALvol, hALdiam⟩ :=
      sliceUnionIntoEqualParts_of_sum μ hD (by omega : 1 ≤ d + q) hN S_last
        (fun k ↦ (hSm k).inter (((hpart_k k).1 jlast).preimage (hψm k)))
        (fun k₁ k₂ hk ↦ (hSd hk).mono Set.inter_subset_left Set.inter_subset_left)
        (Metric.isBounded_iff.mpr ⟨diam_univ, fun x _ y _ ↦ hdist_le x y⟩)
        ψ hψm (fun k x hx ↦ hψu k x hx.1) hc_hi hS_last_upper hS_last_sum
    have hm_rpow : (m : ℝ) ^ (-(1 / (D : ℝ))) ≤
        (2 * d : ℝ) ^ (1 / (D : ℝ)) * (N : ℝ) ^ (-(1 / (D : ℝ))) := by
      have hm_le_N : (N : ℝ) ≤ (2 * d : ℝ) * (m : ℝ) := by
        have hq_lt : (q : ℝ) < (d : ℝ) := by exact_mod_cast hq
        have hcast_N : (N : ℝ) = (m : ℝ) * (d : ℝ) + (q : ℝ) := by exact_mod_cast hNm.symm
        nlinarith [le_mul_of_one_le_right hd_pos.le (by exact_mod_cast hm1 : (1 : ℝ) ≤ m)]
      refine (Real.rpow_le_rpow_of_nonpos (div_pos hN_pos h2d_pos)
        ((div_le_iff₀ h2d_pos).mpr (by linarith [hm_le_N]))
        (neg_nonpos.mpr (by positivity))).trans_eq ?_
      rw [Real.rpow_neg (div_pos hN_pos h2d_pos).le, Real.div_rpow hN_pos.le h2d_pos.le,
        inv_div, ← Real.div_rpow h2d_pos.le hN_pos.le, div_eq_mul_inv,
        Real.mul_rpow h2d_pos.le (inv_nonneg.mpr hN_pos.le), Real.inv_rpow hN_pos.le,
        ← Real.rpow_neg hN_pos.le]
    obtain ⟨p₀, hp₀_eq⟩ := hp₀
    have hlast_diam : Metric.diam (⋃ k, S_last k) ≤
        2 * (L₁ : ℝ) * C_box * (m : ℝ) ^ (-(1 / (D : ℝ))) := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
      have hpt : ∀ z ∈ ⋃ k, S_last k, dist z p₀ ≤
          (L₁ : ℝ) * C_box * (m : ℝ) ^ (-(1 / (D : ℝ))) := fun z hz ↦ by
        rcases Set.mem_iUnion.mp hz with ⟨k, hzk⟩
        have hb0_box : b0 ∈ coordBox (u k jlast) b0 := by
          rw [mem_coordBox_iff]; intro i
          have := ((hpart_k k).2.2.2.2.2.1 jlast i).2
          rw [(hpart_k k).2.2.2.2.2.2.2] at this; exact ⟨this.1.le, le_rfl⟩
        calc dist z p₀ = dist (φ k (ψ k z)) (φ k b0) := by rw [hφψ k z hzk.1, hp₀_eq k]
          _ ≤ (L₁ : ℝ) * dist (ψ k z) b0 := (hφ_lip k).dist_le_mul _ (hψu k z hzk.1) _
              (mem_unitCube_iff.mpr fun _ ↦ ⟨by norm_num [b0], by norm_num [b0]⟩)
          _ ≤ (L₁ : ℝ) * Metric.diam (coordBox (u k jlast) b0) := by
              gcongr; exact Metric.dist_le_diam_of_mem (isBounded_coordBox _ _)
                (by rw [← (hpart_k k).2.2.2.2.2.2.2]; exact (hpart_k k).2.2.2.2.1 jlast hzk.2)
                hb0_box
          _ ≤ (L₁ : ℝ) * (C_box * (m : ℝ) ^ (-(1 / (D : ℝ)))) := by
              gcongr; rw [← (hpart_k k).2.2.2.2.2.2.2]; exact (hpart_k k).2.2.2.2.2.2.1 jlast
          _ = _ := by ring
      exact (dist_triangle_right x y p₀).trans
        ((add_le_add (hpt x hx) (hpt y hy)).trans_eq (by ring))
    have hN_eq : d * (m - 1) + (d + q) = N := by
      have : d * (m - 1) + d = d * m := by
        rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right d hm1)]
      linarith
    let idxEquiv : (Fin d × Fin (m - 1)) ⊕ Fin (d + q) ≃ Fin N :=
      (finProdFinEquiv.sumCongr (Equiv.refl _)).trans (finSumFinEquiv.trans (finCongr hN_eq))
    let A : Fin N → Set X := fun r ↦ match idxEquiv.symm r with
      | Sum.inl ⟨k, j⟩ => S k ∩ (ψ k)⁻¹' (B k ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le m 1)⟩)
      | Sum.inr l => A_last l
    have hdisj_box : ∀ {k₁ k₂ : Fin d} {j₁ j₂ : Fin m}, (k₁ = k₂ → j₁ ≠ j₂) →
        Disjoint (S k₁ ∩ (ψ k₁)⁻¹' (B k₁ j₁)) (S k₂ ∩ (ψ k₂)⁻¹' (B k₂ j₂)) :=
      fun {k₁ k₂ j₁ j₂} hkj ↦ by
        by_cases hk : k₁ = k₂
        · subst hk; exact (((hpart_k k₁).2.1 (hkj rfl)).preimage _).mono
            Set.inter_subset_right Set.inter_subset_right
        · exact (hSd hk).mono Set.inter_subset_left Set.inter_subset_left
    have hdiam_box : ∀ k j, Metric.diam (S k ∩ (ψ k)⁻¹' (B k j)) ≤
        (L₁ : ℝ) * C_box * (m : ℝ) ^ (-(1 / (D : ℝ))) := fun k j ↦
      Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ by
        have hbox_sub := coordBox_subset_unitCube (fun i ↦ ((hpart_k k).2.2.2.2.2.1 j i).1)
          (fun i ↦ ((hpart_k k).2.2.2.2.2.1 j i).2.2)
        calc dist x y = dist (φ k (ψ k x)) (φ k (ψ k y)) := by rw [hφψ k x hx.1, hφψ k y hy.1]
          _ ≤ (L₁ : ℝ) * dist (ψ k x) (ψ k y) := (hφ_lip k).dist_le_mul _
              (hbox_sub ((hpart_k k).2.2.2.2.1 j hx.2)) _
              (hbox_sub ((hpart_k k).2.2.2.2.1 j hy.2))
          _ ≤ (L₁ : ℝ) * Metric.diam (coordBox (u k j) (v k j)) := by
              gcongr; exact Metric.dist_le_diam_of_mem (isBounded_coordBox _ _)
                ((hpart_k k).2.2.2.2.1 j hx.2) ((hpart_k k).2.2.2.2.1 j hy.2)
          _ ≤ (L₁ : ℝ) * (C_box * (m : ℝ) ^ (-(1 / (D : ℝ)))) := by
              gcongr; exact (hpart_k k).2.2.2.2.2.2.1 j
          _ = _ := by ring
    have hdiam_lift : ∀ s : Set X, Metric.diam s ≤
        2 * (L₁ : ℝ) * C_box * (m : ℝ) ^ (-(1 / (D : ℝ))) →
        Metric.diam s ≤ C * (N : ℝ) ^ (-(1 / (D : ℝ))) := fun s hs ↦
      (hs.trans (mul_le_mul_of_nonneg_left hm_rpow (by positivity))).trans (by
        rw [show 2 * (L₁ : ℝ) * C_box * ((2 * d : ℝ) ^ (1 / (D : ℝ)) *
            (N : ℝ) ^ (-(1 / (D : ℝ)))) =
            (2 * (L₁ : ℝ) * C_box * (2 * d : ℝ) ^ (1 / (D : ℝ))) * (N : ℝ) ^ (-(1 / (D : ℝ)))
            from by ring]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    refine ⟨A, ?_, ?_, ?_, ?_, ?_⟩
    · intro r; cases h : idxEquiv.symm r with
      | inl p => simp only [A, h]; exact (hSm p.1).inter (((hpart_k p.1).1 _).preimage (hψm p.1))
      | inr l => simp only [A, h]; exact hALm l
    · intro r₁ r₂ hr
      have hne : idxEquiv.symm r₁ ≠ idxEquiv.symm r₂ := fun heq ↦ hr (idxEquiv.symm.injective heq)
      simp only [Function.onFun, A]
      cases h₁ : idxEquiv.symm r₁ <;> cases h₂ : idxEquiv.symm r₂
      · rename_i p₁ p₂; refine hdisj_box fun hk heq ↦ hne ?_
        rw [h₁, h₂]; exact congrArg Sum.inl (Prod.ext hk (Fin.ext (by
          simpa using congrArg Fin.val heq)))
      · rename_i p₁ l₂; exact Disjoint.mono_right (hALsub l₂) (Set.disjoint_iUnion_right.mpr
          fun _ ↦ hdisj_box fun _ heq ↦ Nat.ne_of_lt p₁.2.isLt (by
            simpa using congrArg Fin.val heq))
      · rename_i l₁ p₂; exact Disjoint.mono_left (hALsub l₁) (Set.disjoint_iUnion_left.mpr
          fun _ ↦ hdisj_box fun _ heq ↦ Nat.ne_of_gt p₂.2.isLt (by
            simpa using congrArg Fin.val heq))
      · rename_i l₁ l₂; exact hALd fun heq ↦ hne (by rw [h₁, h₂, heq])
    · refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
      rcases Set.mem_iUnion.mp (by rw [hSu]; trivial : x ∈ ⋃ k, S k) with ⟨k, hxk⟩
      rcases Set.mem_iUnion.mp (by
        rw [(hpart_k k).2.2.1, coordBox_negOne_one D]; exact hψu k x hxk :
        ψ k x ∈ ⋃ i : Fin m, B k i) with ⟨i, hxi⟩
      by_cases hi : i.1 < m - 1
      · refine Set.mem_iUnion.mpr ⟨idxEquiv (Sum.inl (k, ⟨i.1, hi⟩)), ?_⟩
        dsimp only [A]; rw [Equiv.symm_apply_apply]
        exact ⟨hxk, by rwa [Set.mem_preimage, show (⟨i.1, _⟩ : Fin m) = i from Fin.ext rfl]⟩
      · have hxs : x ∈ ⋃ k', S_last k' := Set.mem_iUnion.mpr ⟨k, hxk, by
          rwa [← show i = jlast from Fin.ext (Nat.le_antisymm (Nat.le_pred_of_lt i.isLt)
            (Nat.le_of_not_lt hi))]⟩
        rw [← hALu] at hxs; rcases Set.mem_iUnion.mp hxs with ⟨l, hxl⟩
        exact Set.mem_iUnion.mpr ⟨idxEquiv (Sum.inr l),
          by dsimp only [A]; rwa [Equiv.symm_apply_apply]⟩
    · intro r; cases h : idxEquiv.symm r with
      | inl p =>
        rcases p with ⟨k, j⟩; simp only [A, h]
        let j' : Fin m := ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le m 1)⟩
        rw [show μ.real (S k ∩ (ψ k)⁻¹' (B k j')) =
            ((μ.restrict (S k)).map (ψ k)).real (B k j') from by
          rw [Measure.real, Measure.real, Measure.map_apply (hψm k) ((hpart_k k).1 j'),
            Measure.restrict_apply ((hψm k) ((hpart_k k).1 j'))]
          congr 2; ext x; simp [and_comm], (hpart_k k).2.2.2.1 j']
        dsimp [w]; exact ite_eq_left_iff.mpr fun h' ↦ absurd (Nat.add_lt_of_lt_sub j.isLt) h'
      | inr l => simp only [A, h]; exact hALvol l
    · intro r; cases h : idxEquiv.symm r with
      | inl p =>
        simp only [A, h]
        refine hdiam_lift _ ((hdiam_box p.1 _).trans ?_)
        linarith [show 0 ≤ (L₁ : ℝ) * C_box * (m : ℝ) ^ (-(1 / (D : ℝ))) by positivity]
      | inr l => simp only [A, h]; exact hdiam_lift _ ((hALdiam l).trans hlast_diam)

/-- Construct an equal-measure `N`-partition with diameter `O(N ^ (-1 / D))` from a single
reference bi-Lipschitz chart `(φ₀, ψ₀)` on `T 0` transported across `d` sectors by
measure-preserving isometries `τ k`. -/
theorem exists_equalMeasure_partition_of_symm_chart {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [μ.OuterRegular]
    {D d : ℕ} (hD : 1 ≤ D) (hd : 1 ≤ d)
    {c₁ c₂ r₀ diam_univ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hr₀ : 0 < r₀) (hdiam : 0 < diam_univ)
    (hball : ∀ (x : X) {r : ℝ}, 0 < r → r ≤ r₀ →
      c₁ * r ^ D ≤ μ.real (Metric.closedBall x r) ∧
        μ.real (Metric.closedBall x r) ≤ c₂ * r ^ D)
    (hdist_le : ∀ x y : X, dist x y ≤ diam_univ)
    {S T : Fin d → Set X}
    (hSm : ∀ k, MeasurableSet (S k)) (hTm : ∀ k, MeasurableSet (T k))
    (hSd : Pairwise (Function.onFun Disjoint S))
    (hSu : (⋃ k, S k) = Set.univ) (hST : ∀ k, S k ⊆ T k)
    (τ τ_inv : Fin d → X → X)
    (hτ_mp : ∀ k, MeasurePreserving (τ_inv k) μ μ)
    (hτ_iso : ∀ k x y, dist (τ k x) (τ k y) = dist x y)
    (hτ_inv : ∀ k x, τ_inv k (τ k x) = x ∧ τ k (τ_inv k x) = x)
    (hτ_T : ∀ k, (τ_inv k)⁻¹' (T ⟨0, hd⟩) = T k)
    {L₁ L₂ : ℝ≥0} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (φ₀ : (Fin D → ℝ) → X) (hφ₀_lip : LipschitzOnWith L₁ φ₀ (unitCube D))
    (hφ₀_anti : ∀ u ∈ unitCube D, ∀ v ∈ unitCube D, dist u v ≤ (L₂ : ℝ) * dist (φ₀ u) (φ₀ v))
    (ψ₀ : X → Fin D → ℝ) (hψ₀m : Measurable ψ₀)
    (hψ₀u : ∀ x ∈ T ⟨0, hd⟩, ψ₀ x ∈ unitCube D)
    (hφ₀ψ₀ : ∀ x ∈ T ⟨0, hd⟩, φ₀ (ψ₀ x) = x)
    (hnull_k : ∀ k, (volume : Measure (Fin D → ℝ)) { u ∈ unitCube D | τ k (φ₀ u) ∉ S k } = 0)
    (hp₀_fix : ∀ k, τ k (φ₀ (fun _ ↦ 1)) = φ₀ (fun _ ↦ 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ∃ A : Fin N → Set X,
        (∀ j, MeasurableSet (A j)) ∧
        Pairwise (Function.onFun Disjoint A) ∧
        (⋃ j, A j) = Set.univ ∧
        (∀ j, μ.real (A j) = 1 / (N : ℝ)) ∧
        (∀ j, Metric.diam (A j) ≤ C * (N : ℝ) ^ (-(1 / (D : ℝ)))) := by
  let φ : Fin d → (Fin D → ℝ) → X := fun k ↦ τ k ∘ φ₀
  let ψ : Fin d → X → Fin D → ℝ := fun k ↦ ψ₀ ∘ τ_inv k
  have hφ_lip : ∀ k, LipschitzOnWith L₁ (φ k) (unitCube D) := fun k ↦ by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro u hu v hv
    simpa [φ, hτ_iso k] using hφ₀_lip.dist_le_mul u hu v hv
  have hφ_anti : ∀ k, ∀ u ∈ unitCube D, ∀ v ∈ unitCube D,
      dist u v ≤ (L₂ : ℝ) * dist (φ k u) (φ k v) := fun k u hu v hv ↦ by
    simpa [φ, hτ_iso k] using hφ₀_anti u hu v hv
  have hψm : ∀ k, Measurable (ψ k) := fun k ↦ hψ₀m.comp (Isometry.of_dist_eq fun x y ↦ by
    rw [← hτ_iso k (τ_inv k x) (τ_inv k y), (hτ_inv k x).2, (hτ_inv k y).2]).continuous.measurable
  have hψu_T : ∀ k, ∀ x ∈ T k, ψ k x ∈ unitCube D := fun k x hx ↦
    hψ₀u (τ_inv k x) (by rwa [← Set.mem_preimage, hτ_T k])
  have hφψ_T : ∀ k, ∀ x ∈ T k, φ k (ψ k x) = x := fun k x hx ↦ by
    change τ k (φ₀ (ψ₀ (τ_inv k x))) = x
    rw [hφ₀ψ₀ (τ_inv k x) (by rwa [← Set.mem_preimage, hτ_T k]), (hτ_inv k x).2]
  have hT_null : ∀ k, μ (T k \ S k) = 0 := fun k ↦ by
    have hsub : T k \ S k ⊆ φ k '' { u ∈ unitCube D | φ k u ∉ S k } := fun x ⟨hxT, hxS⟩ ↦
      ⟨ψ k x, ⟨hψu_T k x hxT, by rwa [hφψ_T k x hxT]⟩, hφψ_T k x hxT⟩
    have hH0 : μH[(D : ℝ)] (φ k '' { u ∈ unitCube D | φ k u ∉ S k }) = 0 := by
      have hH_le := (hφ_lip k |>.mono
        (fun (u : Fin D → ℝ) (h : u ∈ { u ∈ unitCube D | φ k u ∉ S k }) ↦
          h.1)).hausdorffMeasure_image_le (d := (D : ℝ)) (by positivity)
      have hpi : μH[(D : ℝ)] { u ∈ unitCube D | φ k u ∉ S k } = 0 := by
        rw [show (D : ℝ) = (Fintype.card (Fin D) : ℝ) by simp,
          MeasureTheory.hausdorffMeasure_pi_real,
          show { u ∈ unitCube D | φ k u ∉ S k } = { u ∈ unitCube D | τ k (φ₀ u) ∉ S k } from rfl,
          hnull_k k]
      rw [hpi, mul_zero] at hH_le; exact le_antisymm hH_le bot_le
    exact le_antisymm ((measure_mono hsub).trans ((measure_le_hausdorffMeasure_of_ball_upper μ hc₂
      hr₀ (fun x {r} hr0 hr ↦ (hball x hr0 hr).2) _).trans_eq (by rw [hH0, mul_zero]))) bot_le
  have hSvol : ∀ k, μ.real (S k) = 1 / (d : ℝ) := by
    have hST_eq : ∀ j, μ (S j) = μ (T j) := fun j ↦
      le_antisymm (measure_mono (hST j)) (by
        have h1 : μ (T j) ≤ μ (S j) + μ (T j \ S j) :=
          (measure_mono fun x hx ↦ (em (x ∈ S j)).imp id fun hs ↦ ⟨hx, hs⟩).trans
            (measure_union_le (S j) (T j \ S j))
        rwa [hT_null j, add_zero] at h1)
    have hS_eq : ∀ j, μ.real (S j) = μ.real (S ⟨0, hd⟩) := fun j ↦ by
      simp only [Measure.real, hST_eq j, ← hτ_T j,
        (hτ_mp j).measure_preimage (hTm ⟨0, hd⟩).nullMeasurableSet, ← hST_eq ⟨0, hd⟩]
    have hsum : (1 : ℝ) = (d : ℝ) * μ.real (S ⟨0, hd⟩) := by
      have hu : μ (⋃ j, S j) = ∑ j, μ (S j) := (measure_iUnion hSd hSm).trans (tsum_fintype _)
      rw [show (1 : ℝ) = μ.real (⋃ j, S j) from by
        rw [hSu, Measure.real, measure_univ, ENNReal.toReal_one], Measure.real, hu,
        ENNReal.toReal_sum (fun j _ ↦ (measure_lt_top μ _).ne)]
      simp only [show ∀ j, (μ (S j)).toReal = μ.real (S j) from fun _ ↦ rfl, hS_eq,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    intro k; rw [hS_eq k]; exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (by omega)) (by linarith)
  exact exists_equalMeasure_partition_of_charts μ hD hd (by positivity) (by positivity) hdiam
    hdist_le S hSm hSd hSu hSvol hL₁ φ hφ_lip ψ hψm (fun k x hx ↦ hψu_T k x (hST k hx))
    (fun k x hx ↦ hφψ_T k x (hST k hx))
    (fun k ↦ hasBoxVolumeBounds_of_zonal_ball_bounds μ hc₁ hc₂ hr₀ hball hL₂ (φ k)
      (hφ_lip k) (hφ_anti k) (ψ k) (hψm k) (fun x hx ↦ hψu_T k x (hST k hx))
      (fun x hx ↦ hφψ_T k x (hST k hx)) (hnull_k k))
    ⟨φ₀ (fun _ ↦ 1), hp₀_fix⟩

/-! ### 3. Bi-Lipschitz Cube-to-Vector-Space Charts and Coordinate Swap Matrices -/

private lemma norm_le_norm_toLp {m : ℕ} (w : Fin m → ℝ) : ‖w‖ ≤ ‖WithLp.toLp 2 w‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]; intro i
  calc ‖w i‖ = Real.sqrt (‖w i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (∑ j : Fin m, ‖w j‖ ^ 2) := Real.sqrt_le_sqrt
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖w j‖) (Finset.mem_univ i))
    _ = ‖WithLp.toLp 2 w‖ := by rw [PiLp.norm_eq_of_L2]

private lemma norm_toLp_le_sqrt_mul_norm {m : ℕ} (w : Fin m → ℝ) :
    ‖WithLp.toLp 2 w‖ ≤ Real.sqrt m * ‖w‖ := by
  rw [PiLp.norm_eq_of_L2]
  have hsum : ∑ i : Fin m, ‖(WithLp.toLp 2 w) i‖ ^ 2 ≤ (m : ℝ) * ‖w‖ ^ 2 := by
    calc ∑ i : Fin m, ‖(WithLp.toLp 2 w) i‖ ^ 2 = ∑ i : Fin m, ‖w i‖ ^ 2 := by simp
      _ ≤ ∑ _i : Fin m, ‖w‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm w i) 2
      _ = (m : ℝ) * ‖w‖ ^ 2 := by simp
  exact (Real.sqrt_le_sqrt hsum).trans_eq
    (by rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq (norm_nonneg _)])

private def cubeToBall (m : ℕ) (w : Fin m → ℝ) : Fin m → ℝ :=
  if w = 0 then 0 else (‖w‖ / ‖WithLp.toLp 2 w‖) • w

private def ballToCube (m : ℕ) (z : Fin m → ℝ) : Fin m → ℝ :=
  if z = 0 then 0 else (‖WithLp.toLp 2 z‖ / ‖z‖) • z

private lemma norm_toLp_cubeToBall {m : ℕ} (w : Fin m → ℝ) :
    ‖WithLp.toLp 2 (cubeToBall m w)‖ = ‖w‖ := by
  by_cases hw : w = 0
  · simp [cubeToBall, hw]
  · rw [cubeToBall, ite_eq_right_iff.mpr (fun h ↦ absurd h hw), WithLp.toLp_smul, norm_smul,
      Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)),
      div_mul_cancel₀ _ (fun h0 ↦ hw (WithLp.toLp_injective 2 (norm_eq_zero.mp h0)))]

private lemma norm_ballToCube {m : ℕ} (z : Fin m → ℝ) :
    ‖ballToCube m z‖ = ‖WithLp.toLp 2 z‖ := by
  by_cases hz : z = 0
  · simp [ballToCube, hz]
  · rw [ballToCube, ite_eq_right_iff.mpr (fun h ↦ absurd h hz), norm_smul,
      Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)]

private lemma ballToCube_cubeToBall {m : ℕ} (w : Fin m → ℝ) :
    ballToCube m (cubeToBall m w) = w := by
  by_cases hw : w = 0
  · simp [cubeToBall, ballToCube, hw]
  · have hinf := norm_ne_zero_iff.mpr hw
    have h2 : ‖WithLp.toLp 2 w‖ ≠ 0 := fun h0 ↦ hw (WithLp.toLp_injective 2 (norm_eq_zero.mp h0))
    have hcw : cubeToBall m w ≠ 0 := fun h0 ↦ hinf (by
      simpa [norm_toLp_cubeToBall] using congrArg (fun u ↦ ‖WithLp.toLp 2 u‖) h0)
    rw [ballToCube, ite_eq_right_iff.mpr (fun h ↦ absurd h hcw), norm_toLp_cubeToBall,
      cubeToBall, ite_eq_right_iff.mpr (fun h ↦ absurd h hw), norm_smul,
      Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)), smul_smul,
      show ‖w‖ / ((‖w‖ / ‖WithLp.toLp 2 w‖) * ‖w‖) * (‖w‖ / ‖WithLp.toLp 2 w‖) = 1 from by
        field_simp [hinf, h2], one_smul]

private lemma cubeToBall_ballToCube {m : ℕ} (z : Fin m → ℝ) :
    cubeToBall m (ballToCube m z) = z := by
  by_cases hz : z = 0
  · simp [cubeToBall, ballToCube, hz]
  · have hinf := norm_ne_zero_iff.mpr hz
    have h2 : ‖WithLp.toLp 2 z‖ ≠ 0 := fun h0 ↦ hz (WithLp.toLp_injective 2 (norm_eq_zero.mp h0))
    have hbz : ballToCube m z ≠ 0 := fun h0 ↦ h2 (by simpa [norm_ballToCube] using congrArg norm h0)
    rw [cubeToBall, ite_eq_right_iff.mpr (fun h ↦ absurd h hbz), norm_ballToCube,
      ballToCube, ite_eq_right_iff.mpr (fun h ↦ absurd h hz), WithLp.toLp_smul, norm_smul,
      Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)), smul_smul,
      show ‖WithLp.toLp 2 z‖ / ((‖WithLp.toLp 2 z‖ / ‖z‖) * ‖WithLp.toLp 2 z‖) *
        (‖WithLp.toLp 2 z‖ / ‖z‖) = 1 from by field_simp [hinf, h2], one_smul]

private lemma radialScale_dist_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] (p q : E → ℝ) {a cp cq : ℝ} (ha : 0 ≤ a)
    (hp0 : ∀ x, 0 ≤ p x) (hq_pos : ∀ x, x ≠ 0 → 0 < q x)
    (hpq : ∀ x, p x ≤ a * q x) (hqy : ∀ x, ‖x‖ ≤ q x)
    (hp_lip : ∀ x y, |p x - p y| ≤ cp * ‖x - y‖) (hq_lip : ∀ x y, |q x - q y| ≤ cq * ‖x - y‖)
    (hcpq : 0 ≤ a * cq + cp) (x y : E) :
    let f : E → E := fun z ↦ if z = 0 then 0 else (p z / q z) • z
    ‖f x - f y‖ ≤ (a + (a * cq + cp)) * ‖x - y‖ := by
  intro f
  have hzero : ∀ z, z ≠ 0 → ‖(p z / q z) • z‖ ≤ (a + (a * cq + cp)) * ‖z‖ := fun z hz ↦ by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hp0 z) (hq_pos z hz).le)]
    exact mul_le_mul_of_nonneg_right
      (((div_le_iff₀ (hq_pos z hz)).mpr (hpq z)).trans (le_add_of_nonneg_right hcpq))
      (norm_nonneg z)
  by_cases hx : x = 0
  · subst hx; simp only [f, ↓reduceIte, zero_sub, norm_neg]
    by_cases hy : y = 0; · simp [hy]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy)]; exact hzero y hy
  by_cases hy : y = 0
  · subst hy; simp only [f, ↓reduceIte, sub_zero]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]; exact hzero x hx
  have hs₁ := hq_pos x hx; have hs₂ := hq_pos y hy
  have hr₁_le : p x / q x ≤ a := (div_le_iff₀ hs₁).mpr (hpq x)
  have h1 : ‖(p x / q x) • (x - y)‖ ≤ a * ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hp0 x) hs₁.le)]
    exact mul_le_mul_of_nonneg_right hr₁_le (norm_nonneg _)
  have h2 : ‖(p x / q x - p y / q y) • y‖ ≤ (a * cq + cp) * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hid : (p x / q x - p y / q y) * q y = (p x / q x) * (q y - q x) + (p x - p y) := by
      field_simp [hs₁.ne', hs₂.ne']; ring
    calc |p x / q x - p y / q y| * ‖y‖ ≤ |p x / q x - p y / q y| * q y :=
            mul_le_mul_of_nonneg_left (hqy y) (abs_nonneg _)
      _ = |p x / q x - p y / q y| * |q y| := by conv_lhs => arg 2; rw [← abs_of_pos hs₂]
      _ = |(p x / q x) * (q y - q x) + (p x - p y)| := by rw [← abs_mul, hid]
      _ ≤ (p x / q x) * |q y - q x| + |p x - p y| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg (div_nonneg (hp0 x) hs₁.le)])
      _ ≤ a * (cq * ‖x - y‖) + cp * ‖x - y‖ := add_le_add (mul_le_mul hr₁_le
          (by rw [norm_sub_rev]; exact hq_lip y x) (abs_nonneg _) ha) (hp_lip x y)
      _ = (a * cq + cp) * ‖x - y‖ := by ring
  dsimp only [f]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hy),
    show (p x / q x) • x - (p y / q y) • y = (p x / q x) • (x - y) +
      (p x / q x - p y / q y) • y from by simp only [smul_sub, sub_smul]; abel]
  exact (norm_add_le _ _).trans (by linarith [h1, h2])

private lemma cubeToBall_dist_le (m : ℕ) (x y : Fin m → ℝ) :
    ‖cubeToBall m x - cubeToBall m y‖ ≤ (2 + Real.sqrt m) * ‖x - y‖ :=
  (radialScale_dist_le (fun w ↦ ‖w‖) (fun w ↦ ‖WithLp.toLp 2 w‖) zero_le_one
    (fun _ ↦ norm_nonneg _) (fun w hw ↦ norm_pos_iff.mpr fun h0 ↦ hw (WithLp.toLp_injective 2 h0))
    (fun w ↦ (norm_le_norm_toLp w).trans_eq (one_mul _).symm) norm_le_norm_toLp
    (fun u v ↦ (abs_norm_sub_norm_le u v).trans_eq (one_mul _).symm)
    (fun u v ↦ (abs_norm_sub_norm_le _ _).trans
      (by rw [← WithLp.toLp_sub]; exact norm_toLp_le_sqrt_mul_norm _))
    (by positivity) x y).trans_eq (by ring)

private lemma ballToCube_dist_le (m : ℕ) (x y : Fin m → ℝ) :
    ‖ballToCube m x - ballToCube m y‖ ≤ (3 * Real.sqrt m) * ‖x - y‖ :=
  (radialScale_dist_le (fun z ↦ ‖WithLp.toLp 2 z‖) (fun z ↦ ‖z‖) (Real.sqrt_nonneg m)
    (fun _ ↦ norm_nonneg _) (fun _ hz ↦ norm_pos_iff.mpr hz) norm_toLp_le_sqrt_mul_norm
    (fun _ ↦ le_rfl)
    (fun u v ↦ (abs_norm_sub_norm_le _ _).trans
      (by rw [← WithLp.toLp_sub]; exact norm_toLp_le_sqrt_mul_norm _))
    (fun u v ↦ (abs_norm_sub_norm_le u v).trans_eq (one_mul _).symm)
    (by positivity) x y).trans_eq (by ring)

private lemma cubeToBall_ones {m : ℕ} (hm : 1 ≤ m) :
    cubeToBall m (fun _ ↦ 1) = fun _ ↦ (Real.sqrt m)⁻¹ := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hne : (fun _ : Fin m ↦ (1 : ℝ)) ≠ 0 := fun h ↦ by
    have := congrFun h ⟨0, hm⟩; norm_num at this
  have hinf : ‖fun _ : Fin m ↦ (1 : ℝ)‖ = 1 := by
    rw [Pi.norm_def]; simp [Finset.sup_const Finset.univ_nonempty]
  have h2 : ‖WithLp.toLp 2 (fun _ : Fin m ↦ (1 : ℝ))‖ = Real.sqrt m := by
    rw [PiLp.norm_eq_of_L2]; simp [Real.sqrt_eq_rpow]
  rw [cubeToBall, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), hinf, h2]; ext i; simp

private def diagReflVec (m : ℕ) (hm : 1 ≤ m) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun _ ↦ (Real.sqrt m)⁻¹) + EuclideanSpace.single ⟨0, hm⟩ 1

private lemma diagRefl_aux (m : ℕ) (hm : 1 ≤ m) :
    let u₀ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun _ ↦ (Real.sqrt m)⁻¹)
    let e₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, hm⟩ 1
    ‖u₀‖ = 1 ∧ ‖e₀‖ = 1 ∧ ⟪u₀, e₀⟫ = (Real.sqrt m)⁻¹ ∧
      ‖diagReflVec m hm‖ ^ 2 = 2 * (1 + (Real.sqrt m)⁻¹) := by
  intro u₀ e₀
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hterm : ∀ i : Fin m, ‖u₀ i‖ ^ 2 = (m : ℝ)⁻¹ := fun i ↦ by
    change ‖(Real.sqrt m)⁻¹‖ ^ 2 = (m : ℝ)⁻¹
    rw [Real.norm_of_nonneg (by positivity), inv_pow, Real.sq_sqrt hm_pos.le]
  have hu₀ : ‖u₀‖ = 1 := by
    rw [PiLp.norm_eq_of_L2, Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hm_pos.ne', Real.sqrt_one]
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hue : ⟪u₀, e₀⟫ = (Real.sqrt m)⁻¹ := by simp [u₀, e₀, EuclideanSpace.inner_single_right]
  refine ⟨hu₀, he₀, hue, ?_⟩
  rw [← real_inner_self_eq_norm_sq]; dsimp [diagReflVec]
  rw [real_inner_add_add_self, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    hu₀, he₀, hue]; ring

private def diagRefl (m : ℕ) (hm : 1 ≤ m) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
  let v := diagReflVec m hm
  have hv_pos : 0 < ‖v‖ ^ 2 := by rw [(diagRefl_aux m hm).2.2.2]; positivity
  let f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun x ↦ (2 * ⟪x, v⟫ / ‖v‖ ^ 2) • v - x
  have hinv : ∀ x, f (f x) = x := fun x ↦ by
    have hi : ⟪f x, v⟫ = ⟪x, v⟫ := by
      dsimp [f]; rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ hv_pos.ne']; ring
    dsimp [f]; rw [hi]; abel
  have hnorm_f : ∀ x, ‖f x‖ = ‖x‖ := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]; dsimp [f]
    rw [real_inner_sub_sub_self, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm v x]
    field_simp [hv_pos.ne']; ring)
  { toFun := f, invFun := f
    map_add' := fun x y ↦ by dsimp [f]; rw [inner_add_left, mul_add, add_div, add_smul]; abel
    map_smul' := fun r x ↦ by
      dsimp [f]; rw [real_inner_smul_left, smul_sub, smul_smul]
      congr 1; congr 1; ring
    left_inv := hinv, right_inv := hinv
    norm_map' := hnorm_f }

private lemma diagRefl_involutive {m : ℕ} (hm : 1 ≤ m) (x : EuclideanSpace ℝ (Fin m)) :
    diagRefl m hm (diagRefl m hm x) = x :=
  (diagRefl m hm).left_inv x

private lemma diagRefl_ones {m : ℕ} (hm : 1 ≤ m) :
    diagRefl m hm (WithLp.toLp 2 (fun _ ↦ (Real.sqrt m)⁻¹)) =
      EuclideanSpace.single ⟨0, hm⟩ 1 := by
  obtain ⟨hu₀, _, hue, hv_sq⟩ := diagRefl_aux m hm
  have hv_pos : 0 < ‖diagReflVec m hm‖ ^ 2 := by rw [hv_sq]; positivity
  have hu₀_v : 2 * ⟪WithLp.toLp 2 (fun _ ↦ (Real.sqrt m)⁻¹), diagReflVec m hm⟫ /
      ‖diagReflVec m hm‖ ^ 2 = 1 := by
    have h1 : ⟪WithLp.toLp 2 (fun _ ↦ (Real.sqrt m)⁻¹), diagReflVec m hm⟫ =
        1 + (Real.sqrt m)⁻¹ := by
      dsimp [diagReflVec]; rw [inner_add_right, real_inner_self_eq_norm_sq, hu₀, hue]; norm_num
    rw [h1, hv_sq]; field_simp [hv_pos.ne']
  change (2 * ⟪WithLp.toLp 2 (fun _ ↦ (Real.sqrt m)⁻¹), diagReflVec m hm⟫ /
    ‖diagReflVec m hm‖ ^ 2) • diagReflVec m hm - WithLp.toLp 2 (fun _ ↦ (Real.sqrt m)⁻¹) = _
  rw [hu₀_v, one_smul]; dsimp [diagReflVec]; abel

private def pairIdx (n β : ℕ) : Fin n × Fin β ≃ Fin (β * n) :=
  finProdFinEquiv.trans (finCongr (mul_comm n β))

/-- Bi-Lipschitz chart map from `Fin (β * n) → ℝ` onto the closed unit polydisc in `Fin n → K`,
sending `fun _ ↦ 1` to `fun _ ↦ e.symm (EuclideanSpace.single ⟨0, hβ⟩ 1)`. -/
def cubeToKVec {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (β : ℕ) (hβ : 1 ≤ β) (e : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin β)) (n : ℕ)
    (u : Fin (β * n) → ℝ) : Fin n → K :=
  fun j ↦ e.symm (diagRefl β hβ (WithLp.toLp 2 (cubeToBall β fun a ↦ u (pairIdx n β (j, a)))))

/-- Inverse chart map from `Fin n → K` to `Fin (β * n) → ℝ`. -/
def KVecToCube {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (β : ℕ) (hβ : 1 ≤ β) (e : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin β)) (n : ℕ)
    (z : Fin n → K) : Fin (β * n) → ℝ :=
  fun r ↦ ballToCube β (diagRefl β hβ (e (z ((pairIdx n β).symm r).1))).ofLp
    ((pairIdx n β).symm r).2

/-- Left inverse identity `KVecToCube (cubeToKVec u) = u`. -/
theorem KVecToCube_cubeToKVec {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (β : ℕ) (hβ : 1 ≤ β) (e : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin β)) (n : ℕ)
    (u : Fin (β * n) → ℝ) : KVecToCube β hβ e n (cubeToKVec β hβ e n u) = u := by
  ext r; dsimp [KVecToCube, cubeToKVec]
  rw [e.apply_symm_apply, diagRefl_involutive]
  change ballToCube β (cubeToBall β _) _ = _
  rw [ballToCube_cubeToBall, Prod.eta, (pairIdx n β).apply_symm_apply]

/-- Right inverse identity `cubeToKVec (KVecToCube z) = z`. -/
theorem cubeToKVec_KVecToCube {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (β : ℕ) (hβ : 1 ≤ β) (e : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin β)) (n : ℕ)
    (z : Fin n → K) : cubeToKVec β hβ e n (KVecToCube β hβ e n z) = z := by
  ext j; dsimp [cubeToKVec, KVecToCube]
  rw [show (fun a ↦ ballToCube β (diagRefl β hβ (e (z ((pairIdx n β).symm
      (pairIdx n β (j, a))).1))).ofLp ((pairIdx n β).symm (pairIdx n β (j, a))).2) =
      ballToCube β (diagRefl β hβ (e (z j))).ofLp from by
    ext a; rw [(pairIdx n β).symm_apply_apply],
    cubeToBall_ballToCube]
  exact e.symm_apply_eq.mpr (diagRefl_involutive hβ (e (z j)))

private lemma norm_cubeToKVec_apply {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (β : ℕ) (hβ : 1 ≤ β) (e : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin β)) (n : ℕ)
    (u : Fin (β * n) → ℝ) (j : Fin n) :
    ‖cubeToKVec β hβ e n u j‖ = ‖fun a ↦ u (pairIdx n β (j, a))‖ := by
  simp [cubeToKVec, norm_toLp_cubeToBall]

/-- Every coordinate of `cubeToKVec` on `unitCube (β * n)` has norm at most `1`. -/
theorem norm_cubeToKVec_le_one {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (β : ℕ) (hβ : 1 ≤ β) (e : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin β)) (n : ℕ)
    {u : Fin (β * n) → ℝ} (hu : u ∈ unitCube (β * n)) (j : Fin n) :
    ‖cubeToKVec β hβ e n u j‖ ≤ 1 := by
  rw [norm_cubeToKVec_apply, pi_norm_le_iff_of_nonneg zero_le_one]; intro a
  simpa [Real.norm_eq_abs] using abs_le.mpr (mem_unitCube_iff.mp hu _)

/-- If `‖z j‖ ≤ 1` for all `j`, then `KVecToCube` maps `z` into `unitCube (β * n)`. -/
theorem mem_unitCube_KVecToCube {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (β : ℕ) (hβ : 1 ≤ β) (e : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin β)) (n : ℕ)
    {z : Fin n → K} (hz : ∀ j, ‖z j‖ ≤ 1) : KVecToCube β hβ e n z ∈ unitCube (β * n) := by
  rw [mem_unitCube_iff]; intro r
  set i := ((pairIdx n β).symm r).1
  have hle : |KVecToCube β hβ e n z r| ≤ ‖z i‖ := by
    change ‖ballToCube β (diagRefl β hβ (e (z i))).ofLp _‖ ≤ ‖z i‖
    calc ‖ballToCube β (diagRefl β hβ (e (z i))).ofLp _‖
        ≤ ‖ballToCube β (diagRefl β hβ (e (z i))).ofLp‖ := norm_le_pi_norm _ _
      _ = ‖diagRefl β hβ (e (z i))‖ := by rw [norm_ballToCube]
      _ = ‖z i‖ := by rw [(diagRefl β hβ).norm_map, e.norm_map]
  exact abs_le.mp (hle.trans (hz i))

/-- If `‖cubeToKVec β hβ e n u j‖ = 1`, some cube coordinate satisfies `|u r| = 1`. -/
theorem exists_abs_eq_one_of_norm_cubeToKVec {K : Type*} [NormedAddCommGroup K]
    [NormedSpace ℝ K] (β : ℕ) (hβ : 1 ≤ β) (e : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin β)) (n : ℕ)
    {u : Fin (β * n) → ℝ} {j : Fin n} (hj : ‖cubeToKVec β hβ e n u j‖ = 1) :
    ∃ r : Fin (β * n), |u r| = 1 := by
  have : Nonempty (Fin β) := ⟨⟨0, hβ⟩⟩
  rw [norm_cubeToKVec_apply, Pi.norm_def] at hj
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun a ↦ ‖u (pairIdx n β (j, a))‖₊
  refine ⟨pairIdx n β (j, a), ?_⟩
  have hcoe : (‖u (pairIdx n β (j, a))‖₊ : ℝ) = 1 := by rw [← ha]; exact_mod_cast hj
  simpa [Real.norm_eq_abs] using hcoe

/-- Value of `cubeToKVec` at the top corner `fun _ ↦ 1`. -/
theorem cubeToKVec_ones {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (β : ℕ) (hβ : 1 ≤ β) (e : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin β)) (n : ℕ) :
    cubeToKVec β hβ e n (fun _ ↦ 1) = fun _ ↦ e.symm (EuclideanSpace.single ⟨0, hβ⟩ 1) := by
  ext j; dsimp [cubeToKVec]
  rw [show WithLp.toLp 2 (cubeToBall β (fun _ ↦ 1)) =
      WithLp.toLp 2 (fun _ : Fin β ↦ (Real.sqrt β)⁻¹) from by ext i; simp [cubeToBall_ones hβ]]
  exact congrArg e.symm (diagRefl_ones hβ)

/-- Global Lipschitz bound for `cubeToKVec`. -/
theorem dist_cubeToKVec_le {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (β : ℕ) (hβ : 1 ≤ β) (e : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin β)) (n : ℕ)
    (u v : Fin (β * n) → ℝ) :
    dist (cubeToKVec β hβ e n u) (cubeToKVec β hβ e n v) ≤
      Real.sqrt β * (2 + Real.sqrt β) * dist u v := by
  rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]; intro j
  change ‖cubeToKVec β hβ e n u j - cubeToKVec β hβ e n v j‖ ≤ _
  simp only [cubeToKVec, ← map_sub, e.symm.norm_map, (diagRefl β hβ).norm_map, ← WithLp.toLp_sub]
  have hcb := cubeToBall_dist_le β (fun a ↦ u (pairIdx n β (j, a)))
    (fun a ↦ v (pairIdx n β (j, a)))
  refine (norm_toLp_le_sqrt_mul_norm _).trans ((mul_le_mul_of_nonneg_left hcb
    (Real.sqrt_nonneg β)).trans ?_)
  rw [← mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]; intro a; exact norm_le_pi_norm (u - v) _

/-- Global Lipschitz bound for `KVecToCube`. -/
theorem dist_KVecToCube_le {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (β : ℕ) (hβ : 1 ≤ β) (e : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin β)) (n : ℕ) (z w : Fin n → K) :
    dist (KVecToCube β hβ e n z) (KVecToCube β hβ e n w) ≤ (3 * Real.sqrt β) * ‖z - w‖ := by
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]; intro r
  change ‖KVecToCube β hβ e n z r - KVecToCube β hβ e n w r‖ ≤ _
  set i := ((pairIdx n β).symm r).1
  calc ‖KVecToCube β hβ e n z r - KVecToCube β hβ e n w r‖
      ≤ ‖ballToCube β (diagRefl β hβ (e (z i))).ofLp -
          ballToCube β (diagRefl β hβ (e (w i))).ofLp‖ :=
        norm_le_pi_norm (ballToCube β (diagRefl β hβ (e (z i))).ofLp -
          ballToCube β (diagRefl β hβ (e (w i))).ofLp) ((pairIdx n β).symm r).2
    _ ≤ (3 * Real.sqrt β) * ‖(diagRefl β hβ (e (z i))).ofLp - (diagRefl β hβ (e (w i))).ofLp‖ :=
        ballToCube_dist_le β _ _
    _ ≤ (3 * Real.sqrt β) * ‖diagRefl β hβ (e (z i)) - diagRefl β hβ (e (w i))‖ := by
        gcongr; exact norm_le_norm_toLp _
    _ = (3 * Real.sqrt β) * ‖z i - w i‖ := by
        rw [← map_sub, (diagRefl β hβ).norm_map, ← map_sub, e.norm_map]
    _ ≤ (3 * Real.sqrt β) * ‖z - w‖ := by gcongr; exact norm_le_pi_norm (z - w) i

/-- Perturbation bound for `s₁⁻¹ • a₁ - s₂⁻¹ • a₂` when `s₁, s₂ ≥ 1` and `‖a₂‖ ≤ 1`. -/
theorem inv_smul_sub_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s₁ s₂ d : ℝ} (hs1 : 1 ≤ s₁) (hs2 : 1 ≤ s₂) (hsd : |s₁ - s₂| ≤ d)
    {a₁ a₂ : V} (ha2 : ‖a₂‖ ≤ 1) : ‖s₁⁻¹ • a₁ - s₂⁻¹ • a₂‖ ≤ ‖a₁ - a₂‖ + d := by
  have hs1_pos : 0 < s₁ := by linarith
  have hs2_pos : 0 < s₂ := by linarith
  have h1 : ‖s₁⁻¹ • (a₁ - a₂)‖ ≤ ‖a₁ - a₂‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs1_pos.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hs1)
  have h2 : ‖(s₁⁻¹ - s₂⁻¹) • a₂‖ ≤ d := by
    rw [norm_smul, Real.norm_eq_abs,
      show s₁⁻¹ - s₂⁻¹ = (s₂ - s₁) / (s₁ * s₂) from by field_simp [hs1_pos.ne', hs2_pos.ne'],
      abs_div, abs_of_pos (mul_pos hs1_pos hs2_pos)]
    calc |s₂ - s₁| / (s₁ * s₂) * ‖a₂‖ ≤ |s₂ - s₁| / 1 * 1 :=
          mul_le_mul (div_le_div₀ (abs_nonneg _) le_rfl zero_lt_one (by nlinarith))
            ha2 (norm_nonneg _) (by positivity)
      _ ≤ d := by rw [div_one, mul_one, abs_sub_comm]; exact hsd
  rw [show s₁⁻¹ • a₁ - s₂⁻¹ • a₂ = s₁⁻¹ • (a₁ - a₂) + (s₁⁻¹ - s₂⁻¹) • a₂ from by
    simp only [smul_sub, sub_smul]; abel]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- Quantitative inversion bound recovering `‖z₁ - z₂‖` from differences of `dᵢ` and
`dᵢ • zᵢ` when `C⁻¹ ≤ d₁` and `‖z₂‖ ≤ 1`. -/
theorem z_sub_le_of_weighted_diff {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {z₁ z₂ : K} {d₁ d₂ : ℝ} {m₁ m₂ : K} {c C : ℝ}
    (hd₁_pos : 0 < d₁) (hd₁_lb : C⁻¹ ≤ d₁) (hC : 0 < C)
    (hm₁ : m₁ = d₁ • z₁) (hm₂ : m₂ = d₂ • z₂) (hz₂ : ‖z₂‖ ≤ 1)
    (hdiff_d : |d₁ - d₂| ≤ c) (hdiff_m : ‖m₁ - m₂‖ ≤ c) :
    ‖z₁ - z₂‖ ≤ 2 * C * c := by
  have hd₁_inv : d₁⁻¹ ≤ C := (inv_le_comm₀ hd₁_pos hC).mpr hd₁_lb
  have hdecomp : z₁ - z₂ = d₁⁻¹ • (m₁ - m₂) + (d₁⁻¹ * (d₂ - d₁)) • z₂ := by
    refine Eq.symm ?_
    calc d₁⁻¹ • (m₁ - m₂) + (d₁⁻¹ * (d₂ - d₁)) • z₂
        = z₁ + (-(d₁⁻¹ * d₂) + d₁⁻¹ * (d₂ - d₁)) • z₂ := by
          simp only [hm₁, hm₂, smul_sub, smul_smul, inv_mul_cancel₀ hd₁_pos.ne', one_smul]
          rw [sub_eq_add_neg, add_assoc, ← neg_smul, ← add_smul]
      _ = z₁ - z₂ := by
          rw [show -(d₁⁻¹ * d₂) + d₁⁻¹ * (d₂ - d₁) = -1 from by field_simp [hd₁_pos.ne']; ring,
            neg_one_smul, ← sub_eq_add_neg]
  have hc0 : 0 ≤ c := (norm_nonneg _).trans hdiff_m
  rw [hdecomp]
  calc ‖d₁⁻¹ • (m₁ - m₂) + (d₁⁻¹ * (d₂ - d₁)) • z₂‖
      ≤ ‖d₁⁻¹ • (m₁ - m₂)‖ + ‖(d₁⁻¹ * (d₂ - d₁)) • z₂‖ := norm_add_le _ _
    _ = d₁⁻¹ * ‖m₁ - m₂‖ + (d₁⁻¹ * |d₂ - d₁|) * ‖z₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd₁_pos.le),
          Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr hd₁_pos.le)]
    _ ≤ C * c + (C * c) * 1 := add_le_add (mul_le_mul hd₁_inv hdiff_m (norm_nonneg _) hC.le)
        (mul_le_mul (mul_le_mul hd₁_inv (by rw [abs_sub_comm]; exact hdiff_d)
          (abs_nonneg _) hC.le) hz₂ (norm_nonneg _) (mul_nonneg hC.le hc0))
    _ = 2 * C * c := by ring

/-- Permutation matrix swapping coordinate `0` and `k` in `Matrix (Fin m) (Fin m) R`. -/
@[expose] def swapMatrix (R : Type*) [Zero R] [One R] {m : ℕ} (k : Fin m) (h0 : 0 < m) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦ if Equiv.swap ⟨0, h0⟩ k i = j then 1 else 0

/-- Unfolding identity for `MetricMeasure.swapMatrix`. -/
theorem swapMatrix_def (R : Type*) [Zero R] [One R] {m : ℕ} (k : Fin m) (h0 : 0 < m) :
    swapMatrix R k h0 = Matrix.of fun i j ↦ if Equiv.swap ⟨0, h0⟩ k i = j then 1 else 0 := rfl

/-- Entrywise formula for `MetricMeasure.swapMatrix`. -/
@[simp]
theorem swapMatrix_apply (R : Type*) [Zero R] [One R] {m : ℕ} (k : Fin m) (h0 : 0 < m)
    (i j : Fin m) :
    swapMatrix R k h0 i j = if Equiv.swap ⟨0, h0⟩ k i = j then 1 else 0 := rfl

/-- Action of `swapMatrix` on column vectors. -/
theorem swapMatrix_mulVec {R : Type*} [Semiring R] {m : ℕ} (k : Fin m) (h0 : 0 < m)
    (v : Fin m → R) (i : Fin m) :
    (swapMatrix R k h0).mulVec v i = v (Equiv.swap ⟨0, h0⟩ k i) := by
  simp [Matrix.mulVec, dotProduct]

/-- `swapMatrix` is Hermitian (`star`-invariant). -/
theorem swapMatrix_star {R : Type*} [Semiring R] [StarRing R] {m : ℕ} (k : Fin m)
    (h0 : 0 < m) : star (swapMatrix R k h0) = swapMatrix R k h0 := by
  ext i j; simp only [Matrix.star_apply, swapMatrix_apply]
  by_cases h : Equiv.swap ⟨0, h0⟩ k j = i
  · simp [h, (Equiv.swap_apply_eq_iff.mp h).symm]
  · simp [h, show Equiv.swap ⟨0, h0⟩ k i ≠ j from fun hh ↦ h (Equiv.swap_apply_eq_iff.mp hh).symm]

/-- `swapMatrix` is an involution (`M * M = 1`). -/
theorem swapMatrix_mul_self {R : Type*} [Semiring R] {m : ℕ} (k : Fin m) (h0 : 0 < m) :
    swapMatrix R k h0 * swapMatrix R k h0 = 1 := by
  ext i j
  simp only [swapMatrix_def, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Equiv.swap_apply_self]

end MetricMeasure

end
