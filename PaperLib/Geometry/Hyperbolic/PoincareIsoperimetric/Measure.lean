module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Length

import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Curvature-`-κ` Poincaré Area Measures and Curve Lengths

Curvature-`-κ` ($\kappa > 0$) area measures and density-weighted curve lengths on the Poincaré
upper half-plane $\mathbb{H}$ (embedded in $\mathbb{C}$) and the Poincaré open unit disc
`Metric.ball 0 1`:

1. `UpperHalfPlane.poincareAreaMeasure` and `UpperHalfPlane.poincareLength`, together with
   `UpperHalfPlane.poincareAreaMeasure_one_eq_map` identifying the $\kappa = 1$ measure with the
   pushforward of Mathlib's invariant measure `volume : Measure ℍ` (which agrees with
   `UpperHalfPlane.riemannianVolume_eq_volume`) and exact $\kappa$-scaling laws.
2. `Complex.poincareAreaMeasure` and `Complex.poincareLength`, together with the exact hyperbolic
   area of centered discs `Complex.poincareAreaMeasure_ball_zero` and the exact scaling bridge
   `Complex.poincareLength_eq_mul_hyperbolicLength` to `TauCeti.hyperbolicLength`.

## Main declarations

* `UpperHalfPlane.poincareAreaMeasure`, `UpperHalfPlane.poincareAreaMeasure_one_eq_map`,
  `UpperHalfPlane.poincareAreaMeasure_eq_smul_one`,
  `UpperHalfPlane.poincareAreaMeasure_toReal_eq_inv_mul_one`,
  `UpperHalfPlane.poincareAreaMeasure_lt_top_iff_one`
* `UpperHalfPlane.poincareLength`, `UpperHalfPlane.poincareLength_eq_div_sqrt`
* `Complex.poincareAreaMeasure`, `Complex.poincareAreaMeasure_eq_smul_one`,
  `Complex.poincareAreaMeasure_toReal_eq_inv_mul_one`, `Complex.poincareAreaMeasure_ball_zero`,
  `Complex.poincareAreaMeasure_closedBall_zero`
* `Complex.poincareLength`, `Complex.poincareLength_eq_mul_hyperbolicLength`,
  `Complex.poincareLength_eq_div_sqrt`

## Formalization notes

None.
-/

public section

noncomputable section

open Complex MeasureTheory Metric Set
open scoped NNReal ENNReal

/-! ### Poincaré upper half-plane area measure and length -/

namespace UpperHalfPlane

/-- The curvature-`-κ` Poincaré area measure on the upper half-plane, embedded in `ℂ` as
`(κ * y ^ 2)⁻¹ dx dy` on `UpperHalfPlane.upperHalfPlaneSet` and `0` elsewhere. -/
@[expose] def poincareAreaMeasure (κ : ℝ) : Measure ℂ :=
  volume.withDensity
    (upperHalfPlaneSet.indicator fun z ↦ ENNReal.ofReal ((κ * z.im ^ 2)⁻¹))

theorem poincareAreaMeasure_def (κ : ℝ) :
    poincareAreaMeasure κ =
      volume.withDensity
        (upperHalfPlaneSet.indicator fun z ↦ ENNReal.ofReal ((κ * z.im ^ 2)⁻¹)) := rfl

/-- Evaluation of `UpperHalfPlane.poincareAreaMeasure` on a measurable set as a Lebesgue
integral over `s ∩ UpperHalfPlane.upperHalfPlaneSet`. -/
theorem poincareAreaMeasure_apply (κ : ℝ) {s : Set ℂ} (hs : MeasurableSet s) :
    poincareAreaMeasure κ s =
      ∫⁻ z in s ∩ upperHalfPlaneSet, ENNReal.ofReal ((κ * z.im ^ 2)⁻¹) := by
  rw [poincareAreaMeasure_def, withDensity_apply _ hs,
    setLIntegral_indicator isOpen_upperHalfPlaneSet.measurableSet, inter_comm]

/-- Every Lebesgue-null set has zero `UpperHalfPlane.poincareAreaMeasure`. -/
theorem poincareAreaMeasure_absolutelyContinuous_volume (κ : ℝ) :
    poincareAreaMeasure κ ≪ volume := by
  rw [poincareAreaMeasure_def]
  exact withDensity_absolutelyContinuous _ _

/-- At curvature `-1`, `UpperHalfPlane.poincareAreaMeasure 1` is the pushforward of Mathlib's
invariant measure `volume : Measure ℍ` along `UpperHalfPlane.coe`. -/
theorem poincareAreaMeasure_one_eq_map :
    poincareAreaMeasure 1 = Measure.map UpperHalfPlane.coe (volume : Measure ℍ) := by
  ext s hs
  rw [poincareAreaMeasure_apply 1 hs, Measure.map_apply measurable_coe hs, volume_eq_lintegral]
  have him : UpperHalfPlane.coe '' (UpperHalfPlane.coe ⁻¹' s) =
      s ∩ upperHalfPlaneSet := by
    ext z
    simp only [mem_image, mem_preimage, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hw, w.im_pos⟩
    · rintro ⟨hz, hzim⟩
      exact ⟨⟨z, hzim⟩, hz, rfl⟩
  rw [him]
  refine setLIntegral_congr_fun (hs.inter isOpen_upperHalfPlaneSet.measurableSet) fun z hz ↦ ?_
  have hzim : 0 < z.im := hz.2
  rw [one_mul, ← ENNReal.ofReal_coe_nnreal]
  congr 1
  simp [Real.nnNorm_of_nonneg hzim.le]

/-- Scaling of `UpperHalfPlane.poincareAreaMeasure` in `κ > 0`. -/
theorem poincareAreaMeasure_eq_smul_one {κ : ℝ} (hκ : 0 < κ) :
    poincareAreaMeasure κ = ENNReal.ofReal κ⁻¹ • poincareAreaMeasure 1 := by
  ext s hs
  rw [smul_apply, smul_eq_mul, poincareAreaMeasure_apply κ hs,
    poincareAreaMeasure_apply 1 hs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun (hs.inter isOpen_upperHalfPlaneSet.measurableSet) fun z _ ↦ ?_
  rw [one_mul, mul_inv, ENNReal.ofReal_mul (inv_nonneg.mpr hκ.le)]

/-- Real area scaling of `UpperHalfPlane.poincareAreaMeasure` in `κ > 0`. -/
theorem poincareAreaMeasure_toReal_eq_inv_mul_one {κ : ℝ} (hκ : 0 < κ) (s : Set ℂ) :
    (poincareAreaMeasure κ s).toReal = κ⁻¹ * (poincareAreaMeasure 1 s).toReal := by
  have hmeas : poincareAreaMeasure κ s = ENNReal.ofReal κ⁻¹ * poincareAreaMeasure 1 s := by
    rw [poincareAreaMeasure_eq_smul_one hκ, smul_apply, smul_eq_mul]
  rw [hmeas, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hκ.le)]

/-- Finiteness of `UpperHalfPlane.poincareAreaMeasure` is independent of `κ > 0`. -/
theorem poincareAreaMeasure_lt_top_iff_one {κ : ℝ} (hκ : 0 < κ) (s : Set ℂ) :
    poincareAreaMeasure κ s < ⊤ ↔ poincareAreaMeasure 1 s < ⊤ := by
  have hmeas : poincareAreaMeasure κ s = ENNReal.ofReal κ⁻¹ * poincareAreaMeasure 1 s := by
    rw [poincareAreaMeasure_eq_smul_one hκ, smul_apply, smul_eq_mul]
  have hne : ENNReal.ofReal κ⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hκ)).ne'
  rw [hmeas, ENNReal.mul_lt_top_iff]
  constructor
  · rintro (⟨_, h⟩ | h | h)
    · exact h
    · exact absurd h hne
    · simp [h]
  · intro h
    exact Or.inl ⟨ENNReal.ofReal_lt_top, h⟩

/-- The curvature-`-κ` Poincaré length of a curve `γ : ℝ → ℂ` over the unordered parameter
interval between `a` and `b`, weighted by `(Real.sqrt κ * z.im)⁻¹`. -/
@[expose] def poincareLength (κ : ℝ) (γ : ℝ → ℂ) (a b : ℝ) : ℝ :=
  TauCeti.densityLength (fun z ↦ (Real.sqrt κ * z.im)⁻¹) γ a b

theorem poincareLength_def (κ : ℝ) (γ : ℝ → ℂ) (a b : ℝ) :
    poincareLength κ γ a b =
      ∫ t in uIcc a b, (Real.sqrt κ * (γ t).im)⁻¹ * ‖deriv γ t‖ := by
  rw [poincareLength, TauCeti.densityLength_def]

@[simp]
theorem poincareLength_self (κ : ℝ) (γ : ℝ → ℂ) (a : ℝ) : poincareLength κ γ a a = 0 :=
  TauCeti.densityLength_self _ γ a

/-- `UpperHalfPlane.poincareLength` does not depend on the orientation of `[a, b]`. -/
theorem poincareLength_symm (κ : ℝ) (γ : ℝ → ℂ) (a b : ℝ) :
    poincareLength κ γ b a = poincareLength κ γ a b :=
  TauCeti.densityLength_symm _ γ a b

@[simp]
theorem poincareLength_const (κ : ℝ) (c : ℂ) (a b : ℝ) :
    poincareLength κ (fun _ ↦ c) a b = 0 :=
  TauCeti.densityLength_const _ c a b

/-- A curve whose interior values lie in `{z | 0 ≤ z.im}` has nonnegative Poincaré length. -/
theorem poincareLength_nonneg {κ : ℝ} {γ : ℝ → ℂ} {a b : ℝ}
    (hmem : ∀ t ∈ uIoo a b, 0 ≤ (γ t).im) : 0 ≤ poincareLength κ γ a b :=
  TauCeti.densityLength_nonneg fun t ht ↦
    inv_nonneg.mpr (mul_nonneg (Real.sqrt_nonneg κ) (hmem t ht))

/-- `UpperHalfPlane.poincareLength` on an ordered interval as an interval integral. -/
theorem poincareLength_eq_intervalIntegral (κ : ℝ) (γ : ℝ → ℂ) {a b : ℝ} (hab : a ≤ b) :
    poincareLength κ γ a b =
      ∫ t in a..b, (Real.sqrt κ * (γ t).im)⁻¹ * ‖deriv γ t‖ :=
  TauCeti.densityLength_eq_intervalIntegral _ γ hab

/-- `UpperHalfPlane.poincareLength` computed from an explicit interior derivative `γ'`. -/
theorem poincareLength_eq_integral (κ : ℝ) {γ γ' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt γ (γ' t) t) :
    poincareLength κ γ a b = ∫ t in a..b, (Real.sqrt κ * (γ t).im)⁻¹ * ‖γ' t‖ :=
  TauCeti.densityLength_eq_integral hab hderiv

/-- `UpperHalfPlane.poincareLength` depends only on `γ` on `uIoo a b`. -/
theorem poincareLength_congr {κ : ℝ} {γ δ : ℝ → ℂ} {a b : ℝ} (hδ : EqOn δ γ (uIoo a b)) :
    poincareLength κ δ a b = poincareLength κ γ a b :=
  TauCeti.densityLength_congr hδ

/-- Additivity of `UpperHalfPlane.poincareLength` along `[a, c]`. -/
theorem poincareLength_add {κ : ℝ} {γ : ℝ → ℂ} {a b c : ℝ} (hb : b ∈ uIcc a c)
    (hint : IntervalIntegrable
      (fun t ↦ (Real.sqrt κ * (γ t).im)⁻¹ * ‖deriv γ t‖) volume a c) :
    poincareLength κ γ a b + poincareLength κ γ b c = poincareLength κ γ a c :=
  TauCeti.densityLength_add hb hint

/-- Scaling of `UpperHalfPlane.poincareLength` by `(Real.sqrt κ)⁻¹`. -/
theorem poincareLength_eq_div_sqrt (κ : ℝ) (γ : ℝ → ℂ) (a b : ℝ) :
    poincareLength κ γ a b = poincareLength 1 γ a b / Real.sqrt κ := by
  rw [poincareLength_def, poincareLength_def, div_eq_inv_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_uIcc fun t _ ↦ ?_
  rw [Real.sqrt_one, one_mul, mul_inv, mul_assoc]

end UpperHalfPlane

/-! ### Poincaré unit disc area measure and length -/

namespace Complex

/-- The curvature-`-κ` Poincaré area measure on the open unit disc `Metric.ball 0 1`, given by
`4 / (κ * (1 - ‖z‖ ^ 2) ^ 2) dx dy` inside `Metric.ball 0 1` and `0` elsewhere. -/
@[expose] def poincareAreaMeasure (κ : ℝ) : Measure ℂ :=
  volume.withDensity
    ((Metric.ball (0 : ℂ) 1).indicator fun z ↦ ENNReal.ofReal (4 / (κ * (1 - ‖z‖ ^ 2) ^ 2)))

theorem poincareAreaMeasure_def (κ : ℝ) :
    poincareAreaMeasure κ =
      volume.withDensity
        ((Metric.ball (0 : ℂ) 1).indicator fun z ↦ ENNReal.ofReal (4 / (κ * (1 - ‖z‖ ^ 2) ^ 2))) :=
  rfl

/-- Evaluation of `Complex.poincareAreaMeasure` on a measurable set as a Lebesgue integral over
`s ∩ Metric.ball 0 1`. -/
theorem poincareAreaMeasure_apply (κ : ℝ) {s : Set ℂ} (hs : MeasurableSet s) :
    poincareAreaMeasure κ s =
      ∫⁻ z in s ∩ Metric.ball (0 : ℂ) 1, ENNReal.ofReal (4 / (κ * (1 - ‖z‖ ^ 2) ^ 2)) := by
  rw [poincareAreaMeasure_def, withDensity_apply _ hs,
    setLIntegral_indicator measurableSet_ball, inter_comm]

/-- Every Lebesgue-null set has zero `Complex.poincareAreaMeasure`. -/
theorem poincareAreaMeasure_absolutelyContinuous_volume (κ : ℝ) :
    poincareAreaMeasure κ ≪ volume := by
  rw [poincareAreaMeasure_def]
  exact withDensity_absolutelyContinuous _ _

/-- Scaling of `Complex.poincareAreaMeasure` in `κ > 0`. -/
theorem poincareAreaMeasure_eq_smul_one {κ : ℝ} (hκ : 0 < κ) :
    poincareAreaMeasure κ = ENNReal.ofReal κ⁻¹ • poincareAreaMeasure 1 := by
  ext s hs
  rw [smul_apply, smul_eq_mul, poincareAreaMeasure_apply κ hs,
    poincareAreaMeasure_apply 1 hs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun (hs.inter measurableSet_ball) fun z _ ↦ ?_
  rw [one_mul, div_eq_mul_inv, mul_inv, mul_left_comm, ← div_eq_mul_inv,
    ENNReal.ofReal_mul (inv_nonneg.mpr hκ.le)]

/-- Real area scaling of `Complex.poincareAreaMeasure` in `κ > 0`. -/
theorem poincareAreaMeasure_toReal_eq_inv_mul_one {κ : ℝ} (hκ : 0 < κ) (s : Set ℂ) :
    (poincareAreaMeasure κ s).toReal = κ⁻¹ * (poincareAreaMeasure 1 s).toReal := by
  have hmeas : poincareAreaMeasure κ s = ENNReal.ofReal κ⁻¹ * poincareAreaMeasure 1 s := by
    rw [poincareAreaMeasure_eq_smul_one hκ, smul_apply, smul_eq_mul]
  rw [hmeas, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hκ.le)]

/-- Exact hyperbolic area `4 * π * r ^ 2 / (κ * (1 - r ^ 2))` of a centered disc `Metric.ball 0 r`
(`0 ≤ r < 1`) at curvature `-κ` (`κ > 0`). -/
theorem poincareAreaMeasure_ball_zero {κ r : ℝ} (hκ : 0 < κ) (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    poincareAreaMeasure κ (Metric.ball 0 r) =
      ENNReal.ofReal (4 * Real.pi * r ^ 2 / (κ * (1 - r ^ 2))) := by
  have hsub : Metric.ball (0 : ℂ) r ∩ Metric.ball 0 1 = Metric.ball 0 r :=
    inter_eq_left.mpr (Metric.ball_subset_ball hr₁.le)
  rw [poincareAreaMeasure_apply κ measurableSet_ball, hsub,
    ← lintegral_indicator measurableSet_ball, ← Complex.lintegral_comp_polarCoord_symm]
  have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
  rw [htarget]
  let g : ℝ → ℝ≥0∞ := (Set.Iio r).indicator fun t ↦ ENNReal.ofReal (4 * t / (κ * (1 - t ^ 2) ^ 2))
  have hcongr : EqOn (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 •
      (Metric.ball (0 : ℂ) r).indicator
        (fun z ↦ ENNReal.ofReal (4 / (κ * (1 - ‖z‖ ^ 2) ^ 2))) (Complex.polarCoord.symm p))
      (fun p : ℝ × ℝ ↦ g p.1) (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
    rintro ⟨t, θ⟩ ⟨ht, _⟩
    have ht0 : 0 < t := ht
    have hnorm : ‖Complex.polarCoord.symm (t, θ)‖ = t := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos ht0]
    have hmem : (Complex.polarCoord.symm (t, θ) : ℂ) ∈ Metric.ball (0 : ℂ) r ↔ t < r := by
      simp [Metric.mem_ball, dist_zero_right, abs_of_pos ht0]
    simp only [smul_eq_mul, g]
    by_cases htr : t < r
    · rw [indicator_of_mem (hmem.mpr htr), indicator_of_mem htr, hnorm,
        ← ENNReal.ofReal_mul ht0.le]
      congr 1
      ring
    · rw [indicator_of_notMem (mt hmem.mp htr), indicator_of_notMem htr, mul_zero]
  rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hcongr]
  have hg_meas : Measurable g :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).indicator measurableSet_Iio
  rw [Measure.volume_eq_prod,
    setLIntegral_prod (fun p : ℝ × ℝ ↦ g p.1) (hg_meas.comp measurable_fst).aemeasurable]
  simp only [setLIntegral_const, Real.volume_Ioo, sub_neg_eq_add, ← two_mul,
    lintegral_mul_const _ hg_meas]
  have hf_cont : ContinuousOn (fun t : ℝ ↦ 4 * t / (κ * (1 - t ^ 2) ^ 2)) (Set.Icc 0 r) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    have ht1 : t < 1 := ht.2.trans_lt hr₁
    have hsq : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1]
    exact mul_ne_zero hκ.ne' (pow_ne_zero 2 hsq)
  have hf_int : IntervalIntegrable (fun t : ℝ ↦ 4 * t / (κ * (1 - t ^ 2) ^ 2)) volume 0 r :=
    hf_cont.intervalIntegrable_of_Icc hr₀
  have hf_Ioo : IntegrableOn (fun t : ℝ ↦ 4 * t / (κ * (1 - t ^ 2) ^ 2)) (Set.Ioo 0 r) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr₀).mp hf_int).mono_set Ioo_subset_Ioc_self
  have hf_nn : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 r)),
      0 ≤ 4 * t / (κ * (1 - t ^ 2) ^ 2) := by
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun t ht ↦ ?_)
    exact div_nonneg (mul_nonneg (by norm_num) ht.1.le) (mul_nonneg hκ.le (sq_nonneg _))
  have hFTC : ∫ t in (0 : ℝ)..r, 4 * t / (κ * (1 - t ^ 2) ^ 2) =
      2 * r ^ 2 / (κ * (1 - r ^ 2)) := by
    have hder : ∀ t ∈ uIcc 0 r,
        HasDerivAt (fun s : ℝ ↦ 2 / (κ * (1 - s ^ 2)))
          (4 * t / (κ * (1 - t ^ 2) ^ 2)) t := by
      intro t ht
      rw [uIcc_of_le hr₀] at ht
      have hne : κ * (1 - t ^ 2) ≠ 0 := by
        have ht1 : t < 1 := ht.2.trans_lt hr₁
        exact mul_ne_zero hκ.ne' (by nlinarith [ht.1])
      have hsub : HasDerivAt (fun s : ℝ ↦ κ * (1 - s ^ 2)) (κ * (0 - 2 * t)) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).pow 2)).const_mul κ
      refine ((hasDerivAt_const t (2 : ℝ)).div hsub hne).congr_deriv ?_
      have h1t : 1 - t ^ 2 ≠ 0 := fun h ↦ hne (by simp [h])
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hf_int]
    have h1r : 1 - r ^ 2 ≠ 0 := by nlinarith
    field_simp
    ring
  have hr_lint : (∫⁻ t in Set.Ioi (0 : ℝ), g t) =
      ENNReal.ofReal (2 * r ^ 2 / (κ * (1 - r ^ 2))) := by
    rw [show g = (Set.Iio r).indicator fun t ↦ ENNReal.ofReal (4 * t / (κ * (1 - t ^ 2) ^ 2))
        from rfl,
      setLIntegral_indicator measurableSet_Iio,
      show Set.Iio r ∩ Set.Ioi (0 : ℝ) = Set.Ioo 0 r by rw [inter_comm]; rfl,
      ← ofReal_integral_eq_lintegral_ofReal hf_Ioo hf_nn,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr₀, hFTC]
  rw [hr_lint, ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg zero_le_two (sq_nonneg _))
    (mul_nonneg hκ.le (by nlinarith)))]
  congr 1
  ring

/-- Exact hyperbolic area of a centered closed disc `Metric.closedBall 0 r` (`0 ≤ r < 1`). -/
theorem poincareAreaMeasure_closedBall_zero {κ r : ℝ} (hκ : 0 < κ) (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    poincareAreaMeasure κ (Metric.closedBall 0 r) =
      ENNReal.ofReal (4 * Real.pi * r ^ 2 / (κ * (1 - r ^ 2))) := by
  have hsph : poincareAreaMeasure κ (Metric.sphere (0 : ℂ) r) = 0 :=
    poincareAreaMeasure_absolutelyContinuous_volume κ (Measure.addHaar_sphere volume 0 r)
  have hcov : Metric.closedBall (0 : ℂ) r = Metric.ball 0 r ∪ Metric.sphere 0 r := by
    ext z
    simp only [mem_closedBall, mem_union, mem_ball, mem_sphere]
    exact le_iff_lt_or_eq
  have hdisj : Disjoint (Metric.ball (0 : ℂ) r) (Metric.sphere 0 r) :=
    disjoint_left.mpr fun z hzb hzs ↦ (mem_ball.mp hzb).ne (mem_sphere.mp hzs)
  rw [hcov, measure_union hdisj isClosed_sphere.measurableSet, hsph, add_zero,
    poincareAreaMeasure_ball_zero hκ hr₀ hr₁]

/-- The curvature-`-κ` Poincaré length of a curve `γ : ℝ → ℂ` on the unit disc, weighted by
`2 / (Real.sqrt κ * (1 - ‖z‖ ^ 2))`. -/
@[expose] def poincareLength (κ : ℝ) (γ : ℝ → ℂ) (a b : ℝ) : ℝ :=
  TauCeti.densityLength (fun z ↦ 2 / (Real.sqrt κ * (1 - ‖z‖ ^ 2))) γ a b

theorem poincareLength_def (κ : ℝ) (γ : ℝ → ℂ) (a b : ℝ) :
    poincareLength κ γ a b =
      ∫ t in uIcc a b, 2 / (Real.sqrt κ * (1 - ‖γ t‖ ^ 2)) * ‖deriv γ t‖ := by
  rw [poincareLength, TauCeti.densityLength_def]

@[simp]
theorem poincareLength_self (κ : ℝ) (γ : ℝ → ℂ) (a : ℝ) : poincareLength κ γ a a = 0 :=
  TauCeti.densityLength_self _ γ a

/-- `Complex.poincareLength` does not depend on the orientation of `[a, b]`. -/
theorem poincareLength_symm (κ : ℝ) (γ : ℝ → ℂ) (a b : ℝ) :
    poincareLength κ γ b a = poincareLength κ γ a b :=
  TauCeti.densityLength_symm _ γ a b

@[simp]
theorem poincareLength_const (κ : ℝ) (c : ℂ) (a b : ℝ) :
    poincareLength κ (fun _ ↦ c) a b = 0 :=
  TauCeti.densityLength_const _ c a b

/-- A curve whose interior values lie in `Metric.ball 0 1` has nonnegative Poincaré length. -/
theorem poincareLength_nonneg {κ : ℝ} {γ : ℝ → ℂ} {a b : ℝ}
    (hmem : ∀ t ∈ uIoo a b, ‖γ t‖ < 1) : 0 ≤ poincareLength κ γ a b :=
  TauCeti.densityLength_nonneg fun t ht ↦
    div_nonneg zero_le_two
      (mul_nonneg (Real.sqrt_nonneg κ) (by nlinarith [norm_nonneg (γ t), hmem t ht]))

/-- `Complex.poincareLength` on an ordered interval as an interval integral. -/
theorem poincareLength_eq_intervalIntegral (κ : ℝ) (γ : ℝ → ℂ) {a b : ℝ} (hab : a ≤ b) :
    poincareLength κ γ a b =
      ∫ t in a..b, 2 / (Real.sqrt κ * (1 - ‖γ t‖ ^ 2)) * ‖deriv γ t‖ :=
  TauCeti.densityLength_eq_intervalIntegral _ γ hab

/-- `Complex.poincareLength` computed from an explicit interior derivative `γ'`. -/
theorem poincareLength_eq_integral (κ : ℝ) {γ γ' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt γ (γ' t) t) :
    poincareLength κ γ a b =
      ∫ t in a..b, 2 / (Real.sqrt κ * (1 - ‖γ t‖ ^ 2)) * ‖γ' t‖ :=
  TauCeti.densityLength_eq_integral hab hderiv

/-- `Complex.poincareLength` depends only on `γ` on `uIoo a b`. -/
theorem poincareLength_congr {κ : ℝ} {γ δ : ℝ → ℂ} {a b : ℝ} (hδ : EqOn δ γ (uIoo a b)) :
    poincareLength κ δ a b = poincareLength κ γ a b :=
  TauCeti.densityLength_congr hδ

/-- Additivity of `Complex.poincareLength` along `[a, c]`. -/
theorem poincareLength_add {κ : ℝ} {γ : ℝ → ℂ} {a b c : ℝ} (hb : b ∈ uIcc a c)
    (hint : IntervalIntegrable
      (fun t ↦ 2 / (Real.sqrt κ * (1 - ‖γ t‖ ^ 2)) * ‖deriv γ t‖) volume a c) :
    poincareLength κ γ a b + poincareLength κ γ b c = poincareLength κ γ a c :=
  TauCeti.densityLength_add hb hint

/-- Relation between curvature-`-κ` Poincaré disc length `Complex.poincareLength` and Tau Ceti's
curvature-`-4` `TauCeti.hyperbolicLength`: `poincareLength κ = (2 / √κ) * hyperbolicLength`. -/
theorem poincareLength_eq_mul_hyperbolicLength (κ : ℝ) (γ : ℝ → ℂ) (a b : ℝ) :
    poincareLength κ γ a b = (2 / Real.sqrt κ) * TauCeti.hyperbolicLength γ a b := by
  rw [poincareLength_def, TauCeti.hyperbolicLength_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_uIcc fun t _ ↦ ?_
  rcases eq_or_ne (Real.sqrt κ) 0 with hκ | hκ
  · simp [hκ]
  · rw [div_eq_inv_mul, div_eq_inv_mul, mul_inv]
    ring

/-- Scaling of `Complex.poincareLength` by `(Real.sqrt κ)⁻¹`. -/
theorem poincareLength_eq_div_sqrt (κ : ℝ) (γ : ℝ → ℂ) (a b : ℝ) :
    poincareLength κ γ a b = poincareLength 1 γ a b / Real.sqrt κ := by
  rw [poincareLength_eq_mul_hyperbolicLength κ, poincareLength_eq_mul_hyperbolicLength 1,
    Real.sqrt_one, div_one]
  ring

end Complex
