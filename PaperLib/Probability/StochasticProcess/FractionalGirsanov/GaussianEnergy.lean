module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gaussian $L^2$-Energy Exponential-Moment Bounds

Exponential-square moments for centered 1D Gaussians, Jensen exponential-moment bounds for
time-integrated squared Gaussian processes, and $L^q$-norm estimates for $\sqrt{S}\exp(C_0 S)$
on quadratic Gaussian energies $S = a Z_0^2 + b \int_s^t Y_u^2\,du$.

## Main declarations

* `ProbabilityTheory.integrable_exp_mul_sq_gaussianReal`,
  `ProbabilityTheory.integral_exp_mul_sq_gaussianReal`.
* `ProbabilityTheory.integrable_exp_mul_integral_sq`,
  `ProbabilityTheory.integral_exp_mul_integral_sq_le`.
* `ProbabilityTheory.eLpNorm_sqrt_mul_exp_quadraticEnergy_le`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Integrability of `exp (c * Z²)` when `Z ~ N(0, v)` and `2 * c * v < 1`. -/
theorem integrable_exp_mul_sq_gaussianReal {Z : Ω → ℝ} {v : ℝ≥0} {c : ℝ}
    (hZ : HasLaw Z (gaussianReal 0 v) P) (hc : 2 * c * (v : ℝ) < 1) :
    Integrable (fun ω ↦ Real.exp (c * (Z ω) ^ 2)) P := by
  have := hZ.isProbabilityMeasure
  by_cases hv : v = 0
  · subst hv
    have hae : Z =ᵐ[P] 0 := by rw [gaussianReal_zero_var] at hZ; exact hZ.ae_eq_of_dirac
    exact (integrable_const (1 : ℝ)).congr (hae.mono fun ω hω ↦ by simp [hω])
  · have hb : 0 < (1 - 2 * c * (v : ℝ)) / (2 * (v : ℝ)) :=
      div_pos (sub_pos.mpr hc) (mul_pos two_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)))
    have hmap : Integrable (fun x : ℝ ↦ Real.exp (c * x ^ 2)) (gaussianReal 0 v) := by
      rw [gaussianReal_of_var_ne_zero 0 hv,
        integrable_withDensity_iff_integrable_smul₀' (measurable_gaussianPDF 0 v).aemeasurable
          (.of_forall fun _ ↦ gaussianPDF_lt_top),
        show (fun x : ℝ ↦ (gaussianPDF 0 v x).toReal • Real.exp (c * x ^ 2)) =
          fun x ↦ (√(2 * π * (v : ℝ)))⁻¹ *
            Real.exp (-((1 - 2 * c * (v : ℝ)) / (2 * (v : ℝ))) * x ^ 2) by
          ext x; rw [toReal_gaussianPDF, smul_eq_mul, gaussianPDFReal_def]; dsimp only
          rw [sub_zero, mul_assoc, ← Real.exp_add]; congr 2
          have hv0 : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv; field_simp [hv0]; ring]
      exact (integrable_exp_neg_mul_sq hb).const_mul _
    rw [← hZ.map_eq] at hmap
    exact (integrable_map_measure hmap.aestronglyMeasurable hZ.aemeasurable).mp hmap

/-- **Exact 1D Gaussian exponential-square moment**: if `Z ~ N(0, v)` and `2 * c * v < 1`, then
`∫ ω, exp (c * (Z ω)²) ∂P = (1 - 2 * c * v)^{-1/2}`. -/
theorem integral_exp_mul_sq_gaussianReal {Z : Ω → ℝ} {v : ℝ≥0} {c : ℝ}
    (hZ : HasLaw Z (gaussianReal 0 v) P) (hc : 2 * c * (v : ℝ) < 1) :
    ∫ ω, Real.exp (c * (Z ω) ^ 2) ∂P = (1 - 2 * c * (v : ℝ)) ^ (-(1 / 2 : ℝ)) := by
  have := hZ.isProbabilityMeasure
  by_cases hv : v = 0
  · subst hv
    have hae : Z =ᵐ[P] 0 := by rw [gaussianReal_zero_var] at hZ; exact hZ.ae_eq_of_dirac
    rw [integral_congr_ae (hae.mono fun ω hω ↦ show Real.exp (c * (Z ω) ^ 2) = 1 by simp [hω]),
      integral_const]; simp
  · have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    have h1_pos := sub_pos.mpr hc; let b := (1 - 2 * c * (v : ℝ)) / (2 * (v : ℝ))
    calc ∫ ω, Real.exp (c * (Z ω) ^ 2) ∂P
        = ∫ x, Real.exp (c * x ^ 2) ∂gaussianReal 0 v := by
          rw [← hZ.map_eq, integral_map hZ.aemeasurable (by fun_prop)]
      _ = ∫ x, gaussianPDFReal 0 v x * Real.exp (c * x ^ 2) := by
          simpa [smul_eq_mul] using integral_gaussianReal_eq_integral_smul hv
            (f := fun x : ℝ ↦ Real.exp (c * x ^ 2))
      _ = (√(2 * π * (v : ℝ)))⁻¹ * ∫ x, Real.exp (-b * x ^ 2) := by
          rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          rw [gaussianPDFReal_def]; dsimp only; rw [sub_zero, mul_assoc, ← Real.exp_add]
          congr 2; dsimp [b]; field_simp [hv_pos.ne']; ring
      _ = (√(2 * π * (v : ℝ)))⁻¹ * √(π / b) := by rw [integral_gaussian]
      _ = (1 - 2 * c * (v : ℝ)) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg h1_pos.le, ← Real.sqrt_eq_rpow,
            ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_inv]
          congr 1; dsimp [b]; field_simp [hv_pos.ne', Real.pi_pos.ne', h1_pos.ne']

private lemma lintegral_exp_mul_integral_sq_le [IsProbabilityMeasure P] {s t V c : ℝ}
    {Y : ℝ → Ω → ℝ} {v : ℝ → ℝ≥0} (hst : s < t) (hY_meas : Measurable (Function.uncurry Y))
    (hY_law : ∀ u ∈ Icc s t, HasLaw (Y u) (gaussianReal 0 (v u)) P)
    (hv : ∀ u ∈ Icc s t, (v u : ℝ) ≤ V) (hc0 : 0 ≤ c) (hc : 2 * c * (t - s) * V < 1) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (c * ∫ u in s..t, (Y u ω) ^ 2)) ∂P ≤
      ENNReal.ofReal ((1 - 2 * c * (t - s) * V) ^ (-(1 / 2 : ℝ))) := by
  have hts := sub_pos.mpr hst
  let ν : Measure ℝ := (ENNReal.ofReal (t - s))⁻¹ • volume.restrict (Ioc s t)
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hts).ne' ENNReal.ofReal_ne_top⟩
  let Φ : ℝ → Ω → ℝ≥0∞ := fun u ω ↦ ENNReal.ofReal (Real.exp (c * (t - s) * (Y u ω) ^ 2))
  have hΦ_meas : Measurable (Function.uncurry Φ) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul (hY_meas.pow_const 2)))
  have htonelli : ∫⁻ ω, ∫⁻ u, Φ u ω ∂ν ∂P ≤
      ENNReal.ofReal ((1 - 2 * c * (t - s) * V) ^ (-(1 / 2 : ℝ))) := by
    rw [lintegral_lintegral_swap (f := fun ω u ↦ Φ u ω) (hΦ_meas.comp measurable_swap).aemeasurable]
    have hae_ioc : ∀ᵐ u ∂ν, u ∈ Ioc s t := by
      rw [ae_iff]; change ((ENNReal.ofReal (t - s))⁻¹ • volume.restrict (Ioc s t)) (Ioc s t)ᶜ = 0
      rw [smul_apply, Measure.restrict_apply measurableSet_Ioc.compl, compl_inter_self,
        measure_empty, smul_zero]
    have hinner : ∀ᵐ u ∂ν, ∫⁻ ω, Φ u ω ∂P ≤
        ENNReal.ofReal ((1 - 2 * c * (t - s) * V) ^ (-(1 / 2 : ℝ))) := by
      filter_upwards [hae_ioc] with u hu
      have hu_icc := Set.Ioc_subset_Icc_self hu
      have h2c : 0 ≤ 2 * (c * (t - s)) := by positivity
      have hcu : 2 * (c * (t - s)) * (v u : ℝ) < 1 := by
        linarith [mul_le_mul_of_nonneg_left (hv u hu_icc) h2c]
      rw [← ofReal_integral_eq_lintegral_ofReal
        (integrable_exp_mul_sq_gaussianReal (hY_law u hu_icc) hcu)
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
        integral_exp_mul_sq_gaussianReal (hY_law u hu_icc) hcu]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.rpow_neg (sub_pos.mpr hcu).le, Real.rpow_neg (sub_pos.mpr hc).le]
      refine inv_anti₀ (Real.rpow_pos_of_pos (sub_pos.mpr hc) _)
        (Real.rpow_le_rpow (sub_pos.mpr hc).le ?_ (by norm_num))
      linarith [mul_le_mul_of_nonneg_left (hv u hu_icc) h2c]
    exact (lintegral_mono_ae hinner).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  have hjensen : ∀ᵐ ω ∂P,
      ENNReal.ofReal (Real.exp (c * ∫ u in s..t, (Y u ω) ^ 2)) ≤ ∫⁻ u, Φ u ω ∂ν := by
    filter_upwards [ae_lt_top hΦ_meas.lintegral_prod_left'
      (htonelli.trans_lt ENNReal.ofReal_lt_top).ne] with ω hfin
    have hYω_m : Measurable (fun u ↦ Y u ω) := hY_meas.comp (measurable_id.prodMk measurable_const)
    have hfin' : ∫⁻ u, ENNReal.ofReal (Real.exp (c * (t - s) * (Y u ω) ^ 2)) ∂ν < ∞ := hfin
    have hexp_int : Integrable (fun u ↦ Real.exp (c * (t - s) * (Y u ω) ^ 2)) ν :=
      ⟨(Real.continuous_exp.measurable.comp
        (measurable_const.mul (hYω_m.pow_const 2))).aestronglyMeasurable, by
        simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal (Real.exp_pos _).le] using hfin'⟩
    have hsq_int : Integrable (fun u ↦ c * (t - s) * (Y u ω) ^ 2) ν :=
      hexp_int.mono' (measurable_const.mul (hYω_m.pow_const 2)).aestronglyMeasurable
        (ae_of_all _ fun u ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          linarith [Real.add_one_le_exp (c * (t - s) * (Y u ω) ^ 2)])
    have havg : c * ∫ u in s..t, (Y u ω) ^ 2 = ∫ u, c * (t - s) * (Y u ω) ^ 2 ∂ν := by
      rw [intervalIntegral.integral_of_le hst.le]
      simp only [ν, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hts.le,
        smul_eq_mul, integral_const_mul]; field_simp [hts.ne']
    rw [havg, ← ofReal_integral_eq_lintegral_ofReal hexp_int
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal (convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
      isClosed_univ (ae_of_all _ fun _ ↦ Set.mem_univ _) hsq_int hexp_int)
  exact (lintegral_mono_ae hjensen).trans htonelli

/-- Integrability of `exp (c * ∫_s^t Y_u² du)` when `Y_u ~ N(0, v_u)` with `v_u ≤ V` and
`2 * c * (t - s) * V < 1`. -/
theorem integrable_exp_mul_integral_sq [IsProbabilityMeasure P] {s t V c : ℝ}
    {Y : ℝ → Ω → ℝ} {v : ℝ → ℝ≥0} (hst : s < t) (hY_meas : Measurable (Function.uncurry Y))
    (hY_law : ∀ u ∈ Icc s t, HasLaw (Y u) (gaussianReal 0 (v u)) P)
    (hv : ∀ u ∈ Icc s t, (v u : ℝ) ≤ V) (hc0 : 0 ≤ c) (hc : 2 * c * (t - s) * V < 1) :
    Integrable (fun ω ↦ Real.exp (c * ∫ u in s..t, (Y u ω) ^ 2)) P := by
  have hint_meas : StronglyMeasurable (fun ω ↦ ∫ u in s..t, (Y u ω) ^ 2) := by
    simp_rw [intervalIntegral.integral_of_le hst.le]
    exact (hY_meas.pow_const 2).stronglyMeasurable.integral_prod_left
  refine ⟨(Real.continuous_exp.comp_stronglyMeasurable
    (stronglyMeasurable_const.mul hint_meas)).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, show (fun ω ↦ ‖Real.exp (c * ∫ u in s..t, (Y u ω) ^ 2)‖ₑ) =
    fun ω ↦ ENNReal.ofReal (Real.exp (c * ∫ u in s..t, (Y u ω) ^ 2)) by
      ext _; exact Real.eNorm_eq_ofReal (Real.exp_pos _).le]
  exact (lintegral_exp_mul_integral_sq_le hst hY_meas hY_law hv hc0 hc).trans_lt
    ENNReal.ofReal_lt_top

/-- **Jensen exponential-moment bound for time integrals of squared Gaussian processes**: if
`Y u ~ N(0, v u)` with `v u ≤ V` on `[s, t]`, `0 ≤ c`, and `2 * c * (t - s) * V < 1`, then
`∫ ω, exp (c * ∫_s^t (Y u ω)² du) ∂P ≤ (1 - 2 * c * (t - s) * V)^{-1/2}`. -/
theorem integral_exp_mul_integral_sq_le [IsProbabilityMeasure P] {s t V c : ℝ}
    {Y : ℝ → Ω → ℝ} {v : ℝ → ℝ≥0} (hst : s < t) (hY_meas : Measurable (Function.uncurry Y))
    (hY_law : ∀ u ∈ Icc s t, HasLaw (Y u) (gaussianReal 0 (v u)) P)
    (hv : ∀ u ∈ Icc s t, (v u : ℝ) ≤ V) (hc0 : 0 ≤ c) (hc : 2 * c * (t - s) * V < 1) :
    ∫ ω, Real.exp (c * ∫ u in s..t, (Y u ω) ^ 2) ∂P ≤
      (1 - 2 * c * (t - s) * V) ^ (-(1 / 2 : ℝ)) := by
  have hli := lintegral_exp_mul_integral_sq_le hst hY_meas hY_law hv hc0 hc
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_exp_mul_integral_sq hst hY_meas hY_law hv hc0 hc)
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)] at hli
  exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (sub_pos.mpr hc).le _)).mp hli

private lemma rpow_neg_half_le_two {x : ℝ} (hx : x ≤ 3 / 4) : (1 - x) ^ (-(1 / 2 : ℝ)) ≤ 2 := by
  rw [Real.rpow_neg (by linarith)]
  have hval : ((1 / 4 : ℝ) ^ (1 / 2 : ℝ))⁻¹ = 2 := by
    rw [← Real.sqrt_eq_rpow, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  exact (inv_anti₀ (by positivity)
    (Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num))).trans_eq hval

private lemma quadraticEnergy_eq_zero_ae [IsProbabilityMeasure P]
    {a b s t V₁ : ℝ} {V₀ : ℝ≥0} {Z₀ : Ω → ℝ} {Y : ℝ → Ω → ℝ} {v₁ : ℝ → ℝ≥0}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hst : s < t) (hV₁ : 0 ≤ V₁)
    (hZ₀ : HasLaw Z₀ (gaussianReal 0 V₀) P) (hY_meas : Measurable (Function.uncurry Y))
    (hY_law : ∀ u ∈ Icc s t, HasLaw (Y u) (gaussianReal 0 (v₁ u)) P)
    (hv₁ : ∀ u ∈ Icc s t, (v₁ u : ℝ) ≤ V₁) (hE0 : a * (V₀ : ℝ) + b * (t - s) * V₁ = 0) :
    ∀ᵐ ω ∂P, a * (Z₀ ω) ^ 2 + b * ∫ u in s..t, (Y u ω) ^ 2 = 0 := by
  have haV0 : a * (V₀ : ℝ) = 0 := by
    linarith [mul_nonneg ha V₀.coe_nonneg, mul_nonneg (mul_nonneg hb (sub_nonneg.mpr hst.le)) hV₁]
  have hbV1 : b * (t - s) * V₁ = 0 := by linarith
  have hZ0_ae : ∀ᵐ ω ∂P, a * (Z₀ ω) ^ 2 = 0 := by
    rcases mul_eq_zero.mp haV0 with rfl | hV0
    · exact ae_of_all _ fun _ ↦ by simp
    · have hV0' : V₀ = 0 := NNReal.coe_eq_zero.mp hV0; subst hV0'
      rw [gaussianReal_zero_var] at hZ₀; exact hZ₀.ae_eq_of_dirac.mono fun ω hω ↦ by simp [hω]
  have hY0_ae : ∀ᵐ ω ∂P, b * ∫ u in s..t, (Y u ω) ^ 2 = 0 := by
    rcases mul_eq_zero.mp hbV1 with hbt | hV10
    · rcases mul_eq_zero.mp hbt with rfl | hts0
      · exact ae_of_all _ fun _ ↦ by simp
      · exact absurd hts0 (sub_pos.mpr hst).ne'
    · let ψ : ℝ → Ω → ℝ≥0∞ := fun u ω ↦ ENNReal.ofReal ((Y u ω) ^ 2)
      have hψ_m : Measurable (Function.uncurry ψ) :=
        ENNReal.measurable_ofReal.comp (hY_meas.pow_const 2)
      have hli : ∫⁻ ω, ∫⁻ u in Ioc s t, ψ u ω ∂volume ∂P = 0 := by
        rw [lintegral_lintegral_swap (f := fun ω u ↦ ψ u ω)
          (hψ_m.comp measurable_swap).aemeasurable]
        refine setLIntegral_eq_zero measurableSet_Ioc fun u hu ↦ ?_
        have hv0 : v₁ u = 0 := NNReal.coe_eq_zero.mp <|
          le_antisymm (hV10 ▸ hv₁ u (Set.Ioc_subset_Icc_self hu)) (v₁ u).coe_nonneg
        have hlaw := hY_law u (Set.Ioc_subset_Icc_self hu)
        rw [hv0, gaussianReal_zero_var] at hlaw
        exact (lintegral_eq_zero_iff' (ENNReal.measurable_ofReal.comp_aemeasurable
          (hlaw.aemeasurable.pow_const 2))).mpr (hlaw.ae_eq_of_dirac.mono fun ω hω ↦ by simp [hω])
      filter_upwards [(lintegral_eq_zero_iff hψ_m.lintegral_prod_left').mp hli] with ω hω
      rw [intervalIntegral.integral_of_le hst.le]
      have hω' : ∫⁻ u in Ioc s t, ENNReal.ofReal ((Y u ω) ^ 2) = 0 := hω
      have h0' : (fun u ↦ ENNReal.ofReal ((Y u ω) ^ 2)) =ᵐ[volume.restrict (Ioc s t)] 0 :=
        (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp
          ((hY_meas.comp (measurable_id.prodMk measurable_const)).pow_const 2))).mp hω'
      rw [integral_eq_zero_of_ae (h0'.mono fun _ hu ↦
        (ENNReal.ofReal_eq_zero.mp hu).antisymm (sq_nonneg _)), mul_zero]
  filter_upwards [hZ0_ae, hY0_ae] with ω h1 h2; rw [h1, h2, add_zero]

/-- **$L^q$-norm bound on `√S · exp (C₀ S)` for Gaussian quadratic energies**: for
`S ω = a * (Z₀ ω)² + b * ∫_s^t (Y u ω)² du` with `Z₀ ~ N(0, V₀)`, `Y u ~ N(0, v₁ u)` (`v₁ u ≤ V₁`),
`q ≥ 1`, `C₀ ≥ 0`, and `8 * q * C₀ * (a * V₀ + b * (t - s) * V₁) ≤ 1`,
`eLpNorm (√S · exp (C₀ S)) (ENNReal.ofReal q) P ≤ ENNReal.ofReal (2 √(8q) √(a V₀ + b (t - s) V₁))`.
-/
theorem eLpNorm_sqrt_mul_exp_quadraticEnergy_le [IsProbabilityMeasure P]
    {a b s t V₁ q C₀ : ℝ} {V₀ : ℝ≥0} {Z₀ : Ω → ℝ} {Y : ℝ → Ω → ℝ} {v₁ : ℝ → ℝ≥0}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hst : s < t) (hV₁ : 0 ≤ V₁) (hq : 1 ≤ q) (hC₀ : 0 ≤ C₀)
    (hZ₀ : HasLaw Z₀ (gaussianReal 0 V₀) P) (hY_meas : Measurable (Function.uncurry Y))
    (hY_law : ∀ u ∈ Icc s t, HasLaw (Y u) (gaussianReal 0 (v₁ u)) P)
    (hv₁ : ∀ u ∈ Icc s t, (v₁ u : ℝ) ≤ V₁)
    (hsmall : 8 * q * C₀ * (a * (V₀ : ℝ) + b * (t - s) * V₁) ≤ 1) :
    eLpNorm (fun ω ↦
      Real.sqrt (a * (Z₀ ω) ^ 2 + b * ∫ u in s..t, (Y u ω) ^ 2) *
        Real.exp (C₀ * (a * (Z₀ ω) ^ 2 + b * ∫ u in s..t, (Y u ω) ^ 2)))
      (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (2 * Real.sqrt (8 * q) * Real.sqrt (a * (V₀ : ℝ) + b * (t - s) * V₁)) := by
  let E := a * (V₀ : ℝ) + b * (t - s) * V₁
  let S : Ω → ℝ := fun ω ↦ a * (Z₀ ω) ^ 2 + b * ∫ u in s..t, (Y u ω) ^ 2
  have hS_nn : ∀ ω, 0 ≤ S ω := fun _ ↦ add_nonneg (mul_nonneg ha (sq_nonneg _))
    (mul_nonneg hb (intervalIntegral.integral_nonneg hst.le fun _ _ ↦ sq_nonneg _))
  have hE_nn : 0 ≤ E := add_nonneg (mul_nonneg ha V₀.coe_nonneg)
    (mul_nonneg (mul_nonneg hb (sub_nonneg.mpr hst.le)) hV₁)
  have hq_pos : 0 < q := by linarith
  rcases hE_nn.eq_or_lt with hE0 | hE_pos
  · have hzero : (fun ω ↦ Real.sqrt (S ω) * Real.exp (C₀ * S ω)) =ᵐ[P] 0 :=
      (quadraticEnergy_eq_zero_ae ha hb hst hV₁ hZ₀ hY_meas hY_law hv₁ hE0.symm).mono
        fun ω hω ↦ by dsimp only [S]; rw [hω, Real.sqrt_zero, zero_mul]; rfl
    rw [eLpNorm_congr_ae hzero, eLpNorm_zero]; exact bot_le
  · let κ := 1 / (16 * E) + q * C₀
    have h4κE : 4 * κ * E ≤ 3 / 4 := by
      have h1 : 4 * (1 / (16 * E)) * E = 1 / 4 := by field_simp [hE_pos.ne']; ring
      dsimp [κ, E] at hsmall ⊢; linarith
    have h1_lt : 2 * (2 * κ * a) * (V₀ : ℝ) ≤ 3 / 4 := by
      have hle : a * (V₀ : ℝ) ≤ E :=
        le_add_of_nonneg_right (mul_nonneg (mul_nonneg hb (sub_nonneg.mpr hst.le)) hV₁)
      nlinarith [mul_le_mul_of_nonneg_left hle (show 0 ≤ 4 * κ by positivity)]
    have h2_lt : 2 * (2 * κ * b) * (t - s) * V₁ ≤ 3 / 4 := by
      have hle : b * (t - s) * V₁ ≤ E := le_add_of_nonneg_left (mul_nonneg ha V₀.coe_nonneg)
      nlinarith [mul_le_mul_of_nonneg_left hle (show 0 ≤ 4 * κ by positivity)]
    have hI1 : ∫ ω, Real.exp (2 * κ * a * (Z₀ ω) ^ 2) ∂P ≤ 2 := by
      rw [integral_exp_mul_sq_gaussianReal hZ₀ (by linarith)]; exact rpow_neg_half_le_two h1_lt
    have hI2 : ∫ ω, Real.exp (2 * κ * b * ∫ u in s..t, (Y u ω) ^ 2) ∂P ≤ 2 :=
      (integral_exp_mul_integral_sq_le hst hY_meas hY_law hv₁ (by positivity)
        (by linarith)).trans (rpow_neg_half_le_two h2_lt)
    have hI1_int := integrable_exp_mul_sq_gaussianReal hZ₀
      (by linarith : 2 * (2 * κ * a) * V₀ < 1)
    have hI2_int := integrable_exp_mul_integral_sq hst hY_meas hY_law hv₁ (by positivity)
      (by linarith : 2 * (2 * κ * b) * (t - s) * V₁ < 1)
    have hS_li : ∫⁻ ω, ENNReal.ofReal (Real.exp (κ * S ω)) ∂P ≤ ENNReal.ofReal 2 := by
      let rhs : Ω → ℝ := fun ω ↦ (Real.exp (2 * κ * a * (Z₀ ω) ^ 2) +
        Real.exp (2 * κ * b * ∫ u in s..t, (Y u ω) ^ 2)) / 2
      have hamgm : ∀ ω, ENNReal.ofReal (Real.exp (κ * S ω)) ≤ ENNReal.ofReal (rhs ω) := fun ω ↦ by
        refine ENNReal.ofReal_le_ofReal ?_
        have hsplit : Real.exp (κ * S ω) = Real.exp (κ * a * (Z₀ ω) ^ 2) *
            Real.exp (κ * b * ∫ u in s..t, (Y u ω) ^ 2) := by
          rw [← Real.exp_add]; congr 1; dsimp [S]; ring
        have hsq1 : Real.exp (2 * κ * a * (Z₀ ω) ^ 2) = (Real.exp (κ * a * (Z₀ ω) ^ 2)) ^ 2 := by
          conv_rhs => rw [pow_two, ← Real.exp_add]
          congr 1; ring
        have hsq2 : Real.exp (2 * κ * b * ∫ u in s..t, (Y u ω) ^ 2) =
            (Real.exp (κ * b * ∫ u in s..t, (Y u ω) ^ 2)) ^ 2 := by
          conv_rhs => rw [pow_two, ← Real.exp_add]
          congr 1; ring
        dsimp only [rhs]; rw [hsplit, hsq1, hsq2]
        nlinarith [sq_nonneg (Real.exp (κ * a * (Z₀ ω) ^ 2) -
          Real.exp (κ * b * ∫ u in s..t, (Y u ω) ^ 2))]
      calc ∫⁻ ω, ENNReal.ofReal (Real.exp (κ * S ω)) ∂P
          ≤ ∫⁻ ω, ENNReal.ofReal (rhs ω) ∂P := lintegral_mono hamgm
        _ = ENNReal.ofReal (∫ ω, rhs ω ∂P) := (ofReal_integral_eq_lintegral_ofReal
            ((hI1_int.add hI2_int).div_const 2) (ae_of_all _ fun _ ↦
              div_nonneg (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (by norm_num))).symm
        _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal <| by
            dsimp only [rhs]; rw [integral_div, integral_add hI1_int hI2_int]; linarith
    have hpt : ∀ ω, ‖Real.sqrt (S ω) * Real.exp (C₀ * S ω)‖ₑ ^ q ≤
        ENNReal.ofReal ((8 * q * E) ^ (q / 2)) * ENNReal.ofReal (Real.exp (κ * S ω)) := fun ω ↦ by
      rw [Real.eNorm_eq_ofReal (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le),
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
          hq_pos.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hstep1 : S ω / (8 * q * E) ≤ Real.exp (S ω / (8 * q * E)) := by
        linarith [Real.add_one_le_exp (S ω / (8 * q * E))]
      have hstep2 : (S ω / (8 * q * E)) ^ (q / 2) ≤ Real.exp ((1 / (16 * E)) * S ω) := by
        refine (Real.rpow_le_rpow (div_nonneg (hS_nn ω) (by positivity)) hstep1
          (by positivity)).trans_eq ?_
        rw [← Real.exp_mul]; congr 1
        have hq0 : q ≠ 0 := hq_pos.ne'; have hE0 : E ≠ 0 := hE_pos.ne'
        field_simp [hq0, hE0]; ring
      have hstep3 : (S ω) ^ (q / 2) ≤ (8 * q * E) ^ (q / 2) * Real.exp ((1 / (16 * E)) * S ω) := by
        rw [Real.div_rpow (hS_nn ω) (by positivity)] at hstep2
        exact ((div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _)).mp hstep2).trans_eq
          (mul_comm _ _)
      rw [Real.mul_rpow (Real.sqrt_nonneg _) (Real.exp_pos _).le, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (hS_nn ω), ← Real.exp_mul, show (1 / 2 : ℝ) * q = q / 2 by ring]
      exact (mul_le_mul_of_nonneg_right hstep3 (Real.exp_pos _).le).trans_eq <| by
        rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp [κ]; ring
    have hS_aem : AEStronglyMeasurable (fun ω ↦ Real.sqrt (S ω) * Real.exp (C₀ * S ω)) P := by
      have hInt_m : StronglyMeasurable (fun ω ↦ ∫ u in s..t, (Y u ω) ^ 2) := by
        simp_rw [intervalIntegral.integral_of_le hst.le]
        exact (hY_meas.pow_const 2).stronglyMeasurable.integral_prod_left
      have hS_m := ((hZ₀.aemeasurable.pow_const 2).const_mul a).aestronglyMeasurable.add
        (hInt_m.aestronglyMeasurable.const_mul b)
      exact (Real.continuous_sqrt.comp_aestronglyMeasurable hS_m).mul
        (Real.continuous_exp.comp_aestronglyMeasurable (hS_m.const_mul C₀))
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq_pos).ne'
      ENNReal.ofReal_ne_top hS_aem, ENNReal.toReal_ofReal hq_pos.le]
    have hli_bound : ∫⁻ ω, ‖Real.sqrt (S ω) * Real.exp (C₀ * S ω)‖ₑ ^ q ∂P ≤
        ENNReal.ofReal ((8 * q * E) ^ (q / 2) * 2) := by
      calc ∫⁻ ω, ‖Real.sqrt (S ω) * Real.exp (C₀ * S ω)‖ₑ ^ q ∂P
          ≤ ∫⁻ ω, ENNReal.ofReal ((8 * q * E) ^ (q / 2)) *
              ENNReal.ofReal (Real.exp (κ * S ω)) ∂P := lintegral_mono hpt
        _ = ENNReal.ofReal ((8 * q * E) ^ (q / 2)) *
              ∫⁻ ω, ENNReal.ofReal (Real.exp (κ * S ω)) ∂P :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal ((8 * q * E) ^ (q / 2)) * ENNReal.ofReal 2 :=
            mul_le_mul_of_nonneg_left hS_li bot_le
        _ = ENNReal.ofReal ((8 * q * E) ^ (q / 2) * 2) :=
            (ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)).symm
    refine (ENNReal.rpow_le_rpow hli_bound (by positivity)).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (by norm_num),
      ← Real.rpow_mul (by positivity), show q / 2 * (1 / q) = 1 / 2 by field_simp [hq_pos.ne'],
      ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity)]
    have h2 : (2 : ℝ) ^ (1 / q) ≤ 2 := (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (div_le_one_of_le₀ hq hq_pos.le)).trans_eq (Real.rpow_one 2)
    calc Real.sqrt (8 * q) * Real.sqrt E * (2 : ℝ) ^ (1 / q)
        ≤ Real.sqrt (8 * q) * Real.sqrt E * 2 :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = 2 * Real.sqrt (8 * q) * Real.sqrt E := by ring

end ProbabilityTheory
