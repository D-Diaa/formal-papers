module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Beta.Cdf
public import TauCeti.Probability.Distributions.Beta.Symmetric
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Gamma.Beta

import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Symmetric Beta Truncation Moments and Signed Gaussian–Chi-Squared Ratios

Closed-form lower truncated moments on `[-1, 1]` for the centered symmetric Beta kernel
`(1 - u ^ 2) ^ (c - 1)` and its associated probability measure
`ν_c := (betaMeasure c c).map (fun x ↦ -1 + 2 * x)`, together with the joint independence and
exact Beta–Chi-squared law of the signed ratio `(Z / √(W + Z ^ 2), (W + Z ^ 2) / σ ^ 2)` for
independent `Z ~ N(0, σ ^ 2)` and `W / σ ^ 2 ~ χ²_d`.

## Main declarations

- `ProbabilityTheory.integral_one_sub_sq_rpow_eq_regularizedIncompleteBeta`: exact mass
  `∫ u in (-1)..v, (1 - u ^ 2) ^ (c - 1) = 2 ^ (2 * c - 1) * B(c, c) * I_{(v+1)/2}(c, c)` for
  `0 < c` and `v ∈ [-1, 1]`.
- `ProbabilityTheory.integral_mul_one_sub_sq_rpow`: exact first moment integral
  `∫ u in (-1)..v, u * (1 - u ^ 2) ^ (c - 1) = -((1 - v ^ 2) ^ c / (2 * c))` for `0 < c` and
  `v ∈ [-1, 1]`.
- `ProbabilityTheory.integral_one_sub_sq_rpow_pos`,
  `ProbabilityTheory.regularizedIncompleteBeta_self_pos_of_mem_Ioc`: strict positivity on
  `(-1, 1]`.
- `ProbabilityTheory.integral_mul_one_sub_sq_rpow_div_integral`: closed-form truncated first moment
  quotient on `(-1, 1]`.
- `ProbabilityTheory.setIntegral_id_centered_betaMeasure_Iic`,
  `ProbabilityTheory.measureReal_Iic_centered_betaMeasure`,
  `ProbabilityTheory.setIntegral_id_centered_betaMeasure_Iic_div`: measure-level lower-tail
  first moment, mass, and conditional expectation for `(betaMeasure c c).map (fun x ↦ -1 + 2 * x)`.
- `ProbabilityTheory.hasLaw_signedRatio_add_sq_of_indepFun`,
  `ProbabilityTheory.indepFun_signedRatio_add_sq_of_hasLaw`,
  `ProbabilityTheory.hasLaw_signedRatio_of_indepFun`: joint product law, independence, and centered
  symmetric Beta marginal for `Z / √(W + Z ^ 2)`.
- `ProbabilityTheory.integral_mul_one_sub_sq_rpow_div_integral_one_zero`: concrete `c = 1, v = 0`
  witness evaluating the truncated mean to `-1 / 2`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal

namespace ProbabilityTheory

section TruncationIntegrals

private lemma half_mem_Icc_of_mem_Icc {v : ℝ} (hv : v ∈ Icc (-1 : ℝ) 1) :
    (v + 1) / 2 ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [hv.1], by linarith [hv.2]⟩

private lemma one_sub_sq_rpow_eq_betaKernel {c t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (1 - (-1 + 2 * t) ^ 2) ^ (c - 1) =
      (2 : ℝ) ^ (2 * c - 2) * (t ^ (c - 1) * (1 - t) ^ (c - 1)) := by
  have ht0 : 0 < t := ht.1
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have hid : 1 - (-1 + 2 * t) ^ 2 = (2 ^ 2 : ℝ) * (t * (1 - t)) := by ring
  have h2pow : ((2 ^ 2 : ℝ)) ^ (c - 1) = (2 : ℝ) ^ (2 * c - 2) := by
    rw [← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul two_pos.le]
    congr 1
    push_cast
    ring
  rw [hid, Real.mul_rpow (by positivity) (mul_pos ht0 h1t).le, h2pow,
    Real.mul_rpow ht0.le h1t.le]

private lemma intervalIntegrable_one_sub_sq_rpow {c v : ℝ} (hc : 0 < c)
    (hv : v ∈ Icc (-1 : ℝ) 1) :
    IntervalIntegrable (fun u : ℝ ↦ (1 - u ^ 2) ^ (c - 1)) volume (-1) v := by
  have hIoo : IntegrableOn (fun u : ℝ ↦ (1 - u ^ 2) ^ (c - 1)) (Ioo (-1) 1) :=
    TauCeti.integrableOn_Ioo_one_sub_sq_rpow hc
  have h11 : IntervalIntegrable (fun u : ℝ ↦ (1 - u ^ 2) ^ (c - 1)) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2 hIoo
  refine h11.mono_set (uIcc_subset_uIcc left_mem_uIcc ?_)
  rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact hv

private lemma intervalIntegrable_mul_one_sub_sq_rpow {c v : ℝ} (hc : 0 < c)
    (hv : v ∈ Icc (-1 : ℝ) 1) :
    IntervalIntegrable (fun u : ℝ ↦ u * (1 - u ^ 2) ^ (c - 1)) volume (-1) v := by
  have hcont : ContinuousOn (fun u : ℝ ↦ u) (uIcc (-1 : ℝ) v) := continuousOn_id
  simpa using (intervalIntegrable_one_sub_sq_rpow hc hv).continuousOn_mul hcont

/-- Exact closed form for the lower truncated integral of `(1 - u ^ 2) ^ (c - 1)` on `[-1, 1]`
in terms of the regularized incomplete Beta function `TauCeti.regularizedIncompleteBeta`. -/
theorem integral_one_sub_sq_rpow_eq_regularizedIncompleteBeta {c v : ℝ} (hc : 0 < c)
    (hv : v ∈ Icc (-1 : ℝ) 1) :
    ∫ u in (-1 : ℝ)..v, (1 - u ^ 2) ^ (c - 1) =
      (2 : ℝ) ^ (2 * c - 1) * beta c c * TauCeti.regularizedIncompleteBeta c c ((v + 1) / 2) := by
  let x := (v + 1) / 2
  have hx : x ∈ Icc (0 : ℝ) 1 := half_mem_Icc_of_mem_Icc hv
  have hsub : ∫ u in (-1 : ℝ)..v, (1 - u ^ 2) ^ (c - 1) =
      2 * ∫ t in (0 : ℝ)..x, (1 - (-1 + 2 * t) ^ 2) ^ (c - 1) := by
    have h := intervalIntegral.integral_comp_add_mul
      (f := fun u : ℝ ↦ (1 - u ^ 2) ^ (c - 1)) (a := (0 : ℝ)) (b := x)
      (hc := (two_ne_zero : (2 : ℝ) ≠ 0)) (d := (-1 : ℝ))
    have ha : -1 + 2 * (0 : ℝ) = -1 := by ring
    have hb : -1 + 2 * x = v := by dsimp [x]; ring
    rw [ha, hb, smul_eq_mul] at h
    rw [h]
    field_simp
  have hcongr : ∫ t in (0 : ℝ)..x, (1 - (-1 + 2 * t) ^ 2) ^ (c - 1) =
      ∫ t in (0 : ℝ)..x, (2 : ℝ) ^ (2 * c - 2) * (t ^ (c - 1) * (1 - t) ^ (c - 1)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(volume : Measure ℝ).ae_ne 1] with t htne ht
    rw [uIoc_of_le hx.1] at ht
    have ht1 : t < 1 := lt_of_le_of_ne (ht.2.trans hx.2) htne
    exact one_sub_sq_rpow_eq_betaKernel ⟨ht.1, ht1⟩
  have h2 : (2 : ℝ) * (2 : ℝ) ^ (2 * c - 2) = (2 : ℝ) ^ (2 * c - 1) := by
    rw [show (2 * c - 1 : ℝ) = 1 + (2 * c - 2) by ring, Real.rpow_add two_pos, Real.rpow_one]
  rw [hsub, hcongr, intervalIntegral.integral_const_mul,
    TauCeti.regularizedIncompleteBeta_def_of_mem_Icc hc hc hx]
  have hbne : beta c c ≠ 0 := (beta_pos hc hc).ne'
  rw [← mul_assoc, h2]
  field_simp [hbne]

/-- Exact closed form for the lower truncated first-moment integral of the centered symmetric
Beta kernel on `[-1, 1]`. -/
theorem integral_mul_one_sub_sq_rpow {c v : ℝ} (hc : 0 < c) (hv : v ∈ Icc (-1 : ℝ) 1) :
    ∫ u in (-1 : ℝ)..v, u * (1 - u ^ 2) ^ (c - 1) = -((1 - v ^ 2) ^ c / (2 * c)) := by
  let F : ℝ → ℝ := fun u ↦ -((1 - u ^ 2) ^ c / (2 * c))
  have hcont : ContinuousOn F (Icc (-1 : ℝ) v) := by
    refine ContinuousOn.neg (ContinuousOn.div_const ?_ _)
    exact (continuousOn_const.sub (continuousOn_id.pow 2)).rpow_const fun _ _ ↦ Or.inr hc.le
  have hderiv : ∀ u ∈ Ioo (-1 : ℝ) v,
      HasDerivWithinAt F (u * (1 - u ^ 2) ^ (c - 1)) (Ioi u) u := by
    intro u hu
    have hu_sq : 1 - u ^ 2 ≠ 0 := by
      have hu1 : u < 1 := hu.2.trans_le hv.2
      nlinarith [hu.1, hu1]
    have hinner : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * u) u := by
      have hd := (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_pow 2 u)
      refine hd.congr_deriv ?_
      ring
    have hpow : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) ^ c)
        (-2 * u * c * (1 - u ^ 2) ^ (c - 1)) u :=
      hinner.rpow_const (Or.inl hu_sq)
    have hF : HasDerivAt F (-(-2 * u * c * (1 - u ^ 2) ^ (c - 1) / (2 * c))) u :=
      (hpow.div_const (2 * c)).neg
    have hval : -(-2 * u * c * (1 - u ^ 2) ^ (c - 1) / (2 * c)) =
        u * (1 - u ^ 2) ^ (c - 1) := by
      field_simp [hc.ne']
    rw [hval] at hF
    exact hF.hasDerivWithinAt
  have hint := intervalIntegrable_mul_one_sub_sq_rpow hc hv
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hv.1 hcont hderiv hint
  have hF_neg1 : F (-1 : ℝ) = 0 := by
    simp [F, hc.ne']
  rw [hftc, hF_neg1, sub_zero]

/-- For `0 < c` and `v ∈ (-1, 1]`, `(v + 1) / 2` is positive, so the symmetric regularized
incomplete Beta value is strictly positive. -/
theorem regularizedIncompleteBeta_self_pos_of_mem_Ioc {c v : ℝ} (hc : 0 < c)
    (hv : v ∈ Ioc (-1 : ℝ) 1) :
    0 < TauCeti.regularizedIncompleteBeta c c ((v + 1) / 2) :=
  (TauCeti.regularizedIncompleteBeta_pos_iff hc hc).2 (by linarith [hv.1])

/-- For `0 < c` and `v ∈ (-1, 1]`, the lower truncated integral of `(1 - u ^ 2) ^ (c - 1)` is
strictly positive. -/
theorem integral_one_sub_sq_rpow_pos {c v : ℝ} (hc : 0 < c) (hv : v ∈ Ioc (-1 : ℝ) 1) :
    0 < ∫ u in (-1 : ℝ)..v, (1 - u ^ 2) ^ (c - 1) := by
  rw [integral_one_sub_sq_rpow_eq_regularizedIncompleteBeta hc ⟨hv.1.le, hv.2⟩]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) (beta_pos hc hc))
    (regularizedIncompleteBeta_self_pos_of_mem_Ioc hc hv)

/-- Closed-form ratio of the lower truncated first-moment integral to the truncated mass integral
on `(-1, 1]`, where the denominator is strictly positive. -/
theorem integral_mul_one_sub_sq_rpow_div_integral {c v : ℝ} (hc : 0 < c)
    (hv : v ∈ Ioc (-1 : ℝ) 1) :
    (∫ u in (-1 : ℝ)..v, u * (1 - u ^ 2) ^ (c - 1)) /
        (∫ u in (-1 : ℝ)..v, (1 - u ^ 2) ^ (c - 1)) =
      -(1 - v ^ 2) ^ c /
        ((2 : ℝ) ^ (2 * c) * c * beta c c *
          TauCeti.regularizedIncompleteBeta c c ((v + 1) / 2)) := by
  have hv' : v ∈ Icc (-1 : ℝ) 1 := ⟨hv.1.le, hv.2⟩
  rw [integral_mul_one_sub_sq_rpow hc hv',
    integral_one_sub_sq_rpow_eq_regularizedIncompleteBeta hc hv']
  have h2pow : (2 : ℝ) ^ (2 * c) = 2 * (2 : ℝ) ^ (2 * c - 1) := by
    calc
      (2 : ℝ) ^ (2 * c) = (2 : ℝ) ^ (1 + (2 * c - 1)) := by ring_nf
      _ = 2 * (2 : ℝ) ^ (2 * c - 1) := by rw [Real.rpow_add two_pos, Real.rpow_one]
  have h2ne : (2 : ℝ) ^ (2 * c - 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hbne : beta c c ≠ 0 := (beta_pos hc hc).ne'
  have hine : TauCeti.regularizedIncompleteBeta c c ((v + 1) / 2) ≠ 0 :=
    (regularizedIncompleteBeta_self_pos_of_mem_Ioc hc hv).ne'
  rw [h2pow]
  field_simp [hc.ne', h2ne, hbne, hine]

end TruncationIntegrals

section CenteredBetaMeasure

private lemma preimage_centered_Iic (v : ℝ) :
    (fun x : ℝ ↦ -1 + 2 * x) ⁻¹' Iic v = Iic ((v + 1) / 2) := by
  ext x
  simp only [mem_preimage, mem_Iic]
  constructor <;> intro h <;> linarith

/-- Lower-tail mass of the centered symmetric Beta measure
`(betaMeasure c c).map (fun x ↦ -1 + 2 * x)` on `(-∞, v]`. -/
theorem measureReal_Iic_centered_betaMeasure {c : ℝ} (hc : 0 < c) (v : ℝ) :
    ((betaMeasure c c).map (fun x ↦ -1 + 2 * x)).real (Iic v) =
      TauCeti.regularizedIncompleteBeta c c ((v + 1) / 2) := by
  have hb : IsProbabilityMeasure (betaMeasure c c) := isProbabilityMeasureBeta hc hc
  rw [map_measureReal_apply (by fun_prop) measurableSet_Iic, preimage_centered_Iic,
    measureReal_Iic_betaMeasure hc hc]

/-- Closed-form lower-tail first moment integral of the centered symmetric Beta law on `(-∞, v]`
for `v ∈ [-1, 1]`. -/
theorem setIntegral_id_centered_betaMeasure_Iic {c v : ℝ} (hc : 0 < c)
    (hv : v ∈ Icc (-1 : ℝ) 1) :
    ∫ u in Iic v, u ∂((betaMeasure c c).map (fun x ↦ -1 + 2 * x)) =
      -((1 - v ^ 2) ^ c / ((2 : ℝ) ^ (2 * c) * c * beta c c)) := by
  let w : ℝ → ℝ≥0∞ := (Ioo (-1 : ℝ) 1).indicator fun z ↦
    ENNReal.ofReal ((1 - z ^ 2) ^ (c - 1) / beta (1 / 2) c)
  have hw_meas : Measurable w := Measurable.indicator (by fun_prop) measurableSet_Ioo
  have hw_lt : ∀ᵐ z ∂(volume.restrict (Iic v)), w z < ⊤ := ae_of_all _ fun z ↦ by
    by_cases hz : z ∈ Ioo (-1 : ℝ) 1 <;> simp [w, hz]
  rw [betaMeasure_map_centered_eq_withDensity c,
    setIntegral_withDensity_eq_setIntegral_toReal_smul hw_meas hw_lt _ measurableSet_Iic]
  have hcongr : ∫ z in Iic v, (w z).toReal • z =
      (beta (1 / 2) c)⁻¹ * ∫ z in Iic v, (Ioo (-1 : ℝ) 1).indicator
        (fun z ↦ z * (1 - z ^ 2) ^ (c - 1)) z := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Iic fun z _ ↦ ?_
    by_cases hz : z ∈ Ioo (-1 : ℝ) 1
    · have hnn : 0 ≤ (1 - z ^ 2) ^ (c - 1) / beta (1 / 2) c :=
        div_nonneg (Real.rpow_nonneg (by nlinarith [hz.1, hz.2]) _)
          (beta_pos (by norm_num) hc).le
      simp only [w, indicator_of_mem hz, ENNReal.toReal_ofReal hnn, smul_eq_mul]
      ring
    · simp [w, indicator_of_notMem hz]
  have hind : ∫ z in Iic v, (Ioo (-1 : ℝ) 1).indicator
      (fun z ↦ z * (1 - z ^ 2) ^ (c - 1)) z =
      ∫ z in (-1 : ℝ)..v, z * (1 - z ^ 2) ^ (c - 1) := by
    have hset : Iic v ∩ Ioo (-1 : ℝ) 1 =ᵐ[volume] Ioo (-1 : ℝ) v := by
      refine ae_eq_set.2 ⟨?_, ?_⟩
      · refine measure_mono_null (t := {v}) ?_ (by simp)
        rintro z ⟨⟨hzv, hz1, _⟩, hznot⟩
        rw [mem_singleton_iff]
        by_contra hne
        exact hznot ⟨hz1, lt_of_le_of_ne hzv hne⟩
      · refine measure_mono_null (t := (∅ : Set ℝ)) ?_ (by simp)
        rintro z ⟨⟨hz1, hzv⟩, hznot⟩
        exact hznot ⟨hzv.le, hz1, hzv.trans_le hv.2⟩
    rw [setIntegral_indicator measurableSet_Ioo, setIntegral_congr_set hset,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hv.1]
  rw [hcongr, hind, integral_mul_one_sub_sq_rpow hc hv,
    beta_one_half_left_eq_two_rpow_mul_beta_self c]
  have h2ne : (2 : ℝ) ^ (2 * c - 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have h2pow : (2 : ℝ) ^ (2 * c) = 2 * (2 : ℝ) ^ (2 * c - 1) := by
    calc
      (2 : ℝ) ^ (2 * c) = (2 : ℝ) ^ (1 + (2 * c - 1)) := by ring_nf
      _ = 2 * (2 : ℝ) ^ (2 * c - 1) := by rw [Real.rpow_add two_pos, Real.rpow_one]
  have hbne : beta c c ≠ 0 := (beta_pos hc hc).ne'
  rw [h2pow]
  field_simp [hc.ne', h2ne, hbne]

/-- Conditional expectation `E[U | U ≤ v]` (written as lower-tail integral divided by lower-tail
mass) for `U ~ (betaMeasure c c).map (fun x ↦ -1 + 2 * x)` and `v ∈ (-1, 1]`. -/
theorem setIntegral_id_centered_betaMeasure_Iic_div {c v : ℝ} (hc : 0 < c)
    (hv : v ∈ Ioc (-1 : ℝ) 1) :
    (∫ u in Iic v, u ∂((betaMeasure c c).map (fun x ↦ -1 + 2 * x))) /
        ((betaMeasure c c).map (fun x ↦ -1 + 2 * x)).real (Iic v) =
      -(1 - v ^ 2) ^ c /
        ((2 : ℝ) ^ (2 * c) * c * beta c c *
          TauCeti.regularizedIncompleteBeta c c ((v + 1) / 2)) := by
  rw [setIntegral_id_centered_betaMeasure_Iic hc ⟨hv.1.le, hv.2⟩,
    measureReal_Iic_centered_betaMeasure hc v]
  ring

end CenteredBetaMeasure

section SignedGaussianChiSquaredRatio

private lemma eq_centered_betaMeasure_prod_of_map_sq_of_map_neg
    {μ : Measure (ℝ × ℝ)} {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    {c : ℝ} (hc : 0 < c)
    (hneg : μ.map (fun p : ℝ × ℝ ↦ (-p.1, p.2)) = μ)
    (hsq : μ.map (fun p : ℝ × ℝ ↦ (p.1 ^ 2, p.2)) = (betaMeasure (1 / 2) c).prod ρ) :
    μ = ((betaMeasure c c).map (fun x ↦ -1 + 2 * x)).prod ρ := by
  let _ := isProbabilityMeasureBeta (by norm_num : (0 : ℝ) < 1 / 2) hc
  let _ := isProbabilityMeasureBeta hc hc
  have hfin_sq : IsFiniteMeasure (μ.map (fun p : ℝ × ℝ ↦ (p.1 ^ 2, p.2))) := by
    rw [hsq]; infer_instance
  let _ : IsFiniteMeasure μ :=
    Measure.isFiniteMeasure_of_map (μ := μ) (f := fun p : ℝ × ℝ ↦ (p.1 ^ 2, p.2)) (by fun_prop)
  let ν := (betaMeasure c c).map (fun x ↦ -1 + 2 * x)
  have hν_neg : ν.map (fun x : ℝ ↦ -x) = ν :=
    (TauCeti.Probability.isNegInvariant_map_centered_betaMeasure c).neg_eq_self
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  let μt : Measure ℝ := (μ.restrict (univ ×ˢ t)).map Prod.fst
  have hμt_apply (u : Set ℝ) (hu : MeasurableSet u) : μt u = μ (u ×ˢ t) := by
    rw [Measure.map_apply measurable_fst hu, Measure.restrict_apply (measurable_fst hu)]
    congr 1
    ext p
    simp [Set.mem_prod]
  have hμt_neg : μt.map (fun x : ℝ ↦ -x) = μt := by
    ext u hu
    rw [Measure.map_apply (by fun_prop) hu, hμt_apply _ (hu.preimage (by fun_prop)),
      hμt_apply _ hu]
    conv_rhs => rw [← hneg, Measure.map_apply (by fun_prop) (hu.prod ht)]
    congr 1
  have hμt_sq : μt.map (fun x : ℝ ↦ x ^ 2) = (ρ t) • betaMeasure (1 / 2) c := by
    ext u hu
    rw [Measure.map_apply (by fun_prop) hu, hμt_apply _ (hu.preimage (by fun_prop)),
      smul_apply, smul_eq_mul, mul_comm (ρ t)]
    have hpre : ((fun x : ℝ ↦ x ^ 2) ⁻¹' u) ×ˢ t =
        (fun p : ℝ × ℝ ↦ (p.1 ^ 2, p.2)) ⁻¹' (u ×ˢ t) := by
      ext p
      simp [Set.mem_prod]
    rw [hpre, ← Measure.map_apply (by fun_prop) (hu.prod ht), hsq, Measure.prod_prod]
  have hνt_neg : ((ρ t) • ν).map (fun x : ℝ ↦ -x) = (ρ t) • ν := by
    rw [Measure.map_smul _ (by fun_prop), hν_neg]
  have hνt_sq : ((ρ t) • ν).map (fun x : ℝ ↦ x ^ 2) = (ρ t) • betaMeasure (1 / 2) c := by
    rw [Measure.map_smul _ (by fun_prop)]
    congr 1
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    exact betaMeasure_map_centered_sq c
  have heq : μt = (ρ t) • ν :=
    Measure.eq_of_map_sq_eq_of_map_neg_eq_self μt ((ρ t) • ν) hμt_neg hνt_neg
      (hμt_sq.trans hνt_sq.symm)
  calc
    μ (s ×ˢ t) = μt s := (hμt_apply s hs).symm
    _ = ((ρ t) • ν) s := by rw [heq]
    _ = ν.prod ρ (s ×ˢ t) := by
      rw [smul_apply, smul_eq_mul, Measure.prod_prod, mul_comm]

/-- For independent `Z ~ N(0, σ²)` (`0 < σ`) and `W` with `W / σ² ~ χ²_d` (`0 < d`), the
signed ratio `Z / √(W + Z²)` and the normalized total sum of squares `(W + Z²) / σ²` are
jointly distributed as `((betaMeasure (d / 2) (d / 2)).map (fun x ↦ -1 + 2 * x)) ⊗ χ²_{d + 1}`. -/
theorem hasLaw_signedRatio_add_sq_of_indepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z W : Ω → ℝ}
    {σ d : ℝ} (hσ : 0 < σ) (hd : 0 < d) (hZW : IndepFun Z W P)
    (hZ : HasLaw Z (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (hW : HasLaw (fun ω ↦ W ω / σ ^ 2) (chiSquaredMeasure d) P) :
    HasLaw (fun ω ↦ (Z ω / √(W ω + Z ω ^ 2), (W ω + Z ω ^ 2) / σ ^ 2))
      (((betaMeasure (d / 2) (d / 2)).map (fun x ↦ -1 + 2 * x)).prod
        (chiSquaredMeasure (d + 1))) P := by
  let _ : IsProbabilityMeasure (gaussianReal 0 (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)) :=
    instIsProbabilityMeasureGaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩
  let _ : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  let _ := isProbabilityMeasure_chiSquaredMeasure hd.le
  let _ := isProbabilityMeasure_chiSquaredMeasure (by linarith : (0 : ℝ) ≤ d + 1)
  let _ := isProbabilityMeasure_gammaMeasure (by positivity : 0 < (1 / 2 : ℝ)) one_half_pos
  let _ := isProbabilityMeasure_gammaMeasure (by positivity : 0 < d / 2) one_half_pos
  let _ := isProbabilityMeasure_gammaMeasure (by positivity : 0 < 1 / 2 + d / 2) one_half_pos
  let _ := isProbabilityMeasureBeta (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : 0 < d / 2)
  let _ := isProbabilityMeasureBeta (by positivity : 0 < d / 2) (by positivity : 0 < d / 2)
  let Z₀ : Ω → ℝ := fun ω ↦ Z ω / σ
  let W₀ : Ω → ℝ := fun ω ↦ W ω / σ ^ 2
  have hZ₀_meas : AEMeasurable Z₀ P := hZ.aemeasurable.div_const σ
  have hW₀_meas : AEMeasurable W₀ P := hW.aemeasurable
  have hZ₀ : HasLaw Z₀ (gaussianReal 0 1) P := by
    have hm : (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).map (fun z : ℝ ↦ z / σ) =
        gaussianReal 0 1 := by
      have hmul : (fun z : ℝ ↦ z / σ) = fun z ↦ σ⁻¹ * z := by
        ext z; simp [div_eq_mul_inv, mul_comm]
      rw [hmul, gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := ⟨σ ^ 2, sq_nonneg σ⟩) σ⁻¹,
        mul_zero]
      congr 1
      apply NNReal.coe_injective
      change ((σ⁻¹) ^ 2) * (σ ^ 2) = 1
      field_simp [hσ.ne']
    exact (HasLaw.mk (by fun_prop) hm).fun_comp hZ
  have hZW₀ : IndepFun Z₀ W₀ P :=
    hZW.comp (measurable_id.div_const σ) (measurable_id.div_const (σ ^ 2))
  have hZ₀sq : HasLaw (fun ω ↦ Z₀ ω ^ 2) (gammaMeasure (1 / 2) (1 / 2)) P := by
    have hg : HasLaw (fun z : ℝ ↦ z ^ 2) (gammaMeasure (1 / 2) (1 / 2)) (gaussianReal 0 1) := by
      refine ⟨by fun_prop, ?_⟩
      rw [gaussianReal_map_sq, chiSquaredMeasure_eq_gammaMeasure one_pos]
    exact hg.fun_comp hZ₀
  have hW₀gamma : HasLaw W₀ (gammaMeasure (d / 2) (1 / 2)) P := by
    simpa only [chiSquaredMeasure_eq_gammaMeasure hd] using hW
  have hZ₀W₀sq : IndepFun (fun ω ↦ Z₀ ω ^ 2) W₀ P :=
    hZW₀.comp (measurable_id.pow_const 2) measurable_id
  have hsq_joint :
      HasLaw (fun ω ↦ (Z₀ ω ^ 2 / (Z₀ ω ^ 2 + W₀ ω), Z₀ ω ^ 2 + W₀ ω))
        ((betaMeasure (1 / 2) (d / 2)).prod (chiSquaredMeasure (d + 1))) P := by
    have hgamma := hasLaw_div_add_prod_gammaMeasure_of_indepFun
      (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : 0 < d / 2) one_half_pos
      hZ₀W₀sq hZ₀sq hW₀gamma
    have hsum_chi : gammaMeasure (1 / 2 + d / 2) (1 / 2) = chiSquaredMeasure (d + 1) := by
      rw [chiSquaredMeasure_eq_gammaMeasure (by linarith : 0 < d + 1)]
      congr 1
      ring
    rwa [hsum_chi] at hgamma
  have hneg_joint :
      (P.map (fun ω ↦ (Z₀ ω / √(W₀ ω + Z₀ ω ^ 2), W₀ ω + Z₀ ω ^ 2))).map
          (fun p : ℝ × ℝ ↦ (-p.1, p.2)) =
        P.map (fun ω ↦ (Z₀ ω / √(W₀ ω + Z₀ ω ^ 2), W₀ ω + Z₀ ω ^ 2)) := by
    have hZ₀_neg : HasLaw (-Z₀) (gaussianReal 0 1) P := by
      have hm : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
        simpa only [neg_zero] using gaussianReal_map_neg (μ := 0) (v := 1)
      exact (HasLaw.mk (by fun_prop) hm).fun_comp hZ₀
    have hpair_neg : HasLaw (fun ω ↦ (-Z₀ ω, W₀ ω))
        ((gaussianReal 0 1).prod (chiSquaredMeasure d)) P :=
      (hZW₀.comp measurable_neg measurable_id).hasLaw_prod hZ₀_neg hW
    have hpair : HasLaw (fun ω ↦ (Z₀ ω, W₀ ω))
        ((gaussianReal 0 1).prod (chiSquaredMeasure d)) P :=
      hZW₀.hasLaw_prod hZ₀ hW
    have hmap_eq : P.map (fun ω ↦ (-Z₀ ω, W₀ ω)) = P.map (fun ω ↦ (Z₀ ω, W₀ ω)) :=
      hpair_neg.map_eq.trans hpair.map_eq.symm
    let f : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1 / √(q.2 + q.1 ^ 2), q.2 + q.1 ^ 2)
    have hf : Measurable f := by fun_prop
    have hpair_meas : AEMeasurable (fun ω ↦ (Z₀ ω, W₀ ω)) P := hpair.aemeasurable
    have hpair_neg_meas : AEMeasurable (fun ω ↦ (-Z₀ ω, W₀ ω)) P := hpair_neg.aemeasurable
    calc
      (P.map (fun ω ↦ (Z₀ ω / √(W₀ ω + Z₀ ω ^ 2), W₀ ω + Z₀ ω ^ 2))).map
          (fun p : ℝ × ℝ ↦ (-p.1, p.2))
          = ((P.map (fun ω ↦ (Z₀ ω, W₀ ω))).map f).map (fun p : ℝ × ℝ ↦ (-p.1, p.2)) := by
        rw [AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hpair_meas]
        rfl
      _ = (P.map (fun ω ↦ (Z₀ ω, W₀ ω))).map ((fun p : ℝ × ℝ ↦ (-p.1, p.2)) ∘ f) :=
        Measure.map_map (by fun_prop) hf
      _ = (P.map (fun ω ↦ (-Z₀ ω, W₀ ω))).map ((fun p : ℝ × ℝ ↦ (-p.1, p.2)) ∘ f) := by
        rw [hmap_eq]
      _ = P.map (((fun p : ℝ × ℝ ↦ (-p.1, p.2)) ∘ f) ∘ fun ω ↦ (-Z₀ ω, W₀ ω)) :=
        AEMeasurable.map_map_of_aemeasurable (by fun_prop) hpair_neg_meas
      _ = P.map (f ∘ fun ω ↦ (Z₀ ω, W₀ ω)) := by
        congr 1
        funext ω
        simp [f, neg_div]
      _ = P.map (fun ω ↦ (Z₀ ω / √(W₀ ω + Z₀ ω ^ 2), W₀ ω + Z₀ ω ^ 2)) := rfl
  have hsq_eq :
      (P.map (fun ω ↦ (Z₀ ω / √(W₀ ω + Z₀ ω ^ 2), W₀ ω + Z₀ ω ^ 2))).map
          (fun p : ℝ × ℝ ↦ (p.1 ^ 2, p.2)) =
        (betaMeasure (1 / 2) (d / 2)).prod (chiSquaredMeasure (d + 1)) := by
    have hmeas0 : AEMeasurable
        (fun ω ↦ (Z₀ ω / √(W₀ ω + Z₀ ω ^ 2), W₀ ω + Z₀ ω ^ 2)) P := by
      exact ((hZ₀_meas.div ((hW₀_meas.add (hZ₀_meas.pow_const 2)).sqrt)).prodMk
        (hW₀_meas.add (hZ₀_meas.pow_const 2)))
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hmeas0, ← hsq_joint.map_eq]
    refine Measure.map_congr ?_
    have hWpos : ∀ᵐ ω ∂P, 0 < W₀ ω :=
      (hW.ae_iff (p := fun y : ℝ ↦ 0 < y) (measurable_const.lt measurable_id)).2
        (ae_pos_chiSquaredMeasure hd)
    filter_upwards [hWpos] with ω hWω
    have hden : 0 < W₀ ω + Z₀ ω ^ 2 := by positivity
    simp only [Function.comp_apply, div_pow, Real.sq_sqrt hden.le]
    rw [add_comm (Z₀ ω ^ 2) (W₀ ω)]
  have hlaw₀ :
      HasLaw (fun ω ↦ (Z₀ ω / √(W₀ ω + Z₀ ω ^ 2), W₀ ω + Z₀ ω ^ 2))
        (((betaMeasure (d / 2) (d / 2)).map (fun x ↦ -1 + 2 * x)).prod
          (chiSquaredMeasure (d + 1))) P := by
    refine ⟨?_, eq_centered_betaMeasure_prod_of_map_sq_of_map_neg (by positivity) hneg_joint hsq_eq⟩
    exact ((hZ₀_meas.div ((hW₀_meas.add (hZ₀_meas.pow_const 2)).sqrt)).prodMk
      (hW₀_meas.add (hZ₀_meas.pow_const 2)))
  refine hlaw₀.congr (ae_of_all _ fun ω ↦ ?_)
  have hsqrt : √(W₀ ω + Z₀ ω ^ 2) = √(W ω + Z ω ^ 2) / σ := by
    have hid : W₀ ω + Z₀ ω ^ 2 = (W ω + Z ω ^ 2) / σ ^ 2 := by
      dsimp [Z₀, W₀]
      field_simp [hσ.ne']
    rw [hid, Real.sqrt_div' _ (sq_nonneg σ), Real.sqrt_sq hσ.le]
  dsimp [Z₀, W₀]
  rw [hsqrt]
  refine Prod.ext ?_ ?_
  · field_simp [hσ.ne']
  · field_simp [hσ.ne']

/-- Independence of the signed ratio `Z / √(W + Z²)` and total sum of squares `W + Z²`
for independent `Z ~ N(0, σ²)` (`0 < σ`) and `W / σ² ~ χ²_d` (`0 < d`). -/
theorem indepFun_signedRatio_add_sq_of_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z W : Ω → ℝ}
    {σ d : ℝ} (hσ : 0 < σ) (hd : 0 < d) (hZW : IndepFun Z W P)
    (hZ : HasLaw Z (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (hW : HasLaw (fun ω ↦ W ω / σ ^ 2) (chiSquaredMeasure d) P) :
    IndepFun (fun ω ↦ Z ω / √(W ω + Z ω ^ 2)) (fun ω ↦ W ω + Z ω ^ 2) P := by
  let _ : IsProbabilityMeasure (gaussianReal 0 (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)) :=
    instIsProbabilityMeasureGaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩
  let _ : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  let _ := isProbabilityMeasureBeta (by positivity : 0 < d / 2) (by positivity : 0 < d / 2)
  let _ := isProbabilityMeasure_chiSquaredMeasure (by linarith : (0 : ℝ) ≤ d + 1)
  let _ : IsProbabilityMeasure ((betaMeasure (d / 2) (d / 2)).map (fun x ↦ -1 + 2 * x)) :=
    inferInstance
  have hjoint := hasLaw_signedRatio_add_sq_of_indepFun hσ hd hZW hZ hW
  have hratio : HasLaw (fun ω ↦ Z ω / √(W ω + Z ω ^ 2))
      ((betaMeasure (d / 2) (d / 2)).map (fun x ↦ -1 + 2 * x)) P :=
    MeasureTheory.measurePreserving_fst.hasLaw.fun_comp hjoint
  have hsum : HasLaw (fun ω ↦ (W ω + Z ω ^ 2) / σ ^ 2) (chiSquaredMeasure (d + 1)) P :=
    MeasureTheory.measurePreserving_snd.hasLaw.fun_comp hjoint
  have hind := (indepFun_iff_hasLaw_prodMk_prod hratio hsum).2 hjoint
  have heq : (fun ω ↦ W ω + Z ω ^ 2) = fun ω ↦ σ ^ 2 * ((W ω + Z ω ^ 2) / σ ^ 2) := by
    ext ω
    field_simp [hσ.ne']
  rw [heq]
  exact hind.comp measurable_id (measurable_const_mul (σ ^ 2))

/-- Marginal centered symmetric Beta law of the signed ratio `Z / √(W + Z²)` for independent
`Z ~ N(0, σ²)` (`0 < σ`) and `W / σ² ~ χ²_d` (`0 < d`). -/
theorem hasLaw_signedRatio_of_indepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z W : Ω → ℝ}
    {σ d : ℝ} (hσ : 0 < σ) (hd : 0 < d) (hZW : IndepFun Z W P)
    (hZ : HasLaw Z (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (hW : HasLaw (fun ω ↦ W ω / σ ^ 2) (chiSquaredMeasure d) P) :
    HasLaw (fun ω ↦ Z ω / √(W ω + Z ω ^ 2))
      ((betaMeasure (d / 2) (d / 2)).map (fun x ↦ -1 + 2 * x)) P := by
  let _ := isProbabilityMeasureBeta (by positivity : 0 < d / 2) (by positivity : 0 < d / 2)
  let _ := isProbabilityMeasure_chiSquaredMeasure (by linarith : (0 : ℝ) ≤ d + 1)
  let _ : IsProbabilityMeasure ((betaMeasure (d / 2) (d / 2)).map (fun x ↦ -1 + 2 * x)) :=
    inferInstance
  exact MeasureTheory.measurePreserving_fst.hasLaw.fun_comp
    (hasLaw_signedRatio_add_sq_of_indepFun hσ hd hZW hZ hW)

end SignedGaussianChiSquaredRatio

section Witnesses

/-- Concrete nontrivial witness (`c = 1`, `v = 0`): the uniform centered symmetric Beta law on
`[-1, 1]` truncated to `[-1, 0]` has truncated mean `-1 / 2`. -/
theorem integral_mul_one_sub_sq_rpow_div_integral_one_zero :
    (∫ u in (-1 : ℝ)..0, u * (1 - u ^ 2) ^ ((1 : ℝ) - 1)) /
        (∫ u in (-1 : ℝ)..0, (1 - u ^ 2) ^ ((1 : ℝ) - 1)) = -(1 / 2 : ℝ) := by
  rw [integral_mul_one_sub_sq_rpow_div_integral one_pos ⟨by norm_num, by norm_num⟩]
  have hbeta : beta (1 : ℝ) 1 = 1 := by
    rw [beta_one_right one_pos, div_one]
  have hreg : TauCeti.regularizedIncompleteBeta (1 : ℝ) 1 ((0 + 1) / 2) = 1 / 2 := by
    rw [TauCeti.regularizedIncompleteBeta_one_right one_pos (by norm_num) (by norm_num)]
    norm_num
  rw [hbeta, hreg]
  norm_num

end Witnesses

end ProbabilityTheory
