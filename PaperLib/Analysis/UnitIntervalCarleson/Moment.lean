module

public import PaperLib.Analysis.UnitIntervalCarleson.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Fubini Moment Identity, Gamma Estimate, and Carleson Moment Asymptotics on `[0, 1)`

This module develops power-moment identities and asymptotic decay bounds for $s$-Carleson and
vanishing $s$-Carleson measures on $[0, 1)$:

1. **Fubini moment identity**: for any finite measure `ν` and exponent `a > 0`,
   `∫ t in Set.Ico (0 : ℝ) 1, t ^ a ∂ν` equals
   `a * ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (a - 1) * ν.real (Set.Ico t 1)` via Tonelli's theorem
   (`lintegral_lintegral_swap`).
2. **Elementary Gamma bound**: for `a > 0` and `s ≥ 0`,
   `∫ t in Set.Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ s ≤ Real.Gamma (s + 1) / a ^ (s + 1)`
   via the change of variables `t = Real.exp (-v)` on `(0, ∞)` and `1 - Real.exp (-v) ≤ v`.
3. **$O(z^{-s})$ Carleson moment bound**: for `s > 0`, `IsUnitCarlesonWith s C ν`, and `z > 1`,
   `∫ t in Set.Ico (0 : ℝ) 1, t ^ (z - 1) ∂ν` is bounded by
   `(C : ℝ) * (2 ^ s * max 1 (Real.Gamma (s + 2))) * z ^ (-s)`.
4. **$o(z^{-s})$ vanishing Carleson asymptotics**: for `s > 0` and `IsVanishingUnitCarleson s ν`,
   `∫ t in Set.Ico (0 : ℝ) 1, t ^ (z - 1) ∂ν = o(z ^ (-s))` as `z → +∞`.
5. **Sharpness and concrete checks**: exact evaluation on `volume.restrict (Set.Ico 0 1)`
   (`∫ t in Ico 0 1, t ^ (z - 1) = z⁻¹`) showing sharpness of the `z ^ (-s)` rate and failure
   of little-o decay without the vanishing hypothesis, alongside exponential decay for point masses.

## Main declarations

* `MeasureTheory.integral_rpow_Ico_eq_integral_Ioo`,
  `MeasureTheory.integral_rpow_eq_integral_Ioo`,
  `MeasureTheory.integrableOn_rpow_mul_measureReal_Ico`: Fubini moment identity and integrability.
* `MeasureTheory.integrableOn_Ioo_rpow_mul_one_sub_rpow`,
  `MeasureTheory.integral_Ioo_rpow_mul_one_sub_rpow_le`: elementary Gamma bound.
* `MeasureTheory.integral_rpow_sub_one_le_of_isUnitCarlesonWith`: uniform `z ^ (-s)` bound for
  `s`-Carleson measures.
* `MeasureTheory.exists_forall_ge_integral_rpow_sub_one_le`,
  `MeasureTheory.tendsto_rpow_mul_integral_rpow_sub_one_zero`: uniform little-o bound and limit
  for vanishing `s`-Carleson measures.
* `MeasureTheory.integral_rpow_sub_one_volume_Ico`,
  `MeasureTheory.not_exists_forall_ge_integral_rpow_sub_one_le_volume_Ico`,
  `MeasureTheory.integral_rpow_sub_one_dirac_zero`,
  `MeasureTheory.integral_rpow_sub_one_dirac_half`: concrete witness evaluations and sharpness.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Fubini Moment Identity (`lem:uic-fubini-moment`) -/

section FubiniMoment

private lemma lintegral_Ico_rpow_eq_lintegral_Ioo {ν : Measure ℝ} [IsFiniteMeasure ν]
    {a : ℝ} (ha : 0 < a) :
    ∫⁻ x in Set.Ico (0 : ℝ) 1, ENNReal.ofReal (x ^ a) ∂ν =
      ENNReal.ofReal a *
        ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (a - 1) * ν.real (Set.Ico t 1)) := by
  let K : ℝ → ℝ → ℝ≥0∞ :=
    fun x t ↦ ({p : ℝ × ℝ | p.2 ≤ p.1}).indicator
      (fun p ↦ ENNReal.ofReal (p.2 ^ (a - 1))) (x, t)
  have hK_meas : Measurable (Function.uncurry K) :=
    (measurable_snd.pow_const (a - 1)).ennreal_ofReal.indicator
      (measurableSet_le measurable_snd measurable_fst)
  have hinner_x : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      ENNReal.ofReal a * ∫⁻ t in Set.Ioo (0 : ℝ) 1, K x t = ENNReal.ofReal (x ^ a) := by
    intro x hx
    have hset : Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioc 0 x := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
      exact ⟨fun ⟨hux, h0, _⟩ ↦ ⟨h0, hux⟩, fun ⟨h0, hux⟩ ↦ ⟨hux, h0, hux.trans_lt hx.2⟩⟩
    have hK_eq : ∫⁻ t in Set.Ioo (0 : ℝ) 1, K x t =
        ∫⁻ t in Set.Ioo (0 : ℝ) x, ENNReal.ofReal (t ^ (a - 1)) := by
      have hind : (fun t ↦ K x t) = (Set.Iic x).indicator (fun t ↦ ENNReal.ofReal (t ^ (a - 1))) :=
        funext fun t ↦ by simp [K, Set.indicator_apply]
      rw [hind, lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        hset, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    rw [hK_eq, TauCeti.lintegral_ofReal_rpow_Ioo (by linarith : -1 < a - 1) hx.1,
      ← ENNReal.ofReal_mul ha.le]
    congr 1
    have ha' : (a - 1) + 1 = a := by ring
    rw [ha', mul_div_cancel₀ _ ha.ne']
  have hinner_t : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ∫⁻ x in Set.Ico (0 : ℝ) 1, K x t ∂ν =
        ENNReal.ofReal (t ^ (a - 1) * ν.real (Set.Ico t 1)) := by
    intro t ht
    have hset : Set.Ici t ∩ Set.Ico (0 : ℝ) 1 = Set.Ico t 1 := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ico]
      exact ⟨fun ⟨htu, _, hu1⟩ ↦ ⟨htu, hu1⟩, fun ⟨htu, hu1⟩ ↦ ⟨htu, ht.1.le.trans htu, hu1⟩⟩
    have hind : (fun x ↦ K x t) = (Set.Ici t).indicator (fun _ ↦ ENNReal.ofReal (t ^ (a - 1))) :=
      funext fun x ↦ by simp [K, Set.indicator_apply]
    rw [hind, lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      setLIntegral_const, hset, ← ENNReal.ofReal_toReal (measure_ne_top ν (Set.Ico t 1)),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)]
    simp only [Measure.real_def]
  calc ∫⁻ x in Set.Ico (0 : ℝ) 1, ENNReal.ofReal (x ^ a) ∂ν
    _ = ∫⁻ x in Set.Ico (0 : ℝ) 1,
          (ENNReal.ofReal a * ∫⁻ t in Set.Ioo (0 : ℝ) 1, K x t) ∂ν :=
      lintegral_congr_ae (μ := ν.restrict (Set.Ico (0 : ℝ) 1))
        ((ae_restrict_mem measurableSet_Ico).mono fun x hx ↦ (hinner_x x hx).symm)
    _ = ENNReal.ofReal a * ∫⁻ x in Set.Ico (0 : ℝ) 1, (∫⁻ t in Set.Ioo (0 : ℝ) 1, K x t) ∂ν :=
      lintegral_const_mul _ hK_meas.lintegral_prod_right
    _ = ENNReal.ofReal a * ∫⁻ t in Set.Ioo (0 : ℝ) 1, (∫⁻ x in Set.Ico (0 : ℝ) 1, K x t ∂ν) := by
      congr 1
      exact lintegral_lintegral_swap (μ := ν.restrict (Set.Ico (0 : ℝ) 1))
        (ν := volume.restrict (Set.Ioo (0 : ℝ) 1)) hK_meas.aemeasurable
    _ = ENNReal.ofReal a *
          ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (a - 1) * ν.real (Set.Ico t 1)) := by
      congr 1
      exact lintegral_congr_ae (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
        ((ae_restrict_mem measurableSet_Ioo).mono hinner_t)

private lemma integrableOn_rpow_Ico {ν : Measure ℝ} [IsFiniteMeasure ν]
    {a : ℝ} (ha : 0 < a) : IntegrableOn (fun t : ℝ ↦ t ^ a) (Set.Ico 0 1) ν := by
  refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top ν _))
    (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
  rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.1 a)]
  exact Real.rpow_le_one ht.1 ht.2.le ha.le

/-- Integrability of `t ↦ t ^ (a - 1) * ν.real (Set.Ico t 1)` on `(0, 1)` for `a > 0` and any
finite measure `ν`. -/
theorem integrableOn_rpow_mul_measureReal_Ico {ν : Measure ℝ} [IsFiniteMeasure ν]
    {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * ν.real (Set.Ico t 1)) (Set.Ioo 0 1) := by
  have hanti : Antitone (fun t : ℝ ↦ ν.real (Set.Ico t 1)) := fun _ _ h ↦
    ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (Set.Ico_subset_Ico_left h))
  have hmeas : Measurable (fun t : ℝ ↦ t ^ (a - 1) * ν.real (Set.Ico t 1)) :=
    (measurable_id.pow_const (a - 1)).mul hanti.measurable
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun t : ℝ ↦ t ^ (a - 1) * ν.real (Set.Ico t 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.1.le _) ENNReal.toReal_nonneg
  have hlt_top : ∫⁻ t in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (t ^ (a - 1) * ν.real (Set.Ico t 1)) ≠ ⊤ := by
    have hlhs_ne_top : ∫⁻ x in Set.Ico (0 : ℝ) 1, ENNReal.ofReal (x ^ a) ∂ν ≠ ⊤ := by
      have hnn_x : 0 ≤ᵐ[ν.restrict (Set.Ico (0 : ℝ) 1)] fun x : ℝ ↦ x ^ a := by
        filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
        exact Real.rpow_nonneg hx.1 a
      rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_rpow_Ico ha) hnn_x]
      exact ENNReal.ofReal_ne_top
    rw [lintegral_Ico_rpow_eq_lintegral_Ioo ha] at hlhs_ne_top
    intro htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha).ne'] at hlhs_ne_top
    exact hlhs_ne_top rfl
  exact (lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable hnn).mp hlt_top

/-- **Fubini moment identity on `[0, 1)`**: for any finite measure `ν` and `a > 0`,
`∫ t in Set.Ico (0 : ℝ) 1, t ^ a ∂ν` equals
`a * ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (a - 1) * ν.real (Set.Ico t 1)`. -/
theorem integral_rpow_Ico_eq_integral_Ioo {ν : Measure ℝ} [IsFiniteMeasure ν]
    {a : ℝ} (ha : 0 < a) :
    ∫ t in Set.Ico (0 : ℝ) 1, t ^ a ∂ν =
      a * ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (a - 1) * ν.real (Set.Ico t 1) := by
  have hnn_lhs : 0 ≤ᵐ[ν.restrict (Set.Ico (0 : ℝ) 1)] fun x : ℝ ↦ x ^ a := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    exact Real.rpow_nonneg hx.1 a
  have hnn_rhs : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun t : ℝ ↦ t ^ (a - 1) * ν.real (Set.Ico t 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.1.le _) ENNReal.toReal_nonneg
  have heq := lintegral_Ico_rpow_eq_lintegral_Ioo (ν := ν) ha
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_rpow_Ico ha) hnn_lhs,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_rpow_mul_measureReal_Ico ha) hnn_rhs,
    ← ENNReal.ofReal_mul ha.le] at heq
  have hnonneg_lhs : 0 ≤ ∫ t in Set.Ico (0 : ℝ) 1, t ^ a ∂ν :=
    setIntegral_nonneg measurableSet_Ico fun t ht ↦ Real.rpow_nonneg ht.1 a
  have hnonneg_rhs : 0 ≤ a * ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (a - 1) * ν.real (Set.Ico t 1) :=
    mul_nonneg ha.le (setIntegral_nonneg measurableSet_Ioo fun t ht ↦
      mul_nonneg (Real.rpow_nonneg ht.1.le _) ENNReal.toReal_nonneg)
  exact (ENNReal.ofReal_eq_ofReal_iff hnonneg_lhs hnonneg_rhs).mp heq

/-- Full-line variant of `integral_rpow_Ico_eq_integral_Ioo` when `ν` is supported on `[0, 1)`. -/
theorem integral_rpow_eq_integral_Ioo {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν_supp : ν (Set.Ico (0 : ℝ) 1)ᶜ = 0) {a : ℝ} (ha : 0 < a) :
    ∫ t, t ^ a ∂ν =
      a * ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (a - 1) * ν.real (Set.Ico t 1) := by
  have hres : ν.restrict (Set.Ico (0 : ℝ) 1) = ν :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hν_supp)
  rw [← integral_rpow_Ico_eq_integral_Ioo ha, hres]

end FubiniMoment

/-! ### 2. Elementary Gamma Bound and Carleson Moment Decay (`thm:uic-moment-decay`) -/

section MomentBounds

private lemma image_exp_neg_Ioi : (fun v : ℝ ↦ Real.exp (-v)) '' Set.Ioi 0 = Set.Ioo 0 1 := by
  ext t
  simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨Real.exp_pos (-v), Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hv)⟩
  · rintro ⟨ht0, ht1⟩
    exact ⟨-Real.log t, neg_pos.mpr (Real.log_neg ht0 ht1), by simp [Real.exp_log ht0]⟩

private lemma exp_neg_integrand_eq {a s v : ℝ} :
    |-Real.exp (-v)| * ((Real.exp (-v)) ^ (a - 1) * (1 - Real.exp (-v)) ^ s) =
      Real.exp (-(a * v)) * (1 - Real.exp (-v)) ^ s := by
  rw [abs_neg, abs_of_pos (Real.exp_pos _), ← mul_assoc]
  congr 1
  calc Real.exp (-v) * (Real.exp (-v)) ^ (a - 1)
    _ = (Real.exp (-v)) ^ (1 : ℝ) * (Real.exp (-v)) ^ (a - 1) := by rw [Real.rpow_one]
    _ = (Real.exp (-v)) ^ (1 + (a - 1)) := (Real.rpow_add (Real.exp_pos _) 1 (a - 1)).symm
    _ = (Real.exp (-v)) ^ a := by ring_nf
    _ = Real.exp (-(a * v)) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      ring_nf

private lemma exp_neg_integrand_le {a s v : ℝ} (hs : 0 ≤ s) (hv : 0 < v) :
    Real.exp (-(a * v)) * (1 - Real.exp (-v)) ^ s ≤ v ^ ((s + 1) - 1) * Real.exp (-(a * v)) := by
  have h1 : 0 ≤ 1 - Real.exp (-v) := by
    have : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv.le)
    linarith
  have h2 : 1 - Real.exp (-v) ≤ v := by
    linarith [Real.add_one_le_exp (-v)]
  have hpow : (1 - Real.exp (-v)) ^ s ≤ v ^ ((s + 1) - 1) := by
    simpa only [add_sub_cancel_right] using Real.rpow_le_rpow h1 h2 hs
  rw [mul_comm (v ^ ((s + 1) - 1))]
  exact mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le

/-- Integrability of `t ↦ t ^ (a - 1) * (1 - t) ^ s` on `(0, 1)` for `a > 0` and `s ≥ 0`. -/
theorem integrableOn_Ioo_rpow_mul_one_sub_rpow {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ s) (Set.Ioo 0 1) := by
  have hf_deriv : ∀ v ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun v : ℝ ↦ Real.exp (-v)) (-Real.exp (-v)) (Set.Ioi 0) v :=
    fun v _ ↦ by simpa using ((hasDerivAt_neg v).exp).hasDerivWithinAt
  have hf_inj : Set.InjOn (fun v : ℝ ↦ Real.exp (-v)) (Set.Ioi 0) :=
    fun _ _ _ _ h ↦ neg_inj.mp (Real.exp_injective h)
  rw [← image_exp_neg_Ioi, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    hf_deriv hf_inj]
  have hdom := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := s + 1) (by linarith) ha
  refine Integrable.mono' hdom (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
  simp only [smul_eq_mul, exp_neg_integrand_eq]
  have h1 : 0 ≤ 1 - Real.exp (-v) := by
    have : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv.le)
    linarith
  have hnn : 0 ≤ Real.exp (-(a * v)) * (1 - Real.exp (-v)) ^ s :=
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg h1 s)
  rw [Real.norm_of_nonneg hnn]
  exact exp_neg_integrand_le hs hv

/-- **Elementary Gamma bound**: for `a > 0` and `s ≥ 0`,
`∫ t in Set.Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ s ≤ Real.Gamma (s + 1) / a ^ (s + 1)`. -/
theorem integral_Ioo_rpow_mul_one_sub_rpow_le {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ s ≤ Real.Gamma (s + 1) / a ^ (s + 1) := by
  have hf_deriv : ∀ v ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun v : ℝ ↦ Real.exp (-v)) (-Real.exp (-v)) (Set.Ioi 0) v :=
    fun v _ ↦ by simpa using ((hasDerivAt_neg v).exp).hasDerivWithinAt
  have hf_inj : Set.InjOn (fun v : ℝ ↦ Real.exp (-v)) (Set.Ioi 0) :=
    fun _ _ _ _ h ↦ neg_inj.mp (Real.exp_injective h)
  rw [← image_exp_neg_Ioi, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    hf_deriv hf_inj]
  have hdom := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := s + 1) (by linarith) ha
  have hlhs_int : IntegrableOn
      (fun v : ℝ ↦ |-Real.exp (-v)| • ((Real.exp (-v)) ^ (a - 1) * (1 - Real.exp (-v)) ^ s))
      (Set.Ioi 0) := by
    refine Integrable.mono' hdom (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    simp only [smul_eq_mul, exp_neg_integrand_eq]
    have h1 : 0 ≤ 1 - Real.exp (-v) := by
      have : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv.le)
      linarith
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg h1 s))]
    exact exp_neg_integrand_le hs hv
  have hle : ∫ v in Set.Ioi (0 : ℝ),
        |-Real.exp (-v)| • ((Real.exp (-v)) ^ (a - 1) * (1 - Real.exp (-v)) ^ s) ≤
      ∫ v in Set.Ioi (0 : ℝ), v ^ ((s + 1) - 1) * Real.exp (-(a * v)) := by
    refine setIntegral_mono_on hlhs_int hdom measurableSet_Ioi fun v hv ↦ ?_
    simp only [smul_eq_mul, exp_neg_integrand_eq]
    exact exp_neg_integrand_le hs hv
  have hgam : ∫ v in Set.Ioi (0 : ℝ), v ^ ((s + 1) - 1) * Real.exp (-(a * v)) =
      Real.Gamma (s + 1) / a ^ (s + 1) := by
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) ha, one_div, Real.inv_rpow ha.le,
      inv_mul_eq_div]
  exact hle.trans_eq hgam

/-- **Carleson moment bound**: if `s > 0` and `IsUnitCarlesonWith s C ν`, then for every `z > 1`,
`∫ t in Set.Ico (0 : ℝ) 1, t ^ (z - 1) ∂ν` is at most
`(C : ℝ) * (2 ^ s * max 1 (Real.Gamma (s + 2))) * z ^ (-s)`. -/
theorem integral_rpow_sub_one_le_of_isUnitCarlesonWith {s : ℝ} {C : ℝ≥0} {ν : Measure ℝ}
    (hs : 0 < s) (hν : IsUnitCarlesonWith s C ν) {z : ℝ} (hz : 1 < z) :
    ∫ t in Set.Ico (0 : ℝ) 1, t ^ (z - 1) ∂ν ≤
      (C : ℝ) * (2 ^ s * max 1 (Real.Gamma (s + 2))) * z ^ (-s) := by
  have : IsFiniteMeasure ν := hν.isFiniteMeasure
  by_cases hz2 : z < 2
  · have h_int1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ico 0 1) ν :=
      integrableOn_const (hs := measure_ne_top ν _)
    have hle_const : ∫ t in Set.Ico (0 : ℝ) 1, t ^ (z - 1) ∂ν ≤
        ∫ _ in Set.Ico (0 : ℝ) 1, (1 : ℝ) ∂ν := by
      refine setIntegral_mono_on (integrableOn_rpow_Ico (sub_pos.mpr hz)) h_int1
        measurableSet_Ico fun t ht ↦ Real.rpow_le_one ht.1 ht.2.le (sub_nonneg.mpr hz.le)
    have h1 : ∫ _ in Set.Ico (0 : ℝ) 1, (1 : ℝ) ∂ν ≤ (C : ℝ) := by
      simpa [setIntegral_const] using hν.measureReal_Ico_le ⟨le_rfl, zero_lt_one⟩
    have hz_s : 1 ≤ 2 ^ s * z ^ (-s) := by
      have hzs_le : z ^ s ≤ 2 ^ s := Real.rpow_le_rpow (by linarith) hz2.le hs.le
      have hzs_pos : 0 < z ^ s := Real.rpow_pos_of_pos (by linarith) s
      calc (1 : ℝ) = z ^ s * z ^ (-s) := by
            rw [← Real.rpow_add (by linarith), add_neg_cancel, Real.rpow_zero]
        _ ≤ 2 ^ s * z ^ (-s) :=
          mul_le_mul_of_nonneg_right hzs_le (Real.rpow_nonneg (by linarith) (-s))
    have hgam_ge : 1 ≤ 2 ^ s * max 1 (Real.Gamma (s + 2)) * z ^ (-s) := by
      have hmax : 1 ≤ max 1 (Real.Gamma (s + 2)) := le_max_left _ _
      have hpos_prod : 0 ≤ 2 ^ s * z ^ (-s) :=
        mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) (-s))
      calc (1 : ℝ) ≤ 2 ^ s * z ^ (-s) := hz_s
        _ ≤ (2 ^ s * z ^ (-s)) * max 1 (Real.Gamma (s + 2)) :=
          le_mul_of_one_le_right hpos_prod hmax
        _ = 2 ^ s * max 1 (Real.Gamma (s + 2)) * z ^ (-s) := by ring
    calc ∫ t in Set.Ico (0 : ℝ) 1, t ^ (z - 1) ∂ν
      _ ≤ (C : ℝ) := hle_const.trans h1
      _ ≤ (C : ℝ) * (2 ^ s * max 1 (Real.Gamma (s + 2))) * z ^ (-s) := by
        rw [mul_assoc]
        exact le_mul_of_one_le_right C.coe_nonneg (by simpa [mul_assoc] using hgam_ge)
  · have hz_ge2 : 2 ≤ z := not_lt.mp hz2
    have ha : 0 < z - 1 := sub_pos.mpr hz
    rw [integral_rpow_Ico_eq_integral_Ioo ha]
    have hpt : ∫ t in Set.Ioo (0 : ℝ) 1, t ^ ((z - 1) - 1) * ν.real (Set.Ico t 1) ≤
        ∫ t in Set.Ioo (0 : ℝ) 1, t ^ ((z - 1) - 1) * ((C : ℝ) * (1 - t) ^ s) := by
      have hint_rhs : IntegrableOn
          (fun t : ℝ ↦ t ^ ((z - 1) - 1) * ((C : ℝ) * (1 - t) ^ s)) (Set.Ioo 0 1) :=
        ((integrableOn_Ioo_rpow_mul_one_sub_rpow ha hs.le).const_mul (C : ℝ)).congr
          (ae_of_all _ fun t ↦ by ring)
      refine setIntegral_mono_on (integrableOn_rpow_mul_measureReal_Ico ha) hint_rhs
        measurableSet_Ioo fun t ht ↦ ?_
      refine mul_le_mul_of_nonneg_left (hν.measureReal_Ico_le ⟨ht.1.le, ht.2⟩)
        (Real.rpow_nonneg ht.1.le _)
    have hmul_c : ∫ t in Set.Ioo (0 : ℝ) 1, t ^ ((z - 1) - 1) * ((C : ℝ) * (1 - t) ^ s) =
        (C : ℝ) * ∫ t in Set.Ioo (0 : ℝ) 1, t ^ ((z - 1) - 1) * (1 - t) ^ s := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by ring
    have hgam := integral_Ioo_rpow_mul_one_sub_rpow_le ha hs.le
    have hpow_le : (z - 1) * (Real.Gamma (s + 1) / (z - 1) ^ (s + 1)) =
        Real.Gamma (s + 1) * (z - 1) ^ (-s) := by
      have hne : (z - 1) ^ (s + 1) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
      rw [Real.rpow_add_one ha.ne', Real.rpow_neg ha.le]
      field_simp [ha.ne']
    have hz_half : (z - 1) ^ (-s) ≤ 2 ^ s * z ^ (-s) := by
      have hdiv : z / 2 ≤ z - 1 := by linarith
      have hpow1 : (z - 1) ^ (-s) ≤ (z / 2) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hdiv (by linarith)
      have hpow2 : (z / 2) ^ (-s) = 2 ^ s * z ^ (-s) := by
        rw [Real.div_rpow (by linarith) (by norm_num), Real.rpow_neg (by linarith),
          Real.rpow_neg (by norm_num), div_inv_eq_mul, mul_comm, ← Real.rpow_neg (by linarith)]
      exact hpow1.trans_eq hpow2
    have hgam_le : Real.Gamma (s + 1) ≤ max 1 (Real.Gamma (s + 2)) := by
      have hrec : Real.Gamma (s + 2) = (s + 1) * Real.Gamma (s + 1) := by
        rw [show s + 2 = (s + 1) + 1 by ring]
        exact Real.Gamma_add_one (by linarith)
      have hpos : 0 < Real.Gamma (s + 1) := Real.Gamma_pos_of_pos (by linarith)
      have h1 : Real.Gamma (s + 1) ≤ Real.Gamma (s + 2) := by nlinarith
      exact h1.trans (le_max_right _ _)
    calc (z - 1) * ∫ t in Set.Ioo (0 : ℝ) 1, t ^ ((z - 1) - 1) * ν.real (Set.Ico t 1)
      _ ≤ (z - 1) * ((C : ℝ) * ∫ t in Set.Ioo (0 : ℝ) 1, t ^ ((z - 1) - 1) * (1 - t) ^ s) := by
        exact mul_le_mul_of_nonneg_left (hpt.trans_eq hmul_c) ha.le
      _ ≤ (z - 1) * ((C : ℝ) * (Real.Gamma (s + 1) / (z - 1) ^ (s + 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgam C.coe_nonneg) ha.le
      _ = (C : ℝ) * (Real.Gamma (s + 1) * (z - 1) ^ (-s)) := by
        rw [← mul_assoc, mul_comm (z - 1) (C : ℝ), mul_assoc, hpow_le]
      _ ≤ (C : ℝ) * (max 1 (Real.Gamma (s + 2)) * (2 ^ s * z ^ (-s))) := by
        refine mul_le_mul_of_nonneg_left ?_ C.coe_nonneg
        exact mul_le_mul hgam_le hz_half (Real.rpow_nonneg ha.le (-s))
          (le_trans zero_le_one (le_max_left _ _))
      _ = (C : ℝ) * (2 ^ s * max 1 (Real.Gamma (s + 2))) * z ^ (-s) := by ring

/-- **Vanishing Carleson uniform little-o bound**: if `s > 0` and `IsVanishingUnitCarleson s ν`,
then `∫ t in Set.Ico (0 : ℝ) 1, t ^ (z - 1) ∂ν = o(z ^ (-s))` as `z → +∞`. -/
theorem exists_forall_ge_integral_rpow_sub_one_le {s : ℝ} {ν : Measure ℝ}
    (hs : 0 < s) (hν : IsVanishingUnitCarleson s ν) :
    ∀ ε : ℝ, 0 < ε → ∃ Z₀ : ℝ, 1 < Z₀ ∧
      ∀ z : ℝ, Z₀ ≤ z → ∫ t in Set.Ico (0 : ℝ) 1, t ^ (z - 1) ∂ν ≤ ε * z ^ (-s) := by
  intro ε hε
  have : IsFiniteMeasure ν := hν.isFiniteMeasure
  set M : ℝ := 2 ^ s * max 1 (Real.Gamma (s + 2))
  have hM_pos : 0 < M := mul_pos (by positivity) (lt_of_lt_of_le one_pos (le_max_left _ _))
  set δ : ℝ := ε / (2 * M)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨t₀, ht₀, htail⟩ := hν.2 δ hδ_pos
  have hres_car : IsUnitCarlesonWith s (Real.toNNReal δ) (ν.restrict (Set.Ico t₀ 1)) := by
    refine ⟨?_, fun t ht ↦ ?_⟩
    · rw [Measure.restrict_apply measurableSet_Ico.compl]
      have hemp : (Set.Ico (0 : ℝ) 1)ᶜ ∩ Set.Ico t₀ 1 = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx ↦ hx.1 ⟨ht₀.1.trans hx.2.1, hx.2.2⟩
      rw [hemp, measure_empty]
    · rw [Measure.restrict_apply measurableSet_Ico, Set.Ico_inter_Ico, min_self,
        Real.coe_toNNReal δ hδ_pos.le]
      have hmax_mem : max t t₀ ∈ Set.Ico t₀ 1 := ⟨le_max_right _ _, max_lt ht.2 ht₀.2⟩
      have h1_le : 1 - max t t₀ ≤ 1 - t := by linarith [le_max_left t t₀]
      have h1_pos : 0 ≤ 1 - max t t₀ := sub_nonneg.mpr hmax_mem.2.le
      refine (htail (max t t₀) hmax_mem).trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h1_pos h1_le hs.le) hδ_pos.le
  have htail_piece : ∀ {z : ℝ}, 1 < z →
      ∫ t in Set.Ico t₀ 1, t ^ (z - 1) ∂ν ≤ (ε / 2) * z ^ (-s) := by
    intro z hz
    have hsub := integral_rpow_sub_one_le_of_isUnitCarlesonWith hs hres_car hz
    have hres_eq : (ν.restrict (Set.Ico t₀ 1)).restrict (Set.Ico (0 : ℝ) 1) =
        ν.restrict (Set.Ico t₀ 1) := by
      rw [Measure.restrict_restrict measurableSet_Ico,
        Set.inter_eq_right.mpr (Set.Ico_subset_Ico_left ht₀.1)]
    rw [hres_eq, Real.coe_toNNReal δ hδ_pos.le] at hsub
    have hδM : δ * M = ε / 2 := by dsimp [δ]; field_simp [hM_pos.ne']
    simpa [M, hδM] using hsub
  have hex_head : ∃ Z₀ : ℝ, 1 < Z₀ ∧
      ∀ z : ℝ, Z₀ ≤ z → ∫ t in Set.Ico 0 t₀, t ^ (z - 1) ∂ν ≤ (ε / 2) * z ^ (-s) := by
    rcases eq_or_lt_of_le ht₀.1 with rfl | ht₀_pos
    · refine ⟨2, by norm_num, fun z _ ↦ ?_⟩
      simp only [Set.Ico_self, Measure.restrict_empty, integral_zero_measure]
      positivity
    · set c : ℝ := -Real.log t₀
      have hc_pos : 0 < c := neg_pos.mpr (Real.log_neg ht₀_pos ht₀.2)
      set A : ℝ := ν.real (Set.Ico 0 t₀) * t₀⁻¹
      have hA_nonneg : 0 ≤ A := by positivity
      have ho := (isLittleO_exp_neg_mul_rpow_atTop hc_pos (-s)).const_mul_left A
      have hbound := ho.bound (by positivity : 0 < ε / 2)
      rw [Filter.eventually_atTop] at hbound
      obtain ⟨Z₁, hZ₁⟩ := hbound
      refine ⟨max 2 Z₁, lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun z hz ↦ ?_⟩
      have hz_ge2 : 2 ≤ z := (le_max_left 2 Z₁).trans hz
      have hz_geZ₁ : Z₁ ≤ z := (le_max_right 2 Z₁).trans hz
      have h_int_const : IntegrableOn (fun _ : ℝ ↦ t₀ ^ (z - 1)) (Set.Ico 0 t₀) ν :=
        integrableOn_const (hs := measure_ne_top ν _)
      have h_int_pow : IntegrableOn (fun t : ℝ ↦ t ^ (z - 1)) (Set.Ico 0 t₀) ν :=
        (integrableOn_rpow_Ico (by linarith)).mono_set (Set.Ico_subset_Ico_right ht₀.2.le)
      have hle1 : ∫ t in Set.Ico 0 t₀, t ^ (z - 1) ∂ν ≤
          ∫ _ in Set.Ico 0 t₀, t₀ ^ (z - 1) ∂ν :=
        setIntegral_mono_on h_int_pow h_int_const measurableSet_Ico fun t ht ↦
          Real.rpow_le_rpow ht.1 ht.2.le (by linarith)
      have hle2 : ∫ _ in Set.Ico 0 t₀, t₀ ^ (z - 1) ∂ν = A * Real.exp (-c * z) := by
        have hpow : t₀ ^ (z - 1) = t₀⁻¹ * Real.exp (-c * z) := by
          rw [Real.rpow_sub ht₀_pos, Real.rpow_one, Real.rpow_def_of_pos ht₀_pos,
            div_eq_mul_inv, mul_comm _ t₀⁻¹]
          congr 2
          dsimp [c]
          ring
        simp only [setIntegral_const, smul_eq_mul, hpow, A]
        ring
      have hle3 : A * Real.exp (-c * z) ≤ (ε / 2) * z ^ (-s) := by
        have hb := hZ₁ z hz_geZ₁
        have hpos_lhs : 0 ≤ A * Real.exp (-c * z) := mul_nonneg hA_nonneg (Real.exp_pos _).le
        have hpos_rhs : 0 ≤ z ^ (-s) := Real.rpow_nonneg (by linarith) (-s)
        simpa [Real.norm_of_nonneg hpos_lhs, Real.norm_of_nonneg hpos_rhs,
          abs_of_nonneg hA_nonneg] using hb
      exact (hle1.trans_eq hle2).trans hle3
  obtain ⟨Z₀, hZ₀_gt1, hZ₀⟩ := hex_head
  refine ⟨Z₀, hZ₀_gt1, fun z hz ↦ ?_⟩
  have hz1 : 1 < z := hZ₀_gt1.trans_le hz
  have hunion : Set.Ico (0 : ℝ) 1 = Set.Ico 0 t₀ ∪ Set.Ico t₀ 1 :=
    (Set.Ico_union_Ico_eq_Ico ht₀.1 ht₀.2.le).symm
  have hsplit : ∫ t in Set.Ico (0 : ℝ) 1, t ^ (z - 1) ∂ν =
      (∫ t in Set.Ico 0 t₀, t ^ (z - 1) ∂ν) + (∫ t in Set.Ico t₀ 1, t ^ (z - 1) ∂ν) := by
    rw [hunion]
    exact setIntegral_union Set.Ico_disjoint_Ico_same measurableSet_Ico
      ((integrableOn_rpow_Ico (sub_pos.mpr hz1)).mono_set (Set.Ico_subset_Ico_right ht₀.2.le))
      ((integrableOn_rpow_Ico (sub_pos.mpr hz1)).mono_set (Set.Ico_subset_Ico_left ht₀.1))
  rw [hsplit]
  linarith [hZ₀ z hz, htail_piece hz1]

/-- Asymptotic limit form of `exists_forall_ge_integral_rpow_sub_one_le`: for `s > 0` and
`IsVanishingUnitCarleson s ν`, `z ^ s * ∫ t in Set.Ico (0 : ℝ) 1, t ^ (z - 1) ∂ν → 0` as
`z → +∞`. -/
theorem tendsto_rpow_mul_integral_rpow_sub_one_zero {s : ℝ} {ν : Measure ℝ}
    (hs : 0 < s) (hν : IsVanishingUnitCarleson s ν) :
    Tendsto (fun z : ℝ ↦ z ^ s * ∫ t in Set.Ico (0 : ℝ) 1, t ^ (z - 1) ∂ν) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Z₀, hZ₀, hbound⟩ := exists_forall_ge_integral_rpow_sub_one_le hs hν (ε / 2) (half_pos hε)
  refine ⟨Z₀, fun z hz ↦ ?_⟩
  have hz_pos : 0 < z := lt_trans zero_lt_one (hZ₀.trans_le hz)
  have hnonneg : 0 ≤ ∫ t in Set.Ico (0 : ℝ) 1, t ^ (z - 1) ∂ν :=
    setIntegral_nonneg measurableSet_Ico fun t ht ↦ Real.rpow_nonneg ht.1 _
  have hmul : z ^ s * ∫ t in Set.Ico (0 : ℝ) 1, t ^ (z - 1) ∂ν ≤ ε / 2 := by
    calc z ^ s * ∫ t in Set.Ico (0 : ℝ) 1, t ^ (z - 1) ∂ν
      _ ≤ z ^ s * ((ε / 2) * z ^ (-s)) :=
        mul_le_mul_of_nonneg_left (hbound z hz) (Real.rpow_nonneg hz_pos.le s)
      _ = ε / 2 := by
        rw [mul_comm (ε / 2), ← mul_assoc, ← Real.rpow_add hz_pos, add_neg_cancel, Real.rpow_zero,
          one_mul]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hz_pos.le s) hnonneg)]
  linarith

end MomentBounds

/-! ### 3. Concrete Moment Witness Evaluations (`prop:uic-witnesses`) -/

section Witnesses

/-- Exact moment evaluation for restricted Lebesgue measure on `[0, 1)`: for `z > 0`,
`∫ t in Set.Ico (0 : ℝ) 1, t ^ (z - 1) ∂(volume.restrict (Set.Ico (0 : ℝ) 1)) = z⁻¹`. -/
theorem integral_rpow_sub_one_volume_Ico {z : ℝ} (hz : 0 < z) :
    ∫ t in Set.Ico (0 : ℝ) 1, t ^ (z - 1) ∂(volume.restrict (Set.Ico (0 : ℝ) 1)) = z⁻¹ := by
  rw [Measure.restrict_restrict measurableSet_Ico, Set.inter_self,
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by linarith : -1 < z - 1)), Real.one_rpow,
    show (z - 1) + 1 = z by ring, Real.zero_rpow hz.ne', sub_zero, one_div]

/-- Sharpness witness for `exists_forall_ge_integral_rpow_sub_one_le`:
`volume.restrict (Set.Ico 0 1)` is `1`-Carleson (not vanishing `1`-Carleson) and fails the
`o(z⁻¹)` bound for `ε = 1 / 2`. -/
theorem not_exists_forall_ge_integral_rpow_sub_one_le_volume_Ico :
    ¬ (∃ Z₀ : ℝ, 1 < Z₀ ∧ ∀ z : ℝ, Z₀ ≤ z →
        ∫ t in Set.Ico (0 : ℝ) 1, t ^ (z - 1) ∂(volume.restrict (Set.Ico (0 : ℝ) 1)) ≤
          (1 / 2 : ℝ) * z ^ (-1 : ℝ)) := by
  rintro ⟨Z₀, hZ₀, hle⟩
  have h := hle Z₀ le_rfl
  rw [integral_rpow_sub_one_volume_Ico (lt_trans zero_lt_one hZ₀), Real.rpow_neg_one] at h
  have hpos : 0 < Z₀⁻¹ := inv_pos.mpr (lt_trans zero_lt_one hZ₀)
  linarith

/-- Moment check on `Measure.dirac 0`: vanishes identically for all `z > 1`. -/
theorem integral_rpow_sub_one_dirac_zero {z : ℝ} (hz : 1 < z) :
    ∫ t in Set.Ico (0 : ℝ) 1, t ^ (z - 1) ∂(Measure.dirac (0 : ℝ)) = 0 := by
  have hres : (Measure.dirac (0 : ℝ)).restrict (Set.Ico (0 : ℝ) 1) = Measure.dirac (0 : ℝ) :=
    Measure.restrict_eq_self_of_ae_mem
      ((ae_dirac_iff measurableSet_Ico).mpr ⟨le_rfl, zero_lt_one⟩)
  rw [hres, integral_dirac, Real.zero_rpow (sub_pos.mpr hz).ne']

/-- Moment check on `Measure.dirac (1 / 2)`: equals `(1 / 2) ^ (z - 1)` for every `z : ℝ`,
matching the rapid decay guaranteed by `exists_forall_ge_integral_rpow_sub_one_le`. -/
theorem integral_rpow_sub_one_dirac_half (z : ℝ) :
    ∫ t in Set.Ico (0 : ℝ) 1, t ^ (z - 1) ∂(Measure.dirac (1 / 2 : ℝ)) =
      (1 / 2 : ℝ) ^ (z - 1) := by
  have hmem : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by constructor <;> norm_num
  have hres : (Measure.dirac (1 / 2 : ℝ)).restrict (Set.Ico (0 : ℝ) 1) =
      Measure.dirac (1 / 2 : ℝ) :=
    Measure.restrict_eq_self_of_ae_mem ((ae_dirac_iff measurableSet_Ico).mpr hmem)
  rw [hres, integral_dirac]

/-- Direct instantiation of `integral_rpow_sub_one_le_of_isUnitCarlesonWith` on restricted
Lebesgue measure `volume.restrict (Set.Ico 0 1)` at `s = 1`, `C = 1`. -/
theorem integral_rpow_sub_one_volume_Ico_le {z : ℝ} (hz : 1 < z) :
    ∫ t in Set.Ico (0 : ℝ) 1, t ^ (z - 1) ∂(volume.restrict (Set.Ico (0 : ℝ) 1)) ≤
      (2 * max 1 (Real.Gamma 3)) * z ^ (-1 : ℝ) := by
  have h := integral_rpow_sub_one_le_of_isUnitCarlesonWith zero_lt_one
    isUnitCarlesonWith_volume_Ico hz
  simpa [show (1 + 2 : ℝ) = 3 by norm_num] using h

/-- Direct instantiation of `exists_forall_ge_integral_rpow_sub_one_le` on `Measure.dirac (1 / 2)`
for any `s > 0`. -/
theorem exists_forall_ge_integral_rpow_sub_one_dirac_half {s : ℝ} (hs : 0 < s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Z₀ : ℝ, 1 < Z₀ ∧ ∀ z : ℝ, Z₀ ≤ z →
      ∫ t in Set.Ico (0 : ℝ) 1, t ^ (z - 1) ∂(Measure.dirac (1 / 2 : ℝ)) ≤ ε * z ^ (-s) :=
  exists_forall_ge_integral_rpow_sub_one_le hs
    (isVanishingUnitCarleson_dirac s ⟨by norm_num, by norm_num⟩) ε hε

end Witnesses

end MeasureTheory
