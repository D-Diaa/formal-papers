module

public import PaperLib.Probability.CentralLimitTheorem.FejerEsseen.Kernel
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.CDF

import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Parseval–Fubini Fourier Representation of Smoothed Distribution Differences

This module establishes the moment-free Parseval–Fubini identity expressing the convolution of a
cumulative distribution difference `cdf μ - cdf ν` with the real-line Fejér–sinc kernel
`fejerSincKernel T` as a band-limited Fourier integral over `[-T, T]`, together with the resulting
frequency-cutoff bound.

## Main declarations

* `ProbabilityTheory.integrable_cdf_sub_mul_fejerSincKernel` and
  `ProbabilityTheory.integral_cdf_sub_mul_fejerSincKernel`: integrability and primitive-integral
  identity `∫ y, cdf ρ (x - y) * fejerSincKernel T y = 1 / 2 + ∫ z, fejerSincPrim T (x - z) ∂ρ`.
* `ProbabilityTheory.integrableOn_Icc_cexp_mul_charFun_sub_div`,
  `ProbabilityTheory.ofReal_integral_cdf_sub_cdf_mul_fejerSincKernel`, and
  `ProbabilityTheory.abs_integral_cdf_sub_cdf_mul_fejerSincKernel_le`: Parseval–Fubini Fourier
  representation and frequency-cutoff bound on `[-T, T]`.
-/

public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace ProbabilityTheory

/-! ### Parseval–Fubini Fourier Representation of Smoothed Distribution Differences -/

/-- For every real measure `ρ` and `T, x : ℝ`, `y ↦ cdf ρ (x - y) * fejerSincKernel T y` is
Lebesgue integrable on `ℝ`. -/
theorem integrable_cdf_sub_mul_fejerSincKernel (ρ : Measure ℝ) (T x : ℝ) :
    Integrable (fun y : ℝ ↦ cdf ρ (x - y) * fejerSincKernel T y) := by
  refine (integrable_fejerSincKernel T).norm.mono'
    (((monotone_cdf ρ).measurable.comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
      (continuous_fejerSincKernel T).aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cdf_nonneg ρ (x - y)), Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (cdf_le_one ρ (x - y))

/-- Parseval–Fubini primitive identity: for any probability measure `ρ` on `ℝ` and `0 < T`,
`∫ y, cdf ρ (x - y) * fejerSincKernel T y = 1 / 2 + ∫ z, fejerSincPrim T (x - z) ∂ρ`. -/
theorem integral_cdf_sub_mul_fejerSincKernel (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {T : ℝ}
    (hT : 0 < T) (x : ℝ) :
    ∫ y : ℝ, cdf ρ (x - y) * fejerSincKernel T y =
      1 / 2 + ∫ z : ℝ, fejerSincPrim T (x - z) ∂ρ := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ x - p.1}
  let F : ℝ → ℝ → ℝ := fun y z ↦ S.indicator (fun p : ℝ × ℝ ↦ fejerSincKernel T p.1) (y, z)
  have hF_int : Integrable (Function.uncurry F) (volume.prod ρ) :=
    ((integrable_fejerSincKernel T).comp_fst ρ).indicator
      (measurableSet_le measurable_snd (measurable_const.sub measurable_fst))
  have hswap := MeasureTheory.integral_integral_swap hF_int
  have hleft : ∀ y : ℝ, ∫ z : ℝ, F y z ∂ρ = cdf ρ (x - y) * fejerSincKernel T y := fun y ↦ by
    rw [show (fun z : ℝ ↦ F y z) = (Set.Iic (x - y)).indicator (fun _ ↦ fejerSincKernel T y) by
      ext z; simp [F, S, Set.indicator],
      integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, cdf_eq_real]
  have hright : ∀ z : ℝ, ∫ y : ℝ, F y z = 1 / 2 + fejerSincPrim T (x - z) := fun z ↦ by
    rw [show (fun y : ℝ ↦ F y z) = (Set.Iic (x - z)).indicator (fejerSincKernel T) by
      ext y; simp only [F, S, Set.indicator, Set.mem_ofPred_eq, Set.mem_Iic, le_sub_comm],
      integral_indicator measurableSet_Iic, setIntegral_Iic_fejerSincKernel hT (x - z)]
  simp_rw [hleft, hright] at hswap
  rw [hswap, integral_add (integrable_const (1 / 2)) (Integrable.of_bound (by fun_prop) (1 / 2)
    (ae_of_all _ fun z ↦ by simpa using abs_fejerSincPrim_le_half T (x - z))),
    integral_const, probReal_univ, one_smul]

private lemma norm_cexp_mul_div_mul_tent_le {T t w : ℝ} (hT : 0 < T) (ht : |t| ≤ T) (z : ℂ) :
    ‖Complex.exp (-Complex.I * t * w) * (z / (-Complex.I * t)) * (1 - (|t| / T : ℝ))‖ ≤
      ‖z‖ / |t| := by
  have hexp : ‖Complex.exp (-Complex.I * t * w)‖ = 1 := by
    rw [show -Complex.I * (t : ℂ) * (w : ℂ) = ((-t * w : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have htent : ‖(1 : ℂ) - ((|t| / T : ℝ) : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ((div_le_one hT).mpr ht))]
    exact sub_le_self 1 (div_nonneg (abs_nonneg t) hT.le)
  rw [norm_mul, norm_mul, hexp, one_mul, norm_div, neg_mul, norm_neg, norm_mul, Complex.norm_I,
    one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (div_nonneg (norm_nonneg z) (abs_nonneg t)) htent

private noncomputable def excisedFejerSincPrim (T ε w : ℝ) : ℝ :=
  Real.pi⁻¹ * ∫ t in ε..T, w * Real.sinc (t * w) * (1 - t / T)

private lemma abs_intervalIntegral_sinc_le_three {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    |∫ u in a..b, Real.sinc u| ≤ 3 := by
  have hle1 : ∀ {c d : ℝ}, 0 ≤ c → c ≤ d → d ≤ 1 → |∫ u in c..d, Real.sinc u| ≤ 1 := by
    intro c d _ hcd hd
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := Real.sinc) (a := c) (b := d)
      (C := 1) fun u _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_sinc_le_one u
    rw [Real.norm_eq_abs, one_mul, abs_of_nonneg (sub_nonneg.mpr hcd)] at h
    exact h.trans (by linarith)
  have hge1 : ∀ {c d : ℝ}, 1 ≤ c → c ≤ d → |∫ u in c..d, Real.sinc u| ≤ 2 := by
    intro c d hc hcd
    have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc
    have hd_pos : 0 < d := lt_of_lt_of_le hc_pos hcd
    let g : ℝ → ℝ := fun u ↦ -u⁻¹ * Real.cos u
    let g' : ℝ → ℝ := fun u ↦ u⁻¹ ^ 2 * Real.cos u + u⁻¹ * Real.sin u
    have hu_pos : ∀ u ∈ Set.uIcc c d, 0 < u := fun u hu ↦
      lt_of_lt_of_le hc_pos ((Set.uIcc_of_le hcd ▸ hu).1)
    have hderiv_inv : ∀ u ∈ Set.uIcc c d, HasDerivAt (fun s : ℝ ↦ -s⁻¹) (u⁻¹ ^ 2) u :=
      fun u hu ↦ by
        convert (hasDerivAt_inv (hu_pos u hu).ne').neg using 1
        rw [neg_neg, inv_pow]
    have hderiv_g : ∀ u ∈ Set.uIcc c d, HasDerivAt g (g' u) u := fun u hu ↦ by
      convert (hderiv_inv u hu).mul (Real.hasDerivAt_cos u) using 1; simp only [g']; ring
    have hinv_cont : ContinuousOn (fun u : ℝ ↦ u⁻¹ ^ 2) (Set.uIcc c d) :=
      (ContinuousOn.inv₀ continuousOn_id fun u hu ↦ (hu_pos u hu).ne').pow 2
    have hcos_cont : ContinuousOn (fun u : ℝ ↦ u⁻¹ ^ 2 * Real.cos u) (Set.uIcc c d) :=
      hinv_cont.mul Real.continuous_cos.continuousOn
    have hg'_cont : ContinuousOn g' (Set.uIcc c d) :=
      hcos_cont.add ((ContinuousOn.inv₀ continuousOn_id
        fun u hu ↦ (hu_pos u hu).ne').mul Real.continuous_sin.continuousOn)
    have hcongr : Set.EqOn Real.sinc (fun u ↦ g' u - u⁻¹ ^ 2 * Real.cos u) (Set.uIcc c d) :=
      fun u hu ↦ by
        dsimp only [g']
        rw [Real.sinc_of_ne_zero (hu_pos u hu).ne', add_sub_cancel_left, div_eq_inv_mul]
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_sub hg'_cont.intervalIntegrable hcos_cont.intervalIntegrable,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_g hg'_cont.intervalIntegrable]
    have hbd1 : |g d - g c| ≤ d⁻¹ + c⁻¹ := (abs_sub _ _).trans <| by
      simp only [g, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hd_pos),
        abs_of_pos (inv_pos.mpr hc_pos)]
      exact add_le_add (mul_le_of_le_one_right (inv_nonneg.mpr hd_pos.le) (Real.abs_cos_le_one d))
        (mul_le_of_le_one_right (inv_nonneg.mpr hc_pos.le) (Real.abs_cos_le_one c))
    have hbd2 : |∫ u in c..d, u⁻¹ ^ 2 * Real.cos u| ≤ c⁻¹ - d⁻¹ := by
      have hmono := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
        (f := fun u : ℝ ↦ u⁻¹ ^ 2 * Real.cos u) (g := fun u : ℝ ↦ u⁻¹ ^ 2) hcd
        (ae_of_all _ fun u _ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg u⁻¹)]
          exact mul_le_of_le_one_right (sq_nonneg u⁻¹) (Real.abs_cos_le_one u))
        hinv_cont.intervalIntegrable
      rw [Real.norm_eq_abs,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_inv hinv_cont.intervalIntegrable]
        at hmono
      exact hmono.trans_eq (by ring)
    linarith [abs_sub (g d - g c) (∫ u in c..d, u⁻¹ ^ 2 * Real.cos u), inv_le_one_of_one_le₀ hc]
  rcases le_or_gt b 1 with hb | hb
  · exact (hle1 ha.le hab hb).trans (by norm_num)
  · rcases le_or_gt 1 a with ha1 | ha1
    · exact (hge1 ha1 hab).trans (by norm_num)
    · rw [← intervalIntegral.integral_add_adjacent_intervals
        (Real.continuous_sinc.intervalIntegrable a 1) (Real.continuous_sinc.intervalIntegrable 1 b)]
      exact ((abs_add_le _ _).trans
        (add_le_add (hle1 ha.le ha1.le le_rfl) (hge1 le_rfl hb.le))).trans (by norm_num)

private lemma abs_excisedFejerSincPrim_le {T ε w : ℝ} (hε : 0 < ε) (hεT : ε ≤ T) :
    |excisedFejerSincPrim T ε w| ≤ 4 / Real.pi := by
  have hT : 0 < T := lt_of_lt_of_le hε hεT
  have hpos : ∀ {u : ℝ}, 0 < u → |excisedFejerSincPrim T ε u| ≤ 4 / Real.pi := fun {u} hu ↦ by
    rw [excisedFejerSincPrim, show (fun t : ℝ ↦ u * Real.sinc (t * u) * (1 - t / T)) =
        fun t : ℝ ↦ u * Real.sinc (u * t) - Real.sin (u * t) / T by
      ext t; rw [mul_comm t u, mul_sub, mul_one, ← Real.mul_sinc (u * t)]; ring,
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun t : ℝ ↦ u * Real.sinc (u * t)).intervalIntegrable ε T)
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.sin (u * t) / T).intervalIntegrable ε T)]
    have hb1 : |∫ t in ε..T, u * Real.sinc (u * t)| ≤ 3 := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left Real.sinc hu.ne', smul_eq_mul,
        mul_inv_cancel_left₀ hu.ne']
      exact abs_intervalIntegral_sinc_le_three (mul_pos hu hε) (mul_le_mul_of_nonneg_left hεT hu.le)
    have hb2 : |∫ t in ε..T, Real.sin (u * t) / T| ≤ 1 := by
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun t : ℝ ↦ Real.sin (u * t) / T) (a := ε) (b := T) (C := T⁻¹) fun t _ ↦ by
          rw [Real.norm_eq_abs, abs_div, abs_of_pos hT, div_eq_mul_inv]
          exact mul_le_of_le_one_left (inv_nonneg.mpr hT.le) (Real.abs_sin_le_one (u * t))
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hεT)] at hnorm
      exact hnorm.trans ((inv_mul_le_iff₀ hT).mpr (by linarith))
    rw [abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith))
      (inv_nonneg.mpr Real.pi_pos.le)
  rcases lt_trichotomy w 0 with hw | rfl | hw
  · have hodd : excisedFejerSincPrim T ε (-w) = -excisedFejerSincPrim T ε w := by
      simp only [excisedFejerSincPrim]
      rw [show (fun t : ℝ ↦ -w * Real.sinc (t * -w) * (1 - t / T)) =
          fun t : ℝ ↦ -(w * Real.sinc (t * w) * (1 - t / T)) by
        ext t; rw [mul_neg, Real.sinc_neg]; ring, intervalIntegral.integral_neg, mul_neg]
    rw [← abs_neg, ← hodd]
    exact hpos (neg_pos.mpr hw)
  · simp only [excisedFejerSincPrim, zero_mul, Real.sinc_zero, mul_zero,
      intervalIntegral.integral_zero, abs_zero]
    positivity
  · exact hpos hw

private lemma ofReal_excisedFejerSincPrim_eq {T ε : ℝ} (hε : 0 < ε) (hεT : ε ≤ T) (w : ℝ) :
    (excisedFejerSincPrim T ε w : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ t in Set.Icc (-T) (-ε) ∪ Set.Icc ε T,
          Complex.exp (-Complex.I * t * w) / (-Complex.I * t) * (1 - (|t| / T : ℝ)) := by
  let g : ℝ → ℂ :=
    fun t ↦ Complex.exp (-Complex.I * t * w) / (-Complex.I * t) * (1 - (|t| / T : ℝ))
  have hg_neg : ContinuousOn g (Set.Icc (-T) (-ε)) :=
    (((Complex.continuous_exp.comp (by fun_prop)).continuousOn.div (by fun_prop) fun _ ht ↦
      mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr (by linarith [ht.2]))).mul (by fun_prop))
  have hg_pos : ContinuousOn g (Set.Icc ε T) :=
    (((Complex.continuous_exp.comp (by fun_prop)).continuousOn.div (by fun_prop) fun _ ht ↦
      mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr (by linarith [ht.1]))).mul (by fun_prop))
  rw [setIntegral_union (Set.disjoint_left.mpr fun _ ht1 ht2 ↦ by linarith [ht1.2, ht2.1])
      measurableSet_Icc hg_neg.integrableOn_Icc hg_pos.integrableOn_Icc,
    integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_neg hεT), ← intervalIntegral.integral_of_le hεT,
    ← intervalIntegral.integral_comp_neg g (a := ε) (b := T)]
  have hg_neg_int : IntervalIntegrable (fun t ↦ g (-t)) volume ε T :=
    (hg_neg.comp continuousOn_neg fun _ (ht : _ ∈ Set.Icc ε T) ↦
      ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩).intervalIntegrable_of_Icc hεT
  rw [← intervalIntegral.integral_add hg_neg_int (hg_pos.intervalIntegrable_of_Icc hεT)]
  have hcongr : Set.EqOn (fun t : ℝ ↦ g (-t) + g t)
      (fun t : ℝ ↦ ((2 * (w * Real.sinc (t * w) * (1 - t / T)) : ℝ) : ℂ)) (Set.uIcc ε T) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hε (Set.uIcc_of_le hεT ▸ ht).1
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    have hsinc : Real.sin (t * w) / t = w * Real.sinc (t * w) := by
      rw [div_eq_iff ht_pos.ne', ← Real.mul_sinc (t * w)]; ring
    simp only [g, abs_neg, abs_of_pos ht_pos, Complex.ofReal_neg]
    rw [show -Complex.I * -(t : ℂ) * (w : ℂ) = ((t * w : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show -Complex.I * (t : ℂ) * (w : ℂ) = -((t * w : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← hsinc]
    push_cast; field_simp [Complex.I_ne_zero, ht_ne]; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_const_mul, excisedFejerSincPrim, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

private lemma integral_excisedFejerSincPrim_eq_charFun (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {T ε : ℝ} (hε : 0 < ε) (hεT : ε ≤ T) (x : ℝ) :
    Integrable (fun z : ℝ ↦ excisedFejerSincPrim T ε (x - z)) ρ ∧
      IntegrableOn
        (fun t : ℝ ↦ Complex.exp (-Complex.I * t * x) * (charFun ρ t / (-Complex.I * t)) *
          (1 - (|t| / T : ℝ)))
        (Set.Icc (-T) (-ε) ∪ Set.Icc ε T) ∧
      ((∫ z : ℝ, excisedFejerSincPrim T ε (x - z) ∂ρ : ℝ) : ℂ) =
        (2 * Real.pi : ℂ)⁻¹ *
          ∫ t in Set.Icc (-T) (-ε) ∪ Set.Icc ε T,
            Complex.exp (-Complex.I * t * x) * (charFun ρ t / (-Complex.I * t)) *
              (1 - (|t| / T : ℝ)) := by
  have hT : 0 < T := lt_of_lt_of_le hε hεT
  let A : Set ℝ := Set.Icc (-T) (-ε) ∪ Set.Icc ε T
  let μA : Measure ℝ := volume.restrict A
  have : Fact (volume A < ⊤) := ⟨measure_union_lt_top measure_Icc_lt_top measure_Icc_lt_top⟩
  let K : ℝ → ℝ → ℂ := fun t z ↦
    Complex.exp (-Complex.I * t * ((x - z : ℝ) : ℂ)) * ((1 : ℂ) / (-Complex.I * t)) *
      (1 - (|t| / T : ℝ))
  have hK_meas : Measurable (Function.uncurry K) :=
    (((Complex.continuous_exp.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      -Complex.I * (p.1 : ℂ) * ((x - p.2 : ℝ) : ℂ))).measurable.mul
      (measurable_const.div (by fun_prop : Continuous fun p : ℝ × ℝ ↦
        -Complex.I * (p.1 : ℂ)).measurable)).mul
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (1 : ℂ) - ((|p.1| / T : ℝ) : ℂ)).measurable)
  have hK_int : Integrable (Function.uncurry K) (μA.prod ρ) := by
    refine Integrable.of_bound hK_meas.aestronglyMeasurable ε⁻¹ ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (measurableSet_Icc.union measurableSet_Icc))] with p hp
    have htabs : ε ≤ |p.1| ∧ |p.1| ≤ T := by
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by rw [abs_of_nonpos (by linarith)]; linarith,
          by rw [abs_of_nonpos (by linarith)]; linarith⟩
      · exact ⟨by rw [abs_of_nonneg (by linarith)]; exact h1,
          by rw [abs_of_nonneg (by linarith)]; exact h2⟩
    exact (norm_cexp_mul_div_mul_tent_le hT htabs.2 1).trans
      (by rw [norm_one, one_div]; exact inv_anti₀ hε htabs.1)
  have hinner_z : ∀ t : ℝ, ∫ z : ℝ, K t z ∂ρ =
      Complex.exp (-Complex.I * t * x) * (charFun ρ t / (-Complex.I * t)) *
        (1 - (|t| / T : ℝ)) := fun t ↦ by
    have hfactor : ∀ z : ℝ, K t z =
        (Complex.exp (-Complex.I * t * x) / (-Complex.I * t) * (1 - (|t| / T : ℝ))) *
          Complex.exp (t * z * Complex.I) := fun z ↦ by
      simp only [K]
      rw [show Complex.exp (-Complex.I * (t : ℂ) * ((x - z : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) *
            Complex.exp ((t : ℂ) * (z : ℂ) * Complex.I) by
        rw [← Complex.exp_add]; congr 1; push_cast; ring]
      ring
    simp_rw [hfactor, integral_const_mul, ← charFun_apply_real]; ring
  have hinner_t : ∀ z : ℝ, (2 * Real.pi : ℂ)⁻¹ * (∫ t : ℝ, K t z ∂μA) =
      (excisedFejerSincPrim T ε (x - z) : ℂ) := fun z ↦ by
    rw [ofReal_excisedFejerSincPrim_eq hε hεT (x - z)]; congr 1
    exact integral_congr_ae (.of_forall fun t ↦ by simp only [K]; ring)
  have hint_z_c : Integrable (fun z : ℝ ↦ (excisedFejerSincPrim T ε (x - z) : ℂ)) ρ := by
    simp_rw [← hinner_t]; exact hK_int.integral_prod_right.const_mul _
  refine ⟨(funext fun _ ↦ Complex.ofReal_re _) ▸ hint_z_c.re,
    (by change Integrable _ μA; exact (funext hinner_z) ▸ hK_int.integral_prod_left), ?_⟩
  rw [← integral_complex_ofReal]
  simp_rw [← hinner_t, integral_const_mul, ← MeasureTheory.integral_integral_swap hK_int, hinner_z]
  rfl

/-- Integrability of the complex Fejér–Fourier integrand on `[-T, T]` (`0 < T`). -/
theorem integrableOn_Icc_cexp_mul_charFun_sub_div {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    {T : ℝ} (hT : 0 < T)
    (hint : IntegrableOn (fun t : ℝ ↦ ‖charFun μ t - charFun ν t‖ / |t|) (Set.Icc (-T) T))
    (x : ℝ) :
    IntegrableOn
      (fun t : ℝ ↦
        Complex.exp (-Complex.I * t * x) * ((charFun μ t - charFun ν t) / (-Complex.I * t)) *
          (1 - (|t| / T : ℝ)))
      (Set.Icc (-T) T) := by
  refine hint.mono' ((((Complex.continuous_exp.comp (by fun_prop)).measurable.mul
    ((measurable_charFun.sub measurable_charFun).div (by fun_prop))).mul
    (by fun_prop)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact norm_cexp_mul_div_mul_tent_le hT (abs_le.mpr ht) (charFun μ t - charFun ν t)

/-- Parseval–Fubini Fourier identity: for probability measures `μ, ν` on `ℝ` and `0 < T`, if
`t ↦ ‖charFun μ t - charFun ν t‖ / |t|` is integrable on `[-T, T]`, convolving `cdf μ - cdf ν`
with `fejerSincKernel T` equals the band-limited Fourier integral over `[-T, T]`. -/
theorem ofReal_integral_cdf_sub_cdf_mul_fejerSincKernel (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {T : ℝ} (hT : 0 < T)
    (hint : IntegrableOn (fun t : ℝ ↦ ‖charFun μ t - charFun ν t‖ / |t|) (Set.Icc (-T) T))
    (x : ℝ) :
    ((∫ y : ℝ, (cdf μ (x - y) - cdf ν (x - y)) * fejerSincKernel T y : ℝ) : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ t in Set.Icc (-T) T,
          Complex.exp (-Complex.I * t * x) * ((charFun μ t - charFun ν t) / (-Complex.I * t)) *
            (1 - (|t| / T : ℝ)) := by
  have hconv_diff : ∫ y : ℝ, (cdf μ (x - y) - cdf ν (x - y)) * fejerSincKernel T y =
      (∫ z : ℝ, fejerSincPrim T (x - z) ∂μ) - ∫ z : ℝ, fejerSincPrim T (x - z) ∂ν := by
    simp_rw [sub_mul]
    rw [integral_sub (integrable_cdf_sub_mul_fejerSincKernel μ T x)
      (integrable_cdf_sub_mul_fejerSincKernel ν T x),
      integral_cdf_sub_mul_fejerSincKernel μ hT x, integral_cdf_sub_mul_fejerSincKernel ν hT x]
    ring
  let ε : ℕ → ℝ := fun n ↦ T / ((n : ℝ) + 1)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun _ ↦ div_pos hT (by positivity)
  have hε_le : ∀ n : ℕ, ε n ≤ T := fun n ↦
    div_le_self hT.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hpt_lim : ∀ w : ℝ, Tendsto (fun n : ℕ ↦ excisedFejerSincPrim T (ε n) w) atTop
      (𝓝 (fejerSincPrim T w)) := fun w ↦ by
    rw [Metric.tendsto_nhds]; intro δ hδ
    have hbound_zero : Tendsto (fun n : ℕ ↦ Real.pi⁻¹ * (|w| * ε n)) atTop (𝓝 0) := by
      simpa using (hε_lim.const_mul |w|).const_mul Real.pi⁻¹
    filter_upwards [hbound_zero.eventually (eventually_lt_nhds hδ)] with n hn
    rw [Real.dist_eq, excisedFejerSincPrim, fejerSincPrim_def, ← mul_sub]
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((by fun_prop : Continuous fun t : ℝ ↦ w * Real.sinc (t * w) * (1 - t / T)).intervalIntegrable
        0 (ε n))
      ((by fun_prop : Continuous fun t : ℝ ↦ w * Real.sinc (t * w) * (1 - t / T)).intervalIntegrable
        (ε n) T)
    rw [show (∫ t in (ε n)..T, w * Real.sinc (t * w) * (1 - t / T)) -
        (∫ t in (0 : ℝ)..T, w * Real.sinc (t * w) * (1 - t / T)) =
        -∫ t in (0 : ℝ)..(ε n), w * Real.sinc (t * w) * (1 - t / T) by linarith,
      mul_neg, abs_neg, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t : ℝ ↦ w * Real.sinc (t * w) * (1 - t / T))
      (a := (0 : ℝ)) (b := ε n) (C := |w|) fun t ht ↦ by
        rw [Set.uIoc_of_le (hε_pos n).le] at ht
        have htT : t ≤ T := ht.2.trans (hε_le n)
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (sub_nonneg.mpr ((div_le_one hT).mpr htT))]
        exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg w) (abs_nonneg _))
          (sub_le_self 1 (div_nonneg ht.1.le hT.le))).trans
          (mul_le_of_le_one_right (abs_nonneg w) (Real.abs_sinc_le_one _))
    have hsmall : |∫ t in (0 : ℝ)..(ε n), w * Real.sinc (t * w) * (1 - t / T)| ≤ |w| * ε n := by
      simpa [Real.norm_eq_abs, abs_of_pos (hε_pos n)] using hnorm
    exact (mul_le_mul_of_nonneg_left hsmall (inv_nonneg.mpr Real.pi_pos.le)).trans_lt hn
  have hint_lim : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
      Tendsto (fun n : ℕ ↦ ∫ z : ℝ, excisedFejerSincPrim T (ε n) (x - z) ∂ρ) atTop
        (𝓝 (∫ z : ℝ, fejerSincPrim T (x - z) ∂ρ)) := fun ρ _ ↦
    tendsto_integral_of_dominated_convergence (fun _ ↦ 4 / Real.pi)
      (fun n ↦ (integral_excisedFejerSincPrim_eq_charFun ρ (hε_pos n) (hε_le n) x).1.1)
      (integrable_const _)
      (fun n ↦ ae_of_all _ fun _ ↦ by
        simpa [Real.norm_eq_abs] using abs_excisedFejerSincPrim_le (hε_pos n) (hε_le n))
      (ae_of_all _ fun z ↦ hpt_lim (x - z))
  let Ψ : ℝ → ℂ := fun t ↦
    Complex.exp (-Complex.I * t * x) * ((charFun μ t - charFun ν t) / (-Complex.I * t)) *
      (1 - (|t| / T : ℝ))
  let A : ℕ → Set ℝ := fun n ↦ Set.Icc (-T) (-ε n) ∪ Set.Icc (ε n) T
  have hA_meas : ∀ n : ℕ, MeasurableSet (A n) := fun _ ↦ measurableSet_Icc.union measurableSet_Icc
  have hΨ_int : IntegrableOn Ψ (Set.Icc (-T) T) :=
    integrableOn_Icc_cexp_mul_charFun_sub_div hT hint x
  have hstep : ∀ n : ℕ,
      (((∫ z : ℝ, excisedFejerSincPrim T (ε n) (x - z) ∂μ) -
          ∫ z : ℝ, excisedFejerSincPrim T (ε n) (x - z) ∂ν : ℝ) : ℂ) =
        (2 * Real.pi : ℂ)⁻¹ * ∫ t in Set.Icc (-T) T, (A n).indicator Ψ t := fun n ↦ by
    obtain ⟨_, hμ_int, hμ⟩ := integral_excisedFejerSincPrim_eq_charFun μ (hε_pos n) (hε_le n) x
    obtain ⟨_, hν_int, hν⟩ := integral_excisedFejerSincPrim_eq_charFun ν (hε_pos n) (hε_le n) x
    have hAn_sub : A n ⊆ Set.Icc (-T) T := by
      rintro t (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.trans (by linarith [hε_pos n])⟩
      · exact ⟨(by linarith [hε_pos n] : -T ≤ ε n).trans h1, h2⟩
    rw [Complex.ofReal_sub, hμ, hν, ← mul_sub, ← integral_sub hμ_int hν_int]
    simp_rw [show ∀ t : ℝ,
        Complex.exp (-Complex.I * t * x) * (charFun μ t / (-Complex.I * t)) *
            (1 - (|t| / T : ℝ)) -
          Complex.exp (-Complex.I * t * x) * (charFun ν t / (-Complex.I * t)) *
            (1 - (|t| / T : ℝ)) = Ψ t from fun _ ↦ by simp only [Ψ]; ring]
    rw [setIntegral_indicator (hA_meas n), Set.inter_eq_self_of_subset_right hAn_sub]
  have hrhs_lim : Tendsto
      (fun n : ℕ ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ t in Set.Icc (-T) T, (A n).indicator Ψ t) atTop
      (𝓝 ((2 * Real.pi : ℂ)⁻¹ * ∫ t in Set.Icc (-T) T, Ψ t)) := by
    refine Tendsto.const_mul _ (tendsto_integral_of_dominated_convergence
      (fun t ↦ ‖Ψ t‖) (fun n ↦ hΨ_int.1.indicator (hA_meas n)) hΨ_int.norm
      (fun _ ↦ ae_of_all _ fun t ↦ norm_indicator_le_norm_self Ψ t) ?_)
    have hne0 : ∀ᵐ t ∂(volume.restrict (Set.Icc (-T) T)), t ∈ Set.Icc (-T) T ∧ t ≠ 0 :=
      (ae_restrict_mem measurableSet_Icc).and (ae_restrict_of_ae (by simp [ae_iff]))
    filter_upwards [hne0] with t ⟨htIcc, ht0⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hε_lim.eventually (eventually_lt_nhds (abs_pos.mpr ht0))] with n hn
    refine (Set.indicator_of_mem ?_ Ψ).symm
    rcases lt_or_gt_of_ne ht0 with htneg | htpos
    · exact Or.inl ⟨htIcc.1, by rw [abs_of_neg htneg] at hn; linarith⟩
    · exact Or.inr ⟨by rw [abs_of_pos htpos] at hn; exact hn.le, htIcc.2⟩
  have hlhs_lim : Tendsto
      (fun n : ℕ ↦ (((∫ z : ℝ, excisedFejerSincPrim T (ε n) (x - z) ∂μ) -
        ∫ z : ℝ, excisedFejerSincPrim T (ε n) (x - z) ∂ν : ℝ) : ℂ)) atTop
      (𝓝 ((((∫ z : ℝ, fejerSincPrim T (x - z) ∂μ) -
        ∫ z : ℝ, fejerSincPrim T (x - z) ∂ν : ℝ) : ℂ))) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp ((hint_lim μ).sub (hint_lim ν))
  rw [hconv_diff]
  exact tendsto_nhds_unique hlhs_lim (hrhs_lim.congr fun n ↦ (hstep n).symm)

/-- Smoothed distribution difference bound on `[-T, T]` for probability measures `μ, ν` (`0 < T`).
-/
theorem abs_integral_cdf_sub_cdf_mul_fejerSincKernel_le (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {T : ℝ} (hT : 0 < T)
    (hint : IntegrableOn (fun t : ℝ ↦ ‖charFun μ t - charFun ν t‖ / |t|) (Set.Icc (-T) T))
    (x : ℝ) :
    |∫ y : ℝ, (cdf μ (x - y) - cdf ν (x - y)) * fejerSincKernel T y| ≤
      (2 * Real.pi)⁻¹ * ∫ t in Set.Icc (-T) T, ‖charFun μ t - charFun ν t‖ / |t| := by
  have hnorm := congrArg Norm.norm (ofReal_integral_cdf_sub_cdf_mul_fejerSincKernel μ ν hT hint x)
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_inv, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.two_pi_pos] at hnorm
  rw [hnorm]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_)
    (inv_nonneg.mpr Real.two_pi_pos.le)
  exact setIntegral_mono_on (integrableOn_Icc_cexp_mul_charFun_sub_div hT hint x).norm hint
    measurableSet_Icc fun t ht ↦
      norm_cexp_mul_div_mul_tent_le hT (abs_le.mpr ht) (charFun μ t - charFun ν t)

end ProbabilityTheory
