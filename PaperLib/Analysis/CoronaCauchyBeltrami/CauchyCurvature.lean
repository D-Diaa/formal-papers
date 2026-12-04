module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CauchyKernel
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Menger Curvature Bound on Lipschitz Graphs

This module proves the Plancherel curvature bound on Lipschitz graphs: for every
$L_0$-Lipschitz $\varphi : \mathbb{R} \to \mathbb{R}$ and every compact interval $[a, b]$,
$\iiint_{[a, b]^3} c(\gamma_\varphi(t_1), \gamma_\varphi(t_2), \gamma_\varphi(t_3))^2
\, dt_1 dt_2 dt_3 \le 312 L_0^2 (b - a)$.
-/

@[expose] public section

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology FourierTransform

namespace Complex

private lemma lintegral_sq_enorm_fourier_eq {f : ℝ → ℂ} (hf_int : Integrable f)
    (hf_L2 : MemLp f 2) :
    ∫⁻ ξ : ℝ, ‖𝓕 f ξ‖ₑ ^ 2 = ∫⁻ x : ℝ, ‖f x‖ₑ ^ 2 := by
  have hP := hf_int.eLpNorm_fourier_two_eq hf_L2
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hf_int.continuous_fourier.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hf_int.aestronglyMeasurable] at hP
  have hP_sq : ∫⁻ ξ : ℝ, ‖𝓕 f ξ‖ₑ ^ (2 : ℝ) = ∫⁻ x : ℝ, ‖f x‖ₑ ^ (2 : ℝ) := by
    have h := congrArg (fun r : ℝ≥0∞ ↦ r ^ (2 : ℝ)) hP
    simp only [ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div,
      inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at h
    exact h
  have hpow2 : ∀ r : ℝ≥0∞, r ^ (2 : ℝ) = r ^ (2 : ℕ) := fun r ↦ by
    rw [← ENNReal.rpow_natCast]; norm_num
  simpa only [hpow2] using hP_sq

private lemma lipschitz_diffQuot_plancherel {ψ : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hψ_meas : Measurable ψ) (hψ_int : Integrable ψ) (hψ_norm : ∀ t : ℝ, ‖ψ t‖ ≤ M)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∫⁻ x : ℝ, ‖∫ t : ℝ, ψ t * diffQuotKernel u v (x - t)‖ₑ ^ 2 =
      ∫⁻ ξ : ℝ, ‖𝓕 ψ ξ‖ₑ ^ 2 * ‖diffQuotMultiplier u v ξ‖ₑ ^ 2 := by
  let g : ℝ → ℂ := fun x ↦ ∫ t : ℝ, ψ t * diffQuotKernel u v (x - t)
  have hK_meas : Measurable (diffQuotKernel u v) :=
    (measurable_const.mul (measurable_const.indicator measurableSet_Ioc)).sub
      (measurable_const.mul (measurable_const.indicator measurableSet_Ioc))
  have hK_int : Integrable (diffQuotKernel u v) := by
    refine Integrable.sub ?_ ?_
    · exact ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator
        measurableSet_Ioc).const_mul _
    · exact ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator
        measurableSet_Ioc).const_mul _
  have hK_L1 : ∫ s : ℝ, ‖diffQuotKernel u v s‖ ≤ 2 := by
    have hle : ∀ s : ℝ, ‖diffQuotKernel u v s‖ ≤
        Set.indicator (Set.Ioc (-v) 0) (fun _ ↦ v⁻¹) s +
        Set.indicator (Set.Ioc 0 u) (fun _ ↦ u⁻¹) s := by
      intro s
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · by_cases hs : s ∈ Set.Ioc (-v) 0
        · simp [hs, Complex.norm_real, abs_of_pos hv]
        · simp [hs]
      · by_cases hs : s ∈ Set.Ioc 0 u
        · simp [hs, Complex.norm_real, abs_of_pos hu]
        · simp [hs]
    have h1 : Integrable (Set.indicator (Set.Ioc (-v) 0) (fun _ : ℝ ↦ v⁻¹)) :=
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
    have h2 : Integrable (Set.indicator (Set.Ioc 0 u) (fun _ : ℝ ↦ u⁻¹)) :=
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
    calc ∫ s : ℝ, ‖diffQuotKernel u v s‖
        ≤ ∫ s : ℝ, (Set.indicator (Set.Ioc (-v) 0) (fun _ ↦ v⁻¹) s +
            Set.indicator (Set.Ioc 0 u) (fun _ ↦ u⁻¹) s) :=
          integral_mono hK_int.norm (h1.add h2) hle
      _ = (∫ s in Set.Ioc (-v) 0, v⁻¹) + (∫ s in Set.Ioc 0 u, u⁻¹) := by
          rw [integral_add h1 h2, integral_indicator measurableSet_Ioc,
            integral_indicator measurableSet_Ioc]
      _ = 1 + 1 := by
          rw [setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
            Measure.real_def, Measure.real_def, Real.volume_Ioc, Real.volume_Ioc,
            sub_neg_eq_add, zero_add, sub_zero, ENNReal.toReal_ofReal hv.le,
            ENNReal.toReal_ofReal hu.le, mul_inv_cancel₀ hv.ne', mul_inv_cancel₀ hu.ne']
      _ = 2 := by norm_num
  have hprod_int : Integrable (Function.uncurry fun x t : ℝ ↦ ψ t * diffQuotKernel u v (x - t))
      (volume.prod volume) := by
    have hmeas : Measurable
        (Function.uncurry fun x t : ℝ ↦ ψ t * diffQuotKernel u v (x - t)) :=
      (hψ_meas.comp measurable_snd).mul (hK_meas.comp (measurable_fst.sub measurable_snd))
    rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun t ↦ (hK_int.comp_sub_right t).const_mul (ψ t), ?_⟩
    have hnorm_eq : ∀ t : ℝ, ∫ x : ℝ, ‖ψ t * diffQuotKernel u v (x - t)‖ =
        ‖ψ t‖ * ∫ s : ℝ, ‖diffQuotKernel u v s‖ := fun t ↦ by
      simp_rw [norm_mul]
      rw [integral_const_mul, integral_sub_right_eq_self (fun s : ℝ ↦ ‖diffQuotKernel u v s‖) t]
    simp only [Function.uncurry]
    simp_rw [hnorm_eq]
    exact hψ_int.norm.mul_const _
  have hg_int : Integrable g := hprod_int.integral_prod_left
  have hg_bd : ∀ x : ℝ, ‖g x‖ ≤ 2 * M := by
    intro x
    have hint_t : Integrable (fun t : ℝ ↦ ψ t * diffQuotKernel u v (x - t)) := by
      have hmeas_t : Measurable (fun t : ℝ ↦ ψ t * diffQuotKernel u v (x - t)) :=
        hψ_meas.mul (hK_meas.comp (measurable_const.sub measurable_id))
      refine Integrable.mono' ((hK_int.comp_sub_left x).norm.const_mul M)
        hmeas_t.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hψ_norm t) (norm_nonneg _)
    calc ‖g x‖
        ≤ ∫ t : ℝ, ‖ψ t * diffQuotKernel u v (x - t)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ, M * ‖diffQuotKernel u v (x - t)‖ :=
          integral_mono hint_t.norm ((hK_int.comp_sub_left x).norm.const_mul M)
            fun t ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hψ_norm t) (norm_nonneg _)
      _ = M * ∫ s : ℝ, ‖diffQuotKernel u v s‖ := by
          rw [integral_const_mul,
            integral_sub_left_eq_self (fun s : ℝ ↦ ‖diffQuotKernel u v s‖) volume x]
      _ ≤ M * 2 := mul_le_mul_of_nonneg_left hK_L1 hM
      _ = 2 * M := by ring
  have hg_L2 : MemLp g 2 := by
    rw [memLp_two_iff_integrable_sq_norm hg_int.aestronglyMeasurable]
    refine Integrable.mono' (hg_int.norm.const_mul (2 * M))
      (hg_int.aestronglyMeasurable.norm.pow 2) (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (hg_bd x) (norm_nonneg _)
  have hFg : ∀ ξ : ℝ, 𝓕 g ξ = 𝓕 ψ ξ * diffQuotMultiplier u v ξ := by
    intro ξ
    rw [← fourier_diffQuotKernel_eq hu hv ξ, Real.fourier_real_eq_integral_exp_smul,
      Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
    have hprod_F : Integrable (Function.uncurry fun x t : ℝ ↦
        Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I) *
          (ψ t * diffQuotKernel u v (x - t))) (volume.prod volume) := by
      refine Integrable.mono' hprod_int.norm ?_ (Filter.Eventually.of_forall fun p ↦ ?_)
      · have hcont_e : Continuous (fun p : ℝ × ℝ ↦
            Complex.exp (↑(-2 * Real.pi * p.1 * ξ) * Complex.I)) :=
          Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp
              ((continuous_const.mul continuous_fst).mul continuous_const)).mul continuous_const)
        exact hcont_e.aestronglyMeasurable.mul hprod_int.aestronglyMeasurable
      · dsimp [Function.uncurry]
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have h1 : ∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I) • g x =
        ∫ x : ℝ, ∫ t : ℝ, Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I) *
          (ψ t * diffQuotKernel u v (x - t)) := by
      congr 1; ext x
      simp only [smul_eq_mul, g, ← integral_const_mul]
    rw [h1, integral_integral_swap hprod_F]
    have hinner : ∀ t : ℝ,
        ∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I) *
          (ψ t * diffQuotKernel u v (x - t)) =
        (Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) * ψ t) *
          ∫ s : ℝ, Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) • diffQuotKernel u v s := by
      intro t
      have hsub : (fun x : ℝ ↦ Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I) *
          (ψ t * diffQuotKernel u v (x - t))) =
          fun x : ℝ ↦ (Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) * ψ t) *
            (Complex.exp (↑(-2 * Real.pi * (x - t) * ξ) * Complex.I) •
              diffQuotKernel u v (x - t)) := by
        ext x
        simp only [smul_eq_mul]
        have hexp : Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I) =
            Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) *
              Complex.exp (↑(-2 * Real.pi * (x - t) * ξ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp]; ring
      rw [hsub, integral_const_mul,
        integral_sub_right_eq_self (fun s : ℝ ↦
          Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) • diffQuotKernel u v s) t]
    simp_rw [hinner, smul_eq_mul, integral_mul_const]
  rw [← lintegral_sq_enorm_fourier_eq hg_int hg_L2]
  simp_rw [hFg, eNorm_mul, mul_pow]

private lemma mengerCurvatureSq_le_diffQuot {L₀ : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : LipschitzWith L₀ φ) {a b x u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hxu : a ≤ x - u) (hxv : x + v ≤ b) :
    mengerCurvatureSq (lipschitzGraphPt φ (x - u)) (lipschitzGraphPt φ x)
      (lipschitzGraphPt φ (x + v)) ≤
      4 * ‖∫ t : ℝ, Set.indicator (Set.Icc a b) (fun s ↦ Complex.ofReal (deriv φ s)) t *
          diffQuotKernel u v (x - t)‖ ^ 2 / (u + v) ^ 2 := by
  let ψ : ℝ → ℂ := Set.indicator (Set.Icc a b) (fun s ↦ Complex.ofReal (deriv φ s))
  have hψ_meas : Measurable ψ :=
    (Complex.continuous_ofReal.measurable.comp (measurable_deriv φ)).indicator measurableSet_Icc
  have hψ_int : Integrable ψ := by
    have hdom : Integrable (Set.indicator (Set.Icc a b) (fun _ : ℝ ↦ (L₀ : ℝ))) :=
      (integrableOn_const (s := Set.Icc a b) (hs := measure_Icc_lt_top.ne)).integrable_indicator
        measurableSet_Icc
    refine Integrable.mono' hdom hψ_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Set.Icc a b
    · simp only [ψ, Set.indicator_of_mem ht, Complex.norm_real]
      exact norm_deriv_le_of_lipschitz hφ
    · simp [ψ, ht]
  have hAC : ∀ c d : ℝ, AbsolutelyContinuousOnInterval φ c d := fun c d ↦
    hφ.lipschitzOnWith.absolutelyContinuousOnInterval
  have hftc1 : φ (x + v) - φ x = ∫ t in Set.Ioc x (x + v), deriv φ t := by
    rw [← intervalIntegral.integral_of_le (by linarith),
      (hAC x (x + v)).integral_deriv_eq_sub_of_finiteDimensional]
  have hftc2 : φ x - φ (x - u) = ∫ t in Set.Ioc (x - u) x, deriv φ t := by
    rw [← intervalIntegral.integral_of_le (by linarith),
      (hAC (x - u) x).integral_deriv_eq_sub_of_finiteDimensional]
  have hg_eq : (∫ t : ℝ, ψ t * diffQuotKernel u v (x - t)) =
      (((φ (x + v) - φ x) / v - (φ x - φ (x - u)) / u : ℝ) : ℂ) := by
    have hint_ind : ∀ c d : ℝ,
        Integrable (fun t : ℝ ↦
          ψ t * Set.indicator (Set.Ioc c d) (fun _ ↦ (1 : ℂ)) (x - t)) := by
      intro c d
      refine Integrable.mono' hψ_int.norm ?_ (Filter.Eventually.of_forall fun t ↦ ?_)
      · exact hψ_meas.aestronglyMeasurable.mul
          ((measurable_const.indicator measurableSet_Ioc).comp
            (measurable_const.sub measurable_id)).aestronglyMeasurable
      · by_cases h : x - t ∈ Set.Ioc c d <;> simp [h]
    have hfn : (fun t : ℝ ↦ ψ t * diffQuotKernel u v (x - t)) =
        fun t ↦ ((v⁻¹ : ℝ) : ℂ) *
            (ψ t * Set.indicator (Set.Ioc (-v) 0) (fun _ ↦ (1 : ℂ)) (x - t)) -
          ((u⁻¹ : ℝ) : ℂ) *
            (ψ t * Set.indicator (Set.Ioc 0 u) (fun _ ↦ (1 : ℂ)) (x - t)) := by
      ext t; simp only [diffQuotKernel_def]; ring
    rw [hfn, integral_sub ((hint_ind (-v) 0).const_mul _) ((hint_ind 0 u).const_mul _),
      integral_const_mul, integral_const_mul]
    have hpart1 : ∫ t : ℝ, ψ t * Set.indicator (Set.Ioc (-v) 0) (fun _ ↦ (1 : ℂ)) (x - t) =
        ((φ (x + v) - φ x : ℝ) : ℂ) := by
      have hnull : ∀ᵐ t : ℝ, t ∉ ({x, x + v} : Set ℝ) := by
        rw [ae_iff]
        change volume {t : ℝ | ¬ t ∉ ({x, x + v} : Set ℝ)} = 0
        simp only [not_not]
        exact (Set.toFinite ({x, x + v} : Set ℝ)).measure_zero volume
      have hae : (fun t : ℝ ↦ ψ t * Set.indicator (Set.Ioc (-v) 0) (fun _ ↦ (1 : ℂ)) (x - t))
          =ᵐ[volume] Set.indicator (Set.Ioc x (x + v)) (fun t ↦ Complex.ofReal (deriv φ t)) := by
        filter_upwards [hnull] with t ht
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
        by_cases h1 : x < t ∧ t ≤ x + v
        · have ht_lt : t < x + v := lt_of_le_of_ne h1.2 ht.2
          have h2 : -v < x - t ∧ x - t ≤ 0 := ⟨by linarith, by linarith⟩
          have h3 : t ∈ Set.Icc a b := ⟨by linarith, h1.2.trans hxv⟩
          simp [Set.mem_Ioc, h1, h2, ψ, h3]
        · have h2 : ¬ (-v < x - t ∧ x - t ≤ 0) := by
            intro ⟨hl, hr⟩
            have hle : x < t := lt_of_le_of_ne (by linarith) (Ne.symm ht.1)
            exact h1 ⟨hle, by linarith⟩
          rw [Set.indicator_of_notMem (by simpa [Set.mem_Ioc] using h2),
            Set.indicator_of_notMem (by simpa [Set.mem_Ioc] using h1), mul_zero]
      rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc, integral_complex_ofReal,
        hftc1]
    have hpart2 : ∫ t : ℝ, ψ t * Set.indicator (Set.Ioc 0 u) (fun _ ↦ (1 : ℂ)) (x - t) =
        ((φ x - φ (x - u) : ℝ) : ℂ) := by
      have hnull : ∀ᵐ t : ℝ, t ∉ ({x - u, x} : Set ℝ) := by
        rw [ae_iff]
        change volume {t : ℝ | ¬ t ∉ ({x - u, x} : Set ℝ)} = 0
        simp only [not_not]
        exact (Set.toFinite ({x - u, x} : Set ℝ)).measure_zero volume
      have hae : (fun t : ℝ ↦ ψ t * Set.indicator (Set.Ioc 0 u) (fun _ ↦ (1 : ℂ)) (x - t))
          =ᵐ[volume] Set.indicator (Set.Ioc (x - u) x) (fun t ↦ Complex.ofReal (deriv φ t)) := by
        filter_upwards [hnull] with t ht
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
        by_cases h1 : x - u < t ∧ t ≤ x
        · have ht_lt : t < x := lt_of_le_of_ne h1.2 ht.2
          have h2 : 0 < x - t ∧ x - t ≤ u := ⟨by linarith, by linarith⟩
          have h3 : t ∈ Set.Icc a b := ⟨hxu.trans h1.1.le, by linarith⟩
          simp [Set.mem_Ioc, h1, h2, ψ, h3]
        · have h2 : ¬ (0 < x - t ∧ x - t ≤ u) := by
            intro ⟨hl, hr⟩
            have hlt : x - u < t := lt_of_le_of_ne (by linarith) (Ne.symm ht.1)
            exact h1 ⟨hlt, by linarith⟩
          rw [Set.indicator_of_notMem (by simpa [Set.mem_Ioc] using h2),
            Set.indicator_of_notMem (by simpa [Set.mem_Ioc] using h1), mul_zero]
      rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc, integral_complex_ofReal,
        hftc2]
    rw [hpart1, hpart2]
    push_cast; ring
  rw [mengerCurvatureSq_def]
  have him_eq : (star (lipschitzGraphPt φ x - lipschitzGraphPt φ (x - u)) *
      (lipschitzGraphPt φ (x + v) - lipschitzGraphPt φ (x - u))).im =
      u * v * ((φ (x + v) - φ x) / v - (φ x - φ (x - u)) / u) := by
    simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im, lipschitzGraphPt_re, lipschitzGraphPt_im]
    field_simp [hu.ne', hv.ne']
    ring
  have hn1 : u ≤ ‖lipschitzGraphPt φ (x - u) - lipschitzGraphPt φ x‖ := by
    have h := abs_sub_le_norm_lipschitzGraphPt_sub φ (x - u) x
    rwa [sub_sub_cancel_left, abs_neg, abs_of_pos hu] at h
  have hn2 : v ≤ ‖lipschitzGraphPt φ x - lipschitzGraphPt φ (x + v)‖ := by
    have h := abs_sub_le_norm_lipschitzGraphPt_sub φ x (x + v)
    rwa [sub_add_cancel_left, abs_neg, abs_of_pos hv] at h
  have hn3 : u + v ≤ ‖lipschitzGraphPt φ (x + v) - lipschitzGraphPt φ (x - u)‖ := by
    have h := abs_sub_le_norm_lipschitzGraphPt_sub φ (x + v) (x - u)
    have heq : x + v - (x - u) = u + v := by ring
    rwa [heq, abs_of_pos (add_pos hu hv)] at h
  have hden_le : u ^ 2 * v ^ 2 * (u + v) ^ 2 ≤
      ‖lipschitzGraphPt φ (x - u) - lipschitzGraphPt φ x‖ ^ 2 *
      ‖lipschitzGraphPt φ x - lipschitzGraphPt φ (x + v)‖ ^ 2 *
      ‖lipschitzGraphPt φ (x + v) - lipschitzGraphPt φ (x - u)‖ ^ 2 := by
    gcongr
  have hnorm_g : ‖∫ t : ℝ, ψ t * diffQuotKernel u v (x - t)‖ =
      |(φ (x + v) - φ x) / v - (φ x - φ (x - u)) / u| := by
    rw [hg_eq, Complex.norm_real, Real.norm_eq_abs]
  change _ ≤ 4 * ‖∫ t : ℝ, ψ t * diffQuotKernel u v (x - t)‖ ^ 2 / (u + v) ^ 2
  rw [him_eq, hnorm_g, sq_abs]
  calc 4 * (u * v * ((φ (x + v) - φ x) / v - (φ x - φ (x - u)) / u)) ^ 2 /
        (‖lipschitzGraphPt φ (x - u) - lipschitzGraphPt φ x‖ ^ 2 *
         ‖lipschitzGraphPt φ x - lipschitzGraphPt φ (x + v)‖ ^ 2 *
         ‖lipschitzGraphPt φ (x + v) - lipschitzGraphPt φ (x - u)‖ ^ 2)
      ≤ 4 * (u * v * ((φ (x + v) - φ x) / v - (φ x - φ (x - u)) / u)) ^ 2 /
          (u ^ 2 * v ^ 2 * (u + v) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
    _ = 4 * ((φ (x + v) - φ x) / v - (φ x - φ (x - u)) / u) ^ 2 / (u + v) ^ 2 := by
        field_simp [hu.ne', hv.ne', (add_pos hu hv).ne']

private lemma measurable_mengerCurvatureSq_lipschitzGraph {L₀ : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : LipschitzWith L₀ φ) :
    Measurable (fun p : (ℝ × ℝ) × ℝ ↦
      ENNReal.ofReal (mengerCurvatureSq (lipschitzGraphPt φ p.1.1)
        (lipschitzGraphPt φ p.1.2) (lipschitzGraphPt φ p.2))) := by
  have hγ : Measurable (lipschitzGraphPt φ) :=
    (Complex.continuous_ofReal.add
      (continuous_const.mul (Complex.continuous_ofReal.comp hφ.continuous))).measurable
  have h1 : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ lipschitzGraphPt φ p.1.1) :=
    hγ.comp (measurable_fst.comp measurable_fst)
  have h2 : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ lipschitzGraphPt φ p.1.2) :=
    hγ.comp (measurable_snd.comp measurable_fst)
  have h3 : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ lipschitzGraphPt φ p.2) :=
    hγ.comp measurable_snd
  have heq : (fun p : (ℝ × ℝ) × ℝ ↦
      mengerCurvatureSq (lipschitzGraphPt φ p.1.1)
        (lipschitzGraphPt φ p.1.2) (lipschitzGraphPt φ p.2)) =
      fun p ↦
        (4 * (star (lipschitzGraphPt φ p.1.2 - lipschitzGraphPt φ p.1.1) *
          (lipschitzGraphPt φ p.2 - lipschitzGraphPt φ p.1.1)).im ^ 2) /
        (‖lipschitzGraphPt φ p.1.1 - lipschitzGraphPt φ p.1.2‖ ^ 2 *
          ‖lipschitzGraphPt φ p.1.2 - lipschitzGraphPt φ p.2‖ ^ 2 *
          ‖lipschitzGraphPt φ p.2 - lipschitzGraphPt φ p.1.1‖ ^ 2) := by
    ext p; exact mengerCurvatureSq_def _ _ _
  refine ENNReal.measurable_ofReal.comp ?_
  rw [heq]
  have hnum : Measurable (fun p : (ℝ × ℝ) × ℝ ↦
      4 * (star (lipschitzGraphPt φ p.1.2 - lipschitzGraphPt φ p.1.1) *
        (lipschitzGraphPt φ p.2 - lipschitzGraphPt φ p.1.1)).im ^ 2) := by
    have hst : Measurable (fun p : (ℝ × ℝ) × ℝ ↦
        star (lipschitzGraphPt φ p.1.2 - lipschitzGraphPt φ p.1.1)) :=
      continuous_star.measurable.comp (h2.sub h1)
    have him : Measurable (fun p : (ℝ × ℝ) × ℝ ↦
        (star (lipschitzGraphPt φ p.1.2 - lipschitzGraphPt φ p.1.1) *
          (lipschitzGraphPt φ p.2 - lipschitzGraphPt φ p.1.1)).im) :=
      Complex.continuous_im.measurable.comp (hst.mul (h3.sub h1))
    exact measurable_const.mul (him.pow_const 2)
  have hden : Measurable (fun p : (ℝ × ℝ) × ℝ ↦
      ‖lipschitzGraphPt φ p.1.1 - lipschitzGraphPt φ p.1.2‖ ^ 2 *
        ‖lipschitzGraphPt φ p.1.2 - lipschitzGraphPt φ p.2‖ ^ 2 *
        ‖lipschitzGraphPt φ p.2 - lipschitzGraphPt φ p.1.1‖ ^ 2) :=
    (((h1.sub h2).norm.pow_const 2).mul ((h2.sub h3).norm.pow_const 2)).mul
      ((h3.sub h1).norm.pow_const 2)
  exact hnum.div hden

private lemma measurable_diffQuotMultiplier_prod :
    Measurable (fun q : (ℝ × ℝ) × ℝ ↦ diffQuotMultiplier q.1.1 q.1.2 q.2) := by
  have heq : (fun q : (ℝ × ℝ) × ℝ ↦ diffQuotMultiplier q.1.1 q.1.2 q.2) =
      fun q ↦ if q.2 = 0 then 0 else
        let α : ℂ := ((-2 * Real.pi * q.2 : ℝ) : ℂ) * Complex.I
        ((q.1.2 : ℂ) * α)⁻¹ * (1 - Complex.exp (α * (-(q.1.2 : ℂ)))) -
          ((q.1.1 : ℂ) * α)⁻¹ * (Complex.exp (α * (q.1.1 : ℂ)) - 1) := by
    ext q; exact diffQuotMultiplier_def _ _ _
  rw [heq]
  have hzero : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.2 = 0} :=
    measurableSet_eq_fun measurable_snd measurable_const
  refine Measurable.ite hzero measurable_const ?_
  have hαm : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ ((-2 * Real.pi * q.2 : ℝ) : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.measurable.comp (measurable_const.mul measurable_snd)).mul
      measurable_const
  have huC : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1 : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_fst.comp measurable_fst)
  have hvC : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.2 : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_snd.comp measurable_fst)
  exact ((hvC.mul hαm).inv.mul
    (measurable_const.sub (Complex.continuous_exp.measurable.comp (hαm.mul hvC.neg)))).sub
    ((huC.mul hαm).inv.mul
      ((Complex.continuous_exp.measurable.comp (hαm.mul huC)).sub measurable_const))

private noncomputable def convDiffQuot (ψ : ℝ → ℂ) (u v x : ℝ) : ℂ :=
  ∫ t : ℝ, ψ t * diffQuotKernel u v (x - t)

private lemma measurable_conv_diffQuotKernel {ψ : ℝ → ℂ} (hψ_meas : Measurable ψ) :
    Measurable (fun p : (ℝ × ℝ) × ℝ ↦ convDiffQuot ψ p.1.1 p.1.2 p.2) := by
  have hm_set1 : MeasurableSet {q : ((ℝ × ℝ) × ℝ) × ℝ |
      -q.1.1.2 < q.1.2 - q.2 ∧ q.1.2 - q.2 ≤ 0} :=
    (measurableSet_lt (measurable_snd.comp (measurable_fst.comp measurable_fst)).neg
      ((measurable_snd.comp measurable_fst).sub measurable_snd)).inter
      (measurableSet_le
        ((measurable_snd.comp measurable_fst).sub measurable_snd) measurable_const)
  have hm_set2 : MeasurableSet {q : ((ℝ × ℝ) × ℝ) × ℝ |
      0 < q.1.2 - q.2 ∧ q.1.2 - q.2 ≤ q.1.1.1} :=
    (measurableSet_lt measurable_const
      ((measurable_snd.comp measurable_fst).sub measurable_snd)).inter
      (measurableSet_le ((measurable_snd.comp measurable_fst).sub measurable_snd)
        (measurable_fst.comp (measurable_fst.comp measurable_fst)))
  have hK3 : Measurable (fun q : ((ℝ × ℝ) × ℝ) × ℝ ↦
      diffQuotKernel q.1.1.1 q.1.1.2 (q.1.2 - q.2)) := by
    have heq : (fun q : ((ℝ × ℝ) × ℝ) × ℝ ↦ diffQuotKernel q.1.1.1 q.1.1.2 (q.1.2 - q.2)) =
        fun q ↦
          (((q.1.1.2)⁻¹ : ℝ) : ℂ) *
            (if -q.1.1.2 < q.1.2 - q.2 ∧ q.1.2 - q.2 ≤ 0 then 1 else 0) -
          (((q.1.1.1)⁻¹ : ℝ) : ℂ) *
            (if 0 < q.1.2 - q.2 ∧ q.1.2 - q.2 ≤ q.1.1.1 then 1 else 0) := by
      ext q; simp [diffQuotKernel_def, Set.indicator, Set.mem_Ioc]
    rw [heq]
    exact ((Complex.continuous_ofReal.measurable.comp
        (measurable_snd.comp (measurable_fst.comp measurable_fst)).inv).mul
        (Measurable.ite hm_set1 measurable_const measurable_const)).sub
      ((Complex.continuous_ofReal.measurable.comp
        (measurable_fst.comp (measurable_fst.comp measurable_fst)).inv).mul
        (Measurable.ite hm_set2 measurable_const measurable_const))
  exact ((hψ_meas.comp measurable_snd).mul hK3).stronglyMeasurable.integral_prod_right.measurable

private lemma lintegral_mengerCurvatureSq_ordered_le {L₀ : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : LipschitzWith L₀ φ) {a b : ℝ} :
    ∫⁻ t₁ in Set.Icc a b, ∫⁻ t₂ in Set.Icc a b, ∫⁻ t₃ in Set.Icc a b,
        (if t₁ < t₂ ∧ t₂ < t₃ then
          ENNReal.ofReal (mengerCurvatureSq (lipschitzGraphPt φ t₁)
            (lipschitzGraphPt φ t₂) (lipschitzGraphPt φ t₃))
        else 0) ≤
      ENNReal.ofReal (52 * (L₀ : ℝ) ^ 2 * (b - a)) := by
  let ψ : ℝ → ℂ := Set.indicator (Set.Icc a b) (fun t ↦ Complex.ofReal (deriv φ t))
  have hψ_meas : Measurable ψ :=
    (Complex.continuous_ofReal.measurable.comp (measurable_deriv φ)).indicator measurableSet_Icc
  have hψ_norm : ∀ t : ℝ, ‖ψ t‖ ≤ (L₀ : ℝ) := fun t ↦ by
    by_cases ht : t ∈ Set.Icc a b
    · simp only [ψ, Set.indicator_of_mem ht, Complex.norm_real]
      exact norm_deriv_le_of_lipschitz hφ
    · simp [ψ, ht]
  have hψ_int : Integrable ψ := by
    have hdom : Integrable (Set.indicator (Set.Icc a b) (fun _ : ℝ ↦ (L₀ : ℝ))) :=
      (integrableOn_const (s := Set.Icc a b) (hs := measure_Icc_lt_top.ne)).integrable_indicator
        measurableSet_Icc
    refine Integrable.mono' hdom hψ_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Set.Icc a b
    · simpa [Set.indicator_of_mem ht] using hψ_norm t
    · simp [ψ, ht]
  have hψ_L2 : MemLp ψ 2 := by
    rw [memLp_two_iff_integrable_sq_norm hψ_meas.aestronglyMeasurable]
    refine Integrable.mono' (hψ_int.norm.const_mul (L₀ : ℝ))
      (hψ_meas.aestronglyMeasurable.norm.pow 2) (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (hψ_norm t) (norm_nonneg _)
  have hψ_L2_le : ∫⁻ x : ℝ, ‖ψ x‖ₑ ^ 2 ≤ ENNReal.ofReal ((L₀ : ℝ) ^ 2 * (b - a)) := by
    have hdom : ∀ x : ℝ, ‖ψ x‖ₑ ^ 2 ≤
        Set.indicator (Set.Icc a b) (fun _ ↦ ENNReal.ofReal ((L₀ : ℝ) ^ 2)) x := fun x ↦ by
      by_cases hx : x ∈ Set.Icc a b
      · rw [Set.indicator_of_mem hx, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal
          (sq_le_sq' (by linarith [norm_nonneg (ψ x), L₀.coe_nonneg]) (hψ_norm x))
      · simp [ψ, hx]
    calc ∫⁻ x : ℝ, ‖ψ x‖ₑ ^ 2
        ≤ ∫⁻ x : ℝ, Set.indicator (Set.Icc a b) (fun _ ↦ ENNReal.ofReal ((L₀ : ℝ) ^ 2)) x :=
          lintegral_mono hdom
      _ = ENNReal.ofReal ((L₀ : ℝ) ^ 2) * volume (Set.Icc a b) := by
          rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]
      _ = ENNReal.ofReal ((L₀ : ℝ) ^ 2 * (b - a)) := by
          rw [Real.volume_Icc, ← ENNReal.ofReal_mul (sq_nonneg _)]
  let F_ord : ℝ → ℝ → ℝ → ℝ≥0∞ := fun t₁ t₂ t₃ ↦
    if t₁ < t₂ ∧ t₂ < t₃ then
      ENNReal.ofReal (mengerCurvatureSq (lipschitzGraphPt φ t₁)
        (lipschitzGraphPt φ t₂) (lipschitzGraphPt φ t₃))
    else 0
  have hFord_meas : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ F_ord p.1.1 p.1.2 p.2) := by
    have hset : MeasurableSet {p : (ℝ × ℝ) × ℝ | p.1.1 < p.1.2 ∧ p.1.2 < p.2} :=
      (measurableSet_lt (measurable_fst.comp measurable_fst)
        (measurable_snd.comp measurable_fst)).inter
        (measurableSet_lt (measurable_snd.comp measurable_fst) measurable_snd)
    exact Measurable.ite hset (measurable_mengerCurvatureSq_lipschitzGraph hφ) measurable_const
  have hswap1 : ∫⁻ t₁ in Set.Icc a b, ∫⁻ t₂ in Set.Icc a b, ∫⁻ t₃ in Set.Icc a b, F_ord t₁ t₂ t₃ =
      ∫⁻ t₂ in Set.Icc a b, ∫⁻ t₁ in Set.Icc a b, ∫⁻ t₃ in Set.Icc a b, F_ord t₁ t₂ t₃ :=
    lintegral_lintegral_swap (hFord_meas.lintegral_prod_right').aemeasurable
  have hchange : ∀ x ∈ Set.Icc a b,
      ∫⁻ t₁ in Set.Icc a b, ∫⁻ t₃ in Set.Icc a b, F_ord t₁ x t₃ ≤
        ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (4 / (u + v) ^ 2) * ‖convDiffQuot ψ u v x‖ₑ ^ 2 := by
    intro x hx
    have hstep_t3 : ∀ t₁ ∈ Set.Icc a b,
        ∫⁻ t₃ in Set.Icc a b, F_ord t₁ x t₃ =
          ∫⁻ v in Set.Ioi (0 : ℝ), if x + v ≤ b then F_ord t₁ x (x + v) else 0 := by
      intro t₁ _
      rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Ioi]
      have heq : (fun v : ℝ ↦ Set.indicator (Set.Ioi 0)
          (fun v ↦ if x + v ≤ b then F_ord t₁ x (x + v) else 0) v) =
          fun v ↦ Set.indicator (Set.Icc a b) (fun t₃ ↦ F_ord t₁ x t₃) (x + v) := by
        ext v
        by_cases hv : 0 < v
        · by_cases hxv : x + v ≤ b
          · have hmem : x + v ∈ Set.Icc a b := ⟨by linarith [hx.1], hxv⟩
            simp [Set.mem_Ioi, hv, hxv, hmem]
          · have hnot : x + v ∉ Set.Icc a b := fun h ↦ hxv h.2
            simp [Set.mem_Ioi, hv, hxv, hnot]
        · rw [Set.indicator_of_notMem hv]
          by_cases hm : x + v ∈ Set.Icc a b
          · rw [Set.indicator_of_mem hm]
            have hnot : ¬ x < x + v := by linarith
            simp [F_ord, hnot]
          · rw [Set.indicator_of_notMem hm]
      rw [heq, lintegral_add_left_eq_self _ x]
    rw [setLIntegral_congr_fun measurableSet_Icc hstep_t3]
    have hstep_t1 : ∫⁻ t₁ in Set.Icc a b, ∫⁻ v in Set.Ioi (0 : ℝ),
          (if x + v ≤ b then F_ord t₁ x (x + v) else 0) =
        ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioi (0 : ℝ),
          (if a ≤ x - u ∧ x + v ≤ b then F_ord (x - u) x (x + v) else 0) := by
      rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Ioi]
      have heq : (fun u : ℝ ↦ Set.indicator (Set.Ioi 0)
          (fun u ↦ ∫⁻ v in Set.Ioi (0 : ℝ),
            if a ≤ x - u ∧ x + v ≤ b then F_ord (x - u) x (x + v) else 0) u) =
          fun u ↦ Set.indicator (Set.Icc a b)
            (fun t₁ ↦ ∫⁻ v in Set.Ioi (0 : ℝ), if x + v ≤ b then F_ord t₁ x (x + v) else 0)
            (x - u) := by
        ext u
        by_cases hu : 0 < u
        · by_cases hxu : a ≤ x - u
          · have hmem : x - u ∈ Set.Icc a b := ⟨hxu, by linarith [hx.2]⟩
            simp [Set.mem_Ioi, hu, hxu, hmem]
          · have hnot : x - u ∉ Set.Icc a b := fun h ↦ hxu h.1
            simp [Set.mem_Ioi, hu, hxu, hnot]
        · rw [Set.indicator_of_notMem hu]
          by_cases hm : x - u ∈ Set.Icc a b
          · rw [Set.indicator_of_mem hm]
            have hzero : ∀ v, (if x + v ≤ b then F_ord (x - u) x (x + v) else 0) = 0 := fun v ↦ by
              have hnot : ¬ x - u < x := by linarith
              simp [F_ord, hnot]
            simp [hzero]
          · rw [Set.indicator_of_notMem hm]
      rw [heq, lintegral_sub_left_eq_self _ x]
    rw [hstep_t1]
    refine setLIntegral_mono' measurableSet_Ioi fun u hu ↦
      setLIntegral_mono' measurableSet_Ioi fun v hv ↦ ?_
    by_cases hcond : a ≤ x - u ∧ x + v ≤ b
    · rw [ite_eq_left hcond]
      have hlt : x - u < x ∧ x < x + v :=
        ⟨by linarith [Set.mem_Ioi.mp hu], by linarith [Set.mem_Ioi.mp hv]⟩
      simp only [F_ord, hlt, and_self, ↓reduceIte]
      calc ENNReal.ofReal (mengerCurvatureSq (lipschitzGraphPt φ (x - u))
            (lipschitzGraphPt φ x) (lipschitzGraphPt φ (x + v)))
          ≤ ENNReal.ofReal (4 * ‖convDiffQuot ψ u v x‖ ^ 2 / (u + v) ^ 2) :=
            ENNReal.ofReal_le_ofReal (mengerCurvatureSq_le_diffQuot hφ hu hv hcond.1 hcond.2)
        _ = ENNReal.ofReal (4 / (u + v) ^ 2 * ‖convDiffQuot ψ u v x‖ ^ 2) := by ring_nf
        _ = ENNReal.ofReal (4 / (u + v) ^ 2) * ENNReal.ofReal (‖convDiffQuot ψ u v x‖ ^ 2) :=
            ENNReal.ofReal_mul (by positivity)
        _ = ENNReal.ofReal (4 / (u + v) ^ 2) * ‖convDiffQuot ψ u v x‖ₑ ^ 2 := by
            rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    · simp [hcond]
  have hg_meas_all : Measurable (fun p : (ℝ × ℝ) × ℝ ↦
      ENNReal.ofReal (4 / (p.1.1 + p.1.2) ^ 2) * ‖convDiffQuot ψ p.1.1 p.1.2 p.2‖ₑ ^ 2) :=
    (ENNReal.measurable_ofReal.comp
      (measurable_const.div (((measurable_fst.comp measurable_fst).add
        (measurable_snd.comp measurable_fst)).pow_const 2))).mul
      ((measurable_conv_diffQuotKernel hψ_meas).eNorm.pow_const 2)
  have hM_meas : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
      ENNReal.ofReal (4 / (q.1.1 + q.1.2) ^ 2) *
        (‖𝓕 ψ q.2‖ₑ ^ 2 * ‖diffQuotMultiplier q.1.1 q.1.2 q.2‖ₑ ^ 2)) :=
    (ENNReal.measurable_ofReal.comp
      (measurable_const.div (((measurable_fst.comp measurable_fst).add
        (measurable_snd.comp measurable_fst)).pow_const 2))).mul
      (((hψ_int.continuous_fourier.measurable.comp measurable_snd).eNorm.pow_const 2).mul
        (measurable_diffQuotMultiplier_prod.eNorm.pow_const 2))
  change ∫⁻ t₁ in Set.Icc a b, ∫⁻ t₂ in Set.Icc a b, ∫⁻ t₃ in Set.Icc a b, F_ord t₁ t₂ t₃ ≤ _
  rw [hswap1]
  calc ∫⁻ x in Set.Icc a b, ∫⁻ t₁ in Set.Icc a b, ∫⁻ t₃ in Set.Icc a b, F_ord t₁ x t₃
      ≤ ∫⁻ x in Set.Icc a b, ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (4 / (u + v) ^ 2) * ‖convDiffQuot ψ u v x‖ₑ ^ 2 :=
        setLIntegral_mono' measurableSet_Icc hchange
    _ ≤ ∫⁻ x : ℝ, ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (4 / (u + v) ^ 2) * ‖convDiffQuot ψ u v x‖ₑ ^ 2 :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioi (0 : ℝ), ∫⁻ x : ℝ,
          ENNReal.ofReal (4 / (u + v) ^ 2) * ‖convDiffQuot ψ u v x‖ₑ ^ 2 := by
        have h1 : ∫⁻ x : ℝ, ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (4 / (u + v) ^ 2) * ‖convDiffQuot ψ u v x‖ₑ ^ 2 =
            ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ x : ℝ, ∫⁻ v in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (4 / (u + v) ^ 2) * ‖convDiffQuot ψ u v x‖ₑ ^ 2 := by
          refine lintegral_lintegral_swap ?_
          have hmap1 : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ ((q.1.2, q.2), q.1.1)) :=
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd).prodMk
              (measurable_fst.comp measurable_fst)
          exact (hg_meas_all.comp hmap1).lintegral_prod_right'.aemeasurable
        rw [h1]
        refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
        have hmap2 : Measurable (fun p : ℝ × ℝ ↦ ((u, p.2), p.1)) :=
          ((measurable_const (a := u)).prodMk measurable_snd).prodMk measurable_fst
        exact lintegral_lintegral_swap (hg_meas_all.comp hmap2).aemeasurable
    _ = ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioi (0 : ℝ), ∫⁻ ξ : ℝ,
          ENNReal.ofReal (4 / (u + v) ^ 2) *
            (‖𝓕 ψ ξ‖ₑ ^ 2 * ‖diffQuotMultiplier u v ξ‖ₑ ^ 2) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦
          setLIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        dsimp only [convDiffQuot]
        rw [lipschitz_diffQuot_plancherel L₀.coe_nonneg hψ_meas hψ_int hψ_norm hu hv,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ∫⁻ ξ : ℝ, ‖𝓕 ψ ξ‖ₑ ^ 2 * (ENNReal.ofReal 4 *
          ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (‖diffQuotMultiplier u v ξ‖ ^ 2 / (u + v) ^ 2)) := by
        have hswap_u : ∀ u : ℝ,
            ∫⁻ v in Set.Ioi (0 : ℝ), ∫⁻ ξ : ℝ,
              ENNReal.ofReal (4 / (u + v) ^ 2) *
                (‖𝓕 ψ ξ‖ₑ ^ 2 * ‖diffQuotMultiplier u v ξ‖ₑ ^ 2) =
            ∫⁻ ξ : ℝ, ∫⁻ v in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (4 / (u + v) ^ 2) *
                (‖𝓕 ψ ξ‖ₑ ^ 2 * ‖diffQuotMultiplier u v ξ‖ₑ ^ 2) := fun u ↦ by
          have hmap_u : Measurable (fun p : ℝ × ℝ ↦ ((u, p.1), p.2)) :=
            ((measurable_const (a := u)).prodMk measurable_fst).prodMk measurable_snd
          exact lintegral_lintegral_swap (hM_meas.comp hmap_u).aemeasurable
        simp_rw [hswap_u]
        have hswap_outer : ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ ξ : ℝ, ∫⁻ v in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (4 / (u + v) ^ 2) *
                (‖𝓕 ψ ξ‖ₑ ^ 2 * ‖diffQuotMultiplier u v ξ‖ₑ ^ 2) =
            ∫⁻ ξ : ℝ, ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (4 / (u + v) ^ 2) *
                (‖𝓕 ψ ξ‖ₑ ^ 2 * ‖diffQuotMultiplier u v ξ‖ₑ ^ 2) := by
          refine lintegral_lintegral_swap ?_
          have hmap_o : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ ((q.1.1, q.2), q.1.2)) :=
            ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
              (measurable_snd.comp measurable_fst)
          exact (hM_meas.comp hmap_o).lintegral_prod_right'.aemeasurable
        rw [hswap_outer]
        refine lintegral_congr fun ξ ↦ ?_
        have hfactor : ∀ u v : ℝ,
            ENNReal.ofReal (4 / (u + v) ^ 2) *
              (‖𝓕 ψ ξ‖ₑ ^ 2 * ‖diffQuotMultiplier u v ξ‖ₑ ^ 2) =
            (‖𝓕 ψ ξ‖ₑ ^ 2 * ENNReal.ofReal 4) *
              ENNReal.ofReal (‖diffQuotMultiplier u v ξ‖ ^ 2 / (u + v) ^ 2) := by
          intro u v
          rw [← ofReal_norm (diffQuotMultiplier u v ξ), ← ENNReal.ofReal_pow (norm_nonneg _),
            div_eq_mul_inv (4 : ℝ), ENNReal.ofReal_mul (by norm_num),
            div_eq_mul_inv (‖diffQuotMultiplier u v ξ‖ ^ 2), ENNReal.ofReal_mul (sq_nonneg _)]
          ring
        simp_rw [hfactor]
        have hfin_Fψ : ‖𝓕 ψ ξ‖ₑ ^ 2 * ENNReal.ofReal 4 ≠ ⊤ :=
          ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top) ENNReal.ofReal_ne_top
        simp_rw [lintegral_const_mul' _ _ hfin_Fψ]
        rw [mul_assoc]
    _ ≤ ∫⁻ ξ : ℝ, ‖𝓕 ψ ξ‖ₑ ^ 2 * (ENNReal.ofReal 4 * ENNReal.ofReal 13) :=
        lintegral_mono fun ξ ↦
          mul_le_mul_right (mul_le_mul_right (lintegral_diffQuotMultiplier_sq_le ξ) _) _
    _ = ENNReal.ofReal 52 * ∫⁻ ξ : ℝ, ‖𝓕 ψ ξ‖ₑ ^ 2 := by
        have h52 : ENNReal.ofReal 4 * ENNReal.ofReal 13 = ENNReal.ofReal 52 := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
        simp_rw [h52, mul_comm _ (ENNReal.ofReal 52)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal 52 * ∫⁻ x : ℝ, ‖ψ x‖ₑ ^ 2 := by
        rw [lintegral_sq_enorm_fourier_eq hψ_int hψ_L2]
    _ ≤ ENNReal.ofReal 52 * ENNReal.ofReal ((L₀ : ℝ) ^ 2 * (b - a)) :=
        mul_le_mul_right hψ_L2_le _
    _ = ENNReal.ofReal (52 * (L₀ : ℝ) ^ 2 * (b - a)) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]; ring_nf

/-- **Curvature $L^2$ bound on an $L_0$-Lipschitz graph** via Plancherel's theorem on
$L^1 \cap L^2(\mathbb{R})$: for every $L_0$-Lipschitz $\varphi : \mathbb{R} \to \mathbb{R}$ and
every compact interval $[a, b]$,
$\iiint_{[a, b]^3} c(\gamma_\varphi(t_1), \gamma_\varphi(t_2), \gamma_\varphi(t_3))^2 \,
dt_1 dt_2 dt_3 \le 312 L_0^2 (b - a)$. -/
theorem lintegral_mengerCurvatureSq_lipschitzGraph_le {L₀ : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : LipschitzWith L₀ φ) {a b : ℝ} (_hab : a ≤ b) :
    ∫⁻ t₁ in Set.Icc a b, ∫⁻ t₂ in Set.Icc a b, ∫⁻ t₃ in Set.Icc a b,
        ENNReal.ofReal (mengerCurvatureSq (lipschitzGraphPt φ t₁)
          (lipschitzGraphPt φ t₂) (lipschitzGraphPt φ t₃)) ≤
      ENNReal.ofReal (312 * (L₀ : ℝ) ^ 2 * (b - a)) := by
  let F : ℝ → ℝ → ℝ → ℝ≥0∞ := fun t₁ t₂ t₃ ↦
    ENNReal.ofReal (mengerCurvatureSq (lipschitzGraphPt φ t₁)
      (lipschitzGraphPt φ t₂) (lipschitzGraphPt φ t₃))
  let F_ord : ℝ → ℝ → ℝ → ℝ≥0∞ := fun t₁ t₂ t₃ ↦
    if t₁ < t₂ ∧ t₂ < t₃ then F t₁ t₂ t₃ else 0
  have hFord_meas : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ F_ord p.1.1 p.1.2 p.2) := by
    have hset : MeasurableSet {p : (ℝ × ℝ) × ℝ | p.1.1 < p.1.2 ∧ p.1.2 < p.2} :=
      (measurableSet_lt (measurable_fst.comp measurable_fst)
        (measurable_snd.comp measurable_fst)).inter
        (measurableSet_lt (measurable_snd.comp measurable_fst) measurable_snd)
    exact Measurable.ite hset (measurable_mengerCurvatureSq_lipschitzGraph hφ) measurable_const
  have h6pt : ∀ t₁ t₂ t₃ : ℝ, F t₁ t₂ t₃ ≤
      F_ord t₁ t₂ t₃ + F_ord t₁ t₃ t₂ + F_ord t₂ t₁ t₃ +
        F_ord t₂ t₃ t₁ + F_ord t₃ t₁ t₂ + F_ord t₃ t₂ t₁ := by
    intro t₁ t₂ t₃
    have hsym12 : F t₁ t₂ t₃ = F t₂ t₁ t₃ := by simp [F, mengerCurvatureSq_symm₁₂]
    have hsym23 : F t₁ t₂ t₃ = F t₁ t₃ t₂ := by simp [F, mengerCurvatureSq_symm₂₃]
    have hsym13 : F t₁ t₂ t₃ = F t₃ t₂ t₁ :=
      calc F t₁ t₂ t₃ = F t₂ t₁ t₃ := hsym12
        _ = F t₂ t₃ t₁ := by simp [F, mengerCurvatureSq_symm₂₃]
        _ = F t₃ t₂ t₁ := by simp [F, mengerCurvatureSq_symm₁₂]
    by_cases e12 : t₁ = t₂
    · subst e12; simp [F, mengerCurvatureSq_of_eq₁₂]
    by_cases e23 : t₂ = t₃
    · subst e23; simp [F, mengerCurvatureSq_of_eq₂₃]
    by_cases e31 : t₃ = t₁
    · subst e31; simp [F, mengerCurvatureSq_of_eq₃₁]
    rcases lt_or_gt_of_ne e12 with h12 | h21 <;>
      rcases lt_or_gt_of_ne e23 with h23 | h32 <;>
      rcases lt_or_gt_of_ne e31 with h31 | h13
    · linarith
    · have : F t₁ t₂ t₃ = F_ord t₁ t₂ t₃ := by simp [F_ord, h12, h23]
      rw [this]
      exact le_add_right (le_add_right (le_add_right (le_add_right (le_add_right le_rfl))))
    · have : F t₁ t₂ t₃ = F_ord t₃ t₁ t₂ := by
        rw [hsym23, show F t₁ t₃ t₂ = F t₃ t₁ t₂ by simp [F, mengerCurvatureSq_symm₁₂]]
        simp [F_ord, h31, h12]
      rw [this]; exact le_add_right le_add_self
    · have : F t₁ t₂ t₃ = F_ord t₁ t₃ t₂ := by rw [hsym23]; simp [F_ord, h13, h32]
      rw [this]
      exact le_add_right (le_add_right (le_add_right (le_add_right le_add_self)))
    · have : F t₁ t₂ t₃ = F_ord t₂ t₃ t₁ := by
        rw [hsym12, show F t₂ t₁ t₃ = F t₂ t₃ t₁ by simp [F, mengerCurvatureSq_symm₂₃]]
        simp [F_ord, h23, h31]
      rw [this]; exact le_add_right (le_add_right le_add_self)
    · have : F t₁ t₂ t₃ = F_ord t₂ t₁ t₃ := by rw [hsym12]; simp [F_ord, h21, h13]
      rw [this]; exact le_add_right (le_add_right (le_add_right le_add_self))
    · have : F t₁ t₂ t₃ = F_ord t₃ t₂ t₁ := by rw [hsym13]; simp [F_ord, h32, h21]
      rw [this]; exact le_add_self
    · linarith
  set S_ord : ℝ≥0∞ :=
    ∫⁻ t₁ in Set.Icc a b, ∫⁻ t₂ in Set.Icc a b, ∫⁻ t₃ in Set.Icc a b, F_ord t₁ t₂ t₃
  have hperm132 : ∫⁻ t₁ in Set.Icc a b, ∫⁻ t₂ in Set.Icc a b, ∫⁻ t₃ in Set.Icc a b,
      F_ord t₁ t₃ t₂ = S_ord := by
    refine setLIntegral_congr_fun measurableSet_Icc fun t₁ _ ↦ ?_
    exact lintegral_lintegral_swap
      (hFord_meas.comp
        ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)).aemeasurable
  have hperm213 : ∫⁻ t₁ in Set.Icc a b, ∫⁻ t₂ in Set.Icc a b, ∫⁻ t₃ in Set.Icc a b,
      F_ord t₂ t₁ t₃ = S_ord :=
    lintegral_lintegral_swap ((hFord_meas.comp
      (((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst)).prodMk
        measurable_snd)).lintegral_prod_right').aemeasurable
  have hperm231 : ∫⁻ t₁ in Set.Icc a b, ∫⁻ t₂ in Set.Icc a b, ∫⁻ t₃ in Set.Icc a b,
      F_ord t₂ t₃ t₁ = S_ord := by
    have h1 : ∫⁻ t₁ in Set.Icc a b, ∫⁻ t₂ in Set.Icc a b, ∫⁻ t₃ in Set.Icc a b, F_ord t₂ t₃ t₁ =
        ∫⁻ t₂ in Set.Icc a b, ∫⁻ t₁ in Set.Icc a b, ∫⁻ t₃ in Set.Icc a b, F_ord t₂ t₃ t₁ :=
      lintegral_lintegral_swap ((hFord_meas.comp
        (((measurable_snd.comp measurable_fst).prodMk measurable_snd).prodMk
          (measurable_fst.comp measurable_fst))).lintegral_prod_right').aemeasurable
    rw [h1]
    exact setLIntegral_congr_fun measurableSet_Icc fun t₂ _ ↦
      lintegral_lintegral_swap
        (hFord_meas.comp
          ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)).aemeasurable
  have hperm312 : ∫⁻ t₁ in Set.Icc a b, ∫⁻ t₂ in Set.Icc a b, ∫⁻ t₃ in Set.Icc a b,
      F_ord t₃ t₁ t₂ = S_ord := by
    have h1 : ∫⁻ t₁ in Set.Icc a b, ∫⁻ t₂ in Set.Icc a b, ∫⁻ t₃ in Set.Icc a b, F_ord t₃ t₁ t₂ =
        ∫⁻ t₁ in Set.Icc a b, ∫⁻ t₃ in Set.Icc a b, ∫⁻ t₂ in Set.Icc a b, F_ord t₃ t₁ t₂ :=
      setLIntegral_congr_fun measurableSet_Icc fun t₁ _ ↦
        lintegral_lintegral_swap
          (hFord_meas.comp
            ((measurable_snd.prodMk measurable_const).prodMk measurable_fst)).aemeasurable
    rw [h1]
    exact lintegral_lintegral_swap ((hFord_meas.comp
      (((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst)).prodMk
        measurable_snd)).lintegral_prod_right').aemeasurable
  have hperm321 : ∫⁻ t₁ in Set.Icc a b, ∫⁻ t₂ in Set.Icc a b, ∫⁻ t₃ in Set.Icc a b,
      F_ord t₃ t₂ t₁ = S_ord := by
    have h1 : ∫⁻ t₁ in Set.Icc a b, ∫⁻ t₂ in Set.Icc a b, ∫⁻ t₃ in Set.Icc a b, F_ord t₃ t₂ t₁ =
        ∫⁻ t₂ in Set.Icc a b, ∫⁻ t₁ in Set.Icc a b, ∫⁻ t₃ in Set.Icc a b, F_ord t₃ t₂ t₁ :=
      lintegral_lintegral_swap ((hFord_meas.comp
        ((measurable_snd.prodMk (measurable_snd.comp measurable_fst)).prodMk
          (measurable_fst.comp measurable_fst))).lintegral_prod_right').aemeasurable
    rw [h1]
    have h2 : ∫⁻ t₂ in Set.Icc a b, ∫⁻ t₁ in Set.Icc a b, ∫⁻ t₃ in Set.Icc a b, F_ord t₃ t₂ t₁ =
        ∫⁻ t₂ in Set.Icc a b, ∫⁻ t₃ in Set.Icc a b, ∫⁻ t₁ in Set.Icc a b, F_ord t₃ t₂ t₁ :=
      setLIntegral_congr_fun measurableSet_Icc fun t₂ _ ↦
        lintegral_lintegral_swap
          (hFord_meas.comp
            ((measurable_snd.prodMk measurable_const).prodMk measurable_fst)).aemeasurable
    rw [h2]
    exact lintegral_lintegral_swap ((hFord_meas.comp
      (((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst)).prodMk
        measurable_snd)).lintegral_prod_right').aemeasurable
  have hadd : ∀ (u v : ℝ → ℝ → ℝ → ℝ≥0∞),
      Measurable (fun p : (ℝ × ℝ) × ℝ ↦ u p.1.1 p.1.2 p.2) →
      Measurable (fun p : (ℝ × ℝ) × ℝ ↦ v p.1.1 p.1.2 p.2) →
      ∫⁻ t₁ in Set.Icc a b, ∫⁻ t₂ in Set.Icc a b, ∫⁻ t₃ in Set.Icc a b,
        (u t₁ t₂ t₃ + v t₁ t₂ t₃) =
      (∫⁻ t₁ in Set.Icc a b, ∫⁻ t₂ in Set.Icc a b, ∫⁻ t₃ in Set.Icc a b, u t₁ t₂ t₃) +
      (∫⁻ t₁ in Set.Icc a b, ∫⁻ t₂ in Set.Icc a b, ∫⁻ t₃ in Set.Icc a b, v t₁ t₂ t₃) := by
    intro u v mu _
    have h3 : ∀ t₁ t₂ : ℝ, ∫⁻ t₃ in Set.Icc a b, (u t₁ t₂ t₃ + v t₁ t₂ t₃) =
        (∫⁻ t₃ in Set.Icc a b, u t₁ t₂ t₃) + (∫⁻ t₃ in Set.Icc a b, v t₁ t₂ t₃) := fun t₁ t₂ ↦ by
      have hmu3 : Measurable (fun t₃ ↦ u t₁ t₂ t₃) :=
        mu.comp ((measurable_const (a := (t₁, t₂))).prodMk measurable_id)
      exact lintegral_add_left hmu3 _
    have h2 : ∀ t₁ : ℝ, ∫⁻ t₂ in Set.Icc a b,
        ((∫⁻ t₃ in Set.Icc a b, u t₁ t₂ t₃) + (∫⁻ t₃ in Set.Icc a b, v t₁ t₂ t₃)) =
        (∫⁻ t₂ in Set.Icc a b, ∫⁻ t₃ in Set.Icc a b, u t₁ t₂ t₃) +
        (∫⁻ t₂ in Set.Icc a b, ∫⁻ t₃ in Set.Icc a b, v t₁ t₂ t₃) := fun t₁ ↦ by
      have hmu2 : Measurable (fun t₂ ↦ ∫⁻ t₃ in Set.Icc a b, u t₁ t₂ t₃) :=
        (mu.lintegral_prod_right').comp ((measurable_const (a := t₁)).prodMk measurable_id)
      exact lintegral_add_left hmu2 _
    simp_rw [h3, h2]
    have hmu1 : Measurable (fun t₁ ↦ ∫⁻ t₂ in Set.Icc a b, ∫⁻ t₃ in Set.Icc a b, u t₁ t₂ t₃) :=
      mu.lintegral_prod_right'.lintegral_prod_right'
    exact lintegral_add_left hmu1 _
  have hm132 : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ F_ord p.1.1 p.2 p.1.2) :=
    hFord_meas.comp (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst))
  have hm213 : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ F_ord p.1.2 p.1.1 p.2) :=
    hFord_meas.comp (((measurable_snd.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
  have hm231 : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ F_ord p.1.2 p.2 p.1.1) :=
    hFord_meas.comp (((measurable_snd.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_fst.comp measurable_fst))
  have hm312 : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ F_ord p.2 p.1.1 p.1.2) :=
    hFord_meas.comp ((measurable_snd.prodMk (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst))
  have hm321 : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ F_ord p.2 p.1.2 p.1.1) :=
    hFord_meas.comp ((measurable_snd.prodMk (measurable_snd.comp measurable_fst)).prodMk
      (measurable_fst.comp measurable_fst))
  have hm12 : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ F_ord p.1.1 p.1.2 p.2 + F_ord p.1.1 p.2 p.1.2) :=
    hFord_meas.add hm132
  have hm123 : Measurable (fun p : (ℝ × ℝ) × ℝ ↦
      F_ord p.1.1 p.1.2 p.2 + F_ord p.1.1 p.2 p.1.2 + F_ord p.1.2 p.1.1 p.2) := hm12.add hm213
  have hm1234 : Measurable (fun p : (ℝ × ℝ) × ℝ ↦
      F_ord p.1.1 p.1.2 p.2 + F_ord p.1.1 p.2 p.1.2 + F_ord p.1.2 p.1.1 p.2 +
        F_ord p.1.2 p.2 p.1.1) := hm123.add hm231
  have hm12345 : Measurable (fun p : (ℝ × ℝ) × ℝ ↦
      F_ord p.1.1 p.1.2 p.2 + F_ord p.1.1 p.2 p.1.2 + F_ord p.1.2 p.1.1 p.2 +
        F_ord p.1.2 p.2 p.1.1 + F_ord p.2 p.1.1 p.1.2) := hm1234.add hm312
  calc ∫⁻ t₁ in Set.Icc a b, ∫⁻ t₂ in Set.Icc a b, ∫⁻ t₃ in Set.Icc a b, F t₁ t₂ t₃
      ≤ ∫⁻ t₁ in Set.Icc a b, ∫⁻ t₂ in Set.Icc a b, ∫⁻ t₃ in Set.Icc a b,
          (F_ord t₁ t₂ t₃ + F_ord t₁ t₃ t₂ + F_ord t₂ t₁ t₃ +
            F_ord t₂ t₃ t₁ + F_ord t₃ t₁ t₂ + F_ord t₃ t₂ t₁) :=
        setLIntegral_mono' measurableSet_Icc fun t₁ _ ↦
          setLIntegral_mono' measurableSet_Icc fun t₂ _ ↦
            setLIntegral_mono' measurableSet_Icc fun t₃ _ ↦ h6pt t₁ t₂ t₃
    _ = S_ord + S_ord + S_ord + S_ord + S_ord + S_ord := by
        rw [hadd (fun t₁ t₂ t₃ ↦ F_ord t₁ t₂ t₃ + F_ord t₁ t₃ t₂ + F_ord t₂ t₁ t₃ +
            F_ord t₂ t₃ t₁ + F_ord t₃ t₁ t₂) (fun t₁ t₂ t₃ ↦ F_ord t₃ t₂ t₁) hm12345 hm321,
          hadd (fun t₁ t₂ t₃ ↦ F_ord t₁ t₂ t₃ + F_ord t₁ t₃ t₂ + F_ord t₂ t₁ t₃ +
            F_ord t₂ t₃ t₁) (fun t₁ t₂ t₃ ↦ F_ord t₃ t₁ t₂) hm1234 hm312,
          hadd (fun t₁ t₂ t₃ ↦ F_ord t₁ t₂ t₃ + F_ord t₁ t₃ t₂ + F_ord t₂ t₁ t₃)
            (fun t₁ t₂ t₃ ↦ F_ord t₂ t₃ t₁) hm123 hm231,
          hadd (fun t₁ t₂ t₃ ↦ F_ord t₁ t₂ t₃ + F_ord t₁ t₃ t₂)
            (fun t₁ t₂ t₃ ↦ F_ord t₂ t₁ t₃) hm12 hm213,
          hadd F_ord (fun t₁ t₂ t₃ ↦ F_ord t₁ t₃ t₂) hFord_meas hm132,
          hperm132, hperm213, hperm231, hperm312, hperm321]
    _ = 6 * S_ord := by ring
    _ ≤ 6 * ENNReal.ofReal (52 * (L₀ : ℝ) ^ 2 * (b - a)) :=
        mul_le_mul_right (lintegral_mengerCurvatureSq_ordered_le hφ) _
    _ = ENNReal.ofReal (312 * (L₀ : ℝ) ^ 2 * (b - a)) := by
        rw [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        ring_nf

end Complex

end
