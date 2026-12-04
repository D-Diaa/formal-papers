module

public import PaperLib.Analysis.Fourier.Summability.Kernels
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import PaperLib.Analysis.Fourier.Summability.Convergence
import PaperLib.Analysis.SpecialFunctions.LogGammaFourier
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-!
# Dirichlet Pointwise Fourier Convergence, Sawtooth Sine Series, and Kummer's Series for `log ∘ Γ`

This module establishes Dirichlet's pointwise Fourier convergence theorem at differentiable points
on `AddCircle (1 : ℝ)`, the pointwise Fourier sine series of the periodic sawtooth wave on `(0, 1)`
and `(0, π)`, and Kummer's pointwise Fourier sine series expansion of `Real.log (Real.Gamma x)`
for `0 < x < 1`.

## Main declarations

* `Real.tendsto_integral_mul_sin_two_mul_add_one_pi`: sine Riemann–Lebesgue lemma on
  `[-1 / 2, 1 / 2]` for integrable complex-valued functions.
* `AddCircle.tendsto_circlePartialSum_of_differentiableAt`: Dirichlet's pointwise Fourier
  convergence theorem on `AddCircle (1 : ℝ)` at points where the `1`-periodic lift is
  differentiable.
* `Real.tendsto_sum_sin_two_pi_mul_div_nat`, `Real.tendsto_sum_sin_two_mul_div_nat`: pointwise
  Fourier sine series of the sawtooth wave on `(0, 1)` and `(0, π)`.
* `Real.tendsto_sum_sin_two_pi_mul_log_div_nat`, `Real.tendsto_kummer_log_Gamma`: Kummer's
  pointwise logarithmic Fourier sine series and expansion of `Real.log (Real.Gamma x)` on `(0, 1)`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Finset Real

/-! ### 1. Sine Riemann–Lebesgue Lemma on `[-1/2, 1/2]` -/

namespace Real

private lemma sin_real_eq_exp_I_sub (θ : ℝ) :
    (Real.sin θ : ℂ) =
      (Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-((θ : ℂ) * Complex.I))) /
        (2 * Complex.I) := by
  have hpos := Complex.exp_ofReal_mul_I θ
  have hneg := Complex.exp_ofReal_mul_I (-θ)
  rw [Complex.ofReal_neg, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, neg_mul] at hneg
  apply mul_right_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  rw [div_mul_cancel₀ _ (mul_ne_zero two_ne_zero Complex.I_ne_zero), hpos, hneg]
  ring

/-- **Sine Riemann–Lebesgue lemma on `[-1 / 2, 1 / 2]`**: for any `g : ℝ → ℂ` integrable on
`[-1 / 2, 1 / 2]`, the oscillatory integrals `∫_{-1/2}^{1/2} sin ((2 N + 1) π t) • g t dt`
converge to `0` as `N → ∞`. -/
theorem tendsto_integral_mul_sin_two_mul_add_one_pi {g : ℝ → ℂ}
    (hg : IntegrableOn g (Set.Icc (-1 / 2) (1 / 2))) :
    Tendsto
      (fun N : ℕ ↦
        ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Real.sin ((2 * (N : ℝ) + 1) * Real.pi * t) • g t)
      atTop (𝓝 0) := by
  let G : ℝ → ℂ := Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) g
  have hG_int : Integrable G := (integrable_indicator_iff measurableSet_Icc).mpr hg
  let ωp : ℕ → ℝ := fun N ↦ (N : ℝ) + 1 / 2
  let ωm : ℕ → ℝ := fun N ↦ -((N : ℝ) + 1 / 2)
  have hωp_top : Tendsto ωp atTop (cocompact ℝ) :=
    (tendsto_atTop_add_const_right atTop (1 / 2 : ℝ) tendsto_natCast_atTop_atTop).mono_right
      atTop_le_cocompact
  have hωm_bot : Tendsto ωm atTop (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right atTop (1 / 2 : ℝ)
      tendsto_natCast_atTop_atTop)).mono_right atBot_le_cocompact
  have hRL_p : Tendsto (fun N : ℕ ↦ ∫ t : ℝ, Real.fourierChar (-(t * ωp N)) • G t) atTop (𝓝 0) :=
    (Real.tendsto_integral_exp_smul_cocompact G).comp hωp_top
  have hRL_m : Tendsto (fun N : ℕ ↦ ∫ t : ℝ, Real.fourierChar (-(t * ωm N)) • G t) atTop (𝓝 0) :=
    (Real.tendsto_integral_exp_smul_cocompact G).comp hωm_bot
  have hcomb :
      Tendsto (fun N : ℕ ↦
        ((2 * Complex.I)⁻¹) *
          ((∫ t : ℝ, Real.fourierChar (-(t * ωm N)) • G t) -
            ∫ t : ℝ, Real.fourierChar (-(t * ωp N)) • G t))
      atTop (𝓝 0) := by
    simpa using (hRL_m.sub hRL_p).const_mul (2 * Complex.I)⁻¹
  refine hcomb.congr fun N ↦ ?_
  have hint_char (ω : ℝ) : Integrable (fun t : ℝ ↦ Real.fourierChar (-(t * ω)) • G t) :=
    hG_int.bdd_smul 1 ((by fun_prop :
      Continuous fun t : ℝ ↦ (Real.fourierChar (-(t * ω)) : ℂ)).aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ (Circle.norm_coe _).le)
  rw [← integral_sub (hint_char (ωm N)) (hint_char (ωp N)), ← integral_const_mul]
  have hind_eq (t : ℝ) :
      (2 * Complex.I)⁻¹ *
          (Real.fourierChar (-(t * ωm N)) • G t - Real.fourierChar (-(t * ωp N)) • G t) =
        Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2))
          (fun s ↦ Real.sin ((2 * (N : ℝ) + 1) * Real.pi * s) • g s) t := by
    by_cases ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
    · rw [Set.indicator_of_mem ht]
      simp only [G, Set.indicator_of_mem ht, Circle.smul_def, Real.fourierChar_apply,
        Complex.real_smul, smul_eq_mul]
      have hm : (2 * Real.pi * -(t * ωm N) : ℝ) = (2 * (N : ℝ) + 1) * Real.pi * t := by
        simp only [ωm]; ring
      have hp : ((2 * Real.pi * -(t * ωp N) : ℝ) : ℂ) * Complex.I =
          -((((2 * (N : ℝ) + 1) * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
        simp only [ωp]; push_cast; ring
      rw [hm, hp, sin_real_eq_exp_I_sub]; ring
    · dsimp only [G]; rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]; simp
  simp_rw [hind_eq]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]

end Real

/-! ### 2. Dirichlet Pointwise Fourier Convergence on `AddCircle (1 : ℝ)` -/

namespace AddCircle

private lemma two_mul_abs_le_abs_sin_pi_mul {t : ℝ} (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    2 * |t| ≤ |Real.sin (Real.pi * t)| := by
  have ht_abs : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  have harg0 : 0 ≤ Real.pi * |t| := mul_nonneg Real.pi_pos.le (abs_nonneg t)
  have harg1 : Real.pi * |t| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos, ht_abs]
  have hj := Real.mul_le_sin harg0 harg1
  have hlhs : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by field_simp [Real.pi_ne_zero]
  have hrhs : Real.sin (Real.pi * |t|) = |Real.sin (Real.pi * t)| := by
    have hnn : 0 ≤ Real.sin (Real.pi * |t|) :=
      Real.sin_nonneg_of_nonneg_of_le_pi harg0 (by linarith [Real.pi_pos])
    rcases le_total 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0] at hnn ⊢; exact (abs_of_nonneg hnn).symm
    · rw [abs_of_nonpos ht0, mul_neg, Real.sin_neg] at hnn ⊢
      rw [← abs_neg, abs_of_nonneg hnn]
  linarith

private lemma sin_pi_mul_ne_zero_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2))
    (ht0 : t ≠ 0) : Real.sin (Real.pi * t) ≠ 0 := by
  intro h
  have := two_mul_abs_le_abs_sin_pi_mul ht
  rw [h, abs_zero] at this
  exact ht0 (abs_eq_zero.mp (by linarith [abs_nonneg t]))

private lemma haarAddCircle_unit_eq_volume :
    (haarAddCircle : Measure (AddCircle (1 : ℝ))) = volume := by
  rw [volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

private lemma integrableOn_lift_Icc_of_haarIntegrable {f : AddCircle (1 : ℝ) → ℂ}
    (hf : Integrable f haarAddCircle) (a : ℝ) :
    IntegrableOn (fun t : ℝ ↦ f (t : AddCircle (1 : ℝ))) (Set.Icc a (a + 1)) := by
  have hvol : Integrable f volume := by rwa [← haarAddCircle_unit_eq_volume]
  have hIoc : IntegrableOn (fun t : ℝ ↦ f (t : AddCircle (1 : ℝ))) (Set.Ioc a (a + 1)) :=
    (AddCircle.measurePreserving_mk 1 a).integrable_comp_of_integrable hvol
  exact hIoc.congr_set_ae Ioc_ae_eq_Icc.symm

private lemma integrableOn_shifted_diff_Icc {f : AddCircle (1 : ℝ) → ℂ}
    (hf : Integrable f haarAddCircle) (x₀ : ℝ) :
    IntegrableOn
      (fun t : ℝ ↦ f (((x₀ - t : ℝ) : AddCircle (1 : ℝ))) - f (x₀ : AddCircle (1 : ℝ)))
      (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
  have hshift : Integrable (fun y : AddCircle (1 : ℝ) ↦ f ((x₀ : AddCircle (1 : ℝ)) - y))
      haarAddCircle :=
    (Measure.measurePreserving_sub_left haarAddCircle (x₀ : AddCircle (1 : ℝ))
      ).integrable_comp_of_integrable hf
  have h1 := (integrableOn_lift_Icc_of_haarIntegrable hshift (-1 / 2)).congr_fun
    (fun t _ ↦ by
      change f ((x₀ : AddCircle (1 : ℝ)) - (t : AddCircle (1 : ℝ))) = _
      rw [← QuotientAddGroup.mk_sub]) measurableSet_Icc
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h1
  exact h1.sub (integrableOn_const (by simp : volume (Set.Icc (-1 / 2 : ℝ) (1 / 2)) ≠ ⊤))

private lemma integrableOn_dirichlet_quotient {f : AddCircle (1 : ℝ) → ℂ}
    (hf : Integrable f haarAddCircle) {x₀ : ℝ}
    (hdiff : DifferentiableAt ℝ (fun s : ℝ ↦ f (s : AddCircle (1 : ℝ))) x₀) :
    IntegrableOn
      (fun t : ℝ ↦ (Real.sin (Real.pi * t))⁻¹ •
        (f (((x₀ - t : ℝ) : AddCircle (1 : ℝ))) - f (x₀ : AddCircle (1 : ℝ))))
      (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
  let g : ℝ → ℂ := fun t ↦ (Real.sin (Real.pi * t))⁻¹ •
    (f (((x₀ - t : ℝ) : AddCircle (1 : ℝ))) - f (x₀ : AddCircle (1 : ℝ)))
  have hd_inner : HasDerivAt (fun t : ℝ ↦ x₀ - t) (-1) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_sub x₀).congr_deriv (by ring)
  have hd_outer : HasDerivAt (fun s : ℝ ↦ f (s : AddCircle (1 : ℝ)))
      (deriv (fun s : ℝ ↦ f (s : AddCircle (1 : ℝ))) x₀) (x₀ - 0) := by
    simpa only [sub_zero] using hdiff.hasDerivAt
  have hd0 : HasDerivAt (fun t : ℝ ↦ f (((x₀ - t : ℝ) : AddCircle (1 : ℝ))))
      ((-1 : ℝ) • deriv (fun s : ℝ ↦ f (s : AddCircle (1 : ℝ))) x₀) 0 :=
    hd_outer.scomp 0 hd_inner
  obtain ⟨C, hC_pos, hO⟩ := hd0.isBigO_sub.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hO
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp hO
  let δ : ℝ := min (1 / 4) (δ₀ / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hδ₀_pos)
  have hδ_half : δ ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
  have hsub_int := integrableOn_shifted_diff_Icc hf x₀
  have hsin_meas : Measurable (fun t : ℝ ↦ (Real.sin (Real.pi * t))⁻¹) := by fun_prop
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))) :=
    hsin_meas.aestronglyMeasurable.smul hsub_int.aestronglyMeasurable
  have hunion : Set.Icc (-1 / 2 : ℝ) (1 / 2) =
      Set.Icc (-δ) δ ∪ (Set.Icc (-1 / 2 : ℝ) (1 / 2) \ Set.Ioo (-δ) δ) := by
    ext t; simp only [mem_Icc, mem_union, Set.mem_sdiff, mem_Ioo]; constructor
    · intro ⟨h1, h2⟩
      by_cases h : -δ ≤ t ∧ t ≤ δ
      · exact Or.inl h
      · exact Or.inr ⟨⟨h1, h2⟩, fun h' ↦ h ⟨h'.1.le, h'.2.le⟩⟩
    · rintro (⟨h1, h2⟩ | ⟨h, _⟩)
      · exact ⟨by linarith, by linarith⟩
      · exact h
  rw [hunion]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_const (by simp : volume (Set.Icc (-δ) δ) ≠ ⊤)
      (C := C / 2)).mono' (hg_meas.mono_set (Icc_subset_Icc (by linarith) (by linarith)))
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ ?_)
    rcases eq_or_ne t 0 with rfl | ht0
    · change ‖(Real.sin (Real.pi * 0))⁻¹ •
        (f (((x₀ - 0 : ℝ) : AddCircle (1 : ℝ))) - f (x₀ : AddCircle (1 : ℝ)))‖ ≤ C / 2
      simp only [mul_zero, Real.sin_zero, inv_zero, sub_zero, sub_self, smul_zero, norm_zero]
      positivity
    · have ht_half : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have ht_dist : dist t 0 < δ₀ := by
        rw [Real.dist_eq, sub_zero]
        exact (abs_le.mpr ht).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₀_pos))
      have hnum : ‖f (((x₀ - t : ℝ) : AddCircle (1 : ℝ))) - f (x₀ : AddCircle (1 : ℝ))‖ ≤
          C * |t| := by
        simpa [sub_zero, Real.norm_eq_abs] using hδ₀ ht_dist
      have hden : 2 * |t| ≤ |Real.sin (Real.pi * t)| := two_mul_abs_le_abs_sin_pi_mul ht_half
      have hpos_t : 0 < |t| := abs_pos.mpr ht0
      have hpos_sin : 0 < |Real.sin (Real.pi * t)| := lt_of_lt_of_le (by positivity) hden
      change ‖(Real.sin (Real.pi * t))⁻¹ •
        (f (((x₀ - t : ℝ) : AddCircle (1 : ℝ))) - f (x₀ : AddCircle (1 : ℝ)))‖ ≤ C / 2
      simp only [norm_smul, norm_inv, Real.norm_eq_abs]
      rw [inv_mul_le_iff₀ hpos_sin]
      calc ‖f (((x₀ - t : ℝ) : AddCircle (1 : ℝ))) - f (x₀ : AddCircle (1 : ℝ))‖
          ≤ C * |t| := hnum
        _ = (2 * |t|) * (C / 2) := by ring
        _ ≤ |Real.sin (Real.pi * t)| * (C / 2) :=
            mul_le_mul_of_nonneg_right hden (by positivity)
  · let S := Set.Icc (-1 / 2 : ℝ) (1 / 2) \ Set.Ioo (-δ) δ
    have hS_meas : MeasurableSet S := measurableSet_Icc.diff measurableSet_Ioo
    refine ((hsub_int.mono_set Set.sdiff_subset).norm.const_mul ((2 * δ)⁻¹)).mono'
      (hg_meas.mono_set Set.sdiff_subset)
      ((ae_restrict_mem hS_meas).mono fun t ⟨ht_Icc, ht_not⟩ ↦ ?_)
    have hδ_abs : δ ≤ |t| := by
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht_not
      rcases ht_not with h | h
      · exact (le_neg.mpr h).trans (neg_le_abs t)
      · exact h.trans (le_abs_self t)
    have hden : 2 * δ ≤ |Real.sin (Real.pi * t)| :=
      (mul_le_mul_of_nonneg_left hδ_abs zero_le_two).trans (two_mul_abs_le_abs_sin_pi_mul ht_Icc)
    change ‖(Real.sin (Real.pi * t))⁻¹ •
      (f (((x₀ - t : ℝ) : AddCircle (1 : ℝ))) - f (x₀ : AddCircle (1 : ℝ)))‖ ≤
        (2 * δ)⁻¹ * ‖f (((x₀ - t : ℝ) : AddCircle (1 : ℝ))) - f (x₀ : AddCircle (1 : ℝ))‖
    simp only [norm_smul, norm_inv, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hden) (norm_nonneg _)

/-- **Dirichlet's pointwise Fourier convergence theorem** on `AddCircle (1 : ℝ)`: if
`f : AddCircle (1 : ℝ) → ℂ` is Haar-integrable and its `1`-periodic lift `t ↦ f t` is real
differentiable at `x₀ : ℝ`, then the symmetric Fourier partial sums
`AddCircle.circlePartialSum N f (x₀ : AddCircle 1)` converge to `f (x₀ : AddCircle 1)` as
`N → ∞`. -/
theorem tendsto_circlePartialSum_of_differentiableAt {f : AddCircle (1 : ℝ) → ℂ}
    (hf : Integrable f haarAddCircle) {x₀ : ℝ}
    (hdiff : DifferentiableAt ℝ (fun t : ℝ ↦ f (t : AddCircle (1 : ℝ))) x₀) :
    Tendsto
      (fun N : ℕ ↦ circlePartialSum (T := 1) N f (x₀ : AddCircle (1 : ℝ)))
      atTop (𝓝 (f (x₀ : AddCircle (1 : ℝ)))) := by
  rw [← tendsto_sub_nhds_zero_iff]
  let g : ℝ → ℂ := fun t ↦ (Real.sin (Real.pi * t))⁻¹ •
    (f (((x₀ - t : ℝ) : AddCircle (1 : ℝ))) - f (x₀ : AddCircle (1 : ℝ)))
  have hg_int : IntegrableOn g (Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
    integrableOn_dirichlet_quotient hf hdiff
  refine (Real.tendsto_integral_mul_sin_two_mul_add_one_pi hg_int).congr fun N ↦ ?_
  have hconv_sub :
      circlePartialSum (T := 1) N f (x₀ : AddCircle (1 : ℝ)) - f (x₀ : AddCircle (1 : ℝ)) =
        ∫ y : AddCircle (1 : ℝ),
          circleDirichletKernel N y •
            (f ((x₀ : AddCircle (1 : ℝ)) - y) - f (x₀ : AddCircle (1 : ℝ))) ∂haarAddCircle := by
    rw [circlePartialSum_eq_circleConv N hf]
    have hconst :
        circleConv (circleDirichletKernel (T := 1) N)
            (fun _ ↦ f (x₀ : AddCircle (1 : ℝ))) (x₀ : AddCircle (1 : ℝ)) =
          f (x₀ : AddCircle (1 : ℝ)) := by
      rw [circleConv_const, integral_circleDirichletKernel, one_smul]
    have hsub := congr_fun (circleConv_sub_right_of_continuous_left
      (continuous_circleDirichletKernel N) hf (integrable_const (f (x₀ : AddCircle (1 : ℝ)))))
      (x₀ : AddCircle (1 : ℝ))
    rw [Pi.sub_apply, hconst, circleConv_apply] at hsub
    exact hsub.symm
  rw [hconv_sub, haarAddCircle_unit_eq_volume,
    ← AddCircle.intervalIntegral_preimage 1 (-1 / 2 : ℝ)
      (fun y : AddCircle (1 : ℝ) ↦
        circleDirichletKernel N y •
          (f ((x₀ : AddCircle (1 : ℝ)) - y) - f (x₀ : AddCircle (1 : ℝ)))),
    show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
  refine intervalIntegral.integral_congr_ae ?_
  have h0_null : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by simp [compl_mem_ae_iff]
  filter_upwards [h0_null] with t ht0 ht_mem
  have ht_ne : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht0
  rw [Set.uIoc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at ht_mem
  have ht_Icc : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := Set.Ioc_subset_Icc_self ht_mem
  have hsin_ne : Real.sin (Real.pi * t / (1 : ℝ)) ≠ 0 := by
    rw [div_one]; exact sin_pi_mul_ne_zero_of_mem_Icc ht_Icc ht_ne
  change Real.sin ((2 * (N : ℝ) + 1) * Real.pi * t) •
      ((Real.sin (Real.pi * t))⁻¹ •
        (f (((x₀ - t : ℝ) : AddCircle (1 : ℝ))) - f (x₀ : AddCircle (1 : ℝ)))) =
    circleDirichletKernel (T := 1) N (t : AddCircle (1 : ℝ)) •
      (f ((x₀ : AddCircle (1 : ℝ)) - (t : AddCircle (1 : ℝ))) - f (x₀ : AddCircle (1 : ℝ)))
  rw [circleDirichletKernel_coe_of_sin_ne_zero (T := 1) N hsin_ne, div_one, div_one,
    ← QuotientAddGroup.mk_sub]
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_inv, smul_eq_mul]
  ring

end AddCircle

/-! ### 3. Pointwise Sawtooth Fourier Sine Series and Kummer's Series for `log ∘ Γ` -/

namespace Real

private lemma intervalIntegrable_ofReal_comp {g : ℝ → ℝ} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun t : ℝ ↦ (g t : ℂ)) volume a b :=
  ⟨Complex.ofRealCLM.integrable_comp hg.1, Complex.ofRealCLM.integrable_comp hg.2⟩

private lemma sum_Icc_neg_to_pos {M : Type*} [AddCommMonoid M] (N : ℕ) (h : ℤ → M) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) N, h k =
      h 0 + ∑ j ∈ Finset.Icc 1 N, (h (j : ℤ) + h (-(j : ℤ))) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hset : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
        insert (-((n + 1 : ℕ) : ℤ)) (insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) n)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hm1 : -((n + 1 : ℕ) : ℤ) ∉ insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) n) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hm2 : ((n + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(n : ℤ)) n := by
      simp only [Finset.mem_Icc]; omega
    have hset_nat : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hn_nat : n + 1 ∉ Finset.Icc 1 n := by simp only [Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert hm1, Finset.sum_insert hm2, ih, hset_nat, Finset.sum_insert hn_nat]
    abel

private lemma fourier_sub_neg_unit (j : ℕ) (x : ℝ) :
    fourier (T := (1 : ℝ)) (j : ℤ) (x : AddCircle (1 : ℝ)) -
        fourier (T := (1 : ℝ)) (-(j : ℤ)) (x : AddCircle (1 : ℝ)) =
      2 * Complex.I * (Real.sin (2 * Real.pi * (j : ℝ) * x) : ℂ) := by
  set θ : ℝ := 2 * Real.pi * (j : ℝ) * x
  rw [fourier_coe_apply, fourier_coe_apply]
  have hp : 2 * (Real.pi : ℂ) * Complex.I * ((j : ℤ) : ℂ) * (x : ℂ) / ((1 : ℝ) : ℂ) =
      (θ : ℂ) * Complex.I := by simp only [θ]; push_cast; ring
  have hm : 2 * (Real.pi : ℂ) * Complex.I * ((-(j : ℤ) : ℤ) : ℂ) * (x : ℂ) / ((1 : ℝ) : ℂ) =
      -((θ : ℂ) * Complex.I) := by simp only [θ]; push_cast; ring
  rw [hp, hm, sin_real_eq_exp_I_sub]
  have hne : 2 * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  field_simp [hne]

private lemma integrable_liftIoc_unit_of_intervalIntegrable {g : ℝ → ℂ}
    (hg : IntervalIntegrable g volume 0 1) :
    Integrable (AddCircle.liftIoc (1 : ℝ) 0 g) AddCircle.haarAddCircle := by
  have hg_Ioc : IntegrableOn g (Set.Ioc 0 (0 + (1 : ℝ))) := by
    rw [zero_add]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hg
  have hmp : MemLp g 1 (volume.restrict (Set.Ioc 0 (0 + (1 : ℝ)))) :=
    memLp_one_iff_integrable.mpr hg_Ioc
  exact memLp_one_iff_integrable.mp hmp.memLp_liftIoc.haarAddCircle

private lemma liftIoc_unit_eventuallyEq_of_mem_Ioo {g : ℝ → ℂ} {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) :
    (fun t : ℝ ↦ AddCircle.liftIoc (1 : ℝ) 0 g (t : AddCircle (1 : ℝ))) =ᶠ[𝓝 x] g := by
  filter_upwards [Ioo_mem_nhds hx0 hx1] with t ht
  exact AddCircle.liftIoc_coe_apply ⟨ht.1, by linarith [ht.2]⟩

private lemma fourierCoeff_odd_liftIoc_unit {g : ℝ → ℝ}
    (hg_int : IntervalIntegrable g volume 0 1)
    (hodd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, g (1 - t) = -g t) (k : ℤ) :
    fourierCoeff
        (AddCircle.liftIoc (1 : ℝ) 0 (fun t : ℝ ↦ if t = 1 then (0 : ℂ) else (g t : ℂ))) k =
      -Complex.I * ((∫ t in (0 : ℝ)..1, Real.sin (2 * Real.pi * (k : ℝ) * t) * g t : ℝ) : ℂ) := by
  let F := AddCircle.liftIoc (1 : ℝ) 0 (fun t : ℝ ↦ if t = 1 then (0 : ℂ) else (g t : ℂ))
  have hcoeff_int :
      fourierCoeff F k =
        ∫ t in (0 : ℝ)..1, fourier (T := (1 : ℝ)) (-k) (t : AddCircle (1 : ℝ)) * (g t : ℂ) := by
    rw [fourierCoeff_eq_intervalIntegral F k 0, zero_add, div_one, one_smul]
    refine intervalIntegral.integral_congr_ae ?_
    have h1_null : ({(1 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by simp [compl_mem_ae_iff]
    filter_upwards [h1_null] with t ht1 ht_mem
    rw [Set.uIoc_of_le zero_le_one] at ht_mem
    have ht_ne : t ≠ 1 := Set.mem_compl_singleton_iff.mp ht1
    change fourier (T := (1 : ℝ)) (-k) (t : AddCircle (1 : ℝ)) *
        AddCircle.liftIoc (1 : ℝ) 0 (fun s : ℝ ↦ if s = 1 then (0 : ℂ) else (g s : ℂ))
          (t : AddCircle (1 : ℝ)) = _
    rw [AddCircle.liftIoc_coe_apply ⟨ht_mem.1, by linarith [ht_mem.2]⟩]
    simp only [ht_ne, ↓reduceIte]
  set ω : ℝ := 2 * Real.pi * (k : ℝ)
  have hcos_zero : ∫ t in (0 : ℝ)..1, Real.cos (ω * t) * g t = 0 := by
    have hcos_sub (t : ℝ) : Real.cos (ω * (1 - t)) = Real.cos (ω * t) := by
      have hper : Real.cos (ω - ω * t) = Real.cos (-(ω * t)) := by
        rw [show ω - ω * t = -(ω * t) + (k : ℝ) * (2 * Real.pi) by simp only [ω]; ring]
        exact Real.cos_add_int_mul_two_pi (-(ω * t)) k
      rw [show ω * (1 - t) = ω - ω * t by ring, hper, Real.cos_neg]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ ↦ Real.cos (ω * t) * g t) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
    simp only [sub_zero, sub_self] at hcomp
    have hae_neg : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 →
        Real.cos (ω * (1 - t)) * g (1 - t) = -(Real.cos (ω * t) * g t) := by
      have h1_null : ({(1 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by simp [compl_mem_ae_iff]
      filter_upwards [h1_null] with t ht1 ht_mem
      rw [Set.uIoc_of_le zero_le_one] at ht_mem
      have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 (Set.mem_compl_singleton_iff.mp ht1)⟩
      rw [hcos_sub t, hodd t ht_oo]; ring
    rw [intervalIntegral.integral_congr_ae hae_neg, intervalIntegral.integral_neg] at hcomp
    linarith
  have hcos_int := intervalIntegrable_ofReal_comp
    (hg_int.continuousOn_mul (by fun_prop : Continuous fun t : ℝ ↦ Real.cos (ω * t)).continuousOn)
  have hsin_int := (intervalIntegrable_ofReal_comp
    (hg_int.continuousOn_mul
      (by fun_prop : Continuous fun t : ℝ ↦ Real.sin (ω * t)).continuousOn)).const_mul Complex.I
  have hpt (t : ℝ) :
      fourier (T := (1 : ℝ)) (-k) (t : AddCircle (1 : ℝ)) * (g t : ℂ) =
        ((Real.cos (ω * t) * g t : ℝ) : ℂ) - Complex.I * ((Real.sin (ω * t) * g t : ℝ) : ℂ) := by
    rw [fourier_coe_apply, show 2 * (Real.pi : ℂ) * Complex.I * ((-k : ℤ) : ℂ) * (t : ℂ) /
        ((1 : ℝ) : ℂ) = ((-(ω * t) : ℝ) : ℂ) * Complex.I by simp only [ω]; push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  change fourierCoeff F k = _
  rw [hcoeff_int]
  simp_rw [hpt]
  rw [intervalIntegral.integral_sub hcos_int hsin_int, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, hcos_zero,
    Complex.ofReal_zero, zero_sub, neg_mul]

private lemma circlePartialSum_odd_liftIoc_unit {g : ℝ → ℝ}
    (hg_int : IntervalIntegrable g volume 0 1)
    (hodd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, g (1 - t) = -g t) (N : ℕ) (x : ℝ) :
    let F := AddCircle.liftIoc (1 : ℝ) 0 (fun t : ℝ ↦ if t = 1 then (0 : ℂ) else (g t : ℂ))
    AddCircle.circlePartialSum (T := 1) N F (x : AddCircle (1 : ℝ)) =
      ((2 * ∑ j ∈ Finset.Icc 1 N,
        Real.sin (2 * Real.pi * (j : ℝ) * x) *
          (∫ t in (0 : ℝ)..1, Real.sin (2 * Real.pi * (j : ℝ) * t) * g t) : ℝ) : ℂ) := by
  intro F
  have hc (k : ℤ) : fourierCoeff F k =
      -Complex.I * ((∫ t in (0 : ℝ)..1, Real.sin (2 * Real.pi * (k : ℝ) * t) * g t : ℝ) : ℂ) :=
    fourierCoeff_odd_liftIoc_unit hg_int hodd k
  rw [AddCircle.circlePartialSum_apply,
    sum_Icc_neg_to_pos N (fun k : ℤ ↦ fourier (T := (1 : ℝ)) k (x : AddCircle (1 : ℝ)) •
      fourierCoeff F k), hc 0]
  simp only [Int.cast_zero, mul_zero, zero_mul, Real.sin_zero, intervalIntegral.integral_zero,
    Complex.ofReal_zero, smul_eq_mul, zero_add]
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hc (j : ℤ), hc (-(j : ℤ))]
  simp only [Int.cast_natCast, Int.cast_neg, mul_neg, neg_mul, Real.sin_neg,
    intervalIntegral.integral_neg, Complex.ofReal_neg, mul_neg, neg_neg]
  set Ij : ℝ := ∫ t in (0 : ℝ)..1, Real.sin (2 * Real.pi * (j : ℝ) * t) * g t
  calc -(fourier (T := (1 : ℝ)) (j : ℤ) (x : AddCircle (1 : ℝ)) * (Complex.I * (Ij : ℂ))) +
        fourier (T := (1 : ℝ)) (-(j : ℤ)) (x : AddCircle (1 : ℝ)) * (Complex.I * (Ij : ℂ))
      = -Complex.I * (fourier (T := (1 : ℝ)) (j : ℤ) (x : AddCircle (1 : ℝ)) -
          fourier (T := (1 : ℝ)) (-(j : ℤ)) (x : AddCircle (1 : ℝ))) * (Ij : ℂ) := by ring
    _ = -Complex.I * (2 * Complex.I * (Real.sin (2 * Real.pi * (j : ℝ) * x) : ℂ)) * (Ij : ℂ) := by
          rw [fourier_sub_neg_unit j x]
    _ = 2 * ↑(Real.sin (2 * Real.pi * (j : ℝ) * x) * Ij) := by
          rw [Complex.ofReal_mul]
          linear_combination -2 * (Real.sin (2 * Real.pi * (j : ℝ) * x) : ℂ) *
            (Ij : ℂ) * Complex.I_sq

private lemma integral_sin_two_pi_mul_sawtooth {j : ℕ} (hj : 1 ≤ j) :
    ∫ t in (0 : ℝ)..1, Real.sin (2 * Real.pi * (j : ℝ) * t) * (1 / 2 - t) =
      1 / (2 * Real.pi * (j : ℝ)) := by
  set ω : ℝ := 2 * Real.pi * (j : ℝ)
  have hω : ω ≠ 0 := by have : 0 < (j : ℝ) := Nat.cast_pos.mpr hj; positivity
  have hsin_ω : Real.sin ω = 0 := by
    rw [show ω = ((2 * j : ℕ) : ℝ) * Real.pi by simp only [ω]; push_cast; ring]
    exact Real.sin_nat_mul_pi (2 * j)
  have hcos_ω : Real.cos ω = 1 := by
    rw [show ω = ((2 * j : ℕ) : ℝ) * Real.pi by simp only [ω]; push_cast; ring,
      Real.cos_nat_mul_pi, pow_mul]
    norm_num
  have hprim (t : ℝ) :
      HasDerivAt
        (fun s : ℝ ↦ (s - 1 / 2) * Real.cos (ω * s) / ω - Real.sin (ω * s) / ω ^ 2)
        (Real.sin (ω * t) * (1 / 2 - t)) t := by
    have hd1 : HasDerivAt (fun s : ℝ ↦ s - 1 / 2) 1 t := (hasDerivAt_id t).sub_const (1 / 2 : ℝ)
    have hdcos : HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t := by
      simpa using ((hasDerivAt_id t).const_mul ω).cos
    have hdsin : HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t := by
      simpa using ((hasDerivAt_id t).const_mul ω).sin
    exact (((hd1.mul hdcos).div_const ω).sub (hdsin.div_const (ω ^ 2))).congr_deriv
      (by field_simp [hω]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hprim t)
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.sin (ω * t) * (1 / 2 - t)).intervalIntegrable 0 1)]
  simp only [mul_one, hcos_ω, hsin_ω, mul_zero, Real.cos_zero, Real.sin_zero]
  field_simp [hω]; ring

private lemma tendsto_odd_sine_series_unit {g h : ℝ → ℝ} {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1)
    (hg_int : IntervalIntegrable g volume 0 1)
    (hodd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, g (1 - t) = -g t)
    (hgh : ∀ t ∈ Set.Ioo (0 : ℝ) 1, g t = h t)
    (hh_diff : DifferentiableAt ℝ h x) :
    Tendsto
      (fun N : ℕ ↦ 2 * ∑ j ∈ Finset.Icc 1 N,
        Real.sin (2 * Real.pi * (j : ℝ) * x) *
          (∫ t in (0 : ℝ)..1, Real.sin (2 * Real.pi * (j : ℝ) * t) * g t))
      atTop (𝓝 (h x)) := by
  let g0 : ℝ → ℂ := fun t ↦ if t = 1 then 0 else (g t : ℂ)
  let F : AddCircle (1 : ℝ) → ℂ := AddCircle.liftIoc (1 : ℝ) 0 g0
  have hg0_int : IntervalIntegrable g0 volume 0 1 := by
    refine (intervalIntegrable_ofReal_comp hg_int).congr_ae ?_
    have h1_null : ({(1 : ℝ)} : Set ℝ)ᶜ ∈ ae (volume.restrict (Set.uIoc (0 : ℝ) 1)) :=
      ae_mono Measure.restrict_le_self (by simp [compl_mem_ae_iff])
    filter_upwards [h1_null] with t ht
    simp [g0, Set.mem_compl_singleton_iff.mp ht]
  have hF_int : Integrable F AddCircle.haarAddCircle :=
    integrable_liftIoc_unit_of_intervalIntegrable hg0_int
  have hF_eq : (fun t : ℝ ↦ F (t : AddCircle (1 : ℝ))) =ᶠ[𝓝 x] fun t : ℝ ↦ (h t : ℂ) := by
    filter_upwards [liftIoc_unit_eventuallyEq_of_mem_Ioo (g := g0) hx0 hx1,
      Ioo_mem_nhds hx0 hx1] with t ht ht_oo
    change AddCircle.liftIoc (1 : ℝ) 0 g0 (t : AddCircle (1 : ℝ)) = (h t : ℂ)
    rw [ht]; simp [g0, ht_oo.2.ne, hgh t ht_oo]
  have hF_diff : DifferentiableAt ℝ (fun t : ℝ ↦ F (t : AddCircle (1 : ℝ))) x :=
    ((Complex.ofRealCLM.differentiableAt.comp x hh_diff) :
      DifferentiableAt ℝ (fun t : ℝ ↦ Complex.ofRealCLM (h t)) x).congr_of_eventuallyEq hF_eq
  have hdir := AddCircle.tendsto_circlePartialSum_of_differentiableAt hF_int hF_diff
  have hFx : F (x : AddCircle (1 : ℝ)) = (h x : ℂ) := hF_eq.self_of_nhds
  rw [hFx] at hdir
  have hre : Tendsto
      (fun N : ℕ ↦ (AddCircle.circlePartialSum (T := 1) N F (x : AddCircle (1 : ℝ))).re)
      atTop (𝓝 (h x)) := by
    change Tendsto (Complex.re ∘ fun N : ℕ ↦
      AddCircle.circlePartialSum (T := 1) N F (x : AddCircle (1 : ℝ))) atTop (𝓝 (h x))
    simpa only [Complex.ofReal_re] using (Complex.continuous_re.tendsto _).comp hdir
  refine hre.congr fun N ↦ ?_
  have hps : AddCircle.circlePartialSum (T := 1) N F (x : AddCircle (1 : ℝ)) = _ :=
    circlePartialSum_odd_liftIoc_unit hg_int hodd N x
  rw [hps, Complex.ofReal_re]

/-- **Pointwise sawtooth Fourier sine series on `(0, 1)`**: for every `x ∈ (0, 1)`,
`∑_{j = 1}^N sin (2 π j x) / j → π (1 / 2 - x)` as `N → ∞`. -/
theorem tendsto_sum_sin_two_pi_mul_div_nat {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.Icc 1 N, Real.sin (2 * Real.pi * (j : ℝ) * x) / (j : ℝ))
      atTop (𝓝 (Real.pi * (1 / 2 - x))) := by
  let g : ℝ → ℝ := fun t ↦ 1 / 2 - t
  have hodd := tendsto_odd_sine_series_unit (g := g) (h := g) hx0 hx1
    ((by fun_prop : Continuous g).intervalIntegrable 0 1)
    (fun t _ ↦ by simp only [g]; ring) (fun _ _ ↦ rfl)
    (differentiableAt_id.const_sub (1 / 2 : ℝ))
  refine (hodd.const_mul Real.pi).congr fun N ↦ ?_
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [g]
  rw [integral_sin_two_pi_mul_sawtooth hj1]
  field_simp [Real.pi_ne_zero, hj_ne]

/-- **Pointwise sawtooth Fourier sine series on `(0, π)`**: for every `α ∈ (0, π)`,
`∑_{j = 1}^N sin (2 j α) / j → π / 2 - α` as `N → ∞`. -/
theorem tendsto_sum_sin_two_mul_div_nat {α : ℝ} (hα0 : 0 < α) (hαpi : α < Real.pi) :
    Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.Icc 1 N, Real.sin (2 * (j : ℝ) * α) / (j : ℝ))
      atTop (𝓝 (Real.pi / 2 - α)) := by
  have h := tendsto_sum_sin_two_pi_mul_div_nat (div_pos hα0 Real.pi_pos)
    ((div_lt_one Real.pi_pos).mpr hαpi)
  rw [show Real.pi * (1 / 2 - α / Real.pi) = Real.pi / 2 - α by field_simp [Real.pi_ne_zero]] at h
  refine h.congr fun N ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show 2 * Real.pi * (j : ℝ) * (α / Real.pi) = 2 * (j : ℝ) * α by field_simp [Real.pi_ne_zero]]

/-- **Kummer's logarithmic Fourier sine series** on `(0, 1)`: for every `x ∈ (0, 1)`,
`∑_{j = 1}^N sin (2 π j x) * log j / j` converges as `N → ∞` to
`π * log (Γ x) - (π / 2) * log (π / sin (π x)) - π * (1 / 2 - x) * (γ + log (2 π))`. -/
theorem tendsto_sum_sin_two_pi_mul_log_div_nat {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Tendsto
      (fun N : ℕ ↦
        ∑ j ∈ Finset.Icc 1 N, Real.sin (2 * Real.pi * (j : ℝ) * x) * Real.log (j : ℝ) / (j : ℝ))
      atTop
      (𝓝 (Real.pi * Real.log (Real.Gamma x) -
        (Real.pi / 2) * Real.log (Real.pi / Real.sin (Real.pi * x)) -
        Real.pi * (1 / 2 - x) * (Real.eulerMascheroniConstant + Real.log (2 * Real.pi)))) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (Real.Gamma t / Real.Gamma (1 - t))
  let h : ℝ → ℝ := fun t ↦ Real.log (Real.Gamma t) - Real.log (Real.Gamma (1 - t))
  have hg_int1 : IntervalIntegrable (fun t : ℝ ↦ Real.log (Real.Gamma (1 - t))) volume 0 1 := by
    have hc := Real.intervalIntegrable_log_Gamma.comp_sub_left 1
    simp only [sub_zero, sub_self] at hc; exact hc.symm
  have hg_int : IntervalIntegrable g volume 0 1 := by
    refine (Real.intervalIntegrable_log_Gamma.sub hg_int1).congr_ae ?_
    have h1_null : ({(1 : ℝ)} : Set ℝ)ᶜ ∈ ae (volume.restrict (Set.uIoc (0 : ℝ) 1)) :=
      ae_mono Measure.restrict_le_self (by simp [compl_mem_ae_iff])
    filter_upwards [h1_null, ae_restrict_mem measurableSet_uIoc] with t ht1 ht_mem
    rw [Set.uIoc_of_le zero_le_one] at ht_mem
    have ht_lt1 : t < 1 := lt_of_le_of_ne ht_mem.2 (Set.mem_compl_singleton_iff.mp ht1)
    exact (Real.log_div (Real.Gamma_pos_of_pos ht_mem.1).ne'
      (Real.Gamma_pos_of_pos (sub_pos.mpr ht_lt1)).ne').symm
  have hgh : ∀ t ∈ Set.Ioo (0 : ℝ) 1, g t = h t := fun t ht ↦
    Real.log_div (Real.Gamma_pos_of_pos ht.1).ne'
      (Real.Gamma_pos_of_pos (sub_pos.mpr ht.2)).ne'
  have hodd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, g (1 - t) = -g t := fun t ht ↦ by
    rw [hgh (1 - t) ⟨sub_pos.mpr ht.2, sub_lt_self 1 ht.1⟩, hgh t ht]
    dsimp only [h]; rw [sub_sub_cancel]; ring
  have hd_log1 : DifferentiableAt ℝ (fun t : ℝ ↦ Real.log (Real.Gamma t)) x :=
    (Real.differentiableAt_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).log
      (Real.Gamma_pos_of_pos hx0).ne'
  have hd_log2 : DifferentiableAt ℝ (fun t : ℝ ↦ Real.log (Real.Gamma (1 - t))) x := by
    have hdG : DifferentiableAt ℝ Real.Gamma (1 - x) :=
      Real.differentiableAt_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    exact (hdG.comp x (differentiableAt_id.const_sub 1)).log
      (Real.Gamma_pos_of_pos (sub_pos.mpr hx1)).ne'
  have hser := tendsto_odd_sine_series_unit hx0 hx1 hg_int hodd hgh (hd_log1.sub hd_log2)
  set C0 : ℝ := Real.eulerMascheroniConstant + Real.log (2 * Real.pi)
  have hps_eq (N : ℕ) :
      (Real.pi / 2) * (2 * ∑ j ∈ Finset.Icc 1 N,
          Real.sin (2 * Real.pi * (j : ℝ) * x) *
            (∫ t in (0 : ℝ)..1, Real.sin (2 * Real.pi * (j : ℝ) * t) * g t)) =
        C0 * (∑ j ∈ Finset.Icc 1 N, Real.sin (2 * Real.pi * (j : ℝ) * x) / (j : ℝ)) +
          ∑ j ∈ Finset.Icc 1 N,
            Real.sin (2 * Real.pi * (j : ℝ) * x) * Real.log (j : ℝ) / (j : ℝ) := by
    rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
    rw [show (∫ t in (0 : ℝ)..1, Real.sin (2 * Real.pi * (j : ℝ) * t) * g t) =
        (Real.eulerMascheroniConstant + Real.log (2 * Real.pi * (j : ℝ))) /
          (Real.pi * (j : ℝ)) from Real.integral_sin_two_pi_mul_log_Gamma_ratio hj1,
      Real.log_mul (by positivity) hj_pos.ne']
    simp only [C0]; field_simp [Real.pi_ne_zero, hj_pos.ne']; ring
  have hrefl :
      (Real.pi / 2) * h x - C0 * (Real.pi * (1 / 2 - x)) =
        Real.pi * Real.log (Real.Gamma x) -
          (Real.pi / 2) * Real.log (Real.pi / Real.sin (Real.pi * x)) -
          Real.pi * (1 / 2 - x) * C0 := by
    have hlog_prod : Real.log (Real.Gamma x) + Real.log (Real.Gamma (1 - x)) =
        Real.log (Real.pi / Real.sin (Real.pi * x)) := by
      rw [← Real.log_mul (Real.Gamma_pos_of_pos hx0).ne'
        (Real.Gamma_pos_of_pos (sub_pos.mpr hx1)).ne', Real.Gamma_mul_Gamma_one_sub]
    dsimp only [h]; linear_combination -(Real.pi / 2) * hlog_prod
  have hlim := ((hser.const_mul (Real.pi / 2)).sub
    ((tendsto_sum_sin_two_pi_mul_div_nat hx0 hx1).const_mul C0))
  rw [hrefl] at hlim
  exact hlim.congr fun N ↦ by linarith [hps_eq N]

/-- **Kummer's pointwise Fourier series expansion** of `Real.log (Real.Gamma x)` for `0 < x < 1`:
`(1 / 2) * log (π / sin (π x)) + (1 / 2 - x) * (γ + log (2 π)) +
  (1 / π) * ∑_{j = 1}^N sin (2 π j x) * log j / j → log (Γ x)` as `N → ∞`. -/
theorem tendsto_kummer_log_Gamma {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Tendsto
      (fun N : ℕ ↦
        (1 / 2 : ℝ) * Real.log (Real.pi / Real.sin (Real.pi * x)) +
          (1 / 2 - x) * (Real.eulerMascheroniConstant + Real.log (2 * Real.pi)) +
          (1 / Real.pi) *
            ∑ j ∈ Finset.Icc 1 N,
              Real.sin (2 * Real.pi * (j : ℝ) * x) * Real.log (j : ℝ) / (j : ℝ))
      atTop (𝓝 (Real.log (Real.Gamma x))) := by
  set A : ℝ := (1 / 2 : ℝ) * Real.log (Real.pi / Real.sin (Real.pi * x)) +
    (1 / 2 - x) * (Real.eulerMascheroniConstant + Real.log (2 * Real.pi))
  have h := ((tendsto_sum_sin_two_pi_mul_log_div_nat hx0 hx1).const_mul (1 / Real.pi)).const_add A
  have hrhs :
      A + (1 / Real.pi) *
          (Real.pi * Real.log (Real.Gamma x) -
            (Real.pi / 2) * Real.log (Real.pi / Real.sin (Real.pi * x)) -
            Real.pi * (1 / 2 - x) * (Real.eulerMascheroniConstant + Real.log (2 * Real.pi))) =
        Real.log (Real.Gamma x) := by
    simp only [A]; field_simp [Real.pi_ne_zero]; ring
  rwa [hrhs] at h

end Real
