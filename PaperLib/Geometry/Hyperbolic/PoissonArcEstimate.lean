module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Hyperbolic Poisson Kernel Arc Estimates and Displacement Inequalities

This module develops reusable measure-comparison, hyperbolic Poisson kernel integration, and
trigonometric-hyperbolic displacement inequalities in dimensions $2$ and $3$:

- A finite-measure comparison principle
  (`PaperLib.HyperbolicConformal.integral_le_integral_of_le_measure`) comparing the integral of a
  nonnegative integrable function against a dominated measure to its integral over a superlevel
  set of larger total mass.
- The 2D hyperbolic Poisson kernel `PaperLib.HyperbolicConformal.poissonKernel2D` on $[0, \pi]$,
  its exact antiderivative, arc integral, and normalization, together with the single-generator
  tangent and logarithmic arc estimates and the paired-mass $\arccos(\tanh(h/2))$ bound.
- Hyperbolic-trigonometric equivalences for $\arccos(\tanh(d/2))$, the Fuchsian-vs-Kleinian
  comparison, and the Buser and Yamada algebraic equivalences.
- The 3D spherical-cap Poisson integral
  `PaperLib.HyperbolicConformal.integral_poissonKernel3D_cap` and the $\log(2k - 1)$ algebraic
  displacement core.

## Main declarations

- `PaperLib.HyperbolicConformal.integral_le_integral_of_le_measure`: measure comparison
  inequality for nonnegative integrable functions separated by a measurable set.
- `PaperLib.HyperbolicConformal.poissonKernel2D`,
  `PaperLib.HyperbolicConformal.poissonKernel2D_def`,
  `PaperLib.HyperbolicConformal.poissonKernel2D_pos`,
  `PaperLib.HyperbolicConformal.poissonKernel2D_zero`,
  `PaperLib.HyperbolicConformal.poissonKernel2D_neg_angle`,
  `PaperLib.HyperbolicConformal.continuous_poissonKernel2D`,
  `PaperLib.HyperbolicConformal.antitoneOn_poissonKernel2D`,
  `PaperLib.HyperbolicConformal.hasDerivAt_two_mul_arctan_exp_mul_tan_half`,
  `PaperLib.HyperbolicConformal.integral_poissonKernel2D_arc`,
  `PaperLib.HyperbolicConformal.integral_poissonKernel2D_pi`: 2D hyperbolic Poisson kernel and
  exact arc integration.
- `PaperLib.HyperbolicConformal.tan_le_exp_mul_tan_of_le_arc_integral`,
  `PaperLib.HyperbolicConformal.log_tan_div_tan_le_of_le_arc_integral`,
  `PaperLib.HyperbolicConformal.arccos_tanh_half_le_of_tan_bound`: single-generator arc estimate
  and paired-mass bound.
- `PaperLib.HyperbolicConformal.tanh_half_eq_exp_sub_div_add`,
  `PaperLib.HyperbolicConformal.exp_eq_of_arccos_tanh_half`,
  `PaperLib.HyperbolicConformal.eq_log_of_arccos_tanh_half`,
  `PaperLib.HyperbolicConformal.strictAnti_arccos_tanh_half`,
  `PaperLib.HyperbolicConformal.strictAntiOn_arccos_tanh_half`,
  `PaperLib.HyperbolicConformal.antitoneOn_arccos_tanh_half`,
  `PaperLib.HyperbolicConformal.exists_displacement_ge_of_sum_arccos_tanh_le`,
  `PaperLib.HyperbolicConformal.inv_one_add_exp_eq_half_one_sub_cos`,
  `PaperLib.HyperbolicConformal.sum_inv_one_add_exp_le_half_iff`,
  `PaperLib.HyperbolicConformal.sum_inv_one_add_exp_le_half_of_sum_arccos_tanh_le`,
  `PaperLib.HyperbolicConformal.pi_div_two_lt_mul_arccos_one_sub_inv`,
  `PaperLib.HyperbolicConformal.log_two_mul_sub_one_lt_fuchsian_bound`,
  `PaperLib.HyperbolicConformal.arccos_tanh_half_add_le_pi_div_two_iff`,
  `PaperLib.HyperbolicConformal.arccos_tanh_half_log_three_add_two_sqrt_two`,
  `PaperLib.HyperbolicConformal.arccos_tanh_half_le_pi_div_four_iff`: hyperbolic-trigonometric
  identities, strict dominance over the 3D Kleinian bound, and Buser/Yamada equivalences.
- `PaperLib.HyperbolicConformal.integral_poissonKernel3D_cap`,
  `PaperLib.HyperbolicConformal.sum_inv_one_add_exp_le_half_of_cap_bounds`,
  `PaperLib.HyperbolicConformal.exists_ge_log_two_mul_sub_one_of_sum_inv_one_add_exp_le`: 3D
  spherical-cap Poisson integral and the $\log(2k - 1)$ displacement core.

## References

* M. Culler and P. B. Shalen, *Paradoxical decompositions, 2-generator Kleinian groups, and
  volumes of hyperbolic 3-manifolds*, Journal of the American Mathematical Society 5 (1992),
  231–288. DOI: `10.1090/S0894-0347-1992-1135928-4`.
* J. W. Anderson, R. D. Canary, M. Culler, and P. B. Shalen, *Free Kleinian groups and volumes
  of hyperbolic 3-manifolds*, Journal of the London Mathematical Society 54 (1996), 541–556.
* I. Agol, M. Culler, and P. B. Shalen, *Dehn surgery, homology and hyperbolic volume*, Algebraic
  & Geometric Topology 6 (2006), 2297–2312. DOI: `10.2140/agt.2006.6.2297`.
* P. J. Nicholls, *The Ergodic Theory of Discrete Groups*, London Mathematical Society Lecture
  Note Series 143, Cambridge University Press, 1989. DOI: `10.1017/CBO9780511600678`.
* G. He, *The log(2k-1) theorem for Fuchsian groups*, arXiv:1706.09069 (2017).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace PaperLib.HyperbolicConformal

/-! ### Measure comparison -/

/-- **Measure comparison lemma**: if `μ₀ ≤ μ` with `μ` finite, `C` is a measurable set satisfying
`μ₀ Set.univ ≤ μ C`, and `f : X → ℝ` is nonnegative and `μ`-integrable with `f y ≤ f x` for all
`x ∈ C` and `y ∈ Cᶜ`, then `∫ x, f x ∂μ₀ ≤ ∫ x, f x ∂(μ.restrict C)`. -/
theorem integral_le_integral_of_le_measure {X : Type*} [MeasurableSpace X]
    {μ₀ μ : Measure X} [IsFiniteMeasure μ] (hμ : μ₀ ≤ μ)
    {C : Set X} (hC : MeasurableSet C) (hC_ge : μ₀ Set.univ ≤ μ C)
    {f : X → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f μ)
    (hf_sep : ∀ x ∈ C, ∀ y ∈ Cᶜ, f y ≤ f x) :
    ∫ x, f x ∂μ₀ ≤ ∫ x, f x ∂(μ.restrict C) := by
  rcases C.eq_empty_or_nonempty with rfl | hC_ne
  · have hμ₀_zero : μ₀ = 0 :=
      Measure.measure_univ_eq_zero.mp (le_zero_iff.mp (by simpa using hC_ge))
    simp [hμ₀_zero]
  · have hμ₀_fin : IsFiniteMeasure μ₀ := isFiniteMeasure_of_le μ hμ
    have hf_int₀ : Integrable f μ₀ := hf_int.mono_measure hμ
    let m : ℝ := sInf (f '' C)
    have hBdd : BddBelow (f '' C) := ⟨0, by rintro _ ⟨x, _, rfl⟩; exact hf_nn x⟩
    have hm_nn : 0 ≤ m := le_csInf (hC_ne.image f) (by rintro _ ⟨x, _, rfl⟩; exact hf_nn x)
    have hm_le : ∀ x ∈ C, m ≤ f x := fun x hx ↦ csInf_le hBdd ⟨x, hx, rfl⟩
    have hle_m : ∀ y ∈ Cᶜ, f y ≤ m := fun y hy ↦
      le_csInf (hC_ne.image f) (by rintro _ ⟨x, hx, hfx⟩; exact hfx ▸ hf_sep x hx y hy)
    have hsplit : ∫ x, f x ∂μ₀ = ∫ x in C, f x ∂μ₀ + ∫ x in Cᶜ, f x ∂μ₀ :=
      (integral_add_compl hC hf_int₀).symm
    have hcompl : ∫ x in Cᶜ, f x ∂μ₀ ≤ (μ₀ Cᶜ).toReal * m := by
      calc ∫ x in Cᶜ, f x ∂μ₀
          ≤ ∫ _ in Cᶜ, m ∂μ₀ :=
            integral_mono_ae hf_int₀.restrict (integrable_const m)
              (ae_restrict_of_forall_mem hC.compl hle_m)
        _ = (μ₀ Cᶜ).toReal * m := by simp [integral_const, smul_eq_mul, Measure.real_def]
    have hsub_le : ∫ x in C, (f x - m) ∂μ₀ ≤ ∫ x in C, (f x - m) ∂μ :=
      integral_mono_measure (Measure.restrict_mono Subset.rfl hμ)
        (ae_restrict_of_forall_mem hC (fun x hx ↦ sub_nonneg.mpr (hm_le x hx)))
        (hf_int.restrict.sub (integrable_const m))
    rw [integral_sub hf_int₀.restrict (integrable_const m),
      integral_sub hf_int.restrict (integrable_const m)] at hsub_le
    simp only [integral_const, smul_eq_mul, Measure.real_def,
      Measure.restrict_apply_univ] at hsub_le
    have hmeas_sum : μ₀ C + μ₀ Cᶜ ≤ μ C := by rwa [measure_add_measure_compl hC]
    have hreal_sum : (μ₀ C).toReal + (μ₀ Cᶜ).toReal ≤ (μ C).toReal := by
      rw [← ENNReal.toReal_add (measure_ne_top μ₀ C) (measure_ne_top μ₀ Cᶜ)]
      exact ENNReal.toReal_mono (measure_ne_top μ C) hmeas_sum
    have hm_mul : (μ₀ Cᶜ).toReal * m ≤ ((μ C).toReal - (μ₀ C).toReal) * m :=
      mul_le_mul_of_nonneg_right (by linarith) hm_nn
    linarith

/-! ### 2D hyperbolic Poisson kernel and exact arc integral -/

/-- The 2D hyperbolic Poisson kernel `P_h(φ) = (cosh h - sinh h * cos φ)⁻¹`. -/
noncomputable def poissonKernel2D (h φ : ℝ) : ℝ :=
  (Real.cosh h - Real.sinh h * Real.cos φ)⁻¹

/-- Definitional formula for `poissonKernel2D`. -/
lemma poissonKernel2D_def (h φ : ℝ) :
    poissonKernel2D h φ = (Real.cosh h - Real.sinh h * Real.cos φ)⁻¹ := by
  rfl

private lemma cosh_sub_sinh_mul_cos_eq (h φ : ℝ) :
    Real.cosh h - Real.sinh h * Real.cos φ =
      Real.exp (-h) * Real.cos (φ / 2) ^ 2 + Real.exp h * Real.sin (φ / 2) ^ 2 := by
  have hcos : Real.cos φ = Real.cos (φ / 2) ^ 2 - Real.sin (φ / 2) ^ 2 := by
    have := Real.cos_two_mul' (φ / 2)
    rwa [show 2 * (φ / 2) = φ by ring] at this
  have h1 : Real.cos (φ / 2) ^ 2 + Real.sin (φ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (φ / 2)
  rw [hcos, Real.cosh_eq, Real.sinh_eq]
  linear_combination -(Real.exp h + Real.exp (-h)) / 2 * h1

private lemma cosh_sub_sinh_mul_cos_pos (h φ : ℝ) :
    0 < Real.cosh h - Real.sinh h * Real.cos φ := by
  rw [cosh_sub_sinh_mul_cos_eq]
  have h1 : Real.cos (φ / 2) ^ 2 + Real.sin (φ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (φ / 2)
  by_cases hcz : Real.cos (φ / 2) ^ 2 = 0
  · have hsz : Real.sin (φ / 2) ^ 2 = 1 := by linarith
    rw [hcz, hsz]; positivity
  · have hcp : 0 < Real.cos (φ / 2) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hcz)
    have h2 : 0 ≤ Real.exp h * Real.sin (φ / 2) ^ 2 := by positivity
    linarith [mul_pos (Real.exp_pos (-h)) hcp]

/-- The 2D hyperbolic Poisson kernel is strictly positive everywhere. -/
theorem poissonKernel2D_pos (h φ : ℝ) : 0 < poissonKernel2D h φ :=
  inv_pos.mpr (cosh_sub_sinh_mul_cos_pos h φ)

/-- At `h = 0`, the 2D hyperbolic Poisson kernel is identically `1`. -/
@[simp, grind =]
theorem poissonKernel2D_zero (φ : ℝ) : poissonKernel2D 0 φ = 1 := by
  simp [poissonKernel2D_def]

/-- Evenness of the 2D hyperbolic Poisson kernel in the angle variable. -/
@[simp, grind =]
theorem poissonKernel2D_neg_angle (h φ : ℝ) : poissonKernel2D h (-φ) = poissonKernel2D h φ := by
  simp [poissonKernel2D_def]

/-- Continuity of the 2D hyperbolic Poisson kernel in the angle variable. -/
theorem continuous_poissonKernel2D (h : ℝ) : Continuous (poissonKernel2D h) := by
  unfold poissonKernel2D
  exact (continuous_const.sub (continuous_const.mul Real.continuous_cos)).inv₀
    (fun φ ↦ (cosh_sub_sinh_mul_cos_pos h φ).ne')

/-- For `0 ≤ h`, `poissonKernel2D h` is antitone on `[0, π]`. -/
theorem antitoneOn_poissonKernel2D {h : ℝ} (hh : 0 ≤ h) :
    AntitoneOn (poissonKernel2D h) (Icc 0 Real.pi) := by
  intro φ₁ hφ₁ φ₂ hφ₂ hle
  rw [poissonKernel2D_def, poissonKernel2D_def]
  apply inv_anti₀ (cosh_sub_sinh_mul_cos_pos h φ₁)
  have hcos : Real.cos φ₂ ≤ Real.cos φ₁ := Real.strictAntiOn_cos.antitoneOn hφ₁ hφ₂ hle
  have hsinh : 0 ≤ Real.sinh h := Real.sinh_nonneg_iff.mpr hh
  nlinarith

/-- Exact antiderivative of the 2D hyperbolic Poisson kernel on `(-π, π)`. -/
theorem hasDerivAt_two_mul_arctan_exp_mul_tan_half (h : ℝ) {φ : ℝ}
    (hφ : φ ∈ Ioo (-Real.pi) Real.pi) :
    HasDerivAt (fun t ↦ 2 * Real.arctan (Real.exp h * Real.tan (t / 2)))
      (poissonKernel2D h φ) φ := by
  have hhalf : φ / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  have hcos_ne : Real.cos (φ / 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo hhalf).ne'
  have h1 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) φ := by
    simpa using (hasDerivAt_id φ).div_const 2
  have h2 := (Real.hasDerivAt_tan hcos_ne).comp φ h1
  have h3 := h2.const_mul (Real.exp h)
  have h4 := (Real.hasDerivAt_arctan _).comp φ h3
  have h5 := h4.const_mul 2
  simp only [Function.comp_def] at h5
  convert h5 using 1
  rw [poissonKernel2D_def, cosh_sub_sinh_mul_cos_eq, Real.tan_eq_sin_div_cos]
  have hden_pos : 0 < Real.exp (-h) * Real.cos (φ / 2) ^ 2 + Real.exp h * Real.sin (φ / 2) ^ 2 := by
    rw [← cosh_sub_sinh_mul_cos_eq]; exact cosh_sub_sinh_mul_cos_pos h φ
  have hden2 : 0 < 1 + (Real.exp h * (Real.sin (φ / 2) / Real.cos (φ / 2))) ^ 2 := by positivity
  have hexp : Real.exp h * Real.exp (-h) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  field_simp [hden_pos.ne', hden2.ne', hcos_ne]
  calc Real.cos (φ / 2) ^ 2 + Real.exp h ^ 2 * Real.sin (φ / 2) ^ 2
      = Real.exp h * Real.exp (-h) * Real.cos (φ / 2) ^ 2 +
          Real.exp h ^ 2 * Real.sin (φ / 2) ^ 2 := by rw [hexp, one_mul]
    _ = Real.exp h * (Real.exp (-h) * Real.cos (φ / 2) ^ 2 +
          Real.exp h * Real.sin (φ / 2) ^ 2) := by ring

/-- Exact normalized arc integral of the 2D hyperbolic Poisson kernel over `[0, π * a]`
for `0 ≤ a < 1`. -/
theorem integral_poissonKernel2D_arc (h : ℝ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    (1 / Real.pi) * ∫ φ in (0 : ℝ)..(Real.pi * a), poissonKernel2D h φ =
      (2 / Real.pi) * Real.arctan (Real.exp h * Real.tan (Real.pi * a / 2)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hderiv : ∀ φ ∈ uIcc (0 : ℝ) (Real.pi * a),
      HasDerivAt (fun t ↦ 2 * Real.arctan (Real.exp h * Real.tan (t / 2)))
        (poissonKernel2D h φ) φ := by
    intro φ hφ
    rw [uIcc_of_le (mul_nonneg hpi.le ha0)] at hφ
    exact hasDerivAt_two_mul_arctan_exp_mul_tan_half h ⟨by linarith [hφ.1], by nlinarith [hφ.2]⟩
  have hint : IntervalIntegrable (poissonKernel2D h) volume 0 (Real.pi * a) :=
    (continuous_poissonKernel2D h).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [zero_div, Real.tan_zero, mul_zero, Real.arctan_zero, sub_zero]
  ring

/-- Normalization of the 2D hyperbolic Poisson kernel on `[0, π]`. -/
theorem integral_poissonKernel2D_pi (h : ℝ) :
    (1 / Real.pi) * ∫ φ in (0 : ℝ)..Real.pi, poissonKernel2D h φ = 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcont : Continuous (fun b : ℝ ↦
      (1 / Real.pi) * ∫ φ in (0 : ℝ)..(Real.pi * b), poissonKernel2D h φ) := by
    have hprim := intervalIntegral.continuous_primitive (μ := volume)
      (fun a b ↦ (continuous_poissonKernel2D h).intervalIntegrable a b) 0
    exact continuous_const.mul (hprim.comp (continuous_const.mul continuous_id))
  have hlhs : Tendsto (fun a : ℝ ↦
      (1 / Real.pi) * ∫ φ in (0 : ℝ)..(Real.pi * a), poissonKernel2D h φ)
      (𝓝[<] (1 : ℝ)) (𝓝 ((1 / Real.pi) * ∫ φ in (0 : ℝ)..Real.pi, poissonKernel2D h φ)) := by
    simpa [mul_one] using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  have hrhs_arg : Tendsto (fun a : ℝ ↦ Real.pi * a / 2) (𝓝[<] (1 : ℝ))
      (𝓝[<] (Real.pi / 2)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun a : ℝ ↦ Real.pi * a / 2) := by fun_prop
      simpa [mul_one] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with a ha
      change Real.pi * a / 2 < Real.pi / 2
      nlinarith [Set.mem_Iio.mp ha]
  have hrhs_tan : Tendsto (fun a : ℝ ↦ Real.exp h * Real.tan (Real.pi * a / 2))
      (𝓝[<] (1 : ℝ)) atTop :=
    (Real.tendsto_tan_pi_div_two.comp hrhs_arg).const_mul_atTop (Real.exp_pos h)
  have hrhs : Tendsto (fun a : ℝ ↦
      (2 / Real.pi) * Real.arctan (Real.exp h * Real.tan (Real.pi * a / 2)))
      (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    have h1 := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      hrhs_tan).const_mul (2 / Real.pi)
    have hval : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [hpi.ne']
    rwa [hval] at h1
  have heq : (fun a : ℝ ↦ (1 / Real.pi) * ∫ φ in (0 : ℝ)..(Real.pi * a), poissonKernel2D h φ)
      =ᶠ[𝓝[<] (1 : ℝ)]
      (fun a : ℝ ↦ (2 / Real.pi) * Real.arctan (Real.exp h * Real.tan (Real.pi * a / 2))) := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with a ha
    exact integral_poissonKernel2D_arc h ha.1.le ha.2
  exact tendsto_nhds_unique (hlhs.congr' heq) hrhs

/-! ### Single-generator arc estimate and paired-mass bound -/

/-- If `b ≥ 0` is bounded above by the normalized Poisson arc integral over `[0, π * a]`
(with `0 ≤ a < 1`), then `b < 1` and `tan (b * π / 2) ≤ exp h * tan (a * π / 2)`. -/
theorem tan_le_exp_mul_tan_of_le_arc_integral {h a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hb0 : 0 ≤ b)
    (hle : b ≤ (1 / Real.pi) * ∫ φ in (0 : ℝ)..(Real.pi * a), poissonKernel2D h φ) :
    b < 1 ∧ Real.tan (b * Real.pi / 2) ≤ Real.exp h * Real.tan (a * Real.pi / 2) := by
  rw [integral_poissonKernel2D_arc h ha0 ha1] at hle
  have hpi : 0 < Real.pi := Real.pi_pos
  have harctan_lt : Real.arctan (Real.exp h * Real.tan (Real.pi * a / 2)) < Real.pi / 2 :=
    Real.arctan_lt_pi_div_two _
  have hb1 : b < 1 := by
    have hlt : (2 / Real.pi) * Real.arctan (Real.exp h * Real.tan (Real.pi * a / 2)) < 1 := by
      calc (2 / Real.pi) * Real.arctan (Real.exp h * Real.tan (Real.pi * a / 2))
          < (2 / Real.pi) * (Real.pi / 2) := mul_lt_mul_of_pos_left harctan_lt (by positivity)
        _ = 1 := by field_simp [hpi.ne']
    linarith
  refine ⟨hb1, ?_⟩
  have hle' : b * Real.pi / 2 ≤ Real.arctan (Real.exp h * Real.tan (Real.pi * a / 2)) := by
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ Real.pi / 2)
    have hsimp : Real.pi / 2 * ((2 / Real.pi) *
        Real.arctan (Real.exp h * Real.tan (Real.pi * a / 2))) =
        Real.arctan (Real.exp h * Real.tan (Real.pi * a / 2)) := by field_simp [hpi.ne']
    linarith
  have htan := Real.strictMonoOn_tan.monotoneOn
    ⟨by nlinarith, by nlinarith⟩ ⟨Real.neg_pi_div_two_lt_arctan _, harctan_lt⟩ hle'
  rwa [Real.tan_arctan, mul_comm Real.pi a] at htan

/-- Logarithmic form of the single-generator Poisson arc estimate. -/
theorem log_tan_div_tan_le_of_le_arc_integral {h a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b)
    (hle : b ≤ (1 / Real.pi) * ∫ φ in (0 : ℝ)..(Real.pi * a), poissonKernel2D h φ) :
    Real.log (Real.tan (b * Real.pi / 2) / Real.tan (a * Real.pi / 2)) ≤ h := by
  have ⟨hb1, htan⟩ := tan_le_exp_mul_tan_of_le_arc_integral ha0.le ha1 hb0.le hle
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha_tan_pos : 0 < Real.tan (a * Real.pi / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by nlinarith)
  have hb_tan_pos : 0 < Real.tan (b * Real.pi / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by nlinarith)
  rw [Real.log_le_iff_le_exp (div_pos hb_tan_pos ha_tan_pos)]
  exact (div_le_iff₀ ha_tan_pos).mpr htan

/-- Exponential-fraction formula `tanh (d / 2) = (exp d - 1) / (exp d + 1)`. -/
theorem tanh_half_eq_exp_sub_div_add (d : ℝ) :
    Real.tanh (d / 2) = (Real.exp d - 1) / (Real.exp d + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have h1 : Real.exp (d / 2) * Real.exp (d / 2) = Real.exp d := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (d / 2) * Real.exp (-(d / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hpos1 : 0 < Real.exp (d / 2) + Real.exp (-(d / 2)) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hpos2 : 0 < Real.exp d + 1 := by positivity
  field_simp [hpos1.ne', hpos2.ne']
  apply mul_left_cancel₀ (Real.exp_pos (d / 2)).ne'
  linear_combination (Real.exp d + 1) * (h1 - h2) - (Real.exp d - 1) * (h1 + h2)

/-- Paired-mass hyperbolic displacement bound: if `0 ≤ h`, `0 < α`, `0 < β`, and
`tan ((1 - β) * π / 2) ≤ exp h * tan (α * π / 2)`, then
`arccos (tanh (h / 2)) ≤ π * ((α + β) / 2)`. -/
theorem arccos_tanh_half_le_of_tan_bound {h α β : ℝ} (hh : 0 ≤ h) (hα : 0 < α) (hβ : 0 < β)
    (htan : Real.tan ((1 - β) * Real.pi / 2) ≤ Real.exp h * Real.tan (α * Real.pi / 2)) :
    Real.arccos (Real.tanh (h / 2)) ≤ Real.pi * ((α + β) / 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  by_cases hsum : 1 ≤ α + β
  · have harccos : Real.arccos (Real.tanh (h / 2)) ≤ Real.pi / 2 := by
      rw [← Real.arccos_zero]
      exact Real.arccos_le_arccos (Real.tanh_nonneg (by linarith))
    nlinarith
  · push Not at hsum
    set p : ℝ := (α + β) / 2
    have hp0 : 0 < p := by positivity
    have hp1 : p < 1 / 2 := by simp only [p]; linarith
    have hsinα : 0 < Real.sin (α * Real.pi / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
    have hsinβ : 0 < Real.sin (β * Real.pi / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
    have hcosα : 0 < Real.cos (α * Real.pi / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
    have htan_sub : Real.tan ((1 - β) * Real.pi / 2) =
        Real.cos (β * Real.pi / 2) / Real.sin (β * Real.pi / 2) := by
      rw [show (1 - β) * Real.pi / 2 = Real.pi / 2 - β * Real.pi / 2 by ring,
        Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
    have hexp_ge : Real.cos (Real.pi * p) /
        (Real.sin (β * Real.pi / 2) * Real.sin (α * Real.pi / 2)) + 1 ≤ Real.exp h := by
      rw [htan_sub, Real.tan_eq_sin_div_cos] at htan
      have hdiv : Real.cos (β * Real.pi / 2) * Real.cos (α * Real.pi / 2) /
          (Real.sin (β * Real.pi / 2) * Real.sin (α * Real.pi / 2)) ≤ Real.exp h := by
        rw [div_le_iff₀ (mul_pos hsinβ hsinα)]
        have h2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hsinβ).mp htan) hcosα.le
        have h3 : Real.exp h * (Real.sin (α * Real.pi / 2) / Real.cos (α * Real.pi / 2)) *
            Real.sin (β * Real.pi / 2) * Real.cos (α * Real.pi / 2) =
            Real.exp h * (Real.sin (β * Real.pi / 2) * Real.sin (α * Real.pi / 2)) := by
          field_simp [hcosα.ne']
        linarith
      have hcos_add : Real.cos (Real.pi * p) =
          Real.cos (β * Real.pi / 2) * Real.cos (α * Real.pi / 2) -
            Real.sin (β * Real.pi / 2) * Real.sin (α * Real.pi / 2) := by
        rw [show Real.pi * p = β * Real.pi / 2 + α * Real.pi / 2 by simp [p]; ring,
          Real.cos_add]
      rw [hcos_add, div_add_one (mul_ne_zero hsinβ.ne' hsinα.ne'), sub_add_cancel]
      exact hdiv
    have hprod_le : Real.sin (β * Real.pi / 2) * Real.sin (α * Real.pi / 2) ≤
        (1 - Real.cos (Real.pi * p)) / 2 := by
      have hdiff : Real.cos (β * Real.pi / 2 - α * Real.pi / 2) -
          Real.cos (β * Real.pi / 2 + α * Real.pi / 2) =
          2 * (Real.sin (β * Real.pi / 2) * Real.sin (α * Real.pi / 2)) := by
        rw [Real.cos_sub, Real.cos_add]; ring
      rw [show β * Real.pi / 2 + α * Real.pi / 2 = Real.pi * p by simp [p]; ring] at hdiff
      linarith [Real.cos_le_one (β * Real.pi / 2 - α * Real.pi / 2)]
    have hcos_p_pos : 0 < Real.cos (Real.pi * p) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
    have hcos_p_lt : Real.cos (Real.pi * p) < 1 := by
      simpa using Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le)
        ⟨by positivity, by nlinarith⟩ (by positivity : (0 : ℝ) < Real.pi * p)
    have h1mc_pos : 0 < 1 - Real.cos (Real.pi * p) := by linarith
    have hfrac_ge : 2 * Real.cos (Real.pi * p) / (1 - Real.cos (Real.pi * p)) ≤
        Real.cos (Real.pi * p) / (Real.sin (β * Real.pi / 2) * Real.sin (α * Real.pi / 2)) := by
      rw [div_le_div_iff₀ h1mc_pos (mul_pos hsinβ hsinα)]; nlinarith
    have hexp_add_ge : 2 / (1 - Real.cos (Real.pi * p)) ≤ Real.exp h + 1 := by
      have heq : 2 * Real.cos (Real.pi * p) / (1 - Real.cos (Real.pi * p)) + 2 =
          2 / (1 - Real.cos (Real.pi * p)) := by field_simp [h1mc_pos.ne']; ring
      linarith
    have hcos_le_tanh : Real.cos (Real.pi * p) ≤ Real.tanh (h / 2) := by
      rw [tanh_half_eq_exp_sub_div_add, le_div_iff₀ (by positivity)]
      have hmul := (div_le_iff₀ h1mc_pos).mp hexp_add_ge
      nlinarith
    have harccos := Real.arccos_le_arccos hcos_le_tanh
    rwa [Real.arccos_cos (by positivity) (by nlinarith)] at harccos

/-! ### Hyperbolic-trigonometric equivalences and comparison with the 3D bound -/

/-- Recovers `exp d` from `cos (arccos (tanh (d / 2)))`. -/
theorem exp_eq_of_arccos_tanh_half (d : ℝ) :
    Real.exp d = (1 + Real.cos (Real.arccos (Real.tanh (d / 2)))) /
      (1 - Real.cos (Real.arccos (Real.tanh (d / 2)))) := by
  rw [Real.cos_arccos (Real.neg_one_lt_tanh _).le (Real.tanh_lt_one _).le,
    tanh_half_eq_exp_sub_div_add]
  have hpos : 0 < Real.exp d + 1 := by positivity
  field_simp [hpos.ne']; ring

/-- Recovers `d` logarithmically from `cos (arccos (tanh (d / 2)))`. -/
theorem eq_log_of_arccos_tanh_half (d : ℝ) :
    d = Real.log ((1 + Real.cos (Real.arccos (Real.tanh (d / 2)))) /
      (1 - Real.cos (Real.arccos (Real.tanh (d / 2))))) := by
  rw [← exp_eq_of_arccos_tanh_half d, Real.log_exp]

/-- The map `d ↦ arccos (tanh (d / 2))` is strictly antitone on `ℝ`. -/
theorem strictAnti_arccos_tanh_half : StrictAnti (fun d ↦ Real.arccos (Real.tanh (d / 2))) := by
  intro a b hab
  exact Real.strictAntiOn_arccos ⟨(Real.neg_one_lt_tanh _).le, (Real.tanh_lt_one _).le⟩
    ⟨(Real.neg_one_lt_tanh _).le, (Real.tanh_lt_one _).le⟩ (Real.tanh_strictMono (by linarith))

/-- The map `d ↦ arccos (tanh (d / 2))` is strictly antitone on `[0, ∞)`. -/
theorem strictAntiOn_arccos_tanh_half :
    StrictAntiOn (fun d ↦ Real.arccos (Real.tanh (d / 2))) (Ici 0) :=
  strictAnti_arccos_tanh_half.strictAntiOn _

/-- The map `d ↦ arccos (tanh (d / 2))` is antitone on `[0, ∞)`. -/
theorem antitoneOn_arccos_tanh_half :
    AntitoneOn (fun d ↦ Real.arccos (Real.tanh (d / 2))) (Ici 0) :=
  strictAntiOn_arccos_tanh_half.antitoneOn

private lemma arccos_tanh_half_log_fuchsian {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ Real.pi / 2) :
    Real.arccos (Real.tanh (Real.log ((1 + Real.cos θ) / (1 - Real.cos θ)) / 2)) = θ := by
  have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ1⟩
  have hcos_lt : Real.cos θ < 1 := by
    simpa using Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le)
      ⟨hθ0.le, by linarith [Real.pi_pos]⟩ hθ0
  have hfrac_pos : 0 < (1 + Real.cos θ) / (1 - Real.cos θ) := div_pos (by linarith) (by linarith)
  have htanh : Real.tanh (Real.log ((1 + Real.cos θ) / (1 - Real.cos θ)) / 2) = Real.cos θ := by
    rw [tanh_half_eq_exp_sub_div_add, Real.exp_log hfrac_pos]
    have h1mc : 1 - Real.cos θ ≠ 0 := by linarith
    field_simp [h1mc]; ring
  rw [htanh, Real.arccos_cos hθ0.le (by linarith [Real.pi_pos])]

/-- Pigeonhole displacement lower bound: if `1 ≤ k` and
`∑ i : Fin k, arccos (tanh (d i / 2)) ≤ π / 2`, then some `d i` is at least
`log ((1 + cos (π / (2k))) / (1 - cos (π / (2k))))`. -/
theorem exists_displacement_ge_of_sum_arccos_tanh_le {k : ℕ} (hk : 1 ≤ k) {d : Fin k → ℝ}
    (hsum : ∑ i, Real.arccos (Real.tanh (d i / 2)) ≤ Real.pi / 2) :
    ∃ i, Real.log ((1 + Real.cos (Real.pi / (2 * (k : ℝ)))) /
      (1 - Real.cos (Real.pi / (2 * (k : ℝ))))) ≤ d i := by
  by_contra h
  push Not at h
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set θ : ℝ := Real.pi / (2 * (k : ℝ))
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ Real.pi / 2 := by
    rw [show θ = Real.pi / (2 * (k : ℝ)) from rfl, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos]
  have hterm : ∀ i : Fin k, θ < Real.arccos (Real.tanh (d i / 2)) := by
    intro i
    have hlt : Real.arccos (Real.tanh (Real.log ((1 + Real.cos θ) / (1 - Real.cos θ)) / 2)) <
        Real.arccos (Real.tanh (d i / 2)) := strictAnti_arccos_tanh_half (h i)
    rwa [arccos_tanh_half_log_fuchsian hθ0 hθ1] at hlt
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hsum_lt : ∑ _ : Fin k, θ < ∑ i, Real.arccos (Real.tanh (d i / 2)) :=
    Finset.sum_lt_sum_of_nonempty hne (fun i _ ↦ hterm i)
  have hconst : ∑ _ : Fin k, θ = Real.pi / 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [θ]; field_simp [hk_pos.ne']
  linarith

/-- Identity `(1 + exp d)⁻¹ = (1 - cos (arccos (tanh (d / 2)))) / 2`. -/
theorem inv_one_add_exp_eq_half_one_sub_cos (d : ℝ) :
    (1 + Real.exp d)⁻¹ = (1 - Real.cos (Real.arccos (Real.tanh (d / 2)))) / 2 := by
  rw [Real.cos_arccos (Real.neg_one_lt_tanh _).le (Real.tanh_lt_one _).le,
    tanh_half_eq_exp_sub_div_add]
  have hpos : 0 < Real.exp d + 1 := by positivity
  field_simp [hpos.ne']; ring

/-- Equivalence between the 3D Kleinian sum inequality and the cosine-defect form. -/
theorem sum_inv_one_add_exp_le_half_iff {k : ℕ} (d : Fin k → ℝ) :
    (∑ i, (1 + Real.exp (d i))⁻¹ ≤ 1 / 2) ↔
      ∑ i, (1 - Real.cos (Real.arccos (Real.tanh (d i / 2)))) ≤ 1 := by
  simp_rw [inv_one_add_exp_eq_half_one_sub_cos]
  rw [← Finset.sum_div]
  constructor <;> intro h <;> linarith

private lemma one_sub_cos_le_sin {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 2) :
    1 - Real.cos x ≤ Real.sin x := by
  have h1 : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have := Real.cos_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring] at this
    linarith [Real.sin_sq_add_cos_sq (x / 2)]
  have h2 : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
    have := Real.sin_two_mul (x / 2)
    rwa [show 2 * (x / 2) = x by ring] at this
  have hsin_nn : 0 ≤ Real.sin (x / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hsin_le_cos : Real.sin (x / 2) ≤ Real.cos (x / 2) := by
    rw [← Real.sin_pi_div_two_sub]
    exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith⟩
      ⟨by linarith, by linarith⟩ (by linarith)
  rw [h1, h2]; nlinarith

private lemma sum_one_sub_cos_le_one_sub_cos_sum {ι : Type*} (s : Finset ι) {y : ι → ℝ}
    (hy0 : ∀ i ∈ s, 0 ≤ y i) (hsum : ∑ i ∈ s, y i ≤ Real.pi / 2) :
    ∑ i ∈ s, (1 - Real.cos (y i)) ≤ 1 - Real.cos (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha] at hsum ⊢
    have hya0 : 0 ≤ y a := hy0 a (Finset.mem_insert_self a t)
    have hyt0 : ∀ i ∈ t, 0 ≤ y i := fun i hi ↦ hy0 i (Finset.mem_insert_of_mem hi)
    have ht_nn : 0 ≤ ∑ i ∈ t, y i := Finset.sum_nonneg hyt0
    have hih := ih hyt0 (by linarith)
    have ha_le := one_sub_cos_le_sin hya0 (by linarith)
    have ht_le := one_sub_cos_le_sin ht_nn (by linarith)
    have ha_nn : 0 ≤ 1 - Real.cos (y a) := by linarith [Real.cos_le_one (y a)]
    have ht_nn' : 0 ≤ 1 - Real.cos (∑ i ∈ t, y i) := by
      linarith [Real.cos_le_one (∑ i ∈ t, y i)]
    have hmul : (1 - Real.cos (y a)) * (1 - Real.cos (∑ i ∈ t, y i)) ≤
        Real.sin (y a) * Real.sin (∑ i ∈ t, y i) :=
      mul_le_mul ha_le ht_le ht_nn' (le_trans ha_nn ha_le)
    rw [Real.cos_add]
    linarith

/-- The 2D Fuchsian inequality implies the 3D Kleinian `∑ (1 + exp (d i))⁻¹ ≤ 1 / 2` bound. -/
theorem sum_inv_one_add_exp_le_half_of_sum_arccos_tanh_le {k : ℕ} {d : Fin k → ℝ}
    (hsum : ∑ i, Real.arccos (Real.tanh (d i / 2)) ≤ Real.pi / 2) :
    ∑ i, (1 + Real.exp (d i))⁻¹ ≤ 1 / 2 := by
  rw [sum_inv_one_add_exp_le_half_iff]
  have hy0 : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      0 ≤ Real.arccos (Real.tanh (d i / 2)) := fun i _ ↦ Real.arccos_nonneg _
  have h1 := sum_one_sub_cos_le_one_sub_cos_sum Finset.univ hy0 hsum
  have hcos_nn : 0 ≤ Real.cos (∑ i, Real.arccos (Real.tanh (d i / 2))) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Finset.sum_nonneg hy0, Real.pi_pos], hsum⟩
  linarith

private lemma one_sub_inv_lt_cos_pi_div_two_mul {k : ℕ} (hk : 2 ≤ k) :
    1 - 1 / (k : ℝ) < Real.cos (Real.pi / (2 * (k : ℝ))) := by
  have hk_ge : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < k := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  set x : ℝ := Real.pi / (2 * (k : ℝ))
  have hx_pos : 0 < x := by positivity
  have hsin_lt : Real.sin (x / 2) < x / 2 := Real.sin_lt (by positivity)
  have hsin_nn : 0 ≤ Real.sin (x / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by
      simp only [x]
      have : Real.pi / (2 * (k : ℝ)) / 2 ≤ Real.pi / 8 := by
        rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith)
  have hcos_eq : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have := Real.cos_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring] at this
    linarith [Real.sin_sq_add_cos_sq (x / 2)]
  have hsq_lt : Real.sin (x / 2) ^ 2 < (x / 2) ^ 2 := sq_lt_sq' (by linarith) hsin_lt
  have htail : x ^ 2 / 2 < 1 / (k : ℝ) := by
    simp only [x]
    rw [div_pow, div_div, div_lt_div_iff₀ (by positivity) hk_pos]
    have hpi2 : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_lt_four]
    nlinarith
  linarith

/-- Strict separation witnessing that the 2D Fuchsian inequality is strictly stronger than
the 3D Kleinian inequality for every `k ≥ 2`. -/
theorem pi_div_two_lt_mul_arccos_one_sub_inv {k : ℕ} (hk : 2 ≤ k) :
    Real.pi / 2 < (k : ℝ) * Real.arccos (1 - 1 / (k : ℝ)) := by
  have hk_ge : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < k := by linarith
  have hinv : 1 / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (by linarith)
  have hmem1 : 1 - 1 / (k : ℝ) ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith, by linarith [div_nonneg zero_le_one hk_pos.le]⟩
  have harccos := Real.strictAntiOn_arccos hmem1 ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    (one_sub_inv_lt_cos_pi_div_two_mul hk)
  have hle_pi : Real.pi / (2 * (k : ℝ)) ≤ Real.pi := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  rw [Real.arccos_cos (by positivity) hle_pi] at harccos
  have hmul := mul_lt_mul_of_pos_left harccos hk_pos
  have hlhs : (k : ℝ) * (Real.pi / (2 * (k : ℝ))) = Real.pi / 2 := by field_simp [hk_pos.ne']
  linarith

/-- For every `k ≥ 2`, the 2D Fuchsian displacement lower bound strictly exceeds `log (2k - 1)`. -/
theorem log_two_mul_sub_one_lt_fuchsian_bound {k : ℕ} (hk : 2 ≤ k) :
    Real.log (2 * (k : ℝ) - 1) <
      Real.log ((1 + Real.cos (Real.pi / (2 * (k : ℝ)))) /
        (1 - Real.cos (Real.pi / (2 * (k : ℝ))))) := by
  have hk_ge : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < k := by linarith
  have hcos_gt := one_sub_inv_lt_cos_pi_div_two_mul hk
  have hcos_lt : Real.cos (Real.pi / (2 * (k : ℝ))) < 1 := by
    have hle_pi : Real.pi / (2 * (k : ℝ)) ≤ Real.pi := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
    simpa using Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le)
      ⟨by positivity, hle_pi⟩ (by positivity : (0 : ℝ) < Real.pi / (2 * (k : ℝ)))
  apply Real.log_lt_log (by linarith)
  rw [lt_div_iff₀ (by linarith)]
  have hmul := mul_lt_mul_of_pos_left hcos_gt hk_pos
  have hlhs : (k : ℝ) * (1 - 1 / (k : ℝ)) = (k : ℝ) - 1 := by field_simp [hk_pos.ne']
  nlinarith

/-! ### Buser and Yamada algebraic equivalences -/

/-- **Buser equivalence**: for `0 ≤ d₁, d₂`,
`arccos (tanh (d₁ / 2)) + arccos (tanh (d₂ / 2)) ≤ π / 2` if and only if
`1 ≤ sinh (d₁ / 2) * sinh (d₂ / 2)`. -/
theorem arccos_tanh_half_add_le_pi_div_two_iff {d₁ d₂ : ℝ} (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) :
    Real.arccos (Real.tanh (d₁ / 2)) + Real.arccos (Real.tanh (d₂ / 2)) ≤ Real.pi / 2 ↔
      1 ≤ Real.sinh (d₁ / 2) * Real.sinh (d₂ / 2) := by
  set θ₁ : ℝ := Real.arccos (Real.tanh (d₁ / 2))
  set θ₂ : ℝ := Real.arccos (Real.tanh (d₂ / 2))
  have hθ₁_le : θ₁ ≤ Real.pi / 2 := by
    rw [← Real.arccos_zero]; exact Real.arccos_le_arccos (Real.tanh_nonneg (by linarith))
  have hθ₂_le : θ₂ ≤ Real.pi / 2 := by
    rw [← Real.arccos_zero]; exact Real.arccos_le_arccos (Real.tanh_nonneg (by linarith))
  have hcos_iff : θ₁ + θ₂ ≤ Real.pi / 2 ↔ 0 ≤ Real.cos (θ₁ + θ₂) := by
    rw [← Real.cos_pi_div_two]
    exact (Real.strictAntiOn_cos.le_iff_ge
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.arccos_nonneg (Real.tanh (d₁ / 2)),
          Real.arccos_nonneg (Real.tanh (d₂ / 2))], by linarith⟩).symm
  rw [hcos_iff, Real.cos_add]
  have hc₁ : Real.cos θ₁ = Real.sinh (d₁ / 2) / Real.cosh (d₁ / 2) := by
    rw [Real.cos_arccos (Real.neg_one_lt_tanh _).le (Real.tanh_lt_one _).le,
      Real.tanh_eq_sinh_div_cosh]
  have hc₂ : Real.cos θ₂ = Real.sinh (d₂ / 2) / Real.cosh (d₂ / 2) := by
    rw [Real.cos_arccos (Real.neg_one_lt_tanh _).le (Real.tanh_lt_one _).le,
      Real.tanh_eq_sinh_div_cosh]
  have hs₁ : Real.sin θ₁ = (Real.cosh (d₁ / 2))⁻¹ := by
    rw [Real.sin_arccos, Real.sqrt_one_sub_tanh_sq]
  have hs₂ : Real.sin θ₂ = (Real.cosh (d₂ / 2))⁻¹ := by
    rw [Real.sin_arccos, Real.sqrt_one_sub_tanh_sq]
  rw [hc₁, hc₂, hs₁, hs₂]
  have hch₁ : 0 < Real.cosh (d₁ / 2) := Real.cosh_pos _
  have hch₂ : 0 < Real.cosh (d₂ / 2) := Real.cosh_pos _
  have heq : Real.sinh (d₁ / 2) / Real.cosh (d₁ / 2) *
      (Real.sinh (d₂ / 2) / Real.cosh (d₂ / 2)) -
      (Real.cosh (d₁ / 2))⁻¹ * (Real.cosh (d₂ / 2))⁻¹ =
      (Real.sinh (d₁ / 2) * Real.sinh (d₂ / 2) - 1) /
        (Real.cosh (d₁ / 2) * Real.cosh (d₂ / 2)) := by
    field_simp [hch₁.ne', hch₂.ne']
  rw [heq, div_nonneg_iff]
  have hprod : 0 < Real.cosh (d₁ / 2) * Real.cosh (d₂ / 2) := mul_pos hch₁ hch₂
  exact ⟨by rintro (⟨h, _⟩ | ⟨_, h⟩) <;> linarith, fun h ↦ Or.inl ⟨by linarith, hprod.le⟩⟩

/-- Exact evaluation at the 2D Margulis constant `log (3 + 2 * √2)`. -/
theorem arccos_tanh_half_log_three_add_two_sqrt_two :
    Real.arccos (Real.tanh (Real.log (3 + 2 * Real.sqrt 2) / 2)) = Real.pi / 4 := by
  have hpos : 0 < 3 + 2 * Real.sqrt 2 := by positivity
  have htanh : Real.tanh (Real.log (3 + 2 * Real.sqrt 2) / 2) = Real.sqrt 2 / 2 := by
    rw [tanh_half_eq_exp_sub_div_add, Real.exp_log hpos,
      div_eq_div_iff (by positivity) (by norm_num)]
    linear_combination -2 * Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [htanh, ← Real.cos_pi_div_four, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

/-- **Yamada threshold equivalence**: `arccos (tanh (d / 2)) ≤ π / 4` if and only if
`log (3 + 2 * √2) ≤ d`. -/
theorem arccos_tanh_half_le_pi_div_four_iff (d : ℝ) :
    Real.arccos (Real.tanh (d / 2)) ≤ Real.pi / 4 ↔ Real.log (3 + 2 * Real.sqrt 2) ≤ d := by
  rw [← arccos_tanh_half_log_three_add_two_sqrt_two]
  exact strictAnti_arccos_tanh_half.le_iff_ge

/-! ### 3D spherical-cap Poisson integral and `log (2k - 1)` algebraic core -/

private lemma cap_denom_pos {a h : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    0 < a + (1 - a) * Real.exp (-2 * h) := by
  by_cases ha : a = 0
  · subst ha; simpa using Real.exp_pos (-2 * h)
  · have hap : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
    have h2 : 0 ≤ (1 - a) * Real.exp (-2 * h) := by positivity
    linarith

/-- Exact normalized spherical-cap integral of the 3D hyperbolic Poisson kernel:
`(1 / 2) * ∫ φ in 0..(arccos (1 - 2 * a)), sin φ / (cosh h - sinh h * cos φ) ^ 2 =
  a / (a + (1 - a) * exp (-2 * h))` for `0 ≤ a ≤ 1`. -/
theorem integral_poissonKernel3D_cap (h : ℝ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (1 / 2) * ∫ φ in (0 : ℝ)..(Real.arccos (1 - 2 * a)),
        Real.sin φ / (Real.cosh h - Real.sinh h * Real.cos φ) ^ 2 =
      a / (a + (1 - a) * Real.exp (-2 * h)) := by
  let G : ℝ → ℝ := fun φ ↦
    Real.exp h * (1 - Real.cos φ) / (Real.cosh h - Real.sinh h * Real.cos φ)
  have hderiv : ∀ φ ∈ uIcc (0 : ℝ) (Real.arccos (1 - 2 * a)),
      HasDerivAt G (Real.sin φ / (Real.cosh h - Real.sinh h * Real.cos φ) ^ 2) φ := by
    intro φ _
    have hden_pos : 0 < Real.cosh h - Real.sinh h * Real.cos φ :=
      cosh_sub_sinh_mul_cos_pos h φ
    have hnum : HasDerivAt (fun t ↦ Real.exp h * (1 - Real.cos t)) (Real.exp h * Real.sin φ) φ := by
      simpa using ((hasDerivAt_const φ (1 : ℝ)).fun_sub (Real.hasDerivAt_cos φ)).const_mul
        (Real.exp h)
    have hden : HasDerivAt (fun t ↦ Real.cosh h - Real.sinh h * Real.cos t)
        (Real.sinh h * Real.sin φ) φ := by
      simpa using (hasDerivAt_const φ (Real.cosh h)).fun_sub
        ((Real.hasDerivAt_cos φ).const_mul (Real.sinh h))
    convert hnum.fun_div hden hden_pos.ne' using 1
    have hcs : Real.cosh h - Real.sinh h * Real.cos φ - Real.sinh h * (1 - Real.cos φ) =
        Real.exp (-h) := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    have hexp : Real.exp h * Real.exp (-h) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    field_simp [hden_pos.ne']
    rw [hcs]
    calc Real.sin φ
        = Real.sin φ * (Real.exp h * Real.exp (-h)) := by rw [hexp, mul_one]
      _ = Real.sin φ * Real.exp h * Real.exp (-h) := by ring
  have hcont : Continuous (fun φ ↦ Real.sin φ / (Real.cosh h - Real.sinh h * Real.cos φ) ^ 2) :=
    Real.continuous_sin.div
      ((continuous_const.sub (continuous_const.mul Real.continuous_cos)).pow 2)
      (fun φ ↦ pow_ne_zero 2 (cosh_sub_sinh_mul_cos_pos h φ).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hG0 : G 0 = 0 := by simp [G]
  rw [hG0, sub_zero]
  simp only [G]
  have hcos_arc : Real.cos (Real.arccos (1 - 2 * a)) = 1 - 2 * a :=
    Real.cos_arccos (by linarith) (by linarith)
  rw [hcos_arc]
  have hden1 : 0 < Real.cosh h - Real.sinh h * (1 - 2 * a) := by
    rw [← hcos_arc]; exact cosh_sub_sinh_mul_cos_pos h _
  have hden2 : 0 < a + (1 - a) * Real.exp (-2 * h) := cap_denom_pos ha0 ha1
  have hexp2 : Real.exp h * Real.exp (-2 * h) = Real.exp (-h) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [show 1 - (1 - 2 * a) = 2 * a by ring,
    show (1 / 2 : ℝ) * (Real.exp h * (2 * a) / (Real.cosh h - Real.sinh h * (1 - 2 * a))) =
      Real.exp h * a / (Real.cosh h - Real.sinh h * (1 - 2 * a)) by ring,
    div_eq_div_iff hden1.ne' hden2.ne']
  calc Real.exp h * a * (a + (1 - a) * Real.exp (-2 * h))
      = a ^ 2 * Real.exp h + a * (1 - a) * (Real.exp h * Real.exp (-2 * h)) := by ring
    _ = a ^ 2 * Real.exp h + a * (1 - a) * Real.exp (-h) := by rw [hexp2]
    _ = a * ((Real.exp h + Real.exp (-h)) / 2 -
          (Real.exp h - Real.exp (-h)) / 2 * (1 - 2 * a)) := by ring
    _ = a * (Real.cosh h - Real.sinh h * (1 - 2 * a)) := by rw [← Real.cosh_eq, ← Real.sinh_eq]

/-- Algebraic core of the 3D Anderson–Canary–Culler–Shalen `log (2k - 1)` inequality:
if `0 ≤ d i`, `0 ≤ α i`, `0 ≤ β i`, `∑ (α i + β i) ≤ 1`, and each pair satisfies the
3D spherical-cap bound `1 - β i ≤ α i / (α i + (1 - α i) * exp (-2 * d i))`, then
`∑ (1 + exp (d i))⁻¹ ≤ 1 / 2`. -/
theorem sum_inv_one_add_exp_le_half_of_cap_bounds {k : ℕ} {d α β : Fin k → ℝ}
    (hd : ∀ i, 0 ≤ d i) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ i, 0 ≤ β i)
    (hsum : ∑ i, (α i + β i) ≤ 1)
    (h1 : ∀ i, 1 - β i ≤ α i / (α i + (1 - α i) * Real.exp (-2 * d i))) :
    ∑ i, (1 + Real.exp (d i))⁻¹ ≤ 1 / 2 := by
  have hterm : ∀ i : Fin k, (1 + Real.exp (d i))⁻¹ ≤ (α i + β i) / 2 := by
    intro i
    have hab_le : α i + β i ≤ 1 := by
      have hle := Finset.single_le_sum (f := fun j ↦ α j + β j)
        (fun j _ ↦ add_nonneg (hα j) (hβ j)) (Finset.mem_univ i)
      linarith
    set a := α i
    set b := β i
    set s := a + b
    set x := Real.exp (d i)
    have ha0 : 0 ≤ a := hα i
    have hb0 : 0 ≤ b := hβ i
    have ha1 : a ≤ 1 := by linarith
    have hx1 : 1 ≤ x := Real.one_le_exp (hd i)
    have hclear : (1 - b) * (a + (1 - a) * Real.exp (-2 * d i)) ≤ a :=
      (le_div_iff₀ (cap_denom_pos ha0 ha1)).mp (h1 i)
    have hexp_mul : Real.exp (-2 * d i) * x ^ 2 = 1 := by
      have hx2 : x ^ 2 = Real.exp (2 * d i) := by
        simp only [x, sq, ← Real.exp_add]; congr 1; ring
      rw [hx2, ← Real.exp_add]; simp
    have hprod : (1 - a) * (1 - b) ≤ a * b * x ^ 2 := by
      have hmid : (1 - a) * (1 - b) * Real.exp (-2 * d i) ≤ a * b := by linarith
      calc (1 - a) * (1 - b)
          = (1 - a) * (1 - b) * (Real.exp (-2 * d i) * x ^ 2) := by rw [hexp_mul, mul_one]
        _ = (1 - a) * (1 - b) * Real.exp (-2 * d i) * x ^ 2 := by ring
        _ ≤ a * b * x ^ 2 := mul_le_mul_of_nonneg_right hmid (sq_nonneg x)
    have hamgm : 4 * (a * b) ≤ s ^ 2 := by
      have : 0 ≤ (a - b) ^ 2 := sq_nonneg _
      simp only [s]; linarith
    have hx2_nn : 0 ≤ x ^ 2 - 1 := by nlinarith
    have h4 : 4 * (1 - s) ≤ s ^ 2 * (x ^ 2 - 1) := by
      have _hstep : 1 - s ≤ a * b * (x ^ 2 - 1) := by simp only [s]; linarith
      nlinarith
    have _hsq_le : (2 - s) ^ 2 ≤ (s * x) ^ 2 := by linarith
    have hsx_nn : 0 ≤ s * x := mul_nonneg (by positivity) (by positivity)
    have hlin : 2 - s ≤ s * x := by nlinarith
    rw [inv_le_iff_one_le_mul₀' (by linarith : 0 < 1 + x)]
    linarith
  calc ∑ i, (1 + Real.exp (d i))⁻¹
      ≤ ∑ i, (α i + β i) / 2 := Finset.sum_le_sum (fun i _ ↦ hterm i)
    _ = (∑ i, (α i + β i)) / 2 := (Finset.sum_div ..).symm
    _ ≤ 1 / 2 := by linarith

/-- Pigeonhole corollary of the 3D Kleinian sum inequality: if `1 ≤ k` and
`∑ i : Fin k, (1 + exp (d i))⁻¹ ≤ 1 / 2`, then some `d i` is at least `log (2k - 1)`. -/
theorem exists_ge_log_two_mul_sub_one_of_sum_inv_one_add_exp_le {k : ℕ} (hk : 1 ≤ k)
    {d : Fin k → ℝ} (hsum : ∑ i, (1 + Real.exp (d i))⁻¹ ≤ 1 / 2) :
    ∃ i, Real.log (2 * (k : ℝ) - 1) ≤ d i := by
  by_contra h
  push Not at h
  have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < k := by linarith
  have h2k_pos : 0 < 2 * (k : ℝ) - 1 := by linarith
  have hterm : ∀ i : Fin k, (2 * (k : ℝ))⁻¹ < (1 + Real.exp (d i))⁻¹ := by
    intro i
    have hexp_lt : Real.exp (d i) < 2 * (k : ℝ) - 1 := by
      have := Real.exp_lt_exp.mpr (h i)
      rwa [Real.exp_log h2k_pos] at this
    exact inv_strictAnti₀ (by positivity) (by linarith)
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hsum_lt : ∑ _ : Fin k, (2 * (k : ℝ))⁻¹ < ∑ i, (1 + Real.exp (d i))⁻¹ :=
    Finset.sum_lt_sum_of_nonempty hne (fun i _ ↦ hterm i)
  have hconst : ∑ _ : Fin k, (2 * (k : ℝ))⁻¹ = 1 / 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hk_pos.ne']
  linarith

end PaperLib.HyperbolicConformal
