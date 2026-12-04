module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.FredholmKernel

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Nonnegativity of the GOE Tracy--Widom Fredholm Determinant (under standard Lean axioms)

This module proves `0 ≤ tracyWidomGOECdf s` for every `s : ℝ` using only foundations in Lean with
standard axioms.
The proof combines the vertical-line contour integral for `Real.airyAi` with a Gaussian Fourier
contraction estimate to show that the Airy Hankel quadratic form on `(0, L]` is bounded by the
`L²` norm, implying positive semidefiniteness of every Galerkin discretization `I - G_N`.

## Main declarations

* `ProbabilityTheory.tracyWidomGOECdf_nonneg`: for every `s : ℝ`, `0 ≤ tracyWidomGOECdf s`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped Matrix Topology

namespace ProbabilityTheory

private lemma airyHankel_quad_le (s : ℝ) {L : ℝ} (hL : 0 ≤ L) (f : ℝ → ℝ)
    (hf_meas : Measurable f) (M : ℝ) (hf_bdd : ∀ x ∈ Set.Ioc 0 L, |f x| ≤ M) :
    ∫ x in Set.Ioc 0 L, ∫ y in Set.Ioc 0 L, f x * f y * Real.airyAi (x + y + s) ≤
      ∫ x in Set.Ioc 0 L, f x ^ 2 := by
  by_cases hL0 : L = 0
  · subst hL0; simp
  have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf_bdd L ⟨hLpos, le_rfl⟩)
  have hvol_lt : volume (Set.Ioc 0 L) < ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  have hbound_c : ∀ c : ℝ, 0 < c →
      ∫ x in Set.Ioc 0 L, ∫ y in Set.Ioc 0 L, f x * f y * Real.airyAi (x + y + s) ≤
        Real.exp (c ^ 3 / 3 - c * s) * ∫ x in Set.Ioc 0 L, f x ^ 2 := by
    intro c hc
    let g : ℝ → ℝ := fun x ↦ f x * Real.exp (-c * x)
    let φ : ℝ → ℂ := fun t ↦ ∫ x in Set.Ioc 0 L, (g x : ℂ) * Complex.exp (-(t : ℂ) * Complex.I * x)
    have hg_bdd : ∀ x ∈ Set.Ioc 0 L, |g x| ≤ M := fun x hx ↦ by
      dsimp only [g]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |f x| * Real.exp (-c * x) ≤ M * 1 :=
            mul_le_mul (hf_bdd x hx) (Real.exp_le_one_iff.mpr (by nlinarith [hx.1]))
              (Real.exp_pos _).le hM
        _ = M := mul_one M
    have hphi_le (t : ℝ) : ‖φ t‖ ≤ M * L := by
      dsimp only [φ]
      calc ‖∫ x in Set.Ioc 0 L, (g x : ℂ) * Complex.exp (-(t : ℂ) * Complex.I * x)‖
          ≤ ∫ x in Set.Ioc 0 L, ‖(g x : ℂ) * Complex.exp (-(t : ℂ) * Complex.I * x)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _x in Set.Ioc 0 L, M := by
            refine setIntegral_mono_on ?_ (integrableOn_const hvol_lt.ne) measurableSet_Ioc
              fun x hx ↦ ?_
            · refine (integrableOn_const hvol_lt.ne (C := M)).mono' ?_ ?_
              · have hg_m : Measurable g := hf_meas.mul
                  (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
                exact (by fun_prop : Measurable fun x : ℝ ↦
                  ‖(g x : ℂ) * Complex.exp (-(t : ℂ) * Complex.I * x)‖).aestronglyMeasurable
              · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
                rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_real,
                  Real.norm_eq_abs, show -(t : ℂ) * Complex.I * (x : ℂ) =
                    ((-(t * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                  Complex.norm_exp_ofReal_mul_I, mul_one]
                exact hg_bdd x hx
            · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                show -(t : ℂ) * Complex.I * (x : ℂ) = ((-(t * x) : ℝ) : ℂ) * Complex.I by
                  push_cast; ring,
                Complex.norm_exp_ofReal_mul_I, mul_one]
              exact hg_bdd x hx
        _ = M * L := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
              ENNReal.toReal_ofReal (by linarith)]; ring
    have hre_lhs :
        ((∫ x in Set.Ioc 0 L, ∫ y in Set.Ioc 0 L, f x * f y * Real.airyAi (x + y + s) : ℝ) : ℂ) =
          (1 / (2 * Real.pi : ℂ)) *
            ∫ t : ℝ, Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) ^ 3 / 3 -
              (s : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) * (φ t) ^ 2 := by
      let w (t : ℝ) : ℂ := Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) ^ 3 / 3 -
        (s : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))
      have hw_norm (t : ℝ) : ‖w t‖ = Real.exp (c ^ 3 / 3 - c * s - c * t ^ 2) := by
        rw [Complex.norm_exp]
        have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
        have h3 : ((c : ℂ) + (t : ℂ) * Complex.I) ^ 3 =
            ((c ^ 3 - 3 * c * t ^ 2 : ℝ) : ℂ) +
              ((3 * c ^ 2 * t - t ^ 3 : ℝ) : ℂ) * Complex.I := by
          push_cast; ring_nf; rw [Complex.I_sq, hI3]; ring
        rw [h3]
        simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.add_re, Complex.ofReal_re,
          Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
          sub_zero, add_zero, zero_mul]
        congr 1; ring
      have hint3 : Integrable (Function.uncurry fun (p : ℝ × ℝ) (t : ℝ) ↦
            w t * ((g p.1 : ℂ) * Complex.exp (-(t : ℂ) * Complex.I * p.1)) *
              ((g p.2 : ℂ) * Complex.exp (-(t : ℂ) * Complex.I * p.2)))
          (((volume.restrict (Set.Ioc 0 L)).prod (volume.restrict (Set.Ioc 0 L))).prod volume) := by
        have hdom : Integrable (fun p : (ℝ × ℝ) × ℝ ↦
              (M ^ 2 * Real.exp (c ^ 3 / 3 - c * s)) * Real.exp (-c * p.2 ^ 2))
            (((volume.restrict (Set.Ioc 0 L)).prod
              (volume.restrict (Set.Ioc 0 L))).prod volume) := by
          have h1 : Integrable (fun _ : ℝ × ℝ ↦ (1 : ℝ))
              ((volume.restrict (Set.Ioc 0 L)).prod (volume.restrict (Set.Ioc 0 L))) :=
            integrable_const _
          have h2 : Integrable (fun t : ℝ ↦
              (M ^ 2 * Real.exp (c ^ 3 / 3 - c * s)) * Real.exp (-c * t ^ 2)) volume :=
            (integrable_exp_neg_mul_sq hc).const_mul _
          simpa using h1.mul_prod h2
        refine hdom.mono' ?_ ?_
        · have hmeas : Measurable (fun p : (ℝ × ℝ) × ℝ ↦
              w p.2 * ((g p.1.1 : ℂ) * Complex.exp (-(p.2 : ℂ) * Complex.I * p.1.1)) *
                ((g p.1.2 : ℂ) * Complex.exp (-(p.2 : ℂ) * Complex.I * p.1.2))) := by
            have hg_m : Measurable g := hf_meas.mul
              (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
            have hw_m : Measurable w := (by unfold w; fun_prop : Continuous w).measurable
            fun_prop
          exact hmeas.aestronglyMeasurable
        · have hae1 : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioc 0 L)).prod
              (volume.restrict (Set.Ioc 0 L))), p.1 ∈ Set.Ioc 0 L ∧ p.2 ∈ Set.Ioc 0 L := by
            rw [Measure.prod_restrict]
            filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
            exact hp
          have hae2 := (Measure.quasiMeasurePreserving_fst
            (μ := (volume.restrict (Set.Ioc 0 L)).prod (volume.restrict (Set.Ioc 0 L)))
            (ν := (volume : Measure ℝ))).ae hae1
          filter_upwards [hae2] with ⟨⟨x, y⟩, t⟩ ⟨hx, hy⟩
          dsimp only [Function.uncurry]
          rw [norm_mul, norm_mul, norm_mul, norm_mul, hw_norm, Complex.norm_real,
            Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            show -(t : ℂ) * Complex.I * (x : ℂ) = ((-(t * x) : ℝ) : ℂ) * Complex.I by
              push_cast; ring,
            show -(t : ℂ) * Complex.I * (y : ℂ) = ((-(t * y) : ℝ) : ℂ) * Complex.I by
              push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one,
            show c ^ 3 / 3 - c * s - c * t ^ 2 = (c ^ 3 / 3 - c * s) + (-c * t ^ 2) by ring,
            Real.exp_add]
          have := mul_le_mul (hg_bdd x hx) (hg_bdd y hy) (abs_nonneg _) hM
          calc Real.exp (c ^ 3 / 3 - c * s) * Real.exp (-c * t ^ 2) * |g x| * |g y|
              = (|g x| * |g y|) * (Real.exp (c ^ 3 / 3 - c * s) * Real.exp (-c * t ^ 2)) := by ring
            _ ≤ (M * M) * (Real.exp (c ^ 3 / 3 - c * s) * Real.exp (-c * t ^ 2)) :=
                mul_le_mul_of_nonneg_right this (by positivity)
            _ = M ^ 2 * Real.exp (c ^ 3 / 3 - c * s) * Real.exp (-c * t ^ 2) := by ring
      have hswap := integral_integral_swap hint3
      have hvol_prod :
          (volume : Measure (ℝ × ℝ)).restrict (Set.Ioc 0 L ×ˢ Set.Ioc 0 L) =
            (volume.restrict (Set.Ioc 0 L)).prod (volume.restrict (Set.Ioc 0 L)) := by
        rw [Measure.volume_eq_prod, Measure.prod_restrict]
      have hlhs : ∫ p : ℝ × ℝ in Set.Ioc 0 L ×ˢ Set.Ioc 0 L,
            (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ,
              w t * ((g p.1 : ℂ) * Complex.exp (-(t : ℂ) * Complex.I * p.1)) *
                ((g p.2 : ℂ) * Complex.exp (-(t : ℂ) * Complex.I * p.2)) =
          ((∫ x in Set.Ioc 0 L, ∫ y in Set.Ioc 0 L,
              f x * f y * Real.airyAi (x + y + s) : ℝ) : ℂ) := by
        have hpt (p : ℝ × ℝ) :
            (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ,
              w t * ((g p.1 : ℂ) * Complex.exp (-(t : ℂ) * Complex.I * p.1)) *
                ((g p.2 : ℂ) * Complex.exp (-(t : ℂ) * Complex.I * p.2)) =
              ((f p.1 * f p.2 * Real.airyAi (p.1 + p.2 + s) : ℝ) : ℂ) := by
          conv_rhs =>
            rw [Complex.ofReal_mul, Complex.ofReal_mul, ofReal_airyAi_eq_vertical_integral hc,
              mul_left_comm ((f p.1 : ℂ) * (f p.2 : ℂ)), ← integral_const_mul]
          congr 1
          refine integral_congr_ae (.of_forall fun t ↦ ?_)
          dsimp only [w, g]
          push_cast
          have hex : Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) ^ 3 / 3 -
                (s : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) *
              Complex.exp (-(c : ℂ) * p.1) * Complex.exp (-(t : ℂ) * Complex.I * p.1) *
              Complex.exp (-(c : ℂ) * p.2) * Complex.exp (-(t : ℂ) * Complex.I * p.2) =
              Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) ^ 3 / 3 -
                ((p.1 : ℂ) + p.2 + s) * ((c : ℂ) + (t : ℂ) * Complex.I)) := by
            rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
            congr 1; ring
          linear_combination (f p.1 : ℂ) * (f p.2 : ℂ) * hex
        simp_rw [hpt]
        have hint_real : Integrable (fun p : ℝ × ℝ ↦ f p.1 * f p.2 * Real.airyAi (p.1 + p.2 + s))
            ((volume.restrict (Set.Ioc 0 L)).prod (volume.restrict (Set.Ioc 0 L))) := by
          let K₀ : ℝ := Real.exp ((1 : ℝ) ^ 3 / 3) / (2 * Real.sqrt (Real.pi * 1)) * Real.exp (-s)
          have hdom : Integrable (fun _ : ℝ × ℝ ↦ M ^ 2 * K₀)
              ((volume.restrict (Set.Ioc 0 L)).prod (volume.restrict (Set.Ioc 0 L))) :=
            integrable_const _
          refine hdom.mono' ?_ ?_
          · exact ((hf_meas.comp measurable_fst).mul (hf_meas.comp measurable_snd) |>.mul
              (Real.continuous_airyAi.measurable.comp
                ((measurable_fst.add measurable_snd).add measurable_const))).aestronglyMeasurable
          · rw [Measure.prod_restrict]
            filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
            rw [Real.norm_eq_abs, abs_mul, abs_mul]
            have hAi := bbp_abs_Ai_le_exp zero_lt_one (p.1 + p.2 + s)
            have hex : Real.exp (-1 * (p.1 + p.2 + s)) ≤ Real.exp (-s) :=
              Real.exp_le_exp.mpr (by linarith [hp.1.1, hp.2.1])
            have hAi' : |Real.airyAi (p.1 + p.2 + s)| ≤ K₀ := by
              dsimp only [K₀]
              calc |Real.airyAi (p.1 + p.2 + s)|
                  ≤ Real.exp ((1 : ℝ) ^ 3 / 3) / (2 * Real.sqrt (Real.pi * 1)) *
                      Real.exp (-1 * (p.1 + p.2 + s)) := hAi
                _ ≤ Real.exp ((1 : ℝ) ^ 3 / 3) / (2 * Real.sqrt (Real.pi * 1)) *
                      Real.exp (-s) := by gcongr
            calc |f p.1| * |f p.2| * |Real.airyAi (p.1 + p.2 + s)|
                ≤ M * M * K₀ :=
                  mul_le_mul (mul_le_mul (hf_bdd p.1 hp.1) (hf_bdd p.2 hp.2) (abs_nonneg _) hM)
                    hAi' (abs_nonneg _) (by positivity)
              _ = M ^ 2 * K₀ := by ring
        rw [hvol_prod]
        have hcom := Complex.ofRealCLM.integral_comp_comm hint_real
        simpa [Complex.ofRealCLM_apply, integral_prod _ hint_real] using hcom
      rw [← hlhs, hvol_prod, integral_const_mul, hswap]
      congr 1
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only
      rw [integral_prod_mul
        (f := fun x ↦ w t * ((g x : ℂ) * Complex.exp (-(t : ℂ) * Complex.I * x)))
        (g := fun y ↦ (g y : ℂ) * Complex.exp (-(t : ℂ) * Complex.I * y))]
      rw [integral_const_mul]
      dsimp only [φ]; ring
    have hnorm_le :
        |∫ x in Set.Ioc 0 L, ∫ y in Set.Ioc 0 L, f x * f y * Real.airyAi (x + y + s)| ≤
          Real.exp (c ^ 3 / 3 - c * s) *
            ((1 / (2 * Real.pi)) * ∫ t : ℝ, Real.exp (-c * t ^ 2) * ‖φ t‖ ^ 2) := by
      have h1 := congrArg norm hre_lhs
      rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_div, norm_one,
        show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
          rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]] at h1
      rw [h1]
      have hint_dom : Integrable fun t : ℝ ↦
          Real.exp (c ^ 3 / 3 - c * s) * (Real.exp (-c * t ^ 2) * ‖φ t‖ ^ 2) := by
        refine ((integrable_exp_neg_mul_sq hc).const_mul
          (Real.exp (c ^ 3 / 3 - c * s) * (M * L) ^ 2)).mono' ?_ (.of_forall fun t ↦ ?_)
        · have hphi_cont : Continuous φ := by
            refine continuous_of_dominated (bound := fun _ : ℝ ↦ M) ?_ ?_
              (integrableOn_const hvol_lt.ne) ?_
            · intro t
              exact ((Complex.continuous_ofReal.measurable.comp
                (hf_meas.mul (Real.continuous_exp.measurable.comp
                  (measurable_const.mul measurable_id)))).mul
                (Complex.continuous_exp.measurable.comp
                  (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable
            · intro t
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                show -(t : ℂ) * Complex.I * (x : ℂ) = ((-(t * x) : ℝ) : ℂ) * Complex.I by
                  push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
              exact hg_bdd x hx
            · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x _
              fun_prop
          exact (by fun_prop : Continuous fun t ↦
            Real.exp (c ^ 3 / 3 - c * s) * (Real.exp (-c * t ^ 2) * ‖φ t‖ ^ 2)).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (by positivity)]
          have hsq := pow_le_pow_left₀ (norm_nonneg _) (hphi_le t) 2
          calc Real.exp (c ^ 3 / 3 - c * s) * (Real.exp (-c * t ^ 2) * ‖φ t‖ ^ 2)
              ≤ Real.exp (c ^ 3 / 3 - c * s) * (Real.exp (-c * t ^ 2) * (M * L) ^ 2) := by gcongr
            _ = Real.exp (c ^ 3 / 3 - c * s) * (M * L) ^ 2 * Real.exp (-c * t ^ 2) := by ring
      have hint_le :
          ‖∫ t : ℝ, Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) ^ 3 / 3 -
              (s : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) * (φ t) ^ 2‖ ≤
            Real.exp (c ^ 3 / 3 - c * s) * ∫ t : ℝ, Real.exp (-c * t ^ 2) * ‖φ t‖ ^ 2 := by
        calc ‖∫ t : ℝ, Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) ^ 3 / 3 -
                (s : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) * (φ t) ^ 2‖
            ≤ ∫ t : ℝ, ‖Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) ^ 3 / 3 -
                (s : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) * (φ t) ^ 2‖ :=
              norm_integral_le_integral_norm _
          _ = ∫ t : ℝ, Real.exp (c ^ 3 / 3 - c * s) * (Real.exp (-c * t ^ 2) * ‖φ t‖ ^ 2) := by
              refine integral_congr_ae (.of_forall fun t ↦ ?_)
              dsimp only
              rw [norm_mul, norm_pow, Complex.norm_exp]
              have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
              have h3 : ((c : ℂ) + (t : ℂ) * Complex.I) ^ 3 =
                  ((c ^ 3 - 3 * c * t ^ 2 : ℝ) : ℂ) +
                    ((3 * c ^ 2 * t - t ^ 3 : ℝ) : ℂ) * Complex.I := by
                push_cast; ring_nf; rw [Complex.I_sq, hI3]; ring
              rw [h3]; simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.add_re,
                Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im,
                Complex.I_im, mul_one, sub_zero, add_zero, zero_mul]
              rw [show (c ^ 3 - 3 * c * t ^ 2) / 3 - s * c =
                  (c ^ 3 / 3 - c * s) + (-c * t ^ 2) by ring, Real.exp_add, mul_assoc]
          _ = Real.exp (c ^ 3 / 3 - c * s) * ∫ t : ℝ, Real.exp (-c * t ^ 2) * ‖φ t‖ ^ 2 :=
              integral_const_mul _ _
      calc 1 / (2 * Real.pi) *
            ‖∫ t : ℝ, Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) ^ 3 / 3 -
              (s : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) * (φ t) ^ 2‖
          ≤ 1 / (2 * Real.pi) *
              (Real.exp (c ^ 3 / 3 - c * s) * ∫ t : ℝ, Real.exp (-c * t ^ 2) * ‖φ t‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = Real.exp (c ^ 3 / 3 - c * s) *
              ((1 / (2 * Real.pi)) * ∫ t : ℝ, Real.exp (-c * t ^ 2) * ‖φ t‖ ^ 2) := by ring
    have hgauss_le :
        (1 / (2 * Real.pi)) * ∫ t : ℝ, Real.exp (-c * t ^ 2) * ‖φ t‖ ^ 2 ≤
          ∫ x in Set.Ioc 0 L, f x ^ 2 := by
      have hvol_prod :
          (volume : Measure (ℝ × ℝ)).restrict (Set.Ioc 0 L ×ˢ Set.Ioc 0 L) =
            (volume.restrict (Set.Ioc 0 L)).prod (volume.restrict (Set.Ioc 0 L)) := by
        rw [Measure.volume_eq_prod, Measure.prod_restrict]
      have hsq_eq (t : ℝ) : ((Real.exp (-c * t ^ 2) * ‖φ t‖ ^ 2 : ℝ) : ℂ) =
          ∫ p : ℝ × ℝ in Set.Ioc 0 L ×ˢ Set.Ioc 0 L,
            ((g p.1 * g p.2 : ℝ) : ℂ) *
              (Complex.exp (Complex.I * ((p.2 - p.1 : ℝ) : ℂ) * t) *
                Complex.exp (-(c : ℂ) * (t : ℂ) ^ 2)) := by
        have hnorm_sq : (‖φ t‖ ^ 2 : ℂ) = φ t * starRingEnd ℂ (φ t) := by
          rw [mul_comm, Complex.conj_mul']
        rw [Complex.ofReal_mul, Complex.ofReal_pow, hnorm_sq]
        have hconj : starRingEnd ℂ (φ t) =
            ∫ y in Set.Ioc 0 L, (g y : ℂ) * Complex.exp ((t : ℂ) * Complex.I * y) := by
          dsimp only [φ]
          rw [← integral_conj]
          refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
          rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_mul, map_neg,
            Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofReal]
          congr 2; ring
        rw [hconj, hvol_prod]
        dsimp only [φ]
        rw [← integral_prod_mul (f := fun x ↦ (g x : ℂ) * Complex.exp (-(t : ℂ) * Complex.I * x))
            (g := fun y ↦ (g y : ℂ) * Complex.exp ((t : ℂ) * Complex.I * y)),
          ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun p ↦ ?_)
        rw [Complex.ofReal_exp, Complex.ofReal_mul]
        push_cast
        have hex : Complex.exp (-(t : ℂ) * Complex.I * p.1) *
              Complex.exp ((t : ℂ) * Complex.I * p.2) =
            Complex.exp (Complex.I * ((p.2 : ℂ) - p.1) * t) := by
          rw [← Complex.exp_add]; congr 1; ring
        linear_combination Complex.exp (-(c : ℂ) * (t : ℂ) ^ 2) * (g p.1 : ℂ) * (g p.2 : ℂ) * hex
      have hint_g : Integrable (Function.uncurry fun (p : ℝ × ℝ) (t : ℝ) ↦
            ((g p.1 * g p.2 : ℝ) : ℂ) *
              (Complex.exp (Complex.I * ((p.2 - p.1 : ℝ) : ℂ) * t) *
                Complex.exp (-(c : ℂ) * (t : ℂ) ^ 2)))
          (((volume.restrict (Set.Ioc 0 L)).prod
            (volume.restrict (Set.Ioc 0 L))).prod volume) := by
        have hdom : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ M ^ 2 * Real.exp (-c * q.2 ^ 2))
            (((volume.restrict (Set.Ioc 0 L)).prod
              (volume.restrict (Set.Ioc 0 L))).prod volume) := by
          simpa using (integrable_const (1 : ℝ)).mul_prod
            ((integrable_exp_neg_mul_sq hc).const_mul (M ^ 2))
        refine hdom.mono' ?_ ?_
        · have hg_m : Measurable g := hf_meas.mul
            (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
          exact (by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ ↦
            ((g q.1.1 * g q.1.2 : ℝ) : ℂ) *
              (Complex.exp (Complex.I * ((q.1.2 - q.1.1 : ℝ) : ℂ) * q.2) *
                Complex.exp (-(c : ℂ) * (q.2 : ℂ) ^ 2))).aestronglyMeasurable
        · have hae1 : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioc 0 L)).prod
              (volume.restrict (Set.Ioc 0 L))), p.1 ∈ Set.Ioc 0 L ∧ p.2 ∈ Set.Ioc 0 L := by
            rw [Measure.prod_restrict]
            filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
            exact hp
          have hae2 := (Measure.quasiMeasurePreserving_fst
            (μ := (volume.restrict (Set.Ioc 0 L)).prod (volume.restrict (Set.Ioc 0 L)))
            (ν := (volume : Measure ℝ))).ae hae1
          filter_upwards [hae2] with ⟨⟨x, y⟩, t⟩ ⟨hx, hy⟩
          dsimp only [Function.uncurry]
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            show Complex.I * ((y - x : ℝ) : ℂ) * (t : ℂ) = (((y - x) * t : ℝ) : ℂ) * Complex.I by
              push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp]
          have hre : (-(c : ℂ) * (t : ℂ) ^ 2).re = -c * t ^ 2 := by
            rw [show -(c : ℂ) * (t : ℂ) ^ 2 = ((-c * t ^ 2 : ℝ) : ℂ) by push_cast; ring,
              Complex.ofReal_re]
          rw [hre]
          have := mul_le_mul (hg_bdd x hx) (hg_bdd y hy) (abs_nonneg _) hM
          calc |g x| * |g y| * Real.exp (-c * t ^ 2)
              ≤ (M * M) * Real.exp (-c * t ^ 2) :=
                mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
            _ = M ^ 2 * Real.exp (-c * t ^ 2) := by ring
      have hkern : ∀ x y : ℝ,
          ((1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ,
            Complex.exp (Complex.I * ((y - x : ℝ) : ℂ) * t) *
              Complex.exp (-(c : ℂ) * (t : ℂ) ^ 2)) =
          ((Real.exp (-(y - x) ^ 2 / (4 * c)) / Real.sqrt (4 * Real.pi * c) : ℝ) : ℂ) := by
        intro x y
        rw [fourierIntegral_gaussian (by simpa using hc : 0 < (c : ℂ).re)]
        have hsqrt : ((Real.pi : ℂ) / (c : ℂ)) ^ (1 / 2 : ℂ) =
            ((Real.sqrt (Real.pi / c) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_div, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
          push_cast; rfl
        have hexp : Complex.exp (-((y - x : ℝ) : ℂ) ^ 2 / (4 * (c : ℂ))) =
            ((Real.exp (-(y - x) ^ 2 / (4 * c)) : ℝ) : ℂ) := by
          rw [Complex.ofReal_exp]; congr 1; push_cast; ring
        rw [hsqrt, hexp]
        have hre_eq : (1 / (2 * Real.pi)) * Real.sqrt (Real.pi / c) =
            (Real.sqrt (4 * Real.pi * c))⁻¹ := by
          rw [Real.sqrt_div Real.pi_pos.le,
            show 4 * Real.pi * c = (2 ^ 2) * (Real.pi * c) by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
            Real.sqrt_mul Real.pi_pos.le]
          have hsqpi : Real.sqrt Real.pi ≠ 0 := by positivity
          have hsqc : Real.sqrt c ≠ 0 := by positivity
          field_simp [Real.pi_ne_zero, hsqpi, hsqc]
          rw [Real.sq_sqrt Real.pi_pos.le]
        rw [show (1 / (2 * Real.pi : ℂ)) * (((Real.sqrt (Real.pi / c) : ℝ) : ℂ) *
            ((Real.exp (-(y - x) ^ 2 / (4 * c)) : ℝ) : ℂ)) =
            (((1 / (2 * Real.pi)) * Real.sqrt (Real.pi / c) *
              Real.exp (-(y - x) ^ 2 / (4 * c)) : ℝ) : ℂ) by push_cast; ring, hre_eq]
        congr 1; ring
      have heq_real :
          (1 / (2 * Real.pi)) * ∫ t : ℝ, Real.exp (-c * t ^ 2) * ‖φ t‖ ^ 2 =
            ∫ x in Set.Ioc 0 L, ∫ y in Set.Ioc 0 L,
              g x * g y * (Real.exp (-(y - x) ^ 2 / (4 * c)) / Real.sqrt (4 * Real.pi * c)) := by
        have hswap := integral_integral_swap hint_g
        have h1 : (((1 / (2 * Real.pi)) * ∫ t : ℝ, Real.exp (-c * t ^ 2) * ‖φ t‖ ^ 2 : ℝ) : ℂ) =
            (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, ((Real.exp (-c * t ^ 2) * ‖φ t‖ ^ 2 : ℝ) : ℂ) := by
          have hint_t : Integrable fun t : ℝ ↦ Real.exp (-c * t ^ 2) * ‖φ t‖ ^ 2 := by
            refine ((integrable_exp_neg_mul_sq hc).const_mul ((M * L) ^ 2)).mono' ?_
              (.of_forall fun t ↦ ?_)
            · have hphi_cont : Continuous φ := by
                refine continuous_of_dominated (bound := fun _ : ℝ ↦ M) ?_ ?_
                  (integrableOn_const hvol_lt.ne) ?_
                · intro t
                  exact ((Complex.continuous_ofReal.measurable.comp
                    (hf_meas.mul (Real.continuous_exp.measurable.comp
                      (measurable_const.mul measurable_id)))).mul
                    (Complex.continuous_exp.measurable.comp
                      (measurable_const.mul
                        Complex.continuous_ofReal.measurable))).aestronglyMeasurable
                · intro t
                  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
                  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                    show -(t : ℂ) * Complex.I * (x : ℂ) = ((-(t * x) : ℝ) : ℂ) * Complex.I by
                      push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
                  exact hg_bdd x hx
                · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x _
                  fun_prop
              exact (by fun_prop : Continuous fun t ↦
                Real.exp (-c * t ^ 2) * ‖φ t‖ ^ 2).aestronglyMeasurable
            · rw [Real.norm_of_nonneg (by positivity)]
              have := pow_le_pow_left₀ (norm_nonneg _) (hphi_le t) 2
              calc Real.exp (-c * t ^ 2) * ‖φ t‖ ^ 2
                  ≤ Real.exp (-c * t ^ 2) * (M * L) ^ 2 := by gcongr
                _ = (M * L) ^ 2 * Real.exp (-c * t ^ 2) := by ring
          have hcom := Complex.ofRealCLM.integral_comp_comm hint_t
          rw [Complex.ofReal_mul]
          simpa [Complex.ofRealCLM_apply] using congrArg ((1 / (2 * Real.pi : ℂ)) * ·) hcom.symm
        have h2 :
            (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, ((Real.exp (-c * t ^ 2) * ‖φ t‖ ^ 2 : ℝ) : ℂ) =
              ((∫ x in Set.Ioc 0 L, ∫ y in Set.Ioc 0 L, g x * g y *
                (Real.exp (-(y - x) ^ 2 / (4 * c)) /
                  Real.sqrt (4 * Real.pi * c)) : ℝ) : ℂ) := by
          simp_rw [hsq_eq, hvol_prod]
          rw [← hswap, ← integral_const_mul]
          have hinner (p : ℝ × ℝ) :
              (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ,
                ((g p.1 * g p.2 : ℝ) : ℂ) *
                  (Complex.exp (Complex.I * ((p.2 - p.1 : ℝ) : ℂ) * t) *
                    Complex.exp (-(c : ℂ) * (t : ℂ) ^ 2)) =
              ((g p.1 * g p.2 * (Real.exp (-(p.2 - p.1) ^ 2 / (4 * c)) /
                  Real.sqrt (4 * Real.pi * c)) : ℝ) : ℂ) := by
            rw [integral_const_mul, mul_left_comm, hkern p.1 p.2, ← Complex.ofReal_mul]
          simp_rw [hinner]
          have hint_xy : Integrable (fun p : ℝ × ℝ ↦
                g p.1 * g p.2 * (Real.exp (-(p.2 - p.1) ^ 2 / (4 * c)) /
                  Real.sqrt (4 * Real.pi * c)))
              ((volume.restrict (Set.Ioc 0 L)).prod (volume.restrict (Set.Ioc 0 L))) := by
            refine (integrable_const (M ^ 2 / Real.sqrt (4 * Real.pi * c))).mono' ?_ ?_
            · have hg_m : Measurable g := hf_meas.mul
                (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
              exact (by fun_prop : Measurable fun p : ℝ × ℝ ↦
                g p.1 * g p.2 * (Real.exp (-(p.2 - p.1) ^ 2 / (4 * c)) /
                  Real.sqrt (4 * Real.pi * c))).aestronglyMeasurable
            · rw [Measure.prod_restrict]
              filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (div_pos (Real.exp_pos _)
                (Real.sqrt_pos.mpr (by positivity)))]
              have he1 : Real.exp (-(p.2 - p.1) ^ 2 / (4 * c)) ≤ 1 :=
                Real.exp_le_one_iff.mpr
                  (div_nonpos_of_nonpos_of_nonneg
                    (by nlinarith [sq_nonneg (p.2 - p.1)]) (by positivity))
              have hgg := mul_le_mul (hg_bdd p.1 hp.1) (hg_bdd p.2 hp.2) (abs_nonneg _) hM
              calc |g p.1| * |g p.2| *
                    (Real.exp (-(p.2 - p.1) ^ 2 / (4 * c)) / Real.sqrt (4 * Real.pi * c))
                  ≤ (M * M) * (1 / Real.sqrt (4 * Real.pi * c)) :=
                    mul_le_mul hgg (div_le_div_of_nonneg_right he1 (Real.sqrt_nonneg _))
                      (by positivity) (by positivity)
                _ = M ^ 2 / Real.sqrt (4 * Real.pi * c) := by ring
          have hcom := Complex.ofRealCLM.integral_comp_comm hint_xy
          simpa [Complex.ofRealCLM_apply, integral_prod _ hint_xy] using hcom
        exact Complex.ofReal_injective (h1.trans h2)
      rw [heq_real]
      let K (x y : ℝ) : ℝ := Real.exp (-(y - x) ^ 2 / (4 * c)) / Real.sqrt (4 * Real.pi * c)
      have hK_nonneg (x y : ℝ) : 0 ≤ K x y := by dsimp only [K]; positivity
      have hK_int (x : ℝ) : ∫ y : ℝ, K x y = 1 := by
        dsimp only [K]
        rw [integral_div]
        have hshift : ∫ y : ℝ, Real.exp (-(y - x) ^ 2 / (4 * c)) =
            ∫ u : ℝ, Real.exp (-(4 * c)⁻¹ * u ^ 2) := by
          have h := integral_sub_right_eq_self (μ := (volume : Measure ℝ))
            (fun u : ℝ ↦ Real.exp (-(4 * c)⁻¹ * u ^ 2)) x
          refine (integral_congr_ae (.of_forall fun y ↦ ?_)).trans h
          congr 1; ring
        rw [hshift, integral_gaussian (4 * c)⁻¹, div_inv_eq_mul,
          show Real.pi * (4 * c) = 4 * Real.pi * c by ring,
          div_self (Real.sqrt_pos.mpr (by positivity)).ne']
      have hK_le (x : ℝ) : ∫ y in Set.Ioc 0 L, K x y ≤ 1 := by
        rw [← hK_int x]
        refine setIntegral_le_integral ?_ (.of_forall fun y ↦ hK_nonneg x y)
        have h := (integrable_exp_neg_mul_sq (by positivity : 0 < (4 * c)⁻¹)).comp_sub_right x
        refine (h.div_const (Real.sqrt (4 * Real.pi * c))).congr (.of_forall fun y ↦ ?_)
        dsimp only [K, Function.comp_apply]; congr 2; ring
      have hg_sq_int : IntegrableOn (fun x ↦ g x ^ 2) (Set.Ioc 0 L) volume := by
        refine (integrableOn_const hvol_lt.ne (C := M ^ 2)).mono' ?_ ?_
        · have hg_m : Measurable g := hf_meas.mul
            (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
          exact (hg_m.pow_const 2).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hg_bdd x hx) 2
      have hf_sq_int : IntegrableOn (fun x ↦ f x ^ 2) (Set.Ioc 0 L) volume := by
        refine (integrableOn_const hvol_lt.ne (C := M ^ 2)).mono'
          (hf_meas.pow_const 2).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hf_bdd x hx) 2
      have hK_bdd (x y : ℝ) : K x y ≤ (Real.sqrt (4 * Real.pi * c))⁻¹ := by
        dsimp only [K]
        rw [div_eq_mul_inv]
        calc Real.exp (-(y - x) ^ 2 / (4 * c)) * (Real.sqrt (4 * Real.pi * c))⁻¹
            ≤ 1 * (Real.sqrt (4 * Real.pi * c))⁻¹ :=
              mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr
                (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (y - x)]) (by positivity)))
                (by positivity)
          _ = (Real.sqrt (4 * Real.pi * c))⁻¹ := one_mul _
      have hint_term (F : ℝ × ℝ → ℝ) (hFm : Measurable F)
          (hFb : ∀ p ∈ Set.Ioc 0 L ×ˢ Set.Ioc 0 L,
            |F p| ≤ M ^ 2 * (Real.sqrt (4 * Real.pi * c))⁻¹) :
          Integrable F ((volume.restrict (Set.Ioc 0 L)).prod (volume.restrict (Set.Ioc 0 L))) := by
        refine (integrable_const (M ^ 2 * (Real.sqrt (4 * Real.pi * c))⁻¹)).mono'
          hFm.aestronglyMeasurable ?_
        rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
        rw [Real.norm_eq_abs]; exact hFb p hp
      have hg_m : Measurable g := hf_meas.mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
      have hK_m : Measurable (Function.uncurry K) :=
        (by dsimp only [Function.uncurry, K]; fun_prop : Continuous (Function.uncurry K)).measurable
      have hint_1 := hint_term (fun p ↦ g p.1 * g p.2 * K p.1 p.2) (by fun_prop) fun p hp ↦ by
        rw [abs_mul, abs_mul, abs_of_nonneg (hK_nonneg _ _)]
        exact mul_le_mul (mul_le_mul (hg_bdd p.1 hp.1) (hg_bdd p.2 hp.2) (abs_nonneg _) hM |>.trans
          (by rw [sq])) (hK_bdd _ _) (hK_nonneg _ _) (by positivity)
      have hint_2 := hint_term (fun p ↦ (g p.1 ^ 2 / 2) * K p.1 p.2) (by fun_prop) fun p hp ↦ by
        rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (hK_nonneg _ _)]
        have h1 : g p.1 ^ 2 / 2 ≤ M ^ 2 := by
          have : g p.1 ^ 2 ≤ M ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg_bdd p.1 hp.1) 2
          linarith [sq_nonneg M]
        exact mul_le_mul h1 (hK_bdd _ _) (hK_nonneg _ _) (by positivity)
      have hint_3 := hint_term (fun p ↦ (g p.2 ^ 2 / 2) * K p.1 p.2) (by fun_prop) fun p hp ↦ by
        rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (hK_nonneg _ _)]
        have h1 : g p.2 ^ 2 / 2 ≤ M ^ 2 := by
          have : g p.2 ^ 2 ≤ M ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg_bdd p.2 hp.2) 2
          linarith [sq_nonneg M]
        exact mul_le_mul h1 (hK_bdd _ _) (hK_nonneg _ _) (by positivity)
      have hsymm :
          ∫ p : ℝ × ℝ, (g p.2 ^ 2 / 2) * K p.1 p.2 ∂((volume.restrict (Set.Ioc 0 L)).prod
              (volume.restrict (Set.Ioc 0 L))) =
            ∫ p : ℝ × ℝ, (g p.1 ^ 2 / 2) * K p.1 p.2 ∂((volume.restrict (Set.Ioc 0 L)).prod
              (volume.restrict (Set.Ioc 0 L))) := by
        rw [integral_prod _ hint_3, integral_prod _ hint_2, integral_integral_swap hint_3]
        refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦
          setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
        have hKsym : K y x = K x y := by
          dsimp only [K]; congr 2; ring
        rw [hKsym]
      calc ∫ x in Set.Ioc 0 L, ∫ y in Set.Ioc 0 L, g x * g y * K x y
          = ∫ p : ℝ × ℝ, g p.1 * g p.2 * K p.1 p.2 ∂((volume.restrict (Set.Ioc 0 L)).prod
              (volume.restrict (Set.Ioc 0 L))) := (integral_prod _ hint_1).symm
        _ ≤ ∫ p : ℝ × ℝ, ((g p.1 ^ 2 / 2) * K p.1 p.2 + (g p.2 ^ 2 / 2) * K p.1 p.2)
              ∂((volume.restrict (Set.Ioc 0 L)).prod (volume.restrict (Set.Ioc 0 L))) := by
            refine integral_mono hint_1 (hint_2.add hint_3) fun p ↦ ?_
            have hsq : 0 ≤ (g p.1 - g p.2) ^ 2 := sq_nonneg _
            have ham : g p.1 * g p.2 ≤ g p.1 ^ 2 / 2 + g p.2 ^ 2 / 2 := by linarith
            calc g p.1 * g p.2 * K p.1 p.2
                ≤ (g p.1 ^ 2 / 2 + g p.2 ^ 2 / 2) * K p.1 p.2 :=
                  mul_le_mul_of_nonneg_right ham (hK_nonneg _ _)
              _ = (g p.1 ^ 2 / 2) * K p.1 p.2 + (g p.2 ^ 2 / 2) * K p.1 p.2 := by ring
        _ = 2 * ∫ p : ℝ × ℝ, (g p.1 ^ 2 / 2) * K p.1 p.2
              ∂((volume.restrict (Set.Ioc 0 L)).prod (volume.restrict (Set.Ioc 0 L))) := by
            rw [integral_add hint_2 hint_3, hsymm, two_mul]
        _ = ∫ x in Set.Ioc 0 L, g x ^ 2 * ∫ y in Set.Ioc 0 L, K x y := by
            rw [integral_prod _ hint_2, ← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
            dsimp only
            rw [integral_const_mul]; ring
        _ ≤ ∫ x in Set.Ioc 0 L, g x ^ 2 := by
            refine setIntegral_mono_on ?_ hg_sq_int measurableSet_Ioc fun x _ ↦ ?_
            · refine (hg_sq_int).mono' ?_ ?_
              · have hcont : Continuous fun x : ℝ ↦ ∫ y in Set.Ioc 0 L, K x y := by
                  refine continuous_of_dominated
                    (bound := fun _ ↦ (Real.sqrt (4 * Real.pi * c))⁻¹)
                    (fun x ↦ (by dsimp only [K]; fun_prop :
                      Continuous fun y ↦ K x y).aestronglyMeasurable)
                    (fun x ↦ Eventually.of_forall fun y ↦ by
                      rw [Real.norm_of_nonneg (hK_nonneg x y)]; exact hK_bdd x y)
                    (integrableOn_const hvol_lt.ne)
                    (Eventually.of_forall fun y ↦ (by dsimp only [K]; fun_prop :
                      Continuous fun x ↦ K x y))
                exact ((hg_m.pow_const 2).mul hcont.measurable).aestronglyMeasurable
              · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x _
                rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
                  (setIntegral_nonneg measurableSet_Ioc fun y _ ↦ hK_nonneg x y))]
                calc g x ^ 2 * ∫ y in Set.Ioc 0 L, K x y ≤ g x ^ 2 * 1 :=
                      mul_le_mul_of_nonneg_left (hK_le x) (sq_nonneg _)
                  _ = g x ^ 2 := mul_one _
            · calc g x ^ 2 * ∫ y in Set.Ioc 0 L, K x y ≤ g x ^ 2 * 1 :=
                    mul_le_mul_of_nonneg_left (hK_le x) (sq_nonneg _)
                _ = g x ^ 2 := mul_one _
        _ ≤ ∫ x in Set.Ioc 0 L, f x ^ 2 := by
            refine setIntegral_mono_on hg_sq_int hf_sq_int measurableSet_Ioc fun x hx ↦ ?_
            dsimp only [g]
            rw [mul_pow]
            calc f x ^ 2 * Real.exp (-c * x) ^ 2 ≤ f x ^ 2 * 1 ^ 2 :=
                  mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (Real.exp_pos _).le
                      (Real.exp_le_one_iff.mpr (by nlinarith [hx.1])) 2) (sq_nonneg _)
              _ = f x ^ 2 := by ring
    calc ∫ x in Set.Ioc 0 L, ∫ y in Set.Ioc 0 L, f x * f y * Real.airyAi (x + y + s)
        ≤ |∫ x in Set.Ioc 0 L, ∫ y in Set.Ioc 0 L, f x * f y * Real.airyAi (x + y + s)| :=
          le_abs_self _
      _ ≤ Real.exp (c ^ 3 / 3 - c * s) *
            ((1 / (2 * Real.pi)) * ∫ t : ℝ, Real.exp (-c * t ^ 2) * ‖φ t‖ ^ 2) := hnorm_le
      _ ≤ Real.exp (c ^ 3 / 3 - c * s) * ∫ x in Set.Ioc 0 L, f x ^ 2 :=
          mul_le_mul_of_nonneg_left hgauss_le (Real.exp_pos _).le
  have hlim : Tendsto (fun c : ℝ ↦ Real.exp (c ^ 3 / 3 - c * s) * ∫ x in Set.Ioc 0 L, f x ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ x in Set.Ioc 0 L, f x ^ 2)) := by
    have hcont : Continuous fun c : ℝ ↦
        Real.exp (c ^ 3 / 3 - c * s) * ∫ x in Set.Ioc 0 L, f x ^ 2 := by fun_prop
    have h0 := (hcont.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using h0
  exact ge_of_tendsto hlim (by
    filter_upwards [self_mem_nhdsWithin] with c hc
    exact hbound_c c hc)

/-- **Under standard Lean axioms, nonnegativity of `tracyWidomGOECdf`**:
for every `s : ℝ`, `0 ≤ tracyWidomGOECdf s`. -/
theorem tracyWidomGOECdf_nonneg (s : ℝ) : 0 ≤ tracyWidomGOECdf s := by
  let h : ℕ → ℝ := fun N ↦ (Real.sqrt ((N : ℝ) + 1))⁻¹
  have hh_pos (N : ℕ) : 0 < h N := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hh_le_one (N : ℕ) : h N ≤ 1 := by
    dsimp only [h]
    refine inv_le_one_of_one_le₀ ?_
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((N : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  have hh_lim : Tendsto h atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hNh_top : Tendsto (fun N : ℕ ↦ (N : ℝ) * h N) atTop atTop := by
    have hdom : ∀ᶠ N : ℕ in atTop, Real.sqrt ((N : ℝ) + 1) / 2 ≤ (N : ℝ) * h N := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      dsimp only [h]
      have hle : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      rw [div_le_iff₀ two_pos, ← div_eq_mul_inv, mul_comm _ (2 : ℝ), ← mul_div_assoc,
        le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)), Real.mul_self_sqrt (by positivity)]
      linarith
    exact tendsto_atTop_mono' atTop hdom
      ((Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).atTop_div_const two_pos)
  let G : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ := fun N ↦
    Matrix.of fun i j ↦
      (h N)⁻¹ * ∫ x in Set.Ioc ((i : ℝ) * h N) (((i : ℝ) + 1) * h N),
        ∫ y in Set.Ioc ((j : ℝ) * h N) (((j : ℝ) + 1) * h N), Real.airyAi (x + y + s)
  have hdet_nonneg (N : ℕ) : 0 ≤ (1 - G N).det := by
    refine Matrix.PosSemidef.det_nonneg ?_
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
      congr 1
      ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, G, Matrix.of_apply]
      congr 1
      have hint : Integrable (Function.uncurry fun x y : ℝ ↦ Real.airyAi (x + y + s))
          ((volume.restrict (Set.Ioc ((j : ℝ) * h N) (((j : ℝ) + 1) * h N))).prod
            (volume.restrict (Set.Ioc ((i : ℝ) * h N) (((i : ℝ) + 1) * h N)))) := by
        rw [Measure.prod_restrict]
        exact ((Real.continuous_airyAi.comp
          ((continuous_fst.add continuous_snd).add continuous_const)).continuousOn
            |>.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
            (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      rw [integral_integral_swap hint]
      refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦
        setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ by ring_nf
    · intro v
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, sub_nonneg]
      let f : ℝ → ℝ := fun x ↦
        ∑ i : Fin N, (Set.Ioc ((i : ℝ) * h N) (((i : ℝ) + 1) * h N)).indicator
          (fun _ ↦ v i / Real.sqrt (h N)) x
      have hf_meas : Measurable f :=
        Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator measurableSet_Ioc
      let M : ℝ := ∑ i : Fin N, |v i| / Real.sqrt (h N)
      have hf_bdd : ∀ x ∈ Set.Ioc 0 ((N : ℝ) * h N), |f x| ≤ M := fun x _ ↦ by
        dsimp only [f, M]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        by_cases hx : x ∈ Set.Ioc ((i : ℝ) * h N) (((i : ℝ) + 1) * h N)
        · rw [Set.indicator_of_mem hx, abs_div, abs_of_pos (Real.sqrt_pos.mpr (hh_pos N))]
        · rw [Set.indicator_of_notMem hx, abs_zero]; positivity
      have hquad := airyHankel_quad_le s (by positivity : 0 ≤ (N : ℝ) * h N) f hf_meas M hf_bdd
      let I (i : Fin N) : Set ℝ := Set.Ioc ((i : ℝ) * h N) (((i : ℝ) + 1) * h N)
      have hU : Set.Ioc 0 ((N : ℝ) * h N) = ⋃ i ∈ (Finset.univ : Finset (Fin N)), I i := by
        ext x
        simp only [Set.mem_Ioc, Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, I]
        constructor
        · intro ⟨h1, h2⟩
          obtain ⟨hlt, hm⟩ := mem_Ioc_of_pos_le (N := N) (hh_pos N) h1 h2
          exact ⟨⟨cellIdx N (h N) x, hlt⟩, hm⟩
        · rintro ⟨i, h1, h2⟩
          refine ⟨lt_of_le_of_lt (by positivity) h1, h2.trans ?_⟩
          have : ((i : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast i.isLt
          nlinarith
      have hdisj : Pairwise (Function.onFun Disjoint I) := by
        intro i₁ i₂ hne
        rw [Function.onFun, Set.disjoint_left]
        intro x h1 h2
        exact hne (Fin.ext ((cellIdx_eq_of_mem_Ioc (hh_pos N) i₁ h1).symm.trans
          (cellIdx_eq_of_mem_Ioc (hh_pos N) i₂ h2)))
      have hf_on (i : Fin N) : ∀ x ∈ I i, f x = v i / Real.sqrt (h N) := by
        intro x hx
        dsimp only [f]
        rw [Finset.sum_eq_single i]
        · exact Set.indicator_of_mem hx _
        · intro j _ hj
          exact Set.indicator_of_notMem (fun hjx ↦ Set.disjoint_left.mp (hdisj hj) hjx hx) _
        · intro hi; exact absurd (Finset.mem_univ _) hi
      have hl2 : ∫ x in Set.Ioc 0 ((N : ℝ) * h N), f x ^ 2 = v ⬝ᵥ v := by
        rw [hU, MeasureTheory.integral_biUnion_finset _ (fun _ _ ↦ measurableSet_Ioc)
          (fun i₁ _ i₂ _ hne ↦ hdisj hne) fun i _ ↦ ?_]
        · simp only [dotProduct]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [setIntegral_congr_fun measurableSet_Ioc (fun x hx ↦ by rw [hf_on i x hx]),
            setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by linarith [hh_pos N]), div_pow,
            Real.sq_sqrt (hh_pos N).le]
          have : (((i : ℝ) + 1) * h N - (i : ℝ) * h N) = h N := by ring
          rw [this]; field_simp [(hh_pos N).ne']
        · have hvol : volume (I i) < ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
          exact (integrableOn_const (C := (v i / Real.sqrt (h N)) ^ 2) hvol.ne).congr_fun
            (fun x hx ↦ by rw [hf_on i x hx]) measurableSet_Ioc
      have hbil : ∫ x in Set.Ioc 0 ((N : ℝ) * h N), ∫ y in Set.Ioc 0 ((N : ℝ) * h N),
            f x * f y * Real.airyAi (x + y + s) = v ⬝ᵥ (G N *ᵥ v) := by
        have hinner (x : ℝ) :
            ∫ y in Set.Ioc 0 ((N : ℝ) * h N), f x * f y * Real.airyAi (x + y + s) =
              ∑ j : Fin N, ∫ y in I j, f x * (v j / Real.sqrt (h N)) * Real.airyAi (x + y + s) := by
          rw [hU, MeasureTheory.integral_biUnion_finset _ (fun _ _ ↦ measurableSet_Ioc)
            (fun j₁ _ j₂ _ hne ↦ hdisj hne) fun j _ ↦ ?_]
          · refine Finset.sum_congr rfl fun j _ ↦
              setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ by rw [hf_on j y hy]
          · have hcont_j : Continuous fun y : ℝ ↦
                f x * (v j / Real.sqrt (h N)) * Real.airyAi (x + y + s) := by fun_prop
            exact hcont_j.integrableOn_Ioc.congr_fun
              (fun y hy ↦ by rw [hf_on j y hy]) measurableSet_Ioc
        simp_rw [hinner]
        have hcont_cell (i j : Fin N) : Continuous fun x : ℝ ↦
            ∫ y in I j, (v i / Real.sqrt (h N)) * (v j / Real.sqrt (h N)) *
              Real.airyAi (x + y + s) := by
          have hvol : volume (I j) < ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
          refine continuous_iff_continuousAt.mpr fun x₀ ↦
            continuousAt_of_dominated (bound := fun _ ↦
                |(v i / Real.sqrt (h N)) * (v j / Real.sqrt (h N))| *
                  (Real.exp ((1 : ℝ) ^ 3 / 3) / (2 * Real.sqrt (Real.pi * 1)) *
                    Real.exp (-(x₀ - 1 + s))))
              (Eventually.of_forall fun x ↦ (by fun_prop : Continuous fun y ↦
                (v i / Real.sqrt (h N)) * (v j / Real.sqrt (h N)) *
                  Real.airyAi (x + y + s)).aestronglyMeasurable)
              (by
                filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
                filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
                have hx_lo : x₀ - 1 ≤ x := by
                  have : |x - x₀| < 1 := by simpa [Real.dist_eq] using hx
                  linarith [(abs_lt.mp this).1]
                have hy0 : 0 ≤ y := le_of_lt (lt_of_le_of_lt (by positivity) hy.1)
                rw [Real.norm_eq_abs, abs_mul]
                have hAi := bbp_abs_Ai_le_exp zero_lt_one (x + y + s)
                have hex : Real.exp (-1 * (x + y + s)) ≤ Real.exp (-(x₀ - 1 + s)) :=
                  Real.exp_le_exp.mpr (by linarith)
                calc |(v i / Real.sqrt (h N)) * (v j / Real.sqrt (h N))| *
                      |Real.airyAi (x + y + s)|
                    ≤ |(v i / Real.sqrt (h N)) * (v j / Real.sqrt (h N))| *
                        (Real.exp ((1 : ℝ) ^ 3 / 3) / (2 * Real.sqrt (Real.pi * 1)) *
                          Real.exp (-1 * (x + y + s))) := by gcongr
                  _ ≤ _ := by gcongr)
              (integrableOn_const hvol.ne)
              (Eventually.of_forall fun y ↦ (by fun_prop : Continuous fun x ↦
                (v i / Real.sqrt (h N)) * (v j / Real.sqrt (h N)) *
                  Real.airyAi (x + y + s)).continuousAt)
        rw [hU, MeasureTheory.integral_biUnion_finset _ (fun _ _ ↦ measurableSet_Ioc)
          (fun i₁ _ i₂ _ hne ↦ hdisj hne) fun i _ ↦ ?_]
        · simp only [dotProduct, Matrix.mulVec, G, Matrix.of_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [setIntegral_congr_fun measurableSet_Ioc fun x hx ↦
            Finset.sum_congr rfl fun j _ ↦ setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ by
              rw [hf_on i x hx]]
          rw [integral_finsetSum _ fun j _ ↦ (hcont_cell i j).integrableOn_Ioc]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hconst : ∀ x ∈ I i,
              ∫ y in I j, (v i / Real.sqrt (h N)) * (v j / Real.sqrt (h N)) *
                Real.airyAi (x + y + s) =
              (v i * v j * (h N)⁻¹) * ∫ y in I j, Real.airyAi (x + y + s) := by
            intro x _
            rw [integral_const_mul]
            congr 1
            rw [show (v i / Real.sqrt (h N)) * (v j / Real.sqrt (h N)) =
                v i * v j / (Real.sqrt (h N) * Real.sqrt (h N)) by ring,
              Real.mul_self_sqrt (hh_pos N).le, div_eq_mul_inv]
          rw [setIntegral_congr_fun measurableSet_Ioc hconst, integral_const_mul]; ring
        · exact integrable_finsetSum _ fun j _ ↦
            (hcont_cell i j).integrableOn_Ioc.congr_fun
              (fun x hx ↦ setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ by rw [hf_on i x hx])
              measurableSet_Ioc
      linarith
  have hlim : Tendsto (fun N : ℕ ↦ bbpFredDet (stepKernel (G N) (h N)) 0) atTop
      (nhds (tracyWidomGOECdf s)) := by
    rw [tracyWidomGOECdf_eq_fredholmDet]
    let C1 : ℝ := Real.exp ((1 : ℝ) ^ 3 / 3) / (2 * Real.sqrt (Real.pi * 1))
    let A : ℝ := C1 * Real.exp (1 - s)
    refine tendsto_fredholmDet_of_row_exp_bound (l := atTop) (s := 0) (c := 1) (A := A)
      zero_lt_one (by positivity) (fun N ↦ measurable_stepKernel (G N) (hh_pos N)) ?_ ?_
    · refine Eventually.of_forall fun N x hx y hy ↦ ?_
      rw [stepKernel_def]
      split_ifs with hx' hy'
      · simp only [G, Matrix.of_apply]
        set ix := cellIdx N (h N) x
        set iy := cellIdx N (h N) y
        have hmx := (mem_Ioc_of_pos_le (N := N) (hh_pos N) hx'.1 hx'.2.1).2
        have hvol_i : volume (Set.Ioc ((ix : ℝ) * h N) (((ix : ℝ) + 1) * h N)) < ⊤ := by
          rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
        have hvol_j : volume (Set.Ioc ((iy : ℝ) * h N) (((iy : ℝ) + 1) * h N)) < ⊤ := by
          rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
        have hle_in (u : ℝ) (hu : u ∈ Set.Ioc ((ix : ℝ) * h N) (((ix : ℝ) + 1) * h N)) :
            |∫ v in Set.Ioc ((iy : ℝ) * h N) (((iy : ℝ) + 1) * h N), Real.airyAi (u + v + s)| ≤
              h N * (A * Real.exp (-1 * x)) := by
          calc |∫ v in Set.Ioc ((iy : ℝ) * h N) (((iy : ℝ) + 1) * h N), Real.airyAi (u + v + s)|
              ≤ ∫ v in Set.Ioc ((iy : ℝ) * h N) (((iy : ℝ) + 1) * h N),
                  |Real.airyAi (u + v + s)| := abs_integral_le_integral_abs
            _ ≤ ∫ _v in Set.Ioc ((iy : ℝ) * h N) (((iy : ℝ) + 1) * h N),
                  (A * Real.exp (-1 * x)) := by
                refine setIntegral_mono_on
                  (by fun_prop : Continuous fun v : ℝ ↦
                    |Real.airyAi (u + v + s)|).integrableOn_Ioc
                  (integrableOn_const hvol_j.ne) measurableSet_Ioc fun v hv ↦ ?_
                have hAi := bbp_abs_Ai_le_exp zero_lt_one (u + v + s)
                have hv0 : 0 ≤ v := le_of_lt (lt_of_le_of_lt (by positivity) hv.1)
                have hu_lo : x - 1 ≤ u := by linarith [hu.1, hmx.2, hh_le_one N]
                have hex : Real.exp (-1 * (u + v + s)) ≤
                    Real.exp (1 - s) * Real.exp (-1 * x) := by
                  rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
                calc |Real.airyAi (u + v + s)|
                    ≤ C1 * Real.exp (-1 * (u + v + s)) := hAi
                  _ ≤ C1 * (Real.exp (1 - s) * Real.exp (-1 * x)) := by gcongr
                  _ = A * Real.exp (-1 * x) := by dsimp only [A]; ring
            _ = h N * (A * Real.exp (-1 * x)) := by
                rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
                  ENNReal.toReal_ofReal (by linarith [hh_pos N])]
                congr 1; ring
        rw [← mul_assoc, abs_mul,
          abs_of_pos (mul_pos (inv_pos.mpr (hh_pos N)) (inv_pos.mpr (hh_pos N)))]
        have houter :
            |∫ u in Set.Ioc ((ix : ℝ) * h N) (((ix : ℝ) + 1) * h N),
              ∫ v in Set.Ioc ((iy : ℝ) * h N) (((iy : ℝ) + 1) * h N), Real.airyAi (u + v + s)| ≤
            h N * (h N * (A * Real.exp (-1 * x))) := by
          have hcont : Continuous fun u : ℝ ↦
              ∫ v in Set.Ioc ((iy : ℝ) * h N) (((iy : ℝ) + 1) * h N), Real.airyAi (u + v + s) := by
            refine continuous_iff_continuousAt.mpr fun u₀ ↦
              continuousAt_of_dominated (bound := fun _ ↦ C1 * Real.exp (-(u₀ - 1 + s)))
                (Eventually.of_forall fun u ↦ (by fun_prop : Continuous fun v ↦
                  Real.airyAi (u + v + s)).aestronglyMeasurable)
                (by
                  filter_upwards [Metric.ball_mem_nhds u₀ zero_lt_one] with u hu
                  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
                  have hu_lo : u₀ - 1 ≤ u := by
                    have : |u - u₀| < 1 := by simpa [Real.dist_eq] using hu
                    linarith [(abs_lt.mp this).1]
                  have hv0 : 0 ≤ v := le_of_lt (lt_of_le_of_lt (by positivity) hv.1)
                  rw [Real.norm_eq_abs]
                  calc |Real.airyAi (u + v + s)| ≤ C1 * Real.exp (-1 * (u + v + s)) :=
                        bbp_abs_Ai_le_exp zero_lt_one _
                    _ ≤ C1 * Real.exp (-(u₀ - 1 + s)) := by gcongr; linarith)
                (integrableOn_const hvol_j.ne)
                (Eventually.of_forall fun v ↦ (by fun_prop : Continuous fun u ↦
                  Real.airyAi (u + v + s)).continuousAt)
          calc |∫ u in Set.Ioc ((ix : ℝ) * h N) (((ix : ℝ) + 1) * h N),
                  ∫ v in Set.Ioc ((iy : ℝ) * h N) (((iy : ℝ) + 1) * h N),
                    Real.airyAi (u + v + s)|
              ≤ ∫ u in Set.Ioc ((ix : ℝ) * h N) (((ix : ℝ) + 1) * h N),
                  |∫ v in Set.Ioc ((iy : ℝ) * h N) (((iy : ℝ) + 1) * h N),
                    Real.airyAi (u + v + s)| := abs_integral_le_integral_abs
            _ ≤ ∫ _u in Set.Ioc ((ix : ℝ) * h N) (((ix : ℝ) + 1) * h N),
                  (h N * (A * Real.exp (-1 * x))) :=
                setIntegral_mono_on hcont.abs.integrableOn_Ioc (integrableOn_const hvol_i.ne)
                  measurableSet_Ioc hle_in
            _ = h N * (h N * (A * Real.exp (-1 * x))) := by
                rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
                  ENNReal.toReal_ofReal (by linarith [hh_pos N])]
                congr 1; ring
        calc (h N)⁻¹ * (h N)⁻¹ * |∫ u in Set.Ioc ((ix : ℝ) * h N) (((ix : ℝ) + 1) * h N),
              ∫ v in Set.Ioc ((iy : ℝ) * h N) (((iy : ℝ) + 1) * h N), Real.airyAi (u + v + s)|
            ≤ (h N)⁻¹ * (h N)⁻¹ * (h N * (h N * (A * Real.exp (-1 * x)))) := by gcongr
          _ = A * Real.exp (-1 * x) := by field_simp [(hh_pos N).ne']
      · simp only [abs_zero]; positivity
      · simp only [abs_zero]; positivity
    · intro x hx y hy
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hcont := Metric.continuousAt_iff.mp
        (Real.continuous_airyAi.continuousAt (x := x + y + s)) (ε / 2) (half_pos hε)
      obtain ⟨δ, hδ, hAi_close⟩ := hcont
      have hev : ∀ᶠ N : ℕ in atTop,
          x ≤ (N : ℝ) * h N ∧ y ≤ (N : ℝ) * h N ∧ 2 * h N < δ := by
        refine (hNh_top.eventually (eventually_ge_atTop x)).and
          (((hNh_top.eventually (eventually_ge_atTop y)).and
            (hh_lim.eventually (Metric.ball_mem_nhds 0 (half_pos hδ)))).mono fun N hN ↦ ?_)
        obtain ⟨h1, h2⟩ := hN
        have h3 : h N < δ / 2 := by
          rw [Real.dist_eq, sub_zero, abs_of_pos (hh_pos N)] at h2
          exact h2
        exact ⟨h1, by linarith⟩
      rw [Filter.eventually_atTop] at hev
      obtain ⟨N₀, hN₀⟩ := hev
      refine ⟨N₀, fun N hN ↦ ?_⟩
      obtain ⟨hxN, hyN, h2h⟩ := hN₀ N hN
      obtain ⟨hix, hmx⟩ := mem_Ioc_of_pos_le (N := N) (hh_pos N) hx hxN
      obtain ⟨hiy, hmy⟩ := mem_Ioc_of_pos_le (N := N) (hh_pos N) hy hyN
      set ix := cellIdx N (h N) x
      set iy := cellIdx N (h N) y
      rw [Real.dist_eq]
      have hcx : 0 < x ∧ x ≤ (N : ℝ) * h N ∧ cellIdx N (h N) x < N := ⟨hx, hxN, hix⟩
      have hcy : 0 < y ∧ y ≤ (N : ℝ) * h N ∧ cellIdx N (h N) y < N := ⟨hy, hyN, hiy⟩
      rw [stepKernel_def, dite_eq_left_of_eq_true (eq_true hcx),
        dite_eq_left_of_eq_true (eq_true hcy)]
      simp only [G, Matrix.of_apply]
      have hvol_i : volume (Set.Ioc ((ix : ℝ) * h N) (((ix : ℝ) + 1) * h N)) < ⊤ := by
        rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
      have hvol_j : volume (Set.Ioc ((iy : ℝ) * h N) (((iy : ℝ) + 1) * h N)) < ⊤ := by
        rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
      have hvol_i_real : (volume (Set.Ioc ((ix : ℝ) * h N) (((ix : ℝ) + 1) * h N))).toReal =
          h N := by
        rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith [hh_pos N])]; ring
      have hvol_j_real : (volume (Set.Ioc ((iy : ℝ) * h N) (((iy : ℝ) + 1) * h N))).toReal =
          h N := by
        rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith [hh_pos N])]; ring
      have hconst_int :
          Real.airyAi (x + y + s) =
            (h N)⁻¹ * ((h N)⁻¹ * ∫ _u in Set.Ioc ((ix : ℝ) * h N) (((ix : ℝ) + 1) * h N),
              ∫ _v in Set.Ioc ((iy : ℝ) * h N) (((iy : ℝ) + 1) * h N),
                Real.airyAi (x + y + s)) := by
        simp only [setIntegral_const, smul_eq_mul, Measure.real_def, hvol_i_real, hvol_j_real]
        field_simp [(hh_pos N).ne']
      have hclose_pt : ∀ u ∈ Set.Ioc ((ix : ℝ) * h N) (((ix : ℝ) + 1) * h N),
          ∀ v ∈ Set.Ioc ((iy : ℝ) * h N) (((iy : ℝ) + 1) * h N),
            |Real.airyAi (u + v + s) - Real.airyAi (x + y + s)| ≤ ε / 2 := by
        intro u hu v hv
        have hdu : |u - x| ≤ h N :=
          abs_le.mpr ⟨by linarith [hu.1, hmx.2], by linarith [hu.2, hmx.1]⟩
        have hdv : |v - y| ≤ h N :=
          abs_le.mpr ⟨by linarith [hv.1, hmy.2], by linarith [hv.2, hmy.1]⟩
        have hdist : dist (u + v + s) (x + y + s) < δ := by
          rw [Real.dist_eq, show u + v + s - (x + y + s) = (u - x) + (v - y) by ring]
          exact (abs_add_le _ _).trans_lt (by linarith)
        exact le_of_lt (by simpa [Real.dist_eq] using hAi_close hdist)
      have hdiff_eq :
          (h N)⁻¹ * ((h N)⁻¹ * ∫ u in Set.Ioc ((ix : ℝ) * h N) (((ix : ℝ) + 1) * h N),
              ∫ v in Set.Ioc ((iy : ℝ) * h N) (((iy : ℝ) + 1) * h N), Real.airyAi (u + v + s)) -
            Real.airyAi (x + y + s) =
          (h N)⁻¹ * ((h N)⁻¹ * ∫ u in Set.Ioc ((ix : ℝ) * h N) (((ix : ℝ) + 1) * h N),
              ∫ v in Set.Ioc ((iy : ℝ) * h N) (((iy : ℝ) + 1) * h N),
                (Real.airyAi (u + v + s) - Real.airyAi (x + y + s))) := by
        conv_lhs => rw [hconst_int]
        rw [← mul_sub, ← mul_sub]
        congr 2
        have hcont_u : Continuous fun u : ℝ ↦
            ∫ v in Set.Ioc ((iy : ℝ) * h N) (((iy : ℝ) + 1) * h N), Real.airyAi (u + v + s) := by
          refine continuous_iff_continuousAt.mpr fun u₀ ↦
            continuousAt_of_dominated (bound := fun _ ↦ C1 * Real.exp (-(u₀ - 1 + s)))
              (Eventually.of_forall fun u ↦ (by fun_prop : Continuous fun v ↦
                Real.airyAi (u + v + s)).aestronglyMeasurable)
              (by
                filter_upwards [Metric.ball_mem_nhds u₀ zero_lt_one] with u hu
                filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
                have hu_lo : u₀ - 1 ≤ u := by
                  have : |u - u₀| < 1 := by simpa [Real.dist_eq] using hu
                  linarith [(abs_lt.mp this).1]
                have hv0 : 0 ≤ v := le_of_lt (lt_of_le_of_lt (by positivity) hv.1)
                rw [Real.norm_eq_abs]
                calc |Real.airyAi (u + v + s)| ≤ C1 * Real.exp (-1 * (u + v + s)) :=
                      bbp_abs_Ai_le_exp zero_lt_one _
                  _ ≤ C1 * Real.exp (-(u₀ - 1 + s)) := by gcongr; linarith)
              (integrableOn_const hvol_j.ne)
              (Eventually.of_forall fun v ↦ (by fun_prop : Continuous fun u ↦
                Real.airyAi (u + v + s)).continuousAt)
        rw [← integral_sub hcont_u.integrableOn_Ioc (integrableOn_const hvol_i.ne)]
        refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
        have hint_v : IntegrableOn (fun v : ℝ ↦ Real.airyAi (u + v + s))
            (Set.Ioc ((iy : ℝ) * h N) (((iy : ℝ) + 1) * h N)) volume :=
          (by fun_prop : Continuous fun v : ℝ ↦ Real.airyAi (u + v + s)).integrableOn_Ioc
        rw [← integral_sub hint_v (integrableOn_const hvol_j.ne)]
      rw [hdiff_eq, ← mul_assoc, abs_mul,
        abs_of_pos (mul_pos (inv_pos.mpr (hh_pos N)) (inv_pos.mpr (hh_pos N)))]
      have hinner_le (u : ℝ) (hu : u ∈ Set.Ioc ((ix : ℝ) * h N) (((ix : ℝ) + 1) * h N)) :
          |∫ v in Set.Ioc ((iy : ℝ) * h N) (((iy : ℝ) + 1) * h N),
              (Real.airyAi (u + v + s) - Real.airyAi (x + y + s))| ≤ h N * (ε / 2) := by
        calc |∫ v in Set.Ioc ((iy : ℝ) * h N) (((iy : ℝ) + 1) * h N),
                (Real.airyAi (u + v + s) - Real.airyAi (x + y + s))|
            ≤ ∫ v in Set.Ioc ((iy : ℝ) * h N) (((iy : ℝ) + 1) * h N),
                |Real.airyAi (u + v + s) - Real.airyAi (x + y + s)| := abs_integral_le_integral_abs
          _ ≤ ∫ _v in Set.Ioc ((iy : ℝ) * h N) (((iy : ℝ) + 1) * h N), (ε / 2) :=
              setIntegral_mono_on
                (by fun_prop : Continuous fun v : ℝ ↦
                  |Real.airyAi (u + v + s) - Real.airyAi (x + y + s)|).integrableOn_Ioc
                (integrableOn_const hvol_j.ne) measurableSet_Ioc (hclose_pt u hu)
          _ = h N * (ε / 2) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol_j_real]
      have hcont_diff : Continuous fun u : ℝ ↦
          ∫ v in Set.Ioc ((iy : ℝ) * h N) (((iy : ℝ) + 1) * h N),
            (Real.airyAi (u + v + s) - Real.airyAi (x + y + s)) := by
        refine continuous_iff_continuousAt.mpr fun u₀ ↦
          continuousAt_of_dominated
            (bound := fun _ ↦ C1 * Real.exp (-(u₀ - 1 + s)) + |Real.airyAi (x + y + s)|)
            (Eventually.of_forall fun u ↦ (by fun_prop : Continuous fun v ↦
              Real.airyAi (u + v + s) - Real.airyAi (x + y + s)).aestronglyMeasurable)
            (by
              filter_upwards [Metric.ball_mem_nhds u₀ zero_lt_one] with u hu
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
              have hu_lo : u₀ - 1 ≤ u := by
                have : |u - u₀| < 1 := by simpa [Real.dist_eq] using hu
                linarith [(abs_lt.mp this).1]
              have hv0 : 0 ≤ v := le_of_lt (lt_of_le_of_lt (by positivity) hv.1)
              rw [Real.norm_eq_abs]
              have hAi : |Real.airyAi (u + v + s)| ≤ C1 * Real.exp (-(u₀ - 1 + s)) :=
                (bbp_abs_Ai_le_exp zero_lt_one _).trans (by gcongr; linarith)
              exact (abs_sub _ _).trans (by gcongr))
            (integrableOn_const hvol_j.ne)
            (Eventually.of_forall fun v ↦ (by fun_prop : Continuous fun u ↦
              Real.airyAi (u + v + s) - Real.airyAi (x + y + s)).continuousAt)
      have houter :
          |∫ u in Set.Ioc ((ix : ℝ) * h N) (((ix : ℝ) + 1) * h N),
            ∫ v in Set.Ioc ((iy : ℝ) * h N) (((iy : ℝ) + 1) * h N),
              (Real.airyAi (u + v + s) - Real.airyAi (x + y + s))| ≤ h N * (h N * (ε / 2)) := by
        calc |∫ u in Set.Ioc ((ix : ℝ) * h N) (((ix : ℝ) + 1) * h N),
                ∫ v in Set.Ioc ((iy : ℝ) * h N) (((iy : ℝ) + 1) * h N),
                  (Real.airyAi (u + v + s) - Real.airyAi (x + y + s))|
            ≤ ∫ u in Set.Ioc ((ix : ℝ) * h N) (((ix : ℝ) + 1) * h N),
                |∫ v in Set.Ioc ((iy : ℝ) * h N) (((iy : ℝ) + 1) * h N),
                  (Real.airyAi (u + v + s) - Real.airyAi (x + y + s))| :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _u in Set.Ioc ((ix : ℝ) * h N) (((ix : ℝ) + 1) * h N), (h N * (ε / 2)) :=
              setIntegral_mono_on hcont_diff.abs.integrableOn_Ioc (integrableOn_const hvol_i.ne)
                measurableSet_Ioc hinner_le
          _ = h N * (h N * (ε / 2)) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol_i_real]
      have hle_half : (h N)⁻¹ * (h N)⁻¹ *
          |∫ u in Set.Ioc ((ix : ℝ) * h N) (((ix : ℝ) + 1) * h N),
            ∫ v in Set.Ioc ((iy : ℝ) * h N) (((iy : ℝ) + 1) * h N),
              (Real.airyAi (u + v + s) - Real.airyAi (x + y + s))| ≤ ε / 2 := by
        calc (h N)⁻¹ * (h N)⁻¹ *
              |∫ u in Set.Ioc ((ix : ℝ) * h N) (((ix : ℝ) + 1) * h N),
                ∫ v in Set.Ioc ((iy : ℝ) * h N) (((iy : ℝ) + 1) * h N),
                  (Real.airyAi (u + v + s) - Real.airyAi (x + y + s))|
            ≤ (h N)⁻¹ * (h N)⁻¹ * (h N * (h N * (ε / 2))) := by gcongr
          _ = ε / 2 := by field_simp [(hh_pos N).ne']
      linarith
  refine ge_of_tendsto hlim (Eventually.of_forall fun N ↦ ?_)
  rw [fredholmDet_stepKernel_eq_det_one_sub (G N) (hh_pos N)]
  exact hdet_nonneg N

end ProbabilityTheory
