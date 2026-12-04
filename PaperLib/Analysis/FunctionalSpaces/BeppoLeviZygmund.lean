module

public import PaperLib.Analysis.FunctionalSpaces.BeppoLeviRepresentative
public import PaperLib.Analysis.FunctionalSpaces.NormedZygmund

import PaperLib.Analysis.FunctionalSpaces.ZygmundClass
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.TestFunction
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Planar Beppo–Levi Zygmund Embedding and Triangle Error Bounds

Global Zygmund embedding `BL_2(E) ↪ Λ_*(E)` and local triangle interpolation error bounds for 2D
Beppo–Levi distributions (`finrank ℝ E = 2`), built over
`PaperLib.Analysis.FunctionalSpaces.BeppoLeviRepresentative`:

* `MeasureTheory.secondDiff_beppoLeviRep`: exact Fourier-integral formula for the symmetric second
  difference `TauCeti.secondDiff (beppoLeviRep hdim hu) x h` with sinc kernel.
* `MeasureTheory.beppoLeviZygmundConst`, `MeasureTheory.isZygmundWith_beppoLeviRep`,
  `MeasureTheory.isZygmundWith_beppoLeviRealRep`: global Zygmund embedding with explicit universal
  constant `√(π + 4 / π³)`.
* `MeasureTheory.abs_le_of_isZygmundWith_of_eq_zero_triangle`,
  `MeasureTheory.beppoLeviRealRep_triangle_error_bound`: local triangle error bound for Zygmund and
  planar Beppo–Levi functions vanishing at three triangle vertices.
* `MeasureTheory.exists_beppoLeviRealRep_pos_finTwo`: non-degenerate planar Gaussian witness.
-/

public section
noncomputable section

namespace MeasureTheory

open FourierTransform Metric Set TemperedDistribution TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace LineDeriv NNReal Real SchwartzMap
  Topology

/-! ### 1. Exact `secondDiff` Identity and 2D Zygmund Embedding -/

section ZygmundEmbedding

private lemma fourierChar_coe_eq (t : ℝ) :
    (𝐞 t : ℂ) = Complex.exp (↑(2 * Real.pi * t) * Complex.I) := Real.fourierChar_apply t

private lemma fourierChar_smul_eq (t : ℝ) (z : ℂ) :
    𝐞 t • z = Complex.exp (↑(2 * Real.pi * t) * Complex.I) * z := by
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]

private lemma continuous_fourierChar_coe : Continuous (fun t : ℝ ↦ (𝐞 t : ℂ)) := by
  simp_rw [Real.fourierChar_apply]; fun_prop

private lemma secondDiff_eq_integral_deriv_deriv {φ : ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) :
    φ 1 + φ (-1) - 2 * φ 0 =
      ∫ s in Icc (-1 : ℝ) 1, ((1 - |s| : ℝ) : ℂ) * deriv (deriv φ) s := by
  have hφ1 : ContDiff ℝ 1 (deriv φ) := hφ.deriv'
  have hd1 (s : ℝ) : HasDerivAt φ (deriv φ s) s := (hφ.differentiable (by norm_num) s).hasDerivAt
  have hd2 (s : ℝ) : HasDerivAt (deriv φ) (deriv (deriv φ) s) s :=
    (hφ1.differentiable (by norm_num) s).hasDerivAt
  have hcont2 : Continuous (deriv (deriv φ)) := hφ1.continuous_deriv (by norm_num)
  have hint_pos : ∫ s in (0 : ℝ)..1, ((1 - s : ℝ) : ℂ) * deriv (deriv φ) s =
      φ 1 - φ 0 - deriv φ 0 := by
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun s : ℝ ↦ ((1 - s : ℝ) : ℂ)) (u' := fun _ : ℝ ↦ (-1 : ℂ))
      (v := deriv φ) (v' := deriv (deriv φ))
      (fun s _ ↦ ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).ofReal_comp.congr_deriv
        (by simp))
      (fun s _ ↦ hd2 s) intervalIntegrable_const (hcont2.intervalIntegrable 0 1)
    have hint_d : ∫ s in (0 : ℝ)..1, (-1 : ℂ) * deriv φ s = -(φ 1 - φ 0) := by
      simp_rw [neg_one_mul, intervalIntegral.integral_neg]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd1 s)
        (hφ1.continuous.intervalIntegrable 0 1)]
    rw [hibp, hint_d]; simp; ring
  have hint_neg : ∫ s in (-1 : ℝ)..0, ((1 + s : ℝ) : ℂ) * deriv (deriv φ) s =
      φ (-1) - φ 0 + deriv φ 0 := by
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun s : ℝ ↦ ((1 + s : ℝ) : ℂ)) (u' := fun _ : ℝ ↦ (1 : ℂ))
      (v := deriv φ) (v' := deriv (deriv φ))
      (fun s _ ↦ ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).ofReal_comp.congr_deriv
        (by simp))
      (fun s _ ↦ hd2 s) intervalIntegrable_const (hcont2.intervalIntegrable (-1) 0)
    have hint_d : ∫ s in (-1 : ℝ)..0, (1 : ℂ) * deriv φ s = φ 0 - φ (-1) := by
      simp_rw [one_mul]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd1 s)
        (hφ1.continuous.intervalIntegrable (-1) 0)
    rw [hibp, hint_d]; simp; ring
  have hI (a b : ℝ) : IntervalIntegrable (fun s : ℝ ↦ ((1 - |s| : ℝ) : ℂ) * deriv (deriv φ) s)
      volume a b :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_abs)).mul
      hcont2).intervalIntegrable a b
  have heq_neg : ∫ s in (-1 : ℝ)..0, ((1 - |s| : ℝ) : ℂ) * deriv (deriv φ) s =
      ∫ s in (-1 : ℝ)..0, ((1 + s : ℝ) : ℂ) * deriv (deriv φ) s :=
    intervalIntegral.integral_congr_ae (.of_forall fun s hs ↦ by
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hs; rw [abs_of_nonpos hs.2, sub_neg_eq_add])
  have heq_pos : ∫ s in (0 : ℝ)..1, ((1 - |s| : ℝ) : ℂ) * deriv (deriv φ) s =
      ∫ s in (0 : ℝ)..1, ((1 - s : ℝ) : ℂ) * deriv (deriv φ) s :=
    intervalIntegral.integral_congr_ae (.of_forall fun s hs ↦ by
      rw [uIoc_of_le zero_le_one] at hs; rw [abs_of_nonneg hs.1.le])
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hI (-1) 0) (hI 0 1), heq_neg, heq_pos,
    hint_neg, hint_pos]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma fourierChar_secondDiff_eq (h ξ : E) :
    (𝐞 ⟪h, ξ⟫_ℝ : ℂ) + (𝐞 (-⟪h, ξ⟫_ℝ) : ℂ) - 2 =
      ((-4 * Real.sin (Real.pi * ⟪ξ, h⟫_ℝ) ^ 2 : ℝ) : ℂ) := by
  have hc : (𝐞 ⟪h, ξ⟫_ℝ : ℂ) + (𝐞 (-⟪h, ξ⟫_ℝ) : ℂ) =
      ((2 * Real.cos (2 * Real.pi * ⟪h, ξ⟫_ℝ) : ℝ) : ℂ) := by
    rw [fourierChar_coe_eq, fourierChar_coe_eq]; simp only [mul_neg, Complex.ofReal_neg, neg_mul]
    rw [Complex.exp_mul_I, ← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    push_cast; ring
  rw [hc, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_sub]; congr 1
  rw [real_inner_comm h ξ, show 2 * Real.pi * ⟪h, ξ⟫_ℝ = 2 * (Real.pi * ⟪h, ξ⟫_ℝ) by ring,
    Real.cos_two_mul]
  linarith [Real.sin_sq_add_cos_sq (Real.pi * ⟪h, ξ⟫_ℝ)]

private lemma fourierChar_secondDiff_mul_highMultiplier (h ξ : E) :
    ((𝐞 ⟪h, ξ⟫_ℝ : ℂ) + (𝐞 (-⟪h, ξ⟫_ℝ) : ℂ) - 2) * beppoLeviHighMultiplier ξ =
      (1 - beppoLeviLowMultiplier ξ) *
        (((Real.sin (Real.pi * ⟪ξ, h⟫_ℝ) / (Real.pi * ‖ξ‖)) ^ 2 : ℝ) : ℂ) := by
  rw [fourierChar_secondDiff_eq]
  by_cases hξ : ξ = 0
  · subst hξ; simp [beppoLeviHighMultiplier_zero]
  · rw [beppoLeviHighMultiplier_def]
    have hden : (-((2 * Real.pi * ‖ξ‖) ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast neg_ne_zero.2 (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero two_ne_zero
        Real.pi_ne_zero) (norm_ne_zero_iff.2 hξ)))
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have hnx : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hξ)
    push_cast; field_simp [hden, hpi, hnx]; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma integral_one_sub_abs_mul_fourierChar (h ξ : E) :
    (∫ s in Icc (-1 : ℝ) 1, ((1 - |s| : ℝ) : ℂ) * (𝐞 ⟪s • h, ξ⟫_ℝ : ℂ)) *
        TauCeti.hessianSymbol h h ξ =
      (((Real.sin (Real.pi * ⟪ξ, h⟫_ℝ) / (Real.pi * ‖ξ‖)) ^ 2 : ℝ) : ℂ) := by
  by_cases ha : ⟪ξ, h⟫_ℝ = 0
  · simp [ha, TauCeti.hessianSymbol_apply]
  have hξ : ξ ≠ 0 := fun h0 ↦ ha (by simp [h0])
  let a : ℝ := ⟪h, ξ⟫_ℝ
  have ha' : a ≠ 0 := by simpa [a, real_inner_comm] using ha
  let φ : ℝ → ℂ := fun s ↦ Complex.exp ((2 * Real.pi * a : ℂ) * (s : ℂ) * Complex.I)
  have hφ_eq : ∀ s : ℝ, (𝐞 (s * a) : ℂ) = φ s := fun s ↦ by
    rw [fourierChar_coe_eq]; congr 1; push_cast; ring
  have hφ_cd : ContDiff ℝ 2 φ :=
    ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const).cexp
  have hd1 : deriv φ = fun s : ℝ ↦ (2 * Real.pi * a * Complex.I : ℂ) * φ s := funext fun s ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ (2 * Real.pi * a : ℂ) * (t : ℂ) * Complex.I)
        (2 * Real.pi * a * Complex.I) s := by
      simpa using ((hasDerivAt_id s).ofReal_comp.const_mul (2 * Real.pi * a : ℂ)).mul_const
        Complex.I
    exact (hlin.cexp.deriv).trans (mul_comm _ _)
  have hd2 : deriv (deriv φ) = fun s : ℝ ↦ -((2 * Real.pi * a : ℂ) ^ 2) * φ s := funext fun s ↦ by
    have hdφ : HasDerivAt φ ((2 * Real.pi * a * Complex.I : ℂ) * φ s) s := by
      rw [← congrFun hd1 s]; exact (hφ_cd.differentiable (by norm_num) s).hasDerivAt
    rw [hd1, (hdφ.const_mul _).deriv, ← mul_assoc]
    congr 1; linear_combination (2 * Real.pi * a : ℂ) ^ 2 * Complex.I_sq
  have hid' : φ 1 + φ (-1) - 2 * φ 0 =
      -((2 * Real.pi * a : ℂ) ^ 2) * ∫ s in Icc (-1 : ℝ) 1, ((1 - |s| : ℝ) : ℂ) * φ s := by
    rw [secondDiff_eq_integral_deriv_deriv hφ_cd, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Icc fun s _ ↦ by rw [congrFun hd2 s]; ring
  have hdiff_val : φ 1 + φ (-1) - 2 * φ 0 = ((-4 * Real.sin (Real.pi * a) ^ 2 : ℝ) : ℂ) := by
    rw [← hφ_eq 1, ← hφ_eq (-1), ← hφ_eq 0, one_mul, neg_one_mul, zero_mul]
    simpa [a, real_inner_comm] using fourierChar_secondDiff_eq h ξ
  have hcoef : -((2 * Real.pi * a : ℂ) ^ 2) ≠ 0 := neg_ne_zero.2 (pow_ne_zero 2
    (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
      (Complex.ofReal_ne_zero.2 ha')))
  have hint_val : ∫ s in Icc (-1 : ℝ) 1, ((1 - |s| : ℝ) : ℂ) * (𝐞 ⟪s • h, ξ⟫_ℝ : ℂ) =
      (((Real.sin (Real.pi * a) / (Real.pi * a)) ^ 2 : ℝ) : ℂ) := by
    rw [show (∫ s in Icc (-1 : ℝ) 1, ((1 - |s| : ℝ) : ℂ) * (𝐞 ⟪s • h, ξ⟫_ℝ : ℂ)) =
        ∫ s in Icc (-1 : ℝ) 1, ((1 - |s| : ℝ) : ℂ) * φ s from
      setIntegral_congr_fun measurableSet_Icc fun s _ ↦ by rw [real_inner_smul_left, hφ_eq s]]
    refine mul_left_cancel₀ hcoef ?_
    rw [← hid', hdiff_val]; push_cast; field_simp [Real.pi_ne_zero, ha']; ring
  rw [hint_val, TauCeti.hessianSymbol_apply, show ⟪ξ, h⟫_ℝ = a by rw [real_inner_comm]]
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hn : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hξ)
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha'
  field_simp [hpi, hn, haC]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_sincKernel_le (h ξ : E) :
    ‖(((Real.sin (Real.pi * ⟪ξ, h⟫_ℝ) / (Real.pi * ‖ξ‖)) ^ 2 : ℝ) : ℂ)‖ ≤ ‖h‖ ^ 2 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hξ : ξ = 0
  · subst hξ; simp
  have hsin : |Real.sin (Real.pi * ⟪ξ, h⟫_ℝ)| ≤ Real.pi * ‖ξ‖ * ‖h‖ :=
    (Real.abs_sin_le_abs (x := Real.pi * ⟪ξ, h⟫_ℝ)).trans <| by
      rw [abs_mul, abs_of_pos Real.pi_pos, mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ξ h) Real.pi_pos.le
  have hdiv : |Real.sin (Real.pi * ⟪ξ, h⟫_ℝ) / (Real.pi * ‖ξ‖)| ≤ ‖h‖ := by
    rw [abs_div, abs_of_pos (mul_pos Real.pi_pos (norm_pos_iff.2 hξ)),
      div_le_iff₀ (mul_pos Real.pi_pos (norm_pos_iff.2 hξ))]
    linarith
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hdiv 2

private lemma secondDiff_beppoLeviLowFreq {u : 𝓢'(E, ℂ)} (hu : IsBeppoLevi 2 u) (x h : E) :
    TauCeti.secondDiff (beppoLeviLowFreq u) x h = ∫ ξ : E, 𝐞 ⟪x, ξ⟫_ℝ •
      (beppoLeviLowMultiplier ξ * (((Real.sin (Real.pi * ⟪ξ, h⟫_ℝ) / (Real.pi * ‖ξ‖)) ^ 2 : ℝ) :
        ℂ)) • (𝓕 (beppoLeviLaplacianLp hu) : Lp ℂ 2 (volume : Measure E)) ξ := by
  let γ : ℝ → ℂ := fun s ↦ beppoLeviLowFreq u (x + s • h)
  have hcd_lo := beppoLeviLowFreq_contDiff u
  have hγ_cd : ContDiff ℝ 2 γ :=
    (hcd_lo.of_le (by simp)).comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hd1 : deriv γ = fun s : ℝ ↦ fderiv ℝ (beppoLeviLowFreq u) (x + s • h) h := funext fun s ↦
    ((hcd_lo.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      (by simpa using ((hasDerivAt_id s).smul_const h).const_add x)).deriv
  have hd2 (s : ℝ) : deriv (deriv γ) s =
      fderiv ℝ (fun y ↦ fderiv ℝ (beppoLeviLowFreq u) y h) (x + s • h) h := by
    have hcd1 : ContDiff ℝ ∞ fun y ↦ fderiv ℝ (beppoLeviLowFreq u) y h :=
      (hcd_lo.fderiv_right (by simp)).clm_apply contDiff_const
    rw [hd1]
    exact ((hcd1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      (by simpa using ((hasDerivAt_id s).smul_const h).const_add x)).deriv
  have hsd_eq : TauCeti.secondDiff (beppoLeviLowFreq u) x h = γ 1 + γ (-1) - 2 * γ 0 := by
    simp [TauCeti.secondDiff_apply, γ, Complex.real_smul, sub_eq_add_neg]
  let W : Lp ℂ 2 (volume : Measure E) := beppoLeviLaplacianLp hu
  let F : ℝ → E → ℂ := fun s ξ ↦ ((1 - |s| : ℝ) : ℂ) *
    (𝐞 ⟪x + s • h, ξ⟫_ℝ • (beppoLeviLowMultiplier ξ * TauCeti.hessianSymbol h h ξ) •
      (𝓕 W : Lp ℂ 2 volume) ξ)
  have heq_int : ∫ s in Icc (-1 : ℝ) 1, ((1 - |s| : ℝ) : ℂ) * deriv (deriv γ) s =
      ∫ s in Icc (-1 : ℝ) 1, ∫ ξ : E, F s ξ := setIntegral_congr_fun measurableSet_Icc
    fun s _ ↦ by rw [hd2 s, beppoLeviLowFreq_lineDerivOp_two hu h h (x + s • h), integral_const_mul]
  rw [hsd_eq, secondDiff_eq_integral_deriv_deriv hγ_cd, heq_int]
  have hlo_2 :
      MemLp (fun ξ : E ↦ beppoLeviLowMultiplier ξ * TauCeti.hessianSymbol h h ξ) 2 volume :=
    memLp_beppoLeviLowMultiplier_two.mul (TauCeti.memLp_hessianSymbol h h volume)
  have hξ_int : Integrable (fun ξ : E ↦
      ‖beppoLeviLowMultiplier ξ * TauCeti.hessianSymbol h h ξ * (𝓕 W : Lp ℂ 2 volume) ξ‖)
      volume := (memLp_one_iff_integrable.1 (hlo_2.smul (Lp.memLp (𝓕 W)))).norm
  have hF_meas : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume : Measure E)) := by
    have hF1 : AEStronglyMeasurable (fun p : ℝ × E ↦ ((1 - |p.1| : ℝ) : ℂ))
        ((volume.restrict (Icc (-1 : ℝ) 1)).prod volume) := ((Complex.continuous_ofReal.comp
      (continuous_const.sub continuous_abs)).comp continuous_fst).aestronglyMeasurable
    have hF2 : AEStronglyMeasurable (fun p : ℝ × E ↦ (𝐞 ⟪x + p.1 • h, p.2⟫_ℝ : ℂ))
        ((volume.restrict (Icc (-1 : ℝ) 1)).prod volume) := (continuous_fourierChar_coe.comp
      ((continuous_const.add (continuous_fst.smul continuous_const)).inner
        continuous_snd)).aestronglyMeasurable
    have hF3 : AEStronglyMeasurable (fun p : ℝ × E ↦ beppoLeviLowMultiplier p.2 *
        TauCeti.hessianSymbol h h p.2 * (𝓕 W : Lp ℂ 2 volume) p.2)
        ((volume.restrict (Icc (-1 : ℝ) 1)).prod volume) :=
      ((continuous_beppoLeviLowMultiplier.aestronglyMeasurable.mul
        (TauCeti.measurable_hessianSymbol h h).aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable (𝓕 W))).comp_snd
    exact (hF1.mul (hF2.mul hF3)).congr (.of_forall fun p ↦ by
      dsimp only [F, Function.uncurry, Pi.mul_apply]
      rw [fourierChar_smul_eq, ← fourierChar_coe_eq]; simp only [smul_eq_mul, mul_assoc])
  have hF_int : Integrable (Function.uncurry F)
      ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume : Measure E)) := by
    refine (Integrable.mul_prod (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne))
      hξ_int).mono' hF_meas ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)]
      with p hp1
    have h1s : ‖((1 - |p.1| : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 (abs_le.2 hp1))]
      linarith [abs_nonneg p.1]
    dsimp [Function.uncurry, F]; rw [norm_mul, Circle.norm_smul]
    have hnn : (0 : ℝ) ≤ ‖beppoLeviLowMultiplier p.2 * TauCeti.hessianSymbol h h p.2 *
        (𝓕 W : Lp ℂ 2 volume) p.2‖ := norm_nonneg _
    simpa [one_mul, smul_eq_mul] using mul_le_mul_of_nonneg_right h1s hnn
  rw [integral_integral_swap hF_int]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  have hfac : ∀ s : ℝ, F s ξ = (𝐞 ⟪x, ξ⟫_ℝ • beppoLeviLowMultiplier ξ • (𝓕 W : Lp ℂ 2 volume) ξ) *
      (((1 - |s| : ℝ) : ℂ) * (𝐞 ⟪s • h, ξ⟫_ℝ : ℂ) * TauCeti.hessianSymbol h h ξ) := fun s ↦ by
    dsimp only [F]; rw [fourierChar_smul_eq, fourierChar_smul_eq, fourierChar_coe_eq]
    simp only [smul_eq_mul, inner_add_left, mul_add, Complex.ofReal_add, add_mul]
    rw [Complex.exp_add]; ring
  have h1_ξ : (∫ s in Icc (-1 : ℝ) 1, F s ξ) = (𝐞 ⟪x, ξ⟫_ℝ • beppoLeviLowMultiplier ξ •
      (𝓕 W : Lp ℂ 2 volume) ξ) * ((∫ s in Icc (-1 : ℝ) 1, ((1 - |s| : ℝ) : ℂ) *
        (𝐞 ⟪s • h, ξ⟫_ℝ : ℂ)) * TauCeti.hessianSymbol h h ξ) := by
    simp_rw [hfac, integral_const_mul]; rw [integral_mul_const]
  dsimp only
  rw [h1_ξ, integral_one_sub_abs_mul_fourierChar h ξ, fourierChar_smul_eq, fourierChar_smul_eq]
  simp only [smul_eq_mul]; ring

/-- Exact Fourier-integral formula for the symmetric second difference of `beppoLeviRep`. -/
theorem secondDiff_beppoLeviRep {u : 𝓢'(E, ℂ)} (hdim : Module.finrank ℝ E = 2)
    (hu : IsBeppoLevi 2 u) (x h : E) :
    TauCeti.secondDiff (beppoLeviRep hdim hu) x h =
      ∫ ξ : E, 𝐞 ⟪x, ξ⟫_ℝ •
        (((Real.sin (Real.pi * ⟪ξ, h⟫_ℝ) / (Real.pi * ‖ξ‖)) ^ 2 : ℝ) : ℂ) •
          (𝓕 (beppoLeviLaplacianLp hu) : Lp ℂ 2 (volume : Measure E)) ξ := by
  obtain ⟨L, c₀, hrep⟩ := beppoLeviRep_eq_low_add_high_add_affine hdim hu
  let P : E →ᵃ[ℝ] ℂ :=
    { toFun := fun y ↦ L y + c₀, linear := L.toLinearMap
      map_vadd' := fun p v ↦ by simp [vadd_eq_add]; ring }
  have hrepP : beppoLeviRep hdim hu = fun y ↦ (beppoLeviLowFreq u y + beppoLeviHighFreq hu y) +
      P y := funext fun y ↦ by rw [hrep y]; simp [P, add_assoc]
  rw [hrepP, TauCeti.secondDiff_add, TauCeti.secondDiff_add, TauCeti.secondDiff_affineMap,
    add_zero, secondDiff_beppoLeviLowFreq hu x h]
  let W : Lp ℂ 2 (volume : Measure E) := beppoLeviLaplacianLp hu
  have hhi_int : Integrable (fun ξ : E ↦
      beppoLeviHighMultiplier ξ • (𝓕 W : Lp ℂ 2 volume) ξ) volume :=
    integrable_beppoLeviHighFreq_integrand hdim hu
  have hint_shift (y : E) : Integrable (fun ξ : E ↦
      𝐞 ⟪y, ξ⟫_ℝ • beppoLeviHighMultiplier ξ • (𝓕 W : Lp ℂ 2 volume) ξ) := by
    have hc : Continuous (fun ξ : E ↦ (𝐞 ⟪y, ξ⟫_ℝ : ℂ)) :=
      continuous_fourierChar_coe.comp (continuous_const.inner continuous_id)
    refine hhi_int.norm.mono' ((hc.aestronglyMeasurable.mul hhi_int.aestronglyMeasurable).congr
      (.of_forall fun ξ ↦ by
        dsimp only [Pi.mul_apply]; rw [fourierChar_smul_eq, ← fourierChar_coe_eq, smul_eq_mul]))
      (ae_of_all _ fun ξ ↦ by rw [Circle.norm_smul])
  let F_hi (ξ : E) : ℂ := 𝐞 ⟪x, ξ⟫_ℝ • ((1 - beppoLeviLowMultiplier ξ) *
    (((Real.sin (Real.pi * ⟪ξ, h⟫_ℝ) / (Real.pi * ‖ξ‖)) ^ 2 : ℝ) : ℂ)) • (𝓕 W : Lp ℂ 2 volume) ξ
  have hhi_integrand_eq : (fun ξ : E ↦
      (𝐞 ⟪x + h, ξ⟫_ℝ • beppoLeviHighMultiplier ξ • (𝓕 W : Lp ℂ 2 volume) ξ +
        𝐞 ⟪x - h, ξ⟫_ℝ • beppoLeviHighMultiplier ξ • (𝓕 W : Lp ℂ 2 volume) ξ) -
      (2 : ℂ) * (𝐞 ⟪x, ξ⟫_ℝ • beppoLeviHighMultiplier ξ • (𝓕 W : Lp ℂ 2 volume) ξ)) = F_hi := by
    ext ξ
    have hker : (𝐞 ⟪x + h, ξ⟫_ℝ : ℂ) + (𝐞 ⟪x - h, ξ⟫_ℝ : ℂ) - 2 * (𝐞 ⟪x, ξ⟫_ℝ : ℂ) =
        (𝐞 ⟪x, ξ⟫_ℝ : ℂ) * ((𝐞 ⟪h, ξ⟫_ℝ : ℂ) + (𝐞 (-⟪h, ξ⟫_ℝ) : ℂ) - 2) := by
      rw [fourierChar_coe_eq, fourierChar_coe_eq, fourierChar_coe_eq, fourierChar_coe_eq,
        fourierChar_coe_eq]
      simp only [inner_add_left, inner_sub_left, mul_add, mul_sub, mul_neg, Complex.ofReal_add,
        Complex.ofReal_sub, Complex.ofReal_neg, add_mul, sub_mul, Complex.exp_add, Complex.exp_sub]
      rw [neg_mul, Complex.exp_neg, div_eq_mul_inv]; ring
    dsimp only [F_hi]
    rw [fourierChar_smul_eq, fourierChar_smul_eq, fourierChar_smul_eq, fourierChar_smul_eq,
      ← fourierChar_coe_eq, ← fourierChar_coe_eq, ← fourierChar_coe_eq]
    simp only [smul_eq_mul]
    rw [show (𝐞 ⟪x + h, ξ⟫_ℝ : ℂ) * (beppoLeviHighMultiplier ξ * (𝓕 W : Lp ℂ 2 volume) ξ) +
          (𝐞 ⟪x - h, ξ⟫_ℝ : ℂ) * (beppoLeviHighMultiplier ξ * (𝓕 W : Lp ℂ 2 volume) ξ) -
          2 * ((𝐞 ⟪x, ξ⟫_ℝ : ℂ) * (beppoLeviHighMultiplier ξ * (𝓕 W : Lp ℂ 2 volume) ξ)) =
        ((𝐞 ⟪x + h, ξ⟫_ℝ : ℂ) + (𝐞 ⟪x - h, ξ⟫_ℝ : ℂ) - 2 * (𝐞 ⟪x, ξ⟫_ℝ : ℂ)) *
          beppoLeviHighMultiplier ξ * (𝓕 W : Lp ℂ 2 volume) ξ by ring,
      hker, mul_assoc, mul_assoc, ← mul_assoc _ (beppoLeviHighMultiplier ξ),
      fourierChar_secondDiff_mul_highMultiplier]
  have hhi_int2 : Integrable F_hi := hhi_integrand_eq ▸
    ((hint_shift (x + h)).add (hint_shift (x - h))).sub ((hint_shift x).const_mul (2 : ℂ))
  have hinv (y : E) : 𝓕⁻ (fun ξ : E ↦ beppoLeviHighMultiplier ξ • (𝓕 W : Lp ℂ 2 volume) ξ) y =
      ∫ ξ : E, 𝐞 ⟪y, ξ⟫_ℝ • beppoLeviHighMultiplier ξ • (𝓕 W : Lp ℂ 2 volume) ξ := by
    rw [Real.fourierInv_eq]
    exact integral_congr_ae (ae_of_all _ fun ξ ↦ by dsimp only; rw [real_inner_comm])
  have hhi_sd : TauCeti.secondDiff (beppoLeviHighFreq hu) x h = ∫ ξ : E, F_hi ξ := by
    simp only [TauCeti.secondDiff_apply, Complex.real_smul, Complex.ofReal_ofNat]
    rw [beppoLeviHighFreq_eq_fourierInv, beppoLeviHighFreq_eq_fourierInv,
      beppoLeviHighFreq_eq_fourierInv]
    have hsum_int : Integrable (fun ξ : E ↦
        𝐞 ⟪x + h, ξ⟫_ℝ • beppoLeviHighMultiplier ξ • (𝓕 W : Lp ℂ 2 volume) ξ +
        𝐞 ⟪x - h, ξ⟫_ℝ • beppoLeviHighMultiplier ξ • (𝓕 W : Lp ℂ 2 volume) ξ) :=
      (hint_shift (x + h)).add (hint_shift (x - h))
    rw [hinv (x + h), hinv (x - h), hinv x,
      ← integral_add (hint_shift (x + h)) (hint_shift (x - h)),
      ← integral_const_mul (2 : ℂ) _, ← integral_sub hsum_int ((hint_shift x).const_mul (2 : ℂ)),
      hhi_integrand_eq]
  have hlo_int : Integrable (fun ξ : E ↦ 𝐞 ⟪x, ξ⟫_ℝ • (beppoLeviLowMultiplier ξ *
      (((Real.sin (Real.pi * ⟪ξ, h⟫_ℝ) / (Real.pi * ‖ξ‖)) ^ 2 : ℝ) : ℂ)) •
        (𝓕 W : Lp ℂ 2 volume) ξ) := by
    have h1 : Integrable (fun ξ : E ↦ ‖beppoLeviLowMultiplier ξ‖ * ‖(𝓕 W : Lp ℂ 2 volume) ξ‖) :=
      memLp_one_iff_integrable.1 (memLp_beppoLeviLowMultiplier_two.norm.mul (Lp.memLp (𝓕 W)).norm)
    have hmeas : Measurable (fun ξ : E ↦
        (((Real.sin (Real.pi * ⟪ξ, h⟫_ℝ) / (Real.pi * ‖ξ‖)) ^ 2 : ℝ) : ℂ)) := by fun_prop
    have hc1 : Continuous (fun ξ : E ↦ (𝐞 ⟪x, ξ⟫_ℝ : ℂ)) :=
      continuous_fourierChar_coe.comp (continuous_const.inner continuous_id)
    refine (h1.const_mul (‖h‖ ^ 2)).mono' (((hc1.aestronglyMeasurable.mul
      (continuous_beppoLeviLowMultiplier.aestronglyMeasurable.mul hmeas.aestronglyMeasurable)).mul
        (Lp.aestronglyMeasurable (𝓕 W))).congr (.of_forall fun ξ ↦ by
      dsimp only [Pi.mul_apply]; rw [fourierChar_smul_eq, ← fourierChar_coe_eq]
      simp only [smul_eq_mul, mul_assoc])) (ae_of_all _ fun ξ ↦ ?_)
    rw [Circle.norm_smul, smul_eq_mul, norm_mul, norm_mul]
    calc ‖beppoLeviLowMultiplier ξ‖ *
            ‖(((Real.sin (Real.pi * ⟪ξ, h⟫_ℝ) / (Real.pi * ‖ξ‖)) ^ 2 : ℝ) : ℂ)‖ *
            ‖(𝓕 W : Lp ℂ 2 volume) ξ‖
        ≤ ‖beppoLeviLowMultiplier ξ‖ * ‖h‖ ^ 2 * ‖(𝓕 W : Lp ℂ 2 volume) ξ‖ := by
          gcongr; exact norm_sincKernel_le h ξ
      _ = ‖h‖ ^ 2 * (‖beppoLeviLowMultiplier ξ‖ * ‖(𝓕 W : Lp ℂ 2 volume) ξ‖) := by ring
  rw [hhi_sd, ← integral_add hlo_int hhi_int2]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only [F_hi]; rw [fourierChar_smul_eq, fourierChar_smul_eq, fourierChar_smul_eq]
  simp only [smul_eq_mul]; ring

/-- The explicit 2D Beppo–Levi–Zygmund embedding constant `√(π + 4 / π³)`. -/
def beppoLeviZygmundConst : ℝ := Real.sqrt (Real.pi + 4 / Real.pi ^ 3)

/-- Positivity of `beppoLeviZygmundConst`. -/
theorem beppoLeviZygmundConst_pos : 0 < beppoLeviZygmundConst :=
  Real.sqrt_pos.2 (by positivity)

private lemma memLp_two_sincKernel_and_norm_le (hdim : Module.finrank ℝ E = 2) {h : E}
    (hh : h ≠ 0) :
    let K : E → ℂ := fun ξ ↦ (((Real.sin (Real.pi * ⟪ξ, h⟫_ℝ) / (Real.pi * ‖ξ‖)) ^ 2 : ℝ) : ℂ)
    MemLp K 2 (volume : Measure E) ∧
      ∫ ξ : E, ‖K ξ‖ ^ 2 ≤ (Real.pi + 4 / Real.pi ^ 3) * ‖h‖ ^ 2 := by
  intro K
  have hmeas : AEStronglyMeasurable K (volume : Measure E) :=
    (by fun_prop : Measurable K).aestronglyMeasurable
  have hout : ∀ ξ ∉ closedBall (0 : E) (‖h‖⁻¹), ‖K ξ‖ ≤ (Real.pi ^ 2)⁻¹ * (‖ξ‖ ^ 2)⁻¹ :=
    fun ξ _ ↦ by
      dsimp [K]; rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), div_pow, mul_pow]
      exact (div_le_div_of_nonneg_right (Real.sin_sq_le_one _) (by positivity)).trans_eq (by ring)
  have hdy := memLp_two_and_integral_sq_le_of_dyadic_bound hdim hmeas
    (inv_pos.2 (norm_pos_iff.2 hh)) (by positivity) (fun ξ _ ↦ norm_sincKernel_le h ξ) hout
  refine ⟨hdy.1, hdy.2.trans_eq ?_⟩
  have hn : ‖h‖ ≠ 0 := norm_ne_zero_iff.2 hh
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hn, hpi]

private lemma norm_sq_Lp_two_real_eq_integral (f : Lp ℝ 2 (volume : Measure E)) :
    ‖f‖ ^ 2 = ∫ ξ : E, ‖f ξ‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun ξ ↦ by simp [sq])

/-- Global homogeneous Zygmund embedding `TauCeti.IsZygmundWith` for `beppoLeviRep hdim hu`
with sharp constant `beppoLeviZygmundConst * beppoLeviSeminorm hu`. -/
theorem isZygmundWith_beppoLeviRep {u : 𝓢'(E, ℂ)} (hdim : Module.finrank ℝ E = 2)
    (hu : IsBeppoLevi 2 u) :
    TauCeti.IsZygmundWith
      ⟨beppoLeviZygmundConst * beppoLeviSeminorm hu,
        mul_nonneg beppoLeviZygmundConst_pos.le (beppoLeviSeminorm_nonneg hu)⟩
      (beppoLeviRep hdim hu) := by
  refine ⟨continuous_beppoLeviRep hdim hu, fun x h ↦ ?_⟩
  by_cases hh : h = 0
  · subst hh; simp
  let K : E → ℂ := fun ξ ↦ (((Real.sin (Real.pi * ⟪ξ, h⟫_ℝ) / (Real.pi * ‖ξ‖)) ^ 2 : ℝ) : ℂ)
  obtain ⟨hK_mem, hK_int⟩ := memLp_two_sincKernel_and_norm_le hdim hh
  let W : Lp ℂ 2 (volume : Measure E) := beppoLeviLaplacianLp hu
  let KLp : Lp ℝ 2 (volume : Measure E) := hK_mem.norm.toLp _
  let WLp : Lp ℝ 2 (volume : Measure E) := (Lp.memLp (𝓕 W)).norm.toLp _
  have hKLp_ae : (KLp : E → ℝ) =ᵐ[volume] fun ξ ↦ ‖K ξ‖ := hK_mem.norm.coeFn_toLp
  have hWLp_ae : (WLp : E → ℝ) =ᵐ[volume] fun ξ ↦ ‖(𝓕 W : Lp ℂ 2 volume) ξ‖ :=
    (Lp.memLp (𝓕 W)).norm.coeFn_toLp
  have hKLp_norm : ‖KLp‖ ≤ beppoLeviZygmundConst * ‖h‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg beppoLeviZygmundConst_pos.le
      (norm_nonneg h)) ?_
    have hint : ∫ ξ : E, ‖KLp ξ‖ ^ 2 = ∫ ξ : E, ‖K ξ‖ ^ 2 := integral_congr_ae
      (hKLp_ae.mono fun ξ hξ ↦ by dsimp only; rw [hξ, Real.norm_of_nonneg (norm_nonneg _)])
    rw [norm_sq_Lp_two_real_eq_integral, hint, mul_pow, beppoLeviZygmundConst,
      Real.sq_sqrt (by positivity)]
    exact hK_int
  have hWLp_norm : ‖WLp‖ = beppoLeviSeminorm hu := by
    have hsq : ‖WLp‖ ^ 2 = ‖𝓕 W‖ ^ 2 := by
      rw [norm_sq_Lp_two_real_eq_integral, norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
        ← integral_re (L2.integrable_inner (𝕜 := ℂ) (𝓕 W) (𝓕 W))]
      exact integral_congr_ae (hWLp_ae.mono fun ξ hξ ↦ by
        dsimp only; rw [hξ, Real.norm_of_nonneg (norm_nonneg _), inner_self_eq_norm_sq_to_K]
        simp only [RCLike.re_to_complex]; norm_cast)
    rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq, Lp.norm_fourier_eq,
      beppoLeviSeminorm_two_eq_norm_laplacian hu]
  have hcs : ∫ ξ : E, ‖K ξ‖ * ‖(𝓕 W : Lp ℂ 2 volume) ξ‖ ≤
      beppoLeviZygmundConst * beppoLeviSeminorm hu * ‖h‖ := by
    have hint_eq : ∫ ξ : E, ‖K ξ‖ * ‖(𝓕 W : Lp ℂ 2 volume) ξ‖ = ⟪KLp, WLp⟫_ℝ := by
      rw [L2.inner_def]
      exact integral_congr_ae (hKLp_ae.mp (hWLp_ae.mono fun ξ hW hK ↦ by
        dsimp only; rw [hK, hW]; simp [mul_comm]))
    rw [hint_eq]
    exact (Real.le_norm_self _).trans ((norm_inner_le_norm KLp WLp).trans
      ((mul_le_mul_of_nonneg_right hKLp_norm (norm_nonneg _)).trans_eq
        (by rw [← hWLp_norm]; ring)))
  rw [secondDiff_beppoLeviRep hdim hu x h]
  refine (norm_integral_le_integral_norm _).trans ((integral_congr_ae (ae_of_all _ fun ξ ↦ ?_))
    |>.trans_le hcs)
  rw [Circle.norm_smul, smul_eq_mul, norm_mul]

private lemma isZygmundWith_toNNReal {V W : Type*} [NormedAddCommGroup V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {g : V → W} {C : ℝ} (hC : 0 ≤ C)
    (hg : TauCeti.IsZygmundWith ⟨C, hC⟩ g) : TauCeti.IsZygmundWith (Real.toNNReal C) g := by
  rwa [show Real.toNNReal C = ⟨C, hC⟩ from Subtype.ext (Real.coe_toNNReal C hC)]

/-- Every 2D Beppo–Levi distribution belongs globally to the homogeneous Zygmund class with
`IsZygmundWith (C * |u|_{BL_2})`. -/
theorem exists_zygmundConstant_beppoLeviRep (hdim : Module.finrank ℝ E = 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : 𝓢'(E, ℂ)} (hu : IsBeppoLevi 2 u),
      TauCeti.IsZygmundWith (Real.toNNReal (C * beppoLeviSeminorm hu)) (beppoLeviRep hdim hu) :=
  ⟨beppoLeviZygmundConst, beppoLeviZygmundConst_pos.le, fun hu ↦ by
    refine isZygmundWith_toNNReal _ (isZygmundWith_beppoLeviRep hdim hu)⟩

/-- Global homogeneous Zygmund embedding `TauCeti.IsZygmundWith` for `beppoLeviRealRep hdim hu`
with sharp constant `beppoLeviZygmundConst * beppoLeviSeminorm hu`. -/
theorem isZygmundWith_beppoLeviRealRep {u : 𝓢'(E, ℂ)} (hdim : Module.finrank ℝ E = 2)
    (hu : IsBeppoLevi 2 u) :
    TauCeti.IsZygmundWith
      ⟨beppoLeviZygmundConst * beppoLeviSeminorm hu,
        mul_nonneg beppoLeviZygmundConst_pos.le (beppoLeviSeminorm_nonneg hu)⟩
      (beppoLeviRealRep hdim hu) := by
  refine ⟨continuous_beppoLeviRealRep hdim hu, fun x h ↦ ?_⟩
  have hre : TauCeti.secondDiff (beppoLeviRealRep hdim hu) x h =
      (TauCeti.secondDiff (beppoLeviRep hdim hu) x h).re := by
    simp [TauCeti.secondDiff_apply, beppoLeviRealRep_def, Complex.real_smul]
  rw [hre, Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans
    ((isZygmundWith_beppoLeviRep hdim hu).norm_secondDiff_le x h)

/-- Real-valued 2D Beppo–Levi Zygmund embedding. -/
theorem exists_zygmundConstant_beppoLeviRealRep (hdim : Module.finrank ℝ E = 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : 𝓢'(E, ℂ)} (hu : IsBeppoLevi 2 u),
      TauCeti.IsZygmundWith (Real.toNNReal (C * beppoLeviSeminorm hu))
        (beppoLeviRealRep hdim hu) :=
  ⟨beppoLeviZygmundConst, beppoLeviZygmundConst_pos.le, fun hu ↦ by
    refine isZygmundWith_toNNReal _ (isZygmundWith_beppoLeviRealRep hdim hu)⟩

end ZygmundEmbedding

/-! ### 2. Triangle Error Bound and Planar Gaussian Witness -/

section TriangleError

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma abs_sub_affine_le_half_mul_dist_of_isZygmundWith {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {M : ℝ≥0} {g : V → ℝ}
    (hg : TauCeti.IsZygmundWith M g) {a b : V} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |g ((1 - t) • a + t • b) - ((1 - t) * g a + t * g b)| ≤
      (1 / 2 : ℝ) * (M : ℝ) * dist a b := by
  let φ : ℝ → ℝ := fun s ↦ g (a + s • (b - a))
  have hφ_diff : ∀ x h : ℝ, 0 < h → h ≤ (1 - 0) / 2 → x - h ∈ Icc (0 : ℝ) 1 →
      x + h ∈ Icc (0 : ℝ) 1 → |Real.secondDiff φ x h| ≤ ((M : ℝ) * dist a b) * h :=
    fun x h hh _ _ _ ↦ by
      have hsd : Real.secondDiff φ x h = TauCeti.secondDiff g (a + x • (b - a)) (h • (b - a)) := by
        simp only [φ, Real.secondDiff_apply, TauCeti.secondDiff_apply, add_smul, sub_smul,
          smul_eq_mul, add_assoc, add_sub_assoc]
      rw [hsd, ← Real.norm_eq_abs]
      refine (hg.norm_secondDiff_le _ _).trans_eq ?_
      rw [norm_smul, Real.norm_of_nonneg hh.le, dist_eq_norm', sub_eq_add_neg]; ring_nf
  have hφ_cont : Continuous φ :=
    hg.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hres := Real.abs_sub_affine_le_of_secondDiff_le zero_lt_one
    (mul_nonneg M.coe_nonneg dist_nonneg) hφ_cont.continuousOn hφ_diff ht
  have hpt : a + t • (b - a) = (1 - t) • a + t • b := by module
  dsimp only [φ] at hres
  rw [zero_smul, add_zero, one_smul, add_sub_cancel, hpt,
    show g a + (g b - g a) / (1 - 0) * (t - 0) = (1 - t) * g a + t * g b by ring] at hres
  linarith

/-- **Triangle interpolation error bound for Zygmund functions**: if `g : V → ℝ` satisfies
`TauCeti.IsZygmundWith M g` and vanishes at three vertices `v₀, v₁, v₂`, then at every point
`z ∈ convexHull ℝ {v₀, v₁, v₂}`, `|g z| ≤ M * max (dist v₀ v₁) (max (dist v₁ v₂) (dist v₀ v₂))`. -/
theorem abs_le_of_isZygmundWith_of_eq_zero_triangle {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {M : ℝ≥0} {g : V → ℝ} (hg : TauCeti.IsZygmundWith M g)
    {v₀ v₁ v₂ z : V} (hv₀ : g v₀ = 0) (hv₁ : g v₁ = 0) (hv₂ : g v₂ = 0)
    (hz : z ∈ convexHull ℝ ({v₀, v₁, v₂} : Set V)) :
    |g z| ≤ (M : ℝ) * max (dist v₀ v₁) (max (dist v₁ v₂) (dist v₀ v₂)) := by
  rw [← convexJoin_singleton_segment (𝕜 := ℝ) v₀ v₁ v₂] at hz
  simp only [convexJoin, mem_iUnion, mem_singleton_iff] at hz
  obtain ⟨u, hu, w, hw, a, b, ha, hb, hab, rfl⟩ := hz
  rw [hu, segment_eq_image] at *; obtain ⟨s, hs, rfl⟩ := hw
  have hgw : |g ((1 - s) • v₁ + s • v₂)| ≤ (1 / 2 : ℝ) * (M : ℝ) * dist v₁ v₂ := by
    simpa [AffineMap.lineMap_apply_module, hv₁, hv₂] using
      abs_sub_affine_le_half_mul_dist_of_isZygmundWith hg (a := v₁) (b := v₂) hs
  have ha1 : a = 1 - b := by linarith
  have hb01 : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have hzw : |g ((1 - b) • v₀ + b • ((1 - s) • v₁ + s • v₂)) -
      b * g ((1 - s) • v₁ + s • v₂)| ≤
      (1 / 2 : ℝ) * (M : ℝ) * dist v₀ ((1 - s) • v₁ + s • v₂) := by
    simpa [hv₀] using abs_sub_affine_le_half_mul_dist_of_isZygmundWith hg
      (a := v₀) (b := (1 - s) • v₁ + s • v₂) hb01
  have hdist_w : dist v₀ ((1 - s) • v₁ + s • v₂) ≤ max (dist v₀ v₁) (dist v₀ v₂) := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
      show v₀ - ((1 - s) • v₁ + s • v₂) = (1 - s) • (v₀ - v₁) + s • (v₀ - v₂) by module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hs.2), Real.norm_of_nonneg hs.1]
    have h1 := mul_le_mul_of_nonneg_left (le_max_left ‖v₀ - v₁‖ ‖v₀ - v₂‖) (sub_nonneg.2 hs.2)
    have h2 := mul_le_mul_of_nonneg_left (le_max_right ‖v₀ - v₁‖ ‖v₀ - v₂‖) hs.1
    linarith
  let D : ℝ := max (dist v₀ v₁) (max (dist v₁ v₂) (dist v₀ v₂))
  have hD1 : dist v₁ v₂ ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hD2 : max (dist v₀ v₁) (dist v₀ v₂) ≤ D :=
    max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))
  have hM0 : (0 : ℝ) ≤ M := M.coe_nonneg
  have htri : |g ((1 - b) • v₀ + b • ((1 - s) • v₁ + s • v₂))| ≤
      |g ((1 - b) • v₀ + b • ((1 - s) • v₁ + s • v₂)) - b * g ((1 - s) • v₁ + s • v₂)| +
        b * |g ((1 - s) • v₁ + s • v₂)| := by
    simpa [abs_mul, abs_of_nonneg hb] using
      abs_add_le (g ((1 - b) • v₀ + b • ((1 - s) • v₁ + s • v₂)) - b * g ((1 - s) • v₁ + s • v₂))
        (b * g ((1 - s) • v₁ + s • v₂))
  have hb_mul : b * |g ((1 - s) • v₁ + s • v₂)| ≤ 1 * ((1 / 2 : ℝ) * (M : ℝ) * D) :=
    mul_le_mul hb01.2 (hgw.trans (by gcongr)) (abs_nonneg _) zero_le_one
  have hzw' : |g ((1 - b) • v₀ + b • ((1 - s) • v₁ + s • v₂)) -
      b * g ((1 - s) • v₁ + s • v₂)| ≤ (1 / 2 : ℝ) * (M : ℝ) * D :=
    hzw.trans (by gcongr; exact hdist_w.trans hD2)
  rw [ha1]; linarith

/-- **Triangle interpolation error bound for planar Beppo–Levi functions**: if
`beppoLeviRealRep hdim hu` vanishes at the three vertices `v₀, v₁, v₂` of a triangle, then
`|beppoLeviRealRep hdim hu z| ≤ beppoLeviZygmundConst * ρ * |u|_{BL_2}` on `convexHull ℝ
{v₀, v₁, v₂}`, where `ρ` is the maximum triangle edge length. -/
theorem beppoLeviRealRep_triangle_error_bound {u : 𝓢'(E, ℂ)} (hdim : Module.finrank ℝ E = 2)
    (hu : IsBeppoLevi 2 u) {v₀ v₁ v₂ z : E}
    (hv₀ : beppoLeviRealRep hdim hu v₀ = 0) (hv₁ : beppoLeviRealRep hdim hu v₁ = 0)
    (hv₂ : beppoLeviRealRep hdim hu v₂ = 0)
    (hz : z ∈ convexHull ℝ ({v₀, v₁, v₂} : Set E)) :
    |beppoLeviRealRep hdim hu z| ≤
      beppoLeviZygmundConst * max (dist v₀ v₁) (max (dist v₁ v₂) (dist v₀ v₂)) *
        beppoLeviSeminorm hu := by
  have h := abs_le_of_isZygmundWith_of_eq_zero_triangle (isZygmundWith_beppoLeviRealRep hdim hu)
    hv₀ hv₁ hv₂ hz
  change |beppoLeviRealRep hdim hu z| ≤ (beppoLeviZygmundConst * beppoLeviSeminorm hu) * _ at h
  exact h.trans_eq (by ring)

/-- **Non-degenerate planar Beppo–Levi–Zygmund witness**: on `EuclideanSpace ℝ (Fin 2)`, the
real Gaussian `x ↦ exp (-π ‖x‖²)` defines a real tempered distribution in `BL_2` with strictly
positive seminorm, exact representative `beppoLeviRealRep`, and nontrivial Zygmund bound. -/
theorem exists_beppoLeviRealRep_pos_finTwo :
    ∃ g : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ),
      TauCeti.IsRealDistr (g : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)) ∧
      ∃ hg : IsBeppoLevi 2 (g : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)),
        0 < beppoLeviSeminorm hg ∧
        ∀ x : EuclideanSpace ℝ (Fin 2),
          beppoLeviRealRep (by simp) hg x = Real.exp (-Real.pi * ‖x‖ ^ 2) := by
  obtain ⟨g, hg_val, hg, hg_pos⟩ := exists_schwartz_isBeppoLevi_two_pos_finTwo
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.exp (-Real.pi * ‖x‖ ^ 2)
  have hf_cont : Continuous f := by fun_prop
  have hreal : TauCeti.IsRealDistr (g : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)) := by
    rw [← Lp.toTemperedDistribution_toLp_eq (E := EuclideanSpace ℝ (Fin 2)) (F := ℂ) (p := 2)
      (μ := volume) g, TauCeti.isRealDistr_toTemperedDistribution_iff]
    filter_upwards [g.coeFn_toLp 2 volume] with x hx
    rw [hx, hg_val x, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
      Complex.ofReal_im]
  have hfC : Continuous (fun x ↦ (f x : ℂ)) := Complex.continuous_ofReal.comp hf_cont
  have hdist : TemperedDistribution.toDistributionLM (g : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)) =
      Distribution.ofFun (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) (fun x ↦ (f x : ℂ)) volume ⊤ := by
    ext φ
    rw [TemperedDistribution.toDistributionLM_apply,
      SchwartzMap.toTemperedDistributionCLM_apply_apply
        (volume : Measure _) g (TestFunction.toSchwartzCLM φ),
      Distribution.ofFun_apply (hfC.continuousOn.locallyIntegrableOn MeasurableSet.univ)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
    rw [TestFunction.toSchwartzCLM_apply, hg_val x, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
      ← Complex.ofReal_exp]
    simp [f, Complex.real_smul]
  exact ⟨g, hreal, hg, by rw [beppoLeviSeminorm_def]; exact Real.sqrt_pos.2 hg_pos,
    fun x ↦ beppoLeviRealRep_eq_of_continuous (by simp) hg hf_cont hdist x⟩

end TriangleError

end MeasureTheory

end
