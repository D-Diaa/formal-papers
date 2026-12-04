module

public import PaperLib.Analysis.HarmonicAnalysis.LittlewoodPaley.StandardKernel

import Mathlib.Analysis.Fourier.Convolution
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import PaperLib.Probability.ParabolicSPDE.BesselCalculus
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pettis

/-!
# Plancherel $L^2$ Bounds and Calderón–Zygmund Structure for Littlewood–Paley Operators

On a finite-dimensional real inner product space `E`, this module establishes Fourier decay,
Plancherel $L^2$ square-function bounds, bounded Hilbert-valued $L^2$ operators `lpGOperator`
and `lpSOperator`, and `IsCalderonZygmundOperator` structure for Littlewood–Paley kernels under
standard Lean axioms.

## Main declarations

* `MeasureTheory.IsLittlewoodPaleyKernelWith.lintegral_posMulHaar_fourier_sq_le`,
  `MeasureTheory.IsLittlewoodPaleyKernelWith.lintegral_lpGFunction_sq_le`,
  `MeasureTheory.IsLittlewoodPaleyKernelWith.lintegral_lpLusinArea_sq_le`: Fourier decay and
  unweighted $L^2$ square-function bounds.
* `MeasureTheory.IsLittlewoodPaleyKernel.lpGOperator`,
  `MeasureTheory.IsLittlewoodPaleyKernel.lpSOperator`,
  `MeasureTheory.IsLittlewoodPaleyKernel.lpGOperator_ae_toLp`,
  `MeasureTheory.IsLittlewoodPaleyKernel.lpSOperator_ae_toLp`,
  `MeasureTheory.IsLittlewoodPaleyKernel.ae_enorm_lpGOperator_eq_lpGFunction`,
  `MeasureTheory.IsLittlewoodPaleyKernel.ae_enorm_lpSOperator_eq_lpLusinArea`,
  `MeasureTheory.IsLittlewoodPaleyKernel.isCalderonZygmundOperator_lpGOperator`,
  `MeasureTheory.IsLittlewoodPaleyKernel.isCalderonZygmundOperator_lpSOperator`: Hilbert-valued
  $L^2$-bounded operators and Calderón–Zygmund verification.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal RealInnerProductSpace Topology FourierTransform Convolution

namespace MeasureTheory

section FourierAndL2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma eq_zero_of_subsingleton [Subsingleton E] {ψ : E → ℝ} (hzero : ∫ x : E, ψ x = 0)
    (x : E) : ψ x = 0 := by
  have huniv : ({0} : Set E) = univ := eq_univ_of_forall fun y ↦ Subsingleton.elim y 0
  have hpos : (0 : ℝ) < ((volume : Measure E) {0}).toReal :=
    ENNReal.toReal_pos (huniv ▸ isOpen_univ.measure_pos volume ⟨0, trivial⟩).ne'
      ((measure_mono (by intro y _; simp [Subsingleton.elim y 0] :
        ({0} : Set E) ⊆ ball (0 : E) 1)).trans_lt measure_ball_lt_top).ne
  have heq : ∫ y : E, ψ y = ((volume : Measure E) {0}).toReal * ψ 0 := by
    rw [show ψ = fun _ ↦ ψ 0 from funext fun y ↦ congrArg ψ (Subsingleton.elim y 0),
      integral_const, smul_eq_mul, ← huniv, Measure.real]
  rw [hzero] at heq
  exact (congrArg ψ (Subsingleton.elim x 0)).trans
    ((mul_eq_zero.mp heq.symm).resolve_left hpos.ne')

private lemma integrable_fourierChar_mul_ofReal {ψ : E → ℝ} (hψ : Integrable ψ volume) (η : E) :
    Integrable (fun x : E ↦ 𝐞 (-⟪x, η⟫) • (ψ x : ℂ)) volume :=
  (Complex.ofRealCLM.integrable_comp hψ).norm.mono'
    ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg
      |>.aestronglyMeasurable).smul (Complex.ofRealCLM.integrable_comp hψ).aestronglyMeasurable)
    (.of_forall fun _ ↦ by rw [Circle.norm_smul, Complex.norm_real]; simp)

private lemma norm_fourier_le_small_rpow {ψ : E → ℝ} {δ γ C₁ C₂ : ℝ}
    (hψ : IsLittlewoodPaleyKernelWith ψ δ γ C₁ C₂) :
    ∃ A₁ ≥ 0, ∀ η : E, ‖𝓕 (fun x : E ↦ (ψ x : ℂ)) η‖ ≤
      A₁ * ‖η‖ ^ min (1 / 2 : ℝ) (δ / 2) := by
  set n : ℝ := (finrank ℝ E : ℝ); set α : ℝ := min (1 / 2 : ℝ) (δ / 2)
  have hα0 : 0 < α := lt_min (by norm_num) (half_pos hψ.delta_pos)
  have hα1 : α ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hint_x : Integrable (fun x : E ↦ (1 + ‖x‖) ^ (-(n + δ)) * ‖x‖ ^ α) volume := by
    refine (integrable_one_add_norm (show n < n + δ - α by
      linarith [min_le_right (1 / 2 : ℝ) (δ / 2), hψ.delta_pos])).mono'
      ((Measurable.aestronglyMeasurable (by fun_prop)).mul
        (continuous_norm.measurable.pow_const _).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (norm_nonneg _) _))]
    calc (1 + ‖x‖) ^ (-(n + δ)) * ‖x‖ ^ α
        ≤ (1 + ‖x‖) ^ (-(n + δ)) * (1 + ‖x‖) ^ α :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (norm_nonneg _) (by linarith [norm_nonneg x]) hα0.le)
            (Real.rpow_nonneg (by positivity) _)
      _ = (1 + ‖x‖) ^ (-(n + δ - α)) := by
          rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖x‖)]; congr 1; ring
  set J₁ : ℝ := ∫ x : E, (1 + ‖x‖) ^ (-(n + δ)) * ‖x‖ ^ α
  have hJ₁ : 0 ≤ J₁ := integral_nonneg fun _ ↦
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (norm_nonneg _) _)
  refine ⟨2 * (2 * Real.pi) ^ α * C₁ * J₁,
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (by positivity) _))
      hψ.c1_pos.le) hJ₁, fun η ↦ ?_⟩
  have hψC : Integrable (fun x : E ↦ (ψ x : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp hψ.integrable
  have hsub : 𝓕 (fun x : E ↦ (ψ x : ℂ)) η =
      ∫ x : E, ((𝐞 (-⟪x, η⟫) : ℂ) - 1) * (ψ x : ℂ) := by
    have h0 : ∫ x : E, (ψ x : ℂ) = 0 := by
      change ∫ x : E, Complex.ofRealCLM (ψ x) = 0
      rw [Complex.ofRealCLM.integral_comp_comm hψ.integrable, hψ.integral_eq_zero, map_zero]
    rw [Real.fourier_eq, ← sub_zero (∫ x : E, 𝐞 (-⟪x, η⟫) • (ψ x : ℂ)), ← h0,
      ← integral_sub (integrable_fourierChar_mul_ofReal hψ.integrable η) hψC]
    exact integral_congr_ae (.of_forall fun x ↦ by
      dsimp only; rw [Circle.smul_def, smul_eq_mul, sub_mul, one_mul])
  have hpt (x : E) : ‖((𝐞 (-⟪x, η⟫) : ℂ) - 1) * (ψ x : ℂ)‖ ≤
      (2 * (2 * Real.pi) ^ α * C₁ * ‖η‖ ^ α) * ((1 + ‖x‖) ^ (-(n + δ)) * ‖x‖ ^ α) := by
    have h2 : ‖(𝐞 (-⟪x, η⟫) : ℂ) - 1‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [Circle.norm_coe, norm_one]; norm_num)
    have hlin : ‖(𝐞 (-⟪x, η⟫) : ℂ) - 1‖ ≤ 2 * Real.pi * ‖x‖ * ‖η‖ := by
      rw [Real.fourierChar_apply, mul_comm (↑(2 * Real.pi * -⟪x, η⟫)) Complex.I]
      refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos zero_lt_two,
        abs_of_pos Real.pi_pos, mul_assoc (2 * Real.pi)]
      gcongr; exact abs_real_inner_le_norm x η
    have hmin : ‖(𝐞 (-⟪x, η⟫) : ℂ) - 1‖ ≤ 2 * (2 * Real.pi * ‖x‖ * ‖η‖) ^ α := by
      rw [show ‖(𝐞 (-⟪x, η⟫) : ℂ) - 1‖ =
          ‖(𝐞 (-⟪x, η⟫) : ℂ) - 1‖ ^ (1 - α) * ‖(𝐞 (-⟪x, η⟫) : ℂ) - 1‖ ^ α by
        rw [← Real.rpow_add_of_nonneg (norm_nonneg _) (by linarith) hα0.le, sub_add_cancel,
          Real.rpow_one]]
      have h2p : (2 : ℝ) ^ (1 - α) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans_eq (Real.rpow_one 2)
      calc ‖(𝐞 (-⟪x, η⟫) : ℂ) - 1‖ ^ (1 - α) * ‖(𝐞 (-⟪x, η⟫) : ℂ) - 1‖ ^ α
          ≤ (2 : ℝ) ^ (1 - α) * (2 * Real.pi * ‖x‖ * ‖η‖) ^ α :=
            mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) h2 (by linarith))
              (Real.rpow_le_rpow (norm_nonneg _) hlin hα0.le) (Real.rpow_nonneg (norm_nonneg _) _)
              (Real.rpow_nonneg zero_le_two _)
        _ ≤ 2 * (2 * Real.pi * ‖x‖ * ‖η‖) ^ α :=
            mul_le_mul_of_nonneg_right h2p (Real.rpow_nonneg (by positivity) _)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖(𝐞 (-⟪x, η⟫) : ℂ) - 1‖ * |ψ x|
        ≤ (2 * (2 * Real.pi * ‖x‖ * ‖η‖) ^ α) * (C₁ * (1 + ‖x‖) ^ (-(n + δ))) := by
          gcongr; exact hψ.abs_le x
      _ = (2 * (2 * Real.pi) ^ α * C₁ * ‖η‖ ^ α) * ((1 + ‖x‖) ^ (-(n + δ)) * ‖x‖ ^ α) := by
          rw [Real.mul_rpow (by positivity) (norm_nonneg η),
            Real.mul_rpow (by positivity) (norm_nonneg x)]; ring
  rw [hsub]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (.of_forall fun _ ↦ norm_nonneg _) (hint_x.const_mul _) (.of_forall hpt)).trans_eq ?_)
  rw [integral_const_mul]; ring

private lemma norm_fourier_le_large_rpow [Nontrivial E] {ψ : E → ℝ} {δ γ C₁ C₂ : ℝ}
    (hψ : IsLittlewoodPaleyKernelWith ψ δ γ C₁ C₂) :
    ∃ A₂ ≥ 0, ∀ η : E, 1 ≤ ‖η‖ →
      ‖𝓕 (fun x : E ↦ (ψ x : ℂ)) η‖ ≤ A₂ * ‖η‖ ^ (-min (1 : ℝ) γ) := by
  set n : ℝ := (finrank ℝ E : ℝ); have hn1 : 1 ≤ n := Nat.one_le_cast.mpr Module.finrank_pos
  have hγ := hψ.gamma_pos; have hδ := hψ.delta_pos
  have hint_main : Integrable (fun x : E ↦ (1 + ‖x‖) ^ (-(n + δ + γ))) volume :=
    integrable_one_add_norm (show n < n + δ + γ by linarith)
  set J₂ : ℝ := ∫ x : E, (1 + ‖x‖) ^ (-(n + δ + γ))
  have hJ₂ : 0 ≤ J₂ := integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
  set V₁ : ℝ := ((volume : Measure E) (ball (0 : E) 1)).toReal
  have hV₁ : 0 ≤ V₁ := ENNReal.toReal_nonneg
  set A₂ : ℝ := C₂ / 2 * J₂ * (2 : ℝ) ^ (-γ) + C₁ * V₁
  have hA₂ : 0 ≤ A₂ := add_nonneg
    (mul_nonneg (mul_nonneg (div_nonneg hψ.c2_pos.le zero_le_two) hJ₂) (by positivity))
    (mul_nonneg hψ.c1_pos.le hV₁)
  refine ⟨A₂, hA₂, fun η hη ↦ ?_⟩
  have hη0 : 0 < ‖η‖ := lt_of_lt_of_le zero_lt_one hη
  set h : E := (2 * ‖η‖ ^ 2)⁻¹ • η
  have hh_norm : ‖h‖ = (2 * ‖η‖)⁻¹ := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]; field_simp [hη0.ne']
  have hinner : ⟪h, η⟫ = 1 / 2 := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp [hη0.ne']
  have hchar_pos : (𝐞 (⟪h, η⟫) : ℂ) = -1 := by
    rw [hinner, Real.fourierChar_apply,
      show (↑(2 * Real.pi * (1 / 2 : ℝ)) * Complex.I) = Real.pi * Complex.I by push_cast; ring,
      Complex.exp_pi_mul_I]
  have hψC := integrable_fourierChar_mul_ofReal hψ.integrable η
  have hshift_eq (x : E) :
      𝐞 (-⟪x, η⟫) • (ψ (x + h) : ℂ) = (𝐞 (⟪h, η⟫) : ℂ) * (𝐞 (-⟪x + h, η⟫) • (ψ (x + h) : ℂ)) := by
    have hcirc : 𝐞 (-⟪x, η⟫) = 𝐞 ⟪h, η⟫ * 𝐞 (-⟪x + h, η⟫) := by
      rw [← AddChar.map_add_eq_mul, inner_add_left]; congr 1; ring
    rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, hcirc, Circle.coe_mul,
      mul_assoc]
  have hshift : ∫ x : E, 𝐞 (-⟪x, η⟫) • (ψ (x + h) : ℂ) = -𝓕 (fun x : E ↦ (ψ x : ℂ)) η := by
    rw [integral_congr_ae (.of_forall hshift_eq), integral_const_mul, hchar_pos, Real.fourier_eq,
      integral_add_right_eq_self (μ := (volume : Measure E))
        (fun y : E ↦ 𝐞 (-⟪y, η⟫) • (ψ y : ℂ)) h]
    ring
  have hdiff : (2 : ℂ) * 𝓕 (fun x : E ↦ (ψ x : ℂ)) η =
      ∫ x : E, 𝐞 (-⟪x, η⟫) • ((ψ x - ψ (x + h) : ℝ) : ℂ) := by
    have hψC_sh : Integrable (fun x : E ↦ 𝐞 (-⟪x, η⟫) • (ψ (x + h) : ℂ)) volume := by
      rw [show (fun x : E ↦ 𝐞 (-⟪x, η⟫) • (ψ (x + h) : ℂ)) =
        fun x ↦ (𝐞 (⟪h, η⟫) : ℂ) * (𝐞 (-⟪x + h, η⟫) • (ψ (x + h) : ℂ)) from funext hshift_eq]
      exact (hψC.comp_add_right h).const_mul _
    rw [two_mul, ← sub_neg_eq_add, ← hshift, Real.fourier_eq, ← integral_sub hψC hψC_sh]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [← smul_sub, Complex.ofReal_sub])
  set S : Set E := ball (0 : E) (2 * ‖h‖); have hSm : MeasurableSet S := measurableSet_ball
  have hint_abs : Integrable (fun x : E ↦ |ψ x - ψ (x + h)|) volume :=
    (hψ.integrable.sub (hψ.integrable.comp_add_right h)).abs
  have hnorm2 : 2 * ‖𝓕 (fun x : E ↦ (ψ x : ℂ)) η‖ ≤
      (∫ x in S, |ψ x - ψ (x + h)|) + ∫ x in Sᶜ, |ψ x - ψ (x + h)| := by
    rw [integral_add_compl hSm hint_abs,
      show 2 * ‖𝓕 (fun x : E ↦ (ψ x : ℂ)) η‖ = ‖(2 : ℂ) * 𝓕 (fun x : E ↦ (ψ x : ℂ)) η‖ by
        rw [norm_mul]; simp, hdiff]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun x ↦ ?_))
    dsimp only; rw [Circle.norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have h1_bd : ∫ x in S, |ψ x - ψ (x + h)| ≤ 2 * C₁ * V₁ * ‖η‖ ^ (-n) := by
    have hpt : ∀ x ∈ S, |ψ x - ψ (x + h)| ≤ 2 * C₁ := fun x _ ↦ by
      have hb (u : E) : |ψ u| ≤ C₁ := (hψ.abs_le u).trans (mul_le_of_le_one_right hψ.c1_pos.le
        (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg u]) (by linarith)))
      exact (abs_sub _ _).trans (by linarith [hb x, hb (x + h)])
    have hvol : (volume : Measure E).real S = V₁ * ‖η‖ ^ (-n) := by
      have h2h : 2 * ‖h‖ = ‖η‖⁻¹ := by rw [hh_norm]; field_simp [hη0.ne']
      rw [Measure.real, show S = ball (0 : E) ‖η‖⁻¹ from by simp [S, h2h],
        Measure.addHaar_ball_of_pos volume (0 : E) (inv_pos.mpr hη0), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr hη0.le) _),
        inv_pow, ← Real.rpow_natCast ‖η‖, Real.rpow_neg hη0.le, mul_comm]
    calc ∫ x in S, |ψ x - ψ (x + h)| ≤ ∫ _ in S, (2 * C₁) :=
          setIntegral_mono_on hint_abs.integrableOn (integrableOn_const
            (by simpa [S] using measure_ball_lt_top.ne)) hSm hpt
      _ = 2 * C₁ * V₁ * ‖η‖ ^ (-n) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, hvol]; ring
  have h2_bd : ∫ x in Sᶜ, |ψ x - ψ (x + h)| ≤ C₂ * J₂ * (2 : ℝ) ^ (-γ) * ‖η‖ ^ (-γ) := by
    have hpt : ∀ x ∈ Sᶜ, |ψ x - ψ (x + h)| ≤ C₂ * ‖h‖ ^ γ * (1 + ‖x‖) ^ (-(n + δ + γ)) :=
      fun x hx ↦ by rw [abs_sub_comm]; exact (hψ.abs_sub_le (by
        simpa [S, mem_compl_iff, mem_ball_zero_iff] using hx)).trans_eq (by ring)
    calc ∫ x in Sᶜ, |ψ x - ψ (x + h)|
        ≤ ∫ x in Sᶜ, (C₂ * ‖h‖ ^ γ) * (1 + ‖x‖) ^ (-(n + δ + γ)) :=
          setIntegral_mono_on hint_abs.integrableOn (hint_main.const_mul _).integrableOn
            hSm.compl hpt
      _ ≤ ∫ x : E, (C₂ * ‖h‖ ^ γ) * (1 + ‖x‖) ^ (-(n + δ + γ)) :=
          setIntegral_le_integral (hint_main.const_mul _)
            (.of_forall fun _ ↦ mul_nonneg (mul_nonneg hψ.c2_pos.le
              (Real.rpow_nonneg (norm_nonneg _) _)) (Real.rpow_nonneg (by positivity) _))
      _ = C₂ * J₂ * (2 : ℝ) ^ (-γ) * ‖η‖ ^ (-γ) := by
          rw [integral_const_mul, hh_norm, Real.inv_rpow (by positivity),
            Real.mul_rpow zero_le_two hη0.le, mul_inv, ← Real.rpow_neg zero_le_two,
            ← Real.rpow_neg hη0.le]; dsimp [J₂]; ring
  have hn_le : ‖η‖ ^ (-n) ≤ ‖η‖ ^ (-min (1 : ℝ) γ) :=
    Real.rpow_le_rpow_of_exponent_le hη (by linarith [min_le_left (1 : ℝ) γ])
  have hγ_le : ‖η‖ ^ (-γ) ≤ ‖η‖ ^ (-min (1 : ℝ) γ) :=
    Real.rpow_le_rpow_of_exponent_le hη (by linarith [min_le_right (1 : ℝ) γ])
  have h2A : 2 * ‖𝓕 (fun x : E ↦ (ψ x : ℂ)) η‖ ≤ (2 * A₂) * ‖η‖ ^ (-min (1 : ℝ) γ) := by
    calc 2 * ‖𝓕 (fun x : E ↦ (ψ x : ℂ)) η‖
        ≤ 2 * C₁ * V₁ * ‖η‖ ^ (-n) + C₂ * J₂ * (2 : ℝ) ^ (-γ) * ‖η‖ ^ (-γ) :=
          hnorm2.trans (add_le_add h1_bd h2_bd)
      _ ≤ 2 * C₁ * V₁ * ‖η‖ ^ (-min (1 : ℝ) γ) +
            C₂ * J₂ * (2 : ℝ) ^ (-γ) * ‖η‖ ^ (-min (1 : ℝ) γ) :=
          add_le_add
            (mul_le_mul_of_nonneg_left hn_le (mul_nonneg (mul_nonneg zero_le_two hψ.c1_pos.le) hV₁))
            (mul_le_mul_of_nonneg_left hγ_le
              (mul_nonneg (mul_nonneg hψ.c2_pos.le hJ₂) (by positivity)))
      _ = (2 * A₂) * ‖η‖ ^ (-min (1 : ℝ) γ) := by dsimp [A₂]; ring
  linarith

/-- **Fourier decay $L^2(\mathrm{d}t/t)$ bound** for Littlewood–Paley kernels: for every
`ψ` satisfying `IsLittlewoodPaleyKernelWith ψ δ γ C₁ C₂` on a nontrivial finite-dimensional real
inner product space `E`, `∫₀^∞ ‖𝓕 ψ(t ξ)‖² dt/t` is uniformly bounded for all `ξ ≠ 0`. -/
theorem IsLittlewoodPaleyKernelWith.lintegral_posMulHaar_fourier_sq_le [Nontrivial E]
    {ψ : E → ℝ} {δ γ C₁ C₂ : ℝ} (hψ : IsLittlewoodPaleyKernelWith ψ δ γ C₁ C₂) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ : E, ξ ≠ 0 →
      ∫⁻ t, ENNReal.ofReal ‖𝓕 (fun x ↦ (ψ x : ℂ)) (t • ξ)‖ ^ 2 ∂posMulHaar ≤ ENNReal.ofReal M := by
  obtain ⟨A₁, hA₁, hsm⟩ := norm_fourier_le_small_rpow hψ
  obtain ⟨A₂, hA₂, hlg⟩ := norm_fourier_le_large_rpow hψ
  set α : ℝ := min (1 / 2 : ℝ) (δ / 2); set β : ℝ := min (1 : ℝ) γ
  have hα : 0 < α := lt_min (by norm_num) (half_pos hψ.delta_pos)
  have hβ : 0 < β := lt_min one_pos hψ.gamma_pos
  refine ⟨A₁ ^ 2 / (2 * α) + A₂ ^ 2 / (2 * β), by positivity, fun ξ hξ ↦ ?_⟩
  have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  rw [← lintegral_posMulHaar_mul_left (inv_pos.mpr hξ0)]
  have hbd_nrm {u : ℝ} (hu0 : 0 < u) : ‖(‖ξ‖⁻¹ * u) • ξ‖ = u := by
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hξ0.le) hu0.le)]
    field_simp [hξ0.ne']
  have h1 : ∫⁻ u in Set.Ioc (0 : ℝ) 1,
      ENNReal.ofReal ‖𝓕 (fun x : E ↦ (ψ x : ℂ)) ((‖ξ‖⁻¹ * u) • ξ)‖ ^ 2 ∂posMulHaar ≤
      ENNReal.ofReal (A₁ ^ 2 / (2 * α)) := by
    rw [setLIntegral_posMulHaar measurableSet_Ioc, Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self]
    refine (setLIntegral_mono' measurableSet_Ioc
      (g := fun u ↦ ENNReal.ofReal (A₁ ^ 2) * ENNReal.ofReal (u ^ (2 * α - 1)))
      fun u hu ↦ ?_).trans_eq ?_
    · have hsq : ‖𝓕 (fun x : E ↦ (ψ x : ℂ)) ((‖ξ‖⁻¹ * u) • ξ)‖ ^ 2 ≤ A₁ ^ 2 * u ^ (2 * α) :=
        (pow_le_pow_left₀ (norm_nonneg _) ((hsm _).trans_eq (by rw [hbd_nrm hu.1])) 2).trans_eq
          (by rw [mul_pow, ← Real.rpow_natCast (u ^ α) 2, ← Real.rpow_mul hu.1.le, Nat.cast_ofNat,
            mul_comm α 2])
      rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
        ← ENNReal.ofReal_mul (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hsq
        (inv_nonneg.mpr hu.1.le)).trans_eq (by
          rw [mul_assoc, ← Real.rpow_neg_one u, ← Real.rpow_add hu.1, sub_eq_add_neg]))
    · have hint : IntegrableOn (fun u : ℝ ↦ u ^ (2 * α - 1)) (Set.Ioc 0 1) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ofReal_integral_eq_lintegral_ofReal
        hint ((ae_restrict_mem measurableSet_Ioc).mono fun _ hu ↦ Real.rpow_nonneg hu.1.le _),
        ← intervalIntegral.integral_of_le zero_le_one,
        integral_rpow (Or.inl (by linarith)), ← ENNReal.ofReal_mul (sq_nonneg A₁)]
      congr 1; simp [sub_add_cancel, Real.zero_rpow (by linarith : (2 * α : ℝ) ≠ 0), div_eq_mul_inv]
  have h2 : ∫⁻ u in Set.Ioi (1 : ℝ),
      ENNReal.ofReal ‖𝓕 (fun x : E ↦ (ψ x : ℂ)) ((‖ξ‖⁻¹ * u) • ξ)‖ ^ 2 ∂posMulHaar ≤
      ENNReal.ofReal (A₂ ^ 2 / (2 * β)) := by
    rw [setLIntegral_posMulHaar measurableSet_Ioi,
      Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi zero_le_one)]
    refine (setLIntegral_mono' measurableSet_Ioi
      (g := fun u ↦ ENNReal.ofReal (A₂ ^ 2) * ENNReal.ofReal (u ^ (-2 * β - 1)))
      fun u hu ↦ ?_).trans_eq ?_
    · have hu0 : 0 < u := zero_lt_one.trans hu
      have hsq : ‖𝓕 (fun x : E ↦ (ψ x : ℂ)) ((‖ξ‖⁻¹ * u) • ξ)‖ ^ 2 ≤ A₂ ^ 2 * u ^ (-2 * β) :=
        (pow_le_pow_left₀ (norm_nonneg _) ((hlg _ (by rw [hbd_nrm hu0]; exact hu.le)).trans_eq
          (by rw [hbd_nrm hu0])) 2).trans_eq (by
          rw [mul_pow, ← Real.rpow_natCast (u ^ (-β)) 2, ← Real.rpow_mul hu0.le, Nat.cast_ofNat,
            show -β * 2 = -2 * β by ring])
      rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
        ← ENNReal.ofReal_mul (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hsq
        (inv_nonneg.mpr hu0.le)).trans_eq (by
          rw [mul_assoc, ← Real.rpow_neg_one u, ← Real.rpow_add hu0,
            show -2 * β + (-1 : ℝ) = -2 * β - 1 by ring]))
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_Ioi_rpow_of_lt (a := -2 * β - 1) (c := 1) (by linarith) one_pos)
        ((ae_restrict_mem measurableSet_Ioi).mono fun _ hu ↦
          Real.rpow_nonneg (zero_lt_one.trans hu).le _),
        integral_Ioi_rpow_of_lt (by linarith) one_pos, ← ENNReal.ofReal_mul (sq_nonneg A₂)]
      congr 1; rw [Real.one_rpow, show -2 * β - 1 + 1 = -(2 * β) by ring, div_neg]; ring
  have hae : (Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1) =ᵐ[posMulHaar] Set.univ := ae_eq_univ.mpr
    (ae_pos_posMulHaar.mono fun u hu ↦ (le_or_gt u 1).elim (fun h ↦ Or.inl ⟨hu, h⟩) Or.inr)
  rw [← setLIntegral_univ, ← setLIntegral_congr hae,
    lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl)]
  exact (add_le_add h1 h2).trans_eq (by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)])

private lemma lpConv_eq_convolution {ψ g : E → ℝ} :
    lpConv ψ g = fun t x ↦ (lpDilate ψ t ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x := by
  ext t x; rw [lpConv_def, MeasureTheory.convolution_lsmul_swap]; simp [smul_eq_mul]

private lemma fourier_lpDilate_eq {ψ : E → ℝ} {t : ℝ} (ht : 0 < t) (ξ : E) :
    𝓕 (fun x : E ↦ (lpDilate ψ t x : ℂ)) ξ = 𝓕 (fun x : E ↦ (ψ x : ℂ)) (t • ξ) := by
  have h1 : (fun x : E ↦ (lpDilate ψ t x : ℂ)) =
      (((t ^ finrank ℝ E)⁻¹ : ℝ) : ℂ) • (fun x ↦ (ψ (t⁻¹ • x) : ℂ)) := by
    ext x; simp only [Pi.smul_apply, smul_eq_mul]
    rw [lpDilate_of_pos ψ ht, Complex.ofReal_mul, Real.rpow_neg ht.le, Real.rpow_natCast,
      Complex.ofReal_inv, Complex.ofReal_pow]
  rw [h1, Real.fourier_const_smul, Pi.smul_apply,
    TauCeti.fourier_comp_smul (fun x ↦ (ψ x : ℂ)) t⁻¹ ξ,
    abs_of_pos (pow_pos (inv_pos.mpr ht) _), inv_pow, inv_inv]
  simp only [Complex.real_smul, smul_eq_mul, inv_inv]
  rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (pow_ne_zero _ ht.ne'),
    Complex.ofReal_one, one_mul]

private lemma eLpNorm_lpConv_two_eq {ψ g : E → ℝ} {δ γ : ℝ} (hψ : IsLittlewoodPaleyKernel ψ δ γ)
    (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) {t : ℝ} (ht : 0 < t) :
    ∫⁻ x : E, ENNReal.ofReal ((lpConv ψ g t x) ^ 2) ∂volume =
      ∫⁻ ξ : E, ENNReal.ofReal ‖𝓕 (fun x : E ↦ (ψ x : ℂ)) (t • ξ)‖ ^ 2 *
        ENNReal.ofReal ‖𝓕 (fun x : E ↦ (g x : ℂ)) ξ‖ ^ 2 ∂volume := by
  have hdil := integrable_lpDilate hψ.integrable t
  have heq : (fun x : E ↦ lpConv ψ g t x) =
      (lpDilate ψ t ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) := by
    ext x; rw [lpConv_eq_convolution]
  have hint : Integrable (fun x : E ↦ lpConv ψ g t x) volume := by
    rw [heq]; exact hdil.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hg1
  have hm2 : MemLp (fun x : E ↦ lpConv ψ g t x) 2 volume := by
    rw [memLp_iff, heq]
    refine (MeasureTheory.eLpNorm_convolution_le (L := ContinuousLinearMap.lsmul ℝ ℝ)
      hdil.aestronglyMeasurable hg2.aestronglyMeasurable (p := 2) one_le_two).trans_lt ?_
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (memLp_one_iff_integrable.mpr hdil).eLpNorm_lt_top) hg2.eLpNorm_lt_top
  have hintC : Integrable (fun x : E ↦ (lpConv ψ g t x : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp hint
  have hm2C : MemLp (fun x : E ↦ (lpConv ψ g t x : ℂ)) 2 volume := by
    simpa [Function.comp_def] using Complex.ofRealCLM.comp_memLp' hm2
  have hfour := ProbabilityTheory.fourier_convolution_real hdil hg1
  have hfeq (ξ : E) : 𝓕 (fun x : E ↦ (lpConv ψ g t x : ℂ)) ξ =
      𝓕 (fun x : E ↦ (ψ x : ℂ)) (t • ξ) * 𝓕 (fun x : E ↦ (g x : ℂ)) ξ := by
    rw [show (fun x : E ↦ (lpConv ψ g t x : ℂ)) =
        fun x ↦ (((lpDilate ψ t ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x : ℝ) : ℂ) from by
      ext x; rw [lpConv_eq_convolution], hfour ξ, fourier_lpDilate_eq ht ξ]
  have hlhs : eLpNorm (fun x : E ↦ (lpConv ψ g t x : ℂ)) 2 volume ^ (2 : ℝ) =
      ∫⁻ x : E, ENNReal.ofReal ((lpConv ψ g t x) ^ 2) ∂volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hm2C.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul,
      show (2 : ℝ)⁻¹ * 2 = 1 by norm_num, ENNReal.rpow_one]
    exact lintegral_congr fun x ↦ by
      rw [ENNReal.rpow_two, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
        ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hrhs : eLpNorm (𝓕 (fun x : E ↦ (lpConv ψ g t x : ℂ))) 2 volume ^ (2 : ℝ) =
      ∫⁻ ξ : E, ENNReal.ofReal ‖𝓕 (fun x : E ↦ (ψ x : ℂ)) (t • ξ)‖ ^ 2 *
        ENNReal.ofReal ‖𝓕 (fun x : E ↦ (g x : ℂ)) ξ‖ ^ 2 ∂volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hintC.continuous_fourier.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div,
      ← ENNReal.rpow_mul, show (2 : ℝ)⁻¹ * 2 = 1 by norm_num, ENNReal.rpow_one]
    exact lintegral_congr fun ξ ↦ by
      rw [hfeq ξ, ENNReal.rpow_two, ← ofReal_norm, norm_mul, ENNReal.ofReal_mul (norm_nonneg _),
        mul_pow]
  rw [← hlhs, ← hrhs, hintC.eLpNorm_fourier_two_eq hm2C]

private lemma lintegral_posMulHaar_fourier_sq_mul_le [Nontrivial E] {ψ : E → ℝ} {δ γ C₁ C₂ : ℝ}
    (hψ : IsLittlewoodPaleyKernelWith ψ δ γ C₁ C₂) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {f : E → ℝ}, Integrable f volume → MemLp f 2 volume →
      ∫⁻ t, ∫⁻ x : E, ENNReal.ofReal ((lpConv ψ f t x) ^ 2) ∂volume ∂posMulHaar ≤
        ENNReal.ofReal M * ∫⁻ x : E, ‖f x‖ₑ ^ (2 : ℝ) ∂volume := by
  obtain ⟨M, hM0, hM⟩ := hψ.lintegral_posMulHaar_fourier_sq_le
  refine ⟨M, hM0, fun {f} hf1 hf2 ↦ ?_⟩
  have hfl : ∫⁻ t, ∫⁻ x : E, ENNReal.ofReal ((lpConv ψ f t x) ^ 2) ∂volume ∂posMulHaar =
      ∫⁻ t, ∫⁻ ξ : E, ENNReal.ofReal ‖𝓕 (fun x : E ↦ (ψ x : ℂ)) (t • ξ)‖ ^ 2 *
        ENNReal.ofReal ‖𝓕 (fun x : E ↦ (f x : ℂ)) ξ‖ ^ 2 ∂volume ∂posMulHaar :=
    lintegral_congr_ae (ae_pos_posMulHaar.mono fun t ht ↦
      eLpNorm_lpConv_two_eq hψ.isLittlewoodPaleyKernel hf1 hf2 ht)
  have hψC : Integrable (fun x : E ↦ (ψ x : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp hψ.integrable
  have hfC : Integrable (fun x : E ↦ (f x : ℂ)) volume := Complex.ofRealCLM.integrable_comp hf1
  have hm_psi : Continuous fun p : ℝ × E ↦
      ENNReal.ofReal (‖𝓕 (fun x : E ↦ (ψ x : ℂ)) (p.1 • p.2)‖ ^ 2) :=
    ENNReal.continuous_ofReal.comp ((continuous_norm.comp
      (hψC.continuous_fourier.comp (continuous_fst.smul continuous_snd))).pow 2)
  have hm_f : Continuous fun p : ℝ × E ↦ ENNReal.ofReal (‖𝓕 (fun x : E ↦ (f x : ℂ)) p.2‖ ^ 2) :=
    ENNReal.continuous_ofReal.comp ((continuous_norm.comp
      (hfC.continuous_fourier.comp continuous_snd)).pow 2)
  have hsq_eq (z : ℂ) : ENNReal.ofReal ‖z‖ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
    rw [sq, sq, ENNReal.ofReal_mul (norm_nonneg _)]
  simp_rw [hsq_eq] at hfl ⊢
  rw [hfl, lintegral_lintegral_swap
    (hm_psi.measurable.aemeasurable.mul hm_f.measurable.aemeasurable)]
  have hf_planch : ∫⁻ ξ : E, ENNReal.ofReal (‖𝓕 (fun x : E ↦ (f x : ℂ)) ξ‖ ^ 2) ∂volume =
      ∫⁻ x : E, ‖f x‖ₑ ^ (2 : ℝ) ∂volume := by
    have hf2C : MemLp (fun x : E ↦ (f x : ℂ)) 2 volume := by
      simpa [Function.comp_def] using Complex.ofRealCLM.comp_memLp' hf2
    have he := congrArg (· ^ (2 : ℝ)) (hfC.eLpNorm_fourier_two_eq hf2C)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hfC.continuous_fourier.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (by simpa [Function.comp_def] using hf2C.aestronglyMeasurable),
      ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show (2 : ℝ)⁻¹ * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at he
    exact (lintegral_congr fun ξ ↦ by rw [← hsq_eq, ← ofReal_norm, ENNReal.rpow_two]).trans
      (he.trans (lintegral_congr fun x ↦ by simp only [← ofReal_norm, Complex.norm_real]))
  have hne : ∀ᵐ ξ : E ∂volume, ξ ≠ 0 := ProbabilityTheory.ae_ne_zero_or_finrank_zero.mono
    fun _ h ↦ h.resolve_right (Module.finrank_pos (R := ℝ) (M := E)).ne'
  calc ∫⁻ ξ : E, ∫⁻ t : ℝ, ENNReal.ofReal (‖𝓕 (fun x : E ↦ (ψ x : ℂ)) (t • ξ)‖ ^ 2) *
        ENNReal.ofReal (‖𝓕 (fun x : E ↦ (f x : ℂ)) ξ‖ ^ 2) ∂posMulHaar ∂volume
      = ∫⁻ ξ : E, (∫⁻ t : ℝ,
          ENNReal.ofReal (‖𝓕 (fun x : E ↦ (ψ x : ℂ)) (t • ξ)‖ ^ 2) ∂posMulHaar) *
          ENNReal.ofReal (‖𝓕 (fun x : E ↦ (f x : ℂ)) ξ‖ ^ 2) ∂volume :=
        lintegral_congr fun ξ ↦ lintegral_mul_const _
          ((hm_psi.comp (continuous_id.prodMk continuous_const)).measurable)
    _ ≤ ∫⁻ ξ : E, ENNReal.ofReal M *
          ENNReal.ofReal (‖𝓕 (fun x : E ↦ (f x : ℂ)) ξ‖ ^ 2) ∂volume :=
        lintegral_mono_ae (hne.mono fun ξ hξ ↦ mul_le_mul_of_nonneg_right
          (by simpa [hsq_eq] using hM ξ hξ) zero_le)
    _ = ENNReal.ofReal M * ∫⁻ x : E, ‖f x‖ₑ ^ (2 : ℝ) ∂volume := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hf_planch]

/-- **Plancherel $L^2$ boundedness of `lpGFunction`**: for `IsLittlewoodPaleyKernelWith ψ δ γ`,
there exists `M ≥ 0` such that `∫_E g(f)(x)² dx ≤ M ∫_E |f(x)|² dx` for all `f ∈ L¹ ∩ L²(E)`. -/
theorem IsLittlewoodPaleyKernelWith.lintegral_lpGFunction_sq_le
    {ψ : E → ℝ} {δ γ C₁ C₂ : ℝ} (hψ : IsLittlewoodPaleyKernelWith ψ δ γ C₁ C₂) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {f : E → ℝ}, Integrable f volume → MemLp f 2 volume →
      ∫⁻ x : E, (lpGFunction ψ f x) ^ (2 : ℝ) ∂volume ≤
        ENNReal.ofReal M * ∫⁻ x : E, ‖f x‖ₑ ^ (2 : ℝ) ∂volume := by
  rcases subsingleton_or_nontrivial E with _ | _
  · refine ⟨0, le_rfl, fun {f} _ _ ↦ ?_⟩
    simp [lpGFunction_def, eLpGFunctionSq_def, lpConv_def, lpDilate_def,
      eq_zero_of_subsingleton hψ.integral_eq_zero]
  obtain ⟨M, hM0, hM⟩ := lintegral_posMulHaar_fourier_sq_mul_le hψ
  refine ⟨M, hM0, fun {f} hf1 hf2 ↦ ?_⟩
  have hm : AEMeasurable (fun p : ℝ × E ↦ ENNReal.ofReal ((lpConv ψ f p.1 p.2) ^ 2))
      (posMulHaar.prod volume) :=
    (((stronglyMeasurable_lpConv hψ.isLittlewoodPaleyKernel.stronglyMeasurable.aestronglyMeasurable
      hf2.aestronglyMeasurable).measurable.pow_const 2).ennreal_ofReal).aemeasurable
  simp_rw [fun x ↦ show (lpGFunction ψ f x) ^ (2 : ℝ) =
      ∫⁻ t, ENNReal.ofReal ((lpConv ψ f t x) ^ 2) ∂posMulHaar from by
    rw [lpGFunction_def, eLpGFunctionSq_def, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]]
  rw [← lintegral_lintegral_swap hm]
  exact hM hf1 hf2

/-- **Plancherel $L^2$ boundedness of `lpLusinArea`**: for `IsLittlewoodPaleyKernelWith ψ δ γ`,
there exists `M ≥ 0` such that `∫_E S(f)(x)² dx ≤ M ∫_E |f(x)|² dx` for all `f ∈ L¹ ∩ L²(E)`. -/
theorem IsLittlewoodPaleyKernelWith.lintegral_lpLusinArea_sq_le
    {ψ : E → ℝ} {δ γ C₁ C₂ : ℝ} (hψ : IsLittlewoodPaleyKernelWith ψ δ γ C₁ C₂) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {f : E → ℝ}, Integrable f volume → MemLp f 2 volume →
      ∫⁻ x : E, (lpLusinArea ψ f x) ^ (2 : ℝ) ∂volume ≤
        ENNReal.ofReal M * ∫⁻ x : E, ‖f x‖ₑ ^ (2 : ℝ) ∂volume := by
  rcases subsingleton_or_nontrivial E with _ | _
  · refine ⟨0, le_rfl, fun {f} _ _ ↦ ?_⟩
    simp [lpLusinArea_def, eLpLusinAreaSq_def, lpConv_def, lpDilate_def,
      eq_zero_of_subsingleton hψ.integral_eq_zero]
  obtain ⟨M₀, hM₀, hM⟩ := hψ.lintegral_lpGFunction_sq_le
  set V₁ : ℝ := (volume (ball (0 : E) (1 : ℝ))).toReal
  have hV₁ : volume (ball (0 : E) (1 : ℝ)) = ENNReal.ofReal V₁ :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  refine ⟨M₀ * V₁, mul_nonneg hM₀ ENNReal.toReal_nonneg, fun {f} hf1 hf2 ↦ ?_⟩
  have hm_lp := stronglyMeasurable_lpConv
    hψ.isLittlewoodPaleyKernel.stronglyMeasurable.aestronglyMeasurable hf2.aestronglyMeasurable
  have heq (x : E) : (lpLusinArea ψ f x) ^ (2 : ℝ) = eLpLusinAreaSq ψ f x := by
    rw [lpLusinArea_def, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
  simp_rw [heq, eLpLusinAreaSq_eq_lintegral_ball
    hψ.isLittlewoodPaleyKernel.stronglyMeasurable.aestronglyMeasurable hf2.aestronglyMeasurable]
  set n : ℝ := (finrank ℝ E : ℝ)
  have hm_y : Measurable fun p : ℝ × E ↦ ENNReal.ofReal ((lpConv ψ f p.1 p.2) ^ 2) :=
    (hm_lp.measurable.pow_const 2).ennreal_ofReal
  have hF_ball : Measurable fun q : (E × ℝ) × E ↦
      if dist q.2 q.1.1 < q.1.2 then ENNReal.ofReal ((lpConv ψ f q.1.2 q.2) ^ 2) else 0 :=
    Measurable.ite (measurableSet_lt (continuous_snd.dist (continuous_fst.comp
      continuous_fst)).measurable (measurable_snd.comp measurable_fst))
      (hm_y.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)) measurable_const
  have hi : Measurable fun p : E × ℝ ↦
      ∫⁻ y in ball p.1 p.2, ENNReal.ofReal ((lpConv ψ f p.2 y) ^ 2) ∂volume := by
    simpa [← lintegral_indicator measurableSet_ball, Set.indicator, mem_ball] using
      hF_ball.lintegral_prod_right
  rw [lintegral_lintegral_swap (hi.mul ((measurable_snd.pow_const _).ennreal_ofReal)).aemeasurable]
  have hinner (t : ℝ) (ht : 0 < t) :
      ∫⁻ x : E, (∫⁻ y in ball x t, ENNReal.ofReal ((lpConv ψ f t y) ^ 2) ∂volume) *
        ENNReal.ofReal (t ^ (-(n + 1))) ∂volume =
      ENNReal.ofReal V₁ * ENNReal.ofReal t⁻¹ *
        ∫⁻ y : E, ENNReal.ofReal ((lpConv ψ f t y) ^ 2) ∂volume := by
    have hi_t : Measurable fun x : E ↦
        ∫⁻ y in ball x t, ENNReal.ofReal ((lpConv ψ f t y) ^ 2) ∂volume :=
      hi.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_mul_const _ hi_t]
    have hm_xy : AEMeasurable (fun q : E × E ↦
        (ball q.1 t).indicator (fun y ↦ ENNReal.ofReal ((lpConv ψ f t y) ^ 2)) q.2)
        (volume.prod volume) :=
      (hF_ball.comp ((measurable_fst.prodMk
        (measurable_const : Measurable fun _ : E × E ↦ t)).prodMk
          measurable_snd)).aemeasurable.congr (.of_forall fun q ↦ by
            simp [Set.indicator, mem_ball])
    have hsw : ∫⁻ x : E, ∫⁻ y in ball x t, ENNReal.ofReal ((lpConv ψ f t y) ^ 2) ∂volume =
        ∫⁻ y : E, volume (ball y t) * ENNReal.ofReal ((lpConv ψ f t y) ^ 2) ∂volume := by
      simp_rw [← lintegral_indicator measurableSet_ball]
      rw [lintegral_lintegral_swap hm_xy]
      refine lintegral_congr fun y ↦ ?_
      have hswap_ind : (fun x : E ↦
            (ball x t).indicator (fun z ↦ ENNReal.ofReal ((lpConv ψ f t z) ^ 2)) y) =
          (ball y t).indicator (fun _ ↦ ENNReal.ofReal ((lpConv ψ f t y) ^ 2)) := funext fun x ↦ by
        by_cases hxy : x ∈ ball y t
        · simp [hxy, (by rwa [mem_ball, dist_comm] : y ∈ ball x t)]
        · simp [hxy, (by rwa [mem_ball, dist_comm] : y ∉ ball x t)]
      rw [hswap_ind, lintegral_indicator measurableSet_ball, setLIntegral_const, mul_comm]
    rw [hsw]
    simp_rw [fun y : E ↦ show volume (ball y t) = ENNReal.ofReal (t ^ n * V₁) from by
      rw [Measure.addHaar_ball_of_pos volume y ht, hV₁, ← ENNReal.ofReal_mul (pow_nonneg ht.le _)]
      congr 1; simp [n, Real.rpow_natCast]]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_right_comm,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 2; rw [mul_comm (t ^ n) V₁, mul_assoc, ← Real.rpow_neg_one t, ← Real.rpow_add ht]
    congr 2; ring
  have hcongr : ∫⁻ t in Set.Ioi (0 : ℝ),
        ∫⁻ x : E, (∫⁻ y in ball x t, ENNReal.ofReal ((lpConv ψ f t y) ^ 2) ∂volume) *
          ENNReal.ofReal (t ^ (-(n + 1))) ∂volume =
      ENNReal.ofReal V₁ * ∫⁻ x : E, (lpGFunction ψ f x) ^ (2 : ℝ) ∂volume := by
    rw [setLIntegral_congr_fun (μ := volume) measurableSet_Ioi fun t ht ↦ hinner t ht]
    simp_rw [mul_assoc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    have hpos_m : ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal t⁻¹ * ∫⁻ y : E, ENNReal.ofReal ((lpConv ψ f t y) ^ 2) ∂volume ∂volume =
        ∫⁻ t, ∫⁻ y : E, ENNReal.ofReal ((lpConv ψ f t y) ^ 2) ∂volume ∂posMulHaar := by
      rw [lintegral_posMulHaar]
      exact setLIntegral_congr_fun (μ := volume) measurableSet_Ioi fun t _ ↦ mul_comm _ _
    simp_rw [fun x : E ↦ show (lpGFunction ψ f x) ^ (2 : ℝ) =
        ∫⁻ t, ENNReal.ofReal ((lpConv ψ f t x) ^ 2) ∂posMulHaar from by
      rw [lpGFunction_def, eLpGFunctionSq_def, ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]]
    rw [hpos_m, lintegral_lintegral_swap hm_y.aemeasurable]
  rw [hcongr, ENNReal.ofReal_mul hM₀, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hM hf1 hf2) zero_le).trans_eq (mul_left_comm _ _ _)

end FourierAndL2

section L2OperatorsAndCZ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma denseRange_lpIntSubmodule :
    DenseRange (
      { carrier := {f : Lp ℝ 2 (volume : Measure E) | Integrable (f : E → ℝ) volume}
        zero_mem' := (integrable_zero E ℝ volume).congr (Lp.coeFn_zero ℝ 2 volume).symm
        add_mem' := fun hf hg ↦ (hf.add hg).congr (Lp.coeFn_add _ _).symm
        smul_mem' := fun c _ hf ↦ (hf.smul c).congr (Lp.coeFn_smul c _).symm } :
      Submodule ℝ (Lp ℝ 2 (volume : Measure E))).subtype := by
  refine denseRange_subtype_val.2 fun g ↦ Metric.mem_closure_iff.mpr fun r hr ↦ ?_
  have hsf := Lp.simpleFunc.dense (E := ℝ) (p := 2) (μ := (volume : Measure E)) (by norm_num)
  obtain ⟨y, hy_mem, hy_dist⟩ := Metric.mem_closure_iff.mp (hsf g) r hr
  let f_sf : Lp.simpleFunc ℝ 2 (volume : Measure E) := ⟨y, SetLike.mem_coe.mp hy_mem⟩
  have h1 : Integrable (Lp.simpleFunc.toSimpleFunc f_sf) volume :=
    (SimpleFunc.memLp_iff_integrable (by norm_num) (by norm_num)).mp (Lp.simpleFunc.memLp f_sf)
  exact ⟨y, h1.congr (Lp.simpleFunc.toSimpleFunc_eq_toFun f_sf), hy_dist⟩

private lemma tail_integrable_of_integrable {δ : ℝ} (hδ : 0 < δ) {f : E → ℝ}
    (hf1 : Integrable f volume) :
    Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + δ)) * |f y|) volume :=
  hf1.norm.mono'
    (((Continuous.rpow_const (continuous_const.add continuous_norm)
      fun _ ↦ Or.inl (by positivity : (0 : ℝ) < 1 + ‖_‖).ne').measurable.aemeasurable.mul
        hf1.aestronglyMeasurable.norm.aemeasurable).aestronglyMeasurable)
    (.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (abs_nonneg _)),
        Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos
        (by linarith [norm_nonneg y])
        (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])))

private lemma lintegral_enorm_sq_lt_top_of_memLp {f : E → ℝ} (hf2 : MemLp f 2 volume) :
    ∫⁻ x : E, ‖f x‖ₑ ^ (2 : ℝ) ∂volume < ∞ := by
  have hlt := hf2.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf2.aestronglyMeasurable,
    ENNReal.toReal_ofNat, one_div] at hlt
  have h2 := ENNReal.rpow_lt_top_of_nonneg (by positivity : (0 : ℝ) ≤ 2) hlt.ne
  rwa [← ENNReal.rpow_mul, show (2 : ℝ)⁻¹ * 2 = 1 by norm_num, ENNReal.rpow_one] at h2

private lemma exists_lpSliceExtend {α : Type*} [MeasurableSpace α]
    [MeasurableSpace.CountablyGenerated α] {μ : Measure α} [SigmaFinite μ]
    (F : (E → ℝ) → E → α → ℝ)
    (hFm : ∀ f : Lp ℝ 2 (volume : Measure E), Measurable (Function.uncurry (F f)))
    (hmem : ∀ f : Lp ℝ 2 (volume : Measure E), Integrable (f : E → ℝ) volume →
      ∀ᵐ x ∂(volume : Measure E), MemLp (F f x) 2 μ)
    (hadd : ∀ f g : Lp ℝ 2 (volume : Measure E),
      Integrable (f : E → ℝ) volume → Integrable (g : E → ℝ) volume →
      ∀ᵐ x ∂(volume : Measure E), (F (f + g : Lp ℝ 2 (volume : Measure E)) x) =ᵐ[μ]
        fun a ↦ F f x a + F g x a)
    (hsm : ∀ (c : ℝ) (f : Lp ℝ 2 (volume : Measure E)), Integrable (f : E → ℝ) volume →
      ∀ᵐ x ∂(volume : Measure E), (F (c • f : Lp ℝ 2 (volume : Measure E)) x) =ᵐ[μ]
        fun a ↦ c * F f x a)
    (M : ℝ) (hM0 : 0 ≤ M)
    (hbd : ∀ f : Lp ℝ 2 (volume : Measure E), Integrable (f : E → ℝ) volume →
      ∫⁻ x : E, (∫⁻ a : α, ‖F f x a‖ₑ ^ (2 : ℝ) ∂μ) ∂volume ≤
        ENNReal.ofReal M * ∫⁻ x : E, ‖f x‖ₑ ^ (2 : ℝ) ∂volume) :
    ∃ T : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp (Lp ℝ 2 μ) 2 volume,
      ∀ (f : Lp ℝ 2 (volume : Measure E)), Integrable (f : E → ℝ) volume →
        ∀ᵐ x : E, (T f x : α → ℝ) =ᵐ[μ] F f x ∧
          ‖T f x‖ₑ = (∫⁻ a : α, ‖F f x a‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  classical
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : SecondCountableTopology (Lp ℝ 2 μ) := Lp.SecondCountableTopology
  let slice (f : Lp ℝ 2 (volume : Measure E)) (x : E) : Lp ℝ 2 μ :=
    if h : MemLp (F f x) 2 μ then h.toLp (F f x) else 0
  have hnorm_slice (f : Lp ℝ 2 (volume : Measure E)) (hf1 : Integrable (f : E → ℝ) volume) :
      ∀ᵐ x : E, ‖slice f x‖ₑ = (∫⁻ a : α, ‖F f x a‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) :=
    (hmem f hf1).mono fun x hx ↦ by
      have hsl : slice f x = hx.toLp (F f x) := dite_eq_left hx
      rw [hsl, Lp.eNorm_toLp hx,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hx.aestronglyMeasurable,
        ENNReal.toReal_ofNat, one_div]
  have hm_fun (f : Lp ℝ 2 (volume : Measure E)) (hf1 : Integrable (f : E → ℝ) volume) :
      MemLp (slice f) 2 volume := by
    have hmeas : AEStronglyMeasurable (slice f) volume := by
      rw [TauCeti.aestronglyMeasurable_iff_forall_inner (𝕜 := ℝ)]
      intro v
      have hprod_m : StronglyMeasurable (Function.uncurry fun x a ↦ v a * F f x a) :=
        (((Lp.stronglyMeasurable v).measurable.comp measurable_snd).mul (hFm f)).stronglyMeasurable
      have hint_m : StronglyMeasurable fun x ↦ ∫ a, v a * F f x a ∂μ :=
        MeasureTheory.StronglyMeasurable.integral_prod_right (ν := μ) hprod_m
      refine hint_m.aestronglyMeasurable.congr ((hmem f hf1).mono fun x hx ↦ ?_)
      have hsl : slice f x = hx.toLp (F f x) := dite_eq_left hx
      dsimp only
      rw [hsl, L2.inner_toLp v hx]
      exact integral_congr_ae (.of_forall fun a ↦ by simp [mul_comm])
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas,
      ENNReal.toReal_ofNat, one_div]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
    have hae_sq : ∀ᵐ x ∂(volume : Measure E),
        ‖slice f x‖ₑ ^ (2 : ℝ) = ∫⁻ a : α, ‖F f x a‖ₑ ^ (2 : ℝ) ∂μ :=
      (hnorm_slice f hf1).mono fun x hx ↦ by
        rw [hx, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    rw [lintegral_congr_ae hae_sq]
    exact (hbd f hf1).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lintegral_enorm_sq_lt_top_of_memLp (Lp.memLp f)))
  let D : Submodule ℝ (Lp ℝ 2 (volume : Measure E)) :=
    { carrier := {f | Integrable (f : E → ℝ) volume}
      zero_mem' := (integrable_zero E ℝ volume).congr (Lp.coeFn_zero ℝ 2 volume).symm
      add_mem' := fun hf hg ↦ (hf.add hg).congr (Lp.coeFn_add _ _).symm
      smul_mem' := fun c _ hf ↦ (hf.smul c).congr (Lp.coeFn_smul c _).symm }
  let T₀ : D →ₗ[ℝ] Lp (Lp ℝ 2 μ) 2 (volume : Measure E) :=
    { toFun := fun f ↦ (hm_fun f.1 f.2).toLp (slice f.1)
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [(hm_fun (f + g).1 (f + g).2).coeFn_toLp,
          (hm_fun f.1 f.2).coeFn_toLp, (hm_fun g.1 g.2).coeFn_toLp,
          hmem f.1 f.2, hmem g.1 g.2, hmem (f + g).1 (f + g).2, hadd f.1 g.1 f.2 g.2,
          Lp.coeFn_add ((hm_fun f.1 f.2).toLp (slice f.1))
            ((hm_fun g.1 g.2).toLp (slice g.1))] with
          x hfg hf hg hmf hmg hmfg haddx haddlp
        change _ = (↑((hm_fun f.1 f.2).toLp (slice f.1) +
          (hm_fun g.1 g.2).toLp (slice g.1)) : E → Lp ℝ 2 μ) x
        rw [hfg, haddlp, Pi.add_apply, hf, hg]
        have hs1 : slice (f + g).1 x = hmfg.toLp (F (f + g).1 x) := dite_eq_left hmfg
        have hs2 : slice f.1 x = hmf.toLp (F f.1 x) := dite_eq_left hmf
        have hs3 : slice g.1 x = hmg.toLp (F g.1 x) := dite_eq_left hmg
        rw [hs1, hs2, hs3, ← hmf.toLp_add hmg]
        exact Lp.ext (hmfg.coeFn_toLp.trans (haddx.trans (hmf.add hmg).coeFn_toLp.symm))
      map_smul' := fun c f ↦ Lp.ext <| by
        filter_upwards [(hm_fun (c • f).1 (c • f).2).coeFn_toLp,
          (hm_fun f.1 f.2).coeFn_toLp, hmem f.1 f.2, hmem (c • f).1 (c • f).2,
          hsm c f.1 f.2, Lp.coeFn_smul c ((hm_fun f.1 f.2).toLp (slice f.1))] with
          x hcf hf hmf hmcf hsmx hsmlp
        change _ = (↑(c • (hm_fun f.1 f.2).toLp (slice f.1)) : E → Lp ℝ 2 μ) x
        rw [hcf, hsmlp, Pi.smul_apply, hf]
        have hs1 : slice (c • f).1 x = hmcf.toLp (F (c • f).1 x) := dite_eq_left hmcf
        have hs2 : slice f.1 x = hmf.toLp (F f.1 x) := dite_eq_left hmf
        rw [hs1, hs2, ← hmf.toLp_const_smul c]
        exact Lp.ext (hmcf.coeFn_toLp.trans (hsmx.trans (hmf.const_smul c).coeFn_toLp.symm)) }
  have hnorm_bd : ∀ f : D, ‖T₀ f‖ ≤ Real.sqrt M * ‖(f : Lp ℝ 2 (volume : Measure E))‖ :=
    fun f ↦ by
      have hae_sq : ∀ᵐ x ∂(volume : Measure E),
          ‖slice f.1 x‖ₑ ^ (2 : ℝ) = ∫⁻ a : α, ‖F f.1 x a‖ₑ ^ (2 : ℝ) ∂μ :=
        (hnorm_slice f.1 f.2).mono fun x hx ↦ by
          rw [hx, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
      have hel : eLpNorm (T₀ f) 2 volume ≤ ENNReal.ofReal (Real.sqrt M) * eLpNorm f.1 2 volume := by
        change eLpNorm ((hm_fun f.1 f.2).toLp (slice f.1)) 2 volume ≤ _
        rw [eLpNorm_congr_ae (hm_fun f.1 f.2).coeFn_toLp,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
            (hm_fun f.1 f.2).aestronglyMeasurable,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
            (Lp.aestronglyMeasurable f.1),
          ENNReal.toReal_ofNat, one_div, lintegral_congr_ae hae_sq]
        have hstep1 :
            (∫⁻ x : E, ∫⁻ a : α, ‖F f.1 x a‖ₑ ^ (2 : ℝ) ∂μ ∂volume) ^ (2 : ℝ)⁻¹ ≤
              (ENNReal.ofReal M * ∫⁻ x : E, ‖f.1 x‖ₑ ^ (2 : ℝ) ∂volume) ^ (2 : ℝ)⁻¹ :=
          ENNReal.rpow_le_rpow (hbd f.1 f.2) (by positivity)
        have hstep2 :
            (ENNReal.ofReal M * ∫⁻ x : E, ‖f.1 x‖ₑ ^ (2 : ℝ) ∂volume) ^ (2 : ℝ)⁻¹ =
              ENNReal.ofReal (Real.sqrt M) *
                (∫⁻ x : E, ‖f.1 x‖ₑ ^ (2 : ℝ) ∂volume) ^ (2 : ℝ)⁻¹ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.ofReal_rpow_of_nonneg hM0 (by positivity), Real.sqrt_eq_rpow, one_div]
        exact hstep1.trans_eq hstep2
      simpa only [← Lp.norm_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg M)]
        using ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (Lp.memLp f.1).eLpNorm_lt_top.ne) hel
  have hdense : DenseRange D.subtype := denseRange_lpIntSubmodule
  refine ⟨T₀.extendOfNorm D.subtype, fun f hf1 ↦ ?_⟩
  have hfeq : T₀.extendOfNorm D.subtype f = T₀ ⟨f, hf1⟩ := by
    change T₀.extendOfNorm D.subtype (D.subtype ⟨f, hf1⟩) = T₀ ⟨f, hf1⟩
    exact LinearMap.extendOfNorm_eq hdense
      ⟨Real.sqrt M, fun g ↦ by simpa only [Submodule.coe_subtype] using hnorm_bd g⟩ ⟨f, hf1⟩
  rw [hfeq]
  filter_upwards [(hm_fun f hf1).coeFn_toLp, hmem f hf1, hnorm_slice f hf1] with x htx hmx hnx
  change (T₀ ⟨f, hf1⟩ : E → Lp ℝ 2 μ) x = slice f x at htx
  have hsl : slice f x = hmx.toLp (F f x) := dite_eq_left hmx
  rw [htx, hsl]
  exact ⟨hmx.coeFn_toLp, by rw [← hsl]; exact hnx⟩

private lemma lpG_slice_memLp {ψ : E → ℝ} {δ γ C₁ C₂ : ℝ}
    (hψ : IsLittlewoodPaleyKernelWith ψ δ γ C₁ C₂) {f : E → ℝ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    ∀ᵐ x ∂(volume : Measure E), MemLp (fun t : ℝ ↦ lpConv ψ f t x) 2 posMulHaar := by
  obtain ⟨M, _, hM⟩ := hψ.lintegral_lpGFunction_sq_le
  have hlt := (hM hf1 hf2).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lintegral_enorm_sq_lt_top_of_memLp hf2))
  have hm_sq : Measurable fun x : E ↦
      ∫⁻ t : ℝ, ENNReal.ofReal ((lpConv ψ f t x) ^ 2) ∂posMulHaar :=
    (((stronglyMeasurable_lpConv hψ.isLittlewoodPaleyKernel.stronglyMeasurable.aestronglyMeasurable
      hf2.aestronglyMeasurable).measurable.pow_const 2).ennreal_ofReal).lintegral_prod_left'
  have hae : ∀ᵐ x ∂(volume : Measure E),
      (∫⁻ t : ℝ, ENNReal.ofReal ((lpConv ψ f t x) ^ 2) ∂posMulHaar) < ∞ :=
    ae_lt_top' hm_sq.aemeasurable <| by
      simpa only [fun x ↦ show (lpGFunction ψ f x) ^ (2 : ℝ) =
          ∫⁻ t : ℝ, ENNReal.ofReal ((lpConv ψ f t x) ^ 2) ∂posMulHaar from by
        rw [lpGFunction_def, eLpGFunctionSq_def, ← ENNReal.rpow_mul,
          show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]] using hlt.ne
  filter_upwards [hae] with x hx
  have hm : AEStronglyMeasurable (fun t : ℝ ↦ lpConv ψ f t x) posMulHaar :=
    ((stronglyMeasurable_lpConv hψ.isLittlewoodPaleyKernel.stronglyMeasurable.aestronglyMeasurable
      hf2.aestronglyMeasurable).comp_measurable
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm,
    ENNReal.toReal_ofNat, one_div]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
  rwa [show (∫⁻ t : ℝ, ‖lpConv ψ f t x‖ₑ ^ (2 : ℝ) ∂posMulHaar) =
      ∫⁻ t : ℝ, ENNReal.ofReal ((lpConv ψ f t x) ^ 2) ∂posMulHaar from lintegral_congr fun t ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity),
      Real.rpow_two, sq_abs]]

private lemma lpS_slice_memLp {ψ : E → ℝ} {δ γ C₁ C₂ : ℝ}
    (hψ : IsLittlewoodPaleyKernelWith ψ δ γ C₁ C₂) {f : E → ℝ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    ∀ᵐ x ∂(volume : Measure E),
      MemLp (fun p : E × ℝ ↦ lpConv ψ f p.2 (x + p.1)) 2 (lusinConeMeasure E) := by
  obtain ⟨M, _, hM⟩ := hψ.lintegral_lpLusinArea_sq_le
  have hlt := (hM hf1 hf2).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lintegral_enorm_sq_lt_top_of_memLp hf2))
  have hm_sq : Measurable fun x : E ↦
      ∫⁻ p : E × ℝ, ENNReal.ofReal ((lpConv ψ f p.2 (x + p.1)) ^ 2) ∂(lusinConeMeasure E) :=
    ((((stronglyMeasurable_lpConv
      hψ.isLittlewoodPaleyKernel.stronglyMeasurable.aestronglyMeasurable
        hf2.aestronglyMeasurable).measurable.comp
          ((measurable_snd.comp measurable_snd).prodMk
            (measurable_fst.add (measurable_fst.comp measurable_snd)))).pow_const
              2).ennreal_ofReal).lintegral_prod_right
  have hae : ∀ᵐ x ∂(volume : Measure E),
      (∫⁻ p : E × ℝ, ENNReal.ofReal ((lpConv ψ f p.2 (x + p.1)) ^ 2)
        ∂(lusinConeMeasure E)) < ∞ :=
    ae_lt_top' hm_sq.aemeasurable <| by
      simpa only [fun x ↦ show (lpLusinArea ψ f x) ^ (2 : ℝ) =
          ∫⁻ p : E × ℝ, ENNReal.ofReal ((lpConv ψ f p.2 (x + p.1)) ^ 2)
            ∂(lusinConeMeasure E) from by
        rw [lpLusinArea_def, eLpLusinAreaSq_def, ← ENNReal.rpow_mul,
          show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]] using hlt.ne
  filter_upwards [hae] with x hx
  have hm : AEStronglyMeasurable (fun p : E × ℝ ↦ lpConv ψ f p.2 (x + p.1))
      (lusinConeMeasure E) :=
    ((stronglyMeasurable_lpConv hψ.isLittlewoodPaleyKernel.stronglyMeasurable.aestronglyMeasurable
      hf2.aestronglyMeasurable).comp_measurable
        (measurable_snd.prodMk (measurable_const.add measurable_fst))).aestronglyMeasurable
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm,
    ENNReal.toReal_ofNat, one_div]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
  rwa [show (∫⁻ p : E × ℝ, ‖lpConv ψ f p.2 (x + p.1)‖ₑ ^ (2 : ℝ) ∂(lusinConeMeasure E)) =
      ∫⁻ p : E × ℝ, ENNReal.ofReal ((lpConv ψ f p.2 (x + p.1)) ^ 2) ∂(lusinConeMeasure E) from
    lintegral_congr fun p ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity),
        Real.rpow_two, sq_abs]]

private lemma exists_lpGOperator {ψ : E → ℝ} {δ γ : ℝ} (hψ : IsLittlewoodPaleyKernel ψ δ γ) :
    ∃ T : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp (Lp ℝ 2 posMulHaar) 2 (volume : Measure E),
      ∀ (f : Lp ℝ 2 (volume : Measure E)), Integrable (f : E → ℝ) volume →
        ∀ᵐ x : E, (T f x : ℝ → ℝ) =ᵐ[posMulHaar] (fun t ↦ lpConv ψ f t x) ∧
          ‖T f x‖ₑ = (∫⁻ t : ℝ, ‖lpConv ψ f t x‖ₑ ^ (2 : ℝ) ∂posMulHaar) ^ (1 / 2 : ℝ) := by
  obtain ⟨C₁, C₂, hw⟩ := (isLittlewoodPaleyKernel_iff.mp hψ)
  obtain ⟨M, hM0, hM⟩ := hw.lintegral_lpGFunction_sq_le
  refine exists_lpSliceExtend (E := E) (μ := posMulHaar) (fun f x t ↦ lpConv ψ f t x)
    (fun f ↦ (stronglyMeasurable_lpConv hψ.stronglyMeasurable.aestronglyMeasurable
      (Lp.aestronglyMeasurable f)).measurable.comp measurable_swap)
    (fun f hf1 ↦ lpG_slice_memLp hw hf1 (Lp.memLp f))
    (fun f g hf1 hg1 ↦ ae_of_all _ fun x ↦ ae_pos_posMulHaar.mono fun t ht ↦ by
      have h1 := integrable_lpConv_of_tail hψ.stronglyMeasurable.aestronglyMeasurable
        (Lp.aestronglyMeasurable f) hw.c1_pos.le hw.abs_le
        (tail_integrable_of_integrable hw.delta_pos hf1) ht x
      have h2 := integrable_lpConv_of_tail hψ.stronglyMeasurable.aestronglyMeasurable
        (Lp.aestronglyMeasurable g) hw.c1_pos.le hw.abs_le
        (tail_integrable_of_integrable hw.delta_pos hg1) ht x
      calc lpConv ψ (f + g : Lp ℝ 2 (volume : Measure E)) t x
          = lpConv ψ (fun y ↦ f y + g y) t x := by
            simp only [lpConv_def]; exact integral_congr_ae ((Lp.coeFn_add f g).mono fun y hy ↦ by
              dsimp only; rw [hy]; rfl)
        _ = lpConv ψ f t x + lpConv ψ g t x := lpConv_add h1 h2)
    (fun c f _ ↦ ae_of_all _ fun x ↦ ae_of_all _ fun t ↦ by
      calc lpConv ψ (c • f : Lp ℝ 2 (volume : Measure E)) t x
          = lpConv ψ (fun y ↦ c * f y) t x := by
            simp only [lpConv_def]; exact integral_congr_ae ((Lp.coeFn_smul c f).mono fun y hy ↦ by
              dsimp only; rw [hy]; rfl)
        _ = c * lpConv ψ f t x := lpConv_const_mul_right _ _ _ _ _)
    M hM0 (fun f hf1 ↦ by
      have heq : (fun x : E ↦ ∫⁻ t : ℝ, ‖lpConv ψ f t x‖ₑ ^ (2 : ℝ) ∂posMulHaar) =
          fun x : E ↦ (lpGFunction ψ f x) ^ (2 : ℝ) := funext fun x ↦ by
        rw [lpGFunction_def, eLpGFunctionSq_def, ← ENNReal.rpow_mul,
          show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
        exact lintegral_congr fun t ↦ by
          rw [Real.eNorm_eq_ofReal_abs,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity),
            Real.rpow_two, sq_abs]
      simpa only [heq] using hM hf1 (Lp.memLp f))

private lemma exists_lpSOperator {ψ : E → ℝ} {δ γ : ℝ} (hψ : IsLittlewoodPaleyKernel ψ δ γ) :
    ∃ T : Lp ℝ 2 (volume : Measure E) →L[ℝ]
        Lp (Lp ℝ 2 (lusinConeMeasure E)) 2 (volume : Measure E),
      ∀ (f : Lp ℝ 2 (volume : Measure E)), Integrable (f : E → ℝ) volume →
        ∀ᵐ x : E, (T f x : E × ℝ → ℝ) =ᵐ[lusinConeMeasure E]
            (fun p ↦ lpConv ψ f p.2 (x + p.1)) ∧
          ‖T f x‖ₑ = (∫⁻ p : E × ℝ, ‖lpConv ψ f p.2 (x + p.1)‖ₑ ^ (2 : ℝ)
            ∂(lusinConeMeasure E)) ^ (1 / 2 : ℝ) := by
  obtain ⟨C₁, C₂, hw⟩ := (isLittlewoodPaleyKernel_iff.mp hψ)
  obtain ⟨M, hM0, hM⟩ := hw.lintegral_lpLusinArea_sq_le
  refine exists_lpSliceExtend (E := E) (μ := lusinConeMeasure E)
    (fun f x p ↦ lpConv ψ f p.2 (x + p.1))
    (fun f ↦ (stronglyMeasurable_lpConv hψ.stronglyMeasurable.aestronglyMeasurable
      (Lp.aestronglyMeasurable f)).measurable.comp
        ((measurable_snd.comp measurable_snd).prodMk
          (measurable_fst.add (measurable_fst.comp measurable_snd))))
    (fun f hf1 ↦ lpS_slice_memLp hw hf1 (Lp.memLp f))
    (fun f g hf1 hg1 ↦ ae_of_all _ fun x ↦ (ae_mem_lusinConeMeasure E).mono fun p hp ↦ by
      have h1 := integrable_lpConv_of_tail hψ.stronglyMeasurable.aestronglyMeasurable
        (Lp.aestronglyMeasurable f) hw.c1_pos.le hw.abs_le
        (tail_integrable_of_integrable hw.delta_pos hf1) hp.2 (x + p.1)
      have h2 := integrable_lpConv_of_tail hψ.stronglyMeasurable.aestronglyMeasurable
        (Lp.aestronglyMeasurable g) hw.c1_pos.le hw.abs_le
        (tail_integrable_of_integrable hw.delta_pos hg1) hp.2 (x + p.1)
      calc lpConv ψ (f + g : Lp ℝ 2 (volume : Measure E)) p.2 (x + p.1)
          = lpConv ψ (fun y ↦ f y + g y) p.2 (x + p.1) := by
            simp only [lpConv_def]; exact integral_congr_ae ((Lp.coeFn_add f g).mono fun y hy ↦ by
              dsimp only; rw [hy]; rfl)
        _ = lpConv ψ f p.2 (x + p.1) + lpConv ψ g p.2 (x + p.1) := lpConv_add h1 h2)
    (fun c f _ ↦ ae_of_all _ fun x ↦ ae_of_all _ fun p ↦ by
      calc lpConv ψ (c • f : Lp ℝ 2 (volume : Measure E)) p.2 (x + p.1)
          = lpConv ψ (fun y ↦ c * f y) p.2 (x + p.1) := by
            simp only [lpConv_def]; exact integral_congr_ae ((Lp.coeFn_smul c f).mono fun y hy ↦ by
              dsimp only; rw [hy]; rfl)
        _ = c * lpConv ψ f p.2 (x + p.1) := lpConv_const_mul_right _ _ _ _ _)
    M hM0 (fun f hf1 ↦ by
      have heq : (fun x : E ↦
          ∫⁻ p : E × ℝ, ‖lpConv ψ f p.2 (x + p.1)‖ₑ ^ (2 : ℝ) ∂(lusinConeMeasure E)) =
          fun x : E ↦ (lpLusinArea ψ f x) ^ (2 : ℝ) := funext fun x ↦ by
        rw [lpLusinArea_def, eLpLusinAreaSq_def, ← ENNReal.rpow_mul,
          show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
        exact lintegral_congr fun p ↦ by
          rw [Real.eNorm_eq_ofReal_abs,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity),
            Real.rpow_two, sq_abs]
      simpa only [heq] using hM hf1 (Lp.memLp f))

/-- Bounded linear Littlewood–Paley `g`-operator on `L²(E)` valued in `L²(E; L²(posMulHaar))`. -/
def IsLittlewoodPaleyKernel.lpGOperator {ψ : E → ℝ} {δ γ : ℝ}
    (hψ : IsLittlewoodPaleyKernel ψ δ γ) :
    Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp (Lp ℝ 2 posMulHaar) 2 (volume : Measure E) :=
  (exists_lpGOperator hψ).choose

/-- Bounded linear Lusin area operator on `L²(E)` valued in `L²(E; L²(lusinConeMeasure E))`. -/
def IsLittlewoodPaleyKernel.lpSOperator {ψ : E → ℝ} {δ γ : ℝ}
    (hψ : IsLittlewoodPaleyKernel ψ δ γ) :
    Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp (Lp ℝ 2 (lusinConeMeasure E)) 2 (volume : Measure E) :=
  (exists_lpSOperator hψ).choose

/-- For `f ∈ L¹ ∩ L²(E)`, `(hψ.lpGOperator f) x` agrees `posMulHaar`-a.e. with `t ↦ (ψ_t * f)(x)`
for almost every `x ∈ E`. -/
theorem IsLittlewoodPaleyKernel.lpGOperator_ae_toLp {ψ : E → ℝ} {δ γ : ℝ}
    (hψ : IsLittlewoodPaleyKernel ψ δ γ) {f : Lp ℝ 2 (volume : Measure E)}
    (hf1 : Integrable (f : E → ℝ) volume) :
    ∀ᵐ x : E, ((hψ.lpGOperator f x : Lp ℝ 2 posMulHaar) : ℝ → ℝ) =ᵐ[posMulHaar]
      fun t ↦ lpConv ψ f t x :=
  ((exists_lpGOperator hψ).choose_spec f hf1).mono fun _ h ↦ h.1

/-- For `f ∈ L¹ ∩ L²(E)`, `(hψ.lpSOperator f) x` agrees `lusinConeMeasure E`-a.e. with
`(u, t) ↦ (ψ_t * f)(x + u)` for almost every `x ∈ E`. -/
theorem IsLittlewoodPaleyKernel.lpSOperator_ae_toLp {ψ : E → ℝ} {δ γ : ℝ}
    (hψ : IsLittlewoodPaleyKernel ψ δ γ) {f : Lp ℝ 2 (volume : Measure E)}
    (hf1 : Integrable (f : E → ℝ) volume) :
    ∀ᵐ x : E, ((hψ.lpSOperator f x : Lp ℝ 2 (lusinConeMeasure E)) : E × ℝ → ℝ)
      =ᵐ[lusinConeMeasure E] fun p ↦ lpConv ψ f p.2 (x + p.1) :=
  ((exists_lpSOperator hψ).choose_spec f hf1).mono fun _ h ↦ h.1

/-- Pointwise a.e. enorm equality `‖hψ.lpGOperator f x‖ₑ = lpGFunction ψ f x` for
`f ∈ L¹ ∩ L²(E)`. -/
theorem IsLittlewoodPaleyKernel.ae_enorm_lpGOperator_eq_lpGFunction {ψ : E → ℝ} {δ γ : ℝ}
    (hψ : IsLittlewoodPaleyKernel ψ δ γ) {f : Lp ℝ 2 (volume : Measure E)}
    (hf1 : Integrable (f : E → ℝ) volume) :
    ∀ᵐ x : E, ‖hψ.lpGOperator f x‖ₑ = lpGFunction ψ f x :=
  ((exists_lpGOperator hψ).choose_spec f hf1).mono fun _ hx ↦ hx.2.trans <| by
    rw [lpGFunction_def, eLpGFunctionSq_def]
    congr 1
    exact lintegral_congr fun t ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity),
        Real.rpow_two, sq_abs]

/-- Pointwise a.e. enorm equality `‖hψ.lpSOperator f x‖ₑ = lpLusinArea ψ f x` for
`f ∈ L¹ ∩ L²(E)`. -/
theorem IsLittlewoodPaleyKernel.ae_enorm_lpSOperator_eq_lpLusinArea {ψ : E → ℝ} {δ γ : ℝ}
    (hψ : IsLittlewoodPaleyKernel ψ δ γ) {f : Lp ℝ 2 (volume : Measure E)}
    (hf1 : Integrable (f : E → ℝ) volume) :
    ∀ᵐ x : E, ‖hψ.lpSOperator f x‖ₑ = lpLusinArea ψ f x :=
  ((exists_lpSOperator hψ).choose_spec f hf1).mono fun _ hx ↦ hx.2.trans <| by
    rw [lpLusinArea_def, eLpLusinAreaSq_def]
    congr 1
    exact lintegral_congr fun p ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity),
        Real.rpow_two, sq_abs]

private lemma integrable_of_vanish_outside_compact {G : Type*} [NormedAddCommGroup G]
    (h : Lp G 2 (volume : Measure E)) {s : Set E} (hs : IsCompact s)
    (hvan : ∀ᵐ x, x ∉ s → h x = 0) :
    Integrable (h : E → G) volume := by
  refine ((integrableOn_Lp_of_measure_ne_top h (by norm_num)
    hs.measure_lt_top.ne).integrable_indicator hs.measurableSet).congr ?_
  filter_upwards [hvan] with x hx
  by_cases hxs : x ∈ s <;> simp [hxs, hx]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma norm_kernel_le_on_compact_disjoint {G : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {K : E → E → ℝ →L[ℝ] G} {C₀ C : ℝ≥0} {δ : ℝ}
    (hK : IsStandardCZKernel K C₀ C δ) {s₁ s₂ : Set E}
    (hs₁ : IsCompact s₁) (hs₂ : IsCompact s₂) (hd : Disjoint s₁ s₂) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ s₁, ∀ y ∈ s₂, ‖K x y‖ ≤ B := by
  have : FiniteDimensional ℝ E := hK.1
  rcases s₁.eq_empty_or_nonempty with rfl | hne₁
  · exact ⟨0, le_rfl, fun _ h ↦ absurd h (notMem_empty _)⟩
  rcases s₂.eq_empty_or_nonempty with rfl | hne₂
  · exact ⟨0, le_rfl, fun _ _ _ h ↦ absurd h (notMem_empty _)⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hs₁.exists_isMinOn hne₁ (continuous_infDist_pt s₂).continuousOn
  have hdx : 0 < infDist x₀ s₂ :=
    (hs₂.isClosed.notMem_iff_infDist_pos hne₂).mp (hd.notMem_of_mem_left hx₀)
  refine ⟨(C₀ : ℝ) * (infDist x₀ s₂) ^ (-(finrank ℝ E : ℝ)), by positivity, fun x hx y hy ↦ ?_⟩
  refine (hK.2.2.2.1 x y (hd.ne_of_mem hx hy)).trans (mul_le_mul_of_nonneg_left ?_ C₀.coe_nonneg)
  exact Real.rpow_le_rpow_of_nonpos hdx ((hmin hx).trans (infDist_le_dist_of_mem hy))
    (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])

private lemma hasCZKernelRep_adjoint_of_rep {G : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {T : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp G 2 (volume : Measure E)}
    {K : E → E → ℝ →L[ℝ] G} {C₀ C : ℝ≥0} {δ : ℝ}
    (hK : IsStandardCZKernel K C₀ C δ) (hrep : HasCZKernelRep T K) :
    HasCZKernelRep (ContinuousLinearMap.adjoint T)
      (fun x y ↦ ContinuousLinearMap.adjoint (K y x)) := by
  intro h s hs hvan
  have hh_int : Integrable (h : E → G) volume := integrable_of_vanish_outside_compact h hs hvan
  have hball_eq : ∀ y₀ : E, ∀ r : ℝ, 0 < r → closedBall y₀ r ⊆ sᶜ →
      ∀ᵐ y ∂(volume.restrict (closedBall y₀ r)),
        (ContinuousLinearMap.adjoint T h : E → ℝ) y =
          ∫ x : E, ContinuousLinearMap.adjoint (K x y) (h x) ∂volume := by
    intro y₀ r _ hr_sub
    have hs' : IsCompact (closedBall y₀ r) := isCompact_closedBall y₀ r
    have hd : Disjoint s (closedBall y₀ r) := disjoint_compl_right.mono_right hr_sub
    obtain ⟨B, hB0, hB⟩ := norm_kernel_le_on_compact_disjoint hK.swap hs' hs hd.symm
    have hint_adj : IntegrableOn (fun y : E ↦
        ∫ x : E, ContinuousLinearMap.adjoint (K x y) (h x) ∂volume) (closedBall y₀ r) volume := by
      have hm_rhs : AEStronglyMeasurable (fun y : E ↦
          ∫ x : E, ContinuousLinearMap.adjoint (K x y) (h x) ∂volume)
          (volume.restrict (closedBall y₀ r)) := by
        have hK_adj : StronglyMeasurable fun p : E × E ↦ ContinuousLinearMap.adjoint (K p.2 p.1) :=
          ContinuousLinearMap.adjoint.continuous.comp_stronglyMeasurable
            (hK.2.1.comp_measurable measurable_swap)
        have h_clm : StronglyMeasurable
            (fun p : E × E ↦ ContinuousLinearMap.adjoint (K p.2 p.1) (h p.2)) :=
          (ContinuousLinearMap.apply ℝ ℝ (E' := G)).continuous₂.comp_stronglyMeasurable
            (((Lp.stronglyMeasurable h).comp_measurable measurable_snd).prodMk hK_adj)
        exact h_clm.integral_prod_right.aestronglyMeasurable.restrict
      refine (integrableOn_const hs'.measure_lt_top.ne
        (C := B * ∫ x : E, ‖h x‖ ∂volume)).mono' hm_rhs ?_
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
      calc ‖∫ x : E, ContinuousLinearMap.adjoint (K x y) (h x) ∂volume‖
          ≤ ∫ x : E, ‖ContinuousLinearMap.adjoint (K x y) (h x)‖ ∂volume :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x : E, s.indicator (fun x ↦ B * ‖h x‖) x ∂volume := by
            refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
              ((hh_int.norm.const_mul B).integrableOn.integrable_indicator hs.measurableSet) ?_
            filter_upwards [hvan] with x hx
            by_cases hxs : x ∈ s
            · rw [Set.indicator_of_mem hxs]
              calc ‖ContinuousLinearMap.adjoint (K x y) (h x)‖
                  ≤ ‖ContinuousLinearMap.adjoint (K x y)‖ * ‖h x‖ :=
                    (ContinuousLinearMap.adjoint (K x y)).le_opNorm (h x)
                _ ≤ B * ‖h x‖ := by
                    rw [LinearIsometryEquiv.norm_map]
                    exact mul_le_mul_of_nonneg_right (hB y hy x hxs) (norm_nonneg _)
            · rw [Set.indicator_of_notMem hxs, hx hxs, map_zero, norm_zero]
        _ ≤ B * ∫ x : E, ‖h x‖ ∂volume := by
            rw [← integral_const_mul]
            exact integral_mono ((hh_int.norm.const_mul B).integrableOn.integrable_indicator
              hs.measurableSet) (hh_int.norm.const_mul B) fun x ↦ by
              by_cases hxs : x ∈ s
              · simp [hxs]
              · simp [hxs, mul_nonneg hB0 (norm_nonneg (h x))]
    have hset_zero : ∀ u : Set E, MeasurableSet u → u ⊆ closedBall y₀ r →
        ∫ y in u, ((ContinuousLinearMap.adjoint T h : E → ℝ) y -
          ∫ x : E, ContinuousLinearMap.adjoint (K x y) (h x) ∂volume) ∂volume = 0 := by
      intro u hu_m hu_sub
      have hu_lt : volume u < ∞ := (measure_mono hu_sub).trans_lt hs'.measure_lt_top
      let f : Lp ℝ 2 (volume : Measure E) := indicatorConstLp 2 hu_m hu_lt.ne (1 : ℝ)
      have hf_ae : (f : E → ℝ) =ᵐ[volume] u.indicator (fun _ ↦ (1 : ℝ)) := indicatorConstLp_coeFn
      have hvan_f : ∀ᵐ y, y ∉ closedBall y₀ r → f y = 0 :=
        hf_ae.mono fun y hy hny ↦ by
          have hyu : y ∉ u := fun hmem ↦ hny (hu_sub hmem)
          simp [hy, hyu]
      have hleft : @inner ℝ _ _ (ContinuousLinearMap.adjoint T h) f =
          ∫ y in u, (ContinuousLinearMap.adjoint T h : E → ℝ) y ∂volume := by
        rw [real_inner_comm, L2.inner_indicatorConstLp_one hu_m hu_lt.ne]
      have hright1 : @inner ℝ _ _ h (T f) =
          ∫ x in s, @inner ℝ _ _ (h x) (∫ y in u, K x y (1 : ℝ) ∂volume) ∂volume := by
        rw [L2.inner_def, ← integral_indicator (μ := (volume : Measure E)) hs.measurableSet]
        refine integral_congr_ae ?_
        filter_upwards [hvan, hrep f (closedBall y₀ r) hs' hvan_f] with x hx_van hx_rep
        by_cases hxs : x ∈ s
        · have hx_n : x ∉ closedBall y₀ r := fun hmem ↦ hd.notMem_of_mem_left hxs hmem
          rw [Set.indicator_of_mem hxs, hx_rep hx_n]
          congr 1; rw [← integral_indicator hu_m]
          refine integral_congr_ae (hf_ae.mono fun y hy ↦ ?_)
          by_cases hyu : y ∈ u <;> simp [hy, hyu]
        · rw [Set.indicator_of_notMem hxs, hx_van hxs, inner_zero_left]
      have hm_prod : Integrable (Function.uncurry fun x y : E ↦
          @inner ℝ _ _ (h x) (K x y (1 : ℝ))) ((volume.restrict s).prod (volume.restrict u)) := by
        rw [Measure.prod_restrict]
        change IntegrableOn (Function.uncurry fun x y : E ↦
          @inner ℝ _ _ (h x) (K x y (1 : ℝ))) (s ×ˢ u) (volume.prod volume)
        rw [← integrable_indicator_iff (hs.measurableSet.prod hu_m)]
        have hmeas : AEStronglyMeasurable
            ((s ×ˢ u).indicator (Function.uncurry fun x y : E ↦
              @inner ℝ _ _ (h x) (K x y (1 : ℝ)))) (volume.prod volume) :=
          (((Lp.stronglyMeasurable h).comp_measurable measurable_fst |>.inner
            (_root_.StronglyMeasurable.apply_continuousLinearMap hK.2.1 (1 : ℝ))).indicator
              (hs.measurableSet.prod hu_m)).aestronglyMeasurable
        have hdom : Integrable (fun p : E × E ↦
            s.indicator (fun x ↦ B * ‖h x‖) p.1 * u.indicator (fun _ ↦ (1 : ℝ)) p.2)
            (volume.prod volume) := by
          have h1 : Integrable (fun x : E ↦ s.indicator (fun x ↦ B * ‖h x‖) x) volume :=
            ((hh_int.norm.const_mul B).integrableOn (s := s)).integrable_indicator
              hs.measurableSet
          have h2 : Integrable (fun y : E ↦ u.indicator (fun _ ↦ (1 : ℝ)) y) volume :=
            (integrable_indicator_iff hu_m).mpr (integrableOn_const hu_lt.ne)
          exact h1.mul_prod h2
        refine hdom.mono' hmeas (.of_forall fun ⟨x, y⟩ ↦ ?_)
        by_cases hxy : x ∈ s ∧ y ∈ u
        · rw [Set.indicator_of_mem hxy, Set.indicator_of_mem hxy.1, Set.indicator_of_mem hxy.2,
            mul_one]
          calc ‖@inner ℝ _ _ (h x) (K x y (1 : ℝ))‖
              ≤ ‖h x‖ * ‖K x y (1 : ℝ)‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖h x‖ * (‖K x y‖ * ‖(1 : ℝ)‖) := by gcongr; exact (K x y).le_opNorm 1
            _ ≤ B * ‖h x‖ := by
                rw [norm_one, mul_one, mul_comm]; exact mul_le_mul_of_nonneg_right
                  (hB y (hu_sub hxy.2) x hxy.1) (norm_nonneg _)
        · rw [Set.indicator_of_notMem hxy, norm_zero]
          by_cases hx : x ∈ s <;> by_cases hy : y ∈ u <;> simp_all
      have hFub : ∫ x in s, @inner ℝ _ _ (h x) (∫ y in u, K x y (1 : ℝ) ∂volume) ∂volume =
          ∫ y in u, ∫ x in s, ContinuousLinearMap.adjoint (K x y) (h x) ∂volume ∂volume := by
        have hint_x (x : E) (hx : x ∈ s) : IntegrableOn (fun y ↦ K x y (1 : ℝ)) u volume := by
          have hmK : AEStronglyMeasurable (fun y ↦ K x y (1 : ℝ)) (volume.restrict u) :=
            (_root_.StronglyMeasurable.apply_continuousLinearMap
              (hK.2.1.comp_measurable (measurable_const.prodMk measurable_id))
              (1 : ℝ)).aestronglyMeasurable.restrict
          refine (integrableOn_const hu_lt.ne (C := B)).mono' hmK ?_
          filter_upwards [ae_restrict_mem hu_m] with y hy
          exact ((K x y).le_opNorm 1).trans (by
            simpa only [norm_one, mul_one] using hB y (hu_sub hy) x hx)
        rw [setIntegral_congr_fun hs.measurableSet (fun x hx ↦
            (integral_inner (hint_x x hx) (h x)).symm),
          MeasureTheory.integral_integral_swap hm_prod]
        refine setIntegral_congr_fun hu_m fun y _ ↦ ?_
        refine setIntegral_congr_fun hs.measurableSet fun x _ ↦ ?_
        rw [← ContinuousLinearMap.adjoint_inner_left (K x y) (1 : ℝ) (h x), real_inner_comm]
        simp
      have h_inner_eq : ∫ y in u, (ContinuousLinearMap.adjoint T h : E → ℝ) y ∂volume =
          ∫ y in u, ∫ x : E, ContinuousLinearMap.adjoint (K x y) (h x) ∂volume ∂volume := by
        rw [← hleft, ContinuousLinearMap.adjoint_inner_left T f h, hright1, hFub]
        refine setIntegral_congr_fun hu_m fun y _ ↦ ?_
        rw [← integral_indicator hs.measurableSet]
        exact integral_congr_ae (hvan.mono fun x hx ↦ by by_cases hxs : x ∈ s <;> simp [hxs, hx])
      rw [integral_sub (integrableOn_Lp_of_measure_ne_top _ (by norm_num) hu_lt.ne)
        (hint_adj.mono_set hu_sub), h_inner_eq, sub_self]
    have hint_diff : IntegrableOn (fun y : E ↦
        (ContinuousLinearMap.adjoint T h : E → ℝ) y -
          ∫ x : E, ContinuousLinearMap.adjoint (K x y) (h x) ∂volume) (closedBall y₀ r) volume :=
      (integrableOn_Lp_of_measure_ne_top _ (by norm_num) hs'.measure_lt_top.ne).sub hint_adj
    have hae0 := (hint_diff.integrable_indicator
        measurableSet_closedBall).ae_eq_zero_of_forall_setIntegral_eq_zero fun t ht _ ↦ by
      rw [setIntegral_indicator measurableSet_closedBall, Set.inter_comm]
      exact hset_zero (closedBall y₀ r ∩ t) (measurableSet_closedBall.inter ht)
        Set.inter_subset_left
    exact (ae_restrict_iff' measurableSet_closedBall).mpr (hae0.mono fun y hy hmem ↦ by
      simp only [Set.indicator_of_mem hmem] at hy
      exact sub_eq_zero.mp hy)
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense E
  let ℬ : Set (Set E) := {B | ∃ c ∈ D, ∃ q : ℚ,
    0 < (q : ℝ) ∧ closedBall c (q : ℝ) ⊆ sᶜ ∧ B = closedBall c (q : ℝ)}
  have hℬ_cnt : ℬ.Countable := ((hDc.prod (Set.countable_univ (α := ℚ))).image
    fun p : E × ℚ ↦ closedBall p.1 (p.2 : ℝ)).mono fun B hB ↦ by
      rcases hB with ⟨c, hc, q, _, _, rfl⟩
      exact ⟨(c, q), ⟨hc, trivial⟩, rfl⟩
  have hcover : sᶜ ⊆ ⋃ B ∈ ℬ, B := fun y hy ↦ by
    obtain ⟨r, _, hr_sub⟩ := Metric.isOpen_iff.mp hs.isClosed.isOpen_compl y hy
    obtain ⟨c, hcD, hcy⟩ := Metric.mem_closure_iff.mp (hDd y) (r / 4) (by positivity)
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (show r / 4 < r / 2 by linarith)
    refine Set.mem_iUnion₂.mpr ⟨closedBall c (q : ℝ), ⟨c, hcD, q, by linarith, fun z hz ↦
      hr_sub (mem_ball.mpr (by
        have htr := dist_triangle z c y; rw [dist_comm c y] at htr
        linarith [mem_closedBall.mp hz])),
      rfl⟩, mem_closedBall.mpr ((dist_comm y c).symm ▸ hcy.le.trans hq_lo.le)⟩
  have hall_null : volume ((⋃ B ∈ ℬ, B) \
      {y : E | (ContinuousLinearMap.adjoint T h : E → ℝ) y =
        ∫ x : E, ContinuousLinearMap.adjoint (K x y) (h x) ∂volume}) = 0 := by
    let Tset : Set E := {y : E | (ContinuousLinearMap.adjoint T h : E → ℝ) y =
      ∫ x : E, ContinuousLinearMap.adjoint (K x y) (h x) ∂volume}
    have hTset_m : MeasurableSet Tset := by
      have hm_rhs : StronglyMeasurable
          (fun y : E ↦ ∫ x : E, ContinuousLinearMap.adjoint (K x y) (h x) ∂volume) :=
        MeasureTheory.StronglyMeasurable.integral_prod_right' <|
          (ContinuousLinearMap.apply ℝ ℝ (E' := G)).continuous₂.comp_stronglyMeasurable
            (((Lp.stronglyMeasurable h).comp_measurable measurable_snd).prodMk
              (ContinuousLinearMap.adjoint.continuous.comp_stronglyMeasurable
                (hK.2.1.comp_measurable measurable_swap)))
      exact measurableSet_eq_fun
        (Lp.stronglyMeasurable (ContinuousLinearMap.adjoint T h)).measurable hm_rhs.measurable
    have hsub_u : (⋃ B ∈ ℬ, B) \ Tset ⊆ ⋃ B ∈ ℬ, (B \ Tset) := fun y ⟨hy1, hy2⟩ ↦ by
      obtain ⟨B, hB, hyB⟩ := Set.mem_iUnion₂.mp hy1
      exact Set.mem_iUnion₂.mpr ⟨B, hB, hyB, hy2⟩
    refine measure_mono_null hsub_u ((measure_biUnion_null_iff hℬ_cnt).mpr ?_)
    rintro B ⟨c, _, q, hq, hsub, hBeq⟩
    subst hBeq
    have hq_ae := hball_eq c (q : ℝ) hq hsub
    rw [ae_iff] at hq_ae
    change (volume.restrict (closedBall c (q : ℝ))) Tsetᶜ = 0 at hq_ae
    rw [Measure.restrict_apply_eq_zero hTset_m.compl.nullMeasurableSet] at hq_ae
    simpa only [Set.inter_comm, Set.sdiff_eq] using hq_ae
  rw [ae_iff]
  exact measure_mono_null (fun y hy ↦ by
    simp only [Set.mem_ofPred_eq, not_imp] at hy
    exact ⟨hcover hy.1, hy.2⟩) hall_null

private lemma hasCZKernelRep_lpSlice {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {T : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp (Lp ℝ 2 μ) 2 volume}
    {K : E → E → ℝ →L[ℝ] Lp ℝ 2 μ} {C₀ C : ℝ≥0} {δ : ℝ}
    (hK : IsStandardCZKernel K C₀ C δ) (k : E → E → α → ℝ)
    (hk_m : Measurable fun p : (E × E) × α ↦ k p.1.1 p.1.2 p.2)
    (hk_K : ∀ {x y : E}, x ≠ y → ∀ r : ℝ, (K x y r : α → ℝ) =ᵐ[μ] fun a ↦ r * k x y a)
    (hT_ae : ∀ f : Lp ℝ 2 (volume : Measure E), Integrable (f : E → ℝ) volume →
      ∀ᵐ x : E, ((T f x : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ] fun a ↦ ∫ y : E, k x y a * f y) :
    HasCZKernelRep T K := by
  intro f s hs hvan
  have hf1 : Integrable (f : E → ℝ) volume := integrable_of_vanish_outside_compact f hs hvan
  filter_upwards [hT_ae f hf1] with x hx_ae hx
  obtain ⟨B, hB0, hB⟩ := norm_kernel_le_on_compact_disjoint hK (isCompact_singleton (x := x)) hs
    (disjoint_singleton_left.mpr hx)
  have hint_Kf : Integrable (fun y : E ↦ K x y (f y)) volume := by
    have hm : AEStronglyMeasurable (fun y : E ↦ K x y (f y)) volume :=
      (ContinuousLinearMap.apply ℝ (Lp ℝ 2 μ)).aestronglyMeasurable_comp₂
        (Lp.aestronglyMeasurable f)
        ((hK.2.1.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    refine (hf1.norm.const_mul B).mono' hm (hvan.mono fun y hy ↦ ?_)
    by_cases hys : y ∈ s
    · exact ((K x y).le_opNorm (f y)).trans
        (mul_le_mul_of_nonneg_right (hB x rfl y hys) (norm_nonneg _))
    · simp [hy hys]
  refine Lp.ext (Lp.ae_eq_of_forall_setIntegral_eq (T f x) (∫ y, K x y (f y) ∂volume)
    two_ne_zero ENNReal.ofNat_ne_top
    (fun A _ hμA ↦ integrableOn_Lp_of_measure_ne_top _ one_le_two hμA.ne)
    (fun A _ hμA ↦ integrableOn_Lp_of_measure_ne_top _ one_le_two hμA.ne) fun A hAm hμA ↦ ?_)
  have hL : ∫ a in A, (T f x : α → ℝ) a ∂μ =
      ∫ a in A, ∫ y in s, k x y a * f y ∂volume ∂μ := by
    rw [setIntegral_congr_ae hAm (hx_ae.mono fun a ha _ ↦ ha)]
    refine setIntegral_congr_fun hAm fun a _ ↦ ?_
    rw [← integral_indicator hs.measurableSet]
    exact integral_congr_ae (hvan.mono fun y hy ↦ by by_cases hys : y ∈ s <;> simp [hys, hy])
  have hR : ∫ a in A, ((∫ y, K x y (f y) ∂volume : Lp ℝ 2 μ) : α → ℝ) a ∂μ =
      ∫ y in s, ∫ a in A, k x y a * f y ∂μ ∂volume := by
    rw [← L2.inner_indicatorConstLp_one hAm hμA.ne, ← integral_inner hint_Kf,
      ← integral_indicator hs.measurableSet]
    refine integral_congr_ae (hvan.mono fun y hy ↦ ?_)
    by_cases hys : y ∈ s
    · rw [Set.indicator_of_mem hys]
      dsimp only
      rw [L2.inner_indicatorConstLp_one hAm hμA.ne]
      exact setIntegral_congr_ae hAm
        ((hk_K (ne_of_mem_of_not_mem hys hx).symm (f y)).mono fun a ha _ ↦
          ha.trans (mul_comm _ _))
    · rw [Set.indicator_of_notMem hys]
      dsimp only
      rw [hy hys, map_zero, inner_zero_right]
  have hm_prod : Integrable (Function.uncurry fun a y ↦ k x y a * f y)
      ((μ.restrict A).prod (volume.restrict s)) := by
    have hm_j : StronglyMeasurable (Function.uncurry fun a y ↦ k x y a * f y) :=
      ((hk_m.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)).mul
        ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)).stronglyMeasurable
    rw [integrable_prod_iff' hm_j.aestronglyMeasurable]
    refine ⟨ae_restrict_of_forall_mem hs.measurableSet fun y hys ↦ ?_, ?_⟩
    · exact (integrableOn_Lp_of_measure_ne_top (K x y (f y)) one_le_two hμA.ne).congr
        (ae_restrict_of_ae ((hk_K (ne_of_mem_of_not_mem hys hx).symm (f y)).mono
          fun a ha ↦ ha.trans (mul_comm _ _)))
    · have hm_int : AEStronglyMeasurable
          (fun y ↦ ∫ a in A, ‖k x y a * f y‖ ∂μ) (volume.restrict s) :=
        hm_j.norm.integral_prod_left.aestronglyMeasurable
      refine ((hf1.norm.const_mul (B * (μ A).toReal ^ (1 / 2 : ℝ))).integrableOn
        (s := s)).mono' hm_int ?_
      filter_upwards [ae_restrict_mem hs.measurableSet] with y hys
      rw [Real.norm_of_nonneg (setIntegral_nonneg hAm fun _ _ ↦ norm_nonneg _)]
      have hm_slice : AEStronglyMeasurable (fun a ↦ ‖k x y a * f y‖) (μ.restrict A) :=
        (hm_j.norm.measurable.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      change ∫ a in A, ‖k x y a * f y‖ ∂μ ≤ _
      have hint_eq : ∫ a in A, ‖k x y a * f y‖ ∂μ =
          (∫⁻ a in A, ‖k x y a * f y‖ₑ ∂μ).toReal :=
        (integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ norm_nonneg _) hm_slice).trans <|
          congrArg ENNReal.toReal (lintegral_congr fun a ↦ by simp only [Real.eNorm_eq_ofReal_abs,
            Real.norm_eq_abs])
      rw [hint_eq]
      have h_le : ∫⁻ a in A, ‖k x y a * f y‖ₑ ∂μ ≤
          ENNReal.ofReal (B * ‖f y‖) * (μ A) ^ (1 / 2 : ℝ) := by
        calc ∫⁻ a in A, ‖k x y a * f y‖ₑ ∂μ
            = ∫⁻ a in A, ‖(K x y (f y) : α → ℝ) a‖ₑ ∂μ := lintegral_congr_ae
                (ae_restrict_of_ae ((hk_K (ne_of_mem_of_not_mem hys hx).symm (f y)).mono
                  fun a ha ↦ by dsimp only; rw [ha, mul_comm]))
          _ = eLpNorm (K x y (f y) : α → ℝ) 1 (μ.restrict A) :=
              (eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _).restrict).symm
          _ ≤ eLpNorm (K x y (f y) : α → ℝ) 2 (μ.restrict A) *
                (μ.restrict A univ) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) :=
              eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two
                (Lp.aestronglyMeasurable _).restrict
          _ ≤ ‖K x y (f y)‖ₑ * (μ A) ^ (1 / 2 : ℝ) := by
              rw [Measure.restrict_apply_univ, ENNReal.toReal_one, ENNReal.toReal_ofNat,
                show (1 : ℝ) / 1 - 1 / 2 = 1 / 2 by norm_num, Lp.eNorm_def]
              exact mul_le_mul_of_nonneg_right
                (eLpNorm_restrict_le (K x y (f y) : α → ℝ) 2 μ A) zero_le
          _ ≤ ENNReal.ofReal (B * ‖f y‖) * (μ A) ^ (1 / 2 : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ zero_le
              rw [← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal (((K x y).le_opNorm (f y)).trans
                (mul_le_mul_of_nonneg_right (hB x rfl y hys) (norm_nonneg _)))
      refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) hμA.ne)) h_le).trans_eq ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_rpow]; ring
  rw [hL, hR, MeasureTheory.integral_integral_swap hm_prod]

/-- `IsLittlewoodPaleyKernel.lpGOperator` is a Calderón–Zygmund operator with kernel
`lpGKernel ψ`. -/
theorem IsLittlewoodPaleyKernel.isCalderonZygmundOperator_lpGOperator {ψ : E → ℝ} {δ γ : ℝ}
    (hψ : IsLittlewoodPaleyKernel ψ δ γ) :
    IsCalderonZygmundOperator hψ.lpGOperator (lpGKernel ψ) := by
  obtain ⟨C₀, C, hK⟩ := hψ.isStandardCZKernel_lpGKernel
  have hk_m : Measurable fun p : (E × E) × ℝ ↦ lpDilate ψ p.2 (p.1.1 - p.1.2) := by
    simp_rw [lpDilate_def]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      ((measurable_snd.pow_const _).mul (hψ.measurable.comp
        ((measurable_snd.inv).smul ((measurable_fst.comp measurable_fst).sub
          (measurable_snd.comp measurable_fst))))) measurable_const
  have hrep := hasCZKernelRep_lpSlice hK (fun x y t ↦ lpDilate ψ t (x - y)) hk_m
    (fun hxy r ↦ lpGKernel_ae_apply hψ hxy r) (fun f hf1 ↦ by
      filter_upwards [hψ.lpGOperator_ae_toLp hf1] with x hx
      simpa only [lpConv_def] using hx)
  exact ⟨⟨C₀, C, γ, hK⟩, hrep, hasCZKernelRep_adjoint_of_rep hK hrep⟩

/-- `IsLittlewoodPaleyKernel.lpSOperator` is a Calderón–Zygmund operator with kernel
`lpSKernel ψ`. -/
theorem IsLittlewoodPaleyKernel.isCalderonZygmundOperator_lpSOperator {ψ : E → ℝ} {δ γ : ℝ}
    (hψ : IsLittlewoodPaleyKernel ψ δ γ) :
    IsCalderonZygmundOperator hψ.lpSOperator (lpSKernel ψ) := by
  obtain ⟨C₀, C, hK⟩ := hψ.isStandardCZKernel_lpSKernel
  have hk_m : Measurable fun p : (E × E) × (E × ℝ) ↦ lpDilate ψ p.2.2 (p.1.1 + p.2.1 - p.1.2) := by
    simp_rw [lpDilate_def]
    exact Measurable.ite (measurableSet_lt measurable_const (measurable_snd.comp measurable_snd))
      (((measurable_snd.comp measurable_snd).pow_const _).mul (hψ.measurable.comp
        (((measurable_snd.comp measurable_snd).inv).smul
          (((measurable_fst.comp measurable_fst).add (measurable_fst.comp measurable_snd)).sub
            (measurable_snd.comp measurable_fst))))) measurable_const
  have hrep := hasCZKernelRep_lpSlice hK (fun x y p ↦ lpDilate ψ p.2 (x + p.1 - y)) hk_m
    (fun hxy r ↦ lpSKernel_ae_apply hψ hxy r) (fun f hf1 ↦ by
      filter_upwards [hψ.lpSOperator_ae_toLp hf1] with x hx
      simpa only [lpConv_def] using hx)
  exact ⟨⟨C₀, C, min γ (1 / 2), hK⟩, hrep, hasCZKernelRep_adjoint_of_rep hK hrep⟩

end L2OperatorsAndCZ

end MeasureTheory

end
