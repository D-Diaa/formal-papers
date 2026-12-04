module

public import PaperLib.Analysis.FractionalKineticKernel.FractionalDriftHolder
public import PaperLib.Analysis.FractionalKineticKernel.KernelEstimates

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Fractional Drift Derivative Commutation and Sharpness Witnesses

Building on `PaperLib.Analysis.FractionalKineticKernel.FractionalDriftHolder` and
`PaperLib.Analysis.FractionalKineticKernel.KernelEstimates`, this module develops first-order
and higher-order $C^{k, \mu}$ ($1 - \beta < \mu$) derivative commutation for the singular-integral
fractional drift operators `singularFracDrift` and `singularFracDriftSnd`, mixed-partial lifting
lemmas on product spaces $E \times E$, and concrete non-vanishing and endpoint sharpness witnesses
under standard Lean axioms:

1. **First-order Fréchet commutation**:
   `hasFDerivAt_singularFracDrift`, `fderiv_singularFracDrift_apply`, and
   `hasFDerivAt_singularFracDriftSnd_fst`.
2. **Higher-order $C^{k,\mu}$ ($1 - \beta < \mu$) derivative commutation**:
   `iteratedFDeriv_singularFracDrift_of_holder`, `iteratedFDeriv_singularFracDrift_apply`,
   `iteratedFDeriv_singularFracDriftSnd_of_holder`,
   `iteratedPartialFDeriv_singularFracDriftSnd_of_holder`, and
   `mixedIteratedFDeriv_singularFracDriftSnd_of_holder`.
3. **Mixed-partial lifting on $E \times E$**:
   `mixedIteratedFDeriv_eq_iteratedPartialFDeriv`,
   `eSupNorm_iteratedFDeriv_lt_top_of_mixed`,
   `eHomHolderSnd_iteratedFDeriv_lt_top_of_mixed`,
   `eSupNorm_iteratedFDeriv_lt_top_of_iteratedPartialFDeriv`, and
   `eHomHolderSnd_iteratedFDeriv_lt_top_of_iteratedPartialFDeriv`.
4. **Concrete benchmark and endpoint sharpness witnesses**:
   `singularFracDrift_gaussian_ne_zero` and `not_integrable_fracDriftIntegrand_of_one_le`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

namespace FractionalKineticKernel

section ParamHelpers
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem norm_diff_le_of_fderiv_le {Z E : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Z → E} (hu : Differentiable ℝ u) {L : ℝ}
    (hL : ∀ z : Z, ‖fderiv ℝ u z‖ ≤ L) (w a : Z) : ‖u w - u (w - a)‖ ≤ L * ‖a‖ := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ ↦ u (w - t • a)) (f' := fun t : ℝ ↦ fderiv ℝ u (w - t • a) (-a))
    (fun t _ ↦ by
      have hline : HasDerivAt (fun s : ℝ ↦ w - s • a) (-a) t :=
        ((hasDerivAt_const t w).sub ((hasDerivAt_id t).smul_const a)).congr_deriv (by simp)
      exact ((hu (w - t • a)).hasFDerivAt.comp_hasDerivAt t hline).hasDerivWithinAt)
    (fun t _ ↦ ((fderiv ℝ u (w - t • a)).le_opNorm (-a)).trans (by
      rw [norm_neg]; exact mul_le_mul_of_nonneg_right (hL _) (norm_nonneg a)))
    convex_univ (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
  simpa [norm_sub_rev] using hmvt

omit [FiniteDimensional ℝ V] in
private theorem fracDrift_param_dom_pt {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {β η : ℝ} {ψ : V → G} {A B : ℝ}
    (hA : ∀ a, ‖ψ a‖ ≤ A * ‖a‖ ^ (1 + η)) (hB : ∀ a, ‖ψ a‖ ≤ B * ‖a‖)
    {a : V} (ha : a ≠ 0) :
    ‖(‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β))⁻¹ • ψ a‖ ≤
      (ball (0 : V) 1).indicator (fun z ↦ A * ‖z‖ ^ (η + β - 1 - (finrank ℝ V : ℝ))) a +
        ((ball (0 : V) 1)ᶜ).indicator (fun z ↦ B * ‖z‖ ^ (β - 1 - (finrank ℝ V : ℝ))) a := by
  set d : ℝ := (finrank ℝ V : ℝ); set p : ℝ := d + 2 - β
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (Real.rpow_pos_of_pos ha_pos p),
    ← Real.rpow_neg ha_pos.le]
  by_cases hmem : a ∈ ball (0 : V) 1
  · simp only [indicator_of_mem hmem,
      indicator_of_notMem (show a ∉ (ball (0 : V) 1)ᶜ from fun h ↦ h hmem), add_zero]
    refine (mul_le_mul_of_nonneg_left (hA a) (by positivity)).trans_eq ?_
    calc ‖a‖ ^ (-p) * (A * ‖a‖ ^ (1 + η))
        = A * (‖a‖ ^ (-p) * ‖a‖ ^ (1 + η)) := by ring
      _ = A * ‖a‖ ^ (η + β - 1 - d) := by rw [← Real.rpow_add ha_pos]; congr 2; dsimp [p]; ring
  · simp only [indicator_of_notMem hmem,
      indicator_of_mem (show a ∈ (ball (0 : V) 1)ᶜ from hmem), zero_add]
    refine (mul_le_mul_of_nonneg_left (hB a) (by positivity)).trans_eq ?_
    calc ‖a‖ ^ (-p) * (B * ‖a‖) = B * (‖a‖ ^ (-p) * ‖a‖ ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = B * ‖a‖ ^ (β - 1 - d) := by rw [← Real.rpow_add ha_pos]; congr 2; dsimp [p]; ring

section MeasureParamHelpers
variable [MeasurableSpace V] [BorelSpace V]

private theorem fracDrift_param_dom_int [Nontrivial V] {β η : ℝ} (hβ₁ : β < 1)
    (hη : 1 - β < η) (A B : ℝ) :
    Integrable (fun a : V ↦ (ball (0 : V) 1).indicator
        (fun z ↦ A * ‖z‖ ^ (η + β - 1 - (finrank ℝ V : ℝ))) a +
      ((ball (0 : V) 1)ᶜ).indicator (fun z ↦ B * ‖z‖ ^ (β - 1 - (finrank ℝ V : ℝ))) a) volume :=
  IntegrableOn.integrable_indicator
    ((TauCeti.integrableOn_norm_rpow_ball (E := V) (mu := volume) (R := 1)
      (by linarith)).const_mul A) measurableSet_ball |>.add
    (IntegrableOn.integrable_indicator
      ((integrableOn_norm_rpow_compl_ball one_pos (by linarith)).const_mul B)
      measurableSet_ball.compl)

private theorem fracDrift_param_integrable [Nontrivial V]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {β η : ℝ}
    (hβ₁ : β < 1) (hη : 1 - β < η) {ψ : V → F} {A B : ℝ} (hψ : Continuous ψ)
    (hA : ∀ a, ‖ψ a‖ ≤ A * ‖a‖ ^ (1 + η)) (hB : ∀ a, ‖ψ a‖ ≤ B * ‖a‖) :
    Integrable (fun a : V ↦ (‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β))⁻¹ • ψ a) volume := by
  refine (fracDrift_param_dom_int hβ₁ hη A B).mono'
    (((continuous_norm.measurable.pow_const _).inv).aestronglyMeasurable.smul
      hψ.aestronglyMeasurable) ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : V))] with a ha
  exact fracDrift_param_dom_pt hA hB ha

private theorem continuous_fracDrift_param [Nontrivial V]
    {Y F : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {β η : ℝ} (hβ₁ : β < 1) (hη : 1 - β < η) {Φ : Y → V → F} {A B : ℝ}
    (hcont_a : ∀ y : Y, Continuous (Φ y))
    (hcont_y : ∀ a : V, Continuous (fun y ↦ Φ y a))
    (hin : ∀ y a, ‖Φ y a‖ ≤ A * ‖a‖ ^ (1 + η)) (hout : ∀ y a, ‖Φ y a‖ ≤ B * ‖a‖) :
    (∀ y : Y, Integrable (fun a : V ↦ (‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β))⁻¹ • Φ y a) volume) ∧
      Continuous (fun y : Y ↦ fracDriftConst (finrank ℝ V) β •
        ∫ a : V, (‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β))⁻¹ • Φ y a) := by
  set p : ℝ := (finrank ℝ V : ℝ) + 2 - β
  have hint : ∀ y : Y, Integrable (fun a : V ↦ (‖a‖ ^ p)⁻¹ • Φ y a) volume := fun y ↦
    fracDrift_param_integrable hβ₁ hη (hcont_a y) (hin y) (hout y)
  have hcont_int : Continuous (fun y : Y ↦ ∫ a : V, (‖a‖ ^ p)⁻¹ • Φ y a) := by
    refine continuous_of_dominated (fun y ↦ (hint y).aestronglyMeasurable) (fun y ↦ ?_)
      (fracDrift_param_dom_int hβ₁ hη A B) ?_
    · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : V))] with a ha
      exact fracDrift_param_dom_pt (hin y) (hout y) ha
    · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : V))] with a _
      exact continuous_const.smul (hcont_y a)
  exact ⟨hint, Continuous.smul continuous_const hcont_int⟩

private theorem hasFDerivAt_fracDrift_param [Nontrivial V]
    {Y F : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {β η₁ η₂ : ℝ} (hβ₁ : β < 1) (hη₁ : 1 - β < η₁) (hη₂ : 1 - β < η₂)
    {Φ : Y → V → F} {Φ' : Y → V → Y →L[ℝ] F}
    {M₁ M₂ L₁ L₂ : ℝ} (hcont : ∀ y : Y, Continuous (Φ y))
    (hdiff_y : ∀ a : V, ∀ y : Y, HasFDerivAt (fun z ↦ Φ z a) (Φ' y a) y)
    (hcont_a : ∀ y : Y, Continuous (Φ' y))
    (hin : ∀ y a, ‖Φ y a‖ ≤ L₁ * ‖a‖ ^ (1 + η₁)) (hout : ∀ y a, ‖Φ y a‖ ≤ M₁ * ‖a‖)
    (hin' : ∀ y a, ‖Φ' y a‖ ≤ L₂ * ‖a‖ ^ (1 + η₂)) (hout' : ∀ y a, ‖Φ' y a‖ ≤ M₂ * ‖a‖)
    (y₀ : Y) :
    Integrable (fun a : V ↦ (‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β))⁻¹ • Φ' y₀ a) volume ∧
      HasFDerivAt (fun y : Y ↦ fracDriftConst (finrank ℝ V) β •
          ∫ a : V, (‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β))⁻¹ • Φ y a)
        (fracDriftConst (finrank ℝ V) β •
          ∫ a : V, (‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β))⁻¹ • Φ' y₀ a) y₀ := by
  set p : ℝ := (finrank ℝ V : ℝ) + 2 - β
  have hΦ_int : Integrable (fun a : V ↦ (‖a‖ ^ p)⁻¹ • Φ y₀ a) volume :=
    fracDrift_param_integrable hβ₁ hη₁ (hcont y₀) (hin y₀) (hout y₀)
  have hΦ'_int : Integrable (fun a : V ↦ (‖a‖ ^ p)⁻¹ • Φ' y₀ a) volume :=
    fracDrift_param_integrable hβ₁ hη₂ (hcont_a y₀) (hin' y₀) (hout' y₀)
  have hfderiv_int : HasFDerivAt (fun y : Y ↦ ∫ a : V, (‖a‖ ^ p)⁻¹ • Φ y a)
      (∫ a : V, (‖a‖ ^ p)⁻¹ • Φ' y₀ a) y₀ := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun y a ↦ (‖a‖ ^ p)⁻¹ • Φ' y a)
      univ_mem (Eventually.of_forall fun y ↦
        (((continuous_norm.measurable.pow_const p).inv).aestronglyMeasurable.smul
          (hcont y).aestronglyMeasurable))
      hΦ_int hΦ'_int.aestronglyMeasurable ?_ (fracDrift_param_dom_int hβ₁ hη₂ L₂ M₂)
      (Filter.Eventually.of_forall fun a y _ ↦ (hdiff_y a y).const_smul _)
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : V))] with a ha y _
    exact fracDrift_param_dom_pt (hin' y) (hout' y) ha
  exact ⟨hΦ'_int, hfderiv_int.const_smul (fracDriftConst (finrank ℝ V) β)⟩

end MeasureParamHelpers
end ParamHelpers

/-! ### 1. First-Order Fréchet Differentiability and Commutation -/

section FirstOrderCommutation
variable {X V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

private theorem hasFDerivAt_singularFracDrift_aux [Nontrivial V] {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) {u : V → ℝ} (hu : ContDiff ℝ 2 u) {M₀ M₁ M₂ : ℝ}
    (h0 : ∀ y : V, ‖u y‖ ≤ M₀) (h1 : ∀ y : V, ‖fderiv ℝ u y‖ ≤ M₁)
    (h2 : ∀ y : V, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M₂) (v : V) :
    Integrable (fun a : V ↦ (‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β))⁻¹ •
        (fderiv ℝ u v - fderiv ℝ u (v - a)).smulRight a) volume ∧
      HasFDerivAt (singularFracDrift β u)
        (fracDriftConst (finrank ℝ V) β •
          ∫ a : V, (‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β))⁻¹ •
            (fderiv ℝ u v - fderiv ℝ u (v - a)).smulRight a) v := by
  have hu_diff : Differentiable ℝ u := hu.differentiable (by decide)
  have hdu_c1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right le_rfl
  have hdu_diff : Differentiable ℝ (fderiv ℝ u) := hdu_c1.differentiable one_ne_zero
  set Φ : V → V → V := fun w a ↦ (u w - u (w - a)) • a
  set Φ' : V → V → V →L[ℝ] V := fun w a ↦ (fderiv ℝ u w - fderiv ℝ u (w - a)).smulRight a
  have h2exp : (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) := by norm_num
  obtain ⟨hint, hfd⟩ := hasFDerivAt_fracDrift_param (η₁ := 1) (η₂ := 1) hβ₁
    (by linarith) (by linarith) (Φ := Φ) (Φ' := Φ')
    (M₁ := 2 * M₀) (M₂ := 2 * M₁) (L₁ := M₁) (L₂ := M₂)
    (fun w ↦ (continuous_const.sub (hu.continuous.comp (continuous_const.sub continuous_id))).smul
      continuous_id)
    (fun a w ↦ (((hu_diff w).hasFDerivAt.sub
      (((hu_diff (w - a)).hasFDerivAt.comp w (hasFDerivAt_sub_const a)).congr_fderiv
        (ContinuousLinearMap.comp_id _))).smul_const a))
    (fun w ↦ (ContinuousLinearMap.smulRightL ℝ V V).continuous₂.comp
      ((continuous_const.sub (hdu_c1.continuous.comp (continuous_const.sub continuous_id))).prodMk
        continuous_id))
    (fun w a ↦ by
      rw [norm_smul, Real.norm_eq_abs, h2exp, Real.rpow_natCast]
      exact (mul_le_mul_of_nonneg_right
        (by simpa [Real.norm_eq_abs] using norm_diff_le_of_fderiv_le hu_diff h1 w a)
        (norm_nonneg a)).trans_eq (by ring))
    (fun w a ↦ by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (by linarith [h0 w, h0 (w - a)]))
        (norm_nonneg a))
    (fun w a ↦ by
      rw [ContinuousLinearMap.norm_smulRight_apply, h2exp, Real.rpow_natCast]
      exact (mul_le_mul_of_nonneg_right (norm_diff_le_of_fderiv_le hdu_diff h2 w a)
        (norm_nonneg a)).trans_eq (by ring))
    (fun w a ↦ by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (by linarith [h1 w, h1 (w - a)]))
        (norm_nonneg a))
    v
  refine ⟨hint, hfd.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)⟩
  simp only [singularFracDrift_apply, Φ, div_eq_mul_inv, mul_comm _ (_⁻¹), smul_smul]

/-- **Fréchet differentiability of `singularFracDrift` and directional commutation.** -/
theorem hasFDerivAt_singularFracDrift [Nontrivial V] {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {u : V → ℝ} (hu : ContDiff ℝ 2 u) {M₀ M₁ M₂ : ℝ}
    (h0 : ∀ y : V, ‖u y‖ ≤ M₀) (h1 : ∀ y : V, ‖fderiv ℝ u y‖ ≤ M₁)
    (h2 : ∀ y : V, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M₂) (v : V) :
    HasFDerivAt (singularFracDrift β u)
      (fracDriftConst (finrank ℝ V) β •
        ∫ a : V, (‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β))⁻¹ •
          (fderiv ℝ u v - fderiv ℝ u (v - a)).smulRight a) v :=
  (hasFDerivAt_singularFracDrift_aux hβ₀ hβ₁ hu h0 h1 h2 v).2

/-- Directional derivative commutation: $D(\nabla \Lambda^{-\beta} u)(v)(h) =
\nabla \Lambda^{-\beta} (\partial_h u)(v)$. -/
theorem fderiv_singularFracDrift_apply [Nontrivial V] {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {u : V → ℝ} (hu : ContDiff ℝ 2 u) {M₀ M₁ M₂ : ℝ}
    (h0 : ∀ y : V, ‖u y‖ ≤ M₀) (h1 : ∀ y : V, ‖fderiv ℝ u y‖ ≤ M₁)
    (h2 : ∀ y : V, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M₂) (v h : V) :
    fderiv ℝ (singularFracDrift β u) v h =
      singularFracDrift β (fun w ↦ fderiv ℝ u w h) v := by
  obtain ⟨hint, hfd⟩ := hasFDerivAt_singularFracDrift_aux hβ₀ hβ₁ hu h0 h1 h2 v
  rw [hfd.fderiv, smul_apply, ContinuousLinearMap.integral_apply hint h, singularFracDrift_apply]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
  simp [div_eq_mul_inv, mul_comm _ (_⁻¹), smul_smul]

/-- **Spatial Fréchet differentiability and commutation of `singularFracDriftSnd` on
$X \times V$.** -/
theorem hasFDerivAt_singularFracDriftSnd_fst [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Nontrivial V] {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) {f : X × V → ℝ}
    (hf_v : ∀ x : X, Differentiable ℝ (fun w ↦ f (x, w)))
    (hf_x : ∀ w : V, Differentiable ℝ (fun x ↦ f (x, w)))
    (hf_xv_cont : ∀ x : X, Continuous (fun w ↦ fderiv ℝ (fun y ↦ f (y, w)) x))
    (hf_xv_diff : ∀ x : X, Differentiable ℝ (fun w ↦ fderiv ℝ (fun y ↦ f (y, w)) x))
    {M₀ M₁ L₀ L₁ : ℝ}
    (h0 : ∀ p : X × V, ‖f p‖ ≤ M₀)
    (h1_v : ∀ p : X × V, ‖fderiv ℝ (fun w ↦ f (p.1, w)) p.2‖ ≤ L₀)
    (h1_x : ∀ p : X × V, ‖fderiv ℝ (fun y ↦ f (y, p.2)) p.1‖ ≤ M₁)
    (h2_xv : ∀ p : X × V, ‖fderiv ℝ (fun w ↦ fderiv ℝ (fun y ↦ f (y, w)) p.1) p.2‖ ≤ L₁)
    (p : X × V) :
    HasFDerivAt (fun x ↦ singularFracDriftSnd β f (x, p.2))
      (fracDriftConst (finrank ℝ V) β •
        ∫ a : V, (‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β))⁻¹ •
          (fderiv ℝ (fun y ↦ f (y, p.2)) p.1 -
            fderiv ℝ (fun y ↦ f (y, p.2 - a)) p.1).smulRight a) p.1 := by
  set Φ : X → V → V := fun x a ↦ (f (x, p.2) - f (x, p.2 - a)) • a
  set Φ' : X → V → X →L[ℝ] V := fun x a ↦
    (fderiv ℝ (fun y ↦ f (y, p.2)) x - fderiv ℝ (fun y ↦ f (y, p.2 - a)) x).smulRight a
  have h2exp : (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) := by norm_num
  obtain ⟨_, hfd⟩ := hasFDerivAt_fracDrift_param (η₁ := 1) (η₂ := 1) hβ₁
    (by linarith) (by linarith) (Φ := Φ) (Φ' := Φ')
    (M₁ := 2 * M₀) (M₂ := 2 * M₁) (L₁ := L₀) (L₂ := L₁)
    (fun x ↦ (continuous_const.sub
      ((hf_v x).continuous.comp (continuous_const.sub continuous_id))).smul continuous_id)
    (fun a x ↦ (((hf_x p.2 x).hasFDerivAt.sub (hf_x (p.2 - a) x).hasFDerivAt).smul_const a))
    (fun x ↦ (ContinuousLinearMap.smulRightL ℝ X V).continuous₂.comp
      ((continuous_const.sub ((hf_xv_cont x).comp (continuous_const.sub continuous_id))).prodMk
        continuous_id))
    (fun x a ↦ by
      rw [norm_smul, Real.norm_eq_abs, h2exp, Real.rpow_natCast]
      exact (mul_le_mul_of_nonneg_right
        (by simpa [Real.norm_eq_abs] using
          norm_diff_le_of_fderiv_le (hf_v x) (fun w ↦ h1_v (x, w)) p.2 a)
        (norm_nonneg a)).trans_eq (by ring))
    (fun x a ↦ by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right
        ((norm_sub_le _ _).trans (by linarith [h0 (x, p.2), h0 (x, p.2 - a)])) (norm_nonneg a))
    (fun x a ↦ by
      rw [ContinuousLinearMap.norm_smulRight_apply, h2exp, Real.rpow_natCast]
      exact (mul_le_mul_of_nonneg_right
        (norm_diff_le_of_fderiv_le (hf_xv_diff x) (fun w ↦ h2_xv (x, w)) p.2 a)
        (norm_nonneg a)).trans_eq (by ring))
    (fun x a ↦ by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
        (by linarith [h1_x (x, p.2), h1_x (x, p.2 - a)])) (norm_nonneg a))
    p.1
  refine hfd.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
  simp only [singularFracDriftSnd_apply, singularFracDrift_apply, Φ, div_eq_mul_inv,
    mul_comm _ (_⁻¹), smul_smul]

end FirstOrderCommutation

/-! ### 2. Higher-Order $C^{k,\mu}$ ($1 - \beta < \mu$) Derivative Commutation -/

section HigherOrderCommutation
variable {X V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem holder_bound_at_order {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {ι : V → Z} (hι_norm : ∀ a : V, ‖ι a‖ = ‖a‖)
    {β μ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hμ : 1 - β < μ)
    {k i : ℕ} (hik : i ≤ k) {u : Z → ℝ} (hu : ContDiff ℝ k u)
    (hsup : ∀ j : ℕ, j ≤ k → eSupNorm (iteratedFDeriv ℝ j u) < ⊤)
    (hhold : ∃ H : ℝ, 0 ≤ H ∧ ∀ (z : Z) (a : V), a ≠ 0 →
      ‖iteratedFDeriv ℝ k u z - iteratedFDeriv ℝ k u (z - ι a)‖ ≤ H * ‖a‖ ^ μ) :
    ∃ η L M : ℝ, 1 - β < η ∧ 0 ≤ L ∧ 0 ≤ M ∧
      (∀ z : Z, ‖iteratedFDeriv ℝ i u z‖ ≤ M) ∧
      (∀ (z : Z) (a : V), ‖iteratedFDeriv ℝ i u z - iteratedFDeriv ℝ i u (z - ι a)‖ ≤
        L * ‖a‖ ^ η) := by
  set M := supNorm (iteratedFDeriv ℝ i u)
  have hM0 : 0 ≤ M := supNorm_nonneg _
  have hM : ∀ z : Z, ‖iteratedFDeriv ℝ i u z‖ ≤ M := fun z ↦ norm_le_supNorm (hsup i hik) z
  rcases Nat.lt_or_eq_of_le hik with hi_lt | rfl
  · set L := supNorm (iteratedFDeriv ℝ (i + 1) u)
    have hL0 : 0 ≤ L := supNorm_nonneg _
    have hdiff : Differentiable ℝ (iteratedFDeriv ℝ i u) :=
      hu.differentiable_iteratedFDeriv (by exact_mod_cast hi_lt)
    have hL1 : ∀ z : Z, ‖fderiv ℝ (iteratedFDeriv ℝ i u) z‖ ≤ L := fun z ↦ by
      have h1 := norm_le_supNorm (hsup (i + 1) hi_lt) z
      rwa [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
        LinearIsometryEquiv.norm_map] at h1
    refine ⟨1, L, M, by linarith, hL0, hM0, hM, fun z a ↦ ?_⟩
    rw [Real.rpow_one, ← hι_norm a]
    exact norm_diff_le_of_fderiv_le hdiff hL1 z (ι a)
  · obtain ⟨H, hH0, hH⟩ := hhold
    have hμ_pos : 0 < μ := by linarith
    refine ⟨μ, H, M, hμ, hH0, hM0, hM, fun z a ↦ ?_⟩
    by_cases ha : a = 0
    · subst ha
      have hι0 : ι 0 = 0 := norm_eq_zero.mp (by rw [hι_norm, norm_zero])
      simp [hι0, Real.zero_rpow hμ_pos.ne']
    · exact hH z a ha

private theorem iteratedFDeriv_singularFracDrift_of_holder_step [Nontrivial V]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {ι : V → Z} (hι_cont : Continuous ι) (hι_norm : ∀ a : V, ‖ι a‖ = ‖a‖)
    {β μ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hμ : 1 - β < μ)
    {k j : ℕ} (hjk : j < k) {u : Z → ℝ} (hu : ContDiff ℝ k u)
    (hsup : ∀ i : ℕ, i ≤ k → eSupNorm (iteratedFDeriv ℝ i u) < ⊤)
    (hhold : ∃ H : ℝ, 0 ≤ H ∧ ∀ (z : Z) (a : V), a ≠ 0 →
      ‖iteratedFDeriv ℝ k u z - iteratedFDeriv ℝ k u (z - ι a)‖ ≤ H * ‖a‖ ^ μ)
    {S : Z → V}
    (hrep_j : ∀ z : Z, iteratedFDeriv ℝ j S z =
      fracDriftConst (finrank ℝ V) β •
        ∫ a : V, (‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β))⁻¹ •
          (iteratedFDeriv ℝ j u z - iteratedFDeriv ℝ j u (z - ι a)).smulRight a) :
    (∀ z : Z, iteratedFDeriv ℝ (j + 1) S z =
      fracDriftConst (finrank ℝ V) β •
        ∫ a : V, (‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β))⁻¹ •
          (iteratedFDeriv ℝ (j + 1) u z - iteratedFDeriv ℝ (j + 1) u (z - ι a)).smulRight a) ∧
    (∀ z : Z, Integrable (fun a : V ↦ (‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β))⁻¹ •
      (iteratedFDeriv ℝ (j + 1) u z - iteratedFDeriv ℝ (j + 1) u (z - ι a)).smulRight a) volume) ∧
    Differentiable ℝ (iteratedFDeriv ℝ j S) ∧
    Continuous (iteratedFDeriv ℝ (j + 1) S) := by
  obtain ⟨η₁, L₁, B₀, hη₁, _, _, hB₀, hL₁⟩ :=
    holder_bound_at_order hι_norm hβ₀ hβ₁ hμ hjk.le hu hsup hhold
  obtain ⟨η₂, L₂, B₁, hη₂, _, _, hB₁, hL₂⟩ :=
    holder_bound_at_order hι_norm hβ₀ hβ₁ hμ hjk hu hsup hhold
  set iso := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ Z) ℝ
  have hDj_cont : Continuous (iteratedFDeriv ℝ j u) :=
    hu.continuous_iteratedFDeriv (by exact_mod_cast hjk.le)
  have hDj_diff : Differentiable ℝ (iteratedFDeriv ℝ j u) :=
    hu.differentiable_iteratedFDeriv (by exact_mod_cast hjk)
  have hDj1_cont : Continuous (fderiv ℝ (iteratedFDeriv ℝ j u)) := by
    have h2 := hu.continuous_iteratedFDeriv (m := j + 1) (by exact_mod_cast hjk)
    rw [iteratedFDeriv_succ_eq_comp_left] at h2
    exact (iso.symm.toContinuousLinearEquiv.comp_continuous_iff).mp h2
  have hD1_cont : Continuous (iteratedFDeriv ℝ (j + 1) u) :=
    hu.continuous_iteratedFDeriv (m := j + 1) (by exact_mod_cast hjk)
  have hB₁' : ∀ y : Z, ‖fderiv ℝ (iteratedFDeriv ℝ j u) y‖ ≤ B₁ := fun y ↦ by
    have h2 := hB₁ y
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, LinearIsometryEquiv.norm_map] at h2
    exact h2
  have hL₂' : ∀ (w : Z) (a : V),
      ‖fderiv ℝ (iteratedFDeriv ℝ j u) w - fderiv ℝ (iteratedFDeriv ℝ j u) (w - ι a)‖ ≤
        L₂ * ‖a‖ ^ η₂ := fun w a ↦ by
    have h2 := hL₂ w a
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, Function.comp_apply,
      ← map_sub, LinearIsometryEquiv.norm_map] at h2
    exact h2
  set SL : V →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ Z) ℝ →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ Z) V :=
    (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin j ↦ Z) V).flip
  set Φ : Z → V → ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ Z) V :=
    fun w a ↦ (iteratedFDeriv ℝ j u w - iteratedFDeriv ℝ j u (w - ι a)).smulRight a
  set Φ' : Z → V → Z →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ Z) V :=
    fun w a ↦ (SL a).comp (fderiv ℝ (iteratedFDeriv ℝ j u) w -
      fderiv ℝ (iteratedFDeriv ℝ j u) (w - ι a))
  have hSL_le : ∀ a : V, ‖SL a‖ ≤ ‖a‖ := fun a ↦
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun ψ ↦ by
      change ‖ψ.smulRight a‖ ≤ ‖a‖ * ‖ψ‖
      rw [ContinuousMultilinearMap.norm_smulRight, mul_comm]
  have hrpow_mul_self : ∀ {η : ℝ}, 0 < η → ∀ a : V, ‖a‖ ^ η * ‖a‖ = ‖a‖ ^ (1 + η) := by
    intro η hη a
    by_cases ha : a = 0
    · subst ha
      have h1η : (0 : ℝ) < 1 + η := by linarith
      simp [Real.zero_rpow hη.ne', Real.zero_rpow h1η.ne']
    · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
      calc ‖a‖ ^ η * ‖a‖ = ‖a‖ ^ η * ‖a‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = ‖a‖ ^ (1 + η) := by rw [← Real.rpow_add ha_pos, add_comm]
  have hη₁_pos : 0 < η₁ := by linarith
  have hη₂_pos : 0 < η₂ := by linarith
  have hfd_at : ∀ z : Z,
      Integrable (fun a : V ↦ (‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β))⁻¹ • Φ' z a) volume ∧
        HasFDerivAt (iteratedFDeriv ℝ j S)
          (fracDriftConst (finrank ℝ V) β •
            ∫ a : V, (‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β))⁻¹ • Φ' z a) z := fun z ↦ by
    obtain ⟨hint', hfd⟩ := hasFDerivAt_fracDrift_param hβ₁ hη₁ hη₂ (Φ := Φ) (Φ' := Φ')
      (M₁ := 2 * B₀) (M₂ := 2 * B₁) (L₁ := L₁) (L₂ := L₂)
      (fun w ↦ by
        change Continuous (fun a : V ↦
          ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin j ↦ Z) V
            (iteratedFDeriv ℝ j u w - iteratedFDeriv ℝ j u (w - ι a)) a)
        exact (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin j ↦ Z) V).continuous₂.comp
          ((continuous_const.sub (hDj_cont.comp (continuous_const.sub hι_cont))).prodMk
            continuous_id))
      (fun a w ↦ by
        have hdiff_sub : HasFDerivAt
            (fun y ↦ iteratedFDeriv ℝ j u y - iteratedFDeriv ℝ j u (y - ι a))
            (fderiv ℝ (iteratedFDeriv ℝ j u) w -
              fderiv ℝ (iteratedFDeriv ℝ j u) (w - ι a)) w :=
          (hDj_diff w).hasFDerivAt.sub
            (((hDj_diff (w - ι a)).hasFDerivAt.comp w (hasFDerivAt_sub_const (ι a))).congr_fderiv
              (ContinuousLinearMap.comp_id _))
        exact ((SL a).hasFDerivAt.comp w hdiff_sub).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl))
      (fun w ↦ (ContinuousLinearMap.compL ℝ Z
        (ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ Z) ℝ)
        (ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ Z) V)).continuous₂.comp
          ((SL.continuous.comp continuous_id).prodMk
            (continuous_const.sub (hDj1_cont.comp (continuous_const.sub hι_cont)))))
      (fun w a ↦ by
        dsimp [Φ]; rw [ContinuousMultilinearMap.norm_smulRight]
        exact (mul_le_mul_of_nonneg_right (hL₁ w a) (norm_nonneg a)).trans_eq
          (by rw [mul_assoc, hrpow_mul_self hη₁_pos]))
      (fun w a ↦ by
        dsimp [Φ]; rw [ContinuousMultilinearMap.norm_smulRight]
        exact mul_le_mul_of_nonneg_right
          ((norm_sub_le _ _).trans (by linarith [hB₀ w, hB₀ (w - ι a)])) (norm_nonneg a))
      (fun w a ↦ by
        dsimp [Φ']
        refine ((SL a).opNorm_comp_le _).trans ((mul_le_mul (hSL_le a)
          (hL₂' w a) (norm_nonneg _) (norm_nonneg a)).trans_eq ?_)
        rw [mul_left_comm, mul_comm ‖a‖ (‖a‖ ^ η₂), hrpow_mul_self hη₂_pos])
      (fun w a ↦ by
        dsimp [Φ']
        have hsub : ‖fderiv ℝ (iteratedFDeriv ℝ j u) w -
            fderiv ℝ (iteratedFDeriv ℝ j u) (w - ι a)‖ ≤ 2 * B₁ := (norm_sub_le _ _).trans (by
          have h1 := hB₁' w; have h2 := hB₁' (w - ι a); linarith)
        refine ((SL a).opNorm_comp_le _).trans ((mul_le_mul (hSL_le a) hsub
          (norm_nonneg _) (norm_nonneg a)).trans_eq (by ring)))
      z
    refine ⟨hint', hfd.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)⟩
    dsimp [Φ]; exact hrep_j w
  set isoV := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ Z) V
  have hcomm_iso : ∀ (z : Z) (a : V),
      (‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β))⁻¹ •
        (iteratedFDeriv ℝ (j + 1) u z - iteratedFDeriv ℝ (j + 1) u (z - ι a)).smulRight a =
      isoV.symm ((‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β))⁻¹ • Φ' z a) := fun z a ↦ by
    ext m
    simp only [smul_apply, ContinuousMultilinearMap.smulRight_apply, sub_apply,
      iteratedFDeriv_succ_apply_left, Φ', SL]
    change (‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β))⁻¹ •
        (((fderiv ℝ (iteratedFDeriv ℝ j u) z (m 0)) (Fin.tail m) -
          (fderiv ℝ (iteratedFDeriv ℝ j u) (z - ι a) (m 0)) (Fin.tail m)) • a) =
      (isoV.symm ((‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β))⁻¹ •
        ((ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin j ↦ Z) V).flip a ∘SL
          (fderiv ℝ (iteratedFDeriv ℝ j u) z - fderiv ℝ (iteratedFDeriv ℝ j u) (z - ι a))))) m
    rw [continuousMultilinearCurryLeftEquiv_symm_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousMultilinearMap.smulRightL_apply, sub_apply]
    simp only [smul_apply, ContinuousMultilinearMap.smulRight_apply, sub_apply, sub_smul]
  have hint_succ : ∀ z : Z, Integrable (fun a : V ↦ (‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β))⁻¹ •
      (iteratedFDeriv ℝ (j + 1) u z -
        iteratedFDeriv ℝ (j + 1) u (z - ι a)).smulRight a) volume := fun z ↦ by
    simp_rw [hcomm_iso z]
    exact isoV.symm.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp (hfd_at z).1
  have hrep_succ : ∀ z : Z, iteratedFDeriv ℝ (j + 1) S z =
      fracDriftConst (finrank ℝ V) β •
        ∫ a : V, (‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β))⁻¹ •
          (iteratedFDeriv ℝ (j + 1) u z -
            iteratedFDeriv ℝ (j + 1) u (z - ι a)).smulRight a := fun z ↦ by
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, (hfd_at z).2.fderiv,
      map_smul, ← LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    change fracDriftConst (finrank ℝ V) β •
        isoV.symm.toContinuousLinearEquiv.toContinuousLinearMap
          (∫ a : V, (‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β))⁻¹ • Φ' z a) = _
    have hint_comm := isoV.symm.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm
      (hfd_at z).1
    rw [← hint_comm]
    congr 1
  have hcont_succ : Continuous (iteratedFDeriv ℝ (j + 1) S) := by
    set Ψ : Z → V → ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) ↦ Z) V :=
      fun z a ↦ (iteratedFDeriv ℝ (j + 1) u z - iteratedFDeriv ℝ (j + 1) u (z - ι a)).smulRight a
    have hcont_Ψ := (continuous_fracDrift_param hβ₁ hη₂ (Φ := Ψ) (A := L₂) (B := 2 * B₁)
      (fun z ↦ (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin (j + 1) ↦ Z) V).continuous₂.comp
        ((continuous_const.sub (hD1_cont.comp (continuous_const.sub hι_cont))).prodMk
          continuous_id))
      (fun a ↦
        ((ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin (j + 1) ↦ Z) V).flip a).continuous.comp
          (hD1_cont.sub (hD1_cont.comp (continuous_id.sub continuous_const))))
      (fun z a ↦ by
        dsimp [Ψ]; rw [ContinuousMultilinearMap.norm_smulRight]
        exact (mul_le_mul_of_nonneg_right (hL₂ z a) (norm_nonneg a)).trans_eq
          (by rw [mul_assoc, hrpow_mul_self hη₂_pos]))
      (fun z a ↦ by
        dsimp [Ψ]; rw [ContinuousMultilinearMap.norm_smulRight]
        exact mul_le_mul_of_nonneg_right
          ((norm_sub_le _ _).trans (by linarith [hB₁ z, hB₁ (z - ι a)])) (norm_nonneg a))).2
    rwa [show iteratedFDeriv ℝ (j + 1) S = fun z ↦ fracDriftConst (finrank ℝ V) β •
      ∫ a : V, (‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β))⁻¹ • Ψ z a from funext hrep_succ]
  exact ⟨hrep_succ, hint_succ, fun z ↦ (hfd_at z).2.differentiableAt, hcont_succ⟩

private theorem iteratedFDeriv_singularFracDrift_of_holder_aux [Nontrivial V]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {ι : V → Z} (hι_cont : Continuous ι) (hι_norm : ∀ a : V, ‖ι a‖ = ‖a‖)
    {β μ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hμ : 1 - β < μ)
    {k : ℕ} {u : Z → ℝ} (hu : ContDiff ℝ k u)
    (hsup : ∀ j : ℕ, j ≤ k → eSupNorm (iteratedFDeriv ℝ j u) < ⊤)
    (hhold : ∃ H : ℝ, 0 ≤ H ∧ ∀ (z : Z) (a : V), a ≠ 0 →
      ‖iteratedFDeriv ℝ k u z - iteratedFDeriv ℝ k u (z - ι a)‖ ≤ H * ‖a‖ ^ μ) :
    let S : Z → V := fun z ↦ fracDriftConst (finrank ℝ V) β •
      ∫ a : V, ((u z - u (z - ι a)) / ‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β)) • a
    ContDiff ℝ k S ∧
      ∀ (z : Z) (m : Fin k → Z),
        iteratedFDeriv ℝ k S z m =
          fracDriftConst (finrank ℝ V) β •
            ∫ a : V, ((iteratedFDeriv ℝ k u z m - iteratedFDeriv ℝ k u (z - ι a) m) /
              ‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β)) • a := by
  intro S
  suffices hmain : ∀ j : ℕ, j ≤ k →
      (∀ z : Z, iteratedFDeriv ℝ j S z =
        fracDriftConst (finrank ℝ V) β •
          ∫ a : V, (‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β))⁻¹ •
            (iteratedFDeriv ℝ j u z - iteratedFDeriv ℝ j u (z - ι a)).smulRight a) ∧
      (∀ z : Z, Integrable (fun a : V ↦ (‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β))⁻¹ •
        (iteratedFDeriv ℝ j u z - iteratedFDeriv ℝ j u (z - ι a)).smulRight a) volume) ∧
      Continuous (iteratedFDeriv ℝ j S) by
    refine ⟨(contDiff_iff_continuous_differentiable (n := (k : ℕ∞))).mpr
      ⟨fun m hm ↦ (hmain m (by exact_mod_cast hm)).2.2, fun j hj ↦ ?_⟩, fun z m ↦ ?_⟩
    · have hj_lt : j < k := by exact_mod_cast hj
      exact (iteratedFDeriv_singularFracDrift_of_holder_step hι_cont hι_norm hβ₀ hβ₁ hμ hj_lt hu
        hsup hhold (hmain j hj_lt.le).1).2.2.1
    · obtain ⟨hrep_k, hint_k, _⟩ := hmain k le_rfl
      rw [hrep_k z, smul_apply, ContinuousMultilinearMap.integral_apply (hint_k z) m]
      congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
      simp [div_eq_mul_inv, mul_comm _ (_⁻¹), smul_smul]
  intro j
  induction j with
  | zero =>
    intro hj
    obtain ⟨η₀, L₀, B₀, hη₀, _, _, hB₀, hL₀⟩ :=
      holder_bound_at_order hι_norm hβ₀ hβ₁ hμ hj hu hsup hhold
    have hη₀_pos : 0 < η₀ := by linarith
    have hD0_cont : Continuous (iteratedFDeriv ℝ 0 u) :=
      hu.continuous_iteratedFDeriv (by exact_mod_cast hj)
    set Φ₀ : Z → V → ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ Z) V :=
      fun z a ↦ (iteratedFDeriv ℝ 0 u z - iteratedFDeriv ℝ 0 u (z - ι a)).smulRight a
    have hrpow_mul_self : ∀ a : V, ‖a‖ ^ η₀ * ‖a‖ = ‖a‖ ^ (1 + η₀) := fun a ↦ by
      by_cases ha : a = 0
      · subst ha
        have h1η : (0 : ℝ) < 1 + η₀ := by linarith
        simp [Real.zero_rpow hη₀_pos.ne', Real.zero_rpow h1η.ne']
      · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
        calc ‖a‖ ^ η₀ * ‖a‖ = ‖a‖ ^ η₀ * ‖a‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = ‖a‖ ^ (1 + η₀) := by rw [← Real.rpow_add ha_pos, add_comm]
    obtain ⟨hint_all, hcont_int⟩ := continuous_fracDrift_param hβ₁ hη₀ (Φ := Φ₀)
      (A := L₀) (B := 2 * B₀)
      (fun z ↦ (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin 0 ↦ Z) V).continuous₂.comp
        ((continuous_const.sub (hD0_cont.comp (continuous_const.sub hι_cont))).prodMk
          continuous_id))
      (fun a ↦
        ((ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin 0 ↦ Z) V).flip a).continuous.comp
          (hD0_cont.sub (hD0_cont.comp (continuous_id.sub continuous_const))))
      (fun z a ↦ by
        dsimp [Φ₀]; rw [ContinuousMultilinearMap.norm_smulRight]
        exact (mul_le_mul_of_nonneg_right (hL₀ z a) (norm_nonneg a)).trans_eq
          (by rw [mul_assoc, hrpow_mul_self]))
      (fun z a ↦ by
        dsimp [Φ₀]; rw [ContinuousMultilinearMap.norm_smulRight]
        exact mul_le_mul_of_nonneg_right
          ((norm_sub_le _ _).trans (by linarith [hB₀ z, hB₀ (z - ι a)])) (norm_nonneg a))
    have hrep : ∀ z : Z, iteratedFDeriv ℝ 0 S z =
        fracDriftConst (finrank ℝ V) β •
          ∫ a : V, (‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β))⁻¹ • Φ₀ z a := fun z ↦ by
      ext m
      have hm : m = 0 := Subsingleton.elim _ _; subst hm
      rw [iteratedFDeriv_zero_apply, smul_apply,
        ContinuousMultilinearMap.integral_apply (hint_all z) 0]
      change S z = _
      dsimp [S]; congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
      simp [Φ₀, div_eq_mul_inv, mul_comm _ (_⁻¹), smul_smul]
    have hcont0 : Continuous (iteratedFDeriv ℝ 0 S) := by
      rwa [show iteratedFDeriv ℝ 0 S = fun z ↦ fracDriftConst (finrank ℝ V) β •
        ∫ a : V, (‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β))⁻¹ • Φ₀ z a from funext hrep]
    exact ⟨hrep, hint_all, hcont0⟩
  | succ j ih =>
    intro hj
    have hstep := iteratedFDeriv_singularFracDrift_of_holder_step hι_cont hι_norm hβ₀ hβ₁ hμ
      (by omega : j < k) hu hsup hhold (ih (Nat.le_of_succ_le hj)).1
    exact ⟨hstep.1, hstep.2.1, hstep.2.2.2⟩

/-- **Higher-order $C^{k,\mu}$ ($1 - \beta < \mu$) multilinear derivative commutation for
`singularFracDrift`.** -/
theorem iteratedFDeriv_singularFracDrift_of_holder [Nontrivial V] {β : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) {k : ℕ} {u : V → ℝ} (hu : ContDiff ℝ k u)
    (hsup : ∀ j : ℕ, j ≤ k → eSupNorm (iteratedFDeriv ℝ j u) < ⊤)
    {μ : ℝ} (hμ : 1 - β < μ) (hhold : eHomHolderSeminorm μ (iteratedFDeriv ℝ k u) < ⊤) :
    ContDiff ℝ k (singularFracDrift β u) ∧
      ∀ (v : V) (m : Fin k → V),
        iteratedFDeriv ℝ k (singularFracDrift β u) v m =
          singularFracDrift β (fun w ↦ iteratedFDeriv ℝ k u w m) v := by
  have hS_eq : (fun v : V ↦ fracDriftConst (finrank ℝ V) β •
      ∫ a : V, ((u v - u (v - id a)) / ‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β)) • a) =
      singularFracDrift β u := by
    ext v; rw [singularFracDrift_apply]; rfl
  obtain ⟨hcd, hcomm⟩ := iteratedFDeriv_singularFracDrift_of_holder_aux
    (ι := id) continuous_id (fun _ ↦ rfl) hβ₀ hβ₁ hμ hu hsup
    ⟨homHolderSeminorm μ (iteratedFDeriv ℝ k u), homHolderSeminorm_nonneg _ _, fun z a ha ↦
      norm_transDiff_le_homHolderSeminorm_mul hhold z ha⟩
  rw [hS_eq] at hcd hcomm
  refine ⟨hcd, fun v m ↦ (hcomm v m).trans ?_⟩
  rw [singularFracDrift_apply]; rfl

/-- **Higher-order multilinear derivative commutation for `singularFracDrift`** from $C^{k+1}$
boundedness. -/
theorem iteratedFDeriv_singularFracDrift_apply [Nontrivial V] {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {k : ℕ} {u : V → ℝ} (hu : ContDiff ℝ (k + 1 : ℕ) u)
    (hbdd : ∀ j : ℕ, j ≤ k + 1 → ∃ M, ∀ y : V, ‖iteratedFDeriv ℝ j u y‖ ≤ M) :
    ContDiff ℝ k (singularFracDrift β u) ∧
      ∀ (v : V) (m : Fin k → V),
        iteratedFDeriv ℝ k (singularFracDrift β u) v m =
          singularFracDrift β (fun w ↦ iteratedFDeriv ℝ k u w m) v := by
  have hu_k : ContDiff ℝ k u := hu.of_le (by exact_mod_cast Nat.le_succ k)
  have hsup : ∀ j : ℕ, j ≤ k → eSupNorm (iteratedFDeriv ℝ j u) < ⊤ := fun j hj ↦ by
    obtain ⟨M, hM⟩ := hbdd j (hj.trans (Nat.le_succ k))
    exact lt_of_le_of_lt ((eSupNorm_le_ofReal_iff (le_max_right M 0)).mpr fun y ↦
      (hM y).trans (le_max_left M 0)) ENNReal.ofReal_lt_top
  obtain ⟨M₁, hM₁⟩ := hbdd (k + 1) le_rfl
  have hdiff : Differentiable ℝ (iteratedFDeriv ℝ k u) :=
    hu.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)
  have h1 : ∀ y : V, ‖fderiv ℝ (iteratedFDeriv ℝ k u) y‖ ≤ max M₁ 0 := fun y ↦ by
    have hy := (hM₁ y).trans (le_max_left M₁ 0)
    rwa [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
      LinearIsometryEquiv.norm_map] at hy
  have hhold : eHomHolderSeminorm 1 (iteratedFDeriv ℝ k u) < ⊤ :=
    lt_of_le_of_lt ((eHomHolderSeminorm_le_ofReal_iff (le_max_right M₁ 0)).mpr fun v a _ ↦ by
      simpa [Real.rpow_one] using norm_diff_le_of_fderiv_le hdiff h1 v a) ENNReal.ofReal_lt_top
  exact iteratedFDeriv_singularFracDrift_of_holder hβ₀ hβ₁ hu_k hsup (by linarith) hhold

/-- **Higher-order $C^{k,\mu}$ ($1 - \beta < \mu$) multilinear derivative commutation for
`singularFracDriftSnd` on $X \times V$.** -/
theorem iteratedFDeriv_singularFracDriftSnd_of_holder
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial V]
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) {k : ℕ} {f : X × V → ℝ} (hf : ContDiff ℝ k f)
    (hsup : ∀ j : ℕ, j ≤ k → eSupNorm (iteratedFDeriv ℝ j f) < ⊤)
    {μ : ℝ} (hμ : 1 - β < μ) (hhold : eHomHolderSnd μ (iteratedFDeriv ℝ k f) < ⊤) :
    ContDiff ℝ k (singularFracDriftSnd β f) ∧
      ∀ (p : X × V) (m : Fin k → X × V),
        iteratedFDeriv ℝ k (singularFracDriftSnd β f) p m =
          singularFracDrift β (fun w ↦ iteratedFDeriv ℝ k f (p.1, w) m) p.2 := by
  let ι : V → X × V := fun a ↦ ((0 : X), a)
  have hsub_eq : ∀ (p : X × V) (a : V), p - ι a = (p.1, p.2 - a) := fun p a ↦
    Prod.ext (sub_zero p.1) rfl
  have hS_eq : (fun p : X × V ↦ fracDriftConst (finrank ℝ V) β •
      ∫ a : V, ((f p - f (p - ι a)) / ‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β)) • a) =
      singularFracDriftSnd β f := by
    ext p; rw [singularFracDriftSnd_apply, singularFracDrift_apply]
    simp_rw [hsub_eq]
  have hH_nn : 0 ≤ homHolderSnd μ (iteratedFDeriv ℝ k f) := by
    rw [homHolderSnd_def]; exact ENNReal.toReal_nonneg
  have hH_le : eHomHolderSnd μ (iteratedFDeriv ℝ k f) ≤
      ENNReal.ofReal (homHolderSnd μ (iteratedFDeriv ℝ k f)) := by
    rw [homHolderSnd_def, ENNReal.ofReal_toReal hhold.ne]
  have hH_pt : ∀ (p : X × V) (a : V), a ≠ 0 →
      ‖iteratedFDeriv ℝ k f p - iteratedFDeriv ℝ k f (p - ι a)‖ ≤
        homHolderSnd μ (iteratedFDeriv ℝ k f) * ‖a‖ ^ μ := fun p a ha ↦ by
    rw [hsub_eq, ← transDiffSnd_apply]
    exact (eHomHolderSnd_le_ofReal_iff hH_nn).mp hH_le p a ha
  obtain ⟨hcd, hcomm⟩ := iteratedFDeriv_singularFracDrift_of_holder_aux
    (ι := ι) (continuous_const.prodMk continuous_id) (fun a ↦ by simp [ι, Prod.norm_def])
    hβ₀ hβ₁ hμ hf hsup ⟨homHolderSnd μ (iteratedFDeriv ℝ k f), hH_nn, hH_pt⟩
  rw [hS_eq] at hcd hcomm
  refine ⟨hcd, fun p m ↦ (hcomm p m).trans ?_⟩
  rw [singularFracDrift_apply]
  simp_rw [hsub_eq]

private theorem iteratedPartialFDeriv_apply_eq_iteratedFDeriv
    {E₁ E₂ G : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {m n : ℕ} {g : E₁ × E₂ → G} (hg : ContDiff ℝ (m + n : ℕ) g)
    (x : E₁) (v : E₂) (dx : Fin m → E₁) (dv : Fin n → E₂) :
    iteratedPartialFDeriv m n g (x, v) dx dv =
      iteratedFDeriv ℝ (m + n) g (x, v)
        (Fin.append (ContinuousLinearMap.inl ℝ E₁ E₂ ∘ dx)
          (ContinuousLinearMap.inr ℝ E₁ E₂ ∘ dv)) := by
  set inl := ContinuousLinearMap.inl ℝ E₁ E₂
  set inr := ContinuousLinearMap.inr ℝ E₁ E₂
  set ev : (E₂ [×n]→L[ℝ] G) →L[ℝ] G := ContinuousMultilinearMap.apply ℝ (fun _ ↦ E₂) G dv
  have hn_slice : ∀ y : E₁, iteratedFDeriv ℝ n (fun u : E₂ ↦ g (y, u)) v dv =
      TauCeti.iteratedFDerivAlong ℝ ((List.ofFn dv).map inr) g (y, v) := fun y ↦ by
    have hcy : ContDiff ℝ n (fun u : E₂ ↦ g (y, u)) := (hg.of_le
      (by exact_mod_cast Nat.le_add_left n m)).comp ((contDiff_const (c := y)).prodMk contDiff_id)
    rw [← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hcy dv v]
    have haff : ∀ u : E₂, HasFDerivAt (fun u : E₂ ↦ (y, u)) inr u := fun u ↦ by
      have h := (hasFDerivAt_const (𝕜 := ℝ) y u).prodMk (hasFDerivAt_id u)
      rwa [show ContinuousLinearMap.prod (0 : E₂ →L[ℝ] E₁) (ContinuousLinearMap.id ℝ E₂) =
        inr from ContinuousLinearMap.ext fun _ ↦ rfl] at h
    exact TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt haff hg (List.ofFn dv) (by simp) v
  set G₀ : E₁ × E₂ → G := TauCeti.iteratedFDerivAlong ℝ ((List.ofFn dv).map inr) g
  have hG₀_cd : ContDiff ℝ m G₀ := hg.iteratedFDerivAlong _ (by simp)
  have hGx_cd : ContDiff ℝ m (fun y : E₁ ↦ iteratedFDeriv ℝ n (fun u : E₂ ↦ g (y, u)) v) := by
    have h0 := contDiff_mixedIteratedFDeriv (k := m) (m := 0) (n := n) (by simpa using hg)
    let c0 := (continuousMultilinearCurryFin0 ℝ E₁ (E₂ [×n]→L[ℝ] G)).toContinuousLinearEquiv
    have h1 := (c0.contDiff.comp h0).comp (contDiff_id.prodMk (contDiff_const (c := v)))
    exact (by funext y; simp [c0, mixedIteratedFDeriv_def] :
      (⇑c0 ∘ fun p : E₁ × E₂ ↦ mixedIteratedFDeriv 0 n g p.1 p.2) ∘ (fun y : E₁ ↦ (id y, v)) =
        fun y : E₁ ↦ iteratedFDeriv ℝ n (fun u : E₂ ↦ g (y, u)) v) ▸ h1
  rw [iteratedPartialFDeriv_apply]
  change ev (iteratedFDeriv ℝ m
    (fun y : E₁ ↦ iteratedFDeriv ℝ n (fun u : E₂ ↦ g (y, u)) v) x dx) = _
  have hev_comm := congrArg (fun M ↦ M dx)
    (ev.iteratedFDeriv_comp_left (hGx_cd.contDiffAt (x := x)) (i := m) le_rfl)
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe,
    Function.comp_apply] at hev_comm
  rw [← hev_comm, show (⇑ev ∘ fun y : E₁ ↦ iteratedFDeriv ℝ n (fun u : E₂ ↦ g (y, u)) v) =
    fun y : E₁ ↦ G₀ (y, v) from funext hn_slice,
    ← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv (f := fun y : E₁ ↦ G₀ (y, v))
      (hG₀_cd.comp (contDiff_id.prodMk (contDiff_const (c := v)))) dx x]
  have haff_x : ∀ y : E₁, HasFDerivAt (fun y : E₁ ↦ (y, v)) inl y := fun y ↦ by
    have h := (hasFDerivAt_id y).prodMk (hasFDerivAt_const (𝕜 := ℝ) v y)
    rwa [show ContinuousLinearMap.prod (ContinuousLinearMap.id ℝ E₁) (0 : E₁ →L[ℝ] E₂) = inl from
      ContinuousLinearMap.ext fun _ ↦ rfl] at h
  rw [TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt haff_x hG₀_cd (List.ofFn dx) (by simp) x,
    ← congrFun (TauCeti.iteratedFDerivAlong_append _ _ g) (x, v)]
  have hlist : (List.ofFn dx).map inl ++ (List.ofFn dv).map inr =
      List.ofFn (Fin.append (inl ∘ dx) (inr ∘ dv)) := by
    rw [List.ofFn_fin_append, List.map_ofFn, List.map_ofFn]
  rw [hlist, TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hg _ (x, v)]

/-- **Mixed partial derivative commutation for `singularFracDriftSnd` under $C^{k,\mu}$
($1 - \beta < \mu$) regularity.** -/
theorem iteratedPartialFDeriv_singularFracDriftSnd_of_holder
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial V]
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) {m n : ℕ} {f : X × V → ℝ}
    (hf : ContDiff ℝ (m + n : ℕ) f)
    (hsup : ∀ j : ℕ, j ≤ m + n → eSupNorm (iteratedFDeriv ℝ j f) < ⊤)
    {μ : ℝ} (hμ : 1 - β < μ)
    (hhold : eHomHolderSnd μ (iteratedFDeriv ℝ (m + n) f) < ⊤)
    (p : X × V) (dx : Fin m → X) (dv : Fin n → V) :
    iteratedPartialFDeriv m n (singularFracDriftSnd β f) p dx dv =
      singularFracDrift β (fun w ↦ iteratedPartialFDeriv m n f (p.1, w) dx dv) p.2 := by
  obtain ⟨hS_cd, hS_comm⟩ :=
    iteratedFDeriv_singularFracDriftSnd_of_holder hβ₀ hβ₁ hf hsup hμ hhold
  rw [iteratedPartialFDeriv_apply_eq_iteratedFDeriv hS_cd p.1 p.2 dx dv, hS_comm p _]
  congr 1; funext w
  exact (iteratedPartialFDeriv_apply_eq_iteratedFDeriv hf p.1 w dx dv).symm

end HigherOrderCommutation

/-! ### 3. Mixed-Partial Bridge and $E \times E$ Lifting Bounds -/

section MixedPartialLifting

/-- Exact pointwise identification between `mixedIteratedFDeriv` and `iteratedPartialFDeriv`. -/
@[grind =]
theorem mixedIteratedFDeriv_eq_iteratedPartialFDeriv
    {E₁ E₂ G : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (m n : ℕ) (f : E₁ × E₂ → G) (x : E₁) (v : E₂) :
    mixedIteratedFDeriv m n f x v = iteratedPartialFDeriv m n f (x, v) := by
  rw [mixedIteratedFDeriv_def, iteratedPartialFDeriv_apply]

/-- Mixed-partial derivative commutation for `singularFracDriftSnd` under $C^{k,\mu}$
($1 - \beta < \mu$) regularity. -/
theorem mixedIteratedFDeriv_singularFracDriftSnd_of_holder
    {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) {m n : ℕ} {f : X × V → ℝ}
    (hf : ContDiff ℝ (m + n : ℕ) f)
    (hsup : ∀ j : ℕ, j ≤ m + n → eSupNorm (iteratedFDeriv ℝ j f) < ⊤)
    {μ : ℝ} (hμ : 1 - β < μ)
    (hhold : eHomHolderSnd μ (iteratedFDeriv ℝ (m + n) f) < ⊤)
    (p : X × V) (dx : Fin m → X) (dv : Fin n → V) :
    mixedIteratedFDeriv m n (singularFracDriftSnd β f) p.1 p.2 dx dv =
      singularFracDrift β (fun w ↦ mixedIteratedFDeriv m n f p.1 w dx dv) p.2 := by
  simp_rw [mixedIteratedFDeriv_eq_iteratedPartialFDeriv]
  exact iteratedPartialFDeriv_singularFracDriftSnd_of_holder hβ₀ hβ₁ hf hsup hμ hhold
    p dx dv

/-- Lift uniform supremum bounds on mixed partial derivatives of total order $k$ on $E \times E$
to the full $k$-th Fréchet derivative `iteratedFDeriv ℝ k f`. -/
theorem eSupNorm_iteratedFDeriv_lt_top_of_mixed
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} {f : E × E → G} (hf : ContDiff ℝ k f)
    (hmix : ∀ j₁ j₂ : ℕ, j₁ + j₂ = k →
      eSupNorm (fun p : E × E ↦ mixedIteratedFDeriv j₁ j₂ f p.1 p.2) < ⊤) :
    eSupNorm (iteratedFDeriv ℝ k f) < ⊤ := by
  set M : ℝ := (2 : ℝ) ^ k * ∑ m ∈ Finset.range (k + 1),
    supNorm (fun p : E × E ↦ mixedIteratedFDeriv m (k - m) f p.1 p.2)
  have hM0 : 0 ≤ M := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ supNorm_nonneg _)
  refine lt_of_le_of_lt ((eSupNorm_le_ofReal_iff hM0).mpr fun p ↦ ?_) ENNReal.ofReal_lt_top
  refine (norm_iteratedFDeriv_le_sum_mixedIteratedFDeriv hf p.1 p.2).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm ↦ ?_) (by positivity)
  have hmk : m + (k - m) = k := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
  exact norm_le_supNorm (hmix m (k - m) hmk) p

/-- Lift uniform velocity-slice $\mu$-Hölder bounds on mixed partial derivatives of total order
$k$ on $E \times E$ to `iteratedFDeriv ℝ k f` without requiring $C^{k+1}$ regularity. -/
theorem eHomHolderSnd_iteratedFDeriv_lt_top_of_mixed
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} {μ : ℝ} {f : E × E → G} (hf : ContDiff ℝ k f)
    (hmix : ∀ j₁ j₂ : ℕ, j₁ + j₂ = k →
      eHomHolderSnd μ (fun p : E × E ↦ mixedIteratedFDeriv j₁ j₂ f p.1 p.2) < ⊤) :
    eHomHolderSnd μ (iteratedFDeriv ℝ k f) < ⊤ := by
  set H : ℝ := (2 : ℝ) ^ k * ∑ m ∈ Finset.range (k + 1),
    homHolderSnd μ (fun p : E × E ↦ mixedIteratedFDeriv m (k - m) f p.1 p.2)
  have hH0 : 0 ≤ H := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by
    rw [homHolderSnd_def]; exact ENNReal.toReal_nonneg)
  refine lt_of_le_of_lt ((eHomHolderSnd_le_ofReal_iff hH0).mpr fun p b hb ↦ ?_)
    ENNReal.ofReal_lt_top
  set g : E × E → G := fun q ↦ f q - f (q.1, q.2 - b)
  have hshift_eq : (fun q : E × E ↦ f (q.1, q.2 - b)) = fun q : E × E ↦ f (q + (0, -b)) := by
    ext q; congr 1; exact Prod.ext (add_zero q.1).symm (sub_eq_add_neg q.2 b)
  have hf_shift : ContDiff ℝ k (fun q : E × E ↦ f (q.1, q.2 - b)) := by
    rw [hshift_eq]; exact hf.comp (contDiff_id.add contDiff_const)
  have hg : ContDiff ℝ k g := hf.sub hf_shift
  have hp_add : p + ((0 : E), -b) = (p.1, p.2 - b) :=
    Prod.ext (add_zero p.1) (sub_eq_add_neg p.2 b).symm
  have hg_deriv : iteratedFDeriv ℝ k g p = transDiffSnd b (iteratedFDeriv ℝ k f) p := by
    rw [transDiffSnd_apply, show g = f - fun q : E × E ↦ f (q.1, q.2 - b) from rfl,
      iteratedFDeriv_sub hf hf_shift, Pi.sub_apply, hshift_eq,
      iteratedFDeriv_comp_add_right k (0, -b) p, hp_add]
  rw [← hg_deriv]
  refine (norm_iteratedFDeriv_le_sum_mixedIteratedFDeriv hg p.1 p.2).trans ?_
  rw [mul_assoc (2 ^ k)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  have hm_le : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  set n : ℕ := k - m
  have hmn : m + n = k := Nat.add_sub_cancel' hm_le
  have hslice_eq : ∀ y : E, iteratedFDeriv ℝ n (fun u : E ↦ g (y, u)) p.2 =
      iteratedFDeriv ℝ n (fun u : E ↦ f (y, u)) p.2 -
        iteratedFDeriv ℝ n (fun u : E ↦ f (y, u)) (p.2 - b) := fun y ↦ by
    have hfy : ContDiff ℝ n (fun u : E ↦ f (y, u)) :=
      (hf.of_le (by exact_mod_cast (by omega : n ≤ k))).comp
        ((contDiff_const (c := y)).prodMk contDiff_id)
    have hfy_sh : ContDiff ℝ n (fun u : E ↦ f (y, u + (-b))) :=
      hfy.comp (contDiff_id.add contDiff_const)
    have hfn : (fun u : E ↦ g (y, u)) =
        (fun u : E ↦ f (y, u)) - (fun u : E ↦ f (y, u + (-b))) := by
      ext u; simp [g, sub_eq_add_neg]
    rw [hfn, iteratedFDeriv_sub hfy hfy_sh, Pi.sub_apply,
      iteratedFDeriv_comp_add_right (f := fun u : E ↦ f (y, u)) n (-b) p.2, ← sub_eq_add_neg]
  let c0 := (continuousMultilinearCurryFin0 ℝ E (E [×n]→L[ℝ] G)).toContinuousLinearEquiv
  have hG₀ : ContDiff ℝ m (fun q : E × E ↦ iteratedFDeriv ℝ n (fun u : E ↦ f (q.1, u)) q.2) := by
    have h0 := contDiff_mixedIteratedFDeriv (k := m) (m := 0) (n := n) (by simpa [hmn] using hf)
    have h1 := c0.contDiff.comp h0
    exact (by funext q; simp [c0, mixedIteratedFDeriv_def] :
      (⇑c0 ∘ fun q : E × E ↦ mixedIteratedFDeriv 0 n f q.1 q.2) =
        fun q : E × E ↦ iteratedFDeriv ℝ n (fun u : E ↦ f (q.1, u)) q.2) ▸ h1
  have hy1 : ContDiff ℝ m (fun y : E ↦ iteratedFDeriv ℝ n (fun u : E ↦ f (y, u)) p.2) :=
    hG₀.comp (contDiff_id.prodMk (contDiff_const (c := p.2)))
  have hy2 : ContDiff ℝ m (fun y : E ↦ iteratedFDeriv ℝ n (fun u : E ↦ f (y, u)) (p.2 - b)) :=
    hG₀.comp (contDiff_id.prodMk (contDiff_const (c := p.2 - b)))
  have hmix_eq : mixedIteratedFDeriv m n g p.1 p.2 =
      mixedIteratedFDeriv m n f p.1 p.2 - mixedIteratedFDeriv m n f p.1 (p.2 - b) := by
    rw [mixedIteratedFDeriv_def, show (fun y : E ↦ iteratedFDeriv ℝ n (fun u : E ↦ g (y, u)) p.2) =
      (fun y : E ↦ iteratedFDeriv ℝ n (fun u : E ↦ f (y, u)) p.2) -
        (fun y : E ↦ iteratedFDeriv ℝ n (fun u : E ↦ f (y, u)) (p.2 - b)) from funext hslice_eq,
      iteratedFDeriv_sub hy1 hy2, Pi.sub_apply, mixedIteratedFDeriv_def, mixedIteratedFDeriv_def]
  rw [hmix_eq]
  have hHm0 : 0 ≤ homHolderSnd μ (fun q : E × E ↦ mixedIteratedFDeriv m n f q.1 q.2) := by
    rw [homHolderSnd_def]; exact ENNReal.toReal_nonneg
  have hle : eHomHolderSnd μ (fun q : E × E ↦ mixedIteratedFDeriv m n f q.1 q.2) ≤
      ENNReal.ofReal (homHolderSnd μ (fun q : E × E ↦ mixedIteratedFDeriv m n f q.1 q.2)) := by
    rw [homHolderSnd_def, ENNReal.ofReal_toReal (hmix m n hmn).ne]
  have hpt := (eHomHolderSnd_le_ofReal_iff hHm0).mp hle p b hb
  rwa [transDiffSnd_apply] at hpt

/-- Variant of `eSupNorm_iteratedFDeriv_lt_top_of_mixed` phrased in terms of
`iteratedPartialFDeriv`. -/
theorem eSupNorm_iteratedFDeriv_lt_top_of_iteratedPartialFDeriv
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} {f : E × E → G} (hf : ContDiff ℝ k f)
    (hmix : ∀ j₁ j₂ : ℕ, j₁ + j₂ = k → eSupNorm (iteratedPartialFDeriv j₁ j₂ f) < ⊤) :
    eSupNorm (iteratedFDeriv ℝ k f) < ⊤ :=
  eSupNorm_iteratedFDeriv_lt_top_of_mixed hf fun j₁ j₂ hj ↦ by
    simp_rw [mixedIteratedFDeriv_eq_iteratedPartialFDeriv]
    exact hmix j₁ j₂ hj

/-- Variant of `eHomHolderSnd_iteratedFDeriv_lt_top_of_mixed` phrased in terms of
`iteratedPartialFDeriv`. -/
theorem eHomHolderSnd_iteratedFDeriv_lt_top_of_iteratedPartialFDeriv
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} {μ : ℝ} {f : E × E → G} (hf : ContDiff ℝ k f)
    (hmix : ∀ j₁ j₂ : ℕ, j₁ + j₂ = k → eHomHolderSnd μ (iteratedPartialFDeriv j₁ j₂ f) < ⊤) :
    eHomHolderSnd μ (iteratedFDeriv ℝ k f) < ⊤ :=
  eHomHolderSnd_iteratedFDeriv_lt_top_of_mixed hf fun j₁ j₂ hj ↦ by
    simp_rw [mixedIteratedFDeriv_eq_iteratedPartialFDeriv]
    exact hmix j₁ j₂ hj

end MixedPartialLifting

/-! ### 4. Concrete Benchmark and Endpoint Sharpness Witnesses -/

section ConcreteWitnesses
variable {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

private def dirDriftKernel (β : ℝ) (e a : V) : ℝ :=
  ⟪a, e⟫ / ‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β)

/-- **Non-vanishing concrete witness on the radial Gaussian $u(w) = \exp(-\|w\|^2)$.** -/
theorem singularFracDrift_gaussian_ne_zero [Nontrivial V] {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {v : V} (hv : v ≠ 0) :
    singularFracDrift β (fun w : V ↦ Real.exp (-‖w‖ ^ 2)) v ≠ 0 := by
  set u : V → ℝ := fun w ↦ Real.exp (-‖w‖ ^ 2)
  have hu_c2 : ContDiff ℝ 2 u := Real.contDiff_exp.comp (contDiff_id.norm_sq ℝ).neg
  have hu_sup : eSupNorm u ≤ 1 := by
    rw [eSupNorm_le_iff]; intro w
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
  have hdu_le : ∀ w : V, ‖fderiv ℝ u w‖ ≤ 2 := fun w ↦ by
    have hsq : HasFDerivAt (fun y : V ↦ ‖y‖ ^ 2) (2 • innerSL ℝ w) w := by
      simpa using (hasFDerivAt_id w).norm_sq
    have hcomp := (Real.hasDerivAt_exp (-‖w‖ ^ 2)).hasFDerivAt.comp w hsq.neg
    rw [show u = Real.exp ∘ (-(fun y : V ↦ ‖y‖ ^ 2)) from rfl, hcomp.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ two_pos.le fun z ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, neg_apply, smul_apply,
      ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul,
      Nat.cast_ofNat]
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_two, abs_of_pos (Real.exp_pos _)]
    have hw_bound : Real.exp (-‖w‖ ^ 2) * ‖w‖ ≤ 1 := by
      have h1 : ‖w‖ ≤ Real.exp (‖w‖ ^ 2) := by
        nlinarith [Real.add_one_le_exp (‖w‖ ^ 2), sq_nonneg (‖w‖ - 1), norm_nonneg w]
      calc Real.exp (-‖w‖ ^ 2) * ‖w‖ ≤ Real.exp (-‖w‖ ^ 2) * Real.exp (‖w‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc 2 * |⟪w, z⟫| * Real.exp (-‖w‖ ^ 2) ≤ 2 * (‖w‖ * ‖z‖) * Real.exp (-‖w‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm w z)
            two_pos.le) (Real.exp_pos _).le
      _ = 2 * (Real.exp (-‖w‖ ^ 2) * ‖w‖) * ‖z‖ := by ring
      _ ≤ 2 * ‖z‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z)
  have hu_lip : eHomHolderSeminorm 1 u ≤ ENNReal.ofReal 2 := by
    rw [eHomHolderSeminorm_le_ofReal_iff two_pos.le]; intro w a _
    simpa [Real.rpow_one] using norm_diff_le_of_fderiv_le (hu_c2.differentiable (by decide))
      hdu_le w a
  have hu_sup_lt : eSupNorm u < ⊤ := lt_of_le_of_lt hu_sup ENNReal.one_lt_top
  have hu_hold1 : eHomHolderSeminorm (1 - β + β / 2) u < ⊤ :=
    lt_of_le_of_lt (eHomHolderSeminorm_le_rpow_interpolation (μ₀ := 1 - β + β / 2) (μ₁ := 1)
      (by linarith) (by linarith) one_pos u) (ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by linarith) (ENNReal.mul_lt_top ENNReal.coe_lt_top
          hu_sup_lt).ne)
        (ENNReal.rpow_lt_top_of_nonneg (by linarith)
          (lt_of_le_of_lt hu_lip ENNReal.ofReal_lt_top).ne))
  have hint := (norm_singularFracDrift_le_supNorm_holder hβ₀ hβ₁
    (by linarith : 1 - β < 1 - β + β / 2) hu_sup_lt hu_hold1 v).1
  set g : V → ℝ := fun a ↦ -(dirDriftKernel β v a * (u v - u (v - a)))
  have hg_int : Integrable g volume :=
    (((innerSL ℝ v).integrable_comp hint).neg).congr (Filter.Eventually.of_forall fun a ↦ by
      simp only [g, Pi.neg_apply, innerSL_apply_apply, fracDriftIntegrand_def,
        real_inner_smul_right, real_inner_comm v a, dirDriftKernel]; ring)
  have hneg_int : Integrable (fun a ↦ g a + g (-a)) volume := hg_int.add hg_int.comp_neg
  have hg_symm : ∫ a : V, g (-a) = ∫ a : V, g a := integral_neg_eq_self g volume
  have hnonneg : ∀ a : V, 0 ≤ g a + g (-a) := fun a ↦ by
    have hsum_eq : g a + g (-a) =
        (⟪a, v⟫ / ‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β)) * (u (v - a) - u (v + a)) := by
      simp only [g, dirDriftKernel, inner_neg_left, norm_neg, sub_neg_eq_add]; ring
    rw [hsum_eq]
    have hsq_diff : ‖v + a‖ ^ 2 - ‖v - a‖ ^ 2 = 4 * ⟪a, v⟫ := by
      rw [norm_add_sq_real, norm_sub_sq_real, real_inner_comm v a]; ring
    rcases le_or_gt 0 ⟪a, v⟫ with hpos | hneg
    · exact mul_nonneg (div_nonneg hpos (by positivity))
        (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
    · exact mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonpos_of_nonneg hneg.le (by positivity))
        (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith)))
  have hsum_pos : 0 < ∫ a : V, (g a + g (-a)) := by
    set B : Set V := ball v (‖v‖ / 2)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have h0notB : ∀ a ∈ B, a ≠ 0 := fun a ha h0 ↦ by
      rw [h0, mem_ball, dist_zero_left] at ha; linarith
    have hcontB : ContinuousOn (fun a : V ↦ g a + g (-a)) B := by
      have hk_cont : ContinuousOn (dirDriftKernel β v) B :=
        (continuous_id.inner continuous_const).continuousOn.div
          (continuous_norm.continuousOn.rpow_const fun a ha ↦
            Or.inl (norm_ne_zero_iff.mpr (h0notB a ha)))
          fun a ha ↦ (Real.rpow_pos_of_pos (norm_pos_iff.mpr (h0notB a ha)) _).ne'
      have hu_diff_cont : Continuous (fun a : V ↦ u (v - a) - u (v + a)) :=
        (hu_c2.continuous.comp (continuous_const.sub continuous_id)).sub
          (hu_c2.continuous.comp (continuous_const.add continuous_id))
      exact (hk_cont.mul hu_diff_cont.continuousOn).congr fun a _ ↦ by
        simp only [Pi.mul_apply, g, dirDriftKernel, inner_neg_left, norm_neg, sub_neg_eq_add]; ring
    have hv_val : 0 < g v + g (-v) := by
      have h1 : g v + g (-v) =
          (‖v‖ ^ 2 / ‖v‖ ^ ((finrank ℝ V : ℝ) + 2 - β)) * (1 - Real.exp (-‖v + v‖ ^ 2)) := by
        simp only [g, dirDriftKernel, inner_neg_left, norm_neg, sub_neg_eq_add,
          real_inner_self_eq_norm_sq, u, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, neg_zero, Real.exp_zero]; ring
      rw [h1]
      have h2v_pos : 0 < ‖v + v‖ := by
        rw [← two_smul ℝ v, norm_smul, Real.norm_of_nonneg two_pos.le]
        exact mul_pos two_pos hv_pos
      have hexp_lt : Real.exp (-‖v + v‖ ^ 2) < 1 :=
        Real.exp_lt_one_iff.mpr (neg_neg_of_pos (sq_pos_of_pos h2v_pos))
      exact mul_pos (div_pos (sq_pos_of_pos hv_pos) (Real.rpow_pos_of_pos hv_pos _)) (by linarith)
    have hU_open : IsOpen (B ∩ (fun a ↦ g a + g (-a)) ⁻¹' Ioi 0) :=
      hcontB.isOpen_inter_preimage isOpen_ball isOpen_Ioi
    have hU_pos : 0 < volume (Function.support (fun a ↦ g a + g (-a)) ∩ B) :=
      lt_of_lt_of_le (hU_open.measure_pos volume ⟨v, mem_ball_self (half_pos hv_pos), hv_val⟩)
        (measure_mono fun _ ⟨haB, ha0⟩ ↦ ⟨ne_of_gt (mem_Ioi.mp ha0), haB⟩)
    exact lt_of_lt_of_le ((setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall hnonneg) hneg_int.integrableOn).mpr hU_pos)
      (setIntegral_le_integral hneg_int (Filter.Eventually.of_forall hnonneg))
  have hc_pos : 0 < fracDriftConst (finrank ℝ V) β :=
    fracDriftConst_pos Module.finrank_pos hβ₀ hβ₁
  have hinner_neg : ⟪singularFracDrift β u v, v⟫ < 0 := by
    rw [inner_singularFracDrift_eq_directionalFracDrift v hint, directionalFracDrift_apply,
      smul_eq_mul]
    have h2int : ∫ a : V, (⟪a, v⟫ / ‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β)) • (u v - u (v - a)) =
        -(∫ a : V, g a) := by
      rw [← integral_neg]; refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
      simp [g, dirDriftKernel]
    rw [h2int]
    have h2g : 2 * ∫ a : V, g a = ∫ a : V, (g a + g (-a)) := by
      rw [integral_add hg_int hg_int.comp_neg, hg_symm]; ring
    nlinarith
  intro h0; rw [h0, inner_zero_left] at hinner_neg; exact lt_irrefl _ hinner_neg

/-- **Endpoint $\beta \ge 1$ sharpness witness:** for any nontrivial finite-dimensional inner
product space $V$ and any $\beta \ge 1$, a compactly supported function $u$ nonzero at $v$
fails to have an integrable fractional drift integrand at $v$. -/
theorem not_integrable_fracDriftIntegrand_of_one_le [Nontrivial V] {β : ℝ} (hβ : 1 ≤ β)
    {u : V → ℝ} (hsupp : HasCompactSupport u) {v : V} (hv : u v ≠ 0) :
    ¬ Integrable (fracDriftIntegrand β u v) volume := by
  intro hint
  obtain ⟨R₀, hR₀⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : V)
  set R : ℝ := max R₀ 1 + ‖v‖ + 1
  have hR_pos : 0 < R := by
    have : 1 ≤ max R₀ 1 := le_max_right _ _
    have : 0 ≤ ‖v‖ := norm_nonneg v
    linarith
  have hR_ge1 : 1 ≤ R := by
    have : 1 ≤ max R₀ 1 := le_max_right _ _
    have : 0 ≤ ‖v‖ := norm_nonneg v
    linarith
  have hnorm_on : IntegrableOn (fun a : V ↦ ‖fracDriftIntegrand β u v a‖) (closedBall (0 : V) R)ᶜ
      volume := hint.norm.integrableOn
  have hge_on : IntegrableOn (fun a : V ↦ |u v| * ‖a‖ ^ (-(finrank ℝ V : ℝ)))
      (closedBall (0 : V) R)ᶜ volume := by
    refine hnorm_on.mono' (Measurable.aestronglyMeasurable
      (measurable_const.mul (continuous_norm.measurable.pow_const _))) ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with a ha
    have ha_gt : R < ‖a‖ := by simpa [mem_compl_iff, mem_closedBall, dist_zero_right] using ha
    have ha_gt1 : 1 ≤ ‖a‖ := le_trans hR_ge1 ha_gt.le
    have ha_pos : 0 < ‖a‖ := lt_of_lt_of_le hR_pos ha_gt.le
    have hva_not : v - a ∉ tsupport u := fun hmem ↦ by
      have h1 : ‖v - a‖ ≤ R₀ := by simpa [mem_closedBall, dist_zero_right] using hR₀ hmem
      have h2 := norm_sub_norm_le a v; rw [norm_sub_rev] at h2
      have h3 : R₀ ≤ max R₀ 1 := le_max_left _ _; dsimp [R] at ha_gt; linarith
    have huva0 : u (v - a) = 0 := image_eq_zero_of_notMem_tsupport hva_not
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg a) _)),
      fracDriftIntegrand_def, huva0, sub_zero, norm_smul, Real.norm_eq_abs, abs_div,
      abs_of_pos (Real.rpow_pos_of_pos ha_pos _), div_mul_eq_mul_div, mul_div_assoc]
    have hrpow_eq : ‖a‖ / ‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β) =
        ‖a‖ ^ (-((finrank ℝ V : ℝ) + 1 - β)) := by
      nth_rw 1 [← Real.rpow_one ‖a‖]; rw [← Real.rpow_sub ha_pos]; congr 1; ring
    rw [hrpow_eq]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ha_gt1 (by linarith)) (abs_nonneg _)
  have hrpow_on : IntegrableOn (fun a : V ↦ ‖a‖ ^ (-(finrank ℝ V : ℝ)))
      (closedBall (0 : V) R)ᶜ volume := by
    refine IntegrableOn.congr_fun (hge_on.const_mul |u v|⁻¹) (fun a _ ↦ ?_)
      measurableSet_closedBall.compl
    rw [← mul_assoc, inv_mul_cancel₀ (abs_pos.mpr hv).ne', one_mul]
  have hnot := (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := V) (mu := volume)
    hR_pos (s := -(finrank ℝ V : ℝ))).mp hrpow_on
  exact lt_irrefl _ hnot

end ConcreteWitnesses

end FractionalKineticKernel
