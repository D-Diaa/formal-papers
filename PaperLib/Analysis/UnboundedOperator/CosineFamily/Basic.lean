/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.CosineFamily.Propagators

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.ODE.Gronwall

/-!
# Mild Wave Cauchy Problem and Laplace Transform Representation

This module develops the well-posedness of the abstract second-order mild wave Cauchy problem
and the Bochner Laplace transform representation for upper-semibounded self-adjoint operators
`A : H →ₗ.[ℂ] H` on a complex Hilbert space `H` (building on `CosineFamily.Symbols` and
`CosineFamily.Propagators`):

1. **Mild wave solutions (`LinearPMap.IsMildWaveSol`)**:
   existence via `t ↦ Cos_A(t) u₀ + Sin_A(t) v₀` (`LinearPMap.isMildWaveSol_cos_add_sin`),
   Grönwall uniqueness via bounded spectral cutoffs `P_A([-R, μ])`
   (`LinearPMap.IsMildWaveSol.eq_cos_add_sin`), and unique existence on `[0, ∞)`
   (`LinearPMap.existsUnique_isMildWaveSol`).
2. **Laplace transform representation**:
   exponential Bochner integrability on `(0, ∞)` for `λ > max μ 0`
   (`LinearPMap.integrableOn_exp_neg_sqrt_mul_cosPropagator`,
   `LinearPMap.integrableOn_exp_neg_sqrt_mul_sinPropagator`) and exact resolvent formulas
   `∫₀^∞ e^{-√λ t} Cos_A(t) g dt = √λ A.resolvent λ g` and
   `∫₀^∞ e^{-√λ t} Sin_A(t) g dt = A.resolvent λ g`.

## Main declarations

* `LinearPMap.IsMildWaveSol`, `LinearPMap.isMildWaveSol_def`, `LinearPMap.isMildWaveSol_iff`,
  `LinearPMap.isMildWaveSol_cos_add_sin`, `LinearPMap.IsMildWaveSol.eq_cos_add_sin`,
  `LinearPMap.existsUnique_isMildWaveSol`.
* `LinearPMap.integrableOn_exp_neg_sqrt_mul_cosPropagator`,
  `LinearPMap.integrableOn_exp_neg_sqrt_mul_sinPropagator`,
  `LinearPMap.integral_exp_neg_sqrt_mul_cosPropagator`,
  `LinearPMap.integral_exp_neg_sqrt_mul_sinPropagator`.
-/

public section

noncomputable section

open Complex MeasureTheory Filter Set Topology TauCeti
open scoped InnerProductSpace LinearPMap ENNReal Interval

namespace LinearPMap

section MildAndLaplace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma real_cosh_le_exp_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.cosh x ≤ Real.exp x := by
  rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr (by linarith : -x ≤ x)]

/-- A function `u : ℝ → H` is a **mild wave solution** for `A` with initial data `(u₀, v₀)` if
`u` is continuous on `[0, ∞)` and for every `t ≥ 0`, `∫₀ᵗ (t - s) • u(s) ds ∈ A.domain` with
`u(t) = u₀ + t • v₀ + A (∫₀ᵗ (t - s) • u(s) ds)`. -/
def IsMildWaveSol (A : H →ₗ.[ℂ] H) (u₀ v₀ : H) (u : ℝ → H) : Prop :=
  ContinuousOn u (Set.Ici 0) ∧
    ∀ t : ℝ, 0 ≤ t →
      ∃ hdom : (∫ s in (0 : ℝ)..t, (t - s) • u s) ∈ A.domain,
        u t = u₀ + t • v₀ + A ⟨∫ s in (0 : ℝ)..t, (t - s) • u s, hdom⟩

omit [CompleteSpace H] in
theorem isMildWaveSol_def (A : H →ₗ.[ℂ] H) (u₀ v₀ : H) (u : ℝ → H) :
    A.IsMildWaveSol u₀ v₀ u ↔
      ContinuousOn u (Set.Ici 0) ∧
        ∀ t : ℝ, 0 ≤ t →
          ∃ hdom : (∫ s in (0 : ℝ)..t, (t - s) • u s) ∈ A.domain,
            u t = u₀ + t • v₀ + A ⟨∫ s in (0 : ℝ)..t, (t - s) • u s, hdom⟩ :=
  Iff.rfl

omit [CompleteSpace H] in
@[simp]
theorem isMildWaveSol_iff (A : H →ₗ.[ℂ] H) (u₀ v₀ : H) (u : ℝ → H) :
    A.IsMildWaveSol u₀ v₀ u ↔
      ContinuousOn u (Set.Ici 0) ∧
        ∀ t : ℝ, 0 ≤ t →
          ∃ hdom : (∫ s in (0 : ℝ)..t, (t - s) • u s) ∈ A.domain,
            u t = u₀ + t • v₀ + A ⟨∫ s in (0 : ℝ)..t, (t - s) • u s, hdom⟩ :=
  Iff.rfl

private lemma resolvent_neg_I_mild_eq {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A}
    {μ t : ℝ} (hμ : A.HasUpperBound μ) (ht : 0 ≤ t)
    (G : ℝ → BoundedBorelFunction ℝ)
    (hG_meas : Measurable (Function.uncurry fun s r : ℝ ↦ G s r))
    (hG_cont : ∀ x : H, Continuous (fun s ↦ (A.realSpectralPVM hA).integral (G s) x))
    {M : ℝ} (hM : 0 ≤ M) (hG_bd : ∀ s ∈ Set.Ioc 0 t, ∀ r : ℝ, ‖G s r‖ ≤ M)
    (W_sym : BoundedBorelFunction ℝ)
    (hmild_r : ∀ r ≤ μ, (r : ℂ) * ∫ s in (0 : ℝ)..t, ((t - s : ℝ) : ℂ) * G s r = W_sym r)
    (x : H) :
    let P := A.realSpectralPVM hA
    let I_vec := ∫ s in (0 : ℝ)..t, (t - s) • P.integral (G s) x
    A.resolvent (-Complex.I) ((-Complex.I) • I_vec - P.integral W_sym x) = I_vec := by
  intro P I_vec
  have h_negI : (-Complex.I).im ≠ 0 := by simp
  let rNegI := TauCeti.ProjValMeasure.resolventSymbol (-Complex.I) h_negI
  have hRes : A.resolvent (-Complex.I) = P.integral rNegI :=
    resolvent_eq_integral_realSpectralPVM hA h_negI
  have hG_op_bd (s : ℝ) (hs : s ∈ Set.Ioc 0 t) : ‖P.integral (G s)‖ ≤ M :=
    P.norm_integral_le hM (hG_bd s hs)
  let F : ℝ → H →L[ℂ] H := fun s ↦
    ((-Complex.I) * ((t - s : ℝ) : ℂ)) • (A.resolvent (-Complex.I) ∘L P.integral (G s))
  have hF_cont (z : H) : Continuous (fun s ↦ F s z) := by
    have hc1 : Continuous (fun s : ℝ ↦ (-Complex.I) * ((t - s : ℝ) : ℂ)) :=
      continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id))
    exact hc1.smul ((A.resolvent (-Complex.I)).continuous.comp (hG_cont z))
  let I_lm : H →ₗ[ℂ] H :=
    { toFun := fun z ↦ ∫ s in (0 : ℝ)..t, (t - s) • P.integral (G s) z
      map_add' := fun z₁ z₂ ↦ by
        simp_rw [ContinuousLinearMap.map_add, smul_add]
        exact intervalIntegral.integral_add
          (((continuous_const.sub continuous_id).smul (hG_cont z₁)).intervalIntegrable 0 t)
          (((continuous_const.sub continuous_id).smul (hG_cont z₂)).intervalIntegrable 0 t)
      map_smul' := fun c z ↦ by
        simp_rw [ContinuousLinearMap.map_smul, smul_comm (_ : ℝ) c, RingHom.id_apply]
        exact intervalIntegral.integral_smul c _ }
  let I_op : H →L[ℂ] H := I_lm.mkContinuous (t * (t * M)) fun z ↦ by
    change ‖∫ s in (0 : ℝ)..t, (t - s) • P.integral (G s) z‖ ≤ t * (t * M) * ‖z‖
    rw [intervalIntegral.integral_of_le ht]
    calc ‖∫ s in Set.Ioc 0 t, (t - s) • P.integral (G s) z‖
        ≤ ∫ s in Set.Ioc 0 t, ‖(t - s) • P.integral (G s) z‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Set.Ioc 0 t, (t * M * ‖z‖) := by
          refine setIntegral_mono_on ?_
            (integrableOn_const (μ := volume) (hs := measure_Ioc_lt_top.ne))
            measurableSet_Ioc fun s hs ↦ ?_
          · exact (((continuous_const.sub continuous_id).smul
              (hG_cont z)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).norm
          · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
            have hz := ((P.integral (G s)).le_opNorm z).trans
              (mul_le_mul_of_nonneg_right (hG_op_bd s hs) (norm_nonneg z))
            calc (t - s) * ‖P.integral (G s) z‖ ≤ t * (M * ‖z‖) :=
                  mul_le_mul (sub_le_self t hs.1.le) hz (norm_nonneg _) ht
              _ = t * M * ‖z‖ := by ring
      _ = t * (t * M) * ‖z‖ := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal ht]; ring
  let T : H →L[ℂ] H := A.resolvent (-Complex.I) ∘L P.integral W_sym + I_op
  have hEq : ∫ s in (0 : ℝ)..t, F s x = T x := by
    refine clm_eq_of_intervalIntegral_diag_eq ht F hF_cont
      (M := t * ‖A.resolvent (-Complex.I)‖ * M) (fun s hs ↦ by
        simp only [F, norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.2)]
        have hcomp := (ContinuousLinearMap.opNorm_comp_le (A.resolvent (-Complex.I))
          (P.integral (G s))).trans (mul_le_mul_of_nonneg_left (hG_op_bd s hs) (norm_nonneg _))
        calc (t - s) * ‖A.resolvent (-Complex.I) ∘L P.integral (G s)‖
            ≤ t * (‖A.resolvent (-Complex.I)‖ * M) :=
              mul_le_mul (sub_le_self t hs.1.le) hcomp (norm_nonneg _) ht
          _ = t * ‖A.resolvent (-Complex.I)‖ * M := by ring)
      T (fun v ↦ ?_) x
    have hF_eval (s : ℝ) :
        F s = P.integral (((-Complex.I) * ((t - s : ℝ) : ℂ)) • (rNegI * G s)) := by
      dsimp only [F]
      rw [hRes, ← ContinuousLinearMap.mul_def, ← map_mul P.integral, ← _root_.map_smul P.integral]
    simp_rw [hF_eval, ← P.integral_diag_eq_inner_integral]
    rw [intervalIntegral.integral_of_le ht]
    have hprod_int : Integrable (Function.uncurry fun s r : ℝ ↦ ((t - s : ℝ) : ℂ) * G s r)
        ((volume.restrict (Set.Ioc 0 t)).prod (P.diag v)) :=
      integrable_diag_Ioc_swap P v (fun s r ↦ ((t - s : ℝ) : ℂ) * G s r)
        ((Complex.continuous_ofReal.measurable.comp (measurable_const.sub measurable_fst)).mul
          hG_meas)
        (M := t * M) fun s hs r ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.2)]
          exact mul_le_mul (sub_le_self t hs.1.le) (hG_bd s hs r) (norm_nonneg _) ht
    have hprod_left : Integrable (fun r : ℝ ↦ ∫ s in Set.Ioc 0 t,
        ((t - s : ℝ) : ℂ) * G s r) (P.diag v) := hprod_int.integral_prod_right
    have hmeas_F : Measurable (Function.uncurry fun s r : ℝ ↦
        (((-Complex.I) * ((t - s : ℝ) : ℂ)) • (rNegI * G s)) r) := by
      change Measurable (fun p : ℝ × ℝ ↦
        (-Complex.I * ((t - p.1 : ℝ) : ℂ)) * (rNegI p.2 * G p.1 p.2))
      exact (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
        (measurable_const.sub measurable_fst))).mul
        ((rNegI.measurable.comp measurable_snd).mul hG_meas)
    have hbd_F : ∀ s ∈ Set.Ioc 0 t, ∀ r : ℝ,
        ‖(((-Complex.I) * ((t - s : ℝ) : ℂ)) • (rNegI * G s)) r‖ ≤ t * M := fun s hs r ↦ by
      simp only [BoundedBorelFunction.smul_apply, BoundedBorelFunction.mul_apply, norm_mul,
        norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hs.2)]
      have hrN : ‖rNegI r‖ ≤ 1 := by
        dsimp only [rNegI]
        rw [TauCeti.ProjValMeasure.resolventSymbol_apply (-Complex.I) h_negI r, norm_inv]
        refine inv_le_one_of_one_le₀ ?_
        have h1 : (1 : ℝ) ≤ |(-Complex.I - (r : ℂ)).im| := by simp
        exact h1.trans (Complex.abs_im_le_norm _)
      calc (t - s) * (‖rNegI r‖ * ‖G s r‖)
          ≤ t * (1 * M) := mul_le_mul (sub_le_self t hs.1.le)
            (mul_le_mul hrN (hG_bd s hs r) (norm_nonneg _) zero_le_one) (by positivity) ht
        _ = t * M := by ring
    rw [integral_integral_swap (integrable_diag_Ioc_swap P v _ hmeas_F hbd_F)]
    have hT_rhs : ⟪v, T v⟫_ℂ = ⟪v, A.resolvent (-Complex.I) (P.integral W_sym v)⟫_ℂ +
        ⟪v, I_op v⟫_ℂ := by
      simp only [T, _root_.add_apply, ContinuousLinearMap.comp_apply, inner_add_right]
    rw [hT_rhs]
    have h_part1 : ⟪v, A.resolvent (-Complex.I) (P.integral W_sym v)⟫_ℂ =
        ∫ r : ℝ, (rNegI * W_sym) r ∂(P.diag v) := by
      rw [hRes, ← mul_apply_eq_comp, ← map_mul P.integral,
        ← P.integral_diag_eq_inner_integral]
    have h_part2 : ⟪v, I_op v⟫_ℂ =
        ∫ r : ℝ, (∫ s in Set.Ioc 0 t, ((t - s : ℝ) : ℂ) * G s r) ∂(P.diag v) := by
      change ⟪v, ∫ s in (0 : ℝ)..t, (t - s) • P.integral (G s) v⟫_ℂ = _
      have hint_v : IntervalIntegrable (fun s ↦ (t - s) • P.integral (G s) v) volume 0 t :=
        ((continuous_const.sub continuous_id).smul (hG_cont v)).intervalIntegrable 0 t
      have hcomm := (innerSL ℂ v).intervalIntegral_comp_comm hint_v
      rw [show ⟪v, ∫ s in (0 : ℝ)..t, (t - s) • P.integral (G s) v⟫_ℂ =
        (innerSL ℂ v) (∫ s in (0 : ℝ)..t, (t - s) • P.integral (G s) v) from rfl, ← hcomm]
      simp only [innerSL_apply_apply]
      rw [intervalIntegral.integral_of_le ht]
      have h_in (s : ℝ) : ⟪v, (t - s) • P.integral (G s) v⟫_ℂ =
          ∫ r : ℝ, ((t - s : ℝ) : ℂ) * G s r ∂(P.diag v) := by
        rw [← Complex.coe_smul, inner_smul_right, ← P.integral_diag_eq_inner_integral,
          ← integral_const_mul]
      simp_rw [h_in]; exact integral_integral_swap hprod_int
    rw [h_part1, h_part2, ← integral_add ((rNegI * W_sym).integrable _) hprod_left]
    refine integral_congr_ae ?_
    filter_upwards [P.ae_diag_of_ae v (hA.realSpectralPVM_ae_le_of_hasUpperBound hμ)] with r hr
    rw [BoundedBorelFunction.mul_apply]
    have hLHS_r : (∫ s in Set.Ioc 0 t,
        (((-Complex.I) * ((t - s : ℝ) : ℂ)) • (rNegI * G s)) r) =
        (-Complex.I) * rNegI r * ∫ s in Set.Ioc 0 t, ((t - s : ℝ) : ℂ) * G s r := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      simp only [BoundedBorelFunction.smul_apply, BoundedBorelFunction.mul_apply]; ring
    rw [hLHS_r, ← intervalIntegral.integral_of_le ht, ← hmild_r r hr]
    have hne : -Complex.I - (r : ℂ) ≠ 0 := fun h0 ↦ by simpa using congrArg Complex.im h0
    dsimp only [rNegI]
    rw [TauCeti.ProjValMeasure.resolventSymbol_apply (-Complex.I) h_negI r]
    let J : ℂ := ∫ s in (0 : ℝ)..t, ((t - s : ℝ) : ℂ) * G s r
    change (-Complex.I) * (-Complex.I - (r : ℂ))⁻¹ * J =
      (-Complex.I - (r : ℂ))⁻¹ * ((r : ℂ) * J) + J
    field_simp [hne]; ring
  have hLHS_eq : ∫ s in (0 : ℝ)..t, F s x = (-Complex.I) • A.resolvent (-Complex.I) I_vec := by
    have hcomp : (fun s ↦ F s x) = fun s ↦
        (-Complex.I) • (A.resolvent (-Complex.I) ((t - s) • P.integral (G s) x)) := by
      funext s
      simp only [F, _root_.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.map_smul_of_tower, ← Complex.coe_smul, smul_smul]
    have hint_f : IntervalIntegrable (fun s ↦ (t - s) • P.integral (G s) x) volume 0 t :=
      ((continuous_const.sub continuous_id).smul (hG_cont x)).intervalIntegrable 0 t
    rw [hcomp, intervalIntegral.integral_smul,
      (A.resolvent (-Complex.I)).intervalIntegral_comp_comm hint_f]
  have hT_x : T x = A.resolvent (-Complex.I) (P.integral W_sym x) + I_vec := rfl
  have hEq' : (-Complex.I) • A.resolvent (-Complex.I) I_vec =
      A.resolvent (-Complex.I) (P.integral W_sym x) + I_vec :=
    hLHS_eq.symm.trans (hEq.trans hT_x)
  rw [ContinuousLinearMap.map_sub, ContinuousLinearMap.map_smul]
  exact sub_eq_iff_eq_add'.mpr hEq'

/-- Existence of mild wave solutions: `t ↦ Cos_A(t) u₀ + Sin_A(t) v₀` is a mild wave solution
for `A` with initial data `(u₀, v₀)`. -/
theorem isMildWaveSol_cos_add_sin {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {μ : ℝ}
    (hμ : A.HasUpperBound μ) (u₀ v₀ : H) :
    A.IsMildWaveSol u₀ v₀ (fun t ↦ cosPropagator A hA hμ t u₀ + sinPropagator A hA hμ t v₀) := by
  refine ⟨(continuous_cosPropagator_apply hμ u₀).continuousOn.add
    (continuous_sinPropagator_apply hμ v₀).continuousOn, fun t ht ↦ ?_⟩
  let I₁ : H := ∫ s in (0 : ℝ)..t, (t - s) • cosPropagator A hA hμ s u₀
  let I₂ : H := ∫ s in (0 : ℝ)..t, (t - s) • sinPropagator A hA hμ s v₀
  have h1 : A.resolvent (-Complex.I) ((-Complex.I) • I₁ - (cosPropagator A hA hμ t u₀ - u₀)) =
      I₁ := by
    have heq := resolvent_neg_I_mild_eq (hA := hA) hμ ht (cosSymbol μ)
      (measurable_uncurry_cosSymbol μ) (continuous_cosPropagator_apply hμ)
      (M := Real.cosh (t * Real.sqrt (max μ 0))) (Real.cosh_pos _).le
      (fun s hs r ↦ (norm_cosSymbol_apply_le μ s r).trans (Real.cosh_le_cosh.mpr (by
        rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)),
          abs_of_nonneg (mul_nonneg ht (Real.sqrt_nonneg _)), abs_of_pos hs.1]
        exact mul_le_mul_of_nonneg_right hs.2 (Real.sqrt_nonneg _))))
      (cosSymbol μ t - 1) (fun r hr ↦ by
        rw [BoundedBorelFunction.sub_apply, BoundedBorelFunction.one_apply]
        exact integral_sub_mul_cosSymbol_apply hr t) u₀
    have hW1 : (A.realSpectralPVM hA).integral (cosSymbol μ t - 1) u₀ =
        cosPropagator A hA hμ t u₀ - u₀ := by
      rw [_root_.map_sub, map_one, _root_.sub_apply, one_apply_eq_self, cosPropagator_def]
    rw [← hW1]
    exact heq
  have h2 : A.resolvent (-Complex.I)
      ((-Complex.I) • I₂ - (sinPropagator A hA hμ t v₀ - t • v₀)) = I₂ := by
    have heq := resolvent_neg_I_mild_eq (hA := hA) hμ ht (sinSymbol μ)
      (measurable_uncurry_sinSymbol μ) (continuous_sinPropagator_apply hμ)
      (M := t * Real.cosh (t * Real.sqrt (max μ 0))) (mul_nonneg ht (Real.cosh_pos _).le)
      (fun s hs r ↦ (norm_sinSymbol_apply_le μ s r).trans (mul_le_mul
        (by rw [abs_of_pos hs.1]; exact hs.2)
        (Real.cosh_le_cosh.mpr (by
          rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)),
            abs_of_nonneg (mul_nonneg ht (Real.sqrt_nonneg _)), abs_of_pos hs.1]
          exact mul_le_mul_of_nonneg_right hs.2 (Real.sqrt_nonneg _)))
        (Real.cosh_pos _).le ht))
      (sinSymbol μ t - (t : ℂ) • 1) (fun r hr ↦ by
        rw [BoundedBorelFunction.sub_apply, BoundedBorelFunction.smul_apply,
          BoundedBorelFunction.one_apply, mul_one]
        exact integral_sub_mul_sinSymbol_apply hr t) v₀
    have hW2 : (A.realSpectralPVM hA).integral (sinSymbol μ t - (t : ℂ) • 1) v₀ =
        sinPropagator A hA hμ t v₀ - t • v₀ := by
      rw [_root_.map_sub, _root_.map_smul, map_one, _root_.sub_apply, _root_.smul_apply,
        one_apply_eq_self, Complex.coe_smul, sinPropagator_def]
    rw [← hW2]
    exact heq
  have hdom1 : I₁ ∈ A.domain := by
    rw [← h1]; exact resolvent_mem_domain hA.neg_I_mem_resolventSet _
  have hdom2 : I₂ ∈ A.domain := by
    rw [← h2]; exact resolvent_mem_domain hA.neg_I_mem_resolventSet _
  have hA1 : A ⟨I₁, hdom1⟩ = cosPropagator A hA hμ t u₀ - u₀ := by
    have hs := apply_resolvent hA.neg_I_mem_resolventSet
      ((-Complex.I) • I₁ - (cosPropagator A hA hμ t u₀ - u₀))
    have hsub : (⟨A.resolvent (-Complex.I)
        ((-Complex.I) • I₁ - (cosPropagator A hA hμ t u₀ - u₀)),
        resolvent_mem_domain hA.neg_I_mem_resolventSet _⟩ : A.domain) = ⟨I₁, hdom1⟩ :=
      Subtype.ext h1
    rw [hsub, h1] at hs; linear_combination (norm := module) hs
  have hA2 : A ⟨I₂, hdom2⟩ = sinPropagator A hA hμ t v₀ - t • v₀ := by
    have hs := apply_resolvent hA.neg_I_mem_resolventSet
      ((-Complex.I) • I₂ - (sinPropagator A hA hμ t v₀ - t • v₀))
    have hsub : (⟨A.resolvent (-Complex.I)
        ((-Complex.I) • I₂ - (sinPropagator A hA hμ t v₀ - t • v₀)),
        resolvent_mem_domain hA.neg_I_mem_resolventSet _⟩ : A.domain) = ⟨I₂, hdom2⟩ :=
      Subtype.ext h2
    rw [hsub, h2] at hs; linear_combination (norm := module) hs
  have hint1 : IntervalIntegrable (fun s ↦ (t - s) • cosPropagator A hA hμ s u₀) volume 0 t :=
    ((continuous_const.sub continuous_id).smul
      (continuous_cosPropagator_apply hμ u₀)).intervalIntegrable 0 t
  have hint2 : IntervalIntegrable (fun s ↦ (t - s) • sinPropagator A hA hμ s v₀) volume 0 t :=
    ((continuous_const.sub continuous_id).smul
      (continuous_sinPropagator_apply hμ v₀)).intervalIntegrable 0 t
  have hsplit : ∫ s in (0 : ℝ)..t,
      (t - s) • (cosPropagator A hA hμ s u₀ + sinPropagator A hA hμ s v₀) = I₁ + I₂ := by
    simp_rw [smul_add]; exact intervalIntegral.integral_add hint1 hint2
  have hdom : (∫ s in (0 : ℝ)..t,
      (t - s) • (cosPropagator A hA hμ s u₀ + sinPropagator A hA hμ s v₀)) ∈ A.domain := by
    rw [hsplit]; exact A.domain.add_mem hdom1 hdom2
  refine ⟨hdom, ?_⟩
  have heq_dom : (⟨∫ s in (0 : ℝ)..t,
      (t - s) • (cosPropagator A hA hμ s u₀ + sinPropagator A hA hμ s v₀), hdom⟩ : A.domain) =
      ⟨I₁, hdom1⟩ + ⟨I₂, hdom2⟩ := Subtype.ext hsplit
  rw [heq_dom, LinearPMap.map_add, hA1, hA2]
  module

private lemma norm_apply_spectralProj_Icc_le {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {R μ : ℝ} (x : A.domain) :
    let P := A.realSpectralPVM hA
    let Q := P.proj (Set.Icc (-R) μ) measurableSet_Icc
    ∃ hQx : Q (x : H) ∈ A.domain, ‖A ⟨Q (x : H), hQx⟩‖ ≤ max |R| |μ| * ‖Q (x : H)‖ := by
  intro P Q
  have hInt : A.Intertwines A Q :=
    (A.intertwines_iff_forall_commute_realSpectralPVM_proj hA Q).mpr fun B hB ↦ by
      rw [Commute, SemiconjBy, P.proj_mul_comm]
  have hQx : Q (x : H) ∈ A.domain := hInt.mem_domain x
  refine ⟨hQx, (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))).mp ?_⟩
  rw [norm_sq_apply_eq_integral_realSpectralPVM hA ⟨Q (x : H), hQx⟩, mul_pow]
  have hdiag : P.diag (Q (x : H)) = (P.diag (x : H)).restrict (Set.Icc (-R) μ) := by
    refine Measure.ext fun B hB ↦ ?_
    rw [← P.enorm_sq_proj_apply B hB, show P.proj B hB (Q (x : H)) =
        (P.proj B hB * Q) (x : H) from rfl,
      P.proj_inter B (Set.Icc (-R) μ) hB measurableSet_Icc, P.enorm_sq_proj_apply,
      Measure.restrict_apply hB]
  rw [hdiag]
  have hle : ∫ r : ℝ, r ^ 2 ∂((P.diag (x : H)).restrict (Set.Icc (-R) μ)) ≤
      ∫ _ : ℝ, (max |R| |μ|) ^ 2 ∂((P.diag (x : H)).restrict (Set.Icc (-R) μ)) := by
    refine integral_mono_ae ((continuous_pow 2).integrableOn_Icc (μ := P.diag (x : H)))
      (integrable_const _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    have hr_abs : |r| ≤ max |R| |μ| := abs_le.mpr
      ⟨by linarith [hr.1, neg_le_neg (le_trans (le_abs_self R) (le_max_left |R| |μ|))],
       hr.2.trans (le_trans (le_abs_self μ) (le_max_right |R| |μ|))⟩
    rw [← sq_abs r]; exact pow_le_pow_left₀ (abs_nonneg r) hr_abs 2
  refine hle.trans_eq ?_
  rw [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ,
    ← P.norm_sq_proj_apply (Set.Icc (-R) μ) measurableSet_Icc (x : H), mul_comm]

/-- **Uniqueness of mild wave solutions**: any mild wave solution for `A` with initial data
`(u₀, v₀)` coincides with `t ↦ Cos_A(t) u₀ + Sin_A(t) v₀` on `[0, ∞)`. -/
theorem IsMildWaveSol.eq_cos_add_sin {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {μ : ℝ}
    (hμ : A.HasUpperBound μ) {u₀ v₀ : H} {u : ℝ → H} (hu : A.IsMildWaveSol u₀ v₀ u)
    {t : ℝ} (ht : 0 ≤ t) :
    u t = cosPropagator A hA hμ t u₀ + sinPropagator A hA hμ t v₀ := by
  let u_sol : ℝ → H := fun s ↦ cosPropagator A hA hμ s u₀ + sinPropagator A hA hμ s v₀
  have hsol := isMildWaveSol_cos_add_sin hA hμ u₀ v₀
  let w : ℝ → H := fun s ↦ u s - u_sol s
  have hw_cont : ContinuousOn w (Set.Ici 0) := hu.1.sub hsol.1
  have hw_mild : ∀ s ≥ 0, ∃ hdom : (∫ r in (0 : ℝ)..s, (s - r) • w r) ∈ A.domain,
      w s = A ⟨∫ r in (0 : ℝ)..s, (s - r) • w r, hdom⟩ := fun s hs ↦ by
    obtain ⟨hd1, heq1⟩ := hu.2 s hs
    obtain ⟨hd2, heq2⟩ := hsol.2 s hs
    have hint1 : IntervalIntegrable (fun r ↦ (s - r) • u r) volume 0 s :=
      ((continuousOn_const.sub continuousOn_id).smul
        (hu.1.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc hs
    have hint2 : IntervalIntegrable (fun r ↦ (s - r) • u_sol r) volume 0 s :=
      ((continuousOn_const.sub continuousOn_id).smul
        (hsol.1.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc hs
    have hsplit : ∫ r in (0 : ℝ)..s, (s - r) • w r =
        (∫ r in (0 : ℝ)..s, (s - r) • u r) - ∫ r in (0 : ℝ)..s, (s - r) • u_sol r := by
      simp_rw [w, smul_sub]; exact intervalIntegral.integral_sub hint1 hint2
    have hdom : (∫ r in (0 : ℝ)..s, (s - r) • w r) ∈ A.domain := by
      rw [hsplit]; exact A.domain.sub_mem hd1 hd2
    refine ⟨hdom, ?_⟩
    have hsub_dom : (⟨∫ r in (0 : ℝ)..s, (s - r) • w r, hdom⟩ : A.domain) =
        ⟨_, hd1⟩ - ⟨_, hd2⟩ := Subtype.ext hsplit
    rw [hsub_dom, LinearPMap.map_sub]
    change u s - u_sol s = A ⟨_, hd1⟩ - A ⟨_, hd2⟩
    change u_sol s = _ at heq2
    rw [heq1, heq2]; module
  let P := A.realSpectralPVM hA
  have hQ_zero (n : ℕ) : P.proj (Set.Icc (-(n : ℝ)) μ) measurableSet_Icc (w t) = 0 := by
    let Q := P.proj (Set.Icc (-(n : ℝ)) μ) measurableSet_Icc
    let C : ℝ := max |(n : ℝ)| |μ|
    have hQ_le (s : ℝ) (hs : s ∈ Set.Icc 0 t) :
        ‖Q (w s)‖ ≤ 0 + (C * t) * ∫ r in (0 : ℝ)..s, ‖Q (w r)‖ := by
      rw [zero_add]
      obtain ⟨hdom, hw_eq⟩ := hw_mild s hs.1
      have hInt : A.Intertwines A Q :=
        (A.intertwines_iff_forall_commute_realSpectralPVM_proj hA Q).mpr fun B hB ↦ by
          rw [Commute, SemiconjBy, P.proj_mul_comm]
      obtain ⟨hQx, hAx_le⟩ := norm_apply_spectralProj_Icc_le hA (R := (n : ℝ))
        ⟨∫ r in (0 : ℝ)..s, (s - r) • w r, hdom⟩
      have hcomm_A : Q (w s) = A ⟨Q (∫ r in (0 : ℝ)..s, (s - r) • w r), hQx⟩ := by
        rw [hw_eq, hInt.apply_eq ⟨_, hdom⟩]
      rw [hcomm_A]
      refine hAx_le.trans ?_
      have hint_w : IntervalIntegrable (fun r ↦ (s - r) • w r) volume 0 s :=
        ((continuousOn_const.sub continuousOn_id).smul
          (hw_cont.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc hs.1
      have hQ_int : Q (∫ r in (0 : ℝ)..s, (s - r) • w r) =
          ∫ r in (0 : ℝ)..s, (s - r) • Q (w r) := by
        rw [← Q.intervalIntegral_comp_comm hint_w]
        exact intervalIntegral.integral_congr fun r _ ↦
          ContinuousLinearMap.map_smul_of_tower Q (s - r) (w r)
      rw [hQ_int]
      have hnorm_int : ‖∫ r in (0 : ℝ)..s, (s - r) • Q (w r)‖ ≤
          t * ∫ r in (0 : ℝ)..s, ‖Q (w r)‖ := by
        calc ‖∫ r in (0 : ℝ)..s, (s - r) • Q (w r)‖
            ≤ ∫ r in (0 : ℝ)..s, ‖(s - r) • Q (w r)‖ :=
                intervalIntegral.norm_integral_le_integral_norm hs.1
          _ ≤ ∫ r in (0 : ℝ)..s, t * ‖Q (w r)‖ := by
              refine intervalIntegral.integral_mono_on hs.1 ?_ ?_ fun r hr ↦ ?_
              · exact (((continuousOn_const.sub continuousOn_id).smul
                  (Q.continuous.comp_continuousOn
                    (hw_cont.mono Icc_subset_Ici_self))).norm).intervalIntegrable_of_Icc hs.1
              · exact ((Q.continuous.comp_continuousOn
                  (hw_cont.mono Icc_subset_Ici_self)).norm.const_mul t).intervalIntegrable_of_Icc
                  hs.1
              · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hr.2)]
                exact mul_le_mul_of_nonneg_right (by linarith [hr.1, hs.2]) (norm_nonneg _)
          _ = t * ∫ r in (0 : ℝ)..s, ‖Q (w r)‖ := intervalIntegral.integral_const_mul _ _
      calc C * ‖∫ r in (0 : ℝ)..s, (s - r) • Q (w r)‖
          ≤ C * (t * ∫ r in (0 : ℝ)..s, ‖Q (w r)‖) := mul_le_mul_of_nonneg_left hnorm_int
            (by positivity)
        _ = (C * t) * ∫ r in (0 : ℝ)..s, ‖Q (w r)‖ := by ring
    have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral
      ((Q.continuous.comp_continuousOn (hw_cont.mono Icc_subset_Ici_self)).norm)
      (by positivity) hQ_le t ⟨ht, le_rfl⟩
    rw [zero_mul] at hgron
    exact norm_eq_zero.mp (le_antisymm hgron (norm_nonneg _))
  have hlim : Tendsto (fun n : ℕ ↦ P.proj (Set.Icc (-(n : ℝ)) μ) measurableSet_Icc (w t))
      atTop (𝓝 (w t)) := by
    simp_rw [← P.integral_indicator measurableSet_Icc]
    have h_dom := P.tendsto_integral_apply_filter_of_dominated_convergence (l := atTop) (M := 1)
      (F := fun n : ℕ ↦ BoundedBorelFunction.indicator (Set.Icc (-(n : ℝ)) μ) measurableSet_Icc 1)
      (f := 1)
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun r ↦ by
        rw [BoundedBorelFunction.indicator_apply]
        by_cases hr : r ∈ Set.Icc (-(n : ℝ)) μ <;> simp [hr])
      (hA.realSpectralPVM_ae_le_of_hasUpperBound hμ |>.mono fun r hr ↦ by
        obtain ⟨N, hN⟩ := exists_nat_ge (-r)
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
        have hmem : r ∈ Set.Icc (-(n : ℝ)) μ :=
          ⟨by linarith [hN.trans (Nat.cast_le.mpr hn : (N : ℝ) ≤ n)], hr⟩
        simp [BoundedBorelFunction.indicator_apply, hmem]) (w t)
    simpa only [map_one, one_apply_eq_self] using h_dom
  have hlim0 : Tendsto (fun n : ℕ ↦ P.proj (Set.Icc (-(n : ℝ)) μ) measurableSet_Icc (w t))
      atTop (𝓝 0) := by simp_rw [hQ_zero]; exact tendsto_const_nhds
  exact sub_eq_zero.mp (tendsto_nhds_unique hlim hlim0)

/-- Existence and uniqueness on `[0, ∞)` of mild wave solutions for upper-semibounded self-adjoint
operators. -/
theorem existsUnique_isMildWaveSol {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {μ : ℝ}
    (hμ : A.HasUpperBound μ) (u₀ v₀ : H) :
    ∃ u : ℝ → H, A.IsMildWaveSol u₀ v₀ u ∧
      ∀ w : ℝ → H, A.IsMildWaveSol u₀ v₀ w → ∀ t ≥ 0, w t = u t :=
  ⟨fun t ↦ cosPropagator A hA hμ t u₀ + sinPropagator A hA hμ t v₀,
    isMildWaveSol_cos_add_sin hA hμ u₀ v₀,
    fun _ hw _ ht ↦ hw.eq_cos_add_sin hA hμ ht⟩

private def realResolventSymbol (μ lam : ℝ) (hlam : μ < lam) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction
    (fun r : ℝ ↦ if μ < r then 0 else ((lam - r : ℝ) : ℂ)⁻¹)
    (measurable_const.ite measurableSet_Ioi
      ((Complex.continuous_ofReal.measurable.comp
        (measurable_const.sub measurable_id)).inv))
    ⟨(lam - μ)⁻¹, inv_nonneg.mpr (sub_pos.mpr hlam).le, fun r ↦ by
      split_ifs with hr
      · rw [norm_zero]; exact inv_nonneg.mpr (sub_pos.mpr hlam).le
      · push Not at hr
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr (hr.trans_lt hlam)).le]
        exact inv_anti₀ (sub_pos.mpr hlam) (by linarith)⟩

private lemma realResolventSymbol_apply {μ lam : ℝ} (hlam : μ < lam) (r : ℝ) :
    realResolventSymbol μ lam hlam r = if μ < r then 0 else ((lam - r : ℝ) : ℂ)⁻¹ :=
  BoundedBorelFunction.ofFunction_apply ..

private lemma resolvent_ofReal_eq_integral_realSpectralPVM {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {μ lam : ℝ} (hμ : A.HasUpperBound μ) (hlam : μ < lam) :
    A.resolvent (lam : ℂ) = (A.realSpectralPVM hA).integral (realResolventSymbol μ lam hlam) := by
  let P := A.realSpectralPVM hA
  let R := P.integral (realResolventSymbol μ lam hlam)
  have h_negI : (-Complex.I).im ≠ 0 := by simp
  let rNegI := TauCeti.ProjValMeasure.resolventSymbol (-Complex.I) h_negI
  have hfactor : A.resolvent (-Complex.I) * (1 + (-Complex.I - (lam : ℂ)) • R) = R := by
    rw [resolvent_eq_integral_realSpectralPVM hA h_negI]
    change P.integral rNegI * (1 + (-Complex.I - (lam : ℂ)) •
        P.integral (realResolventSymbol μ lam hlam)) = R
    rw [← _root_.map_smul P.integral, ← map_one P.integral, ← _root_.map_add P.integral,
      ← map_mul P.integral]
    refine P.integral_congr_ae ?_
    filter_upwards [hA.realSpectralPVM_ae_le_of_hasUpperBound hμ] with r hr
    have h1 : -Complex.I - (r : ℂ) ≠ 0 := fun h0 ↦ by simpa using congrArg Complex.im h0
    have h2 : (lam : ℂ) - (r : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr (hr.trans_lt hlam)).ne'
    dsimp only [rNegI]
    simp only [BoundedBorelFunction.mul_apply, BoundedBorelFunction.add_apply,
      BoundedBorelFunction.one_apply, BoundedBorelFunction.smul_apply,
      realResolventSymbol_apply, not_lt.mpr hr, ↓reduceIte, Complex.ofReal_sub,
      TauCeti.ProjValMeasure.resolventSymbol_apply (-Complex.I) h_negI r]
    field_simp [h1, h2]; ring
  ext y
  set w : H := y + (-Complex.I - (lam : ℂ)) • R y
  have hRy : R y = A.resolvent (-Complex.I) w := by
    simpa only [w, mul_apply_eq_comp, _root_.add_apply,
      _root_.smul_apply, one_apply_eq_self] using
      (congrArg (fun T : H →L[ℂ] H ↦ T y) hfactor).symm
  have hdom : R y ∈ A.domain := hRy ▸ resolvent_mem_domain hA.neg_I_mem_resolventSet w
  have hAy : A ⟨R y, hdom⟩ = (lam : ℂ) • R y - y := by
    have hs := apply_resolvent hA.neg_I_mem_resolventSet w
    have hsub : (⟨A.resolvent (-Complex.I) w,
        resolvent_mem_domain hA.neg_I_mem_resolventSet w⟩ : A.domain) = ⟨R y, hdom⟩ :=
      Subtype.ext hRy.symm
    rw [hsub, ← hRy] at hs
    simp only [w] at hs; linear_combination (norm := module) hs
  have hsol := A.resolvent_smul_sub_apply (hμ.ofReal_mem_resolventSet hA hlam) ⟨R y, hdom⟩
  dsimp only at hsol
  rw [hAy] at hsol
  have h_sub : (lam : ℂ) • R y - ((lam : ℂ) • R y - y) = y := by module
  calc (A.resolvent (lam : ℂ)) y
      = (A.resolvent (lam : ℂ)) ((lam : ℂ) • R y - ((lam : ℂ) • R y - y)) := by rw [h_sub]
    _ = R y := hsol

/-- Exponential integrability of `t ↦ e^{-√λ t} • Cos_A(t) g` on `(0, ∞)` for `λ > max μ 0`. -/
theorem integrableOn_exp_neg_sqrt_mul_cosPropagator {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A}
    {μ lam : ℝ} (hμ : A.HasUpperBound μ) (hlam : max μ 0 < lam) (g : H) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-Real.sqrt lam * t) • cosPropagator A hA hμ t g)
      (Set.Ioi 0) := by
  have hsqrt_lt : Real.sqrt (max μ 0) < Real.sqrt lam := Real.sqrt_lt_sqrt (le_max_right μ 0) hlam
  set δ : ℝ := Real.sqrt lam - Real.sqrt (max μ 0)
  have hδ : 0 < δ := sub_pos.mpr hsqrt_lt
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ) 0).mul_const ‖g‖).mono'
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (continuous_cosPropagator_apply hμ g)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hcos : ‖cosPropagator A hA hμ t g‖ ≤ Real.exp (t * Real.sqrt (max μ 0)) * ‖g‖ := by
    refine ((cosPropagator A hA hμ t).le_opNorm g).trans (mul_le_mul_of_nonneg_right ?_
      (norm_nonneg g))
    have hle : Real.cosh (|t| * Real.sqrt (max μ 0)) ≤ Real.exp (t * Real.sqrt (max μ 0)) := by
      rw [abs_of_pos ht]; exact real_cosh_le_exp_of_nonneg (mul_nonneg ht.le (Real.sqrt_nonneg _))
    exact (norm_cosPropagator_le hμ t).trans hle
  calc Real.exp (-Real.sqrt lam * t) * ‖cosPropagator A hA hμ t g‖
      ≤ Real.exp (-Real.sqrt lam * t) * (Real.exp (t * Real.sqrt (max μ 0)) * ‖g‖) :=
        mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le
    _ = (Real.exp (-Real.sqrt lam * t) * Real.exp (t * Real.sqrt (max μ 0))) * ‖g‖ := by ring
    _ = Real.exp (-δ * t) * ‖g‖ := by rw [← Real.exp_add]; congr 2; dsimp only [δ]; ring

/-- Exponential integrability of `t ↦ e^{-√λ t} • Sin_A(t) g` on `(0, ∞)` for `λ > max μ 0`. -/
theorem integrableOn_exp_neg_sqrt_mul_sinPropagator {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A}
    {μ lam : ℝ} (hμ : A.HasUpperBound μ) (hlam : max μ 0 < lam) (g : H) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-Real.sqrt lam * t) • sinPropagator A hA hμ t g)
      (Set.Ioi 0) := by
  have hsqrt_lt : Real.sqrt (max μ 0) < Real.sqrt lam := Real.sqrt_lt_sqrt (le_max_right μ 0) hlam
  set δ : ℝ := Real.sqrt lam - Real.sqrt (max μ 0)
  have hδ : 0 < δ := sub_pos.mpr hsqrt_lt
  refine ((integrableOn_mul_exp_neg_mul_Ioi hδ).mul_const ‖g‖).mono'
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (continuous_sinPropagator_apply hμ g)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hsin : ‖sinPropagator A hA hμ t g‖ ≤ t * Real.exp (t * Real.sqrt (max μ 0)) * ‖g‖ := by
    refine ((sinPropagator A hA hμ t).le_opNorm g).trans (mul_le_mul_of_nonneg_right ?_
      (norm_nonneg g))
    have hle : |t| * Real.cosh (|t| * Real.sqrt (max μ 0)) ≤
        t * Real.exp (t * Real.sqrt (max μ 0)) := by
      rw [abs_of_pos ht]
      exact mul_le_mul_of_nonneg_left
        (real_cosh_le_exp_of_nonneg (mul_nonneg ht.le (Real.sqrt_nonneg _))) ht.le
    exact (norm_sinPropagator_le hμ t).trans hle
  calc Real.exp (-Real.sqrt lam * t) * ‖sinPropagator A hA hμ t g‖
      ≤ Real.exp (-Real.sqrt lam * t) * (t * Real.exp (t * Real.sqrt (max μ 0)) * ‖g‖) :=
        mul_le_mul_of_nonneg_left hsin (Real.exp_pos _).le
    _ = (t * (Real.exp (-Real.sqrt lam * t) * Real.exp (t * Real.sqrt (max μ 0)))) * ‖g‖ := by
        ring
    _ = (t * Real.exp (-δ * t)) * ‖g‖ := by rw [← Real.exp_add]; congr 3; dsimp only [δ]; ring

/-- **Laplace transform of the cosine family**: for `λ > max μ 0`,
`∫ t in Set.Ioi 0, e^{-√λ t} • Cos_A(t) g = √λ • A.resolvent (λ : ℂ) g`. -/
theorem integral_exp_neg_sqrt_mul_cosPropagator {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A}
    {μ lam : ℝ} (hμ : A.HasUpperBound μ) (hlam : max μ 0 < lam) (g : H) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-Real.sqrt lam * t) • cosPropagator A hA hμ t g =
      (Real.sqrt lam : ℂ) • A.resolvent (lam : ℂ) g := by
  have hlam_pos : 0 < lam := (le_max_right μ 0).trans_lt hlam
  have hlam_gt : μ < lam := (le_max_left μ 0).trans_lt hlam
  have hsqrt_lt : Real.sqrt (max μ 0) < Real.sqrt lam := Real.sqrt_lt_sqrt (le_max_right μ 0) hlam
  set δ : ℝ := Real.sqrt lam - Real.sqrt (max μ 0)
  have hδ : 0 < δ := sub_pos.mpr hsqrt_lt
  let P := A.realSpectralPVM hA
  let F : ℝ → H →L[ℂ] H := fun t ↦ Real.exp (-Real.sqrt lam * t) • cosPropagator A hA hμ t
  refine clm_eq_of_Ioi_diag_eq F (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ) 0)
    (fun z ↦ (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (continuous_cosPropagator_apply hμ z))
    (fun t (ht : 0 < t) ↦ by
      dsimp only [F]
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hcos : ‖cosPropagator A hA hμ t‖ ≤ Real.exp (t * Real.sqrt (max μ 0)) := by
        have hle : Real.cosh (|t| * Real.sqrt (max μ 0)) ≤
            Real.exp (t * Real.sqrt (max μ 0)) := by
          rw [abs_of_pos ht]
          exact real_cosh_le_exp_of_nonneg (mul_nonneg ht.le (Real.sqrt_nonneg _))
        exact (norm_cosPropagator_le hμ t).trans hle
      calc Real.exp (-Real.sqrt lam * t) * ‖cosPropagator A hA hμ t‖
          ≤ Real.exp (-Real.sqrt lam * t) * Real.exp (t * Real.sqrt (max μ 0)) :=
            mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le
        _ = Real.exp (-δ * t) := by rw [← Real.exp_add]; congr 1; dsimp only [δ]; ring)
    ((Real.sqrt lam : ℂ) • A.resolvent (lam : ℂ)) (fun v ↦ ?_) g
  have hF_eval (t : ℝ) : ⟪v, F t v⟫_ℂ =
      ∫ r : ℝ, (Real.exp (-Real.sqrt lam * t) : ℂ) * cosSymbol μ t r ∂(P.diag v) := by
    change ⟪v, (Real.exp (-Real.sqrt lam * t) • cosPropagator A hA hμ t) v⟫_ℂ = _
    rw [_root_.smul_apply, ← Complex.coe_smul, inner_smul_right, cosPropagator_def,
      ← P.integral_diag_eq_inner_integral, ← integral_const_mul]
  simp_rw [hF_eval]
  have hmeas : Measurable (Function.uncurry fun t r : ℝ ↦
      (Real.exp (-Real.sqrt lam * t) : ℂ) * cosSymbol μ t r) := by
    change Measurable (fun p : ℝ × ℝ ↦ (Real.exp (-Real.sqrt lam * p.1) : ℂ) * cosSymbol μ p.1 p.2)
    exact (Complex.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst))).mul
      (measurable_uncurry_cosSymbol μ)
  have hbd_swap : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ r : ℝ,
      ‖(Real.exp (-Real.sqrt lam * t) : ℂ) * cosSymbol μ t r‖ ≤ Real.exp (-δ * t) := by
    intro t (ht : 0 < t) r
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hcos : ‖cosSymbol μ t r‖ ≤ Real.exp (t * Real.sqrt (max μ 0)) := by
      have hle : Real.cosh (|t| * Real.sqrt (max μ 0)) ≤ Real.exp (t * Real.sqrt (max μ 0)) := by
        rw [abs_of_pos ht]
        exact real_cosh_le_exp_of_nonneg (mul_nonneg ht.le (Real.sqrt_nonneg _))
      exact (norm_cosSymbol_apply_le μ t r).trans hle
    calc Real.exp (-Real.sqrt lam * t) * ‖cosSymbol μ t r‖
        ≤ Real.exp (-Real.sqrt lam * t) * Real.exp (t * Real.sqrt (max μ 0)) :=
          mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le
      _ = Real.exp (-δ * t) := by rw [← Real.exp_add]; congr 1; dsimp only [δ]; ring
  rw [integral_diag_Ioi_swap P v (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ) 0) _ hmeas hbd_swap]
  rw [_root_.smul_apply, inner_smul_right,
    resolvent_ofReal_eq_integral_realSpectralPVM hA hμ hlam_gt,
    ← P.integral_diag_eq_inner_integral, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [P.ae_diag_of_ae v (hA.realSpectralPVM_ae_le_of_hasUpperBound hμ)] with r hr
  simp only [realResolventSymbol_apply, not_lt.mpr hr, ↓reduceIte]
  rw [integral_exp_neg_mul_cosSymbol hsqrt_lt hr, Real.sq_sqrt hlam_pos.le, Complex.ofReal_div,
    Complex.ofReal_sub, div_eq_mul_inv]

/-- **Laplace transform of the sine family**: for `λ > max μ 0`,
`∫ t in Set.Ioi 0, e^{-√λ t} • Sin_A(t) g = A.resolvent (λ : ℂ) g`. -/
theorem integral_exp_neg_sqrt_mul_sinPropagator {A : H →ₗ.[ℂ] H} {hA : IsSelfAdjoint A}
    {μ lam : ℝ} (hμ : A.HasUpperBound μ) (hlam : max μ 0 < lam) (g : H) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-Real.sqrt lam * t) • sinPropagator A hA hμ t g =
      A.resolvent (lam : ℂ) g := by
  have hlam_pos : 0 < lam := (le_max_right μ 0).trans_lt hlam
  have hlam_gt : μ < lam := (le_max_left μ 0).trans_lt hlam
  have hsqrt_lt : Real.sqrt (max μ 0) < Real.sqrt lam := Real.sqrt_lt_sqrt (le_max_right μ 0) hlam
  set δ : ℝ := Real.sqrt lam - Real.sqrt (max μ 0)
  have hδ : 0 < δ := sub_pos.mpr hsqrt_lt
  let P := A.realSpectralPVM hA
  let F : ℝ → H →L[ℂ] H := fun t ↦ Real.exp (-Real.sqrt lam * t) • sinPropagator A hA hμ t
  refine clm_eq_of_Ioi_diag_eq F (integrableOn_mul_exp_neg_mul_Ioi hδ)
    (fun z ↦ (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (continuous_sinPropagator_apply hμ z))
    (fun t (ht : 0 < t) ↦ by
      dsimp only [F]
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hsin : ‖sinPropagator A hA hμ t‖ ≤ t * Real.exp (t * Real.sqrt (max μ 0)) := by
        have hle : |t| * Real.cosh (|t| * Real.sqrt (max μ 0)) ≤
            t * Real.exp (t * Real.sqrt (max μ 0)) := by
          rw [abs_of_pos ht]
          exact mul_le_mul_of_nonneg_left
            (real_cosh_le_exp_of_nonneg (mul_nonneg ht.le (Real.sqrt_nonneg _))) ht.le
        exact (norm_sinPropagator_le hμ t).trans hle
      calc Real.exp (-Real.sqrt lam * t) * ‖sinPropagator A hA hμ t‖
          ≤ Real.exp (-Real.sqrt lam * t) * (t * Real.exp (t * Real.sqrt (max μ 0))) :=
            mul_le_mul_of_nonneg_left hsin (Real.exp_pos _).le
        _ = t * (Real.exp (-Real.sqrt lam * t) * Real.exp (t * Real.sqrt (max μ 0))) := by ring
        _ = t * Real.exp (-δ * t) := by rw [← Real.exp_add]; congr 2; dsimp only [δ]; ring)
    (A.resolvent (lam : ℂ)) (fun v ↦ ?_) g
  have hF_eval (t : ℝ) : ⟪v, F t v⟫_ℂ =
      ∫ r : ℝ, (Real.exp (-Real.sqrt lam * t) : ℂ) * sinSymbol μ t r ∂(P.diag v) := by
    change ⟪v, (Real.exp (-Real.sqrt lam * t) • sinPropagator A hA hμ t) v⟫_ℂ = _
    rw [_root_.smul_apply, ← Complex.coe_smul, inner_smul_right, sinPropagator_def,
      ← P.integral_diag_eq_inner_integral, ← integral_const_mul]
  simp_rw [hF_eval]
  have hmeas : Measurable (Function.uncurry fun t r : ℝ ↦
      (Real.exp (-Real.sqrt lam * t) : ℂ) * sinSymbol μ t r) := by
    change Measurable (fun p : ℝ × ℝ ↦ (Real.exp (-Real.sqrt lam * p.1) : ℂ) * sinSymbol μ p.1 p.2)
    exact (Complex.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst))).mul
      (measurable_uncurry_sinSymbol μ)
  have hbd_swap : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ r : ℝ,
      ‖(Real.exp (-Real.sqrt lam * t) : ℂ) * sinSymbol μ t r‖ ≤ t * Real.exp (-δ * t) := by
    intro t (ht : 0 < t) r
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hsin : ‖sinSymbol μ t r‖ ≤ t * Real.exp (t * Real.sqrt (max μ 0)) := by
      have hle : |t| * Real.cosh (|t| * Real.sqrt (max μ 0)) ≤
          t * Real.exp (t * Real.sqrt (max μ 0)) := by
        rw [abs_of_pos ht]
        exact mul_le_mul_of_nonneg_left
          (real_cosh_le_exp_of_nonneg (mul_nonneg ht.le (Real.sqrt_nonneg _))) ht.le
      exact (norm_sinSymbol_apply_le μ t r).trans hle
    calc Real.exp (-Real.sqrt lam * t) * ‖sinSymbol μ t r‖
        ≤ Real.exp (-Real.sqrt lam * t) * (t * Real.exp (t * Real.sqrt (max μ 0))) :=
          mul_le_mul_of_nonneg_left hsin (Real.exp_pos _).le
      _ = t * (Real.exp (-Real.sqrt lam * t) * Real.exp (t * Real.sqrt (max μ 0))) := by ring
      _ = t * Real.exp (-δ * t) := by rw [← Real.exp_add]; congr 2; dsimp only [δ]; ring
  rw [integral_diag_Ioi_swap P v (integrableOn_mul_exp_neg_mul_Ioi hδ) _ hmeas hbd_swap]
  rw [resolvent_ofReal_eq_integral_realSpectralPVM hA hμ hlam_gt,
    ← P.integral_diag_eq_inner_integral]
  refine integral_congr_ae ?_
  filter_upwards [P.ae_diag_of_ae v (hA.realSpectralPVM_ae_le_of_hasUpperBound hμ)] with r hr
  simp only [realResolventSymbol_apply, not_lt.mpr hr, ↓reduceIte]
  rw [integral_exp_neg_mul_sinSymbol hsqrt_lt hr, Real.sq_sqrt hlam_pos.le, one_div,
    Complex.ofReal_inv, Complex.ofReal_sub]

end MildAndLaplace

end LinearPMap

end
