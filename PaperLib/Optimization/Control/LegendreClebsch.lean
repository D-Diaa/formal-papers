module

public import PaperLib.Optimization.Control.KelleyVariation
public import PaperLib.Optimization.Control.MaximumPrinciple.NeedleVariation
public import PaperLib.Optimization.Control.SingularControl
public import Mathlib.Analysis.Calculus.Gradient.Basic

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Kelley's Generalized Legendre–Clebsch Condition

This module establishes Kelley's second-order generalized Legendre–Clebsch necessary optimality
condition along interior singular arcs of control-affine Mayer optimal control problems
`x'(t) = Q(x(t)) + u(t) • P(x(t))` in finite-dimensional real inner product spaces:

1. **Goh transformation and second-variation reduction** (`Dynamics.kelley_goh_transform_ineq`):
   substituting `w = y₁ - kelleyHat • P(x_star)` into the second-order variational limit from
   `PaperLib.Optimization.Control.KelleyVariation`, integrating by parts twice, and
   eliminating linear `u_star` terms via `Dynamics.switchingBracketP_identity` yields the
   $O(h^4)$-accurate inequality
   `0 ≤ (1 / 2) ∫ a..b, kelleyHat(t)^2 (-⟪λ(t), [P, [Q, P]](x*(t))⟫) + C₄ h^4`.
2. **Generalized Legendre–Clebsch theorem**
   (`Dynamics.kelley_legendreClebsch_freeEndpoint_local`,
   `Dynamics.kelley_legendreClebsch_freeEndpoint`): sending `h → 0⁺` proves
   `-⟪λ(t₀), [P, [Q, P]](x*(t₀))⟫ ≥ 0` at every interior singular time `t₀ ∈ (a, b)` for both
   local $C^2$ control-affine trajectories and global regular Ekeland control processes.
3. **Non-vacuity and sharpness witnesses** (`Dynamics.witness_kelley_quadratic_drift`,
   `Dynamics.witness_kelley_regular`): concrete `EuclideanSpace ℝ (Fin 2)` benchmarks verifying
   optimality when `-⟪λ, [P, [Q, P]]⟫ > 0` and strict non-optimality when
   `-⟪λ, [P, [Q, P]]⟫ < 0`, plus global regular control field inhabitation.

## Main declarations

- `Dynamics.kelley_goh_transform_ineq`.
- `Dynamics.kelley_legendreClebsch_freeEndpoint_local`,
  `Dynamics.kelley_legendreClebsch_freeEndpoint`.
- `Dynamics.witness_kelley_quadratic_drift`, `Dynamics.witness_kelley_regular`.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Dynamics

section KelleyTheorem

private lemma ae_uIoc_of_ae_restrict_Icc {P : ℝ → Prop} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ᵐ t ∂volume.restrict (Icc a b), P t) :
    ∀ᵐ t ∂volume, t ∈ uIoc a b → P t := by
  rw [ae_restrict_iff' measurableSet_Icc] at h
  filter_upwards [h] with t ht hmem
  exact ht (Ioc_subset_Icc_self (uIoc_of_le hab ▸ hmem))

private lemma kelley_goh_psi2_err_pt_bd {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Q P : E → E} {x_star lam w : ℝ → E} {u_star : ℝ → ℝ}
    {A : ℝ → E →L[ℝ] E} {M_Q M_P L_P M_P2 M_lam U_bd L_A C_w h : ℝ}
    (hMP2_nn : 0 ≤ M_P2) (hLP_nn : 0 ≤ L_P) (hMlam_nn : 0 ≤ M_lam)
    (hLA_nn : 0 ≤ L_A) (hU_nn : 0 ≤ U_bd)
    {t : ℝ} (hMQ_t : ‖Q (x_star t)‖ ≤ M_Q) (hMP_t : ‖P (x_star t)‖ ≤ M_P)
    (hLP_t : ‖fderiv ℝ P (x_star t)‖ ≤ L_P)
    (hMP2_t : ‖fderiv ℝ (fderiv ℝ P) (x_star t)‖ ≤ M_P2)
    (hMlam_t : ‖lam t‖ ≤ M_lam) (hU_t : |u_star t| ≤ U_bd)
    (hA_t : ‖A t‖ ≤ L_A) (hwt : ‖w t‖ ≤ C_w * h ^ 2) :
    |inner ℝ (-((A t).adjoint (lam t))) (fderiv ℝ P (x_star t) (w t)) +
        inner ℝ (lam t)
          (fderiv ℝ (fderiv ℝ P) (x_star t) (Q (x_star t) + u_star t • P (x_star t)) (w t) +
            fderiv ℝ P (x_star t) (A t (w t)))| ≤
      (L_A * M_lam * L_P * C_w + M_lam * M_P2 * (M_Q + U_bd * M_P) * C_w +
        M_lam * L_P * L_A * C_w) * h ^ 2 := by
  have h1 : |inner ℝ (-((A t).adjoint (lam t))) (fderiv ℝ P (x_star t) (w t))| ≤
      L_A * M_lam * L_P * C_w * h ^ 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_neg]
    have hAdj_le : ‖(A t).adjoint‖ ≤ L_A := by
      rw [LinearIsometryEquiv.norm_map]; exact hA_t
    have ha1 : ‖(A t).adjoint (lam t)‖ ≤ L_A * M_lam :=
      ((A t).adjoint.le_opNorm (lam t)).trans
        (mul_le_mul hAdj_le hMlam_t (norm_nonneg _) hLA_nn)
    have ha2 : ‖fderiv ℝ P (x_star t) (w t)‖ ≤ L_P * (C_w * h ^ 2) :=
      ((fderiv ℝ P (x_star t)).le_opNorm (w t)).trans
        (mul_le_mul hLP_t hwt (norm_nonneg _) hLP_nn)
    exact (mul_le_mul ha1 ha2 (norm_nonneg _) (mul_nonneg hLA_nn hMlam_nn)).trans_eq (by ring)
  have h2 : |inner ℝ (lam t)
      (fderiv ℝ (fderiv ℝ P) (x_star t) (Q (x_star t) + u_star t • P (x_star t)) (w t))| ≤
      M_lam * M_P2 * (M_Q + U_bd * M_P) * C_w * h ^ 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hMQ_nn : 0 ≤ M_Q := (norm_nonneg _).trans hMQ_t
    have hMP_nn : 0 ≤ M_P := (norm_nonneg _).trans hMP_t
    have hdx : ‖Q (x_star t) + u_star t • P (x_star t)‖ ≤ M_Q + U_bd * M_P := by
      calc ‖Q (x_star t) + u_star t • P (x_star t)‖
        _ ≤ ‖Q (x_star t)‖ + |u_star t| * ‖P (x_star t)‖ := by
            rw [← Real.norm_eq_abs, ← norm_smul]; exact norm_add_le _ _
        _ ≤ M_Q + U_bd * M_P := by gcongr
    have hd2 := (fderiv ℝ (fderiv ℝ P) (x_star t)).le_opNorm₂
      (Q (x_star t) + u_star t • P (x_star t)) (w t)
    have hd2_le : ‖fderiv ℝ (fderiv ℝ P) (x_star t)
        (Q (x_star t) + u_star t • P (x_star t)) (w t)‖ ≤
        M_P2 * (M_Q + U_bd * M_P) * (C_w * h ^ 2) :=
      hd2.trans (mul_le_mul (mul_le_mul hMP2_t hdx (norm_nonneg _) hMP2_nn) hwt
        (norm_nonneg _) (mul_nonneg hMP2_nn (by positivity)))
    exact (mul_le_mul hMlam_t hd2_le (norm_nonneg _) hMlam_nn).trans_eq (by ring)
  have h3 : |inner ℝ (lam t) (fderiv ℝ P (x_star t) (A t (w t)))| ≤
      M_lam * L_P * L_A * C_w * h ^ 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have ha1 : ‖A t (w t)‖ ≤ L_A * (C_w * h ^ 2) :=
      ((A t).le_opNorm (w t)).trans (mul_le_mul hA_t hwt (norm_nonneg _) hLA_nn)
    have ha2 : ‖fderiv ℝ P (x_star t) (A t (w t))‖ ≤ L_P * (L_A * (C_w * h ^ 2)) :=
      ((fderiv ℝ P (x_star t)).le_opNorm _).trans
        (mul_le_mul hLP_t ha1 (norm_nonneg _) hLP_nn)
    exact (mul_le_mul hMlam_t ha2 (norm_nonneg _) hMlam_nn).trans_eq (by ring)
  rw [inner_add_right]
  calc |inner ℝ (-((A t).adjoint (lam t))) (fderiv ℝ P (x_star t) (w t)) +
        (inner ℝ (lam t)
            (fderiv ℝ (fderiv ℝ P) (x_star t) (Q (x_star t) + u_star t • P (x_star t)) (w t)) +
          inner ℝ (lam t) (fderiv ℝ P (x_star t) (A t (w t))))|
    _ ≤ |inner ℝ (-((A t).adjoint (lam t))) (fderiv ℝ P (x_star t) (w t))| +
          (|inner ℝ (lam t)
              (fderiv ℝ (fderiv ℝ P) (x_star t) (Q (x_star t) + u_star t • P (x_star t)) (w t))| +
            |inner ℝ (lam t) (fderiv ℝ P (x_star t) (A t (w t)))|) :=
        (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    _ ≤ L_A * M_lam * L_P * C_w * h ^ 2 +
          (M_lam * M_P2 * (M_Q + U_bd * M_P) * C_w * h ^ 2 +
            M_lam * L_P * L_A * C_w * h ^ 2) :=
        add_le_add h1 (add_le_add h2 h3)
    _ = (L_A * M_lam * L_P * C_w + M_lam * M_P2 * (M_Q + U_bd * M_P) * C_w +
          M_lam * L_P * L_A * C_w) * h ^ 2 := by ring

private lemma kelley_goh_w_gronwall {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q P : E → E} {x_star w : ℝ → E} {A : ℝ → E →L[ℝ] E}
    {a b t₀ h L_A M_QP C_w : ℝ} (hab : a < b) (hh_pos : 0 < h)
    (hsub_h_Icc : Icc (t₀ - h) (t₀ + h) ⊆ Icc a b)
    (hLA_nn : 0 ≤ L_A) (hMQP_nn : 0 ≤ M_QP) (hCw_eq : C_w = M_QP * Real.exp (L_A * (b - a)))
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hA_bd : ∀ s ∈ Icc a b, ‖A s‖ ≤ L_A)
    (hA_norm_int : IntegrableOn (fun s ↦ ‖A s‖) (Icc a b))
    (hQP_cont : ContinuousOn (fun s ↦ VectorField.lieBracket ℝ Q P (x_star s)) (Icc a b))
    (hQP_bd : ∀ s ∈ Icc a b, ‖VectorField.lieBracket ℝ Q P (x_star s)‖ ≤ M_QP)
    (hw_cont : ContinuousOn w (Icc a b)) (hw_a : w a = 0)
    (hw_sol : ∀ t ∈ Icc a b, w t = 0 +
      ∫ s in a..t, (A s (w s) - kelleyHat t₀ h s • VectorField.lieBracket ℝ Q P (x_star s))) :
    ∀ t ∈ Icc a b, ‖w t‖ ≤ C_w * h ^ 2 := fun t ht ↦ by
  have hg2 : IntegrableOn (fun s ↦ -(kelleyHat t₀ h s • VectorField.lieBracket ℝ Q P (x_star s)))
      (Icc a b) :=
    (((lipschitzWith_kelleyHat t₀ h).continuous.continuousOn.smul hQP_cont).integrableOn_Icc).neg
  have hcar_w := ODE.isCaratheodoryLipschitzOn_linear hab.le hA_meas hA_norm_int hg2
  have hcar_0 := ODE.isCaratheodoryLipschitzOn_linear hab.le hA_meas hA_norm_int
    (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : E)) (Icc a b))
  have hw_sol' : ∀ r ∈ Icc a b, w r = w a + ∫ s in a..r,
      (A s (w s) + -(kelleyHat t₀ h s • VectorField.lieBracket ℝ Q P (x_star s))) := fun r hr ↦ by
    rw [hw_a]; simpa only [sub_eq_add_neg] using hw_sol r hr
  have h0_sol : ∀ r ∈ Icc a b, (0 : E) = (0 : E) + ∫ s in a..r, (A s 0 + (0 : E)) := fun r _ ↦ by
    simp
  have hgr := ODE.norm_sub_le_of_eq_add_intervalIntegral
    (f₂ := fun s z ↦ A s z + (0 : E)) hcar_w hw_cont continuousOn_const
    (hcar_0.integrableOn_comp continuousOn_const) hw_sol' h0_sol t ht
  rw [sub_zero, hw_a, sub_zero, norm_zero, zero_add] at hgr
  have hint_le : (∫ s in a..t,
      ‖A s 0 + -(kelleyHat t₀ h s • VectorField.lieBracket ℝ Q P (x_star s)) -
        (A s 0 + 0)‖) ≤ M_QP * h ^ 2 := by
    have hcongr : (∫ s in a..t,
        ‖A s 0 + -(kelleyHat t₀ h s • VectorField.lieBracket ℝ Q P (x_star s)) -
          (A s 0 + 0)‖) =
        ∫ s in a..t, ‖kelleyHat t₀ h s • VectorField.lieBracket ℝ Q P (x_star s)‖ :=
      intervalIntegral.integral_congr fun s _ ↦ by simp [norm_neg]
    rw [hcongr]
    have hnorm_int_t : IntervalIntegrable
        (fun s ↦ ‖kelleyHat t₀ h s • VectorField.lieBracket ℝ Q P (x_star s)‖) volume a t :=
      ((lipschitzWith_kelleyHat t₀ h).continuous.continuousOn.smul hQP_cont).norm.mono
        (Icc_subset_Icc_right ht.2) |>.intervalIntegrable_of_Icc ht.1
    have hhat_int_b : IntervalIntegrable (fun s ↦ M_QP * kelleyHat t₀ h s) volume a b :=
      (continuous_const.mul (lipschitzWith_kelleyHat t₀ h).continuous).intervalIntegrable a b
    have hmono1 := intervalIntegral.integral_mono_on ht.1 hnorm_int_t
      (hhat_int_b.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hab.le ▸ ht)))
      fun s hs ↦ by
        rw [norm_smul, Real.norm_of_nonneg (kelleyHat_nonneg t₀ h s), mul_comm]
        exact mul_le_mul_of_nonneg_right (hQP_bd s ⟨hs.1, hs.2.trans ht.2⟩)
          (kelleyHat_nonneg t₀ h s)
    have hmono2 : (∫ s in a..t, M_QP * kelleyHat t₀ h s) ≤ M_QP * h ^ 2 := by
      have hmi := intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (ae_of_all _ fun s ↦ mul_nonneg hMQP_nn (kelleyHat_nonneg t₀ h s)) hhat_int_b
      rwa [intervalIntegral.integral_const_mul (μ := volume) (a := a) (b := b),
        integral_kelleyHat hh_pos.le hsub_h_Icc] at hmi
    exact hmono1.trans hmono2
  have hexp_le : Real.exp (∫ s in a..t, ‖A s‖) ≤ Real.exp (L_A * (b - a)) := by
    refine Real.exp_le_exp.mpr ?_
    have hmono := intervalIntegral.integral_mono_on ht.1
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hA_norm_int.mono_set (Icc_subset_Icc_right ht.2)))
      (intervalIntegrable_const (c := L_A)) fun s hs ↦ hA_bd s ⟨hs.1, hs.2.trans ht.2⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact hmono.trans (by nlinarith [ht.2, hLA_nn])
  exact hgr.trans ((mul_le_mul hint_le hexp_le (Real.exp_nonneg _)
    (mul_nonneg hMQP_nn (sq_nonneg h))).trans_eq (by rw [hCw_eq]; ring))

private lemma kelley_goh_quad_bound {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q P : E → E} {x_star lam y₁ w : ℝ → E} {u_star : ℝ → ℝ}
    {a b t₀ h M_P M_Q2 M_P2 M_lam U_bd C_w C_q : ℝ} (hab : a < b) (hh_pos : 0 < h)
    (hsub_h_Icc : Icc (t₀ - h) (t₀ + h) ⊆ Icc a b)
    (hMQ2_nn : 0 ≤ M_Q2) (hMP2_nn : 0 ≤ M_P2) (hMlam_nn : 0 ≤ M_lam) (hU_nn : 0 ≤ U_bd)
    (hCq_eq : C_q = (1 / 2 : ℝ) * M_lam * (M_Q2 + U_bd * M_P2) *
      (2 * M_P * C_w + (b - a) * C_w ^ 2))
    (hMP_bd : ∀ t ∈ Icc a b, ‖P (x_star t)‖ ≤ M_P)
    (hMQ2_bd : ∀ t ∈ Icc a b, ‖fderiv ℝ (fderiv ℝ Q) (x_star t)‖ ≤ M_Q2)
    (hMP2_bd : ∀ t ∈ Icc a b, ‖fderiv ℝ (fderiv ℝ P) (x_star t)‖ ≤ M_P2)
    (hMlam_bd : ∀ t ∈ Icc a b, ‖lam t‖ ≤ M_lam)
    (hU_bd : ∀ t ∈ Icc a b, |u_star t| ≤ U_bd)
    (hw_def : ∀ t, w t = y₁ t - kelleyHat t₀ h t • P (x_star t))
    (hw_bd : ∀ t ∈ Icc a b, ‖w t‖ ≤ C_w * h ^ 2)
    {Q_fun Q_main : ℝ → ℝ}
    (hQ_def : ∀ t, Q_fun t = inner ℝ (lam t)
      (fderiv ℝ (fderiv ℝ Q) (x_star t) (y₁ t) (y₁ t) +
        u_star t • fderiv ℝ (fderiv ℝ P) (x_star t) (y₁ t) (y₁ t)))
    (hQm_def : ∀ t, Q_main t = (kelleyHat t₀ h t) ^ 2 * inner ℝ (lam t)
      (fderiv ℝ (fderiv ℝ Q) (x_star t) (P (x_star t)) (P (x_star t)) +
        u_star t • fderiv ℝ (fderiv ℝ P) (x_star t) (P (x_star t)) (P (x_star t))))
    (hQ_int : IntervalIntegrable Q_fun volume a b)
    (hQm_int : IntervalIntegrable Q_main volume a b) :
    |(1 / 2 : ℝ) * (∫ t in a..b, Q_fun t) -
      (1 / 2 : ℝ) * (∫ t in a..b, Q_main t)| ≤ C_q * h ^ 4 := by
  rw [← mul_sub, ← intervalIntegral.integral_sub hQ_int hQm_int, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hmaj_int : IntervalIntegrable
      (fun t ↦ M_lam * (M_Q2 + U_bd * M_P2) *
        (2 * M_P * C_w * h ^ 2 * kelleyHat t₀ h t + C_w ^ 2 * h ^ 4)) volume a b :=
    (continuous_const.mul ((continuous_const.mul (lipschitzWith_kelleyHat t₀ h).continuous).add
      continuous_const)).intervalIntegrable a b
  have hmono := (intervalIntegral.norm_integral_le_integral_norm hab.le).trans
    (intervalIntegral.integral_mono_on hab.le (hQ_int.sub hQm_int).norm hmaj_int fun t ht ↦ ?_)
  · have hadd_m := intervalIntegral.integral_add
      (f := fun x ↦ 2 * M_P * C_w * h ^ 2 * kelleyHat t₀ h x) (g := fun _ ↦ C_w ^ 2 * h ^ 4)
      ((continuous_const.mul (lipschitzWith_kelleyHat t₀ h).continuous).intervalIntegrable a b)
      (intervalIntegrable_const (μ := volume) (a := a) (b := b) (c := C_w ^ 2 * h ^ 4))
    rw [intervalIntegral.integral_const_mul, hadd_m, intervalIntegral.integral_const_mul,
      integral_kelleyHat hh_pos.le hsub_h_Icc, intervalIntegral.integral_const,
      smul_eq_mul] at hmono
    exact (mul_le_mul_of_nonneg_left hmono (by norm_num)).trans_eq (by rw [hCq_eq]; ring)
  · rw [Real.norm_eq_abs]
    have hy_sum : ‖y₁ t‖ + ‖kelleyHat t₀ h t • P (x_star t)‖ ≤
        2 * M_P * kelleyHat t₀ h t + C_w * h ^ 2 := by
      have hP_le : ‖kelleyHat t₀ h t • P (x_star t)‖ ≤ M_P * kelleyHat t₀ h t := by
        rw [norm_smul, Real.norm_of_nonneg (kelleyHat_nonneg t₀ h t), mul_comm]
        exact mul_le_mul_of_nonneg_right (hMP_bd t ht) (kelleyHat_nonneg t₀ h t)
      have hy_le : ‖y₁ t‖ ≤ ‖w t‖ + ‖kelleyHat t₀ h t • P (x_star t)‖ := by
        have hy_split : y₁ t = w t + kelleyHat t₀ h t • P (x_star t) := by rw [hw_def t]; abel
        simpa [hy_split] using norm_add_le (w t) (kelleyHat t₀ h t • P (x_star t))
      linarith [hw_bd t ht, hP_le, hy_le]
    have hsum_nn : 0 ≤ 2 * M_P * kelleyHat t₀ h t + C_w * h ^ 2 :=
      (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hy_sum
    have hdiff_y : y₁ t - kelleyHat t₀ h t • P (x_star t) = w t := (hw_def t).symm
    have hQ_sub : ‖fderiv ℝ (fderiv ℝ Q) (x_star t) (y₁ t) (y₁ t) -
        fderiv ℝ (fderiv ℝ Q) (x_star t) (kelleyHat t₀ h t • P (x_star t))
          (kelleyHat t₀ h t • P (x_star t))‖ ≤
        M_Q2 * (2 * M_P * kelleyHat t₀ h t + C_w * h ^ 2) * (C_w * h ^ 2) := by
      have hb := bilinear_sub_norm_le (fderiv ℝ (fderiv ℝ Q) (x_star t))
        (y₁ t) (kelleyHat t₀ h t • P (x_star t))
      rw [hdiff_y] at hb
      exact hb.trans (mul_le_mul (mul_le_mul (hMQ2_bd t ht) hy_sum
        (add_nonneg (norm_nonneg _) (norm_nonneg _)) hMQ2_nn) (hw_bd t ht) (norm_nonneg _)
        (mul_nonneg hMQ2_nn hsum_nn))
    have hP_sub : ‖u_star t • (fderiv ℝ (fderiv ℝ P) (x_star t) (y₁ t) (y₁ t) -
        fderiv ℝ (fderiv ℝ P) (x_star t) (kelleyHat t₀ h t • P (x_star t))
          (kelleyHat t₀ h t • P (x_star t)))‖ ≤
        U_bd * M_P2 * (2 * M_P * kelleyHat t₀ h t + C_w * h ^ 2) * (C_w * h ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs]
      have hb := bilinear_sub_norm_le (fderiv ℝ (fderiv ℝ P) (x_star t))
        (y₁ t) (kelleyHat t₀ h t • P (x_star t))
      rw [hdiff_y] at hb
      have h2 := hb.trans (mul_le_mul (mul_le_mul (hMP2_bd t ht) hy_sum
        (add_nonneg (norm_nonneg _) (norm_nonneg _)) hMP2_nn) (hw_bd t ht) (norm_nonneg _)
        (mul_nonneg hMP2_nn hsum_nn))
      exact (mul_le_mul (hU_bd t ht) h2 (norm_nonneg _) hU_nn).trans_eq (by ring)
    have heq_sub : Q_fun t - Q_main t = inner ℝ (lam t)
        ((fderiv ℝ (fderiv ℝ Q) (x_star t) (y₁ t) (y₁ t) -
            fderiv ℝ (fderiv ℝ Q) (x_star t) (kelleyHat t₀ h t • P (x_star t))
              (kelleyHat t₀ h t • P (x_star t))) +
          u_star t • (fderiv ℝ (fderiv ℝ P) (x_star t) (y₁ t) (y₁ t) -
            fderiv ℝ (fderiv ℝ P) (x_star t) (kelleyHat t₀ h t • P (x_star t))
              (kelleyHat t₀ h t • P (x_star t)))) := by
      rw [hQ_def t, hQm_def t]
      simp only [map_smul, smul_apply, inner_add_right, inner_sub_right, inner_smul_right,
        smul_sub]
      ring
    rw [heq_sub]
    refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul (hMlam_bd t ht)
      ((norm_add_le _ _).trans (add_le_add hQ_sub hP_sub)) (norm_nonneg _)
      hMlam_nn).trans_eq (by ring))

private lemma kelley_goh_transform_ineq_aux {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Q P : E → E} (hQ : ContDiff ℝ 2 Q) (hP : ContDiff ℝ 2 P)
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    {a b t₀ r δ₀ uMin uMax : ℝ} (hab : a < b)
    (hsub : Ioo (t₀ - r) (t₀ + r) ⊆ Ioo a b) (hδ₀ : 0 < δ₀)
    (x₀ : E) (x_star : ℝ → E) (u_star : ℝ → ℝ) (lam : ℝ → E)
    (hu_meas : AEStronglyMeasurable u_star (volume.restrict (Icc a b)))
    (hu_mem : ∀ t ∈ Icc a b, u_star t ∈ Icc uMin uMax)
    (hu_int : ∀ t ∈ Ioo (t₀ - r) (t₀ + r), u_star t ∈ Icc (uMin + δ₀) (uMax - δ₀))
    (hx_cont : ContinuousOn x_star (Icc a b))
    (hx_sol : ∀ t ∈ Icc a b,
      x_star t = x₀ + ∫ s in a..t, (Q (x_star s) + u_star s • P (x_star s)))
    (hlam_cont : ContinuousOn lam (Icc a b))
    (hlam_sol : ∀ t ∈ Icc a b, lam t = gradient φ (x_star b) +
      ∫ s in t..b, (fderiv ℝ Q (x_star s) + u_star s • fderiv ℝ P (x_star s)).adjoint (lam s))
    (hswitch : ∀ t ∈ Ioo (t₀ - r) (t₀ + r), switchingFun P x_star lam t = 0)
    (h_opt : ∀ (u : ℝ → ℝ) (x : ℝ → E),
      AEStronglyMeasurable u (volume.restrict (Icc a b)) →
      (∀ t ∈ Icc a b, u t ∈ Icc uMin uMax) →
      ContinuousOn x (Icc a b) →
      (∀ t ∈ Icc a b, x t = x₀ + ∫ s in a..t, (Q (x s) + u s • P (x s))) →
      φ (x_star b) ≤ φ (x b))
    {M_Q M_P L_Q L_P M_Q2 M_P2 M_lam U_bd : ℝ}
    (hMQ_nn : 0 ≤ M_Q) (hMP_nn : 0 ≤ M_P) (hLQ_nn : 0 ≤ L_Q) (hLP_nn : 0 ≤ L_P)
    (hMQ2_nn : 0 ≤ M_Q2) (hMP2_nn : 0 ≤ M_P2) (hMlam_nn : 0 ≤ M_lam) (hU_nn : 0 ≤ U_bd)
    (hMQ_bd : ∀ t ∈ Icc a b, ‖Q (x_star t)‖ ≤ M_Q)
    (hMP_bd : ∀ t ∈ Icc a b, ‖P (x_star t)‖ ≤ M_P)
    (hLQ_bd : ∀ t ∈ Icc a b, ‖fderiv ℝ Q (x_star t)‖ ≤ L_Q)
    (hLP_bd : ∀ t ∈ Icc a b, ‖fderiv ℝ P (x_star t)‖ ≤ L_P)
    (hMQ2_bd : ∀ t ∈ Icc a b, ‖fderiv ℝ (fderiv ℝ Q) (x_star t)‖ ≤ M_Q2)
    (hMP2_bd : ∀ t ∈ Icc a b, ‖fderiv ℝ (fderiv ℝ P) (x_star t)‖ ≤ M_P2)
    (hMlam_bd : ∀ t ∈ Icc a b, ‖lam t‖ ≤ M_lam)
    (hU_bd : ∀ t ∈ Icc a b, |u_star t| ≤ U_bd) :
    ∃ C₄ : ℝ, 0 ≤ C₄ ∧ ∀ {h : ℝ}, 0 < h → h < r →
      0 ≤ (1 / 2 : ℝ) * (∫ t in a..b, (kelleyHat t₀ h t) ^ 2 *
        (-inner ℝ (lam t) (switchingBracketP (fun z _ ↦ Q z) P (x_star t) 0))) + C₄ * h ^ 4 := by
  let μ : Measure ℝ := volume.restrict (Icc a b)
  have hDQ_cont : Continuous (fderiv ℝ Q) := hQ.continuous_fderiv two_ne_zero
  have hDP_cont : Continuous (fderiv ℝ P) := hP.continuous_fderiv two_ne_zero
  have hD2Q_cont : Continuous (fderiv ℝ (fderiv ℝ Q)) :=
    ((hQ.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous
  have hD2P_cont : Continuous (fderiv ℝ (fderiv ℝ P)) :=
    ((hP.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous
  let L_A := L_Q + U_bd * L_P
  let M_QP := L_P * M_Q + L_Q * M_P
  let C_w := M_QP * Real.exp (L_A * (b - a))
  have hLA_nn : 0 ≤ L_A := by dsimp [L_A]; positivity
  have hMQP_nn : 0 ≤ M_QP := by dsimp [M_QP]; positivity
  have hCw_nn : 0 ≤ C_w := by dsimp [C_w]; positivity
  let A : ℝ → E →L[ℝ] E := fun s ↦ fderiv ℝ Q (x_star s) + u_star s • fderiv ℝ P (x_star s)
  have hA_meas : AEStronglyMeasurable A μ :=
    (hDQ_cont.comp_continuousOn hx_cont).aestronglyMeasurable measurableSet_Icc |>.add
      (hu_meas.smul ((hDP_cont.comp_continuousOn hx_cont).aestronglyMeasurable measurableSet_Icc))
  have hA_bd : ∀ s ∈ Icc a b, ‖A s‖ ≤ L_A := fun s hs ↦ by
    calc ‖fderiv ℝ Q (x_star s) + u_star s • fderiv ℝ P (x_star s)‖
      _ ≤ ‖fderiv ℝ Q (x_star s)‖ + |u_star s| * ‖fderiv ℝ P (x_star s)‖ := by
          rw [← Real.norm_eq_abs, ← norm_smul]; exact norm_add_le _ _
      _ ≤ L_A := add_le_add (hLQ_bd s hs) (mul_le_mul (hU_bd s hs) (hLP_bd s hs) (norm_nonneg _)
          hU_nn)
  have hA_norm_int : IntegrableOn (fun s ↦ ‖A s‖) (Icc a b) :=
    (integrableOn_const (C := L_A) (hs := measure_Icc_lt_top.ne)).mono' hA_meas.norm
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hA_bd s hs)
  have hx'_int : IntegrableOn (fun s ↦ Q (x_star s) + u_star s • P (x_star s)) (Icc a b) :=
    (hQ.continuous.comp_continuousOn hx_cont).integrableOn_Icc.add
      (integrableOn_smul_continuousOn hu_meas hU_bd (hP.continuous.comp_continuousOn hx_cont))
  have hxa : x_star a = x₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hx_sol a (left_mem_Icc.mpr hab.le)
  have hx_ac_d := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := x_star) hab.le hx'_int).mpr fun t ht ↦ by rw [hxa]; exact hx_sol t ht
  have hx_ac : AbsolutelyContinuousOnInterval x_star a b := hx_ac_d.1
  have hlam'_int : IntegrableOn (fun s ↦ -(A s).adjoint (lam s)) (Icc a b) := by
    have hAdj_meas : AEStronglyMeasurable (fun s ↦ (A s).adjoint) μ :=
      ContinuousLinearMap.adjoint.continuous.comp_aestronglyMeasurable hA_meas
    have hlam'_meas : AEStronglyMeasurable (fun s ↦ -(A s).adjoint (lam s)) μ :=
      ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (hAdj_meas.prodMk (hlam_cont.aestronglyMeasurable measurableSet_Icc))).neg
    refine (integrableOn_const (C := L_A * M_lam) (hs := measure_Icc_lt_top.ne)).mono'
      hlam'_meas ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ ?_)
    rw [norm_neg]
    have hAdj_le : ‖(A s).adjoint‖ ≤ L_A := by
      rw [LinearIsometryEquiv.norm_map]; exact hA_bd s hs
    exact ((A s).adjoint.le_opNorm (lam s)).trans
      (mul_le_mul hAdj_le (hMlam_bd s hs) (norm_nonneg _) hLA_nn)
  have hlam_b : lam b = gradient φ (x_star b) := by
    simpa only [intervalIntegral.integral_same, add_zero] using
      hlam_sol b (right_mem_Icc.mpr hab.le)
  have hlam_ac_d :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
      (x := lam) hab.le hlam'_int).mpr fun t ht ↦ by
        rw [hlam_b, intervalIntegral.integral_neg, sub_neg_eq_add]; exact hlam_sol t ht
  have hlam_ac : AbsolutelyContinuousOnInterval lam a b := hlam_ac_d.1
  have hQP_cont : ContinuousOn (fun s ↦ VectorField.lieBracket ℝ Q P (x_star s)) (Icc a b) := by
    have hvf : Continuous (VectorField.lieBracket ℝ Q P) :=
      (hDP_cont.clm_apply hQ.continuous).sub (hDQ_cont.clm_apply hP.continuous)
    exact hvf.comp_continuousOn hx_cont
  have hQP_bd : ∀ s ∈ Icc a b, ‖VectorField.lieBracket ℝ Q P (x_star s)‖ ≤ M_QP := fun s hs ↦ by
    rw [VectorField.lieBracket]
    refine (norm_sub_le _ _).trans ?_
    calc ‖fderiv ℝ P (x_star s) (Q (x_star s))‖ + ‖fderiv ℝ Q (x_star s) (P (x_star s))‖
      _ ≤ ‖fderiv ℝ P (x_star s)‖ * ‖Q (x_star s)‖ +
            ‖fderiv ℝ Q (x_star s)‖ * ‖P (x_star s)‖ :=
          add_le_add ((fderiv ℝ P (x_star s)).le_opNorm _) ((fderiv ℝ Q (x_star s)).le_opNorm _)
      _ ≤ M_QP := add_le_add (mul_le_mul (hLP_bd s hs) (hMQ_bd s hs) (norm_nonneg _) hLP_nn)
          (mul_le_mul (hLQ_bd s hs) (hMP_bd s hs) (norm_nonneg _) hLQ_nn)
  let B_rem : ℝ := L_A * M_lam * L_P * C_w + M_lam * M_P2 * (M_Q + U_bd * M_P) * C_w +
    M_lam * L_P * L_A * C_w
  let C_q : ℝ := (1 / 2 : ℝ) * M_lam * (M_Q2 + U_bd * M_P2) * (2 * M_P * C_w + (b - a) * C_w ^ 2)
  let C₄ : ℝ := (1 / 2 : ℝ) * ‖fderiv ℝ (fderiv ℝ φ) (x_star b)‖ * C_w ^ 2 + B_rem + C_q
  have hC₄_nn : 0 ≤ C₄ := by
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab.le
    dsimp only [C₄, B_rem, C_q]; positivity
  refine ⟨C₄, hC₄_nn, fun {h} hh_pos hh_lt ↦ ?_⟩
  have hsub_h : Icc (t₀ - h) (t₀ + h) ⊆ Ioo a b := fun t ht ↦
    hsub ⟨by linarith [ht.1, hh_lt], by linarith [ht.2, hh_lt]⟩
  have hsub_h_Icc : Icc (t₀ - h) (t₀ + h) ⊆ Icc a b := hsub_h.trans Ioo_subset_Icc_self
  have ha_lt_l : a < t₀ - h := (hsub_h ⟨le_rfl, by linarith⟩).1
  have hr_lt_b : t₀ + h < b := (hsub_h ⟨by linarith, le_rfl⟩).2
  have hg_int : IntegrableOn (fun s ↦ kelleyPulse t₀ h s • P (x_star s)) (Icc a b) :=
    integrableOn_smul_continuousOn (stronglyMeasurable_kelleyPulse t₀ h).aestronglyMeasurable
      (fun s _ ↦ abs_kelleyPulse_le_one t₀ h s) (hP.continuous.comp_continuousOn hx_cont)
  have hcar_y₁ := ODE.isCaratheodoryLipschitzOn_linear hab.le hA_meas hA_norm_int hg_int
  let y₁ : ℝ → E := hcar_y₁.forwardSol 0
  have hy₁_cont : ContinuousOn y₁ (Icc a b) := hcar_y₁.continuousOn_forwardSol 0
  have hy₁_sol : ∀ t ∈ Icc a b,
      y₁ t = ∫ s in a..t, (A s (y₁ s) + kelleyPulse t₀ h s • P (x_star s)) :=
    fun t ht ↦ by simpa only [zero_add] using hcar_y₁.forwardSol_eq_add_intervalIntegral 0 t ht
  have hy₁_ac : AbsolutelyContinuousOnInterval y₁ a b :=
    hcar_y₁.absolutelyContinuousOnInterval_forwardSol 0
  have hy₁_d : ∀ᵐ t ∂μ, HasDerivAt y₁ (A t (y₁ t) + kelleyPulse t₀ h t • P (x_star t)) t :=
    hcar_y₁.ae_hasDerivAt_forwardSol 0
  have hJ₂ := kelley_secondOrder_limit hQ hP hφ hab hδ₀ x₀ x_star u_star lam hu_meas hu_mem
    hu_int hx_cont hx_sol hlam_cont hlam_sol hswitch h_opt hh_pos hh_lt y₁ hy₁_cont hy₁_sol
  let w : ℝ → E := fun t ↦ y₁ t - kelleyHat t₀ h t • P (x_star t)
  have hhat_ac : AbsolutelyContinuousOnInterval (kelleyHat t₀ h) a b :=
    (lipschitzWith_kelleyHat t₀ h).lipschitzOnWith.absolutelyContinuousOnInterval
  have hPx_ac : AbsolutelyContinuousOnInterval (fun t ↦ P (x_star t)) a b :=
    hx_ac.comp_of_contDiffAt fun _ _ ↦ (hP.of_le (by norm_num)).contDiffAt
  have hhatP_ac : AbsolutelyContinuousOnInterval (fun t ↦ kelleyHat t₀ h t • P (x_star t)) a b :=
    (hhat_ac.prodMk hPx_ac).comp_of_contDiffAt (φ := fun q : ℝ × E ↦ q.1 • q.2)
      fun _ _ ↦ contDiff_smul.contDiffAt
  have hw_ac : AbsolutelyContinuousOnInterval w a b :=
    (hy₁_ac.prodMk hhatP_ac).comp_of_contDiffAt (φ := fun q : E × E ↦ q.1 - q.2)
      fun _ _ ↦ (contDiff_fst.sub contDiff_snd).contDiffAt
  have hhat_a : kelleyHat t₀ h a = 0 := kelleyHat_eq_zero_of_le_left ha_lt_l.le
  have hhat_b : kelleyHat t₀ h b = 0 := kelleyHat_eq_zero_of_right_le hr_lt_b.le
  have hy₁_a : y₁ a = 0 := by
    simpa only [intervalIntegral.integral_same] using hy₁_sol a (left_mem_Icc.mpr hab.le)
  have hw_a : w a = 0 := by rw [show w a = y₁ a - kelleyHat t₀ h a • P (x_star a) from rfl,
    hy₁_a, hhat_a, zero_smul, sub_zero]
  have hw_b : w b = y₁ b := by rw [show w b = y₁ b - kelleyHat t₀ h b • P (x_star b) from rfl,
    hhat_b, zero_smul, sub_zero]
  have hw_d_ae : ∀ᵐ t ∂μ, HasDerivAt w
      (A t (w t) - kelleyHat t₀ h t • VectorField.lieBracket ℝ Q P (x_star t)) t := by
    have hhat_d : ∀ᵐ t ∂μ, HasDerivAt (kelleyHat t₀ h) (kelleyPulse t₀ h t) t :=
      ae_restrict_of_ae (ae_hasDerivAt_kelleyHat hh_pos)
    filter_upwards [hy₁_d, hx_ac_d.2, hhat_d] with t hy_d hx_d hh_d
    have hP_d : HasDerivAt (fun s ↦ P (x_star s))
        (fderiv ℝ P (x_star t) (Q (x_star t) + u_star t • P (x_star t))) t :=
      (hP.differentiable two_ne_zero (x_star t)).hasFDerivAt.comp_hasDerivAt t hx_d
    have hsub_d := hy_d.sub (hh_d.smul hP_d)
    refine hsub_d.congr_deriv ?_
    have hy_split : y₁ t = w t + kelleyHat t₀ h t • P (x_star t) := by dsimp [w]; abel
    rw [hy_split, map_add, map_smul]
    simp only [A, VectorField.lieBracket, add_apply, smul_apply, map_add, map_smul, smul_add,
      smul_sub]
    abel
  have hw_sol : ∀ t ∈ Icc a b, w t = 0 +
      ∫ s in a..t, (A s (w s) - kelleyHat t₀ h s • VectorField.lieBracket ℝ Q P (x_star s)) := by
    have hlin_w : IntegrableOn (fun s ↦
        A s (w s) - kelleyHat t₀ h s • VectorField.lieBracket ℝ Q P (x_star s)) (Icc a b) := by
      have hg2 : IntegrableOn
          (fun s ↦ -(kelleyHat t₀ h s • VectorField.lieBracket ℝ Q P (x_star s))) (Icc a b) :=
        ((lipschitzWith_kelleyHat t₀ h).continuous.continuousOn.smul
          hQP_cont).integrableOn_Icc.neg
      have hcar_w := ODE.isCaratheodoryLipschitzOn_linear hab.le hA_meas hA_norm_int hg2
      simpa only [sub_eq_add_neg] using
        hcar_w.integrableOn_comp (uIcc_of_le hab.le ▸ hw_ac.continuousOn)
    have hback := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hab.le hlin_w).mp ⟨hw_ac, hw_d_ae⟩
    intro t ht; rw [← hw_a]; exact hback t ht
  have hw_bd : ∀ t ∈ Icc a b, ‖w t‖ ≤ C_w * h ^ 2 :=
    kelley_goh_w_gronwall hab hh_pos hsub_h_Icc hLA_nn hMQP_nn rfl hA_meas hA_bd hA_norm_int
      hQP_cont hQP_bd (uIcc_of_le hab.le ▸ hw_ac.continuousOn) hw_a hw_sol
  -- Step 2(a): terminal bound
  have hterm_bd : |(1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ φ) (x_star b) (y₁ b) (y₁ b)| ≤
      (1 / 2 : ℝ) * ‖fderiv ℝ (fderiv ℝ φ) (x_star b)‖ * C_w ^ 2 * h ^ 4 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← Real.norm_eq_abs]
    have hyb : ‖y₁ b‖ ≤ C_w * h ^ 2 := by
      simpa only [hw_b] using hw_bd b (right_mem_Icc.mpr hab.le)
    have hnorm := ((fderiv ℝ (fderiv ℝ φ) (x_star b)).le_opNorm₂ (y₁ b) (y₁ b))
    calc (1 / 2 : ℝ) * ‖fderiv ℝ (fderiv ℝ φ) (x_star b) (y₁ b) (y₁ b)‖
      _ ≤ (1 / 2 : ℝ) * (‖fderiv ℝ (fderiv ℝ φ) (x_star b)‖ * ‖y₁ b‖ * ‖y₁ b‖) :=
          mul_le_mul_of_nonneg_left hnorm (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (‖fderiv ℝ (fderiv ℝ φ) (x_star b)‖ * (C_w * h ^ 2) * (C_w * h ^ 2)) := by
          gcongr
      _ = (1 / 2 : ℝ) * ‖fderiv ℝ (fderiv ℝ φ) (x_star b)‖ * C_w ^ 2 * h ^ 4 := by ring
  -- Step 2(b): integration by parts on the middle integral
  have hDPx_cont : ContinuousOn (fun t ↦ fderiv ℝ P (x_star t) (P (x_star t))) (Icc a b) :=
    (hDP_cont.comp_continuousOn hx_cont).clm_apply (hP.continuous.comp_continuousOn hx_cont)
  have hDPw_cont : ContinuousOn (fun t ↦ fderiv ℝ P (x_star t) (w t)) (Icc a b) :=
    (hDP_cont.comp_continuousOn hx_cont).clm_apply (uIcc_of_le hab.le ▸ hw_ac.continuousOn)
  have hmid_split :
      (∫ t in a..b, kelleyPulse t₀ h t * inner ℝ (lam t) (fderiv ℝ P (x_star t) (y₁ t))) =
      (∫ t in a..b, inner ℝ (lam t) (fderiv ℝ P (x_star t) (P (x_star t))) *
        (kelleyHat t₀ h t * kelleyPulse t₀ h t)) +
      (∫ t in a..b, inner ℝ (lam t) (fderiv ℝ P (x_star t) (w t)) * kelleyPulse t₀ h t) := by
    have hcongr :
        (∫ t in a..b, kelleyPulse t₀ h t * inner ℝ (lam t) (fderiv ℝ P (x_star t) (y₁ t))) =
        ∫ t in a..b,
          (inner ℝ (lam t) (fderiv ℝ P (x_star t) (P (x_star t))) *
              (kelleyHat t₀ h t * kelleyPulse t₀ h t) +
            inner ℝ (lam t) (fderiv ℝ P (x_star t) (w t)) * kelleyPulse t₀ h t) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hy_eq : y₁ t = kelleyHat t₀ h t • P (x_star t) + w t := by dsimp [w]; abel
      rw [hy_eq, map_add, map_smul, inner_add_right, inner_smul_right]; ring
    have hint_a : IntervalIntegrable
        (fun t ↦ inner ℝ (lam t) (fderiv ℝ P (x_star t) (P (x_star t))) *
          (kelleyHat t₀ h t * kelleyPulse t₀ h t)) volume a b := by
      have hcont := (continuous_inner.comp_continuousOn (hlam_cont.prodMk hDPx_cont)).mul
        (lipschitzWith_kelleyHat t₀ h).continuous.continuousOn
      have hint_on := integrableOn_smul_continuousOn
        (stronglyMeasurable_kelleyPulse t₀ h).aestronglyMeasurable
        (fun s _ ↦ abs_kelleyPulse_le_one t₀ h s) hcont
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab.le]
      refine hint_on.congr_fun (fun s _ ↦ ?_) measurableSet_Icc
      simp only [smul_eq_mul, Function.comp_apply, Pi.mul_apply]; ring
    have hint_b : IntervalIntegrable
        (fun t ↦ inner ℝ (lam t) (fderiv ℝ P (x_star t) (w t)) * kelleyPulse t₀ h t)
        volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab.le]
      refine (integrableOn_smul_continuousOn
        (stronglyMeasurable_kelleyPulse t₀ h).aestronglyMeasurable
        (fun s _ ↦ abs_kelleyPulse_le_one t₀ h s)
        (continuous_inner.comp_continuousOn (hlam_cont.prodMk hDPw_cont))).congr_fun
        (fun s _ ↦ by simp only [smul_eq_mul, Function.comp_apply]; ring) measurableSet_Icc
    rw [hcongr, intervalIntegral.integral_add hint_a hint_b]
  let ψ₁ : ℝ → ℝ := fun t ↦ inner ℝ (lam t) (fderiv ℝ P (x_star t) (P (x_star t)))
  let ψ₁' : ℝ → ℝ := fun t ↦
    inner ℝ (-((A t).adjoint (lam t))) (fderiv ℝ P (x_star t) (P (x_star t))) +
      inner ℝ (lam t)
        (fderiv ℝ (fun y ↦ fderiv ℝ P y (P y)) (x_star t) (Q (x_star t) + u_star t • P (x_star t)))
  have hDPx_ac :
      AbsolutelyContinuousOnInterval (fun t ↦ fderiv ℝ P (x_star t) (P (x_star t))) a b :=
    hx_ac.comp_of_contDiffAt fun _ _ ↦
      ((hP.fderiv_right (m := 1) (by norm_num)).clm_apply (hP.of_le (by norm_num))).contDiffAt
  have hψ₁_ac : AbsolutelyContinuousOnInterval ψ₁ a b :=
    (hlam_ac.prodMk hDPx_ac).comp_of_contDiffAt (φ := fun q : E × E ↦ inner ℝ q.1 q.2)
      fun _ _ ↦ contDiff_inner.contDiffAt
  have hψ₁_d : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt ψ₁ (ψ₁' t) t := by
    apply ae_uIoc_of_ae_restrict_Icc hab.le
    filter_upwards [hlam_ac_d.2, hx_ac_d.2] with t hlam_d hx_d
    have hcomp_diff : DifferentiableAt ℝ (fun y ↦ fderiv ℝ P y (P y)) (x_star t) :=
      ((hP.contDiffAt.hasFDerivAt_fderiv le_rfl).differentiableAt.clm_apply
        (hP.differentiable two_ne_zero (x_star t)))
    exact (hlam_d.inner ℝ (hcomp_diff.hasFDerivAt.comp_hasDerivAt t hx_d)).congr_deriv
      (add_comm _ _)
  have hhat_sq_ac : AbsolutelyContinuousOnInterval (fun t ↦ (1 / 2 : ℝ) * (kelleyHat t₀ h t) ^ 2)
      a b :=
    hhat_ac.comp_of_contDiffAt (φ := fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2)
      fun _ _ ↦ (contDiff_const.mul (contDiff_id.pow 2)).contDiffAt
  have hhat_sq_d : ∀ᵐ t, t ∈ uIoc a b →
      HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (kelleyHat t₀ h s) ^ 2)
        (kelleyHat t₀ h t * kelleyPulse t₀ h t) t := by
    filter_upwards [ae_hasDerivAt_kelleyHat hh_pos] with t ht _
    refine ((ht.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv ?_; simp; ring
  have hibp₁ : (∫ t in a..b, ψ₁ t * (kelleyHat t₀ h t * kelleyPulse t₀ h t)) =
      -(1 / 2 : ℝ) * ∫ t in a..b, (kelleyHat t₀ h t) ^ 2 * ψ₁' t := by
    have hraw := hψ₁_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hhat_sq_ac hψ₁_d hhat_sq_d
    simp only [hhat_a, hhat_b, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_self, zero_sub] at hraw
    rw [hraw, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  let ψ₂ : ℝ → ℝ := fun t ↦ inner ℝ (lam t) (fderiv ℝ P (x_star t) (w t))
  let ψ₂_err : ℝ → ℝ := fun t ↦
    inner ℝ (-((A t).adjoint (lam t))) (fderiv ℝ P (x_star t) (w t)) +
      inner ℝ (lam t)
        (fderiv ℝ (fderiv ℝ P) (x_star t) (Q (x_star t) + u_star t • P (x_star t)) (w t) +
          fderiv ℝ P (x_star t) (A t (w t)))
  let ψ₂' : ℝ → ℝ := fun t ↦
    ψ₂_err t - kelleyHat t₀ h t * inner ℝ (lam t)
      (fderiv ℝ P (x_star t) (VectorField.lieBracket ℝ Q P (x_star t)))
  have hDPw_ac : AbsolutelyContinuousOnInterval (fun t ↦ fderiv ℝ P (x_star t) (w t)) a b := by
    have hDP_c1 : ContDiff ℝ 1 (fun q : E × E ↦ fderiv ℝ P q.1 q.2) :=
      ((hP.fderiv_right (m := 1) (by norm_num)).comp contDiff_fst).clm_apply contDiff_snd
    exact (hx_ac.prodMk hw_ac).comp_of_contDiffAt fun _ _ ↦ hDP_c1.contDiffAt
  have hψ₂_ac : AbsolutelyContinuousOnInterval ψ₂ a b :=
    (hlam_ac.prodMk hDPw_ac).comp_of_contDiffAt (φ := fun q : E × E ↦ inner ℝ q.1 q.2)
      fun _ _ ↦ contDiff_inner.contDiffAt
  have hψ₂_d : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt ψ₂ (ψ₂' t) t := by
    apply ae_uIoc_of_ae_restrict_Icc hab.le
    filter_upwards [hlam_ac_d.2, hx_ac_d.2, hw_d_ae] with t hlam_d hx_d hw_d
    have hDP_d : HasDerivAt (fun s ↦ fderiv ℝ P (x_star s))
        (fderiv ℝ (fderiv ℝ P) (x_star t) (Q (x_star t) + u_star t • P (x_star t))) t :=
      (hP.contDiffAt.hasFDerivAt_fderiv le_rfl).comp_hasDerivAt t hx_d
    refine (hlam_d.inner ℝ (hDP_d.clm_apply hw_d)).congr_deriv ?_
    dsimp only [ψ₂', ψ₂_err]
    simp only [map_sub, map_smul, inner_sub_right, inner_smul_right, inner_add_right]; ring
  have hlin_int : IntervalIntegrable (fun t ↦ (kelleyHat t₀ h t) ^ 2 *
      inner ℝ (lam t) (fderiv ℝ P (x_star t) (VectorField.lieBracket ℝ Q P (x_star t))))
      volume a b :=
    (((lipschitzWith_kelleyHat t₀ h).continuous.continuousOn.pow 2).mul
      (continuous_inner.comp_continuousOn
        (hlam_cont.prodMk ((hDP_cont.comp_continuousOn hx_cont).clm_apply
          hQP_cont)))).intervalIntegrable_of_Icc hab.le
  have h_err_int : IntervalIntegrable (fun t ↦ kelleyHat t₀ h t * ψ₂_err t) volume a b := by
    have hψ₂_int := hψ₂_ac.intervalIntegrable_of_ae_hasDerivAt hψ₂_d
    have heq_f : (fun t ↦ kelleyHat t₀ h t * ψ₂_err t) = fun t ↦
        ψ₂' t * kelleyHat t₀ h t + (kelleyHat t₀ h t) ^ 2 *
          inner ℝ (lam t) (fderiv ℝ P (x_star t) (VectorField.lieBracket ℝ Q P (x_star t))) := by
      ext t; dsimp only [ψ₂']; ring
    rw [heq_f]
    exact (hψ₂_int.mul_continuousOn (lipschitzWith_kelleyHat t₀ h).continuous.continuousOn).add
      hlin_int
  have hibp₂ : (∫ t in a..b, ψ₂ t * kelleyPulse t₀ h t) =
      (∫ t in a..b, (kelleyHat t₀ h t) ^ 2 *
        inner ℝ (lam t) (fderiv ℝ P (x_star t) (VectorField.lieBracket ℝ Q P (x_star t)))) -
      ∫ t in a..b, kelleyHat t₀ h t * ψ₂_err t := by
    have hraw' := hψ₂_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hhat_ac hψ₂_d
      ((ae_hasDerivAt_kelleyHat hh_pos).mono fun t ht _ ↦ ht)
    simp only [hhat_a, hhat_b, mul_zero, sub_self, zero_sub] at hraw'
    rw [hraw', show (∫ t in a..b, ψ₂' t * kelleyHat t₀ h t) =
        ∫ t in a..b, (kelleyHat t₀ h t * ψ₂_err t - (kelleyHat t₀ h t) ^ 2 *
          inner ℝ (lam t) (fderiv ℝ P (x_star t) (VectorField.lieBracket ℝ Q P (x_star t)))) by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_; dsimp only [ψ₂']; ring,
      intervalIntegral.integral_sub h_err_int hlin_int]
    ring
  have hψ₂_err_bd : |∫ t in a..b, kelleyHat t₀ h t * ψ₂_err t| ≤ B_rem * h ^ 4 := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm hab.le).trans ?_
    have hhat_int : IntervalIntegrable (fun t ↦ (B_rem * h ^ 2) * kelleyHat t₀ h t) volume a b :=
      continuous_const.mul (lipschitzWith_kelleyHat t₀ h).continuous |>.intervalIntegrable a b
    have hmono := intervalIntegral.integral_mono_on hab.le h_err_int.norm hhat_int fun t ht ↦ ?_
    · rw [intervalIntegral.integral_const_mul, integral_kelleyHat hh_pos.le hsub_h_Icc] at hmono
      exact hmono.trans_eq (by ring)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kelleyHat_nonneg t₀ h t)]
      have hψ_le : |ψ₂_err t| ≤ B_rem * h ^ 2 :=
        kelley_goh_psi2_err_pt_bd hMP2_nn hLP_nn hMlam_nn hLA_nn hU_nn
          (hMQ_bd t ht) (hMP_bd t ht) (hLP_bd t ht) (hMP2_bd t ht) (hMlam_bd t ht)
          (hU_bd t ht) (hA_bd t ht) (hw_bd t ht)
      exact (mul_le_mul_of_nonneg_left hψ_le (kelleyHat_nonneg t₀ h t)).trans_eq (by ring)
  -- Step 2(c): quadratic second-variation error bound around `kelleyHat • P(x_star)`
  let Q_fun : ℝ → ℝ := fun t ↦ inner ℝ (lam t)
    (fderiv ℝ (fderiv ℝ Q) (x_star t) (y₁ t) (y₁ t) +
      u_star t • fderiv ℝ (fderiv ℝ P) (x_star t) (y₁ t) (y₁ t))
  let Q_main : ℝ → ℝ := fun t ↦ (kelleyHat t₀ h t) ^ 2 * inner ℝ (lam t)
    (fderiv ℝ (fderiv ℝ Q) (x_star t) (P (x_star t)) (P (x_star t)) +
      u_star t • fderiv ℝ (fderiv ℝ P) (x_star t) (P (x_star t)) (P (x_star t)))
  have hQ_int : IntervalIntegrable Q_fun volume a b := by
    have hQ2c := ((hD2Q_cont.comp_continuousOn hx_cont).clm_apply hy₁_cont).clm_apply hy₁_cont
    have hP2c := ((hD2P_cont.comp_continuousOn hx_cont).clm_apply hy₁_cont).clm_apply hy₁_cont
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab.le]
    refine ((continuous_inner.comp_continuousOn (hlam_cont.prodMk hQ2c)).integrableOn_Icc.add
      (integrableOn_smul_continuousOn hu_meas hU_bd
        (continuous_inner.comp_continuousOn (hlam_cont.prodMk hP2c)))).congr_fun
      (fun s _ ↦ by dsimp [Q_fun]; rw [inner_add_right, inner_smul_right]) measurableSet_Icc
  have hQm_int : IntervalIntegrable Q_main volume a b := by
    have hPc := hP.continuous.comp_continuousOn hx_cont
    have hQ2c := ((hD2Q_cont.comp_continuousOn hx_cont).clm_apply hPc).clm_apply hPc
    have hP2c := ((hD2P_cont.comp_continuousOn hx_cont).clm_apply hPc).clm_apply hPc
    have hhat2 : ContinuousOn (fun t ↦ (kelleyHat t₀ h t) ^ 2) (Icc a b) :=
      ((lipschitzWith_kelleyHat t₀ h).continuous.pow 2).continuousOn
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab.le]
    refine (((hhat2.mul (continuous_inner.comp_continuousOn
        (hlam_cont.prodMk hQ2c))).integrableOn_Icc).add
      (integrableOn_smul_continuousOn hu_meas hU_bd
        (hhat2.mul (continuous_inner.comp_continuousOn
          (hlam_cont.prodMk hP2c))))).congr_fun
      (fun s _ ↦ by dsimp [Q_main]; rw [inner_add_right, inner_smul_right, mul_add]; ring)
      measurableSet_Icc
  have hquad_bd : |(1 / 2 : ℝ) * (∫ t in a..b, Q_fun t) -
      (1 / 2 : ℝ) * (∫ t in a..b, Q_main t)| ≤ C_q * h ^ 4 :=
    kelley_goh_quad_bound hab hh_pos hsub_h_Icc hMQ2_nn hMP2_nn hMlam_nn hU_nn rfl
      hMP_bd hMQ2_bd hMP2_bd hMlam_bd hU_bd (fun _ ↦ rfl) hw_bd
      (fun _ ↦ rfl) (fun _ ↦ rfl) hQ_int hQm_int
  -- Combine all pieces and invoke `switchingBracketP_identity`
  have hmain_id : -(1 / 2 : ℝ) * (∫ t in a..b, (kelleyHat t₀ h t) ^ 2 * ψ₁' t) +
      (∫ t in a..b, (kelleyHat t₀ h t) ^ 2 *
        inner ℝ (lam t) (fderiv ℝ P (x_star t) (VectorField.lieBracket ℝ Q P (x_star t)))) +
      (1 / 2 : ℝ) * (∫ t in a..b, Q_main t) =
      (1 / 2 : ℝ) * (∫ t in a..b, (kelleyHat t₀ h t) ^ 2 *
        (-inner ℝ (lam t) (switchingBracketP (fun z _ ↦ Q z) P (x_star t) 0))) := by
    have hψ₁'_int : IntervalIntegrable (fun t ↦ (kelleyHat t₀ h t) ^ 2 * ψ₁' t) volume a b := by
      have h_eq : (fun t ↦ (kelleyHat t₀ h t) ^ 2 * ψ₁' t) =
          fun t ↦ 2 * (ψ₁' t * ((1 / 2 : ℝ) * (kelleyHat t₀ h t) ^ 2)) := by
        ext t; ring
      rw [h_eq]
      exact ((hψ₁_ac.intervalIntegrable_of_ae_hasDerivAt hψ₁_d).mul_continuousOn
        hhat_sq_ac.continuousOn).const_mul 2
    have hdp_int : IntervalIntegrable (fun t ↦ (kelleyHat t₀ h t) ^ 2 *
        inner ℝ (lam t) (fderiv ℝ P (x_star t) (VectorField.lieBracket ℝ Q P (x_star t))))
        volume a b :=
      hlin_int
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hψ₁'_int.const_mul _) hdp_int,
      ← intervalIntegral.integral_add ((hψ₁'_int.const_mul _).add hdp_int) (hQm_int.const_mul _),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hid := switchingBracketP_identity hQ hP (x_star t) (lam t) (u_star t)
    calc -(1 / 2 : ℝ) * ((kelleyHat t₀ h t) ^ 2 * ψ₁' t) +
          (kelleyHat t₀ h t) ^ 2 *
            inner ℝ (lam t) (fderiv ℝ P (x_star t) (VectorField.lieBracket ℝ Q P (x_star t))) +
          (1 / 2 : ℝ) * Q_main t
      _ = (1 / 2 : ℝ) * (kelleyHat t₀ h t) ^ 2 *
            (-ψ₁' t +
              2 * inner ℝ (lam t)
                (fderiv ℝ P (x_star t) (VectorField.lieBracket ℝ Q P (x_star t))) +
              inner ℝ (lam t)
                (fderiv ℝ (fderiv ℝ Q) (x_star t) (P (x_star t)) (P (x_star t)) +
                  u_star t • fderiv ℝ (fderiv ℝ P) (x_star t) (P (x_star t)) (P (x_star t)))) := by
          dsimp only [ψ₁', Q_main]; ring
      _ = (1 / 2 : ℝ) * (kelleyHat t₀ h t) ^ 2 *
            (-inner ℝ (lam t) (switchingBracketP (fun z _ ↦ Q z) P (x_star t) 0)) := by
          dsimp only [ψ₁', A]; rw [hid]
      _ = (1 / 2 : ℝ) * ((kelleyHat t₀ h t) ^ 2 *
            (-inner ℝ (lam t) (switchingBracketP (fun z _ ↦ Q z) P (x_star t) 0))) := by ring
  have h1 := (abs_le.mp hterm_bd).2
  have h2 := (abs_le.mp hψ₂_err_bd).1
  have h3 := (abs_le.mp hquad_bd).2
  have hC₄_eq : C₄ * h ^ 4 =
      ((1 / 2 : ℝ) * ‖fderiv ℝ (fderiv ℝ φ) (x_star b)‖ * C_w ^ 2 + B_rem + C_q) * h ^ 4 := rfl
  rw [hmid_split, hibp₁, hibp₂] at hJ₂
  linarith [hJ₂, hmain_id, h1, h2, h3, hC₄_eq]

/-- **Goh transformation and $O(h^4)$ bracket reduction for singular arcs.** Applying
`w = y₁ - kelleyHat t₀ h • P(x_star)` to the second-order needle-pulse variational limit produces
a uniform constant `C₄ ≥ 0` (independent of `h ∈ (0, r)`) such that
`0 ≤ (1 / 2) ∫ a..b, (kelleyHat t₀ h t)^2 (-⟪lam t, [P, [Q, P]](x_star t)⟫) + C₄ * h^4`. -/
theorem kelley_goh_transform_ineq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Q P : E → E} (hQ : ContDiff ℝ 2 Q) (hP : ContDiff ℝ 2 P)
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    {a b t₀ r δ₀ uMin uMax : ℝ} (hab : a < b)
    (hsub : Ioo (t₀ - r) (t₀ + r) ⊆ Ioo a b) (hδ₀ : 0 < δ₀)
    (x₀ : E) (x_star : ℝ → E) (u_star : ℝ → ℝ) (lam : ℝ → E)
    (hu_meas : AEStronglyMeasurable u_star (volume.restrict (Icc a b)))
    (hu_mem : ∀ t ∈ Icc a b, u_star t ∈ Icc uMin uMax)
    (hu_int : ∀ t ∈ Ioo (t₀ - r) (t₀ + r), u_star t ∈ Icc (uMin + δ₀) (uMax - δ₀))
    (hx_cont : ContinuousOn x_star (Icc a b))
    (hx_sol : ∀ t ∈ Icc a b,
      x_star t = x₀ + ∫ s in a..t, (Q (x_star s) + u_star s • P (x_star s)))
    (hlam_cont : ContinuousOn lam (Icc a b))
    (hlam_sol : ∀ t ∈ Icc a b, lam t = gradient φ (x_star b) +
      ∫ s in t..b, (fderiv ℝ Q (x_star s) + u_star s • fderiv ℝ P (x_star s)).adjoint (lam s))
    (hswitch : ∀ t ∈ Ioo (t₀ - r) (t₀ + r), switchingFun P x_star lam t = 0)
    (h_opt : ∀ (u : ℝ → ℝ) (x : ℝ → E),
      AEStronglyMeasurable u (volume.restrict (Icc a b)) →
      (∀ t ∈ Icc a b, u t ∈ Icc uMin uMax) →
      ContinuousOn x (Icc a b) →
      (∀ t ∈ Icc a b, x t = x₀ + ∫ s in a..t, (Q (x s) + u s • P (x s))) →
      φ (x_star b) ≤ φ (x b)) :
    ∃ C₄ : ℝ, 0 ≤ C₄ ∧ ∀ {h : ℝ}, 0 < h → h < r →
      0 ≤ (1 / 2 : ℝ) * (∫ t in a..b, (kelleyHat t₀ h t) ^ 2 *
        (-inner ℝ (lam t) (switchingBracketP (fun z _ ↦ Q z) P (x_star t) 0))) + C₄ * h ^ 4 := by
  let K₁ : Set E := x_star '' Icc a b
  have hK₁_cpt : IsCompact K₁ := isCompact_Icc.image_of_continuousOn hx_cont
  have hx_in_K₁ : ∀ t ∈ Icc a b, x_star t ∈ K₁ := fun t ht ↦ mem_image_of_mem x_star ht
  have hDQ_cont : Continuous (fderiv ℝ Q) := hQ.continuous_fderiv two_ne_zero
  have hDP_cont : Continuous (fderiv ℝ P) := hP.continuous_fderiv two_ne_zero
  have hD2Q_cont : Continuous (fderiv ℝ (fderiv ℝ Q)) :=
    ((hQ.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous
  have hD2P_cont : Continuous (fderiv ℝ (fderiv ℝ P)) :=
    ((hP.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous
  obtain ⟨MQ₀, hMQ₀⟩ := hK₁_cpt.exists_bound_of_continuousOn hQ.continuous.continuousOn
  obtain ⟨MP₀, hMP₀⟩ := hK₁_cpt.exists_bound_of_continuousOn hP.continuous.continuousOn
  obtain ⟨LQ₀, hLQ₀⟩ := hK₁_cpt.exists_bound_of_continuousOn hDQ_cont.continuousOn
  obtain ⟨LP₀, hLP₀⟩ := hK₁_cpt.exists_bound_of_continuousOn hDP_cont.continuousOn
  obtain ⟨MQ2₀, hMQ2₀⟩ := hK₁_cpt.exists_bound_of_continuousOn hD2Q_cont.continuousOn
  obtain ⟨MP2₀, hMP2₀⟩ := hK₁_cpt.exists_bound_of_continuousOn hD2P_cont.continuousOn
  obtain ⟨Mlam₀, hMlam₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hlam_cont
  have hU_bd : ∀ t ∈ Icc a b, |u_star t| ≤ max |uMin| |uMax| := fun t ht ↦ by
    have hm := hu_mem t ht; rw [abs_le]
    exact ⟨by linarith [hm.1, neg_le_abs uMin, le_max_left |uMin| |uMax|],
      by linarith [hm.2, le_abs_self uMax, le_max_right |uMin| |uMax|]⟩
  exact kelley_goh_transform_ineq_aux hQ hP hφ hab hsub hδ₀ x₀ x_star u_star lam
    hu_meas hu_mem hu_int hx_cont hx_sol hlam_cont hlam_sol hswitch h_opt
    (le_max_right MQ₀ 0) (le_max_right MP₀ 0) (le_max_right LQ₀ 0) (le_max_right LP₀ 0)
    (le_max_right MQ2₀ 0) (le_max_right MP2₀ 0) (le_max_right Mlam₀ 0)
    (le_trans (abs_nonneg uMin) (le_max_left _ _))
    (fun t ht ↦ (hMQ₀ _ (hx_in_K₁ t ht)).trans (le_max_left _ _))
    (fun t ht ↦ (hMP₀ _ (hx_in_K₁ t ht)).trans (le_max_left _ _))
    (fun t ht ↦ (hLQ₀ _ (hx_in_K₁ t ht)).trans (le_max_left _ _))
    (fun t ht ↦ (hLP₀ _ (hx_in_K₁ t ht)).trans (le_max_left _ _))
    (fun t ht ↦ (hMQ2₀ _ (hx_in_K₁ t ht)).trans (le_max_left _ _))
    (fun t ht ↦ (hMP2₀ _ (hx_in_K₁ t ht)).trans (le_max_left _ _))
    (fun t ht ↦ (hMlam₀ t ht).trans (le_max_left _ _))
    hU_bd

/-- **Kelley's generalized Legendre–Clebsch necessary condition (local $C^2$ form).**
Along an interior singular arc `(t₀ - r, t₀ + r) ⊆ (a, b)` of a free-endpoint Mayer optimal
control problem `x'(t) = Q(x(t)) + u(t) • P(x(t))` on `[a, b]` minimizing `φ(x b)`,
`-⟪lam t₀, [P, [Q, P]](x_star t₀)⟫ ≥ 0`. -/
theorem kelley_legendreClebsch_freeEndpoint_local {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Q P : E → E} (hQ : ContDiff ℝ 2 Q) (hP : ContDiff ℝ 2 P)
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    {a b t₀ r δ₀ uMin uMax : ℝ} (hab : a < b) (ht₀ : t₀ ∈ Ioo a b) (hr : 0 < r)
    (hsub : Ioo (t₀ - r) (t₀ + r) ⊆ Ioo a b) (hδ₀ : 0 < δ₀)
    (x₀ : E) (x_star : ℝ → E) (u_star : ℝ → ℝ) (lam : ℝ → E)
    (hu_meas : AEStronglyMeasurable u_star (volume.restrict (Icc a b)))
    (hu_mem : ∀ t ∈ Icc a b, u_star t ∈ Icc uMin uMax)
    (hu_int : ∀ t ∈ Ioo (t₀ - r) (t₀ + r), u_star t ∈ Icc (uMin + δ₀) (uMax - δ₀))
    (hx_cont : ContinuousOn x_star (Icc a b))
    (hx_sol : ∀ t ∈ Icc a b,
      x_star t = x₀ + ∫ s in a..t, (Q (x_star s) + u_star s • P (x_star s)))
    (hlam_cont : ContinuousOn lam (Icc a b))
    (hlam_sol : ∀ t ∈ Icc a b, lam t = gradient φ (x_star b) +
      ∫ s in t..b, (fderiv ℝ Q (x_star s) + u_star s • fderiv ℝ P (x_star s)).adjoint (lam s))
    (hswitch : ∀ t ∈ Ioo (t₀ - r) (t₀ + r), switchingFun P x_star lam t = 0)
    (h_opt : ∀ (u : ℝ → ℝ) (x : ℝ → E),
      AEStronglyMeasurable u (volume.restrict (Icc a b)) →
      (∀ t ∈ Icc a b, u t ∈ Icc uMin uMax) →
      ContinuousOn x (Icc a b) →
      (∀ t ∈ Icc a b, x t = x₀ + ∫ s in a..t, (Q (x s) + u s • P (x s))) →
      φ (x_star b) ≤ φ (x b)) :
    0 ≤ -inner ℝ (lam t₀) (switchingBracketP (fun z _ ↦ Q z) P (x_star t₀) 0) := by
  obtain ⟨C₄, hC₄_nn, hineq⟩ := kelley_goh_transform_ineq hQ hP hφ hab hsub hδ₀ x₀
    x_star u_star lam hu_meas hu_mem hu_int hx_cont hx_sol hlam_cont hlam_sol hswitch h_opt
  let κ : ℝ → ℝ := fun t ↦ -inner ℝ (lam t) (switchingBracketP (fun z _ ↦ Q z) P (x_star t) 0)
  by_contra hneg
  push Not at hneg
  let η : ℝ := -κ t₀
  have hη : 0 < η := neg_pos.mpr hneg
  have hDP_c1 : ContDiff ℝ 1 (fderiv ℝ P) := hP.fderiv_right (m := 1) (by norm_num)
  have hDQ_c1 : ContDiff ℝ 1 (fderiv ℝ Q) := hQ.fderiv_right (m := 1) (by norm_num)
  have hB1_c1 : ContDiff ℝ 1 (VectorField.lieBracket ℝ Q P) :=
    (hDP_c1.clm_apply (hQ.of_le (by norm_num))).sub (hDQ_c1.clm_apply (hP.of_le (by norm_num)))
  have hBP_cont : Continuous (fun z : E ↦ switchingBracketP (fun w _ ↦ Q w) P z 0) := by
    have heq : (fun z : E ↦ switchingBracketP (fun w _ ↦ Q w) P z 0) =
        VectorField.lieBracket ℝ P (VectorField.lieBracket ℝ Q P) := by
      ext z; rfl
    rw [heq]
    exact ((hB1_c1.continuous_fderiv one_ne_zero).clm_apply hP.continuous).sub
      ((hP.continuous_fderiv two_ne_zero).clm_apply hB1_c1.continuous)
  have hκ_cont : ContinuousOn κ (Icc a b) :=
    (continuous_inner.comp_continuousOn
      (hlam_cont.prodMk (hBP_cont.comp_continuousOn hx_cont))).neg
  have hκ_at : ContinuousAt κ t₀ := hκ_cont.continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.continuousAt_iff.mp hκ_at (η / 2) (half_pos hη)
  let h : ℝ := min (r / 2) (min (δ / 2) (η / (12 * (C₄ + 1))))
  have hh_pos : 0 < h := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hh_lt : h < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hh_δ : h < δ :=
    (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ_pos))
  have hh_C4 : C₄ * h < η / 6 := by
    have h1 : h ≤ η / (12 * (C₄ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hden_pos : 0 < η / (12 * (C₄ + 1)) :=
      div_pos hη (mul_pos (by norm_num) (by linarith [hC₄_nn]))
    calc C₄ * h ≤ C₄ * (η / (12 * (C₄ + 1))) := mul_le_mul_of_nonneg_left h1 hC₄_nn
      _ < (C₄ + 1) * (η / (12 * (C₄ + 1))) := mul_lt_mul_of_pos_right (lt_add_one C₄) hden_pos
      _ = η / 12 := by field_simp [show C₄ + 1 ≠ 0 by linarith [hC₄_nn]]
      _ < η / 6 := by linarith
  have hsub_h : Icc (t₀ - h) (t₀ + h) ⊆ Icc a b :=
    fun t ht ↦ Ioo_subset_Icc_self (hsub ⟨by linarith [ht.1, hh_lt], by linarith [ht.2, hh_lt]⟩)
  have hκ_le : ∀ t ∈ Icc a b, (kelleyHat t₀ h t) ^ 2 * κ t ≤ (kelleyHat t₀ h t) ^ 2 * (-η / 2) := by
    intro t _
    by_cases hmem : t ∈ Ioo (t₀ - h) (t₀ + h)
    · have hdist : dist t t₀ < δ := by
        rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith [hmem.1, hmem.2, hh_δ]
      have hκ_t : κ t ≤ -η / 2 := by
        have hlt := hδ_lt hdist
        rw [Real.dist_eq, abs_lt] at hlt
        linarith [hlt.2]
      exact mul_le_mul_of_nonneg_left hκ_t (sq_nonneg _)
    · rw [kelleyHat_eq_zero_of_notMem hmem]; simp
  have hstep : 0 ≤ (1 / 2 : ℝ) * (∫ t in a..b, (kelleyHat t₀ h t) ^ 2 * κ t) + C₄ * h ^ 4 :=
    hineq hh_pos hh_lt
  have hint_mono : (∫ t in a..b, (kelleyHat t₀ h t) ^ 2 * κ t) ≤
      ∫ t in a..b, (kelleyHat t₀ h t) ^ 2 * (-η / 2) := by
    have hκ_int : IntervalIntegrable (fun t ↦ (kelleyHat t₀ h t) ^ 2 * κ t) volume a b :=
      (((lipschitzWith_kelleyHat t₀ h).continuous.continuousOn.pow 2).mul
        hκ_cont).intervalIntegrable_of_Icc hab.le
    have hrhs_int : IntervalIntegrable (fun t ↦ (kelleyHat t₀ h t) ^ 2 * (-η / 2)) volume a b :=
      (((lipschitzWith_kelleyHat t₀ h).continuous.pow 2).mul
        continuous_const).intervalIntegrable a b
    exact intervalIntegral.integral_mono_on hab.le hκ_int hrhs_int hκ_le
  rw [intervalIntegral.integral_mul_const, integral_kelleyHat_sq hh_pos.le hsub_h] at hint_mono
  have hcontr : 0 ≤ (-η / 6 + C₄ * h) * h ^ 3 := by
    linarith [hstep, hint_mono]
  have hneg_rhs : (-η / 6 + C₄ * h) * h ^ 3 < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (pow_pos hh_pos 3)
  linarith

/-- **Kelley's generalized Legendre–Clebsch necessary condition for global regular control
fields and Ekeland controls.** Specializes `Dynamics.kelley_legendreClebsch_freeEndpoint_local`
to `controlTraj` and `controlJacobian` from
`PaperLib.Optimization.Control.MaximumPrinciple.NeedleVariation`. -/
theorem kelley_legendreClebsch_freeEndpoint {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Q P : E → E} (hQ : ContDiff ℝ 2 Q) (hP : ContDiff ℝ 2 P)
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    {a b t₀ r δ₀ uMin uMax M L : ℝ} (hab : a < b) (ht₀ : t₀ ∈ Ioo a b) (hr : 0 < r)
    (hsub : Ioo (t₀ - r) (t₀ + r) ⊆ Ioo a b) (hδ₀ : 0 < δ₀)
    (hf : IsRegularControlField (fun p : E × Icc uMin uMax ↦ Q p.1 + (p.2 : ℝ) • P p.1) M L)
    (x₀ : E) (u_star : EkelandControl a b (Icc uMin uMax)) (lam : ℝ → E)
    (hlam_cont : ContinuousOn lam (Icc a b))
    (hlam_sol : ∀ t ∈ Icc a b, lam t = gradient φ (controlTraj hf hab.le x₀ u_star b) +
      ∫ s in t..b, (controlJacobian hf hab.le x₀ u_star s).adjoint (lam s))
    (hu_int : ∀ᵐ t ∂volume.restrict (Ioo (t₀ - r) (t₀ + r)),
      (u_star.rep t : ℝ) ∈ Icc (uMin + δ₀) (uMax - δ₀))
    (hswitch : ∀ t ∈ Ioo (t₀ - r) (t₀ + r),
      switchingFun P (controlTraj hf hab.le x₀ u_star) lam t = 0)
    (h_opt : ∀ u : EkelandControl a b (Icc uMin uMax),
      φ (controlTraj hf hab.le x₀ u_star b) ≤ φ (controlTraj hf hab.le x₀ u b)) :
    0 ≤ -inner ℝ (lam t₀)
      (switchingBracketP (fun z _ ↦ Q z) P (controlTraj hf hab.le x₀ u_star t₀) 0) := by
  let x_star := controlTraj hf hab.le x₀ u_star
  have hne_0 : volume.restrict (Ioo (t₀ - r) (t₀ + r)) ≠ 0 := by
    intro h0
    have hu := congrArg (fun m : Measure ℝ ↦ m univ) h0
    simp only [Measure.restrict_apply_univ, Real.volume_Ioo, FunLike.coe_zero, Pi.zero_apply,
      ENNReal.ofReal_eq_zero] at hu
    linarith
  have hu_ex : ∃ t ∈ Ioo (t₀ - r) (t₀ + r), (u_star.rep t : ℝ) ∈ Icc (uMin + δ₀) (uMax - δ₀) := by
    have := ae_neBot.mpr hne_0
    obtain ⟨t, ht_in, ht_mem⟩ := ((ae_restrict_mem measurableSet_Ioo).and hu_int).exists
    exact ⟨t, ht_in, ht_mem⟩
  have hmid_mem : (uMin + uMax) / 2 ∈ Icc (uMin + δ₀) (uMax - δ₀) := by
    obtain ⟨t₁, _, ht₁⟩ := hu_ex
    exact ⟨by linarith [ht₁.1, ht₁.2], by linarith [ht₁.1, ht₁.2]⟩
  let u_val : ℝ → ℝ := fun t ↦
    if t ∈ Ioo (t₀ - r) (t₀ + r) ∧ (u_star.rep t : ℝ) ∉ Icc (uMin + δ₀) (uMax - δ₀) then
      (uMin + uMax) / 2
    else (u_star.rep t : ℝ)
  have hu_ae : u_val =ᵐ[volume.restrict (Icc a b)] fun t ↦ (u_star.rep t : ℝ) := by
    change ∀ᵐ t ∂volume.restrict (Icc a b), u_val t = (u_star.rep t : ℝ)
    rw [ae_restrict_iff' measurableSet_Icc]
    have h_ae := (ae_restrict_iff' measurableSet_Ioo).mp hu_int
    filter_upwards [h_ae] with t ht _
    dsimp only [u_val]
    split_ifs with hbad
    · exact (hbad.2 (ht hbad.1)).elim
    · rfl
  have hu_meas : AEStronglyMeasurable u_val (volume.restrict (Icc a b)) :=
    (continuous_subtype_val.comp_aestronglyMeasurable u_star.aestronglyMeasurable_rep).congr
      hu_ae.symm
  have hu_mem : ∀ t ∈ Icc a b, u_val t ∈ Icc uMin uMax := fun t _ ↦ by
    dsimp only [u_val]
    split_ifs
    · exact ⟨by linarith [hmid_mem.1], by linarith [hmid_mem.2]⟩
    · exact (u_star.rep t).2
  have hu_int' : ∀ t ∈ Ioo (t₀ - r) (t₀ + r), u_val t ∈ Icc (uMin + δ₀) (uMax - δ₀) :=
    fun t ht ↦ by
      dsimp only [u_val]
      split_ifs with hbad
      · exact hmid_mem
      · push Not at hbad; exact hbad ht
  have hx_sol : ∀ t ∈ Icc a b,
      x_star t = x₀ + ∫ s in a..t, (Q (x_star s) + u_val s • P (x_star s)) := fun t ht ↦ by
    change controlTraj hf hab.le x₀ u_star t = _
    rw [controlTraj_eq_add_intervalIntegral hf hab.le x₀ u_star t ht]; congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_ae] with s hs hst
    rw [hs (Ioc_subset_Icc_self (uIoc_of_le ht.1 ▸ hst) |>.imp_right (·.trans ht.2))]
  have hjac : ∀ s : ℝ, controlJacobian hf hab.le x₀ u_star s =
      fderiv ℝ Q (x_star s) + (u_star.rep s : ℝ) • fderiv ℝ P (x_star s) := fun s ↦ by
    rw [controlJacobian_def]
    have hd : HasFDerivAt (fun y ↦ Q y + (u_star.rep s : ℝ) • P y)
        (fderiv ℝ Q (x_star s) + (u_star.rep s : ℝ) • fderiv ℝ P (x_star s)) (x_star s) :=
      (hQ.differentiable two_ne_zero (x_star s)).hasFDerivAt.add
        ((hP.differentiable two_ne_zero (x_star s)).hasFDerivAt.const_smul (u_star.rep s : ℝ))
    exact hd.fderiv
  have hlam_sol' : ∀ t ∈ Icc a b, lam t = gradient φ (x_star b) +
      ∫ s in t..b, (fderiv ℝ Q (x_star s) + u_val s • fderiv ℝ P (x_star s)).adjoint (lam s) := by
    intro t ht
    rw [hlam_sol t ht]; congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_ae] with s hs hst
    have hs_Icc : s ∈ Icc a b := by
      have hsub_tb := uIoc_of_le ht.2 ▸ hst
      exact ⟨ht.1.trans hsub_tb.1.le, hsub_tb.2⟩
    rw [hjac s, hs hs_Icc]
  have hopt' : ∀ (u : ℝ → ℝ) (x : ℝ → E),
      AEStronglyMeasurable u (volume.restrict (Icc a b)) →
      (∀ t ∈ Icc a b, u t ∈ Icc uMin uMax) →
      ContinuousOn x (Icc a b) →
      (∀ t ∈ Icc a b, x t = x₀ + ∫ s in a..t, (Q (x s) + u s • P (x s))) →
      φ (x_star b) ≤ φ (x b) := by
    intro u x hu_m hu_b hx_c hx_s
    let u₀ : Icc uMin uMax := u_star.rep a
    let u_sub : ℝ → Icc uMin uMax := fun t ↦ if h : u t ∈ Icc uMin uMax then ⟨u t, h⟩ else u₀
    have hu_sub_val : (fun t ↦ (u_sub t : ℝ)) =ᵐ[volume.restrict (Icc a b)] u := by
      change ∀ᵐ t ∂volume.restrict (Icc a b), (u_sub t : ℝ) = u t
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      dsimp only [u_sub]; split_ifs with hmem
      · rfl
      · exact (hmem (hu_b t ht)).elim
    have hu_sub_meas : AEStronglyMeasurable u_sub (volume.restrict (Icc a b)) :=
      Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.mp
        (hu_m.congr hu_sub_val.symm)
    let u_ek := EkelandControl.mk (a := a) (b := b) u_sub hu_sub_meas
    have hu_ek_val : (fun t ↦ (u_ek.rep t : ℝ)) =ᵐ[volume.restrict (Icc a b)] u :=
      Filter.EventuallyEq.trans
        ((EkelandControl.rep_mk_ae (a := a) (b := b) u_sub hu_sub_meas).mono
          fun _ ht ↦ congrArg Subtype.val ht)
        hu_sub_val
    have hx_ek_sol : ∀ t ∈ Icc a b,
        x t = x₀ + ∫ s in a..t, (Q (x s) + (u_ek.rep s : ℝ) • P (x s)) := by
      intro t ht
      rw [hx_s t ht]; congr 1
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_ek_val] with s hs hst
      rw [hs (Ioc_subset_Icc_self (uIoc_of_le ht.1 ▸ hst) |>.imp_right (·.trans ht.2))]
    have heq_b : x b = controlTraj hf hab.le x₀ u_ek b :=
      eqOn_controlTraj_of_eq_add_intervalIntegral hf hab.le hx_c hx_ek_sol
        (right_mem_Icc.mpr hab.le)
    simpa only [heq_b] using h_opt u_ek
  exact kelley_legendreClebsch_freeEndpoint_local hQ hP hφ hab ht₀ hr hsub hδ₀ x₀ x_star
    u_val lam hu_meas hu_mem hu_int' (continuousOn_controlTraj hf hab.le x₀ u_star)
    hx_sol hlam_cont hlam_sol' hswitch hopt'

end KelleyTheorem

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Singular-arc optimality and sign-sharpness witness on `EuclideanSpace ℝ (Fin 2)`.**
For `Q z = !₂[z 1 ^ 2, 0]` and `P _ = !₂[0, 1]` on `[0, 1]` with `u* ≡ 0, x* ≡ 0` and
`u ∈ [-1, 1]`:
1. Minimizing `φ₁ z = z 0` (`λ₁ ≡ !₂[1, 0]`) gives `-⟪λ₁(t₀), [P, [Q, P]](0)⟫ = 2 ≥ 0` and
   global optimality `φ₁(x*(1)) ≤ φ₁(x(1))`.
2. Minimizing `φ₂ z = -z 0` (`λ₂ ≡ !₂[-1, 0]`) gives `-⟪λ₂(t₀), [P, [Q, P]](0)⟫ = -2 < 0`,
   and `u ≡ 1` produces `x(t) = !₂[t ^ 3 / 3, t]` with `φ₂(x(1)) = -1 / 3 < 0 = φ₂(x*(1))`,
   exhibiting non-optimality when Kelley's condition fails. -/
theorem witness_kelley_quadratic_drift :
    let Q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ WithLp.toLp 2 ![z 1 ^ 2, 0]
    let P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ WithLp.toLp 2 ![0, 1]
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 0
    let φ₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ -z 0
    (-inner ℝ e₀ (switchingBracketP (fun z _ ↦ Q z) P 0 0) = 2 ∧
      ∀ (u : ℝ → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 2)),
        AEStronglyMeasurable u (volume.restrict (Icc 0 1)) →
        (∀ t ∈ Icc (0 : ℝ) 1, u t ∈ Icc (-1 : ℝ) 1) →
        ContinuousOn x (Icc 0 1) →
        (∀ t ∈ Icc 0 1, x t = 0 + ∫ s in 0..t, (Q (x s) + u s • P (x s))) →
        φ₁ 0 ≤ φ₁ (x 1)) ∧
    (-inner ℝ (-e₀) (switchingBracketP (fun z _ ↦ Q z) P 0 0) = -2 ∧
      ∃ (u : ℝ → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 2)),
        AEStronglyMeasurable u (volume.restrict (Icc 0 1)) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, u t ∈ Icc (-1 : ℝ) 1) ∧
        ContinuousOn x (Icc 0 1) ∧
        (∀ t ∈ Icc 0 1, x t = 0 + ∫ s in 0..t, (Q (x s) + u s • P (x s))) ∧
        φ₂ (x 1) < φ₂ 0) := by
  intro Q P e₀ φ₁ φ₂
  let proj₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ ↦ ℝ) 0
  let proj₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ ↦ ℝ) 1
  have hQ_fderiv : ∀ z : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ Q z = (2 * z 1) • (proj₁.smulRight e₀) := fun z ↦ by
    have hfun : Q = fun w ↦ (proj₁ w) ^ 2 • e₀ := by
      ext w i; fin_cases i <;> simp [Q, e₀, proj₁]
    have hpow : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (proj₁ w) ^ 2)
        ((2 * proj₁ z) • proj₁) z := by
      simpa using (proj₁.hasFDerivAt.pow 2).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul, mul_assoc])
    rw [hfun, (hpow.smul_const e₀).fderiv]
    ext v i; simp [proj₁, smul_eq_mul]; ring
  have hP_fderiv : ∀ z : EuclideanSpace ℝ (Fin 2), fderiv ℝ P z = 0 := fun z ↦ by
    change fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![0, 1]) z = 0
    simp
  have hB1 : ∀ z : EuclideanSpace ℝ (Fin 2),
      VectorField.lieBracket ℝ Q P z = (-2 * z 1) • e₀ := fun z ↦ by
    rw [VectorField.lieBracket, hP_fderiv, hQ_fderiv]
    have hp1 : proj₁ (P z) = 1 := rfl
    simp [hp1, neg_mul]
  have hB1_fderiv : ∀ z : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (VectorField.lieBracket ℝ Q P) z = (-2 : ℝ) • (proj₁.smulRight e₀) := fun z ↦ by
    have hfun : VectorField.lieBracket ℝ Q P = fun w ↦ (-2 * proj₁ w) • e₀ := by
      ext w i; rw [hB1 w]; simp [proj₁]
    have hlin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (-2 * proj₁ w) • e₀)
        ((-2 : ℝ) • (proj₁.smulRight e₀)) z :=
      ((proj₁.hasFDerivAt.const_mul (-2)).smul_const e₀).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [smul_smul])
    rw [hfun, hlin.fderiv]
  have hBP : switchingBracketP (fun z _ ↦ Q z) P 0 0 = (-2 : ℝ) • e₀ := by
    rw [switchingBracketP_apply, switchingBracket₁_def, VectorField.lieBracket, hB1_fderiv,
      hP_fderiv]
    have hpP : proj₁ (P 0) = 1 := rfl
    simp [hpP]
  have hinner : inner ℝ e₀ (switchingBracketP (fun z _ ↦ Q z) P 0 0) = -2 := by
    rw [hBP, inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct]
    norm_num [e₀, dotProduct, Fin.sum_univ_two]
  refine ⟨⟨by linarith, ?_⟩, ⟨by rw [inner_neg_left]; linarith, ?_⟩⟩
  · intro u x hu_m hu_b hx_c hx_s
    have hQ_c : ContinuousOn (fun s ↦ Q (x s)) (Icc 0 1) := by
      have hQ_cont : Continuous Q := by
        have : Q = fun w ↦ (proj₁ w) ^ 2 • e₀ := by
          ext w i; fin_cases i <;> simp [Q, e₀, proj₁]
        rw [this]; exact (proj₁.continuous.pow 2).smul continuous_const
      exact hQ_cont.comp_continuousOn hx_c
    have h_int : IntervalIntegrable (fun s ↦ Q (x s) + u s • P (x s)) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
      refine hQ_c.integrableOn_Icc.add
        (integrableOn_smul_continuousOn (U_bd := 1) hu_m (fun s hs ↦ ?_) continuousOn_const)
      rw [abs_le]; exact hu_b s hs
    have hx1 : x 1 = ∫ s in (0 : ℝ)..1, (Q (x s) + u s • P (x s)) := by
      simpa only [zero_add] using hx_s 1 (right_mem_Icc.mpr zero_le_one)
    have hproj_eq : φ₁ (x 1) = ∫ s in (0 : ℝ)..1, (x s 1) ^ 2 := by
      change proj₀ (x 1) = _
      rw [hx1, ← proj₀.intervalIntegral_comp_comm h_int]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp [proj₀, Q, P]
    have hφ0 : φ₁ 0 = 0 := by simp [φ₁]
    rw [hφ0, hproj_eq]
    refine intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ sq_nonneg _
  · let u : ℝ → ℝ := fun _ ↦ 1
    let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t ^ 3 / 3, t]
    refine ⟨u, x, aestronglyMeasurable_const, fun _ _ ↦ by norm_num [u], ?_, ?_,
      by norm_num [φ₂, x]⟩
    · refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
        |>.continuousOn
      fin_cases i
      · exact (continuous_id.pow 3).div_const 3
      · exact continuous_id
    · intro t _
      have hxt : ∀ s : ℝ, Q (x s) + u s • P (x s) =
          (s ^ 2) • e₀ + (1 : ℝ) • WithLp.toLp 2 ![0, 1] := fun s ↦ by
        ext i; fin_cases i <;> simp [Q, P, u, x, e₀]
      have hpow : (∫ s in (0 : ℝ)..t, Q (x s) + u s • P (x s)) =
          (t ^ 3 / 3) • e₀ + t • WithLp.toLp 2 ![0, 1] := by
        simp_rw [hxt]
        have hadd := intervalIntegral.integral_add
          (f := fun s : ℝ ↦ (s ^ 2) • e₀)
          (g := fun _ : ℝ ↦ (1 : ℝ) • (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)))
          (((continuous_pow 2).smul continuous_const).intervalIntegrable (μ := volume) 0 t)
          ((continuous_const (y := (1 : ℝ) •
            (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)))).intervalIntegrable
            (μ := volume) 0 t)
        have hpow_int : (∫ s in (0 : ℝ)..t, s ^ 2) = t ^ 3 / 3 := by
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun s : ℝ ↦ s ^ 3 / 3) (f' := fun s : ℝ ↦ s ^ 2) (a := 0) (b := t)
            (fun s _ ↦ by
              refine (((hasDerivAt_id s).pow 3).div_const 3).congr_deriv ?_
              simp [id_eq])
            ((continuous_pow 2).intervalIntegrable 0 t)
          simpa using hftc
        rw [hadd, intervalIntegral.integral_smul_const, hpow_int]
        have he1 : (∫ _ in (0 : ℝ)..t,
            (1 : ℝ) • (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2))) =
            t • (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)) := by
          simp [intervalIntegral.integral_const]
        rw [he1]
      rw [zero_add, hpow]
      ext i; fin_cases i <;> simp [x, e₀]

/-- **Global regular control field witness for Kelley's generalized Legendre–Clebsch condition.**
With bounded global $C^2$ drift `Q_reg z = !₂[1 - cos (z 1), 0]` and `P _ = !₂[0, 1]` on
`EuclideanSpace ℝ (Fin 2) × [-1, 1]`, the vector field satisfies `IsRegularControlField f 3 1`,
`u* ≡ 0` minimizes `φ₁(x(1)) = x(1) 0`, and `Dynamics.kelley_legendreClebsch_freeEndpoint`
applies directly with `-⟪e₀, [P, [Q_reg, P]](0)⟫ = 1 ≥ 0`. -/
theorem witness_kelley_regular :
    let Q_reg : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ WithLp.toLp 2 ![1 - Real.cos (z 1), 0]
    let P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ WithLp.toLp 2 ![0, 1]
    let f : EuclideanSpace ℝ (Fin 2) × Icc (-1 : ℝ) 1 → EuclideanSpace ℝ (Fin 2) :=
      fun p ↦ Q_reg p.1 + (p.2 : ℝ) • P p.1
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    IsRegularControlField f 3 1 ∧
      (-inner ℝ e₀ (switchingBracketP (fun z _ ↦ Q_reg z) P 0 0) = 1 ∧
        0 ≤ -inner ℝ e₀ (switchingBracketP (fun z _ ↦ Q_reg z) P 0 0)) := by
  intro Q_reg P f e₀
  let proj₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ ↦ ℝ) 0
  let proj₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ ↦ ℝ) 1
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; norm_num [e₀, Fin.sum_univ_two]
  have hQ_eq : Q_reg = fun w ↦ (1 - Real.cos (proj₁ w)) • e₀ := by
    ext w i; fin_cases i <;> simp [Q_reg, e₀, proj₁]
  have hQ_c2 : ContDiff ℝ 2 Q_reg := by
    rw [hQ_eq]
    exact (contDiff_const.sub (Real.contDiff_cos.comp proj₁.contDiff)).smul contDiff_const
  have hP_c2 : ContDiff ℝ 2 P := contDiff_const
  have hQ_fderiv : ∀ z : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ Q_reg z = Real.sin (z 1) • (proj₁.smulRight e₀) := fun z ↦ by
    have hd : HasDerivAt (fun x : ℝ ↦ 1 - Real.cos x) (Real.sin (proj₁ z)) (proj₁ z) := by
      simpa using (Real.hasDerivAt_cos (proj₁ z)).const_sub 1
    have hfd := ((hd.comp_hasFDerivAt z proj₁.hasFDerivAt).smul_const e₀).fderiv
    rw [hQ_eq]
    refine hfd.trans ?_
    ext v i; simp [proj₁, smul_eq_mul, mul_assoc]
  have hf_fderiv : ∀ (z : EuclideanSpace ℝ (Fin 2)) (u : Icc (-1 : ℝ) 1),
      fderiv ℝ (fun y ↦ f (y, u)) z = Real.sin (z 1) • (proj₁.smulRight e₀) := fun z u ↦ by
    have hd : HasFDerivAt (fun y ↦ Q_reg y + (u : ℝ) • P y)
        (fderiv ℝ Q_reg z + (u : ℝ) • 0) z :=
      (hQ_c2.differentiable two_ne_zero z).hasFDerivAt.add
        ((hasFDerivAt_const (P z) z).const_smul (u : ℝ))
    simpa [f, hQ_fderiv] using hd.fderiv
  have hreg : IsRegularControlField f 3 1 := by
    refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hQ_c2.continuous.comp continuous_fst).add
        ((continuous_subtype_val.comp continuous_snd).smul continuous_const)
    · intro u
      exact (hQ_c2.of_le (by norm_num)).add (contDiff_const (c := (u : ℝ) • WithLp.toLp 2 ![0, 1]))
    · have heq : (fun p : EuclideanSpace ℝ (Fin 2) × Icc (-1 : ℝ) 1 ↦
          fderiv ℝ (fun x ↦ f (x, p.2)) p.1) =
          fun p ↦ Real.sin (proj₁ p.1) • (proj₁.smulRight e₀) := by
        ext p : 1; exact hf_fderiv p.1 p.2
      rw [heq]
      exact (Real.continuous_sin.comp
        (proj₁.continuous.comp continuous_fst)).smul continuous_const
    · intro x u
      have hQx : ‖Q_reg x‖ ≤ 2 := by
        rw [hQ_eq, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, abs_le]
        change -2 ≤ 1 - Real.cos (x 1) ∧ 1 - Real.cos (x 1) ≤ 2
        exact ⟨by linarith [Real.cos_le_one (x 1)], by linarith [Real.neg_one_le_cos (x 1)]⟩
      have hPx : ‖(u : ℝ) • P x‖ ≤ 1 := by
        have hP_norm : ‖P x‖ = 1 := by
          rw [EuclideanSpace.norm_eq]; norm_num [P, Fin.sum_univ_two]
        rw [norm_smul, Real.norm_eq_abs, hP_norm, mul_one, abs_le]
        exact u.2
      exact (norm_add_le _ _).trans (by linarith)
    · intro x u
      rw [hf_fderiv, norm_smul, Real.norm_eq_abs]
      have hproj : ‖proj₁.smulRight e₀‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
        rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one,
          one_mul]
        simpa [proj₁] using PiLp.norm_apply_le v 1
      calc |Real.sin (x 1)| * ‖proj₁.smulRight e₀‖ ≤ 1 * 1 :=
            mul_le_mul (Real.abs_sin_le_one _) hproj (norm_nonneg _) zero_le_one
        _ = 1 := by norm_num
  have hB1 : ∀ z : EuclideanSpace ℝ (Fin 2),
      VectorField.lieBracket ℝ Q_reg P z = (-Real.sin (z 1)) • e₀ := fun z ↦ by
    have hPf : fderiv ℝ P z = 0 := by simp [P]
    rw [VectorField.lieBracket, hPf, hQ_fderiv]
    have hp1 : proj₁ (P z) = 1 := rfl
    simp [hp1, neg_smul]
  have hB1_fderiv : fderiv ℝ (VectorField.lieBracket ℝ Q_reg P) 0 =
      (-1 : ℝ) • (proj₁.smulRight e₀) := by
    have hfun : VectorField.lieBracket ℝ Q_reg P = fun w ↦ (-Real.sin (proj₁ w)) • e₀ := by
      ext w i; rw [hB1 w]; simp [proj₁]
    have hd : HasDerivAt (fun x : ℝ ↦ -Real.sin x) (-1) (proj₁ 0) := by
      have h0 : proj₁ 0 = 0 := rfl
      convert (Real.hasDerivAt_sin (proj₁ 0)).neg
      simp [h0, Real.cos_zero]
    have hfd := ((hd.comp_hasFDerivAt 0 proj₁.hasFDerivAt).smul_const e₀).fderiv
    rw [hfun]
    refine hfd.trans ?_
    ext v; simp
  have hBP : switchingBracketP (fun z _ ↦ Q_reg z) P 0 0 = (-1 : ℝ) • e₀ := by
    have hPf : fderiv ℝ P 0 = 0 := by simp [P]
    rw [switchingBracketP_apply, switchingBracket₁_def, VectorField.lieBracket, hB1_fderiv, hPf]
    have hpP : proj₁ (P 0) = 1 := rfl
    simp [hpP]
  have hinner : -inner ℝ e₀ (switchingBracketP (fun z _ ↦ Q_reg z) P 0 0) = 1 := by
    rw [hBP, inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct]
    norm_num [e₀, dotProduct, Fin.sum_univ_two]
  refine ⟨hreg, hinner, ?_⟩
  let u_star : EkelandControl 0 1 (Icc (-1 : ℝ) 1) := EkelandControl.const 0 1 ⟨0, by norm_num⟩
  let lam : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e₀
  let φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 0
  have hφ₁_c2 : ContDiff ℝ 2 φ₁ := proj₀.contDiff
  have htraj0 : EqOn (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2)))
      (controlTraj hreg zero_le_one 0 u_star) (Icc 0 1) := by
    refine eqOn_controlTraj_of_eq_add_intervalIntegral hreg zero_le_one continuousOn_const
      fun t ht ↦ ?_
    have hzero_ae : (fun s ↦ f (0, u_star.rep s)) =ᵐ[volume.restrict (Icc 0 1)] fun _ ↦ 0 := by
      filter_upwards [EkelandControl.rep_const_ae (a := 0) (b := 1) (⟨0, by norm_num⟩ :
          Icc (-1 : ℝ) 1)] with s hs
      have hs0 : (u_star.rep s : ℝ) = 0 := congrArg Subtype.val hs
      simp [f, Q_reg, hs0]
    have hint_0 : (∫ s in (0 : ℝ)..t, f (0, u_star.rep s)) = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2))) ?_,
        intervalIntegral.integral_zero]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hzero_ae] with s hs hst
      exact hs (Ioc_subset_Icc_self (uIoc_of_le ht.1 ▸ hst) |>.imp_right (·.trans ht.2))
    rw [hint_0, add_zero]
  have hgrad0 : gradient φ₁ (controlTraj hreg zero_le_one 0 u_star 1) = e₀ := by
    rw [← htraj0 (right_mem_Icc.mpr zero_le_one)]
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [gradient, InnerProductSpace.toDual_symm_apply]
    change fderiv ℝ proj₀ 0 v = _
    rw [proj₀.hasFDerivAt.fderiv, EuclideanSpace.inner_eq_star_dotProduct]
    simp [proj₀, e₀, dotProduct, Fin.sum_univ_two]
  have hlam_sol : ∀ t ∈ Icc (0 : ℝ) 1,
      lam t = gradient φ₁ (controlTraj hreg zero_le_one 0 u_star 1) +
        ∫ s in t..1, (controlJacobian hreg zero_le_one 0 u_star s).adjoint (lam s) := by
    intro t ht
    have hjac_zero : ∀ s ∈ Icc (0 : ℝ) 1,
        (controlJacobian hreg zero_le_one 0 u_star s).adjoint (lam s) = 0 := by
      intro s hs
      rw [controlJacobian_def, hf_fderiv, ← htraj0 hs]
      simp [Real.sin_zero]
    rw [hgrad0, intervalIntegral.integral_congr (g := fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2)))
      fun s hs ↦ hjac_zero s (by
        rw [uIcc_of_le ht.2] at hs
        exact ⟨ht.1.trans hs.1, hs.2⟩)]
    simp [lam]
  have hu_int : ∀ᵐ t ∂volume.restrict (Ioo ((1 / 2 : ℝ) - 1 / 4) (1 / 2 + 1 / 4)),
      (u_star.rep t : ℝ) ∈ Icc ((-1 : ℝ) + 1 / 2) (1 - 1 / 2) := by
    have hsub_oo : Ioo ((1 / 2 : ℝ) - 1 / 4) (1 / 2 + 1 / 4) ⊆ Icc 0 1 := by
      intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ae_mono (Measure.restrict_mono hsub_oo le_rfl) ?_
    filter_upwards [EkelandControl.rep_const_ae (a := 0) (b := 1) (⟨0, by norm_num⟩ :
      Icc (-1 : ℝ) 1)] with t ht
    have ht0 : (u_star.rep t : ℝ) = 0 := congrArg Subtype.val ht
    rw [ht0]; norm_num
  have hswitch : ∀ t ∈ Ioo ((1 / 2 : ℝ) - 1 / 4) (1 / 2 + 1 / 4),
      switchingFun P (controlTraj hreg zero_le_one 0 u_star) lam t = 0 := fun t ht ↦ by
    have ht_Icc : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [switchingFun_apply, ← htraj0 ht_Icc, EuclideanSpace.inner_eq_star_dotProduct]
    norm_num [lam, e₀, P, dotProduct, Fin.sum_univ_two]
  have hopt : ∀ u : EkelandControl 0 1 (Icc (-1 : ℝ) 1),
      φ₁ (controlTraj hreg zero_le_one 0 u_star 1) ≤ φ₁ (controlTraj hreg zero_le_one 0 u 1) := by
    intro u
    rw [← htraj0 (right_mem_Icc.mpr zero_le_one)]
    have hx_sol := controlTraj_eq_add_intervalIntegral hreg zero_le_one 0 u 1
      (right_mem_Icc.mpr zero_le_one)
    have h_int : IntervalIntegrable (fun s ↦ f (controlTraj hreg zero_le_one 0 u s, u.rep s))
        volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
        ((hreg.isCaratheodoryLipschitzOn_control zero_le_one
          u.aestronglyMeasurable_rep).integrableOn_comp
          (continuousOn_controlTraj hreg zero_le_one 0 u))
    have hproj_eq : φ₁ (controlTraj hreg zero_le_one 0 u 1) =
        ∫ s in (0 : ℝ)..1, (1 - Real.cos (controlTraj hreg zero_le_one 0 u s 1)) := by
      change proj₀ (controlTraj hreg zero_le_one 0 u 1) = _
      rw [hx_sol, zero_add, ← proj₀.intervalIntegral_comp_comm h_int]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp [proj₀, f, Q_reg, P]
    have hφ0 : φ₁ 0 = 0 := by simp [φ₁]
    rw [hφ0, hproj_eq]
    refine intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ sub_nonneg.mpr (Real.cos_le_one _)
  have hklc := kelley_legendreClebsch_freeEndpoint hQ_c2 hP_c2 hφ₁_c2 (a := 0) (b := 1)
    (t₀ := 1 / 2) (r := 1 / 4) (δ₀ := 1 / 2) zero_lt_one (by norm_num) (by norm_num)
    (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩) (by norm_num) hreg 0 u_star lam
    continuousOn_const hlam_sol hu_int hswitch hopt
  rwa [← htraj0 (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)] at hklc

end Witnesses

end Dynamics
