module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Naulin–Pinto Dichotomy Integral Inequalities and Two-Sided Bellman–Grönwall Bounds

This module formalizes the classical homogeneous Naulin–Pinto dichotomy integral inequalities on
compact intervals $[0, s]$ and the half-line $[0, \infty)$ (Naulin and Pinto, *Nonlinear Analysis*
31 (1998), 559–571), two-sided exponential Bellman–Grönwall sensitivity bounds on $\mathbb{R}$,
and sharpness of the subcritical threshold $a_3 + a_4 < \alpha$.

## Main declarations

* `Dynamics.dichotomyRatio`, `Dynamics.dichotomyExponent`: the contraction ratio
  $\varpi(\alpha, a_3, a_4) = (a_3 + a_4) / \alpha$ and decayed exponent
  $\alpha_1(\alpha, a_3, a_4) = \alpha - a_3 (1 - \varpi)^{-1}$.
* `Dynamics.naulin_pinto_dichotomy_Icc`, `Dynamics.naulin_pinto_dichotomy_Ici`: finite- and
  half-line homogeneous Naulin–Pinto dichotomy integral inequalities.
* `Dynamics.bellman_gronwall_two_sided`: two-sided exponential Bellman–Grönwall estimate on
  $\mathbb{R}$.
* `Dynamics.dichotomy_sharpness_witness`, `Dynamics.not_uniform_dichotomy_bound_of_threshold_eq`:
  sharpness counterexample $T(t) = 1 + t$ at the critical threshold $a_3 + a_4 = \alpha$.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Dynamics

section Parameters

/-- Dichotomy contraction ratio $\varpi(\alpha, a_3, a_4) = (a_3 + a_4) / \alpha$. -/
noncomputable def dichotomyRatio (α a₃ a₄ : ℝ) : ℝ :=
  (a₃ + a₄) / α

/-- Definitional unfolding of `Dynamics.dichotomyRatio`. -/
lemma dichotomyRatio_def (α a₃ a₄ : ℝ) :
    dichotomyRatio α a₃ a₄ = (a₃ + a₄) / α := by rfl

/-- Evaluation of `Dynamics.dichotomyRatio`. -/
@[simp, grind =]
lemma dichotomyRatio_apply (α a₃ a₄ : ℝ) :
    dichotomyRatio α a₃ a₄ = (a₃ + a₄) / α := by rfl

/-- Decayed dichotomy exponent $\alpha_1(\alpha, a_3, a_4) = \alpha - a_3 / (1 - \varpi)$. -/
noncomputable def dichotomyExponent (α a₃ a₄ : ℝ) : ℝ :=
  α - a₃ / (1 - dichotomyRatio α a₃ a₄)

/-- Definitional unfolding of `Dynamics.dichotomyExponent`. -/
lemma dichotomyExponent_def (α a₃ a₄ : ℝ) :
    dichotomyExponent α a₃ a₄ = α - a₃ / (1 - dichotomyRatio α a₃ a₄) := by rfl

/-- Evaluation of `Dynamics.dichotomyExponent`. -/
@[simp, grind =]
lemma dichotomyExponent_apply (α a₃ a₄ : ℝ) :
    dichotomyExponent α a₃ a₄ = α - a₃ / (1 - dichotomyRatio α a₃ a₄) := by rfl

/-- Nonnegativity of `dichotomyRatio` when $\alpha > 0$ and $a_3, a_4 \ge 0$. -/
lemma dichotomyRatio_nonneg {α a₃ a₄ : ℝ} (hα : 0 < α) (ha₃ : 0 ≤ a₃) (ha₄ : 0 ≤ a₄) :
    0 ≤ dichotomyRatio α a₃ a₄ := by
  rw [dichotomyRatio_def]
  positivity

/-- Strict sub-unit bound `dichotomyRatio α a₃ a₄ < 1` when $0 < \alpha$ and
$a_3 + a_4 < \alpha$. -/
lemma dichotomyRatio_lt_one {α a₃ a₄ : ℝ} (hα : 0 < α) (hsum : a₃ + a₄ < α) :
    dichotomyRatio α a₃ a₄ < 1 := by
  rw [dichotomyRatio_def, div_lt_one hα]
  exact hsum

/-- Positivity of $1 - \varpi$ when $0 < \alpha$ and $a_3 + a_4 < \alpha$. -/
lemma one_sub_dichotomyRatio_pos {α a₃ a₄ : ℝ} (hα : 0 < α) (hsum : a₃ + a₄ < α) :
    0 < 1 - dichotomyRatio α a₃ a₄ :=
  sub_pos.mpr (dichotomyRatio_lt_one hα hsum)

/-- Positivity of `dichotomyExponent` when $2 a_3 + a_4 < \alpha$ and $0 \le a_3, a_4$. -/
lemma dichotomyExponent_pos_of_two_mul_add_lt {α a₃ a₄ : ℝ} (ha₃ : 0 ≤ a₃) (ha₄ : 0 ≤ a₄)
    (hlt : 2 * a₃ + a₄ < α) : 0 < dichotomyExponent α a₃ a₄ := by
  have hα : 0 < α := by linarith
  have hsum : a₃ + a₄ < α := by linarith
  have hϖ : 0 < 1 - dichotomyRatio α a₃ a₄ := one_sub_dichotomyRatio_pos hα hsum
  rw [dichotomyExponent_def, sub_pos, div_lt_iff₀ hϖ, dichotomyRatio_def]
  have hmul : α * (1 - (a₃ + a₄) / α) = α - (a₃ + a₄) := by
    field_simp [hα.ne']
  linarith

end Parameters

section NaulinPinto

private lemma integrableOn_Ioi_exp_neg_mul_sub {c α₁ : ℝ} (hc : 0 < c) :
    IntegrableOn (fun τ : ℝ ↦ Real.exp (-c * (τ - α₁))) (Ioi α₁) volume ∧
      ∫ τ in Ioi α₁, Real.exp (-c * (τ - α₁)) = 1 / c := by
  have hd : ∀ x : ℝ, HasDerivAt (fun u : ℝ ↦ -c * (u - α₁)) (-c) x := fun x ↦ by
    simpa using ((hasDerivAt_id x).sub (hasDerivAt_const x α₁)).const_mul (-c)
  have htend_arg : Tendsto (fun u : ℝ ↦ -c * (u - α₁)) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)
      (tendsto_atTop_add_const_right atTop (-α₁) tendsto_id)
  have hint : IntegrableOn (fun τ : ℝ ↦ Real.exp (-c * (τ - α₁))) (Ioi α₁) volume :=
    integrableOn_Ioi_deriv_of_nonneg'
      (fun x _ ↦ ((Real.hasDerivAt_exp _).comp x (hd x) |>.neg.div_const c).congr_deriv
        (by field_simp [hc.ne']))
      (fun _ _ ↦ (Real.exp_pos _).le)
      ((Real.tendsto_exp_atBot.comp htend_arg).neg.div_const c)
  refine ⟨hint, ?_⟩
  have hlim : Tendsto (fun u : ℝ ↦ -(1 / c) * Real.exp (-c * (u - α₁))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (Real.tendsto_exp_atBot.comp htend_arg).const_mul (-(1 / c))
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun u _ ↦ ((Real.hasDerivAt_exp _).comp u (hd u) |>.const_mul (-(1 / c))).congr_deriv
      (by field_simp [hc.ne']))
    hint hlim
  simpa only [Function.comp_def, sub_self, mul_zero, Real.exp_zero, mul_one, zero_sub,
    neg_neg] using hval

private lemma integrableOn_Ioi_exp_kernel_mul_exp {α α₁ t : ℝ} (hsum : 0 < α + α₁) :
    IntegrableOn (fun τ : ℝ ↦ Real.exp (α * (t - τ)) * Real.exp (-α₁ * τ)) (Ioi t) volume ∧
      ∫ τ in Ioi t, Real.exp (α * (t - τ)) * Real.exp (-α₁ * τ) =
        Real.exp (-α₁ * t) / (α + α₁) := by
  have heq : (fun τ : ℝ ↦ Real.exp (α * (t - τ)) * Real.exp (-α₁ * τ)) =
      fun τ : ℝ ↦ Real.exp (-α₁ * t) * Real.exp (-(α + α₁) * (τ - t)) := by
    ext τ
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [heq]
  obtain ⟨hint, hval⟩ := integrableOn_Ioi_exp_neg_mul_sub (α₁ := t) hsum
  refine ⟨hint.const_mul _, ?_⟩
  rw [integral_const_mul, hval, mul_one_div]

private lemma intervalIntegral_exp_kernel_right_le {α t s : ℝ} (hα : 0 < α) :
    ∫ τ in t..s, Real.exp (α * (t - τ)) ≤ 1 / α := by
  have hd : ∀ x ∈ uIcc t s,
      HasDerivAt (fun τ : ℝ ↦ -Real.exp (α * (t - τ)) / α) (Real.exp (α * (t - x))) x := by
    intro x _
    have harg : HasDerivAt (fun τ : ℝ ↦ α * (t - τ)) (-α) x := by
      simpa using ((hasDerivAt_const x t).sub (hasDerivAt_id x)).const_mul α
    exact (((Real.hasDerivAt_exp _).comp x harg).neg.div_const α).congr_deriv
      (by field_simp [hα.ne'])
  have hcont : Continuous (fun τ : ℝ ↦ Real.exp (α * (t - τ))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable t s)]
  have hnonneg : 0 ≤ Real.exp (α * (t - s)) / α := by positivity
  linarith [show (-Real.exp (α * (t - s)) / α - -Real.exp (α * (t - t)) / α) =
    1 / α - Real.exp (α * (t - s)) / α by simp; ring]

private lemma intervalIntegral_exp_kernel_left_le {α t : ℝ} (hα : 0 < α) :
    ∫ τ in (0 : ℝ)..t, Real.exp (-α * (t - τ)) ≤ (1 - Real.exp (-α * t)) / α := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun τ : ℝ ↦ Real.exp (-α * (t - τ)) / α) (Real.exp (-α * (t - x))) x := by
    intro x _
    have harg : HasDerivAt (fun τ : ℝ ↦ -α * (t - τ)) α x := by
      simpa using ((hasDerivAt_const x t).sub (hasDerivAt_id x)).const_mul (-α)
    exact (((Real.hasDerivAt_exp _).comp x harg).div_const α).congr_deriv
      (by field_simp [hα.ne'])
  have hcont : Continuous (fun τ : ℝ ↦ Real.exp (-α * (t - τ))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 t)]
  have h1 : Real.exp (-α * (t - t)) = 1 := by simp
  have h0 : Real.exp (-α * (t - 0)) = Real.exp (-α * t) := by simp
  rw [h1, h0]
  linarith [show 1 / α - Real.exp (-α * t) / α = (1 - Real.exp (-α * t)) / α by ring]

private lemma intervalIntegral_exp_left_comp {α a₃ ϖ t : ℝ} (ha₃ : 0 ≤ a₃)
    (hϖ : 0 < 1 - ϖ) :
    Real.exp (-α * t) + a₃ / (1 - ϖ) *
        ∫ τ in (0 : ℝ)..t, Real.exp (-α * (t - τ)) * Real.exp (-(α - a₃ / (1 - ϖ)) * τ) =
      Real.exp (-(α - a₃ / (1 - ϖ)) * t) := by
  set α₁ := α - a₃ / (1 - ϖ)
  rcases eq_or_lt_of_le ha₃ with rfl | ha₃_pos
  · simp [α₁]
  · set δ := a₃ / (1 - ϖ)
    have hδ : 0 < δ := div_pos ha₃_pos hϖ
    have hfun : (fun τ : ℝ ↦ Real.exp (-α * (t - τ)) * Real.exp (-α₁ * τ)) =
        fun τ : ℝ ↦ Real.exp (-α * t) * Real.exp (δ * τ) := by
      ext τ
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp only [α₁, δ]
      ring
    rw [hfun, intervalIntegral.integral_const_mul]
    have hd : ∀ x ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun τ : ℝ ↦ Real.exp (δ * τ) / δ) (Real.exp (δ * x)) x := fun x _ ↦ by
      have harg : HasDerivAt (fun τ : ℝ ↦ δ * τ) δ x := by simpa using (hasDerivAt_id x).const_mul δ
      exact (((Real.hasDerivAt_exp _).comp x harg).div_const δ).congr_deriv
        (by field_simp [hδ.ne'])
    have hcont : Continuous (fun τ : ℝ ↦ Real.exp (δ * τ)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 t)]
    simp only [mul_zero, Real.exp_zero]
    have hmul : Real.exp (-α * t) + δ * (Real.exp (-α * t) * (Real.exp (δ * t) / δ - 1 / δ)) =
        Real.exp (-α * t) * Real.exp (δ * t) := by
      field_simp [hδ.ne']
      ring
    rw [hmul, ← Real.exp_add]
    congr 1
    dsimp only [α₁, δ]
    ring

private lemma intervalIntegral_exp_right_comp_le {α α₁ t s : ℝ} (hα : 0 < α) (hα₁ : 0 < α₁) :
    ∫ τ in t..s, Real.exp (α * (t - τ)) * Real.exp (-α₁ * τ) ≤ Real.exp (-α₁ * t) / α := by
  have hsum : 0 < α + α₁ := by linarith
  have heq : (fun τ : ℝ ↦ Real.exp (α * (t - τ)) * Real.exp (-α₁ * τ)) =
      fun τ : ℝ ↦ Real.exp (-α₁ * t) * Real.exp (-(α + α₁) * (τ - t)) := by
    ext τ
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [heq, intervalIntegral.integral_const_mul]
  have hd : ∀ x ∈ uIcc t s,
      HasDerivAt (fun τ : ℝ ↦ -Real.exp (-(α + α₁) * (τ - t)) / (α + α₁))
        (Real.exp (-(α + α₁) * (x - t))) x := fun x _ ↦ by
    have harg : HasDerivAt (fun τ : ℝ ↦ -(α + α₁) * (τ - t)) (-(α + α₁)) x := by
      simpa using ((hasDerivAt_id x).sub (hasDerivAt_const x t)).const_mul (-(α + α₁))
    exact (((Real.hasDerivAt_exp _).comp x harg).neg.div_const (α + α₁)).congr_deriv
      (by field_simp [hsum.ne'])
  have hcont : Continuous (fun τ : ℝ ↦ Real.exp (-(α + α₁) * (τ - t))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable t s)]
  have h0 : Real.exp (-(α + α₁) * (t - t)) = 1 := by simp
  have hnonneg : 0 ≤ Real.exp (-(α + α₁) * (s - t)) / (α + α₁) := by positivity
  have hint_le : -Real.exp (-(α + α₁) * (s - t)) / (α + α₁) -
      -Real.exp (-(α + α₁) * (t - t)) / (α + α₁) ≤ 1 / (α + α₁) := by
    rw [h0]
    linarith [show -Real.exp (-(α + α₁) * (s - t)) / (α + α₁) - -1 / (α + α₁) =
      1 / (α + α₁) - Real.exp (-(α + α₁) * (s - t)) / (α + α₁) by ring]
  have hstep1 : Real.exp (-α₁ * t) * (-Real.exp (-(α + α₁) * (s - t)) / (α + α₁) -
      -Real.exp (-(α + α₁) * (t - t)) / (α + α₁)) ≤ Real.exp (-α₁ * t) / (α + α₁) := by
    calc Real.exp (-α₁ * t) * (-Real.exp (-(α + α₁) * (s - t)) / (α + α₁) -
          -Real.exp (-(α + α₁) * (t - t)) / (α + α₁))
        ≤ Real.exp (-α₁ * t) * (1 / (α + α₁)) :=
          mul_le_mul_of_nonneg_left hint_le (Real.exp_pos _).le
      _ = Real.exp (-α₁ * t) / (α + α₁) := by rw [mul_one_div]
  refine hstep1.trans (div_le_div_of_nonneg_left (Real.exp_pos _).le hα (by linarith))

private lemma naulin_pinto_comparison_algebra {α a₂ a₃ a₄ ϖ : ℝ} (hα : 0 < α)
    (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃)
    (hϖ_def : ϖ = (a₃ + a₄) / α) (hϖ_lt : ϖ < 1) :
    (1 - ϖ)⁻¹ * a₂ * (a₄ / α) + a₂ ≤ (1 - ϖ)⁻¹ * a₂ := by
  have h1m : 0 < 1 - ϖ := sub_pos.mpr hϖ_lt
  have h1m_ne : 1 - ϖ ≠ 0 := h1m.ne'
  have hadd : a₃ / α + a₄ / α = ϖ := by rw [hϖ_def, add_div]
  have ha3_nn : 0 ≤ a₃ / α := div_nonneg ha₃ hα.le
  have hinv_nn : 0 ≤ (1 - ϖ)⁻¹ := inv_nonneg.mpr h1m.le
  calc (1 - ϖ)⁻¹ * a₂ * (a₄ / α) + a₂
      ≤ (1 - ϖ)⁻¹ * a₂ * (a₃ / α + a₄ / α) + a₂ := by gcongr; linarith
    _ = (1 - ϖ)⁻¹ * a₂ * ϖ + a₂ := by rw [hadd]
    _ = (1 - ϖ)⁻¹ * a₂ := by field_simp [h1m_ne]; ring

/-- **Naulin–Pinto Homogeneous Dichotomy Integral Inequality (Finite Horizon).**
If $T : [0, s] \to [0, \infty)$ is continuous on $[0, s]$ ($s \ge 0$) and satisfies
$$T(t) \le a_2 e^{-\alpha t} + a_3 \int_0^t e^{-\alpha(t - \tau)} T(\tau)\,d\tau
  + a_4 \int_t^s e^{\alpha(t - \tau)} T(\tau)\,d\tau$$
for all $t \in [0, s]$ with $\alpha > 0$, $a_2, a_3, a_4 \ge 0$, and $a_3 + a_4 < \alpha$, then
$$T(t) \le (1 - \varpi)^{-1} a_2 e^{-\alpha_1 t} \qquad (t \in [0, s]).$$ -/
theorem naulin_pinto_dichotomy_Icc {T : ℝ → ℝ} {s α a₂ a₃ a₄ : ℝ}
    (hs : 0 ≤ s) (hT_cont : ContinuousOn T (Icc 0 s)) (hT_nn : ∀ t ∈ Icc 0 s, 0 ≤ T t)
    (hα : 0 < α) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) (ha₄ : 0 ≤ a₄)
    (hsum : a₃ + a₄ < α)
    (hineq : ∀ t ∈ Icc 0 s,
      T t ≤ a₂ * Real.exp (-α * t)
        + a₃ * (∫ τ in (0 : ℝ)..t, Real.exp (-α * (t - τ)) * T τ)
        + a₄ * (∫ τ in t..s, Real.exp (α * (t - τ)) * T τ)) :
    ∀ t ∈ Icc 0 s,
      T t ≤ (1 - dichotomyRatio α a₃ a₄)⁻¹ * a₂ *
        Real.exp (-dichotomyExponent α a₃ a₄ * t) := by
  set ϖ := dichotomyRatio α a₃ a₄
  set α₁ := dichotomyExponent α a₃ a₄
  set c := (1 - ϖ)⁻¹
  have hϖ_lt : ϖ < 1 := dichotomyRatio_lt_one hα hsum
  have h1m : 0 < 1 - ϖ := sub_pos.mpr hϖ_lt
  have hc_pos : 0 < c := inv_pos.mpr h1m
  have hS_ne : (Icc (0 : ℝ) s).Nonempty := ⟨0, le_rfl, hs⟩
  have hI_int_left : ∀ t ∈ Icc 0 s,
      IntervalIntegrable (fun τ ↦ Real.exp (-α * (t - τ)) * T τ) volume 0 t := fun t ht ↦ by
    have hc_ker : ContinuousOn (fun τ ↦ Real.exp (-α * (t - τ))) (uIcc 0 t) := by fun_prop
    have hc_T : ContinuousOn T (uIcc 0 t) := by
      rw [uIcc_of_le ht.1]
      exact hT_cont.mono (Icc_subset_Icc_right ht.2)
    exact (hc_ker.mul hc_T).intervalIntegrable
  have hI_int_right : ∀ t ∈ Icc 0 s,
      IntervalIntegrable (fun τ ↦ Real.exp (α * (t - τ)) * T τ) volume t s := fun t ht ↦ by
    have hc_ker : ContinuousOn (fun τ ↦ Real.exp (α * (t - τ))) (uIcc t s) := by fun_prop
    have hc_T : ContinuousOn T (uIcc t s) := by
      rw [uIcc_of_le ht.2]
      exact hT_cont.mono (Icc_subset_Icc_left ht.1)
    exact (hc_ker.mul hc_T).intervalIntegrable
  rcases le_or_gt α₁ 0 with hα₁ | hα₁
  · obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hS_ne hT_cont
    set N := T t₀
    have hN_nn : 0 ≤ N := hT_nn t₀ ht₀
    have hleft : ∫ τ in (0 : ℝ)..t₀, Real.exp (-α * (t₀ - τ)) * T τ ≤ N / α := by
      have h1 : ∫ τ in (0 : ℝ)..t₀, Real.exp (-α * (t₀ - τ)) * T τ ≤
          ∫ τ in (0 : ℝ)..t₀, Real.exp (-α * (t₀ - τ)) * N := by
        refine intervalIntegral.integral_mono_on ht₀.1 (hI_int_left t₀ ht₀)
          ((by fun_prop : Continuous fun τ ↦ Real.exp (-α * (t₀ - τ)) * N).intervalIntegrable _ _)
          fun τ hτ ↦ mul_le_mul_of_nonneg_left (hmax ⟨hτ.1, hτ.2.trans ht₀.2⟩)
            (Real.exp_pos _).le
      have h2 : ∫ τ in (0 : ℝ)..t₀, Real.exp (-α * (t₀ - τ)) * N =
          (∫ τ in (0 : ℝ)..t₀, Real.exp (-α * (t₀ - τ))) * N :=
        intervalIntegral.integral_mul_const _ _
      have h3 : (∫ τ in (0 : ℝ)..t₀, Real.exp (-α * (t₀ - τ))) ≤ 1 / α :=
        (intervalIntegral_exp_kernel_left_le hα).trans
          (div_le_div_of_nonneg_right (sub_le_self 1 (Real.exp_pos _).le) hα.le)
      calc ∫ τ in (0 : ℝ)..t₀, Real.exp (-α * (t₀ - τ)) * T τ
          ≤ (∫ τ in (0 : ℝ)..t₀, Real.exp (-α * (t₀ - τ))) * N := h1.trans_eq h2
        _ ≤ (1 / α) * N := mul_le_mul_of_nonneg_right h3 hN_nn
        _ = N / α := by ring
    have hright : ∫ τ in t₀..s, Real.exp (α * (t₀ - τ)) * T τ ≤ N / α := by
      have h1 : ∫ τ in t₀..s, Real.exp (α * (t₀ - τ)) * T τ ≤
          ∫ τ in t₀..s, Real.exp (α * (t₀ - τ)) * N := by
        refine intervalIntegral.integral_mono_on ht₀.2 (hI_int_right t₀ ht₀)
          ((by fun_prop : Continuous fun τ ↦ Real.exp (α * (t₀ - τ)) * N).intervalIntegrable _ _)
          fun τ hτ ↦ mul_le_mul_of_nonneg_left (hmax ⟨ht₀.1.trans hτ.1, hτ.2⟩)
            (Real.exp_pos _).le
      have h2 : ∫ τ in t₀..s, Real.exp (α * (t₀ - τ)) * N =
          (∫ τ in t₀..s, Real.exp (α * (t₀ - τ))) * N :=
        intervalIntegral.integral_mul_const _ _
      calc ∫ τ in t₀..s, Real.exp (α * (t₀ - τ)) * T τ
          ≤ (∫ τ in t₀..s, Real.exp (α * (t₀ - τ))) * N := h1.trans_eq h2
        _ ≤ (1 / α) * N := mul_le_mul_of_nonneg_right
            (intervalIntegral_exp_kernel_right_le hα) hN_nn
        _ = N / α := by ring
    have hexp0 : Real.exp (-α * t₀) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) ht₀.1)
    have hN_le : N ≤ a₂ + ϖ * N := by
      have hstep : T t₀ ≤ a₂ * 1 + a₃ * (N / α) + a₄ * (N / α) :=
        (hineq t₀ ht₀).trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hexp0 ha₂)
          (mul_le_mul_of_nonneg_left hleft ha₃)) (mul_le_mul_of_nonneg_left hright ha₄))
      calc N = T t₀ := rfl
        _ ≤ a₂ * 1 + a₃ * (N / α) + a₄ * (N / α) := hstep
        _ = a₂ + ϖ * N := by dsimp only [ϖ]; rw [dichotomyRatio_def]; ring
    have hN_c : N ≤ c * a₂ := by
      have h1mN : (1 - ϖ) * N ≤ a₂ := by linarith
      calc N = c * ((1 - ϖ) * N) := by dsimp only [c]; field_simp [h1m.ne']
        _ ≤ c * a₂ := mul_le_mul_of_nonneg_left h1mN hc_pos.le
    intro t ht
    have hexp_ge : 1 ≤ Real.exp (-α₁ * t) :=
      Real.one_le_exp (mul_nonneg (neg_nonneg.mpr hα₁) ht.1)
    calc T t ≤ N := hmax ht
      _ ≤ c * a₂ := hN_c
      _ ≤ c * a₂ * Real.exp (-α₁ * t) :=
          le_mul_of_one_le_right (mul_nonneg hc_pos.le ha₂) hexp_ge
  · set B : ℝ → ℝ := fun t ↦ c * a₂ * Real.exp (-α₁ * t)
    have hB_cont : Continuous B := by fun_prop
    obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hS_ne (hT_cont.sub hB_cont.continuousOn)
    set M := T t₀ - B t₀
    by_cases hM : M ≤ 0
    · intro t ht
      have hle := hmax ht
      change T t - B t ≤ M at hle
      linarith
    · push Not at hM
      have hT_le_BM : ∀ τ ∈ Icc 0 s, T τ ≤ B τ + M := fun τ hτ ↦ by
        have hle := hmax hτ
        change T τ - B τ ≤ M at hle
        linarith
      have hB_le_left : ∫ τ in (0 : ℝ)..t₀, Real.exp (-α * (t₀ - τ)) * B τ =
          c * a₂ * (∫ τ in (0 : ℝ)..t₀, Real.exp (-α * (t₀ - τ)) * Real.exp (-α₁ * τ)) := by
        have hfun : (fun τ ↦ Real.exp (-α * (t₀ - τ)) * B τ) =
            fun τ ↦ c * a₂ * (Real.exp (-α * (t₀ - τ)) * Real.exp (-α₁ * τ)) := by
          ext τ; dsimp only [B]; ring
        rw [hfun, intervalIntegral.integral_const_mul]
      have hB_le_right : ∫ τ in t₀..s, Real.exp (α * (t₀ - τ)) * B τ =
          c * a₂ * (∫ τ in t₀..s, Real.exp (α * (t₀ - τ)) * Real.exp (-α₁ * τ)) := by
        have hfun : (fun τ ↦ Real.exp (α * (t₀ - τ)) * B τ) =
            fun τ ↦ c * a₂ * (Real.exp (α * (t₀ - τ)) * Real.exp (-α₁ * τ)) := by
          ext τ; dsimp only [B]; ring
        rw [hfun, intervalIntegral.integral_const_mul]
      have hM_left : ∫ τ in (0 : ℝ)..t₀, Real.exp (-α * (t₀ - τ)) * T τ ≤
          (∫ τ in (0 : ℝ)..t₀, Real.exp (-α * (t₀ - τ)) * B τ) + M / α := by
        have h1 : ∫ τ in (0 : ℝ)..t₀, Real.exp (-α * (t₀ - τ)) * T τ ≤
            ∫ τ in (0 : ℝ)..t₀, Real.exp (-α * (t₀ - τ)) * (B τ + M) :=
          intervalIntegral.integral_mono_on ht₀.1 (hI_int_left t₀ ht₀)
            ((by fun_prop : Continuous fun τ ↦
              Real.exp (-α * (t₀ - τ)) * (B τ + M)).intervalIntegrable _ _)
            fun τ hτ ↦ mul_le_mul_of_nonneg_left (hT_le_BM τ ⟨hτ.1, hτ.2.trans ht₀.2⟩)
              (Real.exp_pos _).le
        have h2 : ∫ τ in (0 : ℝ)..t₀, Real.exp (-α * (t₀ - τ)) * (B τ + M) =
            (∫ τ in (0 : ℝ)..t₀, Real.exp (-α * (t₀ - τ)) * B τ) +
              (∫ τ in (0 : ℝ)..t₀, Real.exp (-α * (t₀ - τ))) * M := by
          have hfun : (fun τ ↦ Real.exp (-α * (t₀ - τ)) * (B τ + M)) =
              fun τ ↦ Real.exp (-α * (t₀ - τ)) * B τ + Real.exp (-α * (t₀ - τ)) * M := by
            ext τ; ring
          rw [hfun, intervalIntegral.integral_add
            ((by fun_prop : Continuous fun τ ↦
              Real.exp (-α * (t₀ - τ)) * B τ).intervalIntegrable _ _)
            ((by fun_prop : Continuous fun τ ↦
              Real.exp (-α * (t₀ - τ)) * M).intervalIntegrable _ _),
            intervalIntegral.integral_mul_const]
        have h3 : ∫ τ in (0 : ℝ)..t₀, Real.exp (-α * (t₀ - τ)) ≤ 1 / α :=
          (intervalIntegral_exp_kernel_left_le hα).trans
            (div_le_div_of_nonneg_right (sub_le_self 1 (Real.exp_pos _).le) hα.le)
        calc ∫ τ in (0 : ℝ)..t₀, Real.exp (-α * (t₀ - τ)) * T τ
            ≤ (∫ τ in (0 : ℝ)..t₀, Real.exp (-α * (t₀ - τ)) * B τ) +
                (∫ τ in (0 : ℝ)..t₀, Real.exp (-α * (t₀ - τ))) * M := h1.trans_eq h2
          _ ≤ (∫ τ in (0 : ℝ)..t₀, Real.exp (-α * (t₀ - τ)) * B τ) + (1 / α) * M :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_right h3 hM.le)
          _ = (∫ τ in (0 : ℝ)..t₀, Real.exp (-α * (t₀ - τ)) * B τ) + M / α := by ring
      have hM_right : ∫ τ in t₀..s, Real.exp (α * (t₀ - τ)) * T τ ≤
          (∫ τ in t₀..s, Real.exp (α * (t₀ - τ)) * B τ) + M / α := by
        have h1 : ∫ τ in t₀..s, Real.exp (α * (t₀ - τ)) * T τ ≤
            ∫ τ in t₀..s, Real.exp (α * (t₀ - τ)) * (B τ + M) :=
          intervalIntegral.integral_mono_on ht₀.2 (hI_int_right t₀ ht₀)
            ((by fun_prop : Continuous fun τ ↦
              Real.exp (α * (t₀ - τ)) * (B τ + M)).intervalIntegrable _ _)
            fun τ hτ ↦ mul_le_mul_of_nonneg_left (hT_le_BM τ ⟨ht₀.1.trans hτ.1, hτ.2⟩)
              (Real.exp_pos _).le
        have h2 : ∫ τ in t₀..s, Real.exp (α * (t₀ - τ)) * (B τ + M) =
            (∫ τ in t₀..s, Real.exp (α * (t₀ - τ)) * B τ) +
              (∫ τ in t₀..s, Real.exp (α * (t₀ - τ))) * M := by
          have hfun : (fun τ ↦ Real.exp (α * (t₀ - τ)) * (B τ + M)) =
              fun τ ↦ Real.exp (α * (t₀ - τ)) * B τ + Real.exp (α * (t₀ - τ)) * M := by
            ext τ; ring
          rw [hfun, intervalIntegral.integral_add
            ((by fun_prop : Continuous fun τ ↦
              Real.exp (α * (t₀ - τ)) * B τ).intervalIntegrable _ _)
            ((by fun_prop : Continuous fun τ ↦
              Real.exp (α * (t₀ - τ)) * M).intervalIntegrable _ _),
            intervalIntegral.integral_mul_const]
        calc ∫ τ in t₀..s, Real.exp (α * (t₀ - τ)) * T τ
            ≤ (∫ τ in t₀..s, Real.exp (α * (t₀ - τ)) * B τ) +
                (∫ τ in t₀..s, Real.exp (α * (t₀ - τ))) * M := h1.trans_eq h2
          _ ≤ (∫ τ in t₀..s, Real.exp (α * (t₀ - τ)) * B τ) + (1 / α) * M :=
              add_le_add le_rfl
                (mul_le_mul_of_nonneg_right (intervalIntegral_exp_kernel_right_le hα) hM.le)
          _ = (∫ τ in t₀..s, Real.exp (α * (t₀ - τ)) * B τ) + M / α := by ring
      have hker_left_exp :
          Real.exp (-α * t₀) + a₃ * c *
              (∫ τ in (0 : ℝ)..t₀, Real.exp (-α * (t₀ - τ)) * Real.exp (-α₁ * τ)) =
            Real.exp (-α₁ * t₀) := by
        have hcomp := intervalIntegral_exp_left_comp (α := α) ha₃ h1m (t := t₀)
        have hdiv : a₃ / (1 - ϖ) = a₃ * c := by dsimp only [c]; ring
        have hα₁_eq : α₁ = α - a₃ / (1 - ϖ) := dichotomyExponent_def α a₃ a₄
        rw [hdiv] at hcomp
        simpa only [← hdiv, ← hα₁_eq] using hcomp
      have hker_right_exp :
          ∫ τ in t₀..s, Real.exp (α * (t₀ - τ)) * Real.exp (-α₁ * τ) ≤
            Real.exp (-α₁ * t₀) / α :=
        intervalIntegral_exp_right_comp_le hα hα₁
      have halg := naulin_pinto_comparison_algebra hα ha₂ ha₃ (dichotomyRatio_def α a₃ a₄) hϖ_lt
      have hKB_le : a₂ * Real.exp (-α * t₀)
          + a₃ * (∫ τ in (0 : ℝ)..t₀, Real.exp (-α * (t₀ - τ)) * B τ)
          + a₄ * (∫ τ in t₀..s, Real.exp (α * (t₀ - τ)) * B τ) ≤ B t₀ := by
        rw [hB_le_left, hB_le_right]
        have h1 : a₃ * (c * a₂ * (∫ τ in (0 : ℝ)..t₀,
              Real.exp (-α * (t₀ - τ)) * Real.exp (-α₁ * τ))) +
            a₂ * Real.exp (-α * t₀) = a₂ * Real.exp (-α₁ * t₀) := by
          calc a₃ * (c * a₂ * (∫ τ in (0 : ℝ)..t₀,
                Real.exp (-α * (t₀ - τ)) * Real.exp (-α₁ * τ))) + a₂ * Real.exp (-α * t₀)
              = a₂ * (Real.exp (-α * t₀) + a₃ * c * (∫ τ in (0 : ℝ)..t₀,
                  Real.exp (-α * (t₀ - τ)) * Real.exp (-α₁ * τ))) := by ring
            _ = a₂ * Real.exp (-α₁ * t₀) := by rw [hker_left_exp]
        have h2 : a₄ * (c * a₂ * (∫ τ in t₀..s,
              Real.exp (α * (t₀ - τ)) * Real.exp (-α₁ * τ))) ≤
            c * a₂ * (a₄ / α) * Real.exp (-α₁ * t₀) := by
          calc a₄ * (c * a₂ * (∫ τ in t₀..s, Real.exp (α * (t₀ - τ)) * Real.exp (-α₁ * τ)))
              ≤ a₄ * (c * a₂ * (Real.exp (-α₁ * t₀) / α)) := by gcongr
            _ = c * a₂ * (a₄ / α) * Real.exp (-α₁ * t₀) := by ring
        calc a₂ * Real.exp (-α * t₀) +
              a₃ * (c * a₂ * (∫ τ in (0 : ℝ)..t₀,
                Real.exp (-α * (t₀ - τ)) * Real.exp (-α₁ * τ))) +
              a₄ * (c * a₂ * (∫ τ in t₀..s, Real.exp (α * (t₀ - τ)) * Real.exp (-α₁ * τ)))
            = (a₃ * (c * a₂ * (∫ τ in (0 : ℝ)..t₀,
                  Real.exp (-α * (t₀ - τ)) * Real.exp (-α₁ * τ))) + a₂ * Real.exp (-α * t₀)) +
                a₄ * (c * a₂ * (∫ τ in t₀..s,
                  Real.exp (α * (t₀ - τ)) * Real.exp (-α₁ * τ))) := by ring
          _ = a₂ * Real.exp (-α₁ * t₀) +
                a₄ * (c * a₂ * (∫ τ in t₀..s,
                  Real.exp (α * (t₀ - τ)) * Real.exp (-α₁ * τ))) := by rw [h1]
          _ ≤ a₂ * Real.exp (-α₁ * t₀) + c * a₂ * (a₄ / α) * Real.exp (-α₁ * t₀) :=
              add_le_add le_rfl h2
          _ = (c * a₂ * (a₄ / α) + a₂) * Real.exp (-α₁ * t₀) := by ring
          _ ≤ (c * a₂) * Real.exp (-α₁ * t₀) := by gcongr
          _ = B t₀ := rfl
      have hM_contr : T t₀ ≤ B t₀ + ϖ * M := by
        have hl : a₃ * (∫ τ in (0 : ℝ)..t₀, Real.exp (-α * (t₀ - τ)) * T τ) ≤
            a₃ * ((∫ τ in (0 : ℝ)..t₀, Real.exp (-α * (t₀ - τ)) * B τ) + M / α) :=
          mul_le_mul_of_nonneg_left hM_left ha₃
        have hr : a₄ * (∫ τ in t₀..s, Real.exp (α * (t₀ - τ)) * T τ) ≤
            a₄ * ((∫ τ in t₀..s, Real.exp (α * (t₀ - τ)) * B τ) + M / α) :=
          mul_le_mul_of_nonneg_left hM_right ha₄
        have hstep1 := (hineq t₀ ht₀).trans (add_le_add (add_le_add le_rfl hl) hr)
        calc T t₀ ≤ a₂ * Real.exp (-α * t₀)
              + a₃ * ((∫ τ in (0 : ℝ)..t₀, Real.exp (-α * (t₀ - τ)) * B τ) + M / α)
              + a₄ * ((∫ τ in t₀..s, Real.exp (α * (t₀ - τ)) * B τ) + M / α) := hstep1
          _ = (a₂ * Real.exp (-α * t₀)
                + a₃ * (∫ τ in (0 : ℝ)..t₀, Real.exp (-α * (t₀ - τ)) * B τ)
                + a₄ * (∫ τ in t₀..s, Real.exp (α * (t₀ - τ)) * B τ)) + ϖ * M := by
              dsimp only [ϖ]; rw [dichotomyRatio_def]; ring
          _ ≤ B t₀ + ϖ * M := add_le_add hKB_le le_rfl
      have hM_le : M ≤ ϖ * M := by linarith
      nlinarith

/-- **Naulin–Pinto Homogeneous Dichotomy Integral Inequality (Half-Line Horizon).**
If $T : [0, \infty) \to [0, \infty)$ is continuous, bounded above on $[0, \infty)$, and satisfies
$$T(t) \le a_2 e^{-\alpha t} + a_3 \int_0^t e^{-\alpha(t - \tau)} T(\tau)\,d\tau
  + a_4 \int_t^\infty e^{\alpha(t - \tau)} T(\tau)\,d\tau$$
for all $t \ge 0$ with $\alpha > 0$, $a_2, a_3, a_4 \ge 0$, and $a_3 + a_4 < \alpha$, then
$$T(t) \le (1 - \varpi)^{-1} a_2 e^{-\alpha_1 t} \qquad (t \ge 0).$$ -/
theorem naulin_pinto_dichotomy_Ici {T : ℝ → ℝ} {α a₂ a₃ a₄ C : ℝ}
    (hT_cont : ContinuousOn T (Ici 0)) (hT_nn : ∀ t ≥ 0, 0 ≤ T t)
    (hT_bdd : ∀ t ≥ 0, T t ≤ C)
    (hα : 0 < α) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) (ha₄ : 0 ≤ a₄)
    (hsum : a₃ + a₄ < α)
    (hineq : ∀ t ≥ 0,
      T t ≤ a₂ * Real.exp (-α * t)
        + a₃ * (∫ τ in (0 : ℝ)..t, Real.exp (-α * (t - τ)) * T τ)
        + a₄ * (∫ τ in Ioi t, Real.exp (α * (t - τ)) * T τ)) :
    ∀ t ≥ 0,
      T t ≤ (1 - dichotomyRatio α a₃ a₄)⁻¹ * a₂ *
        Real.exp (-dichotomyExponent α a₃ a₄ * t) := by
  set ϖ := dichotomyRatio α a₃ a₄
  set α₁ := dichotomyExponent α a₃ a₄
  set c := (1 - ϖ)⁻¹
  have hϖ_lt : ϖ < 1 := dichotomyRatio_lt_one hα hsum
  have h1m : 0 < 1 - ϖ := sub_pos.mpr hϖ_lt
  have hc_pos : 0 < c := inv_pos.mpr h1m
  have hI_int_left : ∀ t ≥ 0,
      IntervalIntegrable (fun τ ↦ Real.exp (-α * (t - τ)) * T τ) volume 0 t := fun t ht ↦ by
    have hc_ker : ContinuousOn (fun τ ↦ Real.exp (-α * (t - τ))) (uIcc 0 t) := by fun_prop
    have hc_T : ContinuousOn T (uIcc 0 t) := by
      rw [uIcc_of_le ht]
      exact hT_cont.mono Icc_subset_Ici_self
    exact (hc_ker.mul hc_T).intervalIntegrable
  have hker_Ioi_int : ∀ t : ℝ, IntegrableOn (fun τ ↦ Real.exp (α * (t - τ))) (Ioi t) volume ∧
      ∫ τ in Ioi t, Real.exp (α * (t - τ)) = 1 / α := fun t ↦ by
    have heq : (fun τ : ℝ ↦ Real.exp (α * (t - τ))) = fun τ ↦ Real.exp (-α * (τ - t)) := by
      ext τ; congr 1; ring
    rw [heq]
    exact integrableOn_Ioi_exp_neg_mul_sub hα
  have hIoi_int_T : ∀ t ≥ 0,
      IntegrableOn (fun τ ↦ Real.exp (α * (t - τ)) * T τ) (Ioi t) volume := fun t ht ↦ by
    have hmeas : AEStronglyMeasurable (fun τ ↦ Real.exp (α * (t - τ)) * T τ)
        (volume.restrict (Ioi t)) :=
      ((by fun_prop : Continuous fun τ ↦ Real.exp (α * (t - τ))).continuousOn.mul
        (hT_cont.mono (Ioi_subset_Ici ht))).aestronglyMeasurable measurableSet_Ioi
    refine ((hker_Ioi_int t).1.const_mul C).mono' hmeas ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun τ (hτ : t < τ) ↦ ?_
    have hTτ : 0 ≤ T τ := hT_nn τ (ht.trans hτ.le)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hTτ), mul_comm C]
    exact mul_le_mul_of_nonneg_left (hT_bdd τ (ht.trans hτ.le)) (Real.exp_pos _).le
  rcases le_or_gt α₁ 0 with hα₁ | hα₁
  · set N := sSup (T '' Ici 0)
    have hbdd_im : BddAbove (T '' Ici 0) := ⟨C, by rintro y ⟨t, ht, rfl⟩; exact hT_bdd t ht⟩
    have hne_im : (T '' Ici 0).Nonempty := ⟨T 0, 0, le_rfl, rfl⟩
    have hT_le_N : ∀ t ≥ 0, T t ≤ N := fun t ht ↦ le_csSup hbdd_im ⟨t, ht, rfl⟩
    have hN_nn : 0 ≤ N := (hT_nn 0 le_rfl).trans (hT_le_N 0 le_rfl)
    have hT_le_step : ∀ t ≥ 0, T t ≤ a₂ + ϖ * N := fun t ht ↦ by
      have hleft : ∫ τ in (0 : ℝ)..t, Real.exp (-α * (t - τ)) * T τ ≤ N / α := by
        have h1 : ∫ τ in (0 : ℝ)..t, Real.exp (-α * (t - τ)) * T τ ≤
            ∫ τ in (0 : ℝ)..t, Real.exp (-α * (t - τ)) * N :=
          intervalIntegral.integral_mono_on ht (hI_int_left t ht)
            ((by fun_prop : Continuous fun τ ↦ Real.exp (-α * (t - τ)) * N).intervalIntegrable
              _ _)
            fun τ hτ ↦ mul_le_mul_of_nonneg_left (hT_le_N τ hτ.1) (Real.exp_pos _).le
        rw [intervalIntegral.integral_mul_const] at h1
        have h3 : ∫ τ in (0 : ℝ)..t, Real.exp (-α * (t - τ)) ≤ 1 / α :=
          (intervalIntegral_exp_kernel_left_le hα).trans
            (div_le_div_of_nonneg_right (sub_le_self 1 (Real.exp_pos _).le) hα.le)
        calc ∫ τ in (0 : ℝ)..t, Real.exp (-α * (t - τ)) * T τ
            ≤ (∫ τ in (0 : ℝ)..t, Real.exp (-α * (t - τ))) * N := h1
          _ ≤ (1 / α) * N := mul_le_mul_of_nonneg_right h3 hN_nn
          _ = N / α := by ring
      have hright : ∫ τ in Ioi t, Real.exp (α * (t - τ)) * T τ ≤ N / α := by
        have h1 : ∫ τ in Ioi t, Real.exp (α * (t - τ)) * T τ ≤
            ∫ τ in Ioi t, Real.exp (α * (t - τ)) * N :=
          setIntegral_mono_on (hIoi_int_T t ht) ((hker_Ioi_int t).1.mul_const N)
            measurableSet_Ioi fun τ (hτ : t < τ) ↦
              mul_le_mul_of_nonneg_left (hT_le_N τ (ht.trans hτ.le)) (Real.exp_pos _).le
        rw [integral_mul_const, (hker_Ioi_int t).2] at h1
        linarith [show (1 / α) * N = N / α by ring]
      have hexp : Real.exp (-α * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) ht)
      have hstep : T t ≤ a₂ * 1 + a₃ * (N / α) + a₄ * (N / α) :=
        (hineq t ht).trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hexp ha₂)
          (mul_le_mul_of_nonneg_left hleft ha₃)) (mul_le_mul_of_nonneg_left hright ha₄))
      calc T t ≤ a₂ * 1 + a₃ * (N / α) + a₄ * (N / α) := hstep
        _ = a₂ + ϖ * N := by dsimp only [ϖ]; rw [dichotomyRatio_def]; ring
    have hN_le : N ≤ a₂ + ϖ * N :=
      csSup_le hne_im (by rintro y ⟨t, ht, rfl⟩; exact hT_le_step t ht)
    have hN_c : N ≤ c * a₂ := by
      have h1mN : (1 - ϖ) * N ≤ a₂ := by linarith
      calc N = c * ((1 - ϖ) * N) := by dsimp only [c]; field_simp [h1m.ne']
        _ ≤ c * a₂ := mul_le_mul_of_nonneg_left h1mN hc_pos.le
    intro t ht
    have hexp_ge : 1 ≤ Real.exp (-α₁ * t) :=
      Real.one_le_exp (mul_nonneg (neg_nonneg.mpr hα₁) ht)
    calc T t ≤ N := hT_le_N t ht
      _ ≤ c * a₂ := hN_c
      _ ≤ c * a₂ * Real.exp (-α₁ * t) :=
          le_mul_of_one_le_right (mul_nonneg hc_pos.le ha₂) hexp_ge
  · set B : ℝ → ℝ := fun t ↦ c * a₂ * Real.exp (-α₁ * t)
    have hB_nn : ∀ t ≥ 0, 0 ≤ B t := fun t _ ↦ by dsimp only [B]; positivity
    have hB_bdd : ∀ t ≥ 0, B t ≤ c * a₂ := fun t ht ↦ by
      dsimp only [B]
      have hexp : Real.exp (-α₁ * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα₁.le) ht)
      exact mul_le_of_le_one_right (mul_nonneg hc_pos.le ha₂) hexp
    set diffIm := (fun t ↦ T t - B t) '' Ici 0
    have hbdd_diff : BddAbove diffIm := ⟨C, by
      rintro y ⟨t, ht, rfl⟩
      linarith [hT_bdd t ht, hB_nn t ht]⟩
    have hne_diff : diffIm.Nonempty := ⟨T 0 - B 0, 0, le_rfl, rfl⟩
    set M := sSup diffIm
    by_cases hM : M ≤ 0
    · intro t ht
      have hle : T t - B t ≤ M := le_csSup hbdd_diff ⟨t, ht, rfl⟩
      linarith
    · push Not at hM
      have hT_le_BM : ∀ τ ≥ 0, T τ ≤ B τ + M := fun τ hτ ↦ by
        have hle : T τ - B τ ≤ M := le_csSup hbdd_diff ⟨τ, hτ, rfl⟩
        linarith
      have hdiff_le : ∀ t ≥ 0, T t - B t ≤ ϖ * M := fun t ht ↦ by
        have hB_Ioi_int : IntegrableOn (fun τ ↦ Real.exp (α * (t - τ)) * B τ) (Ioi t) volume := by
          have hmeas : AEStronglyMeasurable (fun τ ↦ Real.exp (α * (t - τ)) * B τ)
              (volume.restrict (Ioi t)) :=
            ((by fun_prop : Continuous fun τ ↦ Real.exp (α * (t - τ))).continuousOn.mul
              ((by fun_prop : Continuous B).continuousOn)).aestronglyMeasurable measurableSet_Ioi
          refine ((hker_Ioi_int t).1.const_mul (c * a₂)).mono' hmeas ?_
          rw [ae_restrict_iff' measurableSet_Ioi]
          refine Eventually.of_forall fun τ (hτ : t < τ) ↦ ?_
          have hτ0 : 0 ≤ τ := ht.trans hτ.le
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hB_nn τ hτ0)), mul_comm (c * _)]
          exact mul_le_mul_of_nonneg_left (hB_bdd τ hτ0) (Real.exp_pos _).le
        have hB_left_eq : ∫ τ in (0 : ℝ)..t, Real.exp (-α * (t - τ)) * B τ =
            c * a₂ * (∫ τ in (0 : ℝ)..t, Real.exp (-α * (t - τ)) * Real.exp (-α₁ * τ)) := by
          have hfun : (fun τ ↦ Real.exp (-α * (t - τ)) * B τ) =
              fun τ ↦ c * a₂ * (Real.exp (-α * (t - τ)) * Real.exp (-α₁ * τ)) := by
            ext τ; dsimp only [B]; ring
          rw [hfun, intervalIntegral.integral_const_mul]
        have hB_right_eq : ∫ τ in Ioi t, Real.exp (α * (t - τ)) * B τ =
            c * a₂ * (∫ τ in Ioi t, Real.exp (α * (t - τ)) * Real.exp (-α₁ * τ)) := by
          have hfun : (fun τ ↦ Real.exp (α * (t - τ)) * B τ) =
              fun τ ↦ c * a₂ * (Real.exp (α * (t - τ)) * Real.exp (-α₁ * τ)) := by
            ext τ; dsimp only [B]; ring
          rw [hfun, integral_const_mul]
        have hM_left : ∫ τ in (0 : ℝ)..t, Real.exp (-α * (t - τ)) * T τ ≤
            (∫ τ in (0 : ℝ)..t, Real.exp (-α * (t - τ)) * B τ) + M / α := by
          have h1 : ∫ τ in (0 : ℝ)..t, Real.exp (-α * (t - τ)) * T τ ≤
              ∫ τ in (0 : ℝ)..t, Real.exp (-α * (t - τ)) * (B τ + M) :=
            intervalIntegral.integral_mono_on ht (hI_int_left t ht)
              ((by fun_prop : Continuous fun τ ↦
                Real.exp (-α * (t - τ)) * (B τ + M)).intervalIntegrable _ _)
              fun τ hτ ↦ mul_le_mul_of_nonneg_left (hT_le_BM τ hτ.1) (Real.exp_pos _).le
          have h2 : ∫ τ in (0 : ℝ)..t, Real.exp (-α * (t - τ)) * (B τ + M) =
              (∫ τ in (0 : ℝ)..t, Real.exp (-α * (t - τ)) * B τ) +
                (∫ τ in (0 : ℝ)..t, Real.exp (-α * (t - τ))) * M := by
            have hfun : (fun τ ↦ Real.exp (-α * (t - τ)) * (B τ + M)) =
                fun τ ↦ Real.exp (-α * (t - τ)) * B τ + Real.exp (-α * (t - τ)) * M := by
              ext τ; ring
            rw [hfun, intervalIntegral.integral_add
              ((by fun_prop : Continuous fun τ ↦
                Real.exp (-α * (t - τ)) * B τ).intervalIntegrable _ _)
              ((by fun_prop : Continuous fun τ ↦
                Real.exp (-α * (t - τ)) * M).intervalIntegrable _ _),
              intervalIntegral.integral_mul_const]
          have h3 : ∫ τ in (0 : ℝ)..t, Real.exp (-α * (t - τ)) ≤ 1 / α :=
            (intervalIntegral_exp_kernel_left_le hα).trans
              (div_le_div_of_nonneg_right (sub_le_self 1 (Real.exp_pos _).le) hα.le)
          calc ∫ τ in (0 : ℝ)..t, Real.exp (-α * (t - τ)) * T τ
              ≤ (∫ τ in (0 : ℝ)..t, Real.exp (-α * (t - τ)) * B τ) +
                  (∫ τ in (0 : ℝ)..t, Real.exp (-α * (t - τ))) * M := h1.trans_eq h2
            _ ≤ (∫ τ in (0 : ℝ)..t, Real.exp (-α * (t - τ)) * B τ) + (1 / α) * M :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_right h3 hM.le)
            _ = (∫ τ in (0 : ℝ)..t, Real.exp (-α * (t - τ)) * B τ) + M / α := by ring
        have hM_right : ∫ τ in Ioi t, Real.exp (α * (t - τ)) * T τ ≤
            (∫ τ in Ioi t, Real.exp (α * (t - τ)) * B τ) + M / α := by
          have h1 : ∫ τ in Ioi t, Real.exp (α * (t - τ)) * T τ ≤
              ∫ τ in Ioi t, Real.exp (α * (t - τ)) * (B τ + M) :=
            setIntegral_mono_on (hIoi_int_T t ht)
              (hB_Ioi_int.add ((hker_Ioi_int t).1.mul_const M) |>.congr_fun
                (fun τ _ ↦ by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi)
              measurableSet_Ioi
              fun τ (hτ : t < τ) ↦ mul_le_mul_of_nonneg_left (hT_le_BM τ (ht.trans hτ.le))
                (Real.exp_pos _).le
          have h2 : ∫ τ in Ioi t, Real.exp (α * (t - τ)) * (B τ + M) =
              (∫ τ in Ioi t, Real.exp (α * (t - τ)) * B τ) +
                (∫ τ in Ioi t, Real.exp (α * (t - τ))) * M := by
            have hfun : (fun τ ↦ Real.exp (α * (t - τ)) * (B τ + M)) =
                fun τ ↦ Real.exp (α * (t - τ)) * B τ + Real.exp (α * (t - τ)) * M := by
              ext τ; ring
            rw [hfun, integral_add hB_Ioi_int ((hker_Ioi_int t).1.mul_const M), integral_mul_const]
          rw [(hker_Ioi_int t).2] at h2
          calc ∫ τ in Ioi t, Real.exp (α * (t - τ)) * T τ
              ≤ (∫ τ in Ioi t, Real.exp (α * (t - τ)) * B τ) + (1 / α) * M := h1.trans_eq h2
            _ = (∫ τ in Ioi t, Real.exp (α * (t - τ)) * B τ) + M / α := by ring
        have hker_left_exp :
            Real.exp (-α * t) + a₃ * c *
                (∫ τ in (0 : ℝ)..t, Real.exp (-α * (t - τ)) * Real.exp (-α₁ * τ)) =
              Real.exp (-α₁ * t) := by
          have hcomp := intervalIntegral_exp_left_comp (α := α) ha₃ h1m (t := t)
          have hdiv : a₃ / (1 - ϖ) = a₃ * c := by dsimp only [c]; ring
          have hα₁_eq : α₁ = α - a₃ / (1 - ϖ) := dichotomyExponent_def α a₃ a₄
          rw [hdiv] at hcomp
          simpa only [← hdiv, ← hα₁_eq] using hcomp
        have hker_right_exp :
            ∫ τ in Ioi t, Real.exp (α * (t - τ)) * Real.exp (-α₁ * τ) ≤
              Real.exp (-α₁ * t) / α := by
          rw [(integrableOn_Ioi_exp_kernel_mul_exp (by linarith : 0 < α + α₁)).2]
          exact div_le_div_of_nonneg_left (Real.exp_pos _).le hα (by linarith)
        have halg := naulin_pinto_comparison_algebra hα ha₂ ha₃ (dichotomyRatio_def α a₃ a₄) hϖ_lt
        have hKB_le : a₂ * Real.exp (-α * t)
            + a₃ * (∫ τ in (0 : ℝ)..t, Real.exp (-α * (t - τ)) * B τ)
            + a₄ * (∫ τ in Ioi t, Real.exp (α * (t - τ)) * B τ) ≤ B t := by
          rw [hB_left_eq, hB_right_eq]
          have h1 : a₃ * (c * a₂ * (∫ τ in (0 : ℝ)..t,
                Real.exp (-α * (t - τ)) * Real.exp (-α₁ * τ))) +
              a₂ * Real.exp (-α * t) = a₂ * Real.exp (-α₁ * t) := by
            calc a₃ * (c * a₂ * (∫ τ in (0 : ℝ)..t,
                  Real.exp (-α * (t - τ)) * Real.exp (-α₁ * τ))) + a₂ * Real.exp (-α * t)
                = a₂ * (Real.exp (-α * t) + a₃ * c * (∫ τ in (0 : ℝ)..t,
                    Real.exp (-α * (t - τ)) * Real.exp (-α₁ * τ))) := by ring
              _ = a₂ * Real.exp (-α₁ * t) := by rw [hker_left_exp]
          have h2 : a₄ * (c * a₂ * (∫ τ in Ioi t,
                Real.exp (α * (t - τ)) * Real.exp (-α₁ * τ))) ≤
              c * a₂ * (a₄ / α) * Real.exp (-α₁ * t) := by
            calc a₄ * (c * a₂ * (∫ τ in Ioi t, Real.exp (α * (t - τ)) * Real.exp (-α₁ * τ)))
                ≤ a₄ * (c * a₂ * (Real.exp (-α₁ * t) / α)) := by gcongr
              _ = c * a₂ * (a₄ / α) * Real.exp (-α₁ * t) := by ring
          calc a₂ * Real.exp (-α * t) +
                a₃ * (c * a₂ * (∫ τ in (0 : ℝ)..t,
                  Real.exp (-α * (t - τ)) * Real.exp (-α₁ * τ))) +
                a₄ * (c * a₂ * (∫ τ in Ioi t, Real.exp (α * (t - τ)) * Real.exp (-α₁ * τ)))
              = (a₃ * (c * a₂ * (∫ τ in (0 : ℝ)..t,
                    Real.exp (-α * (t - τ)) * Real.exp (-α₁ * τ))) + a₂ * Real.exp (-α * t)) +
                  a₄ * (c * a₂ * (∫ τ in Ioi t,
                    Real.exp (α * (t - τ)) * Real.exp (-α₁ * τ))) := by ring
            _ = a₂ * Real.exp (-α₁ * t) +
                  a₄ * (c * a₂ * (∫ τ in Ioi t,
                    Real.exp (α * (t - τ)) * Real.exp (-α₁ * τ))) := by rw [h1]
            _ ≤ a₂ * Real.exp (-α₁ * t) + c * a₂ * (a₄ / α) * Real.exp (-α₁ * t) :=
                add_le_add le_rfl h2
            _ = (c * a₂ * (a₄ / α) + a₂) * Real.exp (-α₁ * t) := by ring
            _ ≤ (c * a₂) * Real.exp (-α₁ * t) := by gcongr
            _ = B t := rfl
        have hT_bound : T t ≤ B t + ϖ * M := by
          have hl : a₃ * (∫ τ in (0 : ℝ)..t, Real.exp (-α * (t - τ)) * T τ) ≤
              a₃ * ((∫ τ in (0 : ℝ)..t, Real.exp (-α * (t - τ)) * B τ) + M / α) :=
            mul_le_mul_of_nonneg_left hM_left ha₃
          have hr : a₄ * (∫ τ in Ioi t, Real.exp (α * (t - τ)) * T τ) ≤
              a₄ * ((∫ τ in Ioi t, Real.exp (α * (t - τ)) * B τ) + M / α) :=
            mul_le_mul_of_nonneg_left hM_right ha₄
          have hstep1 := (hineq t ht).trans (add_le_add (add_le_add le_rfl hl) hr)
          calc T t ≤ a₂ * Real.exp (-α * t)
                + a₃ * ((∫ τ in (0 : ℝ)..t, Real.exp (-α * (t - τ)) * B τ) + M / α)
                + a₄ * ((∫ τ in Ioi t, Real.exp (α * (t - τ)) * B τ) + M / α) := hstep1
            _ = (a₂ * Real.exp (-α * t)
                  + a₃ * (∫ τ in (0 : ℝ)..t, Real.exp (-α * (t - τ)) * B τ)
                  + a₄ * (∫ τ in Ioi t, Real.exp (α * (t - τ)) * B τ)) + ϖ * M := by
                dsimp only [ϖ]; rw [dichotomyRatio_def]; ring
            _ ≤ B t + ϖ * M := add_le_add hKB_le le_rfl
        linarith
      have hM_le : M ≤ ϖ * M := csSup_le hne_diff (by rintro y ⟨t, ht, rfl⟩; exact hdiff_le t ht)
      nlinarith

end NaulinPinto

section BellmanAndSharpness

/-- **Two-Sided Exponential Bellman–Grönwall Estimate.**
If $\varphi : \mathbb{R} \to \mathbb{R}$ is continuous and satisfies the forward and backward
exponential integral inequalities with $c, K \ge 0$ and $\omega \in \mathbb{R}$, then
$\varphi(t) \le c e^{(K + \omega)|t|}$ for all $t \in \mathbb{R}$. -/
theorem bellman_gronwall_two_sided {φ : ℝ → ℝ} {c K ω : ℝ} (hφ : Continuous φ) (hK : 0 ≤ K)
    (hfwd : ∀ t ≥ 0,
      φ t ≤ c * Real.exp (ω * t) + K * ∫ s in (0 : ℝ)..t, Real.exp (ω * (t - s)) * φ s)
    (hbwd : ∀ t ≤ 0,
      φ t ≤ c * Real.exp (-ω * t) + K * ∫ s in t..(0 : ℝ), Real.exp (ω * (s - t)) * φ s) :
    ∀ t : ℝ, φ t ≤ c * Real.exp ((K + ω) * |t|) := by
  have hfwd_bound : ∀ {ψ : ℝ → ℝ}, Continuous ψ →
      (∀ t ≥ 0, ψ t ≤ c * Real.exp (ω * t) +
        K * ∫ s in (0 : ℝ)..t, Real.exp (ω * (t - s)) * ψ s) →
      ∀ t ≥ 0, ψ t ≤ c * Real.exp ((K + ω) * t) := by
    intro ψ hψ hψ_ineq t ht
    set g : ℝ → ℝ := fun r ↦ Real.exp (-ω * r) * ψ r
    have hg_cont : ContinuousOn g (Icc 0 t) :=
      (Continuous.mul (by fun_prop) hψ).continuousOn
    have hg_ineq : ∀ r ∈ Icc 0 t, g r ≤ c + K * ∫ s in (0 : ℝ)..r, g s := by
      intro r hr
      have hr0 : 0 ≤ r := hr.1
      have h1 := mul_le_mul_of_nonneg_left (hψ_ineq r hr0) (Real.exp_pos (-ω * r)).le
      have hLHS : Real.exp (-ω * r) * (c * Real.exp (ω * r)) = c := by
        rw [mul_left_comm, ← Real.exp_add]; simp
      have hRHS : Real.exp (-ω * r) * (K * ∫ s in (0 : ℝ)..r, Real.exp (ω * (r - s)) * ψ s) =
          K * ∫ s in (0 : ℝ)..r, g s := by
        rw [mul_left_comm, ← intervalIntegral.integral_const_mul]
        congr 1
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        dsimp only [g]
        rw [← mul_assoc, ← Real.exp_add]
        congr 2; ring
      rw [mul_add, hLHS, hRHS] at h1
      exact h1
    have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral hg_cont hK hg_ineq t ⟨ht, le_rfl⟩
    rw [sub_zero] at hgr
    have hmul := mul_le_mul_of_nonneg_left hgr (Real.exp_pos (ω * t)).le
    have hL : Real.exp (ω * t) * g t = ψ t := by
      dsimp only [g]; rw [← mul_assoc, ← Real.exp_add]; simp
    have hR : Real.exp (ω * t) * (c * Real.exp (K * t)) = c * Real.exp ((K + ω) * t) := by
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    rwa [hL, hR] at hmul
  intro t
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact hfwd_bound hφ hfwd t ht
  · rw [abs_of_nonpos ht]
    set φ' : ℝ → ℝ := fun u ↦ φ (-u)
    have hφ' : Continuous φ' := hφ.comp continuous_neg
    have hφ'_ineq : ∀ u ≥ 0, φ' u ≤ c * Real.exp (ω * u) +
        K * ∫ s in (0 : ℝ)..u, Real.exp (ω * (u - s)) * φ' s := by
      intro u hu
      have h1 : φ' u ≤ c * Real.exp (-ω * -u) +
          K * ∫ s in (-u)..(0 : ℝ), Real.exp (ω * (s - -u)) * φ s := hbwd (-u) (by linarith)
      have hint : ∫ s in (-u)..(0 : ℝ), Real.exp (ω * (s - -u)) * φ s =
          ∫ s in (0 : ℝ)..u, Real.exp (ω * (u - s)) * φ' s := by
        have hcomp := intervalIntegral.integral_comp_neg (a := 0) (b := u)
          (f := fun s ↦ Real.exp (ω * (u + s)) * φ s)
        rw [neg_zero] at hcomp
        refine Eq.trans ?_ hcomp.symm
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        congr 2; ring
      rw [hint, show -ω * -u = ω * u by ring] at h1
      exact h1
    simpa only [φ', neg_neg] using hfwd_bound hφ' hφ'_ineq (-t) (neg_nonneg.mpr ht)

/-- **Exact Sharpness Witness at the Threshold $a_3 + a_4 = \alpha$.**
For $\alpha = a_3 = 1$, $a_4 = 0$, $a_1 = 1$, $a_2 = 0$, the unbounded function $T(t) = 1 + t$
satisfies the dichotomy integral equation identically on $[0, \infty)$. -/
theorem dichotomy_sharpness_witness (t : ℝ) :
    (1 + t : ℝ) = 1 + 0 * Real.exp (-1 * t) +
      1 * ∫ τ in (0 : ℝ)..t, Real.exp (-1 * (t - τ)) * (1 + τ) := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun τ : ℝ ↦ τ * Real.exp τ) (Real.exp x * (1 + x)) x := fun x _ ↦ by
    have := (hasDerivAt_id x).mul (Real.hasDerivAt_exp x)
    exact this.congr_deriv (by simp only [id_eq, one_mul]; ring)
  have hfun : (fun τ : ℝ ↦ Real.exp (-1 * (t - τ)) * (1 + τ)) =
      fun τ : ℝ ↦ Real.exp (-t) * (Real.exp τ * (1 + τ)) := by
    ext τ
    rw [← mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hcont : Continuous (fun τ : ℝ ↦ Real.exp τ * (1 + τ)) := by fun_prop
  rw [hfun, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 t)]
  simp only [zero_mul, sub_zero, one_mul]
  rw [← mul_assoc, mul_comm (Real.exp (-t)) t, mul_assoc, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, mul_one]
  ring

/-- At the threshold $a_3 + a_4 = \alpha = 1$ ($a_3 = 1, a_4 = 0$), no uniform constant $C$ bounds
every nonnegative continuous solution on finite intervals $[0, s]$. -/
theorem not_uniform_dichotomy_bound_of_threshold_eq :
    ¬ ∃ C : ℝ, ∀ (s : ℝ) (T : ℝ → ℝ), 0 ≤ s → ContinuousOn T (Icc 0 s) →
      (∀ t ∈ Icc 0 s, 0 ≤ T t) →
      (∀ t ∈ Icc 0 s, T t ≤ 1 + 1 * ∫ τ in (0 : ℝ)..t, Real.exp (-1 * (t - τ)) * T τ) →
      ∀ t ∈ Icc 0 s, T t ≤ C := by
  rintro ⟨C, hC⟩
  set s := max C 0 + 1
  have hs : 0 ≤ s := by positivity
  have hT_cont : ContinuousOn (fun t : ℝ ↦ 1 + t) (Icc 0 s) := by fun_prop
  have hT_nn : ∀ t ∈ Icc 0 s, 0 ≤ (1 + t : ℝ) := fun t ht ↦ by linarith [ht.1]
  have hineq : ∀ t ∈ Icc 0 s,
      (1 + t : ℝ) ≤ 1 + 1 * ∫ τ in (0 : ℝ)..t, Real.exp (-1 * (t - τ)) * (1 + τ) :=
    fun t _ ↦ by linarith [dichotomy_sharpness_witness t]
  have hle := hC s (fun t ↦ 1 + t) hs hT_cont hT_nn hineq s ⟨hs, le_rfl⟩
  linarith [le_max_left C 0]

end BellmanAndSharpness

end Dynamics

end
