module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Dimensional Non-Stationary Oscillatory Integration by Parts

This module establishes single-step oscillatory integration by parts and $\mathcal{O}(\lambda^{-1})$
decay bounds on finite intervals $[a, b]$, semi-infinite rays $[x_1, \infty)$ and $(-\infty, x_1]$,
and the whole real line $\mathbb{R}$, along with $o(\lambda^{-1 / 2})$ vanishing and sufficient
integrability criteria for $(g / \Psi')'$.

## Main declarations

* `Asymptotics.intervalIntegral_cexp_mul_eq_ibp`
* `Asymptotics.norm_intervalIntegral_cexp_mul_le`
* `Asymptotics.tendsto_div_deriv_Ici_atTop`
* `Asymptotics.norm_setIntegral_Ici_cexp_mul_le`
* `Asymptotics.isBigO_setIntegral_Ici_cexp_mul`
* `Asymptotics.tendsto_sqrt_mul_setIntegral_Ici_cexp_mul_zero`
* `Asymptotics.tendsto_div_deriv_Iic_atBot`
* `Asymptotics.norm_setIntegral_Iic_cexp_mul_le`
* `Asymptotics.isBigO_setIntegral_Iic_cexp_mul`
* `Asymptotics.tendsto_sqrt_mul_setIntegral_Iic_cexp_mul_zero`
* `Asymptotics.norm_integral_cexp_mul_le`
* `Asymptotics.isBigO_integral_cexp_mul`
* `Asymptotics.tendsto_sqrt_mul_integral_cexp_mul_zero`
* `Asymptotics.exists_tendsto_intervalIntegral_cexp_mul_atTop`
* `Asymptotics.exists_tendsto_intervalIntegral_cexp_mul_atBot`
* `Asymptotics.integrableOn_deriv_div_deriv_of_bdd`
* `Asymptotics.integrable_of_norm_le_div_one_add_sq`
* `Asymptotics.integrableOn_Ici_deriv_div_deriv_of_secondDeriv_pos`
* `Asymptotics.integrableOn_Iic_deriv_div_deriv_of_secondDeriv_pos`
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Asymptotics

private lemma norm_cexp_I_mul_real (t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_inv_I_mul_pos {lam : ℝ} (hlam : 0 < lam) :
    ‖(Complex.I * (lam : ℂ))⁻¹‖ = lam⁻¹ := by
  rw [norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_of_nonneg hlam.le]

private lemma hasDerivAt_oscillatory_ibp {Ψ : ℝ → ℝ} {g : ℝ → ℂ} {lam x : ℝ}
    (hlam : lam ≠ 0) (hΨ : DifferentiableAt ℝ Ψ x) (hdΨ_ne : deriv Ψ x ≠ 0)
    (hq : DifferentiableAt ℝ (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x) :
    HasDerivAt
      (fun y ↦ (Complex.I * (lam : ℂ))⁻¹ *
        Complex.exp (Complex.I * ((lam * Ψ y : ℝ) : ℂ)) * (g y / ((deriv Ψ y : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x +
        (Complex.I * (lam : ℂ))⁻¹ * Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) *
          deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x) x := by
  have hlam_c : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  have hdΨ_c : ((deriv Ψ x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdΨ_ne
  have hreal : HasDerivAt (fun y : ℝ ↦ ((lam * Ψ y : ℝ) : ℂ))
      (((lam * deriv Ψ x : ℝ) : ℂ)) x :=
    ((hΨ.hasDerivAt).const_mul lam).ofReal_comp
  have hexp : HasDerivAt (fun y : ℝ ↦ Complex.exp (Complex.I * ((lam * Ψ y : ℝ) : ℂ)))
      (Complex.I * (((lam * deriv Ψ x : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ))) x := by
    refine ((hreal.const_mul Complex.I).cexp).congr_deriv ?_
    ring
  have hprod : HasDerivAt
      (fun y ↦ (Complex.I * (lam : ℂ))⁻¹ *
        (Complex.exp (Complex.I * ((lam * Ψ y : ℝ) : ℂ)) * (g y / ((deriv Ψ y : ℝ) : ℂ))))
      ((Complex.I * (lam : ℂ))⁻¹ *
        (Complex.I * (((lam * deriv Ψ x : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * (g x / ((deriv Ψ x : ℝ) : ℂ)) +
        Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) *
          deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x)) x :=
    (hexp.mul hq.hasDerivAt).const_mul (Complex.I * (lam : ℂ))⁻¹
  have hfn : (fun y ↦ (Complex.I * (lam : ℂ))⁻¹ *
        (Complex.exp (Complex.I * ((lam * Ψ y : ℝ) : ℂ)) * (g y / ((deriv Ψ y : ℝ) : ℂ)))) =
      (fun y ↦ (Complex.I * (lam : ℂ))⁻¹ *
        Complex.exp (Complex.I * ((lam * Ψ y : ℝ) : ℂ)) * (g y / ((deriv Ψ y : ℝ) : ℂ))) := by
    ext y; ring
  rw [hfn] at hprod
  refine hprod.congr_deriv ?_
  have hcast : ((lam * deriv Ψ x : ℝ) : ℂ) = (lam : ℂ) * ((deriv Ψ x : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast]
  field_simp [Complex.I_ne_zero, hlam_c, hdΨ_c]

/-- Exact single-step oscillatory integration-by-parts identity on a finite interval $[a, b]$
($a \le b$) when $\Psi' \neq 0$ on $[a, b]$. -/
theorem intervalIntegral_cexp_mul_eq_ibp {Ψ : ℝ → ℝ} {g : ℝ → ℂ} {a b lam : ℝ}
    (hab : a ≤ b) (hlam : lam ≠ 0)
    (hΨ : ∀ x ∈ Icc a b, DifferentiableAt ℝ Ψ x)
    (hdΨ : ∀ x ∈ Icc a b, deriv Ψ x ≠ 0)
    (hq : ∀ x ∈ Icc a b, DifferentiableAt ℝ (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x)
    (hg_int : IntervalIntegrable g volume a b)
    (hdq_int : IntervalIntegrable (fun x ↦ deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x)
      volume a b) :
    ∫ x in a..b, Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x =
      (Complex.I * (lam : ℂ))⁻¹ *
        (Complex.exp (Complex.I * ((lam * Ψ b : ℝ) : ℂ)) * (g b / ((deriv Ψ b : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((lam * Ψ a : ℝ) : ℂ)) * (g a / ((deriv Ψ a : ℝ) : ℂ))) -
        (Complex.I * (lam : ℂ))⁻¹ *
          ∫ x in a..b, Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) *
            deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x := by
  let q : ℝ → ℂ := fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)
  let E : ℝ → ℂ := fun y ↦ Complex.exp (Complex.I * ((lam * Ψ y : ℝ) : ℂ))
  let F : ℝ → ℂ := fun y ↦ (Complex.I * (lam : ℂ))⁻¹ * E y * q y
  have hΨ_cont : ContinuousOn Ψ (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact fun x hx ↦ (hΨ x hx).continuousAt.continuousWithinAt
  have hE_cont : ContinuousOn E (uIcc a b) := by
    dsimp only [E]
    exact Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.mul hΨ_cont)))
  have hint1 : IntervalIntegrable (fun x ↦ E x * g x) volume a b :=
    hg_int.continuousOn_mul hE_cont
  have hint2 : IntervalIntegrable (fun x ↦ (Complex.I * (lam : ℂ))⁻¹ * E x * deriv q x)
      volume a b := by
    have h1 : IntervalIntegrable (fun x ↦ E x * deriv q x) volume a b :=
      hdq_int.continuousOn_mul hE_cont
    simpa [mul_assoc] using h1.const_mul (Complex.I * (lam : ℂ))⁻¹
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt F (E x * g x + (Complex.I * (lam : ℂ))⁻¹ * E x * deriv q x) x := by
    rw [uIcc_of_le hab]
    exact fun x hx ↦ hasDerivAt_oscillatory_ibp hlam (hΨ x hx) (hdΨ x hx) (hq x hx)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2] at hftc
  have hconst : (∫ x in a..b, (Complex.I * (lam : ℂ))⁻¹ * E x * deriv q x) =
      (Complex.I * (lam : ℂ))⁻¹ * ∫ x in a..b, E x * deriv q x := by
    simp_rw [mul_assoc]
    exact intervalIntegral.integral_const_mul _ _
  rw [hconst] at hftc
  dsimp only [F, E, q] at hftc ⊢
  linear_combination hftc

/-- Finite-interval single-step oscillatory integration-by-parts norm bound on $[a, b]$ ($a \le b$)
for $\lambda > 0$. -/
theorem norm_intervalIntegral_cexp_mul_le {Ψ : ℝ → ℝ} {g : ℝ → ℂ} {a b lam : ℝ}
    (hab : a ≤ b) (hlam : 0 < lam)
    (hΨ : ∀ x ∈ Icc a b, DifferentiableAt ℝ Ψ x)
    (hdΨ : ∀ x ∈ Icc a b, deriv Ψ x ≠ 0)
    (hq : ∀ x ∈ Icc a b, DifferentiableAt ℝ (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x)
    (hg_int : IntervalIntegrable g volume a b)
    (hdq_int : IntervalIntegrable (fun x ↦ deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x)
      volume a b) :
    ‖∫ x in a..b, Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x‖ ≤
      lam⁻¹ * (‖g a‖ / |deriv Ψ a| + ‖g b‖ / |deriv Ψ b| +
        ∫ x in a..b, ‖deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x‖) := by
  let q : ℝ → ℂ := fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)
  rw [intervalIntegral_cexp_mul_eq_ibp hab hlam.ne' hΨ hdΨ hq hg_int hdq_int]
  have hbnd_b : ‖Complex.exp (Complex.I * ((lam * Ψ b : ℝ) : ℂ)) * q b‖ =
      ‖g b‖ / |deriv Ψ b| := by
    dsimp only [q]
    rw [norm_mul, norm_cexp_I_mul_real, one_mul, norm_div, Complex.norm_real, Real.norm_eq_abs]
  have hbnd_a : ‖Complex.exp (Complex.I * ((lam * Ψ a : ℝ) : ℂ)) * q a‖ =
      ‖g a‖ / |deriv Ψ a| := by
    dsimp only [q]
    rw [norm_mul, norm_cexp_I_mul_real, one_mul, norm_div, Complex.norm_real, Real.norm_eq_abs]
  have hint_norm : ‖∫ x in a..b, Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * deriv q x‖ ≤
      ∫ x in a..b, ‖deriv q x‖ := by
    refine intervalIntegral.norm_integral_le_of_norm_le hab
      (Eventually.of_forall fun x _ ↦ ?_) hdq_int.norm
    rw [norm_mul, norm_cexp_I_mul_real, one_mul]
  calc
    ‖(Complex.I * (lam : ℂ))⁻¹ *
        (Complex.exp (Complex.I * ((lam * Ψ b : ℝ) : ℂ)) * q b -
          Complex.exp (Complex.I * ((lam * Ψ a : ℝ) : ℂ)) * q a) -
        (Complex.I * (lam : ℂ))⁻¹ *
          ∫ x in a..b, Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * deriv q x‖
        ≤ ‖(Complex.I * (lam : ℂ))⁻¹‖ *
            (‖Complex.exp (Complex.I * ((lam * Ψ b : ℝ) : ℂ)) * q b‖ +
              ‖Complex.exp (Complex.I * ((lam * Ψ a : ℝ) : ℂ)) * q a‖) +
          ‖(Complex.I * (lam : ℂ))⁻¹‖ *
            ‖∫ x in a..b, Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * deriv q x‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      gcongr
      exact norm_sub_le _ _
    _ ≤ lam⁻¹ * (‖g b‖ / |deriv Ψ b| + ‖g a‖ / |deriv Ψ a|) +
          lam⁻¹ * ∫ x in a..b, ‖deriv q x‖ := by
      rw [norm_inv_I_mul_pos hlam, hbnd_b, hbnd_a]
      gcongr
    _ = lam⁻¹ * (‖g a‖ / |deriv Ψ a| + ‖g b‖ / |deriv Ψ b| + ∫ x in a..b, ‖deriv q x‖) := by
      ring

/-- Automatic vanishing of $g(y) / \Psi'(y)$ at $+\infty$ when $|\Psi'| \ge c_0 > 0$,
$g \in L^1([x_1, \infty))$, and $(g / \Psi')' \in L^1([x_1, \infty))$. -/
theorem tendsto_div_deriv_Ici_atTop {Ψ : ℝ → ℝ} {g : ℝ → ℂ} {x₁ c₀ : ℝ}
    (hc₀ : 0 < c₀)
    (hq : ∀ x ∈ Ici x₁, DifferentiableAt ℝ (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x)
    (hlb : ∀ x ∈ Ici x₁, c₀ ≤ |deriv Ψ x|)
    (hg_int : IntegrableOn g (Ici x₁))
    (hdq_int : IntegrableOn (fun x ↦ deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x) (Ici x₁)) :
    Tendsto (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) atTop (𝓝 0) := by
  let q : ℝ → ℂ := fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)
  have hq_cont : ContinuousOn q (Ioi x₁) :=
    fun x hx ↦ (hq x (le_of_lt hx)).continuousAt.continuousWithinAt
  have hq_int : IntegrableOn q (Ioi x₁) := by
    refine ((hg_int.mono_set Ioi_subset_Ici_self).norm.const_mul c₀⁻¹).mono'
      (hq_cont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    dsimp only [q]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hc₀ (hlb x (le_of_lt hx))) (norm_nonneg _)
  exact tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
    (fun x hx ↦ (hq x (le_of_lt hx)).hasDerivAt)
    (hdq_int.mono_set Ioi_subset_Ici_self) hq_int

/-- Non-stationary oscillatory integration-by-parts bound on the right ray $[x_1, \infty)$ for
$\lambda > 0$. -/
theorem norm_setIntegral_Ici_cexp_mul_le {Ψ : ℝ → ℝ} {g : ℝ → ℂ} {x₁ c₀ lam : ℝ}
    (hc₀ : 0 < c₀) (hlam : 0 < lam)
    (hΨ : ∀ x ∈ Ici x₁, DifferentiableAt ℝ Ψ x)
    (hq : ∀ x ∈ Ici x₁, DifferentiableAt ℝ (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x)
    (hlb : ∀ x ∈ Ici x₁, c₀ ≤ |deriv Ψ x|)
    (hg_int : IntegrableOn g (Ici x₁))
    (hdq_int : IntegrableOn (fun x ↦ deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x) (Ici x₁)) :
    ‖∫ x in Ici x₁, Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x‖ ≤
      lam⁻¹ * (‖g x₁‖ / c₀ +
        ∫ x in Ici x₁, ‖deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x‖) := by
  let q : ℝ → ℂ := fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)
  let E : ℝ → ℂ := fun y ↦ Complex.exp (Complex.I * ((lam * Ψ y : ℝ) : ℂ))
  let F : ℝ → ℂ := fun y ↦ (Complex.I * (lam : ℂ))⁻¹ * E y * q y
  have hdΨ_ne : ∀ x ∈ Ici x₁, deriv Ψ x ≠ 0 := fun x hx h0 ↦ by
    have := hlb x hx; rw [h0, abs_zero] at this; linarith
  have hderiv : ∀ x ∈ Ici x₁,
      HasDerivAt F (E x * g x + (Complex.I * (lam : ℂ))⁻¹ * E x * deriv q x) x :=
    fun x hx ↦ hasDerivAt_oscillatory_ibp hlam.ne' (hΨ x hx) (hdΨ_ne x hx) (hq x hx)
  have hE_cont : ContinuousOn E (Ici x₁) :=
    Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.mul fun x hx ↦ (hΨ x hx).continuousAt.continuousWithinAt)))
  have hint1 : IntegrableOn (fun x ↦ E x * g x) (Ioi x₁) := by
    have hm : AEStronglyMeasurable (fun x ↦ E x * g x) (volume.restrict (Ioi x₁)) :=
      ((hE_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi).mul
        (hg_int.mono_set Ioi_subset_Ici_self).aestronglyMeasurable
    refine (hg_int.mono_set Ioi_subset_Ici_self).norm.mono' hm
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only [E]; rw [norm_mul, norm_cexp_I_mul_real, one_mul]
  have hint2_raw : IntegrableOn (fun x ↦ E x * deriv q x) (Ioi x₁) := by
    have hm : AEStronglyMeasurable (fun x ↦ E x * deriv q x) (volume.restrict (Ioi x₁)) :=
      ((hE_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi).mul
        (hdq_int.mono_set Ioi_subset_Ici_self).aestronglyMeasurable
    refine (hdq_int.mono_set Ioi_subset_Ici_self).norm.mono' hm
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only [E]; rw [norm_mul, norm_cexp_I_mul_real, one_mul]
  have hint2 : IntegrableOn (fun x ↦ (Complex.I * (lam : ℂ))⁻¹ * E x * deriv q x) (Ioi x₁) := by
    have hmul : Integrable (fun x ↦ (Complex.I * (lam : ℂ))⁻¹ * (E x * deriv q x))
        (volume.restrict (Ioi x₁)) :=
      hint2_raw.const_mul (Complex.I * (lam : ℂ))⁻¹
    exact hmul.congr (Eventually.of_forall fun x ↦ by ring)
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    have hq_lim := tendsto_div_deriv_Ici_atTop hc₀ hq hlb hg_int hdq_int
    have hlim_norm : Tendsto (fun x ↦ lam⁻¹ * ‖q x‖) atTop (𝓝 0) := by
      simpa only [norm_zero, mul_zero] using (tendsto_const_nhds (x := lam⁻¹)).mul hq_lim.norm
    refine squeeze_zero_norm (fun x ↦ ?_) hlim_norm
    dsimp only [F, E, q]
    rw [norm_mul, norm_mul, norm_inv_I_mul_pos hlam, norm_cexp_I_mul_real, mul_one]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint1.add hint2) hF_lim
  rw [integral_add hint1 hint2, zero_sub] at hftc
  have hid : ∫ x in Ici x₁, E x * g x =
      -F x₁ - (Complex.I * (lam : ℂ))⁻¹ * ∫ x in Ici x₁, E x * deriv q x := by
    rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]
    have hconst : ∫ x in Ioi x₁, (Complex.I * (lam : ℂ))⁻¹ * E x * deriv q x =
        (Complex.I * (lam : ℂ))⁻¹ * ∫ x in Ioi x₁, E x * deriv q x := by
      simp_rw [mul_assoc]; exact integral_const_mul _ _
    rw [hconst] at hftc
    linear_combination hftc
  rw [hid]
  have hFx₁ : ‖F x₁‖ ≤ lam⁻¹ * (‖g x₁‖ / c₀) := by
    dsimp only [F, E, q]
    rw [norm_mul, norm_mul, norm_inv_I_mul_pos hlam, norm_cexp_I_mul_real, mul_one,
      norm_div, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    exact hlb x₁ self_mem_Ici
  have hrem : ‖∫ x in Ici x₁, E x * deriv q x‖ ≤ ∫ x in Ici x₁, ‖deriv q x‖ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine le_of_eq (setIntegral_congr_fun measurableSet_Ici fun x _ ↦ ?_)
    dsimp only [E]; rw [norm_mul, norm_cexp_I_mul_real, one_mul]
  calc
    ‖-F x₁ - (Complex.I * (lam : ℂ))⁻¹ * ∫ x in Ici x₁, E x * deriv q x‖
        ≤ ‖-F x₁‖ + ‖(Complex.I * (lam : ℂ))⁻¹ * ∫ x in Ici x₁, E x * deriv q x‖ :=
      norm_sub_le _ _
    _ = ‖F x₁‖ + ‖(Complex.I * (lam : ℂ))⁻¹‖ * ‖∫ x in Ici x₁, E x * deriv q x‖ := by
      rw [norm_neg, norm_mul (Complex.I * (lam : ℂ))⁻¹]
    _ ≤ lam⁻¹ * (‖g x₁‖ / c₀) + lam⁻¹ * ∫ x in Ici x₁, ‖deriv q x‖ := by
      rw [norm_inv_I_mul_pos hlam]
      gcongr
    _ = lam⁻¹ * (‖g x₁‖ / c₀ + ∫ x in Ici x₁, ‖deriv q x‖) := by ring

/-- The right-ray oscillatory integral over $[x_1, \infty)$ is $\mathcal{O}(\lambda^{-1})$ as
$\lambda \to +\infty$. -/
theorem isBigO_setIntegral_Ici_cexp_mul {Ψ : ℝ → ℝ} {g : ℝ → ℂ} {x₁ c₀ : ℝ}
    (hc₀ : 0 < c₀)
    (hΨ : ∀ x ∈ Ici x₁, DifferentiableAt ℝ Ψ x)
    (hq : ∀ x ∈ Ici x₁, DifferentiableAt ℝ (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x)
    (hlb : ∀ x ∈ Ici x₁, c₀ ≤ |deriv Ψ x|)
    (hg_int : IntegrableOn g (Ici x₁))
    (hdq_int : IntegrableOn (fun x ↦ deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x) (Ici x₁)) :
    (fun lam : ℝ ↦ ∫ x in Ici x₁, Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x) =O[atTop]
      (fun lam : ℝ ↦ lam⁻¹) := by
  refine IsBigO.of_bound (‖g x₁‖ / c₀ +
    ∫ x in Ici x₁, ‖deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x‖) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hlam.le), mul_comm]
  exact norm_setIntegral_Ici_cexp_mul_le hc₀ hlam hΨ hq hlb hg_int hdq_int

private lemma tendsto_sqrt_mul_zero_of_norm_le_inv_mul {F : ℝ → ℂ} {C : ℝ}
    (hF : ∀ lam : ℝ, 0 < lam → ‖F lam‖ ≤ lam⁻¹ * C) :
    Tendsto (fun lam : ℝ ↦ ((√lam : ℝ) : ℂ) * F lam) atTop (𝓝 0) := by
  have hzero : Tendsto (fun lam : ℝ ↦ C / √lam) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  have hs : 0 < √lam := Real.sqrt_pos.mpr hlam
  rw [norm_mul, Complex.norm_of_nonneg hs.le]
  calc
    √lam * ‖F lam‖ ≤ √lam * (lam⁻¹ * C) :=
      mul_le_mul_of_nonneg_left (hF lam hlam) hs.le
    _ = C / √lam := by
      field_simp [hlam.ne', hs.ne']
      linear_combination C * Real.sq_sqrt hlam.le

/-- Multiplying the non-stationary right-ray integral over $[x_1, \infty)$ by $\sqrt{\lambda}$
produces a quantity tending to $0$ as $\lambda \to +\infty$. -/
theorem tendsto_sqrt_mul_setIntegral_Ici_cexp_mul_zero {Ψ : ℝ → ℝ} {g : ℝ → ℂ} {x₁ c₀ : ℝ}
    (hc₀ : 0 < c₀)
    (hΨ : ∀ x ∈ Ici x₁, DifferentiableAt ℝ Ψ x)
    (hq : ∀ x ∈ Ici x₁, DifferentiableAt ℝ (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x)
    (hlb : ∀ x ∈ Ici x₁, c₀ ≤ |deriv Ψ x|)
    (hg_int : IntegrableOn g (Ici x₁))
    (hdq_int : IntegrableOn (fun x ↦ deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x) (Ici x₁)) :
    Tendsto
      (fun lam : ℝ ↦ ((√lam : ℝ) : ℂ) *
        ∫ x in Ici x₁, Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x)
      atTop (𝓝 0) :=
  tendsto_sqrt_mul_zero_of_norm_le_inv_mul fun _ hlam ↦
    norm_setIntegral_Ici_cexp_mul_le hc₀ hlam hΨ hq hlb hg_int hdq_int

/-- Automatic vanishing of $g(y) / \Psi'(y)$ at $-\infty$ when $|\Psi'| \ge c_0 > 0$,
$g \in L^1((-\infty, x_1])$, and $(g / \Psi')' \in L^1((-\infty, x_1])$. -/
theorem tendsto_div_deriv_Iic_atBot {Ψ : ℝ → ℝ} {g : ℝ → ℂ} {x₁ c₀ : ℝ}
    (hc₀ : 0 < c₀)
    (hq : ∀ x ∈ Iic x₁, DifferentiableAt ℝ (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x)
    (hlb : ∀ x ∈ Iic x₁, c₀ ≤ |deriv Ψ x|)
    (hg_int : IntegrableOn g (Iic x₁))
    (hdq_int : IntegrableOn (fun x ↦ deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x) (Iic x₁)) :
    Tendsto (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) atBot (𝓝 0) := by
  let q : ℝ → ℂ := fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)
  have hq_cont : ContinuousOn q (Iic x₁) :=
    fun x hx ↦ (hq x hx).continuousAt.continuousWithinAt
  have hq_int : IntegrableOn q (Iic x₁) := by
    refine (hg_int.norm.const_mul c₀⁻¹).mono'
      (hq_cont.aestronglyMeasurable measurableSet_Iic) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    dsimp only [q]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hc₀ (hlb x hx)) (norm_nonneg _)
  exact tendsto_zero_of_hasDerivAt_of_integrableOn_Iic
    (fun x hx ↦ (hq x hx).hasDerivAt) hdq_int hq_int

/-- Non-stationary oscillatory integration-by-parts bound on the left ray $(-\infty, x_1]$ for
$\lambda > 0$. -/
theorem norm_setIntegral_Iic_cexp_mul_le {Ψ : ℝ → ℝ} {g : ℝ → ℂ} {x₁ c₀ lam : ℝ}
    (hc₀ : 0 < c₀) (hlam : 0 < lam)
    (hΨ : ∀ x ∈ Iic x₁, DifferentiableAt ℝ Ψ x)
    (hq : ∀ x ∈ Iic x₁, DifferentiableAt ℝ (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x)
    (hlb : ∀ x ∈ Iic x₁, c₀ ≤ |deriv Ψ x|)
    (hg_int : IntegrableOn g (Iic x₁))
    (hdq_int : IntegrableOn (fun x ↦ deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x) (Iic x₁)) :
    ‖∫ x in Iic x₁, Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x‖ ≤
      lam⁻¹ * (‖g x₁‖ / c₀ +
        ∫ x in Iic x₁, ‖deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x‖) := by
  let q : ℝ → ℂ := fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)
  let E : ℝ → ℂ := fun y ↦ Complex.exp (Complex.I * ((lam * Ψ y : ℝ) : ℂ))
  let F : ℝ → ℂ := fun y ↦ (Complex.I * (lam : ℂ))⁻¹ * E y * q y
  have hdΨ_ne : ∀ x ∈ Iic x₁, deriv Ψ x ≠ 0 := fun x hx h0 ↦ by
    have := hlb x hx; rw [h0, abs_zero] at this; linarith
  have hderiv : ∀ x ∈ Iic x₁,
      HasDerivAt F (E x * g x + (Complex.I * (lam : ℂ))⁻¹ * E x * deriv q x) x :=
    fun x hx ↦ hasDerivAt_oscillatory_ibp hlam.ne' (hΨ x hx) (hdΨ_ne x hx) (hq x hx)
  have hE_cont : ContinuousOn E (Iic x₁) :=
    Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.mul fun x hx ↦ (hΨ x hx).continuousAt.continuousWithinAt)))
  have hint1 : IntegrableOn (fun x ↦ E x * g x) (Iic x₁) := by
    have hm : AEStronglyMeasurable (fun x ↦ E x * g x) (volume.restrict (Iic x₁)) :=
      (hE_cont.aestronglyMeasurable measurableSet_Iic).mul hg_int.aestronglyMeasurable
    refine hg_int.norm.mono' hm (Eventually.of_forall fun x ↦ ?_)
    dsimp only [E]; rw [norm_mul, norm_cexp_I_mul_real, one_mul]
  have hint2_raw : IntegrableOn (fun x ↦ E x * deriv q x) (Iic x₁) := by
    have hm : AEStronglyMeasurable (fun x ↦ E x * deriv q x) (volume.restrict (Iic x₁)) :=
      (hE_cont.aestronglyMeasurable measurableSet_Iic).mul hdq_int.aestronglyMeasurable
    refine hdq_int.norm.mono' hm (Eventually.of_forall fun x ↦ ?_)
    dsimp only [E]; rw [norm_mul, norm_cexp_I_mul_real, one_mul]
  have hint2 : IntegrableOn (fun x ↦ (Complex.I * (lam : ℂ))⁻¹ * E x * deriv q x) (Iic x₁) := by
    have hmul : Integrable (fun x ↦ (Complex.I * (lam : ℂ))⁻¹ * (E x * deriv q x))
        (volume.restrict (Iic x₁)) :=
      hint2_raw.const_mul (Complex.I * (lam : ℂ))⁻¹
    exact hmul.congr (Eventually.of_forall fun x ↦ by ring)
  have hF_lim : Tendsto F atBot (𝓝 0) := by
    have hq_lim := tendsto_div_deriv_Iic_atBot hc₀ hq hlb hg_int hdq_int
    have hlim_norm : Tendsto (fun x ↦ lam⁻¹ * ‖q x‖) atBot (𝓝 0) := by
      simpa only [norm_zero, mul_zero] using (tendsto_const_nhds (x := lam⁻¹)).mul hq_lim.norm
    refine squeeze_zero_norm (fun x ↦ ?_) hlim_norm
    dsimp only [F, E, q]
    rw [norm_mul, norm_mul, norm_inv_I_mul_pos hlam, norm_cexp_I_mul_real, mul_one]
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto' hderiv (hint1.add hint2) hF_lim
  rw [integral_add hint1 hint2, sub_zero] at hftc
  have hid : ∫ x in Iic x₁, E x * g x =
      F x₁ - (Complex.I * (lam : ℂ))⁻¹ * ∫ x in Iic x₁, E x * deriv q x := by
    have hconst : ∫ x in Iic x₁, (Complex.I * (lam : ℂ))⁻¹ * E x * deriv q x =
        (Complex.I * (lam : ℂ))⁻¹ * ∫ x in Iic x₁, E x * deriv q x := by
      simp_rw [mul_assoc]; exact integral_const_mul _ _
    rw [hconst] at hftc
    linear_combination hftc
  rw [hid]
  have hFx₁ : ‖F x₁‖ ≤ lam⁻¹ * (‖g x₁‖ / c₀) := by
    dsimp only [F, E, q]
    rw [norm_mul, norm_mul, norm_inv_I_mul_pos hlam, norm_cexp_I_mul_real, mul_one,
      norm_div, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    exact hlb x₁ self_mem_Iic
  have hrem : ‖∫ x in Iic x₁, E x * deriv q x‖ ≤ ∫ x in Iic x₁, ‖deriv q x‖ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine le_of_eq (setIntegral_congr_fun measurableSet_Iic fun x _ ↦ ?_)
    dsimp only [E]; rw [norm_mul, norm_cexp_I_mul_real, one_mul]
  calc
    ‖F x₁ - (Complex.I * (lam : ℂ))⁻¹ * ∫ x in Iic x₁, E x * deriv q x‖
        ≤ ‖F x₁‖ + ‖(Complex.I * (lam : ℂ))⁻¹ * ∫ x in Iic x₁, E x * deriv q x‖ :=
      norm_sub_le _ _
    _ = ‖F x₁‖ + ‖(Complex.I * (lam : ℂ))⁻¹‖ * ‖∫ x in Iic x₁, E x * deriv q x‖ := by
      rw [norm_mul (Complex.I * (lam : ℂ))⁻¹]
    _ ≤ lam⁻¹ * (‖g x₁‖ / c₀) + lam⁻¹ * ∫ x in Iic x₁, ‖deriv q x‖ := by
      rw [norm_inv_I_mul_pos hlam]
      gcongr
    _ = lam⁻¹ * (‖g x₁‖ / c₀ + ∫ x in Iic x₁, ‖deriv q x‖) := by ring

/-- The left-ray oscillatory integral over $(-\infty, x_1]$ is $\mathcal{O}(\lambda^{-1})$ as
$\lambda \to +\infty$. -/
theorem isBigO_setIntegral_Iic_cexp_mul {Ψ : ℝ → ℝ} {g : ℝ → ℂ} {x₁ c₀ : ℝ}
    (hc₀ : 0 < c₀)
    (hΨ : ∀ x ∈ Iic x₁, DifferentiableAt ℝ Ψ x)
    (hq : ∀ x ∈ Iic x₁, DifferentiableAt ℝ (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x)
    (hlb : ∀ x ∈ Iic x₁, c₀ ≤ |deriv Ψ x|)
    (hg_int : IntegrableOn g (Iic x₁))
    (hdq_int : IntegrableOn (fun x ↦ deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x) (Iic x₁)) :
    (fun lam : ℝ ↦ ∫ x in Iic x₁, Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x) =O[atTop]
      (fun lam : ℝ ↦ lam⁻¹) := by
  refine IsBigO.of_bound (‖g x₁‖ / c₀ +
    ∫ x in Iic x₁, ‖deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x‖) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hlam.le), mul_comm]
  exact norm_setIntegral_Iic_cexp_mul_le hc₀ hlam hΨ hq hlb hg_int hdq_int

/-- Multiplying the non-stationary left-ray integral over $(-\infty, x_1]$ by $\sqrt{\lambda}$
produces a quantity tending to $0$ as $\lambda \to +\infty$. -/
theorem tendsto_sqrt_mul_setIntegral_Iic_cexp_mul_zero {Ψ : ℝ → ℝ} {g : ℝ → ℂ} {x₁ c₀ : ℝ}
    (hc₀ : 0 < c₀)
    (hΨ : ∀ x ∈ Iic x₁, DifferentiableAt ℝ Ψ x)
    (hq : ∀ x ∈ Iic x₁, DifferentiableAt ℝ (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x)
    (hlb : ∀ x ∈ Iic x₁, c₀ ≤ |deriv Ψ x|)
    (hg_int : IntegrableOn g (Iic x₁))
    (hdq_int : IntegrableOn (fun x ↦ deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x) (Iic x₁)) :
    Tendsto
      (fun lam : ℝ ↦ ((√lam : ℝ) : ℂ) *
        ∫ x in Iic x₁, Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x)
      atTop (𝓝 0) :=
  tendsto_sqrt_mul_zero_of_norm_le_inv_mul fun _ hlam ↦
    norm_setIntegral_Iic_cexp_mul_le hc₀ hlam hΨ hq hlb hg_int hdq_int

/-- Global non-stationary oscillatory integration-by-parts bound on `ℝ` when
$|\Psi'(x)| \ge c_0 > 0$ everywhere on `ℝ` (boundary terms cancel completely). -/
theorem norm_integral_cexp_mul_le {Ψ : ℝ → ℝ} {g : ℝ → ℂ} {c₀ lam : ℝ}
    (hc₀ : 0 < c₀) (hlam : 0 < lam)
    (hΨ : ∀ x : ℝ, DifferentiableAt ℝ Ψ x)
    (hq : ∀ x : ℝ, DifferentiableAt ℝ (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x)
    (hlb : ∀ x : ℝ, c₀ ≤ |deriv Ψ x|)
    (hg_int : Integrable g)
    (hdq_int : Integrable (fun x ↦ deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x)) :
    ‖∫ x : ℝ, Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x‖ ≤
      lam⁻¹ * ∫ x : ℝ, ‖deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x‖ := by
  let q : ℝ → ℂ := fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)
  let E : ℝ → ℂ := fun y ↦ Complex.exp (Complex.I * ((lam * Ψ y : ℝ) : ℂ))
  let F : ℝ → ℂ := fun y ↦ (Complex.I * (lam : ℂ))⁻¹ * E y * q y
  have hdΨ_ne : ∀ x : ℝ, deriv Ψ x ≠ 0 := fun x h0 ↦ by
    have := hlb x; rw [h0, abs_zero] at this; linarith
  have hderiv : ∀ x : ℝ,
      HasDerivAt F (E x * g x + (Complex.I * (lam : ℂ))⁻¹ * E x * deriv q x) x :=
    fun x ↦ hasDerivAt_oscillatory_ibp hlam.ne' (hΨ x) (hdΨ_ne x) (hq x)
  have hE_cont : Continuous E :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul (Differentiable.continuous hΨ))))
  have hint1 : Integrable (fun x ↦ E x * g x) := by
    refine hg_int.norm.mono' (hE_cont.aestronglyMeasurable.mul hg_int.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only [E]; rw [norm_mul, norm_cexp_I_mul_real, one_mul]
  have hint2_raw : Integrable (fun x ↦ E x * deriv q x) := by
    refine hdq_int.norm.mono' (hE_cont.aestronglyMeasurable.mul hdq_int.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only [E]; rw [norm_mul, norm_cexp_I_mul_real, one_mul]
  have hint2 : Integrable (fun x ↦ (Complex.I * (lam : ℂ))⁻¹ * E x * deriv q x) := by
    simpa [mul_assoc] using hint2_raw.const_mul (Complex.I * (lam : ℂ))⁻¹
  have htop : Tendsto F atTop (𝓝 0) := by
    have hq_lim := tendsto_div_deriv_Ici_atTop (x₁ := 0) hc₀ (fun x _ ↦ hq x) (fun x _ ↦ hlb x)
      hg_int.integrableOn hdq_int.integrableOn
    have hlim_norm : Tendsto (fun x ↦ lam⁻¹ * ‖q x‖) atTop (𝓝 0) := by
      simpa only [norm_zero, mul_zero] using (tendsto_const_nhds (x := lam⁻¹)).mul hq_lim.norm
    refine squeeze_zero_norm (fun x ↦ ?_) hlim_norm
    dsimp only [F, E, q]
    rw [norm_mul, norm_mul, norm_inv_I_mul_pos hlam, norm_cexp_I_mul_real, mul_one]
  have hbot : Tendsto F atBot (𝓝 0) := by
    have hq_lim := tendsto_div_deriv_Iic_atBot (x₁ := 0) hc₀ (fun x _ ↦ hq x) (fun x _ ↦ hlb x)
      hg_int.integrableOn hdq_int.integrableOn
    have hlim_norm : Tendsto (fun x ↦ lam⁻¹ * ‖q x‖) atBot (𝓝 0) := by
      simpa only [norm_zero, mul_zero] using (tendsto_const_nhds (x := lam⁻¹)).mul hq_lim.norm
    refine squeeze_zero_norm (fun x ↦ ?_) hlim_norm
    dsimp only [F, E, q]
    rw [norm_mul, norm_mul, norm_inv_I_mul_pos hlam, norm_cexp_I_mul_real, mul_one]
  have hftc := integral_of_hasDerivAt_of_tendsto hderiv (hint1.add hint2) hbot htop
  rw [integral_add hint1 hint2, sub_zero] at hftc
  have hid : ∫ x : ℝ, E x * g x =
      -(Complex.I * (lam : ℂ))⁻¹ * ∫ x : ℝ, E x * deriv q x := by
    have hconst : ∫ x : ℝ, (Complex.I * (lam : ℂ))⁻¹ * E x * deriv q x =
        (Complex.I * (lam : ℂ))⁻¹ * ∫ x : ℝ, E x * deriv q x := by
      simp_rw [mul_assoc]; exact integral_const_mul _ _
    rw [hconst] at hftc
    linear_combination hftc
  rw [hid, norm_mul, norm_neg, norm_inv_I_mul_pos hlam]
  gcongr
  refine (norm_integral_le_integral_norm _).trans ?_
  refine le_of_eq (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
  dsimp only [E]; rw [norm_mul, norm_cexp_I_mul_real, one_mul]

/-- Whole-line non-stationary $\mathcal{O}(\lambda^{-1})$ decay when $|\Psi'(x)| \ge c_0 > 0$ on
`ℝ`. -/
theorem isBigO_integral_cexp_mul {Ψ : ℝ → ℝ} {g : ℝ → ℂ} {c₀ : ℝ}
    (hc₀ : 0 < c₀)
    (hΨ : ∀ x : ℝ, DifferentiableAt ℝ Ψ x)
    (hq : ∀ x : ℝ, DifferentiableAt ℝ (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x)
    (hlb : ∀ x : ℝ, c₀ ≤ |deriv Ψ x|)
    (hg_int : Integrable g)
    (hdq_int : Integrable (fun x ↦ deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x)) :
    (fun lam : ℝ ↦ ∫ x : ℝ, Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x) =O[atTop]
      (fun lam : ℝ ↦ lam⁻¹) := by
  refine IsBigO.of_bound (∫ x : ℝ, ‖deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x‖) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hlam.le), mul_comm]
  exact norm_integral_cexp_mul_le hc₀ hlam hΨ hq hlb hg_int hdq_int

/-- Whole-line non-stationary $o(\lambda^{-1 / 2})$ vanishing when $|\Psi'(x)| \ge c_0 > 0$ on
`ℝ`. -/
theorem tendsto_sqrt_mul_integral_cexp_mul_zero {Ψ : ℝ → ℝ} {g : ℝ → ℂ} {c₀ : ℝ}
    (hc₀ : 0 < c₀)
    (hΨ : ∀ x : ℝ, DifferentiableAt ℝ Ψ x)
    (hq : ∀ x : ℝ, DifferentiableAt ℝ (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x)
    (hlb : ∀ x : ℝ, c₀ ≤ |deriv Ψ x|)
    (hg_int : Integrable g)
    (hdq_int : Integrable (fun x ↦ deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x)) :
    Tendsto
      (fun lam : ℝ ↦ ((√lam : ℝ) : ℂ) *
        ∫ x : ℝ, Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x)
      atTop (𝓝 0) :=
  tendsto_sqrt_mul_zero_of_norm_le_inv_mul fun _ hlam ↦
    norm_integral_cexp_mul_le hc₀ hlam hΨ hq hlb hg_int hdq_int

/-- Improper oscillatory integration-by-parts convergence and $\lambda^{-1}$ bound on the right ray
$[x_2, \infty)$ for conditionally convergent amplitudes satisfying $\lim_{x \to +\infty} g(x) = 0$
and $(g / \Psi')' \in L^1([x_2, \infty))$, without assuming $g \in L^1([x_2, \infty))$. -/
theorem exists_tendsto_intervalIntegral_cexp_mul_atTop {Ψ : ℝ → ℝ} {g : ℝ → ℂ} {x₂ c₀ lam : ℝ}
    (hc₀ : 0 < c₀) (hlam : 0 < lam)
    (hΨ : ∀ x ∈ Ici x₂, DifferentiableAt ℝ Ψ x)
    (hq : ∀ x ∈ Ici x₂, DifferentiableAt ℝ (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x)
    (hlb : ∀ x ∈ Ici x₂, c₀ ≤ |deriv Ψ x|)
    (hg_cont : ContinuousOn g (Ici x₂))
    (hg_lim : Tendsto g atTop (𝓝 0))
    (hdq_int : IntegrableOn (fun x ↦ deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x) (Ici x₂)) :
    ∃ L : ℂ,
      Tendsto
        (fun R : ℝ ↦ ∫ x in x₂..R, Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x)
        atTop (𝓝 L) ∧
      ‖L‖ ≤ lam⁻¹ * (‖g x₂‖ / c₀ +
        ∫ x in Ici x₂, ‖deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x‖) := by
  let q : ℝ → ℂ := fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)
  let E : ℝ → ℂ := fun y ↦ Complex.exp (Complex.I * ((lam * Ψ y : ℝ) : ℂ))
  have hdΨ_ne : ∀ x ∈ Ici x₂, deriv Ψ x ≠ 0 := fun x hx h0 ↦ by
    have := hlb x hx; rw [h0, abs_zero] at this; linarith
  have hE_cont : ContinuousOn E (Ici x₂) :=
    Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.mul fun x hx ↦ (hΨ x hx).continuousAt.continuousWithinAt)))
  have hEdq_int : IntegrableOn (fun x ↦ E x * deriv q x) (Ioi x₂) := by
    have hm : AEStronglyMeasurable (fun x ↦ E x * deriv q x) (volume.restrict (Ioi x₂)) :=
      ((hE_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi).mul
        (hdq_int.mono_set Ioi_subset_Ici_self).aestronglyMeasurable
    refine (hdq_int.mono_set Ioi_subset_Ici_self).norm.mono' hm
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only [E]; rw [norm_mul, norm_cexp_I_mul_real, one_mul]
  have hhint_lim : Tendsto (fun R : ℝ ↦ ∫ x in x₂..R, E x * deriv q x)
      atTop (𝓝 (∫ x in Ici x₂, E x * deriv q x)) := by
    rw [integral_Ici_eq_integral_Ioi]
    exact intervalIntegral_tendsto_integral_Ioi x₂ hEdq_int tendsto_id
  have hbnd_lim : Tendsto (fun R : ℝ ↦ E R * q R) atTop (𝓝 0) := by
    have hlim_norm : Tendsto (fun R : ℝ ↦ c₀⁻¹ * ‖g R‖) atTop (𝓝 0) := by
      simpa only [norm_zero, mul_zero] using (tendsto_const_nhds (x := c₀⁻¹)).mul hg_lim.norm
    refine squeeze_zero_norm' ?_ hlim_norm
    filter_upwards [eventually_ge_atTop x₂] with R hR
    dsimp only [E, q]
    rw [norm_mul, norm_cexp_I_mul_real, one_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hc₀ (hlb R hR)) (norm_nonneg _)
  let L : ℂ := -(Complex.I * (lam : ℂ))⁻¹ * (E x₂ * q x₂) -
    (Complex.I * (lam : ℂ))⁻¹ * ∫ x in Ici x₂, E x * deriv q x
  refine ⟨L, ?_, ?_⟩
  · have hRHS_lim : Tendsto
        (fun R : ℝ ↦ (Complex.I * (lam : ℂ))⁻¹ * (E R * q R - E x₂ * q x₂) -
          (Complex.I * (lam : ℂ))⁻¹ * ∫ x in x₂..R, E x * deriv q x)
        atTop (𝓝 L) := by
      have h1 := ((hbnd_lim.sub (tendsto_const_nhds (x := E x₂ * q x₂))).const_mul
        (Complex.I * (lam : ℂ))⁻¹).sub (hhint_lim.const_mul (Complex.I * (lam : ℂ))⁻¹)
      refine h1.trans (le_of_eq (congrArg 𝓝 ?_))
      dsimp only [L]; ring
    refine hRHS_lim.congr' ?_
    filter_upwards [eventually_ge_atTop x₂] with R hR
    have hg_ii : IntervalIntegrable g volume x₂ R :=
      (hg_cont.mono (by rw [uIcc_of_le hR]; exact Icc_subset_Ici_self)).intervalIntegrable
    have hdq_ii : IntervalIntegrable (fun x ↦ deriv q x) volume x₂ R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr
        (hdq_int.mono_set fun x hx ↦ le_of_lt hx.1)
    exact (intervalIntegral_cexp_mul_eq_ibp hR hlam.ne'
      (fun x hx ↦ hΨ x hx.1) (fun x hx ↦ hdΨ_ne x hx.1) (fun x hx ↦ hq x hx.1)
      hg_ii hdq_ii).symm
  · have hEx₂ : ‖E x₂ * q x₂‖ ≤ ‖g x₂‖ / c₀ := by
      dsimp only [E, q]
      rw [norm_mul, norm_cexp_I_mul_real, one_mul, norm_div, Complex.norm_real, Real.norm_eq_abs]
      gcongr
      exact hlb x₂ self_mem_Ici
    have hrem : ‖∫ x in Ici x₂, E x * deriv q x‖ ≤ ∫ x in Ici x₂, ‖deriv q x‖ := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine le_of_eq (setIntegral_congr_fun measurableSet_Ici fun x _ ↦ ?_)
      dsimp only [E]; rw [norm_mul, norm_cexp_I_mul_real, one_mul]
    dsimp only [L]
    calc
      ‖-(Complex.I * (lam : ℂ))⁻¹ * (E x₂ * q x₂) -
          (Complex.I * (lam : ℂ))⁻¹ * ∫ x in Ici x₂, E x * deriv q x‖
          ≤ ‖-(Complex.I * (lam : ℂ))⁻¹ * (E x₂ * q x₂)‖ +
            ‖(Complex.I * (lam : ℂ))⁻¹ * ∫ x in Ici x₂, E x * deriv q x‖ :=
        norm_sub_le _ _
      _ = lam⁻¹ * ‖E x₂ * q x₂‖ + lam⁻¹ * ‖∫ x in Ici x₂, E x * deriv q x‖ := by
        rw [neg_mul, norm_neg, norm_mul (Complex.I * (lam : ℂ))⁻¹,
          norm_mul (Complex.I * (lam : ℂ))⁻¹, norm_inv_I_mul_pos hlam]
      _ ≤ lam⁻¹ * (‖g x₂‖ / c₀) + lam⁻¹ * ∫ x in Ici x₂, ‖deriv q x‖ := by
        gcongr
      _ = lam⁻¹ * (‖g x₂‖ / c₀ + ∫ x in Ici x₂, ‖deriv q x‖) := by ring

/-- Improper oscillatory integration-by-parts convergence and $\lambda^{-1}$ bound on the left ray
$(-\infty, x_1]$ for conditionally convergent amplitudes satisfying $\lim_{x \to -\infty} g(x) = 0$
and $(g / \Psi')' \in L^1((-\infty, x_1])$, without assuming $g \in L^1((-\infty, x_1])$. -/
theorem exists_tendsto_intervalIntegral_cexp_mul_atBot {Ψ : ℝ → ℝ} {g : ℝ → ℂ} {x₁ c₀ lam : ℝ}
    (hc₀ : 0 < c₀) (hlam : 0 < lam)
    (hΨ : ∀ x ∈ Iic x₁, DifferentiableAt ℝ Ψ x)
    (hq : ∀ x ∈ Iic x₁, DifferentiableAt ℝ (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x)
    (hlb : ∀ x ∈ Iic x₁, c₀ ≤ |deriv Ψ x|)
    (hg_cont : ContinuousOn g (Iic x₁))
    (hg_lim : Tendsto g atBot (𝓝 0))
    (hdq_int : IntegrableOn (fun x ↦ deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x) (Iic x₁)) :
    ∃ L : ℂ,
      Tendsto
        (fun R : ℝ ↦ ∫ x in R..x₁, Complex.exp (Complex.I * ((lam * Ψ x : ℝ) : ℂ)) * g x)
        atBot (𝓝 L) ∧
      ‖L‖ ≤ lam⁻¹ * (‖g x₁‖ / c₀ +
        ∫ x in Iic x₁, ‖deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x‖) := by
  let q : ℝ → ℂ := fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)
  let E : ℝ → ℂ := fun y ↦ Complex.exp (Complex.I * ((lam * Ψ y : ℝ) : ℂ))
  have hdΨ_ne : ∀ x ∈ Iic x₁, deriv Ψ x ≠ 0 := fun x hx h0 ↦ by
    have := hlb x hx; rw [h0, abs_zero] at this; linarith
  have hE_cont : ContinuousOn E (Iic x₁) :=
    Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.mul fun x hx ↦ (hΨ x hx).continuousAt.continuousWithinAt)))
  have hEdq_int : IntegrableOn (fun x ↦ E x * deriv q x) (Iic x₁) := by
    have hm : AEStronglyMeasurable (fun x ↦ E x * deriv q x) (volume.restrict (Iic x₁)) :=
      (hE_cont.aestronglyMeasurable measurableSet_Iic).mul hdq_int.aestronglyMeasurable
    refine hdq_int.norm.mono' hm (Eventually.of_forall fun x ↦ ?_)
    dsimp only [E]; rw [norm_mul, norm_cexp_I_mul_real, one_mul]
  have hhint_lim : Tendsto (fun R : ℝ ↦ ∫ x in R..x₁, E x * deriv q x)
      atBot (𝓝 (∫ x in Iic x₁, E x * deriv q x)) :=
    intervalIntegral_tendsto_integral_Iic x₁ hEdq_int tendsto_id
  have hbnd_lim : Tendsto (fun R : ℝ ↦ E R * q R) atBot (𝓝 0) := by
    have hlim_norm : Tendsto (fun R : ℝ ↦ c₀⁻¹ * ‖g R‖) atBot (𝓝 0) := by
      simpa only [norm_zero, mul_zero] using (tendsto_const_nhds (x := c₀⁻¹)).mul hg_lim.norm
    refine squeeze_zero_norm' ?_ hlim_norm
    filter_upwards [eventually_le_atBot x₁] with R hR
    dsimp only [E, q]
    rw [norm_mul, norm_cexp_I_mul_real, one_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hc₀ (hlb R hR)) (norm_nonneg _)
  let L : ℂ := (Complex.I * (lam : ℂ))⁻¹ * (E x₁ * q x₁) -
    (Complex.I * (lam : ℂ))⁻¹ * ∫ x in Iic x₁, E x * deriv q x
  refine ⟨L, ?_, ?_⟩
  · have hRHS_lim : Tendsto
        (fun R : ℝ ↦ (Complex.I * (lam : ℂ))⁻¹ * (E x₁ * q x₁ - E R * q R) -
          (Complex.I * (lam : ℂ))⁻¹ * ∫ x in R..x₁, E x * deriv q x)
        atBot (𝓝 L) := by
      have h1 := (((tendsto_const_nhds (x := E x₁ * q x₁)).sub hbnd_lim).const_mul
        (Complex.I * (lam : ℂ))⁻¹).sub (hhint_lim.const_mul (Complex.I * (lam : ℂ))⁻¹)
      refine h1.trans (le_of_eq (congrArg 𝓝 ?_))
      dsimp only [L]; ring
    refine hRHS_lim.congr' ?_
    filter_upwards [eventually_le_atBot x₁] with R hR
    have hg_ii : IntervalIntegrable g volume R x₁ :=
      (hg_cont.mono (by rw [uIcc_of_le hR]; exact fun x hx ↦ hx.2)).intervalIntegrable
    have hdq_ii : IntervalIntegrable (fun x ↦ deriv q x) volume R x₁ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr
        (hdq_int.mono_set fun x hx ↦ hx.2)
    exact (intervalIntegral_cexp_mul_eq_ibp hR hlam.ne'
      (fun x hx ↦ hΨ x hx.2) (fun x hx ↦ hdΨ_ne x hx.2) (fun x hx ↦ hq x hx.2)
      hg_ii hdq_ii).symm
  · have hEx₁ : ‖E x₁ * q x₁‖ ≤ ‖g x₁‖ / c₀ := by
      dsimp only [E, q]
      rw [norm_mul, norm_cexp_I_mul_real, one_mul, norm_div, Complex.norm_real, Real.norm_eq_abs]
      gcongr
      exact hlb x₁ self_mem_Iic
    have hrem : ‖∫ x in Iic x₁, E x * deriv q x‖ ≤ ∫ x in Iic x₁, ‖deriv q x‖ := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine le_of_eq (setIntegral_congr_fun measurableSet_Iic fun x _ ↦ ?_)
      dsimp only [E]; rw [norm_mul, norm_cexp_I_mul_real, one_mul]
    dsimp only [L]
    calc
      ‖(Complex.I * (lam : ℂ))⁻¹ * (E x₁ * q x₁) -
          (Complex.I * (lam : ℂ))⁻¹ * ∫ x in Iic x₁, E x * deriv q x‖
          ≤ ‖(Complex.I * (lam : ℂ))⁻¹ * (E x₁ * q x₁)‖ +
            ‖(Complex.I * (lam : ℂ))⁻¹ * ∫ x in Iic x₁, E x * deriv q x‖ :=
        norm_sub_le _ _
      _ = lam⁻¹ * ‖E x₁ * q x₁‖ + lam⁻¹ * ‖∫ x in Iic x₁, E x * deriv q x‖ := by
        rw [norm_mul (Complex.I * (lam : ℂ))⁻¹,
          norm_mul (Complex.I * (lam : ℂ))⁻¹, norm_inv_I_mul_pos hlam]
      _ ≤ lam⁻¹ * (‖g x₁‖ / c₀) + lam⁻¹ * ∫ x in Iic x₁, ‖deriv q x‖ := by
        gcongr
      _ = lam⁻¹ * (‖g x₁‖ / c₀ + ∫ x in Iic x₁, ‖deriv q x‖) := by ring

/-! ### Sufficient Conditions for Quotient-Derivative Integrability -/

private lemma contDiff_one_deriv_of_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (deriv f) := by
  have h : ContDiff ℝ (1 + 1) f := hf
  exact h.deriv'

lemma deriv_div_deriv_eq {Ψ : ℝ → ℝ} {g : ℝ → ℂ} {x : ℝ}
    (hΨ : ContDiff ℝ 2 Ψ) (hg : ContDiff ℝ 1 g) (hdΨ_ne : deriv Ψ x ≠ 0) :
    deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x =
      deriv g x / ((deriv Ψ x : ℝ) : ℂ) -
        g x * (((deriv (deriv Ψ) x : ℝ) : ℂ) / ((deriv Ψ x : ℝ) : ℂ) ^ 2) := by
  have hgd : HasDerivAt g (deriv g x) x :=
    (hg.differentiable one_ne_zero x).hasDerivAt
  have hdΨ : Differentiable ℝ (deriv Ψ) := hΨ.differentiable_deriv_two
  have hdΨ_c : HasDerivAt (fun y : ℝ ↦ ((deriv Ψ y : ℝ) : ℂ))
      (((deriv (deriv Ψ) x : ℝ) : ℂ)) x :=
    (hdΨ x).hasDerivAt.ofReal_comp
  have hne_c : ((deriv Ψ x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdΨ_ne
  refine (hgd.div hdΨ_c hne_c).deriv.trans ?_
  field_simp [hne_c]

/-- Pointwise quotient-derivative integrability criterion on a measurable set
$s \subseteq \mathbb{R}$ when $|\Psi'| \ge c_0 > 0$, $|\Psi''| / (\Psi')^2 \le B$, and
$g, g' \in L^1(s)$. -/
theorem integrableOn_deriv_div_deriv_of_bdd {Ψ : ℝ → ℝ} {g : ℝ → ℂ} {s : Set ℝ} {c₀ B : ℝ}
    (hs : MeasurableSet s) (hc₀ : 0 < c₀)
    (hΨ : ContDiff ℝ 2 Ψ) (hg : ContDiff ℝ 1 g)
    (hlb : ∀ x ∈ s, c₀ ≤ |deriv Ψ x|)
    (hratio : ∀ x ∈ s, |deriv (deriv Ψ) x| / (deriv Ψ x) ^ 2 ≤ B)
    (hg_int : IntegrableOn g s) (hdg_int : IntegrableOn (deriv g) s) :
    IntegrableOn (fun x ↦ deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x) s := by
  have hdΨ_cont : Continuous (deriv Ψ) := hΨ.continuous_deriv (by norm_num)
  have hddΨ_cont : Continuous (deriv (deriv Ψ)) :=
    (contDiff_one_deriv_of_two hΨ).continuous_deriv_one
  have hdg_cont : Continuous (deriv g) := hg.continuous_deriv_one
  have hdΨ_ne : ∀ x ∈ s, deriv Ψ x ≠ 0 := fun x hx h0 ↦ by
    have := hlb x hx; rw [h0, abs_zero] at this; linarith
  have hcont_rhs : ContinuousOn
      (fun x ↦ deriv g x / ((deriv Ψ x : ℝ) : ℂ) -
        g x * (((deriv (deriv Ψ) x : ℝ) : ℂ) / ((deriv Ψ x : ℝ) : ℂ) ^ 2)) s := by
    refine ContinuousOn.sub ?_ (hg.continuous.continuousOn.mul ?_)
    · exact hdg_cont.continuousOn.div (Complex.continuous_ofReal.comp hdΨ_cont).continuousOn
        fun x hx ↦ Complex.ofReal_ne_zero.mpr (hdΨ_ne x hx)
    · exact (Complex.continuous_ofReal.comp hddΨ_cont).continuousOn.div
        (((Complex.continuous_ofReal.comp hdΨ_cont).pow 2).continuousOn)
        fun x hx ↦ pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hdΨ_ne x hx))
  have hcont : ContinuousOn (fun x ↦ deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x) s :=
    hcont_rhs.congr fun x hx ↦ deriv_div_deriv_eq hΨ hg (hdΨ_ne x hx)
  refine ((hdg_int.norm.const_mul c₀⁻¹).add (hg_int.norm.const_mul B)).mono'
    (hcont.aestronglyMeasurable hs) ?_
  filter_upwards [ae_restrict_mem hs] with x hx
  rw [deriv_div_deriv_eq hΨ hg (hdΨ_ne x hx)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_div, Complex.norm_real,
    Real.norm_eq_abs, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h1 : ‖deriv g x‖ / |deriv Ψ x| ≤ c₀⁻¹ * ‖deriv g x‖ := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hc₀ (hlb x hx)) (norm_nonneg _)
  have h2 : ‖g x‖ * (|deriv (deriv Ψ) x| / (deriv Ψ x) ^ 2) ≤ B * ‖g x‖ := by
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left (hratio x hx) (norm_nonneg _)
  exact add_le_add h1 h2

/-- Algebraic quadratic decay $\|f(x)\| \le C / (1 + x^2)$ for a continuous function $f$ implies
$f \in L^1(\mathbb{R})$. -/
theorem integrable_of_norm_le_div_one_add_sq {f : ℝ → ℂ} {C : ℝ}
    (hf : Continuous f) (hC : ∀ x : ℝ, ‖f x‖ ≤ C / (1 + x ^ 2)) :
    Integrable f := by
  refine (integrable_inv_one_add_sq.const_mul C).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  simpa [div_eq_mul_inv] using hC x

private lemma norm_le_of_contDiff_integrable_deriv {g : ℝ → ℂ}
    (hg : ContDiff ℝ 1 g) (hdg : Integrable (deriv g)) (x : ℝ) :
    ‖g x‖ ≤ ‖g 0‖ + ∫ t : ℝ, ‖deriv g t‖ := by
  have hftc : g x - g 0 = ∫ t in (0 : ℝ)..x, deriv g t :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (hg.differentiable one_ne_zero t).hasDerivAt)
      (hg.continuous_deriv_one.intervalIntegrable 0 x)).symm
  have hgx : g x = g 0 + ∫ t in (0 : ℝ)..x, deriv g t := by linear_combination hftc
  rw [hgx]
  refine (norm_add_le _ _).trans ?_
  gcongr
  refine (intervalIntegral.norm_integral_le_integral_norm_uIoc (f := deriv g)
    (a := 0) (b := x)).trans ?_
  exact setIntegral_le_integral hdg.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)

/-- Automatic right-ray integrability of $(g / \Psi')'$ on $[x_0 + 1, \infty)$ for any strictly
convex $C^2$ phase ($\Psi'(x_0) = 0$, $\Psi'' > 0$ on `ℝ`) and any
$g \in C^1(\mathbb{R}; \mathbb{C})$ with $g' \in L^1(\mathbb{R})$. -/
theorem integrableOn_Ici_deriv_div_deriv_of_secondDeriv_pos {Ψ : ℝ → ℝ} {g : ℝ → ℂ} {x₀ : ℝ}
    (hΨ : ContDiff ℝ 2 Ψ) (hcrit : deriv Ψ x₀ = 0) (hconv : ∀ x : ℝ, 0 < deriv (deriv Ψ) x)
    (hg : ContDiff ℝ 1 g) (hdg_int : Integrable (deriv g)) :
    IntegrableOn (fun x ↦ deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x) (Ici (x₀ + 1)) := by
  have hdΨ_diff : Differentiable ℝ (deriv Ψ) := hΨ.differentiable_deriv_two
  have hmono : StrictMono (deriv Ψ) := strictMono_of_deriv_pos hconv
  set c₁ : ℝ := deriv Ψ (x₀ + 1)
  have hc₁ : 0 < c₁ := by
    have : deriv Ψ x₀ < deriv Ψ (x₀ + 1) := hmono (by linarith)
    linarith
  have hlb : ∀ x ∈ Ici (x₀ + 1), c₁ ≤ deriv Ψ x := fun x hx ↦ hmono.monotone hx
  have hdΨ_ne : ∀ x ∈ Ici (x₀ + 1), deriv Ψ x ≠ 0 := fun x hx ↦ (lt_of_lt_of_le hc₁ (hlb x hx)).ne'
  let u_ext : ℝ → ℝ := fun x ↦ -(deriv Ψ (max x (x₀ + 1)))⁻¹
  have hu_mono : Monotone u_ext := by
    intro x y hxy
    dsimp only [u_ext]
    rw [neg_le_neg_iff]
    exact inv_anti₀ (lt_of_lt_of_le hc₁ (hlb _ (le_max_right _ _)))
      (hmono.monotone (max_le_max_right _ hxy))
  have hu_bdd : BddAbove (range u_ext) := ⟨0, by
    rintro _ ⟨x, rfl⟩
    dsimp only [u_ext]
    exact neg_nonpos.mpr (inv_nonneg.mpr (lt_of_lt_of_le hc₁ (hlb _ (le_max_right _ _))).le)⟩
  have hu_lim : Tendsto (fun x ↦ -(deriv Ψ x)⁻¹) atTop (𝓝 (⨆ x, u_ext x)) := by
    refine (tendsto_atTop_ciSup hu_mono hu_bdd).congr' ?_
    filter_upwards [eventually_ge_atTop (x₀ + 1)] with x hx
    dsimp only [u_ext]
    rw [max_eq_left hx]
  have hratio_int : IntegrableOn (fun x ↦ deriv (deriv Ψ) x / (deriv Ψ x) ^ 2) (Ici (x₀ + 1)) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine integrableOn_Ioi_deriv_of_nonneg' (g := fun x ↦ -(deriv Ψ x)⁻¹)
      (fun x hx ↦ ?_) (fun x hx ↦ div_nonneg (hconv x).le (sq_nonneg _)) hu_lim
    refine (((hdΨ_diff x).hasDerivAt.inv (hdΨ_ne x hx)).neg).congr_deriv ?_
    ring
  have hdΨ_cont : Continuous (deriv Ψ) := hdΨ_diff.continuous
  have hddΨ_cont : Continuous (deriv (deriv Ψ)) :=
    (contDiff_one_deriv_of_two hΨ).continuous_deriv_one
  have hdg_cont : Continuous (deriv g) := hg.continuous_deriv_one
  have hcont_rhs : ContinuousOn
      (fun x ↦ deriv g x / ((deriv Ψ x : ℝ) : ℂ) -
        g x * (((deriv (deriv Ψ) x : ℝ) : ℂ) / ((deriv Ψ x : ℝ) : ℂ) ^ 2)) (Ici (x₀ + 1)) := by
    refine ContinuousOn.sub ?_ (hg.continuous.continuousOn.mul ?_)
    · exact hdg_cont.continuousOn.div (Complex.continuous_ofReal.comp hdΨ_cont).continuousOn
        fun x hx ↦ Complex.ofReal_ne_zero.mpr (hdΨ_ne x hx)
    · exact (Complex.continuous_ofReal.comp hddΨ_cont).continuousOn.div
        (((Complex.continuous_ofReal.comp hdΨ_cont).pow 2).continuousOn)
        fun x hx ↦ pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hdΨ_ne x hx))
  have hcont : ContinuousOn (fun x ↦ deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x)
      (Ici (x₀ + 1)) :=
    hcont_rhs.congr fun x hx ↦ deriv_div_deriv_eq hΨ hg (hdΨ_ne x hx)
  let G₀ : ℝ := ‖g 0‖ + ∫ t : ℝ, ‖deriv g t‖
  refine ((hdg_int.integrableOn.norm.const_mul c₁⁻¹).add (hratio_int.const_mul G₀)).mono'
    (hcont.aestronglyMeasurable measurableSet_Ici) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
  rw [deriv_div_deriv_eq hΨ hg (hdΨ_ne x hx)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_div, Complex.norm_real,
    Real.norm_eq_abs, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hdΨ_pos : 0 < deriv Ψ x := lt_of_lt_of_le hc₁ (hlb x hx)
  rw [abs_of_pos hdΨ_pos, abs_of_pos (hconv x)]
  have h1 : ‖deriv g x‖ / deriv Ψ x ≤ c₁⁻¹ * ‖deriv g x‖ := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hc₁ (hlb x hx)) (norm_nonneg _)
  have h2 : ‖g x‖ * (deriv (deriv Ψ) x / (deriv Ψ x) ^ 2) ≤
      G₀ * (deriv (deriv Ψ) x / (deriv Ψ x) ^ 2) := by
    refine mul_le_mul_of_nonneg_right (norm_le_of_contDiff_integrable_deriv hg hdg_int x) ?_
    exact div_nonneg (hconv x).le (sq_nonneg _)
  exact add_le_add h1 h2

/-- Automatic left-ray integrability of $(g / \Psi')'$ on $(-\infty, x_0 - 1]$ for any strictly
convex $C^2$ phase ($\Psi'(x_0) = 0$, $\Psi'' > 0$ on `ℝ`) and any
$g \in C^1(\mathbb{R}; \mathbb{C})$ with $g' \in L^1(\mathbb{R})$. -/
theorem integrableOn_Iic_deriv_div_deriv_of_secondDeriv_pos {Ψ : ℝ → ℝ} {g : ℝ → ℂ} {x₀ : ℝ}
    (hΨ : ContDiff ℝ 2 Ψ) (hcrit : deriv Ψ x₀ = 0) (hconv : ∀ x : ℝ, 0 < deriv (deriv Ψ) x)
    (hg : ContDiff ℝ 1 g) (hdg_int : Integrable (deriv g)) :
    IntegrableOn (fun x ↦ deriv (fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)) x) (Iic (x₀ - 1)) := by
  let Ψr : ℝ → ℝ := fun x ↦ Ψ (-x)
  let gr : ℝ → ℂ := fun x ↦ g (-x)
  have hΨr : ContDiff ℝ 2 Ψr := hΨ.comp contDiff_neg
  have hgr : ContDiff ℝ 1 gr := hg.comp contDiff_neg
  have hdΨr : ∀ x : ℝ, deriv Ψr x = -deriv Ψ (-x) := fun x ↦ by
    have hd := (HasDerivAt.comp x
      ((hΨ.differentiable (by norm_num) (-x)).hasDerivAt) (hasDerivAt_neg' x)).deriv
    simpa [Ψr, Function.comp_def] using hd
  have hddΨr : ∀ x : ℝ, deriv (deriv Ψr) x = deriv (deriv Ψ) (-x) := fun x ↦ by
    rw [funext hdΨr]
    have hdΨ : Differentiable ℝ (deriv Ψ) := hΨ.differentiable_deriv_two
    have hd := ((HasDerivAt.comp x (hdΨ (-x)).hasDerivAt (hasDerivAt_neg' x)).neg).deriv
    simpa [Function.comp_def] using hd
  have hcrit_r : deriv Ψr (-x₀) = 0 := by rw [hdΨr, neg_neg, hcrit, neg_zero]
  have hconv_r : ∀ x : ℝ, 0 < deriv (deriv Ψr) x := fun x ↦ by rw [hddΨr]; exact hconv (-x)
  have hdgr_eq : deriv gr = fun x ↦ -deriv g (-x) := funext fun x ↦ by
    have hd := (HasDerivAt.scomp x
      ((hg.differentiable one_ne_zero (-x)).hasDerivAt) (hasDerivAt_neg' x)).deriv
    simpa [gr, Function.comp_def] using hd
  have hdgr_int : Integrable (deriv gr) := by
    rw [hdgr_eq]; exact hdg_int.comp_neg.neg
  have hIci := integrableOn_Ici_deriv_div_deriv_of_secondDeriv_pos hΨr hcrit_r hconv_r
    hgr hdgr_int
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Ici (-x₀ + 1) = Iic (x₀ - 1) := by
    ext x; simp only [mem_preimage, mem_Ici, mem_Iic]; constructor <;> intro h <;> linarith
  have hcomp : IntegrableOn
      (fun x ↦ deriv (fun y ↦ gr y / ((deriv Ψr y : ℝ) : ℂ)) (-x)) (Iic (x₀ - 1)) := by
    rw [← hpre]
    exact (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding |>.mpr hIci
  refine hcomp.congr_fun (fun x _ ↦ ?_) measurableSet_Iic
  have hqr : (fun y ↦ gr y / ((deriv Ψr y : ℝ) : ℂ)) =
      fun y ↦ -(g (-y) / ((deriv Ψ (-y) : ℝ) : ℂ)) := by
    ext y
    dsimp only [gr]
    rw [hdΨr y, Complex.ofReal_neg, div_neg]
  rw [hqr]
  let q : ℝ → ℂ := fun y ↦ g y / ((deriv Ψ y : ℝ) : ℂ)
  change deriv (fun y ↦ -q (-y)) (-x) = deriv q x
  by_cases hdiff : DifferentiableAt ℝ q x
  · have hd := ((HasDerivAt.scomp_of_eq (-x) hdiff.hasDerivAt (hasDerivAt_neg' (-x))
      (neg_neg x).symm).neg).deriv
    simpa [Function.comp_def] using hd
  · have hnd : ¬ DifferentiableAt ℝ (fun y ↦ -q (-y)) (-x) := fun h ↦ by
      have h2 : DifferentiableAt ℝ (fun z ↦ -(fun y ↦ -q (-y)) (-z)) x :=
        (h.comp x (hasDerivAt_neg' x).differentiableAt).neg
      exact hdiff (by simpa [Function.comp_def] using h2)
    rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hdiff]

end Asymptotics
