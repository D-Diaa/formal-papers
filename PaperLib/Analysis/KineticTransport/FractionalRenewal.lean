/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.Nonlocal
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Fractional Renewal Laplace Transforms and Meerschaert Gradient Symbols

Analytical primitives for heavy-tailed Pareto renewal kinetic transport and isotropic fractional
diffusion limits with index $\alpha \in (1, 2)$: Euler Gamma reflection and $\alpha \to 2^-$
residue, Pareto survival and density Laplace transforms with small-$\lambda$ asymptotic expansions
of the renewal collision-rate symbol, directional fractional Fourier symbols and the isotropic
Meerschaert fractional gradient divergence identity reducing to
`TauCeti.PDE.fractionalLaplacianSymbol`, plus concrete witnesses at $\alpha = 3 / 2$, $\tau_0 = 1$,
and $n = 2$.

## Main declarations

- Gamma reflection & residue: `sin_pi_mul_neg_of_Ioo_one_two`, `gamma_one_sub_eq_pi_div`,
  `gamma_one_sub_neg`, `gamma_three_sub_eq`, `tendsto_two_sub_mul_gamma_one_sub`,
  `tendsto_neg_two_sub_mul_pi_div_sin_gamma`.
- Pareto renewal Laplace & asymptotics: `paretoSurvival`, `paretoDensity`, `paretoSurvivalLaplace`,
  `paretoDensityLaplace`, `renewalRateSymbol`, `paretoDensityLaplace_eq_one_sub_mul`,
  `renewalRateSymbol_eq_inv_sub`, `tendsto_paretoSurvivalLaplace_expansion`,
  `tendsto_renewalRateSymbol_leading`, `tendsto_renewalRateSymbol_expansion`,
  `tendsto_renewalRateSymbol_three_halves_remainder`,
  `not_tendsto_renewalRateSymbol_expansion_three_halves`.
- Meerschaert fractional gradient symbol: `directionalFracSymbol`, `meerschaertGradSymbol`,
  `sphereAbsCoordIntegral`, `meerschaertDivergenceConst`, `meerschaertDivergenceConst_neg`,
  `sum_meerschaertGradSymbol_eq_fractionalLaplacianSymbol`.
-/

@[expose] public section

noncomputable section

namespace KineticTransport

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

/-! ### Euler Gamma reflection, sign, and $\alpha \to 2^-$ residue on $(1, 2)$ -/

section GammaReflection

/-- On the open interval $(1, 2)$, $\sin(\pi \alpha) < 0$. -/
theorem sin_pi_mul_neg_of_Ioo_one_two {α : ℝ} (h1 : 1 < α) (h2 : α < 2) :
    Real.sin (Real.pi * α) < 0 := by
  have hpi := Real.pi_pos
  have hpos := Real.sin_pos_of_pos_of_lt_pi (by nlinarith : 0 < Real.pi * α - Real.pi)
    (by nlinarith)
  rw [Real.sin_sub_pi] at hpos; linarith

/-- Euler's reflection formula solved for $\Gamma(1 - \alpha)$ on $(1, 2)$. -/
theorem gamma_one_sub_eq_pi_div {α : ℝ} (h1 : 1 < α) (h2 : α < 2) :
    Real.Gamma (1 - α) = Real.pi / (Real.sin (Real.pi * α) * Real.Gamma α) := by
  have hΓ : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hsin : Real.sin (Real.pi * α) ≠ 0 := (sin_pi_mul_neg_of_Ioo_one_two h1 h2).ne
  rw [eq_div_iff (mul_ne_zero hsin hΓ), mul_comm (Real.sin _), ← mul_assoc,
    mul_comm (Real.Gamma (1 - α)), Real.Gamma_mul_Gamma_one_sub, div_mul_cancel₀ _ hsin]

/-- For $\alpha \in (1, 2)$, the Gamma value $\Gamma(1 - \alpha)$ is strictly negative. -/
theorem gamma_one_sub_neg {α : ℝ} (h1 : 1 < α) (h2 : α < 2) : Real.Gamma (1 - α) < 0 := by
  rw [gamma_one_sub_eq_pi_div h1 h2]
  exact div_neg_of_pos_of_neg Real.pi_pos (mul_neg_of_neg_of_pos
    (sin_pi_mul_neg_of_Ioo_one_two h1 h2) (Real.Gamma_pos_of_pos (by linarith)))

/-- Double recurrence $\Gamma(3 - \alpha) = (2 - \alpha)(1 - \alpha)\Gamma(1 - \alpha)$
on $(1, 2)$. -/
theorem gamma_three_sub_eq {α : ℝ} (h1 : 1 < α) (h2 : α < 2) :
    Real.Gamma (3 - α) = (2 - α) * (1 - α) * Real.Gamma (1 - α) := by
  rw [show (3 : ℝ) - α = (2 - α) + 1 by ring, Real.Gamma_add_one (by linarith),
    show (2 : ℝ) - α = (1 - α) + 1 by ring, Real.Gamma_add_one (by linarith), ← mul_assoc]

private theorem mem_Ioo_one_two_nhdsWithin : Set.Ioo (1 : ℝ) 2 ∈ 𝓝[<] (2 : ℝ) :=
  inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2))) self_mem_nhdsWithin

private theorem tendsto_const_sub_nhdsWithin_two (c : ℝ) :
    Tendsto (fun α : ℝ ↦ c - α) (𝓝[<] (2 : ℝ)) (𝓝 (c - 2)) :=
  (tendsto_const_nhds (x := c)).sub (tendsto_id.mono_left nhdsWithin_le_nhds)

/-- Residue of $\Gamma(1 - \alpha)$ at $\alpha = 2^-$: $(2 - \alpha)\Gamma(1 - \alpha) \to -1$. -/
theorem tendsto_two_sub_mul_gamma_one_sub :
    Tendsto (fun α : ℝ ↦ (2 - α) * Real.Gamma (1 - α)) (𝓝[<] (2 : ℝ)) (𝓝 (-1 : ℝ)) := by
  have hΓ1 : ContinuousAt Real.Gamma 1 :=
    (Real.differentiableAt_Gamma fun m _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
  have hnum : Tendsto (fun α : ℝ ↦ Real.Gamma (3 - α)) (𝓝[<] (2 : ℝ)) (𝓝 (1 : ℝ)) := by
    have h := hΓ1.tendsto.comp (by
      have h := tendsto_const_sub_nhdsWithin_two 3; rwa [show (3 : ℝ) - 2 = 1 by norm_num] at h)
    rwa [Real.Gamma_one] at h
  have hdiv : Tendsto (fun α : ℝ ↦ Real.Gamma (3 - α) / (1 - α)) (𝓝[<] (2 : ℝ)) (𝓝 (-1 : ℝ)) := by
    have h := hnum.div (by
      have h := tendsto_const_sub_nhdsWithin_two 1; rwa [show (1 : ℝ) - 2 = -1 by norm_num] at h)
      (by norm_num)
    rwa [show (1 : ℝ) / (-1) = -1 by norm_num] at h
  refine hdiv.congr' ?_; filter_upwards [mem_Ioo_one_two_nhdsWithin] with α hα
  rw [gamma_three_sub_eq hα.1 hα.2]; field_simp [show 1 - α ≠ 0 by linarith [hα.1]]

/-- Renormalized $\alpha \to 2^-$ limit of the fractional diffusion prefactor:
$-(2 - \alpha) \cdot \pi (\alpha - 1) / (\sin(\pi \alpha)\Gamma(\alpha)) \to 1$. -/
theorem tendsto_neg_two_sub_mul_pi_div_sin_gamma :
    Tendsto (fun α : ℝ ↦
        -(2 - α) * (Real.pi * (α - 1) / (Real.sin (Real.pi * α) * Real.Gamma α)))
      (𝓝[<] (2 : ℝ)) (𝓝 (1 : ℝ)) := by
  have hlim : Tendsto (fun α : ℝ ↦ -((2 - α) * Real.Gamma (1 - α)) * (α - 1))
      (𝓝[<] (2 : ℝ)) (𝓝 (1 : ℝ)) := by
    have h := tendsto_two_sub_mul_gamma_one_sub.neg.mul (by
      have h := (tendsto_const_sub_nhdsWithin_two 1).neg
      simpa [neg_sub, show (2 : ℝ) - 1 = 1 by norm_num] using h)
    rwa [neg_neg, one_mul] at h
  refine hlim.congr' ?_; filter_upwards [mem_Ioo_one_two_nhdsWithin] with α hα
  rw [gamma_one_sub_eq_pi_div hα.1 hα.2]; ring

end GammaReflection

/-! ### Pareto run-time survival renewal functions and Laplace transforms -/

section ParetoRenewal

/-- Pareto run-time survival function $(\tau_0 / (\tau_0 + \tau))^\alpha$. -/
def paretoSurvival (τ₀ α τ : ℝ) : ℝ := (τ₀ / (τ₀ + τ)) ^ α

/-- Pareto run-time density $\alpha \tau_0^\alpha / (\tau_0 + \tau)^{\alpha + 1}$. -/
def paretoDensity (τ₀ α τ : ℝ) : ℝ := α * τ₀ ^ α / (τ₀ + τ) ^ (α + 1)

/-- Laplace transform of the Pareto survival function on $(0, \infty)$. -/
def paretoSurvivalLaplace (τ₀ α lam : ℝ) : ℝ :=
  ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-lam * τ) * paretoSurvival τ₀ α τ

/-- Laplace transform of the Pareto run-time density on $(0, \infty)$. -/
def paretoDensityLaplace (τ₀ α lam : ℝ) : ℝ :=
  ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-lam * τ) * paretoDensity τ₀ α τ

/-- Renewal collision-rate Laplace symbol $\widehat{\beta} = \widehat{\psi} / \widehat{\Psi}$. -/
def renewalRateSymbol (τ₀ α lam : ℝ) : ℝ :=
  paretoDensityLaplace τ₀ α lam / paretoSurvivalLaplace τ₀ α lam

theorem paretoSurvival_def (τ₀ α τ : ℝ) : paretoSurvival τ₀ α τ = (τ₀ / (τ₀ + τ)) ^ α := rfl

theorem paretoDensity_def (τ₀ α τ : ℝ) :
    paretoDensity τ₀ α τ = α * τ₀ ^ α / (τ₀ + τ) ^ (α + 1) := rfl

theorem paretoSurvivalLaplace_def (τ₀ α lam : ℝ) :
    paretoSurvivalLaplace τ₀ α lam =
      ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-lam * τ) * paretoSurvival τ₀ α τ := rfl

theorem paretoDensityLaplace_def (τ₀ α lam : ℝ) :
    paretoDensityLaplace τ₀ α lam =
      ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-lam * τ) * paretoDensity τ₀ α τ := rfl

theorem renewalRateSymbol_def (τ₀ α lam : ℝ) :
    renewalRateSymbol τ₀ α lam =
      paretoDensityLaplace τ₀ α lam / paretoSurvivalLaplace τ₀ α lam := rfl

@[simp, grind =]
theorem paretoSurvival_zero {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (α : ℝ) : paretoSurvival τ₀ α 0 = 1 := by
  simp [paretoSurvival_def, hτ₀.ne']

/-- Positivity of the Pareto survival function for $\tau_0 > 0$ and $\tau \ge 0$. -/
theorem paretoSurvival_pos {τ₀ α τ : ℝ} (hτ₀ : 0 < τ₀) (hτ : 0 ≤ τ) :
    0 < paretoSurvival τ₀ α τ := Real.rpow_pos_of_pos (div_pos hτ₀ (by linarith)) α

/-- Upper bound $\Psi_{\tau_0, \alpha}(\tau) \le 1$ for $\tau_0 > 0, \alpha \ge 0, \tau \ge 0$. -/
theorem paretoSurvival_le_one {τ₀ α τ : ℝ} (hτ₀ : 0 < τ₀) (hα : 0 ≤ α) (hτ : 0 ≤ τ) :
    paretoSurvival τ₀ α τ ≤ 1 :=
  Real.rpow_le_one (div_nonneg hτ₀.le (by linarith)) ((div_le_one (by linarith)).mpr (by linarith))
    hα

/-- Positivity of the Pareto density for $\tau_0 > 0$, $\alpha > 0$, and $\tau \ge 0$. -/
theorem paretoDensity_pos {τ₀ α τ : ℝ} (hτ₀ : 0 < τ₀) (hα : 0 < α) (hτ : 0 ≤ τ) :
    0 < paretoDensity τ₀ α τ :=
  div_pos (mul_pos hα (Real.rpow_pos_of_pos hτ₀ α)) (Real.rpow_pos_of_pos (by linarith) (α + 1))

private theorem paretoSurvival_eq_mul_rpow_neg {τ₀ α τ : ℝ} (hτ₀ : 0 < τ₀) (hτ : 0 ≤ τ) :
    paretoSurvival τ₀ α τ = τ₀ ^ α * (τ₀ + τ) ^ (-α) := by
  rw [paretoSurvival_def, Real.div_rpow hτ₀.le (by linarith), div_eq_mul_inv,
    Real.rpow_neg (by linarith)]

private theorem hasDerivAt_add_rpow_div (c p : ℝ) (hp : p ≠ 0) {x : ℝ} (hx : c + x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (c + t) ^ p / p) ((c + x) ^ (p - 1)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ c + t) 1 x := by simpa using (hasDerivAt_id' x).const_add c
  exact ((h1.rpow_const (p := p) (Or.inl hx)).div_const p).congr_deriv (by field_simp [hp])

/-- Derivative of the Pareto survival function: $\Psi' = -\psi$ for $\tau_0 > 0$, $\tau \ge 0$. -/
theorem hasDerivAt_paretoSurvival {τ₀ α τ : ℝ} (hτ₀ : 0 < τ₀) (hτ : 0 ≤ τ) :
    HasDerivAt (paretoSurvival τ₀ α) (-paretoDensity τ₀ α τ) τ := by
  have hsum : 0 < τ₀ + τ := by linarith
  have h1 : HasDerivAt (fun t : ℝ ↦ τ₀ + t) 1 τ := by simpa using (hasDerivAt_id' τ).const_add τ₀
  have heq : (fun t : ℝ ↦ τ₀ ^ α * (τ₀ + t) ^ (-α)) =ᶠ[𝓝 τ] paretoSurvival τ₀ α := by
    filter_upwards [(isOpen_lt continuous_const (continuous_const.add continuous_id)).mem_nhds
      (show (0 : ℝ) < τ₀ + τ from hsum)] with t (ht : 0 < τ₀ + t)
    rw [paretoSurvival_def, Real.div_rpow hτ₀.le ht.le, div_eq_mul_inv, Real.rpow_neg ht.le]
  refine (((h1.rpow_const (p := -α) (Or.inl hsum.ne')).const_mul (τ₀ ^ α)).congr_of_eventuallyEq
    heq.symm).congr_deriv ?_
  rw [paretoDensity_def, show -α - 1 = -(α + 1) by ring, Real.rpow_neg hsum.le]; ring

private theorem tendsto_add_rpow_sub_atTop (c : ℝ) {α : ℝ} (hα : 1 < α) :
    Tendsto (fun t : ℝ ↦ (c + t) ^ (1 - α)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by linarith : 0 < α - 1)).comp
    (tendsto_atTop_add_const_left atTop c tendsto_id)
  rwa [show -(α - 1) = 1 - α by ring] at h

private theorem tendsto_paretoSurvival_atTop {τ₀ α : ℝ} (hτ₀ : 0 < τ₀) (hα : 0 < α) :
    Tendsto (paretoSurvival τ₀ α) atTop (𝓝 0) := by
  have h := (tendsto_add_rpow_sub_atTop τ₀ (by linarith : 1 < α + 1)).const_mul (τ₀ ^ α)
  rw [show 1 - (α + 1) = -α by ring, mul_zero] at h
  refine h.congr' ?_; filter_upwards [eventually_ge_atTop (0 : ℝ)] with _ hτ
  exact (paretoSurvival_eq_mul_rpow_neg hτ₀ hτ).symm

/-- Integrability of the Pareto run-time density on $(0, \infty)$ for $\tau_0 > 0$, $\alpha > 0$. -/
theorem integrableOn_paretoDensity {τ₀ α : ℝ} (hτ₀ : 0 < τ₀) (hα : 0 < α) :
    IntegrableOn (paretoDensity τ₀ α) (Set.Ioi (0 : ℝ)) := by
  simpa using (integrableOn_Ioi_deriv_of_nonpos' (fun _ hτ ↦ hasDerivAt_paretoSurvival hτ₀ hτ)
    (fun _ hτ ↦ neg_nonpos.mpr (paretoDensity_pos hτ₀ hα (le_of_lt hτ)).le)
    (tendsto_paretoSurvival_atTop hτ₀ hα)).neg

/-- Normalization $\int_0^\infty \psi_{\tau_0, \alpha}(\tau) \, d\tau = 1$ for
$\tau_0, \alpha > 0$. -/
theorem integral_Ioi_paretoDensity {τ₀ α : ℝ} (hτ₀ : 0 < τ₀) (hα : 0 < α) :
    ∫ τ in Set.Ioi (0 : ℝ), paretoDensity τ₀ α τ = 1 := by
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun _ hτ ↦ hasDerivAt_paretoSurvival hτ₀ hτ)
    (integrableOn_paretoDensity hτ₀ hα).neg (tendsto_paretoSurvival_atTop hτ₀ hα)
  rw [integral_neg, paretoSurvival_zero hτ₀] at hftc; linarith

private theorem hasDerivAt_paretoSurvival_antideriv {τ₀ α τ : ℝ}
    (hτ₀ : 0 < τ₀) (hα : 1 < α) (hτ : 0 ≤ τ) :
    HasDerivAt (fun t : ℝ ↦ τ₀ ^ α * ((τ₀ + t) ^ (1 - α) / (1 - α)))
      (paretoSurvival τ₀ α τ) τ := by
  refine ((hasDerivAt_add_rpow_div τ₀ (1 - α) (by linarith) (by linarith)).const_mul
    (τ₀ ^ α)).congr_deriv ?_
  rw [paretoSurvival_eq_mul_rpow_neg hτ₀ hτ, show (1 : ℝ) - α - 1 = -α by ring]

private theorem tendsto_paretoSurvival_antideriv_atTop {τ₀ α : ℝ} (hα : 1 < α) :
    Tendsto (fun t : ℝ ↦ τ₀ ^ α * ((τ₀ + t) ^ (1 - α) / (1 - α))) atTop (𝓝 0) := by
  have h := ((tendsto_add_rpow_sub_atTop τ₀ hα).div_const (1 - α)).const_mul (τ₀ ^ α)
  rwa [zero_div, mul_zero] at h

/-- Integrability of the Pareto survival function on $(0, \infty)$ for $\tau_0 > 0, \alpha > 1$. -/
theorem integrableOn_paretoSurvival {τ₀ α : ℝ} (hτ₀ : 0 < τ₀) (hα : 1 < α) :
    IntegrableOn (paretoSurvival τ₀ α) (Set.Ioi (0 : ℝ)) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun _ hτ ↦ hasDerivAt_paretoSurvival_antideriv hτ₀ hα hτ)
    (fun _ hτ ↦ (paretoSurvival_pos hτ₀ (le_of_lt hτ)).le)
    (tendsto_paretoSurvival_antideriv_atTop hα)

/-- Mean run time $\int_0^\infty \Psi_{\tau_0, \alpha}(\tau) \, d\tau = \tau_0 / (\alpha - 1)$. -/
theorem integral_Ioi_paretoSurvival {τ₀ α : ℝ} (hτ₀ : 0 < τ₀) (hα : 1 < α) :
    ∫ τ in Set.Ioi (0 : ℝ), paretoSurvival τ₀ α τ = τ₀ / (α - 1) := by
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun _ hτ ↦ hasDerivAt_paretoSurvival_antideriv hτ₀ hα hτ)
    (integrableOn_paretoSurvival hτ₀ hα) (tendsto_paretoSurvival_antideriv_atTop hα)
  rw [hftc, add_zero, zero_sub, ← mul_div_assoc, ← Real.rpow_add hτ₀,
    show α + (1 - α) = 1 by ring, Real.rpow_one, ← div_neg, neg_sub]

private theorem continuousOn_paretoSurvival {τ₀ α : ℝ} (hτ₀ : 0 < τ₀) :
    ContinuousOn (paretoSurvival τ₀ α) (Set.Ioi (0 : ℝ)) :=
  (continuousOn_const.div (continuous_const.add continuous_id).continuousOn
    fun _ hτ ↦ by dsimp; linarith [hτ.out]).rpow_const
    fun _ hτ ↦ Or.inl (div_pos hτ₀ (by dsimp; linarith [hτ.out])).ne'

private theorem integrableOn_exp_neg_mul_of_nonneg {f : ℝ → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hf_int : IntegrableOn f (Set.Ioi (0 : ℝ))) (hf_cont : ContinuousOn f (Set.Ioi (0 : ℝ)))
    (hf_nn : ∀ τ ∈ Set.Ioi (0 : ℝ), 0 ≤ f τ) :
    IntegrableOn (fun τ : ℝ ↦ Real.exp (-lam * τ) * f τ) (Set.Ioi (0 : ℝ)) := by
  refine hf_int.mono' (((Real.continuous_exp.comp
    (continuous_const.mul continuous_id)).continuousOn.mul hf_cont).aestronglyMeasurable
    measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hf_nn τ hτ))]
  exact mul_le_of_le_one_left (hf_nn τ hτ) (Real.exp_le_one_iff.mpr (by nlinarith [hτ.out]))

/-- Integrability of $e^{-\lambda \tau} \Psi_{\tau_0, \alpha}(\tau)$ on $(0, \infty)$. -/
theorem integrableOn_exp_mul_paretoSurvival {τ₀ α lam : ℝ}
    (hτ₀ : 0 < τ₀) (hα : 1 < α) (hlam : 0 ≤ lam) :
    IntegrableOn (fun τ : ℝ ↦ Real.exp (-lam * τ) * paretoSurvival τ₀ α τ) (Set.Ioi (0 : ℝ)) :=
  integrableOn_exp_neg_mul_of_nonneg hlam (integrableOn_paretoSurvival hτ₀ hα)
    (continuousOn_paretoSurvival hτ₀) (fun _ hτ ↦ (paretoSurvival_pos hτ₀ (le_of_lt hτ)).le)

/-- Integrability of $e^{-\lambda \tau} \psi_{\tau_0, \alpha}(\tau)$ on $(0, \infty)$. -/
theorem integrableOn_exp_mul_paretoDensity {τ₀ α lam : ℝ}
    (hτ₀ : 0 < τ₀) (hα : 0 < α) (hlam : 0 ≤ lam) :
    IntegrableOn (fun τ : ℝ ↦ Real.exp (-lam * τ) * paretoDensity τ₀ α τ) (Set.Ioi (0 : ℝ)) :=
  integrableOn_exp_neg_mul_of_nonneg hlam (integrableOn_paretoDensity hτ₀ hα)
    (continuousOn_const.div ((continuous_const.add continuous_id).continuousOn.rpow_const
      fun _ hτ ↦ Or.inl (by dsimp; linarith [hτ.out]))
      fun _ hτ ↦ (Real.rpow_pos_of_pos (by linarith [hτ.out]) (α + 1)).ne')
    (fun _ hτ ↦ (paretoDensity_pos hτ₀ hα (le_of_lt hτ)).le)

/-- Integration-by-parts identity $\widehat{\psi}(\lambda) = 1 - \lambda\widehat{\Psi}(\lambda)$. -/
theorem paretoDensityLaplace_eq_one_sub_mul {τ₀ α lam : ℝ}
    (hτ₀ : 0 < τ₀) (hα : 1 < α) (hlam : 0 ≤ lam) :
    paretoDensityLaplace τ₀ α lam = 1 - lam * paretoSurvivalLaplace τ₀ α lam := by
  have hderiv : ∀ τ ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ Real.exp (-lam * t) * paretoSurvival τ₀ α t)
        (-(Real.exp (-lam * τ) * paretoDensity τ₀ α τ +
          lam * (Real.exp (-lam * τ) * paretoSurvival τ₀ α τ))) τ := fun τ hτ ↦ by
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-lam * t)) (-lam * Real.exp (-lam * τ)) τ := by
      simpa [mul_comm] using ((hasDerivAt_id' τ).const_mul (-lam)).exp
    exact (hexp.mul (hasDerivAt_paretoSurvival hτ₀ hτ)).congr_deriv (by ring)
  have hint1 := integrableOn_exp_mul_paretoDensity (α := α) hτ₀ (by linarith) hlam
  have hint2 := (integrableOn_exp_mul_paretoSurvival hτ₀ hα hlam).const_mul lam
  have htop : Tendsto (fun t : ℝ ↦ Real.exp (-lam * t) * paretoSurvival τ₀ α t) atTop (𝓝 0) :=
    squeeze_zero'
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with _ ht
          exact mul_nonneg (Real.exp_pos _).le (paretoSurvival_pos hτ₀ ht).le)
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with _ ht
          exact mul_le_of_le_one_left (paretoSurvival_pos hτ₀ ht).le
            (Real.exp_le_one_iff.mpr (by nlinarith)))
      (tendsto_paretoSurvival_atTop (α := α) hτ₀ (by linarith))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint1.add hint2).neg htop
  rw [integral_neg, integral_add hint1 hint2, integral_const_mul, mul_zero, Real.exp_zero,
    one_mul, paretoSurvival_zero hτ₀] at hftc
  rw [paretoDensityLaplace_def, paretoSurvivalLaplace_def]; linarith

/-- Strict positivity of $\widehat{\Psi}_{\tau_0, \alpha}(\lambda)$ for $\lambda \ge 0$. -/
theorem paretoSurvivalLaplace_pos {τ₀ α lam : ℝ} (hτ₀ : 0 < τ₀) (hα : 1 < α) (hlam : 0 ≤ lam) :
    0 < paretoSurvivalLaplace τ₀ α lam := by
  rw [paretoSurvivalLaplace_def,
    integral_pos_iff_support_of_nonneg_ae _ (integrableOn_exp_mul_paretoSurvival hτ₀ hα hlam)]
  · exact lt_of_lt_of_le (by simp [Measure.restrict_apply measurableSet_Ioi] :
      (0 : ENNReal) < (volume.restrict (Set.Ioi (0 : ℝ))) (Set.Ioi (0 : ℝ)))
      (measure_mono fun _ hτ ↦ (mul_pos (Real.exp_pos _) (paretoSurvival_pos hτ₀ hτ.out.le)).ne')
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with _ hτ
    exact mul_nonneg (Real.exp_pos _).le (paretoSurvival_pos hτ₀ (le_of_lt hτ)).le

/-- Renewal collision-rate identity $\widehat{\beta}(\lambda) = \widehat{\Psi}^{-1} - \lambda$. -/
theorem renewalRateSymbol_eq_inv_sub {τ₀ α lam : ℝ} (hτ₀ : 0 < τ₀) (hα : 1 < α) (hlam : 0 ≤ lam) :
    renewalRateSymbol τ₀ α lam = (paretoSurvivalLaplace τ₀ α lam)⁻¹ - lam := by
  rw [renewalRateSymbol_def, paretoDensityLaplace_eq_one_sub_mul hτ₀ hα hlam]
  field_simp [(paretoSurvivalLaplace_pos hτ₀ hα hlam).ne']

@[simp, grind =]
theorem paretoSurvivalLaplace_zero {τ₀ α : ℝ} (hτ₀ : 0 < τ₀) (hα : 1 < α) :
    paretoSurvivalLaplace τ₀ α 0 = τ₀ / (α - 1) := by
  simp [paretoSurvivalLaplace_def, integral_Ioi_paretoSurvival hτ₀ hα]

@[simp, grind =]
theorem paretoDensityLaplace_zero {τ₀ α : ℝ} (hτ₀ : 0 < τ₀) (hα : 0 < α) :
    paretoDensityLaplace τ₀ α 0 = 1 := by
  simp [paretoDensityLaplace_def, integral_Ioi_paretoDensity hτ₀ hα]

@[simp, grind =]
theorem renewalRateSymbol_zero {τ₀ α : ℝ} (hτ₀ : 0 < τ₀) (hα : 1 < α) :
    renewalRateSymbol τ₀ α 0 = (α - 1) / τ₀ := by
  rw [renewalRateSymbol_def, paretoDensityLaplace_zero hτ₀ (by linarith),
    paretoSurvivalLaplace_zero hτ₀ hα, one_div_div]

end ParetoRenewal

/-! ### Small-$\lambda$ asymptotic expansion of the Pareto renewal Laplace transform -/

section SmallLambdaAsymptotics

private theorem tendsto_rpow_zero_within {s : Set ℝ} {p : ℝ} (hp : 0 < p) :
    Tendsto (fun t : ℝ ↦ t ^ p) (𝓝[s] (0 : ℝ)) (𝓝 0) := by
  have hc : ContinuousWithinAt (fun t : ℝ ↦ t ^ p) s 0 :=
    (Real.continuous_rpow_const hp.le).continuousWithinAt
  rwa [ContinuousWithinAt, Real.zero_rpow hp.ne'] at hc

private theorem tendsto_zero_of_norm_le {l : Filter ℝ} {f g : ℝ → ℝ}
    (h : ∀ᶠ x in l, ‖f x‖ ≤ g x) (hg : Tendsto g l (𝓝 0)) : Tendsto f l (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) h hg)

private theorem abs_exp_neg_sub_one_le {x : ℝ} (hx : 0 ≤ x) : |Real.exp (-x) - 1| ≤ x := by
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
  linarith [Real.add_one_le_exp (-x)]

private theorem abs_exp_neg_sub_one_le_one {x : ℝ} (hx : 0 ≤ x) : |Real.exp (-x) - 1| ≤ 1 := by
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
  linarith [Real.exp_pos (-x)]

private theorem mul_rpow_neg_eq {x p : ℝ} (hx : 0 < x) (hp : 1 - p ≠ 0) :
    x * x ^ (-p) = x ^ (1 - p) := by
  rw [← Real.rpow_one_add' hx.le (sub_eq_add_neg 1 p ▸ hp), sub_eq_add_neg]

private theorem paretoSurvival_le_rpow_div {τ₀ α τ : ℝ} (hτ₀ : 0 < τ₀) (hα : 0 ≤ α) (hτ : 0 < τ) :
    paretoSurvival τ₀ α τ ≤ (τ₀ / τ) ^ α :=
  Real.rpow_le_rpow (div_nonneg hτ₀.le (by linarith))
    (div_le_div_of_nonneg_left hτ₀.le hτ (by linarith)) hα

private theorem integrableOn_exp_neg_sub_one_mul_rpow {α : ℝ} (h1 : 1 < α) (h2 : α < 2) :
    IntegrableOn (fun s : ℝ ↦ (Real.exp (-s) - 1) * s ^ (-α)) (Set.Ioi (0 : ℝ)) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  have hcont : ContinuousOn (fun s : ℝ ↦ (Real.exp (-s) - 1) * s ^ (-α)) (Set.Ioi (0 : ℝ)) :=
    ((Real.continuous_exp.comp continuous_neg).sub continuous_const).continuousOn.mul
      (continuousOn_id.rpow_const fun _ hs ↦ Or.inl hs.out.ne')
  refine ⟨((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 1 - α)).1).mono'
    ((hcont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_,
    (integrableOn_Ioi_rpow_of_lt (by linarith : -α < -1) zero_lt_one).mono'
    ((hcont.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs.1 _),
      ← mul_rpow_neg_eq hs.1 (by linarith)]
    exact mul_le_mul_of_nonneg_right (abs_exp_neg_sub_one_le hs.1.le)
      (Real.rpow_pos_of_pos hs.1 _).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := lt_trans zero_lt_one hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs0 _)]
    exact mul_le_of_le_one_left (Real.rpow_pos_of_pos hs0 _).le (abs_exp_neg_sub_one_le_one hs0.le)

/-- Analytic continuation of Euler's integral to $1 < \alpha < 2$:
$\int_0^\infty (e^{-s} - 1) s^{-\alpha} \, ds = \Gamma(1 - \alpha)$. -/
theorem integral_Ioi_exp_neg_sub_one_mul_rpow {α : ℝ} (h1 : 1 < α) (h2 : α < 2) :
    ∫ s in Set.Ioi (0 : ℝ), (Real.exp (-s) - 1) * s ^ (-α) = Real.Gamma (1 - α) := by
  let H : ℝ → ℝ := fun s ↦ (Real.exp (-s) - 1) * (s ^ (1 - α) / (1 - α))
  have h1α : 1 - α ≠ 0 := by linarith
  have hderiv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt H
      ((Real.exp (-s) - 1) * s ^ (-α) - Real.exp (-s) * s ^ (1 - α) / (1 - α)) s := fun s hs ↦ by
    have hf : HasDerivAt (fun t : ℝ ↦ Real.exp (-t) - 1) (-Real.exp (-s)) s := by
      simpa using ((hasDerivAt_id' s).neg.exp).sub_const 1
    have hg := hasDerivAt_add_rpow_div 0 (1 - α) h1α (by simpa using hs.out.ne')
    simp only [zero_add, show (1 : ℝ) - α - 1 = -α by ring] at hg
    exact (hf.mul hg).congr_deriv (by ring)
  have hHn : ∀ s : ℝ, 0 ≤ s → ‖H s‖ = |Real.exp (-s) - 1| * (s ^ (1 - α) / (α - 1)) := fun s _ ↦ by
    simp only [H, Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (Real.rpow_nonneg ‹0 ≤ s› _),
      abs_of_neg (by linarith : 1 - α < 0), neg_sub]
  have hcont0 : ContinuousWithinAt H (Set.Ici (0 : ℝ)) 0 := by
    rw [ContinuousWithinAt, show H 0 = 0 by simp [H]]
    have hlim : Tendsto (fun s : ℝ ↦ s ^ (2 - α) / (α - 1)) (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_rpow_zero_within (s := Set.Ici 0) (by linarith : 0 < 2 - α)).div_const _
    refine tendsto_zero_of_norm_le ?_ hlim; filter_upwards [self_mem_nhdsWithin] with s hs
    rw [hHn s hs]; rcases hs.eq_or_lt with rfl | hs0
    · simp [Real.zero_rpow (by linarith : 2 - α ≠ 0)]
    · rw [show s ^ (2 - α) / (α - 1) = s * (s ^ (1 - α) / (α - 1)) by
        rw [← mul_div_assoc, ← Real.rpow_one_add' hs0.le (by linarith : 1 + (1 - α) ≠ 0)]; ring_nf]
      exact mul_le_mul_of_nonneg_right (abs_exp_neg_sub_one_le hs0.le)
        (div_nonneg (Real.rpow_nonneg hs0.le _) (by linarith))
  have htop : Tendsto H atTop (𝓝 0) := by
    have hlim : Tendsto (fun s : ℝ ↦ s ^ (1 - α) / (α - 1)) atTop (𝓝 0) := by
      have h := (tendsto_add_rpow_sub_atTop 0 h1).div_const (α - 1); simpa using h
    refine tendsto_zero_of_norm_le ?_ hlim; filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    rw [hHn s hs]; exact mul_le_of_le_one_left
      (div_nonneg (Real.rpow_nonneg hs _) (by linarith)) (abs_exp_neg_sub_one_le_one hs)
  have hintA := integrableOn_exp_neg_sub_one_mul_rpow h1 h2
  have hintG : IntegrableOn (fun s : ℝ ↦ Real.exp (-s) * s ^ (1 - α)) (Set.Ioi (0 : ℝ)) := by
    simpa [show (2 - α) - 1 = 1 - α by ring] using
      Real.GammaIntegral_convergent (by linarith : 0 < 2 - α)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv
    (hintA.sub (hintG.div_const (1 - α))) htop
  rw [show H 0 = 0 by simp [H], sub_zero, integral_sub hintA (hintG.div_const (1 - α)),
    integral_div, show ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * s ^ (1 - α) = Real.Gamma (2 - α) by
      rw [Real.Gamma_eq_integral (by linarith : 0 < 2 - α)]; ring_nf,
    show (2 : ℝ) - α = (1 - α) + 1 by ring, Real.Gamma_add_one h1α,
    mul_div_cancel_left₀ _ h1α] at hftc
  linarith

private theorem integrableOn_and_integral_Ioi_singular {τ₀ α lam : ℝ}
    (hτ₀ : 0 < τ₀) (h1 : 1 < α) (h2 : α < 2) (hlam : 0 < lam) :
    IntegrableOn (fun τ : ℝ ↦ (Real.exp (-lam * τ) - 1) * (τ₀ / τ) ^ α) (Set.Ioi (0 : ℝ)) ∧
      ∫ τ in Set.Ioi (0 : ℝ), (Real.exp (-lam * τ) - 1) * (τ₀ / τ) ^ α =
        τ₀ ^ α * Real.Gamma (1 - α) * lam ^ (α - 1) := by
  have hsc : ∀ τ ∈ Set.Ioi (0 : ℝ), (Real.exp (-lam * τ) - 1) * (τ₀ / τ) ^ α =
      (τ₀ ^ α * lam ^ α) * ((Real.exp (-(lam * τ)) - 1) * (lam * τ) ^ (-α)) := fun τ hτ ↦ by
    have hc : lam ^ α * lam ^ (-α) = 1 := by
      rw [← Real.rpow_add hlam, add_neg_cancel, Real.rpow_zero]
    rw [Real.div_rpow hτ₀.le hτ.out.le, div_eq_mul_inv, ← Real.rpow_neg hτ.out.le,
      Real.mul_rpow hlam.le hτ.out.le, neg_mul]
    linear_combination -(Real.exp (-(lam * τ)) - 1) * τ₀ ^ α * τ ^ (-α) * hc
  have hbase : IntegrableOn (fun τ : ℝ ↦ (Real.exp (-(lam * τ)) - 1) * (lam * τ) ^ (-α))
      (Set.Ioi (0 : ℝ)) := by
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine (((integrableOn_exp_neg_sub_one_mul_rpow h1 h2).integrable_indicator
      measurableSet_Ioi).comp_mul_left' hlam.ne').congr (Eventually.of_forall fun τ ↦ ?_)
    simp [Set.indicator, Set.mem_Ioi, mul_pos_iff_of_pos_left hlam]
  refine ⟨IntegrableOn.congr_fun (hbase.const_mul (τ₀ ^ α * lam ^ α))
    (fun τ hτ ↦ (hsc τ hτ).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hsc, integral_const_mul,
    integral_comp_mul_left_Ioi (fun s : ℝ ↦ (Real.exp (-s) - 1) * s ^ (-α)) 0 hlam, mul_zero,
    smul_eq_mul, integral_Ioi_exp_neg_sub_one_mul_rpow h1 h2,
    show τ₀ ^ α * lam ^ α * (lam⁻¹ * Real.Gamma (1 - α)) =
      τ₀ ^ α * Real.Gamma (1 - α) * (lam ^ α * lam⁻¹) by ring,
    ← Real.rpow_neg_one, ← Real.rpow_add hlam, ← sub_eq_add_neg]

private theorem integrableOn_and_integral_Ioi_linear_remainder {τ₀ α : ℝ}
    (hτ₀ : 0 < τ₀) (h1 : 1 < α) (h2 : α < 2) :
    IntegrableOn (fun τ : ℝ ↦ τ * ((τ₀ / τ) ^ α - paretoSurvival τ₀ α τ)) (Set.Ioi (0 : ℝ)) ∧
      ∫ τ in Set.Ioi (0 : ℝ), τ * ((τ₀ / τ) ^ α - paretoSurvival τ₀ α τ) =
        τ₀ ^ 2 / ((α - 1) * (2 - α)) := by
  let K : ℝ → ℝ := fun τ ↦ τ₀ ^ α * (τ ^ (2 - α) / (2 - α) - (τ₀ + τ) ^ (2 - α) / (2 - α) +
    τ₀ * ((τ₀ + τ) ^ (1 - α) / (1 - α)))
  have h1α : 1 - α ≠ 0 := by linarith
  have h2α : 2 - α ≠ 0 := by linarith
  have hderiv : ∀ τ ∈ Set.Ioi (0 : ℝ),
      HasDerivAt K (τ * ((τ₀ / τ) ^ α - paretoSurvival τ₀ α τ)) τ := fun τ hτ ↦ by
    have hsum : 0 < τ₀ + τ := by linarith [hτ.out]
    have ha := hasDerivAt_add_rpow_div 0 (2 - α) h2α (by simpa using hτ.out.ne')
    have hb := hasDerivAt_add_rpow_div τ₀ (2 - α) h2α hsum.ne'
    have hc := (hasDerivAt_add_rpow_div τ₀ (1 - α) h1α hsum.ne').const_mul τ₀
    simp only [zero_add, show (2 : ℝ) - α - 1 = 1 - α by ring,
      show (1 : ℝ) - α - 1 = -α by ring] at ha hb hc
    refine (((ha.sub hb).add hc).const_mul (τ₀ ^ α)).congr_deriv ?_
    rw [paretoSurvival_eq_mul_rpow_neg hτ₀ hτ.out.le, Real.div_rpow hτ₀.le hτ.out.le,
      div_eq_mul_inv, ← Real.rpow_neg hτ.out.le, ← mul_rpow_neg_eq hτ.out h1α,
      ← mul_rpow_neg_eq hsum h1α]; ring
  have hcont0 : ContinuousWithinAt K (Set.Ici (0 : ℝ)) 0 := by
    have hadd : ContinuousAt (fun τ : ℝ ↦ τ₀ + τ) 0 :=
      (continuous_const.add continuous_id).continuousAt
    exact ((((Real.continuous_rpow_const (by linarith : 0 ≤ 2 - α)).div_const
      (2 - α)).continuousWithinAt.sub ((hadd.rpow_const (p := 2 - α)
      (Or.inl (by linarith : τ₀ + 0 ≠ 0))).div_const (2 - α)).continuousWithinAt).add
      (((hadd.rpow_const (p := 1 - α) (Or.inl (by linarith : τ₀ + 0 ≠ 0))).div_const
      (1 - α)).const_mul τ₀).continuousWithinAt).const_mul (τ₀ ^ α)
  have htop : Tendsto K atTop (𝓝 0) := by
    have hlim1 : Tendsto (fun τ : ℝ ↦ τ₀ * τ ^ (1 - α)) atTop (𝓝 0) := by
      have h := (tendsto_add_rpow_sub_atTop 0 h1).const_mul τ₀; simpa using h
    have hdiff : Tendsto (fun τ : ℝ ↦ (τ ^ (2 - α) - (τ₀ + τ) ^ (2 - α)) / (2 - α))
        atTop (𝓝 0) := by
      refine tendsto_zero_of_norm_le ?_ hlim1
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (2 - α))
        (fun x ↦ (2 - α) * x ^ (1 - α)) (by linarith : τ < τ₀ + τ)
        (Real.continuous_rpow_const (by linarith : 0 ≤ 2 - α)).continuousOn
        (fun x hx ↦ ((hasDerivAt_id' x).rpow_const (p := 2 - α)
          (Or.inl (lt_trans hτ hx.1).ne')).congr_deriv
          (by rw [show (2 : ℝ) - α - 1 = 1 - α by ring]; ring))
      rw [show (τ₀ + τ) - τ = τ₀ by ring, eq_div_iff hτ₀.ne'] at hslope
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < 2 - α),
        abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow hτ.le (by linarith) (by linarith))),
        neg_sub, ← hslope, show (2 - α) * c ^ (1 - α) * τ₀ / (2 - α) = τ₀ * c ^ (1 - α) by
          field_simp [h2α]]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hτ hc.1.le (by linarith)) hτ₀.le
    have hthird : Tendsto (fun τ : ℝ ↦ τ₀ * ((τ₀ + τ) ^ (1 - α) / (1 - α))) atTop (𝓝 0) := by
      have h := ((tendsto_add_rpow_sub_atTop τ₀ h1).div_const (1 - α)).const_mul τ₀
      rwa [zero_div, mul_zero] at h
    have hmul := (hdiff.add hthird).const_mul (τ₀ ^ α); rw [add_zero, mul_zero] at hmul
    exact hmul.congr fun _ ↦ by simp only [K, sub_div]
  have hint := integrableOn_Ioi_deriv_of_nonneg hcont0 hderiv (fun _ hτ ↦
    mul_nonneg (le_of_lt hτ)
      (sub_nonneg.mpr (paretoSurvival_le_rpow_div hτ₀ (by linarith) hτ))) htop
  refine ⟨hint, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv hint htop, zero_sub]
  simp only [K, Real.zero_rpow h2α, zero_div, add_zero, zero_sub]
  have hpow2 : τ₀ ^ α * τ₀ ^ (2 - α) = τ₀ ^ 2 := by
    rw [← Real.rpow_add hτ₀, show α + (2 - α) = 2 by ring, Real.rpow_two]
  have hpow1 : τ₀ ^ α * (τ₀ * τ₀ ^ (1 - α)) = τ₀ ^ 2 := by
    rw [← mul_assoc, ← Real.rpow_add_one hτ₀.ne', ← Real.rpow_add hτ₀,
      show α + 1 + (1 - α) = 2 by ring, Real.rpow_two]
  linear_combination hpow2 / (2 - α) - hpow1 / (1 - α) +
    (by field_simp [h1α, h2α]; ring :
      τ₀ ^ 2 / (2 - α) - τ₀ ^ 2 / (1 - α) - τ₀ ^ 2 / ((α - 1) * (2 - α)) = 0)

/-- Exact small-$\lambda$ asymptotic expansion of the Pareto survival Laplace transform up to
$o(\lambda)$ for $\tau_0 > 0$ and $\alpha \in (1, 2)$. -/
theorem tendsto_paretoSurvivalLaplace_sub_div {τ₀ α : ℝ} (hτ₀ : 0 < τ₀) (h1 : 1 < α) (h2 : α < 2) :
    Tendsto (fun lam : ℝ ↦
        (paretoSurvivalLaplace τ₀ α lam -
          (τ₀ / (α - 1) + τ₀ ^ α * Real.Gamma (1 - α) * lam ^ (α - 1))) / lam)
      (𝓝[>] (0 : ℝ)) (𝓝 (τ₀ ^ 2 / ((α - 1) * (2 - α)))) := by
  obtain ⟨hbound_int, hbound_val⟩ := integrableOn_and_integral_Ioi_linear_remainder hτ₀ h1 h2
  let F : ℝ → ℝ → ℝ := fun lam τ ↦
    ((Real.exp (-lam * τ) - 1) / lam) * (paretoSurvival τ₀ α τ - (τ₀ / τ) ^ α)
  let limF : ℝ → ℝ := fun τ ↦ τ * ((τ₀ / τ) ^ α - paretoSurvival τ₀ α τ)
  have hmeas : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (F lam) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    Eventually.of_forall fun lam ↦
      (((((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
        continuous_const).div_const lam).continuousOn).mul
        ((continuousOn_paretoSurvival (α := α) hτ₀).sub
          ((continuousOn_const.div continuousOn_id (fun _ hτ ↦ hτ.out.ne')).rpow_const
            (fun _ hτ ↦ Or.inl (div_pos hτ₀ hτ.out).ne')))).aestronglyMeasurable measurableSet_Ioi
  have hdom : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      ∀ᵐ τ ∂(volume.restrict (Set.Ioi (0 : ℝ))), ‖F lam τ‖ ≤ limF τ := by
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hgle := paretoSurvival_le_rpow_div hτ₀ (by linarith : 0 ≤ α) hτ.out
    simp only [F, limF, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hlam.out,
      abs_of_nonpos (sub_nonpos.mpr hgle), neg_sub]
    refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hgle)
    rw [div_le_iff₀ hlam.out, neg_mul]
    simpa [mul_comm] using abs_exp_neg_sub_one_le (mul_nonneg hlam.out.le hτ.out.le)
  have hpt : ∀ᵐ τ ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      Tendsto (fun lam : ℝ ↦ F lam τ) (𝓝[>] (0 : ℝ)) (𝓝 (limF τ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ _
    have hderiv0 : HasDerivAt (fun lam : ℝ ↦ Real.exp (-lam * τ)) (-τ) 0 := by
      simpa [mul_comm] using (((hasDerivAt_id' (0 : ℝ)).neg).mul_const τ).exp
    have hslope : Tendsto (fun lam : ℝ ↦ (Real.exp (-lam * τ) - 1) / lam) (𝓝[>] (0 : ℝ)) (𝓝 (-τ)) :=
      ((hasDerivAt_iff_tendsto_slope.mp hderiv0).mono_left
        (nhdsWithin_mono 0 (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ hx ↦ hx.ne'))).congr'
        (by filter_upwards [self_mem_nhdsWithin] with lam _; simp [slope_def_field])
    have hmul := hslope.mul_const (paretoSurvival τ₀ α τ - (τ₀ / τ) ^ α)
    rwa [show -τ * (paretoSurvival τ₀ α τ - (τ₀ / τ) ^ α) = limF τ by simp only [limF]; ring]
      at hmul
  have hdct := tendsto_integral_filter_of_dominated_convergence limF hmeas hdom hbound_int hpt
  rw [hbound_val] at hdct; refine hdct.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  have hint1 := integrableOn_exp_mul_paretoSurvival hτ₀ h1 hlam.out.le
  have hint2 := integrableOn_paretoSurvival hτ₀ h1
  obtain ⟨hint3, hval3⟩ := integrableOn_and_integral_Ioi_singular hτ₀ h1 h2 hlam
  have hint12 : IntegrableOn (fun τ : ℝ ↦ (Real.exp (-lam * τ) - 1) * paretoSurvival τ₀ α τ)
      (Set.Ioi (0 : ℝ)) :=
    IntegrableOn.congr_fun (hint1.sub hint2) (fun _ _ ↦ by simp only [Pi.sub_apply]; ring)
      measurableSet_Ioi
  rw [show paretoSurvivalLaplace τ₀ α lam -
        (τ₀ / (α - 1) + τ₀ ^ α * Real.Gamma (1 - α) * lam ^ (α - 1)) =
      (paretoSurvivalLaplace τ₀ α lam - τ₀ / (α - 1)) -
        τ₀ ^ α * Real.Gamma (1 - α) * lam ^ (α - 1) by ring,
    paretoSurvivalLaplace_def, ← integral_Ioi_paretoSurvival hτ₀ h1, ← integral_sub hint1 hint2,
    setIntegral_congr_fun measurableSet_Ioi (f := fun τ ↦
      Real.exp (-lam * τ) * paretoSurvival τ₀ α τ - paretoSurvival τ₀ α τ)
      (g := fun τ ↦ (Real.exp (-lam * τ) - 1) * paretoSurvival τ₀ α τ) (fun _ _ ↦ by ring),
    ← hval3, ← integral_sub hint12 hint3, ← integral_div]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp only [F]; ring

/-- Equivalent $o(\lambda)$ remainder form of the Pareto survival Laplace transform expansion. -/
theorem tendsto_paretoSurvivalLaplace_expansion {τ₀ α : ℝ}
    (hτ₀ : 0 < τ₀) (h1 : 1 < α) (h2 : α < 2) :
    Tendsto (fun lam : ℝ ↦
        (paretoSurvivalLaplace τ₀ α lam -
          (τ₀ / (α - 1) + τ₀ ^ α * Real.Gamma (1 - α) * lam ^ (α - 1) +
            τ₀ ^ 2 / ((α - 1) * (2 - α)) * lam)) / lam)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h := (tendsto_paretoSurvivalLaplace_sub_div hτ₀ h1 h2).sub_const
    (τ₀ ^ 2 / ((α - 1) * (2 - α)))
  rw [sub_self] at h; refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam; field_simp [hlam.out.ne']; ring

private theorem tendsto_paretoSurvivalLaplace_sub_div_rpow {τ₀ α : ℝ}
    (hτ₀ : 0 < τ₀) (h1 : 1 < α) (h2 : α < 2) :
    Tendsto (fun lam : ℝ ↦
        (paretoSurvivalLaplace τ₀ α lam - τ₀ / (α - 1)) / lam ^ (α - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (τ₀ ^ α * Real.Gamma (1 - α))) := by
  have hlim : Tendsto (fun lam : ℝ ↦
      (paretoSurvivalLaplace τ₀ α lam -
        (τ₀ / (α - 1) + τ₀ ^ α * Real.Gamma (1 - α) * lam ^ (α - 1))) / lam * lam ^ (2 - α) +
        τ₀ ^ α * Real.Gamma (1 - α)) (𝓝[>] (0 : ℝ)) (𝓝 (τ₀ ^ α * Real.Gamma (1 - α))) := by
    have h := ((tendsto_paretoSurvivalLaplace_sub_div hτ₀ h1 h2).mul
      (tendsto_rpow_zero_within (by linarith : 0 < 2 - α))).add_const (τ₀ ^ α * Real.Gamma (1 - α))
    rwa [mul_zero, zero_add] at h
  refine hlim.congr' ?_; filter_upwards [self_mem_nhdsWithin] with lam hlam
  have hpow : lam ^ (2 - α) * lam ^ (α - 1) = lam := by
    rw [← Real.rpow_add hlam, show (2 : ℝ) - α + (α - 1) = 1 by ring, Real.rpow_one]
  have hne : lam ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
  rw [show lam ^ (2 - α) = lam / lam ^ (α - 1) from eq_div_of_mul_eq hne hpow]
  field_simp [hlam.out.ne', hne]; ring

private theorem tendsto_paretoSurvivalLaplace_zero_right {τ₀ α : ℝ}
    (hτ₀ : 0 < τ₀) (h1 : 1 < α) (h2 : α < 2) :
    Tendsto (paretoSurvivalLaplace τ₀ α) (𝓝[>] (0 : ℝ)) (𝓝 (τ₀ / (α - 1))) := by
  have hlim : Tendsto (fun lam : ℝ ↦
      (paretoSurvivalLaplace τ₀ α lam - τ₀ / (α - 1)) / lam ^ (α - 1) * lam ^ (α - 1) +
        τ₀ / (α - 1)) (𝓝[>] (0 : ℝ)) (𝓝 (τ₀ / (α - 1))) := by
    have h := ((tendsto_paretoSurvivalLaplace_sub_div_rpow hτ₀ h1 h2).mul
      (tendsto_rpow_zero_within (by linarith : 0 < α - 1))).add_const (τ₀ / (α - 1))
    rwa [mul_zero, zero_add] at h
  refine hlim.congr' ?_; filter_upwards [self_mem_nhdsWithin] with lam hlam
  rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hlam _).ne', sub_add_cancel]

/-- Leading fractional asymptotic expansion of the Pareto renewal collision-rate symbol. -/
theorem tendsto_renewalRateSymbol_leading {τ₀ α : ℝ} (hτ₀ : 0 < τ₀) (h1 : 1 < α) (h2 : α < 2) :
    Tendsto (fun lam : ℝ ↦ (renewalRateSymbol τ₀ α lam - (α - 1) / τ₀) / lam ^ (α - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (-τ₀ ^ (α - 2) * (α - 1) ^ 2 * Real.Gamma (1 - α))) := by
  set L₀ : ℝ := τ₀ / (α - 1); have hL₀pos : 0 < L₀ := div_pos hτ₀ (by linarith)
  have hα1 : α - 1 ≠ 0 := by linarith
  have hquot := (((tendsto_paretoSurvivalLaplace_sub_div_rpow hτ₀ h1 h2).neg).div
    ((tendsto_paretoSurvivalLaplace_zero_right hτ₀ h1 h2).mul_const L₀)
    (mul_pos hL₀pos hL₀pos).ne').sub (tendsto_rpow_zero_within (by linarith : 0 < 2 - α))
  rw [show -(τ₀ ^ α * Real.Gamma (1 - α)) / (L₀ * L₀) - 0 =
      -τ₀ ^ (α - 2) * (α - 1) ^ 2 * Real.Gamma (1 - α) by
    simp only [L₀, sub_zero]; rw [Real.rpow_sub hτ₀, Real.rpow_two]
    field_simp [hτ₀.ne', hα1]] at hquot
  refine hquot.congr' ?_; filter_upwards [self_mem_nhdsWithin] with lam hlam
  have hpow : lam ^ (2 - α) * lam ^ (α - 1) = lam := by
    rw [← Real.rpow_add hlam, show (2 : ℝ) - α + (α - 1) = 1 by ring, Real.rpow_one]
  rw [renewalRateSymbol_eq_inv_sub hτ₀ h1 hlam.out.le]; simp only [Pi.div_apply, L₀]
  field_simp [(paretoSurvivalLaplace_pos hτ₀ h1 hlam.out.le).ne', hτ₀.ne', hα1,
    (Real.rpow_pos_of_pos hlam _).ne']
  linear_combination -(paretoSurvivalLaplace τ₀ α lam * τ₀) * hpow

private theorem renewalRateSymbol_expansion_decomp {τ₀ α lam : ℝ}
    (hτ₀ : 0 < τ₀) (h1 : 1 < α) (h2 : α < 2) (hlam : 0 < lam) :
    let L₀ : ℝ := τ₀ / (α - 1)
    let c₁ : ℝ := τ₀ ^ α * Real.Gamma (1 - α)
    let c₂ : ℝ := τ₀ ^ 2 / ((α - 1) * (2 - α))
    ((paretoSurvivalLaplace τ₀ α lam - L₀) / lam ^ (α - 1)) ^ 2 * lam ^ (2 * α - 3) /
        (L₀ ^ 2 * paretoSurvivalLaplace τ₀ α lam) -
      (paretoSurvivalLaplace τ₀ α lam - (L₀ + c₁ * lam ^ (α - 1) + c₂ * lam)) / lam / L₀ ^ 2 =
    (renewalRateSymbol τ₀ α lam -
      ((α - 1) / τ₀ - lam / (2 - α) -
        τ₀ ^ (α - 2) * (α - 1) ^ 2 * Real.Gamma (1 - α) * lam ^ (α - 1))) / lam := by
  intro L₀ c₁ c₂; have hL₀pos : 0 < L₀ := div_pos hτ₀ (by linarith)
  have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr h1.ne'
  have h2α : 2 - α ≠ 0 := sub_ne_zero.mpr h2.ne'
  have hpow : lam ^ (2 * α - 3) * lam = (lam ^ (α - 1)) ^ 2 := by
    rw [← Real.rpow_natCast (lam ^ (α - 1)) 2, ← Real.rpow_mul hlam.le,
      ← Real.rpow_add_one hlam.ne']; congr 1; ring
  have hc1_eq : c₁ / L₀ ^ 2 = τ₀ ^ (α - 2) * (α - 1) ^ 2 * Real.Gamma (1 - α) := by
    simp only [c₁, L₀]; rw [Real.rpow_sub hτ₀, Real.rpow_two]; field_simp [hτ₀.ne', hα1]
  have hc2_eq : c₂ / L₀ ^ 2 + 1 = 1 / (2 - α) := by
    simp only [c₂, L₀]; field_simp [hτ₀.ne', hα1, h2α]; ring
  rw [show lam ^ (2 * α - 3) = (lam ^ (α - 1)) ^ 2 / lam from eq_div_of_mul_eq hlam.ne' hpow,
    renewalRateSymbol_eq_inv_sub hτ₀ h1 hlam.le, show (α - 1) / τ₀ = L₀⁻¹ by simp [L₀],
    ← hc1_eq, show lam / (2 - α) = (c₂ / L₀ ^ 2 + 1) * lam by rw [hc2_eq]; ring]
  field_simp [(paretoSurvivalLaplace_pos hτ₀ h1 hlam.le).ne', hL₀pos.ne', hlam.ne',
    (Real.rpow_pos_of_pos hlam _).ne']; ring

/-- Three-term small-$\lambda$ expansion of the Pareto renewal collision-rate symbol up to
$o(\lambda)$ for $\tau_0 > 0$ and $\alpha \in (3 / 2, 2)$. -/
theorem tendsto_renewalRateSymbol_expansion {τ₀ α : ℝ}
    (hτ₀ : 0 < τ₀) (h32 : 3 / 2 < α) (h2 : α < 2) :
    Tendsto (fun lam : ℝ ↦
        (renewalRateSymbol τ₀ α lam -
          ((α - 1) / τ₀ - lam / (2 - α) -
            τ₀ ^ (α - 2) * (α - 1) ^ 2 * Real.Gamma (1 - α) * lam ^ (α - 1))) / lam)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h1 : 1 < α := by linarith
  set L₀ : ℝ := τ₀ / (α - 1); have hL₀pos : 0 < L₀ := div_pos hτ₀ (by linarith)
  have hnum := ((tendsto_paretoSurvivalLaplace_sub_div_rpow hτ₀ h1 h2).pow 2).mul
    (tendsto_rpow_zero_within (by linarith : 0 < 2 * α - 3))
  rw [mul_zero] at hnum
  have hquad := hnum.div ((tendsto_paretoSurvivalLaplace_zero_right hτ₀ h1 h2).const_mul (L₀ ^ 2))
    (mul_pos (pow_pos hL₀pos 2) hL₀pos).ne'
  rw [zero_div] at hquad
  have hrem := (tendsto_paretoSurvivalLaplace_expansion hτ₀ h1 h2).div_const (L₀ ^ 2)
  rw [zero_div] at hrem; have hdiff := hquad.sub hrem; rw [sub_self] at hdiff
  refine hdiff.congr' ?_; filter_upwards [self_mem_nhdsWithin] with lam hlam
  simpa only [Pi.div_apply, Pi.mul_apply] using renewalRateSymbol_expansion_decomp hτ₀ h1 h2 hlam

end SmallLambdaAsymptotics

/-! ### Directional fractional Fourier symbols and Meerschaert fractional gradient -/

section MeerschaertSymbol

/-- Directional fractional derivative Fourier symbol
$(2 \pi i \langle v, \xi \rangle)^{\alpha - 1}$ in direction $v$ at frequency $\xi$. -/
def directionalFracSymbol {n : ℕ} (α : ℝ) (v ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((2 * Real.pi : ℂ) * Complex.I * (⟪v, ξ⟫ : ℂ)) ^ (α - 1 : ℂ)

/-- Isotropic Meerschaert fractional gradient Fourier symbol on $\mathbb{R}^n$. -/
def meerschaertGradSymbol (n : ℕ) (α : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) (j : Fin n) : ℂ :=
  ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    (v.1.ofLp j : ℂ) * directionalFracSymbol α v.1 ξ
    ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

/-- First-coordinate absolute moment $\int_{S^{n-1}} |v_0|^\alpha \, d\sigma(v)$ ($0$ if $n=0$). -/
def sphereAbsCoordIntegral (n : ℕ) (α : ℝ) : ℝ :=
  if hn : 0 < n then
    ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, |v.1.ofLp ⟨0, hn⟩| ^ α
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  else 0

/-- Isotropic Meerschaert divergence constant
$c_{n, \alpha} = \cos(\pi \alpha / 2) \int_{S^{n-1}} |v_0|^\alpha \, d\sigma(v)$. -/
def meerschaertDivergenceConst (n : ℕ) (α : ℝ) : ℝ :=
  Real.cos (Real.pi * α / 2) * sphereAbsCoordIntegral n α

theorem directionalFracSymbol_def {n : ℕ} (α : ℝ) (v ξ : EuclideanSpace ℝ (Fin n)) :
    directionalFracSymbol α v ξ =
      ((2 * Real.pi : ℂ) * Complex.I * (⟪v, ξ⟫ : ℂ)) ^ (α - 1 : ℂ) := rfl

theorem meerschaertGradSymbol_def (n : ℕ) (α : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    meerschaertGradSymbol n α ξ j =
      ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (v.1.ofLp j : ℂ) * directionalFracSymbol α v.1 ξ
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := rfl

theorem sphereAbsCoordIntegral_def (n : ℕ) (α : ℝ) :
    sphereAbsCoordIntegral n α =
      if hn : 0 < n then
        ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, |v.1.ofLp ⟨0, hn⟩| ^ α
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
      else 0 := rfl

theorem meerschaertDivergenceConst_def (n : ℕ) (α : ℝ) :
    meerschaertDivergenceConst n α = Real.cos (Real.pi * α / 2) * sphereAbsCoordIntegral n α := rfl

@[simp, grind =]
theorem directionalFracSymbol_zero_right {n : ℕ} {α : ℝ} (hα : α ≠ 1)
    (v : EuclideanSpace ℝ (Fin n)) : directionalFracSymbol α v 0 = 0 := by
  rw [directionalFracSymbol_def, inner_zero_right, Complex.ofReal_zero, mul_zero,
    Complex.zero_cpow (by exact_mod_cast sub_ne_zero.mpr hα)]

private theorem complex_mul_cpow_of_pos {c : ℝ} (hc : 0 < c) (z w : ℂ) :
    ((c : ℂ) * z) ^ w = (c : ℂ) ^ w * z ^ w := by
  by_cases hz : z = 0
  · subst hz; by_cases hw : w = 0 <;> simp [hw, Complex.zero_cpow]
  · have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hc' hz), Complex.cpow_def_of_ne_zero hc',
      Complex.cpow_def_of_ne_zero hz, Complex.log_ofReal_mul hc hz, add_mul, Complex.exp_add,
      Complex.ofReal_log hc.le]

/-- Positive homogeneity of degree $\alpha - 1$ for the directional fractional symbol. -/
theorem directionalFracSymbol_smul {n : ℕ} (α : ℝ) {c : ℝ} (hc : 0 < c)
    (v ξ : EuclideanSpace ℝ (Fin n)) :
    directionalFracSymbol α v (c • ξ) = (c : ℂ) ^ (α - 1 : ℂ) * directionalFracSymbol α v ξ := by
  rw [directionalFracSymbol_def, directionalFracSymbol_def, real_inner_smul_right,
    Complex.ofReal_mul, show (2 * Real.pi : ℂ) * Complex.I * ((c : ℂ) * (⟪v, ξ⟫ : ℂ)) =
      (c : ℂ) * ((2 * Real.pi : ℂ) * Complex.I * (⟪v, ξ⟫ : ℂ)) by ring]
  exact complex_mul_cpow_of_pos hc _ _

/-- Boundary-layer stretched scaling of the directional fractional symbol for $\varepsilon > 0$. -/
theorem directionalFracSymbol_boundaryLayer_smul {n : ℕ} (α ϱ k : ℝ) {ε : ℝ} (hε : 0 < ε)
    (v ν : EuclideanSpace ℝ (Fin n)) :
    directionalFracSymbol α v ((ε ^ (-ϱ)) • (k • ν)) =
      ((ε ^ (-ϱ * (α - 1)) : ℝ) : ℂ) * directionalFracSymbol α v (k • ν) := by
  have hpos : 0 < ε ^ (-ϱ) := Real.rpow_pos_of_pos hε _
  rw [directionalFracSymbol_smul α hpos, show (α - 1 : ℂ) = ((α - 1 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow hpos.le, ← Real.rpow_mul hε.le]

private theorem complex_it_mul_cpow_symm {t α : ℝ} (h1 : 1 < α) :
    ((2 * Real.pi : ℂ) * Complex.I * (t : ℂ)) *
        ((2 * Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ (α - 1 : ℂ) +
      ((2 * Real.pi : ℂ) * Complex.I * ((-t : ℝ) : ℂ)) *
        ((2 * Real.pi : ℂ) * Complex.I * ((-t : ℝ) : ℂ)) ^ (α - 1 : ℂ) =
      2 * (Real.cos (Real.pi * α / 2) : ℂ) * (((2 * Real.pi * |t|) ^ α : ℝ) : ℂ) := by
  have hpos : ∀ s : ℝ, 0 < s →
      ((2 * Real.pi : ℂ) * Complex.I * (s : ℂ)) *
          ((2 * Real.pi : ℂ) * Complex.I * (s : ℂ)) ^ (α - 1 : ℂ) +
        ((2 * Real.pi : ℂ) * Complex.I * ((-s : ℝ) : ℂ)) *
          ((2 * Real.pi : ℂ) * Complex.I * ((-s : ℝ) : ℂ)) ^ (α - 1 : ℂ) =
        2 * (Real.cos (Real.pi * α / 2) : ℂ) * (((2 * Real.pi * s) ^ α : ℝ) : ℂ) := fun s hs ↦ by
    have hr : 0 < 2 * Real.pi * s := mul_pos (mul_pos two_pos Real.pi_pos) hs
    have hpow : ∀ {u : ℂ} (θ : ℝ), u ≠ 0 → Complex.log u = (θ : ℂ) * Complex.I →
        (((2 * Real.pi * s : ℝ) : ℂ) * u) *
            (((2 * Real.pi * s : ℝ) : ℂ) * u) ^ (α - 1 : ℂ) =
          (((2 * Real.pi * s) ^ α : ℝ) : ℂ) * Complex.exp ((θ * α : ℝ) * Complex.I) := by
      intro u θ hu hlog
      have hru : ((2 * Real.pi * s : ℝ) : ℂ) * u ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hu
      rw [Complex.cpow_sub _ _ hru, Complex.cpow_one, mul_div_cancel₀ _ hru,
        complex_mul_cpow_of_pos hr, ← Complex.ofReal_cpow hr.le, Complex.cpow_def_of_ne_zero hu,
        hlog]; congr 2; push_cast; ring
    rw [show (2 * Real.pi : ℂ) * Complex.I * (s : ℂ) = ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      show (2 * Real.pi : ℂ) * Complex.I * ((-s : ℝ) : ℂ) =
        ((2 * Real.pi * s : ℝ) : ℂ) * (-Complex.I) by push_cast; ring,
      hpow (Real.pi / 2) Complex.I_ne_zero (by simp [Complex.log, Complex.arg_I]),
      hpow (-(Real.pi / 2)) (neg_ne_zero.mpr Complex.I_ne_zero)
        (by simp [Complex.log, Complex.arg_neg_I]),
      ← mul_add, show Real.pi / 2 * α = Real.pi * α / 2 by ring,
      show -(Real.pi / 2) * α = -(Real.pi * α / 2) by ring,
      show Complex.exp ((Real.pi * α / 2 : ℝ) * Complex.I) +
          Complex.exp ((-(Real.pi * α / 2) : ℝ) * Complex.I) =
        2 * (Real.cos (Real.pi * α / 2) : ℂ) by
          rw [Complex.ofReal_cos, Complex.cos, Complex.ofReal_neg, neg_mul]; ring]
    ring
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [add_comm, abs_of_neg ht]; simpa [neg_neg] using hpos (-t) (neg_pos.mpr ht)
  · simp [Real.zero_rpow (by linarith : α ≠ 0)]
  · rw [abs_of_pos ht]; exact hpos t ht

private theorem continuous_directionalFracSymbol_left {n : ℕ} {α : ℝ} (h1 : 1 < α)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ directionalFracSymbol α v ξ) :=
  continuous_iff_continuousAt.mpr fun _ ↦
    ContinuousAt.comp (g := fun z : ℂ ↦ z ^ (α - 1 : ℂ))
      (Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by simp [mul_assoc])) (by simp [h1]))
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.inner continuous_const))).continuousAt

private theorem integrable_toSphere_of_continuous {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → E} (hf : Continuous f) :
    Integrable f (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem integral_toSphere_linearIsometryEquiv {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → E) :
    ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f (U v.1)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f v.1
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have hmp : MeasurePreserving (Subtype.map U fun x hx ↦ by simpa using hx)
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
    ⟨U.continuous.measurable.subtype_map _,
      by rw [U.map_toSphere volume, U.measurePreserving.map_eq]⟩
  simpa [Subtype.map] using hmp.integral_comp
    (U.toHomeomorph.subtype (fun x ↦ by simp)).measurableEmbedding (fun v ↦ f v.1)

/-- Positivity of $\int_{S^{n-1}} |v_0|^\alpha \, d\sigma(v)$ for $1 \le n$, $\alpha \ge 0$. -/
theorem sphereAbsCoordIntegral_pos {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 ≤ α) :
    0 < sphereAbsCoordIntegral n α := by
  have hn0 : 0 < n := hn; rw [sphereAbsCoordIntegral_def, dite_eq_left hn0]
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨0, EuclideanSpace.single ⟨0, hn0⟩ 1, fun h ↦ by
      simpa using congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp ⟨0, hn0⟩) h⟩⟩
  let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun v ↦ |v.1.ofLp ⟨0, hn0⟩| ^ α
  have hf_cont : Continuous f :=
    ((EuclideanSpace.proj (⟨0, hn0⟩ : Fin n)).continuous.comp continuous_subtype_val).abs.rpow_const
      fun _ ↦ Or.inr hα
  rw [integral_pos_iff_support_of_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) α)
    (integrable_toSphere_of_continuous hf_cont)]
  exact (isOpen_ne_fun hf_cont continuous_const).measure_pos _
    ⟨⟨EuclideanSpace.single ⟨0, hn0⟩ 1, by simp⟩, by simp [f]⟩

/-- Strict negativity of $c_{n, \alpha}$ for $1 \le n$ and $\alpha \in (1, 2)$. -/
theorem meerschaertDivergenceConst_neg {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (h1 : 1 < α) (h2 : α < 2) : meerschaertDivergenceConst n α < 0 := by
  rw [meerschaertDivergenceConst_def]
  have hpi := Real.pi_pos
  have hpos := Real.sin_pos_of_pos_of_lt_pi (by nlinarith : 0 < Real.pi * α / 2 - Real.pi / 2)
    (by nlinarith)
  rw [Real.sin_sub_pi_div_two] at hpos
  exact mul_neg_of_neg_of_pos (by linarith) (sphereAbsCoordIntegral_pos hn (by linarith))

private theorem integral_toSphere_abs_inner_rpow {n : ℕ} {α : ℝ} (h1 : 1 < α)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ∫ v, |⟪v.1, ξ⟫| ^ α ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      sphereAbsCoordIntegral n α * ‖ξ‖ ^ α := by
  by_cases hn : 0 < n
  · rw [sphereAbsCoordIntegral_def, dite_eq_left hn]
    by_cases hξ : ξ = 0
    · subst hξ; simp [Real.zero_rpow (by linarith : α ≠ 0)]
    · have hnorm : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      let u : EuclideanSpace ℝ (Fin n) := ‖ξ‖⁻¹ • ξ; let i0 : Fin n := ⟨0, hn⟩
      have hortho : Orthonormal ℝ (({i0} : Set (Fin n)).domRestrict (fun _ : Fin n ↦ u)) := by
        rw [orthonormal_iff_ite]; intro ⟨a, ha⟩ ⟨b, hb⟩
        simp only [Set.mem_singleton_iff] at ha hb; subst ha; subst hb
        simp [u, norm_smul, inv_mul_cancel₀ hnorm.ne']
      obtain ⟨b, hb⟩ := hortho.exists_orthonormalBasis_extension_of_card_eq
        (by simp [finrank_euclideanSpace])
      have hcoord : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          |⟪v.1, ξ⟫| ^ α = ‖ξ‖ ^ α * |(b.repr v.1).ofLp i0| ^ α := fun v ↦ by
        have hinner : ⟪v.1, u⟫ = (b.repr v.1).ofLp i0 := by
          rw [← hb i0 (Set.mem_singleton i0), real_inner_comm]
          exact (b.repr_apply_apply v.1 i0).symm
        conv_lhs => rw [show ξ = ‖ξ‖ • u by simp [u, smul_smul, mul_inv_cancel₀ hnorm.ne']]
        rw [real_inner_smul_right, abs_mul, abs_of_pos hnorm,
          Real.mul_rpow hnorm.le (abs_nonneg _), hinner]
      simp_rw [hcoord, integral_const_mul]
      rw [integral_toSphere_linearIsometryEquiv b.repr (fun w ↦ |w.ofLp i0| ^ α), mul_comm]
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn; subst hn0
    have hzero : (volume : Measure (EuclideanSpace ℝ (Fin 0))).toSphere = 0 := by
      rw [Measure.toSphere_eq_zero_iff_finrank, finrank_euclideanSpace_fin]
    simp [sphereAbsCoordIntegral_def, hzero]

/-- Exact divergence-to-fractional-Laplacian Fourier symbol identity for the isotropic
Meerschaert fractional gradient on $\mathbb{R}^n$:
$\sum_{j = 1}^n (2 \pi i \xi_j) \, \widehat{\nabla^{\alpha - 1}}_j(\xi) =
c_{n, \alpha} \, \sigma_{\alpha / 2}(\xi)$ where $\sigma_{\alpha/2}(\xi) = (2\pi\|\xi\|)^\alpha$
is `TauCeti.PDE.fractionalLaplacianSymbol`. -/
theorem sum_meerschaertGradSymbol_eq_fractionalLaplacianSymbol {n : ℕ} {α : ℝ}
    (h1 : 1 < α) (ξ : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin n, (2 * Real.pi * Complex.I * (ξ.ofLp j : ℂ)) * meerschaertGradSymbol n α ξ j =
      (meerschaertDivergenceConst n α : ℂ) *
        (TauCeti.PDE.fractionalLaplacianSymbol (α / 2) ξ : ℂ) := by
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  let F : EuclideanSpace ℝ (Fin n) → ℂ := fun v ↦
    ((2 * Real.pi : ℂ) * Complex.I * (⟪v, ξ⟫ : ℂ)) * directionalFracSymbol α v ξ
  have hF_cont : Continuous F :=
    (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const))).mul
      (continuous_directionalFracSymbol_left h1 ξ)
  have hlhs : ∑ j : Fin n, (2 * Real.pi * Complex.I * (ξ.ofLp j : ℂ)) *
      meerschaertGradSymbol n α ξ j = ∫ v, F v.1 ∂μ := by
    simp_rw [meerschaertGradSymbol_def, ← integral_const_mul]
    rw [← integral_finsetSum Finset.univ
      (f := fun j (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ↦
        (2 * Real.pi * Complex.I * (ξ.ofLp j : ℂ)) *
          ((v.1.ofLp j : ℂ) * directionalFracSymbol α v.1 ξ))
      fun j _ ↦ integrable_toSphere_of_continuous (continuous_const.mul
        ((Complex.continuous_ofReal.comp
          ((EuclideanSpace.proj j).continuous.comp continuous_subtype_val)).mul
          ((continuous_directionalFracSymbol_left h1 ξ).comp continuous_subtype_val)))]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    have hinner : (⟪v.1, ξ⟫ : ℂ) = ∑ j : Fin n, (ξ.ofLp j : ℂ) * (v.1.ofLp j : ℂ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct]
    simp only [F, hinner, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  have hneg_eq : ∫ v, F (-v.1) ∂μ = ∫ v, F v.1 ∂μ :=
    integral_toSphere_linearIsometryEquiv (LinearIsometryEquiv.neg ℝ) F
  have havg : (2 : ℂ) * ∫ v, F v.1 ∂μ =
      ∫ v, 2 * (Real.cos (Real.pi * α / 2) : ℂ) *
        (((2 * Real.pi * |⟪v.1, ξ⟫|) ^ α : ℝ) : ℂ) ∂μ := by
    calc (2 : ℂ) * ∫ v, F v.1 ∂μ = ∫ v, F v.1 ∂μ + ∫ v, F (-v.1) ∂μ := by rw [two_mul, hneg_eq]
      _ = ∫ v, (F v.1 + F (-v.1)) ∂μ :=
          (integral_add (integrable_toSphere_of_continuous (hF_cont.comp continuous_subtype_val))
            (integrable_toSphere_of_continuous
              ((hF_cont.comp continuous_neg).comp continuous_subtype_val))).symm
      _ = _ := integral_congr_ae (Eventually.of_forall fun v ↦ by
            simp only [F, directionalFracSymbol_def, inner_neg_left]
            exact complex_it_mul_cpow_symm h1)
  have hcancel : ∫ v, F v.1 ∂μ =
      (Real.cos (Real.pi * α / 2) : ℂ) * ∫ v, (((2 * Real.pi * |⟪v.1, ξ⟫|) ^ α : ℝ) : ℂ) ∂μ := by
    rw [integral_const_mul] at havg
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (by simpa [mul_assoc] using havg)
  rw [hlhs, hcancel]
  simp_rw [show ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (((2 * Real.pi * |⟪v.1, ξ⟫|) ^ α : ℝ) : ℂ) =
        (((2 * Real.pi) ^ α : ℝ) : ℂ) * ((|⟪v.1, ξ⟫| ^ α : ℝ) : ℂ) from fun _ ↦ by
    rw [Real.mul_rpow (mul_pos two_pos Real.pi_pos).le (abs_nonneg _), Complex.ofReal_mul],
    integral_const_mul]
  rw [integral_complex_ofReal, integral_toSphere_abs_inner_rpow h1 ξ,
    meerschaertDivergenceConst_def, TauCeti.PDE.fractionalLaplacianSymbol_apply,
    show 2 * (α / 2) = α by ring,
    Real.mul_rpow (mul_pos two_pos Real.pi_pos).le (norm_nonneg ξ)]
  push_cast; ring

end MeerschaertSymbol

/-! ### Concrete nontrivial witnesses -/

section Witnesses

/-- Concrete Gamma witness at $\alpha = 3 / 2$: $\Gamma(1 - 3 / 2) = -2 \sqrt{\pi}$. -/
theorem gamma_one_sub_three_halves : Real.Gamma (1 - (3 / 2 : ℝ)) = -2 * Real.sqrt Real.pi := by
  have hrec := Real.Gamma_add_one (by norm_num : -(1 / 2 : ℝ) ≠ 0)
  rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq] at hrec
  rw [show (1 : ℝ) - 3 / 2 = -(1 / 2) by norm_num]; linarith

/-- Concrete mean run-time witness at $\tau_0 = 1$, $\alpha = 3 / 2$. -/
theorem integral_Ioi_paretoSurvival_one_three_halves :
    ∫ τ in Set.Ioi (0 : ℝ), paretoSurvival 1 (3 / 2) τ = 2 := by
  rw [integral_Ioi_paretoSurvival zero_lt_one (by norm_num)]; norm_num

/-- Concrete renewal collision-rate witness at $\tau_0 = 1$, $\alpha = 3 / 2$, $\lambda = 0$. -/
theorem renewalRateSymbol_zero_one_three_halves : renewalRateSymbol 1 (3 / 2) 0 = 1 / 2 := by
  rw [renewalRateSymbol_zero zero_lt_one (by norm_num)]; norm_num

/-- Planar Meerschaert divergence-constant negativity witness at $n = 2$, $\alpha = 3 / 2$. -/
theorem meerschaertDivergenceConst_two_three_halves_neg :
    meerschaertDivergenceConst 2 (3 / 2) < 0 :=
  meerschaertDivergenceConst_neg (by norm_num) (by norm_num) (by norm_num)

/-- Concrete positive spherical moment witness at $n = 2$, $\alpha = 3 / 2$. -/
theorem sphereAbsCoordIntegral_two_three_halves_pos : 0 < sphereAbsCoordIntegral 2 (3 / 2) :=
  sphereAbsCoordIntegral_pos (by norm_num) (by norm_num)

/-- Sharpness of `3 / 2 < α` in `tendsto_renewalRateSymbol_expansion`: at `τ₀ = 1` and
`α = 3 / 2`, the 3-term small-`λ` remainder quotient converges to `π / 2` rather than `0`. -/
theorem tendsto_renewalRateSymbol_three_halves_remainder :
    Tendsto (fun lam : ℝ ↦
        (renewalRateSymbol 1 (3 / 2) lam -
          (((3 / 2 : ℝ) - 1) / 1 - lam / (2 - 3 / 2) -
            (1 : ℝ) ^ ((3 / 2 : ℝ) - 2) * ((3 / 2 : ℝ) - 1) ^ 2 *
              Real.Gamma (1 - 3 / 2) * lam ^ ((3 / 2 : ℝ) - 1))) / lam)
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi / 2)) := by
  have h12 : (1 : ℝ) < 3 / 2 ∧ (3 / 2 : ℝ) < 2 := by norm_num
  set L₀ : ℝ := 1 / ((3 / 2 : ℝ) - 1)
  have hquad := ((tendsto_paretoSurvivalLaplace_sub_div_rpow zero_lt_one h12.1 h12.2).pow 2).div
    ((tendsto_paretoSurvivalLaplace_zero_right zero_lt_one h12.1 h12.2).const_mul (L₀ ^ 2))
    (by norm_num [L₀] : L₀ ^ 2 * L₀ ≠ 0)
  rw [show ((1 : ℝ) ^ (3 / 2 : ℝ) * Real.Gamma (1 - 3 / 2)) ^ 2 / (L₀ ^ 2 * L₀) = Real.pi / 2 by
    simp only [L₀, Real.one_rpow, one_mul, gamma_one_sub_three_halves]
    have hsq := Real.sq_sqrt Real.pi_pos.le; ring_nf; linarith] at hquad
  have hrem := (tendsto_paretoSurvivalLaplace_expansion zero_lt_one h12.1 h12.2).div_const (L₀ ^ 2)
  rw [zero_div] at hrem; have hdiff := hquad.sub hrem; rw [sub_zero] at hdiff
  refine hdiff.congr' ?_; filter_upwards [self_mem_nhdsWithin] with lam hlam
  simpa only [Pi.div_apply, show lam ^ (2 * (3 / 2 : ℝ) - 3) = 1 by
      rw [show 2 * (3 / 2 : ℝ) - 3 = 0 by norm_num, Real.rpow_zero], mul_one] using
    renewalRateSymbol_expansion_decomp zero_lt_one h12.1 h12.2 hlam

/-- Counterexample showing `3 / 2 < α` cannot be relaxed to `3 / 2 ≤ α` in
`tendsto_renewalRateSymbol_expansion`. -/
theorem not_tendsto_renewalRateSymbol_expansion_three_halves :
    ¬ Tendsto (fun lam : ℝ ↦
        (renewalRateSymbol 1 (3 / 2) lam -
          (((3 / 2 : ℝ) - 1) / 1 - lam / (2 - 3 / 2) -
            (1 : ℝ) ^ ((3 / 2 : ℝ) - 2) * ((3 / 2 : ℝ) - 1) ^ 2 *
              Real.Gamma (1 - 3 / 2) * lam ^ ((3 / 2 : ℝ) - 1))) / lam)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := fun h ↦ by
  linarith [tendsto_nhds_unique tendsto_renewalRateSymbol_three_halves_remainder h, Real.pi_pos]

end Witnesses
end KineticTransport
