module

public import PaperLib.InformationTheory.Renyi.Divergence

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Rényi Donsker–Varadhan Variational Inequality and Hellinger–Hölder Bounds

This module develops the Atar–Chowdhary–Dupuis (2015) Rényi Donsker–Varadhan variational
theory for Rényi divergences of supercritical order $\alpha > 1$ on general measurable spaces:
the primal Hellinger–Hölder inequality, the extended exponential variational bound in
$\mathbb{R}_{\ge 0}^\infty$ together with its explicit absolute-continuity / positivity guard,
extended-logarithm forms, real moment integrability and log-moment inequalities, the exact
tilted-measure equality characterization, the bounded-measurable variational supremum formula
for $D_\alpha(\mu \Vert \nu)$, and concrete non-Dirac equality and guard-sharpness witnesses on
`Bool`.

## Main declarations

* `InformationTheory.renyiDiv_ofReal_eq_top_of_not_ac`,
  `InformationTheory.absolutelyContinuous_of_renyiDiv_ne_top`: supercritical divergence blow-up
  and absolute continuity from finite Rényi divergence of order $\alpha > 1$.
* `InformationTheory.lintegral_le_hellingerIntegral_rpow_mul_lintegral_rpow`: primal
  Hellinger–Hölder inequality for nonnegative measurable functions under $\mu \ll \nu$.
* `InformationTheory.lintegral_rpow_le_exp_renyiDiv_mul_lintegral_rpow`: exponential Rényi
  variational bound in $\mathbb{R}_{\ge 0}^\infty$ under the sharp guard
  $\mu \ll \nu \lor 0 < \int h^{\alpha/(\alpha-1)}\,d\nu$.
* `InformationTheory.ennrealLog_lintegral_le`,
  `InformationTheory.ennrealLog_lintegral_le_of_renyiDiv_ne_top`,
  `InformationTheory.ennrealLog_lintegral_le_of_pos`: extended-real `ENNReal.log` variational
  bounds avoiding `⊤ + ⊥` cancellation in `EReal`.
* `InformationTheory.integrable_of_rpow_integrable_of_renyiDiv_ne_top`,
  `InformationTheory.integral_le_exp_renyiDiv_mul_integral_rpow`,
  `InformationTheory.log_integral_rpow_le_renyiDiv`: real $L^1(\mu)$ integrability and
  positive-moment variational bounds for $\mu$ from $L^{\alpha/(\alpha-1)}(\nu)$ integrability.
* `InformationTheory.integrable_exp_of_renyiDiv_ne_top`,
  `InformationTheory.log_integral_exp_le_renyiDiv`,
  `InformationTheory.log_integral_exp_eq_renyiDiv_iff`: exponential-moment integrability,
  real Rényi Donsker–Varadhan inequality, and tilted-measure equality characterization.
* `InformationTheory.ofReal_renyiVarObj_le_renyiDiv`,
  `InformationTheory.renyiDiv_eq_iSup_log_integral_exp`: variational supremum characterization of
  $D_\alpha(\mu \Vert \nu)$ over bounded measurable functions.
* `InformationTheory.exists_bool_log_integral_exp_eq_renyiDiv`,
  `InformationTheory.exists_bool_lintegral_rpow_gt_exp_renyiDiv_mul_zero`: concrete non-Dirac
  equality witness and guard-sharpness counterexample on `Bool`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace InformationTheory

section Helpers

private lemma holderConjugate_conj {α : ℝ} (hα : 1 < α) :
    α.HolderConjugate (α / (α - 1)) :=
  (Real.holderConjugate_iff_eq_conjExponent hα).2 rfl

private lemma rpow_inv_sub_one_exp_mul_renyiDiv {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α : ℝ} (hα : 1 < α) :
    hellingerIntegral α μ ν ^ (α - 1)⁻¹ = EReal.exp (renyiDiv (ENNReal.ofReal α) μ ν : EReal) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have h0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.2 hα0).ne'
  have h1 : ENNReal.ofReal α ≠ 1 := fun h ↦
    hα.ne' (by simpa [hα0.le] using congrArg ENNReal.toReal h)
  have hexp := exp_mul_renyiDiv (μ := μ) (ν := ν) h0 h1 ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hα0.le] at hexp
  rw [← hexp, ← EReal.exp_mul, mul_assoc, EReal.mul_comm (renyiDiv (ENNReal.ofReal α) μ ν : EReal),
    ← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ (sub_pos.2 hα).ne', EReal.coe_one, one_mul]

private lemma aemeasurable_of_integrable_exp_mul {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {c : ℝ} (hc : c ≠ 0) {g : Ω → ℝ}
    (hInt : Integrable (fun x ↦ Real.exp (c * g x)) ν) :
    AEMeasurable g ν := by
  have hmeas : AEMeasurable (fun x ↦ Real.log (Real.exp (c * g x))) ν :=
    Real.measurable_log.comp_aemeasurable hInt.aestronglyMeasurable.aemeasurable
  refine (hmeas.const_mul c⁻¹).congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [Real.log_exp]
  simp [hc]

private lemma integrable_exp_inv_sub_one_of_integrable_exp_div {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsFiniteMeasure ν] {α : ℝ} (hα : 1 < α) {g : Ω → ℝ}
    (hg : AEMeasurable g ν) (hInt : Integrable (fun x ↦ Real.exp ((α / (α - 1)) * g x)) ν) :
    Integrable (fun x ↦ Real.exp ((α - 1)⁻¹ * g x)) ν := by
  have hsub : 0 < α - 1 := sub_pos.2 hα
  refine (Integrable.add (integrable_const (1 : ℝ)) hInt).mono'
    ((hg.const_mul _).exp.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  set u := Real.exp ((α - 1)⁻¹ * g x)
  have hu_pow : u ^ α = Real.exp ((α / (α - 1)) * g x) := by
    dsimp [u]
    rw [← Real.exp_mul]
    congr 1
    field_simp [hsub.ne']
  rcases le_or_gt u 1 with hu1 | hu1
  · exact hu1.trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  · have hle : u ≤ u ^ α := by
      simpa using Real.rpow_le_rpow_of_exponent_le hu1.le hα.le
    rw [hu_pow] at hle
    exact hle.trans (le_add_of_nonneg_left zero_le_one)

end Helpers

/-! ### Supercritical absolute continuity, primal Hellinger–Hölder, and exponential bounds -/

section PrimalAndExponentialBounds

variable {Ω : Type*} [MeasurableSpace Ω]

/-- For order $\alpha > 1$, failure of absolute continuity $\mu \not\ll \nu$ forces
$D_\alpha(\mu \Vert \nu) = \infty$. -/
theorem renyiDiv_ofReal_eq_top_of_not_ac {μ ν : Measure Ω} {α : ℝ} (hα : 1 < α)
    (hμν : ¬ μ ≪ ν) :
    renyiDiv (ENNReal.ofReal α) μ ν = ∞ := by
  rw [renyiDiv_ofReal (zero_lt_one.trans hα) hα.ne', hellingerIntegral_of_one_lt_of_not_ac hα hμν,
    ENNReal.log_top, EReal.coe_mul_top_of_pos (inv_pos.2 (sub_pos.2 hα)), EReal.toENNReal_top]

/-- Finiteness of supercritical Rényi divergence $D_\alpha(\mu \Vert \nu) \neq \infty$
($\alpha > 1$) implies absolute continuity $\mu \ll \nu$. -/
theorem absolutelyContinuous_of_renyiDiv_ne_top {μ ν : Measure Ω} {α : ℝ} (hα : 1 < α)
    (hD : renyiDiv (ENNReal.ofReal α) μ ν ≠ ∞) : μ ≪ ν := by
  by_contra hnot
  exact hD (renyiDiv_ofReal_eq_top_of_not_ac hα hnot)

/-- **Primal Hellinger–Hölder inequality**: for measures $\mu \ll \nu$ with Lebesgue
decomposition, order $\alpha > 1$, and any $\nu$-a.e. measurable $h : \Omega \to [0, \infty]$,
$\int h \, d\mu \le H_\alpha(\mu \Vert \nu)^{1/\alpha}
(\int h^{\alpha/(\alpha-1)} \, d\nu)^{(\alpha-1)/\alpha}$. -/
theorem lintegral_le_hellingerIntegral_rpow_mul_lintegral_rpow
    {μ ν : Measure Ω} [μ.HaveLebesgueDecomposition ν]
    {α : ℝ} (hα : 1 < α) (hμν : μ ≪ ν)
    {h : Ω → ℝ≥0∞} (hh : AEMeasurable h ν) :
    ∫⁻ x, h x ∂μ ≤
      hellingerIntegral α μ ν ^ (1 / α) *
        (∫⁻ x, h x ^ (α / (α - 1)) ∂ν) ^ ((α - 1) / α) := by
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq ν (holderConjugate_conj hα)
    (Measure.measurable_rnDeriv μ ν).aemeasurable hh
  simp only [Pi.mul_apply] at hholder
  rw [lintegral_rnDeriv_mul hμν hh, ← hellingerIntegral_of_one_lt_of_ac hα hμν,
    one_div_div] at hholder
  exact hholder

/-- **Exponential Rényi variational bound in $\mathbb{R}_{\ge 0}^\infty$**: for probability
measures $\mu, \nu$, order $\alpha > 1$, and $\nu$-a.e. measurable $h : \Omega \to [0, \infty]$
satisfying $\mu \ll \nu \lor 0 < \int h^{\alpha/(\alpha-1)}\,d\nu$,
$(\int h \, d\mu)^{\alpha/(\alpha-1)} \le
\exp(D_\alpha(\mu \Vert \nu)) \int h^{\alpha/(\alpha-1)} \, d\nu$. -/
theorem lintegral_rpow_le_exp_renyiDiv_mul_lintegral_rpow
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α : ℝ} (hα : 1 < α) {h : Ω → ℝ≥0∞} (hh : AEMeasurable h ν)
    (hguard : μ ≪ ν ∨ 0 < ∫⁻ x, h x ^ (α / (α - 1)) ∂ν) :
    (∫⁻ x, h x ∂μ) ^ (α / (α - 1)) ≤
      EReal.exp (renyiDiv (ENNReal.ofReal α) μ ν : EReal) *
        ∫⁻ x, h x ^ (α / (α - 1)) ∂ν := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hsub : 0 < α - 1 := sub_pos.2 hα
  have hq : 0 < α / (α - 1) := div_pos hα0 hsub
  by_cases hμν : μ ≪ ν
  · have hprimal := lintegral_le_hellingerIntegral_rpow_mul_lintegral_rpow hα hμν hh
    have hrpow := ENNReal.rpow_le_rpow hprimal hq.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show (1 / α) * (α / (α - 1)) = (α - 1)⁻¹ by field_simp [hα0.ne', hsub.ne'],
      show ((α - 1) / α) * (α / (α - 1)) = 1 by field_simp [hα0.ne', hsub.ne'],
      ENNReal.rpow_one, rpow_inv_sub_one_exp_mul_renyiDiv hα] at hrpow
    exact hrpow
  · have hpos : 0 < ∫⁻ x, h x ^ (α / (α - 1)) ∂ν := hguard.resolve_left hμν
    rw [renyiDiv_ofReal_eq_top_of_not_ac hα hμν, EReal.coe_ennreal_top, EReal.exp_top,
      ENNReal.top_mul hpos.ne']
    exact le_top

/-- **Extended-logarithm Rényi variational bound**: for probability measures $\mu, \nu$,
order $\alpha > 1$, and $\nu$-a.e. measurable $h : \Omega \to [0, \infty]$ satisfying
$D_\alpha(\mu \Vert \nu) \ne \infty \lor 0 < \int h^{\alpha/(\alpha-1)}\,d\nu$ (avoiding
$\top + \bot = \bot$ in `EReal`),
$\log \int h \, d\mu \le \frac{\alpha - 1}{\alpha}
(D_\alpha(\mu \Vert \nu) + \log \int h^{\alpha/(\alpha-1)} \, d\nu)$. -/
theorem ennrealLog_lintegral_le
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α : ℝ} (hα : 1 < α) {h : Ω → ℝ≥0∞} (hh : AEMeasurable h ν)
    (hguard : renyiDiv (ENNReal.ofReal α) μ ν ≠ ∞ ∨
      0 < ∫⁻ x, h x ^ (α / (α - 1)) ∂ν) :
    ENNReal.log (∫⁻ x, h x ∂μ) ≤
      (((α - 1) / α : ℝ) : EReal) *
        ((renyiDiv (ENNReal.ofReal α) μ ν : EReal) +
          ENNReal.log (∫⁻ x, h x ^ (α / (α - 1)) ∂ν)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hsub : 0 < α - 1 := sub_pos.2 hα
  have hc : 0 ≤ (α - 1) / α := (div_pos hsub hα0).le
  have hlog := ENNReal.log_monotone
    (lintegral_rpow_le_exp_renyiDiv_mul_lintegral_rpow hα hh
      (hguard.imp (absolutelyContinuous_of_renyiDiv_ne_top hα) id))
  rw [ENNReal.log_rpow, ENNReal.log_mul_add, EReal.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (EReal.coe_nonneg.2 hc)
  rwa [← mul_assoc, ← EReal.coe_mul,
    show ((α - 1) / α) * (α / (α - 1)) = 1 by field_simp [hα0.ne', hsub.ne'],
    EReal.coe_one, one_mul] at hmul

/-- Extended-logarithm Rényi variational bound assuming finite divergence
$D_\alpha(\mu \Vert \nu) \ne \infty$ ($\alpha > 1$). -/
theorem ennrealLog_lintegral_le_of_renyiDiv_ne_top
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α : ℝ} (hα : 1 < α) {h : Ω → ℝ≥0∞} (hh : AEMeasurable h ν)
    (hD : renyiDiv (ENNReal.ofReal α) μ ν ≠ ∞) :
    ENNReal.log (∫⁻ x, h x ∂μ) ≤
      (((α - 1) / α : ℝ) : EReal) *
        ((renyiDiv (ENNReal.ofReal α) μ ν : EReal) +
          ENNReal.log (∫⁻ x, h x ^ (α / (α - 1)) ∂ν)) :=
  ennrealLog_lintegral_le hα hh (Or.inl hD)

/-- Extended-logarithm Rényi variational bound assuming
$0 < \int h^{\alpha/(\alpha-1)} \, d\nu$ ($\alpha > 1$). -/
theorem ennrealLog_lintegral_le_of_pos
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α : ℝ} (hα : 1 < α) {h : Ω → ℝ≥0∞} (hh : AEMeasurable h ν)
    (hpos : 0 < ∫⁻ x, h x ^ (α / (α - 1)) ∂ν) :
    ENNReal.log (∫⁻ x, h x ∂μ) ≤
      (((α - 1) / α : ℝ) : EReal) *
        ((renyiDiv (ENNReal.ofReal α) μ ν : EReal) +
          ENNReal.log (∫⁻ x, h x ^ (α / (α - 1)) ∂ν)) :=
  ennrealLog_lintegral_le hα hh (Or.inr hpos)

end PrimalAndExponentialBounds

/-! ### Real moments, Donsker–Varadhan inequality, equality, and variational formula -/

section RealMomentsAndDonskerVaradhan

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma lintegral_ofReal_rpow_eq {ν : Measure Ω} {f : Ω → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (hf0 : ∀ᵐ x ∂ν, 0 ≤ f x) (hInt : Integrable (fun x ↦ f x ^ q) ν) :
    ∫⁻ x, ENNReal.ofReal (f x) ^ q ∂ν = ENNReal.ofReal (∫ x, f x ^ q ∂ν) := by
  have hae : (fun x ↦ ENNReal.ofReal (f x) ^ q) =ᵐ[ν] fun x ↦ ENNReal.ofReal (f x ^ q) :=
    hf0.mono fun _ hx ↦ ENNReal.ofReal_rpow_of_nonneg hx hq
  rw [lintegral_congr_ae hae,
    ← ofReal_integral_eq_lintegral_ofReal hInt (hf0.mono fun _ hx ↦ Real.rpow_nonneg hx q)]

private lemma exp_renyiDiv_ofReal_eq_ofReal {μ ν : Measure Ω} {α : ℝ}
    (hD : renyiDiv (ENNReal.ofReal α) μ ν ≠ ∞) :
    EReal.exp (renyiDiv (ENNReal.ofReal α) μ ν : EReal) =
      ENNReal.ofReal (Real.exp (renyiDiv (ENNReal.ofReal α) μ ν).toReal) := by
  nth_rw 1 [← ENNReal.ofReal_toReal hD]
  rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg, EReal.exp_coe]

/-- **Integrability transfer under finite supercritical Rényi divergence**: if $\mu, \nu$ are
probability measures with $D_\alpha(\mu \Vert \nu) \neq \infty$ ($\alpha > 1$), and
$f : \Omega \to \mathbb{R}$ is $\nu$-a.e. nonnegative and measurable with
$f^{\alpha/(\alpha-1)} \in L^1(\nu)$, then $f \in L^1(\mu)$. -/
theorem integrable_of_rpow_integrable_of_renyiDiv_ne_top
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α : ℝ} (hα : 1 < α)
    (hD : renyiDiv (ENNReal.ofReal α) μ ν ≠ ∞)
    {f : Ω → ℝ} (hf : AEMeasurable f ν) (hf0 : ∀ᵐ x ∂ν, 0 ≤ f x)
    (hInt : Integrable (fun x ↦ f x ^ (α / (α - 1))) ν) :
    Integrable f μ := by
  have hμν : μ ≪ ν := absolutelyContinuous_of_renyiDiv_ne_top hα hD
  have hq : 0 < α / (α - 1) := div_pos (zero_lt_one.trans hα) (sub_pos.2 hα)
  rw [← lintegral_ofReal_ne_top_iff_integrable (hf.mono_ac hμν).aestronglyMeasurable
    (hμν.ae_le hf0)]
  have hbound := lintegral_rpow_le_exp_renyiDiv_mul_lintegral_rpow hα hf.ennreal_ofReal
    (Or.inl hμν)
  have hexp_ne_top : EReal.exp (renyiDiv (ENNReal.ofReal α) μ ν : EReal) ≠ ∞ := by
    simp [hD]
  have hrhs_lt : EReal.exp (renyiDiv (ENNReal.ofReal α) μ ν : EReal) *
      ∫⁻ x, ENNReal.ofReal (f x) ^ (α / (α - 1)) ∂ν < ∞ := by
    rw [lintegral_ofReal_rpow_eq hq.le hf0 hInt]
    exact ENNReal.mul_lt_top hexp_ne_top.lt_top ENNReal.ofReal_lt_top
  intro htop
  have hbot : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ^ (α / (α - 1)) = ∞ := by
    rw [htop, ENNReal.top_rpow_of_pos hq]
  exact (hbound.trans_lt hrhs_lt).ne hbot

/-- **Real positive-moment Rényi variational bound**: for probability measures $\mu, \nu$ with
$D_\alpha(\mu \Vert \nu) \neq \infty$ ($\alpha > 1$) and $\nu$-a.e. nonnegative measurable
$f : \Omega \to \mathbb{R}$ with $f^{\alpha/(\alpha-1)} \in L^1(\nu)$,
$\int f \, d\mu \le \exp\bigl(\frac{\alpha - 1}{\alpha} D_\alpha(\mu \Vert \nu)\bigr)
(\int f^{\alpha/(\alpha-1)} \, d\nu)^{(\alpha - 1)/\alpha}$. -/
theorem integral_le_exp_renyiDiv_mul_integral_rpow
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α : ℝ} (hα : 1 < α)
    (hD : renyiDiv (ENNReal.ofReal α) μ ν ≠ ∞)
    {f : Ω → ℝ} (hf : AEMeasurable f ν) (hf0 : ∀ᵐ x ∂ν, 0 ≤ f x)
    (hInt : Integrable (fun x ↦ f x ^ (α / (α - 1))) ν) :
    ∫ x, f x ∂μ ≤
      Real.exp (((α - 1) / α) * (renyiDiv (ENNReal.ofReal α) μ ν).toReal) *
        (∫ x, f x ^ (α / (α - 1)) ∂ν) ^ ((α - 1) / α) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hsub : 0 < α - 1 := sub_pos.2 hα
  have hq : 0 < α / (α - 1) := div_pos hα0 hsub
  have hc : 0 < (α - 1) / α := div_pos hsub hα0
  have hμν : μ ≪ ν := absolutelyContinuous_of_renyiDiv_ne_top hα hD
  have hf_int : Integrable f μ :=
    integrable_of_rpow_integrable_of_renyiDiv_ne_top hα hD hf hf0 hInt
  have hpow := ENNReal.rpow_le_rpow
    (lintegral_rpow_le_exp_renyiDiv_mul_lintegral_rpow hα hf.ennreal_ofReal (Or.inl hμν)) hc.le
  rw [← ENNReal.rpow_mul,
    show (α / (α - 1)) * ((α - 1) / α) = 1 by field_simp [hα0.ne', hsub.ne'],
    ENNReal.rpow_one, ENNReal.mul_rpow_of_nonneg _ _ hc.le,
    ← ofReal_integral_eq_lintegral_ofReal hf_int (hμν.ae_le hf0),
    lintegral_ofReal_rpow_eq hq.le hf0 hInt, exp_renyiDiv_ofReal_eq_ofReal hD] at hpow
  have hI_nonneg : 0 ≤ ∫ x, f x ^ (α / (α - 1)) ∂ν :=
    integral_nonneg_of_ae (hf0.mono fun _ hx ↦ Real.rpow_nonneg hx _)
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hc.le,
    ← Real.exp_mul, mul_comm _ ((α - 1) / α),
    ENNReal.ofReal_rpow_of_nonneg hI_nonneg hc.le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hpow
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le
    (Real.rpow_nonneg hI_nonneg _))).1 hpow

/-- **Logarithmic positive-moment Rényi variational bound**: under the hypotheses of
`integral_le_exp_renyiDiv_mul_integral_rpow` together with $0 < \int f \, d\mu$,
$\log \int f \, d\mu \le \frac{\alpha - 1}{\alpha}
\bigl(D_\alpha(\mu \Vert \nu) + \log \int f^{\alpha/(\alpha-1)} \, d\nu\bigr)$. -/
theorem log_integral_rpow_le_renyiDiv
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α : ℝ} (hα : 1 < α)
    (hD : renyiDiv (ENNReal.ofReal α) μ ν ≠ ∞)
    {f : Ω → ℝ} (hf : AEMeasurable f ν) (hf0 : ∀ᵐ x ∂ν, 0 ≤ f x)
    (hInt : Integrable (fun x ↦ f x ^ (α / (α - 1))) ν)
    (hpos : 0 < ∫ x, f x ∂μ) :
    Real.log (∫ x, f x ∂μ) ≤
      ((α - 1) / α) *
        ((renyiDiv (ENNReal.ofReal α) μ ν).toReal +
          Real.log (∫ x, f x ^ (α / (α - 1)) ∂ν)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hsub : 0 < α - 1 := sub_pos.2 hα
  have hc : 0 < (α - 1) / α := div_pos hsub hα0
  have hle := integral_le_exp_renyiDiv_mul_integral_rpow hα hD hf hf0 hInt
  have hI_nonneg : 0 ≤ ∫ x, f x ^ (α / (α - 1)) ∂ν :=
    integral_nonneg_of_ae (hf0.mono fun _ hx ↦ Real.rpow_nonneg hx _)
  have hI_pos : 0 < ∫ x, f x ^ (α / (α - 1)) ∂ν := by
    rcases hI_nonneg.eq_or_lt with h0 | hlt
    · rw [← h0, Real.zero_rpow hc.ne', mul_zero] at hle
      exact absurd (hpos.trans_le hle) (lt_irrefl 0)
    · exact hlt
  have hlog := Real.log_le_log hpos hle
  rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hI_pos _).ne',
    Real.log_exp, Real.log_rpow hI_pos] at hlog
  linarith

/-- **Exponential-moment integrability under finite Rényi divergence**: if $\mu, \nu$ are
probability measures with $D_\alpha(\mu \Vert \nu) \neq \infty$ ($\alpha > 1$) and
$\exp\bigl(\frac{\alpha}{\alpha-1} g\bigr) \in L^1(\nu)$, then $\exp(g) \in L^1(\mu)$. -/
theorem integrable_exp_of_renyiDiv_ne_top
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α : ℝ} (hα : 1 < α)
    (hD : renyiDiv (ENNReal.ofReal α) μ ν ≠ ∞)
    {g : Ω → ℝ}
    (hInt : Integrable (fun x ↦ Real.exp ((α / (α - 1)) * g x)) ν) :
    Integrable (fun x ↦ Real.exp (g x)) μ := by
  have hq : α / (α - 1) ≠ 0 := (div_pos (zero_lt_one.trans hα) (sub_pos.2 hα)).ne'
  have hg : AEMeasurable g ν := aemeasurable_of_integrable_exp_mul hq hInt
  have hInt' : Integrable (fun x ↦ (Real.exp (g x)) ^ (α / (α - 1))) ν := by
    simpa only [← Real.exp_mul, mul_comm (g _)] using hInt
  exact integrable_of_rpow_integrable_of_renyiDiv_ne_top hα hD hg.exp
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hInt'

/-- **Atar–Chowdhary–Dupuis Rényi Donsker–Varadhan inequality**: for probability measures
$\mu, \nu$ with $D_\alpha(\mu \Vert \nu) \neq \infty$ ($\alpha > 1$) and
$\exp\bigl(\frac{\alpha}{\alpha-1} g\bigr) \in L^1(\nu)$,
$\log \int \exp(g) \, d\mu \le \frac{\alpha - 1}{\alpha}
\bigl(D_\alpha(\mu \Vert \nu) + \log \int \exp(\frac{\alpha}{\alpha-1} g) \, d\nu\bigr)$. -/
theorem log_integral_exp_le_renyiDiv
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α : ℝ} (hα : 1 < α)
    (hD : renyiDiv (ENNReal.ofReal α) μ ν ≠ ∞)
    {g : Ω → ℝ}
    (hInt : Integrable (fun x ↦ Real.exp ((α / (α - 1)) * g x)) ν) :
    Real.log (∫ x, Real.exp (g x) ∂μ) ≤
      ((α - 1) / α) *
        ((renyiDiv (ENNReal.ofReal α) μ ν).toReal +
          Real.log (∫ x, Real.exp ((α / (α - 1)) * g x) ∂ν)) := by
  have hq : α / (α - 1) ≠ 0 := (div_pos (zero_lt_one.trans hα) (sub_pos.2 hα)).ne'
  have hg : AEMeasurable g ν := aemeasurable_of_integrable_exp_mul hq hInt
  have hInt' : Integrable (fun x ↦ (Real.exp (g x)) ^ (α / (α - 1))) ν := by
    simpa only [← Real.exp_mul, mul_comm (g _)] using hInt
  have hpos : 0 < ∫ x, Real.exp (g x) ∂μ :=
    integral_exp_pos (integrable_exp_of_renyiDiv_ne_top hα hD hInt)
  simpa only [← Real.exp_mul, mul_comm (g _)] using
    log_integral_rpow_le_renyiDiv hα hD hg.exp (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hInt' hpos

private lemma hellinger_holder_eq_tilted_iff
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α : ℝ} (hα : 1 < α) (hμν : μ ≪ ν)
    (hH0 : hellingerIntegral α μ ν ≠ 0) (hH_top : hellingerIntegral α μ ν ≠ ∞)
    {g : Ω → ℝ} (hg : AEMeasurable g ν)
    (hf_int : Integrable (fun x ↦ Real.exp ((α - 1)⁻¹ * g x)) ν)
    {h : Ω → ℝ≥0∞} (hh_def : h = fun x ↦ ENNReal.ofReal (Real.exp (g x)))
    (hh : AEMeasurable h ν) :
    (hellingerIntegral α μ ν)⁻¹ • μ.rnDeriv ν ^ α =ᵐ[ν]
      (∫⁻ x, h x ^ (α / (α - 1)) ∂ν)⁻¹ • h ^ (α / (α - 1)) ↔
      μ = ν.tilted (fun x ↦ (α - 1)⁻¹ * g x) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hsub : 0 < α - 1 := sub_pos.2 hα
  have hq : 0 < α / (α - 1) := div_pos hα0 hsub
  have hH_int : ∫⁻ x, μ.rnDeriv ν x ^ α ∂ν = hellingerIntegral α μ ν :=
    (hellingerIntegral_of_one_lt_of_ac hα hμν).symm
  have hZ_pos : 0 < ∫ x, Real.exp ((α - 1)⁻¹ * g x) ∂ν := integral_exp_pos hf_int
  set Zf := ∫ x, Real.exp ((α - 1)⁻¹ * g x) ∂ν
  have htilted_iff : (μ = ν.tilted fun x ↦ (α - 1)⁻¹ * g x) ↔
      μ.rnDeriv ν =ᵐ[ν] fun x ↦ ENNReal.ofReal (Real.exp ((α - 1)⁻¹ * g x) / Zf) := by
    have hwd : ν.tilted (fun x ↦ (α - 1)⁻¹ * g x) =
        ν.withDensity (fun x ↦ ENNReal.ofReal (Real.exp ((α - 1)⁻¹ * g x) / Zf)) := rfl
    rw [hwd]
    refine ⟨fun hEq ↦ ?_, fun hae ↦ ?_⟩
    · rw [hEq]
      exact Measure.rnDeriv_withDensity₀ ν (((hg.const_mul _).exp.div_const _).ennreal_ofReal)
    · rw [← Measure.withDensity_rnDeriv_eq μ ν hμν]
      exact withDensity_congr_ae hae
  rw [htilted_iff]
  refine ⟨fun hae ↦ ?_, fun hae ↦ ?_⟩
  · have hrn : ∀ᵐ x ∂ν, μ.rnDeriv ν x =
        (hellingerIntegral α μ ν ^ (1 / α) * (∫⁻ z, h z ^ (α / (α - 1)) ∂ν)⁻¹ ^ (1 / α)) *
          ENNReal.ofReal (Real.exp ((α - 1)⁻¹ * g x)) := by
      filter_upwards [hae] with x hx
      have hpow_x := congrArg (fun t : ℝ≥0∞ ↦ t ^ (1 / α)) hx
      dsimp only [Pi.smul_apply, smul_eq_mul, Pi.pow_apply] at hpow_x
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        show α * (1 / α) = 1 by field_simp [hα0.ne'], ENNReal.rpow_one,
        ← ENNReal.rpow_mul] at hpow_x
      have hconst := congrArg (fun t : ℝ≥0∞ ↦ hellingerIntegral α μ ν ^ (1 / α) * t) hpow_x
      have hcancel : hellingerIntegral α μ ν ^ (1 / α) *
          (hellingerIntegral α μ ν)⁻¹ ^ (1 / α) = 1 := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_inv_cancel hH0 hH_top, ENNReal.one_rpow]
      have hg_x : h x ^ (α / (α - 1) * (1 / α)) =
          ENNReal.ofReal (Real.exp ((α - 1)⁻¹ * g x)) := by
        rw [hh_def, show (α / (α - 1)) * (1 / α) = (α - 1)⁻¹ by field_simp [hα0.ne', hsub.ne'],
          ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (inv_nonneg.2 hsub.le),
          ← Real.exp_mul, mul_comm (g x)]
      rw [← mul_assoc, hcancel, one_mul, hg_x] at hconst
      simpa only [mul_assoc] using hconst
    set C : ℝ≥0∞ := hellingerIntegral α μ ν ^ (1 / α) *
      (∫⁻ z, h z ^ (α / (α - 1)) ∂ν)⁻¹ ^ (1 / α)
    have hC_int : C * ENNReal.ofReal Zf = 1 := by
      have h1 : ∫⁻ x, μ.rnDeriv ν x ∂ν = 1 := by
        rw [Measure.lintegral_rnDeriv hμν, measure_univ]
      rw [lintegral_congr_ae hrn, lintegral_const_mul'' _ ((hg.const_mul _).exp.ennreal_ofReal),
        ← ofReal_integral_eq_lintegral_ofReal hf_int
          (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)] at h1
      dsimp [Zf]
      exact h1
    have hC_eq : C = (ENNReal.ofReal Zf)⁻¹ := ENNReal.eq_inv_of_mul_eq_one_left hC_int
    filter_upwards [hrn] with x hx
    rw [hx, hC_eq, ENNReal.ofReal_div_of_pos hZ_pos, mul_comm, div_eq_mul_inv]
  · have hh_pow : ∀ x, ENNReal.ofReal (Real.exp ((α - 1)⁻¹ * g x)) ^ α = h x ^ (α / (α - 1)) := by
      intro x
      rw [hh_def, ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hα0.le,
        ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hq.le, ← Real.exp_mul, ← Real.exp_mul]
      congr 2
      field_simp [hsub.ne']
    have hH_eq : hellingerIntegral α μ ν =
        (ENNReal.ofReal Zf)⁻¹ ^ α * ∫⁻ x, h x ^ (α / (α - 1)) ∂ν := by
      rw [← hH_int]
      have hae_pow : (fun x ↦ μ.rnDeriv ν x ^ α) =ᵐ[ν]
          fun x ↦ (ENNReal.ofReal Zf)⁻¹ ^ α * h x ^ (α / (α - 1)) := by
        filter_upwards [hae] with x hx
        rw [hx, div_eq_mul_inv, ENNReal.ofReal_mul (Real.exp_pos _).le,
          ENNReal.ofReal_inv_of_pos hZ_pos, mul_comm,
          ENNReal.mul_rpow_of_nonneg _ _ hα0.le, hh_pow]
      rw [lintegral_congr_ae hae_pow, lintegral_const_mul'' _ (hh.pow_const _)]
    have hZf_ne0 : (ENNReal.ofReal Zf)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top
    have hZf_top : (ENNReal.ofReal Zf)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (by simp [hZ_pos])
    have hZf_pow_ne0 : (ENNReal.ofReal Zf)⁻¹ ^ α ≠ 0 :=
      (ENNReal.rpow_pos (pos_iff_ne_zero.2 hZf_ne0) hZf_top).ne'
    have hZf_pow_ne_top : (ENNReal.ofReal Zf)⁻¹ ^ α ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg hα0.le hZf_top
    filter_upwards [hae] with x hx
    dsimp only [Pi.smul_apply, smul_eq_mul, Pi.pow_apply]
    rw [hx, div_eq_mul_inv, ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_inv_of_pos hZ_pos, mul_comm, ENNReal.mul_rpow_of_nonneg _ _ hα0.le,
      hH_eq, ENNReal.mul_inv (Or.inl hZf_pow_ne0) (Or.inl hZf_pow_ne_top),
      mul_assoc (ENNReal.ofReal (Real.exp ((α - 1)⁻¹ * g x)) ^ α),
      ← mul_assoc ((ENNReal.ofReal Zf)⁻¹ ^ α),
      ENNReal.mul_inv_cancel hZf_pow_ne0 hZf_pow_ne_top, one_mul, mul_comm (∫⁻ _, _ ∂ν)⁻¹,
      hh_pow]

/-- **Tilted-measure equality characterization of the Rényi Donsker–Varadhan inequality**: under
$D_\alpha(\mu \Vert \nu) \neq \infty$ ($\alpha > 1$) and
$\exp\bigl(\frac{\alpha}{\alpha-1} g\bigr) \in L^1(\nu)$, equality holds in
`log_integral_exp_le_renyiDiv` if and only if $\mu$ equals the exponentially tilted measure
$\nu.\mathrm{tilted}((\alpha - 1)^{-1} g)$. -/
theorem log_integral_exp_eq_renyiDiv_iff
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α : ℝ} (hα : 1 < α)
    (hD : renyiDiv (ENNReal.ofReal α) μ ν ≠ ∞)
    {g : Ω → ℝ}
    (hInt : Integrable (fun x ↦ Real.exp ((α / (α - 1)) * g x)) ν) :
    Real.log (∫ x, Real.exp (g x) ∂μ) =
      ((α - 1) / α) *
        ((renyiDiv (ENNReal.ofReal α) μ ν).toReal +
          Real.log (∫ x, Real.exp ((α / (α - 1)) * g x) ∂ν)) ↔
      μ = ν.tilted (fun x ↦ (α - 1)⁻¹ * g x) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hsub : 0 < α - 1 := sub_pos.2 hα
  have hq : 0 < α / (α - 1) := div_pos hα0 hsub
  have hc : 0 < (α - 1) / α := div_pos hsub hα0
  have hμν : μ ≪ ν := absolutelyContinuous_of_renyiDiv_ne_top hα hD
  have hg : AEMeasurable g ν := aemeasurable_of_integrable_exp_mul hq.ne' hInt
  have hf_int : Integrable (fun x ↦ Real.exp ((α - 1)⁻¹ * g x)) ν :=
    integrable_exp_inv_sub_one_of_integrable_exp_div hα hg hInt
  have hexp_μ : Integrable (fun x ↦ Real.exp (g x)) μ :=
    integrable_exp_of_renyiDiv_ne_top hα hD hInt
  have hH0 : hellingerIntegral α μ ν ≠ 0 := (zero_lt_one.trans_le (one_le_hellingerIntegral hα)).ne'
  have hH_top : hellingerIntegral α μ ν ≠ ∞ := by
    intro htop
    have hrpow := rpow_inv_sub_one_exp_mul_renyiDiv (μ := μ) (ν := ν) hα
    rw [htop, ENNReal.top_rpow_of_pos (inv_pos.2 hsub)] at hrpow
    exact (by simp [hD] : EReal.exp (renyiDiv (ENNReal.ofReal α) μ ν : EReal) ≠ ∞) hrpow.symm
  let h : Ω → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (g x))
  have hh : AEMeasurable h ν := hg.exp.ennreal_ofReal
  have hI_eq : ∫⁻ x, h x ^ (α / (α - 1)) ∂ν =
      ENNReal.ofReal (∫ x, Real.exp ((α / (α - 1)) * g x) ∂ν) := by
    have hcongr : (fun x ↦ h x ^ (α / (α - 1))) =
        fun x ↦ ENNReal.ofReal (Real.exp ((α / (α - 1)) * g x)) := by
      ext x
      dsimp [h]
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hq.le, ← Real.exp_mul, mul_comm (g x)]
    rw [hcongr,
      ← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  have hJq_pos : 0 < ∫ x, Real.exp ((α / (α - 1)) * g x) ∂ν := integral_exp_pos hInt
  have hI0 : ∫⁻ x, h x ^ (α / (α - 1)) ∂ν ≠ 0 := by
    rw [hI_eq, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact hJq_pos
  have hI_top : ∫⁻ x, h x ^ (α / (α - 1)) ∂ν ≠ ∞ := by
    rw [hI_eq]
    exact ENNReal.ofReal_ne_top
  have hH_int : ∫⁻ x, μ.rnDeriv ν x ^ α ∂ν = hellingerIntegral α μ ν :=
    (hellingerIntegral_of_one_lt_of_ac hα hμν).symm
  have hholder_iff := ENNReal.lintegral_mul_eq_Lp_mul_Lq_iff_of_ne_zero_of_ne_top
    (holderConjugate_conj hα) (Measure.measurable_rnDeriv μ ν).aemeasurable hh
    (hH_int ▸ hH_top) hI_top (hH_int ▸ hH0) hI0
  have heq_iff : (Real.log (∫ x, Real.exp (g x) ∂μ) =
      ((α - 1) / α) * ((renyiDiv (ENNReal.ofReal α) μ ν).toReal +
        Real.log (∫ x, Real.exp ((α / (α - 1)) * g x) ∂ν))) ↔
      ∫⁻ x, (μ.rnDeriv ν * h) x ∂ν =
        (∫⁻ x, μ.rnDeriv ν x ^ α ∂ν) ^ (1 / α) *
          (∫⁻ x, h x ^ (α / (α - 1)) ∂ν) ^ (1 / (α / (α - 1))) := by
    rw [← Real.exp_eq_exp, ← ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le (Real.exp_pos _).le]
    have hlhs : ENNReal.ofReal (Real.exp (Real.log (∫ x, Real.exp (g x) ∂μ))) =
        ∫⁻ x, (μ.rnDeriv ν * h) x ∂ν := by
      rw [Real.exp_log (integral_exp_pos hexp_μ),
        ofReal_integral_eq_lintegral_ofReal hexp_μ (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      exact (lintegral_rnDeriv_mul hμν hh).symm
    have hrhs : ENNReal.ofReal (Real.exp (((α - 1) / α) *
          ((renyiDiv (ENNReal.ofReal α) μ ν).toReal +
            Real.log (∫ x, Real.exp ((α / (α - 1)) * g x) ∂ν)))) =
        (∫⁻ x, μ.rnDeriv ν x ^ α ∂ν) ^ (1 / α) *
          (∫⁻ x, h x ^ (α / (α - 1)) ∂ν) ^ (1 / (α / (α - 1))) := by
      have hmul_sum : ((α - 1) / α) * ((renyiDiv (ENNReal.ofReal α) μ ν).toReal +
            Real.log (∫ x, Real.exp ((α / (α - 1)) * g x) ∂ν)) =
          (renyiDiv (ENNReal.ofReal α) μ ν).toReal * ((α - 1) / α) +
            Real.log (∫ x, Real.exp ((α / (α - 1)) * g x) ∂ν) * ((α - 1) / α) := by ring
      rw [hmul_sum, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
        Real.exp_mul, Real.exp_mul, Real.exp_log hJq_pos,
        ← ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hc.le,
        ← ENNReal.ofReal_rpow_of_nonneg hJq_pos.le hc.le,
        ← exp_renyiDiv_ofReal_eq_ofReal hD, ← rpow_inv_sub_one_exp_mul_renyiDiv hα,
        ← ENNReal.rpow_mul,
        show (α - 1)⁻¹ * ((α - 1) / α) = 1 / α by field_simp [hα0.ne', hsub.ne'],
        hH_int, hI_eq, one_div_div]
    rw [hlhs, hrhs]
  rw [heq_iff, hholder_iff, hH_int]
  exact hellinger_holder_eq_tilted_iff hα hμν hH0 hH_top hg hf_int rfl hh

/-- **Supercritical Rényi variational lower bound (unbounded $D_\alpha$ allowed)**: for probability
measures $\mu, \nu$, $\alpha > 1$, and any $g : \Omega \to \mathbb{R}$ with
$\exp(\frac{\alpha}{\alpha-1} g) \in L^1(\nu)$,
$\bigl(\frac{\alpha}{\alpha-1} \log \int \exp(g) \, d\mu -
\log \int \exp(\frac{\alpha}{\alpha-1} g) \, d\nu\bigr)^+ \le D_\alpha(\mu \Vert \nu)$. -/
theorem ofReal_renyiVarObj_le_renyiDiv
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α : ℝ} (hα : 1 < α) {g : Ω → ℝ}
    (hInt : Integrable (fun x ↦ Real.exp ((α / (α - 1)) * g x)) ν) :
    ENNReal.ofReal ((α / (α - 1)) * Real.log (∫ x, Real.exp (g x) ∂μ) -
      Real.log (∫ x, Real.exp ((α / (α - 1)) * g x) ∂ν)) ≤
      renyiDiv (ENNReal.ofReal α) μ ν := by
  by_cases hD : renyiDiv (ENNReal.ofReal α) μ ν = ∞
  · simp [hD]
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hsub : 0 < α - 1 := sub_pos.2 hα
  have hle := log_integral_exp_le_renyiDiv hα hD hInt
  have hmul := mul_le_mul_of_nonneg_left hle (div_pos hα0 hsub).le
  rw [← mul_assoc, show (α / (α - 1)) * ((α - 1) / α) = 1 by field_simp [hα0.ne', hsub.ne'],
    one_mul] at hmul
  exact (ENNReal.ofReal_le_iff_le_toReal hD).2 (by linarith)

private lemma exists_seq_renyiDiv_le_iSup_of_not_ac {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {α : ℝ} (hα : 1 < α) (hμν : ¬ μ ≪ ν) :
    ∃ g : ℕ → Ω → ℝ, (∀ n, Measurable (g n)) ∧ (∀ n, ∃ C, ∀ x, |g n x| ≤ C) ∧
      renyiDiv (ENNReal.ofReal α) μ ν ≤
        ⨆ n, ENNReal.ofReal ((α / (α - 1)) * Real.log (∫ x, Real.exp (g n x) ∂μ) -
          Real.log (∫ x, Real.exp ((α / (α - 1)) * g n x) ∂ν)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hsub : 0 < α - 1 := sub_pos.2 hα
  have hq : 0 < α / (α - 1) := div_pos hα0 hsub
  obtain ⟨s, hνs, hμs⟩ : ∃ s, ν s = 0 ∧ μ s ≠ 0 := by
    simpa [Measure.AbsolutelyContinuous] using hμν
  set t := toMeasurable ν s
  have ht : MeasurableSet t := measurableSet_toMeasurable ν s
  have hνt : ν t = 0 := (measure_toMeasurable s).trans hνs
  have hμt : 0 < μ.real t := ENNReal.toReal_pos
    (fun h ↦ hμs (measure_mono_null (subset_toMeasurable ν s) h)) (measure_ne_top μ t)
  refine ⟨fun n ↦ t.indicator fun _ ↦ (n : ℝ), fun n ↦ measurable_const.indicator ht,
    fun n ↦ ⟨n, fun x ↦ by by_cases hx : x ∈ t <;> simp [hx]⟩, ?_⟩
  rw [renyiDiv_ofReal_eq_top_of_not_ac hα hμν]
  refine (ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_).ge
  obtain ⟨n, hn⟩ := exists_nat_ge (((r : ℝ) / (α / (α - 1))) - Real.log (μ.real t))
  refine le_trans ?_ (le_iSup _ n)
  have hν_ae : ∀ᵐ x ∂ν, Real.exp ((α / (α - 1)) * t.indicator (fun _ ↦ (n : ℝ)) x) = 1 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hνt] with x hx
    simp [hx]
  have hν_int : ∫ x, Real.exp ((α / (α - 1)) * t.indicator (fun _ ↦ (n : ℝ)) x) ∂ν = 1 := by
    rw [integral_congr_ae hν_ae, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hμ_meas : Measurable (fun x ↦ Real.exp (t.indicator (fun _ ↦ (n : ℝ)) x)) :=
    (measurable_const.indicator ht).exp
  have hμ_int_g : Integrable (fun x ↦ Real.exp (t.indicator (fun _ ↦ (n : ℝ)) x)) μ :=
    .of_bound hμ_meas.aestronglyMeasurable (Real.exp n) (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      by_cases hx : x ∈ t <;> simp [hx])
  have hμ_ge : μ.real t * Real.exp n ≤ ∫ x, Real.exp (t.indicator (fun _ ↦ (n : ℝ)) x) ∂μ := by
    have hlow : ∀ x, t.indicator (fun _ ↦ Real.exp n) x ≤
        Real.exp (t.indicator (fun _ ↦ (n : ℝ)) x) := fun x ↦ by
      by_cases hx : x ∈ t <;> simp [hx]
    calc μ.real t * Real.exp n = ∫ x, t.indicator (fun _ ↦ Real.exp n) x ∂μ := by
          rw [integral_indicator_const _ ht, smul_eq_mul]
      _ ≤ ∫ x, Real.exp (t.indicator (fun _ ↦ (n : ℝ)) x) ∂μ :=
          integral_mono ((integrable_const _).indicator ht) hμ_int_g hlow
  have hlog_ge : Real.log (μ.real t) + n ≤
      Real.log (∫ x, Real.exp (t.indicator (fun _ ↦ (n : ℝ)) x) ∂μ) := by
    calc Real.log (μ.real t) + n = Real.log (μ.real t * Real.exp n) := by
          rw [Real.log_mul hμt.ne' (Real.exp_pos _).ne', Real.log_exp]
      _ ≤ Real.log (∫ x, Real.exp (t.indicator (fun _ ↦ (n : ℝ)) x) ∂μ) :=
          Real.log_le_log (mul_pos hμt (Real.exp_pos _)) hμ_ge
  rw [hν_int, Real.log_one, sub_zero, ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (r : ℝ) = (α / (α - 1)) * ((r : ℝ) / (α / (α - 1))) := by field_simp [hq.ne']
    _ ≤ (α / (α - 1)) * (Real.log (μ.real t) + n) :=
        mul_le_mul_of_nonneg_left (by linarith) hq.le
    _ ≤ (α / (α - 1)) * Real.log (∫ x, Real.exp (t.indicator (fun _ ↦ (n : ℝ)) x) ∂μ) :=
        mul_le_mul_of_nonneg_left hlog_ge hq.le

private noncomputable def clampedRnDeriv (μ ν : Measure Ω) (n : ℕ) (x : Ω) : ℝ :=
  max (min (μ.rnDeriv ν x).toReal (n + 1)) ((n + 1 : ℝ)⁻¹)

private lemma clampedRnDeriv_pos {μ ν : Measure Ω} (n : ℕ) (x : Ω) :
    0 < clampedRnDeriv μ ν n x :=
  lt_max_of_lt_right (inv_pos.2 (by positivity))

private lemma clampedRnDeriv_le_max {μ ν : Measure Ω} (n : ℕ) (x : Ω) :
    clampedRnDeriv μ ν n x ≤ max (μ.rnDeriv ν x).toReal 1 :=
  max_le ((min_le_left _ _).trans (le_max_left _ _))
    ((inv_le_one_of_one_le₀ (by linarith)).trans (le_max_right _ _))

private lemma clampedRnDeriv_le_add_one {μ ν : Measure Ω} (n : ℕ) (x : Ω) :
    clampedRnDeriv μ ν n x ≤ n + 1 :=
  max_le (min_le_right _ _) ((inv_le_one_of_one_le₀ (by linarith)).trans (by linarith))

private lemma abs_log_clampedRnDeriv_le {μ ν : Measure Ω} (n : ℕ) (x : Ω) :
    |Real.log (clampedRnDeriv μ ν n x)| ≤ Real.log (n + 1) := by
  refine abs_le.2 ⟨?_, Real.log_le_log (clampedRnDeriv_pos n x) (clampedRnDeriv_le_add_one n x)⟩
  have hge := Real.log_le_log (inv_pos.2 (by positivity : (0 : ℝ) < n + 1))
    (le_max_right (min (μ.rnDeriv ν x).toReal (n + 1)) ((n + 1 : ℝ)⁻¹))
  rwa [Real.log_inv] at hge

private lemma tendsto_clampedRnDeriv {μ ν : Measure Ω} (x : Ω) :
    Tendsto (fun n ↦ clampedRnDeriv μ ν n x) atTop (𝓝 (μ.rnDeriv ν x).toReal) := by
  have hmin : Tendsto (fun n : ℕ ↦ min (μ.rnDeriv ν x).toReal (n + 1)) atTop
      (𝓝 (μ.rnDeriv ν x).toReal) :=
    tendsto_const_nhds.congr' <| (eventually_ge_atTop ⌈(μ.rnDeriv ν x).toReal⌉₊).mono fun n hn ↦
      (min_eq_left ((Nat.le_ceil _).trans (by exact_mod_cast hn.trans (Nat.le_succ n)))).symm
  have hinv : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
      (Filter.tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  simpa [clampedRnDeriv, max_eq_left ENNReal.toReal_nonneg] using hmin.max hinv

private lemma measurable_clampedRnDeriv (μ ν : Measure Ω) (n : ℕ) :
    Measurable (clampedRnDeriv μ ν n) :=
  (((Measure.measurable_rnDeriv μ ν).ennreal_toReal).min measurable_const).max measurable_const

private lemma integrable_clampedRnDeriv_rpow (μ ν : Measure Ω) [IsFiniteMeasure ν]
    {α : ℝ} (hα : 0 ≤ α) (n : ℕ) :
    Integrable (fun x ↦ clampedRnDeriv μ ν n x ^ α) ν :=
  .of_bound ((measurable_clampedRnDeriv μ ν n).pow_const α).aestronglyMeasurable
    ((n + 1 : ℝ) ^ α) (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (clampedRnDeriv_pos n x).le _)]
      exact Real.rpow_le_rpow (clampedRnDeriv_pos n x).le (clampedRnDeriv_le_add_one n x) hα)

private lemma integrable_toReal_rnDeriv_mul_clamped (μ ν : Measure Ω)
    [IsFiniteMeasure μ] {α : ℝ} (hα : 1 < α) (n : ℕ) :
    Integrable (fun x ↦ (μ.rnDeriv ν x).toReal * clampedRnDeriv μ ν n x ^ (α - 1)) ν :=
  ((Measure.integrable_toReal_rnDeriv (μ := μ) (ν := ν)).const_mul ((n + 1 : ℝ) ^ (α - 1))).mono'
    (((Measure.measurable_rnDeriv μ ν).ennreal_toReal.mul
      ((measurable_clampedRnDeriv μ ν n).pow_const _)).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg
        (Real.rpow_nonneg (clampedRnDeriv_pos n x).le _)), mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (clampedRnDeriv_pos n x).le
        (clampedRnDeriv_le_add_one n x) (sub_pos.2 hα).le) ENNReal.toReal_nonneg)

private lemma integral_exp_clampedRnDeriv {μ ν : Measure Ω} [SigmaFinite μ] [SigmaFinite ν]
    (hμν : μ ≪ ν) (α : ℝ) (n : ℕ) :
    ∫ x, Real.exp ((α - 1) * Real.log (clampedRnDeriv μ ν n x)) ∂μ =
      ∫ x, (μ.rnDeriv ν x).toReal * clampedRnDeriv μ ν n x ^ (α - 1) ∂ν := by
  rw [← integral_toReal_rnDeriv_mul hμν]
  congr 1 with x
  rw [mul_comm (α - 1), Real.rpow_def_of_pos (clampedRnDeriv_pos n x)]

private lemma integral_exp_mul_clampedRnDeriv (μ ν : Measure Ω) {α : ℝ} (hα : 1 < α) (n : ℕ) :
    ∫ x, Real.exp ((α / (α - 1)) * ((α - 1) * Real.log (clampedRnDeriv μ ν n x))) ∂ν =
      ∫ x, clampedRnDeriv μ ν n x ^ α ∂ν := by
  congr 1 with x
  rw [← mul_assoc, show (α / (α - 1)) * (α - 1) = α by field_simp [(sub_pos.2 hα).ne'],
    mul_comm, Real.rpow_def_of_pos (clampedRnDeriv_pos n x)]

private lemma renyiDiv_le_iSup_of_ac_of_hellinger_eq_top
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α : ℝ} (hα : 1 < α) (hμν : μ ≪ ν) (hH : hellingerIntegral α μ ν = ∞) :
    renyiDiv (ENNReal.ofReal α) μ ν ≤
      ⨆ n, ENNReal.ofReal ((α / (α - 1)) * Real.log
          (∫ x, Real.exp ((α - 1) * Real.log (clampedRnDeriv μ ν n x)) ∂μ) -
        Real.log (∫ x, Real.exp ((α / (α - 1)) *
          ((α - 1) * Real.log (clampedRnDeriv μ ν n x))) ∂ν)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hsub : 0 < α - 1 := sub_pos.2 hα
  have hq : 0 < α / (α - 1) := div_pos hα0 hsub
  have hB_int : ∀ n, Integrable (fun x ↦ clampedRnDeriv μ ν n x ^ α) ν :=
    integrable_clampedRnDeriv_rpow μ ν hα0.le
  have hA_int : ∀ n, Integrable
      (fun x ↦ (μ.rnDeriv ν x).toReal * clampedRnDeriv μ ν n x ^ (α - 1)) ν :=
    integrable_toReal_rnDeriv_mul_clamped μ ν hα
  rw [renyiDiv_ofReal hα0 hα.ne', hH, ENNReal.log_top,
    EReal.coe_mul_top_of_pos (inv_pos.2 hsub), EReal.toENNReal_top]
  have hliminf_top :
      liminf (fun n ↦ ENNReal.ofReal (∫ x, clampedRnDeriv μ ν n x ^ α ∂ν)) atTop = ∞ := by
    rw [eq_top_iff, ← hH, hellingerIntegral_of_one_lt_of_ac hα hμν]
    have hae_rn : (fun x ↦ μ.rnDeriv ν x ^ α) =ᵐ[ν]
        fun x ↦ liminf (fun n ↦ ENNReal.ofReal (clampedRnDeriv μ ν n x ^ α)) atTop := by
      filter_upwards [Measure.rnDeriv_ne_top μ ν] with x hx
      rw [← ENNReal.ofReal_toReal hx, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hα0.le]
      have hlim : Tendsto (fun n ↦ clampedRnDeriv μ ν n x ^ α) atTop
          (𝓝 ((μ.rnDeriv ν x).toReal ^ α)) :=
        ((Real.continuous_rpow_const hα0.le).tendsto _).comp (tendsto_clampedRnDeriv x)
      exact ((ENNReal.continuous_ofReal.tendsto _).comp hlim).liminf_eq.symm
    rw [lintegral_congr_ae hae_rn]
    refine (lintegral_liminf_le fun n ↦
      ENNReal.measurable_ofReal.comp ((measurable_clampedRnDeriv μ ν n).pow_const α)).trans_eq ?_
    congr 1 with n
    exact (ofReal_integral_eq_lintegral_ofReal (hB_int n)
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (clampedRnDeriv_pos _ _).le _)).symm
  have hB_top : Tendsto (fun n ↦ ∫ x, clampedRnDeriv μ ν n x ^ α ∂ν) atTop atTop := by
    rw [tendsto_atTop]
    intro M
    have hM : ENNReal.ofReal (max M 1) <
        liminf (fun n ↦ ENNReal.ofReal (∫ x, clampedRnDeriv μ ν n x ^ α ∂ν)) atTop :=
      hliminf_top ▸ ENNReal.ofReal_lt_top
    filter_upwards [eventually_lt_of_lt_liminf hM] with n hn
    exact (le_max_left M 1).trans (lt_of_not_ge fun hle ↦
      hn.not_ge (ENNReal.ofReal_le_ofReal hle)).le
  have hAB : ∀ n, ∫ x, clampedRnDeriv μ ν n x ^ α ∂ν - 1 ≤
      ∫ x, (μ.rnDeriv ν x).toReal * clampedRnDeriv μ ν n x ^ (α - 1) ∂ν := fun n ↦ by
    have hpt : ∀ x,
        clampedRnDeriv μ ν n x ^ α - (μ.rnDeriv ν x).toReal * clampedRnDeriv μ ν n x ^ (α - 1) ≤
          1 := fun x ↦ by
      rcases le_or_gt (μ.rnDeriv ν x).toReal ((n + 1 : ℝ)⁻¹) with hle | hlt
      · have hc_eq : clampedRnDeriv μ ν n x = (n + 1 : ℝ)⁻¹ :=
          max_eq_right ((min_le_left _ _).trans hle)
        have hc1 : clampedRnDeriv μ ν n x ≤ 1 := hc_eq ▸ inv_le_one_of_one_le₀ (by linarith)
        have hpow1 : clampedRnDeriv μ ν n x ^ α ≤ 1 := by
          simpa using Real.rpow_le_rpow (clampedRnDeriv_pos n x).le hc1 hα0.le
        have hnn : 0 ≤ (μ.rnDeriv ν x).toReal * clampedRnDeriv μ ν n x ^ (α - 1) :=
          mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (clampedRnDeriv_pos n x).le _)
        linarith
      · have hc_le : clampedRnDeriv μ ν n x ≤ (μ.rnDeriv ν x).toReal :=
          max_le (min_le_left _ _) hlt.le
        have hpow_eq :
            clampedRnDeriv μ ν n x ^ α =
              clampedRnDeriv μ ν n x * clampedRnDeriv μ ν n x ^ (α - 1) := by
          conv_lhs => rw [show α = 1 + (α - 1) by ring,
            Real.rpow_add (clampedRnDeriv_pos n x), Real.rpow_one]
        have hle_mul :
            clampedRnDeriv μ ν n x ^ α ≤
              (μ.rnDeriv ν x).toReal * clampedRnDeriv μ ν n x ^ (α - 1) := by
          rw [hpow_eq]
          exact mul_le_mul_of_nonneg_right hc_le (Real.rpow_nonneg (clampedRnDeriv_pos n x).le _)
        linarith
    have hint_sub :
        ∫ x, (clampedRnDeriv μ ν n x ^ α -
          (μ.rnDeriv ν x).toReal * clampedRnDeriv μ ν n x ^ (α - 1)) ∂ν ≤ 1 := by
      calc ∫ x, (clampedRnDeriv μ ν n x ^ α -
              (μ.rnDeriv ν x).toReal * clampedRnDeriv μ ν n x ^ (α - 1)) ∂ν ≤
            ∫ _, (1 : ℝ) ∂ν :=
          integral_mono ((hB_int n).sub (hA_int n)) (integrable_const 1) hpt
        _ = 1 := by simp
    rw [integral_sub (hB_int n) (hA_int n)] at hint_sub
    linarith
  have hobj_top : Tendsto (fun n ↦ (α / (α - 1)) * Real.log
        (∫ x, Real.exp ((α - 1) * Real.log (clampedRnDeriv μ ν n x)) ∂μ) -
      Real.log (∫ x, Real.exp ((α / (α - 1)) *
        ((α - 1) * Real.log (clampedRnDeriv μ ν n x))) ∂ν)) atTop atTop := by
    have hlog_top : Tendsto (fun n ↦ (α - 1)⁻¹ * Real.log (∫ x, clampedRnDeriv μ ν n x ^ α ∂ν) -
        (α / (α - 1)) * Real.log 2) atTop atTop := by
      simpa [sub_eq_add_neg] using Filter.tendsto_atTop_add_const_right atTop
        (-((α / (α - 1)) * Real.log 2))
        ((Real.tendsto_log_atTop.comp hB_top).const_mul_atTop (inv_pos.2 hsub))
    refine tendsto_atTop_mono' _ ?_ hlog_top
    filter_upwards [hB_top.eventually_ge_atTop (2 : ℝ)] with n hn
    have hA_ge : (∫ x, clampedRnDeriv μ ν n x ^ α ∂ν) / 2 ≤
        ∫ x, (μ.rnDeriv ν x).toReal * clampedRnDeriv μ ν n x ^ (α - 1) ∂ν := by linarith [hAB n]
    have hB_pos : 0 < ∫ x, clampedRnDeriv μ ν n x ^ α ∂ν := by linarith
    have hlog_le : Real.log (∫ x, clampedRnDeriv μ ν n x ^ α ∂ν) - Real.log 2 ≤
        Real.log (∫ x, (μ.rnDeriv ν x).toReal * clampedRnDeriv μ ν n x ^ (α - 1) ∂ν) := by
      rw [← Real.log_div hB_pos.ne' two_ne_zero]
      exact Real.log_le_log (half_pos hB_pos) hA_ge
    rw [integral_exp_clampedRnDeriv hμν, integral_exp_mul_clampedRnDeriv μ ν hα]
    have hmul := mul_le_mul_of_nonneg_left hlog_le hq.le
    have halg : (α / (α - 1)) * (Real.log (∫ x, clampedRnDeriv μ ν n x ^ α ∂ν) - Real.log 2) -
        Real.log (∫ x, clampedRnDeriv μ ν n x ^ α ∂ν) =
        (α - 1)⁻¹ * Real.log (∫ x, clampedRnDeriv μ ν n x ^ α ∂ν) -
          (α / (α - 1)) * Real.log 2 := by
      field_simp [hsub.ne']
      ring
    linarith
  refine (ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_).ge
  obtain ⟨n, hn⟩ := (hobj_top.eventually_ge_atTop (r : ℝ)).exists
  exact le_trans (ENNReal.ofReal_coe_nnreal ▸ ENNReal.ofReal_le_ofReal hn) (le_iSup _ n)

private lemma renyiDiv_le_iSup_of_ac_of_hellinger_ne_top
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α : ℝ} (hα : 1 < α) (hμν : μ ≪ ν) (hH : hellingerIntegral α μ ν ≠ ∞) :
    renyiDiv (ENNReal.ofReal α) μ ν ≤
      ⨆ n, ENNReal.ofReal ((α / (α - 1)) * Real.log
          (∫ x, Real.exp ((α - 1) * Real.log (clampedRnDeriv μ ν n x)) ∂μ) -
        Real.log (∫ x, Real.exp ((α / (α - 1)) *
          ((α - 1) * Real.log (clampedRnDeriv μ ν n x))) ∂ν)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hsub : 0 < α - 1 := sub_pos.2 hα
  have hρ_meas : Measurable (fun x ↦ (μ.rnDeriv ν x).toReal) :=
    (Measure.measurable_rnDeriv μ ν).ennreal_toReal
  have hae_pow : (fun x ↦ μ.rnDeriv ν x ^ α) =ᵐ[ν]
      fun x ↦ ENNReal.ofReal ((μ.rnDeriv ν x).toReal ^ α) := by
    filter_upwards [Measure.rnDeriv_ne_top μ ν] with x hx
    nth_rw 1 [← ENNReal.ofReal_toReal hx]
    rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hα0.le]
  have hH_eq : hellingerIntegral α μ ν = ∫⁻ x, ENNReal.ofReal ((μ.rnDeriv ν x).toReal ^ α) ∂ν := by
    rw [hellingerIntegral_of_one_lt_of_ac hα hμν, lintegral_congr_ae hae_pow]
  have hρ_pow_int : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal ^ α) ν :=
    (lintegral_ofReal_ne_top_iff_integrable (hρ_meas.pow_const α).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)).1 (hH_eq ▸ hH)
  have hH_real : ENNReal.ofReal (∫ x, (μ.rnDeriv ν x).toReal ^ α ∂ν) =
      hellingerIntegral α μ ν := by
    rw [hH_eq, ofReal_integral_eq_lintegral_ofReal hρ_pow_int
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)]
  have hB_lim : Tendsto (fun n ↦ ∫ x, clampedRnDeriv μ ν n x ^ α ∂ν) atTop
      (𝓝 (∫ x, (μ.rnDeriv ν x).toReal ^ α ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ (μ.rnDeriv ν x).toReal ^ α + 1)
      (fun n ↦ ((measurable_clampedRnDeriv μ ν n).pow_const α).aestronglyMeasurable)
      (hρ_pow_int.add (integrable_const 1)) (fun n ↦ ae_of_all _ fun x ↦ ?_)
      (ae_of_all _ fun x ↦ ((Real.continuous_rpow_const hα0.le).tendsto _).comp
        (tendsto_clampedRnDeriv x))
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (clampedRnDeriv_pos n x).le _)]
    have hmax := clampedRnDeriv_le_max (μ := μ) (ν := ν) n x
    rcases le_total (μ.rnDeriv ν x).toReal 1 with h1 | h1
    · rw [max_eq_right h1] at hmax
      calc clampedRnDeriv μ ν n x ^ α ≤ 1 ^ α :=
            Real.rpow_le_rpow (clampedRnDeriv_pos n x).le hmax hα0.le
        _ = 1 := Real.one_rpow _
        _ ≤ (μ.rnDeriv ν x).toReal ^ α + 1 :=
            le_add_of_nonneg_left (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    · rw [max_eq_left h1] at hmax
      exact (Real.rpow_le_rpow (clampedRnDeriv_pos n x).le hmax hα0.le).trans
        (le_add_of_nonneg_right zero_le_one)
  have hA_lim : Tendsto
      (fun n ↦ ∫ x, (μ.rnDeriv ν x).toReal * clampedRnDeriv μ ν n x ^ (α - 1) ∂ν) atTop
      (𝓝 (∫ x, (μ.rnDeriv ν x).toReal ^ α ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ (μ.rnDeriv ν x).toReal ^ α + (μ.rnDeriv ν x).toReal)
      (fun n ↦ (hρ_meas.mul ((measurable_clampedRnDeriv μ ν n).pow_const _)).aestronglyMeasurable)
      (hρ_pow_int.add Measure.integrable_toReal_rnDeriv) ?_ (ae_of_all _ fun x ↦ ?_)
    · intro n
      refine ae_of_all _ fun x ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg
        (Real.rpow_nonneg (clampedRnDeriv_pos n x).le _))]
      have hmax := clampedRnDeriv_le_max (μ := μ) (ν := ν) n x
      rcases le_total (μ.rnDeriv ν x).toReal 1 with h1 | h1
      · rw [max_eq_right h1] at hmax
        have hpow1 : clampedRnDeriv μ ν n x ^ (α - 1) ≤ 1 := by
          simpa using Real.rpow_le_rpow (clampedRnDeriv_pos n x).le hmax hsub.le
        exact (mul_le_mul_of_nonneg_left hpow1 ENNReal.toReal_nonneg).trans (by
          rw [mul_one]
          exact le_add_of_nonneg_left (Real.rpow_nonneg ENNReal.toReal_nonneg α))
      · rw [max_eq_left h1] at hmax
        have hmul := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (clampedRnDeriv_pos n x).le hmax hsub.le)
          (ENNReal.toReal_nonneg (a := μ.rnDeriv ν x))
        have hrhs : (μ.rnDeriv ν x).toReal * (μ.rnDeriv ν x).toReal ^ (α - 1) =
            (μ.rnDeriv ν x).toReal ^ α := by
          conv_rhs => rw [show α = 1 + (α - 1) by ring,
            Real.rpow_add (zero_lt_one.trans_le h1), Real.rpow_one]
        rw [hrhs] at hmul
        exact hmul.trans (le_add_of_nonneg_right ENNReal.toReal_nonneg)
    · rcases (ENNReal.toReal_nonneg : 0 ≤ (μ.rnDeriv ν x).toReal).eq_or_lt with h0 | hpos
      · simp [← h0, Real.zero_rpow hα0.ne']
      · have hlim : Tendsto
            (fun n ↦ (μ.rnDeriv ν x).toReal * clampedRnDeriv μ ν n x ^ (α - 1)) atTop
            (𝓝 ((μ.rnDeriv ν x).toReal * (μ.rnDeriv ν x).toReal ^ (α - 1))) :=
          tendsto_const_nhds.mul
            (((Real.continuous_rpow_const hsub.le).tendsto _).comp (tendsto_clampedRnDeriv x))
        have hmul : (μ.rnDeriv ν x).toReal * (μ.rnDeriv ν x).toReal ^ (α - 1) =
            (μ.rnDeriv ν x).toReal ^ α := by
          conv_rhs => rw [show α = 1 + (α - 1) by ring, Real.rpow_add hpos, Real.rpow_one]
        rwa [hmul] at hlim
  have h1 : ENNReal.ofReal 1 ≤ ENNReal.ofReal (∫ x, (μ.rnDeriv ν x).toReal ^ α ∂ν) := by
    rw [hH_real]
    simpa using one_le_hellingerIntegral (μ := μ) (ν := ν) hα
  have hH_pos : 0 < ∫ x, (μ.rnDeriv ν x).toReal ^ α ∂ν := zero_lt_one.trans_le <|
    (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦
      Real.rpow_nonneg ENNReal.toReal_nonneg _)).1 h1
  have hD_eq : renyiDiv (ENNReal.ofReal α) μ ν =
      ENNReal.ofReal ((α - 1)⁻¹ * Real.log (∫ x, (μ.rnDeriv ν x).toReal ^ α ∂ν)) := by
    rw [renyiDiv_ofReal hα0 hα.ne', ← hH_real, ENNReal.log_ofReal_of_pos hH_pos,
      ← EReal.coe_mul, EReal.real_coe_toENNReal]
  have hobj_lim : Tendsto (fun n ↦ ENNReal.ofReal ((α / (α - 1)) * Real.log
        (∫ x, Real.exp ((α - 1) * Real.log (clampedRnDeriv μ ν n x)) ∂μ) -
      Real.log (∫ x, Real.exp ((α / (α - 1)) *
        ((α - 1) * Real.log (clampedRnDeriv μ ν n x))) ∂ν))) atTop
      (𝓝 (renyiDiv (ENNReal.ofReal α) μ ν)) := by
    simp_rw [integral_exp_clampedRnDeriv hμν, integral_exp_mul_clampedRnDeriv μ ν hα]
    have halg : (α / (α - 1)) * Real.log (∫ x, (μ.rnDeriv ν x).toReal ^ α ∂ν) -
        Real.log (∫ x, (μ.rnDeriv ν x).toReal ^ α ∂ν) =
        (α - 1)⁻¹ * Real.log (∫ x, (μ.rnDeriv ν x).toReal ^ α ∂ν) := by
      field_simp [hsub.ne']
      ring
    rw [hD_eq, ← halg]
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      ((tendsto_const_nhds.mul ((Real.continuousAt_log hH_pos.ne').tendsto.comp hA_lim)).sub
        ((Real.continuousAt_log hH_pos.ne').tendsto.comp hB_lim))
  exact le_of_tendsto_of_tendsto' hobj_lim tendsto_const_nhds fun n ↦
    le_iSup (fun m ↦ ENNReal.ofReal ((α / (α - 1)) * Real.log
        (∫ x, Real.exp ((α - 1) * Real.log (clampedRnDeriv μ ν m x)) ∂μ) -
      Real.log (∫ x, Real.exp ((α / (α - 1)) *
        ((α - 1) * Real.log (clampedRnDeriv μ ν m x))) ∂ν))) n

/-- **Atar–Chowdhary–Dupuis Rényi Donsker–Varadhan variational formula**: for probability
measures $\mu, \nu$ and order $\alpha > 1$, $D_\alpha(\mu \Vert \nu)$ equals the supremum of
$\bigl(\frac{\alpha}{\alpha-1}\log \int \exp(g)\,d\mu -
\log \int \exp(\frac{\alpha}{\alpha-1} g)\,d\nu\bigr)^+$ over all bounded measurable functions
$g : \Omega \to \mathbb{R}$. -/
theorem renyiDiv_eq_iSup_log_integral_exp
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α : ℝ} (hα : 1 < α) :
    renyiDiv (ENNReal.ofReal α) μ ν =
      ⨆ (g : Ω → ℝ) (_ : Measurable g) (_ : ∃ C, ∀ x, |g x| ≤ C),
        ENNReal.ofReal ((α / (α - 1)) * Real.log (∫ x, Real.exp (g x) ∂μ) -
          Real.log (∫ x, Real.exp ((α / (α - 1)) * g x) ∂ν)) := by
  have hq : 0 < α / (α - 1) := div_pos (zero_lt_one.trans hα) (sub_pos.2 hα)
  have hsub : 0 < α - 1 := sub_pos.2 hα
  refine le_antisymm ?_ (iSup₂_le fun g hg ↦ iSup_le fun ⟨C, hC⟩ ↦ ?_)
  swap
  · have hInt : Integrable (fun x ↦ Real.exp ((α / (α - 1)) * g x)) ν :=
      .of_bound (hg.const_mul _).exp.aestronglyMeasurable (Real.exp ((α / (α - 1)) * C))
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_of_abs_le (hC x)) hq.le))
    exact ofReal_renyiVarObj_le_renyiDiv hα hInt
  by_cases hμν : μ ≪ ν
  · set g : ℕ → Ω → ℝ := fun n x ↦ (α - 1) * Real.log (clampedRnDeriv μ ν n x)
    have hg_meas : ∀ n, Measurable (g n) := fun n ↦
      (measurable_clampedRnDeriv μ ν n).log.const_mul _
    have hg_bd : ∀ n, ∃ C, ∀ x, |g n x| ≤ C := fun n ↦
      ⟨(α - 1) * Real.log (n + 1), fun x ↦ by
        rw [abs_mul, abs_of_pos hsub]
        exact mul_le_mul_of_nonneg_left (abs_log_clampedRnDeriv_le n x) hsub.le⟩
    have hsup : ∀ n, ENNReal.ofReal ((α / (α - 1)) * Real.log (∫ x, Real.exp (g n x) ∂μ) -
          Real.log (∫ x, Real.exp ((α / (α - 1)) * g n x) ∂ν)) ≤
        ⨆ (f : Ω → ℝ) (_ : Measurable f) (_ : ∃ C, ∀ x, |f x| ≤ C),
          ENNReal.ofReal ((α / (α - 1)) * Real.log (∫ x, Real.exp (f x) ∂μ) -
            Real.log (∫ x, Real.exp ((α / (α - 1)) * f x) ∂ν)) := fun n ↦
      le_iSup₂_of_le (g n) (hg_meas n) (le_iSup_of_le (hg_bd n) le_rfl)
    by_cases hH : hellingerIntegral α μ ν = ∞
    · exact (renyiDiv_le_iSup_of_ac_of_hellinger_eq_top hα hμν hH).trans (iSup_le hsup)
    · exact (renyiDiv_le_iSup_of_ac_of_hellinger_ne_top hα hμν hH).trans (iSup_le hsup)
  · obtain ⟨g, hgm, hgC, hle⟩ := exists_seq_renyiDiv_le_iSup_of_not_ac hα hμν
    exact hle.trans (iSup_le fun n ↦ le_iSup₂_of_le (g n) (hgm n) (le_iSup_of_le (hgC n) le_rfl))

end RealMomentsAndDonskerVaradhan

/-! ### Non-vacuity equality and guard-sharpness witnesses on `Bool` -/

section BoolWitnesses

/-- **Concrete non-Dirac equality witness on `Bool`**: for biased probability measures
$\mu = \frac{3}{4}\delta_{\mathrm{true}} + \frac{1}{4}\delta_{\mathrm{false}}$ and
$\nu = \frac{1}{2}\delta_{\mathrm{true}} + \frac{1}{2}\delta_{\mathrm{false}}$ at order
$\alpha = 2$, $0 < D_2(\mu \Vert \nu) < \infty$ and the log-likelihood test function
$g(b) = \log \frac{d\mu}{d\nu}(b)$ achieves exact equality in `log_integral_exp_le_renyiDiv`. -/
theorem exists_bool_log_integral_exp_eq_renyiDiv :
    ∃ μ ν : Measure Bool, ∃ g : Bool → ℝ,
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧
      0 < renyiDiv (ENNReal.ofReal 2) μ ν ∧ renyiDiv (ENNReal.ofReal 2) μ ν ≠ ∞ ∧
      Real.log (∫ x, Real.exp (g x) ∂μ) =
        ((2 - 1) / 2 : ℝ) * ((renyiDiv (ENNReal.ofReal 2) μ ν).toReal +
          Real.log (∫ x, Real.exp ((2 / (2 - 1) : ℝ) * g x) ∂ν)) := by
  let μ : Measure Bool :=
    ENNReal.ofReal (3 / 4) • Measure.dirac true + ENNReal.ofReal (1 / 4) • Measure.dirac false
  let ν : Measure Bool :=
    ENNReal.ofReal (1 / 2) • Measure.dirac true + ENNReal.ofReal (1 / 2) • Measure.dirac false
  let g : Bool → ℝ := fun b ↦ if b then Real.log (3 / 2) else Real.log (1 / 2)
  have hμt : μ {true} = ENNReal.ofReal (3 / 4) := by
    simp [μ, Measure.dirac_apply' _ (MeasurableSet.singleton true)]
  have hμf : μ {false} = ENNReal.ofReal (1 / 4) := by
    simp [μ, Measure.dirac_apply' _ (MeasurableSet.singleton false)]
  have hνt : ν {true} = ENNReal.ofReal (1 / 2) := by
    simp [ν, Measure.dirac_apply' _ (MeasurableSet.singleton true)]
  have hνf : ν {false} = ENNReal.ofReal (1 / 2) := by
    simp [ν, Measure.dirac_apply' _ (MeasurableSet.singleton false)]
  have hμ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one,
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    norm_num⟩
  have hν : IsProbabilityMeasure ν := ⟨by
    simp only [ν, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one,
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num⟩
  have hne : μ ≠ ν := fun heq ↦ by
    have ht := congrArg (fun m : Measure Bool ↦ m {true}) heq
    rw [hμt, hνt, ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)] at ht
    norm_num at ht
  have hμν : μ ≪ ν := Measure.AbsolutelyContinuous.mk fun s _ hνs ↦ by
    have ht0 : Measure.dirac true s = 0 := by
      have hle : ENNReal.ofReal (1 / 2) * Measure.dirac true s ≤ 0 := hνs ▸ le_self_add
      have hmul : ENNReal.ofReal (1 / 2) * Measure.dirac true s = 0 := nonpos_iff_eq_zero.1 hle
      rcases mul_eq_zero.1 hmul with h | h
      · exfalso; simp at h
      · exact h
    have hf0 : Measure.dirac false s = 0 := by
      have hle : ENNReal.ofReal (1 / 2) * Measure.dirac false s ≤ 0 := hνs ▸ le_add_self
      have hmul : ENNReal.ofReal (1 / 2) * Measure.dirac false s = 0 := nonpos_iff_eq_zero.1 hle
      rcases mul_eq_zero.1 hmul with h | h
      · exfalso; simp at h
      · exact h
    simp [μ, ht0, hf0]
  have hH2 : hellingerIntegral 2 μ ν = ENNReal.ofReal (5 / 4) := by
    rw [hellingerIntegral_fintype_of_ac (by norm_num) hμν, Finset.filter_true_of_mem (fun b _ ↦ by
      cases b <;> simp [hνt, hνf]), Fintype.sum_bool, hμt, hμf, hνt, hνf,
      show (1 - 2 : ℝ) = -1 by norm_num, ENNReal.rpow_neg_one, ENNReal.rpow_two, ENNReal.rpow_two,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 3 / 4),
      ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 4),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ (3 / 4) ^ 2),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ (1 / 4) ^ 2),
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ (3 / 4) ^ 2 * (1 / 2)⁻¹)
        (by norm_num : (0 : ℝ) ≤ (1 / 4) ^ 2 * (1 / 2)⁻¹)]
    norm_num
  have hD2 : renyiDiv (ENNReal.ofReal 2) μ ν = ENNReal.ofReal (Real.log (5 / 4)) := by
    rw [renyiDiv_ofReal (by norm_num) (by norm_num), hH2, ENNReal.log_ofReal_of_pos (by norm_num)]
    norm_num
  have hD_pos : 0 < renyiDiv (ENNReal.ofReal 2) μ ν := by
    rw [hD2, ENNReal.ofReal_pos]
    exact Real.log_pos (by norm_num)
  have hD_ne_top : renyiDiv (ENNReal.ofReal 2) μ ν ≠ ∞ := by
    rw [hD2]
    exact ENNReal.ofReal_ne_top
  have hIntμ : ∫ x, Real.exp (g x) ∂μ = 5 / 4 := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
    have hμtr : μ.real {true} = 3 / 4 := by
      simp [measureReal_def, hμt]
      norm_num
    have hμfr : μ.real {false} = 1 / 4 := by simp [measureReal_def, hμf]
    simp only [g, ↓reduceIte, Bool.false_eq_true, smul_eq_mul, hμtr, hμfr,
      Real.exp_log (by positivity : (0 : ℝ) < 3 / 2),
      Real.exp_log (by positivity : (0 : ℝ) < 1 / 2)]
    norm_num
  have hIntν : ∫ x, Real.exp ((2 / (2 - 1) : ℝ) * g x) ∂ν = 5 / 4 := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
    have hνtr : ν.real {true} = 1 / 2 := by simp [measureReal_def, hνt]
    have hνfr : ν.real {false} = 1 / 2 := by simp [measureReal_def, hνf]
    have h2 : (2 / (2 - 1) : ℝ) = 2 := by norm_num
    simp only [g, h2, ↓reduceIte, Bool.false_eq_true, smul_eq_mul, hνtr, hνfr]
    rw [mul_comm (2 : ℝ), Real.exp_mul, Real.exp_log (by positivity : (0 : ℝ) < 3 / 2),
      mul_comm (2 : ℝ), Real.exp_mul, Real.exp_log (by positivity : (0 : ℝ) < 1 / 2)]
    norm_num
  refine ⟨μ, ν, g, hμ, hν, hne, hD_pos, hD_ne_top, ?_⟩
  rw [hIntμ, hIntν, hD2, ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))]
  ring

/-- **Sharpness counterexample for the $\mathbb{R}_{\ge 0}^\infty$ variational guard**: for
$\mu = \delta_{\mathrm{true}}$, $\nu = \delta_{\mathrm{false}}$, and
$h = \mathbf{1}_{\{\mathrm{true}\}}$ on `Bool`, one has $\mu \not\ll \nu$ and
$\int h^{\alpha/(\alpha-1)}\,d\nu = 0$ at every order $\alpha > 1$, so the $\infty \cdot 0 = 0$
product on the right-hand side of `lintegral_rpow_le_exp_renyiDiv_mul_lintegral_rpow` is strictly
less than the left-hand side. -/
theorem exists_bool_lintegral_rpow_gt_exp_renyiDiv_mul_zero :
    ∃ μ ν : Measure Bool, ∃ h : Bool → ℝ≥0∞,
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ Measurable h ∧ ¬ (μ ≪ ν) ∧
      ∀ {α : ℝ}, 1 < α →
        ∫⁻ x, h x ^ (α / (α - 1)) ∂ν = 0 ∧
        EReal.exp (renyiDiv (ENNReal.ofReal α) μ ν : EReal) *
          ∫⁻ x, h x ^ (α / (α - 1)) ∂ν <
          (∫⁻ x, h x ∂μ) ^ (α / (α - 1)) := by
  let μ : Measure Bool := Measure.dirac true
  let ν : Measure Bool := Measure.dirac false
  let h : Bool → ℝ≥0∞ := fun b ↦ if b then 1 else 0
  have hnot : ¬ (μ ≪ ν) := fun hac ↦ by
    have h0 : ν {true} = 0 := by simp [ν]
    have h1 := hac h0
    simp [μ] at h1
  refine ⟨μ, ν, h, inferInstance, inferInstance, measurable_of_finite h, hnot, fun {α} hα ↦ ?_⟩
  have hq : 0 < α / (α - 1) := div_pos (zero_lt_one.trans hα) (sub_pos.2 hα)
  have hν0 : ∫⁻ x, h x ^ (α / (α - 1)) ∂ν = 0 := by
    simp [ν, h, ENNReal.zero_rpow_of_pos hq]
  have hμ1 : (∫⁻ x, h x ∂μ) ^ (α / (α - 1)) = 1 := by
    simp [μ, h]
  refine ⟨hν0, ?_⟩
  rw [hν0, mul_zero, hμ1]
  exact zero_lt_one

end BoolWitnesses

end InformationTheory
