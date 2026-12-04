/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.UnitaryHeckeWeight
public import PaperLib.NumberTheory.IdelicZeta.Sec3_4_2P1.EulerProductLog
public import PaperLib.NumberTheory.IdelicZeta.Sec3_4_2P1.RelativeOneLine
public import PaperLib.NumberTheory.IdelicZeta.Sec3_4_2P1.UnramifiedLocalZeta
public import Mathlib.NumberTheory.LSeries.Basic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic

import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeCharacterL
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.RayClassAnalytic
import PaperLib.NumberTheory.HeckeAnalytic.SecB_7_2P2.UniformNewman
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.IdealZetaSum
import TauCeti.NumberTheory.LFunctions.Mertens
import TauCeti.NumberTheory.LSeries.BoundaryConvergence.Endpoint
import TauCeti.NumberTheory.LSeries.Newman.Tauberian
import TauCeti.NumberTheory.NumberField.DedekindZeta

/-!
# Uniform Boundary Convergence and Divergence of Euler Products on `Re s = 1`

For every number field $K$, this module establishes uniform-on-compacts convergence of norm-ordered
Euler products on the boundary line $\mathrm{Re}(s) = 1$ for all unitary Hecke characters (both
non-norm-power characters on the full vertical line $1 + i\mathbb{R}$ and the Dedekind zeta
function / purely imaginary norm-power twists away from the simple pole), together with sharpness
and divergence witnesses on $\mathrm{Re}(s) = 1$.

## Main declarations

* `IdelicZeta.heckeLocalEulerFactor_componentParam`: local Euler factor along a component
  parametrization `componentParam χ s`.
* `IdelicZeta.tendstoUniformlyOn_orderedEulerProduct_unitaryHecke`,
  `IdelicZeta.tendstoUniformlyOn_orderedEulerProduct_unitaryHecke_exists`: uniform-on-compacts
  boundary convergence of deleted norm-ordered Euler products for non-norm-power unitary Hecke
  characters.
* `IdelicZeta.frullaniKernel`, `IdelicZeta.norm_frullaniKernel_le_one`,
  `IdelicZeta.integral_frullaniKernel_mul_cexp_neg_mul`,
  `IdelicZeta.tendstoUniformlyOn_intervalIntegral_frullaniKernel`: Frullani subtraction kernel
  canceling the pole of $\log \zeta_K(s)$ at $s = 1$.
* `IdelicZeta.tendstoUniformlyOn_orderedEulerProduct_dedekindZetaC`,
  `IdelicZeta.tendstoUniformlyOn_orderedEulerProduct_dedekindZetaC_shift`: uniform-on-compacts
  boundary convergence of norm-ordered Euler products for $\zeta_K(1 + it)$ and its shifts away
  from the simple pole.
* `IdelicZeta.not_summable_norm_absNorm_cpow_neg_one_line`,
  `IdelicZeta.not_summable_norm_heckeLocalEulerFactor_sub_one_of_shift_eq_one`,
  `IdelicZeta.tendsto_norm_orderedEulerProduct_dedekindZeta_at_one_atTop`,
  `IdelicZeta.not_multipliable_eulerFactor_dedekindZeta_at_one`: failure of unconditional /
  absolute convergence on $\mathrm{Re}(s) = 1$ and divergence at $s = 1$.
-/

public noncomputable section

open Complex Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Metric
  NumberField PaperLib.LSeries Set TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions
  TauCeti.LSeries
open scoped ComplexOrder Interval NumberField Real Topology nonZeroDivisors

attribute [local instance 10] Classical.propDecidable

namespace IdelicZeta

section MainBoundaryEulerProducts

variable {K : Type*} [Field K] [NumberField K]

/-- Local Euler factor of `componentParam χ s` when `χ` is unitary (`χ.shift = 0`). -/
@[simp]
theorem heckeLocalEulerFactor_componentParam {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (v : HeightOneSpectrum (𝓞 K)) (s : ℂ) :
    heckeLocalEulerFactor (componentParam χ s) v =
      (1 - heckeMultiplicativeWeight χ v.asIdeal / (Ideal.absNorm v.asIdeal : ℂ) ^ s)⁻¹ := by
  rw [componentParam_def, heckeLocalEulerFactor_mul_normPow hχ v s]

/-- **Uniform-on-compacts boundary Euler product for non-norm-power unitary Hecke characters.**
For every number field `K`, every unitary Hecke character `χ` (`χ.shift = 0`) that is not a purely
imaginary norm power, any analytic continuation `f` of its `L`-series to `{s | 0 < s.re}`, any
finite set `S` of height-one primes, and any compact set `K₀ ⊆ ℝ`, the deleted norm-ordered Euler
products converge uniformly on `K₀` to
`f (1 + I * t) * ∏ P ∈ S, (1 - w(P) / N(P) ^ (1 + I * t))`. -/
theorem tendstoUniformlyOn_orderedEulerProduct_unitaryHecke
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ x : ℝ, χ ≠ HeckeCharacter.normPow K (I * x))
    {f : ℂ → ℂ} (hf_an : AnalyticOnNhd ℂ f {s : ℂ | 0 < s.re})
    (hf_eq : Set.EqOn f
      (LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction))
      {s : ℂ | 1 < s.re})
    (S : Finset (HeightOneSpectrum (𝓞 K))) {K₀ : Set ℝ} (hK : IsCompact K₀) :
    TendstoUniformlyOn
      (fun N : ℕ ↦ fun t : ℝ ↦
        ∏ P ∈ primesLE K N with P ∉ S,
          (1 - (unitaryHeckeWeight χ hχ).1 P.asIdeal /
            (Ideal.absNorm P.asIdeal : ℂ) ^ (1 + I * t))⁻¹)
      (fun t : ℝ ↦
        f (1 + I * t) *
          ∏ P ∈ S, (1 - (unitaryHeckeWeight χ hχ).1 P.asIdeal /
            (Ideal.absNorm P.asIdeal : ℂ) ^ (1 + I * t)))
      atTop K₀ := by
  set w : UnitaryIdealWeight K := unitaryHeckeWeight χ hχ
  have hw_diff : DifferentiableOn ℂ w.1.primePowSum {s : ℂ | 1 < s.re} := fun z hz ↦
    (w.1.hasDerivAt_primePowSum w.norm_le_one (fun s hs ↦ by
      have h := hf_eq hs; rw [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val w] at h)
      hz).differentiableAt.differentiableWithinAt
  have hw_exp : Set.EqOn (Complex.exp ∘ w.1.primePowSum) f {s : ℂ | 1 < s.re} := fun s hs ↦ by
    simp only [Function.comp_apply]
    have hsum := summable_idealTerm_of_unitary_of_one_lt_re w hs
    rw [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] at hsum
    rw [w.1.primePowSum_def, w.1.exp_tsum_prime_pow_eq_LSeries hsum,
      ← UnitaryIdealWeight.toIdealArithmeticFunction_eq_val w, hf_eq hs]
  obtain ⟨Ω, hΩ, hcover, F, hF_diff, hF_exp, hF_eq⟩ :=
    TauCeti.exists_differentiableOn_eqOn_exp_comp_le_re
      (isOpen_lt continuous_const Complex.continuous_re)
      (fun s (hs : 1 ≤ s.re) ↦ by change 0 < s.re; linarith)
      hf_an.differentiableOn
      (fun _ hs ↦ unitaryHeckeLFunction_ne_zero_of_one_le_re hχ hnt hf_an hf_eq hs)
      hw_diff hw_exp
  have hdir := tendstoUniformlyOn_boundedDirichlet_ordered_one_add_mul_I
    (a := normCoeff K (eulerLogIdealFn w)) (M := (Module.finrank ℚ K : ℝ))
    (fun n _ ↦ norm_normCoeff_eulerLogIdealFn_le w n) hΩ hcover hF_diff
    (fun s hs ↦ by rw [hF_eq hs]; exact LSeriesHasSum_normCoeff_eulerLogIdealFn w hs) hK
  refine (tendstoUniformlyOn_orderedEulerProduct_of_tendstoUniformlyOn_eulerLog
      w hK hdir S).congr_right fun t _ ↦ ?_
  dsimp only
  have hexp : Complex.exp (F (1 + I * t)) = f (1 + I * t) := hF_exp (hcover (by simp))
  rw [hexp]

/-- Existence form of uniform-on-compacts boundary Euler product convergence for every unitary
Hecke character `χ` nontrivial on the norm-one idele class group `C_K¹`. -/
theorem tendstoUniformlyOn_orderedEulerProduct_unitaryHecke_exists
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (hnt : ¬ restrictsTriviallyOnNormOne χ) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f {s : ℂ | 0 < s.re} ∧
      Set.EqOn f
        (LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction))
        {s : ℂ | 1 < s.re} ∧
      ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) {K₀ : Set ℝ}, IsCompact K₀ →
        TendstoUniformlyOn
          (fun N : ℕ ↦ fun t : ℝ ↦
            ∏ P ∈ primesLE K N with P ∉ S,
              heckeLocalEulerFactor (componentParam χ (1 + I * t)) P)
          (fun t : ℝ ↦
            f (1 + I * t) *
              ∏ P ∈ S, (heckeLocalEulerFactor (componentParam χ (1 + I * t)) P)⁻¹)
          atTop K₀ := by
  have hne : ∀ x : ℝ, χ ≠ HeckeCharacter.normPow K (I * x) :=
    (not_restrictsTriviallyOnNormOne_iff_forall_ne_normPow_I hχ).mp hnt
  obtain ⟨f, hf_an, hf_eq⟩ := exists_analyticOnNhd_eqOn_LSeries_unitaryHeckeCharacter hχ hne
  refine ⟨f, hf_an, hf_eq, fun S K₀ hK ↦ ?_⟩
  have hconv := tendstoUniformlyOn_orderedEulerProduct_unitaryHecke hχ hne hf_an hf_eq S hK
  refine (hconv.congr_right fun t _ ↦ ?_).congr (Eventually.of_forall fun N t _ ↦ ?_)
  · congr 1
    refine Finset.prod_congr rfl fun P _ ↦ ?_
    rw [heckeLocalEulerFactor_componentParam hχ P (1 + I * t), inv_inv,
      val_unitaryHeckeWeight]
  · refine Finset.prod_congr rfl fun P _ ↦ ?_
    rw [heckeLocalEulerFactor_componentParam hχ P (1 + I * t), val_unitaryHeckeWeight]

/-- The real Frullani subtraction kernel `u ↦ (1 - exp (-u)) / u` (with value `1` at `u = 0`). -/
private def frullaniKernelReal (u : ℝ) : ℝ :=
  if u = 0 then 1 else (1 - Real.exp (-u)) / u

/-- The Frullani subtraction kernel `u ↦ (1 - exp (-u)) / u` (with value `1` at `u = 0`), used
to cancel the logarithmic singularity `-log (s - 1)` of `log ζ_K(s)` at `s = 1`. -/
def frullaniKernel (u : ℝ) : ℂ :=
  if u = 0 then 1 else (((1 - Real.exp (-u)) / u : ℝ) : ℂ)

/-- At `u = 0`, `frullaniKernel` evaluates to `1`. -/
@[simp]
theorem frullaniKernel_zero : frullaniKernel 0 = 1 := by
  simp [frullaniKernel]

private lemma frullaniKernel_eq_ofReal (u : ℝ) :
    frullaniKernel u = (frullaniKernelReal u : ℂ) := by
  by_cases hu : u = 0 <;> simp [frullaniKernel, frullaniKernelReal, hu]

private lemma frullaniKernelReal_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ frullaniKernelReal u := by
  by_cases h0 : u = 0
  · simp [frullaniKernelReal, h0]
  · simp only [frullaniKernelReal, h0, ↓reduceIte]
    exact div_nonneg (by linarith [Real.exp_le_one_iff.mpr (by linarith : -u ≤ 0)])
      (lt_of_le_of_ne hu (Ne.symm h0)).le

/-- For every `u ≥ 0`, `‖frullaniKernel u‖ ≤ 1`. -/
theorem norm_frullaniKernel_le_one (u : ℝ) (hu : 0 ≤ u) : ‖frullaniKernel u‖ ≤ 1 := by
  rw [frullaniKernel_eq_ofReal, Complex.norm_real,
    Real.norm_of_nonneg (frullaniKernelReal_nonneg hu)]
  by_cases h0 : u = 0
  · simp [frullaniKernelReal, h0]
  · simp only [frullaniKernelReal, h0, ↓reduceIte]
    rw [div_le_one (lt_of_le_of_ne hu (Ne.symm h0))]
    linarith [Real.add_one_le_exp (-u)]

private lemma measurable_frullaniKernel : Measurable frullaniKernel :=
  Measurable.ite (measurableSet_singleton 0) measurable_const
    (by fun_prop : Measurable fun u : ℝ ↦ (((1 - Real.exp (-u)) / u : ℝ) : ℂ))

private lemma intervalIntegrable_mul_cexp_neg_I {f : ℝ → ℂ} {M T : ℝ} (hT : 0 ≤ T)
    (hf_meas : AEStronglyMeasurable f volume) (hf_bound : ∀ u, 0 ≤ u → ‖f u‖ ≤ M) (t : ℝ) :
    IntervalIntegrable (fun u : ℝ ↦ f u * cexp (-(I * t) * u)) volume 0 T :=
  IntervalIntegrable.mono_fun' (g := fun _ ↦ M) intervalIntegrable_const
    ((hf_meas.mono_measure Measure.restrict_le_self).mul
      (by fun_prop : Continuous fun u : ℝ ↦ cexp (-(I * t) * u)).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_uIoc fun u hu ↦ by
      dsimp only
      rw [uIoc_of_le hT] at hu
      have hexp : ‖cexp (-(I * t) * u)‖ = 1 := by rw [Complex.norm_exp]; simp
      rw [norm_mul, hexp, mul_one]
      exact hf_bound u hu.1.le)

/-- For `u > 0`, `frullaniKernel u * exp (-w * u) = ∫ r in Ioc 0 1, exp (-(w + r) * u)`. -/
private lemma frullaniKernel_mul_cexp_eq_integral_Ioc {u : ℝ} (hu : 0 < u) (w : ℂ) :
    frullaniKernel u * cexp (-w * u) =
      ∫ r in Ioc (0 : ℝ) 1, cexp (-(w + (r : ℂ)) * (u : ℂ)) := by
  have hreal : ∫ r in (0 : ℝ)..1, Real.exp (-r * u) = (1 - Real.exp (-u)) / u := by
    have hderiv : ∀ r ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ -Real.exp (-x * u) / u) (Real.exp (-r * u)) r := fun r _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ -x * u) (-u) r := by
        simpa using (hasDerivAt_id r).neg.mul_const u
      refine (((Real.hasDerivAt_exp _).comp r h1).neg.div_const u).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp) |>.congr_deriv (by field_simp [hu.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun r : ℝ ↦ Real.exp (-r * u)).intervalIntegrable 0 1)]
    simp only [neg_mul, one_mul, zero_mul, neg_zero, Real.exp_zero]
    ring
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hrew : (fun r : ℝ ↦ cexp (-(w + (r : ℂ)) * (u : ℂ))) =
      (fun r : ℝ ↦ ((Real.exp (-r * u) : ℝ) : ℂ) * cexp (-w * (u : ℂ))) := funext fun r ↦ by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hrew, intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, hreal]
  simp [frullaniKernel, hu.ne']

/-- **Laplace transform of the Frullani kernel.** For `0 < w.re`,
`∫ u in Ici 0, frullaniKernel u * exp (-w * u) = Complex.log (w + 1) - Complex.log w`. -/
theorem integral_frullaniKernel_mul_cexp_neg_mul {w : ℂ} (hw : 0 < w.re) :
    ∫ u in Ici (0 : ℝ), frullaniKernel u * cexp (-w * u) =
      Complex.log (w + 1) - Complex.log w := by
  rw [integral_Ici_eq_integral_Ioi,
    setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ frullaniKernel_mul_cexp_eq_integral_Ioc hu w]
  have hint_prod : Integrable
      (Function.uncurry fun u r : ℝ ↦ cexp (-(w + (r : ℂ)) * (u : ℂ)))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    refine ((integrableOn_exp_mul_Ioi (by linarith : -w.re < 0) 0).mul_prod
      (integrableOn_const (C := (1 : ℝ)) (by simp))).mono'
      (by fun_prop : Continuous _).aestronglyMeasurable ?_
    have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioi (0 : ℝ))).prod
        (volume.restrict (Ioc (0 : ℝ) 1))), p.1 ∈ Ioi (0 : ℝ) ∧ p.2 ∈ Ioc (0 : ℝ) 1 := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.prod measurableSet_Ioc)]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact ⟨hu, hr⟩
    filter_upwards [hae] with ⟨u, r⟩ ⟨hu, hr⟩
    simp only [Function.uncurry_apply_pair, Complex.norm_exp, mul_one]
    have hre : (-(w + (r : ℂ)) * (u : ℂ)).re = -(w.re + r) * u := by simp [mul_re]
    rw [hre]
    exact Real.exp_le_exp.mpr (by nlinarith [mem_Ioi.mp hu, (mem_Ioc.mp hr).1])
  rw [MeasureTheory.integral_integral_swap hint_prod]
  have hinner : EqOn (fun r : ℝ ↦ ∫ u in Ioi (0 : ℝ), cexp (-(w + (r : ℂ)) * (u : ℂ)))
      (fun r : ℝ ↦ (w + (r : ℂ))⁻¹) (Ioc (0 : ℝ) 1) := by
    intro r hr
    set z : ℂ := w + (r : ℂ)
    have hz_re : 0 < z.re := by simp only [z, add_re, ofReal_re]; linarith [hr.1]
    have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz_re
    have hderiv : ∀ u ∈ Ici (0 : ℝ),
        HasDerivAt (fun x : ℝ ↦ -cexp (-z * (x : ℂ)) / z) (cexp (-z * (u : ℂ))) u :=
      fun u _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ -z * (x : ℂ)) (-z) u := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-z)
        refine (((Complex.hasDerivAt_exp _).comp u h1).neg.div_const z).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ by simp) |>.congr_deriv (by field_simp [hz_ne])
    have hint_z : IntegrableOn (fun x : ℝ ↦ cexp (-z * (x : ℂ))) (Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (by linarith : -z.re < 0) 0).mono'
        (by fun_prop : Continuous fun x : ℝ ↦ cexp (-z * (x : ℂ))).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by rw [Complex.norm_exp]; simp [mul_re])
    have hlim : Tendsto (fun x : ℝ ↦ -cexp (-z * (x : ℂ)) / z) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h1 : Tendsto (fun x : ℝ ↦ Real.exp (-z.re * x) / ‖z‖) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (by linarith : -z.re < 0))).div_const ‖z‖
      refine h1.congr fun x ↦ ?_
      rw [norm_div, norm_neg, Complex.norm_exp]
      congr 2
      simp [mul_re]
    have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_z hlim
    simpa [z, Complex.ofReal_zero, neg_div, neg_neg, one_div] using hval
  rw [setIntegral_congr_fun measurableSet_Ioc hinner,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hlog_deriv : ∀ r ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ Complex.log (w + (x : ℂ))) ((w + (r : ℂ))⁻¹) r := fun r hr ↦ by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hr
    have hslit : w + (r : ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr
      (Or.inl (by simp only [add_re, ofReal_re]; linarith [hr.1]))
    have h1 : HasDerivAt (fun x : ℝ ↦ w + (x : ℂ)) 1 r := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).const_add w
    simpa [Function.comp_def] using (Complex.hasDerivAt_log hslit).comp r h1
  have hinv_cont : ContinuousOn (fun r : ℝ ↦ (w + (r : ℂ))⁻¹) (uIcc 0 1) :=
    (by fun_prop : Continuous fun r : ℝ ↦ w + (r : ℂ)).continuousOn.inv₀ fun r hr h0 ↦ by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hr
      have hre := congrArg Complex.re h0
      simp only [add_re, ofReal_re, zero_re] at hre
      linarith [hr.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hlog_deriv hinv_cont.intervalIntegrable]
  simp

/-- Integration-by-parts tail bound for the Frullani integral: for `a > 0`, `a ≤ |t|`, `σ ≥ 0`,
and `1 ≤ T ≤ M`, `‖∫ u in T..M, frullaniKernel u * exp (-(σ + I * t) * u)‖ ≤ 3 / (a * T)`. -/
private lemma norm_integral_frullaniKernel_tail_le {a t σ T M : ℝ}
    (ha : 0 < a) (ht : a ≤ |t|) (hσ : 0 ≤ σ) (hT : 1 ≤ T) (hTM : T ≤ M) :
    ‖∫ u in T..M, frullaniKernel u * cexp (-((σ : ℂ) + I * t) * u)‖ ≤ 3 / (a * T) := by
  set z : ℂ := (σ : ℂ) + I * t
  have hz_norm : a ≤ ‖z‖ := ht.trans ((by simp [z] : z.im = t) ▸ Complex.abs_im_le_norm z)
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (ha.trans_le hz_norm).ne'
  have hT_pos : 0 < T := by linarith
  have hM_pos : 0 < M := by linarith
  let g : ℝ → ℂ := fun u ↦ (((1 - Real.exp (-u)) / u : ℝ) : ℂ)
  let g' : ℝ → ℂ := fun u ↦ (((u * Real.exp (-u) - (1 - Real.exp (-u))) / u ^ 2 : ℝ) : ℂ)
  let v : ℝ → ℂ := fun u ↦ -cexp (-z * u) / z
  let v' : ℝ → ℂ := fun u ↦ cexp (-z * u)
  have hI : uIcc T M = Icc T M := uIcc_of_le hTM
  have hcongr : ∫ u in T..M, frullaniKernel u * cexp (-z * u) = ∫ u in T..M, g u * v' u :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [hI] at hu
      simp [frullaniKernel, g, v', (hT_pos.trans_le hu.1).ne']
  have hg_deriv : ∀ u ∈ uIcc T M, HasDerivAt g (g' u) u := fun u hu ↦ by
    rw [hI] at hu
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) u := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
    have hnum : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) (Real.exp (-u)) u := by
      simpa [Pi.sub_def] using (hasDerivAt_const u (1 : ℝ)).sub h1
    exact (((hnum.div (hasDerivAt_id u) (hT_pos.trans_le hu.1).ne').congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp)).congr_deriv
      (by simp only [id_eq, mul_one]; ring)).ofReal_comp
  have hv_deriv : ∀ u ∈ uIcc T M, HasDerivAt v (v' u) u := fun u _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -z * (x : ℂ)) (-z) u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-z)
    refine (((Complex.hasDerivAt_exp _).comp u h1).neg.div_const z).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [v]) |>.congr_deriv
      (by simp only [v']; field_simp [hz_ne])
  have hg'_cont : ContinuousOn g' (uIcc T M) := by
    rw [hI]
    exact Complex.continuous_ofReal.continuousOn.comp
      ((by fun_prop : Continuous fun u : ℝ ↦
        u * Real.exp (-u) - (1 - Real.exp (-u))).continuousOn.div (by fun_prop)
        fun u hu ↦ pow_ne_zero 2 (hT_pos.trans_le hu.1).ne') (mapsTo_univ _ _)
  rw [hcongr, intervalIntegral.integral_mul_deriv_eq_deriv_mul hg_deriv hv_deriv
    hg'_cont.intervalIntegrable ((by fun_prop : Continuous v').intervalIntegrable T M)]
  have hv_bound : ∀ u : ℝ, 0 ≤ u → ‖v u‖ ≤ a⁻¹ := fun u hu ↦ by
    have hre : (-z * (u : ℂ)).re = -(σ * u) := by simp [z, mul_re]
    rw [norm_div, norm_neg, Complex.norm_exp, hre]
    exact (div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith))
      (norm_nonneg z)).trans ((one_div ‖z‖).symm ▸ inv_anti₀ ha hz_norm)
  have hg_bound : ∀ u : ℝ, 0 < u → ‖g u‖ ≤ u⁻¹ := fun u hu ↦ by
    have hnonneg : 0 ≤ (1 - Real.exp (-u)) / u :=
      div_nonneg (by linarith [Real.exp_le_one_iff.mpr (by linarith : -u ≤ 0)]) hu.le
    rw [Complex.norm_real, Real.norm_of_nonneg hnonneg, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hu.le) (by linarith [Real.exp_pos (-u)])
  have hg'_bound : ∀ u : ℝ, 0 < u → ‖g' u‖ ≤ (u ^ 2)⁻¹ := fun u hu ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hu), div_eq_mul_inv]
    have h1 : 0 ≤ 1 - Real.exp (-u) := by linarith [Real.exp_le_one_iff.mpr (by linarith : -u ≤ 0)]
    have h2 : 1 - Real.exp (-u) ≤ 1 := by linarith [Real.exp_pos (-u)]
    have h3 : 0 ≤ u * Real.exp (-u) := mul_nonneg hu.le (Real.exp_pos _).le
    have h4 : u * Real.exp (-u) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos u)]
      linarith [Real.add_one_le_exp u]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (sq_nonneg u))
      (abs_le.mpr ⟨by linarith, by linarith⟩)
  have htermM : ‖g M * v M‖ ≤ 1 / (a * T) := by
    rw [norm_mul]
    calc ‖g M‖ * ‖v M‖ ≤ M⁻¹ * a⁻¹ :=
          mul_le_mul (hg_bound M hM_pos) (hv_bound M hM_pos.le) (norm_nonneg _)
            (inv_nonneg.mpr hM_pos.le)
      _ ≤ T⁻¹ * a⁻¹ := mul_le_mul_of_nonneg_right (inv_anti₀ hT_pos hTM) (inv_nonneg.mpr ha.le)
      _ = 1 / (a * T) := by field_simp
  have htermT : ‖g T * v T‖ ≤ 1 / (a * T) := by
    rw [norm_mul]
    calc ‖g T‖ * ‖v T‖ ≤ T⁻¹ * a⁻¹ :=
          mul_le_mul (hg_bound T hT_pos) (hv_bound T hT_pos.le) (norm_nonneg _)
            (inv_nonneg.mpr hT_pos.le)
      _ = 1 / (a * T) := by field_simp
  have hint_bound : ‖∫ u in T..M, g' u * v u‖ ≤ 1 / (a * T) := by
    have hinv2_cont : ContinuousOn (fun u : ℝ ↦ (u ^ 2)⁻¹) (uIcc T M) := by
      rw [hI]
      exact (by fun_prop : Continuous fun u : ℝ ↦ u ^ 2).continuousOn.inv₀
        fun u hu ↦ pow_ne_zero 2 (hT_pos.trans_le hu.1).ne'
    have hftc : ∫ u in T..M, (u ^ 2)⁻¹ = T⁻¹ - M⁻¹ := by
      have hderiv : ∀ u ∈ uIcc T M, HasDerivAt (fun x : ℝ ↦ -x⁻¹) ((u ^ 2)⁻¹) u := fun u hu ↦ by
        rw [hI] at hu
        simpa [Pi.neg_def] using (hasDerivAt_inv (hT_pos.trans_le hu.1).ne').neg
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hinv2_cont.intervalIntegrable]
      ring
    calc ‖∫ u in T..M, g' u * v u‖
        ≤ ∫ u in T..M, ‖g' u * v u‖ := intervalIntegral.norm_integral_le_integral_norm hTM
      _ ≤ ∫ u in T..M, a⁻¹ * (u ^ 2)⁻¹ := by
          refine intervalIntegral.integral_mono_on hTM
            ((hg'_cont.mul (by fun_prop : Continuous v).continuousOn).norm.intervalIntegrable)
            (continuousOn_const.mul hinv2_cont).intervalIntegrable fun u hu ↦ ?_
          rw [norm_mul, mul_comm (a⁻¹)]
          exact mul_le_mul (hg'_bound u (hT_pos.trans_le hu.1))
            (hv_bound u (hT_pos.trans_le hu.1).le) (norm_nonneg _) (inv_nonneg.mpr (sq_nonneg u))
      _ = a⁻¹ * (T⁻¹ - M⁻¹) := by rw [intervalIntegral.integral_const_mul, hftc]
      _ ≤ a⁻¹ * T⁻¹ := mul_le_mul_of_nonneg_left (by linarith [inv_nonneg.mpr hM_pos.le])
            (inv_nonneg.mpr ha.le)
      _ = 1 / (a * T) := by field_simp
  calc ‖g M * v M - g T * v T - ∫ u in T..M, g' u * v u‖
      ≤ ‖g M * v M - g T * v T‖ + ‖∫ u in T..M, g' u * v u‖ := norm_sub_le _ _
    _ ≤ (‖g M * v M‖ + ‖g T * v T‖) + ‖∫ u in T..M, g' u * v u‖ :=
        add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ 3 / (a * T) := by
        linarith [htermM, htermT, hint_bound,
          show 1 / (a * T) + 1 / (a * T) + 1 / (a * T) = 3 / (a * T) by ring]

/-- **Uniform convergence of the truncated Frullani integral away from `t = 0`.**
For any `a > 0`, as `T → ∞`, the truncated integral
`∫ u in 0..T, frullaniKernel u * exp (-(I * t) * u)` converges uniformly on `{t : ℝ | a ≤ |t|}`
to `Complex.log (1 + I * t) - Complex.log (I * t)`. -/
theorem tendstoUniformlyOn_intervalIntegral_frullaniKernel {a : ℝ} (ha : 0 < a) :
    TendstoUniformlyOn
      (fun T : ℝ ↦ fun t : ℝ ↦ ∫ u in (0 : ℝ)..T, frullaniKernel u * cexp (-(I * t) * u))
      (fun t : ℝ ↦ Complex.log (1 + I * t) - Complex.log (I * t))
      atTop {t : ℝ | a ≤ |t|} := by
  have hbound_zero : ∀ T : ℝ, 1 ≤ T → ∀ t : ℝ, a ≤ |t| →
      ‖(Complex.log (1 + I * t) - Complex.log (I * t)) -
        ∫ u in (0 : ℝ)..T, frullaniKernel u * cexp (-(I * t) * u)‖ ≤ 3 / (a * T) := by
    intro T hT t ht
    have hbound_pos : ∀ σ : ℝ, 0 < σ →
        ‖(Complex.log (((σ : ℂ) + I * t) + 1) - Complex.log ((σ : ℂ) + I * t)) -
          ∫ u in (0 : ℝ)..T, frullaniKernel u * cexp (-((σ : ℂ) + I * t) * u)‖ ≤ 3 / (a * T) := by
      intro σ hσ
      set z : ℂ := (σ : ℂ) + I * t
      have hz_re : 0 < z.re := by simpa [z] using hσ
      have hint_Ici : IntegrableOn (fun u : ℝ ↦ frullaniKernel u * cexp (-z * u)) (Ici 0) volume :=
        integrableOn_mul_cexp_neg_mul measurable_frullaniKernel.aestronglyMeasurable
          (fun u hu ↦ norm_frullaniKernel_le_one u (mem_Ici.mp hu)) hz_re
      have hlim_M : Tendsto (fun M : ℝ ↦
          (∫ u in (0 : ℝ)..M, frullaniKernel u * cexp (-z * u)) -
            ∫ u in (0 : ℝ)..T, frullaniKernel u * cexp (-z * u))
          atTop (𝓝 ((Complex.log (z + 1) - Complex.log z) -
            ∫ u in (0 : ℝ)..T, frullaniKernel u * cexp (-z * u))) := by
        have h1 := intervalIntegral_tendsto_integral_Ioi 0
          (hint_Ici.mono_set Ioi_subset_Ici_self) tendsto_id
        rw [← integral_Ici_eq_integral_Ioi, integral_frullaniKernel_mul_cexp_neg_mul hz_re] at h1
        exact h1.sub_const _
      refine le_of_tendsto hlim_M.norm ?_
      filter_upwards [eventually_ge_atTop T] with M hTM
      have hi0T : IntervalIntegrable (fun u : ℝ ↦ frullaniKernel u * cexp (-z * u)) volume 0 T :=
        (hint_Ici.mono_set (by
          rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ T)]
          exact fun u hu ↦ hu.1)).intervalIntegrable
      have hiTM : IntervalIntegrable (fun u : ℝ ↦ frullaniKernel u * cexp (-z * u)) volume T M :=
        (hint_Ici.mono_set (by
          rw [uIcc_of_le hTM]
          exact fun _ hu ↦ show (0 : ℝ) ≤ _ by linarith [hu.1])).intervalIntegrable
      rw [← intervalIntegral.integral_add_adjacent_intervals hi0T hiTM, add_sub_cancel_left]
      exact norm_integral_frullaniKernel_tail_le ha ht hσ.le hT hTM
    have ht_ne : t ≠ 0 := fun h ↦ by simp [h] at ht; linarith
    have hcont_log1 : ContinuousAt (fun σ : ℝ ↦ Complex.log (((σ : ℂ) + I * t) + 1)) 0 :=
      (Complex.hasDerivAt_log ((by simp [add_comm] : ((0 : ℝ) : ℂ) + I * t + 1 = 1 + I * t).symm ▸
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simp)))).continuousAt.comp (by fun_prop)
    have hcont_log0 : ContinuousAt (fun σ : ℝ ↦ Complex.log ((σ : ℂ) + I * t)) 0 :=
      (Complex.hasDerivAt_log ((by simp : ((0 : ℝ) : ℂ) + I * t = I * t).symm ▸
        Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using ht_ne)))).continuousAt.comp
        (by fun_prop)
    have hcont_int : ContinuousAt
        (fun σ : ℝ ↦ ∫ u in (0 : ℝ)..T, frullaniKernel u * cexp (-((σ : ℂ) + I * t) * u)) 0 :=
      (differentiable_intervalIntegral_mul_cexp_neg_mul
        (f := frullaniKernel) (a := 0) (b := T)).continuous.continuousAt.comp
        (by fun_prop : Continuous fun σ : ℝ ↦ (σ : ℂ) + I * t).continuousAt
    have hlim_σ : Tendsto (fun σ : ℝ ↦
        ‖(Complex.log (((σ : ℂ) + I * t) + 1) - Complex.log ((σ : ℂ) + I * t)) -
          ∫ u in (0 : ℝ)..T, frullaniKernel u * cexp (-((σ : ℂ) + I * t) * u)‖)
        (𝓝[>] (0 : ℝ))
        (𝓝 ‖(Complex.log (1 + I * t) - Complex.log (I * t)) -
          ∫ u in (0 : ℝ)..T, frullaniKernel u * cexp (-(I * t) * u)‖) := by
      simpa [add_comm (I * (t : ℂ)) (1 : ℂ)] using
        ((hcont_log1.sub hcont_log0).sub hcont_int).norm.tendsto.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto hlim_σ (eventually_nhdsWithin_of_forall fun σ hσ ↦ hbound_pos σ hσ)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hlim_bound : Tendsto (fun T : ℝ ↦ 3 / (a * T)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (3 : ℝ))).div_atTop (tendsto_id.const_mul_atTop ha)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hlim_bound.eventually (gt_mem_nhds hε)]
    with T hT hTε t ht
  rw [dist_eq_norm]
  exact (hbound_zero T hT t ht).trans_lt hTε

/-- Holomorphic logarithm of the regularized Dedekind zeta function `(s - 1) ζ_K(s)` on an open
neighborhood `Ω₀` of `{s | 1 ≤ s.re}`, matching `log (s - 1) + 1.primePowSum s` on `Re s > 1`. -/
private lemma exists_log_regularized_dedekindZeta :
    ∃ Ω₀ : Set ℂ, IsOpen Ω₀ ∧ {s : ℂ | 1 ≤ s.re} ⊆ Ω₀ ∧
      ∃ L₀ : ℂ → ℂ, DifferentiableOn ℂ L₀ Ω₀ ∧
        (∀ s : ℂ, s.re = 1 → s ≠ 1 → Complex.exp (L₀ s) = (s - 1) * dedekindZetaC K s) ∧
        Set.EqOn L₀ (fun s ↦ Complex.log (s - 1) + (1 : UnitaryIdealWeight K).1.primePowSum s)
          {s : ℂ | 1 < s.re} := by
  obtain ⟨G₀, hG₀_diff, hG₀_eq⟩ := exists_differentiableOn_eq_dedekindZeta_sub K
  let V : Set ℂ := {s : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re}
  have hV_open : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
  have hV_cover : {s : ℂ | 1 ≤ s.re} ⊆ V :=
    setOf_one_le_re_subset_setOf_one_sub_one_div_finrank_lt_re K
  let H : ℂ → ℂ := fun s ↦ (s - 1) * G₀ s + (dedekindZeta_residue K : ℂ)
  have hH_diff : DifferentiableOn ℂ H V :=
    ((differentiable_id.sub_const 1).differentiableOn.mul hG₀_diff).add_const _
  have hH_gt1 : ∀ s : ℂ, 1 < s.re → H s = (s - 1) * dedekindZeta K s := fun s hs ↦ by
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [h] at hs
    simp only [H, hG₀_eq s hs, mul_sub, mul_div_cancel₀ _ hs1, sub_add_cancel]
  have hH_on_line : ∀ s : ℂ, s.re = 1 → s ≠ 1 → H s = (s - 1) * dedekindZetaC K s := by
    intro s _ hs1
    have hH_cont : ContinuousAt H s := (hH_diff.differentiableAt (hV_open.mem_nhds
      (hV_cover (show 1 ≤ s.re by linarith)))).continuousAt
    have hζ_cont : ContinuousAt (fun z : ℂ ↦ (z - 1) * dedekindZetaC K z) s :=
      (continuousAt_id.sub continuousAt_const).mul
        (analyticOnNhd_dedekindZetaC_compl_one (K := K) s hs1).continuousAt
    have hadd_lim : Tendsto (fun ε : ℝ ↦ s + (ε : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 s) := by
      simpa using (by fun_prop : Continuous fun ε : ℝ ↦ s + (ε : ℂ)).continuousAt (x := (0 : ℝ))
        |>.tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique (hH_cont.tendsto.comp hadd_lim)
      ((hζ_cont.tendsto.comp hadd_lim).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hre : 1 < (s + (ε : ℂ)).re := by
      have hε' : 0 < ε := hε
      simp only [add_re, ofReal_re]
      linarith
    simp only [Function.comp_apply]
    rw [hH_gt1 _ hre, dedekindZetaC_eq_dedekindZeta hre]
  have hH_ne : ∀ s : ℂ, 1 ≤ s.re → H s ≠ 0 := by
    intro s hs
    rcases lt_or_eq_of_le hs with hgt | heq
    · rw [hH_gt1 s hgt]
      have hsum := summable_idealTerm_of_unitary_of_one_lt_re (1 : UnitaryIdealWeight K) hgt
      rw [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] at hsum
      refine mul_ne_zero (sub_ne_zero.mpr fun h ↦ by simp [h] at hgt) ?_
      rw [dedekindZeta_eq_LSeries_normCoeff_one,
        ← UnitaryIdealWeight.toIdealArithmeticFunction_one,
        UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
      exact (1 : UnitaryIdealWeight K).1.LSeries_ne_zero_of_summable_idealTerm hsum
    · by_cases hs1 : s = 1
      · subst hs1
        simp only [H, sub_self, zero_mul, zero_add]
        exact Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_pos K).ne'
      · rw [hH_on_line s heq.symm hs1]
        exact mul_ne_zero (sub_ne_zero.mpr hs1) (ne_zero_of_eqOn_dedekindZeta heq.symm hs1
          (analyticOnNhd_dedekindZetaC_compl_one (K := K) s hs1).differentiableAt
          (fun _ hz ↦ dedekindZetaC_eq_dedekindZeta hz))
  let w : UnitaryIdealWeight K := 1
  let logInit : ℂ → ℂ := fun s ↦ Complex.log (s - 1) + w.1.primePowSum s
  have hlogInit_diff : DifferentiableOn ℂ logInit {s : ℂ | 1 < s.re} := fun z hz ↦ by
    have hslit : z - 1 ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr
      (Or.inl (by simp only [sub_re, one_re]; linarith [Set.mem_ofPred_eq.mp hz]))
    have h1 := (Complex.hasDerivAt_log hslit).differentiableAt.comp z
      (differentiableAt_id.sub (differentiableAt_const 1))
    have h2 := (w.1.hasDerivAt_primePowSum w.norm_le_one (C := dedekindZeta K) (fun _ _ ↦ by
      rw [← UnitaryIdealWeight.toIdealArithmeticFunction_eq_val w,
        UnitaryIdealWeight.toIdealArithmeticFunction_one, dedekindZeta_eq_LSeries_normCoeff_one])
      hz).differentiableAt
    exact (h1.add h2).differentiableWithinAt
  have hlogInit_exp : Set.EqOn (Complex.exp ∘ logInit) H {s : ℂ | 1 < s.re} := fun s hs ↦ by
    simp only [Function.comp_apply, logInit, Complex.exp_add]
    have hsum := summable_idealTerm_of_unitary_of_one_lt_re w hs
    rw [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] at hsum
    rw [Complex.exp_log (sub_ne_zero.mpr fun h ↦ by simp [h] at hs), w.1.primePowSum_def,
      w.1.exp_tsum_prime_pow_eq_LSeries hsum,
      ← UnitaryIdealWeight.toIdealArithmeticFunction_eq_val w,
      UnitaryIdealWeight.toIdealArithmeticFunction_one, ← dedekindZeta_eq_LSeries_normCoeff_one,
      hH_gt1 s hs]
  obtain ⟨Ω₀, hΩ₀, hΩ₀_cover, L₀, hL₀_diff, hL₀_exp, hL₀_eq⟩ :=
    TauCeti.exists_differentiableOn_eqOn_exp_comp_le_re hV_open hV_cover hH_diff hH_ne
      hlogInit_diff hlogInit_exp
  exact ⟨Ω₀, hΩ₀, hΩ₀_cover, L₀, hL₀_diff,
    fun s hs_re hs1 ↦ (hL₀_exp (hΩ₀_cover (show 1 ≤ s.re by linarith))).trans
      (hH_on_line s hs_re hs1), hL₀_eq⟩

/-- **Uniform-on-compacts boundary Euler product for the Dedekind zeta function away from `s = 1`.**
For every number field `K`, every finite set `S` of height-one primes, and every compact set
`K₀ ⊆ ℝ` with `0 ∉ K₀`, the deleted norm-ordered Euler products converge uniformly on `K₀` to
`dedekindZetaC K (1 + I * t) * ∏ P ∈ S, (1 - N(P) ^ (-(1 + I * t)))`. -/
theorem tendstoUniformlyOn_orderedEulerProduct_dedekindZetaC
    (S : Finset (HeightOneSpectrum (𝓞 K))) {K₀ : Set ℝ} (hK : IsCompact K₀)
    (h0 : (0 : ℝ) ∉ K₀) :
    TendstoUniformlyOn
      (fun N : ℕ ↦ fun t : ℝ ↦
        ∏ P ∈ primesLE K N with P ∉ S,
          (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-(1 + I * t)))⁻¹)
      (fun t : ℝ ↦
        dedekindZetaC K (1 + I * t) *
          ∏ P ∈ S, (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-(1 + I * t))))
      atTop K₀ := by
  obtain ⟨Ω₀, hΩ₀, hΩ₀_cover, L₀, hL₀_diff, hL₀_line, hL₀_eq⟩ :=
    exists_log_regularized_dedekindZeta (K := K)
  let w : UnitaryIdealWeight K := 1
  let a : ℕ → ℂ := normCoeff K (eulerLogIdealFn w)
  have ha_bound : ∀ n, 1 ≤ n → ‖a n‖ ≤ (Module.finrank ℚ K : ℝ) :=
    fun n _ ↦ norm_normCoeff_eulerLogIdealFn_le w n
  let Ω : Set ℂ := Ω₀ ∩ {s : ℂ | 0 < s.re}
  let F : ℂ → ℂ := fun s ↦ L₀ s - Complex.log s
  have hF_diff : DifferentiableOn ℂ F Ω :=
    (hL₀_diff.mono inter_subset_left).sub fun _ hz ↦
      (Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl hz.2))).differentiableAt
        |>.differentiableWithinAt
  let f : ℝ → ℝ → ℂ := fun t u ↦ (a ⌊Real.exp u⌋₊ - frullaniKernel u) * cexp (-(I * t) * u)
  let G : ℝ → ℂ → ℂ := fun t z ↦ F (z + 1 + I * t) + stepCorrection a (z + I * t)
  have hnewman : TendstoUniformlyOn
      (fun T : ℝ ↦ fun t : ℝ ↦ ∫ u in (0 : ℝ)..T, f t u) (fun t : ℝ ↦ G t 0) atTop K₀ := by
    refine tendstoUniformlyOn_newmanLaplace_param (M := (Module.finrank ℚ K : ℝ) + 1) ?_ ?_ ?_ ?_
    · exact fun t _ ↦ (((measurable_from_nat.comp Real.measurable_exp.nat_floor).sub
        measurable_frullaniKernel).aestronglyMeasurable).mul
        (by fun_prop : Continuous fun u : ℝ ↦ cexp (-(I * t) * u)).aestronglyMeasurable
    · intro t _ u hu
      have hexp : ‖cexp (-(I * t) * u)‖ = 1 := by rw [Complex.norm_exp]; simp
      rw [show f t u = (a ⌊Real.exp u⌋₊ - frullaniKernel u) * cexp (-(I * t) * u) from rfl,
        norm_mul, hexp, mul_one]
      exact (norm_sub_le _ _).trans (add_le_add
        (ha_bound _ (Nat.le_floor (by simpa using Real.one_le_exp (mem_Ici.mp hu))))
        (norm_frullaniKernel_le_one u (mem_Ici.mp hu)))
    · intro t _ z hz
      set zt : ℂ := z + I * t
      have hzt_re : 0 < zt.re := by simpa [zt] using hz
      have hrew : ∀ u : ℝ, f t u * cexp (-z * u) =
          a ⌊Real.exp u⌋₊ * cexp (-zt * u) - frullaniKernel u * cexp (-zt * u) := fun u ↦ by
        simp only [f, zt, sub_mul, mul_assoc, ← Complex.exp_add]
        congr 2 <;> congr 1 <;> ring
      simp_rw [hrew]
      have hint1 : IntegrableOn (fun u : ℝ ↦ a ⌊Real.exp u⌋₊ * cexp (-zt * u)) (Ici 0) volume :=
        integrableOn_mul_cexp_neg_mul
          (measurable_from_nat.comp Real.measurable_exp.nat_floor).aestronglyMeasurable
          (fun u hu ↦ ha_bound _ (Nat.le_floor (by simpa using Real.one_le_exp (mem_Ici.mp hu))))
          hzt_re
      have hint2 : IntegrableOn (fun u : ℝ ↦ frullaniKernel u * cexp (-zt * u)) (Ici 0) volume :=
        integrableOn_mul_cexp_neg_mul measurable_frullaniKernel.aestronglyMeasurable
          (fun u hu ↦ norm_frullaniKernel_le_one u (mem_Ici.mp hu)) hzt_re
      rw [integral_sub hint1 hint2, integral_floor_exp_mul_cexp_neg_mul ha_bound hzt_re,
        integral_frullaniKernel_mul_cexp_neg_mul hzt_re]
      have h1 : 1 < (z + 1 + I * t).re := by simpa using hz
      rw [show zt + 1 = z + 1 + I * t by simp only [zt]; ring,
        (LSeriesHasSum_normCoeff_eulerLogIdealFn w h1).LSeries_eq]
      have hL0 := hL₀_eq h1
      simp only [show (z + 1 + I * t) - 1 = zt by simp only [zt]; ring] at hL0
      simp only [G, F, hL0, zt]
      ring
    · exact fun _ hR ↦ exists_uniform_newmanDetour_shift ha_bound
        (hΩ₀.inter (isOpen_lt continuous_const Complex.continuous_re))
        (fun s hs ↦ ⟨hΩ₀_cover hs, show 0 < s.re by linarith [Set.mem_ofPred_eq.mp hs]⟩)
        hF_diff hK hR
  obtain ⟨a₀, ha₀_pos, ha₀_le⟩ : ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ t ∈ K₀, a₀ ≤ |t| := by
    rcases K₀.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun _ h ↦ h.elim⟩
    · obtain ⟨t₀, ht₀, hmin⟩ := hK.exists_isMinOn hne continuous_abs.continuousOn
      exact ⟨|t₀|, abs_pos.mpr (fun h ↦ h0 (h ▸ ht₀)), fun t ht ↦ hmin ht⟩
  have hadd_unif : TendstoUniformlyOn
      (fun T : ℝ ↦ fun t : ℝ ↦
        ∫ u in (0 : ℝ)..T, a ⌊Real.exp u⌋₊ * cexp (-(I * t) * u))
      (fun t : ℝ ↦ (L₀ (1 + I * t) - Complex.log (I * t)) + stepCorrection a (I * t))
      atTop K₀ := by
    have hsum :=
      hnewman.add ((tendstoUniformlyOn_intervalIntegral_frullaniKernel ha₀_pos).mono ha₀_le)
    refine (hsum.congr_right fun t _ ↦ by
      simp only [Pi.add_apply, G, F, zero_add]; ring).congr ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT t _
    simp only [Pi.add_apply]
    have hint1 : IntervalIntegrable (fun u : ℝ ↦ a ⌊Real.exp u⌋₊ * cexp (-(I * t) * u))
        volume 0 T :=
      intervalIntegrable_mul_cexp_neg_I hT
        (measurable_from_nat.comp Real.measurable_exp.nat_floor).aestronglyMeasurable
        (fun u hu ↦ ha_bound _ (Nat.le_floor (by simpa using Real.one_le_exp hu))) t
    have hint2 := intervalIntegrable_mul_cexp_neg_I hT
      measurable_frullaniKernel.aestronglyMeasurable norm_frullaniKernel_le_one t
    have hrew : ∀ u : ℝ, f t u =
        a ⌊Real.exp u⌋₊ * cexp (-(I * t) * u) - frullaniKernel u * cexp (-(I * t) * u) :=
      fun u ↦ by simp only [f, sub_mul]
    simp_rw [hrew]
    rw [intervalIntegral.integral_sub hint1 hint2, sub_add_cancel]
  have hdir := tendstoUniformlyOn_dirichlet_of_tendstoUniformlyOn_stepIntegral ha_bound hK hadd_unif
  have hw_one : ∀ (P : HeightOneSpectrum (𝓞 K)) (t : ℝ),
      w.1 P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ (1 + I * t) =
        (Ideal.absNorm P.asIdeal : ℂ) ^ (-(1 + I * t)) := fun P t ↦ by
    simp only [w, UnitaryIdealWeight.val_one, MultiplicativeIdealWeight.one_apply, P.ne_bot,
      ↓reduceIte, one_div, Complex.cpow_neg]
  refine ((tendstoUniformlyOn_orderedEulerProduct_of_tendstoUniformlyOn_eulerLog w hK hdir S)
    |>.congr_right fun t ht ↦ ?_).congr
      (Eventually.of_forall fun _ _ _ ↦ Finset.prod_congr rfl fun P _ ↦ by rw [hw_one P _])
  have hIt_ne : I * (t : ℂ) ≠ 0 :=
    mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr fun h ↦ h0 (h ▸ ht))
  have hexpL :
      Complex.exp (L₀ (1 + I * t) - Complex.log (I * t)) = dedekindZetaC K (1 + I * t) := by
    rw [Complex.exp_sub, hL₀_line (1 + I * t) (by simp) (fun h ↦ hIt_ne (by linear_combination h)),
      Complex.exp_log hIt_ne, show (1 : ℂ) + I * t - 1 = I * t by ring,
      mul_div_cancel_left₀ _ hIt_ne]
  rw [hexpL]
  exact congrArg (dedekindZetaC K (1 + I * t) * ·)
    (Finset.prod_congr rfl fun P _ ↦ by rw [hw_one P t])

/-- **Shifted uniform-on-compacts boundary Euler product for the Dedekind zeta function.**
For every number field `K`, every `x₀ : ℝ`, every finite set `S` of height-one primes, and every
compact set `K₀ ⊆ ℝ` with `-x₀ ∉ K₀`, the deleted norm-ordered Euler products at
`1 + I * (t + x₀)` converge uniformly on `K₀` to
`dedekindZetaC K (1 + I * (t + x₀)) * ∏ P ∈ S, (1 - N(P) ^ (-(1 + I * (t + x₀))))`. -/
theorem tendstoUniformlyOn_orderedEulerProduct_dedekindZetaC_shift
    (x₀ : ℝ) (S : Finset (HeightOneSpectrum (𝓞 K))) {K₀ : Set ℝ} (hK : IsCompact K₀)
    (hx₀ : -x₀ ∉ K₀) :
    TendstoUniformlyOn
      (fun N : ℕ ↦ fun t : ℝ ↦
        ∏ P ∈ primesLE K N with P ∉ S,
          (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-(1 + I * ((t + x₀ : ℝ) : ℂ))))⁻¹)
      (fun t : ℝ ↦
        dedekindZetaC K (1 + I * ((t + x₀ : ℝ) : ℂ)) *
          ∏ P ∈ S, (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-(1 + I * ((t + x₀ : ℝ) : ℂ)))))
      atTop K₀ := by
  have h0' : (0 : ℝ) ∉ (fun t : ℝ ↦ t + x₀) '' K₀ := by
    rintro ⟨t, ht, htx⟩
    exact hx₀ ((show t = -x₀ by linarith) ▸ ht)
  exact ((tendstoUniformlyOn_orderedEulerProduct_dedekindZetaC (K := K) S
    (hK.image (continuous_id.add continuous_const)) h0').comp
    (fun t : ℝ ↦ t + x₀)).mono (Set.subset_preimage_image _ _)

end MainBoundaryEulerProducts

/-! ### Divergence and sharpness witnesses on `Re s = 1` -/

section DivergenceWitnesses

variable {K : Type*} [Field K] [NumberField K]

private lemma one_sub_inv_absNorm_pos (P : HeightOneSpectrum (𝓞 K)) :
    0 < 1 - (Ideal.absNorm P.asIdeal : ℝ)⁻¹ :=
  sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_two.trans_le (two_le_absNorm_asIdeal_real P)))

/-- **Failure of absolute convergence on `Re s = 1`.** For every number field `K` and every
`t : ℝ`, the family `P ↦ ‖N(P) ^ (-(1 + I * t))‖` is not summable over `HeightOneSpectrum (𝓞 K)`. -/
theorem not_summable_norm_absNorm_cpow_neg_one_line (t : ℝ) :
    ¬ Summable (fun P : HeightOneSpectrum (𝓞 K) ↦
      ‖(Ideal.absNorm P.asIdeal : ℂ) ^ (-(1 + I * t))‖) := by
  have hnorm_eq : (fun P : HeightOneSpectrum (𝓞 K) ↦
      ‖(Ideal.absNorm P.asIdeal : ℂ) ^ (-(1 + I * t))‖) =
      (fun P : HeightOneSpectrum (𝓞 K) ↦ (Ideal.absNorm P.asIdeal : ℝ) ^ (-1 : ℝ)) :=
    funext fun P ↦ by
      rw [Complex.norm_natCast_cpow_of_pos
        (lt_trans zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm P))]
      simp
  rw [hnorm_eq]
  intro hsum
  set C : ℝ := ∑' P : HeightOneSpectrum (𝓞 K), (Ideal.absNorm P.asIdeal : ℝ) ^ (-1 : ℝ)
  have hle : ∀ s : ℝ, 1 < s →
      (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s ≤ C := fun s hs ↦ by
    rw [NumberField.Set.primeIdealZetaSum_univ]
    exact Summable.tsum_le_tsum (fun P ↦ Real.rpow_le_rpow_of_exponent_le
      (one_le_two.trans (two_le_absNorm_asIdeal_real P)) (by linarith))
      (summable_absNorm_rpow_primes_of_one_lt hs) hsum
  obtain ⟨s, hs_gtC, hs_gt1⟩ :=
    ((tendsto_primeIdealZetaSum_univ_atTop (K := K)).eventually_gt_atTop C |>.and
      self_mem_nhdsWithin).exists
  exact not_lt_of_ge (hle s hs_gt1) hs_gtC

/-- **Failure of unconditional Euler product summability on `Re s = 1`.** For every Hecke character
`χ` of shift `1` (in particular any character on `relativeOneLine K A`), the local factor
deviations `P ↦ ‖heckeLocalEulerFactor χ P - 1‖` are not summable over `HeightOneSpectrum (𝓞 K)`. -/
theorem not_summable_norm_heckeLocalEulerFactor_sub_one_of_shift_eq_one
    {χ : HeckeCharacter K} (hσ : χ.shift = 1) :
    ¬ Summable (fun P : HeightOneSpectrum (𝓞 K) ↦ ‖heckeLocalEulerFactor χ P - 1‖) := by
  intro hsum
  let S₀ : Finset (HeightOneSpectrum (𝓞 K)) := (finiteConductorModulus χ.unitaryPart).support
  let g : HeightOneSpectrum (𝓞 K) → ℝ := fun P ↦
    if P ∈ S₀ then (2 / 3 : ℝ) * (Ideal.absNorm P.asIdeal : ℝ)⁻¹
    else ‖heckeLocalEulerFactor χ P - 1‖
  have hg_sum : Summable g := by
    let δ : HeightOneSpectrum (𝓞 K) → ℝ := fun P ↦
      if P ∈ S₀ then g P - ‖heckeLocalEulerFactor χ P - 1‖ else 0
    have hδ : Summable δ :=
      summable_of_ne_finset_zero (s := S₀) fun P hP ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h hP)
    exact (hsum.add hδ).congr fun P ↦ by by_cases hP : P ∈ S₀ <;> simp [g, δ, hP]
  have hg_le : ∀ P : HeightOneSpectrum (𝓞 K),
      (2 / 3 : ℝ) * (Ideal.absNorm P.asIdeal : ℝ)⁻¹ ≤ g P := by
    intro P
    by_cases hP : P ∈ S₀
    · simp [g, hP]
    · simp only [g, hP, ↓reduceIte]
      have hndvd : ¬ P.asIdeal ∣ χ.unitaryPart.finiteConductor := by
        simpa [S₀, mem_support_finiteConductorModulus_iff] using hP
      obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (P.adicCompletion K)
      have hϖval : Valued.v (ϖ : P.adicCompletion K) = WithZero.exp (-1) :=
        P.isUniformizer_iff_valued_eq_exp_neg_one.mp hϖ
      set w : ℂ := heckeMultiplicativeWeight χ.unitaryPart P.asIdeal /
        (Ideal.absNorm P.asIdeal : ℂ) ^ (χ.shift : ℂ)
      have hwt_norm : ‖heckeMultiplicativeWeight χ.unitaryPart P.asIdeal‖ = 1 := by
        rw [heckeMultiplicativeWeight_apply_prime χ.unitaryPart hndvd ϖ hϖval,
          norm_finiteComponent_uniformizer χ.unitaryPart P hϖ,
          HeckeCharacter.shift_unitaryPart, neg_zero, Real.rpow_zero]
      have hw_norm : ‖w‖ = (Ideal.absNorm P.asIdeal : ℝ)⁻¹ := by
        simp only [w, norm_div, hwt_norm, hσ, Complex.ofReal_one, Complex.cpow_one,
          Complex.norm_natCast, one_div]
      have htwo : (2 : ℝ) ≤ Ideal.absNorm P.asIdeal := two_le_absNorm_asIdeal_real P
      have hw_le_half : ‖w‖ ≤ 1 / 2 := by
        rw [hw_norm]
        exact (one_div (Ideal.absNorm P.asIdeal : ℝ)).symm ▸ one_div_le_one_div_of_le two_pos htwo
      have hw_ne1 : 1 - w ≠ 0 := sub_ne_zero.mpr fun h ↦ by
        have := congrArg norm h
        rw [norm_one, hw_norm] at this
        linarith
      have hfac_sub : heckeLocalEulerFactor χ P - 1 = w / (1 - w) := by
        rw [heckeLocalEulerFactor_def]
        change (1 - w)⁻¹ - 1 = w / (1 - w)
        field_simp [hw_ne1]
        ring
      have hden_le : ‖1 - w‖ ≤ 3 / 2 := by
        have h := norm_sub_le (1 : ℂ) w
        rw [norm_one] at h
        linarith
      have hden_pos : 0 < ‖1 - w‖ := norm_pos_iff.mpr hw_ne1
      rw [hfac_sub, norm_div, hw_norm]
      calc (2 / 3 : ℝ) * (Ideal.absNorm P.asIdeal : ℝ)⁻¹
          = (Ideal.absNorm P.asIdeal : ℝ)⁻¹ / (3 / 2) := by ring
        _ ≤ (Ideal.absNorm P.asIdeal : ℝ)⁻¹ / ‖1 - w‖ :=
            div_le_div_of_nonneg_left (inv_nonneg.mpr (Nat.cast_nonneg _)) hden_pos hden_le
  have hscaled : Summable (fun P : HeightOneSpectrum (𝓞 K) ↦
      (2 / 3 : ℝ) * (Ideal.absNorm P.asIdeal : ℝ)⁻¹) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hg_le hg_sum
  have hinv : Summable (fun P : HeightOneSpectrum (𝓞 K) ↦ (Ideal.absNorm P.asIdeal : ℝ)⁻¹) := by
    have hmul := hscaled.mul_left ((3 / 2 : ℝ))
    refine hmul.congr fun P ↦ by ring
  apply not_summable_norm_absNorm_cpow_neg_one_line (K := K) 0
  refine hinv.congr fun P ↦ ?_
  have hpos : 0 < Ideal.absNorm P.asIdeal :=
    lt_trans zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm P)
  rw [Complex.norm_natCast_cpow_of_pos hpos]
  simp [Real.rpow_neg_one]

/-- **Divergence of the ordered Dedekind Euler product at the pole `s = 1`.** For every number
field `K` and every finite set `S` of height-one primes, the norms of the deleted norm-ordered
Euler products at `s = 1` diverge to `+∞`. -/
theorem tendsto_norm_orderedEulerProduct_dedekindZeta_at_one_atTop
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Tendsto (fun N : ℕ ↦
        ‖∏ P ∈ primesLE K N with P ∉ S, (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-1 : ℂ))⁻¹‖)
      atTop atTop := by
  have hsum_top : Tendsto (fun x : ℝ ↦ primeSummatory K
      (fun v ↦ -Real.log (1 - (Ideal.absNorm v.asIdeal : ℝ)⁻¹)) x) atTop atTop :=
    (Tendsto.atTop_add (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
      (tendsto_primeSummatory_neg_log_one_sub_inv_absNorm_sub_log_log K)).congr
      fun _ ↦ by simp only [Function.comp_apply]; ring
  have hprod_full : Tendsto (fun N : ℕ ↦
      ∏ P ∈ primesLE K N, (1 - (Ideal.absNorm P.asIdeal : ℝ)⁻¹)⁻¹) atTop atTop := by
    refine ((Real.tendsto_exp_atTop.comp hsum_top).comp tendsto_natCast_atTop_atTop).congr
      fun N ↦ ?_
    simp only [Function.comp_apply, primeSummatory_apply, Real.exp_sum]
    refine Finset.prod_congr rfl fun P _ ↦ ?_
    rw [Real.exp_neg, Real.exp_log (one_sub_inv_absNorm_pos P)]
  set cS : ℝ := ∏ P ∈ S, (1 - (Ideal.absNorm P.asIdeal : ℝ)⁻¹)
  have hcS_pos : 0 < cS := Finset.prod_pos fun P _ ↦ one_sub_inv_absNorm_pos P
  refine (hprod_full.atTop_mul_const hcS_pos).congr' ?_
  filter_upwards [eventually_ge_atTop (S.sup (fun P ↦ Ideal.absNorm P.asIdeal))] with N hN
  have hreal_factor : ∀ P : HeightOneSpectrum (𝓞 K),
      ‖(1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-1 : ℂ))⁻¹‖ =
        (1 - (Ideal.absNorm P.asIdeal : ℝ)⁻¹)⁻¹ := fun P ↦ by
    rw [Complex.cpow_neg_one, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (one_sub_inv_absNorm_pos P).le)]
  rw [norm_prod]
  simp_rw [hreal_factor]
  have hsplit := prod_primesLE_eq_filter_notMem_mul S hN
    (fun P ↦ (1 - (Ideal.absNorm P.asIdeal : ℝ)⁻¹)⁻¹)
  rw [hsplit, Finset.prod_inv_distrib (s := S), mul_assoc, inv_mul_cancel₀ hcS_pos.ne', mul_one]

/-- **Failure of unconditional Euler product convergence at `s = 1`.** For every number field `K`
and every finite set `S` of height-one primes, the deleted Dedekind zeta Euler product at `s = 1`
is not unconditionally `Multipliable` over `HeightOneSpectrum (𝓞 K)`. -/
theorem not_multipliable_eulerFactor_dedekindZeta_at_one
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ¬ Multipliable (fun P : HeightOneSpectrum (𝓞 K) ↦
      if P ∈ S then (1 : ℂ) else (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-1 : ℂ))⁻¹) := by
  rintro ⟨a, ha⟩
  let g : HeightOneSpectrum (𝓞 K) → ℂ := fun P ↦
    if P ∈ S then 1 else (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-1 : ℂ))⁻¹
  have hprimes : Tendsto (fun N : ℕ ↦ primesLE K N) atTop atTop :=
    (tendsto_normLE_atTop (fun P : HeightOneSpectrum (𝓞 K) ↦ Ideal.absNorm P.asIdeal)).comp
      tendsto_natCast_atTop_atTop
  rw [HasProd, SummationFilter.unconditional_filter] at ha
  have htend : Tendsto (fun N : ℕ ↦ ‖∏ P ∈ primesLE K N, g P‖) atTop (𝓝 ‖a‖) :=
    (ha.comp hprimes).norm
  have hprod_eq (N : ℕ) :
      ∏ P ∈ primesLE K N, g P =
        ∏ P ∈ primesLE K N with P ∉ S, (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-1 : ℂ))⁻¹ := by
    rw [← Finset.prod_filter_mul_prod_filter_not (primesLE K N) (fun P ↦ P ∈ S) g,
      Finset.prod_eq_one (fun P hP ↦
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hP).2 h),
      one_mul]
    exact Finset.prod_congr rfl fun P hP ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hP).2
  have htend' : Tendsto (fun N : ℕ ↦
      ‖∏ P ∈ primesLE K N with P ∉ S, (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-1 : ℂ))⁻¹‖)
      atTop (𝓝 ‖a‖) := htend.congr fun N ↦ congrArg norm (hprod_eq N)
  exact not_tendsto_atTop_of_tendsto_nhds htend'
    (tendsto_norm_orderedEulerProduct_dedekindZeta_at_one_atTop S)

/-- Concrete witness on `ℚ`: for `c = ‖·‖ ^ (1 + 2i) ∈ relativeOneLine ℚ 1`, the local factor
deviations `‖heckeLocalEulerFactor c P - 1‖` are not summable. -/
theorem not_summable_norm_heckeLocalEulerFactor_sub_one_rat_witness :
    let c := HeckeCharacter.normPow ℚ (1 + I * 2)
    c ∈ relativeOneLine ℚ 1 ∧
      ¬ Summable (fun P : HeightOneSpectrum (𝓞 ℚ) ↦ ‖heckeLocalEulerFactor c P - 1‖) :=
  ⟨normPow_one_add_I_mul_two_mem_relativeOneLine_rat,
    not_summable_norm_heckeLocalEulerFactor_sub_one_of_shift_eq_one
      (shift_eq_one_of_mem_relativeOneLine normPow_one_add_I_mul_two_mem_relativeOneLine_rat)⟩

end DivergenceWitnesses

end IdelicZeta
