module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Kaniadakis $\kappa$-Deformed Special Functions and Algebra

This module formalizes the one-parameter Kaniadakis $\kappa$-deformation of the exponential,
logarithmic, algebraic, and integral calculus on $\mathbb{R}$, extended continuously at
$\kappa = 0$ to the standard exponential, natural logarithm, and Euclidean operations:

1. **$\kappa$-numbers and dual $\kappa$-numbers**:
   $x_{\{\kappa\}} = \kappa^{-1}\mathrm{arsinh}(\kappa x)$ (`Real.kNum`) and
   $u^{\{\kappa\}} = \kappa^{-1}\sinh(\kappa u)$ (`Real.kDualNum`), forming
   mutually inverse smooth order-isomorphisms and homeomorphisms of $\mathbb{R}$, with derivatives
   $(1 + \kappa^2 x^2)^{-1/2}$ and $\cosh(\kappa u) = \sqrt{1 + \kappa^2 (u^{\{\kappa\}})^2}$
   and limits $x_{\{\kappa\}} \to x$, $u^{\{\kappa\}} \to u$ as $\kappa \to 0$.
2. **$\kappa$-exponential and $\kappa$-logarithm**:
   $\exp_\kappa(x) = \exp(x_{\{\kappa\}}) = (\sqrt{1 + \kappa^2 x^2} + \kappa x)^{1/\kappa}$
   (`Real.kExp`) and $\ln_\kappa(x) = (\ln x)^{\{\kappa\}} = (x^\kappa - x^{-\kappa})/(2\kappa)$
   (`Real.kLog`), mutually inverse on $\mathbb{R}$ and $(0, \infty)$, with exact derivatives,
   $\kappa \to 0$ limits, small-argument comparison at $0$ and $1$, and power-law tail
   asymptotics as $x \to \pm \infty$ and $x \to 0^+$.
3. **$\kappa$-deformed arithmetic and $\kappa$-integral substitution**:
   $x \oplus_\kappa y = x\sqrt{1 + \kappa^2 y^2} + y\sqrt{1 + \kappa^2 x^2}$ (`Real.kAdd`) and
   $x \otimes_\kappa y = (x_{\{\kappa\}} y_{\{\kappa\}})^{\{\kappa\}}$ (`Real.kMul`), satisfying
   commutative ring laws transported by `Real.kNumEquiv`, the exponential homomorphism law
   $\exp_\kappa(x \oplus_\kappa y) = \exp_\kappa(x)\exp_\kappa(y)$, and the $\kappa$-differential
   substitution rule $\int_a^b f(x)\,(1 + \kappa^2 x^2)^{-1/2}\,\mathrm{d}x =
   \int_{a_{\{\kappa\}}}^{b_{\{\kappa\}}} f(u^{\{\kappa\}})\,\mathrm{d}u$.

## Main declarations

* `Real.kNum`, `Real.kDualNum`, `Real.kNumEquiv`, `Real.kNumOrderIso`, `Real.kNumHomeomorph`,
  `Real.hasDerivAt_kNum`, `Real.hasDerivAt_kDualNum`, `Real.tendsto_kNum_param_zero`,
  `Real.tendsto_kDualNum_param_zero`: Kaniadakis $\kappa$-numbers and their duals.
* `Real.kExp`, `Real.kExp_eq_rpow`, `Real.kExp_pos`, `Real.kExp_neg`, `Real.hasDerivAt_kExp`,
  `Real.hasDerivAt_kExp_neg`, `Real.tendsto_kExp_param_zero`, `Real.tendsto_kExp_div_exp_zero`,
  `Real.tendsto_kExp_div_rpow_atTop`, `Real.tendsto_kExp_div_rpow_atBot`: the $\kappa$-exponential
  and its calculus and asymptotic properties.
* `Real.kLog`, `Real.kLog_eq_rpow_div`, `Real.kLog_inv`, `Real.kLog_kExp`, `Real.kExp_kLog`,
  `Real.hasDerivAt_kLog`, `Real.tendsto_kLog_param_zero`, `Real.tendsto_kLog_div_log_one`,
  `Real.tendsto_kLog_atTop`, `Real.tendsto_kLog_nhdsGT_zero`: the $\kappa$-logarithm.
* `Real.kAdd`, `Real.kAdd_eq_sqrt`, `Real.kMul`, `Real.kExp_kAdd`, `Real.kLog_mul`,
  `Real.intervalIntegral_div_sqrt_eq_kNum_sub`, `Real.intervalIntegral_mul_div_sqrt_eq`:
  $\kappa$-algebra operations and $\kappa$-integral change of variables.
-/

public section

open Filter Set
open scoped Topology intervalIntegral

namespace Real

/-! ### 1. Kaniadakis $\kappa$-Numbers and Dual $\kappa$-Numbers -/

/-- The Kaniadakis $\kappa$-number $x_{\{\kappa\}} = \kappa^{-1}\mathrm{arsinh}(\kappa x)$ for
$\kappa \ne 0$, extended continuously at $\kappa = 0$ by $x_{\{0\}} = x$. -/
@[expose]
noncomputable def kNum (κ x : ℝ) : ℝ :=
  if κ = 0 then x else arsinh (κ * x) / κ

/-- Function-level unfolding of `Real.kNum`. -/
theorem kNum_def (κ : ℝ) :
    kNum κ = fun x ↦ if κ = 0 then x else arsinh (κ * x) / κ :=
  rfl

/-- At $\kappa = 0$, $x_{\{0\}} = x$. -/
@[simp]
theorem kNum_zero_param (x : ℝ) : kNum 0 x = x := by
  simp [kNum_def]

/-- At $x = 0$, $0_{\{\kappa\}} = 0$. -/
@[simp]
theorem kNum_zero (κ : ℝ) : kNum κ 0 = 0 := by
  by_cases hκ : κ = 0 <;> simp [kNum_def, hκ]

/-- Evenness in the deformation parameter: $x_{\{-\kappa\}} = x_{\{\kappa\}}$. -/
@[simp]
theorem kNum_neg_param (κ x : ℝ) : kNum (-κ) x = kNum κ x := by
  by_cases hκ : κ = 0
  · simp [hκ]
  · simp [kNum_def, hκ, neg_mul, arsinh_neg, neg_div_neg_eq]

/-- Oddness in the argument: $(-x)_{\{\kappa\}} = -x_{\{\kappa\}}$. -/
@[simp]
theorem kNum_neg (κ x : ℝ) : kNum κ (-x) = -kNum κ x := by
  by_cases hκ : κ = 0
  · simp [hκ]
  · simp [kNum_def, hκ, mul_neg, arsinh_neg, neg_div]

/-- The dual Kaniadakis $\kappa$-number $u^{\{\kappa\}} = \kappa^{-1}\sinh(\kappa u)$ for
$\kappa \ne 0$, extended continuously at $\kappa = 0$ by $u^{\{0\}} = u$. -/
@[expose]
noncomputable def kDualNum (κ u : ℝ) : ℝ :=
  if κ = 0 then u else sinh (κ * u) / κ

/-- Function-level unfolding of `Real.kDualNum`. -/
theorem kDualNum_def (κ : ℝ) :
    kDualNum κ = fun u ↦ if κ = 0 then u else sinh (κ * u) / κ :=
  rfl

/-- At $\kappa = 0$, $u^{\{0\}} = u$. -/
@[simp]
theorem kDualNum_zero_param (u : ℝ) : kDualNum 0 u = u := by
  simp [kDualNum_def]

/-- At $u = 0$, $0^{\{\kappa\}} = 0$. -/
@[simp]
theorem kDualNum_zero (κ : ℝ) : kDualNum κ 0 = 0 := by
  by_cases hκ : κ = 0 <;> simp [kDualNum_def, hκ]

/-- Evenness in the deformation parameter: $u^{\{-\kappa\}} = u^{\{\kappa\}}$. -/
@[simp]
theorem kDualNum_neg_param (κ u : ℝ) : kDualNum (-κ) u = kDualNum κ u := by
  by_cases hκ : κ = 0
  · simp [hκ]
  · simp [kDualNum_def, hκ, neg_mul, sinh_neg, neg_div_neg_eq]

/-- Oddness in the argument: $(-u)^{\{\kappa\}} = -u^{\{\kappa\}}$. -/
@[simp]
theorem kDualNum_neg (κ u : ℝ) : kDualNum κ (-u) = -kDualNum κ u := by
  by_cases hκ : κ = 0
  · simp [hκ]
  · simp [kDualNum_def, hκ, mul_neg, sinh_neg, neg_div]

/-- Left inversion: $(x_{\{\kappa\}})^{\{\kappa\}} = x$. -/
@[simp]
theorem kDualNum_kNum (κ x : ℝ) : kDualNum κ (kNum κ x) = x := by
  by_cases hκ : κ = 0
  · simp [hκ]
  · simp [kDualNum_def, kNum_def, hκ, mul_div_cancel₀ _ hκ, sinh_arsinh]

/-- Right inversion: $(u^{\{\kappa\}})_{\{\kappa\}} = u$. -/
@[simp]
theorem kNum_kDualNum (κ u : ℝ) : kNum κ (kDualNum κ u) = u := by
  by_cases hκ : κ = 0
  · simp [hκ]
  · simp [kDualNum_def, kNum_def, hκ, mul_div_cancel₀ _ hκ, arsinh_sinh]

/-- Equivalence `ℝ ≃ ℝ` pairing `kNum κ` and `kDualNum κ`. -/
noncomputable def kNumEquiv (κ : ℝ) : ℝ ≃ ℝ where
  toFun := kNum κ
  invFun := kDualNum κ
  left_inv := kDualNum_kNum κ
  right_inv := kNum_kDualNum κ

/-- Pointwise evaluation of `Real.kNumEquiv`. -/
@[simp]
theorem kNumEquiv_apply (κ x : ℝ) : kNumEquiv κ x = kNum κ x := by rfl

/-- Pointwise inverse evaluation of `Real.kNumEquiv`. -/
@[simp]
theorem kNumEquiv_symm_apply (κ u : ℝ) : (kNumEquiv κ).symm u = kDualNum κ u := by rfl

private lemma kNum_strictMono_pos {κ : ℝ} (hκ : 0 < κ) : StrictMono (kNum κ) := by
  intro x y hxy
  simp only [kNum_def, hκ.ne', ↓reduceIte]
  exact div_lt_div_of_pos_right (arsinh_lt_arsinh.mpr (mul_lt_mul_of_pos_left hxy hκ)) hκ

/-- Strict monotonicity of $x \mapsto x_{\{\kappa\}}$ on $\mathbb{R}$. -/
theorem strictMono_kNum (κ : ℝ) : StrictMono (kNum κ) := by
  rcases lt_trichotomy κ 0 with hκ | rfl | hκ
  · intro x y hxy
    rw [← kNum_neg_param κ x, ← kNum_neg_param κ y]
    exact kNum_strictMono_pos (neg_pos.mpr hκ) hxy
  · intro x y hxy
    simpa only [kNum_zero_param] using hxy
  · exact kNum_strictMono_pos hκ

private lemma kDualNum_strictMono_pos {κ : ℝ} (hκ : 0 < κ) : StrictMono (kDualNum κ) := by
  intro u v huv
  simp only [kDualNum_def, hκ.ne', ↓reduceIte]
  exact div_lt_div_of_pos_right (sinh_strictMono (mul_lt_mul_of_pos_left huv hκ)) hκ

/-- Strict monotonicity of $u \mapsto u^{\{\kappa\}}$ on $\mathbb{R}$. -/
theorem strictMono_kDualNum (κ : ℝ) : StrictMono (kDualNum κ) := by
  rcases lt_trichotomy κ 0 with hκ | rfl | hκ
  · intro u v huv
    rw [← kDualNum_neg_param κ u, ← kDualNum_neg_param κ v]
    exact kDualNum_strictMono_pos (neg_pos.mpr hκ) huv
  · intro u v huv
    simpa only [kDualNum_zero_param] using huv
  · exact kDualNum_strictMono_pos hκ

/-- Order isomorphism `ℝ ≃o ℝ` pairing `kNum κ` and `kDualNum κ`. -/
noncomputable def kNumOrderIso (κ : ℝ) : ℝ ≃o ℝ where
  toEquiv := kNumEquiv κ
  map_rel_iff' := (strictMono_kNum κ).le_iff_le

/-- Pointwise evaluation of `Real.kNumOrderIso`. -/
@[simp]
theorem kNumOrderIso_apply (κ x : ℝ) : kNumOrderIso κ x = kNum κ x := by rfl

/-- Pointwise inverse evaluation of `Real.kNumOrderIso`. -/
@[simp]
theorem kNumOrderIso_symm_apply (κ u : ℝ) : (kNumOrderIso κ).symm u = kDualNum κ u := by rfl

/-- Continuity of $x \mapsto x_{\{\kappa\}}$ on $\mathbb{R}$. -/
@[continuity, fun_prop]
theorem continuous_kNum (κ : ℝ) : Continuous (kNum κ) := by
  by_cases hκ : κ = 0
  · subst hκ
    have hfun : kNum 0 = id := by ext x; simp
    rw [hfun]
    exact continuous_id
  · have hfun : kNum κ = fun x ↦ arsinh (κ * x) / κ := by
      ext x; simp [kNum_def, hκ]
    rw [hfun]
    exact (continuous_arsinh.comp (continuous_const.mul continuous_id)).div_const κ

/-- Continuity of $u \mapsto u^{\{\kappa\}}$ on $\mathbb{R}$. -/
@[continuity, fun_prop]
theorem continuous_kDualNum (κ : ℝ) : Continuous (kDualNum κ) := by
  by_cases hκ : κ = 0
  · subst hκ
    have hfun : kDualNum 0 = id := by ext u; simp
    rw [hfun]
    exact continuous_id
  · have hfun : kDualNum κ = fun u ↦ sinh (κ * u) / κ := by
      ext u; simp [kDualNum_def, hκ]
    rw [hfun]
    exact (continuous_sinh.comp (continuous_const.mul continuous_id)).div_const κ

/-- Smoothness ($C^n$, including $n = \omega$) of $x \mapsto x_{\{\kappa\}}$. -/
@[fun_prop]
theorem contDiff_kNum (κ : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (kNum κ) := by
  by_cases hκ : κ = 0
  · subst hκ
    have hfun : kNum 0 = id := by ext x; simp
    rw [hfun]
    exact contDiff_id
  · have hfun : kNum κ = fun x ↦ arsinh (κ * x) / κ := by
      ext x; simp [kNum_def, hκ]
    rw [hfun]
    exact (contDiff_arsinh.comp (contDiff_const.mul contDiff_id)).div_const κ

/-- Smoothness ($C^n$, including $n = \omega$) of $u \mapsto u^{\{\kappa\}}$. -/
@[fun_prop]
theorem contDiff_kDualNum (κ : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (kDualNum κ) := by
  by_cases hκ : κ = 0
  · subst hκ
    have hfun : kDualNum 0 = id := by ext u; simp
    rw [hfun]
    exact contDiff_id
  · have hfun : kDualNum κ = fun u ↦ sinh (κ * u) / κ := by
      ext u; simp [kDualNum_def, hκ]
    rw [hfun]
    exact ((contDiff_const.mul contDiff_id).sinh).div_const κ

/-- Homeomorphism `ℝ ≃ₜ ℝ` pairing `kNum κ` and `kDualNum κ`. -/
noncomputable def kNumHomeomorph (κ : ℝ) : ℝ ≃ₜ ℝ where
  toEquiv := kNumEquiv κ
  continuous_toFun := continuous_kNum κ
  continuous_invFun := continuous_kDualNum κ

/-- Pointwise evaluation of `Real.kNumHomeomorph`. -/
@[simp]
theorem kNumHomeomorph_apply (κ x : ℝ) : kNumHomeomorph κ x = kNum κ x := by rfl

/-- Pointwise inverse evaluation of `Real.kNumHomeomorph`. -/
@[simp]
theorem kNumHomeomorph_symm_apply (κ u : ℝ) : (kNumHomeomorph κ).symm u = kDualNum κ u := by rfl

/-- Hyperbolic identity $\sqrt{1 + \kappa^2 (u^{\{\kappa\}})^2} = \cosh(\kappa u)$. -/
theorem sqrt_one_add_sq_kDualNum (κ u : ℝ) :
    √(1 + κ ^ 2 * kDualNum κ u ^ 2) = cosh (κ * u) := by
  by_cases hκ : κ = 0
  · simp [hκ]
  · have hsq : κ ^ 2 * kDualNum κ u ^ 2 = sinh (κ * u) ^ 2 := by
      simp only [kDualNum_def, hκ, ↓reduceIte]
      field_simp [hκ]
    rw [hsq, ← cosh_sq' (κ * u), sqrt_sq (cosh_pos _).le]

/-- Derivative of the $\kappa$-number: $\frac{\mathrm{d}}{\mathrm{d}x} x_{\{\kappa\}} =
(1 + \kappa^2 x^2)^{-1/2}$. -/
theorem hasDerivAt_kNum (κ x : ℝ) :
    HasDerivAt (kNum κ) (1 / √(1 + κ ^ 2 * x ^ 2)) x := by
  by_cases hκ : κ = 0
  · subst hκ
    have hfun : kNum 0 = fun t ↦ t := by ext t; simp
    rw [hfun]
    simpa using hasDerivAt_id' x
  · have hmul : HasDerivAt (fun t ↦ κ * t) κ x := by
      simpa using (hasDerivAt_id' x).const_mul κ
    have hdiv := (hmul.arsinh).div_const κ
    have hfun : (fun t ↦ arsinh (κ * t) / κ) = kNum κ := by
      ext t; simp [kNum_def, hκ]
    rw [hfun] at hdiv
    refine hdiv.congr_deriv ?_
    simp only [smul_eq_mul]
    rw [show 1 + (κ * x) ^ 2 = 1 + κ ^ 2 * x ^ 2 by ring]
    field_simp [hκ]

/-- Derivative of the dual $\kappa$-number: $\frac{\mathrm{d}}{\mathrm{d}u} u^{\{\kappa\}} =
\cosh(\kappa u)$. -/
theorem hasDerivAt_kDualNum (κ u : ℝ) :
    HasDerivAt (kDualNum κ) (cosh (κ * u)) u := by
  by_cases hκ : κ = 0
  · subst hκ
    have hfun : kDualNum 0 = fun t ↦ t := by ext t; simp
    rw [hfun]
    simpa using hasDerivAt_id' u
  · have hmul : HasDerivAt (fun t ↦ κ * t) κ u := by
      simpa using (hasDerivAt_id' u).const_mul κ
    have hdiv := (hmul.sinh).div_const κ
    have hfun : (fun t ↦ sinh (κ * t) / κ) = kDualNum κ := by
      ext t; simp [kDualNum_def, hκ]
    rw [hfun] at hdiv
    refine hdiv.congr_deriv ?_
    field_simp [hκ]

/-- Classical limit $\lim_{\kappa \to 0} x_{\{\kappa\}} = x$. -/
theorem tendsto_kNum_param_zero (x : ℝ) :
    Tendsto (fun κ ↦ kNum κ x) (𝓝 0) (𝓝 x) := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hslope : Tendsto (fun z : ℝ ↦ arsinh z / z) (𝓝[≠] 0) (𝓝 1) := by
      have hs := (hasDerivAt_arsinh 0).tendsto_slope
      have hfun : slope arsinh 0 = fun z ↦ arsinh z / z := by
        ext z; simp [slope_def_field, arsinh_zero]
      rw [hfun] at hs
      simpa using hs
    have hprod : Tendsto (fun κ : ℝ ↦ κ * x) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Tendsto (fun κ : ℝ ↦ κ * x) (𝓝 0) (𝓝 (0 * x)) :=
          (continuous_id.mul_const x).tendsto 0
        rw [zero_mul] at hc
        exact hc.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with κ hκ
        exact mul_ne_zero hκ hx
    have hlim : Tendsto (fun κ : ℝ ↦ arsinh (κ * x) / (κ * x) * x) (𝓝[≠] 0) (𝓝 (1 * x)) :=
      (hslope.comp hprod).mul_const x
    rw [one_mul] at hlim
    have heq : (fun κ ↦ kNum κ x) =ᶠ[𝓝[≠] 0] fun κ ↦ arsinh (κ * x) / (κ * x) * x := by
      filter_upwards [self_mem_nhdsWithin] with κ hκ
      have hk : κ ≠ 0 := hκ
      simp only [kNum_def, hk, ↓reduceIte]
      field_simp [hk, hx]
    have hcw : ContinuousWithinAt (fun κ ↦ kNum κ x) {0}ᶜ 0 := by
      rw [ContinuousWithinAt, kNum_zero_param]
      exact hlim.congr' heq.symm
    have hca : ContinuousAt (fun κ ↦ kNum κ x) 0 := continuousWithinAt_compl_self.mp hcw
    simpa [ContinuousAt] using hca.tendsto

private lemma tendsto_sinh_div_zero :
    Tendsto (fun z : ℝ ↦ sinh z / z) (𝓝[≠] 0) (𝓝 1) := by
  have hs := (hasDerivAt_sinh 0).tendsto_slope
  have hfun : slope sinh 0 = fun z ↦ sinh z / z := by
    ext z; simp [slope_def_field, sinh_zero]
  rw [hfun, cosh_zero] at hs
  exact hs

/-- Classical limit $\lim_{\kappa \to 0} u^{\{\kappa\}} = u$. -/
theorem tendsto_kDualNum_param_zero (u : ℝ) :
    Tendsto (fun κ ↦ kDualNum κ u) (𝓝 0) (𝓝 u) := by
  by_cases hu : u = 0
  · subst hu; simp
  · have hprod : Tendsto (fun κ : ℝ ↦ κ * u) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Tendsto (fun κ : ℝ ↦ κ * u) (𝓝 0) (𝓝 (0 * u)) :=
          (continuous_id.mul_const u).tendsto 0
        rw [zero_mul] at hc
        exact hc.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with κ hκ
        exact mul_ne_zero hκ hu
    have hlim : Tendsto (fun κ : ℝ ↦ sinh (κ * u) / (κ * u) * u) (𝓝[≠] 0) (𝓝 (1 * u)) :=
      (tendsto_sinh_div_zero.comp hprod).mul_const u
    rw [one_mul] at hlim
    have heq : (fun κ ↦ kDualNum κ u) =ᶠ[𝓝[≠] 0] fun κ ↦ sinh (κ * u) / (κ * u) * u := by
      filter_upwards [self_mem_nhdsWithin] with κ hκ
      have hk : κ ≠ 0 := hκ
      simp only [kDualNum_def, hk, ↓reduceIte]
      field_simp [hk, hu]
    have hcw : ContinuousWithinAt (fun κ ↦ kDualNum κ u) {0}ᶜ 0 := by
      rw [ContinuousWithinAt, kDualNum_zero_param]
      exact hlim.congr' heq.symm
    have hca : ContinuousAt (fun κ ↦ kDualNum κ u) 0 := continuousWithinAt_compl_self.mp hcw
    simpa [ContinuousAt] using hca.tendsto

/-! ### 2. Kaniadakis $\kappa$-Exponential and $\kappa$-Logarithm -/

/-- The Kaniadakis $\kappa$-exponential $\exp_\kappa(x) = \exp(x_{\{\kappa\}})$, equal to
$(\sqrt{1 + \kappa^2 x^2} + \kappa x)^{1/\kappa}$ for $\kappa \ne 0$ and $\exp(x)$ at
$\kappa = 0$. -/
@[expose]
noncomputable def kExp (κ x : ℝ) : ℝ :=
  exp (kNum κ x)

/-- Function-level unfolding of `Real.kExp`. -/
theorem kExp_def (κ : ℝ) : kExp κ = fun x ↦ exp (kNum κ x) :=
  rfl

/-- At $\kappa = 0$, $\exp_0(x) = \exp(x)$. -/
@[simp]
theorem kExp_zero_param (x : ℝ) : kExp 0 x = exp x := by
  simp [kExp_def]

/-- At $x = 0$, $\exp_\kappa(0) = 1$. -/
@[simp]
theorem kExp_zero (κ : ℝ) : kExp κ 0 = 1 := by
  simp [kExp_def]

/-- Evenness in the deformation parameter: $\exp_{-\kappa}(x) = \exp_\kappa(x)$. -/
@[simp]
theorem kExp_neg_param (κ x : ℝ) : kExp (-κ) x = kExp κ x := by
  simp [kExp_def]

/-- Power representation $\exp_\kappa(x) = (\sqrt{1 + \kappa^2 x^2} + \kappa x)^{1/\kappa}$ for
$\kappa \ne 0$. -/
theorem kExp_eq_rpow {κ : ℝ} (hκ : κ ≠ 0) (x : ℝ) :
    kExp κ x = (√(1 + κ ^ 2 * x ^ 2) + κ * x) ^ (1 / κ) := by
  have hbase : √(1 + κ ^ 2 * x ^ 2) + κ * x = exp (arsinh (κ * x)) := by
    rw [exp_arsinh, show 1 + (κ * x) ^ 2 = 1 + κ ^ 2 * x ^ 2 by ring, add_comm]
  rw [hbase, rpow_def_of_pos (exp_pos _), log_exp]
  simp [kExp_def, kNum_def, hκ, div_eq_mul_inv]

/-- Strict positivity $\exp_\kappa(x) > 0$. -/
theorem kExp_pos (κ x : ℝ) : 0 < kExp κ x :=
  exp_pos _

/-- Nonvanishing $\exp_\kappa(x) \ne 0$. -/
theorem kExp_ne_zero (κ x : ℝ) : kExp κ x ≠ 0 :=
  (kExp_pos κ x).ne'

/-- Reciprocal identity $\exp_\kappa(-x) = (\exp_\kappa(x))^{-1}$. -/
theorem kExp_neg (κ x : ℝ) : kExp κ (-x) = (kExp κ x)⁻¹ := by
  simp [kExp_def, exp_neg]

/-- Strict monotonicity of $x \mapsto \exp_\kappa(x)$ on $\mathbb{R}$. -/
theorem strictMono_kExp (κ : ℝ) : StrictMono (kExp κ) :=
  exp_strictMono.comp (strictMono_kNum κ)

/-- Continuity of $x \mapsto \exp_\kappa(x)$ on $\mathbb{R}$. -/
@[continuity, fun_prop]
theorem continuous_kExp (κ : ℝ) : Continuous (kExp κ) :=
  continuous_exp.comp (continuous_kNum κ)

/-- Smoothness ($C^n$, including $n = \omega$) of $x \mapsto \exp_\kappa(x)$. -/
@[fun_prop]
theorem contDiff_kExp (κ : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (kExp κ) :=
  contDiff_exp.comp (contDiff_kNum κ)

/-- Derivative of the $\kappa$-exponential: $\frac{\mathrm{d}}{\mathrm{d}x}\exp_\kappa(x) =
\frac{\exp_\kappa(x)}{\sqrt{1 + \kappa^2 x^2}}$. -/
theorem hasDerivAt_kExp (κ x : ℝ) :
    HasDerivAt (kExp κ) (kExp κ x / √(1 + κ ^ 2 * x ^ 2)) x := by
  have h := (hasDerivAt_kNum κ x).exp
  refine h.congr_deriv ?_
  rw [kExp_def, mul_one_div]

/-- Derivative of the decaying $\kappa$-exponential:
$\frac{\mathrm{d}}{\mathrm{d}x}\exp_\kappa(-x) =
-\frac{\exp_\kappa(-x)}{\sqrt{1 + \kappa^2 x^2}}$. -/
theorem hasDerivAt_kExp_neg (κ x : ℝ) :
    HasDerivAt (fun t ↦ kExp κ (-t)) (-(kExp κ (-x)) / √(1 + κ ^ 2 * x ^ 2)) x := by
  have h := (hasDerivAt_kExp κ (-x)).comp x (hasDerivAt_neg x)
  refine h.congr_deriv ?_
  simp only [neg_sq]
  ring

/-- Classical limit $\lim_{\kappa \to 0} \exp_\kappa(x) = \exp(x)$. -/
theorem tendsto_kExp_param_zero (x : ℝ) :
    Tendsto (fun κ ↦ kExp κ x) (𝓝 0) (𝓝 (exp x)) := by
  have h := (continuous_exp.tendsto x).comp (tendsto_kNum_param_zero x)
  simpa [Function.comp_def, kExp_def] using h

/-- Small-argument equivalence $\lim_{x \to 0} \exp_\kappa(x)/\exp(x) = 1$. -/
theorem tendsto_kExp_div_exp_zero (κ : ℝ) :
    Tendsto (fun x ↦ kExp κ x / exp x) (𝓝 0) (𝓝 1) := by
  have hlim := ((continuous_kExp κ).tendsto 0).div (continuous_exp.tendsto 0) (exp_pos 0).ne'
  simpa [Pi.div_def] using hlim

private lemma tendsto_sqrt_add_div_two_mul_atTop {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun x : ℝ ↦ (√(1 + κ ^ 2 * x ^ 2) + κ * x) / (2 * κ * x)) atTop (𝓝 1) := by
  have hid : Tendsto (fun x : ℝ ↦ (κ * x)⁻¹ ^ 2) atTop (𝓝 0) := by
    have hmul : Tendsto (fun x : ℝ ↦ κ * x) atTop atTop :=
      tendsto_const_nhds.pos_mul_atTop hκ tendsto_id
    simpa using (tendsto_inv_atTop_zero.comp hmul).pow 2
  have hsqrt : Tendsto (fun x : ℝ ↦ √(1 + (κ * x)⁻¹ ^ 2)) atTop (𝓝 1) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).add hid).sqrt
    simpa using h1
  have hlim : Tendsto (fun x : ℝ ↦ (√(1 + (κ * x)⁻¹ ^ 2) + 1) / 2) atTop (𝓝 1) := by
    simpa using (hsqrt.add_const 1).div_const 2
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hkx : 0 < κ * x := mul_pos hκ hx
  have hfactor : √(1 + κ ^ 2 * x ^ 2) = (κ * x) * √(1 + (κ * x)⁻¹ ^ 2) := by
    have hmul_eq : 1 + κ ^ 2 * x ^ 2 = (κ * x) ^ 2 * (1 + (κ * x)⁻¹ ^ 2) := by
      field_simp [hkx.ne']
      ring
    rw [hmul_eq, sqrt_mul (sq_nonneg _), sqrt_sq hkx.le]
  rw [hfactor]
  field_simp [hkx.ne']

/-- Right power-law tail of $\exp_\kappa(x)$ as $x \to +\infty$ for $\kappa \ne 0$:
$\exp_\kappa(x) / |2\kappa x|^{1/|\kappa|} \to 1$. -/
theorem tendsto_kExp_div_rpow_atTop {κ : ℝ} (hκ : κ ≠ 0) :
    Tendsto (fun x ↦ kExp κ x / |2 * κ * x| ^ (1 / |κ|)) atTop (𝓝 1) := by
  wlog hκ_pos : 0 < κ generalizing κ
  · have hneg : 0 < -κ := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hκ_pos) hκ)
    simpa [kExp_neg_param, abs_neg, mul_neg] using this (neg_ne_zero.mpr hκ) hneg
  have hrpow : Tendsto (fun x : ℝ ↦ ((√(1 + κ ^ 2 * x ^ 2) + κ * x) /
      (2 * κ * x)) ^ (1 / κ)) atTop (𝓝 1) := by
    have hcomp := (tendsto_sqrt_add_div_two_mul_atTop hκ_pos).rpow_const (p := 1 / κ)
      (Or.inl one_ne_zero)
    simpa only [one_rpow] using hcomp
  refine hrpow.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hkx : 0 < κ * x := mul_pos hκ_pos hx
  have h2kx : 0 < 2 * κ * x := by positivity
  have hnum : 0 < √(1 + κ ^ 2 * x ^ 2) + κ * x := by positivity
  rw [kExp_eq_rpow hκ_pos.ne', abs_of_pos hκ_pos, abs_of_pos h2kx,
    div_rpow hnum.le h2kx.le]

/-- Left power-law tail of $\exp_\kappa(x)$ as $x \to -\infty$ for $\kappa \ne 0$:
$\exp_\kappa(x) / |2\kappa x|^{-1/|\kappa|} \to 1$. -/
theorem tendsto_kExp_div_rpow_atBot {κ : ℝ} (hκ : κ ≠ 0) :
    Tendsto (fun x ↦ kExp κ x / |2 * κ * x| ^ (-(1 / |κ|))) atBot (𝓝 1) := by
  have htop := ((tendsto_kExp_div_rpow_atTop hκ).comp tendsto_neg_atBot_atTop).inv₀ one_ne_zero
  rw [inv_one] at htop
  refine htop.congr fun x ↦ ?_
  simp only [Function.comp_def, kExp_neg, mul_neg, abs_neg]
  rw [rpow_neg (abs_nonneg _), inv_div, div_inv_eq_mul, div_inv_eq_mul, mul_comm]

/-- The Kaniadakis $\kappa$-logarithm $\ln_\kappa(x) = (\ln x)^{\{\kappa\}}$, equal to
$\frac{x^\kappa - x^{-\kappa}}{2\kappa}$ for $x > 0, \kappa \ne 0$, and $\ln x$ at
$\kappa = 0$. Extended to all $x \in \mathbb{R}$ via Mathlib's totalized `Real.log`. -/
@[expose]
noncomputable def kLog (κ x : ℝ) : ℝ :=
  kDualNum κ (log x)

/-- Function-level unfolding of `Real.kLog`. -/
theorem kLog_def (κ : ℝ) : kLog κ = fun x ↦ kDualNum κ (log x) :=
  rfl

/-- At $\kappa = 0$, $\ln_0(x) = \ln x$. -/
@[simp]
theorem kLog_zero_param (x : ℝ) : kLog 0 x = log x := by
  simp [kLog_def]

/-- At $x = 1$, $\ln_\kappa(1) = 0$. -/
@[simp]
theorem kLog_one (κ : ℝ) : kLog κ 1 = 0 := by
  simp [kLog_def]

/-- Evenness in the deformation parameter: $\ln_{-\kappa}(x) = \ln_\kappa(x)$. -/
@[simp]
theorem kLog_neg_param (κ x : ℝ) : kLog (-κ) x = kLog κ x := by
  simp [kLog_def]

/-- Power representation $\ln_\kappa(x) = \frac{x^\kappa - x^{-\kappa}}{2\kappa}$ for $x > 0$
and $\kappa \ne 0$. -/
theorem kLog_eq_rpow_div {κ x : ℝ} (hκ : κ ≠ 0) (hx : 0 < x) :
    kLog κ x = (x ^ κ - x ^ (-κ)) / (2 * κ) := by
  simp only [kLog_def, kDualNum_def, hκ, ↓reduceIte]
  rw [sinh_eq, rpow_def_of_pos hx, rpow_def_of_pos hx,
    mul_comm (log x) κ, mul_comm (log x) (-κ), neg_mul]
  ring

/-- Reciprocal antisymmetry $\ln_\kappa(x^{-1}) = -\ln_\kappa(x)$, holding for all
$x \in \mathbb{R}$ via Mathlib's totalized `Real.log`. -/
theorem kLog_inv (κ x : ℝ) : kLog κ x⁻¹ = -kLog κ x := by
  simp [kLog_def, log_inv]

/-- Left inverse law $\ln_\kappa(\exp_\kappa(x)) = x$. -/
@[simp]
theorem kLog_kExp (κ x : ℝ) : kLog κ (kExp κ x) = x := by
  simp [kLog_def, kExp_def]

/-- Right inverse law $\exp_\kappa(\ln_\kappa(x)) = x$ for $x > 0$. -/
theorem kExp_kLog {κ x : ℝ} (hx : 0 < x) : kExp κ (kLog κ x) = x := by
  simp [kLog_def, kExp_def, exp_log hx]

/-- Strict monotonicity of $\ln_\kappa$ on $(0, \infty)$. -/
theorem strictMonoOn_kLog (κ : ℝ) : StrictMonoOn (kLog κ) (Set.Ioi 0) :=
  fun _ hx _ _ hxy ↦ strictMono_kDualNum κ (log_lt_log hx hxy)

/-- Continuity of $\ln_\kappa$ on $(0, \infty)$. -/
theorem continuousOn_kLog (κ : ℝ) : ContinuousOn (kLog κ) (Set.Ioi 0) :=
  (continuous_kDualNum κ).comp_continuousOn (continuousOn_log.mono fun _ hx ↦ ne_of_gt hx)

/-- Derivative of $\ln_\kappa$ at $x > 0$: $\frac{\mathrm{d}}{\mathrm{d}x}\ln_\kappa(x) =
\frac{\cosh(\kappa \ln x)}{x}$. -/
theorem hasDerivAt_kLog {κ x : ℝ} (hx : 0 < x) :
    HasDerivAt (kLog κ) (cosh (κ * log x) / x) x := by
  have h := (hasDerivAt_kDualNum κ (log x)).comp x (hasDerivAt_log hx.ne')
  refine h.congr_deriv ?_
  rw [← div_eq_mul_inv]

/-- Classical limit $\lim_{\kappa \to 0} \ln_\kappa(x) = \ln x$, holding for all
$x \in \mathbb{R}$ via Mathlib's totalized `Real.log`. -/
theorem tendsto_kLog_param_zero (x : ℝ) :
    Tendsto (fun κ ↦ kLog κ x) (𝓝 0) (𝓝 (log x)) :=
  tendsto_kDualNum_param_zero (log x)

/-- Behavior near $x = 1$: $\lim_{x \to 1, x \ne 1} \ln_\kappa(x) / \ln x = 1$. -/
theorem tendsto_kLog_div_log_one (κ : ℝ) :
    Tendsto (fun x ↦ kLog κ x / log x) (𝓝[≠] 1) (𝓝 1) := by
  by_cases hκ : κ = 0
  · subst hκ
    have hlog_ne : ∀ᶠ x in 𝓝[≠] (1 : ℝ), log x ≠ 0 := by
      have hpos : {x : ℝ | 0 < x} ∈ 𝓝 (1 : ℝ) := isOpen_Ioi.mem_nhds zero_lt_one
      filter_upwards [nhdsWithin_le_nhds hpos, self_mem_nhdsWithin] with x hx hx1
      exact log_ne_zero_of_pos_of_ne_one hx hx1
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hlog_ne] with x hlogx
    simp [kLog_zero_param, div_self hlogx]
  · have harg : Tendsto (fun x : ℝ ↦ κ * log x) (𝓝[≠] 1) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun x : ℝ ↦ κ * log x) 1 :=
          continuousAt_const.mul (continuousAt_log one_ne_zero)
        simpa [log_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
      · have hpos : {x : ℝ | 0 < x} ∈ 𝓝 (1 : ℝ) := isOpen_Ioi.mem_nhds zero_lt_one
        filter_upwards [nhdsWithin_le_nhds hpos, self_mem_nhdsWithin] with x hx hx1
        exact mul_ne_zero hκ (log_ne_zero_of_pos_of_ne_one hx hx1)
    refine (tendsto_sinh_div_zero.comp harg).congr fun x ↦ ?_
    simp only [Function.comp_def, kLog_def, kDualNum_def, hκ, ↓reduceIte]
    ring

/-- Upper power-law tail of $\ln_\kappa(x)$ as $x \to +\infty$ for $\kappa \ne 0$:
$\ln_\kappa(x) / \big(\frac{1}{2|\kappa|} x^{|\kappa|}\big) \to 1$. -/
theorem tendsto_kLog_atTop {κ : ℝ} (hκ : κ ≠ 0) :
    Tendsto (fun x ↦ kLog κ x / ((2 * |κ|)⁻¹ * x ^ |κ|)) atTop (𝓝 1) := by
  wlog hκ_pos : 0 < κ generalizing κ
  · have hneg : 0 < -κ := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hκ_pos) hκ)
    simpa [kLog_neg_param, abs_neg] using this (neg_ne_zero.mpr hκ) hneg
  have hneg2k : Tendsto (fun x : ℝ ↦ x ^ (-(2 * κ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by positivity)
  have hlim : Tendsto (fun x : ℝ ↦ 1 - x ^ (-(2 * κ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hneg2k
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [kLog_eq_rpow_div hκ_pos.ne' hx, abs_of_pos hκ_pos]
  have hrpos : 0 < x ^ κ := rpow_pos_of_pos hx κ
  have hr2 : x ^ (-(2 * κ)) = x ^ (-κ) / x ^ κ := by
    rw [rpow_neg hx.le, two_mul, rpow_add hx, mul_inv, div_eq_mul_inv, rpow_neg hx.le]
  rw [hr2]
  field_simp [hκ_pos.ne', hrpos.ne']

/-- Lower power-law tail of $\ln_\kappa(x)$ as $x \to 0^+$ for $\kappa \ne 0$:
$\ln_\kappa(x) / \big(-\frac{1}{2|\kappa|} x^{-|\kappa|}\big) \to 1$. -/
theorem tendsto_kLog_nhdsGT_zero {κ : ℝ} (hκ : κ ≠ 0) :
    Tendsto (fun x ↦ kLog κ x / (-(2 * |κ|)⁻¹ * x ^ (-|κ|))) (𝓝[>] 0) (𝓝 1) := by
  have hinv : Tendsto Inv.inv (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
  have hcomp := (tendsto_kLog_atTop hκ).comp hinv
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  simp only [Function.comp_def, kLog_inv, inv_rpow hx.le, rpow_neg hx.le]
  ring

/-! ### 3. Kaniadakis $\kappa$-Arithmetic and $\kappa$-Integral Substitution -/

/-- The Kaniadakis $\kappa$-sum
$x \oplus_\kappa y = (x_{\{\kappa\}} + y_{\{\kappa\}})^{\{\kappa\}}$. -/
@[expose]
noncomputable def kAdd (κ x y : ℝ) : ℝ :=
  kDualNum κ (kNum κ x + kNum κ y)

/-- Unfolding of `Real.kAdd`. -/
theorem kAdd_def (κ x y : ℝ) :
    kAdd κ x y = kDualNum κ (kNum κ x + kNum κ y) :=
  rfl

/-- Explicit algebraic formula $x \oplus_\kappa y =
x\sqrt{1 + \kappa^2 y^2} + y\sqrt{1 + \kappa^2 x^2}$. -/
theorem kAdd_eq_sqrt (κ x y : ℝ) :
    kAdd κ x y = x * √(1 + κ ^ 2 * y ^ 2) + y * √(1 + κ ^ 2 * x ^ 2) := by
  by_cases hκ : κ = 0
  · simp [kAdd_def, hκ]
  · simp only [kAdd_def, kDualNum_def, kNum_def, hκ, ↓reduceIte]
    have harg : κ * (arsinh (κ * x) / κ + arsinh (κ * y) / κ) =
        arsinh (κ * x) + arsinh (κ * y) := by
      field_simp [hκ]
    rw [harg, sinh_add, sinh_arsinh, sinh_arsinh, cosh_arsinh, cosh_arsinh]
    rw [show 1 + (κ * x) ^ 2 = 1 + κ ^ 2 * x ^ 2 by ring,
      show 1 + (κ * y) ^ 2 = 1 + κ ^ 2 * y ^ 2 by ring]
    field_simp [hκ]

/-- Commutativity of `Real.kAdd`. -/
theorem kAdd_comm (κ x y : ℝ) : kAdd κ x y = kAdd κ y x := by
  simp only [kAdd_def, add_comm]

/-- Associativity of `Real.kAdd`. -/
theorem kAdd_assoc (κ x y z : ℝ) : kAdd κ (kAdd κ x y) z = kAdd κ x (kAdd κ y z) := by
  simp only [kAdd_def, kNum_kDualNum, add_assoc]

/-- Right identity $x \oplus_\kappa 0 = x$. -/
@[simp]
theorem kAdd_zero (κ x : ℝ) : kAdd κ x 0 = x := by
  simp [kAdd_def]

/-- Left identity $0 \oplus_\kappa x = x$. -/
@[simp]
theorem zero_kAdd (κ x : ℝ) : kAdd κ 0 x = x := by
  simp [kAdd_def]

/-- Additive inverse $x \oplus_\kappa (-x) = 0$. -/
@[simp]
theorem kAdd_neg (κ x : ℝ) : kAdd κ x (-x) = 0 := by
  simp [kAdd_def]

/-- The Kaniadakis $\kappa$-product $x \otimes_\kappa y =
(x_{\{\kappa\}} y_{\{\kappa\}})^{\{\kappa\}}$. -/
@[expose]
noncomputable def kMul (κ x y : ℝ) : ℝ :=
  kDualNum κ (kNum κ x * kNum κ y)

/-- Unfolding of `Real.kMul`. -/
theorem kMul_def (κ x y : ℝ) :
    kMul κ x y = kDualNum κ (kNum κ x * kNum κ y) :=
  rfl

/-- Commutativity of `Real.kMul`. -/
theorem kMul_comm (κ x y : ℝ) : kMul κ x y = kMul κ y x := by
  simp only [kMul_def, mul_comm]

/-- Associativity of `Real.kMul`. -/
theorem kMul_assoc (κ x y z : ℝ) : kMul κ (kMul κ x y) z = kMul κ x (kMul κ y z) := by
  simp only [kMul_def, kNum_kDualNum, mul_assoc]

/-- Multiplicative identity $x \otimes_\kappa 1^{\{\kappa\}} = x$. -/
@[simp]
theorem kMul_one (κ x : ℝ) : kMul κ x (kDualNum κ 1) = x := by
  simp [kMul_def]

/-- Distributivity of `Real.kMul` over `Real.kAdd`. -/
theorem kMul_kAdd (κ x y z : ℝ) :
    kMul κ x (kAdd κ y z) = kAdd κ (kMul κ x y) (kMul κ x z) := by
  simp only [kMul_def, kAdd_def, kNum_kDualNum, mul_add]

/-- Exponential homomorphism law $\exp_\kappa(x \oplus_\kappa y) = \exp_\kappa(x)\exp_\kappa(y)$. -/
theorem kExp_kAdd (κ x y : ℝ) : kExp κ (kAdd κ x y) = kExp κ x * kExp κ y := by
  simp only [kExp_def, kAdd_def, kNum_kDualNum, exp_add]

/-- Logarithmic homomorphism law $\ln_\kappa(xy) = \ln_\kappa(x) \oplus_\kappa \ln_\kappa(y)$
for $x, y > 0$. -/
theorem kLog_mul {κ x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    kLog κ (x * y) = kAdd κ (kLog κ x) (kLog κ y) := by
  simp only [kLog_def, kAdd_def, kNum_kDualNum, log_mul hx.ne' hy.ne']

/-- Fundamental integral of the $\kappa$-differential:
$\int_a^b (1 + \kappa^2 t^2)^{-1/2}\,\mathrm{d}t = b_{\{\kappa\}} - a_{\{\kappa\}}$. -/
theorem intervalIntegral_div_sqrt_eq_kNum_sub (κ a b : ℝ) :
    (∫ t in a..b, (√(1 + κ ^ 2 * t ^ 2))⁻¹) = kNum κ b - kNum κ a := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ ?_) ?_
  · simpa only [one_div] using hasDerivAt_kNum κ x
  · refine Continuous.intervalIntegrable ?_ a b
    exact (Continuous.sqrt (by fun_prop)).inv₀ fun x ↦ (sqrt_pos.mpr (by positivity)).ne'

/-- Change of variables for the $\kappa$-integral:
$\int_a^b f(x)\,(1 + \kappa^2 x^2)^{-1/2}\,\mathrm{d}x =
\int_{a_{\{\kappa\}}}^{b_{\{\kappa\}}} f(u^{\{\kappa\}})\,\mathrm{d}u$. -/
theorem intervalIntegral_mul_div_sqrt_eq (κ a b : ℝ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (uIcc a b)) :
    (∫ x in a..b, f x / √(1 + κ ^ 2 * x ^ 2)) =
      ∫ u in kNum κ a..kNum κ b, f (kDualNum κ u) := by
  let g : ℝ → ℝ := fun x ↦ f x / √(1 + κ ^ 2 * x ^ 2)
  have himage : kDualNum κ '' uIcc (kNum κ a) (kNum κ b) ⊆ uIcc a b := by
    rintro _ ⟨u, hu, rfl⟩
    rcases le_total a b with hab | hba
    · rw [uIcc_of_le ((strictMono_kNum κ).monotone hab)] at hu
      rw [uIcc_of_le hab]
      exact ⟨by simpa only [kDualNum_kNum] using (strictMono_kDualNum κ).monotone hu.1,
        by simpa only [kDualNum_kNum] using (strictMono_kDualNum κ).monotone hu.2⟩
    · rw [uIcc_of_ge ((strictMono_kNum κ).monotone hba)] at hu
      rw [uIcc_of_ge hba]
      exact ⟨by simpa only [kDualNum_kNum] using (strictMono_kDualNum κ).monotone hu.1,
        by simpa only [kDualNum_kNum] using (strictMono_kDualNum κ).monotone hu.2⟩
  have hg_cont : ContinuousOn g (kDualNum κ '' uIcc (kNum κ a) (kNum κ b)) :=
    (hf.div (Continuous.sqrt (by fun_prop)).continuousOn
      fun x _ ↦ (sqrt_pos.mpr (by positivity)).ne').mono himage
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (a := kNum κ a) (b := kNum κ b) (f := kDualNum κ) (f' := fun u ↦ cosh (κ * u)) (g := g)
    (fun u _ ↦ hasDerivAt_kDualNum κ u)
    ((continuous_cosh.comp (continuous_const.mul continuous_id)).continuousOn)
    hg_cont
  simp only [kDualNum_kNum] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  change f (kDualNum κ u) / √(1 + κ ^ 2 * kDualNum κ u ^ 2) * cosh (κ * u) = f (kDualNum κ u)
  rw [sqrt_one_add_sq_kDualNum, div_mul_cancel₀ _ (cosh_pos _).ne']

end Real
