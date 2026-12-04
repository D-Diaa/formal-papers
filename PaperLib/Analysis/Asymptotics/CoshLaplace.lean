module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Hyperbolic-Cosine Laplace Asymptotics, Logistic Beta Integrals, and Parametric Inversion Transfer

Reusable Layer 3 asymptotic analysis tools for hyperbolic-cosine Laplace-type integrals,
logistic Beta-reflection integrals, Fermi--Dirac logarithmic-power integrals, and parametric
asymptotic inversion transfer:

1. **Divergent-integral $L^1$-perturbation equivalence**: if
   $\lVert \int_G W_a\,d\sigma \rVert \to \infty$ along a filter and
   $\int_G \lVert W_a - \widehat{W}_a \rVert\,d\sigma$ remains eventually bounded, then
   $\int_G \widehat{W}_a\,d\sigma \sim \int_G W_a\,d\sigma$.
2. **Logistic Euler-reflection integrals**: exact $L^1(\mathbb{R})$ integrability and closed-form
   evaluations of $\int_{\mathbb{R}} \mathrm{e}^{\beta u} (\mathrm{e}^u + 1)^{-k}\,du$ for $k \ge 1$
   and $0 < \mathrm{Re}\,\beta < k$ via `Complex.betaIntegral`,
   `Complex.Gamma_mul_Gamma_eq_betaIntegral`, and `Complex.Gamma_mul_Gamma_one_sub`.
3. **Hyperbolic-cosine Laplace asymptotics**: leading-order $\varepsilon \to 0^+$ asymptotics for
   $\int_0^\infty \mathrm{e}^{\pi \beta \mu} v(\mu) (2\varepsilon^2 \cosh(\pi \mu) + 1)^{-k}\,d\mu$
   ($k = 1, 2$) and the $\sqrt{\mu}$-weighted variant, in both complex and real forms.
4. **Fermi--Dirac log-power integrals**: closed-form evaluation of $I_0(\varepsilon)$ and
   $\varepsilon \to 0^+$ asymptotics of $I_0(\varepsilon), I_1(\varepsilon), I_2(\varepsilon)$.
5. **Parametric asymptotic inversion transfer**: transfer of $f_0 \sim E_0$, $f_1 \sim E_1$, and
   $D \circ f_1 = f_0$ to $D \sim E_0 \circ E_1^{-1}$ under `Asymptotics.IsInversionRatioStable`,
   together with a sharpness counterexample $E_1(t) = t$, $E_0(t) = \mathrm{e}^{-1/t}$.

## Main declarations

- `Asymptotics.isEquivalent_integral_of_tendsto_norm_integral_atTop`,
  `Asymptotics.tendsto_div_integral_of_tendsto_norm_integral_atTop`
- `Complex.integrable_exp_div_exp_add_one_pow`,
  `Complex.integral_exp_div_exp_add_one_pow_eq_betaIntegral`,
  `Complex.integrable_exp_div_exp_add_one`, `Complex.integral_exp_div_exp_add_one`,
  `Complex.integrable_exp_div_exp_add_one_sq`, `Complex.integral_exp_div_exp_add_one_sq`,
  `Complex.integral_exp_div_exp_add_one_sq_one`
- `Asymptotics.integrableOn_Ioi_cexp_mul_div_cosh_pow`,
  `Asymptotics.tendsto_cpow_mul_setIntegral_Ioi_cosh_pow`,
  `Asymptotics.isEquivalent_setIntegral_Ioi_cexp_div_cosh`,
  `Asymptotics.isEquivalent_setIntegral_Ioi_cexp_div_cosh_sq`,
  `Asymptotics.isEquivalent_setIntegral_Ioi_cexp_div_cosh_sq_one`,
  `Asymptotics.isEquivalent_setIntegral_Ioi_sqrt_mul_cexp_div_cosh`,
  `Asymptotics.isEquivalent_setIntegral_Ioi_exp_div_cosh`,
  `Asymptotics.isEquivalent_setIntegral_Ioi_exp_div_cosh_sq`,
  `Asymptotics.isEquivalent_setIntegral_Ioi_sqrt_mul_exp_div_cosh`
- `Asymptotics.integrableOn_Ioi_mul_exp_div_exp_add_one_sq`,
  `Asymptotics.integral_Ioi_mul_exp_div_exp_add_one_sq_eq`,
  `Asymptotics.isEquivalent_Ioi_mul_exp_div_exp_add_one_sq`,
  `Asymptotics.integrableOn_Ioi_div_exp_add_one_pow`,
  `Asymptotics.isEquivalent_Ioi_div_exp_add_one`,
  `Asymptotics.isEquivalent_Ioi_div_exp_add_one_sq`
- `Asymptotics.IsInversionRatioStable`, `Asymptotics.exists_strictMonoOn_inverse_nhdsGT_zero`,
  `Asymptotics.isEquivalent_comp_inverse_of_map_nhdsGT`,
  `Asymptotics.isEquivalent_comp_inverse_of_continuousOn`,
  `Asymptotics.isInversionRatioStable_sq_id`, `Asymptotics.expNegInv`,
  `Asymptotics.continuousOn_expNegInv`, `Asymptotics.strictMonoOn_expNegInv`,
  `Asymptotics.not_isInversionRatioStable_expNegInv`
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics

/-! ### 1. Divergent-Integral $L^1$-Perturbation Equivalence -/

namespace Asymptotics

section Perturbation

/-- If the integrals of $W_a$ diverge in norm along a filter $l$ while the $L^1(\sigma)$
perturbation $\int_G \lVert W_a - \widehat{W}_a \rVert\,d\sigma$ remains eventually bounded, then
$\int_G \widehat{W}_a\,d\sigma \sim \int_G W_a\,d\sigma$ along $l$. -/
theorem isEquivalent_integral_of_tendsto_norm_integral_atTop
    {α G E : Type*} [MeasurableSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : Measure G} {l : Filter α} {W W' : α → G → E}
    (hW : ∀ᶠ a in l, Integrable (W a) σ) (hW' : ∀ᶠ a in l, Integrable (W' a) σ)
    (hdiv : Tendsto (fun a ↦ ‖∫ μ, W a μ ∂σ‖) l atTop)
    (hdiff : ∃ C : ℝ, ∀ᶠ a in l, ∫ μ, ‖W a μ - W' a μ‖ ∂σ ≤ C) :
    (fun a ↦ ∫ μ, W' a μ ∂σ) ~[l] (fun a ↦ ∫ μ, W a μ ∂σ) := by
  obtain ⟨C, hC⟩ := hdiff
  have hO : (fun a ↦ ∫ μ, W' a μ ∂σ - ∫ μ, W a μ ∂σ) =O[l] (fun _ ↦ (1 : ℝ)) := by
    refine isBigO_iff.mpr ⟨max C 0, ?_⟩
    filter_upwards [hW, hW', hC] with a haW haW' haC
    calc
      ‖∫ μ, W' a μ ∂σ - ∫ μ, W a μ ∂σ‖
          = ‖∫ μ, (W' a μ - W a μ) ∂σ‖ := by rw [integral_sub haW' haW]
      _ ≤ ∫ μ, ‖W' a μ - W a μ‖ ∂σ := norm_integral_le_integral_norm _
      _ = ∫ μ, ‖W a μ - W' a μ‖ ∂σ := by simp_rw [norm_sub_rev]
      _ ≤ C := haC
      _ ≤ max C 0 * ‖(1 : ℝ)‖ := by simp
  have ho : (fun _ : α ↦ (1 : ℝ)) =o[l] (fun a ↦ ∫ μ, W a μ ∂σ) :=
    isLittleO_const_left.mpr (Or.inr hdiv)
  exact hO.trans_isLittleO ho

/-- Scalar ratio form of `isEquivalent_integral_of_tendsto_norm_integral_atTop`: under the same
hypotheses for `𝕜`-valued integrands (`[RCLike 𝕜]`), the ratio of integrals converges to `1`
along `l`. -/
theorem tendsto_div_integral_of_tendsto_norm_integral_atTop
    {α G 𝕜 : Type*} [MeasurableSpace G] [RCLike 𝕜]
    {σ : Measure G} {l : Filter α} {W W' : α → G → 𝕜}
    (hW : ∀ᶠ a in l, Integrable (W a) σ) (hW' : ∀ᶠ a in l, Integrable (W' a) σ)
    (hdiv : Tendsto (fun a ↦ ‖∫ μ, W a μ ∂σ‖) l atTop)
    (hdiff : ∃ C : ℝ, ∀ᶠ a in l, ∫ μ, ‖W a μ - W' a μ‖ ∂σ ≤ C) :
    Tendsto (fun a ↦ (∫ μ, W' a μ ∂σ) / (∫ μ, W a μ ∂σ)) l (𝓝 1) := by
  have heq := isEquivalent_integral_of_tendsto_norm_integral_atTop hW hW' hdiv hdiff
  refine (isEquivalent_iff_tendsto_one ?_).mp heq
  filter_upwards [hdiv.eventually_gt_atTop 0] with a ha h0
  simp [h0] at ha

end Perturbation

end Asymptotics

/-! ### 2. Logistic Exponential Integrals and Euler Reflection -/

namespace Complex

section LogisticBeta

private noncomputable def logit (x : ℝ) : ℝ := Real.log (x / (1 - x))

private lemma logit_image_Ioo : logit '' Ioo 0 1 = univ := by
  ext u
  refine ⟨fun _ ↦ mem_univ u, fun _ ↦ ?_⟩
  let x : ℝ := Real.exp u / (Real.exp u + 1)
  have hexp : 0 < Real.exp u := Real.exp_pos u
  have hden : 0 < Real.exp u + 1 := by positivity
  refine ⟨x, ⟨div_pos hexp hden, (div_lt_one hden).mpr (by linarith)⟩, ?_⟩
  have hsub : 1 - x = 1 / (Real.exp u + 1) := by
    dsimp only [x]; field_simp [hden.ne']; ring
  rw [logit, hsub]
  have heq : x / (1 / (Real.exp u + 1)) = Real.exp u := by
    dsimp only [x]; field_simp [hden.ne']
  rw [heq, Real.log_exp]

private lemma injOn_logit_Ioo : InjOn logit (Ioo 0 1) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hx.1
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hy0 : 0 < y := hy.1
  have hy1 : 0 < 1 - y := sub_pos.mpr hy.2
  have hdiv : x / (1 - x) = y / (1 - y) :=
    (Real.log_injOn_pos (div_pos hx0 hx1) (div_pos hy0 hy1)) hxy
  rw [div_eq_div_iff hx1.ne' hy1.ne'] at hdiv
  linarith

private lemma hasDerivWithinAt_logit {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivWithinAt logit ((x * (1 - x))⁻¹) (Ioo 0 1) x := by
  have hx0 : 0 < x := hx.1
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hlog1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-1 / (1 - x)) x :=
    ((hasDerivAt_id x).const_sub (1 : ℝ)).log hx1.ne'
  have hderiv : HasDerivAt (fun t ↦ Real.log t - Real.log (1 - t)) (x⁻¹ - -1 / (1 - x)) x :=
    (Real.hasDerivAt_log hx0.ne').sub hlog1
  have hval : x⁻¹ - -1 / (1 - x) = (x * (1 - x))⁻¹ := by
    field_simp [hx0.ne', hx1.ne']; ring
  rw [hval] at hderiv
  refine hderiv.hasDerivWithinAt.congr (fun t ht ↦ ?_) ?_
  · rw [logit, Real.log_div ht.1.ne' (sub_pos.mpr ht.2).ne']
  · rw [logit, Real.log_div hx0.ne' hx1.ne']

private lemma logistic_integrand_eq_beta {β : ℂ} {k : ℕ} {x : ℝ}
    (hx : x ∈ Ioo 0 1) :
    |(x * (1 - x))⁻¹| •
        (Complex.exp (β * logit x) / (Complex.exp (logit x) + 1) ^ k) =
      (x : ℂ) ^ (β - 1) * (1 - (x : ℂ)) ^ ((k : ℂ) - β - 1) := by
  have hx0 : 0 < x := hx.1
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hpos : 0 < (x * (1 - x))⁻¹ := inv_pos.mpr (mul_pos hx0 hx1)
  have hexp_logit : Complex.exp (logit x) = (x : ℂ) / (1 - (x : ℂ)) := by
    rw [← Complex.ofReal_exp, logit, Real.exp_log (div_pos hx0 hx1)]
    push_cast; rfl
  have hexp_add : Complex.exp (logit x) + 1 = (1 - (x : ℂ))⁻¹ := by
    rw [hexp_logit]
    have hx1c : (1 - (x : ℂ)) ≠ 0 := by exact_mod_cast hx1.ne'
    field_simp [hx1c]; ring
  have hcpx_x : (x : ℂ) ^ (β - 1) =
      Complex.exp ((β - 1) * (Real.log x : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx0.ne'),
      ← Complex.ofReal_log hx0.le, mul_comm]
  have hcpx_1mx : (1 - (x : ℂ)) ^ ((k : ℂ) - β - 1) =
      Complex.exp (((k : ℂ) - β - 1) * (Real.log (1 - x) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx1.ne')]
    have hlog : Complex.log (1 - (x : ℂ)) = (Real.log (1 - x) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_log hx1.le]
    rw [hlog, mul_comm]
  have hpow_1mx : (1 - (x : ℂ)) ^ k =
      Complex.exp ((k : ℂ) * (Real.log (1 - x) : ℂ)) := by
    rw [← Complex.cpow_natCast, Complex.cpow_def_of_ne_zero (by exact_mod_cast hx1.ne')]
    have hlog : Complex.log (1 - (x : ℂ)) = (Real.log (1 - x) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_log hx1.le]
    rw [hlog, mul_comm]
  have hinv_x : (x : ℂ)⁻¹ = Complex.exp (-(Real.log x : ℂ)) := by
    rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hx0]
  have hinv_1mx : (1 - (x : ℂ))⁻¹ = Complex.exp (-(Real.log (1 - x) : ℂ)) := by
    rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hx1, Complex.ofReal_sub,
      Complex.ofReal_one]
  rw [abs_of_pos hpos, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_one, hexp_add, inv_pow, div_inv_eq_mul,
    hcpx_x, hcpx_1mx, hpow_1mx, mul_inv, hinv_x, hinv_1mx]
  rw [logit, Real.log_div hx0.ne' hx1.ne', Complex.ofReal_sub]
  simp only [← Complex.exp_add]
  congr 1
  ring

/-- For any $k \in \mathbb{N}$ and $\beta \in \mathbb{C}$ with $0 < \mathrm{Re}\,\beta < k$, the
logistic-type integrand $u \mapsto \mathrm{e}^{\beta u} / (\mathrm{e}^u + 1)^k$ is integrable on
$\mathbb{R}$. -/
theorem integrable_exp_div_exp_add_one_pow {β : ℂ} {k : ℕ}
    (hre₀ : 0 < β.re) (hre₁ : β.re < k) :
    Integrable (fun u : ℝ ↦ Complex.exp (β * u) / (Complex.exp u + 1) ^ k) volume := by
  rw [← integrableOn_univ, ← logit_image_Ioo,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun _ hx ↦ hasDerivWithinAt_logit hx) injOn_logit_Ioo]
  have hbeta : IntegrableOn
      (fun x : ℝ ↦ (x : ℂ) ^ (β - 1) * (1 - (x : ℂ)) ^ ((k : ℂ) - β - 1)) (Ioo 0 1) := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← IntegrableOn,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine Complex.betaIntegral_convergent hre₀ ?_
    simpa [Complex.sub_re, Complex.natCast_re] using sub_pos.mpr hre₁
  refine hbeta.congr_fun (fun x hx ↦ (logistic_integrand_eq_beta hx).symm) measurableSet_Ioo

/-- Beta-integral evaluation of $\int_{\mathbb{R}} \mathrm{e}^{\beta u} / (\mathrm{e}^u + 1)^k\,du$
for $k \in \mathbb{N}$ and $0 < \mathrm{Re}\,\beta < k$. -/
theorem integral_exp_div_exp_add_one_pow_eq_betaIntegral {β : ℂ} {k : ℕ} :
    ∫ u : ℝ, Complex.exp (β * u) / (Complex.exp u + 1) ^ k =
      Complex.betaIntegral β ((k : ℂ) - β) := by
  rw [← setIntegral_univ, ← logit_image_Ioo,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun _ hx ↦ hasDerivWithinAt_logit hx) injOn_logit_Ioo]
  rw [setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ logistic_integrand_eq_beta hx]
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  rfl

/-- Integrability on $\mathbb{R}$ of $u \mapsto \mathrm{e}^{\beta u} / (\mathrm{e}^u + 1)$ for
$0 < \mathrm{Re}\,\beta < 1$. -/
theorem integrable_exp_div_exp_add_one {β : ℂ} (hre₀ : 0 < β.re) (hre₁ : β.re < 1) :
    Integrable (fun u : ℝ ↦ Complex.exp (β * u) / (Complex.exp u + 1)) volume := by
  simpa only [pow_one] using
    integrable_exp_div_exp_add_one_pow (β := β) (k := 1) hre₀ (by simpa using hre₁)

/-- Euler reflection evaluation $\int_{\mathbb{R}} \mathrm{e}^{\beta u} / (\mathrm{e}^u + 1)\,du
= \pi / \sin(\pi \beta)$ for $0 < \mathrm{Re}\,\beta < 1$. -/
theorem integral_exp_div_exp_add_one {β : ℂ} (hre₀ : 0 < β.re) (hre₁ : β.re < 1) :
    ∫ u : ℝ, Complex.exp (β * u) / (Complex.exp u + 1) = Real.pi / Complex.sin (Real.pi * β) := by
  have heq := integral_exp_div_exp_add_one_pow_eq_betaIntegral (β := β) (k := 1)
  simp only [pow_one, Nat.cast_one] at heq
  have hre1 : 0 < (1 - β).re := by simpa using sub_pos.mpr hre₁
  have hgamma := Complex.Gamma_mul_Gamma_eq_betaIntegral hre₀ hre1
  rw [add_sub_cancel, Complex.Gamma_one, one_mul, Complex.Gamma_mul_Gamma_one_sub] at hgamma
  exact heq.trans hgamma.symm

/-- Integrability on $\mathbb{R}$ of $u \mapsto \mathrm{e}^{\beta u} / (\mathrm{e}^u + 1)^2$ for
$0 < \mathrm{Re}\,\beta < 2$. -/
theorem integrable_exp_div_exp_add_one_sq {β : ℂ} (hre₀ : 0 < β.re) (hre₁ : β.re < 2) :
    Integrable (fun u : ℝ ↦ Complex.exp (β * u) / (Complex.exp u + 1) ^ 2) volume :=
  integrable_exp_div_exp_add_one_pow (β := β) (k := 2) hre₀ (by simpa using hre₁)

/-- Euler reflection evaluation $\int_{\mathbb{R}} \mathrm{e}^{\beta u} / (\mathrm{e}^u + 1)^2\,du
= \pi (1 - \beta) / \sin(\pi \beta)$ for $0 < \mathrm{Re}\,\beta < 2$ and $\beta \ne 1$. -/
theorem integral_exp_div_exp_add_one_sq {β : ℂ} (hre₀ : 0 < β.re) (hre₁ : β.re < 2)
    (hβ : β ≠ 1) :
    ∫ u : ℝ, Complex.exp (β * u) / (Complex.exp u + 1) ^ 2 =
      Real.pi * (1 - β) / Complex.sin (Real.pi * β) := by
  have heq := integral_exp_div_exp_add_one_pow_eq_betaIntegral (β := β) (k := 2)
  simp only [Nat.cast_ofNat] at heq
  have hre2 : 0 < (2 - β).re := by simpa using sub_pos.mpr hre₁
  have hgamma := Complex.Gamma_mul_Gamma_eq_betaIntegral hre₀ hre2
  have h2 : β + (2 - β) = 2 := by ring
  have hG2 : Complex.Gamma (β + (2 - β)) = 1 := by
    rw [h2, show (2 : ℂ) = 1 + 1 by ring, Complex.Gamma_add_one 1 one_ne_zero,
      Complex.Gamma_one, mul_one]
  rw [hG2, one_mul] at hgamma
  have h1mβ : 1 - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  nth_rw 1 [show 2 - β = (1 - β) + 1 by ring] at hgamma
  rw [Complex.Gamma_add_one (1 - β) h1mβ] at hgamma
  calc
    ∫ u : ℝ, Complex.exp (β * u) / (Complex.exp u + 1) ^ 2
        = Complex.betaIntegral β (2 - β) := heq
    _ = (1 - β) * (Complex.Gamma β * Complex.Gamma (1 - β)) := by
          rw [← hgamma]; ring
    _ = (1 - β) * (Real.pi / Complex.sin (Real.pi * β)) := by
          rw [Complex.Gamma_mul_Gamma_one_sub]
    _ = Real.pi * (1 - β) / Complex.sin (Real.pi * β) := by ring

/-- Exact normalization at $\beta = 1$: $\int_{\mathbb{R}} \mathrm{e}^u / (\mathrm{e}^u + 1)^2\,du
= 1$. -/
theorem integral_exp_div_exp_add_one_sq_one :
    ∫ u : ℝ, Complex.exp u / (Complex.exp u + 1) ^ 2 = 1 := by
  have heq := integral_exp_div_exp_add_one_pow_eq_betaIntegral (β := 1) (k := 2)
  simp only [one_mul, Nat.cast_ofNat] at heq
  rw [heq, show (2 : ℂ) - 1 = 1 by ring, Complex.betaIntegral_eval_one_right (by simp), div_one]

end LogisticBeta

end Complex

/-! ### 3. Hyperbolic-Cosine Laplace Integral Asymptotics -/

namespace Asymptotics

section CoshLaplace

private lemma continuousOn_bounded_of_tendsto {E : Type*} [NormedAddCommGroup E]
    {v : ℝ → E} {l₀ : E} (hv_cont : ContinuousOn v (Ici 0))
    (hv_lim : Tendsto v atTop (𝓝 l₀)) :
    ∃ M : ℝ, 0 < M ∧ ∀ μ ∈ Ici (0 : ℝ), ‖v μ‖ ≤ M := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hv_lim.norm.eventually_le_const (lt_add_one ‖l₀‖))
  let R' : ℝ := max R 0
  have hcomp : IsCompact (Icc (0 : ℝ) R') := isCompact_Icc
  obtain ⟨x₀, _, hx₀⟩ := hcomp.exists_isMaxOn ⟨0, left_mem_Icc.mpr (le_max_right R 0)⟩
    (hv_cont.norm.mono Icc_subset_Ici_self)
  refine ⟨max (‖l₀‖ + 1) (max ‖v x₀‖ 1), by positivity, fun μ hμ ↦ ?_⟩
  rcases le_or_gt μ R' with hμR | hμR
  · exact (hx₀ ⟨hμ, hμR⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hR μ ((le_max_left R 0).trans hμR.le)).trans (le_max_left _ _)

private lemma affine_image_Ioi (c : ℝ) :
    (fun μ : ℝ ↦ Real.pi * μ + c) '' Ioi 0 = Ioi c := by
  ext u
  refine ⟨?_, fun hu ↦ ?_⟩
  · rintro ⟨μ, hμ, rfl⟩
    exact lt_add_of_pos_left c (mul_pos Real.pi_pos (mem_Ioi.mp hμ))
  · refine ⟨(u - c) / Real.pi, div_pos (sub_pos.mpr hu) Real.pi_pos, ?_⟩
    field_simp [Real.pi_ne_zero]; ring

private lemma injOn_affine_pi (c : ℝ) : InjOn (fun μ : ℝ ↦ Real.pi * μ + c) (Ioi 0) :=
  fun _ _ _ _ h ↦ mul_left_cancel₀ Real.pi_ne_zero (add_right_cancel h)

private lemma hasDerivWithinAt_affine_pi (c μ : ℝ) :
    HasDerivWithinAt (fun t : ℝ ↦ Real.pi * t + c) Real.pi (Ioi 0) μ := by
  simpa using (((hasDerivAt_id μ).const_mul Real.pi).add_const c).hasDerivWithinAt

private lemma setIntegral_Ioi_comp_pi_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (c : ℝ) :
    ∫ u in Ioi c, g u = Real.pi • ∫ μ in Ioi 0, g (Real.pi * μ + c) := by
  rw [← affine_image_Ioi c, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun μ _ ↦ hasDerivWithinAt_affine_pi c μ) (injOn_affine_pi c)]
  simp [abs_of_pos Real.pi_pos, integral_smul]

private lemma integrableOn_Ioi_comp_pi_add_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℝ → E) (c : ℝ) :
    IntegrableOn g (Ioi c) ↔ IntegrableOn (fun μ ↦ g (Real.pi * μ + c)) (Ioi 0) := by
  rw [← affine_image_Ioi c, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun μ _ ↦ hasDerivWithinAt_affine_pi c μ) (injOn_affine_pi c)]
  simp only [abs_of_pos Real.pi_pos]
  exact integrable_smul_iff (f := fun μ ↦ g (Real.pi * μ + c)) Real.pi_ne_zero

private lemma cosh_affine_identity {ε μ : ℝ} (hε : 0 < ε) :
    2 * ε ^ 2 * Real.cosh (Real.pi * μ) + 1 =
      Real.exp (Real.pi * μ + 2 * Real.log ε) +
        ε ^ 4 * Real.exp (-(Real.pi * μ + 2 * Real.log ε)) + 1 := by
  have hexp_log : ε ^ 2 = Real.exp (2 * Real.log ε) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hε, mul_comm]; norm_cast
  have h1 : ε ^ 2 * Real.exp (Real.pi * μ) = Real.exp (Real.pi * μ + 2 * Real.log ε) := by
    rw [hexp_log, ← Real.exp_add, add_comm]
  have h2 : ε ^ 2 * Real.exp (-(Real.pi * μ)) =
      ε ^ 4 * Real.exp (-(Real.pi * μ + 2 * Real.log ε)) := by
    rw [show ε ^ 4 = ε ^ 2 * ε ^ 2 by ring, mul_assoc]
    congr 1; rw [hexp_log, ← Real.exp_add]; congr 1; ring
  rw [Real.cosh_eq]
  linarith

private lemma cosh_integrand_rewrite {β : ℂ} {k : ℕ} {v : ℝ → ℂ} {ε μ : ℝ} (hε : 0 < ε) :
    Complex.exp (Real.pi * β * μ) * v μ /
        (2 * (ε : ℂ) ^ 2 * Real.cosh (Real.pi * μ) + 1) ^ k =
      (ε : ℂ) ^ (-2 * β) *
        (Complex.exp (β * (Real.pi * μ + 2 * Real.log ε)) * v μ /
          (Complex.exp (Real.pi * μ + 2 * Real.log ε) +
            (ε : ℂ) ^ 4 * Complex.exp (-(Real.pi * μ + 2 * Real.log ε)) + 1) ^ k) := by
  have hc_pow : (ε : ℂ) ^ (-2 * β) = Complex.exp (-2 * β * (Real.log ε : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hε.ne'),
      ← Complex.ofReal_log hε.le, mul_comm]
  have hnum : Complex.exp (Real.pi * β * μ) =
      (ε : ℂ) ^ (-2 * β) * Complex.exp (β * (Real.pi * μ + 2 * Real.log ε)) := by
    rw [hc_pow, ← Complex.exp_add]
    congr 1; ring
  have hden : (2 * (ε : ℂ) ^ 2 * Real.cosh (Real.pi * μ) + 1) =
      Complex.exp (Real.pi * μ + 2 * Real.log ε) +
        (ε : ℂ) ^ 4 * Complex.exp (-(Real.pi * μ + 2 * Real.log ε)) + 1 := by
    have hreal := congrArg (fun x : ℝ ↦ (x : ℂ)) (cosh_affine_identity (μ := μ) hε)
    push_cast at hreal ⊢
    exact hreal
  rw [hnum, hden]; ring

private lemma norm_exp_div_exp_add_one_pow_integrable {β : ℂ} {k : ℕ}
    (hre₀ : 0 < β.re) (hre₁ : β.re < k) :
    Integrable (fun u : ℝ ↦ Real.exp (β.re * u) / (Real.exp u + 1) ^ k) volume := by
  have hint := Complex.integrable_exp_div_exp_add_one_pow (β := β) (k := k) hre₀ hre₁
  refine hint.norm.congr (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [norm_div, norm_pow, Complex.norm_exp]
  have hden : 0 ≤ Real.exp u + 1 := by positivity
  have hcast : Complex.exp (u : ℂ) + 1 = ((Real.exp u + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg hden]
  simp [Complex.mul_re]

private lemma sin_pi_mul_ne_zero_of_lt {β : ℂ} (hre₀ : 0 < β.re) (hre₁ : β.re < 2)
    (hβ : β ≠ 1) :
    Complex.sin (Real.pi * β) ≠ 0 := by
  intro hsin
  rw [Complex.sin_eq_zero_iff] at hsin
  obtain ⟨m, hm⟩ := hsin
  rw [mul_comm (m : ℂ)] at hm
  have hβm : β = m := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hm
  have hmre : (m : ℝ) = β.re := by rw [hβm]; simp
  rw [← hmre] at hre₀ hre₁
  have hm0 : (0 : ℤ) < m := Int.cast_pos.mp hre₀
  have hm2 : m < (2 : ℤ) := Int.cast_lt.mp hre₁
  have hm1 : m = 1 := by omega
  exact hβ (by rw [hβm, hm1, Int.cast_one])

private lemma cosh_denom_cast (c u : ℝ) :
    Complex.exp (u : ℂ) + (c : ℂ) ^ 4 * Complex.exp (-u : ℂ) + 1 =
      ((Real.exp u + c ^ 4 * Real.exp (-u) + 1 : ℝ) : ℂ) := by
  push_cast; rfl

private lemma cosh_denom_pow_ne_zero (c u : ℝ) (k : ℕ) :
    (Complex.exp (u : ℂ) + (c : ℂ) ^ 4 * Complex.exp (-u : ℂ) + 1) ^ k ≠ 0 := by
  rw [cosh_denom_cast]
  exact pow_ne_zero k (Complex.ofReal_ne_zero.mpr (by positivity))

private lemma cosh_denom_continuous (c : ℝ) (k : ℕ) :
    Continuous (fun u : ℝ ↦ (Complex.exp (u : ℂ) + (c : ℂ) ^ 4 * Complex.exp (-u : ℂ) + 1) ^ k) :=
  ((Complex.continuous_exp.comp Complex.continuous_ofReal |>.add
    (continuous_const.mul (Complex.continuous_exp.comp
      Complex.continuous_ofReal.neg))).add continuous_const).pow k

private lemma norm_cexp_mul_v_div_cosh_denom_le {β : ℂ} {k : ℕ} {v : ℝ → ℂ} {M c u : ℝ}
    (hvbd : ‖v ((u - 2 * Real.log c) / Real.pi)‖ ≤ M) :
    ‖Complex.exp (β * u) * v ((u - 2 * Real.log c) / Real.pi) /
        (Complex.exp u + (c : ℂ) ^ 4 * Complex.exp (-u) + 1) ^ k‖ ≤
      M * (Real.exp (β.re * u) / (Real.exp u + 1) ^ k) := by
  have hden_pos : 0 < Real.exp u + c ^ 4 * Real.exp (-u) + 1 := by positivity
  have hden_ge : Real.exp u + 1 ≤ Real.exp u + c ^ 4 * Real.exp (-u) + 1 := by
    linarith [mul_nonneg (pow_nonneg (sq_nonneg c) 2) (Real.exp_pos (-u)).le]
  rw [norm_div, norm_mul, norm_pow, Complex.norm_exp, cosh_denom_cast, Complex.norm_real,
    Real.norm_of_nonneg hden_pos.le]
  have hexp_re : (β * (u : ℂ)).re = β.re * u := by simp
  rw [hexp_re]
  calc
    Real.exp (β.re * u) * ‖v ((u - 2 * Real.log c) / Real.pi)‖ /
        (Real.exp u + c ^ 4 * Real.exp (-u) + 1) ^ k
        ≤ Real.exp (β.re * u) * M / (Real.exp u + 1) ^ k := by
          gcongr
          exact mul_nonneg (Real.exp_pos _).le (le_trans (norm_nonneg _) hvbd)
    _ = M * (Real.exp (β.re * u) / (Real.exp u + 1) ^ k) := by ring

private lemma tendsto_cosh_shifted_arg (u : ℝ) :
    Tendsto (fun ε : ℝ ↦ (u - 2 * Real.log ε) / Real.pi) (𝓝[>] 0) atTop := by
  have hlog : Tendsto (fun ε : ℝ ↦ 2 * Real.log ε) (𝓝[>] 0) atBot :=
    tendsto_const_nhds.pos_mul_atBot two_pos Real.tendsto_log_nhdsGT_zero
  have htop : Tendsto (fun ε : ℝ ↦ u + -(2 * Real.log ε)) (𝓝[>] 0) atTop :=
    (tendsto_const_nhds (x := u)).add_atTop (tendsto_neg_atBot_atTop.comp hlog)
  exact (htop.atTop_div_const Real.pi_pos).congr (fun ε ↦ by ring)

private lemma tendsto_cosh_denom_pow (u : ℝ) (k : ℕ) :
    Tendsto (fun ε : ℝ ↦ (Complex.exp (u : ℂ) + (ε : ℂ) ^ 4 * Complex.exp (-u : ℂ) + 1) ^ k)
      (𝓝[>] 0) (𝓝 ((Complex.exp (u : ℂ) + 1) ^ k)) := by
  have h0 : Tendsto (fun ε : ℝ ↦ (ε : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa using (((tendsto_const_nhds.add ((h0.pow 4).mul tendsto_const_nhds)).add
    tendsto_const_nhds)).pow k

private lemma continuousOn_cosh_integrand {β : ℂ} {k : ℕ} {v : ℝ → ℂ}
    (hv_cont : ContinuousOn v (Ici 0)) (c : ℝ) :
    ContinuousOn (fun u : ℝ ↦ Complex.exp (β * u) * v ((u - 2 * Real.log c) / Real.pi) /
        (Complex.exp u + (c : ℂ) ^ 4 * Complex.exp (-u) + 1) ^ k) (Ioi (2 * Real.log c)) :=
  ((Complex.continuous_exp.comp
    (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mul
    (hv_cont.comp ((continuous_id.sub continuous_const).div_const Real.pi).continuousOn
      fun _ hu ↦ (div_pos (sub_pos.mpr hu) Real.pi_pos).le)).div₀
    (cosh_denom_continuous c k).continuousOn fun u _ ↦ cosh_denom_pow_ne_zero c u k

/-- Integrability on $(0, \infty)$ of the hyperbolic-cosine Laplace kernel for any
$\varepsilon \ne 0$, $k \in \mathbb{N}$ with $0 < \mathrm{Re}\,\beta < k$, and continuous
bounded-at-infinity amplitude $v$. -/
theorem integrableOn_Ioi_cexp_mul_div_cosh_pow {β : ℂ} {k : ℕ} (hre₀ : 0 < β.re)
    (hre₁ : β.re < k) {v : ℝ → ℂ} (hv_cont : ContinuousOn v (Ici 0))
    (hv_lim : Tendsto v atTop (𝓝 1)) {ε : ℝ} (hε : ε ≠ 0) :
    IntegrableOn (fun μ : ℝ ↦ Complex.exp (Real.pi * β * μ) * v μ /
      (2 * (ε : ℂ) ^ 2 * Real.cosh (Real.pi * μ) + 1) ^ k) (Ioi 0) := by
  have hεsq : (ε : ℂ) ^ 2 = (((|ε| : ℝ) : ℂ) ^ 2) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, sq_abs]
  simp_rw [hεsq]
  have hεabs : 0 < |ε| := abs_pos.mpr hε
  obtain ⟨M, _, hM⟩ := continuousOn_bounded_of_tendsto hv_cont hv_lim
  let g : ℝ → ℂ := fun u ↦ Complex.exp (β * u) * v ((u - 2 * Real.log |ε|) / Real.pi) /
    (Complex.exp u + ((|ε| : ℝ) : ℂ) ^ 4 * Complex.exp (-u) + 1) ^ k
  have hg_int : IntegrableOn g (Ioi (2 * Real.log |ε|)) := by
    refine ((norm_exp_div_exp_add_one_pow_integrable hre₀ hre₁).const_mul M).integrableOn.mono'
      ?_ ?_
    · exact (continuousOn_cosh_integrand hv_cont |ε|).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 2 * Real.log |ε| < u)
      exact norm_cexp_mul_v_div_cosh_denom_le (hM _ (div_pos (sub_pos.mpr hu) Real.pi_pos).le)
  have hg_comp : IntegrableOn (fun μ ↦ g (Real.pi * μ + 2 * Real.log |ε|)) (Ioi 0) :=
    (integrableOn_Ioi_comp_pi_add_iff g (2 * Real.log |ε|)).mp hg_int
  refine (hg_comp.const_mul (((|ε| : ℝ) : ℂ) ^ (-2 * β))).congr
    (Eventually.of_forall fun μ ↦ ?_)
  dsimp only [g]
  have harg : (Real.pi * μ + 2 * Real.log |ε| - 2 * Real.log |ε|) / Real.pi = μ := by
    field_simp [Real.pi_ne_zero]; ring
  rw [harg]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [← cosh_integrand_rewrite hεabs]

private lemma tendsto_cosh_shifted_integral {β : ℂ} {k : ℕ}
    {v : ℝ → ℂ} (hv_cont : ContinuousOn v (Ici 0)) (hv_lim : Tendsto v atTop (𝓝 1))
    {W : ℝ → ℝ → ℂ} {bound : ℝ → ℝ}
    (hW_cont : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousOn (W ε) (Ioi (2 * Real.log ε)))
    (hW_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u, 2 * Real.log ε < u →
      ‖W ε u‖ * (Real.exp (β.re * u) / (Real.exp u + 1) ^ k) ≤ bound u)
    (hbound_nonneg : ∀ u, 0 ≤ bound u) (hbound_int : Integrable bound volume)
    (hW_lim : ∀ u : ℝ, Tendsto (fun ε ↦ W ε u) (𝓝[>] (0 : ℝ)) (𝓝 1)) :
    Tendsto (fun ε : ℝ ↦ (ε : ℂ) ^ (2 * β) *
        ∫ μ in Ioi (0 : ℝ), W ε (Real.pi * μ + 2 * Real.log ε) *
          Complex.exp (Real.pi * β * μ) * v μ /
          (2 * (ε : ℂ) ^ 2 * Real.cosh (Real.pi * μ) + 1) ^ k)
      (𝓝[>] (0 : ℝ)) (𝓝 ((Real.pi : ℂ)⁻¹ * Complex.betaIntegral β ((k : ℂ) - β))) := by
  obtain ⟨M, _, hM⟩ := continuousOn_bounded_of_tendsto hv_cont hv_lim
  let G : ℝ → ℝ → ℂ := fun ε u ↦
    W ε u * (Complex.exp (β * u) * v ((u - 2 * Real.log ε) / Real.pi) /
      (Complex.exp u + (ε : ℂ) ^ 4 * Complex.exp (-u) + 1) ^ k)
  let F : ℝ → ℝ → ℂ := fun ε u ↦ if 2 * Real.log ε < u then G ε u else 0
  have hF_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F ε) volume := by
    filter_upwards [hW_cont] with ε hWc
    have hGc : ContinuousOn (G ε) (Ioi (2 * Real.log ε)) :=
      hWc.mul (continuousOn_cosh_integrand (β := β) (k := k) hv_cont ε)
    have hmeas := (aestronglyMeasurable_indicator_iff (μ := volume) measurableSet_Ioi).mpr
      (hGc.aestronglyMeasurable measurableSet_Ioi)
    refine hmeas.congr (Eventually.of_forall fun u ↦ ?_)
    by_cases hu : 2 * Real.log ε < u <;> simp [F, hu, Set.indicator_of_mem, Set.indicator_of_notMem]
  have h_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ u ∂volume, ‖F ε u‖ ≤ M * bound u := by
    filter_upwards [hW_bound] with ε hWb
    filter_upwards with u
    by_cases hu : 2 * Real.log ε < u
    · simp only [F, G, hu, ↓reduceIte, norm_mul]
      have h1 := norm_cexp_mul_v_div_cosh_denom_le (β := β) (k := k) (c := ε) (u := u)
        (hM _ (div_pos (sub_pos.mpr hu) Real.pi_pos).le)
      calc
        ‖W ε u‖ * ‖Complex.exp (β * u) * v ((u - 2 * Real.log ε) / Real.pi) /
            (Complex.exp u + (ε : ℂ) ^ 4 * Complex.exp (-u) + 1) ^ k‖
            ≤ ‖W ε u‖ * (M * (Real.exp (β.re * u) / (Real.exp u + 1) ^ k)) := by gcongr
        _ = M * (‖W ε u‖ * (Real.exp (β.re * u) / (Real.exp u + 1) ^ k)) := by ring
        _ ≤ M * bound u := by gcongr; exact hWb u hu
    · simp only [F, hu, ↓reduceIte, norm_zero]; exact mul_nonneg (by positivity) (hbound_nonneg u)
  have h_lim : ∀ᵐ u ∂volume, Tendsto (fun ε ↦ F ε u) (𝓝[>] (0 : ℝ))
      (𝓝 (Complex.exp (β * u) / (Complex.exp u + 1) ^ k)) := by
    filter_upwards with u
    have hlog_bot : Tendsto (fun ε : ℝ ↦ 2 * Real.log ε) (𝓝[>] 0) atBot :=
      tendsto_const_nhds.pos_mul_atBot two_pos Real.tendsto_log_nhdsGT_zero
    have hnum := (tendsto_const_nhds (x := Complex.exp (β * (u : ℂ)))).mul
      (hv_lim.comp (tendsto_cosh_shifted_arg u))
    have hden_ne : (Complex.exp (u : ℂ) + 1) ^ k ≠ 0 := by
      have hcast : Complex.exp (u : ℂ) + 1 = ((Real.exp u + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast]; exact pow_ne_zero k (Complex.ofReal_ne_zero.mpr (by positivity))
    simp only [mul_one] at hnum
    have hG_lim := (hW_lim u).mul (hnum.div (tendsto_cosh_denom_pow u k) hden_ne)
    rw [one_mul] at hG_lim
    refine hG_lim.congr' ?_
    filter_upwards [hlog_bot.eventually_lt_atBot u] with ε hεu
    simp [F, G, hεu]
  have hdct := tendsto_integral_filter_of_dominated_convergence
    (fun u ↦ M * bound u) hF_meas h_bound (hbound_int.const_mul M) h_lim
  have hpi := hdct.const_mul ((Real.pi : ℂ)⁻¹)
  rw [Complex.integral_exp_div_exp_add_one_pow_eq_betaIntegral] at hpi
  refine hpi.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hF_eq : ∫ u, F ε u = ∫ u in Ioi (2 * Real.log ε), G ε u := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    by_cases hu : 2 * Real.log ε < u <;> simp [F, hu, Set.indicator_of_mem, Set.indicator_of_notMem]
  rw [hF_eq, setIntegral_Ioi_comp_pi_add _ (2 * Real.log ε), Complex.real_smul,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
  have hcancel : (ε : ℂ) ^ (2 * β) * (ε : ℂ) ^ (-2 * β) = 1 := by
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hε.ne'),
      show 2 * β + -2 * β = 0 by ring, Complex.cpow_zero]
  have hcongr : ∫ μ in Ioi (0 : ℝ), W ε (Real.pi * μ + 2 * Real.log ε) *
        Complex.exp (Real.pi * β * μ) * v μ /
        (2 * (ε : ℂ) ^ 2 * Real.cosh (Real.pi * μ) + 1) ^ k =
      (ε : ℂ) ^ (-2 * β) * ∫ μ in Ioi (0 : ℝ), G ε (Real.pi * μ + 2 * Real.log ε) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun μ _ ↦ ?_
    have harg : (Real.pi * μ + 2 * Real.log ε - 2 * Real.log ε) / Real.pi = μ := by
      field_simp [Real.pi_ne_zero]; ring
    dsimp only [G]
    rw [harg]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [mul_assoc (W _ _), mul_div_assoc (W _ _),
      cosh_integrand_rewrite (β := β) (k := k) (v := v) (μ := μ) hε]
    ring
  rw [hcongr, ← mul_assoc, hcancel, one_mul]

/-- Rescaled limit as $\varepsilon \to 0^+$ of the hyperbolic-cosine Laplace integral for any
$k \in \mathbb{N}$ and $0 < \mathrm{Re}\,\beta < k$. -/
theorem tendsto_cpow_mul_setIntegral_Ioi_cosh_pow {β : ℂ} {k : ℕ} (hre₀ : 0 < β.re)
    (hre₁ : β.re < k) {v : ℝ → ℂ} (hv_cont : ContinuousOn v (Ici 0))
    (hv_lim : Tendsto v atTop (𝓝 1)) :
    Tendsto (fun ε : ℝ ↦ (ε : ℂ) ^ (2 * β) *
        ∫ μ in Ioi (0 : ℝ), Complex.exp (Real.pi * β * μ) * v μ /
          (2 * (ε : ℂ) ^ 2 * Real.cosh (Real.pi * μ) + 1) ^ k)
      (𝓝[>] (0 : ℝ)) (𝓝 ((Real.pi : ℂ)⁻¹ * Complex.betaIntegral β ((k : ℂ) - β))) := by
  simpa only [one_mul] using tendsto_cosh_shifted_integral (β := β) (k := k) hv_cont hv_lim
    (W := fun _ _ ↦ 1) (bound := fun u ↦ Real.exp (β.re * u) / (Real.exp u + 1) ^ k)
    (Eventually.of_forall fun _ ↦ continuousOn_const)
    (Eventually.of_forall fun _ _ _ ↦ by simp) (fun _ ↦ by positivity)
    (norm_exp_div_exp_add_one_pow_integrable hre₀ hre₁) (fun _ ↦ tendsto_const_nhds)

private lemma isEquivalent_of_cpow_mul_tendsto {f : ℝ → ℂ} {β L : ℂ} (hL : L ≠ 0)
    (ht : Tendsto (fun ε : ℝ ↦ (ε : ℂ) ^ (2 * β) * f ε) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    f ~[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ L * (ε : ℂ) ^ (-2 * β)) := by
  have hdiv : Tendsto ((fun ε : ℝ ↦ (ε : ℂ) ^ (2 * β) * f ε) / fun _ ↦ L) (𝓝[>] (0 : ℝ))
      (𝓝 1) := by
    simpa [Pi.div_def, div_self hL] using ht.div_const L
  have hmul := (IsEquivalent.refl (l := 𝓝[>] (0 : ℝ))
    (u := fun ε : ℝ ↦ (ε : ℂ) ^ (-2 * β))).mul (isEquivalent_of_tendsto_one hdiv)
  refine (hmul.congr_left ?_).congr_right (Eventually.of_forall fun ε ↦ by
    dsimp only [Pi.mul_apply]; ring)
  filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
  dsimp only [Pi.mul_apply]
  rw [← mul_assoc, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hε.ne'),
    show -2 * β + 2 * β = 0 by ring, Complex.cpow_zero, one_mul]

/-- Leading-order $\varepsilon \to 0^+$ asymptotics for the $k = 1$ hyperbolic-cosine Laplace
integral with $0 < \mathrm{Re}\,\beta < 1$. -/
theorem isEquivalent_setIntegral_Ioi_cexp_div_cosh {β : ℂ} (hre₀ : 0 < β.re) (hre₁ : β.re < 1)
    {v : ℝ → ℂ} (hv_cont : ContinuousOn v (Ici 0)) (hv_lim : Tendsto v atTop (𝓝 1)) :
    (fun ε : ℝ ↦ ∫ μ in Ioi (0 : ℝ), Complex.exp (Real.pi * β * μ) * v μ /
        (2 * (ε : ℂ) ^ 2 * Real.cosh (Real.pi * μ) + 1)) ~[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ ↦ (ε : ℂ) ^ (-2 * β) / Complex.sin (Real.pi * β)) := by
  have ht := tendsto_cpow_mul_setIntegral_Ioi_cosh_pow (β := β) (k := 1) hre₀
    (by simpa using hre₁) hv_cont hv_lim
  simp only [pow_one, Nat.cast_one] at ht
  have hβ := Complex.integral_exp_div_exp_add_one_pow_eq_betaIntegral (β := β) (k := 1)
  simp only [pow_one, Nat.cast_one] at hβ
  rw [← hβ, Complex.integral_exp_div_exp_add_one hre₀ hre₁] at ht
  have hval : (Real.pi : ℂ)⁻¹ * (Real.pi / Complex.sin (Real.pi * β)) =
      (Complex.sin (Real.pi * β))⁻¹ := by
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  rw [hval] at ht
  have hne : (Complex.sin (Real.pi * β))⁻¹ ≠ 0 :=
    inv_ne_zero (sin_pi_mul_ne_zero_of_lt hre₀ (by linarith) fun h ↦ by
      rw [h, Complex.one_re] at hre₁; norm_num at hre₁)
  exact (isEquivalent_of_cpow_mul_tendsto hne ht).congr_right
    (Eventually.of_forall fun ε ↦ by ring)

/-- Leading-order $\varepsilon \to 0^+$ asymptotics for the $k = 2$ hyperbolic-cosine Laplace
integral with $0 < \mathrm{Re}\,\beta < 2$ and $\beta \ne 1$. -/
theorem isEquivalent_setIntegral_Ioi_cexp_div_cosh_sq {β : ℂ} (hre₀ : 0 < β.re) (hre₁ : β.re < 2)
    (hβ : β ≠ 1) {v : ℝ → ℂ} (hv_cont : ContinuousOn v (Ici 0))
    (hv_lim : Tendsto v atTop (𝓝 1)) :
    (fun ε : ℝ ↦ ∫ μ in Ioi (0 : ℝ), Complex.exp (Real.pi * β * μ) * v μ /
        (2 * (ε : ℂ) ^ 2 * Real.cosh (Real.pi * μ) + 1) ^ 2) ~[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ ↦ (1 - β) * (ε : ℂ) ^ (-2 * β) / Complex.sin (Real.pi * β)) := by
  have ht := tendsto_cpow_mul_setIntegral_Ioi_cosh_pow (β := β) (k := 2) hre₀
    (by simpa using hre₁) hv_cont hv_lim
  simp only [Nat.cast_ofNat] at ht
  have hβ2 := Complex.integral_exp_div_exp_add_one_pow_eq_betaIntegral (β := β) (k := 2)
  simp only [Nat.cast_ofNat] at hβ2
  rw [← hβ2, Complex.integral_exp_div_exp_add_one_sq hre₀ hre₁ hβ] at ht
  have hval : (Real.pi : ℂ)⁻¹ * (Real.pi * (1 - β) / Complex.sin (Real.pi * β)) =
      (1 - β) / Complex.sin (Real.pi * β) := by
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  rw [hval] at ht
  have hne : (1 - β) / Complex.sin (Real.pi * β) ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr hβ.symm) (sin_pi_mul_ne_zero_of_lt hre₀ hre₁ hβ)
  exact (isEquivalent_of_cpow_mul_tendsto hne ht).congr_right
    (Eventually.of_forall fun ε ↦ by ring)

/-- Leading-order $\varepsilon \to 0^+$ asymptotics for the $k = 2$ hyperbolic-cosine Laplace
integral at the removable-singularity parameter $\beta = 1$. -/
theorem isEquivalent_setIntegral_Ioi_cexp_div_cosh_sq_one {v : ℝ → ℂ}
    (hv_cont : ContinuousOn v (Ici 0)) (hv_lim : Tendsto v atTop (𝓝 1)) :
    (fun ε : ℝ ↦ ∫ μ in Ioi (0 : ℝ), Complex.exp (Real.pi * μ) * v μ /
        (2 * (ε : ℂ) ^ 2 * Real.cosh (Real.pi * μ) + 1) ^ 2) ~[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ ↦ (Real.pi : ℂ)⁻¹ * (ε : ℂ) ^ (-2 : ℂ)) := by
  have ht := tendsto_cpow_mul_setIntegral_Ioi_cosh_pow (β := 1) (k := 2) (by simp) (by norm_num)
    hv_cont hv_lim
  simp only [mul_one, Nat.cast_ofNat] at ht
  rw [show (2 : ℂ) - 1 = 1 by ring, Complex.betaIntegral_eval_one_right (by simp), div_one,
    mul_one] at ht
  have hne : (Real.pi : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  simpa using isEquivalent_of_cpow_mul_tendsto (β := 1) hne (by simpa using ht)

/-- Leading-order $\varepsilon \to 0^+$ asymptotics for the $\sqrt{\mu}$-weighted $k = 1$
hyperbolic-cosine Laplace integral with $0 < \mathrm{Re}\,\beta < 1$. -/
theorem isEquivalent_setIntegral_Ioi_sqrt_mul_cexp_div_cosh {β : ℂ} (hre₀ : 0 < β.re)
    (hre₁ : β.re < 1) {v : ℝ → ℂ} (hv_cont : ContinuousOn v (Ici 0))
    (hv_lim : Tendsto v atTop (𝓝 1)) :
    (fun ε : ℝ ↦ ∫ μ in Ioi (0 : ℝ), (Real.sqrt μ : ℂ) * Complex.exp (Real.pi * β * μ) * v μ /
        (2 * (ε : ℂ) ^ 2 * Real.cosh (Real.pi * μ) + 1)) ~[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ ↦ (Real.sqrt (2 * |Real.log ε| / Real.pi) : ℂ) * (ε : ℂ) ^ (-2 * β) /
        Complex.sin (Real.pi * β)) := by
  let δ : ℝ := min (β.re / 2) ((1 - β.re) / 2)
  have hδpos : 0 < δ := lt_min (half_pos hre₀) (half_pos (sub_pos.mpr hre₁))
  have hβ_plus : β.re + δ < 1 := by linarith [min_le_right (β.re / 2) ((1 - β.re) / 2)]
  have hβ_minus : 0 < β.re - δ := by linarith [min_le_left (β.re / 2) ((1 - β.re) / 2)]
  let bound : ℝ → ℝ := fun u ↦ δ⁻¹ *
    (Real.exp ((β.re + δ) * u) / (Real.exp u + 1) +
      Real.exp ((β.re - δ) * u) / (Real.exp u + 1))
  have hbound_int : Integrable bound volume := by
    have h1 := norm_exp_div_exp_add_one_pow_integrable (β := (β.re + δ : ℝ)) (k := 1)
      (by simp only [Complex.ofReal_add, Complex.add_re, Complex.ofReal_re]; linarith)
      (by simp only [Complex.ofReal_add, Complex.add_re, Complex.ofReal_re, Nat.cast_one]
          exact hβ_plus)
    have h2 := norm_exp_div_exp_add_one_pow_integrable (β := (β.re - δ : ℝ)) (k := 1)
      (by simp only [Complex.ofReal_sub, Complex.sub_re, Complex.ofReal_re]; linarith)
      (by simp only [Complex.ofReal_sub, Complex.sub_re, Complex.ofReal_re, Nat.cast_one]; linarith)
    simpa only [pow_one, Complex.ofReal_re, Pi.add_apply] using (h1.add h2).const_mul δ⁻¹
  let W : ℝ → ℝ → ℂ := fun ε u ↦ (Real.sqrt (1 + u / (2 * |Real.log ε|)) : ℂ)
  have h_small : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ Real.exp (-(1 / 2 : ℝ)) :=
    eventually_mem_nhdsWithin.and
      ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually (Iic_mem_nhds (Real.exp_pos _)))
  have hW_cont : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousOn (W ε) (Ioi (2 * Real.log ε)) :=
    Eventually.of_forall fun ε ↦ (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
      (continuous_const.add (continuous_id.div_const _)))).continuousOn
  have hW_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u, 2 * Real.log ε < u →
      ‖W ε u‖ * (Real.exp (β.re * u) / (Real.exp u + 1) ^ 1) ≤ bound u := by
    filter_upwards [h_small] with ε ⟨hε, hεexp⟩ u hu
    have hlog_neg : Real.log ε ≤ -(1 / 2 : ℝ) := by rwa [← Real.exp_le_exp, Real.exp_log hε]
    have h2abs : 1 ≤ 2 * |Real.log ε| := by rw [abs_of_nonpos (by linarith)]; linarith
    have hsqrt_le : Real.sqrt (1 + u / (2 * |Real.log ε|)) ≤ 1 + |u| := by
      have h1 : 1 + u / (2 * |Real.log ε|) ≤ 1 + |u| := by
        have hd : u / (2 * |Real.log ε|) ≤ |u| / (2 * |Real.log ε|) :=
          div_le_div_of_nonneg_right (le_abs_self u) (by positivity)
        linarith [div_le_self (abs_nonneg u) h2abs]
      exact (Real.sqrt_le_sqrt h1).trans
        ((Real.sqrt_le_left (by positivity)).mpr (by nlinarith [abs_nonneg u]))
    have hexp_dom : 1 + |u| ≤ δ⁻¹ * (Real.exp (δ * u) + Real.exp (-δ * u)) := by
      have h1 : δ * (1 + |u|) ≤ Real.exp (δ * |u|) := by
        have hex := Real.add_one_le_exp (δ * |u|)
        have hδ1 : δ ≤ 1 := by linarith [min_le_left (β.re / 2) ((1 - β.re) / 2)]
        linarith
      have h2 : Real.exp (δ * |u|) ≤ Real.exp (δ * u) + Real.exp (-δ * u) := by
        rcases le_total 0 u with hu0 | hu0
        · rw [abs_of_nonneg hu0]; linarith [Real.exp_pos (-δ * u)]
        · rw [abs_of_nonpos hu0, mul_neg, ← neg_mul]; linarith [Real.exp_pos (δ * u)]
      rw [← div_eq_inv_mul, le_div_iff₀ hδpos, mul_comm]; exact h1.trans h2
    rw [pow_one]
    dsimp only [W, bound]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc
      Real.sqrt (1 + u / (2 * |Real.log ε|)) * (Real.exp (β.re * u) / (Real.exp u + 1))
          ≤ (δ⁻¹ * (Real.exp (δ * u) + Real.exp (-δ * u))) *
              (Real.exp (β.re * u) / (Real.exp u + 1)) := by
            gcongr; exact hsqrt_le.trans hexp_dom
      _ = δ⁻¹ * (Real.exp ((β.re + δ) * u) / (Real.exp u + 1) +
            Real.exp ((β.re - δ) * u) / (Real.exp u + 1)) := by
          rw [show Real.exp ((β.re + δ) * u) = Real.exp (δ * u) * Real.exp (β.re * u) by
                rw [← Real.exp_add]; ring_nf,
              show Real.exp ((β.re - δ) * u) = Real.exp (-δ * u) * Real.exp (β.re * u) by
                rw [← Real.exp_add]; ring_nf]
          ring
  have hW_lim : ∀ u : ℝ, Tendsto (fun ε ↦ W ε u) (𝓝[>] (0 : ℝ)) (𝓝 1) := fun u ↦ by
    have h2abs : Tendsto (fun ε : ℝ ↦ 2 * |Real.log ε|) (𝓝[>] 0) atTop :=
      tendsto_const_nhds.pos_mul_atTop two_pos
        (tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
    have hr : Tendsto (fun ε : ℝ ↦ Real.sqrt (1 + u / (2 * |Real.log ε|))) (𝓝[>] 0)
        (𝓝 (Real.sqrt (1 + 0))) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop h2abs))
    rw [add_zero, Real.sqrt_one] at hr
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp hr
  have ht := tendsto_cosh_shifted_integral (β := β) (k := 1) hv_cont hv_lim hW_cont hW_bound
    (fun u ↦ by dsimp only [bound]; positivity) hbound_int hW_lim
  simp only [pow_one, Nat.cast_one] at ht
  have hβ := Complex.integral_exp_div_exp_add_one_pow_eq_betaIntegral (β := β) (k := 1)
  simp only [pow_one, Nat.cast_one] at hβ
  rw [← hβ, Complex.integral_exp_div_exp_add_one hre₀ hre₁] at ht
  have hval : (Real.pi : ℂ)⁻¹ * (Real.pi / Complex.sin (Real.pi * β)) =
      (Complex.sin (Real.pi * β))⁻¹ := by
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  rw [hval] at ht
  have hne : (Complex.sin (Real.pi * β))⁻¹ ≠ 0 :=
    inv_ne_zero (sin_pi_mul_ne_zero_of_lt hre₀ (by linarith) fun h ↦ by
      rw [h, Complex.one_re] at hre₁; norm_num at hre₁)
  have heq := isEquivalent_of_cpow_mul_tendsto hne ht
  have hscale := ((IsEquivalent.refl (l := 𝓝[>] (0 : ℝ))
    (u := fun ε : ℝ ↦ (Real.sqrt (2 * |Real.log ε| / Real.pi) : ℂ))).mul heq)
  refine (hscale.congr_left ?_).congr_right
    (Eventually.of_forall fun ε ↦ by dsimp only [Pi.mul_apply]; ring)
  filter_upwards [h_small] with ε ⟨hε, hεexp⟩
  have hlog_neg : Real.log ε ≤ -(1 / 2 : ℝ) := by rwa [← Real.exp_le_exp, Real.exp_log hε]
  have hlog_lt0 : Real.log ε < 0 := by linarith
  dsimp only [Pi.mul_apply]
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun μ _ ↦ ?_
  have hsqrt : Real.sqrt (2 * |Real.log ε| / Real.pi) *
      Real.sqrt (1 + (Real.pi * μ + 2 * Real.log ε) / (2 * |Real.log ε|)) = Real.sqrt μ := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; rw [abs_of_neg hlog_lt0]; field_simp [hlog_lt0.ne, Real.pi_ne_zero]; ring
  dsimp only [W]
  calc
    (Real.sqrt (2 * |Real.log ε| / Real.pi) : ℂ) *
        ((Real.sqrt (1 + (Real.pi * μ + 2 * Real.log ε) / (2 * |Real.log ε|)) : ℂ) *
          Complex.exp (Real.pi * β * μ) * v μ / (2 * (ε : ℂ) ^ 2 * Real.cosh (Real.pi * μ) + 1))
        = ((Real.sqrt (2 * |Real.log ε| / Real.pi) *
            Real.sqrt (1 + (Real.pi * μ + 2 * Real.log ε) / (2 * |Real.log ε|)) : ℝ) : ℂ) *
            Complex.exp (Real.pi * β * μ) * v μ /
            (2 * (ε : ℂ) ^ 2 * Real.cosh (Real.pi * μ) + 1) := by push_cast; ring
    _ = (Real.sqrt μ : ℂ) * Complex.exp (Real.pi * β * μ) * v μ /
          (2 * (ε : ℂ) ^ 2 * Real.cosh (Real.pi * μ) + 1) := by rw [hsqrt]

private lemma isEquivalent_setIntegral_ofReal_rpow {f : ℝ → ℝ → ℝ} {fc : ℝ → ℝ → ℂ}
    {g : ℝ → ℝ} {gc : ℝ → ℂ} {v : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Ici 0)) (hv_lim : Tendsto v atTop (𝓝 1))
    (hc : ContinuousOn (fun μ ↦ (v μ : ℂ)) (Ici 0) →
      Tendsto (fun μ ↦ (v μ : ℂ)) atTop (𝓝 1) →
      (fun ε : ℝ ↦ ∫ μ in Ioi (0 : ℝ), fc ε μ) ~[𝓝[>] (0 : ℝ)] gc)
    (hf : ∀ ε μ, (f ε μ : ℂ) = fc ε μ)
    (hg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (g ε : ℂ) = gc ε) :
    (fun ε : ℝ ↦ ∫ μ in Ioi (0 : ℝ), f ε μ) ~[𝓝[>] (0 : ℝ)] g := by
  have hiff : (fun x ↦ ((∫ μ in Ioi (0 : ℝ), f x μ : ℝ) : ℂ)) ~[𝓝[>] (0 : ℝ)]
      (fun x ↦ (g x : ℂ)) ↔ (fun x ↦ ∫ μ in Ioi (0 : ℝ), f x μ) ~[𝓝[>] (0 : ℝ)] g := by
    simp only [IsEquivalent, isLittleO_iff, Pi.sub_apply, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
  have hc' := hc (Complex.continuous_ofReal.comp_continuousOn hv_cont)
    (by simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hv_lim)
  rw [← hiff]
  refine (hc'.congr_left (Eventually.of_forall fun ε ↦ ?_)).congr_right ?_
  · dsimp only
    have hint : ∫ μ in Ioi (0 : ℝ), fc ε μ = ∫ μ in Ioi (0 : ℝ), (f ε μ : ℂ) := by
      congr 1 with μ; exact (hf ε μ).symm
    exact hint.trans (integral_ofReal (𝕜 := ℂ))
  · filter_upwards [hg] with ε hε; exact hε.symm

private lemma ofReal_rpow_neg_two_mul {ε β : ℝ} (hε : 0 < ε) :
    ((ε ^ (-2 * β) : ℝ) : ℂ) = (ε : ℂ) ^ (-2 * (β : ℂ)) := by
  rw [Complex.ofReal_cpow hε.le]; push_cast; rfl

/-- Real-valued $k = 1$ hyperbolic-cosine Laplace integral asymptotics for $0 < \beta < 1$. -/
theorem isEquivalent_setIntegral_Ioi_exp_div_cosh {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {v : ℝ → ℝ} (hv_cont : ContinuousOn v (Ici 0)) (hv_lim : Tendsto v atTop (𝓝 1)) :
    (fun ε : ℝ ↦ ∫ μ in Ioi (0 : ℝ), Real.exp (Real.pi * β * μ) * v μ /
        (2 * ε ^ 2 * Real.cosh (Real.pi * μ) + 1)) ~[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ ↦ ε ^ (-2 * β) / Real.sin (Real.pi * β)) :=
  isEquivalent_setIntegral_ofReal_rpow hv_cont hv_lim
    (fun hvc hvl ↦ isEquivalent_setIntegral_Ioi_cexp_div_cosh (β := (β : ℂ))
      (by simpa) (by simpa) hvc hvl)
    (fun _ _ ↦ by push_cast; rfl)
    (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ by
      push_cast; rw [ofReal_rpow_neg_two_mul hε])

/-- Real-valued $k = 2$ hyperbolic-cosine Laplace integral asymptotics for $0 < \beta < 2$ and
$\beta \ne 1$. -/
theorem isEquivalent_setIntegral_Ioi_exp_div_cosh_sq {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 2)
    (hβ : β ≠ 1) {v : ℝ → ℝ} (hv_cont : ContinuousOn v (Ici 0))
    (hv_lim : Tendsto v atTop (𝓝 1)) :
    (fun ε : ℝ ↦ ∫ μ in Ioi (0 : ℝ), Real.exp (Real.pi * β * μ) * v μ /
        (2 * ε ^ 2 * Real.cosh (Real.pi * μ) + 1) ^ 2) ~[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ ↦ (1 - β) * ε ^ (-2 * β) / Real.sin (Real.pi * β)) :=
  isEquivalent_setIntegral_ofReal_rpow hv_cont hv_lim
    (fun hvc hvl ↦ isEquivalent_setIntegral_Ioi_cexp_div_cosh_sq (β := (β : ℂ))
      (by simpa) (by simpa) (by exact_mod_cast hβ) hvc hvl)
    (fun _ _ ↦ by push_cast; rfl)
    (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ by
      push_cast; rw [ofReal_rpow_neg_two_mul hε])

/-- Real-valued $\sqrt{\mu}$-weighted $k = 1$ hyperbolic-cosine Laplace integral asymptotics for
$0 < \beta < 1$. -/
theorem isEquivalent_setIntegral_Ioi_sqrt_mul_exp_div_cosh {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {v : ℝ → ℝ} (hv_cont : ContinuousOn v (Ici 0)) (hv_lim : Tendsto v atTop (𝓝 1)) :
    (fun ε : ℝ ↦ ∫ μ in Ioi (0 : ℝ), Real.sqrt μ * Real.exp (Real.pi * β * μ) * v μ /
        (2 * ε ^ 2 * Real.cosh (Real.pi * μ) + 1)) ~[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ ↦ Real.sqrt (2 * |Real.log ε| / Real.pi) * ε ^ (-2 * β) /
        Real.sin (Real.pi * β)) :=
  isEquivalent_setIntegral_ofReal_rpow hv_cont hv_lim
    (fun hvc hvl ↦ isEquivalent_setIntegral_Ioi_sqrt_mul_cexp_div_cosh (β := (β : ℂ))
      (by simpa) (by simpa) hvc hvl)
    (fun _ _ ↦ by push_cast; rfl)
    (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ by
      push_cast; rw [ofReal_rpow_neg_two_mul hε])

end CoshLaplace

/-! ### 4. Log-Power Fermi--Dirac Integrals -/

section FermiDiracLogPower

private noncomputable def fermiAntideriv (a μ : ℝ) : ℝ :=
  -(μ / (Real.pi * a * (a * Real.exp (Real.pi * μ) + 1))) -
    (Real.pi ^ 2 * a)⁻¹ * Real.log (a + Real.exp (-Real.pi * μ))

private lemma fermiAntideriv_hasDerivAt {a : ℝ} (ha : 0 < a) (μ : ℝ) :
    HasDerivAt (fermiAntideriv a)
      (μ * Real.exp (Real.pi * μ) / (a * Real.exp (Real.pi * μ) + 1) ^ 2) μ := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ Real.pi * a * (a * Real.exp (Real.pi * t) + 1))
      (Real.pi * a * (a * (Real.exp (Real.pi * μ) * Real.pi))) μ := by
    simpa [mul_assoc] using
      ((((hasDerivAt_id' μ).const_mul Real.pi).exp.const_mul a).add_const 1).const_mul
        (Real.pi * a)
  have hden1 : Real.pi * a * (a * Real.exp (Real.pi * μ) + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero Real.pi_ne_zero ha.ne') (by positivity)
  have hterm1 := ((hasDerivAt_id' μ).div hd1 hden1).neg
  have hd2 : HasDerivAt (fun t : ℝ ↦ a + Real.exp (-Real.pi * t))
      (Real.exp (-Real.pi * μ) * (-Real.pi)) μ := by
    simpa using ((hasDerivAt_id' μ).const_mul (-Real.pi)).exp.const_add a
  have hterm2 := (hd2.log (by positivity)).const_mul (Real.pi ^ 2 * a)⁻¹
  have hcomb : HasDerivAt (fermiAntideriv a)
      (-((1 * (Real.pi * a * (a * Real.exp (Real.pi * μ) + 1)) -
          μ * (Real.pi * a * (a * (Real.exp (Real.pi * μ) * Real.pi)))) /
        (Real.pi * a * (a * Real.exp (Real.pi * μ) + 1)) ^ 2) -
        (Real.pi ^ 2 * a)⁻¹ *
          (Real.exp (-Real.pi * μ) * (-Real.pi) / (a + Real.exp (-Real.pi * μ)))) μ :=
    hterm1.sub hterm2
  refine hcomb.congr_deriv ?_
  have hpos1 : 0 < a * Real.exp (Real.pi * μ) + 1 := by positivity
  have hpos2 : 0 < a + Real.exp (-Real.pi * μ) := by positivity
  field_simp [Real.pi_ne_zero, ha.ne', hpos1.ne', hpos2.ne']
  rw [Real.exp_neg]
  field_simp [(Real.exp_pos (Real.pi * μ)).ne']
  ring

private lemma tendsto_mul_exp_neg_pi :
    Tendsto (fun μ : ℝ ↦ μ * Real.exp (-Real.pi * μ)) atTop (𝓝 0) := by
  have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_const_nhds.pos_mul_atTop Real.pi_pos tendsto_id)
  have hsc := ht.const_mul Real.pi⁻¹
  rw [mul_zero] at hsc
  refine hsc.congr (fun μ ↦ ?_)
  dsimp [Function.comp_def]
  rw [pow_one, neg_mul]
  field_simp [Real.pi_ne_zero]

private lemma fermiAntideriv_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fermiAntideriv a) atTop (𝓝 (-(Real.pi ^ 2 * a)⁻¹ * Real.log a)) := by
  have h1 : Tendsto (fun μ : ℝ ↦ μ / (Real.pi * a * (a * Real.exp (Real.pi * μ) + 1)))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_mul_exp_neg_pi.const_mul (Real.pi * a ^ 2)⁻¹) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with μ (hμ : 0 ≤ μ); positivity
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with μ (hμ : 0 ≤ μ)
      have hden_ge : Real.pi * a ^ 2 * Real.exp (Real.pi * μ) ≤
          Real.pi * a * (a * Real.exp (Real.pi * μ) + 1) := by
        have : 0 ≤ Real.pi * a := by positivity
        nlinarith
      calc
        μ / (Real.pi * a * (a * Real.exp (Real.pi * μ) + 1))
            ≤ μ / (Real.pi * a ^ 2 * Real.exp (Real.pi * μ)) := by gcongr
        _ = (Real.pi * a ^ 2)⁻¹ * (μ * Real.exp (-(Real.pi * μ))) := by
              rw [Real.exp_neg]; field_simp [Real.pi_ne_zero, ha.ne']
  have hexp_neg : Tendsto (fun μ : ℝ ↦ Real.exp (-Real.pi * μ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr Real.pi_pos)
      tendsto_id)
  have hlog : Tendsto (fun μ : ℝ ↦ (Real.pi ^ 2 * a)⁻¹ * Real.log (a + Real.exp (-Real.pi * μ)))
      atTop (𝓝 ((Real.pi ^ 2 * a)⁻¹ * Real.log a)) :=
    ((Real.continuousAt_log ha.ne').tendsto.comp
      (by simpa using tendsto_const_nhds.add hexp_neg)).const_mul _
  have hsub := h1.neg.sub hlog
  rw [show (-(0 : ℝ) - (Real.pi ^ 2 * a)⁻¹ * Real.log a) =
      -(Real.pi ^ 2 * a)⁻¹ * Real.log a by ring] at hsub
  exact hsub

/-- Integrability on $(0, \infty)$ of
$\mu \mathrm{e}^{\pi \mu} / (\varepsilon^2 \mathrm{e}^{\pi \mu} + 1)^2$ for $\varepsilon \ne 0$. -/
theorem integrableOn_Ioi_mul_exp_div_exp_add_one_sq {ε : ℝ} (hε : ε ≠ 0) :
    IntegrableOn (fun μ : ℝ ↦
      μ * Real.exp (Real.pi * μ) / (ε ^ 2 * Real.exp (Real.pi * μ) + 1) ^ 2) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg'
    (fun μ _ ↦ fermiAntideriv_hasDerivAt (sq_pos_of_ne_zero hε) μ)
    (fun μ (hμ : 0 < μ) ↦ by positivity)
    (fermiAntideriv_tendsto (sq_pos_of_ne_zero hε))

/-- Closed-form evaluation of the $I_0(\varepsilon)$ Fermi--Dirac log-power integral for
$\varepsilon \ne 0$. -/
theorem integral_Ioi_mul_exp_div_exp_add_one_sq_eq {ε : ℝ} (hε : ε ≠ 0) :
    (2 * Real.pi)⁻¹ * ∫ μ in Ioi (0 : ℝ),
        μ * Real.exp (Real.pi * μ) / (ε ^ 2 * Real.exp (Real.pi * μ) + 1) ^ 2 =
      Real.log (1 + ε⁻¹ ^ 2) / (2 * Real.pi ^ 3 * ε ^ 2) := by
  have ha : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun μ _ ↦ fermiAntideriv_hasDerivAt ha μ)
    (fun μ (hμ : 0 < μ) ↦ by positivity) (fermiAntideriv_tendsto ha), fermiAntideriv]
  simp only [mul_zero, Real.exp_zero, neg_zero, zero_div]
  have hlog : Real.log (ε ^ 2 + 1) - Real.log (ε ^ 2) = Real.log (1 + ε⁻¹ ^ 2) := by
    rw [← Real.log_div (by positivity) ha.ne']; congr 1; field_simp [hε]
  calc
    (2 * Real.pi)⁻¹ * (-(Real.pi ^ 2 * ε ^ 2)⁻¹ * Real.log (ε ^ 2) -
        (0 - (Real.pi ^ 2 * ε ^ 2)⁻¹ * Real.log (ε ^ 2 + 1)))
        = (2 * Real.pi)⁻¹ * ((Real.pi ^ 2 * ε ^ 2)⁻¹ *
            (Real.log (ε ^ 2 + 1) - Real.log (ε ^ 2))) := by ring
    _ = Real.log (1 + ε⁻¹ ^ 2) / (2 * Real.pi ^ 3 * ε ^ 2) := by
          rw [hlog]; field_simp [Real.pi_ne_zero, hε]

/-- Leading-order $\varepsilon \to 0^+$ asymptotics of $I_0(\varepsilon)$. -/
theorem isEquivalent_Ioi_mul_exp_div_exp_add_one_sq :
    (fun ε : ℝ ↦ (2 * Real.pi)⁻¹ * ∫ μ in Ioi (0 : ℝ),
        μ * Real.exp (Real.pi * μ) / (ε ^ 2 * Real.exp (Real.pi * μ) + 1) ^ 2) ~[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ ↦ -Real.log ε / (Real.pi ^ 3 * ε ^ 2)) := by
  have hlim : Tendsto (fun ε : ℝ ↦ Real.log (ε ^ 2 + 1) / (2 * Real.log ε)) (𝓝[>] 0) (𝓝 0) := by
    have hnum : Tendsto (fun ε : ℝ ↦ Real.log (ε ^ 2 + 1)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun ε : ℝ ↦ Real.log (ε ^ 2 + 1)) 0 :=
        ((continuous_pow 2).add continuous_const).continuousAt.log (by norm_num)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact hnum.div_atBot (tendsto_const_nhds.pos_mul_atBot two_pos Real.tendsto_log_nhdsGT_zero)
  have hsub : Tendsto (fun ε : ℝ ↦ 1 - Real.log (ε ^ 2 + 1) / (2 * Real.log ε))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by simpa using tendsto_const_nhds.sub hlim
  have hdiv : Tendsto (fun ε : ℝ ↦
      (Real.log (1 + ε⁻¹ ^ 2) / (2 * Real.pi ^ 3 * ε ^ 2)) /
        (-Real.log ε / (Real.pi ^ 3 * ε ^ 2))) (𝓝[>] 0) (𝓝 1) := by
    refine hsub.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin,
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds one_pos)] with
      ε (hε : 0 < ε) (hε1 : ε < 1)
    have hlog_ne : Real.log ε ≠ 0 := (Real.log_neg hε hε1).ne
    have hlog_id : Real.log (1 + ε⁻¹ ^ 2) = Real.log (ε ^ 2 + 1) - 2 * Real.log ε := by
      rw [show 1 + ε⁻¹ ^ 2 = (ε ^ 2 + 1) / ε ^ 2 by field_simp [hε.ne'],
        Real.log_div (by positivity) (pow_ne_zero 2 hε.ne'), Real.log_pow]
      push_cast; ring
    rw [hlog_id]; field_simp [Real.pi_ne_zero, hε.ne', hlog_ne]; ring
  refine (isEquivalent_of_tendsto_one hdiv).congr_left ?_
  filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (integral_Ioi_mul_exp_div_exp_add_one_sq_eq hε.ne').symm

private lemma integrableOn_and_integral_exp_neg_pi :
    IntegrableOn (fun μ : ℝ ↦ Real.exp (-Real.pi * μ)) (Ioi 0) ∧
      ∫ μ in Ioi (0 : ℝ), Real.exp (-Real.pi * μ) = Real.pi⁻¹ := by
  have hd : ∀ μ ∈ Ici (0 : ℝ), HasDerivAt (fun t : ℝ ↦ -Real.pi⁻¹ * Real.exp (-Real.pi * t))
      (Real.exp (-Real.pi * μ)) μ := fun μ _ ↦ by
    refine (((hasDerivAt_id' μ).const_mul (-Real.pi)).exp.const_mul (-Real.pi⁻¹)).congr_deriv ?_
    field_simp [Real.pi_ne_zero]
  have ht : Tendsto (fun t : ℝ ↦ -Real.pi⁻¹ * Real.exp (-Real.pi * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop
      (neg_lt_zero.mpr Real.pi_pos) tendsto_id)).const_mul (-Real.pi⁻¹)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd (fun μ _ ↦ (Real.exp_pos _).le) ht, ?_⟩
  simpa using integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun μ _ ↦ (Real.exp_pos _).le) ht

private lemma integrableOn_and_integral_mul_exp_neg_pi :
    IntegrableOn (fun μ : ℝ ↦ μ * Real.exp (-Real.pi * μ)) (Ioi 0) ∧
      ∫ μ in Ioi (0 : ℝ), μ * Real.exp (-Real.pi * μ) = Real.pi⁻¹ ^ 2 := by
  have hd : ∀ μ ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -((Real.pi * t + 1) / Real.pi ^ 2) * Real.exp (-Real.pi * t))
        (μ * Real.exp (-Real.pi * μ)) μ := fun μ _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -((Real.pi * t + 1) / Real.pi ^ 2)) (-Real.pi⁻¹) μ := by
      refine ((((hasDerivAt_id' μ).const_mul Real.pi).add_const 1).div_const
        (Real.pi ^ 2)).neg.congr_deriv ?_
      field_simp [Real.pi_ne_zero]
    refine (h1.mul ((hasDerivAt_id' μ).const_mul (-Real.pi)).exp).congr_deriv ?_
    field_simp [Real.pi_ne_zero]; ring
  have ht : Tendsto (fun t : ℝ ↦
      -((Real.pi * t + 1) / Real.pi ^ 2) * Real.exp (-Real.pi * t)) atTop (𝓝 0) := by
    have h1 := tendsto_mul_exp_neg_pi.const_mul (-Real.pi⁻¹)
    have h2 := (Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop
      (neg_lt_zero.mpr Real.pi_pos) tendsto_id)).const_mul (-(Real.pi ^ 2)⁻¹)
    refine (by simpa using h1.add h2 : Tendsto (fun t : ℝ ↦
      -Real.pi⁻¹ * (t * Real.exp (-Real.pi * t)) +
        -(Real.pi ^ 2)⁻¹ * Real.exp (-Real.pi * t)) atTop (𝓝 0)).congr fun t ↦ ?_
    field_simp [Real.pi_ne_zero]; ring
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd (fun μ (hμ : 0 < μ) ↦ by positivity) ht, ?_⟩
  simpa using integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun μ (hμ : 0 < μ) ↦ by positivity) ht

/-- Integrability on $(0, \infty)$ of $\mu / (\varepsilon^2 \mathrm{e}^{\pi \mu} + 1)^k$ for
$k \ge 1$ and $\varepsilon \ne 0$. -/
theorem integrableOn_Ioi_div_exp_add_one_pow {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : ε ≠ 0) :
    IntegrableOn (fun μ : ℝ ↦ μ / (ε ^ 2 * Real.exp (Real.pi * μ) + 1) ^ k) (Ioi 0) := by
  have ha : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  refine (integrableOn_and_integral_mul_exp_neg_pi.1.const_mul (ε ^ 2)⁻¹).mono' ?_ ?_
  · refine (continuous_id.div₀
      ((((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).add continuous_const)).pow k)
      fun μ ↦ pow_ne_zero k (add_pos_of_nonneg_of_pos (mul_nonneg ha.le (Real.exp_pos _).le)
        one_pos).ne').aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with μ (hμ : 0 < μ)
    have hge1 : 1 ≤ ε ^ 2 * Real.exp (Real.pi * μ) + 1 := by
      linarith [mul_pos ha (Real.exp_pos (Real.pi * μ))]
    have hpow : ε ^ 2 * Real.exp (Real.pi * μ) ≤ (ε ^ 2 * Real.exp (Real.pi * μ) + 1) ^ k :=
      le_trans (by linarith) (pow_le_pow_right₀ hge1 hk)
    rw [Real.norm_of_nonneg (div_nonneg hμ.le (pow_nonneg (by linarith) k))]
    calc
      μ / (ε ^ 2 * Real.exp (Real.pi * μ) + 1) ^ k
          ≤ μ / (ε ^ 2 * Real.exp (Real.pi * μ)) := by gcongr
      _ = (ε ^ 2)⁻¹ * (μ * Real.exp (-Real.pi * μ)) := by
            rw [neg_mul, Real.exp_neg]; field_simp [hε]

private lemma isEquivalent_Ioi_div_exp_add_one_pow {k : ℕ} (hk1 : k = 1 ∨ k = 2) :
    (fun ε : ℝ ↦ ∫ μ in Ioi (0 : ℝ), μ / (ε ^ 2 * Real.exp (Real.pi * μ) + 1) ^ k)
      ~[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ 2 * (Real.log ε) ^ 2 / Real.pi ^ 2) := by
  have hk_ge : 1 ≤ k := by rcases hk1 with rfl | rfl <;> norm_num
  have hlog_bot : Tendsto Real.log (𝓝[>] (0 : ℝ)) atBot := Real.tendsto_log_nhdsGT_zero
  have hlog_sq_top : Tendsto (fun ε : ℝ ↦ (Real.log ε) ^ 2) (𝓝[>] (0 : ℝ)) atTop :=
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      (tendsto_neg_atBot_atTop.comp hlog_bot)).congr (fun ε ↦ by simp)
  have hlog2_top : Tendsto (fun ε : ℝ ↦ 2 * (Real.log ε) ^ 2 / Real.pi ^ 2) (𝓝[>] (0 : ℝ)) atTop :=
    (hlog_sq_top.const_mul_atTop two_pos).atTop_div_const (pow_pos Real.pi_pos 2)
  have herr_tend : Tendsto (fun ε : ℝ ↦
      ((6 / Real.pi ^ 2) * |Real.log ε| + Real.pi⁻¹ ^ 2) /
        (2 * (Real.log ε) ^ 2 / Real.pi ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 := tendsto_const_nhds (x := (3 : ℝ)).div_atTop (tendsto_abs_atBot_atTop.comp hlog_bot)
    have h2 := tendsto_inv_atTop_zero.comp (hlog_sq_top.const_mul_atTop two_pos)
    refine (by simpa using h1.add h2 : Tendsto (fun ε : ℝ ↦
      3 / |Real.log ε| + (2 * (Real.log ε) ^ 2)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 0)).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin,
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds one_pos)] with
      ε (hε : 0 < ε) (hε1 : ε < 1)
    have hlt0 : Real.log ε < 0 := Real.log_neg hε hε1
    rw [abs_of_neg hlt0]; field_simp [Real.pi_ne_zero, hlt0.ne]; ring
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖(∫ μ in Ioi (0 : ℝ), μ / (ε ^ 2 * Real.exp (Real.pi * μ) + 1) ^ k) -
          2 * (Real.log ε) ^ 2 / Real.pi ^ 2‖ ≤
        (6 / Real.pi ^ 2) * |Real.log ε| + Real.pi⁻¹ ^ 2 := by
    filter_upwards [eventually_mem_nhdsWithin,
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds one_pos)] with
      ε (hε : 0 < ε) (hε1 : ε < 1)
    have hlog_neg : Real.log ε < 0 := Real.log_neg hε hε1
    let T : ℝ := 2 * |Real.log ε| / Real.pi
    have hT : 0 < T := div_pos (mul_pos two_pos (abs_pos.mpr hlog_neg.ne)) Real.pi_pos
    have hεsq : ε ^ 2 = Real.exp (-Real.pi * T) := by
      have harg : -Real.pi * T = 2 * Real.log ε := by
        dsimp [T]; rw [abs_of_neg hlog_neg]; field_simp [Real.pi_ne_zero]
      rw [harg, ← Real.rpow_natCast, Real.rpow_def_of_pos hε, mul_comm]; norm_cast
    have hexp_eq : ∀ μ : ℝ, ε ^ 2 * Real.exp (Real.pi * μ) = Real.exp (Real.pi * (μ - T)) :=
      fun μ ↦ by rw [hεsq, ← Real.exp_add]; congr 1; ring
    have hf_int := integrableOn_Ioi_div_exp_add_one_pow hk_ge hε.ne'
    have hT_int : IntegrableOn (fun μ : ℝ ↦ μ) (Ioc 0 T) :=
      continuous_id.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hint_id : ∫ μ in Ioc (0 : ℝ) T, μ = 2 * (Real.log ε) ^ 2 / Real.pi ^ 2 := by
      rw [← intervalIntegral.integral_of_le hT.le, integral_id]
      dsimp [T]; rw [div_pow, mul_pow, sq_abs]; field_simp [Real.pi_ne_zero]; ring
    rw [← Ioc_union_Ioi_eq_Ioi hT.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hf_int.mono_set Ioc_subset_Ioi_self) (hf_int.mono_set (Ioi_subset_Ioi hT.le)), ← hint_id]
    have hIoc_bound :
        ‖∫ μ in Ioc (0 : ℝ) T, (μ / (ε ^ 2 * Real.exp (Real.pi * μ) + 1) ^ k - μ)‖ ≤
          2 * T / Real.pi := by
      rw [← norm_neg, ← integral_neg]
      have hle : ∫ μ in Ioc (0 : ℝ) T, -(μ / (ε ^ 2 * Real.exp (Real.pi * μ) + 1) ^ k - μ) ≤
          ∫ μ in Ioc (0 : ℝ) T, 2 * T * Real.exp (Real.pi * (μ - T)) := by
        refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun μ hμ ↦ ?_
        · exact (hT_int.sub (hf_int.mono_set Ioc_subset_Ioi_self)).congr
            (Eventually.of_forall fun μ ↦ by dsimp; ring)
        · exact (((continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul (continuous_id.sub
              continuous_const)))).continuousOn.integrableOn_Icc)).mono_set Ioc_subset_Icc_self
        · rw [neg_sub, hexp_eq]
          set x : ℝ := Real.exp (Real.pi * (μ - T))
          have hx : 0 ≤ x := (Real.exp_pos _).le
          have hμ0 : 0 ≤ μ := hμ.1.le
          have hμT : μ ≤ T := hμ.2
          have hsub : 1 - ((x + 1) ^ k)⁻¹ ≤ 2 * x := by
            rcases hk1 with rfl | rfl
            · have hpos : 0 < x + 1 := by positivity
              rw [pow_one, ← sub_nonneg]; field_simp [hpos.ne']; nlinarith
            · have hpos : 0 < (x + 1) ^ 2 := by positivity
              rw [← sub_nonneg]; field_simp [hpos.ne']; nlinarith [sq_nonneg x]
          calc
            μ - μ / (x + 1) ^ k = μ * (1 - ((x + 1) ^ k)⁻¹) := by ring
            _ ≤ μ * (2 * x) := by gcongr
            _ ≤ T * (2 * x) := by gcongr
            _ = 2 * T * x := by ring
      have hpos_int : 0 ≤ ∫ μ in Ioc (0 : ℝ) T,
          -(μ / (ε ^ 2 * Real.exp (Real.pi * μ) + 1) ^ k - μ) := by
        refine setIntegral_nonneg measurableSet_Ioc fun μ hμ ↦ ?_
        have h1 : 1 ≤ (ε ^ 2 * Real.exp (Real.pi * μ) + 1) ^ k :=
          one_le_pow₀
            (by linarith [mul_pos (sq_pos_of_ne_zero hε.ne') (Real.exp_pos (Real.pi * μ))])
        linarith [div_le_self hμ.1.le h1]
      have hIoc_eval : ∫ μ in Ioc (0 : ℝ) T, 2 * T * Real.exp (Real.pi * (μ - T)) ≤
          2 * T / Real.pi := by
        rw [← intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_const_mul]
        have hd : ∀ μ ∈ uIcc 0 T,
            HasDerivAt (fun t : ℝ ↦ Real.pi⁻¹ * Real.exp (Real.pi * (t - T)))
              (Real.exp (Real.pi * (μ - T))) μ := fun μ _ ↦ by
          refine (((hasDerivAt_id' μ).sub_const T).const_mul Real.pi).exp.const_mul
            Real.pi⁻¹ |>.congr_deriv ?_
          field_simp [Real.pi_ne_zero]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((Real.continuous_exp.comp (continuous_const.mul
            (continuous_id.sub continuous_const))).intervalIntegrable 0 T)]
        simp only [sub_self, mul_zero, Real.exp_zero, mul_one, zero_sub]
        have hnonneg : 0 ≤ Real.pi⁻¹ * Real.exp (Real.pi * -T) := by positivity
        have h2T : 0 ≤ 2 * T := by positivity
        calc
          2 * T * (Real.pi⁻¹ - Real.pi⁻¹ * Real.exp (Real.pi * -T))
              ≤ 2 * T * Real.pi⁻¹ := by gcongr; linarith
          _ = 2 * T / Real.pi := by ring
      rw [Real.norm_of_nonneg hpos_int]; exact hle.trans hIoc_eval
    have hIoi_bound :
        ‖∫ μ in Ioi T, μ / (ε ^ 2 * Real.exp (Real.pi * μ) + 1) ^ k‖ ≤
          T / Real.pi + Real.pi⁻¹ ^ 2 := by
      have hpos_int : 0 ≤ ∫ μ in Ioi T, μ / (ε ^ 2 * Real.exp (Real.pi * μ) + 1) ^ k :=
        setIntegral_nonneg measurableSet_Ioi fun μ hμ ↦ by
          have hμ0 : 0 ≤ μ := hT.le.trans (mem_Ioi.mp hμ).le; positivity
      rw [Real.norm_of_nonneg hpos_int]
      have himg : (fun t : ℝ ↦ t + T) '' Ioi 0 = Ioi T := by
        ext μ; refine ⟨?_, fun hμ ↦ ⟨μ - T, sub_pos.mpr hμ, by ring⟩⟩
        rintro ⟨t, ht, rfl⟩; simpa using mem_Ioi.mp ht
      have htail_int : IntegrableOn (fun μ : ℝ ↦ μ * Real.exp (-Real.pi * (μ - T))) (Ioi T) := by
        have hcomp : IntegrableOn (fun t : ℝ ↦ (t + T) * Real.exp (-Real.pi * t)) (Ioi 0) :=
          (integrableOn_and_integral_mul_exp_neg_pi.1.add
            (integrableOn_and_integral_exp_neg_pi.1.const_mul T)).congr
            (Eventually.of_forall fun t ↦ by dsimp; ring)
        rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
          (fun t _ ↦ ((hasDerivAt_id' t).add_const T).hasDerivWithinAt)
          (fun _ _ _ _ h ↦ add_right_cancel h)]
        simpa using hcomp
      have hle_tail : ∫ μ in Ioi T, μ / (ε ^ 2 * Real.exp (Real.pi * μ) + 1) ^ k ≤
          ∫ μ in Ioi T, μ * Real.exp (-Real.pi * (μ - T)) := by
        refine setIntegral_mono_on (hf_int.mono_set (Ioi_subset_Ioi hT.le)) htail_int
          measurableSet_Ioi fun μ (hμ : T < μ) ↦ ?_
        rw [hexp_eq]
        have hμ0 : 0 ≤ μ := hT.le.trans hμ.le
        have hge : Real.exp (Real.pi * (μ - T)) ≤ (Real.exp (Real.pi * (μ - T)) + 1) ^ k :=
          le_trans (by linarith)
            (pow_le_pow_right₀ (by linarith [Real.exp_pos (Real.pi * (μ - T))]) hk_ge)
        calc
          μ / (Real.exp (Real.pi * (μ - T)) + 1) ^ k
              ≤ μ / Real.exp (Real.pi * (μ - T)) := by gcongr
          _ = μ * Real.exp (-Real.pi * (μ - T)) := by
                rw [neg_mul, Real.exp_neg, div_eq_mul_inv]
      have htail_eval : ∫ μ in Ioi T, μ * Real.exp (-Real.pi * (μ - T)) =
          T / Real.pi + Real.pi⁻¹ ^ 2 := by
        rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
          (fun t _ ↦ ((hasDerivAt_id' t).add_const T).hasDerivWithinAt)
          (fun _ _ _ _ h ↦ add_right_cancel h)]
        simp only [abs_one, one_smul, add_sub_cancel_right]
        have hsplit : ∫ t in Ioi (0 : ℝ), (t + T) * Real.exp (-Real.pi * t) =
            ∫ t in Ioi (0 : ℝ), (t * Real.exp (-Real.pi * t) + T * Real.exp (-Real.pi * t)) :=
          setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
        rw [hsplit, integral_add integrableOn_and_integral_mul_exp_neg_pi.1
          (integrableOn_and_integral_exp_neg_pi.1.const_mul T), integral_const_mul,
          integrableOn_and_integral_mul_exp_neg_pi.2, integrableOn_and_integral_exp_neg_pi.2]
        ring
      exact hle_tail.trans_eq htail_eval
    calc
      ‖(∫ μ in Ioc (0 : ℝ) T, μ / (ε ^ 2 * Real.exp (Real.pi * μ) + 1) ^ k) +
          (∫ μ in Ioi T, μ / (ε ^ 2 * Real.exp (Real.pi * μ) + 1) ^ k) -
          ∫ μ in Ioc (0 : ℝ) T, μ‖
          = ‖(∫ μ in Ioc (0 : ℝ) T, (μ / (ε ^ 2 * Real.exp (Real.pi * μ) + 1) ^ k - μ)) +
              ∫ μ in Ioi T, μ / (ε ^ 2 * Real.exp (Real.pi * μ) + 1) ^ k‖ := by
                rw [add_sub_right_comm, ← integral_sub (hf_int.mono_set Ioc_subset_Ioi_self) hT_int]
      _ ≤ ‖∫ μ in Ioc (0 : ℝ) T, (μ / (ε ^ 2 * Real.exp (Real.pi * μ) + 1) ^ k - μ)‖ +
            ‖∫ μ in Ioi T, μ / (ε ^ 2 * Real.exp (Real.pi * μ) + 1) ^ k‖ := norm_add_le _ _
      _ ≤ 2 * T / Real.pi + (T / Real.pi + Real.pi⁻¹ ^ 2) := add_le_add hIoc_bound hIoi_bound
      _ = (6 / Real.pi ^ 2) * |Real.log ε| + Real.pi⁻¹ ^ 2 := by dsimp [T]; ring
  have hr_tend : Tendsto (fun ε : ℝ ↦
      ((∫ μ in Ioi (0 : ℝ), μ / (ε ^ 2 * Real.exp (Real.pi * μ) + 1) ^ k) -
        2 * (Real.log ε) ^ 2 / Real.pi ^ 2) / (2 * (Real.log ε) ^ 2 / Real.pi ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ herr_tend)
    filter_upwards [hbound, hlog2_top.eventually_gt_atTop (0 : ℝ)] with ε hεb hεpos
    rw [norm_div, Real.norm_of_nonneg hεpos.le]
    exact div_le_div_of_nonneg_right hεb hεpos.le
  refine Asymptotics.isEquivalent_of_tendsto_one ((by simpa using hr_tend.const_add 1 :
    Tendsto (fun ε : ℝ ↦ 1 +
      ((∫ μ in Ioi (0 : ℝ), μ / (ε ^ 2 * Real.exp (Real.pi * μ) + 1) ^ k) -
        2 * (Real.log ε) ^ 2 / Real.pi ^ 2) / (2 * (Real.log ε) ^ 2 / Real.pi ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 1)).congr' ?_)
  filter_upwards [hlog2_top.eventually_gt_atTop (0 : ℝ)] with ε hεpos
  dsimp [Pi.div_def]; rw [one_add_div hεpos.ne', add_sub_cancel]

/-- Leading-order $\varepsilon \to 0^+$ asymptotics of $I_1(\varepsilon)$. -/
theorem isEquivalent_Ioi_div_exp_add_one :
    (fun ε : ℝ ↦ ∫ μ in Ioi (0 : ℝ), μ / (ε ^ 2 * Real.exp (Real.pi * μ) + 1))
      ~[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ 2 * (Real.log ε) ^ 2 / Real.pi ^ 2) := by
  simpa only [pow_one] using isEquivalent_Ioi_div_exp_add_one_pow (k := 1) (Or.inl rfl)

/-- Leading-order $\varepsilon \to 0^+$ asymptotics of $I_2(\varepsilon)$. -/
theorem isEquivalent_Ioi_div_exp_add_one_sq :
    (fun ε : ℝ ↦ ∫ μ in Ioi (0 : ℝ), μ / (ε ^ 2 * Real.exp (Real.pi * μ) + 1) ^ 2)
      ~[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ 2 * (Real.log ε) ^ 2 / Real.pi ^ 2) :=
  isEquivalent_Ioi_div_exp_add_one_pow (k := 2) (Or.inr rfl)

end FermiDiracLogPower

/-! ### 5. Parametric Asymptotic Inversion Transfer -/

section ParametricInversion

/-- Ratio-stability of `(E₀, E₁, E₁_inv)` under small multiplicative perturbations of the
argument of `E₁⁻¹` as `ε → 0⁺`: `E₀(ε) ~ E₀(E₁_inv(E₁(ε) * r(ε)))` whenever `r(ε) → 1`. -/
def IsInversionRatioStable (E₀ E₁ E₁_inv : ℝ → ℝ) : Prop :=
  ∀ r : ℝ → ℝ, Tendsto r (𝓝[>] (0 : ℝ)) (𝓝 1) →
    E₀ ~[𝓝[>] (0 : ℝ)] (fun ε ↦ E₀ (E₁_inv (E₁ ε * r ε)))

lemma isInversionRatioStable_def (E₀ E₁ E₁_inv : ℝ → ℝ) :
    IsInversionRatioStable E₀ E₁ E₁_inv =
      ∀ r : ℝ → ℝ, Tendsto r (𝓝[>] (0 : ℝ)) (𝓝 1) →
        E₀ ~[𝓝[>] (0 : ℝ)] (fun ε ↦ E₀ (E₁_inv (E₁ ε * r ε))) :=
  rfl

@[simp, grind =]
lemma isInversionRatioStable_iff (E₀ E₁ E₁_inv : ℝ → ℝ) :
    IsInversionRatioStable E₀ E₁ E₁_inv ↔
      ∀ r : ℝ → ℝ, Tendsto r (𝓝[>] (0 : ℝ)) (𝓝 1) →
        E₀ ~[𝓝[>] (0 : ℝ)] (fun ε ↦ E₀ (E₁_inv (E₁ ε * r ε))) :=
  Iff.rfl

/-- Existence of a continuous strictly increasing local inverse on $[0, \delta]$ for any
continuous strictly increasing function $E_1 : [0, b] \to \mathbb{R}$ with $b > 0$ and
$E_1(0) = 0$. -/
theorem exists_strictMonoOn_inverse_nhdsGT_zero {E₁ : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hcont : ContinuousOn E₁ (Icc 0 b)) (hmono : StrictMonoOn E₁ (Icc 0 b)) (h0 : E₁ 0 = 0) :
    ∃ (E₁_inv : ℝ → ℝ) (δ : ℝ), 0 < δ ∧
      ContinuousOn E₁_inv (Icc 0 δ) ∧ StrictMonoOn E₁_inv (Icc 0 δ) ∧ E₁_inv 0 = 0 ∧
      (∀ y ∈ Icc 0 δ, E₁ (E₁_inv y) = y) ∧ (∀ x ∈ Icc 0 b, E₁_inv (E₁ x) = x) := by
  let δ : ℝ := E₁ b
  have hδ : 0 < δ := h0 ▸ hmono (left_mem_Icc.mpr hb.le) (right_mem_Icc.mpr hb.le) hb
  have himg : E₁ '' Icc 0 b = Icc 0 δ := by
    simpa [h0, δ] using hcont.image_Icc_of_monotoneOn hb.le hmono.monotoneOn
  let E₁_inv : ℝ → ℝ := Function.invFunOn E₁ (Icc 0 b)
  have hmem : ∀ y ∈ Icc 0 δ, E₁_inv y ∈ Icc 0 b := fun y hy ↦ by
    rw [← himg] at hy; exact Function.invFunOn_mem hy
  have hright : ∀ y ∈ Icc 0 δ, E₁ (E₁_inv y) = y := fun y hy ↦ by
    rw [← himg] at hy; exact Function.invFunOn_eq hy
  have hleft : ∀ x ∈ Icc 0 b, E₁_inv (E₁ x) = x := fun x hx ↦
    hmono.injOn.leftInvOn_invFunOn hx
  have hmono_inv : StrictMonoOn E₁_inv (Icc 0 δ) := by
    intro y₁ hy₁ y₂ hy₂ hlt
    by_contra hle
    have := hmono.monotoneOn (hmem y₂ hy₂) (hmem y₁ hy₁) (not_lt.mp hle)
    rw [hright y₂ hy₂, hright y₁ hy₁] at this; linarith
  have hinv0 : E₁_inv 0 = 0 := by simpa [h0] using hleft 0 (left_mem_Icc.mpr hb.le)
  let e : Icc 0 b ≃o Icc 0 δ :=
    { toFun := fun x ↦ ⟨E₁ x.1, himg ▸ mem_image_of_mem E₁ x.2⟩
      invFun := fun y ↦ ⟨E₁_inv y.1, hmem y.1 y.2⟩
      left_inv := fun x ↦ Subtype.ext (hleft x.1 x.2)
      right_inv := fun y ↦ Subtype.ext (hright y.1 y.2)
      map_rel_iff' := fun {x₁ x₂} ↦
        ⟨fun h ↦ not_lt.mp fun hlt ↦ (not_le_of_gt (hmono x₂.2 x₁.2 hlt)) h,
          fun h ↦ hmono.monotoneOn x₁.2 x₂.2 h⟩ }
  exact ⟨E₁_inv, δ, hδ, continuousOn_iff_continuous_domRestrict.mpr
    (continuous_subtype_val.comp e.symm.continuous), hmono_inv, hinv0, hright, hleft⟩

/-- Abstract parametric asymptotic inversion transfer along a map $f_1$ covering
$\mathcal{N}_{>}(0)$. -/
theorem isEquivalent_comp_inverse_of_map_nhdsGT {D f₀ f₁ E₀ E₁ E₁_inv : ℝ → ℝ}
    (hD : ∀ᶠ ε in 𝓝[>] (0 : ℝ), D (f₁ ε) = f₀ ε)
    (hf₀ : f₀ ~[𝓝[>] (0 : ℝ)] E₀) (hf₁ : f₁ ~[𝓝[>] (0 : ℝ)] E₁)
    (hstab : IsInversionRatioStable E₀ E₁ E₁_inv)
    (hE₁ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), E₁ ε ≠ 0)
    (hmap : 𝓝[>] (0 : ℝ) ≤ Filter.map f₁ (𝓝[>] (0 : ℝ))) :
    D ~[𝓝[>] (0 : ℝ)] (fun δ ↦ E₀ (E₁_inv δ)) := by
  let r : ℝ → ℝ := fun ε ↦ f₁ ε / E₁ ε
  have hr : Tendsto r (𝓝[>] (0 : ℝ)) (𝓝 1) := (isEquivalent_iff_tendsto_one hE₁).mp hf₁
  have hcomp : (fun ε ↦ D (f₁ ε)) ~[𝓝[>] (0 : ℝ)] (fun ε ↦ E₀ (E₁_inv (f₁ ε))) := by
    refine ((hf₀.congr_left (hD.mono fun _ h ↦ h.symm)).trans (hstab r hr)).congr_right ?_
    filter_upwards [hE₁] with ε hε; dsimp [r]; rw [mul_div_cancel₀ _ hε]
  exact ((isLittleO_map (k := f₁) (l := 𝓝[>] (0 : ℝ))).mpr
    (show ((D - fun δ ↦ E₀ (E₁_inv δ)) ∘ f₁) =o[𝓝[>] (0 : ℝ)]
      ((fun δ ↦ E₀ (E₁_inv δ)) ∘ f₁) from hcomp)).mono hmap

/-- Parametric asymptotic inversion transfer for continuous $f_1$ on $(0, b)$. -/
theorem isEquivalent_comp_inverse_of_continuousOn {D f₀ f₁ E₀ E₁ E₁_inv : ℝ → ℝ} {b : ℝ}
    (hb : 0 < b) (hf₁_cont : ContinuousOn f₁ (Ioo 0 b))
    (hD : ∀ᶠ ε in 𝓝[>] (0 : ℝ), D (f₁ ε) = f₀ ε)
    (hf₀ : f₀ ~[𝓝[>] (0 : ℝ)] E₀) (hf₁ : f₁ ~[𝓝[>] (0 : ℝ)] E₁)
    (hstab : IsInversionRatioStable E₀ E₁ E₁_inv)
    (hE₁_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < E₁ ε)
    (hE₁_lim : Tendsto E₁ (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    D ~[𝓝[>] (0 : ℝ)] (fun δ ↦ E₀ (E₁_inv δ)) := by
  have hE₁_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), E₁ ε ≠ 0 := hE₁_pos.mono fun _ h ↦ h.ne'
  have hf₁_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < f₁ ε := hf₁.eventually_pos hE₁_pos
  have hf₁_lim : Tendsto f₁ (𝓝[>] (0 : ℝ)) (𝓝 0) := hf₁.tendsto_nhds_iff.mpr hE₁_lim
  have hmap : 𝓝[>] (0 : ℝ) ≤ Filter.map f₁ (𝓝[>] (0 : ℝ)) := by
    intro s hs
    rw [Filter.mem_map, mem_nhdsGT_iff_exists_Ioo_subset] at hs
    rw [mem_nhdsGT_iff_exists_Ioo_subset]
    obtain ⟨c, hc, hcs⟩ := hs
    obtain ⟨a, ha, has⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (hf₁_pos.and (Ioo_mem_nhdsGT (lt_min hb hc)))
    let x₁ : ℝ := min a (min b c) / 2
    have hmin_pos : 0 < min a (min b c) := lt_min ha (lt_min hb hc)
    have hx₁_pos : 0 < x₁ := div_pos hmin_pos two_pos
    have hx₁_lt : x₁ < a := lt_of_lt_of_le (half_lt_self hmin_pos) (min_le_left a (min b c))
    have hx₁_mem : x₁ ∈ Ioo 0 a := ⟨hx₁_pos, hx₁_lt⟩
    refine ⟨f₁ x₁, (has hx₁_mem).1, fun y hy ↦ ?_⟩
    obtain ⟨x₀, hx₀_lt, hx₀_mem⟩ := ((hf₁_lim.eventually (Iio_mem_nhds hy.1)).and
      (Ioo_mem_nhdsGT hx₁_pos)).exists
    have hIcc : Icc x₀ x₁ ⊆ Ioo 0 b := fun t ht ↦
      ⟨hx₀_mem.1.trans_le ht.1, ht.2.trans_lt ((has hx₁_mem).2.2.trans_le (min_le_left b c))⟩
    obtain ⟨x, hx_icc, rfl⟩ := intermediate_value_Icc hx₀_mem.2.le (hf₁_cont.mono hIcc)
      ⟨hx₀_lt.le, hy.2.le⟩
    have hx_mem : x ∈ Ioo 0 a := ⟨hx₀_mem.1.trans_le hx_icc.1, hx_icc.2.trans_lt hx₁_lt⟩
    exact hcs ⟨(has hx_mem).2.1, (has hx_mem).2.2.trans_le (min_le_right b c)⟩
  exact isEquivalent_comp_inverse_of_map_nhdsGT hD hf₀ hf₁ hstab hE₁_ne hmap

/-- Positive non-vacuity witness: power-type pairs `(t ↦ t ^ 2, id, id)` satisfy
`IsInversionRatioStable`. -/
theorem isInversionRatioStable_sq_id :
    IsInversionRatioStable (fun t : ℝ ↦ t ^ 2) id id := by
  intro r hr
  have hr2 : Tendsto (fun ε : ℝ ↦ (r ε) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 1) := by simpa using hr.pow 2
  have hdiv : Tendsto (fun ε : ℝ ↦ ε ^ 2 / (id (id ε * r ε)) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    refine (by simpa using hr2.inv₀ one_ne_zero :
      Tendsto (fun ε : ℝ ↦ ((r ε) ^ 2)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 1)).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin, hr.eventually_ne one_ne_zero] with ε (hε : 0 < ε) hre
    dsimp [id]; field_simp [hε.ne', hre]
  exact isEquivalent_of_tendsto_one (by simpa [Pi.div_def] using hdiv)

/-- Exponential-cusp test function $E_0(t) = \mathrm{e}^{-1/t}$ ($t > 0$) and $E_0(0) = 0$. -/
noncomputable def expNegInv (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else Real.exp (-t⁻¹)

@[simp]
lemma expNegInv_zero : expNegInv 0 = 0 := by simp [expNegInv]

lemma expNegInv_of_pos {t : ℝ} (ht : 0 < t) : expNegInv t = Real.exp (-t⁻¹) := by
  simp [expNegInv, not_le.mpr ht]

/-- Continuity of `expNegInv` on $[0, \infty)$. -/
theorem continuousOn_expNegInv : ContinuousOn expNegInv (Ici 0) := by
  intro t ht
  rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
  · have hlim : Tendsto expNegInv (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero)).congr'
        (by filter_upwards [eventually_mem_nhdsWithin] with x (hx : 0 < x)
            exact (expNegInv_of_pos hx).symm)
    rw [ContinuousWithinAt, expNegInv_zero,
      show Ici (0 : ℝ) = insert 0 (Ioi 0) by ext x; simp [le_iff_eq_or_lt, eq_comm],
      nhdsWithin_insert, tendsto_sup]
    exact ⟨tendsto_pure_left.mpr fun _ hs ↦ by simpa [expNegInv_zero] using mem_of_mem_nhds hs,
      hlim⟩
  · have hcont : ContinuousAt (fun x : ℝ ↦ Real.exp (-x⁻¹)) t :=
      Real.continuous_exp.continuousAt.comp (continuousAt_inv₀ ht_pos.ne').neg
    refine (hcont.continuousWithinAt.congr_of_eventuallyEq ?_ (expNegInv_of_pos ht_pos)).mono_left
      (nhdsWithin_mono _ (subset_univ _))
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht_pos)] with x (hx : 0 < x)
    exact expNegInv_of_pos hx

/-- Strict monotonicity of `expNegInv` on $[0, \infty)$. -/
theorem strictMonoOn_expNegInv : StrictMonoOn expNegInv (Ici 0) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx_pos
  · rw [expNegInv_zero, expNegInv_of_pos hxy]; exact Real.exp_pos _
  · have hy_pos : 0 < y := hx_pos.trans hxy
    rw [expNegInv_of_pos hx_pos, expNegInv_of_pos hy_pos, Real.exp_lt_exp, neg_lt_neg_iff]
    exact inv_strictAnti₀ hx_pos hxy

/-- Sharpness counterexample (`\label{ex:inversion-witness-and-counterexample}`): `E₁(t) = t` and
`E₀(t) = expNegInv t` are continuous and strictly increasing on $[0, \infty)$ with
$E_0(0) = E_1(0) = 0$, yet fail `IsInversionRatioStable`. -/
theorem not_isInversionRatioStable_expNegInv : ¬ IsInversionRatioStable expNegInv id id := by
  intro hstab
  have hr : Tendsto (fun t : ℝ ↦ (1 : ℝ) + t) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hc : ContinuousAt (fun t : ℝ ↦ (1 : ℝ) + t) 0 := continuousAt_const.add continuousAt_id
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have heq := hstab (fun t ↦ 1 + t) hr
  have hne : ∀ᶠ t in 𝓝[>] (0 : ℝ), expNegInv (id (id t * (1 + t))) ≠ 0 := by
    filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
    dsimp [id]; rw [expNegInv_of_pos (mul_pos ht (by linarith))]; exact (Real.exp_pos _).ne'
  have hdiv : Tendsto (fun t : ℝ ↦ expNegInv t / expNegInv (id (id t * (1 + t))))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := (isEquivalent_iff_tendsto_one hne).mp heq
  have hcalc : Tendsto (fun t : ℝ ↦ expNegInv t / expNegInv (id (id t * (1 + t))))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (-1))) := by
    have hlim : Tendsto (fun t : ℝ ↦ Real.exp (-1 / (1 + t))) (𝓝[>] (0 : ℝ))
        (𝓝 (Real.exp (-1))) := by
      have hc : ContinuousAt (fun t : ℝ ↦ Real.exp (-1 / (1 + t))) 0 :=
        Real.continuous_exp.continuousAt.comp
          (continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num))
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
    dsimp [id]
    rw [expNegInv_of_pos ht, expNegInv_of_pos (mul_pos ht (by linarith)), ← Real.exp_sub]
    congr 1; field_simp [ht.ne', (by linarith : 1 + t ≠ 0)]; ring
  have h1eq := tendsto_nhds_unique hdiv hcalc
  have : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

end ParametricInversion

end Asymptotics
