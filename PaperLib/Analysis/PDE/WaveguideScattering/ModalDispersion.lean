module

public import TauCeti.Analysis.PDE.Spectrum.Basic

import Mathlib.Analysis.Calculus.Deriv.Star
import TauCeti.Analysis.PDE.Spectrum.Sequence

/-!
# Transverse Modal Dispersion, Helmholtz Flux Conservation, and Waveguide Slab Propagators

This module develops the one-dimensional longitudinal dispersion calculus, Wronskian and
probability-current conservation laws, and abstract and divergence-form Dirichlet Hilbert-space
slab propagators underlying stationary scattering in cylindrical waveguides
$\Sigma = \mathbb{R} \times \Omega$ and semi-infinite leads $\Sigma_+ = [0, \infty) \times \Omega$.

Given a spectral energy $E \in \mathbb{R}$ and a transverse channel threshold $\lambda \in
\mathbb{R}$, separating the reduced Helmholtz equation $(-\partial_x^2 + L_\perp - E)u = 0$ assigns
its propagating longitudinal wavenumber $k(E, \lambda) = \sqrt{\max(E - \lambda, 0)}$, evanescent
attenuation rate $\kappa(E, \lambda) = \sqrt{\max(\lambda - E, 0)}$, and outgoing Sommerfeld
radiation exponent $\mu^+(E, \lambda) = -\kappa(E, \lambda) + i k(E, \lambda) \in \mathbb{C}$,
uniquely solving $\mu^2 = \lambda - E$ in the quadrant $\mathrm{Re}\,\mu \le 0$,
$\mathrm{Im}\,\mu \ge 0$. Along any one-dimensional Helmholtz channel, the Wronskian $W(u, v) =
u v' - u' v$ and probability-current flux $J(u) = \mathrm{Im}(\overline{u}\,u')$ are spatially
constant, decomposing counter-propagating waves into $k(\lvert a_+ \rvert^2 - \lvert a_- \rvert^2)$
and vanishing on evanescent modes. Summing modal multipliers over any complex `HilbertBasis` yields
the contractive outgoing slab propagator semigroup $U^+_E(x)$, together with open-channel unit norm,
sub-cutoff positivity and exponential decay, and divergence-form Dirichlet cross-section
realization.

## Main declarations

* `PaperLib.PDE.longitudinalWavenumber`, `PaperLib.PDE.evanescentRate`,
  `PaperLib.PDE.radiationExponent`, `PaperLib.PDE.eq_radiationExponent_iff`: propagating wavenumber,
  evanescent rate, outgoing Sommerfeld exponent, dispersion relation, unique Sommerfeld root
  characterization, and semi-infinite lead amplitude laws.
* `PaperLib.PDE.helmholtzWronskian`, `PaperLib.PDE.helmholtzCurrent`,
  `PaperLib.PDE.helmholtzWronskian_eq_of_helmholtz`,
  `PaperLib.PDE.helmholtzCurrent_eq_of_helmholtz`,
  `PaperLib.PDE.helmholtzCurrent_counterPropagating`, `PaperLib.PDE.helmholtzCurrent_evanescent`:
  Helmholtz Wronskian and longitudinal flux conservation, open-channel directional flux,
  closed-channel zero flux, and active separating witnesses.
* `PaperLib.PDE.finite_openChannels_of_tendsto_atTop`,
  `PaperLib.PDE.finite_nonEvanescentChannels_of_tendsto_atTop`,
  `PaperLib.PDE.exists_evanescentRate_gap_of_tendsto_atTop`: finiteness of open and non-evanescent
  channels and uniform evanescent attenuation gap for threshold sequences tending to $+\infty$.
* `PaperLib.PDE.slabPropagator`, `PaperLib.PDE.slabPropagator_add`,
  `PaperLib.PDE.opNorm_slabPropagator_eq_one`,
  `PaperLib.PDE.isSelfAdjoint_slabPropagator_of_subcutoff`,
  `PaperLib.PDE.isPositive_slabPropagator_of_subcutoff`,
  `PaperLib.PDE.opNorm_slabPropagator_of_subcutoff`: outgoing modal slab propagator semigroup,
  contraction, open-channel unit norm, and sub-cutoff self-adjointness, positivity, and exact
  exponential norm decay.
* `PaperLib.PDE.exists_dirichletCrossSection_openChannels_finite_and_evanescent`: transverse
  Dirichlet eigenbasis and finite open-channel / sub-cutoff evanescent realization on bounded open
  cross-sections $\Omega \subset \mathbb{R}^d$ ($d \ge 1$).
-/

public section

noncomputable section

namespace PaperLib.PDE

open _root_.TauCeti _root_.TauCeti.PDE
open Bornology Filter _root_.MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

/-! ### Longitudinal wavenumber, evanescent rate, and Sommerfeld radiation exponent -/

section ModalWavenumbers

/-- **Propagating longitudinal wavenumber** $k(E, \lambda) = \sqrt{\max(E - \lambda, 0)} \ge 0$ of a
transverse waveguide channel with threshold $\lambda \in \mathbb{R}$ at spectral energy
$E \in \mathbb{R}$. -/
def longitudinalWavenumber (E lambda : ℝ) : ℝ :=
  Real.sqrt (max (E - lambda) 0)

/-- Definitional unfolding of `PaperLib.PDE.longitudinalWavenumber`. -/
theorem longitudinalWavenumber_def (E lambda : ℝ) :
    longitudinalWavenumber E lambda = Real.sqrt (max (E - lambda) 0) := by rfl

/-- The propagating longitudinal wavenumber $k(E, \lambda)$ is always nonnegative. -/
theorem longitudinalWavenumber_nonneg (E lambda : ℝ) : 0 ≤ longitudinalWavenumber E lambda :=
  Real.sqrt_nonneg _

/-- Characterization of open propagating channels: $k(E, \lambda) > 0$ if and only if
$\lambda < E$. -/
@[simp, grind =]
theorem longitudinalWavenumber_pos_iff {E lambda : ℝ} :
    0 < longitudinalWavenumber E lambda ↔ lambda < E := by
  rw [longitudinalWavenumber_def, Real.sqrt_pos, lt_max_iff]
  exact ⟨fun h ↦ h.elim sub_pos.mp fun h0 ↦ absurd h0 (lt_irrefl 0),
    fun h ↦ Or.inl (sub_pos.mpr h)⟩

/-- Characterization of closed or cutoff channels: $k(E, \lambda) = 0$ if and only if
$E \le \lambda$. -/
@[simp, grind =]
theorem longitudinalWavenumber_eq_zero_iff {E lambda : ℝ} :
    longitudinalWavenumber E lambda = 0 ↔ E ≤ lambda := by
  rw [longitudinalWavenumber_def, Real.sqrt_eq_zero', max_le_iff]
  exact ⟨fun ⟨_h, _⟩ ↦ by linarith, fun h ↦ ⟨by linarith, le_rfl⟩⟩

/-- Above or at threshold ($\lambda \le E$), $k(E, \lambda)^2 = E - \lambda$. -/
theorem sq_longitudinalWavenumber {E lambda : ℝ} (h : lambda ≤ E) :
    longitudinalWavenumber E lambda ^ 2 = E - lambda := by
  rw [longitudinalWavenumber_def, max_eq_left (sub_nonneg.mpr h), Real.sq_sqrt (sub_nonneg.mpr h)]

/-- **Evanescent attenuation rate** $\kappa(E, \lambda) = \sqrt{\max(\lambda - E, 0)} \ge 0$ of a
transverse waveguide channel with threshold $\lambda \in \mathbb{R}$ at spectral energy
$E \in \mathbb{R}$. -/
def evanescentRate (E lambda : ℝ) : ℝ :=
  Real.sqrt (max (lambda - E) 0)

/-- Definitional unfolding of `PaperLib.PDE.evanescentRate`. -/
theorem evanescentRate_def (E lambda : ℝ) :
    evanescentRate E lambda = Real.sqrt (max (lambda - E) 0) := by rfl

/-- The evanescent attenuation rate $\kappa(E, \lambda)$ is always nonnegative. -/
theorem evanescentRate_nonneg (E lambda : ℝ) : 0 ≤ evanescentRate E lambda :=
  Real.sqrt_nonneg _

/-- Characterization of closed evanescent channels: $\kappa(E, \lambda) > 0$ if and only if
$E < \lambda$. -/
@[simp, grind =]
theorem evanescentRate_pos_iff {E lambda : ℝ} :
    0 < evanescentRate E lambda ↔ E < lambda := by
  rw [evanescentRate_def, Real.sqrt_pos, lt_max_iff]
  exact ⟨fun h ↦ h.elim sub_pos.mp fun h0 ↦ absurd h0 (lt_irrefl 0),
    fun h ↦ Or.inl (sub_pos.mpr h)⟩

/-- Characterization of open or cutoff channels: $\kappa(E, \lambda) = 0$ if and only if
$\lambda \le E$. -/
@[simp, grind =]
theorem evanescentRate_eq_zero_iff {E lambda : ℝ} :
    evanescentRate E lambda = 0 ↔ lambda ≤ E := by
  rw [evanescentRate_def, Real.sqrt_eq_zero', max_le_iff]
  exact ⟨fun ⟨_h, _⟩ ↦ by linarith, fun h ↦ ⟨by linarith, le_rfl⟩⟩

/-- Below or at threshold ($E \le \lambda$), $\kappa(E, \lambda)^2 = \lambda - E$. -/
theorem sq_evanescentRate {E lambda : ℝ} (h : E ≤ lambda) :
    evanescentRate E lambda ^ 2 = lambda - E := by
  rw [evanescentRate_def, max_eq_left (sub_nonneg.mpr h), Real.sq_sqrt (sub_nonneg.mpr h)]

/-- Mutual orthogonality of propagating and evanescent rates: $k(E, \lambda)\,\kappa(E, \lambda) =
0$ for all $E, \lambda \in \mathbb{R}$. -/
@[simp]
theorem longitudinalWavenumber_mul_evanescentRate (E lambda : ℝ) :
    longitudinalWavenumber E lambda * evanescentRate E lambda = 0 := by
  rcases le_total E lambda with h | h
  · rw [longitudinalWavenumber_eq_zero_iff.mpr h, zero_mul]
  · rw [evanescentRate_eq_zero_iff.mpr h, mul_zero]

/-- Unconditional difference-of-squares dispersion identity
$\kappa(E, \lambda)^2 - k(E, \lambda)^2 = \lambda - E$. -/
theorem evanescentRate_sq_sub_longitudinalWavenumber_sq (E lambda : ℝ) :
    evanescentRate E lambda ^ 2 - longitudinalWavenumber E lambda ^ 2 = lambda - E := by
  rcases le_total E lambda with h | h
  · rw [sq_evanescentRate h, longitudinalWavenumber_eq_zero_iff.mpr h]; ring
  · rw [sq_longitudinalWavenumber h, evanescentRate_eq_zero_iff.mpr h]; ring

/-- Unconditional sum-of-squares modulus identity
$\kappa(E, \lambda)^2 + k(E, \lambda)^2 = \lvert E - \lambda \rvert$. -/
theorem evanescentRate_sq_add_longitudinalWavenumber_sq (E lambda : ℝ) :
    evanescentRate E lambda ^ 2 + longitudinalWavenumber E lambda ^ 2 = |E - lambda| := by
  rcases le_total E lambda with h | h
  · rw [sq_evanescentRate h, longitudinalWavenumber_eq_zero_iff.mpr h,
      abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [sq_longitudinalWavenumber h, evanescentRate_eq_zero_iff.mpr h,
      abs_of_nonneg (sub_nonneg.mpr h)]; ring

/-- Monotonicity of the evanescent attenuation rate $\kappa(E, \lambda)$ in the transverse
threshold $\lambda$. -/
theorem evanescentRate_mono_right (E : ℝ) : Monotone (evanescentRate E) := fun _ _ hlam ↦ by
  rw [evanescentRate_def, evanescentRate_def]
  exact Real.sqrt_le_sqrt (max_le_max_right 0 (sub_le_sub_right hlam E))

/-- **Outgoing Sommerfeld radiation exponent**
$\mu^+(E, \lambda) = -\kappa(E, \lambda) + i\,k(E, \lambda) \in \mathbb{C}$ governing rightward
waveguide propagation and evanescent attenuation at spectral energy $E \in \mathbb{R}$ and channel
threshold $\lambda \in \mathbb{R}$. -/
def radiationExponent (E lambda : ℝ) : ℂ :=
  -(evanescentRate E lambda : ℂ) + (longitudinalWavenumber E lambda : ℂ) * Complex.I

/-- Definitional unfolding of `PaperLib.PDE.radiationExponent`. -/
theorem radiationExponent_def (E lambda : ℝ) :
    radiationExponent E lambda =
      -(evanescentRate E lambda : ℂ) + (longitudinalWavenumber E lambda : ℂ) * Complex.I := by rfl

/-- Real part of `PaperLib.PDE.radiationExponent`. -/
@[simp, grind =]
theorem re_radiationExponent (E lambda : ℝ) :
    (radiationExponent E lambda).re = -evanescentRate E lambda := by simp [radiationExponent_def]

/-- Imaginary part of `PaperLib.PDE.radiationExponent`. -/
@[simp, grind =]
theorem im_radiationExponent (E lambda : ℝ) :
    (radiationExponent E lambda).im = longitudinalWavenumber E lambda := by
  simp [radiationExponent_def]

/-- The real part of the outgoing Sommerfeld radiation exponent is nonpositive. -/
theorem re_radiationExponent_nonpos (E lambda : ℝ) : (radiationExponent E lambda).re ≤ 0 := by
  rw [re_radiationExponent]; exact neg_nonpos.mpr (evanescentRate_nonneg E lambda)

/-- The imaginary part of the outgoing Sommerfeld radiation exponent is nonnegative. -/
theorem im_radiationExponent_nonneg (E lambda : ℝ) : 0 ≤ (radiationExponent E lambda).im := by
  rw [im_radiationExponent]; exact longitudinalWavenumber_nonneg E lambda

/-- Cutoff characterization: $\mu^+(E, \lambda) = 0$ if and only if $\lambda = E$. -/
@[simp, grind =]
theorem radiationExponent_eq_zero_iff {E lambda : ℝ} :
    radiationExponent E lambda = 0 ↔ lambda = E := by
  rw [Complex.ext_iff, re_radiationExponent, im_radiationExponent, Complex.zero_re,
    Complex.zero_im, neg_eq_zero, evanescentRate_eq_zero_iff, longitudinalWavenumber_eq_zero_iff]
  exact le_antisymm_iff.symm

/-- Open-channel formula: for $\lambda < E$, $\mu^+(E, \lambda) = i\sqrt{E - \lambda}$. -/
theorem radiationExponent_of_lt {E lambda : ℝ} (h : lambda < E) :
    radiationExponent E lambda = Complex.I * (Real.sqrt (E - lambda) : ℂ) := by
  rw [radiationExponent_def, evanescentRate_eq_zero_iff.mpr h.le, longitudinalWavenumber_def,
    max_eq_left (sub_pos.mpr h).le]
  simp [mul_comm]

/-- Closed- or cutoff-channel formula: for $E \le \lambda$,
$\mu^+(E, \lambda) = -\sqrt{\lambda - E}$. -/
theorem radiationExponent_of_le {E lambda : ℝ} (h : E ≤ lambda) :
    radiationExponent E lambda = -(Real.sqrt (lambda - E) : ℂ) := by
  rw [radiationExponent_def, longitudinalWavenumber_eq_zero_iff.mpr h, evanescentRate_def,
    max_eq_left (sub_nonneg.mpr h)]
  simp

/-- **Exact complex dispersion relation**: $\mu^+(E, \lambda)^2 = \lambda - E$ unconditionally for
all $E, \lambda \in \mathbb{R}$. -/
@[simp]
theorem radiationExponent_sq (E lambda : ℝ) :
    radiationExponent E lambda ^ 2 = ((lambda - E : ℝ) : ℂ) := by
  have hdiff := evanescentRate_sq_sub_longitudinalWavenumber_sq E lambda
  have hprod := longitudinalWavenumber_mul_evanescentRate E lambda
  apply Complex.ext
  · rw [sq, Complex.mul_re, re_radiationExponent, im_radiationExponent, Complex.ofReal_re]
    nlinarith [hdiff]
  · rw [sq, Complex.mul_im, re_radiationExponent, im_radiationExponent, Complex.ofReal_im]
    nlinarith [hprod]

/-- Squared complex modulus identity $\lvert \mu^+(E, \lambda) \rvert^2 = \lvert E - \lambda
\rvert$. -/
theorem normSq_radiationExponent (E lambda : ℝ) :
    Complex.normSq (radiationExponent E lambda) = |E - lambda| := by
  rw [Complex.normSq_apply, re_radiationExponent, im_radiationExponent]
  linear_combination evanescentRate_sq_add_longitudinalWavenumber_sq E lambda

private lemma hasDerivAt_cexp_const_mul (c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) (c * Complex.exp (c * (x : ℂ))) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
  simpa [mul_comm] using hlin.cexp

private lemma deriv2_cexp_const_mul (c : ℂ) (x : ℝ) :
    deriv (deriv (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)))) x =
      c ^ 2 * Complex.exp (c * (x : ℂ)) := by
  have hfun : deriv (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) =
      fun t : ℝ ↦ c * Complex.exp (c * (t : ℂ)) :=
    funext fun t ↦ (hasDerivAt_cexp_const_mul c t).deriv
  rw [hfun, ((hasDerivAt_cexp_const_mul c x).const_mul c).deriv]; ring

/-- **Reduced Helmholtz ODE for the Sommerfeld mode profile**: for every $E, \lambda, x \in
\mathbb{R}$, $w(x) = e^{\mu^+(E, \lambda) x}$ satisfies $-w''(x) + \lambda w(x) = E w(x)$. -/
theorem helmholtz_cexp_radiationExponent_mul (E lambda x : ℝ) :
    -deriv (deriv (fun t : ℝ ↦ Complex.exp (radiationExponent E lambda * (t : ℂ)))) x +
        (lambda : ℂ) * Complex.exp (radiationExponent E lambda * (x : ℂ)) =
      (E : ℂ) * Complex.exp (radiationExponent E lambda * (x : ℂ)) := by
  rw [deriv2_cexp_const_mul, radiationExponent_sq]; push_cast; ring

/-- **Unique Sommerfeld root characterization**: a complex exponent $\mu \in \mathbb{C}$ equals the
outgoing Sommerfeld radiation exponent $\mu^+(E, \lambda)$ if and only if $\mu^2 = \lambda - E$,
$\mathrm{Re}\,\mu \le 0$, and $\mathrm{Im}\,\mu \ge 0$. -/
theorem eq_radiationExponent_iff {E lambda : ℝ} {μ : ℂ} :
    μ = radiationExponent E lambda ↔
      μ ^ 2 = ((lambda - E : ℝ) : ℂ) ∧ μ.re ≤ 0 ∧ 0 ≤ μ.im := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact ⟨radiationExponent_sq E lambda, re_radiationExponent_nonpos E lambda,
      im_radiationExponent_nonneg E lambda⟩
  · rintro ⟨hsq, hre, him⟩
    have hre_sq : μ.re ^ 2 - μ.im ^ 2 = lambda - E := by
      have h := congrArg Complex.re hsq
      simp only [sq, Complex.mul_re, Complex.ofReal_re] at h; linarith
    have him_sq : 2 * μ.re * μ.im = 0 := by
      have h := congrArg Complex.im hsq
      simp only [sq, Complex.mul_im, Complex.ofReal_im] at h; linarith
    have hprod : μ.re = 0 ∨ μ.im = 0 :=
      (mul_eq_zero.mp him_sq).imp_left fun h2 ↦ (mul_eq_zero.mp h2).resolve_left two_ne_zero
    rcases hprod with ha | hb
    · have hle : lambda ≤ E := by nlinarith [sq_nonneg μ.im]
      have hb_eq : μ.im = longitudinalWavenumber E lambda := by
        rw [longitudinalWavenumber_def, max_eq_left (sub_nonneg.mpr hle),
          ← (by nlinarith [ha, hre_sq] : μ.im ^ 2 = E - lambda), Real.sqrt_sq him]
      exact Complex.ext
        (by rw [ha, re_radiationExponent, evanescentRate_eq_zero_iff.mpr hle, neg_zero])
        (by rw [hb_eq, im_radiationExponent])
    · have hle : E ≤ lambda := by nlinarith [sq_nonneg μ.re]
      have ha_eq : μ.re = -evanescentRate E lambda := by
        rw [evanescentRate_def, max_eq_left (sub_nonneg.mpr hle),
          ← (by nlinarith [hb, hre_sq] : (-μ.re) ^ 2 = lambda - E),
          Real.sqrt_sq (neg_nonneg.mpr hre), neg_neg]
      exact Complex.ext (by rw [ha_eq, re_radiationExponent])
        (by rw [hb, im_radiationExponent, longitudinalWavenumber_eq_zero_iff.mpr hle])

/-- **Semi-infinite lead amplitude law**: $\lvert e^{\mu^+(E, \lambda) x} \rvert =
e^{-\kappa(E, \lambda) x}$ for all $E, \lambda, x \in \mathbb{R}$. -/
@[simp]
theorem norm_exp_radiationExponent_mul (E lambda x : ℝ) :
    ‖Complex.exp (radiationExponent E lambda * (x : ℂ))‖ =
      Real.exp (-evanescentRate E lambda * x) := by
  rw [Complex.norm_exp, Complex.mul_re, re_radiationExponent, im_radiationExponent,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- On the semi-infinite lead $x \ge 0$, every outgoing Sommerfeld mode is bounded in modulus by
$1$. -/
theorem norm_exp_radiationExponent_mul_le_one (E lambda : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ‖Complex.exp (radiationExponent E lambda * (x : ℂ))‖ ≤ 1 := by
  rw [norm_exp_radiationExponent_mul, Real.exp_le_one_iff]
  nlinarith [evanescentRate_nonneg E lambda]

/-- At any strictly interior longitudinal station $x > 0$, the Sommerfeld mode has unit modulus if
and only if the channel is open or at cutoff ($\lambda \le E$). -/
theorem norm_exp_radiationExponent_mul_eq_one_iff {E lambda x : ℝ} (hx : 0 < x) :
    ‖Complex.exp (radiationExponent E lambda * (x : ℂ))‖ = 1 ↔ lambda ≤ E := by
  rw [norm_exp_radiationExponent_mul, Real.exp_eq_one_iff, mul_eq_zero, neg_eq_zero]
  exact ⟨fun h ↦ h.elim evanescentRate_eq_zero_iff.mp fun hx0 ↦ absurd hx0 hx.ne',
    fun hle ↦ Or.inl (evanescentRate_eq_zero_iff.mpr hle)⟩

/-- Strict exponential attenuation along $x \to +\infty$ holds if and only if the channel is
evanescent ($E < \lambda$). -/
theorem tendsto_norm_exp_radiationExponent_mul_atTop_iff {E lambda : ℝ} :
    Tendsto (fun x : ℝ ↦ ‖Complex.exp (radiationExponent E lambda * (x : ℂ))‖)
      atTop (nhds 0) ↔ E < lambda := by
  simp_rw [norm_exp_radiationExponent_mul]
  refine ⟨fun htend ↦ ?_, fun hlt ↦ ?_⟩
  · by_contra hnot
    have hzero : evanescentRate E lambda = 0 := evanescentRate_eq_zero_iff.mpr (not_lt.mp hnot)
    have hconst : (fun x : ℝ ↦ Real.exp (-evanescentRate E lambda * x)) = fun _ ↦ (1 : ℝ) := by
      ext x; simp [hzero]
    rw [hconst] at htend
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds htend)
  · have hlin : Tendsto (fun x : ℝ ↦ -evanescentRate E lambda * x) atTop atBot := by
      simpa only [Function.comp_def, neg_mul, id_eq] using
        tendsto_neg_atTop_atBot.comp (Filter.tendsto_id.const_mul_atTop
          (evanescentRate_pos_iff.mpr hlt))
    exact Real.tendsto_exp_atBot.comp hlin

end ModalWavenumbers

/-! ### Helmholtz Wronskian and longitudinal probability-current flux conservation -/

section WronskianAndCurrent

/-- **Helmholtz Wronskian** $W(u, v)(x) = u(x) v'(x) - u'(x) v(x)$ of two one-dimensional complex
wave profiles $u, v : \mathbb{R} \to \mathbb{C}$. -/
def helmholtzWronskian (u v : ℝ → ℂ) (x : ℝ) : ℂ :=
  u x * deriv v x - deriv u x * v x

/-- Function-level definitional unfolding of `PaperLib.PDE.helmholtzWronskian`. -/
theorem helmholtzWronskian_def (u v : ℝ → ℂ) :
    helmholtzWronskian u v = fun x ↦ u x * deriv v x - deriv u x * v x := by rfl

/-- Pointwise evaluation of `PaperLib.PDE.helmholtzWronskian`. -/
@[grind =]
theorem helmholtzWronskian_apply (u v : ℝ → ℂ) (x : ℝ) :
    helmholtzWronskian u v x = u x * deriv v x - deriv u x * v x := by rfl

/-- Skew-symmetry $W(u, v)(x) = -W(v, u)(x)$ of the Helmholtz Wronskian. -/
theorem helmholtzWronskian_swap (u v : ℝ → ℂ) (x : ℝ) :
    helmholtzWronskian u v x = -helmholtzWronskian v u x := by
  simp only [helmholtzWronskian_apply]; ring

/-- Self-annihilation $W(u, u)(x) = 0$ of the Helmholtz Wronsian. -/
theorem helmholtzWronskian_self (u : ℝ → ℂ) (x : ℝ) : helmholtzWronskian u u x = 0 := by
  simp only [helmholtzWronskian_apply]; ring

/-- **Longitudinal probability-current flux** $J(u)(x) = \mathrm{Im}(\overline{u(x)}\,u'(x)) \in
\mathbb{R}$ of a one-dimensional complex wave profile $u : \mathbb{R} \to \mathbb{C}$. -/
def helmholtzCurrent (u : ℝ → ℂ) (x : ℝ) : ℝ :=
  (starRingEnd ℂ (u x) * deriv u x).im

/-- Function-level definitional unfolding of `PaperLib.PDE.helmholtzCurrent`. -/
theorem helmholtzCurrent_def (u : ℝ → ℂ) :
    helmholtzCurrent u = fun x ↦ (starRingEnd ℂ (u x) * deriv u x).im := by rfl

/-- Pointwise evaluation of `PaperLib.PDE.helmholtzCurrent`. -/
@[grind =]
theorem helmholtzCurrent_apply (u : ℝ → ℂ) (x : ℝ) :
    helmholtzCurrent u x = (starRingEnd ℂ (u x) * deriv u x).im := by rfl

/-- Algebraic bridge $2 i\,J(u)(x) = W(\overline{u}, u)(x)$ for any wave profile $u : \mathbb{R}
\to \mathbb{C}$ differentiable at $x$. -/
theorem two_mul_I_mul_helmholtzCurrent {u : ℝ → ℂ} {x : ℝ} (hu : DifferentiableAt ℝ u x) :
    (2 : ℂ) * Complex.I * (helmholtzCurrent u x : ℂ) =
      helmholtzWronskian (starRingEnd ℂ ∘ u) u x := by
  have hd : deriv (starRingEnd ℂ ∘ u) x = starRingEnd ℂ (deriv u x) := hu.hasDerivAt.star.deriv
  rw [helmholtzWronskian_apply, Function.comp_apply, hd, helmholtzCurrent_apply]
  set z : ℂ := starRingEnd ℂ (u x) * deriv u x
  have hz_conj : starRingEnd ℂ (deriv u x) * u x = starRingEnd ℂ z := by simp [z, mul_comm]
  rw [hz_conj]
  exact Complex.ext (by simp) (by simp; ring)

private lemma hasDerivAt_helmholtzWronskian {u v : ℝ → ℂ} {x : ℝ}
    (hu : DifferentiableAt ℝ u x) (hdu : DifferentiableAt ℝ (deriv u) x)
    (hv : DifferentiableAt ℝ v x) (hdv : DifferentiableAt ℝ (deriv v) x) :
    HasDerivAt (helmholtzWronskian u v)
      (u x * deriv (deriv v) x - deriv (deriv u) x * v x) x := by
  rw [helmholtzWronskian_def]
  convert (hu.hasDerivAt.mul hdv.hasDerivAt).sub (hdu.hasDerivAt.mul hv.hasDerivAt) using 1
  ring

/-- **Wronskian derivative vanishing**: for any complex potential $V : \mathbb{R} \to \mathbb{C}$,
spectral energy $E \in \mathbb{C}$, and twice-differentiable solutions $u, v : \mathbb{R} \to
\mathbb{C}$ of $-w'' + V w = E w$, the Wronskian has identically zero derivative on
$\mathbb{R}$. -/
theorem deriv_helmholtzWronskian_eq_zero {V u v : ℝ → ℂ} {E : ℂ}
    (hu : Differentiable ℝ u) (hdu : Differentiable ℝ (deriv u))
    (hv : Differentiable ℝ v) (hdv : Differentiable ℝ (deriv v))
    (heq_u : ∀ x, -deriv (deriv u) x + V x * u x = E * u x)
    (heq_v : ∀ x, -deriv (deriv v) x + V x * v x = E * v x) (x : ℝ) :
    deriv (helmholtzWronskian u v) x = 0 := by
  rw [(hasDerivAt_helmholtzWronskian (hu x) (hdu x) (hv x) (hdv x)).deriv]
  have hu'' : deriv (deriv u) x = (V x - E) * u x := by linear_combination -(heq_u x)
  have hv'' : deriv (deriv v) x = (V x - E) * v x := by linear_combination -(heq_v x)
  rw [hu'', hv'']; ring

/-- **Wronskian spatial constancy**: for any complex potential $V : \mathbb{R} \to \mathbb{C}$,
spectral energy $E \in \mathbb{C}$, and twice-differentiable solutions $u, v : \mathbb{R} \to
\mathbb{C}$ of $-w'' + V w = E w$, $W(u, v)(x) = W(u, v)(y)$ for all $x, y \in \mathbb{R}$. -/
theorem helmholtzWronskian_eq_of_helmholtz {V u v : ℝ → ℂ} {E : ℂ}
    (hu : Differentiable ℝ u) (hdu : Differentiable ℝ (deriv u))
    (hv : Differentiable ℝ v) (hdv : Differentiable ℝ (deriv v))
    (heq_u : ∀ x, -deriv (deriv u) x + V x * u x = E * u x)
    (heq_v : ∀ x, -deriv (deriv v) x + V x * v x = E * v x) (x y : ℝ) :
    helmholtzWronskian u v x = helmholtzWronskian u v y :=
  is_const_of_deriv_eq_zero
    (fun t ↦ (hasDerivAt_helmholtzWronskian (hu t) (hdu t) (hv t) (hdv t)).differentiableAt)
    (deriv_helmholtzWronskian_eq_zero hu hdu hv hdv heq_u heq_v) x y

/-- **Longitudinal probability-current derivative vanishing**: for a real potential $V : \mathbb{R}
\to \mathbb{R}$, real energy $E \in \mathbb{R}$, and twice-differentiable solution $u : \mathbb{R}
\to \mathbb{C}$ of $-u'' + V u = E u$, $(J(u))'(x) = 0$ for all $x \in \mathbb{R}$. -/
theorem deriv_helmholtzCurrent_eq_zero {V : ℝ → ℝ} {E : ℝ} {u : ℝ → ℂ}
    (hu : Differentiable ℝ u) (hdu : Differentiable ℝ (deriv u))
    (heq : ∀ x, -deriv (deriv u) x + (V x : ℂ) * u x = (E : ℂ) * u x) (x : ℝ) :
    deriv (helmholtzCurrent u) x = 0 := by
  have him : HasDerivAt (helmholtzCurrent u)
      (starRingEnd ℂ (deriv u x) * deriv u x + starRingEnd ℂ (u x) * deriv (deriv u) x).im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x
      ((hu x).hasDerivAt.star.mul (hdu x).hasDerivAt)
  rw [him.deriv]
  have hu'' : deriv (deriv u) x = ((V x - E : ℝ) : ℂ) * u x := by
    have h := heq x; push_cast; linear_combination -h
  have hreal₁ : (starRingEnd ℂ (deriv u x) * deriv u x).im = 0 := by simp [mul_comm]
  have hreal₂ : (starRingEnd ℂ (u x) * (((V x - E : ℝ) : ℂ) * u x)).im = 0 := by
    rw [(by ring : starRingEnd ℂ (u x) * (((V x - E : ℝ) : ℂ) * u x) =
      ((V x - E : ℝ) : ℂ) * (starRingEnd ℂ (u x) * u x))]
    simp [mul_comm]
  rw [hu'', Complex.add_im, hreal₁, hreal₂, add_zero]

/-- **Longitudinal probability-current conservation**: for a real potential $V : \mathbb{R} \to
\mathbb{R}$, real energy $E \in \mathbb{R}$, and twice-differentiable solution $u : \mathbb{R} \to
\mathbb{C}$ of $-u'' + V u = E u$, $J(u)(x) = J(u)(y)$ for all $x, y \in \mathbb{R}$. -/
theorem helmholtzCurrent_eq_of_helmholtz {V : ℝ → ℝ} {E : ℝ} {u : ℝ → ℂ}
    (hu : Differentiable ℝ u) (hdu : Differentiable ℝ (deriv u))
    (heq : ∀ x, -deriv (deriv u) x + (V x : ℂ) * u x = (E : ℂ) * u x) (x y : ℝ) :
    helmholtzCurrent u x = helmholtzCurrent u y :=
  is_const_of_deriv_eq_zero
    (fun t ↦ (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
      ((hu t).hasDerivAt.star.mul (hdu t).hasDerivAt)).differentiableAt)
    (deriv_helmholtzCurrent_eq_zero hu hdu heq) x y

/-- **Counter-propagating open-channel flux decomposition**: for any real wavenumber $k \in
\mathbb{R}$ and complex wave amplitudes $a_+, a_- \in \mathbb{C}$, the bidirectional oscillating
superposition $u(x) = a_+ e^{i k x} + a_- e^{-i k x}$ carries net flux
$J(u)(x) = k(\lvert a_+ \rvert^2 - \lvert a_- \rvert^2)$ at every $x \in \mathbb{R}$. -/
theorem helmholtzCurrent_counterPropagating (k : ℝ) (aPos aNeg : ℂ) (x : ℝ) :
    helmholtzCurrent
      (fun t : ℝ ↦
        aPos * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) +
          aNeg * Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ))) x =
      k * (‖aPos‖ ^ 2 - ‖aNeg‖ ^ 2) := by
  let ePos : ℂ := Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))
  let eNeg : ℂ := Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))
  have hdSum : HasDerivAt
      (fun t : ℝ ↦
        aPos * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) +
          aNeg * Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)))
      (aPos * (Complex.I * (k : ℂ) * ePos) + aNeg * (-Complex.I * (k : ℂ) * eNeg)) x :=
    ((hasDerivAt_cexp_const_mul (Complex.I * (k : ℂ)) x).const_mul aPos).add
      ((hasDerivAt_cexp_const_mul (-Complex.I * (k : ℂ)) x).const_mul aNeg)
  rw [helmholtzCurrent_apply, hdSum.deriv]
  have hconjPos : starRingEnd ℂ ePos = eNeg := by
    dsimp [ePos, eNeg]; rw [← Complex.exp_conj]; congr 1; simp
  have hconjNeg : starRingEnd ℂ eNeg = ePos := by
    dsimp [ePos, eNeg]; rw [← Complex.exp_conj]; congr 1; simp
  have hmul : ePos * eNeg = 1 := by
    dsimp [ePos, eNeg]; rw [← Complex.exp_add]
    rw [(by ring : Complex.I * (k : ℂ) * (x : ℂ) + -Complex.I * (k : ℂ) * (x : ℂ) = 0),
      Complex.exp_zero]
  have hmul' : eNeg * ePos = 1 := by rw [mul_comm, hmul]
  have hexpand :
      starRingEnd ℂ (aPos * ePos + aNeg * eNeg) *
          (aPos * (Complex.I * (k : ℂ) * ePos) + aNeg * (-Complex.I * (k : ℂ) * eNeg)) =
        Complex.I * (k : ℂ) *
          ((starRingEnd ℂ aPos * aPos) * (eNeg * ePos) -
            (starRingEnd ℂ aNeg * aNeg) * (ePos * eNeg) +
            (starRingEnd ℂ aNeg * aPos * ePos ^ 2 -
              starRingEnd ℂ (starRingEnd ℂ aNeg * aPos * ePos ^ 2))) := by
    simp only [map_add, map_mul, map_pow, RingHomCompTriple.comp_apply, RingHom.id_apply,
      hconjPos, hconjNeg]
    ring
  change (starRingEnd ℂ (aPos * ePos + aNeg * eNeg) *
    (aPos * (Complex.I * (k : ℂ) * ePos) + aNeg * (-Complex.I * (k : ℂ) * eNeg))).im =
    k * (‖aPos‖ ^ 2 - ‖aNeg‖ ^ 2)
  rw [hexpand, hmul, hmul', mul_one, mul_one]
  set w : ℂ := starRingEnd ℂ aNeg * aPos * ePos ^ 2
  have hw_re : (Complex.I * (k : ℂ) * (w - starRingEnd ℂ w)).im = 0 := by simp
  have haPos : starRingEnd ℂ aPos * aPos = ((‖aPos‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have haNeg : starRingEnd ℂ aNeg * aNeg = ((‖aNeg‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [haPos, haNeg]
  have hsplit :
      Complex.I * (k : ℂ) *
          (((‖aPos‖ ^ 2 : ℝ) : ℂ) - ((‖aNeg‖ ^ 2 : ℝ) : ℂ) + (w - starRingEnd ℂ w)) =
        Complex.I * ((k * (‖aPos‖ ^ 2 - ‖aNeg‖ ^ 2) : ℝ) : ℂ) +
          Complex.I * (k : ℂ) * (w - starRingEnd ℂ w) := by push_cast; ring
  rw [hsplit, Complex.add_im, hw_re, add_zero, Complex.I_mul_im, Complex.ofReal_re]

/-- **Closed-channel zero flux**: for any real attenuation rate $\kappa \in \mathbb{R}$ and complex
amplitude $c \in \mathbb{C}$, the evanescent mode profile $u(x) = c e^{-\kappa x}$ carries
identically zero longitudinal current at every $x \in \mathbb{R}$. -/
theorem helmholtzCurrent_evanescent (κ : ℝ) (c : ℂ) (x : ℝ) :
    helmholtzCurrent (fun t : ℝ ↦ c * Complex.exp (-(κ : ℂ) * (t : ℂ))) x = 0 := by
  rw [helmholtzCurrent_apply, ((hasDerivAt_cexp_const_mul (-(κ : ℂ)) x).const_mul c).deriv]
  have hexp_real : Complex.exp (-(κ : ℂ) * (x : ℂ)) = ((Real.exp (-κ * x) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  have hc : starRingEnd ℂ c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hexp_real]
  have hrew :
      starRingEnd ℂ (c * ((Real.exp (-κ * x) : ℝ) : ℂ)) *
          (c * (-(κ : ℂ) * ((Real.exp (-κ * x) : ℝ) : ℂ))) =
        ((-κ * ‖c‖ ^ 2 * Real.exp (-κ * x) ^ 2 : ℝ) : ℂ) := by
    rw [map_mul, Complex.conj_ofReal]
    calc starRingEnd ℂ c * ((Real.exp (-κ * x) : ℝ) : ℂ) *
            (c * (-(κ : ℂ) * ((Real.exp (-κ * x) : ℝ) : ℂ)))
        = -(κ : ℂ) * (starRingEnd ℂ c * c) * ((Real.exp (-κ * x) : ℝ) : ℂ) ^ 2 := by ring
      _ = ((-κ * ‖c‖ ^ 2 * Real.exp (-κ * x) ^ 2 : ℝ) : ℂ) := by rw [hc]; push_cast; ring
  rw [hrew, Complex.ofReal_im]

/-- **Active regime-separation witness**: there exist twice-differentiable constant-coefficient
Helmholtz solutions $u_{\mathrm{open}}, u_{\mathrm{closed}} : \mathbb{R} \to \mathbb{C}$ such that
$u_{\mathrm{open}}$ carries strictly positive conserved longitudinal current everywhere while
$u_{\mathrm{closed}}$ is everywhere nonzero yet carries identically zero current. -/
private theorem exists_helmholtzCurrent_pos_and_zero :
    ∃ uOpen uClosed : ℝ → ℂ,
      Differentiable ℝ uOpen ∧ Differentiable ℝ (deriv uOpen) ∧
      (∀ x, -deriv (deriv uOpen) x = uOpen x) ∧
      (∀ x, helmholtzCurrent uOpen x = 1) ∧
      Differentiable ℝ uClosed ∧ Differentiable ℝ (deriv uClosed) ∧
      (∀ x, -deriv (deriv uClosed) x + uClosed x = 0) ∧
      (∀ x, uClosed x ≠ 0) ∧
      (∀ x, helmholtzCurrent uClosed x = 0) := by
  refine ⟨fun t ↦ Complex.exp (Complex.I * (t : ℂ)),
    fun t ↦ Complex.exp (-(1 : ℂ) * (t : ℂ)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x ↦ (hasDerivAt_cexp_const_mul Complex.I x).differentiableAt
  · rw [show deriv (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) =
      fun t : ℝ ↦ Complex.I * Complex.exp (Complex.I * (t : ℂ)) from
      funext fun t ↦ (hasDerivAt_cexp_const_mul Complex.I t).deriv]
    exact fun x ↦ ((hasDerivAt_cexp_const_mul Complex.I x).const_mul Complex.I).differentiableAt
  · exact fun x ↦ by rw [deriv2_cexp_const_mul Complex.I x, Complex.I_sq]; ring
  · exact fun x ↦ by simpa using helmholtzCurrent_counterPropagating 1 1 0 x
  · exact fun x ↦ (hasDerivAt_cexp_const_mul (-(1 : ℂ)) x).differentiableAt
  · rw [show deriv (fun t : ℝ ↦ Complex.exp (-(1 : ℂ) * (t : ℂ))) =
      fun t : ℝ ↦ -(1 : ℂ) * Complex.exp (-(1 : ℂ) * (t : ℂ)) from
      funext fun t ↦ (hasDerivAt_cexp_const_mul (-(1 : ℂ)) t).deriv]
    exact fun x ↦ ((hasDerivAt_cexp_const_mul (-(1 : ℂ)) x).const_mul (-(1 : ℂ))).differentiableAt
  · exact fun x ↦ by rw [deriv2_cexp_const_mul (-(1 : ℂ)) x]; ring
  · exact fun _ ↦ Complex.exp_ne_zero _
  · exact fun x ↦ by simpa using helmholtzCurrent_evanescent 1 1 x

end WronskianAndCurrent

/-! ### Open-channel finiteness, outgoing slab propagators, and Dirichlet waveguides -/

section SlabPropagator

/-- **Finiteness of non-evanescent channels**: if $\lambda_n \to +\infty$ as $n \to \infty$, then
for every energy $E \in \mathbb{R}$ the index set $\{n \in \mathbb{N} \mid \lambda_n \le E\}$ is
finite. -/
theorem finite_nonEvanescentChannels_of_tendsto_atTop {lambda : ℕ → ℝ}
    (htend : Tendsto lambda atTop atTop) (E : ℝ) :
    {n : ℕ | lambda n ≤ E}.Finite := by
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp htend (E + 1)).exists_forall_of_atTop
  refine (finite_Iio N).subset fun n (hn : lambda n ≤ E) ↦ ?_
  rw [mem_Iio]
  by_contra hge
  linarith [hN n (not_lt.mp hge)]

/-- **Finiteness of open propagating channels**: if $\lambda_n \to +\infty$ as $n \to \infty$, then
for every energy $E \in \mathbb{R}$ the index set $\{n \in \mathbb{N} \mid \lambda_n < E\}$ is
finite. -/
theorem finite_openChannels_of_tendsto_atTop {lambda : ℕ → ℝ}
    (htend : Tendsto lambda atTop atTop) (E : ℝ) :
    {n : ℕ | lambda n < E}.Finite :=
  (finite_nonEvanescentChannels_of_tendsto_atTop htend E).subset fun _ (hn : lambda _ < E) ↦ hn.le

/-- **Uniform asymptotic evanescent attenuation gap**: if $\lambda_n \to +\infty$ as $n \to \infty$,
then for every energy $E \in \mathbb{R}$ there exist $N \in \mathbb{N}$ and $\delta > 0$ such that
$\delta \le \kappa(E, \lambda_n)$ for all $n \ge N$. -/
theorem exists_evanescentRate_gap_of_tendsto_atTop {lambda : ℕ → ℝ}
    (htend : Tendsto lambda atTop atTop) (E : ℝ) :
    ∃ N : ℕ, ∃ δ > 0, ∀ n ≥ N, δ ≤ evanescentRate E (lambda n) := by
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp htend (E + 1)).exists_forall_of_atTop
  refine ⟨N, 1, zero_lt_one, fun n hn ↦ ?_⟩
  have h1 : 1 ≤ lambda n - E := by linarith [hN n hn]
  rw [evanescentRate_def, max_eq_left (zero_le_one.trans h1)]
  simpa using Real.sqrt_le_sqrt h1

private def slabMultiplier {ι : Type*} (lambda : ι → ℝ) (E x : ℝ) (i : ι) : ℂ :=
  Complex.exp (radiationExponent E (lambda i) * ((max x 0 : ℝ) : ℂ))

private lemma norm_slabMultiplier_le_one {ι : Type*} (lambda : ι → ℝ) (E x : ℝ) (i : ι) :
    ‖slabMultiplier lambda E x i‖ ≤ 1 :=
  norm_exp_radiationExponent_mul_le_one E (lambda i) (le_max_right x 0)

private lemma slabMultiplier_of_nonneg {ι : Type*} (lambda : ι → ℝ) (E : ℝ) {x : ℝ} (hx : 0 ≤ x)
    (i : ι) :
    slabMultiplier lambda E x i = Complex.exp (radiationExponent E (lambda i) * (x : ℂ)) := by
  simp [slabMultiplier, max_eq_left hx]

private lemma memℓp_slabMultiplier_mul {ι : Type*} (lambda : ι → ℝ) (E x : ℝ)
    (c : lp (fun _ : ι ↦ ℂ) 2) :
    Memℓp (fun i : ι ↦ slabMultiplier lambda E x i * c i) 2 :=
  c.prop.mono' fun i ↦ by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_slabMultiplier_le_one lambda E x i)

private lemma norm_slabMultiplier_mul_le {ι : Type*} (lambda : ι → ℝ) (E x : ℝ)
    (c : lp (fun _ : ι ↦ ℂ) 2) :
    ‖(⟨fun i ↦ slabMultiplier lambda E x i * c i,
        memℓp_slabMultiplier_mul lambda E x c⟩ : lp (fun _ : ι ↦ ℂ) 2)‖ ≤ ‖c‖ :=
  lp.norm_mono two_ne_zero fun i ↦ by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_slabMultiplier_le_one lambda E x i)

private def slabCoordLM {ι : Type*} (lambda : ι → ℝ) (E x : ℝ) :
    lp (fun _ : ι ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ι ↦ ℂ) 2 where
  toFun c := ⟨fun i ↦ slabMultiplier lambda E x i * c i, memℓp_slabMultiplier_mul lambda E x c⟩
  map_add' c d := lp.ext (funext fun i ↦ mul_add (slabMultiplier lambda E x i) (c i) (d i))
  map_smul' r c :=
    lp.ext (funext fun i ↦ mul_left_comm (slabMultiplier lambda E x i) r (c i))

private def slabCoordCLM {ι : Type*} (lambda : ι → ℝ) (E x : ℝ) :
    lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2 :=
  LinearMap.mkContinuous (slabCoordLM lambda E x) 1 fun c ↦ by
    rw [one_mul]; exact norm_slabMultiplier_mul_le lambda E x c

private lemma slabCoordCLM_apply_apply {ι : Type*} (lambda : ι → ℝ) (E x : ℝ)
    (c : lp (fun _ : ι ↦ ℂ) 2) (i : ι) :
    slabCoordCLM lambda E x c i = slabMultiplier lambda E x i * c i := rfl

/-- **Outgoing modal waveguide slab propagator** $U^+_E(x) : H \to_L H$ on a complex Hilbert space
$H$ equipped with an orthonormal Hilbert basis $(e_i)_{i \in \iota}$ and transverse thresholds
$(\lambda_i)_{i \in \iota}$. For every slab length $x \ge 0$, $U^+_E(x)$ acts by the unconditionally
convergent modal expansion $\sum_{i \in \iota} e^{\mu^+(E, \lambda_i) x} \langle e_i, f \rangle e_i$
(clamped via $\max(x, 0)$ so the bounded operator is globally defined on $\mathbb{R}$ without
evanescent blowup for $x < 0$). -/
def slabPropagator {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (lambda : ι → ℝ) (E x : ℝ) : H →L[ℂ] H :=
  b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((slabCoordCLM lambda E x).comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap)

private lemma slabPropagator_eq_repr_symm {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) (lambda : ι → ℝ) (E x : ℝ) (f : H) :
    slabPropagator b lambda E x f = b.repr.symm (slabCoordCLM lambda E x (b.repr f)) := rfl

/-- Unconditional orthogonal series expansion
$U^+_E(x) f = \sum_{i \in \iota} e^{\mu^+(E, \lambda_i) x} \langle e_i, f \rangle e_i$ for slab
length $x \ge 0$. -/
theorem hasSum_slabPropagator {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (lambda : ι → ℝ) (E : ℝ) {x : ℝ} (hx : 0 ≤ x) (f : H) :
    HasSum
      (fun i : ι ↦ (Complex.exp (radiationExponent E (lambda i) * (x : ℂ)) * ⟪b i, f⟫_ℂ) • b i)
      (slabPropagator b lambda E x f) := by
  rw [slabPropagator_eq_repr_symm]
  have hfun :
      (fun i : ι ↦ (Complex.exp (radiationExponent E (lambda i) * (x : ℂ)) * ⟪b i, f⟫_ℂ) • b i) =
        fun i : ι ↦ (slabCoordCLM lambda E x (b.repr f) i) • b i := by
    ext i; rw [slabCoordCLM_apply_apply, slabMultiplier_of_nonneg lambda E hx, b.repr_apply_apply]
  rw [hfun]
  exact b.hasSum_repr_symm (slabCoordCLM lambda E x (b.repr f))

/-- Explicit `tsum` representation of the outgoing modal slab propagator for $x \ge 0$. -/
theorem slabPropagator_apply_eq_tsum {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (lambda : ι → ℝ) (E : ℝ) {x : ℝ} (hx : 0 ≤ x) (f : H) :
    slabPropagator b lambda E x f =
      ∑' i : ι, (Complex.exp (radiationExponent E (lambda i) * (x : ℂ)) * ⟪b i, f⟫_ℂ) • b i :=
  (hasSum_slabPropagator b lambda E hx f).tsum_eq.symm

/-- Modal coordinate multiplier law
$\langle e_i, U^+_E(x) f \rangle = e^{\mu^+(E, \lambda_i) x} \langle e_i, f \rangle$ for $x \ge
0$. -/
@[simp]
theorem inner_basis_slabPropagator {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (lambda : ι → ℝ) (E : ℝ) {x : ℝ} (hx : 0 ≤ x) (f : H) (i : ι) :
    ⟪b i, slabPropagator b lambda E x f⟫_ℂ =
      Complex.exp (radiationExponent E (lambda i) * (x : ℂ)) * ⟪b i, f⟫_ℂ := by
  rw [← b.repr_apply_apply, slabPropagator_eq_repr_symm, LinearIsometryEquiv.apply_symm_apply,
    slabCoordCLM_apply_apply, slabMultiplier_of_nonneg lambda E hx, b.repr_apply_apply]

/-- Diagonal action $U^+_E(x) e_i = e^{\mu^+(E, \lambda_i) x} e_i$ on orthonormal basis modes for
$x \ge 0$. -/
@[simp]
theorem slabPropagator_basis {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (lambda : ι → ℝ) (E : ℝ) {x : ℝ} (hx : 0 ≤ x) (i : ι) :
    slabPropagator b lambda E x (b i) =
      Complex.exp (radiationExponent E (lambda i) * (x : ℂ)) • b i := by
  classical
  apply b.repr.injective; ext j
  rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, b.repr_apply_apply,
    inner_basis_slabPropagator b lambda E hx, b.repr_self]
  by_cases hji : j = i
  · subst hji; simp [b.orthonormal.1 j]
  · simp [b.orthonormal.2 hji, hji]

/-- Pointwise contraction bound $\lVert U^+_E(x) f \rVert \le \lVert f \rVert$ for $x \ge 0$. -/
theorem norm_slabPropagator_apply_le {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (lambda : ι → ℝ) (E : ℝ) {x : ℝ} (hx : 0 ≤ x) (f : H) :
    ‖slabPropagator b lambda E x f‖ ≤ ‖f‖ := by
  rw [slabPropagator_eq_repr_symm, LinearIsometryEquiv.norm_map, ← b.repr.norm_map f]
  refine lp.norm_mono two_ne_zero fun i ↦ ?_
  rw [slabCoordCLM_apply_apply, slabMultiplier_of_nonneg lambda E hx, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (norm_exp_radiationExponent_mul_le_one E (lambda i) hx)

/-- Operator-norm contraction bound $\lVert U^+_E(x) \rVert \le 1$ for every slab length $x \ge
0$. -/
theorem opNorm_slabPropagator_le_one {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (lambda : ι → ℝ) (E : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ‖slabPropagator b lambda E x‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [one_mul]; exact norm_slabPropagator_apply_le b lambda E hx f

/-- Initial identity $U^+_E(0) = \mathrm{id}_H$ at zero slab thickness. -/
@[simp]
theorem slabPropagator_zero {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (lambda : ι → ℝ) (E : ℝ) :
    slabPropagator b lambda E 0 = ContinuousLinearMap.id ℂ H := by
  ext f; apply b.repr.injective; ext i
  rw [ContinuousLinearMap.id_apply, b.repr_apply_apply,
    inner_basis_slabPropagator b lambda E le_rfl, b.repr_apply_apply]
  simp

/-- **Waveguide slab semigroup law**: $U^+_E(x + y) = U^+_E(x) \circ U^+_E(y)$ for all nonnegative
slab lengths $x, y \ge 0$. -/
theorem slabPropagator_add {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (lambda : ι → ℝ) (E : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    slabPropagator b lambda E (x + y) =
      (slabPropagator b lambda E x).comp (slabPropagator b lambda E y) := by
  ext f; apply b.repr.injective; ext i
  rw [ContinuousLinearMap.comp_apply, b.repr_apply_apply,
    inner_basis_slabPropagator b lambda E (add_nonneg hx hy), b.repr_apply_apply,
    inner_basis_slabPropagator b lambda E hx, inner_basis_slabPropagator b lambda E hy,
    ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- **Open-channel norm preservation**: if at least one transverse channel $i_0 \in \iota$ is open
or at cutoff ($\lambda_{i_0} \le E$), then $\lVert U^+_E(x) \rVert = 1$ for every slab length
$x \ge 0$. -/
theorem opNorm_slabPropagator_eq_one {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (lambda : ι → ℝ) {E x : ℝ}
    (hopen : ∃ i₀ : ι, lambda i₀ ≤ E) (hx : 0 ≤ x) :
    ‖slabPropagator b lambda E x‖ = 1 := by
  obtain ⟨i₀, hi₀⟩ := hopen
  refine le_antisymm (opNorm_slabPropagator_le_one b lambda E hx) ?_
  have hnorm_b : ‖slabPropagator b lambda E x (b i₀)‖ = 1 := by
    rw [slabPropagator_basis b lambda E hx i₀, norm_smul, norm_exp_radiationExponent_mul,
      evanescentRate_eq_zero_iff.mpr hi₀, b.orthonormal.1 i₀]; simp
  calc (1 : ℝ)
      = ‖slabPropagator b lambda E x (b i₀)‖ := hnorm_b.symm
    _ ≤ ‖slabPropagator b lambda E x‖ * ‖b i₀‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖slabPropagator b lambda E x‖ := by rw [b.orthonormal.1 i₀, mul_one]

private lemma cexp_radiationExponent_of_le {E lam x : ℝ} (h : E ≤ lam) :
    Complex.exp (radiationExponent E lam * (x : ℂ)) =
      ((Real.exp (-Real.sqrt (lam - E) * x) : ℝ) : ℂ) := by
  rw [radiationExponent_of_le h, Complex.ofReal_exp]; congr 1; push_cast; ring

private lemma isSymmetric_slabPropagator_of_subcutoff {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) {lambda : ι → ℝ} {E x : ℝ}
    (hsub : ∀ i, E ≤ lambda i) (hx : 0 ≤ x) :
    (slabPropagator b lambda E x : H →ₗ[ℂ] H).IsSymmetric := fun f g ↦ by
  change ⟪slabPropagator b lambda E x f, g⟫_ℂ = ⟪f, slabPropagator b lambda E x g⟫_ℂ
  rw [← b.tsum_inner_mul_inner (slabPropagator b lambda E x f) g,
    ← b.tsum_inner_mul_inner f (slabPropagator b lambda E x g)]
  refine tsum_congr fun i ↦ ?_
  have hL : ⟪slabPropagator b lambda E x f, b i⟫_ℂ =
      ((Real.exp (-Real.sqrt (lambda i - E) * x) : ℝ) : ℂ) * ⟪f, b i⟫_ℂ := by
    rw [← inner_conj_symm, inner_basis_slabPropagator b lambda E hx,
      cexp_radiationExponent_of_le (hsub i), map_mul, Complex.conj_ofReal, inner_conj_symm]
  have hR : ⟪b i, slabPropagator b lambda E x g⟫_ℂ =
      ((Real.exp (-Real.sqrt (lambda i - E) * x) : ℝ) : ℂ) * ⟪b i, g⟫_ℂ := by
    rw [inner_basis_slabPropagator b lambda E hx, cexp_radiationExponent_of_le (hsub i)]
  rw [hL, hR]; ring

/-- **Sub-cutoff self-adjointness**: when all transverse thresholds satisfy $E \le \lambda_i$ and
$x \ge 0$, the outgoing slab propagator $U^+_E(x)$ on a complete complex Hilbert space is
self-adjoint. -/
theorem isSelfAdjoint_slabPropagator_of_subcutoff {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H) {lambda : ι → ℝ} {E x : ℝ}
    (hsub : ∀ i, E ≤ lambda i) (hx : 0 ≤ x) :
    IsSelfAdjoint (slabPropagator b lambda E x) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (isSymmetric_slabPropagator_of_subcutoff b hsub hx)

/-- **Sub-cutoff positivity**: when all transverse thresholds satisfy $E \le \lambda_i$ and
$x \ge 0$, the outgoing slab propagator $U^+_E(x)$ is a positive continuous linear operator. -/
theorem isPositive_slabPropagator_of_subcutoff {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) {lambda : ι → ℝ} {E x : ℝ}
    (hsub : ∀ i, E ≤ lambda i) (hx : 0 ≤ x) :
    (slabPropagator b lambda E x).IsPositive := by
  refine ⟨isSymmetric_slabPropagator_of_subcutoff b hsub hx, fun f ↦ ?_⟩
  change 0 ≤ (⟪slabPropagator b lambda E x f, f⟫_ℂ).re
  rw [← b.tsum_inner_mul_inner (slabPropagator b lambda E x f) f]
  have hterm : (fun i : ι ↦ ⟪slabPropagator b lambda E x f, b i⟫_ℂ * ⟪b i, f⟫_ℂ) =
      fun i : ι ↦ ((Real.exp (-Real.sqrt (lambda i - E) * x) * ‖⟪b i, f⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    ext i
    rw [← inner_conj_symm, inner_basis_slabPropagator b lambda E hx,
      cexp_radiationExponent_of_le (hsub i), map_mul, Complex.conj_ofReal]
    have hnorm : starRingEnd ℂ ⟪b i, f⟫_ℂ * ⟪b i, f⟫_ℂ = ((‖⟪b i, f⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc ((Real.exp (-Real.sqrt (lambda i - E) * x) : ℝ) : ℂ) * starRingEnd ℂ ⟪b i, f⟫_ℂ *
            ⟪b i, f⟫_ℂ
        = ((Real.exp (-Real.sqrt (lambda i - E) * x) : ℝ) : ℂ) *
            (starRingEnd ℂ ⟪b i, f⟫_ℂ * ⟪b i, f⟫_ℂ) := by ring
      _ = ((Real.exp (-Real.sqrt (lambda i - E) * x) * ‖⟪b i, f⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
          rw [hnorm]; push_cast; ring
  rw [hterm, ← Complex.ofReal_tsum, Complex.ofReal_re]
  exact tsum_nonneg fun i ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

/-- **Sub-cutoff exact exponential norm decay**: if $E \le \lambda_i$ and $\lambda_{i_0} \le
\lambda_i$ for all $i \in \iota$ around a minimal channel $i_0 \in \iota$, then for every slab
length $x \ge 0$, $\lVert U^+_E(x) \rVert = e^{-\sqrt{\lambda_{i_0} - E}\,x}$. -/
theorem opNorm_slabPropagator_of_subcutoff {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) {lambda : ι → ℝ} {i₀ : ι} {E x : ℝ}
    (hsub : ∀ i, E ≤ lambda i) (hmin : ∀ i, lambda i₀ ≤ lambda i) (hx : 0 ≤ x) :
    ‖slabPropagator b lambda E x‖ = Real.exp (-Real.sqrt (lambda i₀ - E) * x) := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun f ↦ ?_
    rw [slabPropagator_eq_repr_symm, LinearIsometryEquiv.norm_map, ← b.repr.norm_map f]
    calc ‖slabCoordCLM lambda E x (b.repr f)‖
        ≤ ‖((Real.exp (-Real.sqrt (lambda i₀ - E) * x) : ℝ) : ℂ) • b.repr f‖ :=
          lp.norm_mono two_ne_zero fun i ↦ by
            rw [slabCoordCLM_apply_apply, slabMultiplier_of_nonneg lambda E hx,
              lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul,
              norm_exp_radiationExponent_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (Real.exp_pos _)]
            refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
            have hκ : Real.sqrt (lambda i₀ - E) ≤ evanescentRate E (lambda i) := by
              rw [evanescentRate_def, max_eq_left (sub_nonneg.mpr (hsub i))]
              exact Real.sqrt_le_sqrt (sub_le_sub_right (hmin i) E)
            nlinarith
      _ = Real.exp (-Real.sqrt (lambda i₀ - E) * x) * ‖b.repr f‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  · have hnorm_b :
        ‖slabPropagator b lambda E x (b i₀)‖ = Real.exp (-Real.sqrt (lambda i₀ - E) * x) := by
      rw [slabPropagator_basis b lambda E hx i₀, norm_smul, norm_exp_radiationExponent_mul,
        evanescentRate_def, max_eq_left (sub_nonneg.mpr (hsub i₀)), b.orthonormal.1 i₀, mul_one]
    calc Real.exp (-Real.sqrt (lambda i₀ - E) * x)
        = ‖slabPropagator b lambda E x (b i₀)‖ := hnorm_b.symm
      _ ≤ ‖slabPropagator b lambda E x‖ * ‖b i₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖slabPropagator b lambda E x‖ := by rw [b.orthonormal.1 i₀, mul_one]

/-- **Divergence-form Dirichlet waveguide cross-section realization**: for any nonempty bounded open
cross-section $\Omega \subset \mathbb{R}^d$ ($d \ge 1$) equipped with an additive Haar measure
$\mu$ and any divergence-form operator $(a, b, c)$ with essentially bounded jet integrand and
symmetric coercive energy form on $H^1_0(\Omega, \mu)$, there exist a countable real orthonormal
eigenbasis $(e_n)_{n \in \mathbb{N}}$ of $L^2(\Omega, \mu)$ and positive nondecreasing Dirichlet
cutoff thresholds $0 < \lambda_0 \le \lambda_1 \le \cdots \to +\infty$ such that:
1. at every spectral energy $E \in \mathbb{R}$, the open propagating channel set
   $\{n \in \mathbb{N} \mid \lambda_n < E\}$ is finite;
2. below or at the principal Dirichlet cutoff ($E \le \lambda_0$), the open channel set is empty
   and every transverse mode satisfies $\sqrt{\lambda_0 - E} \le \kappa(E, \lambda_n)$. -/
theorem exists_dirichletCrossSection_openChannels_finite_and_evanescent
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hsymm : ∀ u v : W1p0 mu Omega 2,
      energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        energyFormH1 a b c (v : W1p mu Omega 2) (u : W1p mu Omega 2))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty) :
    ∃ (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (mu.restrict Omega))) (lambda : ℕ → ℝ)
      (u : ℕ → W1p0 mu Omega 2),
      0 < lambda 0 ∧
      Monotone lambda ∧
      Tendsto lambda atTop atTop ∧
      lambda 0 = firstDirichletEigenvalue hcoeff hcoercive ∧
      (∀ n, W1p.value (u n : W1p mu Omega 2) = basis n) ∧
      (∀ (n : ℕ) (v : W1p0 mu Omega 2),
        energyFormH1 a b c (u n : W1p mu Omega 2) (v : W1p mu Omega 2) =
          lambda n * ⟪W1p.value (u n : W1p mu Omega 2), W1p.value (v : W1p mu Omega 2)⟫_ℝ) ∧
      (∀ E : ℝ, {n : ℕ | lambda n < E}.Finite) ∧
      (∀ E : ℝ, E ≤ lambda 0 →
        {n : ℕ | lambda n < E} = ∅ ∧
        ∀ n : ℕ, Real.sqrt (lambda 0 - E) ≤ evanescentRate E (lambda n)) := by
  let _ : NormedAddCommGroup (W1p0 mu Omega 2) := W1p0.instNormedAddCommGroup
  let _ : InnerProductSpace ℝ (W1p0 mu Omega 2) := W1p0.instInnerProductSpace
  refine (exists_hilbertBasis_nat_isDirichletEigenvalue_monotone hcoeff hcoercive hOmega hsymm
    hOmega_nonempty).elim fun basis h ↦ h.elim fun lambda h ↦ h.elim fun u h ↦ ?_
  have hmono : Monotone lambda := h.1
  have htend : Tendsto lambda atTop atTop := h.2.1
  have hlam0 : lambda 0 = firstDirichletEigenvalue hcoeff hcoercive := h.2.2.1
  have hpos : 0 < lambda 0 :=
    hlam0 ▸ firstDirichletEigenvalue_pos hcoeff hcoercive hOmega hsymm hOmega_nonempty
  refine ⟨basis, lambda, u, hpos, hmono, htend, hlam0, h.2.2.2.1, h.2.2.2.2.1,
    finite_openChannels_of_tendsto_atTop htend, fun E hE ↦ ⟨?_, fun n ↦ ?_⟩⟩
  · exact eq_empty_iff_forall_notMem.mpr fun n (hn : lambda n < E) ↦
      by linarith [hmono (Nat.zero_le n)]
  · calc Real.sqrt (lambda 0 - E)
        = evanescentRate E (lambda 0) := by rw [evanescentRate_def, max_eq_left (sub_nonneg.mpr hE)]
      _ ≤ evanescentRate E (lambda n) := evanescentRate_mono_right E (hmono (Nat.zero_le n))

end SlabPropagator

end PaperLib.PDE

end
