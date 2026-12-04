module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Complex.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Centrifugal Vortex Stability and Kelvin–Helmholtz Interfacial Dispersion

This module develops two complementary analytical stability mechanisms for concentrated circular
vortices and density-stratified interfacial vortex sheets under standard Lean axioms:

1. **Rayleigh's centrifugal circulation criterion and Taylor–Couette stability**: for circular
   profiles $\Omega : \mathbb{R} \to \mathbb{R}$ with $V(r) = r \Omega(r)$,
   $\Gamma_c(\Omega)(r) = r^2 \Omega(r)$,
   $\omega_{\mathrm{circ}}(\Omega)(r) = 2 \Omega(r) + r \Omega'(r)$,
   and $\Phi_{\mathrm{Ray}}(\Omega)(r) = 2 \Omega(r) \omega_{\mathrm{circ}}(\Omega)(r)$, we prove
   $r^{-3} (\Gamma_c(\Omega)^2)'(r) = \Phi_{\mathrm{Ray}}(\Omega)(r)$, Kelvin's ring-exchange
   energy variation $\Delta E(\Omega; r_1, r_2)$, Rankine and irrotational vortex identities,
   Synge's two-way stability iff for $\Omega_{\mathrm{TC}}(r) = A + B r^{-2}$, and stationary-outer
   instability.
2. **Kelvin–Helmholtz interfacial dispersion and capillary cutoff**: for densities
   $\rho_1, \rho_2 > 0$, velocities $U_1, U_2$, gravity $g$, surface tension $\sigma \ge 0$, and
   wavenumber $k > 0$, we prove quadratic completion around $\bar{U}$, the spectral dichotomy
   between real roots ($\Delta_{\mathrm{KH}} \ge 0$) and a unique unstable mode
   $\nu_+ = k \bar{U} + i \sqrt{-\Delta_{\mathrm{KH}}}$ ($\Delta_{\mathrm{KH}} < 0$), pure
   vortex-sheet ultraviolet growth, Kelvin's minimum wind-speed bound, and high-wavenumber
   capillary cutoff.

## Main declarations

* `PDE.azimuthalVelocity`, `PDE.reducedCirculation`,
  `PDE.circularVorticity`, `PDE.rayleighDiscriminant`,
  `PDE.ringExchangeEnergy`, `PDE.taylorCouetteA`, `PDE.taylorCouetteB`,
  `PDE.taylorCouetteProfile`: circular vortex kinematics, Rayleigh discriminant, Kelvin's
  ring-exchange energy, and cylindrical Couette profile $A + B r^{-2}$.
* `PDE.hasDerivAt_reducedCirculation`, `PDE.hasDerivAt_reducedCirculation_sq`,
  `PDE.inv_cube_mul_deriv_reducedCirculation_sq`, `PDE.ringExchangeEnergy_eq_div`,
  `PDE.ringExchangeEnergy_pos_of_rayleighDiscriminant_pos`,
  `PDE.ringExchangeEnergy_nonneg_of_rayleighDiscriminant_nonneg`,
  `PDE.ringExchangeEnergy_neg_of_rayleighDiscriminant_neg`: Rayleigh circulation-derivative
  identities and mean-value ring-exchange energy barriers.
* `PDE.taylorCouetteProfile_left`, `PDE.taylorCouetteProfile_right`,
  `PDE.circularVorticity_taylorCouetteProfile`,
  `PDE.rayleighDiscriminant_taylorCouetteProfile`,
  `PDE.forall_Icc_rayleighDiscriminant_taylorCouetteProfile_pos_iff`,
  `PDE.rayleighDiscriminant_taylorCouetteProfile_stationary_outer_neg`: Taylor–Couette
  boundary matching, constant vorticity, Synge's stability iff, and stationary-outer instability.
* `PDE.kelvinHelmholtzMeanVel`, `PDE.kelvinHelmholtzDiscriminant`,
  `PDE.SatisfiesKHDispersion`, `PDE.kelvinHelmholtzUnstableRoot`,
  `PDE.capillaryCutoffWavenumber`, `PDE.satisfiesKHDispersion_iff_sq_eq`,
  `PDE.forall_satisfiesKHDispersion_im_eq_zero_iff`,
  `PDE.exists_satisfiesKHDispersion_im_pos_iff`,
  `PDE.existsUnique_satisfiesKHDispersion_im_pos`,
  `PDE.kelvinHelmholtzDiscriminant_vortexSheet_neg`,
  `PDE.forall_pos_kelvinHelmholtzDiscriminant_nonneg_iff`,
  `PDE.exists_capillaryCutoff_kelvinHelmholtzDiscriminant_pos`: Kelvin–Helmholtz dispersion
  quadratic completion, spectral dichotomy, vortex-sheet growth, Kelvin's wind bound, and capillary
  cutoff.
-/

public section

noncomputable section

namespace PDE

open Set Complex

/-! ### Circular vortex profiles, Rayleigh discriminant, and Kelvin ring-exchange energy -/

section CircularVortex

/-- Azimuthal fluid speed $V(r) = r \Omega(r)$ of a circular flow with angular velocity
$\Omega : \mathbb{R} \to \mathbb{R}$ at radius $r \in \mathbb{R}$. -/
def azimuthalVelocity (Ω : ℝ → ℝ) (r : ℝ) : ℝ := r * Ω r

/-- Unfolding formula for the azimuthal speed `azimuthalVelocity`. -/
@[simp, grind =]
theorem azimuthalVelocity_apply (Ω : ℝ → ℝ) (r : ℝ) : azimuthalVelocity Ω r = r * Ω r := by rfl

/-- Reduced circulation (specific angular momentum) $\Gamma_c(\Omega)(r) = r^2 \Omega(r)$ of a
circular flow with angular velocity $\Omega : \mathbb{R} \to \mathbb{R}$ at radius $r$. -/
def reducedCirculation (Ω : ℝ → ℝ) (r : ℝ) : ℝ := r ^ 2 * Ω r

/-- Unfolding formula for the reduced circulation `reducedCirculation`. -/
@[simp, grind =]
theorem reducedCirculation_apply (Ω : ℝ → ℝ) (r : ℝ) : reducedCirculation Ω r = r ^ 2 * Ω r := by
  rfl

/-- Reduced circulation equals radius times azimuthal speed: $\Gamma_c(\Omega)(r) = r V(r)$. -/
theorem reducedCirculation_eq_mul_azimuthalVelocity (Ω : ℝ → ℝ) (r : ℝ) :
    reducedCirculation Ω r = r * azimuthalVelocity Ω r := by
  simp only [reducedCirculation_apply, azimuthalVelocity_apply]; ring

/-- Axial vorticity $\omega_{\mathrm{circ}}(\Omega)(r) = 2 \Omega(r) + r \Omega'(r)$ of a circular
vortex with angular velocity $\Omega : \mathbb{R} \to \mathbb{R}$ at radius $r$. -/
def circularVorticity (Ω : ℝ → ℝ) (r : ℝ) : ℝ := 2 * Ω r + r * deriv Ω r

/-- Unfolding formula for the circular axial vorticity `circularVorticity`. -/
@[simp, grind =] theorem circularVorticity_apply (Ω : ℝ → ℝ) (r : ℝ) :
    circularVorticity Ω r = 2 * Ω r + r * deriv Ω r := by rfl

/-- Rayleigh's epicyclic discriminant
$\Phi_{\mathrm{Ray}}(\Omega)(r) = 2 \Omega(r) \omega_{\mathrm{circ}}(\Omega)(r) =
2 \Omega(r)(2 \Omega(r) + r \Omega'(r))$ governing axisymmetric centrifugal stability. -/
def rayleighDiscriminant (Ω : ℝ → ℝ) (r : ℝ) : ℝ := 2 * Ω r * circularVorticity Ω r

/-- Unfolding formula for Rayleigh's epicyclic discriminant `rayleighDiscriminant`. -/
@[simp, grind =] theorem rayleighDiscriminant_apply (Ω : ℝ → ℝ) (r : ℝ) :
    rayleighDiscriminant Ω r = 2 * Ω r * circularVorticity Ω r := by rfl

/-- Kelvin's specific kinetic energy variation when exchanging two equal-volume fluid rings at
radii $r_1, r_2$ while conserving specific angular momentum $\Gamma_c(\Omega)(r_i)$. -/
def ringExchangeEnergy (Ω : ℝ → ℝ) (r₁ r₂ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (reducedCirculation Ω r₁ ^ 2 / r₂ ^ 2 + reducedCirculation Ω r₂ ^ 2 / r₁ ^ 2) -
    (1 / 2 : ℝ) * (reducedCirculation Ω r₁ ^ 2 / r₁ ^ 2 + reducedCirculation Ω r₂ ^ 2 / r₂ ^ 2)

/-- Unfolding formula for Kelvin's ring-exchange kinetic energy variation `ringExchangeEnergy`. -/
@[simp, grind =] theorem ringExchangeEnergy_apply (Ω : ℝ → ℝ) (r₁ r₂ : ℝ) :
    ringExchangeEnergy Ω r₁ r₂ =
      (1 / 2 : ℝ) * (reducedCirculation Ω r₁ ^ 2 / r₂ ^ 2 + reducedCirculation Ω r₂ ^ 2 / r₁ ^ 2) -
        (1 / 2 : ℝ) * (reducedCirculation Ω r₁ ^ 2 / r₁ ^ 2 +
          reducedCirculation Ω r₂ ^ 2 / r₂ ^ 2) := by rfl

/-- Symmetry of Kelvin's ring-exchange energy under swapping the two ring radii. -/
theorem ringExchangeEnergy_comm (Ω : ℝ → ℝ) (r₁ r₂ : ℝ) :
    ringExchangeEnergy Ω r₁ r₂ = ringExchangeEnergy Ω r₂ r₁ := by
  simp only [ringExchangeEnergy_apply]; ring

/-- Exchanging a fluid ring with itself produces zero kinetic energy variation. -/
theorem ringExchangeEnergy_self (Ω : ℝ → ℝ) (r : ℝ) : ringExchangeEnergy Ω r r = 0 := by
  simp only [ringExchangeEnergy_apply, sub_self]

/-! ### Rankine solid-body core and irrotational line-vortex specializations -/

/-- A solid-body Rankine vortex core $\Omega(r) = \Omega_0$ has uniform axial vorticity
$2 \Omega_0$. -/
theorem circularVorticity_const (Ω₀ r : ℝ) : circularVorticity (fun _ ↦ Ω₀) r = 2 * Ω₀ := by
  simp [circularVorticity_apply]

/-- A solid-body Rankine vortex core $\Omega(r) = \Omega_0$ has nonnegative constant Rayleigh
discriminant $4 \Omega_0^2$, strictly positive whenever $\Omega_0 \neq 0$. -/
theorem rayleighDiscriminant_const (Ω₀ r : ℝ) :
    rayleighDiscriminant (fun _ ↦ Ω₀) r = 4 * Ω₀ ^ 2 := by
  simp only [rayleighDiscriminant_apply, circularVorticity_const]; ring

private lemma hasDerivAt_const_div_sq (γ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ γ / s ^ 2) (-2 * γ / r ^ 3) r := by
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  convert (hasDerivAt_const r γ).fun_div hpow (pow_ne_zero 2 hr) using 1
  field_simp [hr]; ring

/-- An irrotational line vortex $\Omega(r) = \gamma / r^2$ has constant reduced circulation
$\gamma$ away from the axis $r = 0$. -/
theorem reducedCirculation_irrotational {γ r : ℝ} (hr : r ≠ 0) :
    reducedCirculation (fun s ↦ γ / s ^ 2) r = γ := by
  simp only [reducedCirculation_apply]; field_simp [hr]

/-- An irrotational line vortex $\Omega(r) = \gamma / r^2$ has vanishing axial vorticity at every
nonzero radius $r \neq 0$. -/
theorem circularVorticity_irrotational {γ r : ℝ} (hr : r ≠ 0) :
    circularVorticity (fun s ↦ γ / s ^ 2) r = 0 := by
  rw [circularVorticity_apply, (hasDerivAt_const_div_sq γ hr).deriv]
  field_simp [hr]; ring

/-- An irrotational line vortex $\Omega(r) = \gamma / r^2$ is neutrally centrifugally stable
($\Phi_{\mathrm{Ray}} = 0$) at every nonzero radius $r \neq 0$. -/
theorem rayleighDiscriminant_irrotational {γ r : ℝ} (hr : r ≠ 0) :
    rayleighDiscriminant (fun s ↦ γ / s ^ 2) r = 0 := by
  rw [rayleighDiscriminant_apply, circularVorticity_irrotational hr, mul_zero]

/-! ### Rayleigh circulation-derivative identity and ring-exchange energy barriers -/

/-- Pointwise derivative of the reduced circulation: if $\Omega$ is differentiable at $r$, then
$s \mapsto \Gamma_c(\Omega)(s)$ has derivative $r \omega_{\mathrm{circ}}(\Omega)(r)$ at $r$. -/
theorem hasDerivAt_reducedCirculation {Ω : ℝ → ℝ} {r : ℝ} (hΩ : DifferentiableAt ℝ Ω r) :
    HasDerivAt (reducedCirculation Ω) (r * circularVorticity Ω r) r := by
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  have hmul : HasDerivAt (fun s : ℝ ↦ s ^ 2 * Ω s) (2 * r * Ω r + r ^ 2 * deriv Ω r) r :=
    hpow.mul hΩ.hasDerivAt
  rw [show reducedCirculation Ω = fun s ↦ s ^ 2 * Ω s from rfl, circularVorticity_apply]
  convert hmul using 1; ring

/-- Pointwise `deriv` formula for reduced circulation where $\Omega$ is differentiable. -/
theorem deriv_reducedCirculation {Ω : ℝ → ℝ} {r : ℝ} (hΩ : DifferentiableAt ℝ Ω r) :
    deriv (reducedCirculation Ω) r = r * circularVorticity Ω r :=
  (hasDerivAt_reducedCirculation hΩ).deriv

/-- Pointwise Rayleigh identity in `HasDerivAt` form: if $\Omega$ is differentiable at $r$, then
$s \mapsto \Gamma_c(\Omega)(s)^2$ has derivative $r^3 \Phi_{\mathrm{Ray}}(\Omega)(r)$ at $r$. -/
theorem hasDerivAt_reducedCirculation_sq {Ω : ℝ → ℝ} {r : ℝ} (hΩ : DifferentiableAt ℝ Ω r) :
    HasDerivAt (fun s ↦ reducedCirculation Ω s ^ 2) (r ^ 3 * rayleighDiscriminant Ω r) r := by
  have h := hasDerivAt_reducedCirculation hΩ
  have hsq : HasDerivAt (fun s ↦ reducedCirculation Ω s * reducedCirculation Ω s)
      (r * circularVorticity Ω r * reducedCirculation Ω r +
        reducedCirculation Ω r * (r * circularVorticity Ω r)) r := h.mul h
  have hfn : (fun s ↦ reducedCirculation Ω s ^ 2) =
      fun s ↦ reducedCirculation Ω s * reducedCirculation Ω s := funext fun _ ↦ sq _
  rw [hfn, rayleighDiscriminant_apply]
  convert hsq using 1
  rw [reducedCirculation_apply]; ring

/-- Pointwise `deriv` formula for the squared reduced circulation $\Gamma_c(\Omega)^2$. -/
theorem deriv_reducedCirculation_sq {Ω : ℝ → ℝ} {r : ℝ} (hΩ : DifferentiableAt ℝ Ω r) :
    deriv (fun s ↦ reducedCirculation Ω s ^ 2) r = r ^ 3 * rayleighDiscriminant Ω r :=
  (hasDerivAt_reducedCirculation_sq hΩ).deriv

/-- Rayleigh's circulation-derivative identity at any nonzero radius $r \neq 0$ where $\Omega$ is
differentiable: $r^{-3} \frac{d}{dr}(\Gamma_c(\Omega)(r)^2) = \Phi_{\mathrm{Ray}}(\Omega)(r)$. -/
theorem inv_cube_mul_deriv_reducedCirculation_sq {Ω : ℝ → ℝ} {r : ℝ}
    (hΩ : DifferentiableAt ℝ Ω r) (hr : r ≠ 0) :
    1 / r ^ 3 * deriv (fun s ↦ reducedCirculation Ω s ^ 2) r = rayleighDiscriminant Ω r := by
  rw [deriv_reducedCirculation_sq hΩ]; field_simp [hr]

/-- Rayleigh's circulation-derivative identity on $(0, \infty)$ for any profile $\Omega$
differentiable on $(0, \infty)$. -/
theorem inv_cube_mul_deriv_reducedCirculation_sq_of_differentiableOn_Ioi {Ω : ℝ → ℝ}
    (hΩ : DifferentiableOn ℝ Ω (Ioi 0)) {r : ℝ} (hr : 0 < r) :
    1 / r ^ 3 * deriv (fun s ↦ reducedCirculation Ω s ^ 2) r = rayleighDiscriminant Ω r :=
  inv_cube_mul_deriv_reducedCirculation_sq
    ((hΩ r hr).differentiableAt (isOpen_Ioi.mem_nhds hr)) hr.ne'

/-- Factored Kelvin ring-exchange energy for $r_1, r_2 \neq 0$:
$\Delta E(\Omega; r_1, r_2) =
(r_2^2 - r_1^2)(\Gamma_c(\Omega)(r_2)^2 - \Gamma_c(\Omega)(r_1)^2) / (2 r_1^2 r_2^2)$. -/
theorem ringExchangeEnergy_eq_div {Ω : ℝ → ℝ} {r₁ r₂ : ℝ} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) :
    ringExchangeEnergy Ω r₁ r₂ =
      (r₂ ^ 2 - r₁ ^ 2) * (reducedCirculation Ω r₂ ^ 2 - reducedCirculation Ω r₁ ^ 2) /
        (2 * r₁ ^ 2 * r₂ ^ 2) := by
  rw [ringExchangeEnergy_apply]; field_simp [hr₁, hr₂]; ring

private lemma exists_c_ringExchangeEnergy {Ω : ℝ → ℝ} {r₁ r₂ : ℝ}
    (hr : r₁ < r₂) (hcont : ContinuousOn Ω (Icc r₁ r₂))
    (hdiff : DifferentiableOn ℝ Ω (Ioo r₁ r₂)) :
    ∃ c ∈ Ioo r₁ r₂,
      reducedCirculation Ω r₂ ^ 2 - reducedCirculation Ω r₁ ^ 2 =
        (r₂ - r₁) * (c ^ 3 * rayleighDiscriminant Ω c) := by
  let F : ℝ → ℝ := fun s ↦ reducedCirculation Ω s ^ 2
  have hF_cont : ContinuousOn F (Icc r₁ r₂) := ((continuous_pow 2).continuousOn.mul hcont).pow 2
  have hF_deriv : ∀ x ∈ Ioo r₁ r₂, HasDerivAt F (x ^ 3 * rayleighDiscriminant Ω x) x :=
    fun x hx ↦ hasDerivAt_reducedCirculation_sq
      ((hdiff x hx).differentiableAt (isOpen_Ioo.mem_nhds hx))
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F
    (fun x ↦ x ^ 3 * rayleighDiscriminant Ω x) hr hF_cont hF_deriv
  rw [eq_div_iff (sub_ne_zero.2 hr.ne')] at hslope
  exact ⟨c, hc, by linarith⟩

/-- Strict centrifugal energy barrier: if $0 < r_1 < r_2$, $\Omega$ is continuous on $[r_1, r_2]$
and differentiable on $(r_1, r_2)$, and $\Phi_{\mathrm{Ray}}(\Omega) > 0$ on $(r_1, r_2)$, then
$\Delta E(\Omega; r_1, r_2) > 0$. -/
theorem ringExchangeEnergy_pos_of_rayleighDiscriminant_pos {Ω : ℝ → ℝ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hcont : ContinuousOn Ω (Icc r₁ r₂))
    (hdiff : DifferentiableOn ℝ Ω (Ioo r₁ r₂))
    (hΦ : ∀ r ∈ Ioo r₁ r₂, 0 < rayleighDiscriminant Ω r) :
    0 < ringExchangeEnergy Ω r₁ r₂ := by
  have hr₂ : 0 < r₂ := hr₁.trans hr
  obtain ⟨c, hc, hmv⟩ := exists_c_ringExchangeEnergy hr hcont hdiff
  have hΓ : 0 < reducedCirculation Ω r₂ ^ 2 - reducedCirculation Ω r₁ ^ 2 := by
    rw [hmv]; exact mul_pos (sub_pos.2 hr) (mul_pos (pow_pos (hr₁.trans hc.1) 3) (hΦ c hc))
  rw [ringExchangeEnergy_eq_div hr₁.ne' hr₂.ne']
  exact div_pos (mul_pos (by nlinarith) hΓ) (by positivity)

/-- Nonnegative centrifugal energy barrier: if $0 < r_1 < r_2$, $\Omega$ is continuous on
$[r_1, r_2]$ and differentiable on $(r_1, r_2)$, and $\Phi_{\mathrm{Ray}}(\Omega) \ge 0$ on
$(r_1, r_2)$, then $\Delta E(\Omega; r_1, r_2) \ge 0$. -/
theorem ringExchangeEnergy_nonneg_of_rayleighDiscriminant_nonneg {Ω : ℝ → ℝ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hcont : ContinuousOn Ω (Icc r₁ r₂))
    (hdiff : DifferentiableOn ℝ Ω (Ioo r₁ r₂))
    (hΦ : ∀ r ∈ Ioo r₁ r₂, 0 ≤ rayleighDiscriminant Ω r) :
    0 ≤ ringExchangeEnergy Ω r₁ r₂ := by
  have hr₂ : 0 < r₂ := hr₁.trans hr
  obtain ⟨c, hc, hmv⟩ := exists_c_ringExchangeEnergy hr hcont hdiff
  have hΓ : 0 ≤ reducedCirculation Ω r₂ ^ 2 - reducedCirculation Ω r₁ ^ 2 := by
    rw [hmv]; exact mul_nonneg (sub_nonneg.2 hr.le)
      (mul_nonneg (pow_nonneg (hr₁.trans hc.1).le 3) (hΦ c hc))
  rw [ringExchangeEnergy_eq_div hr₁.ne' hr₂.ne']
  exact div_nonneg (mul_nonneg (by nlinarith) hΓ) (by positivity)

/-- Centrifugal energy release: if $0 < r_1 < r_2$, $\Omega$ is continuous on $[r_1, r_2]$ and
differentiable on $(r_1, r_2)$, and $\Phi_{\mathrm{Ray}}(\Omega) < 0$ on $(r_1, r_2)$, then
$\Delta E(\Omega; r_1, r_2) < 0$. -/
theorem ringExchangeEnergy_neg_of_rayleighDiscriminant_neg {Ω : ℝ → ℝ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hcont : ContinuousOn Ω (Icc r₁ r₂))
    (hdiff : DifferentiableOn ℝ Ω (Ioo r₁ r₂))
    (hΦ : ∀ r ∈ Ioo r₁ r₂, rayleighDiscriminant Ω r < 0) :
    ringExchangeEnergy Ω r₁ r₂ < 0 := by
  have hr₂ : 0 < r₂ := hr₁.trans hr
  obtain ⟨c, hc, hmv⟩ := exists_c_ringExchangeEnergy hr hcont hdiff
  have hΓ : reducedCirculation Ω r₂ ^ 2 - reducedCirculation Ω r₁ ^ 2 < 0 := by
    rw [hmv]; exact mul_neg_of_pos_of_neg (sub_pos.2 hr)
      (mul_neg_of_pos_of_neg (pow_pos (hr₁.trans hc.1) 3) (hΦ c hc))
  rw [ringExchangeEnergy_eq_div hr₁.ne' hr₂.ne']
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by nlinarith) hΓ) (by positivity)

/-- Strict centrifugal energy barrier for profiles $\Omega$ differentiable on $(0, \infty)$. -/
theorem ringExchangeEnergy_pos_of_differentiableOn_Ioi {Ω : ℝ → ℝ} {r₁ r₂ : ℝ}
    (hΩ : DifferentiableOn ℝ Ω (Ioi 0)) (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (hΦ : ∀ r ∈ Ioo r₁ r₂, 0 < rayleighDiscriminant Ω r) :
    0 < ringExchangeEnergy Ω r₁ r₂ :=
  ringExchangeEnergy_pos_of_rayleighDiscriminant_pos hr₁ hr
    (hΩ.continuousOn.mono fun _ hx ↦ hr₁.trans_le hx.1) (hΩ.mono fun _ hx ↦ hr₁.trans hx.1) hΦ

/-- Nonnegative centrifugal energy barrier on $(0, \infty)$ for $\Omega$ differentiable on
$(0, \infty)$. -/
theorem ringExchangeEnergy_nonneg_of_differentiableOn_Ioi {Ω : ℝ → ℝ} {r₁ r₂ : ℝ}
    (hΩ : DifferentiableOn ℝ Ω (Ioi 0)) (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (hΦ : ∀ r ∈ Ioo r₁ r₂, 0 ≤ rayleighDiscriminant Ω r) :
    0 ≤ ringExchangeEnergy Ω r₁ r₂ :=
  ringExchangeEnergy_nonneg_of_rayleighDiscriminant_nonneg hr₁ hr
    (hΩ.continuousOn.mono fun _ hx ↦ hr₁.trans_le hx.1) (hΩ.mono fun _ hx ↦ hr₁.trans hx.1) hΦ

/-- Centrifugal energy release on $(0, \infty)$ for $\Omega$ differentiable on $(0, \infty)$. -/
theorem ringExchangeEnergy_neg_of_differentiableOn_Ioi {Ω : ℝ → ℝ} {r₁ r₂ : ℝ}
    (hΩ : DifferentiableOn ℝ Ω (Ioi 0)) (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (hΦ : ∀ r ∈ Ioo r₁ r₂, rayleighDiscriminant Ω r < 0) :
    ringExchangeEnergy Ω r₁ r₂ < 0 :=
  ringExchangeEnergy_neg_of_rayleighDiscriminant_neg hr₁ hr
    (hΩ.continuousOn.mono fun _ hx ↦ hr₁.trans_le hx.1) (hΩ.mono fun _ hx ↦ hr₁.trans hx.1) hΦ

/-! ### Taylor–Couette cylindrical flow and Synge's stability criterion -/

/-- Solid-body rotation coefficient $A = \frac{\Omega_2 R_2^2 - \Omega_1 R_1^2}{R_2^2 - R_1^2}$ of
the cylindrical Taylor–Couette flow between concentric cylinders at radii $R_1$ and $R_2$. -/
def taylorCouetteA (R₁ R₂ Ω₁ Ω₂ : ℝ) : ℝ :=
  (Ω₂ * R₂ ^ 2 - Ω₁ * R₁ ^ 2) / (R₂ ^ 2 - R₁ ^ 2)

/-- Unfolding formula for the Taylor–Couette solid-body rotation coefficient `taylorCouetteA`. -/
@[simp, grind =] theorem taylorCouetteA_apply (R₁ R₂ Ω₁ Ω₂ : ℝ) :
    taylorCouetteA R₁ R₂ Ω₁ Ω₂ = (Ω₂ * R₂ ^ 2 - Ω₁ * R₁ ^ 2) / (R₂ ^ 2 - R₁ ^ 2) := by rfl

/-- Irrotational line-vortex coefficient
$B = \frac{(\Omega_1 - \Omega_2) R_1^2 R_2^2}{R_2^2 - R_1^2}$ of the cylindrical Taylor–Couette
flow between concentric cylinders at radii $R_1$ and $R_2$. -/
def taylorCouetteB (R₁ R₂ Ω₁ Ω₂ : ℝ) : ℝ :=
  (Ω₁ - Ω₂) * R₁ ^ 2 * R₂ ^ 2 / (R₂ ^ 2 - R₁ ^ 2)

/-- Unfolding formula for the Taylor–Couette line-vortex coefficient `taylorCouetteB`. -/
@[simp, grind =] theorem taylorCouetteB_apply (R₁ R₂ Ω₁ Ω₂ : ℝ) :
    taylorCouetteB R₁ R₂ Ω₁ Ω₂ = (Ω₁ - Ω₂) * R₁ ^ 2 * R₂ ^ 2 / (R₂ ^ 2 - R₁ ^ 2) := by rfl

/-- Cylindrical Taylor–Couette angular-velocity profile $\Omega_{\mathrm{TC}}(r) = A + B r^{-2}$
matching inner and outer angular velocities $\Omega_1$ and $\Omega_2$ at radii $R_1$ and $R_2$. -/
def taylorCouetteProfile (R₁ R₂ Ω₁ Ω₂ r : ℝ) : ℝ :=
  taylorCouetteA R₁ R₂ Ω₁ Ω₂ + taylorCouetteB R₁ R₂ Ω₁ Ω₂ / r ^ 2

/-- Unfolding formula for the cylindrical Taylor–Couette profile `taylorCouetteProfile`. -/
@[simp, grind =] theorem taylorCouetteProfile_apply (R₁ R₂ Ω₁ Ω₂ r : ℝ) :
    taylorCouetteProfile R₁ R₂ Ω₁ Ω₂ r =
      taylorCouetteA R₁ R₂ Ω₁ Ω₂ + taylorCouetteB R₁ R₂ Ω₁ Ω₂ / r ^ 2 := by rfl

/-- Exact inner-cylinder boundary matching $\Omega_{\mathrm{TC}}(R_1) = \Omega_1$ for
$0 < R_1 < R_2$. -/
theorem taylorCouetteProfile_left {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂) (Ω₁ Ω₂ : ℝ) :
    taylorCouetteProfile R₁ R₂ Ω₁ Ω₂ R₁ = Ω₁ := by
  have hdiff : R₂ ^ 2 - R₁ ^ 2 ≠ 0 := (by nlinarith : 0 < R₂ ^ 2 - R₁ ^ 2).ne'
  simp only [taylorCouetteProfile_apply, taylorCouetteA_apply, taylorCouetteB_apply]
  field_simp [hR₁.ne', hdiff]; ring

/-- Exact outer-cylinder boundary matching $\Omega_{\mathrm{TC}}(R_2) = \Omega_2$ for
$0 < R_1 < R_2$. -/
theorem taylorCouetteProfile_right {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂) (Ω₁ Ω₂ : ℝ) :
    taylorCouetteProfile R₁ R₂ Ω₁ Ω₂ R₂ = Ω₂ := by
  have hR₂ : 0 < R₂ := hR₁.trans hR
  have hdiff : R₂ ^ 2 - R₁ ^ 2 ≠ 0 := (by nlinarith : 0 < R₂ ^ 2 - R₁ ^ 2).ne'
  simp only [taylorCouetteProfile_apply, taylorCouetteA_apply, taylorCouetteB_apply]
  field_simp [hR₂.ne', hdiff]; ring

/-- Pointwise radial derivative $\Omega_{\mathrm{TC}}'(r) = -2 B r^{-3}$ at any nonzero radius
$r \neq 0$. -/
theorem hasDerivAt_taylorCouetteProfile (R₁ R₂ Ω₁ Ω₂ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (taylorCouetteProfile R₁ R₂ Ω₁ Ω₂) (-2 * taylorCouetteB R₁ R₂ Ω₁ Ω₂ / r ^ 3) r := by
  have hadd := (hasDerivAt_const r (taylorCouetteA R₁ R₂ Ω₁ Ω₂)).fun_add
    (hasDerivAt_const_div_sq (taylorCouetteB R₁ R₂ Ω₁ Ω₂) hr)
  rw [show taylorCouetteProfile R₁ R₂ Ω₁ Ω₂ =
      fun s ↦ taylorCouetteA R₁ R₂ Ω₁ Ω₂ + taylorCouetteB R₁ R₂ Ω₁ Ω₂ / s ^ 2 from rfl]
  convert hadd using 1; ring

/-- Differentiability of the Taylor–Couette angular-velocity profile on $(0, \infty)$. -/
theorem differentiableOn_taylorCouetteProfile_Ioi (R₁ R₂ Ω₁ Ω₂ : ℝ) :
    DifferentiableOn ℝ (taylorCouetteProfile R₁ R₂ Ω₁ Ω₂) (Ioi 0) :=
  fun _ hr ↦
    (hasDerivAt_taylorCouetteProfile R₁ R₂ Ω₁ Ω₂ hr.ne').differentiableAt.differentiableWithinAt

/-- Constant axial vorticity $\omega_{\mathrm{circ}}(\Omega_{\mathrm{TC}})(r) = 2 A$ across all
nonzero radii $r \neq 0$. -/
theorem circularVorticity_taylorCouetteProfile (R₁ R₂ Ω₁ Ω₂ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    circularVorticity (taylorCouetteProfile R₁ R₂ Ω₁ Ω₂) r = 2 * taylorCouetteA R₁ R₂ Ω₁ Ω₂ := by
  rw [circularVorticity_apply, (hasDerivAt_taylorCouetteProfile R₁ R₂ Ω₁ Ω₂ hr).deriv,
    taylorCouetteProfile_apply]
  field_simp [hr]; ring

/-- Explicit Rayleigh discriminant
$\Phi_{\mathrm{Ray}}(\Omega_{\mathrm{TC}})(r) = 4 A (A + B r^{-2})$ for every nonzero radius
$r \neq 0$. -/
theorem rayleighDiscriminant_taylorCouetteProfile (R₁ R₂ Ω₁ Ω₂ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    rayleighDiscriminant (taylorCouetteProfile R₁ R₂ Ω₁ Ω₂) r =
      4 * taylorCouetteA R₁ R₂ Ω₁ Ω₂ *
        (taylorCouetteA R₁ R₂ Ω₁ Ω₂ + taylorCouetteB R₁ R₂ Ω₁ Ω₂ / r ^ 2) := by
  rw [rayleighDiscriminant_apply, circularVorticity_taylorCouetteProfile R₁ R₂ Ω₁ Ω₂ hr,
    taylorCouetteProfile_apply]; ring

/-- Synge's two-way centrifugal stability criterion: for $0 < R_1 < R_2$,
$\Phi_{\mathrm{Ray}}(\Omega_{\mathrm{TC}})(r) > 0$ for all $r \in [R_1, R_2]$ iff
$(\Omega_2 R_2^2 - \Omega_1 R_1^2) \Omega_1 > 0$ and
$(\Omega_2 R_2^2 - \Omega_1 R_1^2) \Omega_2 > 0$. -/
theorem forall_Icc_rayleighDiscriminant_taylorCouetteProfile_pos_iff {R₁ R₂ Ω₁ Ω₂ : ℝ}
    (hR₁ : 0 < R₁) (hR : R₁ < R₂) :
    (∀ r ∈ Icc R₁ R₂, 0 < rayleighDiscriminant (taylorCouetteProfile R₁ R₂ Ω₁ Ω₂) r) ↔
      0 < (Ω₂ * R₂ ^ 2 - Ω₁ * R₁ ^ 2) * Ω₁ ∧ 0 < (Ω₂ * R₂ ^ 2 - Ω₁ * R₁ ^ 2) * Ω₂ := by
  have hR₂ : 0 < R₂ := hR₁.trans hR
  have hdiff : 0 < R₂ ^ 2 - R₁ ^ 2 := by nlinarith
  have hleft := taylorCouetteProfile_left hR₁ hR Ω₁ Ω₂
  have hright := taylorCouetteProfile_right hR₁ hR Ω₁ Ω₂
  constructor
  · intro h
    have h1 := h R₁ ⟨le_rfl, hR.le⟩
    have h2 := h R₂ ⟨hR.le, le_rfl⟩
    rw [rayleighDiscriminant_taylorCouetteProfile R₁ R₂ Ω₁ Ω₂ hR₁.ne',
      ← taylorCouetteProfile_apply, hleft, taylorCouetteA_apply] at h1
    rw [rayleighDiscriminant_taylorCouetteProfile R₁ R₂ Ω₁ Ω₂ hR₂.ne',
      ← taylorCouetteProfile_apply, hright, taylorCouetteA_apply] at h2
    have h1' : 0 < 4 * ((Ω₂ * R₂ ^ 2 - Ω₁ * R₁ ^ 2) * Ω₁) / (R₂ ^ 2 - R₁ ^ 2) := by
      convert h1 using 1; ring
    have h2' : 0 < 4 * ((Ω₂ * R₂ ^ 2 - Ω₁ * R₁ ^ 2) * Ω₂) / (R₂ ^ 2 - R₁ ^ 2) := by
      convert h2 using 1; ring
    rw [div_pos_iff_of_pos_right hdiff] at h1' h2'
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩ r ⟨hr₁, hr₂⟩
    have hr_pos : 0 < r := hR₁.trans_le hr₁
    rw [rayleighDiscriminant_taylorCouetteProfile R₁ R₂ Ω₁ Ω₂ hr_pos.ne',
      ← taylorCouetteProfile_apply]
    have hr_sq_ge : R₁ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hR₁.le hr₁ 2
    have hr_sq_le : r ^ 2 ≤ R₂ ^ 2 := pow_le_pow_left₀ hr_pos.le hr₂ 2
    have hden : 0 < 1 / R₁ ^ 2 - 1 / R₂ ^ 2 :=
      sub_pos.2 (one_div_lt_one_div_of_lt (pow_pos hR₁ 2) (by nlinarith))
    let θ : ℝ := (1 / r ^ 2 - 1 / R₂ ^ 2) / (1 / R₁ ^ 2 - 1 / R₂ ^ 2)
    have hθ0 : 0 ≤ θ := div_nonneg
      (sub_nonneg.2 (one_div_le_one_div_of_le (pow_pos hr_pos 2) hr_sq_le)) hden.le
    have hθ1 : θ ≤ 1 := (div_le_one hden).2
      (sub_le_sub_right (one_div_le_one_div_of_le (pow_pos hR₁ 2) hr_sq_ge) _)
    have hθeq : 1 / r ^ 2 = θ * (1 / R₁ ^ 2) + (1 - θ) * (1 / R₂ ^ 2) := by
      dsimp only [θ]; field_simp [hden.ne']; ring
    have hconv : taylorCouetteProfile R₁ R₂ Ω₁ Ω₂ r = θ * Ω₁ + (1 - θ) * Ω₂ := by
      have haff : taylorCouetteProfile R₁ R₂ Ω₁ Ω₂ r =
          θ * taylorCouetteProfile R₁ R₂ Ω₁ Ω₂ R₁ +
            (1 - θ) * taylorCouetteProfile R₁ R₂ Ω₁ Ω₂ R₂ := by
        simp only [taylorCouetteProfile_apply]
        linear_combination taylorCouetteB R₁ R₂ Ω₁ Ω₂ * hθeq
      rw [haff, hleft, hright]
    have hlin : 4 * taylorCouetteA R₁ R₂ Ω₁ Ω₂ * taylorCouetteProfile R₁ R₂ Ω₁ Ω₂ r =
        (θ * (4 * ((Ω₂ * R₂ ^ 2 - Ω₁ * R₁ ^ 2) * Ω₁)) +
          (1 - θ) * (4 * ((Ω₂ * R₂ ^ 2 - Ω₁ * R₁ ^ 2) * Ω₂))) / (R₂ ^ 2 - R₁ ^ 2) := by
      rw [hconv, taylorCouetteA_apply]; ring
    rw [hlin]
    refine div_pos ?_ hdiff
    by_cases hθ_pos : 0 < θ
    · have ht1 : 0 < θ * (4 * ((Ω₂ * R₂ ^ 2 - Ω₁ * R₁ ^ 2) * Ω₁)) := mul_pos hθ_pos (by linarith)
      have ht2 : 0 ≤ (1 - θ) * (4 * ((Ω₂ * R₂ ^ 2 - Ω₁ * R₁ ^ 2) * Ω₂)) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    · rw [le_antisymm (not_lt.1 hθ_pos) hθ0]; linarith

/-- Co-rotating Rayleigh–Synge criterion: when both cylinders rotate in the positive direction
($\Omega_1 > 0, \Omega_2 > 0$) with $0 < R_1 < R_2$, strict centrifugal stability on $[R_1, R_2]$
holds if and only if $\Omega_1 R_1^2 < \Omega_2 R_2^2$. -/
theorem forall_Icc_rayleighDiscriminant_taylorCouetteProfile_pos_iff_of_pos {R₁ R₂ Ω₁ Ω₂ : ℝ}
    (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hΩ₁ : 0 < Ω₁) (hΩ₂ : 0 < Ω₂) :
    (∀ r ∈ Icc R₁ R₂, 0 < rayleighDiscriminant (taylorCouetteProfile R₁ R₂ Ω₁ Ω₂) r) ↔
      Ω₁ * R₁ ^ 2 < Ω₂ * R₂ ^ 2 := by
  rw [forall_Icc_rayleighDiscriminant_taylorCouetteProfile_pos_iff hR₁ hR]
  refine ⟨fun ⟨h1, _⟩ ↦ by linarith [pos_of_mul_pos_left h1 hΩ₁.le], fun hlt ↦ ?_⟩
  exact ⟨mul_pos (sub_pos.2 hlt) hΩ₁, mul_pos (sub_pos.2 hlt) hΩ₂⟩

/-- Stationary outer cylinder centrifugal instability: when $\Omega_2 = 0$, $\Omega_1 \neq 0$, and
$0 < R_1 < R_2$, the Rayleigh discriminant of $\Omega_{\mathrm{TC}}$ is strictly negative across
every radius $r \in [R_1, R_2)$. -/
theorem rayleighDiscriminant_taylorCouetteProfile_stationary_outer_neg {R₁ R₂ Ω₁ r : ℝ}
    (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hΩ₁ : Ω₁ ≠ 0) (hr : r ∈ Ico R₁ R₂) :
    rayleighDiscriminant (taylorCouetteProfile R₁ R₂ Ω₁ 0) r < 0 := by
  have hr_pos : 0 < r := hR₁.trans_le hr.1
  have hdiff : 0 < R₂ ^ 2 - R₁ ^ 2 := by nlinarith
  have hr_lt : r ^ 2 < R₂ ^ 2 := pow_lt_pow_left₀ hr.2 hr_pos.le two_ne_zero
  rw [rayleighDiscriminant_taylorCouetteProfile R₁ R₂ Ω₁ 0 hr_pos.ne']
  have hform : 4 * taylorCouetteA R₁ R₂ Ω₁ 0 *
      (taylorCouetteA R₁ R₂ Ω₁ 0 + taylorCouetteB R₁ R₂ Ω₁ 0 / r ^ 2) =
      -(4 * Ω₁ ^ 2 * R₁ ^ 4 * (R₂ ^ 2 - r ^ 2)) / (r ^ 2 * (R₂ ^ 2 - R₁ ^ 2) ^ 2) := by
    simp only [taylorCouetteA_apply, taylorCouetteB_apply]
    field_simp [hr_pos.ne', hdiff.ne']; ring
  rw [hform]
  have hnum_pos : 0 < 4 * Ω₁ ^ 2 * R₁ ^ 4 * (R₂ ^ 2 - r ^ 2) :=
    mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hΩ₁)) (pow_pos hR₁ 4))
      (sub_pos.2 hr_lt)
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hnum_pos)
    (mul_pos (pow_pos hr_pos 2) (pow_pos hdiff 2))

/-- Stationary outer cylinder ring-exchange instability: exchanging fluid rings between the inner
and outer cylinders when $\Omega_2 = 0$ and $\Omega_1 \neq 0$ strictly releases kinetic energy. -/
theorem ringExchangeEnergy_taylorCouetteProfile_stationary_outer_neg {R₁ R₂ Ω₁ : ℝ}
    (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hΩ₁ : Ω₁ ≠ 0) :
    ringExchangeEnergy (taylorCouetteProfile R₁ R₂ Ω₁ 0) R₁ R₂ < 0 :=
  ringExchangeEnergy_neg_of_differentiableOn_Ioi
    (differentiableOn_taylorCouetteProfile_Ioi R₁ R₂ Ω₁ 0) hR₁ hR
    fun _ hr ↦ rayleighDiscriminant_taylorCouetteProfile_stationary_outer_neg hR₁ hR hΩ₁
      ⟨hr.1.le, hr.2⟩

end CircularVortex

/-! ### Kelvin–Helmholtz interfacial dispersion, spectral dichotomy, and capillary cutoff -/

section KelvinHelmholtz

/-- Density-weighted mean tangential speed
$\bar{U} = \frac{\rho_1 U_1 + \rho_2 U_2}{\rho_1 + \rho_2}$ across a Kelvin–Helmholtz interface. -/
def kelvinHelmholtzMeanVel (ρ₁ ρ₂ U₁ U₂ : ℝ) : ℝ := (ρ₁ * U₁ + ρ₂ * U₂) / (ρ₁ + ρ₂)

/-- Unfolding formula for the density-weighted mean tangential speed `kelvinHelmholtzMeanVel`. -/
@[simp, grind =] theorem kelvinHelmholtzMeanVel_apply (ρ₁ ρ₂ U₁ U₂ : ℝ) :
    kelvinHelmholtzMeanVel ρ₁ ρ₂ U₁ U₂ = (ρ₁ * U₁ + ρ₂ * U₂) / (ρ₁ + ρ₂) := by rfl

/-- Kelvin–Helmholtz frequency discriminant
$\Delta_{\mathrm{KH}} = \frac{g(\rho_1 - \rho_2) k + \sigma k^3}{\rho_1 + \rho_2} -
\frac{\rho_1 \rho_2 (U_1 - U_2)^2 k^2}{(\rho_1 + \rho_2)^2}$ for modes $e^{i(k x - \nu t)}$. -/
def kelvinHelmholtzDiscriminant (ρ₁ ρ₂ U₁ U₂ g σ k : ℝ) : ℝ :=
  (g * (ρ₁ - ρ₂) * k + σ * k ^ 3) / (ρ₁ + ρ₂) -
    ρ₁ * ρ₂ * (U₁ - U₂) ^ 2 * k ^ 2 / (ρ₁ + ρ₂) ^ 2

/-- Unfolding formula for the Kelvin–Helmholtz discriminant `kelvinHelmholtzDiscriminant`. -/
@[simp, grind =] theorem kelvinHelmholtzDiscriminant_apply (ρ₁ ρ₂ U₁ U₂ g σ k : ℝ) :
    kelvinHelmholtzDiscriminant ρ₁ ρ₂ U₁ U₂ g σ k =
      (g * (ρ₁ - ρ₂) * k + σ * k ^ 3) / (ρ₁ + ρ₂) -
        ρ₁ * ρ₂ * (U₁ - U₂) ^ 2 * k ^ 2 / (ρ₁ + ρ₂) ^ 2 := by rfl

/-- A complex frequency $\nu \in \mathbb{C}$ satisfies the two-fluid Kelvin–Helmholtz interfacial
dispersion relation if
$\rho_1 (\nu - k U_1)^2 + \rho_2 (\nu - k U_2)^2 = (g(\rho_1 - \rho_2) + \sigma k^2) k$. -/
def SatisfiesKHDispersion (ρ₁ ρ₂ U₁ U₂ g σ k : ℝ) (ν : ℂ) : Prop :=
  (ρ₁ : ℂ) * (ν - (k : ℂ) * (U₁ : ℂ)) ^ 2 + (ρ₂ : ℂ) * (ν - (k : ℂ) * (U₂ : ℂ)) ^ 2 =
    (((g * (ρ₁ - ρ₂) + σ * k ^ 2) * k : ℝ) : ℂ)

/-- Characterization of the Kelvin–Helmholtz interfacial dispersion predicate
`SatisfiesKHDispersion`. -/
@[simp, grind =] theorem satisfiesKHDispersion_iff {ρ₁ ρ₂ U₁ U₂ g σ k : ℝ} {ν : ℂ} :
    SatisfiesKHDispersion ρ₁ ρ₂ U₁ U₂ g σ k ν ↔
      (ρ₁ : ℂ) * (ν - (k : ℂ) * (U₁ : ℂ)) ^ 2 + (ρ₂ : ℂ) * (ν - (k : ℂ) * (U₂ : ℂ)) ^ 2 =
        (((g * (ρ₁ - ρ₂) + σ * k ^ 2) * k : ℝ) : ℂ) := Iff.rfl

/-- Exact quadratic completion of the Kelvin–Helmholtz dispersion relation around the
density-weighted Doppler shift $k \bar{U}$ whenever $\rho_1 + \rho_2 \neq 0$. -/
theorem satisfiesKHDispersion_iff_sq_eq_of_add_ne_zero {ρ₁ ρ₂ U₁ U₂ g σ k : ℝ}
    (hρ : ρ₁ + ρ₂ ≠ 0) (ν : ℂ) :
    SatisfiesKHDispersion ρ₁ ρ₂ U₁ U₂ g σ k ν ↔
      (ν - (k : ℂ) * (kelvinHelmholtzMeanVel ρ₁ ρ₂ U₁ U₂ : ℂ)) ^ 2 =
        (kelvinHelmholtzDiscriminant ρ₁ ρ₂ U₁ U₂ g σ k : ℂ) := by
  have hρC : (ρ₁ : ℂ) + (ρ₂ : ℂ) ≠ 0 := by exact_mod_cast hρ
  rw [satisfiesKHDispersion_iff, kelvinHelmholtzMeanVel_apply, kelvinHelmholtzDiscriminant_apply]
  push_cast
  have key : ((ρ₁ : ℂ) + (ρ₂ : ℂ)) *
        ((ρ₁ : ℂ) * (ν - (k : ℂ) * (U₁ : ℂ)) ^ 2 + (ρ₂ : ℂ) * (ν - (k : ℂ) * (U₂ : ℂ)) ^ 2) =
      ((ρ₁ : ℂ) + (ρ₂ : ℂ)) ^ 2 *
        (ν - (k : ℂ) * (((ρ₁ : ℂ) * (U₁ : ℂ) + (ρ₂ : ℂ) * (U₂ : ℂ)) / ((ρ₁ : ℂ) + (ρ₂ : ℂ)))) ^ 2 +
      (ρ₁ : ℂ) * (ρ₂ : ℂ) * ((U₁ : ℂ) - (U₂ : ℂ)) ^ 2 * (k : ℂ) ^ 2 := by
    field_simp [hρC]; ring
  constructor <;> intro h
  · apply mul_left_cancel₀ (pow_ne_zero 2 hρC)
    have key' := eq_sub_of_add_eq key.symm
    rw [key', h]; field_simp [hρC]
  · apply mul_left_cancel₀ hρC
    rw [key, h]; field_simp [hρC]; ring

/-- Exact quadratic completion of the Kelvin–Helmholtz dispersion relation for positive fluid
densities $\rho_1, \rho_2 > 0$:
$\nu$ satisfies the dispersion relation iff $(\nu - k \bar{U})^2 = \Delta_{\mathrm{KH}}$. -/
theorem satisfiesKHDispersion_iff_sq_eq {ρ₁ ρ₂ U₁ U₂ g σ k : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (ν : ℂ) :
    SatisfiesKHDispersion ρ₁ ρ₂ U₁ U₂ g σ k ν ↔
      (ν - (k : ℂ) * (kelvinHelmholtzMeanVel ρ₁ ρ₂ U₁ U₂ : ℂ)) ^ 2 =
        (kelvinHelmholtzDiscriminant ρ₁ ρ₂ U₁ U₂ g σ k : ℂ) :=
  satisfiesKHDispersion_iff_sq_eq_of_add_ne_zero (by linarith) ν

private lemma complex_sq_eq_ofReal_iff (w : ℂ) (Δ : ℝ) :
    w ^ 2 = (Δ : ℂ) ↔ w.re ^ 2 - w.im ^ 2 = Δ ∧ w.re * w.im = 0 := by
  rw [Complex.ext_iff]
  simp only [sq, mul_re, mul_im, ofReal_re, ofReal_im]
  exact ⟨fun ⟨hre, him⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨hre, him⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Spectral reality criterion: for $\rho_1, \rho_2 > 0$, every complex root $\nu$ of the
Kelvin–Helmholtz dispersion relation is real ($\mathrm{Im}(\nu) = 0$) if and only if
$\Delta_{\mathrm{KH}}(\rho_1, \rho_2, U_1, U_2, g, \sigma; k) \ge 0$. -/
theorem forall_satisfiesKHDispersion_im_eq_zero_iff {ρ₁ ρ₂ U₁ U₂ g σ k : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    (∀ ν : ℂ, SatisfiesKHDispersion ρ₁ ρ₂ U₁ U₂ g σ k ν → ν.im = 0) ↔
      0 ≤ kelvinHelmholtzDiscriminant ρ₁ ρ₂ U₁ U₂ g σ k := by
  let Ubar := kelvinHelmholtzMeanVel ρ₁ ρ₂ U₁ U₂
  let Δ := kelvinHelmholtzDiscriminant ρ₁ ρ₂ U₁ U₂ g σ k
  constructor
  · intro hall
    by_contra hneg
    push Not at hneg
    let ν₀ : ℂ := (k * Ubar : ℝ) + Complex.I * (Real.sqrt (-Δ) : ℝ)
    have hsub : ν₀ - (k : ℂ) * (Ubar : ℂ) = Complex.I * (Real.sqrt (-Δ) : ℝ) := by
      dsimp only [ν₀]; push_cast; ring
    have hsat : SatisfiesKHDispersion ρ₁ ρ₂ U₁ U₂ g σ k ν₀ := by
      rw [satisfiesKHDispersion_iff_sq_eq hρ₁ hρ₂, hsub, mul_pow, Complex.I_sq,
        ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
      push_cast; ring
    have him := hall ν₀ hsat
    have him_val : ν₀.im = Real.sqrt (-Δ) := by
      simp only [ν₀, add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re]; ring
    linarith [Real.sqrt_pos.2 (neg_pos.2 hneg)]
  · intro hΔ ν hsat
    rw [satisfiesKHDispersion_iff_sq_eq hρ₁ hρ₂] at hsat
    obtain ⟨hre, him_mul⟩ := (complex_sq_eq_ofReal_iff _ _).1 hsat
    have him_sub : (ν - (k : ℂ) * (Ubar : ℂ)).im = ν.im := by
      rw [← Complex.ofReal_mul, Complex.sub_im, Complex.ofReal_im, sub_zero]
    rcases mul_eq_zero.1 him_mul with hre0 | him0
    · rw [hre0, zero_pow two_ne_zero, zero_sub, him_sub] at hre
      exact sq_eq_zero_iff.1 (le_antisymm (by linarith) (sq_nonneg _))
    · rwa [him_sub] at him0

/-- Existence of real neutral Kelvin–Helmholtz modes when $\Delta_{\mathrm{KH}} \ge 0$ and
$\rho_1, \rho_2 > 0$. -/
theorem exists_real_satisfiesKHDispersion_of_discriminant_nonneg {ρ₁ ρ₂ U₁ U₂ g σ k : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hΔ : 0 ≤ kelvinHelmholtzDiscriminant ρ₁ ρ₂ U₁ U₂ g σ k) :
    ∃ ω : ℝ, SatisfiesKHDispersion ρ₁ ρ₂ U₁ U₂ g σ k (ω : ℂ) := by
  refine ⟨k * kelvinHelmholtzMeanVel ρ₁ ρ₂ U₁ U₂ +
    Real.sqrt (kelvinHelmholtzDiscriminant ρ₁ ρ₂ U₁ U₂ g σ k), ?_⟩
  rw [satisfiesKHDispersion_iff_sq_eq hρ₁ hρ₂]
  have hsub :
      (((k * kelvinHelmholtzMeanVel ρ₁ ρ₂ U₁ U₂ +
          Real.sqrt (kelvinHelmholtzDiscriminant ρ₁ ρ₂ U₁ U₂ g σ k) : ℝ) : ℂ) -
        (k : ℂ) * (kelvinHelmholtzMeanVel ρ₁ ρ₂ U₁ U₂ : ℂ)) =
      (Real.sqrt (kelvinHelmholtzDiscriminant ρ₁ ρ₂ U₁ U₂ g σ k) : ℂ) := by push_cast; ring
  rw [hsub, ← Complex.ofReal_pow, Real.sq_sqrt hΔ]

/-- Explicit unstable Kelvin–Helmholtz complex frequency
$\nu_+ = k \bar{U} + i \sqrt{-\Delta_{\mathrm{KH}}}$. -/
def kelvinHelmholtzUnstableRoot (ρ₁ ρ₂ U₁ U₂ g σ k : ℝ) : ℂ :=
  ((k * kelvinHelmholtzMeanVel ρ₁ ρ₂ U₁ U₂ : ℝ) : ℂ) +
    Complex.I * (Real.sqrt (-kelvinHelmholtzDiscriminant ρ₁ ρ₂ U₁ U₂ g σ k) : ℂ)

/-- Definitional unfolding of the unstable Kelvin–Helmholtz root `kelvinHelmholtzUnstableRoot`. -/
theorem kelvinHelmholtzUnstableRoot_def (ρ₁ ρ₂ U₁ U₂ g σ k : ℝ) :
    kelvinHelmholtzUnstableRoot ρ₁ ρ₂ U₁ U₂ g σ k =
      ((k * kelvinHelmholtzMeanVel ρ₁ ρ₂ U₁ U₂ : ℝ) : ℂ) +
        Complex.I * (Real.sqrt (-kelvinHelmholtzDiscriminant ρ₁ ρ₂ U₁ U₂ g σ k) : ℂ) := by rfl

/-- Real part $\mathrm{Re}(\nu_+) = k \bar{U}$ of `kelvinHelmholtzUnstableRoot`. -/
@[simp] theorem kelvinHelmholtzUnstableRoot_re (ρ₁ ρ₂ U₁ U₂ g σ k : ℝ) :
    (kelvinHelmholtzUnstableRoot ρ₁ ρ₂ U₁ U₂ g σ k).re =
      k * kelvinHelmholtzMeanVel ρ₁ ρ₂ U₁ U₂ := by
  rw [kelvinHelmholtzUnstableRoot_def, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_re, ofReal_im]
  ring

/-- Imaginary part $\mathrm{Im}(\nu_+) = \sqrt{-\Delta_{\mathrm{KH}}}$ of
`kelvinHelmholtzUnstableRoot`. -/
@[simp] theorem kelvinHelmholtzUnstableRoot_im (ρ₁ ρ₂ U₁ U₂ g σ k : ℝ) :
    (kelvinHelmholtzUnstableRoot ρ₁ ρ₂ U₁ U₂ g σ k).im =
      Real.sqrt (-kelvinHelmholtzDiscriminant ρ₁ ρ₂ U₁ U₂ g σ k) := by
  rw [kelvinHelmholtzUnstableRoot_def, add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, ofReal_im]
  ring

/-- When $\Delta_{\mathrm{KH}} < 0$ and $\rho_1, \rho_2 > 0$, `kelvinHelmholtzUnstableRoot`
satisfies the Kelvin–Helmholtz dispersion relation and has strictly positive imaginary part. -/
theorem satisfiesKHDispersion_kelvinHelmholtzUnstableRoot {ρ₁ ρ₂ U₁ U₂ g σ k : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hΔ : kelvinHelmholtzDiscriminant ρ₁ ρ₂ U₁ U₂ g σ k < 0) :
    SatisfiesKHDispersion ρ₁ ρ₂ U₁ U₂ g σ k
        (kelvinHelmholtzUnstableRoot ρ₁ ρ₂ U₁ U₂ g σ k) ∧
      0 < (kelvinHelmholtzUnstableRoot ρ₁ ρ₂ U₁ U₂ g σ k).im := by
  refine ⟨?_, ?_⟩
  · rw [satisfiesKHDispersion_iff_sq_eq hρ₁ hρ₂, kelvinHelmholtzUnstableRoot_def]
    have hsub :
        (((k * kelvinHelmholtzMeanVel ρ₁ ρ₂ U₁ U₂ : ℝ) : ℂ) +
            Complex.I * (Real.sqrt (-kelvinHelmholtzDiscriminant ρ₁ ρ₂ U₁ U₂ g σ k) : ℂ) -
          (k : ℂ) * (kelvinHelmholtzMeanVel ρ₁ ρ₂ U₁ U₂ : ℂ)) =
        Complex.I * (Real.sqrt (-kelvinHelmholtzDiscriminant ρ₁ ρ₂ U₁ U₂ g σ k) : ℂ) := by
      push_cast; ring
    rw [hsub, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
    push_cast; ring
  · rw [kelvinHelmholtzUnstableRoot_im]
    exact Real.sqrt_pos.2 (neg_pos.2 hΔ)

/-- Spectral instability criterion: for $\rho_1, \rho_2 > 0$, there exists a dispersion root with
$\mathrm{Im}(\nu) > 0$ if and only if
$\Delta_{\mathrm{KH}}(\rho_1, \rho_2, U_1, U_2, g, \sigma; k) < 0$. -/
theorem exists_satisfiesKHDispersion_im_pos_iff {ρ₁ ρ₂ U₁ U₂ g σ k : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    (∃ ν : ℂ, SatisfiesKHDispersion ρ₁ ρ₂ U₁ U₂ g σ k ν ∧ 0 < ν.im) ↔
      kelvinHelmholtzDiscriminant ρ₁ ρ₂ U₁ U₂ g σ k < 0 := by
  refine ⟨fun ⟨ν, hsat, him⟩ ↦ ?_, fun hΔ ↦
    ⟨kelvinHelmholtzUnstableRoot ρ₁ ρ₂ U₁ U₂ g σ k,
      satisfiesKHDispersion_kelvinHelmholtzUnstableRoot hρ₁ hρ₂ hΔ⟩⟩
  by_contra hnonneg
  push Not at hnonneg
  linarith [(forall_satisfiesKHDispersion_im_eq_zero_iff hρ₁ hρ₂).2 hnonneg ν hsat]

/-- Uniqueness of the growing Kelvin–Helmholtz normal mode in $\mathrm{Im}(\nu) > 0$ when
$\Delta_{\mathrm{KH}} < 0$ and $\rho_1, \rho_2 > 0$. -/
theorem eq_kelvinHelmholtzUnstableRoot_of_im_pos {ρ₁ ρ₂ U₁ U₂ g σ k : ℝ} {ν : ℂ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hsat : SatisfiesKHDispersion ρ₁ ρ₂ U₁ U₂ g σ k ν) (him : 0 < ν.im) :
    ν = kelvinHelmholtzUnstableRoot ρ₁ ρ₂ U₁ U₂ g σ k := by
  rw [satisfiesKHDispersion_iff_sq_eq hρ₁ hρ₂] at hsat
  obtain ⟨hre_sq, him_mul⟩ := (complex_sq_eq_ofReal_iff _ _).1 hsat
  have him_sub : (ν - (k : ℂ) * (kelvinHelmholtzMeanVel ρ₁ ρ₂ U₁ U₂ : ℂ)).im = ν.im := by
    rw [← Complex.ofReal_mul, Complex.sub_im, Complex.ofReal_im, sub_zero]
  have hre_sub : (ν - (k : ℂ) * (kelvinHelmholtzMeanVel ρ₁ ρ₂ U₁ U₂ : ℂ)).re =
      ν.re - k * kelvinHelmholtzMeanVel ρ₁ ρ₂ U₁ U₂ := by
    rw [← Complex.ofReal_mul, Complex.sub_re, Complex.ofReal_re]
  have hre0 : (ν - (k : ℂ) * (kelvinHelmholtzMeanVel ρ₁ ρ₂ U₁ U₂ : ℂ)).re = 0 :=
    (mul_eq_zero.1 him_mul).resolve_right (him_sub ▸ him.ne')
  have hre_nu : ν.re = k * kelvinHelmholtzMeanVel ρ₁ ρ₂ U₁ U₂ := by linarith
  rw [hre0, zero_pow two_ne_zero, zero_sub, him_sub] at hre_sq
  have him_sq : ν.im ^ 2 = -kelvinHelmholtzDiscriminant ρ₁ ρ₂ U₁ U₂ g σ k := by linarith
  apply Complex.ext
  · rw [hre_nu, kelvinHelmholtzUnstableRoot_re]
  · rw [← Real.sqrt_sq him.le, him_sq, kelvinHelmholtzUnstableRoot_im]

/-- Unique existence of the unstable Kelvin–Helmholtz mode in $\mathrm{Im}(\nu) > 0$ whenever
$\Delta_{\mathrm{KH}} < 0$ and $\rho_1, \rho_2 > 0$. -/
theorem existsUnique_satisfiesKHDispersion_im_pos {ρ₁ ρ₂ U₁ U₂ g σ k : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hΔ : kelvinHelmholtzDiscriminant ρ₁ ρ₂ U₁ U₂ g σ k < 0) :
    ∃! ν : ℂ, SatisfiesKHDispersion ρ₁ ρ₂ U₁ U₂ g σ k ν ∧ 0 < ν.im :=
  ⟨kelvinHelmholtzUnstableRoot ρ₁ ρ₂ U₁ U₂ g σ k,
    satisfiesKHDispersion_kelvinHelmholtzUnstableRoot hρ₁ hρ₂ hΔ,
    fun _ ⟨hsat, him⟩ ↦ eq_kelvinHelmholtzUnstableRoot_of_im_pos hρ₁ hρ₂ hsat him⟩

/-! ### Ultraviolet vortex-sheet instability, Kelvin wind threshold, and capillary cutoff -/

/-- Exact discriminant of a pure vortex sheet without gravity ($g = 0$) or surface tension
($\sigma = 0$):
$\Delta_{\mathrm{KH}}(\rho_1, \rho_2, U_1, U_2, 0, 0; k) =
-\frac{\rho_1 \rho_2 (U_1 - U_2)^2}{(\rho_1 + \rho_2)^2} k^2$. -/
theorem kelvinHelmholtzDiscriminant_vortexSheet (ρ₁ ρ₂ U₁ U₂ k : ℝ) :
    kelvinHelmholtzDiscriminant ρ₁ ρ₂ U₁ U₂ 0 0 k =
      -(ρ₁ * ρ₂ * (U₁ - U₂) ^ 2 * k ^ 2 / (ρ₁ + ρ₂) ^ 2) := by
  simp [kelvinHelmholtzDiscriminant_apply]

/-- Zero-gravity, zero-surface-tension ultraviolet instability: whenever $\rho_1, \rho_2 > 0$ and
$U_1 \neq U_2$, every positive wavenumber $k > 0$ has $\Delta_{\mathrm{KH}} < 0$. -/
theorem kelvinHelmholtzDiscriminant_vortexSheet_neg {ρ₁ ρ₂ U₁ U₂ k : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hU : U₁ ≠ U₂) (hk : 0 < k) :
    kelvinHelmholtzDiscriminant ρ₁ ρ₂ U₁ U₂ 0 0 k < 0 := by
  rw [kelvinHelmholtzDiscriminant_vortexSheet]
  exact neg_neg_of_pos (div_pos
    (mul_pos (mul_pos (mul_pos hρ₁ hρ₂) (sq_pos_of_ne_zero (sub_ne_zero.2 hU))) (pow_pos hk 2))
    (pow_pos (by linarith) 2))

/-- Exact linear-in-$k$ growth rate formula for a pure vortex sheet ($g = 0, \sigma = 0$): for
$\rho_1, \rho_2 > 0$ and $k > 0$,
$\sqrt{-\Delta_{\mathrm{KH}}(\rho_1, \rho_2, U_1, U_2, 0, 0; k)} =
\frac{\sqrt{\rho_1 \rho_2}}{\rho_1 + \rho_2} |U_1 - U_2| k$. -/
theorem sqrt_neg_kelvinHelmholtzDiscriminant_vortexSheet {ρ₁ ρ₂ U₁ U₂ k : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hk : 0 < k) :
    Real.sqrt (-kelvinHelmholtzDiscriminant ρ₁ ρ₂ U₁ U₂ 0 0 k) =
      Real.sqrt (ρ₁ * ρ₂) / (ρ₁ + ρ₂) * |U₁ - U₂| * k := by
  have hsum : 0 < ρ₁ + ρ₂ := by linarith
  rw [kelvinHelmholtzDiscriminant_vortexSheet, neg_neg]
  have hsq : ρ₁ * ρ₂ * (U₁ - U₂) ^ 2 * k ^ 2 / (ρ₁ + ρ₂) ^ 2 =
      (Real.sqrt (ρ₁ * ρ₂) / (ρ₁ + ρ₂) * |U₁ - U₂| * k) ^ 2 := by
    calc ρ₁ * ρ₂ * (U₁ - U₂) ^ 2 * k ^ 2 / (ρ₁ + ρ₂) ^ 2
        = Real.sqrt (ρ₁ * ρ₂) ^ 2 * |U₁ - U₂| ^ 2 * k ^ 2 / (ρ₁ + ρ₂) ^ 2 := by
          rw [Real.sq_sqrt (mul_nonneg hρ₁.le hρ₂.le), sq_abs]
      _ = (Real.sqrt (ρ₁ * ρ₂) / (ρ₁ + ρ₂) * |U₁ - U₂| * k) ^ 2 := by
          field_simp [hsum.ne']
  rw [hsq, Real.sqrt_sq]
  exact mul_nonneg (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hsum.le) (abs_nonneg _)) hk.le

/-- Imaginary part of the unstable root for a pure vortex sheet ($g = 0, \sigma = 0$) grows
linearly with wavenumber $k > 0$. -/
theorem kelvinHelmholtzUnstableRoot_im_vortexSheet {ρ₁ ρ₂ U₁ U₂ k : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hk : 0 < k) :
    (kelvinHelmholtzUnstableRoot ρ₁ ρ₂ U₁ U₂ 0 0 k).im =
      Real.sqrt (ρ₁ * ρ₂) / (ρ₁ + ρ₂) * |U₁ - U₂| * k := by
  rw [kelvinHelmholtzUnstableRoot_im,
    sqrt_neg_kelvinHelmholtzDiscriminant_vortexSheet hρ₁ hρ₂ hk]

/-- Kelvin's minimum wind-speed theorem: for $\rho_1 > \rho_2 > 0$, $g > 0$, and $\sigma > 0$,
$\Delta_{\mathrm{KH}} \ge 0$ holds for all $k > 0$ if and only if
$(U_1 - U_2)^2 \le \frac{2(\rho_1 + \rho_2)}{\rho_1 \rho_2} \sqrt{g \sigma (\rho_1 - \rho_2)}$. -/
theorem forall_pos_kelvinHelmholtzDiscriminant_nonneg_iff {ρ₁ ρ₂ U₁ U₂ g σ : ℝ}
    (hρ₂ : 0 < ρ₂) (hρ : ρ₂ < ρ₁) (hg : 0 < g) (hσ : 0 < σ) :
    (∀ k > 0, 0 ≤ kelvinHelmholtzDiscriminant ρ₁ ρ₂ U₁ U₂ g σ k) ↔
      (U₁ - U₂) ^ 2 ≤ 2 * (ρ₁ + ρ₂) / (ρ₁ * ρ₂) * Real.sqrt (g * σ * (ρ₁ - ρ₂)) := by
  have hρ₁ : 0 < ρ₁ := hρ₂.trans hρ
  have hsum : 0 < ρ₁ + ρ₂ := by linarith
  have hprod : 0 < ρ₁ * ρ₂ := mul_pos hρ₁ hρ₂
  have hA : 0 < g * (ρ₁ - ρ₂) := mul_pos hg (sub_pos.2 hρ)
  constructor
  · intro hk
    let k₀ := Real.sqrt (g * (ρ₁ - ρ₂) / σ)
    have hk₀_pos : 0 < k₀ := Real.sqrt_pos.2 (div_pos hA hσ)
    have hk₀_sq : k₀ ^ 2 = g * (ρ₁ - ρ₂) / σ := Real.sq_sqrt (div_nonneg hA.le hσ.le)
    have h0 := hk k₀ hk₀_pos
    rw [kelvinHelmholtzDiscriminant_apply] at h0
    have hmul : 0 ≤ ((g * (ρ₁ - ρ₂) * k₀ + σ * k₀ ^ 3) / (ρ₁ + ρ₂) -
          ρ₁ * ρ₂ * (U₁ - U₂) ^ 2 * k₀ ^ 2 / (ρ₁ + ρ₂) ^ 2) *
        ((ρ₁ + ρ₂) ^ 2 / (ρ₁ * ρ₂ * k₀ ^ 2)) :=
      mul_nonneg h0 (div_nonneg (sq_nonneg _) (mul_nonneg hprod.le (sq_nonneg _)))
    have hsimp : ((g * (ρ₁ - ρ₂) * k₀ + σ * k₀ ^ 3) / (ρ₁ + ρ₂) -
          ρ₁ * ρ₂ * (U₁ - U₂) ^ 2 * k₀ ^ 2 / (ρ₁ + ρ₂) ^ 2) *
        ((ρ₁ + ρ₂) ^ 2 / (ρ₁ * ρ₂ * k₀ ^ 2)) =
        (ρ₁ + ρ₂) / (ρ₁ * ρ₂) * (g * (ρ₁ - ρ₂) / k₀ + σ * k₀) - (U₁ - U₂) ^ 2 := by
      field_simp [hsum.ne', hprod.ne', hk₀_pos.ne']
    rw [hsimp] at hmul
    have h1 : g * (ρ₁ - ρ₂) / k₀ = σ * k₀ := by
      rw [div_eq_iff hk₀_pos.ne', show σ * k₀ * k₀ = σ * k₀ ^ 2 by ring, hk₀_sq]
      field_simp [hσ.ne']
    have h2 : σ * k₀ = Real.sqrt (g * σ * (ρ₁ - ρ₂)) := by
      rw [show σ * k₀ = Real.sqrt (σ ^ 2) * k₀ by rw [Real.sqrt_sq hσ.le],
        ← Real.sqrt_mul (sq_nonneg σ)]
      congr 1; field_simp [hσ.ne']
    have hval : (ρ₁ + ρ₂) / (ρ₁ * ρ₂) * (g * (ρ₁ - ρ₂) / k₀ + σ * k₀) =
        2 * (ρ₁ + ρ₂) / (ρ₁ * ρ₂) * Real.sqrt (g * σ * (ρ₁ - ρ₂)) := by rw [h1, h2]; ring
    linarith
  · intro hU k hk
    rw [kelvinHelmholtzDiscriminant_apply]
    have hprod_sqrt : Real.sqrt (g * (ρ₁ - ρ₂)) * Real.sqrt σ = Real.sqrt (g * σ * (ρ₁ - ρ₂)) := by
      rw [← Real.sqrt_mul hA.le]; congr 1; ring
    have h_amgm : 2 * Real.sqrt (g * σ * (ρ₁ - ρ₂)) * k ≤ g * (ρ₁ - ρ₂) + σ * k ^ 2 := by
      have hexp : (Real.sqrt (g * (ρ₁ - ρ₂)) - Real.sqrt σ * k) ^ 2 =
          g * (ρ₁ - ρ₂) + σ * k ^ 2 - 2 * Real.sqrt (g * σ * (ρ₁ - ρ₂)) * k := by
        rw [sub_sq, mul_pow, Real.sq_sqrt hA.le, Real.sq_sqrt hσ.le, ← hprod_sqrt]; ring
      linarith [sq_nonneg (Real.sqrt (g * (ρ₁ - ρ₂)) - Real.sqrt σ * k)]
    have hU' : ρ₁ * ρ₂ * (U₁ - U₂) ^ 2 ≤ 2 * (ρ₁ + ρ₂) * Real.sqrt (g * σ * (ρ₁ - ρ₂)) := by
      have hm := mul_le_mul_of_nonneg_left hU hprod.le
      have heq : ρ₁ * ρ₂ * (2 * (ρ₁ + ρ₂) / (ρ₁ * ρ₂) * Real.sqrt (g * σ * (ρ₁ - ρ₂))) =
          2 * (ρ₁ + ρ₂) * Real.sqrt (g * σ * (ρ₁ - ρ₂)) := by field_simp [hprod.ne']
      linarith
    have h1 : ρ₁ * ρ₂ * (U₁ - U₂) ^ 2 * k ^ 2 ≤
        2 * (ρ₁ + ρ₂) * Real.sqrt (g * σ * (ρ₁ - ρ₂)) * k ^ 2 :=
      mul_le_mul_of_nonneg_right hU' (sq_nonneg k)
    have h2 : 2 * (ρ₁ + ρ₂) * Real.sqrt (g * σ * (ρ₁ - ρ₂)) * k ^ 2 ≤
        (ρ₁ + ρ₂) * (g * (ρ₁ - ρ₂) * k + σ * k ^ 3) := by
      linarith [mul_le_mul_of_nonneg_left h_amgm (mul_nonneg hsum.le hk.le)]
    have hquot : (g * (ρ₁ - ρ₂) * k + σ * k ^ 3) / (ρ₁ + ρ₂) -
        ρ₁ * ρ₂ * (U₁ - U₂) ^ 2 * k ^ 2 / (ρ₁ + ρ₂) ^ 2 =
        ((ρ₁ + ρ₂) * (g * (ρ₁ - ρ₂) * k + σ * k ^ 3) -
          ρ₁ * ρ₂ * (U₁ - U₂) ^ 2 * k ^ 2) / (ρ₁ + ρ₂) ^ 2 := by field_simp [hsum.ne']
    rw [hquot]
    exact div_nonneg (by linarith) (sq_nonneg _)

/-- Explicit capillary cutoff
$k_{\mathrm{cap}} = 1 + \frac{\rho_1 \rho_2 (U_1 - U_2)^2}{\sigma(\rho_1 + \rho_2)} +
\frac{|g(\rho_1 - \rho_2)|}{\sigma}$ above which $\sigma > 0$ stabilizes all perturbations. -/
def capillaryCutoffWavenumber (ρ₁ ρ₂ U₁ U₂ g σ : ℝ) : ℝ :=
  1 + ρ₁ * ρ₂ * (U₁ - U₂) ^ 2 / (σ * (ρ₁ + ρ₂)) + |g * (ρ₁ - ρ₂)| / σ

/-- Unfolding formula for the capillary cutoff wavenumber `capillaryCutoffWavenumber`. -/
@[simp, grind =] theorem capillaryCutoffWavenumber_apply (ρ₁ ρ₂ U₁ U₂ g σ : ℝ) :
    capillaryCutoffWavenumber ρ₁ ρ₂ U₁ U₂ g σ =
      1 + ρ₁ * ρ₂ * (U₁ - U₂) ^ 2 / (σ * (ρ₁ + ρ₂)) + |g * (ρ₁ - ρ₂)| / σ := by rfl

/-- Strict positivity of `capillaryCutoffWavenumber` for $\rho_1, \rho_2 > 0$ and $\sigma > 0$. -/
theorem capillaryCutoffWavenumber_pos {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (U₁ U₂ g : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    0 < capillaryCutoffWavenumber ρ₁ ρ₂ U₁ U₂ g σ := by
  rw [capillaryCutoffWavenumber_apply]
  have h1 : 0 ≤ ρ₁ * ρ₂ * (U₁ - U₂) ^ 2 / (σ * (ρ₁ + ρ₂)) :=
    div_nonneg (mul_nonneg (mul_nonneg hρ₁.le hρ₂.le) (sq_nonneg _))
      (mul_nonneg hσ.le (by linarith))
  linarith [div_nonneg (abs_nonneg (g * (ρ₁ - ρ₂))) hσ.le]

/-- High-wavenumber capillary stabilization: for $\rho_1, \rho_2 > 0$, $\sigma > 0$, and arbitrary
$U_1, U_2, g \in \mathbb{R}$, every wavenumber $k > k_{\mathrm{cap}}$ satisfies
$\Delta_{\mathrm{KH}}(\rho_1, \rho_2, U_1, U_2, g, \sigma; k) > 0$. -/
theorem kelvinHelmholtzDiscriminant_pos_of_gt_capillaryCutoffWavenumber
    {ρ₁ ρ₂ U₁ U₂ g σ k : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hσ : 0 < σ)
    (hk : capillaryCutoffWavenumber ρ₁ ρ₂ U₁ U₂ g σ < k) :
    0 < kelvinHelmholtzDiscriminant ρ₁ ρ₂ U₁ U₂ g σ k := by
  have hsum : 0 < ρ₁ + ρ₂ := by linarith
  rw [capillaryCutoffWavenumber_apply] at hk
  have hk_gt_one : 1 < k := by
    have h1 : 0 ≤ ρ₁ * ρ₂ * (U₁ - U₂) ^ 2 / (σ * (ρ₁ + ρ₂)) :=
      div_nonneg (mul_nonneg (mul_nonneg hρ₁.le hρ₂.le) (sq_nonneg _))
        (mul_nonneg hσ.le hsum.le)
    linarith [div_nonneg (abs_nonneg (g * (ρ₁ - ρ₂))) hσ.le]
  have hk_pos : 0 < k := zero_lt_one.trans hk_gt_one
  have hmul_σ : σ + ρ₁ * ρ₂ * (U₁ - U₂) ^ 2 / (ρ₁ + ρ₂) + |g * (ρ₁ - ρ₂)| < σ * k := by
    have hm := mul_lt_mul_of_pos_left hk hσ
    have heq : σ * (1 + ρ₁ * ρ₂ * (U₁ - U₂) ^ 2 / (σ * (ρ₁ + ρ₂)) + |g * (ρ₁ - ρ₂)| / σ) =
        σ + ρ₁ * ρ₂ * (U₁ - U₂) ^ 2 / (ρ₁ + ρ₂) + |g * (ρ₁ - ρ₂)| := by
      field_simp [hσ.ne', hsum.ne']
    linarith
  have hcore : ρ₁ * ρ₂ * (U₁ - U₂) ^ 2 / (ρ₁ + ρ₂) * k < g * (ρ₁ - ρ₂) + σ * k ^ 2 := by
    have hmk := mul_lt_mul_of_pos_right hmul_σ hk_pos
    have hpos_σk : 0 < σ * k := mul_pos hσ hk_pos
    have habs1 : |g * (ρ₁ - ρ₂)| ≤ |g * (ρ₁ - ρ₂)| * k :=
      le_mul_of_one_le_right (abs_nonneg _) hk_gt_one.le
    linarith [neg_abs_le (g * (ρ₁ - ρ₂))]
  have hcore_sum :
      ρ₁ * ρ₂ * (U₁ - U₂) ^ 2 * k ^ 2 < (ρ₁ + ρ₂) * (g * (ρ₁ - ρ₂) * k + σ * k ^ 3) := by
    have hm := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hcore hk_pos) hsum
    have heq : (ρ₁ + ρ₂) * (ρ₁ * ρ₂ * (U₁ - U₂) ^ 2 / (ρ₁ + ρ₂) * k * k) =
        ρ₁ * ρ₂ * (U₁ - U₂) ^ 2 * k ^ 2 := by field_simp [hsum.ne']
    linarith
  rw [kelvinHelmholtzDiscriminant_apply]
  have hquot : (g * (ρ₁ - ρ₂) * k + σ * k ^ 3) / (ρ₁ + ρ₂) -
      ρ₁ * ρ₂ * (U₁ - U₂) ^ 2 * k ^ 2 / (ρ₁ + ρ₂) ^ 2 =
      ((ρ₁ + ρ₂) * (g * (ρ₁ - ρ₂) * k + σ * k ^ 3) -
        ρ₁ * ρ₂ * (U₁ - U₂) ^ 2 * k ^ 2) / (ρ₁ + ρ₂) ^ 2 := by field_simp [hsum.ne']
  rw [hquot]
  exact div_pos (by linarith) (pow_pos hsum 2)

/-- Existential capillary cutoff theorem: for $\rho_1, \rho_2 > 0$, $\sigma > 0$, and arbitrary
$U_1, U_2, g \in \mathbb{R}$, there exists a finite cutoff $k_{\mathrm{cap}} > 0$ above which
$\Delta_{\mathrm{KH}} > 0$. -/
theorem exists_capillaryCutoff_kelvinHelmholtzDiscriminant_pos
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (U₁ U₂ g : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ k_cap > 0, ∀ k > k_cap, 0 < kelvinHelmholtzDiscriminant ρ₁ ρ₂ U₁ U₂ g σ k :=
  ⟨capillaryCutoffWavenumber ρ₁ ρ₂ U₁ U₂ g σ,
    capillaryCutoffWavenumber_pos hρ₁ hρ₂ U₁ U₂ g hσ,
    fun _ hk ↦ kelvinHelmholtzDiscriminant_pos_of_gt_capillaryCutoffWavenumber hρ₁ hρ₂ hσ hk⟩

/-! ### Concrete dispersion examples on `ℂ` -/

/-- Unit vortex-sheet growing mode for `SatisfiesKHDispersion` on `ℂ`: at equal unit densities
$\rho_1 = \rho_2 = 1$, opposite unit shear $U_1 = 1, U_2 = -1$, $g = \sigma = 0$, and $k = 1$, the
purely imaginary mode $\nu = i$ satisfies the Kelvin–Helmholtz dispersion relation. -/
theorem exists_satisfiesKHDispersion :
    ∃ ν : ℂ, SatisfiesKHDispersion 1 1 1 (-1) 0 0 1 ν ∧ 0 < ν.im := by
  refine ⟨Complex.I, ?_, by simp⟩
  rw [satisfiesKHDispersion_iff]
  have h1 : (Complex.I - 1) ^ 2 + (Complex.I + 1) ^ 2 = (2 : ℂ) * Complex.I ^ 2 + 2 := by ring
  norm_num [Complex.I_sq] at h1 ⊢
  linear_combination h1

/-- Non-solution example for `SatisfiesKHDispersion` on `ℂ`: at the same unit vortex-sheet
parameters, $\nu = 0$ does not satisfy the Kelvin–Helmholtz dispersion relation. -/
theorem exists_not_satisfiesKHDispersion :
    ∃ ν : ℂ, ¬ SatisfiesKHDispersion 1 1 1 (-1) 0 0 1 ν := by
  refine ⟨0, ?_⟩
  rw [satisfiesKHDispersion_iff]; norm_num

end KelvinHelmholtz

end PDE
