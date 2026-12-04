module

public import PaperLib.NumericalAnalysis.Approximation.PadeUnitary
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The Helmholtz Square-Root Propagator on the Shifted Slit Plane

Develops the complex-analytic, differential-equation, and formal-power-series theory of the
wide-angle one-way Helmholtz square-root propagator
\[
  f_t(z) = \exp\!\bigl(\mathrm{i}\,t\,(\sqrt{1 + z} - 1)\bigr),
  \qquad z \in \Omega = \mathbb{C} \setminus (-\infty, -1],
\]
including the geometry of the shifted slit-plane domain $\Omega$, holomorphy and the Bessel-type
second-order linear differential equation $4(1 + z) f_t''(z) + 2 f_t'(z) + t^2 f_t(z) = 0$,
real-axis unitarity and Schwarz reflection $f_t(z)\,\overline{f_t(\overline{z})} = 1$, explicit
Taylor coefficients $c_0(t), \dots, c_4(t)$, the three-term linear recurrence, formal
conjugate-unitarity of the Taylor series $F_t(X) \in \mathbb{C}\llbracket X \rrbracket$, and
unconditional Taylor series convergence on the open unit disc.

## Main declarations

* `Complex.helmholtzPropagatorDomain`, `Complex.mem_helmholtzPropagatorDomain_iff_re_or_im`,
  `Complex.isOpen_helmholtzPropagatorDomain`, `Complex.zero_mem_helmholtzPropagatorDomain`,
  `Complex.starConvex_zero_helmholtzPropagatorDomain`,
  `Complex.isConnected_helmholtzPropagatorDomain`,
  `Complex.isPreconnected_helmholtzPropagatorDomain`,
  `Complex.star_mem_helmholtzPropagatorDomain_iff`,
  `Complex.ofReal_mem_helmholtzPropagatorDomain_iff`,
  `Complex.ball_zero_one_subset_helmholtzPropagatorDomain`: geometry and conjugation symmetry of
  the shifted slit plane $\Omega = \{z \in \mathbb{C} : 1 + z \in \mathrm{slitPlane}\}$.
* `Complex.helmholtzPropagator`, `Complex.helmholtzPropagator_zero_right`,
  `Complex.helmholtzPropagator_zero_left`, `Complex.helmholtzPropagator_ne_zero`,
  `Complex.analyticOnNhd_helmholtzPropagator`, `Complex.differentiableOn_helmholtzPropagator`,
  `Complex.hasDerivAt_helmholtzPropagator`, `Complex.helmholtzPropagator_second_order_ode`,
  `Complex.helmholtzPropagator_ofReal`, `Complex.norm_helmholtzPropagator_ofReal`,
  `Complex.helmholtzPropagator_mul_star_ofReal`, `Complex.helmholtzPropagator_mul_star_comp_star`:
  holomorphy, Bessel-type second-order ODE, real-axis unitarity, and Schwarz reflection identity.
* `PowerSeries.helmholtzPropagatorCoeff`, `PowerSeries.helmholtzPropagatorSeries`,
  `PowerSeries.coeff_helmholtzPropagatorSeries`, `PowerSeries.helmholtzPropagatorCoeff_zero`,
  `PowerSeries.helmholtzPropagatorCoeff_zero_left`, `PowerSeries.helmholtzPropagatorCoeff_one`,
  `PowerSeries.helmholtzPropagatorCoeff_recurrence`, `PowerSeries.helmholtzPropagatorCoeff_two`,
  `PowerSeries.helmholtzPropagatorCoeff_three`, `PowerSeries.helmholtzPropagatorCoeff_four`,
  `PowerSeries.isConjUnitary_helmholtzPropagatorSeries`,
  `PowerSeries.sum_antidiagonal_helmholtzPropagatorCoeff`,
  `PowerSeries.sum_range_helmholtzPropagatorCoeff`,
  `PowerSeries.hasSum_helmholtzPropagatorCoeff`, `PowerSeries.tsum_helmholtzPropagatorCoeff`:
  Taylor coefficients $c_k(t)$, explicit formulas up to $k = 4$, three-term recurrence, formal
  conjugate-unitarity, and open unit-disc convergence.
-/

public section

open scoped PowerSeries

/-! ### 1. Shifted slit-plane domain and complex square-root propagator -/

namespace Complex

/-- Shifted slit-plane domain $\Omega = \{z \in \mathbb{C} : 1 + z \in \mathrm{slitPlane}\} =
\mathbb{C} \setminus (-\infty, -1]$ on which $(1 + z)^{1/2}$ is holomorphic. -/
def helmholtzPropagatorDomain : Set ℂ := {z : ℂ | 1 + z ∈ Complex.slitPlane}

theorem helmholtzPropagatorDomain_def :
    helmholtzPropagatorDomain = {z : ℂ | 1 + z ∈ Complex.slitPlane} := by rfl

@[simp, grind =]
theorem mem_helmholtzPropagatorDomain_iff {z : ℂ} :
    z ∈ helmholtzPropagatorDomain ↔ 1 + z ∈ Complex.slitPlane := by
  rw [helmholtzPropagatorDomain_def]
  rfl

/-- Coordinate characterization $z \in \Omega \iff -1 < \mathrm{Re}(z) \lor \mathrm{Im}(z) \neq 0$.
-/
theorem mem_helmholtzPropagatorDomain_iff_re_or_im {z : ℂ} :
    z ∈ helmholtzPropagatorDomain ↔ -1 < z.re ∨ z.im ≠ 0 := by
  rw [mem_helmholtzPropagatorDomain_iff, Complex.mem_slitPlane_iff]
  simp only [add_re, one_re, add_im, one_im, zero_add]
  exact or_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ Iff.rfl

/-- `Complex.helmholtzPropagatorDomain` is open in `ℂ`. -/
theorem isOpen_helmholtzPropagatorDomain : IsOpen helmholtzPropagatorDomain := by
  rw [helmholtzPropagatorDomain_def]
  exact Complex.isOpen_slitPlane.preimage (continuous_const.add continuous_id)

/-- The origin belongs to `Complex.helmholtzPropagatorDomain`. -/
theorem zero_mem_helmholtzPropagatorDomain : (0 : ℂ) ∈ helmholtzPropagatorDomain := by
  rw [mem_helmholtzPropagatorDomain_iff_re_or_im]; simp

/-- `Complex.helmholtzPropagatorDomain` is star-convex with respect to `0`. -/
theorem starConvex_zero_helmholtzPropagatorDomain :
    StarConvex ℝ (0 : ℂ) helmholtzPropagatorDomain := by
  intro z hz a b ha hb hab
  rw [mem_helmholtzPropagatorDomain_iff, smul_zero, zero_add]
  rw [mem_helmholtzPropagatorDomain_iff] at hz
  have hab' : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
  have heq : 1 + b • z = a • (1 : ℂ) + b • (1 + z) := by
    simp only [Complex.real_smul]; linear_combination -hab'
  rw [heq]
  exact Complex.starConvex_one_slitPlane hz ha hb hab

/-- `Complex.helmholtzPropagatorDomain` is connected. -/
theorem isConnected_helmholtzPropagatorDomain : IsConnected helmholtzPropagatorDomain :=
  (starConvex_zero_helmholtzPropagatorDomain.isPathConnected
    zero_mem_helmholtzPropagatorDomain).isConnected

/-- `Complex.helmholtzPropagatorDomain` is preconnected. -/
theorem isPreconnected_helmholtzPropagatorDomain : IsPreconnected helmholtzPropagatorDomain :=
  isConnected_helmholtzPropagatorDomain.isPreconnected

/-- `Complex.helmholtzPropagatorDomain` is invariant under complex conjugation. -/
@[grind =]
theorem star_mem_helmholtzPropagatorDomain_iff {z : ℂ} :
    star z ∈ helmholtzPropagatorDomain ↔ z ∈ helmholtzPropagatorDomain := by
  rw [mem_helmholtzPropagatorDomain_iff_re_or_im, mem_helmholtzPropagatorDomain_iff_re_or_im]
  simp

/-- Real points in `Complex.helmholtzPropagatorDomain` are precisely `(-1, ∞)`. -/
@[grind =]
theorem ofReal_mem_helmholtzPropagatorDomain_iff {x : ℝ} :
    (x : ℂ) ∈ helmholtzPropagatorDomain ↔ -1 < x := by
  rw [mem_helmholtzPropagatorDomain_iff_re_or_im]; simp

/-- The open unit disc `Metric.ball 0 1` lies inside `Complex.helmholtzPropagatorDomain`. -/
theorem ball_zero_one_subset_helmholtzPropagatorDomain :
    Metric.ball (0 : ℂ) 1 ⊆ helmholtzPropagatorDomain := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  rw [mem_helmholtzPropagatorDomain_iff_re_or_im]
  exact Or.inl (by linarith [neg_le_of_abs_le (abs_re_le_norm z)])

/-- The wide-angle one-way Helmholtz square-root propagator
$f_t(z) = \exp(\mathrm{i}\,t\,((1 + z)^{1/2} - 1))$. -/
noncomputable def helmholtzPropagator (t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (Complex.I * (t : ℂ) * ((1 + z) ^ (2⁻¹ : ℂ) - 1))

theorem helmholtzPropagator_def (t : ℝ) (z : ℂ) :
    helmholtzPropagator t z =
      Complex.exp (Complex.I * (t : ℂ) * ((1 + z) ^ (2⁻¹ : ℂ) - 1)) := by rfl

@[simp, grind =]
theorem helmholtzPropagator_zero_right (t : ℝ) : helmholtzPropagator t 0 = 1 := by
  simp [helmholtzPropagator_def]

@[simp, grind =]
theorem helmholtzPropagator_zero_left (z : ℂ) : helmholtzPropagator 0 z = 1 := by
  simp [helmholtzPropagator_def]

/-- `Complex.helmholtzPropagator t z` never vanishes. -/
theorem helmholtzPropagator_ne_zero (t : ℝ) (z : ℂ) : helmholtzPropagator t z ≠ 0 := by
  rw [helmholtzPropagator_def]
  exact Complex.exp_ne_zero _

/-- `Complex.helmholtzPropagator t` is complex-analytic on `Complex.helmholtzPropagatorDomain`. -/
theorem analyticOnNhd_helmholtzPropagator (t : ℝ) :
    AnalyticOnNhd ℂ (helmholtzPropagator t) helmholtzPropagatorDomain := by
  have hfun : helmholtzPropagator t =
      fun z : ℂ ↦ Complex.exp (Complex.I * (t : ℂ) * ((1 + z) ^ (2⁻¹ : ℂ) - 1)) :=
    funext (helmholtzPropagator_def t)
  rw [hfun]
  have h1z : AnalyticOnNhd ℂ (fun z : ℂ ↦ 1 + z) helmholtzPropagatorDomain :=
    analyticOnNhd_const.add analyticOnNhd_id
  have hsqrt :
      AnalyticOnNhd ℂ (fun z : ℂ ↦ (1 + z) ^ (2⁻¹ : ℂ)) helmholtzPropagatorDomain :=
    h1z.cpow analyticOnNhd_const fun _ hz ↦ mem_helmholtzPropagatorDomain_iff.mp hz
  exact (analyticOnNhd_const.mul (hsqrt.sub analyticOnNhd_const)).cexp

/-- `Complex.helmholtzPropagator t` is complex-differentiable on
`Complex.helmholtzPropagatorDomain`. -/
theorem differentiableOn_helmholtzPropagator (t : ℝ) :
    DifferentiableOn ℂ (helmholtzPropagator t) helmholtzPropagatorDomain :=
  (analyticOnNhd_helmholtzPropagator t).differentiableOn

/-- First complex derivative of `Complex.helmholtzPropagator t` on
`Complex.helmholtzPropagatorDomain`:
$f_t'(z) = \frac{\mathrm{i}\,t}{2}(1 + z)^{-1/2} f_t(z)$. -/
theorem hasDerivAt_helmholtzPropagator (t : ℝ) {z : ℂ} (hz : z ∈ helmholtzPropagatorDomain) :
    HasDerivAt (helmholtzPropagator t)
      ((Complex.I * (t : ℂ) / 2) * (1 + z) ^ (-(2⁻¹ : ℂ)) * helmholtzPropagator t z) z := by
  have hfun : helmholtzPropagator t =
      fun w : ℂ ↦ Complex.exp (Complex.I * (t : ℂ) * ((1 + w) ^ (2⁻¹ : ℂ) - 1)) :=
    funext (helmholtzPropagator_def t)
  have h1 : HasDerivAt (fun w : ℂ ↦ 1 + w) 1 z := by
    simpa using (hasDerivAt_id z).const_add (1 : ℂ)
  have hcpow : HasDerivAt (fun w : ℂ ↦ (1 + w) ^ (2⁻¹ : ℂ))
      ((2⁻¹ : ℂ) * (1 + z) ^ ((2⁻¹ : ℂ) - 1) * 1) z :=
    h1.cpow_const (mem_helmholtzPropagatorDomain_iff.mp hz)
  have hderiv : HasDerivAt
      (fun w : ℂ ↦ Complex.exp (Complex.I * (t : ℂ) * ((1 + w) ^ (2⁻¹ : ℂ) - 1)))
      ((Complex.I * (t : ℂ) / 2) * (1 + z) ^ (-(2⁻¹ : ℂ)) * helmholtzPropagator t z) z := by
    refine (((hcpow.sub_const 1).const_mul (Complex.I * (t : ℂ))).cexp).congr_deriv ?_
    rw [show (2⁻¹ : ℂ) - 1 = -(2⁻¹ : ℂ) by norm_num, ← helmholtzPropagator_def]; ring
  rwa [← hfun] at hderiv

/-- Second-order Bessel-type linear differential equation for `Complex.helmholtzPropagator t` on
`Complex.helmholtzPropagatorDomain`:
$4(1 + z) f_t''(z) + 2 f_t'(z) + t^2 f_t(z) = 0$. -/
theorem helmholtzPropagator_second_order_ode (t : ℝ) {z : ℂ}
    (hz : z ∈ helmholtzPropagatorDomain) :
    4 * (1 + z) * deriv (deriv (helmholtzPropagator t)) z +
      2 * deriv (helmholtzPropagator t) z + (t : ℂ) ^ 2 * helmholtzPropagator t z = 0 := by
  let g : ℂ → ℂ := fun w ↦
    (Complex.I * (t : ℂ) / 2) * (1 + w) ^ (-(2⁻¹ : ℂ)) * helmholtzPropagator t w
  have heq : Set.EqOn (deriv (helmholtzPropagator t)) g helmholtzPropagatorDomain :=
    fun _ hw ↦ (hasDerivAt_helmholtzPropagator t hw).deriv
  have h1 : HasDerivAt (fun w : ℂ ↦ 1 + w) 1 z := by
    simpa using (hasDerivAt_id z).const_add (1 : ℂ)
  have hd_pow : HasDerivAt (fun w : ℂ ↦ (1 + w) ^ (-(2⁻¹ : ℂ)))
      (-(2⁻¹ : ℂ) * (1 + z) ^ (-(2⁻¹ : ℂ) - 1) * 1) z :=
    h1.cpow_const (mem_helmholtzPropagatorDomain_iff.mp hz)
  have hd_g :=
    (hd_pow.const_mul (Complex.I * (t : ℂ) / 2)).mul (hasDerivAt_helmholtzPropagator t hz)
  have hd2 : deriv (deriv (helmholtzPropagator t)) z =
      (((Complex.I * (t : ℂ) / 2) * (-(2⁻¹ : ℂ) * (1 + z) ^ (-(2⁻¹ : ℂ) - 1) * 1)) *
          helmholtzPropagator t z +
        ((Complex.I * (t : ℂ) / 2) * (1 + z) ^ (-(2⁻¹ : ℂ))) * g z) := by
    rw [Filter.EventuallyEq.deriv_eq
      (heq.eventuallyEq_of_mem (isOpen_helmholtzPropagatorDomain.mem_nhds hz))]
    exact hd_g.deriv
  have hne : 1 + z ≠ 0 := Complex.slitPlane_ne_zero (mem_helmholtzPropagatorDomain_iff.mp hz)
  have hp1 : (1 + z) * (1 + z) ^ (-(2⁻¹ : ℂ) - 1) = (1 + z) ^ (-(2⁻¹ : ℂ)) := by
    conv_lhs => lhs; rw [← Complex.cpow_one (1 + z)]
    rw [← Complex.cpow_add _ _ hne]; congr 1; norm_num
  have hp2 : (1 + z) * ((1 + z) ^ (-(2⁻¹ : ℂ)) * (1 + z) ^ (-(2⁻¹ : ℂ))) = 1 := by
    rw [← Complex.cpow_add _ _ hne]
    conv_lhs => lhs; rw [← Complex.cpow_one (1 + z)]
    rw [← Complex.cpow_add _ _ hne, show (1 : ℂ) + (-(2⁻¹ : ℂ) + -(2⁻¹ : ℂ)) = 0 by norm_num,
      Complex.cpow_zero]
  rw [hd2, heq hz]
  dsimp only [g]
  linear_combination
    -(Complex.I * (t : ℂ) * helmholtzPropagator t z) * hp1 -
      (t : ℂ) ^ 2 * helmholtzPropagator t z * hp2 +
      (1 + z) * (t : ℂ) ^ 2 * helmholtzPropagator t z *
        ((1 + z) ^ (-(2⁻¹ : ℂ))) ^ 2 * Complex.I_sq

/-- Real-axis formula $f_t(x) = \exp(\mathrm{i}\,t\,(\sqrt{1 + x} - 1))$ for $x \ge -1$. -/
theorem helmholtzPropagator_ofReal (t : ℝ) {x : ℝ} (hx : -1 ≤ x) :
    helmholtzPropagator t (x : ℂ) =
      Complex.exp (Complex.I * ((t * (Real.sqrt (1 + x) - 1) : ℝ) : ℂ)) := by
  have hx0 : 0 ≤ 1 + x := by linarith
  have hpow : (1 + (x : ℂ)) ^ (2⁻¹ : ℂ) = ((Real.sqrt (1 + x) : ℝ) : ℂ) := by
    rw [show (1 : ℂ) + (x : ℂ) = ((1 + x : ℝ) : ℂ) by push_cast; ring,
      show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by push_cast; norm_num,
      ← Complex.ofReal_cpow hx0, Real.sqrt_eq_rpow]
    norm_num
  rw [helmholtzPropagator_def, hpow]; congr 1; push_cast; ring

/-- Unit modulus $\|f_t(x)\| = 1$ along the real interval $x > -1$. -/
theorem norm_helmholtzPropagator_ofReal (t : ℝ) {x : ℝ} (hx : -1 < x) :
    ‖helmholtzPropagator t (x : ℂ)‖ = 1 := by
  rw [helmholtzPropagator_ofReal t hx.le, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

/-- Real-axis unitarity $f_t(x)\,\overline{f_t(x)} = 1$ for $x > -1$. -/
theorem helmholtzPropagator_mul_star_ofReal (t : ℝ) {x : ℝ} (hx : -1 < x) :
    helmholtzPropagator t (x : ℂ) * star (helmholtzPropagator t (x : ℂ)) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    norm_helmholtzPropagator_ofReal t hx, one_pow, Complex.ofReal_one]

/-- **Schwarz reflection unitarity** $f_t(z)\,\overline{f_t(\overline{z})} = 1$ throughout
`Complex.helmholtzPropagatorDomain`. -/
theorem helmholtzPropagator_mul_star_comp_star (t : ℝ) {z : ℂ}
    (hz : z ∈ helmholtzPropagatorDomain) :
    helmholtzPropagator t z * star (helmholtzPropagator t (star z)) = 1 :=
  PowerSeries.mul_star_comp_star_eq_one_of_analyticOnNhd
    isOpen_helmholtzPropagatorDomain isPreconnected_helmholtzPropagatorDomain
    zero_mem_helmholtzPropagatorDomain (fun _ hw ↦ star_mem_helmholtzPropagatorDomain_iff.mpr hw)
    (analyticOnNhd_helmholtzPropagator t)
    (fun _ hx ↦ helmholtzPropagator_mul_star_ofReal t
      (ofReal_mem_helmholtzPropagatorDomain_iff.mp hx)) z hz

end Complex

/-! ### 2. Taylor power series, three-term recurrence, unitarity, and unit-disc convergence -/

namespace PowerSeries

/-- Taylor coefficients $c_k(t) = f_t^{(k)}(0) / k!$ of `Complex.helmholtzPropagator t` at $0$. -/
noncomputable def helmholtzPropagatorCoeff (t : ℝ) (k : ℕ) : ℂ :=
  iteratedDeriv k (Complex.helmholtzPropagator t) 0 / (k.factorial : ℂ)

theorem helmholtzPropagatorCoeff_def (t : ℝ) (k : ℕ) :
    helmholtzPropagatorCoeff t k =
      iteratedDeriv k (Complex.helmholtzPropagator t) 0 / (k.factorial : ℂ) := by rfl

/-- Formal Taylor power series
$F_t(X) = \sum_{k \ge 0} c_k(t) X^k \in \mathbb{C}\llbracket X \rrbracket$
of the Helmholtz square-root propagator. -/
noncomputable def helmholtzPropagatorSeries (t : ℝ) : ℂ⟦X⟧ :=
  PowerSeries.mk (helmholtzPropagatorCoeff t)

theorem helmholtzPropagatorSeries_def (t : ℝ) :
    helmholtzPropagatorSeries t = PowerSeries.mk (helmholtzPropagatorCoeff t) := by rfl

@[simp, grind =]
theorem coeff_helmholtzPropagatorSeries (t : ℝ) (k : ℕ) :
    (helmholtzPropagatorSeries t).coeff k = helmholtzPropagatorCoeff t k := by
  rw [helmholtzPropagatorSeries_def, PowerSeries.coeff_mk]

@[simp, grind =]
theorem helmholtzPropagatorCoeff_zero (t : ℝ) : helmholtzPropagatorCoeff t 0 = 1 := by
  simp [helmholtzPropagatorCoeff_def]

/-- At zero propagation step $t = 0$, $c_k(0) = \delta_{0,k}$. -/
@[simp, grind =]
theorem helmholtzPropagatorCoeff_zero_left (k : ℕ) :
    helmholtzPropagatorCoeff 0 k = if k = 0 then 1 else 0 := by
  rw [helmholtzPropagatorCoeff_def,
    show Complex.helmholtzPropagator 0 = fun _ : ℂ ↦ (1 : ℂ) from
      funext Complex.helmholtzPropagator_zero_left,
    iteratedDeriv_const]
  by_cases hk : k = 0 <;> simp [hk]

/-- First Taylor coefficient $c_1(t) = \mathrm{i}\,t / 2$. -/
theorem helmholtzPropagatorCoeff_one (t : ℝ) :
    helmholtzPropagatorCoeff t 1 = Complex.I * (t : ℂ) / 2 := by
  rw [helmholtzPropagatorCoeff_def, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one]
  rw [(Complex.hasDerivAt_helmholtzPropagator t Complex.zero_mem_helmholtzPropagatorDomain).deriv]
  simp

private lemma iteratedDeriv_one_add_zero (j : ℕ) :
    iteratedDeriv j (fun z : ℂ ↦ 1 + z) 0 = if j = 0 then 1 else if j = 1 then 1 else 0 := by
  have hd : deriv (fun z : ℂ ↦ 1 + z) = fun _ : ℂ ↦ (1 : ℂ) :=
    funext fun z ↦ (by simpa using (hasDerivAt_id z).const_add (1 : ℂ) :
      HasDerivAt (fun w : ℂ ↦ 1 + w) 1 z).deriv
  rcases j with _ | _ | j
  · simp
  · rw [iteratedDeriv_one, hd]; simp
  · rw [iteratedDeriv_succ', hd, iteratedDeriv_const]; simp

/-- **Three-term linear recurrence** for the Helmholtz propagator Taylor coefficients:
$4(k + 2)(k + 1)\,c_{k+2}(t) + 2(2k + 1)(k + 1)\,c_{k+1}(t) + t^2 c_k(t) = 0$ for all
$k \in \mathbb{N}$. -/
theorem helmholtzPropagatorCoeff_recurrence (t : ℝ) (k : ℕ) :
    4 * (k + 2 : ℂ) * (k + 1 : ℂ) * helmholtzPropagatorCoeff t (k + 2) +
      2 * (2 * (k : ℂ) + 1) * (k + 1 : ℂ) * helmholtzPropagatorCoeff t (k + 1) +
      (t : ℂ) ^ 2 * helmholtzPropagatorCoeff t k = 0 := by
  let f : ℂ → ℂ := Complex.helmholtzPropagator t
  let U : Set ℂ := Complex.helmholtzPropagatorDomain
  have hU : IsOpen U := Complex.isOpen_helmholtzPropagatorDomain
  have h0 : (0 : ℂ) ∈ U := Complex.zero_mem_helmholtzPropagatorDomain
  have hf_an : AnalyticOnNhd ℂ f U := Complex.analyticOnNhd_helmholtzPropagator t
  have hdf_an : AnalyticOnNhd ℂ (deriv f) U :=
    (Complex.analyticOnNhd_iff_differentiableOn hU).mpr (hf_an.differentiableOn.deriv hU)
  have hd2f_an : AnalyticOnNhd ℂ (deriv (deriv f)) U :=
    (Complex.analyticOnNhd_iff_differentiableOn hU).mpr (hdf_an.differentiableOn.deriv hU)
  let g1 : ℂ → ℂ := fun z ↦ (1 + z) * deriv (deriv f) z
  let g2 : ℂ → ℂ := fun z ↦ 4 * g1 z
  let g3 : ℂ → ℂ := fun z ↦ 2 * deriv f z
  let g4 : ℂ → ℂ := fun z ↦ (t : ℂ) ^ 2 * f z
  let L : ℂ → ℂ := g2 + (g3 + g4)
  have hL_eq : Set.EqOn L (fun _ : ℂ ↦ (0 : ℂ)) U := fun z hz ↦ by
    change 4 * ((1 + z) * deriv (deriv f) z) + (2 * deriv f z + (t : ℂ) ^ 2 * f z) = 0
    dsimp only [f]; linear_combination Complex.helmholtzPropagator_second_order_ode t hz
  have hiter := hL_eq.iteratedDeriv_of_isOpen hU k h0
  rw [iteratedDeriv_const, ite_self] at hiter
  have h1z_cd : ContDiffAt ℂ k (fun z : ℂ ↦ 1 + z) 0 :=
    (contDiff_const.add contDiff_id).contDiffAt
  have hf_cd : ContDiffAt ℂ k f 0 := (hf_an 0 h0).contDiffAt
  have hdf_cd : ContDiffAt ℂ k (deriv f) 0 := (hdf_an 0 h0).contDiffAt
  have hd2f_cd : ContDiffAt ℂ k (deriv (deriv f)) 0 := (hd2f_an 0 h0).contDiffAt
  have hmul_cd : ContDiffAt ℂ k g1 0 := h1z_cd.mul hd2f_cd
  have hg2_cd : ContDiffAt ℂ k g2 0 := contDiffAt_const.mul hmul_cd
  have hg3_cd : ContDiffAt ℂ k g3 0 := contDiffAt_const.mul hdf_cd
  have hg4_cd : ContDiffAt ℂ k g4 0 := contDiffAt_const.mul hf_cd
  let g34 : ℂ → ℂ := g3 + g4
  have hg34_cd : ContDiffAt ℂ k g34 0 := hg3_cd.add hg4_cd
  have hiter_L : iteratedDeriv k L 0 =
      4 * iteratedDeriv k g1 0 +
        (2 * iteratedDeriv k (deriv f) 0 + (t : ℂ) ^ 2 * iteratedDeriv k f 0) := by
    change iteratedDeriv k (g2 + g34) 0 = _
    rw [iteratedDeriv_add hg2_cd hg34_cd]
    change iteratedDeriv k g2 0 + iteratedDeriv k (g3 + g4) 0 = _
    rw [iteratedDeriv_add hg3_cd hg4_cd]
    dsimp only [g2, g3, g4]
    rw [iteratedDeriv_const_mul _ hmul_cd, iteratedDeriv_const_mul _ hdf_cd,
      iteratedDeriv_const_mul _ hf_cd]
  have hprod : iteratedDeriv k g1 0 =
      iteratedDeriv (k + 2) f 0 + (k : ℂ) * iteratedDeriv (k + 1) f 0 := by
    change iteratedDeriv k ((fun z : ℂ ↦ 1 + z) * deriv (deriv f)) 0 = _
    rw [iteratedDeriv_mul h1z_cd hd2f_cd]
    rcases k with _ | m
    · simp [iteratedDeriv_succ']
    · rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have htail : ∑ i ∈ Finset.range m,
          ((m + 1).choose (i + 2) : ℂ) * iteratedDeriv (i + 2) (fun z : ℂ ↦ 1 + z) 0 *
            iteratedDeriv (m + 1 - (i + 2)) (deriv (deriv f)) 0 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [iteratedDeriv_one_add_zero (i + 2)]; simp
      rw [htail, zero_add, iteratedDeriv_one_add_zero 0, iteratedDeriv_one_add_zero 1]
      simp only [↓reduceIte, one_ne_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
        Nat.sub_zero, Nat.add_sub_cancel, zero_add, mul_one, Nat.choose_one_right, Nat.cast_add]
      rw [← iteratedDeriv_succ', ← iteratedDeriv_succ', ← iteratedDeriv_succ',
        ← iteratedDeriv_succ']
      ring
  rw [hiter_L, hprod, ← iteratedDeriv_succ'] at hiter
  have hk_fac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hf1 : ((k + 1).factorial : ℂ) = (k + 1 : ℂ) * (k.factorial : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hf2 : ((k + 2).factorial : ℂ) = (k + 2 : ℂ) * (k + 1 : ℂ) * (k.factorial : ℂ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hk1 : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hk2 : (k + 2 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + 1)
  simp only [helmholtzPropagatorCoeff_def, hf1, hf2]
  change 4 * (k + 2 : ℂ) * (k + 1 : ℂ) *
        (iteratedDeriv (k + 2) f 0 /
          ((k + 2 : ℂ) * (k + 1 : ℂ) * (k.factorial : ℂ))) +
      2 * (2 * (k : ℂ) + 1) * (k + 1 : ℂ) *
        (iteratedDeriv (k + 1) f 0 / ((k + 1 : ℂ) * (k.factorial : ℂ))) +
      (t : ℂ) ^ 2 * (iteratedDeriv k f 0 / (k.factorial : ℂ)) = 0
  field_simp [hk_fac, hk1, hk2]
  linear_combination hiter

/-- Second Taylor coefficient $c_2(t) = (-\mathrm{i}\,t - t^2) / 8$. -/
theorem helmholtzPropagatorCoeff_two (t : ℝ) :
    helmholtzPropagatorCoeff t 2 = (-Complex.I * (t : ℂ) - (t : ℂ) ^ 2) / 8 := by
  have h := helmholtzPropagatorCoeff_recurrence t 0
  rw [helmholtzPropagatorCoeff_zero, helmholtzPropagatorCoeff_one] at h
  norm_num at h; linear_combination (1 / 8 : ℂ) * h

/-- Third Taylor coefficient $c_3(t) = (3\mathrm{i}\,t + 3t^2 - \mathrm{i}\,t^3) / 48$. -/
theorem helmholtzPropagatorCoeff_three (t : ℝ) :
    helmholtzPropagatorCoeff t 3 =
      (3 * Complex.I * (t : ℂ) + 3 * (t : ℂ) ^ 2 - Complex.I * (t : ℂ) ^ 3) / 48 := by
  have h := helmholtzPropagatorCoeff_recurrence t 1
  rw [helmholtzPropagatorCoeff_one, helmholtzPropagatorCoeff_two] at h
  norm_num at h; linear_combination (1 / 24 : ℂ) * h

/-- Fourth Taylor coefficient
$c_4(t) = (-15\mathrm{i}\,t - 15t^2 + 6\mathrm{i}\,t^3 + t^4) / 384$. -/
theorem helmholtzPropagatorCoeff_four (t : ℝ) :
    helmholtzPropagatorCoeff t 4 =
      (-15 * Complex.I * (t : ℂ) - 15 * (t : ℂ) ^ 2 +
        6 * Complex.I * (t : ℂ) ^ 3 + (t : ℂ) ^ 4) / 384 := by
  have h := helmholtzPropagatorCoeff_recurrence t 2
  rw [helmholtzPropagatorCoeff_two, helmholtzPropagatorCoeff_three] at h
  norm_num at h; linear_combination (1 / 48 : ℂ) * h

/-- **Formal conjugate-unitarity** of the Helmholtz square-root propagator power series:
$F_t(X)\,\overline{F_t}(X) = 1$ in $\mathbb{C}\llbracket X \rrbracket$. -/
theorem isConjUnitary_helmholtzPropagatorSeries (t : ℝ) :
    IsConjUnitary (helmholtzPropagatorSeries t) := by
  rw [helmholtzPropagatorSeries_def]
  exact (isConjUnitary_of_analyticOnNhd
    Complex.isOpen_helmholtzPropagatorDomain Complex.isPreconnected_helmholtzPropagatorDomain
    Complex.zero_mem_helmholtzPropagatorDomain
    (fun _ hw ↦ Complex.star_mem_helmholtzPropagatorDomain_iff.mpr hw)
    (Complex.analyticOnNhd_helmholtzPropagator t)
    (fun _ hx ↦ Complex.helmholtzPropagator_mul_star_ofReal t
      (Complex.ofReal_mem_helmholtzPropagatorDomain_iff.mp hx))).2

/-- Cauchy-product Kronecker-delta identity $\sum_{k+\ell=m} c_k(t)\,\overline{c_\ell(t)} =
\delta_{0,m}$ for the Helmholtz propagator Taylor coefficients. -/
theorem sum_antidiagonal_helmholtzPropagatorCoeff (t : ℝ) (m : ℕ) :
    (∑ kl ∈ Finset.antidiagonal m,
      helmholtzPropagatorCoeff t kl.1 * star (helmholtzPropagatorCoeff t kl.2)) =
      if m = 0 then 1 else 0 := by
  simpa using (isConjUnitary_iff_coeff (helmholtzPropagatorSeries t)).mp
    (isConjUnitary_helmholtzPropagatorSeries t) m

/-- Range-sum form $\sum_{k=0}^m c_k(t)\,\overline{c_{m-k}(t)} = \delta_{0,m}$ of Taylor
unitarity. -/
theorem sum_range_helmholtzPropagatorCoeff (t : ℝ) (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1),
      helmholtzPropagatorCoeff t k * star (helmholtzPropagatorCoeff t (m - k))) =
      if m = 0 then 1 else 0 := by
  simpa using (isConjUnitary_iff_sum_range (helmholtzPropagatorSeries t)).mp
    (isConjUnitary_helmholtzPropagatorSeries t) m

/-- **Unit-disc Taylor series convergence**: $\sum_{k=0}^\infty c_k(t)\,z^k = f_t(z)$ for every
$z \in \mathbb{C}$ with $\|z\| < 1$. -/
theorem hasSum_helmholtzPropagatorCoeff (t : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ ↦ helmholtzPropagatorCoeff t k * z ^ k)
      (Complex.helmholtzPropagator t z) := by
  have hdiff : DifferentiableOn ℂ (Complex.helmholtzPropagator t) (Metric.ball (0 : ℂ) 1) :=
    (Complex.differentiableOn_helmholtzPropagator t).mono
      Complex.ball_zero_one_subset_helmholtzPropagatorDomain
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by rwa [Metric.mem_ball, dist_zero_right]
  refine (Complex.hasSum_taylorSeries_on_ball hdiff hz_ball).congr_fun fun k ↦ ?_
  rw [helmholtzPropagatorCoeff_def, sub_zero, smul_eq_mul, smul_eq_mul]; ring

/-- `tsum` form of unit-disc Taylor convergence:
$\sum'_{k} c_k(t)\,z^k = f_t(z)$ for $\|z\| < 1$. -/
theorem tsum_helmholtzPropagatorCoeff (t : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' k : ℕ, helmholtzPropagatorCoeff t k * z ^ k) = Complex.helmholtzPropagator t z :=
  (hasSum_helmholtzPropagatorCoeff t hz).tsum_eq

end PowerSeries
