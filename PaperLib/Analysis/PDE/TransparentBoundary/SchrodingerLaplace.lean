module

public import PaperLib.Analysis.PDE.TransparentBoundary.LaplaceEvolution

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Laplace-Domain Reduction of the Time-Dependent Schrödinger Equation

This module establishes the Laplace-domain reduction of the one-dimensional time-dependent
Schrödinger equation $\mathrm{i}\,\partial_t u + \partial_x^2 u = V u$ and its exterior
constant-potential ordinary differential equation under standard Lean axioms:

1. **General Laplace-transformed Schrödinger equation**: combining
   `PaleyWiener.oneSidedLaplace_deriv_eq` with `PaleyWiener.second_deriv_oneSidedLaplace_param`
   transforms $\mathrm{i}\,\partial_t u + \partial_x^2 u = V u$ on $U \times (0, \infty)$ into the
   spatial Laplace-domain equation (`PDE.laplace_schrodinger_pde_eq`), and specializes under
   vanishing initial data $u(x, 0) = 0$ and constant real potential $V_0 \in \mathbb{R}$ to the
   exterior second-order ODE $\partial_x^2 \hat{u}(x, s) = (-\mathrm{i} s + V_0)\,\hat{u}(x, s)$
   (`PDE.exterior_laplace_ode_of_schrodinger`).
2. **Standing-wave, wavepacket, and abscissa witnesses**: standing-wave verification for
   $u(x, t) = \mathrm{e}^{-\mathrm{i} t} \sin x$ (`PDE.laplace_schrodinger_standingWave_witness`),
   the complexified fundamental-solution wavepacket `PDE.schrodingerWavepacket` (with API lemmas
   `PDE.schrodingerWavepacket_def`, `PDE.schrodingerWavepacket_of_pos`, and
   `PDE.schrodingerWavepacket_of_nonpos`) providing a nonzero zero-initial-data solution on
   $(-1/2, 1/2)$ (`PDE.exterior_laplace_ode_wavepacket_witness`), and an abscissa boundary
   counterexample at $s = 0$ (`PDE.laplace_schrodinger_pde_ne_at_abscissa`).

## Main declarations

* `PDE.laplace_schrodinger_pde_eq`, `PDE.exterior_laplace_ode_of_schrodinger`
* `PDE.laplace_schrodinger_standingWave_witness`
* `PDE.schrodingerWavepacket`, `PDE.schrodingerWavepacket_def`,
  `PDE.schrodingerWavepacket_of_pos`, `PDE.schrodingerWavepacket_of_nonpos`,
  `PDE.exterior_laplace_ode_wavepacket_witness`
* `PDE.laplace_schrodinger_pde_ne_at_abscissa`
-/

public section

open Filter MeasureTheory Set Topology

namespace PDE

/-! ### 1. Measurability and Integrability Helpers -/

private lemma hasDerivAt_cexp_const_mul_ofReal (c : ℂ) (t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (c * (y : ℂ))) (c * Complex.exp (c * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun z : ℂ ↦ Complex.exp (c * z)) (Complex.exp (c * t) * c) (t : ℂ) :=
    (Complex.hasDerivAt_exp (c * (t : ℂ))).comp (t : ℂ) (hasDerivAt_const_mul c)
  convert h1.comp_ofReal using 1; ring

private lemma hasDerivAt_csin_ofReal (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.sin (y : ℂ)) (Complex.cos (x : ℂ)) x :=
  (Complex.hasDerivAt_sin (x : ℂ)).comp_ofReal

private lemma hasDerivAt_ccos_ofReal (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.cos (y : ℂ)) (-Complex.sin (x : ℂ)) x :=
  (Complex.hasDerivAt_cos (x : ℂ)).comp_ofReal

private lemma integrableOn_exp_neg_mul_of_exp_bound {f : ℝ → ℂ} {M σ₀ : ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))))
    (hf_bound : ∀ t ∈ Ioi (0 : ℝ), ‖f t‖ ≤ M * Real.exp (σ₀ * t))
    {s : ℂ} (hs : σ₀ < s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * f t) (Ioi (0 : ℝ)) volume := by
  have h_int : IntegrableOn (fun t : ℝ ↦ M * Real.exp (-(s.re - σ₀) * t)) (Ioi 0) volume :=
    (exp_neg_integrableOn_Ioi 0 (sub_pos.mpr hs)).const_mul M
  have h_meas : AEStronglyMeasurable (fun t : ℝ ↦ Complex.exp (-s * t) * f t)
      (volume.restrict (Ioi (0 : ℝ))) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-s * t)).aestronglyMeasurable.mul hf_meas
  refine h_int.mono' h_meas (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
  rw [norm_mul, Complex.norm_exp, show (-s * (t : ℂ)).re = -s.re * t by simp]
  calc Real.exp (-s.re * t) * ‖f t‖
    _ ≤ Real.exp (-s.re * t) * (M * Real.exp (σ₀ * t)) :=
      mul_le_mul_of_nonneg_left (hf_bound t ht) (Real.exp_pos _).le
    _ = M * Real.exp (-(s.re - σ₀) * t) := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

private lemma aestronglyMeasurable_of_hasDerivAt_open {U : Set ℝ} (hU : IsOpen U)
    {w wx : ℝ → ℝ → ℂ}
    (hw_meas : ∀ x ∈ U, AEStronglyMeasurable (w x) (volume.restrict (Ioi (0 : ℝ))))
    (hw_deriv : ∀ x ∈ U, ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun y ↦ w y t) (wx x t) x)
    {x : ℝ} (hx : x ∈ U) :
    AEStronglyMeasurable (wx x) (volume.restrict (Ioi (0 : ℝ))) := by
  obtain ⟨δ, hδ_pos, hδU⟩ := Metric.isOpen_iff.mp hU x hx
  let N₀ : ℕ := Nat.ceil (2 / δ) + 1
  let step : ℕ → ℝ := fun n ↦ (n : ℝ) + ((N₀ : ℝ) + 1)
  have hstep_pos : ∀ n : ℕ, 0 < step n := fun n ↦ by dsimp [step, N₀]; positivity
  have hx_mem : ∀ n : ℕ, x + (step n)⁻¹ ∈ U := fun n ↦ hδU <| by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (inv_pos.mpr (hstep_pos n))]
    have hN_ge : 2 / δ ≤ step n :=
      (Nat.le_ceil _).trans (by dsimp [step, N₀]; norm_cast; omega)
    exact (inv_anti₀ (by positivity) hN_ge).trans_lt (by rw [inv_div]; exact half_lt_self hδ_pos)
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun n ↦ ((hw_meas _ (hx_mem n)).sub (hw_meas x hx)).const_mul (step n : ℂ)) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
  have hstep : Tendsto (fun n : ℕ ↦ (step n)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop ((N₀ : ℝ) + 1) tendsto_natCast_atTop_atTop),
      Filter.Eventually.of_forall fun n ↦ mem_Ioi.mpr (inv_pos.mpr (hstep_pos n))⟩
  refine ((hw_deriv x hx t ht).tendsto_slope_zero_right.comp hstep).congr fun n ↦ ?_
  rw [Function.comp_apply, inv_inv, Complex.real_smul]; rfl

/-! ### 2. Laplace-Domain Reduction of the Schrödinger Equation -/

/-- Laplace-domain transformation of the one-dimensional time-dependent Schrödinger equation
$\mathrm{i}\,\partial_t u + \partial_x^2 u = V u$ on $U \times (0, \infty)$ under uniform
exponential growth abscissa $\sigma_0$. -/
theorem laplace_schrodinger_pde_eq (U : Set ℝ) (hU : IsOpen U)
    (u ut uxx : ℝ → ℝ → ℂ) (V : ℝ → ℝ → ℝ) (M σ₀ : ℝ)
    (hu_t_cont : ∀ x ∈ U, ContinuousOn (u x) (Set.Ici 0))
    (hu_t_deriv : ∀ x ∈ U, ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (u x) (ut x t) t)
    (hut_meas : ∀ x ∈ U,
      MeasureTheory.AEStronglyMeasurable (ut x) (MeasureTheory.volume.restrict (Set.Ioi 0)))
    (hu_x_diff : ∀ x ∈ U, ∀ t ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hux_x_deriv : ∀ x ∈ U, ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun y ↦ deriv (fun z ↦ u z t) y) (uxx x t) x)
    (hu_bound : ∀ x ∈ U, ∀ t ∈ Set.Ioi (0 : ℝ), ‖u x t‖ ≤ M * Real.exp (σ₀ * t))
    (hut_bound : ∀ x ∈ U, ∀ t ∈ Set.Ioi (0 : ℝ), ‖ut x t‖ ≤ M * Real.exp (σ₀ * t))
    (hux_bound : ∀ x ∈ U, ∀ t ∈ Set.Ioi (0 : ℝ),
      ‖deriv (fun y ↦ u y t) x‖ ≤ M * Real.exp (σ₀ * t))
    (huxx_bound : ∀ x ∈ U, ∀ t ∈ Set.Ioi (0 : ℝ), ‖uxx x t‖ ≤ M * Real.exp (σ₀ * t))
    (hpde : ∀ x ∈ U, ∀ t ∈ Set.Ioi (0 : ℝ),
      Complex.I * ut x t + uxx x t = (V x t : ℂ) * u x t)
    {s : ℂ} (hs : σ₀ < s.re) {x : ℝ} (hx : x ∈ U) :
    Complex.I * s * PaleyWiener.oneSidedLaplace (u x) s +
        deriv (deriv (fun y ↦ PaleyWiener.oneSidedLaplace (u y) s)) x -
        Complex.I * u x 0 =
      PaleyWiener.oneSidedLaplace (fun t ↦ (V x t : ℂ) * u x t) s := by
  have hu_meas : ∀ y ∈ U, AEStronglyMeasurable (u y) (volume.restrict (Ioi (0 : ℝ))) :=
    fun y hy ↦ ((hu_t_cont y hy).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hux_meas : ∀ y ∈ U,
      AEStronglyMeasurable (fun t ↦ deriv (fun z ↦ u z t) y) (volume.restrict (Ioi (0 : ℝ))) :=
    fun y hy ↦ aestronglyMeasurable_of_hasDerivAt_open hU hu_meas
      (fun z hz t ht ↦ (hu_x_diff z hz t ht).hasDerivAt) hy
  have huxx_meas := aestronglyMeasurable_of_hasDerivAt_open hU hux_meas hux_x_deriv hx
  have ht_ibp := PaleyWiener.oneSidedLaplace_deriv_eq (u x) (ut x) M σ₀
    (hu_t_cont x hx) (hu_t_deriv x hx) (hut_meas x hx) (hu_bound x hx) (hut_bound x hx) hs
  have hx_second := PaleyWiener.second_deriv_oneSidedLaplace_param U hU
    u (fun y t ↦ deriv (fun z ↦ u z t) y) uxx M σ₀
    hu_meas (fun y hy t ht ↦ (hu_x_diff y hy t ht).hasDerivAt) hux_x_deriv
    hu_bound hux_bound huxx_bound hs hx
  have hint_ut := integrableOn_exp_neg_mul_of_exp_bound (hut_meas x hx) (hut_bound x hx) hs
  have hint_uxx := integrableOn_exp_neg_mul_of_exp_bound huxx_meas (huxx_bound x hx) hs
  have hpde_int : PaleyWiener.oneSidedLaplace (fun t ↦ (V x t : ℂ) * u x t) s =
      Complex.I * PaleyWiener.oneSidedLaplace (ut x) s +
        PaleyWiener.oneSidedLaplace (uxx x) s := by
    simp only [PaleyWiener.oneSidedLaplace_def]
    have hcongr : EqOn (fun t : ℝ ↦ Complex.exp (-s * t) * ((V x t : ℂ) * u x t))
        (fun t : ℝ ↦ Complex.I * (Complex.exp (-s * t) * ut x t) +
          Complex.exp (-s * t) * uxx x t) (Ioi (0 : ℝ)) := fun t ht ↦ by
      dsimp only; rw [← hpde x hx t ht]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_add (hint_ut.const_mul Complex.I) hint_uxx, integral_const_mul]
  rw [hpde_int, ht_ibp, hx_second]; ring

/-- Exterior Laplace-domain ODE reduction: when $u(x, 0) = 0$ and the real potential
$V(x, t) = V_0$ is constant on $U \times (0, \infty)$, the Laplace transform satisfies
$\partial_x^2 \hat{u}(x, s) = (-\mathrm{i} s + V_0)\,\hat{u}(x, s)$ for all $x \in U$ and
$\mathrm{Re}(s) > \sigma_0$. -/
theorem exterior_laplace_ode_of_schrodinger (U : Set ℝ) (hU : IsOpen U)
    (u ut uxx : ℝ → ℝ → ℂ) (V₀ : ℝ) (M σ₀ : ℝ)
    (hu_zero : ∀ x ∈ U, u x 0 = 0)
    (hu_t_cont : ∀ x ∈ U, ContinuousOn (u x) (Set.Ici 0))
    (hu_t_deriv : ∀ x ∈ U, ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (u x) (ut x t) t)
    (hut_meas : ∀ x ∈ U,
      MeasureTheory.AEStronglyMeasurable (ut x) (MeasureTheory.volume.restrict (Set.Ioi 0)))
    (hu_x_diff : ∀ x ∈ U, ∀ t ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hux_x_deriv : ∀ x ∈ U, ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun y ↦ deriv (fun z ↦ u z t) y) (uxx x t) x)
    (hu_bound : ∀ x ∈ U, ∀ t ∈ Set.Ioi (0 : ℝ), ‖u x t‖ ≤ M * Real.exp (σ₀ * t))
    (hut_bound : ∀ x ∈ U, ∀ t ∈ Set.Ioi (0 : ℝ), ‖ut x t‖ ≤ M * Real.exp (σ₀ * t))
    (hux_bound : ∀ x ∈ U, ∀ t ∈ Set.Ioi (0 : ℝ),
      ‖deriv (fun y ↦ u y t) x‖ ≤ M * Real.exp (σ₀ * t))
    (huxx_bound : ∀ x ∈ U, ∀ t ∈ Set.Ioi (0 : ℝ), ‖uxx x t‖ ≤ M * Real.exp (σ₀ * t))
    (hpde : ∀ x ∈ U, ∀ t ∈ Set.Ioi (0 : ℝ),
      Complex.I * ut x t + uxx x t = (V₀ : ℂ) * u x t)
    {s : ℂ} (hs : σ₀ < s.re) {x : ℝ} (hx : x ∈ U) :
    deriv (deriv (fun y ↦ PaleyWiener.oneSidedLaplace (u y) s)) x =
      (-Complex.I * s + (V₀ : ℂ)) * PaleyWiener.oneSidedLaplace (u x) s := by
  have hpde_eq := laplace_schrodinger_pde_eq U hU u ut uxx (fun _ _ ↦ V₀) M σ₀
    hu_t_cont hu_t_deriv hut_meas hu_x_diff hux_x_deriv
    hu_bound hut_bound hux_bound huxx_bound hpde hs hx
  have hpot : PaleyWiener.oneSidedLaplace (fun t ↦ (V₀ : ℂ) * u x t) s =
      (V₀ : ℂ) * PaleyWiener.oneSidedLaplace (u x) s :=
    PaleyWiener.oneSidedLaplace_smul (V₀ : ℂ) (u x) s
  rw [hu_zero x hx, hpot] at hpde_eq
  linear_combination hpde_eq

/-! ### 3. Standing-Wave, Complexified Wavepacket, and Abscissa Witnesses -/

/-- Standing-wave positive witness for `PDE.laplace_schrodinger_pde_eq` using
$u(x, t) = \mathrm{e}^{-\mathrm{i} t} \sin x$ with zero potential $V = 0$ and $\sigma_0 = 0$. -/
theorem laplace_schrodinger_standingWave_witness (x : ℝ) {s : ℂ} (hs : 0 < s.re) :
    Complex.I * s * PaleyWiener.oneSidedLaplace
          (fun t : ℝ ↦ Complex.exp (-Complex.I * t) * Complex.sin x) s +
        deriv (deriv (fun y : ℝ ↦
          PaleyWiener.oneSidedLaplace
            (fun t : ℝ ↦ Complex.exp (-Complex.I * t) * Complex.sin y) s)) x -
        Complex.I * Complex.sin x = 0 := by
  let u : ℝ → ℝ → ℂ := fun y t ↦ Complex.exp (-Complex.I * t) * Complex.sin y
  let ut : ℝ → ℝ → ℂ := fun y t ↦ -Complex.I * Complex.exp (-Complex.I * t) * Complex.sin y
  let uxx : ℝ → ℝ → ℂ := fun y t ↦ -(Complex.exp (-Complex.I * t) * Complex.sin y)
  have hexp_norm : ∀ t : ℝ, ‖Complex.exp (-Complex.I * (t : ℂ))‖ = 1 := fun t ↦ by
    rw [Complex.norm_exp]; simp
  have hu_t_deriv : ∀ y ∈ (univ : Set ℝ), ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (u y) (ut y t) t := fun y _ t _ ↦ by
    convert (hasDerivAt_cexp_const_mul_ofReal (-Complex.I) t).mul_const
      (Complex.sin (y : ℂ)) using 1
  have hu_x_diff : ∀ y ∈ (univ : Set ℝ), ∀ t ∈ Ioi (0 : ℝ),
      DifferentiableAt ℝ (fun z ↦ u z t) y := fun _ _ _ _ ↦ by dsimp [u]; fun_prop
  have hux_fn : ∀ t : ℝ, deriv (fun z : ℝ ↦ u z t) =
      fun y : ℝ ↦ Complex.exp (-Complex.I * t) * Complex.cos y := fun t ↦ by
    ext y; exact ((hasDerivAt_csin_ofReal y).const_mul (Complex.exp (-Complex.I * t))).deriv
  have hux_x_deriv : ∀ y ∈ (univ : Set ℝ), ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun z ↦ deriv (fun w ↦ u w t) z) (uxx y t) y := fun y _ t _ ↦ by
    rw [hux_fn t]
    convert (hasDerivAt_ccos_ofReal y).const_mul (Complex.exp (-Complex.I * t)) using 1
    dsimp [uxx]; ring
  have hu_bound : ∀ y ∈ (univ : Set ℝ), ∀ t ∈ Ioi (0 : ℝ),
      ‖u y t‖ ≤ 1 * Real.exp (0 * t) := fun y _ t _ ↦ by
    dsimp [u]
    rw [norm_mul, hexp_norm t, one_mul, zero_mul, Real.exp_zero, one_mul,
      ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_sin_le_one y
  have hut_bound : ∀ y ∈ (univ : Set ℝ), ∀ t ∈ Ioi (0 : ℝ),
      ‖ut y t‖ ≤ 1 * Real.exp (0 * t) := fun y _ t ht ↦ by
    rw [show ut y t = -Complex.I * u y t by dsimp [u, ut]; ring, norm_mul, norm_neg,
      Complex.norm_I, one_mul]
    exact hu_bound y (mem_univ y) t ht
  have hux_bound : ∀ y ∈ (univ : Set ℝ), ∀ t ∈ Ioi (0 : ℝ),
      ‖deriv (fun z ↦ u z t) y‖ ≤ 1 * Real.exp (0 * t) := fun y _ t _ ↦ by
    rw [hux_fn t]; dsimp only
    rw [norm_mul, hexp_norm t, one_mul, zero_mul, Real.exp_zero, one_mul,
      ← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one y
  have huxx_bound : ∀ y ∈ (univ : Set ℝ), ∀ t ∈ Ioi (0 : ℝ),
      ‖uxx y t‖ ≤ 1 * Real.exp (0 * t) := fun y _ t ht ↦ by
    dsimp [uxx]; rw [norm_neg]; exact hu_bound y (mem_univ y) t ht
  have hpde : ∀ y ∈ (univ : Set ℝ), ∀ t ∈ Ioi (0 : ℝ),
      Complex.I * ut y t + uxx y t = ((0 : ℝ) : ℂ) * u y t := fun y _ t _ ↦ by
    dsimp [u, ut, uxx]; simp only [zero_mul]
    calc Complex.I * (-Complex.I * Complex.exp (-Complex.I * t) * Complex.sin y) +
          -(Complex.exp (-Complex.I * t) * Complex.sin y)
      _ = (-(Complex.I * Complex.I) - 1) * (Complex.exp (-Complex.I * t) * Complex.sin y) := by
        ring
      _ = 0 := by rw [Complex.I_mul_I]; ring
  have hres := laplace_schrodinger_pde_eq univ isOpen_univ u ut uxx (fun _ _ ↦ 0) 1 0
    (fun _ _ ↦ by fun_prop) hu_t_deriv (fun _ _ ↦ by fun_prop) hu_x_diff hux_x_deriv
    hu_bound hut_bound hux_bound huxx_bound hpde hs (mem_univ x)
  have hzero : PaleyWiener.oneSidedLaplace (fun _ : ℝ ↦ (0 : ℂ)) s = 0 := by
    simp [PaleyWiener.oneSidedLaplace_def]
  simpa [u, hzero] using hres

/-- Complexified fundamental-solution wavepacket on $(-1/2, 1/2) \times [0, \infty)$:
$u(x, t) = t^{-1/2} \exp(\mathrm{i}(x + 1 + \mathrm{i})^2 / (4 t))$ for $t > 0$ and
$u(x, t) = 0$ for $t \le 0$. -/
noncomputable def schrodingerWavepacket (x t : ℝ) : ℂ :=
  if 0 < t then
    ((Real.sqrt t)⁻¹ : ℂ) *
      Complex.exp (Complex.I * ((x + 1 : ℂ) + Complex.I) ^ 2 / 4 / t)
  else 0

/-- Definitional formula for `PDE.schrodingerWavepacket`. -/
theorem schrodingerWavepacket_def (x t : ℝ) :
    schrodingerWavepacket x t =
      if 0 < t then
        ((Real.sqrt t)⁻¹ : ℂ) *
          Complex.exp (Complex.I * ((x + 1 : ℂ) + Complex.I) ^ 2 / 4 / t)
      else 0 := by
  rfl

/-- Evaluation of `PDE.schrodingerWavepacket` for positive time $t > 0$. -/
@[simp, grind =]
theorem schrodingerWavepacket_of_pos (x : ℝ) {t : ℝ} (ht : 0 < t) :
    schrodingerWavepacket x t =
      ((Real.sqrt t)⁻¹ : ℂ) *
        Complex.exp (Complex.I * ((x + 1 : ℂ) + Complex.I) ^ 2 / 4 / t) := by
  rw [schrodingerWavepacket_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

/-- Evaluation of `PDE.schrodingerWavepacket` for nonpositive time $t \le 0$. -/
@[simp, grind =]
theorem schrodingerWavepacket_of_nonpos (x : ℝ) {t : ℝ} (ht : t ≤ 0) :
    schrodingerWavepacket x t = 0 := by
  rw [schrodingerWavepacket_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)]

private noncomputable def wavepacketPhaseC (z : ℂ) : ℂ :=
  Complex.I * (z + 1 + Complex.I) ^ 2 / 4

private noncomputable def wavepacketPhase (x : ℝ) : ℂ :=
  wavepacketPhaseC (x : ℂ)

private lemma wavepacketPhase_re (x : ℝ) : (wavepacketPhase x).re = -(x + 1) / 2 := by
  dsimp [wavepacketPhase, wavepacketPhaseC]; simp [sq]; ring

private lemma hasDerivAt_wavepacketPhase_div (x t : ℝ) :
    HasDerivAt (fun z : ℂ ↦ wavepacketPhaseC z / (t : ℂ))
      ((Complex.I * ((x + 1 : ℂ) + Complex.I) / 2) / (t : ℂ)) (x : ℂ) := by
  have h1_c : HasDerivAt (fun z : ℂ ↦ z + 1 + Complex.I) 1 (x : ℂ) := by
    simpa using (hasDerivAt_id (x : ℂ)).add_const ((1 : ℂ) + Complex.I)
  have hp : HasDerivAt (fun z : ℂ ↦ Complex.I * (z + 1 + Complex.I) ^ 2 / 4)
      (Complex.I * (2 * (x + 1 + Complex.I) ^ 1 * 1) / 4) (x : ℂ) :=
    ((h1_c.pow 2).const_mul Complex.I).div_const (4 : ℂ)
  convert hp.div_const (t : ℂ) using 1
  · ext z; rfl
  · ring

private lemma exp_neg_inv_four_mul_le (n : ℕ) {t : ℝ} (ht : 0 < t) :
    Real.exp (-1 / (4 * t)) ≤ (Nat.factorial n : ℝ) * (4 * t) ^ n := by
  have h1 := Real.pow_div_factorial_le_exp (1 / (4 * t)) (by positivity) n
  rw [show (-1 : ℝ) / (4 * t) = -(1 / (4 * t)) from by ring, Real.exp_neg]
  exact (inv_anti₀ (by positivity) h1).trans_eq (by rw [inv_div, one_div, inv_pow, div_inv_eq_mul])

private lemma inv_pow_mul_sqrt_mul_exp_neg_le (k : ℕ) {t : ℝ} (ht : 0 < t) :
    (t ^ k * Real.sqrt t)⁻¹ * Real.exp (-1 / (4 * t)) ≤
      (Nat.factorial (k + 1) : ℝ) * 4 ^ (k + 1) := by
  rcases le_total t 1 with ht1 | ht1
  · have h2 := exp_neg_inv_four_mul_le (k + 1) ht
    have hsqrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    have hpow_ne : t ^ k ≠ 0 := pow_ne_zero k ht.ne'
    calc (t ^ k * Real.sqrt t)⁻¹ * Real.exp (-1 / (4 * t))
      _ ≤ (t ^ k * Real.sqrt t)⁻¹ * ((Nat.factorial (k + 1) : ℝ) * (4 * t) ^ (k + 1)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (Nat.factorial (k + 1) : ℝ) * 4 ^ (k + 1) * Real.sqrt t := by
        rw [show (4 * t) ^ (k + 1) = 4 ^ (k + 1) * (t ^ k * (Real.sqrt t) ^ 2) by
          rw [Real.sq_sqrt ht.le, mul_pow, pow_succ t k]]
        field_simp [hpow_ne, hsqrt_ne]
      _ ≤ (Nat.factorial (k + 1) : ℝ) * 4 ^ (k + 1) * 1 :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr ht1) (by positivity)
      _ = (Nat.factorial (k + 1) : ℝ) * 4 ^ (k + 1) := mul_one _
  · have hsq : 1 ≤ Real.sqrt t := Real.one_le_sqrt.mpr ht1
    have htk : 1 ≤ t ^ k := one_le_pow₀ ht1
    have hinv : (t ^ k * Real.sqrt t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    have hexp : Real.exp (-1 / (4 * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
    have hfac1 : (1 : ℝ) ≤ (Nat.factorial (k + 1) : ℝ) := mod_cast Nat.factorial_pos (k + 1)
    calc (t ^ k * Real.sqrt t)⁻¹ * Real.exp (-1 / (4 * t))
      _ ≤ 1 * 1 := mul_le_mul hinv hexp (Real.exp_pos _).le zero_le_one
      _ ≤ (Nat.factorial (k + 1) : ℝ) * 4 ^ (k + 1) :=
        mul_le_mul hfac1 (one_le_pow₀ (by norm_num)) zero_le_one (by positivity)

private lemma norm_exp_wavepacketPhase_div_le {x : ℝ} (hx : x ∈ Ioo (-1 / 2 : ℝ) (1 / 2))
    {t : ℝ} (ht : 0 < t) :
    ‖Complex.exp (wavepacketPhase x / t)‖ ≤ Real.exp (-1 / (4 * t)) := by
  rw [Complex.norm_exp, Complex.div_ofReal_re, wavepacketPhase_re]
  refine Real.exp_le_exp.mpr ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hx.1]

private lemma norm_wavepacket_shift_le {x : ℝ} (hx : x ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    ‖(x + 1 : ℂ) + Complex.I‖ ≤ 5 / 2 := by
  have hre : ‖(x + 1 : ℂ)‖ ≤ 3 / 2 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  calc ‖(x + 1 : ℂ) + Complex.I‖
    _ ≤ ‖(x + 1 : ℂ)‖ + ‖Complex.I‖ := norm_add_le _ _
    _ ≤ 5 / 2 := by rw [Complex.norm_I]; linarith

private lemma norm_two_term_wavepacket_le {a b : ℂ} {x t : ℝ}
    (hx : x ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) (ht : 0 < t) (ha : ‖a‖ ≤ 2) (hb : ‖b‖ ≤ 2) :
    ‖(a / ((t * Real.sqrt t : ℝ) : ℂ) + b / ((t ^ 2 * Real.sqrt t : ℝ) : ℂ)) *
        Complex.exp (wavepacketPhase x / t)‖ ≤ (2000 : ℝ) * Real.exp (0 * t) := by
  have hb1 : (t * Real.sqrt t)⁻¹ * Real.exp (-1 / (4 * t)) ≤ 32 := by
    have h := inv_pow_mul_sqrt_mul_exp_neg_le 1 ht
    rwa [pow_one, show (Nat.factorial 2 : ℝ) * 4 ^ 2 = 32 by norm_num [Nat.factorial]] at h
  have hb2 : (t ^ 2 * Real.sqrt t)⁻¹ * Real.exp (-1 / (4 * t)) ≤ 384 := by
    have h := inv_pow_mul_sqrt_mul_exp_neg_le 2 ht
    rwa [show (Nat.factorial 3 : ℝ) * 4 ^ 3 = 384 by norm_num [Nat.factorial]] at h
  rw [norm_mul, zero_mul, Real.exp_zero, mul_one]
  have hcoef : ‖a / ((t * Real.sqrt t : ℝ) : ℂ) + b / ((t ^ 2 * Real.sqrt t : ℝ) : ℂ)‖ ≤
      2 * (t * Real.sqrt t)⁻¹ + 2 * (t ^ 2 * Real.sqrt t)⁻¹ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_eq_mul_inv, div_eq_mul_inv]
    gcongr
  calc ‖a / ((t * Real.sqrt t : ℝ) : ℂ) + b / ((t ^ 2 * Real.sqrt t : ℝ) : ℂ)‖ *
        ‖Complex.exp (wavepacketPhase x / t)‖
    _ ≤ (2 * (t * Real.sqrt t)⁻¹ + 2 * (t ^ 2 * Real.sqrt t)⁻¹) * Real.exp (-1 / (4 * t)) :=
      mul_le_mul hcoef (norm_exp_wavepacketPhase_div_le hx ht) (norm_nonneg _) (by positivity)
    _ = 2 * ((t * Real.sqrt t)⁻¹ * Real.exp (-1 / (4 * t))) +
        2 * ((t ^ 2 * Real.sqrt t)⁻¹ * Real.exp (-1 / (4 * t))) := by ring
    _ ≤ 2 * 32 + 2 * 384 := by gcongr
    _ ≤ 2000 := by norm_num

/-- Nonzero zero-initial-data witness for `PDE.exterior_laplace_ode_of_schrodinger`: on
$U = (-1/2, 1/2)$ with $V_0 = 0$ and abscissa $\sigma_0 = 0$, `PDE.schrodingerWavepacket` vanishes
identically at $t = 0$, satisfies $\mathrm{i}\,\partial_t u + \partial_x^2 u = 0$ on
$U \times (0, \infty)$, obeys
$\partial_x^2 \hat{u}(x, s) = -\mathrm{i} s\,\hat{u}(x, s)$ for all $\mathrm{Re}(s) > 0$,
and has nonzero Laplace transform $\hat{u}(0, 1) \ne 0$. -/
theorem exterior_laplace_ode_wavepacket_witness :
    (∀ x ∈ Ioo (-1 / 2 : ℝ) (1 / 2), schrodingerWavepacket x 0 = 0) ∧
    (∀ {s : ℂ}, 0 < s.re → ∀ x ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      deriv (deriv (fun y ↦ PaleyWiener.oneSidedLaplace (schrodingerWavepacket y) s)) x =
        (-Complex.I * s + ((0 : ℝ) : ℂ)) *
          PaleyWiener.oneSidedLaplace (schrodingerWavepacket x) s) ∧
    PaleyWiener.oneSidedLaplace (schrodingerWavepacket 0) 1 ≠ 0 := by
  let U : Set ℝ := Ioo (-1 / 2 : ℝ) (1 / 2)
  let u := schrodingerWavepacket
  let ut : ℝ → ℝ → ℂ := fun x t ↦
    if 0 < t then
      (-(1 / (2 * (t * Real.sqrt t) : ℝ) : ℂ) -
        wavepacketPhase x / ((t ^ 2 * Real.sqrt t : ℝ) : ℂ)) *
        Complex.exp (wavepacketPhase x / t)
    else 0
  let ux_fn : ℝ → ℝ → ℂ := fun x t ↦
    if 0 < t then
      ((Complex.I * ((x + 1 : ℂ) + Complex.I) / 2) / ((t * Real.sqrt t : ℝ) : ℂ)) *
        Complex.exp (wavepacketPhase x / t)
    else 0
  let uxx : ℝ → ℝ → ℂ := fun x t ↦
    if 0 < t then
      ((Complex.I / 2 : ℂ) / ((t * Real.sqrt t : ℝ) : ℂ) +
        (Complex.I * ((x + 1 : ℂ) + Complex.I) / 2) ^ 2 /
          ((t ^ 2 * Real.sqrt t : ℝ) : ℂ)) *
        Complex.exp (wavepacketPhase x / t)
    else 0
  have hu_zero : ∀ x ∈ U, u x 0 = 0 := fun x _ ↦ by simp [u]
  have hu_eq_pos : ∀ x : ℝ, ∀ {t : ℝ}, 0 < t →
      u x t = ((Real.sqrt t)⁻¹ : ℂ) * Complex.exp (wavepacketPhase x / t) := fun x t ht ↦ by
    simp [u, schrodingerWavepacket_of_pos x ht, wavepacketPhase, wavepacketPhaseC]
  have hu_bound : ∀ x ∈ U, ∀ t ∈ Ioi (0 : ℝ),
      ‖u x t‖ ≤ (2000 : ℝ) * Real.exp (0 * t) := by
    intro x hx t ht; rw [mem_Ioi] at ht
    rw [hu_eq_pos x ht, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), zero_mul, Real.exp_zero, mul_one]
    have hb0 : (Real.sqrt t)⁻¹ * Real.exp (-1 / (4 * t)) ≤ 4 := by
      simpa [Nat.factorial] using inv_pow_mul_sqrt_mul_exp_neg_le 0 ht
    calc (Real.sqrt t)⁻¹ * ‖Complex.exp (wavepacketPhase x / t)‖
      _ ≤ (Real.sqrt t)⁻¹ * Real.exp (-1 / (4 * t)) :=
        mul_le_mul_of_nonneg_left (norm_exp_wavepacketPhase_div_le hx ht) (by positivity)
      _ ≤ 2000 := hb0.trans (by norm_num)
  have hu_t_cont : ∀ x ∈ U, ContinuousOn (u x) (Ici 0) := by
    intro x hx t ht
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
    · refine continuousWithinAt_Ioi_iff_Ici.mp ?_
      rw [ContinuousWithinAt, hu_zero x hx, tendsto_zero_iff_norm_tendsto_zero]
      have h_lim : Tendsto (fun y : ℝ ↦ 4 * Real.sqrt y) (𝓝[>] 0) (𝓝 0) := by
        simpa [ContinuousWithinAt] using
          (Real.continuous_sqrt.continuousWithinAt (s := Ioi 0) (x := 0)).const_mul 4
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h_lim
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with y hy
      rw [hu_eq_pos x hy.1, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      have h2 := exp_neg_inv_four_mul_le 1 hy.1
      simp only [Nat.factorial_one, Nat.cast_one, one_mul, pow_one] at h2
      calc (Real.sqrt y)⁻¹ * ‖Complex.exp (wavepacketPhase x / y)‖
        _ ≤ (Real.sqrt y)⁻¹ * Real.exp (-1 / (4 * y)) :=
          mul_le_mul_of_nonneg_left (norm_exp_wavepacketPhase_div_le hx hy.1) (by positivity)
        _ ≤ (Real.sqrt y)⁻¹ * (4 * y) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 4 * Real.sqrt y := by
          field_simp [(Real.sqrt_pos.mpr hy.1).ne']; exact (Real.sq_sqrt hy.1.le).symm
    · have hev : u x =ᶠ[𝓝 t] fun y : ℝ ↦
          ((Real.sqrt y)⁻¹ : ℂ) * Complex.exp (wavepacketPhase x / y) := by
        filter_upwards [isOpen_Ioi.mem_nhds ht_pos] with y hy; exact hu_eq_pos x hy
      have hcont1 : ContinuousAt (fun y : ℝ ↦ ((Real.sqrt y)⁻¹ : ℂ)) t :=
        (Complex.continuous_ofReal.continuousAt.comp Real.continuous_sqrt.continuousAt).inv₀
          (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht_pos).ne')
      have hcont2 : ContinuousAt (fun y : ℝ ↦ Complex.exp (wavepacketPhase x / y)) t :=
        Complex.continuous_exp.continuousAt.comp
          (continuousAt_const.div Complex.continuous_ofReal.continuousAt
            (Complex.ofReal_ne_zero.mpr ht_pos.ne'))
      exact ((hcont1.mul hcont2).congr hev.symm).continuousWithinAt
  have hu_t_deriv : ∀ x ∈ U, ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (u x) (ut x t) t := by
    intro x _ t ht; rw [mem_Ioi] at ht
    have hev : u x =ᶠ[𝓝 t] fun y : ℝ ↦
        ((Real.sqrt y)⁻¹ : ℂ) * Complex.exp (wavepacketPhase x / y) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with y hy; exact hu_eq_pos x hy
    have hsqrt_pos : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    have h1 : HasDerivAt (fun y : ℝ ↦ ((Real.sqrt y)⁻¹ : ℂ))
        (-(1 / (2 * (t * Real.sqrt t) : ℝ) : ℂ)) t := by
      convert Complex.ofRealCLM.hasDerivAt.scomp t
        ((Real.hasDerivAt_sqrt ht.ne').inv hsqrt_pos) using 1
      · ext y; simp [Complex.ofReal_inv]
      · simp only [Complex.ofRealCLM_apply, Complex.ofReal_one]
        rw [Real.sq_sqrt ht.le, Complex.real_smul, mul_one]; push_cast; ring
    have hdiv_c : HasDerivAt (fun z : ℂ ↦ wavepacketPhase x / z)
        (-wavepacketPhase x / ((t : ℂ) ^ 2)) (t : ℂ) := by
      convert (hasDerivAt_inv (Complex.ofReal_ne_zero.mpr ht.ne')).const_mul
        (wavepacketPhase x) using 1 <;> simp [div_eq_mul_inv]
    have hexp := ((Complex.hasDerivAt_exp (wavepacketPhase x / t)).comp (t : ℂ) hdiv_c).comp_ofReal
    convert (h1.mul hexp).congr_of_eventuallyEq hev using 1
    dsimp [ut]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]; push_cast
    have hsq : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht.le
    field_simp [ht.ne', hsqrt_pos]; ring
  have hut_meas : ∀ x ∈ U, AEStronglyMeasurable (ut x) (volume.restrict (Ioi (0 : ℝ))) := by
    intro x _
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    rw [mem_Ioi] at ht
    have hev : ut x =ᶠ[𝓝 t] fun y : ℝ ↦
        (-(1 / ((2 * (y * Real.sqrt y) : ℝ) : ℂ)) -
          wavepacketPhase x / ((y ^ 2 * Real.sqrt y : ℝ) : ℂ)) *
          Complex.exp (wavepacketPhase x / y) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with y hy
      dsimp [ut]; exact ite_eq_left_iff.mpr fun h ↦ absurd hy h
    have hc1 : ContinuousAt (fun y : ℝ ↦ ((2 * (y * Real.sqrt y) : ℝ) : ℂ)) t :=
      Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_const.mul (continuousAt_id.mul Real.continuous_sqrt.continuousAt))
    have hc2 : ContinuousAt (fun y : ℝ ↦ ((y ^ 2 * Real.sqrt y : ℝ) : ℂ)) t :=
      Complex.continuous_ofReal.continuousAt.comp
        ((continuousAt_id.pow 2).mul Real.continuous_sqrt.continuousAt)
    have hca : ContinuousAt (fun y : ℝ ↦
        (-(1 / ((2 * (y * Real.sqrt y) : ℝ) : ℂ)) -
          wavepacketPhase x / ((y ^ 2 * Real.sqrt y : ℝ) : ℂ)) *
          Complex.exp (wavepacketPhase x / y)) t :=
      (((continuousAt_const.div hc1 (Complex.ofReal_ne_zero.mpr (by positivity))).neg).sub
        (continuousAt_const.div hc2 (Complex.ofReal_ne_zero.mpr (by positivity)))).mul
        (Complex.continuous_exp.continuousAt.comp (continuousAt_const.div
          Complex.continuous_ofReal.continuousAt (Complex.ofReal_ne_zero.mpr ht.ne')))
    exact (hca.congr hev.symm).continuousWithinAt
  have hu_x_deriv : ∀ x ∈ U, ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun y ↦ u y t) (ux_fn x t) x := by
    intro x _ t ht; rw [mem_Ioi] at ht
    have hexp := ((Complex.hasDerivAt_exp (wavepacketPhase x / t)).comp (x : ℂ)
      (hasDerivAt_wavepacketPhase_div x t)).comp_ofReal
    convert hexp.const_mul ((Real.sqrt t)⁻¹ : ℂ) using 1
    · ext y; exact hu_eq_pos y ht
    · dsimp [ux_fn]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]; push_cast
      simp only [div_eq_mul_inv, mul_inv]; ring
  have hu_x_diff : ∀ x ∈ U, ∀ t ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (fun y ↦ u y t) x :=
    fun x hx t ht ↦ (hu_x_deriv x hx t ht).differentiableAt
  have hux_eq : ∀ x ∈ U, ∀ t ∈ Ioi (0 : ℝ), deriv (fun y ↦ u y t) x = ux_fn x t :=
    fun x hx t ht ↦ (hu_x_deriv x hx t ht).deriv
  have hux_x_deriv : ∀ x ∈ U, ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun y ↦ deriv (fun z ↦ u z t) y) (uxx x t) x := by
    intro x hx t ht
    have hev : (fun y ↦ deriv (fun z ↦ u z t) y) =ᶠ[𝓝 x] fun y ↦ ux_fn y t := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy; exact hux_eq y hy t ht
    rw [mem_Ioi] at ht
    have h1_c : HasDerivAt (fun z : ℂ ↦ z + 1 + Complex.I) 1 (x : ℂ) := by
      simpa using (hasDerivAt_id (x : ℂ)).add_const ((1 : ℂ) + Complex.I)
    have hdiv1_c : HasDerivAt (fun z : ℂ ↦
        (Complex.I * (z + 1 + Complex.I) / 2) / ((t * Real.sqrt t : ℝ) : ℂ))
        ((Complex.I / 2 : ℂ) / ((t * Real.sqrt t : ℝ) : ℂ)) (x : ℂ) := by
      convert ((h1_c.const_mul Complex.I).div_const (2 : ℂ)).div_const
        ((t * Real.sqrt t : ℝ) : ℂ) using 1; ring
    have hexp_c := (Complex.hasDerivAt_exp (wavepacketPhase x / t)).comp (x : ℂ)
      (hasDerivAt_wavepacketPhase_div x t)
    refine (((hdiv1_c.mul hexp_c).comp_ofReal).congr_of_eventuallyEq
      (hev.trans (Filter.Eventually.of_forall fun y ↦ ?_))).congr_deriv ?_
    · dsimp [ux_fn, wavepacketPhase]; exact ite_eq_left_iff.mpr fun h ↦ absurd ht h
    · dsimp [uxx]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
      change (Complex.I / 2 : ℂ) / ((t * Real.sqrt t : ℝ) : ℂ) *
            Complex.exp (wavepacketPhase x / (t : ℂ)) +
          (Complex.I * ((x + 1 : ℂ) + Complex.I) / 2) / ((t * Real.sqrt t : ℝ) : ℂ) *
            (Complex.exp (wavepacketPhase x / (t : ℂ)) *
              ((Complex.I * ((x + 1 : ℂ) + Complex.I) / 2) / (t : ℂ))) = _
      push_cast; simp only [div_eq_mul_inv, mul_inv]; ring
  have hphase_bound : ∀ x ∈ U, ‖wavepacketPhase x‖ ≤ 2 := fun x hx ↦ by
    dsimp [wavepacketPhase, wavepacketPhaseC]
    have h1 := norm_wavepacket_shift_le hx
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, norm_pow, Complex.norm_ofNat]
    nlinarith [norm_nonneg ((x + 1 : ℂ) + Complex.I)]
  have hlin_bound : ∀ x ∈ U, ‖Complex.I * ((x + 1 : ℂ) + Complex.I) / 2‖ ≤ 5 / 4 := fun x hx ↦ by
    have h1 := norm_wavepacket_shift_le hx
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_ofNat]; linarith
  have hut_bound : ∀ x ∈ U, ∀ t ∈ Ioi (0 : ℝ),
      ‖ut x t‖ ≤ (2000 : ℝ) * Real.exp (0 * t) := fun x hx t ht ↦ by
    rw [mem_Ioi] at ht; dsimp [ut]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    have heq : (-(1 / (2 * (t * Real.sqrt t) : ℝ) : ℂ) -
        wavepacketPhase x / ((t ^ 2 * Real.sqrt t : ℝ) : ℂ)) =
        (-1 / 2 : ℂ) / ((t * Real.sqrt t : ℝ) : ℂ) +
          (-wavepacketPhase x) / ((t ^ 2 * Real.sqrt t : ℝ) : ℂ) := by push_cast; ring
    rw [heq]
    exact norm_two_term_wavepacket_le hx ht (by norm_num)
      (by rw [norm_neg]; exact hphase_bound x hx)
  have hux_bound : ∀ x ∈ U, ∀ t ∈ Ioi (0 : ℝ),
      ‖deriv (fun y ↦ u y t) x‖ ≤ (2000 : ℝ) * Real.exp (0 * t) := fun x hx t ht ↦ by
    rw [hux_eq x hx t ht]; rw [mem_Ioi] at ht; dsimp [ux_fn]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    simpa using norm_two_term_wavepacket_le (b := 0) hx ht
      ((hlin_bound x hx).trans (by norm_num)) (by norm_num)
  have huxx_bound : ∀ x ∈ U, ∀ t ∈ Ioi (0 : ℝ),
      ‖uxx x t‖ ≤ (2000 : ℝ) * Real.exp (0 * t) := fun x hx t ht ↦ by
    rw [mem_Ioi] at ht; dsimp [uxx]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    refine norm_two_term_wavepacket_le hx ht ?_ ?_
    · rw [norm_div, Complex.norm_I, Complex.norm_ofNat]; norm_num
    · rw [norm_pow]
      nlinarith [hlin_bound x hx, norm_nonneg (Complex.I * ((x + 1 : ℂ) + Complex.I) / 2)]
  have hpde : ∀ x ∈ U, ∀ t ∈ Ioi (0 : ℝ),
      Complex.I * ut x t + uxx x t = ((0 : ℝ) : ℂ) * u x t := fun x _ t ht ↦ by
    rw [mem_Ioi] at ht; dsimp [ut, uxx, wavepacketPhase, wavepacketPhaseC]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h, ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    simp only [zero_mul]; push_cast
    set A : ℂ := (t : ℂ) * (Real.sqrt t : ℂ)
    set B : ℂ := (t : ℂ) ^ 2 * (Real.sqrt t : ℂ)
    set Z : ℂ := (x + 1 : ℂ) + Complex.I
    set E : ℂ := Complex.exp (Complex.I * Z ^ 2 / 4 / t)
    calc Complex.I * ((-(1 / (2 * A)) - (Complex.I * Z ^ 2 / 4) / B) * E) +
          ((Complex.I / 2 : ℂ) / A + (Complex.I * Z / 2) ^ 2 / B) * E
      _ = (-(Complex.I * Complex.I) * Z ^ 2 / (4 * B) +
            (Complex.I * Complex.I) * Z ^ 2 / (4 * B)) * E := by ring
      _ = 0 := by ring
  refine ⟨hu_zero, fun {s} hs x hx ↦ exterior_laplace_ode_of_schrodinger U isOpen_Ioo u ut uxx 0
    2000 0 hu_zero hu_t_cont hu_t_deriv hut_meas hu_x_diff hux_x_deriv hu_bound hut_bound
    hux_bound huxx_bound hpde hs hx, fun h_lap0 ↦ ?_⟩
  have h0_mem : (0 : ℝ) ∈ U := ⟨by norm_num, by norm_num⟩
  have hu0_meas : AEStronglyMeasurable (u 0) (volume.restrict (Ioi (0 : ℝ))) :=
    ((hu_t_cont 0 h0_mem).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hint_c := integrableOn_exp_neg_mul_of_exp_bound hu0_meas (hu_bound 0 h0_mem)
    (by simp : (0 : ℝ) < (1 : ℂ).re)
  let f_r : ℝ → ℝ := fun t ↦ Real.exp (-t) * ((Real.sqrt t)⁻¹ * Real.exp (-1 / (2 * t)))
  have hphase0 : wavepacketPhase 0 = ((-1 / 2 : ℝ) : ℂ) := by
    dsimp [wavepacketPhase, wavepacketPhaseC]
    rw [show ((0 + 1 : ℂ) + Complex.I) ^ 2 = 2 * Complex.I by ring_nf; rw [Complex.I_sq]; ring]
    calc Complex.I * (2 * Complex.I) / 4 = 2 * (Complex.I * Complex.I) / 4 := by ring
      _ = ((-1 / 2 : ℝ) : ℂ) := by rw [Complex.I_mul_I]; push_cast; ring
  have heq_pos : ∀ t ∈ Ioi (0 : ℝ),
      Complex.exp (-(1 : ℂ) * t) * u 0 t = (f_r t : ℂ) := fun t ht ↦ by
    rw [mem_Ioi] at ht; rw [hu_eq_pos 0 ht, hphase0]
    calc Complex.exp (-(1 : ℂ) * (t : ℂ)) *
          (((Real.sqrt t)⁻¹ : ℂ) * Complex.exp (((-1 / 2 : ℝ) : ℂ) / (t : ℂ)))
      _ = ((Real.sqrt t)⁻¹ : ℂ) *
            Complex.exp (-(1 : ℂ) * (t : ℂ) + ((-1 / 2 : ℝ) : ℂ) / (t : ℂ)) := by
        rw [mul_left_comm, ← Complex.exp_add]
      _ = ((Real.sqrt t)⁻¹ : ℂ) *
            (Complex.exp (-(t : ℂ)) * Complex.exp (((-1 / (2 * t) : ℝ) : ℂ))) := by
        congr 1; rw [← Complex.exp_add]; congr 1; push_cast; ring
      _ = (f_r t : ℂ) := by
        dsimp [f_r]
        rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_exp,
          Complex.ofReal_inv, Complex.ofReal_neg]
        ring
  have hint_r : IntegrableOn f_r (Ioi (0 : ℝ)) volume :=
    (Complex.reCLM.integrable_comp hint_c).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        dsimp only; rw [heq_pos t ht]; simp)
  have hint_zero : ∫ t in Ioi (0 : ℝ), f_r t = 0 := by
    have hc := Complex.reCLM.integral_comp_comm hint_c
    have h_lap0' : ∫ t in Ioi (0 : ℝ), Complex.exp (-(1 : ℂ) * t) * u 0 t = 0 := by
      simpa [PaleyWiener.oneSidedLaplace_def] using h_lap0
    rw [h_lap0', map_zero] at hc
    have hcongr : ∫ t in Ioi (0 : ℝ),
        Complex.reCLM (Complex.exp (-(1 : ℂ) * t) * u 0 t) = ∫ t in Ioi (0 : ℝ), f_r t :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [heq_pos t ht]; simp
    linarith
  have hpos_ae : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] f_r :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ by dsimp [f_r]; positivity
  have hsupp : Function.support f_r ∩ Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext t; refine ⟨fun h ↦ h.2, fun ht ↦ ⟨?_, ht⟩⟩; rw [mem_Ioi] at ht
    exact (by dsimp [f_r]; positivity : 0 < f_r t).ne'
  have hpos_int : 0 < ∫ t in Ioi (0 : ℝ), f_r t := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hpos_ae hint_r, hsupp, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  exact hpos_int.ne' hint_zero

private lemma oneSidedLaplace_const_zero_freq (c : ℂ) :
    PaleyWiener.oneSidedLaplace (fun _ : ℝ ↦ c) 0 = 0 := by
  rw [PaleyWiener.oneSidedLaplace_def]; simp only [neg_zero, zero_mul, Complex.exp_zero, one_mul]
  by_cases hc : c = 0
  · subst hc; simp
  · refine integral_undef ?_
    change ¬ IntegrableOn (fun _ : ℝ ↦ c) (Ioi (0 : ℝ)) volume
    rw [integrableOn_const_iff (C := c)]; simp [Real.volume_Ioi, hc]

/-- Abscissa boundary counterexample for `PDE.laplace_schrodinger_pde_eq`: the stationary mode
$u(x, t) = \sin x$ satisfies $\mathrm{i}\,\partial_t u + \partial_x^2 u = -u$ ($V = -1$) with
abscissa $\sigma_0 = 0$, yet the Laplace-transformed PDE identity fails at $s = 0$
($\mathrm{Re}(s) = 0$). -/
theorem laplace_schrodinger_pde_ne_at_abscissa :
    let u : ℝ → ℝ → ℂ := fun x _ ↦ Complex.sin x
    let ut : ℝ → ℝ → ℂ := fun _ _ ↦ 0
    let uxx : ℝ → ℝ → ℂ := fun x _ ↦ -Complex.sin x
    let V : ℝ → ℝ → ℝ := fun _ _ ↦ -1
    (∀ x ∈ (Set.univ : Set ℝ), ContinuousOn (u x) (Set.Ici 0)) ∧
      (∀ x ∈ (Set.univ : Set ℝ), ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (u x) (ut x t) t) ∧
      (∀ x ∈ (Set.univ : Set ℝ),
        MeasureTheory.AEStronglyMeasurable (ut x) (MeasureTheory.volume.restrict (Set.Ioi 0))) ∧
      (∀ x ∈ (Set.univ : Set ℝ), ∀ t ∈ Set.Ioi (0 : ℝ),
        DifferentiableAt ℝ (fun y ↦ u y t) x) ∧
      (∀ x ∈ (Set.univ : Set ℝ), ∀ t ∈ Set.Ioi (0 : ℝ),
        HasDerivAt (fun y ↦ deriv (fun z ↦ u z t) y) (uxx x t) x) ∧
      (∀ x ∈ (Set.univ : Set ℝ), ∀ t ∈ Set.Ioi (0 : ℝ), ‖u x t‖ ≤ 1 * Real.exp (0 * t)) ∧
      (∀ x ∈ (Set.univ : Set ℝ), ∀ t ∈ Set.Ioi (0 : ℝ), ‖ut x t‖ ≤ 1 * Real.exp (0 * t)) ∧
      (∀ x ∈ (Set.univ : Set ℝ), ∀ t ∈ Set.Ioi (0 : ℝ),
        ‖deriv (fun y ↦ u y t) x‖ ≤ 1 * Real.exp (0 * t)) ∧
      (∀ x ∈ (Set.univ : Set ℝ), ∀ t ∈ Set.Ioi (0 : ℝ), ‖uxx x t‖ ≤ 1 * Real.exp (0 * t)) ∧
      (∀ x ∈ (Set.univ : Set ℝ), ∀ t ∈ Set.Ioi (0 : ℝ),
        Complex.I * ut x t + uxx x t = (V x t : ℂ) * u x t) ∧
      Complex.I * (0 : ℂ) * PaleyWiener.oneSidedLaplace (u (Real.pi / 2)) 0 +
          deriv (deriv (fun y ↦ PaleyWiener.oneSidedLaplace (u y) 0)) (Real.pi / 2) -
          Complex.I * u (Real.pi / 2) 0 ≠
        PaleyWiener.oneSidedLaplace
          (fun t ↦ (V (Real.pi / 2) t : ℂ) * u (Real.pi / 2) t) 0 := by
  intro u ut uxx V
  have hux_fn : ∀ t : ℝ, deriv (fun y : ℝ ↦ u y t) = fun y : ℝ ↦ Complex.cos y := fun _ ↦ by
    ext y; exact (hasDerivAt_csin_ofReal y).deriv
  have hux_x_deriv : ∀ x ∈ (univ : Set ℝ), ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun y ↦ deriv (fun z ↦ u z t) y) (uxx x t) x := fun x _ t _ ↦ by
    rw [hux_fn t]; exact hasDerivAt_ccos_ofReal x
  have hu_bound : ∀ x ∈ (univ : Set ℝ), ∀ t ∈ Ioi (0 : ℝ),
      ‖u x t‖ ≤ 1 * Real.exp (0 * t) := fun x _ t _ ↦ by
    dsimp [u]
    rw [← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs, zero_mul, Real.exp_zero,
      one_mul]
    exact Real.abs_sin_le_one x
  have hux_bound : ∀ x ∈ (univ : Set ℝ), ∀ t ∈ Ioi (0 : ℝ),
      ‖deriv (fun y ↦ u y t) x‖ ≤ 1 * Real.exp (0 * t) := fun x _ t _ ↦ by
    rw [hux_fn t]; dsimp only
    rw [← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs, zero_mul, Real.exp_zero,
      one_mul]
    exact Real.abs_cos_le_one x
  have huxx_bound : ∀ x ∈ (univ : Set ℝ), ∀ t ∈ Ioi (0 : ℝ),
      ‖uxx x t‖ ≤ 1 * Real.exp (0 * t) := fun x _ t ht ↦ by
    dsimp [uxx]; rw [norm_neg]; exact hu_bound x (mem_univ x) t ht
  refine ⟨fun _ _ ↦ continuousOn_const, fun x _ t _ ↦ hasDerivAt_const t (u x t),
    fun _ _ ↦ aestronglyMeasurable_const, fun _ _ _ _ ↦ by dsimp [u]; fun_prop,
    hux_x_deriv, hu_bound, fun _ _ _ _ ↦ by simp [ut], hux_bound, huxx_bound,
    fun _ _ _ _ ↦ by dsimp [u, ut, uxx, V]; push_cast; ring, ?_⟩
  have h_zero_fn : (fun y : ℝ ↦ PaleyWiener.oneSidedLaplace (u y) 0) = 0 := by
    ext y; exact oneSidedLaplace_const_zero_freq (Complex.sin y)
  have h_rhs : PaleyWiener.oneSidedLaplace
      (fun t ↦ (V (Real.pi / 2) t : ℂ) * u (Real.pi / 2) t) 0 = 0 := by
    simpa [u, V] using oneSidedLaplace_const_zero_freq (-Complex.sin (Real.pi / 2))
  have h_u_pi2 : u (Real.pi / 2) 0 = 1 := by
    dsimp [u]; rw [← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
  rw [h_zero_fn, h_rhs, h_u_pi2]; simp [Complex.I_ne_zero]

end PDE
