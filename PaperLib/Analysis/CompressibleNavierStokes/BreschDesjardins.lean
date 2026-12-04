module

public import PaperLib.Analysis.CompressibleNavierStokes.BregmanEntropy
public import PaperLib.Analysis.CompressibleNavierStokes.HalfLineSpace

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Lagrangian Compressible Navier–Stokes and Bresch–Desjardins Structure

This module formalizes the one-dimensional barotropic compressible Navier–Stokes system in
Lagrangian mass coordinates, the Bresch–Desjardins effective-velocity transformation, and the
Bresch–Desjardins Navier–Stokes system on the open forward spacetime half-plane
$\mathbb{R}_+^2 = \{(t, x) \in \mathbb{R}^2 \mid t > 0\}$.

We establish constant-equilibrium solutions and accelerating non-solution witnesses for both
systems, hyperbolic spacetime rescaling $(\tau, y) \mapsto (\mu \tau, \mu y)$ ($\mu > 0$) and
equivalence with unit viscosity $\nu = 1$, the pointwise effective-velocity power-derivative
formula, the two-way PDE equivalence between physical and Bresch–Desjardins solutions via Schwarz
mixed-partial symmetry on $v^{-\alpha}$, and the pointwise Bresch–Desjardins relative mechanical
entropy balance. Finally, we formulate admissible smooth non-vacuum Cauchy initial data, global
smooth positive Cauchy solutions on $\overline{\mathbb{R}_+^2}$, and parameterized global
Lagrangian regularity.

## Main declarations

- `CompressibleNavierStokes.SatisfiesLagrangianNavierStokes`,
  `CompressibleNavierStokes.satisfiesLagrangianNavierStokes_const`,
  `CompressibleNavierStokes.not_satisfiesLagrangianNavierStokes_accel`,
  `CompressibleNavierStokes.satisfiesLagrangianNavierStokes_comp_mul`,
  `CompressibleNavierStokes.satisfiesLagrangianNavierStokes_rescale_iff`
- `CompressibleNavierStokes.bdEffectiveVelocity`,
  `CompressibleNavierStokes.bdEffectiveVelocity_eq_sub_rpow_deriv`,
  `CompressibleNavierStokes.bdEffectiveVelocity_eq_sub_polytropicViscosity_div`
- `CompressibleNavierStokes.SatisfiesBDNavierStokes`,
  `CompressibleNavierStokes.satisfiesBDNavierStokes_const`,
  `CompressibleNavierStokes.not_satisfiesBDNavierStokes_accel`,
  `CompressibleNavierStokes.satisfiesBDNavierStokes_comp_mul`,
  `CompressibleNavierStokes.satisfiesBDNavierStokes_rescale_iff`,
  `CompressibleNavierStokes.satisfiesLagrangianNavierStokes_iff_satisfiesBDNavierStokes`,
  `CompressibleNavierStokes.relativeMechanicalEntropy_balance_of_satisfiesBDNavierStokes`
- `CompressibleNavierStokes.IsAdmissibleLagrangianNSInitialData`,
  `CompressibleNavierStokes.IsGlobalSmoothLagrangianNSSolution`,
  `CompressibleNavierStokes.not_isGlobalSmoothLagrangianNSSolution_accel`,
  `CompressibleNavierStokes.HasGlobalSmoothLagrangianNSSolutionAt`,
  `CompressibleNavierStokes.LagrangianNSGlobalRegularityAt`,
  `CompressibleNavierStokes.LagrangianNSGlobalRegularityAt.volumeOf`,
  `CompressibleNavierStokes.LagrangianNSGlobalRegularityAt.velocityOf`,
  `CompressibleNavierStokes.LagrangianNSGlobalRegularityAt.isGlobalSmooth_volumeOf_velocityOf`
-/

@[expose] public section

namespace CompressibleNavierStokes

open Set Filter Topology MeasureTheory
open scoped ContDiff ENNReal

section UpperHalfPlaneCalculusHelpers

private lemma contDiffAt_of_upperHalfPlane {w : ℝ × ℝ → ℝ}
    (hw : ContDiffOn ℝ ∞ w upperHalfPlane) {p : ℝ × ℝ} (hp : p ∈ upperHalfPlane) :
    ContDiffAt ℝ ∞ w p :=
  hw.contDiffAt (isOpen_upperHalfPlane.mem_nhds hp)

private lemma deriv_fst_eq_fderiv_upperHalfPlane {w : ℝ × ℝ → ℝ}
    (hw : ContDiffOn ℝ ∞ w upperHalfPlane) {t x : ℝ} (ht : 0 < t) :
    deriv (fun s ↦ w (s, x)) t = fderiv ℝ w (t, x) (1, 0) := by
  have hq : (t, x) ∈ upperHalfPlane := mem_upperHalfPlane_iff.mpr ht
  have hd : HasFDerivAt w (fderiv ℝ w (t, x)) (t, x) :=
    ((contDiffAt_of_upperHalfPlane hw hq).differentiableAt (by simp)).hasFDerivAt
  have hsl : HasDerivAt (fun s ↦ (s, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact (hd.comp_hasDerivAt t hsl).deriv

private lemma deriv_snd_eq_fderiv_upperHalfPlane {w : ℝ × ℝ → ℝ}
    (hw : ContDiffOn ℝ ∞ w upperHalfPlane) {t x : ℝ} (ht : 0 < t) :
    deriv (fun y ↦ w (t, y)) x = fderiv ℝ w (t, x) (0, 1) := by
  have hq : (t, x) ∈ upperHalfPlane := mem_upperHalfPlane_iff.mpr ht
  have hd : HasFDerivAt w (fderiv ℝ w (t, x)) (t, x) :=
    ((contDiffAt_of_upperHalfPlane hw hq).differentiableAt (by simp)).hasFDerivAt
  have hsl : HasDerivAt (fun y ↦ (t, y)) (0, 1) x :=
    (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
  exact (hd.comp_hasDerivAt x hsl).deriv

private lemma differentiableAt_fst_upperHalfPlane {w : ℝ × ℝ → ℝ}
    (hw : ContDiffOn ℝ ∞ w upperHalfPlane) {p : ℝ × ℝ} (hp : p ∈ upperHalfPlane) :
    DifferentiableAt ℝ (fun t ↦ w (t, p.2)) p.1 :=
  ((contDiffAt_of_upperHalfPlane hw hp).differentiableAt (by simp)).comp p.1
    (differentiableAt_id.prodMk (differentiableAt_const p.2))

private lemma differentiableAt_snd_upperHalfPlane {w : ℝ × ℝ → ℝ}
    (hw : ContDiffOn ℝ ∞ w upperHalfPlane) {p : ℝ × ℝ} (hp : p ∈ upperHalfPlane) :
    DifferentiableAt ℝ (fun y ↦ w (p.1, y)) p.2 :=
  ((contDiffAt_of_upperHalfPlane hw hp).differentiableAt (by simp)).comp p.2
    ((differentiableAt_const p.1).prodMk differentiableAt_id)

private lemma contDiffOn_deriv_snd_upperHalfPlane {w : ℝ × ℝ → ℝ}
    (hw : ContDiffOn ℝ ∞ w upperHalfPlane) :
    ContDiffOn ℝ ∞ (fun q ↦ deriv (fun y ↦ w (q.1, y)) q.2) upperHalfPlane := by
  have hfd : ContDiffOn ℝ ∞ (fun q ↦ fderivWithin ℝ w upperHalfPlane q (0, 1)) upperHalfPlane :=
    (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).contDiff.comp_contDiffOn
      (hw.fderivWithin isOpen_upperHalfPlane.uniqueDiffOn (by simp))
  refine hfd.congr fun q hq ↦ ?_
  rw [deriv_snd_eq_fderiv_upperHalfPlane hw (mem_upperHalfPlane_iff.mp hq), Prod.mk.eta,
    fderivWithin_eq_fderiv (isOpen_upperHalfPlane.uniqueDiffWithinAt hq)
      ((contDiffAt_of_upperHalfPlane hw hq).differentiableAt (by simp))]

private lemma deriv_fst_deriv_snd_eq {w : ℝ × ℝ → ℝ}
    (hw : ContDiffOn ℝ ∞ w upperHalfPlane) {p : ℝ × ℝ} (hp : p ∈ upperHalfPlane) :
    deriv (fun t ↦ deriv (fun y ↦ w (t, y)) p.2) p.1 =
      deriv (fun y ↦ deriv (fun t ↦ w (t, y)) p.1) p.2 := by
  rcases p with ⟨t₀, x₀⟩
  have ht_pos : 0 < t₀ := mem_upperHalfPlane_iff.mp hp
  have hcd : ContDiffAt ℝ ∞ w (t₀, x₀) := contDiffAt_of_upperHalfPlane hw hp
  have hfd : HasFDerivAt (fderiv ℝ w) (fderiv ℝ (fderiv ℝ w) (t₀, x₀)) (t₀, x₀) :=
    ((hcd.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have ht_ev : (fun t ↦ deriv (fun y ↦ w (t, y)) x₀) =ᶠ[𝓝 t₀]
      fun t ↦ fderiv ℝ w (t, x₀) (0, 1) := by
    filter_upwards [Ioi_mem_nhds ht_pos] with t ht
    exact deriv_snd_eq_fderiv_upperHalfPlane hw ht
  have hy_eq : (fun y ↦ deriv (fun t ↦ w (t, y)) t₀) = fun y ↦ fderiv ℝ w (t₀, y) (1, 0) := by
    ext y
    exact deriv_fst_eq_fderiv_upperHalfPlane hw ht_pos
  have hsl_t : HasDerivAt (fun t ↦ (t, x₀)) (1, 0) t₀ :=
    (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ x₀)
  have hsl_y : HasDerivAt (fun y ↦ (t₀, y)) (0, 1) x₀ :=
    (hasDerivAt_const x₀ t₀).prodMk (hasDerivAt_id x₀)
  have hdt := (((ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp
    (t₀, x₀) hfd).comp_hasDerivAt t₀ hsl_t).congr_of_eventuallyEq ht_ev
  have hdy := ((ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp
    (t₀, x₀) hfd).comp_hasDerivAt x₀ hsl_y
  have hy_d : deriv (fun y ↦ fderiv ℝ w (t₀, y) (1, 0)) x₀ =
      fderiv ℝ (fderiv ℝ w) (t₀, x₀) (0, 1) (1, 0) := hdy.deriv
  rw [hdt.deriv, hy_eq, hy_d]
  exact (hcd.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)

private lemma deriv_viscous_flux_comp_mul {γ α μ : ℝ} {v w : ℝ × ℝ → ℝ}
    (hv : ContDiffOn ℝ ∞ v upperHalfPlane) (hw : ContDiffOn ℝ ∞ w upperHalfPlane)
    (hv_pos : ∀ q ∈ upperHalfPlane, 0 < v q) {p : ℝ × ℝ}
    (hq : (μ * p.1, μ * p.2) ∈ upperHalfPlane) :
    deriv (fun x ↦ (polytropicViscosity γ α (v (μ * p.1, μ * x)) / v (μ * p.1, μ * x)) *
        deriv (fun z ↦ w (μ * p.1, μ * z)) x) p.2 =
      μ ^ 2 * deriv (fun y ↦ (polytropicViscosity γ α (v (μ * p.1, y)) / v (μ * p.1, y)) *
        deriv (fun z ↦ w (μ * p.1, z)) y) (μ * p.2) := by
  have hq1 : 0 < μ * p.1 := mem_upperHalfPlane_iff.mp hq
  have hderiv_mul : ∀ (f : ℝ → ℝ) (z : ℝ), deriv (fun s ↦ f (μ * s)) z = μ * deriv f (μ * z) :=
    fun f z ↦ by simpa only [smul_eq_mul] using deriv_comp_mul_left μ f z
  let F : ℝ → ℝ := fun y ↦ (polytropicViscosity γ α (v (μ * p.1, y)) / v (μ * p.1, y)) *
    deriv (fun z ↦ w (μ * p.1, z)) y
  have hF_eq : F = fun y ↦ (γ * v (μ * p.1, y) ^ (-α - 1)) * deriv (fun z ↦ w (μ * p.1, z)) y := by
    ext y; dsimp only [F]
    rw [polytropicViscosity_div_self γ α (hv_pos (μ * p.1, y) (mem_upperHalfPlane_iff.mpr hq1))]
  have hF_cd : ContDiff ℝ ∞ F := by
    rw [hF_eq]
    have hrpow : ContDiff ℝ ∞ (fun y ↦ v (μ * p.1, y) ^ (-α - 1)) :=
      contDiff_snd_slice_upperHalfPlane (contDiffOn_rpow_of_pos hv hv_pos (-α - 1)) hq1
    have hdw : ContDiff ℝ ∞ (fun y ↦ deriv (fun z ↦ w (μ * p.1, z)) y) :=
      (contDiff_infty_iff_deriv.mp (contDiff_snd_slice_upperHalfPlane hw hq1)).2
    exact (contDiff_const.mul hrpow).mul hdw
  have hF_diff : DifferentiableAt ℝ (fun x ↦ F (μ * x)) p.2 :=
    (hF_cd.differentiable (by simp) (μ * p.2)).comp p.2 (differentiableAt_id.const_mul μ)
  have hfun : (fun x ↦ (polytropicViscosity γ α (v (μ * p.1, μ * x)) / v (μ * p.1, μ * x)) *
        deriv (fun z ↦ w (μ * p.1, μ * z)) x) = fun x ↦ μ * F (μ * x) := by
    ext x; dsimp only [F]; rw [hderiv_mul (fun z ↦ w (μ * p.1, z)) x]; ring
  rw [hfun, deriv_const_mul μ hF_diff, hderiv_mul F p.2]
  ring

end UpperHalfPlaneCalculusHelpers

section PhysicalLagrangianNavierStokes

/-- Classical positive smooth solution predicate on $\mathbb{R}_+^2$ for the one-dimensional
physical barotropic compressible Navier–Stokes equations in Lagrangian mass coordinates:
$\partial_t v - \partial_x u = 0$ and
$\partial_t u + \partial_x p_\gamma(v) = \nu \partial_x((b_{\gamma,\alpha}(v) / v) \partial_x u)$
with $v, u \in C^\infty(\mathbb{R}_+^2)$ and $v > 0$ on $\mathbb{R}_+^2$. -/
def SatisfiesLagrangianNavierStokes (γ α ν : ℝ) (v u : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ v upperHalfPlane ∧
    ContDiffOn ℝ ∞ u upperHalfPlane ∧
    (∀ p ∈ upperHalfPlane, 0 < v p) ∧
    (∀ p ∈ upperHalfPlane, deriv (fun t ↦ v (t, p.2)) p.1 - deriv (fun x ↦ u (p.1, x)) p.2 = 0) ∧
    (∀ p ∈ upperHalfPlane,
      deriv (fun t ↦ u (t, p.2)) p.1 + deriv (fun x ↦ polytropicPressure γ (v (p.1, x))) p.2 =
        ν * deriv (fun x ↦ (polytropicViscosity γ α (v (p.1, x)) / v (p.1, x)) *
          deriv (fun z ↦ u (p.1, z)) x) p.2)

/-- Definitional equality for `SatisfiesLagrangianNavierStokes`. -/
theorem satisfiesLagrangianNavierStokes_def (γ α ν : ℝ) (v u : ℝ × ℝ → ℝ) :
    SatisfiesLagrangianNavierStokes γ α ν v u =
      (ContDiffOn ℝ ∞ v upperHalfPlane ∧
        ContDiffOn ℝ ∞ u upperHalfPlane ∧
        (∀ p ∈ upperHalfPlane, 0 < v p) ∧
        (∀ p ∈ upperHalfPlane,
          deriv (fun t ↦ v (t, p.2)) p.1 - deriv (fun x ↦ u (p.1, x)) p.2 = 0) ∧
        (∀ p ∈ upperHalfPlane,
          deriv (fun t ↦ u (t, p.2)) p.1 + deriv (fun x ↦ polytropicPressure γ (v (p.1, x))) p.2 =
            ν * deriv (fun x ↦ (polytropicViscosity γ α (v (p.1, x)) / v (p.1, x)) *
              deriv (fun z ↦ u (p.1, z)) x) p.2)) :=
  rfl

/-- Logical equivalence unfolding `SatisfiesLagrangianNavierStokes` into smoothness, positivity,
and pointwise mass and momentum PDE conditions on $\mathbb{R}_+^2$. -/
@[simp, grind =]
theorem satisfiesLagrangianNavierStokes_iff (γ α ν : ℝ) (v u : ℝ × ℝ → ℝ) :
    SatisfiesLagrangianNavierStokes γ α ν v u ↔
      ContDiffOn ℝ ∞ v upperHalfPlane ∧
        ContDiffOn ℝ ∞ u upperHalfPlane ∧
        (∀ p ∈ upperHalfPlane, 0 < v p) ∧
        (∀ p ∈ upperHalfPlane,
          deriv (fun t ↦ v (t, p.2)) p.1 - deriv (fun x ↦ u (p.1, x)) p.2 = 0) ∧
        (∀ p ∈ upperHalfPlane,
          deriv (fun t ↦ u (t, p.2)) p.1 + deriv (fun x ↦ polytropicPressure γ (v (p.1, x))) p.2 =
            ν * deriv (fun x ↦ (polytropicViscosity γ α (v (p.1, x)) / v (p.1, x)) *
              deriv (fun z ↦ u (p.1, z)) x) p.2) :=
  Iff.rfl

/-- Constant equilibrium solution witness: for every $v_* > 0$, $u_* \in \mathbb{R}$, and
$(\gamma, \alpha, \nu) \in \mathbb{R}^3$, the constant pair $(v_*, u_*)$ solves the physical
Lagrangian Navier–Stokes system on $\mathbb{R}_+^2$. -/
theorem satisfiesLagrangianNavierStokes_const (γ α ν : ℝ) {v_star : ℝ} (hv : 0 < v_star)
    (u_star : ℝ) :
    SatisfiesLagrangianNavierStokes γ α ν (fun _ ↦ v_star) (fun _ ↦ u_star) :=
  ⟨contDiffOn_const, contDiffOn_const, fun _ _ ↦ hv, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Non-solution witness: the uniformly accelerating state $(v(t, x), u(t, x)) = (1, t)$ violates
the physical momentum balance for all $(\gamma, \alpha, \nu) \in \mathbb{R}^3$. -/
theorem not_satisfiesLagrangianNavierStokes_accel (γ α ν : ℝ) :
    ¬ SatisfiesLagrangianNavierStokes γ α ν (fun _ ↦ 1) (fun p ↦ p.1) := by
  intro hsol
  have hm := hsol.2.2.2.2 (1, 0) (mem_upperHalfPlane_iff.mpr zero_lt_one)
  simp only [deriv_id'', deriv_const, add_zero, mul_zero] at hm
  norm_num at hm

/-- Hyperbolic spacetime rescaling $(\tau, y) \mapsto (\mu \tau, \mu y)$ ($\mu > 0$) maps classical
solutions of the physical Lagrangian Navier–Stokes system at viscosity $\nu$ to solutions at
viscosity $\nu / \mu$. -/
theorem satisfiesLagrangianNavierStokes_comp_mul {γ α ν μ : ℝ} (hμ : 0 < μ) {v u : ℝ × ℝ → ℝ}
    (hpde : SatisfiesLagrangianNavierStokes γ α ν v u) :
    SatisfiesLagrangianNavierStokes γ α (ν / μ)
      (fun p ↦ v (μ * p.1, μ * p.2)) (fun p ↦ u (μ * p.1, μ * p.2)) := by
  rcases hpde with ⟨hv, hu, hv_pos, hmass, hmom⟩
  let scale : ℝ × ℝ → ℝ × ℝ := fun p ↦ (μ * p.1, μ * p.2)
  have hscale_cd : ContDiff ℝ ∞ scale :=
    (contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)
  have hmaps : MapsTo scale upperHalfPlane upperHalfPlane := fun p hp ↦
    mem_upperHalfPlane_iff.mpr (mul_pos hμ (mem_upperHalfPlane_iff.mp hp))
  have hderiv_mul : ∀ (f : ℝ → ℝ) (z : ℝ), deriv (fun w ↦ f (μ * w)) z = μ * deriv f (μ * z) :=
    fun f z ↦ by simpa only [smul_eq_mul] using deriv_comp_mul_left μ f z
  refine ⟨hv.comp hscale_cd.contDiffOn hmaps, hu.comp hscale_cd.contDiffOn hmaps,
    fun p hp ↦ hv_pos (scale p) (hmaps hp), fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rw [hderiv_mul (fun s ↦ v (s, μ * p.2)) p.1, hderiv_mul (fun y ↦ u (μ * p.1, y)) p.2]
    linear_combination μ * hmass (scale p) (hmaps hp)
  · have hq : scale p ∈ upperHalfPlane := hmaps hp
    rw [hderiv_mul (fun s ↦ u (s, μ * p.2)) p.1,
      hderiv_mul (fun y ↦ polytropicPressure γ (v (μ * p.1, y))) p.2,
      deriv_viscous_flux_comp_mul hv hu hv_pos hq]
    set D := deriv (fun y ↦ (polytropicViscosity γ α (v (μ * p.1, y)) / v (μ * p.1, y)) *
      deriv (fun z ↦ u (μ * p.1, z)) y) (μ * p.2)
    have hdiv : (ν / μ) * (μ ^ 2 * D) = μ * (ν * D) := by field_simp [hμ.ne']
    rw [hdiv]
    linear_combination μ * hmom (scale p) hq

/-- Unit-viscosity rescaling equivalence for the physical Lagrangian Navier–Stokes system when
$\nu > 0$: $(v, u)$ solves the system at $(\gamma, \alpha, \nu)$ if and only if
$(\tau, y) \mapsto (v(\nu \tau, \nu y), u(\nu \tau, \nu y))$ solves it at $(\gamma, \alpha, 1)$. -/
theorem satisfiesLagrangianNavierStokes_rescale_iff {γ α ν : ℝ} (hν : 0 < ν) (v u : ℝ × ℝ → ℝ) :
    SatisfiesLagrangianNavierStokes γ α ν v u ↔
      SatisfiesLagrangianNavierStokes γ α 1
        (fun p ↦ v (ν * p.1, ν * p.2)) (fun p ↦ u (ν * p.1, ν * p.2)) := by
  constructor
  · intro hpde
    simpa only [div_self hν.ne'] using satisfiesLagrangianNavierStokes_comp_mul hν hpde
  · intro hpde1
    have hback := satisfiesLagrangianNavierStokes_comp_mul (inv_pos.mpr hν) hpde1
    simpa only [div_inv_eq_mul, one_mul, mul_inv_cancel_left₀ hν.ne', Prod.mk.eta] using hback

end PhysicalLagrangianNavierStokes

section BreschDesjardinsSystemAndEquivalence

/-- Bresch–Desjardins effective velocity
$h(t, x) = u(t, x) + \nu \frac{\gamma}{\alpha}
\partial_x((p_\gamma(v(t, \cdot)))^{\alpha / \gamma})(x)$
associated with spacetime specific volume $v$ and fluid velocity $u$. -/
noncomputable def bdEffectiveVelocity (γ α ν : ℝ) (v u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  u p + ν * (γ / α) * deriv (fun y ↦ (polytropicPressure γ (v (p.1, y))) ^ (α / γ)) p.2

/-- Pointwise evaluation of the Bresch–Desjardins effective velocity `bdEffectiveVelocity`. -/
@[simp, grind =]
theorem bdEffectiveVelocity_apply (γ α ν : ℝ) (v u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    bdEffectiveVelocity γ α ν v u p =
      u p + ν * (γ / α) * deriv (fun y ↦ (polytropicPressure γ (v (p.1, y))) ^ (α / γ)) p.2 :=
  rfl

/-- Pointwise effective-velocity power-derivative formula: if $\gamma \ne 0$, $\alpha \ne 0$, and
$y \mapsto v(t, y)$ is strictly positive near $x$ and differentiable at $x$, then
$h(t, x) = u(t, x) - \nu \gamma v(t, x)^{-\alpha - 1} \partial_x v(t, x)$. -/
theorem bdEffectiveVelocity_eq_sub_rpow_deriv {γ α ν : ℝ} (hγ : γ ≠ 0) (hα : α ≠ 0)
    {v : ℝ × ℝ → ℝ} (u : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hv_pos : ∀ᶠ y in 𝓝 p.2, 0 < v (p.1, y))
    (hv_diff : DifferentiableAt ℝ (fun y ↦ v (p.1, y)) p.2) :
    bdEffectiveVelocity γ α ν v u p =
      u p - ν * γ * v p ^ (-α - 1) * deriv (fun y ↦ v (p.1, y)) p.2 := by
  have heq : (fun y ↦ (polytropicPressure γ (v (p.1, y))) ^ (α / γ)) =ᶠ[𝓝 p.2]
      fun y ↦ v (p.1, y) ^ (-α) := by
    filter_upwards [hv_pos] with y hy
    rw [polytropicPressure_apply, ← Real.rpow_mul hy.le, neg_mul, mul_div_cancel₀ _ hγ]
  have hvp_pos : 0 < v (p.1, p.2) := hv_pos.self_of_nhds
  have hr := Real.hasDerivAt_rpow_const (p := -α) (Or.inl hvp_pos.ne')
  have hc := hr.comp p.2 hv_diff.hasDerivAt
  have hd : deriv (fun y ↦ v (p.1, y) ^ (-α)) p.2 =
      -α * v (p.1, p.2) ^ (-α - 1) * deriv (fun y ↦ v (p.1, y)) p.2 := hc.deriv
  rw [bdEffectiveVelocity_apply, heq.deriv_eq, hd, Prod.mk.eta]
  field_simp [hα]
  ring

/-- Pointwise effective-velocity formula in terms of `polytropicViscosity`: for $\gamma \ne 0$,
$\alpha \ne 0$, and $y \mapsto v(t, y)$ strictly positive near $x$ and differentiable at $x$,
$h(t, x) = u(t, x) - \nu (b_{\gamma,\alpha}(v(t, x)) / v(t, x)) \partial_x v(t, x)$. -/
theorem bdEffectiveVelocity_eq_sub_polytropicViscosity_div {γ α ν : ℝ} (hγ : γ ≠ 0) (hα : α ≠ 0)
    {v : ℝ × ℝ → ℝ} (u : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hv_pos : ∀ᶠ y in 𝓝 p.2, 0 < v (p.1, y))
    (hv_diff : DifferentiableAt ℝ (fun y ↦ v (p.1, y)) p.2) :
    bdEffectiveVelocity γ α ν v u p =
      u p - ν * (polytropicViscosity γ α (v p) / v p) * deriv (fun y ↦ v (p.1, y)) p.2 := by
  have hvp : 0 < v p := by simpa only [Prod.mk.eta] using hv_pos.self_of_nhds
  rw [bdEffectiveVelocity_eq_sub_rpow_deriv hγ hα u hv_pos hv_diff,
    polytropicViscosity_div_self γ α hvp]
  ring

/-- Classical positive smooth solution predicate on $\mathbb{R}_+^2$ for the Bresch–Desjardins
Navier–Stokes system:
$\partial_t v - \partial_x h = \nu \partial_x((b_{\gamma,\alpha}(v) / v) \partial_x v)$ and
$\partial_t h + \partial_x p_\gamma(v) = 0$ with $v, h \in C^\infty(\mathbb{R}_+^2)$ and $v > 0$
on $\mathbb{R}_+^2$. -/
def SatisfiesBDNavierStokes (γ α ν : ℝ) (v h : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ v upperHalfPlane ∧
    ContDiffOn ℝ ∞ h upperHalfPlane ∧
    (∀ p ∈ upperHalfPlane, 0 < v p) ∧
    (∀ p ∈ upperHalfPlane,
      deriv (fun t ↦ v (t, p.2)) p.1 - deriv (fun x ↦ h (p.1, x)) p.2 =
        ν * deriv (fun x ↦ (polytropicViscosity γ α (v (p.1, x)) / v (p.1, x)) *
          deriv (fun z ↦ v (p.1, z)) x) p.2) ∧
    (∀ p ∈ upperHalfPlane,
      deriv (fun t ↦ h (t, p.2)) p.1 + deriv (fun x ↦ polytropicPressure γ (v (p.1, x))) p.2 = 0)

/-- Definitional equality for `SatisfiesBDNavierStokes`. -/
theorem satisfiesBDNavierStokes_def (γ α ν : ℝ) (v h : ℝ × ℝ → ℝ) :
    SatisfiesBDNavierStokes γ α ν v h =
      (ContDiffOn ℝ ∞ v upperHalfPlane ∧
        ContDiffOn ℝ ∞ h upperHalfPlane ∧
        (∀ p ∈ upperHalfPlane, 0 < v p) ∧
        (∀ p ∈ upperHalfPlane,
          deriv (fun t ↦ v (t, p.2)) p.1 - deriv (fun x ↦ h (p.1, x)) p.2 =
            ν * deriv (fun x ↦ (polytropicViscosity γ α (v (p.1, x)) / v (p.1, x)) *
              deriv (fun z ↦ v (p.1, z)) x) p.2) ∧
        (∀ p ∈ upperHalfPlane,
          deriv (fun t ↦ h (t, p.2)) p.1 +
            deriv (fun x ↦ polytropicPressure γ (v (p.1, x))) p.2 = 0)) :=
  rfl

/-- Logical equivalence unfolding `SatisfiesBDNavierStokes` into smoothness, positivity, and
pointwise Bresch–Desjardins mass-diffusion and momentum PDE conditions on $\mathbb{R}_+^2$. -/
@[simp, grind =]
theorem satisfiesBDNavierStokes_iff (γ α ν : ℝ) (v h : ℝ × ℝ → ℝ) :
    SatisfiesBDNavierStokes γ α ν v h ↔
      ContDiffOn ℝ ∞ v upperHalfPlane ∧
        ContDiffOn ℝ ∞ h upperHalfPlane ∧
        (∀ p ∈ upperHalfPlane, 0 < v p) ∧
        (∀ p ∈ upperHalfPlane,
          deriv (fun t ↦ v (t, p.2)) p.1 - deriv (fun x ↦ h (p.1, x)) p.2 =
            ν * deriv (fun x ↦ (polytropicViscosity γ α (v (p.1, x)) / v (p.1, x)) *
              deriv (fun z ↦ v (p.1, z)) x) p.2) ∧
        (∀ p ∈ upperHalfPlane,
          deriv (fun t ↦ h (t, p.2)) p.1 +
            deriv (fun x ↦ polytropicPressure γ (v (p.1, x))) p.2 = 0) :=
  Iff.rfl

/-- Constant equilibrium solution witness: for every $v_* > 0$, $h_* \in \mathbb{R}$, and
$(\gamma, \alpha, \nu) \in \mathbb{R}^3$, the constant pair $(v_*, h_*)$ solves the
Bresch–Desjardins Navier–Stokes system on $\mathbb{R}_+^2$. -/
theorem satisfiesBDNavierStokes_const (γ α ν : ℝ) {v_star : ℝ} (hv : 0 < v_star) (h_star : ℝ) :
    SatisfiesBDNavierStokes γ α ν (fun _ ↦ v_star) (fun _ ↦ h_star) :=
  ⟨contDiffOn_const, contDiffOn_const, fun _ _ ↦ hv, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Non-solution witness: the accelerating state $(v(t, x), h(t, x)) = (1, t)$ violates the second
Bresch–Desjardins equation for all $(\gamma, \alpha, \nu) \in \mathbb{R}^3$. -/
theorem not_satisfiesBDNavierStokes_accel (γ α ν : ℝ) :
    ¬ SatisfiesBDNavierStokes γ α ν (fun _ ↦ 1) (fun p ↦ p.1) := by
  intro hsol
  have hm := hsol.2.2.2.2 (1, 0) (mem_upperHalfPlane_iff.mpr zero_lt_one)
  simp only [deriv_id'', deriv_const, add_zero] at hm
  norm_num at hm

/-- Hyperbolic spacetime rescaling $(\tau, y) \mapsto (\mu \tau, \mu y)$ ($\mu > 0$) maps classical
solutions of the Bresch–Desjardins Navier–Stokes system at viscosity $\nu$ to solutions at
viscosity $\nu / \mu$. -/
theorem satisfiesBDNavierStokes_comp_mul {γ α ν μ : ℝ} (hμ : 0 < μ) {v h : ℝ × ℝ → ℝ}
    (hpde : SatisfiesBDNavierStokes γ α ν v h) :
    SatisfiesBDNavierStokes γ α (ν / μ)
      (fun p ↦ v (μ * p.1, μ * p.2)) (fun p ↦ h (μ * p.1, μ * p.2)) := by
  rcases hpde with ⟨hv, hh, hv_pos, hmass, hmom⟩
  let scale : ℝ × ℝ → ℝ × ℝ := fun p ↦ (μ * p.1, μ * p.2)
  have hscale_cd : ContDiff ℝ ∞ scale :=
    (contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)
  have hmaps : MapsTo scale upperHalfPlane upperHalfPlane := fun p hp ↦
    mem_upperHalfPlane_iff.mpr (mul_pos hμ (mem_upperHalfPlane_iff.mp hp))
  have hderiv_mul : ∀ (f : ℝ → ℝ) (z : ℝ), deriv (fun w ↦ f (μ * w)) z = μ * deriv f (μ * z) :=
    fun f z ↦ by simpa only [smul_eq_mul] using deriv_comp_mul_left μ f z
  refine ⟨hv.comp hscale_cd.contDiffOn hmaps, hh.comp hscale_cd.contDiffOn hmaps,
    fun p hp ↦ hv_pos (scale p) (hmaps hp), fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hq : scale p ∈ upperHalfPlane := hmaps hp
    rw [hderiv_mul (fun s ↦ v (s, μ * p.2)) p.1, hderiv_mul (fun y ↦ h (μ * p.1, y)) p.2,
      deriv_viscous_flux_comp_mul hv hv hv_pos hq]
    set D := deriv (fun y ↦ (polytropicViscosity γ α (v (μ * p.1, y)) / v (μ * p.1, y)) *
      deriv (fun z ↦ v (μ * p.1, z)) y) (μ * p.2)
    have hdiv : (ν / μ) * (μ ^ 2 * D) = μ * (ν * D) := by field_simp [hμ.ne']
    rw [hdiv]
    linear_combination μ * hmass (scale p) hq
  · rw [hderiv_mul (fun s ↦ h (s, μ * p.2)) p.1,
      hderiv_mul (fun y ↦ polytropicPressure γ (v (μ * p.1, y))) p.2]
    linear_combination μ * hmom (scale p) (hmaps hp)

/-- Unit-viscosity rescaling equivalence for the Bresch–Desjardins Navier–Stokes system when
$\nu > 0$: $(v, h)$ solves the system at $(\gamma, \alpha, \nu)$ if and only if
$(\tau, y) \mapsto (v(\nu \tau, \nu y), h(\nu \tau, \nu y))$ solves it at $(\gamma, \alpha, 1)$. -/
theorem satisfiesBDNavierStokes_rescale_iff {γ α ν : ℝ} (hν : 0 < ν) (v h : ℝ × ℝ → ℝ) :
    SatisfiesBDNavierStokes γ α ν v h ↔
      SatisfiesBDNavierStokes γ α 1
        (fun p ↦ v (ν * p.1, ν * p.2)) (fun p ↦ h (ν * p.1, ν * p.2)) := by
  constructor
  · intro hpde
    simpa only [div_self hν.ne'] using satisfiesBDNavierStokes_comp_mul hν hpde
  · intro hpde1
    have hback := satisfiesBDNavierStokes_comp_mul (inv_pos.mpr hν) hpde1
    simpa only [div_inv_eq_mul, one_mul, mul_inv_cancel_left₀ hν.ne', Prod.mk.eta] using hback

private lemma deriv_snd_bdEffectiveVelocity_eq {γ α : ℝ} (hγ : γ ≠ 0) (hα : α ≠ 0) (ν : ℝ)
    {v u : ℝ × ℝ → ℝ} (hv : ContDiffOn ℝ ∞ v upperHalfPlane)
    (hu : ContDiffOn ℝ ∞ u upperHalfPlane) (hv_pos : ∀ q ∈ upperHalfPlane, 0 < v q)
    {p : ℝ × ℝ} (hp : p ∈ upperHalfPlane) :
    deriv (fun x ↦ bdEffectiveVelocity γ α ν v u (p.1, x)) p.2 =
      deriv (fun x ↦ u (p.1, x)) p.2 -
        ν * deriv (fun x ↦ (polytropicViscosity γ α (v (p.1, x)) / v (p.1, x)) *
          deriv (fun z ↦ v (p.1, z)) x) p.2 := by
  have hp1 : 0 < p.1 := mem_upperHalfPlane_iff.mp hp
  have hv_slice : ContDiff ℝ ∞ (fun y ↦ v (p.1, y)) := contDiff_snd_slice_upperHalfPlane hv hp1
  have hu_slice : ContDiff ℝ ∞ (fun y ↦ u (p.1, y)) := contDiff_snd_slice_upperHalfPlane hu hp1
  let F : ℝ → ℝ := fun x ↦ (polytropicViscosity γ α (v (p.1, x)) / v (p.1, x)) *
    deriv (fun z ↦ v (p.1, z)) x
  have hF_eq : F = fun x ↦ (γ * v (p.1, x) ^ (-α - 1)) * deriv (fun z ↦ v (p.1, z)) x := by
    ext x; dsimp only [F]
    rw [polytropicViscosity_div_self γ α (hv_pos (p.1, x) (mem_upperHalfPlane_iff.mpr hp1))]
  have hF_cd : ContDiff ℝ ∞ F := by
    rw [hF_eq]
    exact (contDiff_const.mul (contDiff_snd_slice_upperHalfPlane
      (contDiffOn_rpow_of_pos hv hv_pos (-α - 1)) hp1)).mul (contDiff_infty_iff_deriv.mp hv_slice).2
  have hfun : (fun x ↦ bdEffectiveVelocity γ α ν v u (p.1, x)) =
      fun x ↦ u (p.1, x) - ν * F x := by
    ext x
    rw [bdEffectiveVelocity_eq_sub_polytropicViscosity_div hγ hα (ν := ν) u (p := (p.1, x))
      (Eventually.of_forall fun y ↦ hv_pos (p.1, y) (mem_upperHalfPlane_iff.mpr hp1))
      (hv_slice.differentiable (by simp) x)]
    dsimp only [F]
    ring
  have hdu : DifferentiableAt ℝ (fun x ↦ u (p.1, x)) p.2 := hu_slice.differentiable (by simp) p.2
  have hdF : DifferentiableAt ℝ F p.2 := hF_cd.differentiable (by simp) p.2
  rw [hfun, deriv_fun_sub hdu (hdF.const_mul ν), deriv_const_mul ν hdF]

private lemma deriv_fst_bdEffectiveVelocity_eq {γ α : ℝ} (hγ : γ ≠ 0) (hα : α ≠ 0) (ν : ℝ)
    {v u : ℝ × ℝ → ℝ} (hv : ContDiffOn ℝ ∞ v upperHalfPlane)
    (hu : ContDiffOn ℝ ∞ u upperHalfPlane) (hv_pos : ∀ q ∈ upperHalfPlane, 0 < v q)
    (hmass : ∀ q ∈ upperHalfPlane, deriv (fun t ↦ v (t, q.2)) q.1 -
      deriv (fun x ↦ u (q.1, x)) q.2 = 0)
    {p : ℝ × ℝ} (hp : p ∈ upperHalfPlane) :
    deriv (fun t ↦ bdEffectiveVelocity γ α ν v u (t, p.2)) p.1 =
      deriv (fun t ↦ u (t, p.2)) p.1 -
        ν * deriv (fun x ↦ (polytropicViscosity γ α (v (p.1, x)) / v (p.1, x)) *
          deriv (fun z ↦ u (p.1, z)) x) p.2 := by
  have hp1 : 0 < p.1 := mem_upperHalfPlane_iff.mp hp
  let w : ℝ × ℝ → ℝ := fun q ↦ v q ^ (-α)
  have hw : ContDiffOn ℝ ∞ w upperHalfPlane := contDiffOn_rpow_of_pos hv hv_pos (-α)
  have hdw_snd : ContDiffOn ℝ ∞ (fun q ↦ deriv (fun y ↦ w (q.1, y)) q.2) upperHalfPlane :=
    contDiffOn_deriv_snd_upperHalfPlane hw
  have ht_ev : (fun t ↦ bdEffectiveVelocity γ α ν v u (t, p.2)) =ᶠ[𝓝 p.1]
      fun t ↦ u (t, p.2) + ν * (γ / α) * deriv (fun y ↦ w (t, y)) p.2 := by
    filter_upwards [Ioi_mem_nhds hp1] with t ht
    rw [bdEffectiveVelocity_apply]
    have hpow : (fun y ↦ (polytropicPressure γ (v (t, y))) ^ (α / γ)) = fun y ↦ w (t, y) := by
      ext y
      have hy_pos : 0 < v (t, y) := hv_pos (t, y) (mem_upperHalfPlane_iff.mpr ht)
      rw [polytropicPressure_apply, ← Real.rpow_mul hy_pos.le, neg_mul, mul_div_cancel₀ _ hγ]
    rw [hpow]
  have hdu_t : DifferentiableAt ℝ (fun t ↦ u (t, p.2)) p.1 :=
    differentiableAt_fst_upperHalfPlane hu hp
  have hdw_t : DifferentiableAt ℝ (fun t ↦ deriv (fun y ↦ w (t, y)) p.2) p.1 :=
    differentiableAt_fst_upperHalfPlane hdw_snd hp
  rw [ht_ev.deriv_eq, deriv_fun_add hdu_t (hdw_t.const_mul (ν * (γ / α))),
    deriv_const_mul (ν * (γ / α)) hdw_t, deriv_fst_deriv_snd_eq hw hp]
  let G : ℝ → ℝ := fun x ↦ (polytropicViscosity γ α (v (p.1, x)) / v (p.1, x)) *
    deriv (fun z ↦ u (p.1, z)) x
  have hG_cd : ContDiff ℝ ∞ G := by
    have hG_eq : G = fun x ↦ (γ * v (p.1, x) ^ (-α - 1)) * deriv (fun z ↦ u (p.1, z)) x := by
      ext x; dsimp only [G]
      rw [polytropicViscosity_div_self γ α (hv_pos (p.1, x) (mem_upperHalfPlane_iff.mpr hp1))]
    rw [hG_eq]
    exact (contDiff_const.mul (contDiff_snd_slice_upperHalfPlane
      (contDiffOn_rpow_of_pos hv hv_pos (-α - 1)) hp1)).mul
      (contDiff_infty_iff_deriv.mp (contDiff_snd_slice_upperHalfPlane hu hp1)).2
  have hwt_G : (fun x ↦ deriv (fun t ↦ w (t, x)) p.1) = fun x ↦ (-α / γ) * G x := by
    ext x
    have hqx : (p.1, x) ∈ upperHalfPlane := mem_upperHalfPlane_iff.mpr hp1
    have hvx_pos : 0 < v (p.1, x) := hv_pos (p.1, x) hqx
    have hdvt : DifferentiableAt ℝ (fun t ↦ v (t, x)) p.1 :=
      differentiableAt_fst_upperHalfPlane hv (p := (p.1, x)) hqx
    have hr := Real.hasDerivAt_rpow_const (p := -α) (Or.inl hvx_pos.ne')
    have hc := hr.comp p.1 hdvt.hasDerivAt
    have hdwx : deriv (fun t ↦ w (t, x)) p.1 =
        -α * v (p.1, x) ^ (-α - 1) * deriv (fun t ↦ v (t, x)) p.1 := hc.deriv
    dsimp only [G]
    rw [hdwx, sub_eq_zero.mp (hmass (p.1, x) hqx), polytropicViscosity_div_self γ α hvx_pos]
    field_simp [hγ]
  have hdG : DifferentiableAt ℝ G p.2 := hG_cd.differentiable (by simp) p.2
  rw [hwt_G, deriv_const_mul (-α / γ) hdG]
  dsimp only [G]
  field_simp [hα, hγ]
  ring

/-- Two-way equivalence between the physical Lagrangian Navier–Stokes system and the
Bresch–Desjardins Navier–Stokes system on $\mathbb{R}_+^2$ for $\gamma \ne 0$ and $\alpha \ne 0$. -/
theorem satisfiesLagrangianNavierStokes_iff_satisfiesBDNavierStokes {γ α ν : ℝ}
    (hγ : γ ≠ 0) (hα : α ≠ 0) (v u : ℝ × ℝ → ℝ) :
    SatisfiesLagrangianNavierStokes γ α ν v u ↔
      SatisfiesBDNavierStokes γ α ν v (bdEffectiveVelocity γ α ν v u) := by
  let corr : ℝ × ℝ → ℝ := fun q ↦ ν * γ * v q ^ (-α - 1) * deriv (fun y ↦ v (q.1, y)) q.2
  have hcorr_cd : ∀ (hv : ContDiffOn ℝ ∞ v upperHalfPlane)
      (hv_pos : ∀ q ∈ upperHalfPlane, 0 < v q), ContDiffOn ℝ ∞ corr upperHalfPlane :=
    fun hv hv_pos ↦ ((contDiffOn_const.mul (contDiffOn_rpow_of_pos hv hv_pos (-α - 1)))).mul
      (contDiffOn_deriv_snd_upperHalfPlane hv)
  have hbd_eq : ∀ (hv : ContDiffOn ℝ ∞ v upperHalfPlane)
      (hv_pos : ∀ q ∈ upperHalfPlane, 0 < v q) {q : ℝ × ℝ}, q ∈ upperHalfPlane →
      bdEffectiveVelocity γ α ν v u q = u q - corr q := by
    intro hv hv_pos q hq
    have hq1 : 0 < q.1 := mem_upperHalfPlane_iff.mp hq
    exact bdEffectiveVelocity_eq_sub_rpow_deriv hγ hα u
      (Eventually.of_forall fun y ↦ hv_pos (q.1, y) (mem_upperHalfPlane_iff.mpr hq1))
      ((contDiff_snd_slice_upperHalfPlane hv hq1).differentiable (by simp) q.2)
  constructor
  · rintro ⟨hv, hu, hv_pos, hmass, hmom⟩
    have hh : ContDiffOn ℝ ∞ (bdEffectiveVelocity γ α ν v u) upperHalfPlane :=
      (hu.sub (hcorr_cd hv hv_pos)).congr fun q hq ↦ hbd_eq hv hv_pos hq
    refine ⟨hv, hh, hv_pos, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · have hdx := deriv_snd_bdEffectiveVelocity_eq hγ hα ν hv hu hv_pos hp
      linarith [hmass p hp]
    · have hdt := deriv_fst_bdEffectiveVelocity_eq hγ hα ν hv hu hv_pos hmass hp
      linarith [hmom p hp]
  · rintro ⟨hv, hh, hv_pos, hbd_mass, hbd_mom⟩
    have hu : ContDiffOn ℝ ∞ u upperHalfPlane :=
      (hh.add (hcorr_cd hv hv_pos)).congr fun q hq ↦ by linarith [hbd_eq hv hv_pos hq]
    have hmass : ∀ p ∈ upperHalfPlane,
        deriv (fun t ↦ v (t, p.2)) p.1 - deriv (fun x ↦ u (p.1, x)) p.2 = 0 := fun p hp ↦ by
      have hdx := deriv_snd_bdEffectiveVelocity_eq hγ hα ν hv hu hv_pos hp
      linarith [hbd_mass p hp]
    refine ⟨hv, hu, hv_pos, hmass, fun p hp ↦ ?_⟩
    have hdt := deriv_fst_bdEffectiveVelocity_eq hγ hα ν hv hu hv_pos hmass hp
    linarith [hbd_mom p hp]

/-- Pointwise Bresch–Desjardins relative mechanical entropy balance on $\mathbb{R}_+^2$: for
$\gamma \ne 1$, constant reference state $(\bar{v}, \bar{h})$ with $\bar{v} > 0$, and any classical
positive smooth Bresch–Desjardins solution $(v, h)$,
$\partial_t \eta_\gamma((v, h) \mid (\bar{v}, \bar{h})) +
\partial_x G_\gamma((v, h); (\bar{v}, \bar{h})) =
\nu (p_\gamma(\bar{v}) - p_\gamma(v)) \partial_x((b_{\gamma,\alpha}(v) / v) \partial_x v)$. -/
theorem relativeMechanicalEntropy_balance_of_satisfiesBDNavierStokes {γ α ν v_bar h_bar : ℝ}
    (hγ : γ ≠ 1) (hv_bar : 0 < v_bar) {v h : ℝ × ℝ → ℝ}
    (hbd : SatisfiesBDNavierStokes γ α ν v h) {p : ℝ × ℝ} (hp : p ∈ upperHalfPlane) :
    deriv (fun t ↦ relativeMechanicalEntropy γ (v (t, p.2)) (h (t, p.2)) v_bar h_bar) p.1 +
        deriv (fun x ↦ relativeEntropyFlux γ (v (p.1, x)) (h (p.1, x)) v_bar h_bar) p.2 =
      ν * (polytropicPressure γ v_bar - polytropicPressure γ (v p)) *
        deriv (fun x ↦ (polytropicViscosity γ α (v (p.1, x)) / v (p.1, x)) *
          deriv (fun z ↦ v (p.1, z)) x) p.2 := by
  rcases hbd with ⟨hv, hh, hv_pos, hbd1, hbd2⟩
  have hvp : 0 < v (p.1, p.2) := by simpa only [Prod.mk.eta] using hv_pos p hp
  have hpbar : polytropicPressure γ v_bar = -deriv (polytropicInternalEnergy γ) v_bar := by
    rw [deriv_polytropicInternalEnergy hγ hv_bar, neg_neg]
  have hdvt : DifferentiableAt ℝ (fun t ↦ v (t, p.2)) p.1 :=
    differentiableAt_fst_upperHalfPlane hv hp
  have hdht : DifferentiableAt ℝ (fun t ↦ h (t, p.2)) p.1 :=
    differentiableAt_fst_upperHalfPlane hh hp
  have hdvx : DifferentiableAt ℝ (fun x ↦ v (p.1, x)) p.2 :=
    differentiableAt_snd_upperHalfPlane hv hp
  have hdhx : DifferentiableAt ℝ (fun x ↦ h (p.1, x)) p.2 :=
    differentiableAt_snd_upperHalfPlane hh hp
  have hsub_h : DifferentiableAt ℝ (fun t ↦ h (t, p.2) - h_bar) p.1 := hdht.sub_const h_bar
  have hsq_eq : (fun t ↦ (1 / 2 : ℝ) * (h (t, p.2) - h_bar) ^ 2) =
      fun t ↦ (1 / 2 : ℝ) * ((h (t, p.2) - h_bar) * (h (t, p.2) - h_bar)) := by
    ext t; rw [sq]
  have hkin_diff : DifferentiableAt ℝ (fun t ↦ (1 / 2 : ℝ) * (h (t, p.2) - h_bar) ^ 2) p.1 := by
    rw [hsq_eq]
    exact (hsub_h.fun_mul hsub_h).const_mul (1 / 2 : ℝ)
  have hkin_d : deriv (fun t ↦ (1 / 2 : ℝ) * (h (t, p.2) - h_bar) ^ 2) p.1 =
      (h p - h_bar) * deriv (fun t ↦ h (t, p.2)) p.1 := by
    rw [hsq_eq, deriv_const_mul (1 / 2 : ℝ) (hsub_h.fun_mul hsub_h), deriv_fun_mul hsub_h hsub_h,
      deriv_sub_const, Prod.mk.eta]
    ring
  have he_pt := hasDerivAt_polytropicInternalEnergy hγ hvp
  have he_hd := he_pt.comp p.1 hdvt.hasDerivAt
  have he_diff : DifferentiableAt ℝ (fun t ↦ polytropicInternalEnergy γ (v (t, p.2))) p.1 :=
    he_hd.differentiableAt
  have he_d : deriv (fun t ↦ polytropicInternalEnergy γ (v (t, p.2))) p.1 =
      -polytropicPressure γ (v (p.1, p.2)) * deriv (fun t ↦ v (t, p.2)) p.1 := he_hd.deriv
  have hpot_eq : (fun t ↦ relativePotential γ (v (t, p.2)) v_bar) =
      fun t ↦ (polytropicInternalEnergy γ (v (t, p.2)) - polytropicInternalEnergy γ v_bar) +
        (-deriv (polytropicInternalEnergy γ) v_bar) * (v (t, p.2) - v_bar) := by
    ext t
    rw [relativePotential_eq_polytropicInternalEnergy, hpbar]
  have hpot_diff : DifferentiableAt ℝ (fun t ↦ relativePotential γ (v (t, p.2)) v_bar) p.1 := by
    rw [hpot_eq]
    exact (he_diff.sub_const _).add ((hdvt.sub_const v_bar).const_mul _)
  have hpot_d : deriv (fun t ↦ relativePotential γ (v (t, p.2)) v_bar) p.1 =
      (-deriv (polytropicInternalEnergy γ) v_bar - polytropicPressure γ (v p)) *
        deriv (fun t ↦ v (t, p.2)) p.1 := by
    rw [hpot_eq, deriv_fun_add (he_diff.sub_const _) ((hdvt.sub_const v_bar).const_mul _),
      deriv_sub_const, he_d, deriv_const_mul _ (hdvt.sub_const v_bar), deriv_sub_const,
      Prod.mk.eta]
    ring
  have hd_eta : deriv (fun t ↦ relativeMechanicalEntropy γ (v (t, p.2)) (h (t, p.2))
      v_bar h_bar) p.1 =
      (h p - h_bar) * deriv (fun t ↦ h (t, p.2)) p.1 +
        (-deriv (polytropicInternalEnergy γ) v_bar - polytropicPressure γ (v p)) *
          deriv (fun t ↦ v (t, p.2)) p.1 := by
    simp_rw [relativeMechanicalEntropy_apply]
    rw [deriv_fun_add hkin_diff hpot_diff, hkin_d, hpot_d]
  have hp_pt := hasDerivAt_polytropicPressure γ hvp
  have hp_comp := hp_pt.comp p.2 hdvx.hasDerivAt
  have hp_hd : DifferentiableAt ℝ (fun x ↦ polytropicPressure γ (v (p.1, x))) p.2 :=
    hp_comp.differentiableAt
  have hd_flux : deriv (fun x ↦ relativeEntropyFlux γ (v (p.1, x)) (h (p.1, x))
      v_bar h_bar) p.2 =
      deriv (fun x ↦ polytropicPressure γ (v (p.1, x))) p.2 * (h p - h_bar) +
        (polytropicPressure γ (v p) - (-deriv (polytropicInternalEnergy γ) v_bar)) *
          deriv (fun x ↦ h (p.1, x)) p.2 := by
    simp_rw [relativeEntropyFlux_apply, hpbar]
    rw [deriv_fun_mul (hp_hd.sub_const _) (hdhx.sub_const h_bar),
      deriv_sub_const, deriv_sub_const, Prod.mk.eta]
  rw [hd_eta, hd_flux, hpbar]
  linear_combination (-deriv (polytropicInternalEnergy γ) v_bar - polytropicPressure γ (v p)) *
      hbd1 p hp + (h p - h_bar) * hbd2 p hp

end BreschDesjardinsSystemAndEquivalence

section CauchyRegularityDefinitions

/-- Admissible smooth non-vacuum initial data $(v_0, u_0)$ connecting positive asymptotic end
states $(v_-, u_-)$ as $x \to -\infty$ and $(v_+, u_+)$ as $x \to +\infty$ in half-line $L^2$,
with uniform two-sided positivity $0 < c_0 \le v_0 \le C_0$ and all spatial derivatives of order
$k \ge 1$ in $L^2(\mathbb{R}) \cap L^\infty(\mathbb{R})$. -/
def IsAdmissibleLagrangianNSInitialData (v_minus u_minus v_plus u_plus : ℝ)
    (v₀ u₀ : ℝ → ℝ) : Prop :=
  0 < v_minus ∧
    0 < v_plus ∧
    ContDiff ℝ ∞ v₀ ∧
    ContDiff ℝ ∞ u₀ ∧
    (∃ c₀ > 0, ∃ C₀ > 0, ∀ x : ℝ, c₀ ≤ v₀ x ∧ v₀ x ≤ C₀) ∧
    MatchesHalfLineLp 2 v_minus v_plus v₀ ∧
    MatchesHalfLineLp 2 u_minus u_plus u₀ ∧
    (∀ k : ℕ, 1 ≤ k →
      MemLp (iteratedDeriv k v₀) 2 volume ∧
        MemLp (iteratedDeriv k v₀) ∞ volume ∧
        MemLp (iteratedDeriv k u₀) 2 volume ∧
        MemLp (iteratedDeriv k u₀) ∞ volume)

/-- Definitional equality for `IsAdmissibleLagrangianNSInitialData`. -/
theorem isAdmissibleLagrangianNSInitialData_def (v_minus u_minus v_plus u_plus : ℝ)
    (v₀ u₀ : ℝ → ℝ) :
    IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus u_plus v₀ u₀ =
      (0 < v_minus ∧
        0 < v_plus ∧
        ContDiff ℝ ∞ v₀ ∧
        ContDiff ℝ ∞ u₀ ∧
        (∃ c₀ > 0, ∃ C₀ > 0, ∀ x : ℝ, c₀ ≤ v₀ x ∧ v₀ x ≤ C₀) ∧
        MatchesHalfLineLp 2 v_minus v_plus v₀ ∧
        MatchesHalfLineLp 2 u_minus u_plus u₀ ∧
        (∀ k : ℕ, 1 ≤ k →
          MemLp (iteratedDeriv k v₀) 2 volume ∧
            MemLp (iteratedDeriv k v₀) ∞ volume ∧
            MemLp (iteratedDeriv k u₀) 2 volume ∧
            MemLp (iteratedDeriv k u₀) ∞ volume)) :=
  rfl

/-- Logical equivalence unfolding `IsAdmissibleLagrangianNSInitialData` into positivity,
smoothness, uniform two-sided volume bounds, half-line $L^2$ end-state matching, and all-order
$L^2 \cap L^\infty$ derivative regularity. -/
@[simp, grind =]
theorem isAdmissibleLagrangianNSInitialData_iff (v_minus u_minus v_plus u_plus : ℝ)
    (v₀ u₀ : ℝ → ℝ) :
    IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus u_plus v₀ u₀ ↔
      0 < v_minus ∧
        0 < v_plus ∧
        ContDiff ℝ ∞ v₀ ∧
        ContDiff ℝ ∞ u₀ ∧
        (∃ c₀ > 0, ∃ C₀ > 0, ∀ x : ℝ, c₀ ≤ v₀ x ∧ v₀ x ≤ C₀) ∧
        MatchesHalfLineLp 2 v_minus v_plus v₀ ∧
        MatchesHalfLineLp 2 u_minus u_plus u₀ ∧
        (∀ k : ℕ, 1 ≤ k →
          MemLp (iteratedDeriv k v₀) 2 volume ∧
            MemLp (iteratedDeriv k v₀) ∞ volume ∧
            MemLp (iteratedDeriv k u₀) 2 volume ∧
            MemLp (iteratedDeriv k u₀) ∞ volume) :=
  Iff.rfl

/-- Global smooth positive Cauchy solution $(v, u)$ on $\overline{\mathbb{R}_+^2}$ for the
physical Lagrangian Navier–Stokes system at $(\gamma, \alpha, \nu)$ with initial trace $(v_0, u_0)$
and uniform compact-slab non-cavitation, amplitude, half-line $L^2$, and all-order Sobolev
bounds. -/
def IsGlobalSmoothLagrangianNSSolution (γ α ν v_minus u_minus v_plus u_plus : ℝ)
    (v₀ u₀ : ℝ → ℝ) (v u : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ v closedUpperHalfPlane ∧
    ContDiffOn ℝ ∞ u closedUpperHalfPlane ∧
    SatisfiesLagrangianNavierStokes γ α ν v u ∧
    (∀ x : ℝ, v (0, x) = v₀ x) ∧
    (∀ x : ℝ, u (0, x) = u₀ x) ∧
    (∀ T : ℝ, 0 ≤ T →
      ∃ c_T > 0, ∃ C_T > 0, ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
        c_T ≤ v (t, x) ∧ v (t, x) ≤ C_T ∧ |u (t, x)| ≤ C_T) ∧
    (∀ T : ℝ, 0 ≤ T →
      ∃ M_T > 0, ∀ t ∈ Set.Icc 0 T,
        MatchesHalfLineLp 2 v_minus v_plus (fun x ↦ v (t, x)) ∧
          eLpNorm (fun x ↦ v (t, x) - v_minus) 2 (volume.restrict (Set.Iic 0)) ≤
            ENNReal.ofReal M_T ∧
          eLpNorm (fun x ↦ v (t, x) - v_plus) 2 (volume.restrict (Set.Ici 0)) ≤
            ENNReal.ofReal M_T ∧
          MatchesHalfLineLp 2 u_minus u_plus (fun x ↦ u (t, x)) ∧
          eLpNorm (fun x ↦ u (t, x) - u_minus) 2 (volume.restrict (Set.Iic 0)) ≤
            ENNReal.ofReal M_T ∧
          eLpNorm (fun x ↦ u (t, x) - u_plus) 2 (volume.restrict (Set.Ici 0)) ≤
            ENNReal.ofReal M_T) ∧
    (∀ T : ℝ, 0 ≤ T → ∀ k : ℕ, 1 ≤ k →
      ∃ M_Tk > 0, ∀ t ∈ Set.Icc 0 T,
        MemLp (iteratedDeriv k (fun y ↦ v (t, y))) 2 volume ∧
          eLpNorm (iteratedDeriv k (fun y ↦ v (t, y))) 2 volume ≤ ENNReal.ofReal M_Tk ∧
          (∀ x : ℝ, |iteratedDeriv k (fun y ↦ v (t, y)) x| ≤ M_Tk) ∧
          MemLp (iteratedDeriv k (fun y ↦ u (t, y))) 2 volume ∧
          eLpNorm (iteratedDeriv k (fun y ↦ u (t, y))) 2 volume ≤ ENNReal.ofReal M_Tk ∧
          (∀ x : ℝ, |iteratedDeriv k (fun y ↦ u (t, y)) x| ≤ M_Tk))

/-- Definitional equality for `IsGlobalSmoothLagrangianNSSolution`. -/
theorem isGlobalSmoothLagrangianNSSolution_def (γ α ν v_minus u_minus v_plus u_plus : ℝ)
    (v₀ u₀ : ℝ → ℝ) (v u : ℝ × ℝ → ℝ) :
    IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u =
      (ContDiffOn ℝ ∞ v closedUpperHalfPlane ∧
        ContDiffOn ℝ ∞ u closedUpperHalfPlane ∧
        SatisfiesLagrangianNavierStokes γ α ν v u ∧
        (∀ x : ℝ, v (0, x) = v₀ x) ∧
        (∀ x : ℝ, u (0, x) = u₀ x) ∧
        (∀ T : ℝ, 0 ≤ T →
          ∃ c_T > 0, ∃ C_T > 0, ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
            c_T ≤ v (t, x) ∧ v (t, x) ≤ C_T ∧ |u (t, x)| ≤ C_T) ∧
        (∀ T : ℝ, 0 ≤ T →
          ∃ M_T > 0, ∀ t ∈ Set.Icc 0 T,
            MatchesHalfLineLp 2 v_minus v_plus (fun x ↦ v (t, x)) ∧
              eLpNorm (fun x ↦ v (t, x) - v_minus) 2 (volume.restrict (Set.Iic 0)) ≤
                ENNReal.ofReal M_T ∧
              eLpNorm (fun x ↦ v (t, x) - v_plus) 2 (volume.restrict (Set.Ici 0)) ≤
                ENNReal.ofReal M_T ∧
              MatchesHalfLineLp 2 u_minus u_plus (fun x ↦ u (t, x)) ∧
              eLpNorm (fun x ↦ u (t, x) - u_minus) 2 (volume.restrict (Set.Iic 0)) ≤
                ENNReal.ofReal M_T ∧
              eLpNorm (fun x ↦ u (t, x) - u_plus) 2 (volume.restrict (Set.Ici 0)) ≤
                ENNReal.ofReal M_T) ∧
        (∀ T : ℝ, 0 ≤ T → ∀ k : ℕ, 1 ≤ k →
          ∃ M_Tk > 0, ∀ t ∈ Set.Icc 0 T,
            MemLp (iteratedDeriv k (fun y ↦ v (t, y))) 2 volume ∧
              eLpNorm (iteratedDeriv k (fun y ↦ v (t, y))) 2 volume ≤ ENNReal.ofReal M_Tk ∧
              (∀ x : ℝ, |iteratedDeriv k (fun y ↦ v (t, y)) x| ≤ M_Tk) ∧
              MemLp (iteratedDeriv k (fun y ↦ u (t, y))) 2 volume ∧
              eLpNorm (iteratedDeriv k (fun y ↦ u (t, y))) 2 volume ≤ ENNReal.ofReal M_Tk ∧
              (∀ x : ℝ, |iteratedDeriv k (fun y ↦ u (t, y)) x| ≤ M_Tk))) :=
  rfl

/-- Logical equivalence unfolding `IsGlobalSmoothLagrangianNSSolution` into smoothness on
$\overline{\mathbb{R}_+^2}$, PDE validity on $\mathbb{R}_+^2$, initial trace, and uniform
compact-slab amplitude, half-line $L^2$, and all-order Sobolev bounds. -/
@[simp, grind =]
theorem isGlobalSmoothLagrangianNSSolution_iff (γ α ν v_minus u_minus v_plus u_plus : ℝ)
    (v₀ u₀ : ℝ → ℝ) (v u : ℝ × ℝ → ℝ) :
    IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u ↔
      ContDiffOn ℝ ∞ v closedUpperHalfPlane ∧
        ContDiffOn ℝ ∞ u closedUpperHalfPlane ∧
        SatisfiesLagrangianNavierStokes γ α ν v u ∧
        (∀ x : ℝ, v (0, x) = v₀ x) ∧
        (∀ x : ℝ, u (0, x) = u₀ x) ∧
        (∀ T : ℝ, 0 ≤ T →
          ∃ c_T > 0, ∃ C_T > 0, ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
            c_T ≤ v (t, x) ∧ v (t, x) ≤ C_T ∧ |u (t, x)| ≤ C_T) ∧
        (∀ T : ℝ, 0 ≤ T →
          ∃ M_T > 0, ∀ t ∈ Set.Icc 0 T,
            MatchesHalfLineLp 2 v_minus v_plus (fun x ↦ v (t, x)) ∧
              eLpNorm (fun x ↦ v (t, x) - v_minus) 2 (volume.restrict (Set.Iic 0)) ≤
                ENNReal.ofReal M_T ∧
              eLpNorm (fun x ↦ v (t, x) - v_plus) 2 (volume.restrict (Set.Ici 0)) ≤
                ENNReal.ofReal M_T ∧
              MatchesHalfLineLp 2 u_minus u_plus (fun x ↦ u (t, x)) ∧
              eLpNorm (fun x ↦ u (t, x) - u_minus) 2 (volume.restrict (Set.Iic 0)) ≤
                ENNReal.ofReal M_T ∧
              eLpNorm (fun x ↦ u (t, x) - u_plus) 2 (volume.restrict (Set.Ici 0)) ≤
                ENNReal.ofReal M_T) ∧
        (∀ T : ℝ, 0 ≤ T → ∀ k : ℕ, 1 ≤ k →
          ∃ M_Tk > 0, ∀ t ∈ Set.Icc 0 T,
            MemLp (iteratedDeriv k (fun y ↦ v (t, y))) 2 volume ∧
              eLpNorm (iteratedDeriv k (fun y ↦ v (t, y))) 2 volume ≤ ENNReal.ofReal M_Tk ∧
              (∀ x : ℝ, |iteratedDeriv k (fun y ↦ v (t, y)) x| ≤ M_Tk) ∧
              MemLp (iteratedDeriv k (fun y ↦ u (t, y))) 2 volume ∧
              eLpNorm (iteratedDeriv k (fun y ↦ u (t, y))) 2 volume ≤ ENNReal.ofReal M_Tk ∧
              (∀ x : ℝ, |iteratedDeriv k (fun y ↦ u (t, y)) x| ≤ M_Tk)) :=
  Iff.rfl

/-- Non-solution witness for `IsGlobalSmoothLagrangianNSSolution`: the uniformly accelerating pair
$(v(t, x), u(t, x)) = (1, t)$ violates the momentum equation and therefore fails
`IsGlobalSmoothLagrangianNSSolution` for all parameters $(\gamma, \alpha, \nu)$, end states
$(v_-, u_-, v_+, u_+)$, and initial data $(v_0, u_0)$. -/
theorem not_isGlobalSmoothLagrangianNSSolution_accel
    (γ α ν v_minus u_minus v_plus u_plus : ℝ) (v₀ u₀ : ℝ → ℝ) :
    ¬ IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀
      (fun _ ↦ 1) (fun p ↦ p.1) := fun hsol ↦
  not_satisfiesLagrangianNavierStokes_accel γ α ν hsol.2.2.1

/-- Cauchy solvability predicate asserting existence of a global smooth positive Cauchy solution at
$(\gamma, \alpha, \nu)$ for initial data $(v_0, u_0)$ connecting $(v_-, u_-)$ and $(v_+, u_+)$. -/
def HasGlobalSmoothLagrangianNSSolutionAt (γ α ν v_minus u_minus v_plus u_plus : ℝ)
    (v₀ u₀ : ℝ → ℝ) : Prop :=
  ∃ v u : ℝ × ℝ → ℝ,
    IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u

/-- Definitional equality for `HasGlobalSmoothLagrangianNSSolutionAt`. -/
theorem hasGlobalSmoothLagrangianNSSolutionAt_def (γ α ν v_minus u_minus v_plus u_plus : ℝ)
    (v₀ u₀ : ℝ → ℝ) :
    HasGlobalSmoothLagrangianNSSolutionAt γ α ν v_minus u_minus v_plus u_plus v₀ u₀ =
      ∃ v u : ℝ × ℝ → ℝ,
        IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u :=
  rfl

/-- Logical equivalence unfolding `HasGlobalSmoothLagrangianNSSolutionAt` into existence of a
global smooth positive Cauchy solution pair $(v, u)$. -/
@[simp, grind =]
theorem hasGlobalSmoothLagrangianNSSolutionAt_iff (γ α ν v_minus u_minus v_plus u_plus : ℝ)
    (v₀ u₀ : ℝ → ℝ) :
    HasGlobalSmoothLagrangianNSSolutionAt γ α ν v_minus u_minus v_plus u_plus v₀ u₀ ↔
      ∃ v u : ℝ × ℝ → ℝ,
        IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u :=
  Iff.rfl

/-- Parameterized global Lagrangian regularity at $(\gamma, \alpha, \nu)$: every admissible smooth
non-vacuum initial pair $(v_0, u_0)$ connecting positive asymptotic end states $(v_-, u_-)$ and
$(v_+, u_+)$ admits a global smooth positive Cauchy solution on $\overline{\mathbb{R}_+^2}$. -/
def LagrangianNSGlobalRegularityAt (γ α ν : ℝ) : Prop :=
  ∀ (v_minus u_minus v_plus u_plus : ℝ) (v₀ u₀ : ℝ → ℝ),
    IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus u_plus v₀ u₀ →
    HasGlobalSmoothLagrangianNSSolutionAt γ α ν v_minus u_minus v_plus u_plus v₀ u₀

/-- Definitional equality for `LagrangianNSGlobalRegularityAt`. -/
theorem lagrangianNSGlobalRegularityAt_def (γ α ν : ℝ) :
    LagrangianNSGlobalRegularityAt γ α ν =
      ∀ (v_minus u_minus v_plus u_plus : ℝ) (v₀ u₀ : ℝ → ℝ),
        IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus u_plus v₀ u₀ →
        HasGlobalSmoothLagrangianNSSolutionAt γ α ν v_minus u_minus v_plus u_plus v₀ u₀ :=
  rfl

/-- Logical equivalence unfolding `LagrangianNSGlobalRegularityAt` into global smooth Cauchy
solvability for every admissible initial data pair. -/
@[simp, grind =]
theorem lagrangianNSGlobalRegularityAt_iff (γ α ν : ℝ) :
    LagrangianNSGlobalRegularityAt γ α ν ↔
      ∀ (v_minus u_minus v_plus u_plus : ℝ) (v₀ u₀ : ℝ → ℝ),
        IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus u_plus v₀ u₀ →
        HasGlobalSmoothLagrangianNSSolutionAt γ α ν v_minus u_minus v_plus u_plus v₀ u₀ :=
  Iff.rfl

/-- Unpacks `LagrangianNSGlobalRegularityAt` on admissible initial data $(v_0, u_0)$ into an
existential global smooth Cauchy solution pair $(v, u)$. -/
theorem LagrangianNSGlobalRegularityAt.exists_solution {γ α ν v_minus u_minus v_plus u_plus : ℝ}
    {v₀ u₀ : ℝ → ℝ} (hReg : LagrangianNSGlobalRegularityAt γ α ν)
    (hadm : IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus u_plus v₀ u₀) :
    ∃ v u : ℝ × ℝ → ℝ,
      IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u :=
  hReg v_minus u_minus v_plus u_plus v₀ u₀ hadm

/-- Canonical specific-volume trajectory $v : \mathbb{R}^2 \to \mathbb{R}$ selected from
`LagrangianNSGlobalRegularityAt` for admissible initial data $(v_0, u_0)$. -/
noncomputable def LagrangianNSGlobalRegularityAt.volumeOf {γ α ν v_minus u_minus v_plus u_plus : ℝ}
    {v₀ u₀ : ℝ → ℝ} (hReg : LagrangianNSGlobalRegularityAt γ α ν)
    (hadm : IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus u_plus v₀ u₀) :
    ℝ × ℝ → ℝ :=
  Classical.choose (hReg.exists_solution hadm)

/-- Canonical fluid-velocity trajectory $u : \mathbb{R}^2 \to \mathbb{R}$ selected from
`LagrangianNSGlobalRegularityAt` for admissible initial data $(v_0, u_0)$. -/
noncomputable def LagrangianNSGlobalRegularityAt.velocityOf
    {γ α ν v_minus u_minus v_plus u_plus : ℝ} {v₀ u₀ : ℝ → ℝ}
    (hReg : LagrangianNSGlobalRegularityAt γ α ν)
    (hadm : IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus u_plus v₀ u₀) :
    ℝ × ℝ → ℝ :=
  Classical.choose (Classical.choose_spec (hReg.exists_solution hadm))

/-- Specification theorem confirming that `(hReg.volumeOf hadm, hReg.velocityOf hadm)` satisfies
`IsGlobalSmoothLagrangianNSSolution`. -/
theorem LagrangianNSGlobalRegularityAt.isGlobalSmooth_volumeOf_velocityOf
    {γ α ν v_minus u_minus v_plus u_plus : ℝ} {v₀ u₀ : ℝ → ℝ}
    (hReg : LagrangianNSGlobalRegularityAt γ α ν)
    (hadm : IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus u_plus v₀ u₀) :
    IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀
      (hReg.volumeOf hadm) (hReg.velocityOf hadm) :=
  Classical.choose_spec (Classical.choose_spec (hReg.exists_solution hadm))

/-- Initial specific-volume trace `hReg.volumeOf hadm (0, x) = v₀ x` at $t = 0$. -/
@[simp, grind =]
theorem LagrangianNSGlobalRegularityAt.volumeOf_zero {γ α ν v_minus u_minus v_plus u_plus : ℝ}
    {v₀ u₀ : ℝ → ℝ} (hReg : LagrangianNSGlobalRegularityAt γ α ν)
    (hadm : IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus u_plus v₀ u₀) (x : ℝ) :
    hReg.volumeOf hadm (0, x) = v₀ x :=
  (hReg.isGlobalSmooth_volumeOf_velocityOf hadm).2.2.2.1 x

/-- Initial fluid-velocity trace `hReg.velocityOf hadm (0, x) = u₀ x` at $t = 0$. -/
@[simp, grind =]
theorem LagrangianNSGlobalRegularityAt.velocityOf_zero {γ α ν v_minus u_minus v_plus u_plus : ℝ}
    {v₀ u₀ : ℝ → ℝ} (hReg : LagrangianNSGlobalRegularityAt γ α ν)
    (hadm : IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus u_plus v₀ u₀) (x : ℝ) :
    hReg.velocityOf hadm (0, x) = u₀ x :=
  (hReg.isGlobalSmooth_volumeOf_velocityOf hadm).2.2.2.2.1 x

end CauchyRegularityDefinitions

end CompressibleNavierStokes
