module

public import PaperLib.Analysis.RotationalWaterWaves.StreamFormulation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Relative Mass Flux and Benjamin's Flow-Force Conservation Law

This module develops cross-sectional horizontal conservation laws for two-dimensional steady
rotational water waves over a flat bed $y = -d$ in a frame moving horizontally at speed $c$:
vertical relative mass flux, Benjamin's momentum-flux density and flow-force invariant, continuous
extension of the steady Euler system to the closed fluid domain, Leibniz differentiation under the
free-surface integral, horizontal invariance of mass flux and flow force, stream-function
representation, and explicit laminar shear-flow evaluation.

## Main declarations

- `WaterWave.massFlux`, `WaterWave.flowForceDensity`, `WaterWave.flowForce`,
  `WaterWave.streamFlowForce`: cross-sectional relative mass flux and Eulerian/stream-function
  Benjamin flow-force functionals.
- `WaterWave.satisfiesSteadyMovingEulerOn_closedFluidDomain`: continuous closure extension of the
  steady moving-frame Euler balance from `fluidDomain d η` to `closedFluidDomain d η`.
- `WaterWave.flowForceDensity_div_identity`: pointwise horizontal momentum-flux divergence law
  $\partial_x(P + (u - c)^2) + \partial_y((u - c)v) = 0$.
- `WaterWave.hasDerivAt_massFlux_eq_zero`, `WaterWave.massFlux_eq_of_eulerWaterWave`,
  `WaterWave.hasDerivAt_flowForce_eq_zero`, `WaterWave.flowForce_eq_of_eulerWaterWave`: Leibniz
  differentiation and horizontal constancy of relative mass flux and Benjamin's flow force.
- `WaterWave.massFlux_waveVelU_of_streamWaterWave`,
  `WaterWave.flowForce_streamPressure_eq_streamFlowForce`, `WaterWave.flowForce_shear`:
  stream-function mass-flux identity ($M_{\mathrm{flux}} = p_0$), stream flow-force equivalence,
  and laminar shear evaluation.
-/

@[expose] public section
noncomputable section

namespace WaterWave

open Filter MeasureTheory Metric Set intervalIntegral
open scoped ContDiff Interval Topology

/-! ### Relative mass flux and Benjamin flow-force functionals -/

section Definitions

/-- Vertical relative mass flux $M_{\mathrm{flux}}(u, c, d, \eta, x) =
\int_{-d}^{\eta(x)} (u(x, y) - c)\,dy$ across $[-d, \eta(x)]$. -/
def massFlux (u : ℝ → ℝ → ℝ) (c d : ℝ) (η : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in (-d)..(η x), (u x y - c)

/-- Definitional function formula for `massFlux`. -/
lemma massFlux_def (u : ℝ → ℝ → ℝ) (c d : ℝ) (η : ℝ → ℝ) :
    massFlux u c d η = fun x ↦ ∫ y in (-d)..(η x), (u x y - c) := rfl

/-- Pointwise evaluation of `massFlux`. -/
@[simp, grind =] lemma massFlux_apply (u : ℝ → ℝ → ℝ) (c d : ℝ) (η : ℝ → ℝ) (x : ℝ) :
    massFlux u c d η x = ∫ y in (-d)..(η x), (u x y - c) := rfl

/-- Pointwise momentum-flux density $s_{\mathrm{ff}}(u, P, c, x, y) = P(x, y) + (u(x, y) - c)^2$. -/
def flowForceDensity (u P : ℝ → ℝ → ℝ) (c x y : ℝ) : ℝ := P x y + (u x y - c) ^ 2

/-- Definitional function formula for `flowForceDensity`. -/
lemma flowForceDensity_def (u P : ℝ → ℝ → ℝ) (c : ℝ) :
    flowForceDensity u P c = fun x y ↦ P x y + (u x y - c) ^ 2 := rfl

/-- Pointwise evaluation of `flowForceDensity`. -/
@[simp, grind =] lemma flowForceDensity_apply (u P : ℝ → ℝ → ℝ) (c x y : ℝ) :
    flowForceDensity u P c x y = P x y + (u x y - c) ^ 2 := rfl

/-- Benjamin's vertical cross-sectional flow-force functional
$S_{\mathrm{ff}}(u, P, c, d, \eta, x) = \int_{-d}^{\eta(x)} (P(x, y) + (u(x, y) - c)^2)\,dy$. -/
def flowForce (u P : ℝ → ℝ → ℝ) (c d : ℝ) (η : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (-d)..(η x), flowForceDensity u P c x y

/-- Definitional function formula for `flowForce`. -/
lemma flowForce_def (u P : ℝ → ℝ → ℝ) (c d : ℝ) (η : ℝ → ℝ) :
    flowForce u P c d η = fun x ↦ ∫ y in (-d)..(η x), flowForceDensity u P c x y := rfl

/-- Pointwise evaluation of `flowForce`. -/
@[simp, grind =] lemma flowForce_apply (u P : ℝ → ℝ → ℝ) (c d : ℝ) (η : ℝ → ℝ) (x : ℝ) :
    flowForce u P c d η x = ∫ y in (-d)..(η x), flowForceDensity u P c x y := rfl

/-- Stream-function representation of Benjamin's flow-force functional:
$S_{\mathrm{stream}}(\psi, \Gamma, d, g, Q, \eta, x) = \int_{-d}^{\eta(x)} (\frac{Q}{2} - g(y + d)
+ \frac{1}{2}((\partial_y \psi)^2 - (\partial_x \psi)^2) - \Gamma(\psi(x, y)) + \Gamma(0))\,dy$. -/
def streamFlowForce (ψ : ℝ → ℝ → ℝ) (Γ : ℝ → ℝ) (d g Q : ℝ) (η : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (-d)..(η x), (Q / 2 - g * (y + d) +
    (curriedPartialY ψ x y ^ 2 - curriedPartialX ψ x y ^ 2) / 2 - Γ (ψ x y) + Γ 0)

/-- Definitional function formula for `streamFlowForce`. -/
lemma streamFlowForce_def (ψ : ℝ → ℝ → ℝ) (Γ : ℝ → ℝ) (d g Q : ℝ) (η : ℝ → ℝ) :
    streamFlowForce ψ Γ d g Q η = fun x ↦ ∫ y in (-d)..(η x), (Q / 2 - g * (y + d) +
      (curriedPartialY ψ x y ^ 2 - curriedPartialX ψ x y ^ 2) / 2 - Γ (ψ x y) + Γ 0) := rfl

/-- Pointwise evaluation of `streamFlowForce`. -/
@[simp, grind =] lemma streamFlowForce_apply (ψ : ℝ → ℝ → ℝ) (Γ : ℝ → ℝ) (d g Q : ℝ) (η : ℝ → ℝ)
    (x : ℝ) : streamFlowForce ψ Γ d g Q η x = ∫ y in (-d)..(η x), (Q / 2 - g * (y + d) +
      (curriedPartialY ψ x y ^ 2 - curriedPartialX ψ x y ^ 2) / 2 - Γ (ψ x y) + Γ 0) := rfl


end Definitions

/-! ### Momentum-flux divergence law and horizontal conservation of mass flux and flow force -/

section FlowForceConservation
private lemma continuous_curriedPartialX {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) :
    Continuous (Function.uncurry (curriedPartialX f)) := by
  have heq : Function.uncurry (curriedPartialX f) =
      fun q ↦ fderiv ℝ (Function.uncurry f) q (1, 0) :=
    funext fun ⟨x, y⟩ ↦ (fderiv_uncurry_inl (hf.differentiable one_ne_zero (x, y))).symm
  rw [heq]; exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma continuous_curriedPartialY {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) :
    Continuous (Function.uncurry (curriedPartialY f)) := by
  have heq : Function.uncurry (curriedPartialY f) =
      fun q ↦ fderiv ℝ (Function.uncurry f) q (0, 1) :=
    funext fun ⟨x, y⟩ ↦ (fderiv_uncurry_inr (hf.differentiable one_ne_zero (x, y))).symm
  rw [heq]; exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- For $C^1$ fields $(u, v, P)$ on $\mathbb{R}^2$ and continuous $\eta > -d$, satisfying the
steady moving-frame Euler equations on $\Omega_{\mathrm{fluid}}(d, \eta)$ extends by continuity to
$\overline{\Omega}_{\mathrm{fluid}}(d, \eta)$. -/
theorem satisfiesSteadyMovingEulerOn_closedFluidDomain {d g c : ℝ} {η : ℝ → ℝ}
    {u v P : ℝ → ℝ → ℝ} (hη : Continuous η) (hd : ∀ x, -d < η x)
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (hv : ContDiff ℝ 1 (Function.uncurry v))
    (hP : ContDiff ℝ 1 (Function.uncurry P))
    (heuler : SatisfiesSteadyMovingEulerOn (fluidDomain d η) c g u v P) :
    SatisfiesSteadyMovingEulerOn (closedFluidDomain d η) c g u v P := by
  rw [satisfiesSteadyMovingEulerOn_iff, ← closure_fluidDomain_eq_closedFluidDomain hη hd]
  have hux := continuous_curriedPartialX hu; have huy := continuous_curriedPartialY hu
  have hvx := continuous_curriedPartialX hv; have hvy := continuous_curriedPartialY hv
  have hPx := continuous_curriedPartialX hP; have hPy := continuous_curriedPartialY hP
  have hdiv_open : EqOn (fun q : ℝ × ℝ ↦ curriedDiv2D u v q.1 q.2) 0 (fluidDomain d η) :=
    fun _ hq ↦ heuler.div_eq_zero hq
  have hdiv_c : Continuous (fun q : ℝ × ℝ ↦ curriedDiv2D u v q.1 q.2) := by
    have heq : (fun q : ℝ × ℝ ↦ curriedDiv2D u v q.1 q.2) =
        fun q ↦ Function.uncurry (curriedPartialX u) q + Function.uncurry (curriedPartialY v) q :=
      funext fun ⟨_, _⟩ ↦ curriedDiv2D_apply u v _ _
    rw [heq]; exact hux.add hvy
  have hdiv_eq := EqOn.of_subset_closure hdiv_open hdiv_c.continuousOn continuousOn_const
    subset_closure Subset.rfl
  have hmX_open : EqOn
      (fun q : ℝ × ℝ ↦ (Function.uncurry u q - c) * Function.uncurry (curriedPartialX u) q +
        Function.uncurry v q * Function.uncurry (curriedPartialY u) q)
      (fun q : ℝ × ℝ ↦ -Function.uncurry (curriedPartialX P) q) (fluidDomain d η) :=
    fun _ hq ↦ heuler.horiz_momentum hq
  have hmX_eq := EqOn.of_subset_closure hmX_open
    (((hu.continuous.sub continuous_const).mul hux).add (hv.continuous.mul huy)).continuousOn
    hPx.neg.continuousOn subset_closure Subset.rfl
  have hmY_open : EqOn
      (fun q : ℝ × ℝ ↦ (Function.uncurry u q - c) * Function.uncurry (curriedPartialX v) q +
        Function.uncurry v q * Function.uncurry (curriedPartialY v) q)
      (fun q : ℝ × ℝ ↦ -Function.uncurry (curriedPartialY P) q - g) (fluidDomain d η) :=
    fun _ hq ↦ heuler.vert_momentum hq
  have hmY_eq := EqOn.of_subset_closure hmY_open
    (((hu.continuous.sub continuous_const).mul hvx).add (hv.continuous.mul hvy)).continuousOn
    (hPy.neg.sub continuous_const).continuousOn subset_closure Subset.rfl
  exact fun q hq ↦ ⟨hdiv_eq hq, hmX_eq hq, hmY_eq hq⟩

/-- Pointwise horizontal momentum-flux divergence identity: at any $(x, y)$ where $(u, v, P)$ has
first partial derivatives and satisfies incompressibility and horizontal steady Euler momentum
balance, $\partial_x(P + (u - c)^2) + \partial_y((u - c)v) = 0$. -/
theorem flowForceDensity_div_identity {u v P : ℝ → ℝ → ℝ} {c x y : ℝ}
    (huX : DifferentiableAt ℝ (fun x' ↦ u x' y) x)
    (hPX : DifferentiableAt ℝ (fun x' ↦ P x' y) x)
    (huY : DifferentiableAt ℝ (fun y' ↦ u x y') y)
    (hvY : DifferentiableAt ℝ (fun y' ↦ v x y') y)
    (hdiv : curriedDiv2D u v x y = 0)
    (hmomX : (u x y - c) * curriedPartialX u x y + v x y * curriedPartialY u x y =
      -curriedPartialX P x y) :
    curriedPartialX (flowForceDensity u P c) x y +
      curriedPartialY (fun x' y' ↦ (u x' y' - c) * v x' y') x y = 0 := by
  have hd_ff := hPX.hasDerivAt.add ((huX.hasDerivAt.sub_const c).pow 2)
  have hd_uv : HasDerivAt (fun y' ↦ (u x y' - c) * v x y')
      (curriedPartialY u x y * v x y + (u x y - c) * curriedPartialY v x y) y :=
    HasDerivAt.mul (huY.hasDerivAt.sub_const c) hvY.hasDerivAt
  rw [curriedPartialX_eq_of_hasDerivAt (f := flowForceDensity u P c) hd_ff,
    curriedPartialY_eq_of_hasDerivAt hd_uv]
  rw [curriedDiv2D_apply] at hdiv
  norm_num [← curriedPartialX_apply]
  linear_combination hmomX + (u x y - c) * hdiv

private lemma hasDerivAt_leibniz_intervalIntegral {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 1 G) (a : ℝ)
    {η : ℝ → ℝ} {η' x₀ : ℝ} (hη : HasDerivAt η η' x₀) :
    HasDerivAt (fun x ↦ ∫ y in a..(η x), G (x, y))
      (G (x₀, η x₀) * η' + ∫ y in a..(η x₀), fderiv ℝ G (x₀, y) (1, 0)) x₀ := by
  have hGx₀ : Continuous (fun y ↦ G (x₀, y)) := hG.continuous.comp (by fun_prop)
  have h1 : HasDerivAt (fun x ↦ ∫ y in a..(η x), G (x₀, y)) (G (x₀, η x₀) * η') x₀ :=
    (integral_hasDerivAt_right (hGx₀.intervalIntegrable a (η x₀))
      hGx₀.aestronglyMeasurable.stronglyMeasurableAtFilter hGx₀.continuousAt).comp x₀ hη
  have h2 : HasDerivAt (fun x ↦ ∫ y in a..(η x₀), G (x, y))
      (∫ y in a..(η x₀), fderiv ℝ G (x₀, y) (1, 0)) x₀ :=
    (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ hG.contDiffOn
      (Set.subset_univ _)).2
  let R : ℝ → ℝ := fun x ↦ ∫ y in (η x₀)..(η x), (G (x, y) - G (x₀, y))
  have hsplit : ∀ x, (∫ y in a..(η x), G (x, y)) =
      (((fun x' ↦ ∫ y in a..(η x'), G (x₀, y)) x + (fun x' ↦ ∫ y in a..(η x₀), G (x', y)) x) -
        (∫ y in a..(η x₀), G (x₀, y))) + R x := by
    intro x
    have hi1 : ∀ t s, IntervalIntegrable (fun y ↦ G (x, y)) volume t s :=
      fun t s ↦ (hG.continuous.comp (by fun_prop)).intervalIntegrable t s
    have hi0 : ∀ t s, IntervalIntegrable (fun y ↦ G (x₀, y)) volume t s :=
      fun t s ↦ hGx₀.intervalIntegrable t s
    have hR : R x = (∫ y in (η x₀)..(η x), G (x, y)) - (∫ y in (η x₀)..(η x), G (x₀, y)) :=
      integral_sub (hi1 _ _) (hi0 _ _)
    linarith [integral_add_adjacent_intervals (hi1 a (η x₀)) (hi1 (η x₀) (η x)),
      integral_add_adjacent_intervals (hi0 a (η x₀)) (hi0 (η x₀) (η x))]
  have hR0 : HasDerivAt R 0 x₀ := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hRzero : R x₀ = 0 := by simp [R]
    simp only [hRzero, smul_zero, sub_zero]; rw [Asymptotics.isLittleO_iff]; intro ε hε
    obtain ⟨K, hlip⟩ := hG.contDiffOn.exists_lipschitzOnWith one_ne_zero
      ((convex_closedBall x₀ 1).prod (convex_closedBall (η x₀) 1))
      ((isCompact_closedBall x₀ 1).prod (isCompact_closedBall (η x₀) 1))
    obtain ⟨C, hCev⟩ := Asymptotics.isBigO_iff.mp hη.isBigO_sub
    have hMC : 0 < ((K : ℝ) + 1) * max C 1 := by positivity
    have hδ : 0 < min 1 (ε / (((K : ℝ) + 1) * max C 1)) := lt_min one_pos (div_pos hε hMC)
    have ht_shift : Tendsto (fun h : ℝ ↦ x₀ + h) (𝓝 0) (𝓝 x₀) := by
      simpa using (Continuous.tendsto (by fun_prop : Continuous fun h : ℝ ↦ x₀ + h) 0)
    filter_upwards [ball_mem_nhds (0 : ℝ) hδ,
      (hη.continuousAt.tendsto.comp ht_shift).eventually (ball_mem_nhds (η x₀) one_pos),
      ht_shift.eventually hCev] with h hh1 hh2 hh3
    rw [mem_ball, Real.dist_eq, sub_zero] at hh1
    have hh2' : |η (x₀ + h) - η x₀| < 1 := by simpa [mem_ball, Real.dist_eq] using hh2
    have hh_le1 : |h| ≤ 1 := (lt_of_lt_of_le hh1 (min_le_left _ _)).le
    have hh_eps : |h| ≤ ε / (((K : ℝ) + 1) * max C 1) := (lt_of_lt_of_le hh1 (min_le_right _ _)).le
    have hbound : ∀ y ∈ Set.uIoc (η x₀) (η (x₀ + h)),
        ‖G (x₀ + h, y) - G (x₀, y)‖ ≤ ((K : ℝ) + 1) * ‖h‖ := by
      intro y hy
      have hy_b : y ∈ closedBall (η x₀) 1 := by
        rw [mem_closedBall, Real.dist_eq]
        rcases Set.mem_uIoc.mp hy with ⟨_, _⟩ | ⟨_, _⟩
        · rw [abs_of_nonneg (by linarith)]; linarith [abs_lt.mp hh2']
        · rw [abs_of_nonpos (by linarith)]; linarith [abs_lt.mp hh2']
      have hx_b : x₀ + h ∈ closedBall x₀ 1 := by
        rw [mem_closedBall, Real.dist_eq]; simpa using hh_le1
      have hd_lip := hlip.dist_le_mul (x₀ + h, y) ⟨hx_b, hy_b⟩ (x₀, y)
        ⟨mem_closedBall_self zero_le_one, hy_b⟩
      have hd_prod : dist (x₀ + h, y) (x₀, y) = ‖h‖ := by simp [Prod.dist_eq]
      rw [dist_eq_norm, hd_prod] at hd_lip
      linarith [norm_nonneg h]
    calc ‖R (x₀ + h)‖
        ≤ ((K : ℝ) + 1) * ‖h‖ * |η (x₀ + h) - η x₀| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hbound
      _ ≤ ((K : ℝ) + 1) * ‖h‖ * (max C 1 * ‖h‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Real.norm_eq_abs]
          have hh3' : ‖η (x₀ + h) - η x₀‖ ≤ C * ‖h‖ := by simpa using hh3
          exact hh3'.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (norm_nonneg h))
      _ = (|h| * (((K : ℝ) + 1) * max C 1)) * ‖h‖ := by rw [Real.norm_eq_abs]; ring
      _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right ((le_div_iff₀ hMC).mp hh_eps) (norm_nonneg h)
  have hd := (((h1.add h2).sub (hasDerivAt_const x₀ (∫ y in a..(η x₀), G (x₀, y)))).add hR0)
  have hval : G (x₀, η x₀) * η' + ∫ y in a..(η x₀), fderiv ℝ G (x₀, y) (1, 0) =
      ((G (x₀, η x₀) * η' + ∫ y in a..(η x₀), fderiv ℝ G (x₀, y) (1, 0)) - 0) + 0 := by ring
  rw [funext hsplit, hval]; exact hd

/-- Exact Leibniz differentiation of the vertical relative mass flux: for any $C^1$ Euler water
wave $(u, v, P)$ with differentiable surface $\eta$, the horizontal derivative of
$x \mapsto M_{\mathrm{flux}}(u, c, d, \eta, x)$ vanishes identically. -/
theorem hasDerivAt_massFlux_eq_zero {d g c : ℝ} {η : ℝ → ℝ} {u v P : ℝ → ℝ → ℝ}
    (heuler : SatisfiesEulerWaterWave d g c η u v P) (hη : Differentiable ℝ η)
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (hv : ContDiff ℝ 1 (Function.uncurry v))
    (hP : ContDiff ℝ 1 (Function.uncurry P)) (x : ℝ) :
    HasDerivAt (massFlux u c d η) 0 x := by
  have heuler_cl := satisfiesSteadyMovingEulerOn_closedFluidDomain hη.continuous
    heuler.bed_lt_surface hu hv hP heuler.eulerOn
  let G : ℝ × ℝ → ℝ := Function.uncurry fun x' y' ↦ u x' y' - c
  have hG : ContDiff ℝ 1 G := hu.sub contDiff_const
  have hleib := hasDerivAt_leibniz_intervalIntegral hG (-d) (hη x).hasDerivAt
  have hfd_G : ∀ y, fderiv ℝ G (x, y) (1, 0) = curriedPartialX u x y := fun y ↦ by
    rw [fderiv_uncurry_inl (hG.differentiable one_ne_zero (x, y))]
    exact curriedPartialX_eq_of_hasDerivAt
      ((hasDerivAt_curriedPartialX (hu.differentiable one_ne_zero (x, y))).sub_const c)
  have hint_eq : (∫ y in (-d)..(η x), fderiv ℝ G (x, y) (1, 0)) = v x (-d) - v x (η x) := by
    have hcongr : EqOn (fun y ↦ fderiv ℝ G (x, y) (1, 0))
        (fun y ↦ -curriedPartialY v x y) (Set.uIcc (-d) (η x)) := by
      intro y hy; rw [Set.uIcc_of_le (heuler.bed_lt_surface x).le] at hy
      have hdiv := heuler_cl.div_eq_zero (q := (x, y)) ⟨hy.1, hy.2⟩
      rw [curriedDiv2D_apply] at hdiv; dsimp only; rw [hfd_G y]; linarith
    rw [integral_congr hcongr]
    have hv_deriv : ∀ y ∈ Set.uIcc (-d) (η x),
        HasDerivAt (fun y' ↦ -v x y') (-curriedPartialY v x y) y :=
      fun y _ ↦ (hasDerivAt_curriedPartialY (hv.differentiable one_ne_zero (x, y))).neg
    have hvy_cont : Continuous (fun y ↦ -curriedPartialY v x y) :=
      ((continuous_curriedPartialY hv).comp (continuous_const.prodMk continuous_id)).neg
    linarith [integral_eq_sub_of_hasDerivAt hv_deriv (hvy_cont.intervalIntegrable (-d) (η x))]
  have hval : G (x, η x) * deriv η x + ∫ y in (-d)..(η x), fderiv ℝ G (x, y) (1, 0) = 0 := by
    rw [hint_eq, heuler.kinematic_bed x, heuler.kinematic_surface x]
    dsimp only [G, Function.uncurry]; ring
  rw [massFlux_def, ← hval]; exact hleib

/-- Horizontal conservation of relative mass flux: for any $C^1$ Euler water wave $(u, v, P)$ with
differentiable surface $\eta$, $M_{\mathrm{flux}}(u, c, d, \eta, x_1) =
M_{\mathrm{flux}}(u, c, d, \eta, x_2)$ for all $x_1, x_2 \in \mathbb{R}$. -/
theorem massFlux_eq_of_eulerWaterWave {d g c : ℝ} {η : ℝ → ℝ} {u v P : ℝ → ℝ → ℝ}
    (heuler : SatisfiesEulerWaterWave d g c η u v P) (hη : Differentiable ℝ η)
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (hv : ContDiff ℝ 1 (Function.uncurry v))
    (hP : ContDiff ℝ 1 (Function.uncurry P)) (x₁ x₂ : ℝ) :
    massFlux u c d η x₁ = massFlux u c d η x₂ := is_const_of_deriv_eq_zero
    (fun x ↦ (hasDerivAt_massFlux_eq_zero heuler hη hu hv hP x).differentiableAt)
    (fun x ↦ (hasDerivAt_massFlux_eq_zero heuler hη hu hv hP x).deriv) x₁ x₂

/-- Exact Leibniz differentiation of Benjamin's flow-force functional: for any $C^1$ Euler water
wave $(u, v, P)$ with differentiable surface $\eta$, the horizontal derivative of
$x \mapsto S_{\mathrm{ff}}(u, P, c, d, \eta, x)$ vanishes identically. -/
theorem hasDerivAt_flowForce_eq_zero {d g c : ℝ} {η : ℝ → ℝ} {u v P : ℝ → ℝ → ℝ}
    (heuler : SatisfiesEulerWaterWave d g c η u v P) (hη : Differentiable ℝ η)
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (hv : ContDiff ℝ 1 (Function.uncurry v))
    (hP : ContDiff ℝ 1 (Function.uncurry P)) (x : ℝ) :
    HasDerivAt (flowForce u P c d η) 0 x := by
  have heuler_cl := satisfiesSteadyMovingEulerOn_closedFluidDomain hη.continuous
    heuler.bed_lt_surface hu hv hP heuler.eulerOn
  let G : ℝ × ℝ → ℝ := Function.uncurry (flowForceDensity u P c)
  have hG : ContDiff ℝ 1 G := by
    have heq : G = fun q ↦ Function.uncurry P q + (Function.uncurry u q - c) ^ 2 :=
      funext fun ⟨_, _⟩ ↦ rfl
    rw [heq]; exact hP.add ((hu.sub contDiff_const).pow 2)
  have hleib := hasDerivAt_leibniz_intervalIntegral hG (-d) (hη x).hasDerivAt
  have hfd_G : ∀ y, fderiv ℝ G (x, y) (1, 0) = curriedPartialX (flowForceDensity u P c) x y :=
    fun y ↦ fderiv_uncurry_inl (hG.differentiable one_ne_zero (x, y))
  have hprod : ContDiff ℝ 1 (Function.uncurry fun x' y' ↦ (u x' y' - c) * v x' y') := by
    have heq : (Function.uncurry fun x' y' ↦ (u x' y' - c) * v x' y') =
        fun q ↦ (Function.uncurry u q - c) * Function.uncurry v q := funext fun ⟨_, _⟩ ↦ rfl
    rw [heq]; exact (hu.sub contDiff_const).mul hv
  let F : ℝ → ℝ := fun y ↦ (u x y - c) * v x y
  have hint_eq : (∫ y in (-d)..(η x), fderiv ℝ G (x, y) (1, 0)) = F (-d) - F (η x) := by
    have hcongr : EqOn (fun y ↦ fderiv ℝ G (x, y) (1, 0))
        (fun y ↦ -curriedPartialY (fun x' y' ↦ (u x' y' - c) * v x' y') x y)
        (Set.uIcc (-d) (η x)) := by
      intro y hy; rw [Set.uIcc_of_le (heuler.bed_lt_surface x).le] at hy
      have hq : (x, y) ∈ closedFluidDomain d η := ⟨hy.1, hy.2⟩
      have hdiv_ff := flowForceDensity_div_identity
        (differentiableAt_slice_left (hu.differentiable one_ne_zero (x, y)))
        (differentiableAt_slice_left (hP.differentiable one_ne_zero (x, y)))
        (differentiableAt_slice_right (hu.differentiable one_ne_zero (x, y)))
        (differentiableAt_slice_right (hv.differentiable one_ne_zero (x, y)))
        (heuler_cl.div_eq_zero hq) (heuler_cl.horiz_momentum hq)
      dsimp only; rw [hfd_G y]; linarith
    rw [integral_congr hcongr]
    have hderiv_neg : ∀ y ∈ Set.uIcc (-d) (η x),
        HasDerivAt (fun y' ↦ -F y') (-curriedPartialY (fun x' y' ↦ (u x' y' - c) * v x' y') x y)
          y :=
      fun y _ ↦ (hasDerivAt_curriedPartialY (hprod.differentiable one_ne_zero (x, y))).neg
    have hcont_neg : Continuous
        (fun y ↦ -curriedPartialY (fun x' y' ↦ (u x' y' - c) * v x' y') x y) :=
      ((continuous_curriedPartialY hprod).comp (continuous_const.prodMk continuous_id)).neg
    linarith [integral_eq_sub_of_hasDerivAt hderiv_neg (hcont_neg.intervalIntegrable (-d) (η x))]
  have hval : G (x, η x) * deriv η x + ∫ y in (-d)..(η x), fderiv ℝ G (x, y) (1, 0) = 0 := by
    rw [hint_eq]; dsimp only [G, Function.uncurry, F]
    rw [flowForceDensity_apply, heuler.dynamic_surface x, heuler.kinematic_bed x,
      heuler.kinematic_surface x]; ring
  rw [flowForce_def, ← hval]; exact hleib

/-- Horizontal conservation of Benjamin's flow-force invariant: for any $C^1$ Euler water wave
$(u, v, P)$ with differentiable surface $\eta$,
$S_{\mathrm{ff}}(u, P, c, d, \eta, x_1) = S_{\mathrm{ff}}(u, P, c, d, \eta, x_2)$ for all
$x_1, x_2 \in \mathbb{R}$. -/
theorem flowForce_eq_of_eulerWaterWave {d g c : ℝ} {η : ℝ → ℝ} {u v P : ℝ → ℝ → ℝ}
    (heuler : SatisfiesEulerWaterWave d g c η u v P) (hη : Differentiable ℝ η)
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (hv : ContDiff ℝ 1 (Function.uncurry v))
    (hP : ContDiff ℝ 1 (Function.uncurry P)) (x₁ x₂ : ℝ) :
    flowForce u P c d η x₁ = flowForce u P c d η x₂ := is_const_of_deriv_eq_zero
    (fun x ↦ (hasDerivAt_flowForce_eq_zero heuler hη hu hv hP x).differentiableAt)
    (fun x ↦ (hasDerivAt_flowForce_eq_zero heuler hη hu hv hP x).deriv) x₁ x₂

/-- For any solution $(\eta, \psi)$ of the free-boundary stream-function problem with
$\psi \in C^1(\mathbb{R}^2)$, the reconstructed horizontal velocity $u_{\mathrm{wave}}(\psi, c)$
has constant relative mass flux $M_{\mathrm{flux}} = p_0$ at every $x \in \mathbb{R}$. -/
theorem massFlux_waveVelU_of_streamWaterWave {d g c p₀ Q : ℝ} {γ : ℝ → ℝ} {η : ℝ → ℝ}
    {ψ : ℝ → ℝ → ℝ} (hstream : SatisfiesStreamWaterWave d g p₀ Q γ η ψ)
    (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) (x : ℝ) :
    massFlux (waveVelU ψ c) c d η x = p₀ := by
  rw [massFlux_apply, funext (waveVelU_sub_speed ψ c x)]
  have hderiv : ∀ y ∈ Set.uIcc (-d) (η x), HasDerivAt (fun y' ↦ ψ x y') (curriedPartialY ψ x y) y :=
    fun y _ ↦ hasDerivAt_curriedPartialY (hψ.differentiable one_ne_zero (x, y))
  have hcont : Continuous (fun y ↦ curriedPartialY ψ x y) :=
    (continuous_curriedPartialY hψ).comp (continuous_const.prodMk continuous_id)
  rw [integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (-d) (η x)),
    hstream.stream_surface x, hstream.stream_bed x]; ring

/-- Pointwise identity $S_{\mathrm{ff}}(u_{\mathrm{wave}}(\psi, c), P_{\mathrm{stream}}, c, d,
\eta, x) = S_{\mathrm{stream}}(\psi, \Gamma, d, g, Q, \eta, x)$ for stream-reconstructed fields. -/
theorem flowForce_streamPressure_eq_streamFlowForce
    (ψ : ℝ → ℝ → ℝ) (Γ : ℝ → ℝ) (c d g Q : ℝ) (η : ℝ → ℝ) (x : ℝ) :
    flowForce (waveVelU ψ c) (streamPressure ψ Γ d g Q) c d η x =
      streamFlowForce ψ Γ d g Q η x := by
  rw [flowForce_apply, streamFlowForce_apply]
  refine integral_congr fun y _ ↦ ?_
  rw [flowForceDensity_apply, streamPressure_apply, waveVelU_sub_speed]; ring

/-- Explicit evaluation of Benjamin's flow-force functional for a laminar shear current
$(U(y), 0, -g y)$ on $[-d, 0]$ with flat surface $\eta \equiv 0$:
$S_{\mathrm{ff}}(U, P_{\mathrm{hyd}}(g), c, d, 0, x) = \frac{1}{2} g d^2 +
\int_{-d}^0 (U(y) - c)^2\,dy$. -/
theorem flowForce_shear {d : ℝ} (g c : ℝ) {U : ℝ → ℝ} (hU : Continuous U) (x : ℝ) :
    flowForce (fun _ y ↦ U y) (fun _ y ↦ -g * y) c d (fun _ ↦ 0) x =
      g * d ^ 2 / 2 + ∫ y in (-d)..0, (U y - c) ^ 2 := by
  rw [flowForce_apply]
  have h1 : IntervalIntegrable (fun y : ℝ ↦ -g * y) volume (-d) 0 :=
    (continuous_const.mul continuous_id).intervalIntegrable (-d) 0
  have h2 : IntervalIntegrable (fun y : ℝ ↦ (U y - c) ^ 2) volume (-d) 0 :=
    ((hU.sub continuous_const).pow 2).intervalIntegrable (-d) 0
  rw [funext fun y ↦ flowForceDensity_apply _ _ c x y, integral_add h1 h2]
  have hd_anti : ∀ y ∈ Set.uIcc (-d) 0,
      HasDerivAt (fun t : ℝ ↦ -g * t ^ 2 / 2) (-g * y) y := by
    intro y _
    have hd_raw := (((hasDerivAt_id y).pow 2).const_mul (-g)).div_const (2 : ℝ)
    have hval : -g * y = -g * (↑(2 : ℕ) * id y ^ (2 - 1) * 1) / 2 := by norm_num; ring
    rw [hval]; exact hd_raw
  rw [integral_eq_sub_of_hasDerivAt hd_anti h1]; ring
end FlowForceConservation

end WaterWave
end
