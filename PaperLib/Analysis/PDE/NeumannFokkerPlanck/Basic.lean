module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Neumann Fokker–Planck Operators, Classical S-Formulation, and Weak Solutions

This module establishes under standard Lean axioms the foundational analytical objects for the
Neumann Fokker–Planck equation $\partial_t \rho = \Delta \rho - \nabla \cdot (\rho \nabla S_\infty)$
on a Euclidean domain $\Omega$:

1. **Score, drift-diffusion flux, and transport velocity**: the logarithmic gradient (score)
   `FokkerPlanck.logGrad`, Fokker–Planck drift-diffusion flux `FokkerPlanck.fpFlux`, and
   deterministic transport velocity `FokkerPlanck.fpVelocity`, together with their chain-rule,
   scaling, equilibrium, and zero-flux Neumann boundary identities.
2. **Classical Fokker–Planck equation and logarithmic $S$-formulation**: the pointwise classical
   Fokker–Planck predicate `FokkerPlanck.IsClassicalFokkerPlanckOn` and the viscous
   Hamilton–Jacobi $S$-formulation `FokkerPlanck.IsClassicalSFormulationOn`, their exact equivalence
   under the logarithmic change of variable $S = \log \rho$ on positive $C^2$ solutions, and the
   Lagrangian–Eulerian total-derivative identity along characteristic curves.
3. **Probability densities, Wasserstein embeddings, weak solutions, and iid pushforwards**:
   Lebesgue probability densities `FokkerPlanck.IsProbDensityOn` on $\Omega \subseteq \mathbb{R}^d$,
   the induced probability measure `FokkerPlanck.probMeasureOfDensity` and $W_2$-embedding
   `FokkerPlanck.wassersteinOfDensity`, the weak Neumann Fokker–Planck solution predicate
   `FokkerPlanck.IsWeakNeumannFokkerPlanckSolution`, and the measurable pushforward preservation of
   independent identically distributed random variables
   `FokkerPlanck.iIndepFun_and_hasLaw_of_map_eq`.

## Main declarations

* `FokkerPlanck.logGrad`, `FokkerPlanck.logGrad_eq_inv_smul_gradient`,
  `FokkerPlanck.logGrad_const_mul`, `FokkerPlanck.logGrad_const`: logarithmic gradient (score).
* `FokkerPlanck.fpFlux`, `FokkerPlanck.fpVelocity`, `FokkerPlanck.fpVelocity_eq_sub_logGrad`,
  `FokkerPlanck.fpFlux_eq_smul_fpVelocity`, `FokkerPlanck.fpVelocity_eq_zero_of_eq`,
  `FokkerPlanck.fpVelocity_const_target`,
  `FokkerPlanck.inner_fpFlux_eq_zero_iff_inner_gradient_log`: drift-diffusion flux, transport
  velocity, and Neumann boundary condition equivalence.
* `FokkerPlanck.IsClassicalFokkerPlanckOn`, `FokkerPlanck.IsClassicalSFormulationOn`,
  `FokkerPlanck.isClassicalSFormulationOn_log_of_isClassicalFokkerPlanckOn`,
  `FokkerPlanck.isClassicalFokkerPlanckOn_exp_of_isClassicalSFormulationOn`,
  `FokkerPlanck.hasDerivAt_comp_characteristic_of_isClassicalSFormulationOn`: classical equivalence
  with the viscous Hamilton–Jacobi $S$-formulation and characteristic chain rule.
* `FokkerPlanck.IsProbDensityOn`, `FokkerPlanck.probMeasureOfDensity`,
  `FokkerPlanck.isProbabilityMeasure_probMeasureOfDensity`,
  `FokkerPlanck.hasFiniteMoment_two_probMeasureOfDensity`, `FokkerPlanck.wassersteinOfDensity`,
  `FokkerPlanck.IsWeakNeumannFokkerPlanckSolution`,
  `FokkerPlanck.iIndepFun_and_hasLaw_of_map_eq`: weak Neumann Fokker–Planck solutions and iid
  pushforward invariance.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Laplacian NNReal RealInnerProductSpace

namespace FokkerPlanck

/-! ### 1. Score, Drift-Diffusion Flux, and Transport Velocity -/

section ScoreAndFlux

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma eq_of_inner_eq_forall {u v : E} (h : ∀ w : E, ⟪u, w⟫_ℝ = ⟪v, w⟫_ℝ) : u = v := by
  have hsub : ⟪u - v, u - v⟫_ℝ = 0 := by
    rw [inner_sub_left, h (u - v), sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hsub)

private lemma gradient_eq_of_fderiv_eq {f : E → ℝ} {v x : E}
    (h : ∀ w : E, fderiv ℝ f x w = ⟪v, w⟫_ℝ) :
    gradient f x = v :=
  eq_of_inner_eq_forall fun w ↦ by rw [inner_gradient_left, h w]

/-- Logarithmic gradient (score) $\nabla \log \rho(x)$ of a scalar function
$\rho : E \to \mathbb{R}$. -/
def logGrad (ρ : E → ℝ) (x : E) : E :=
  gradient (fun y ↦ Real.log (ρ y)) x

/-- Unfolding of `logGrad`. -/
theorem logGrad_def (ρ : E → ℝ) :
    logGrad ρ = fun x ↦ gradient (fun y ↦ Real.log (ρ y)) x := by
  rfl

/-- Pointwise evaluation of `logGrad`. -/
@[simp, grind =]
theorem logGrad_apply (ρ : E → ℝ) (x : E) :
    logGrad ρ x = gradient (fun y ↦ Real.log (ρ y)) x := by
  rfl

/-- Chain rule for the logarithmic gradient: at any point where `ρ` is differentiable and strictly
positive, `logGrad ρ x = (ρ x)⁻¹ • gradient ρ x`. -/
theorem logGrad_eq_inv_smul_gradient {ρ : E → ℝ} {x : E}
    (hρ : DifferentiableAt ℝ ρ x) (hpos : 0 < ρ x) :
    logGrad ρ x = (ρ x)⁻¹ • gradient ρ x := by
  have hcomp : HasFDerivAt (fun y ↦ Real.log (ρ y)) ((ρ x)⁻¹ • fderiv ℝ ρ x) x :=
    (Real.hasDerivAt_log hpos.ne').comp_hasFDerivAt x hρ.hasFDerivAt
  rw [logGrad_apply]
  refine gradient_eq_of_fderiv_eq fun w ↦ ?_
  rw [hcomp.fderiv, _root_.smul_apply, smul_eq_mul, real_inner_smul_left, inner_gradient_left]

/-- Positive multiplicative scaling invariance of the logarithmic gradient: multiplying `ρ` by a
strictly positive constant `c` leaves `logGrad` unchanged at points of differentiability and
positivity. -/
theorem logGrad_const_mul {c : ℝ} {ρ : E → ℝ} {x : E}
    (hc : 0 < c) (hpos : 0 < ρ x) (hρ : DifferentiableAt ℝ ρ x) :
    logGrad (fun y ↦ c * ρ y) x = logGrad ρ x := by
  have hcρ : DifferentiableAt ℝ (fun y ↦ c * ρ y) x := hρ.const_mul c
  have hgrad_mul : gradient (fun y ↦ c * ρ y) x = c • gradient ρ x := by
    refine gradient_eq_of_fderiv_eq fun w ↦ ?_
    rw [(hρ.hasFDerivAt.const_mul c).fderiv, _root_.smul_apply, smul_eq_mul,
      real_inner_smul_left, inner_gradient_left]
  rw [logGrad_eq_inv_smul_gradient hcρ (mul_pos hc hpos),
    logGrad_eq_inv_smul_gradient hρ hpos, hgrad_mul, smul_smul]
  congr 1
  field_simp [hc.ne', hpos.ne']

/-- The logarithmic gradient of any constant scalar function vanishes identically. -/
theorem logGrad_const (c : ℝ) (x : E) :
    logGrad (fun _ : E ↦ c) x = 0 := by
  rw [logGrad_apply]
  exact gradient_fun_const x (Real.log c)

/-- Fokker–Planck drift-diffusion flux $J(\rho)(x) = \rho(x)\,\nabla S_\infty(x) - \nabla \rho(x)$
associated with the target log-potential $S_\infty : E \to \mathbb{R}$. -/
def fpFlux (Sinf : E → ℝ) (ρ : E → ℝ) (x : E) : E :=
  ρ x • gradient Sinf x - gradient ρ x

/-- Unfolding of `fpFlux`. -/
theorem fpFlux_def (Sinf : E → ℝ) (ρ : E → ℝ) :
    fpFlux Sinf ρ = fun x ↦ ρ x • gradient Sinf x - gradient ρ x := by
  rfl

/-- Pointwise evaluation of `fpFlux`. -/
@[simp, grind =]
theorem fpFlux_apply (Sinf : E → ℝ) (ρ : E → ℝ) (x : E) :
    fpFlux Sinf ρ x = ρ x • gradient Sinf x - gradient ρ x := by
  rfl

/-- Deterministic Fokker–Planck transport velocity
$v(t, x) = \nabla (S_\infty - \log \rho(t, \cdot))(x)$. -/
def fpVelocity (Sinf : E → ℝ) (ρ : ℝ → E → ℝ) (t : ℝ) (x : E) : E :=
  gradient (fun y ↦ Sinf y - Real.log (ρ t y)) x

/-- Unfolding of `fpVelocity`. -/
theorem fpVelocity_def (Sinf : E → ℝ) (ρ : ℝ → E → ℝ) (t : ℝ) :
    fpVelocity Sinf ρ t = fun x ↦ gradient (fun y ↦ Sinf y - Real.log (ρ t y)) x := by
  rfl

/-- Pointwise evaluation of `fpVelocity`. -/
@[simp, grind =]
theorem fpVelocity_apply (Sinf : E → ℝ) (ρ : ℝ → E → ℝ) (t : ℝ) (x : E) :
    fpVelocity Sinf ρ t x = gradient (fun y ↦ Sinf y - Real.log (ρ t y)) x := by
  rfl

/-- Decomposition of the Fokker–Planck transport velocity as the target score minus the density
score when both terms are differentiable at `x`. -/
theorem fpVelocity_eq_sub_logGrad {Sinf : E → ℝ} {ρ : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hS : DifferentiableAt ℝ Sinf x) (hlog : DifferentiableAt ℝ (fun y ↦ Real.log (ρ t y)) x) :
    fpVelocity Sinf ρ t x = gradient Sinf x - logGrad (ρ t) x := by
  rw [fpVelocity_apply]
  refine gradient_eq_of_fderiv_eq fun w ↦ ?_
  rw [fderiv_fun_sub hS hlog, _root_.sub_apply, inner_sub_left, inner_gradient_left,
    logGrad_apply, inner_gradient_left]

/-- Relation between the Fokker–Planck flux and transport velocity:
$J(\rho(t))(x) = \rho(t, x)\,v(t, x)$ whenever $\rho(t, x) > 0$ and both $S_\infty$ and $\rho(t)$
are differentiable at $x$. -/
theorem fpFlux_eq_smul_fpVelocity {Sinf : E → ℝ} {ρ : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hpos : 0 < ρ t x) (hS : DifferentiableAt ℝ Sinf x) (hρ : DifferentiableAt ℝ (ρ t) x) :
    fpFlux Sinf (ρ t) x = ρ t x • fpVelocity Sinf ρ t x := by
  have hlog : DifferentiableAt ℝ (fun y ↦ Real.log (ρ t y)) x := hρ.log hpos.ne'
  rw [fpVelocity_eq_sub_logGrad hS hlog, smul_sub, logGrad_eq_inv_smul_gradient hρ hpos, smul_smul,
    mul_inv_cancel₀ hpos.ne', one_smul, fpFlux_apply]

/-- At the Boltzmann–Gibbs equilibrium $\rho(t) = \exp \circ S_\infty$, the Fokker–Planck transport
velocity vanishes identically. -/
theorem fpVelocity_eq_zero_of_eq {Sinf : E → ℝ} {ρ : ℝ → E → ℝ} {t : ℝ} {x : E}
    (heq : ρ t = Real.exp ∘ Sinf) :
    fpVelocity Sinf ρ t x = 0 := by
  rw [fpVelocity_apply, heq]
  simp only [Function.comp_apply, Real.log_exp, sub_self]
  exact gradient_fun_const x 0

/-- For a constant target log-potential $S_\infty \equiv c$, the Fokker–Planck transport velocity
reduces to the negative score $-\nabla \log \rho(t, x)$. -/
theorem fpVelocity_const_target (c : ℝ) (ρ : ℝ → E → ℝ) (t : ℝ) (x : E) :
    fpVelocity (fun _ : E ↦ c) ρ t x = -logGrad (ρ t) x := by
  rw [fpVelocity_apply]
  refine gradient_eq_of_fderiv_eq fun w ↦ ?_
  have hfd : fderiv ℝ (fun y ↦ c - Real.log (ρ t y)) x =
      -fderiv ℝ (fun y ↦ Real.log (ρ t y)) x :=
    fderiv_const_sub (𝕜 := ℝ) (f := fun y ↦ Real.log (ρ t y)) (x := x) c
  rw [hfd, _root_.neg_apply, inner_neg_left, logGrad_apply, inner_gradient_left]

/-- Zero-flux Neumann boundary condition equivalence: for $\rho(x) > 0$ with $\rho$ and $S_\infty$
differentiable at $x$, the normal flux $\langle J(\rho)(x), n \rangle$ vanishes if and only if
$\langle \nabla \log \rho(x), n \rangle = \langle \nabla S_\infty(x), n \rangle$. -/
theorem inner_fpFlux_eq_zero_iff_inner_gradient_log {Sinf ρ : E → ℝ} {x n : E}
    (hpos : 0 < ρ x) (hρ : DifferentiableAt ℝ ρ x) (hS : DifferentiableAt ℝ Sinf x) :
    ⟪fpFlux Sinf ρ x, n⟫_ℝ = 0 ↔ ⟪logGrad ρ x, n⟫_ℝ = ⟪gradient Sinf x, n⟫_ℝ := by
  have hflux : fpFlux Sinf ρ x = ρ x • fpVelocity Sinf (fun _ ↦ ρ) 0 x :=
    fpFlux_eq_smul_fpVelocity (ρ := fun _ ↦ ρ) (t := 0) hpos hS hρ
  rw [hflux, fpVelocity_eq_sub_logGrad hS (hρ.log hpos.ne'), real_inner_smul_left, mul_eq_zero,
    or_iff_right hpos.ne', inner_sub_left, sub_eq_zero, eq_comm]

end ScoreAndFlux

/-! ### 2. Classical Fokker–Planck Equation and Logarithmic $S$-Formulation -/

section ClassicalFormulation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pointwise classical Fokker–Planck equation
$\partial_t \rho = \Delta \rho - \nabla \cdot (\rho \nabla S_\infty)$ on
$(0, \infty) \times \Omega$. -/
def IsClassicalFokkerPlanckOn (Ω : Set E) (Sinf : E → ℝ) (ρ : ℝ → E → ℝ) : Prop :=
  ∀ t > 0, ∀ x ∈ Ω,
    HasDerivAt (fun s ↦ ρ s x)
      (Δ (ρ t) x -
        LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ ρ t y • gradient Sinf y) x : E →ₗ[ℝ] E)) t

/-- Characterization of `IsClassicalFokkerPlanckOn`. -/
theorem isClassicalFokkerPlanckOn_iff (Ω : Set E) (Sinf : E → ℝ) (ρ : ℝ → E → ℝ) :
    IsClassicalFokkerPlanckOn Ω Sinf ρ ↔
      ∀ t > 0, ∀ x ∈ Ω,
        HasDerivAt (fun s ↦ ρ s x)
          (Δ (ρ t) x -
            LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ ρ t y • gradient Sinf y) x : E →ₗ[ℝ] E)) t :=
  Iff.rfl

/-- Pointwise classical viscous Hamilton–Jacobi $S$-formulation
$\partial_t S = \Delta S - \Delta S_\infty - \langle \nabla(S_\infty - S), \nabla S \rangle$
on $(0, \infty) \times \Omega$. -/
def IsClassicalSFormulationOn (Ω : Set E) (Sinf : E → ℝ) (S : ℝ → E → ℝ) : Prop :=
  ∀ t > 0, ∀ x ∈ Ω,
    HasDerivAt (fun s ↦ S s x)
      (Δ (S t) x - Δ Sinf x - ⟪gradient (fun y ↦ Sinf y - S t y) x, gradient (S t) x⟫_ℝ) t

/-- Characterization of `IsClassicalSFormulationOn`. -/
theorem isClassicalSFormulationOn_iff (Ω : Set E) (Sinf : E → ℝ) (S : ℝ → E → ℝ) :
    IsClassicalSFormulationOn Ω Sinf S ↔
      ∀ t > 0, ∀ x ∈ Ω,
        HasDerivAt (fun s ↦ S s x)
          (Δ (S t) x - Δ Sinf x -
            ⟪gradient (fun y ↦ Sinf y - S t y) x, gradient (S t) x⟫_ℝ) t :=
  Iff.rfl

private lemma trace_fderiv_gradient_eq_laplacian {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) :
    LinearMap.trace ℝ E (fderiv ℝ (gradient f) x : E →ₗ[ℝ] E) = Δ f x := by
  have hgrad_eq : gradient f = fun y ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f y) := rfl
  have hfg : fderiv ℝ (gradient f) x =
      (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ f) x) := by
    rw [hgrad_eq]
    exact ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.hasFDerivAt.comp x
      hf.hasFDerivAt).fderiv
  set b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner (fderiv ℝ (gradient f) x : E →ₗ[ℝ] E) b,
    TauCeti.laplacian_eq_traceL, TauCeti.traceL_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.coe_coe, hfg, ContinuousLinearMap.comp_apply]
  change ⟪b i, (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fderiv ℝ f) x (b i))⟫_ℝ = _
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]

private lemma trace_fderiv_smul_gradient_eq {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : ContDiffAt ℝ 2 g x) :
    LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ f y • gradient g y) x : E →ₗ[ℝ] E) =
      f x * Δ g x + ⟪gradient f x, gradient g x⟫_ℝ := by
  have hg' : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hgradg : DifferentiableAt ℝ (gradient g) x :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.differentiableAt.comp x hg'
  rw [TauCeti.trace_fderiv_smul hf hgradg, trace_fderiv_gradient_eq_laplacian hg',
    ← inner_gradient_left]

/-- Passing from a strictly positive $C^2$ classical Fokker–Planck solution $\rho$ to its logarithm
$S(t, x) = \log \rho(t, x)$ yields a classical solution of the viscous Hamilton–Jacobi
$S$-formulation. -/
theorem isClassicalSFormulationOn_log_of_isClassicalFokkerPlanckOn
    {Ω : Set E} {Sinf : E → ℝ} {ρ : ℝ → E → ℝ}
    (hfp : IsClassicalFokkerPlanckOn Ω Sinf ρ)
    (hSinf : ∀ x ∈ Ω, ContDiffAt ℝ 2 Sinf x)
    (hρ : ∀ t > 0, ∀ x ∈ Ω, ContDiffAt ℝ 2 (ρ t) x)
    (hpos : ∀ t > 0, ∀ x ∈ Ω, 0 < ρ t x) :
    IsClassicalSFormulationOn Ω Sinf (fun t x ↦ Real.log (ρ t x)) := by
  intro t ht x hx
  have hρc2 : ContDiffAt ℝ 2 (ρ t) x := hρ t ht x hx
  have hρd : DifferentiableAt ℝ (ρ t) x := hρc2.differentiableAt (by norm_num)
  have hSinfc2 : ContDiffAt ℝ 2 Sinf x := hSinf x hx
  have hSinfd : DifferentiableAt ℝ Sinf x := hSinfc2.differentiableAt (by norm_num)
  have hpt : 0 < ρ t x := hpos t ht x hx
  have hlogc2 : ContDiffAt ℝ 2 Real.log (ρ t x) := Real.contDiffAt_log.mpr hpt.ne'
  have hlogd : DifferentiableAt ℝ (fun y ↦ Real.log (ρ t y)) x := hρd.log hpt.ne'
  have hderiv_log : deriv Real.log (ρ t x) = (ρ t x)⁻¹ := Real.deriv_log (ρ t x)
  have hderiv2_log : deriv (deriv Real.log) (ρ t x) = -((ρ t x) ^ 2)⁻¹ := by
    have hfun : deriv Real.log = fun r : ℝ ↦ r⁻¹ := funext Real.deriv_log
    rw [hfun, (hasDerivAt_inv hpt.ne').deriv]
  have hlap : Δ (fun y ↦ Real.log (ρ t y)) x =
      -((ρ t x) ^ 2)⁻¹ * ‖gradient (ρ t) x‖ ^ 2 + (ρ t x)⁻¹ * Δ (ρ t) x := by
    change Δ (Real.log ∘ ρ t) x = _
    rw [hlogc2.laplacian_comp hρc2, hderiv_log, hderiv2_log]
  have hdiv := trace_fderiv_smul_gradient_eq hρd hSinfc2
  have htime : HasDerivAt (fun s ↦ Real.log (ρ s x))
      ((Δ (ρ t) x -
        LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ ρ t y • gradient Sinf y) x : E →ₗ[ℝ] E)) /
        ρ t x) t :=
    (hfp t ht x hx).log hpt.ne'
  refine htime.congr_deriv ?_
  have hgrad_sub : gradient (fun y ↦ Sinf y - Real.log (ρ t y)) x =
      gradient Sinf x - (ρ t x)⁻¹ • gradient (ρ t) x := by
    have h1 := fpVelocity_eq_sub_logGrad hSinfd hlogd
    rw [fpVelocity_apply] at h1
    rw [h1, logGrad_eq_inv_smul_gradient hρd hpt]
  have hgrad_log : gradient (fun y ↦ Real.log (ρ t y)) x = (ρ t x)⁻¹ • gradient (ρ t) x := by
    simpa only [logGrad_apply] using logGrad_eq_inv_smul_gradient hρd hpt
  rw [hdiv, hlap, hgrad_sub, hgrad_log, inner_sub_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm (gradient Sinf x) (gradient (ρ t) x)]
  field_simp [hpt.ne']
  ring

/-- Exponentiating a $C^2$ classical solution $S$ of the viscous Hamilton–Jacobi $S$-formulation
yields a positive classical solution $\rho(t, x) = \exp(S(t, x))$ of the Fokker–Planck equation. -/
theorem isClassicalFokkerPlanckOn_exp_of_isClassicalSFormulationOn
    {Ω : Set E} {Sinf : E → ℝ} {S : ℝ → E → ℝ}
    (hS : IsClassicalSFormulationOn Ω Sinf S)
    (hSinf : ∀ x ∈ Ω, ContDiffAt ℝ 2 Sinf x)
    (hSc2 : ∀ t > 0, ∀ x ∈ Ω, ContDiffAt ℝ 2 (S t) x) :
    IsClassicalFokkerPlanckOn Ω Sinf (fun t x ↦ Real.exp (S t x)) := by
  intro t ht x hx
  have hStc2 : ContDiffAt ℝ 2 (S t) x := hSc2 t ht x hx
  have hStd : DifferentiableAt ℝ (S t) x := hStc2.differentiableAt (by norm_num)
  have hSinfc2 : ContDiffAt ℝ 2 Sinf x := hSinf x hx
  have hSinfd : DifferentiableAt ℝ Sinf x := hSinfc2.differentiableAt (by norm_num)
  have hexpc2 : ContDiffAt ℝ 2 Real.exp (S t x) := Real.contDiff_exp.contDiffAt
  have hexpd : DifferentiableAt ℝ (fun y ↦ Real.exp (S t y)) x := hStd.exp
  have hlap : Δ (fun y ↦ Real.exp (S t y)) x =
      Real.exp (S t x) * ‖gradient (S t) x‖ ^ 2 + Real.exp (S t x) * Δ (S t) x := by
    change Δ (Real.exp ∘ S t) x = _
    rw [hexpc2.laplacian_comp hStc2]
    simp only [Real.deriv_exp]
  have hgrad_exp : gradient (fun y ↦ Real.exp (S t y)) x =
      Real.exp (S t x) • gradient (S t) x := by
    have hcomp : HasFDerivAt (fun y ↦ Real.exp (S t y))
        (Real.exp (S t x) • fderiv ℝ (S t) x) x :=
      (Real.hasDerivAt_exp (S t x)).comp_hasFDerivAt x hStd.hasFDerivAt
    refine gradient_eq_of_fderiv_eq fun w ↦ ?_
    rw [hcomp.fderiv, _root_.smul_apply, smul_eq_mul, real_inner_smul_left, inner_gradient_left]
  have hgrad_sub : gradient (fun y ↦ Sinf y - S t y) x =
      gradient Sinf x - gradient (S t) x := by
    refine gradient_eq_of_fderiv_eq fun w ↦ ?_
    rw [fderiv_fun_sub hSinfd hStd, _root_.sub_apply, inner_sub_left,
      inner_gradient_left, inner_gradient_left]
  have hdiv := trace_fderiv_smul_gradient_eq hexpd hSinfc2
  have htime : HasDerivAt (fun s ↦ Real.exp (S s x))
      (Real.exp (S t x) *
        (Δ (S t) x - Δ Sinf x -
          ⟪gradient (fun y ↦ Sinf y - S t y) x, gradient (S t) x⟫_ℝ)) t :=
    (hS t ht x hx).exp
  refine htime.congr_deriv ?_
  rw [hdiv, hlap, hgrad_exp, hgrad_sub, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_comm (gradient (S t) x) (gradient Sinf x)]
  ring

/-- **Lagrangian–Eulerian chain rule**: along any characteristic curve $\gamma$ solving
$\dot{\gamma}(t) = \nabla (S_\infty - S(t, \cdot))(\gamma(t))$, a jointly differentiable classical
solution $S$ of the viscous Hamilton–Jacobi $S$-formulation satisfies
$\frac{\mathrm{d}}{\mathrm{d}t} S(t, \gamma(t)) =
\Delta S(t, \gamma(t)) - \Delta S_\infty(\gamma(t))$. -/
theorem hasDerivAt_comp_characteristic_of_isClassicalSFormulationOn
    {Ω : Set E} {Sinf : E → ℝ} {S : ℝ → E → ℝ} {γ : ℝ → E} {t : ℝ}
    (hS : IsClassicalSFormulationOn Ω Sinf S)
    (ht : 0 < t) (hγΩ : γ t ∈ Ω)
    (hγ : HasDerivAt γ (gradient (fun y ↦ Sinf y - S t y) (γ t)) t)
    (hdiff : DifferentiableAt ℝ (Function.uncurry S) (t, γ t)) :
    HasDerivAt (fun s ↦ S s (γ s)) (Δ (S t) (γ t) - Δ Sinf (γ t)) t := by
  set v : E := gradient (fun y ↦ Sinf y - S t y) (γ t)
  set L : ℝ × E →L[ℝ] ℝ := fderiv ℝ (Function.uncurry S) (t, γ t)
  have hL : HasFDerivAt (Function.uncurry S) L (t, γ t) := hdiff.hasFDerivAt
  have htime_fderiv : HasDerivAt (fun s ↦ S s (γ t)) (L (1, 0)) t := by
    have hp : HasDerivAt (fun s : ℝ ↦ (s, γ t)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t (γ t))
    exact hL.comp_hasDerivAt t hp
  have hL10 : L (1, 0) = Δ (S t) (γ t) - Δ Sinf (γ t) - ⟪v, gradient (S t) (γ t)⟫_ℝ :=
    htime_fderiv.unique (hS t ht (γ t) hγΩ)
  have hspace : HasFDerivAt (S t) (L.comp (ContinuousLinearMap.inr ℝ ℝ E)) (γ t) := by
    have hp : HasFDerivAt (fun y : E ↦ (t, y)) (ContinuousLinearMap.inr ℝ ℝ E) (γ t) :=
      (hasFDerivAt_const t (γ t)).prodMk (hasFDerivAt_id (γ t))
    exact hL.comp (γ t) hp
  have hL0v : L (0, v) = ⟪gradient (S t) (γ t), v⟫_ℝ := by
    have := congrArg (fun f : E →L[ℝ] ℝ ↦ f v) hspace.fderiv
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      inner_gradient_left] using this.symm
  have hcomp : HasDerivAt (fun s ↦ S s (γ s)) (L (1, v)) t := by
    have hp : HasDerivAt (fun s : ℝ ↦ (s, γ s)) (1, v) t := (hasDerivAt_id t).prodMk hγ
    exact hL.comp_hasDerivAt t hp
  refine hcomp.congr_deriv ?_
  have hsplit : ((1 : ℝ), v) = (1, 0) + (0, v) := by simp
  rw [hsplit, map_add, hL10, hL0v, real_inner_comm (gradient (S t) (γ t)) v]
  ring

end ClassicalFormulation

/-! ### 3. Probability Densities, Wasserstein Embedding, Weak Solutions, and IID Pushforwards -/

section WeakSolutions

/-- Predicate asserting that `ρ` is a Lebesgue probability density supported on `Ω ⊆ ℝ^d`. -/
def IsProbDensityOn {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Measurable ρ ∧ (∀ x ∈ Ω, 0 ≤ ρ x) ∧ (∀ x ∉ Ω, ρ x = 0) ∧ ∫ x in Ω, ρ x = 1

/-- Characterization of `IsProbDensityOn`. -/
@[simp, grind =]
theorem isProbDensityOn_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsProbDensityOn Ω ρ ↔
      Measurable ρ ∧ (∀ x ∈ Ω, 0 ≤ ρ x) ∧ (∀ x ∉ Ω, ρ x = 0) ∧ ∫ x in Ω, ρ x = 1 :=
  Iff.rfl

/-- Measure on `ℝ^d` induced by a scalar density `ρ` restricted to `Ω`:
$\mu_\rho = (\mathrm{Leb}\llcorner \Omega) \cdot \rho_+$. -/
def probMeasureOfDensity {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (ρ x))

/-- Unfolding of `probMeasureOfDensity`. -/
theorem probMeasureOfDensity_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    probMeasureOfDensity Ω ρ = (volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (ρ x)) := by
  rfl

/-- Every probability density `IsProbDensityOn Ω ρ` induces a probability measure via
`probMeasureOfDensity Ω ρ`. -/
theorem isProbabilityMeasure_probMeasureOfDensity {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsProbDensityOn Ω ρ) :
    IsProbabilityMeasure (probMeasureOfDensity Ω ρ) := by
  rcases hρ with ⟨_, hnonneg_in, hzero_out, hint⟩
  have hnonneg : ∀ x, 0 ≤ ρ x := fun x ↦ by
    by_cases hx : x ∈ Ω
    · exact hnonneg_in x hx
    · rw [hzero_out x hx]
  have hInt : Integrable ρ (volume.restrict Ω) := by
    by_contra hnot
    have h0 : ∫ x in Ω, ρ x = 0 := integral_undef hnot
    linarith
  refine ⟨?_⟩
  rw [probMeasureOfDensity_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hnonneg), hint, ENNReal.ofReal_one]

/-- On a bounded set `Ω ⊆ ℝ^d`, the probability measure induced by any probability density
`IsProbDensityOn Ω ρ` has finite second moment. -/
theorem hasFiniteMoment_two_probMeasureOfDensity {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : Bornology.IsBounded Ω) (hρ : IsProbDensityOn Ω ρ) :
    TauCeti.HasFiniteMoment 2 (probMeasureOfDensity Ω ρ) := by
  have : IsProbabilityMeasure (probMeasureOfDensity Ω ρ) :=
    isProbabilityMeasure_probMeasureOfDensity hρ
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin d))).1 hΩ
  have hnull :
      probMeasureOfDensity Ω ρ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = 0 := by
    rw [probMeasureOfDensity_def,
      withDensity_apply _ Metric.isClosed_closedBall.measurableSet.compl]
    have hzero : ∀ x ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
        ENNReal.ofReal (ρ x) = 0 := fun x hx ↦ by
      have hxΩ : x ∉ Ω := fun h ↦ hx (hR h)
      rw [hρ.2.2.1 x hxΩ, ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun Metric.isClosed_closedBall.measurableSet.compl hzero,
      lintegral_zero]
  have hae : ∀ᵐ x ∂(probMeasureOfDensity Ω ρ),
      x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R :=
    ae_iff.2 hnull
  refine TauCeti.hasFiniteMoment_def.2 ⟨0,
    MemLp.of_eNorm_bound (C := ENNReal.ofReal R)
      measurable_edist_right.aestronglyMeasurable ENNReal.ofReal_ne_top (hae.mono fun x hx ↦ ?_)⟩
  rw [eNorm_eq_self, edist_comm, edist_dist]
  exact ENNReal.ofReal_le_ofReal (Metric.mem_closedBall.1 hx)

/-- Element of the $2$-Wasserstein space `TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))`
represented by a probability density `ρ` on a bounded set `Ω`. -/
def wassersteinOfDensity {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : Bornology.IsBounded Ω) (hρ : IsProbDensityOn Ω ρ) :
    TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) :=
  TauCeti.WassersteinSpace.mk
    ⟨probMeasureOfDensity Ω ρ, isProbabilityMeasure_probMeasureOfDensity hρ⟩
    (hasFiniteMoment_two_probMeasureOfDensity hΩ hρ)

/-- Underlying measure of `wassersteinOfDensity hΩ hρ`. -/
@[simp, grind =]
theorem coe_wassersteinOfDensity {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : Bornology.IsBounded Ω) (hρ : IsProbDensityOn Ω ρ) :
    ((wassersteinOfDensity hΩ hρ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d))) = probMeasureOfDensity Ω ρ := by
  exact (congrArg ProbabilityMeasure.toMeasure
    (TauCeti.WassersteinSpace.coe_mk _ _)).trans (ProbabilityMeasure.coe_mk _ _)

/-- Weak solution of the Neumann Fokker–Planck equation on an open domain
$\Omega \subseteq \mathbb{R}^d$ with initial density $\rho_0$ and positive target equilibrium
density $\rho_\infty$:
1. $\rho(t)$ is a probability density on $\Omega$ for all $t \ge 0$;
2. $t \mapsto \rho(t)\,\mathrm{Leb}\llcorner\Omega$ defines a continuous curve in
   $W_2(\mathbb{R}^d)$ on $[0, \infty)$;
3. $\rho(0) = \rho_0$ almost everywhere on $\Omega$;
4. on every compactly interior time interval $(a, b) \subset (0, \infty)$, $\rho \in L^2((a, b);
   W^{1,2}(\Omega))$ and satisfies the Neumann weak formulation against every $C^2$ test function
   $\varphi : \mathbb{R}^d \to \mathbb{R}$. -/
def IsWeakNeumannFokkerPlanckSolution {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ρ₀ ρinf : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ t ≥ 0, IsProbDensityOn (Ω : Set _) (ρ t)) ∧
  (∃ μ : C(Set.Ici (0 : ℝ), TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))),
    ∀ t : Set.Ici (0 : ℝ),
      ((μ t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))) =
        probMeasureOfDensity (Ω : Set _) (ρ t)) ∧
  (ρ 0 =ᵐ[volume.restrict (Ω : Set _)] ρ₀) ∧
  (∀ a b : ℝ, 0 < a → a < b →
    ∃ w : ℝ → TauCeti.W1p volume Ω 2,
      MemLp (fun t ↦ TauCeti.W1p.gradient (w t)) 2 (volume.restrict (Ioo a b)) ∧
      (∀ t ∈ Ioo a b,
        (TauCeti.W1p.value (w t) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
          ρ t) ∧
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 2 φ →
        (∫ x in (Ω : Set _), φ x * ρ b x) - (∫ x in (Ω : Set _), φ x * ρ a x) =
          ∫ t in a..b, ∫ x in (Ω : Set _),
            ⟪gradient φ x, ρ t x • logGrad ρinf x -
              (TauCeti.W1p.gradient (w t) :
                EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x⟫_ℝ)

/-- Characterization of `IsWeakNeumannFokkerPlanckSolution`. -/
theorem isWeakNeumannFokkerPlanckSolution_iff {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ρ₀ ρinf : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsWeakNeumannFokkerPlanckSolution Ω ρ₀ ρinf ρ ↔
      (∀ t ≥ 0, IsProbDensityOn (Ω : Set _) (ρ t)) ∧
      (∃ μ : C(Set.Ici (0 : ℝ), TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))),
        ∀ t : Set.Ici (0 : ℝ),
          ((μ t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
            Measure (EuclideanSpace ℝ (Fin d))) =
            probMeasureOfDensity (Ω : Set _) (ρ t)) ∧
      (ρ 0 =ᵐ[volume.restrict (Ω : Set _)] ρ₀) ∧
      (∀ a b : ℝ, 0 < a → a < b →
        ∃ w : ℝ → TauCeti.W1p volume Ω 2,
          MemLp (fun t ↦ TauCeti.W1p.gradient (w t)) 2 (volume.restrict (Ioo a b)) ∧
          (∀ t ∈ Ioo a b,
            (TauCeti.W1p.value (w t) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
              ρ t) ∧
          ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 2 φ →
            (∫ x in (Ω : Set _), φ x * ρ b x) - (∫ x in (Ω : Set _), φ x * ρ a x) =
              ∫ t in a..b, ∫ x in (Ω : Set _),
                ⟪gradient φ x, ρ t x • logGrad ρinf x -
                  (TauCeti.W1p.gradient (w t) :
                    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x⟫_ℝ) :=
  Iff.rfl

/-- Pushing forward a family of independent identically distributed random variables with law `μ₀`
by a measurable map `Φ` satisfying `μ₀.map Φ = μt` yields an independent identically distributed
family with law `μt`. -/
theorem iIndepFun_and_hasLaw_of_map_eq {ι Ωp E : Type*}
    [MeasurableSpace Ωp] [MeasurableSpace E]
    {P : Measure Ωp} {μ₀ μt : Measure E} {X : ι → Ωp → E} {Φ : E → E}
    (hind : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ₀ P)
    (hΦ : Measurable Φ) (hmap : μ₀.map Φ = μt) :
    ProbabilityTheory.iIndepFun (fun i ω ↦ Φ (X i ω)) P ∧
      ∀ i, ProbabilityTheory.HasLaw (fun ω ↦ Φ (X i ω)) μt P :=
  ⟨hind.comp (fun _ ↦ Φ) (fun _ ↦ hΦ),
    fun i ↦ ProbabilityTheory.HasLaw.fun_comp ⟨hΦ.aemeasurable, hmap⟩ (hlaw i)⟩

end WeakSolutions

end FokkerPlanck

end
