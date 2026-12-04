module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Dynamics.Flow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lagrangian Descriptors and Finite-Difference Chaos Indicators

This module develops continuous and discrete Lagrangian descriptors together with the four
finite-difference chaos indicators built from scalar diagnostic fields on Euclidean phase spaces:

1. **Continuous Lagrangian descriptors (`PaperLib.Dynamics.forwardLD`,
   `PaperLib.Dynamics.backwardLD`, `PaperLib.Dynamics.lagrangianDescriptor`,
   `PaperLib.Dynamics.flowForwardLD`, `PaperLib.Dynamics.flowBackwardLD`,
   `PaperLib.Dynamics.flowLD`, `PaperLib.Dynamics.ldPIntegrand`)**: forward, backward, and
   bilateral trajectory integrals, collapse to a single interval integral on
   $[t_0 - \tau, t_0 + \tau]$, nonnegativity and monotonicity in $\tau \ge 0$, semigroup
   concatenation along flows, ordinary differential equation augmentation
   $\frac{\mathrm{d}}{\mathrm{d}\tau} \mathcal{L}_f = \mathcal{F}(\varphi_\tau(x_0), t_0 + \tau)$
   for continuous integrands, time-reversal symmetry, and subadditivity of the $p$-norm
   vector-field integrand for $0 \le p \le 1$.
2. **Discrete Lagrangian descriptors (`PaperLib.Dynamics.discreteForwardLD`,
   `PaperLib.Dynamics.discreteBackwardLD`, `PaperLib.Dynamics.discreteLD`)**: forward, backward,
   and bilateral $p$-displacement sums along orbits of invertible maps
   $f \in \mathrm{Perm}(\mathbb{R}^d)$, inverse-map duality
   $\mathcal{L}_b(f) = \mathcal{L}_f(f^{-1})$, nonnegativity, horizon monotonicity, fixed-point
   vanishing for $p > 0$, the $p = 1/2$ square-root specialization, and continuity for
   homeomorphisms.
3. **Finite-difference chaos indicators (`PaperLib.Dynamics.ldGridPos`,
   `PaperLib.Dynamics.ldGridNeg`, `PaperLib.Dynamics.ldDiffIndicator`,
   `PaperLib.Dynamics.ldRatioIndicator`, `PaperLib.Dynamics.ldCentDiffIndicator`,
   `PaperLib.Dynamics.ldSecDiffIndicator`)**: axial neighbor stencils $x_0 \pm \sigma_i e_i$ on
   `EuclideanSpace ℝ (Fin n)`, nonnegativity, exact pointwise and uniform-step domination bounds
   $R_L^n \le D_L^n$, $2 M(x_0) R_L^n \le \sigma^2 S_L^n$, and $\sigma C_L^n \le M(x_0) D_L^n$,
   affine-field vanishing of $R_L^n$ and $S_L^n$, and continuum differential limits as uniform
   $\sigma \to 0^+$ recovering coordinate first derivatives for $C_L^n$ and $\sigma^{-1} D_L^n$ and
   pure second partial derivatives for $S_L^n$ under $C^2$ regularity.
4. **Planar Euclidean witnesses (`PaperLib.Dynamics.ldWitnessQuad`,
   `PaperLib.Dynamics.ldWitnessAffine`, `PaperLib.Dynamics.ldWitnessCusp`)**: explicit benchmarks
   on `EuclideanSpace ℝ (Fin 2)` certifying equality attainment in the indicator inequalities on
   smooth quadratic and affine profiles and $O(\sigma^{-1})$ blow-up of $S_L^2$ across a non-$C^2$
   hyperbolic ridge cusp $1 + |x|$.

## Main declarations

- `PaperLib.Dynamics.forwardLD`, `PaperLib.Dynamics.backwardLD`,
  `PaperLib.Dynamics.lagrangianDescriptor`, `PaperLib.Dynamics.lagrangianDescriptor_eq_integral`,
  `PaperLib.Dynamics.forwardLD_nonneg`, `PaperLib.Dynamics.backwardLD_nonneg`,
  `PaperLib.Dynamics.lagrangianDescriptor_nonneg`, `PaperLib.Dynamics.forwardLD_mono`,
  `PaperLib.Dynamics.backwardLD_mono`, `PaperLib.Dynamics.lagrangianDescriptor_mono`
- `PaperLib.Dynamics.flowForwardLD`, `PaperLib.Dynamics.flowBackwardLD`,
  `PaperLib.Dynamics.flowLD`, `PaperLib.Dynamics.flowForwardLD_add`,
  `PaperLib.Dynamics.hasDerivAt_flowForwardLD`,
  `PaperLib.Dynamics.flowBackwardLD_eq_flowForwardLD_of_symm`, `PaperLib.Dynamics.flowLD_symm`
- `PaperLib.Dynamics.ldPIntegrand`, `PaperLib.Dynamics.ldPIntegrand_nonneg`,
  `PaperLib.Dynamics.ldPIntegrand_eq_zero_of_zero`, `PaperLib.Dynamics.ldPIntegrand_half`,
  `PaperLib.Dynamics.ldPIntegrand_add_le`
- `PaperLib.Dynamics.discreteForwardLD`, `PaperLib.Dynamics.discreteBackwardLD`,
  `PaperLib.Dynamics.discreteLD`, `PaperLib.Dynamics.discreteLD_eq_add`,
  `PaperLib.Dynamics.discreteBackwardLD_eq_discreteForwardLD_symm`,
  `PaperLib.Dynamics.discreteLD_nonneg`, `PaperLib.Dynamics.discreteForwardLD_mono`,
  `PaperLib.Dynamics.discreteLD_mono`, `PaperLib.Dynamics.discreteLD_eq_zero_of_fixed`,
  `PaperLib.Dynamics.discreteLD_half`, `PaperLib.Dynamics.continuous_discreteLD`
- `PaperLib.Dynamics.ldGridPos`, `PaperLib.Dynamics.ldGridNeg`,
  `PaperLib.Dynamics.ldDiffIndicator`, `PaperLib.Dynamics.ldRatioIndicator`,
  `PaperLib.Dynamics.ldCentDiffIndicator`, `PaperLib.Dynamics.ldSecDiffIndicator`,
  `PaperLib.Dynamics.ldRatioIndicator_le_ldDiffIndicator`,
  `PaperLib.Dynamics.two_mul_mul_ldRatioIndicator_le_sq_mul_ldSecDiffIndicator`,
  `PaperLib.Dynamics.mul_ldCentDiffIndicator_le_mul_ldDiffIndicator`,
  `PaperLib.Dynamics.ldRatioIndicator_eq_zero_of_affine`,
  `PaperLib.Dynamics.ldSecDiffIndicator_eq_zero_of_affine`,
  `PaperLib.Dynamics.tendsto_ldCentDiffIndicator`, `PaperLib.Dynamics.tendsto_ldDiffIndicator`,
  `PaperLib.Dynamics.tendsto_ldSecDiffIndicator`
- `PaperLib.Dynamics.ldWitnessQuad`, `PaperLib.Dynamics.ldWitnessAffine`,
  `PaperLib.Dynamics.ldWitnessCusp`,
  `PaperLib.Dynamics.tendsto_ldSecDiffIndicator_ldWitnessCusp_atTop`

## References

- J. Guckenheimer and P. Holmes, *Nonlinear Oscillations, Dynamical Systems, and Bifurcations of
  Vector Fields*, Springer-Verlag, New York, 1983. DOI `10.1007/978-1-4612-1140-2`.
- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, Springer-Verlag, New York, 1989.
  DOI `10.1007/978-1-4757-2063-1`.
- L. Perko, *Differential Equations and Dynamical Systems*, Springer-Verlag, New York, 2001.
  DOI `10.1007/978-1-4613-0003-8`.
- A. M. Mancho, S. Wiggins, J. Curbelo, and C. Mendoza, *Lagrangian descriptors: A method for
  revealing phase space structures of general time dependent dynamical systems*, Communications in
  Nonlinear Science and Numerical Simulation (2013). DOI `10.1016/j.cnsns.2013.05.002`.
- R. Barrio, W. Borczyk, and S. Breiter, *Spurious structures in chaos indicators maps*, Chaos,
  Solitons & Fractals (2007). DOI `10.1016/j.chaos.2007.09.084`.
-/

public section

open Filter Finset Function MeasureTheory Set
open scoped ContDiff Interval Topology

namespace PaperLib.Dynamics

/-! ### 1. Continuous Lagrangian Descriptors -/

section ContinuousCurve

variable {E : Type*}

/-- The forward Lagrangian descriptor $\int_{t_0}^{t_0 + \tau} F(\gamma(t), t)\,\mathrm{d}t$ along a
curve $\gamma : \mathbb{R} \to E$ from initial time $t_0$ over horizon $\tau$. -/
@[expose]
noncomputable def forwardLD (F : E → ℝ → ℝ) (γ : ℝ → E) (t₀ τ : ℝ) : ℝ :=
  ∫ t in t₀..(t₀ + τ), F (γ t) t

theorem forwardLD_def (F : E → ℝ → ℝ) (γ : ℝ → E) (t₀ τ : ℝ) :
    forwardLD F γ t₀ τ = ∫ t in t₀..(t₀ + τ), F (γ t) t := rfl

@[simp, grind =]
theorem forwardLD_zero (F : E → ℝ → ℝ) (γ : ℝ → E) (t₀ : ℝ) : forwardLD F γ t₀ 0 = 0 := by
  simp [forwardLD]

@[simp, grind =]
theorem forwardLD_zero_integrand (γ : ℝ → E) (t₀ τ : ℝ) :
    forwardLD (fun _ _ ↦ (0 : ℝ)) γ t₀ τ = 0 := by simp [forwardLD]

/-- The backward Lagrangian descriptor $\int_{t_0 - \tau}^{t_0} F(\gamma(t), t)\,\mathrm{d}t$ along
a curve $\gamma : \mathbb{R} \to E$ over the backward window $[t_0 - \tau, t_0]$. -/
@[expose]
noncomputable def backwardLD (F : E → ℝ → ℝ) (γ : ℝ → E) (t₀ τ : ℝ) : ℝ :=
  ∫ t in (t₀ - τ)..t₀, F (γ t) t

theorem backwardLD_def (F : E → ℝ → ℝ) (γ : ℝ → E) (t₀ τ : ℝ) :
    backwardLD F γ t₀ τ = ∫ t in (t₀ - τ)..t₀, F (γ t) t := rfl

@[simp, grind =]
theorem backwardLD_zero (F : E → ℝ → ℝ) (γ : ℝ → E) (t₀ : ℝ) : backwardLD F γ t₀ 0 = 0 := by
  simp [backwardLD]

@[simp, grind =]
theorem backwardLD_zero_integrand (γ : ℝ → E) (t₀ τ : ℝ) :
    backwardLD (fun _ _ ↦ (0 : ℝ)) γ t₀ τ = 0 := by simp [backwardLD]

/-- The bilateral Lagrangian descriptor $\mathcal{L}_f + \mathcal{L}_b$ along $\gamma$ centered at
$t_0$ with horizon $\tau$. -/
@[expose]
noncomputable def lagrangianDescriptor (F : E → ℝ → ℝ) (γ : ℝ → E) (t₀ τ : ℝ) : ℝ :=
  forwardLD F γ t₀ τ + backwardLD F γ t₀ τ

theorem lagrangianDescriptor_def (F : E → ℝ → ℝ) (γ : ℝ → E) (t₀ τ : ℝ) :
    lagrangianDescriptor F γ t₀ τ = forwardLD F γ t₀ τ + backwardLD F γ t₀ τ := rfl

@[simp, grind =]
theorem lagrangianDescriptor_zero (F : E → ℝ → ℝ) (γ : ℝ → E) (t₀ : ℝ) :
    lagrangianDescriptor F γ t₀ 0 = 0 := by simp [lagrangianDescriptor]

@[simp, grind =]
theorem lagrangianDescriptor_zero_integrand (γ : ℝ → E) (t₀ τ : ℝ) :
    lagrangianDescriptor (fun _ _ ↦ (0 : ℝ)) γ t₀ τ = 0 := by simp [lagrangianDescriptor]

/-- Collapse of `PaperLib.Dynamics.lagrangianDescriptor` to the single interval integral
$\int_{t_0 - \tau}^{t_0 + \tau} F(\gamma(t), t)\,\mathrm{d}t$ under interval integrability. -/
theorem lagrangianDescriptor_eq_integral {F : E → ℝ → ℝ} {γ : ℝ → E} {t₀ τ : ℝ}
    (hb : IntervalIntegrable (fun t ↦ F (γ t) t) volume (t₀ - τ) t₀)
    (hf : IntervalIntegrable (fun t ↦ F (γ t) t) volume t₀ (t₀ + τ)) :
    lagrangianDescriptor F γ t₀ τ = ∫ t in (t₀ - τ)..(t₀ + τ), F (γ t) t := by
  rw [lagrangianDescriptor_def, add_comm, backwardLD_def, forwardLD_def]
  exact intervalIntegral.integral_add_adjacent_intervals hb hf

/-- Nonnegativity of `PaperLib.Dynamics.forwardLD` for $\tau \ge 0$ and nonnegative integrand on
`Set.uIcc t₀ (t₀ + τ)`. -/
theorem forwardLD_nonneg {F : E → ℝ → ℝ} {γ : ℝ → E} {t₀ τ : ℝ} (hτ : 0 ≤ τ)
    (hF : ∀ t ∈ uIcc t₀ (t₀ + τ), 0 ≤ F (γ t) t) : 0 ≤ forwardLD F γ t₀ τ := by
  have hle : t₀ ≤ t₀ + τ := le_add_of_nonneg_right hτ
  exact intervalIntegral.integral_nonneg hle fun t ht ↦ hF t (by rwa [uIcc_of_le hle])

/-- Nonnegativity of `PaperLib.Dynamics.backwardLD` for $\tau \ge 0$ and nonnegative integrand on
`Set.uIcc (t₀ - τ) t₀`. -/
theorem backwardLD_nonneg {F : E → ℝ → ℝ} {γ : ℝ → E} {t₀ τ : ℝ} (hτ : 0 ≤ τ)
    (hF : ∀ t ∈ uIcc (t₀ - τ) t₀, 0 ≤ F (γ t) t) : 0 ≤ backwardLD F γ t₀ τ := by
  have hle : t₀ - τ ≤ t₀ := sub_le_self t₀ hτ
  exact intervalIntegral.integral_nonneg hle fun t ht ↦ hF t (by rwa [uIcc_of_le hle])

/-- Nonnegativity of `PaperLib.Dynamics.lagrangianDescriptor` for $\tau \ge 0$ and nonnegative
integrand on `Set.uIcc (t₀ - τ) (t₀ + τ)`. -/
theorem lagrangianDescriptor_nonneg {F : E → ℝ → ℝ} {γ : ℝ → E} {t₀ τ : ℝ} (hτ : 0 ≤ τ)
    (hF : ∀ t ∈ uIcc (t₀ - τ) (t₀ + τ), 0 ≤ F (γ t) t) : 0 ≤ lagrangianDescriptor F γ t₀ τ := by
  have hb : t₀ - τ ≤ t₀ := sub_le_self t₀ hτ
  have hf : t₀ ≤ t₀ + τ := le_add_of_nonneg_right hτ
  refine add_nonneg (forwardLD_nonneg hτ fun t ht ↦ hF t ?_)
    (backwardLD_nonneg hτ fun t ht ↦ hF t ?_)
  · rw [uIcc_of_le hf] at ht; rw [uIcc_of_le (hb.trans hf)]; exact ⟨hb.trans ht.1, ht.2⟩
  · rw [uIcc_of_le hb] at ht; rw [uIcc_of_le (hb.trans hf)]; exact ⟨ht.1, ht.2.trans hf⟩

/-- Monotonicity of `PaperLib.Dynamics.forwardLD` in $0 \le \tau_1 \le \tau_2$ for a nonnegative
interval-integrable observable. -/
theorem forwardLD_mono {F : E → ℝ → ℝ} {γ : ℝ → E} {t₀ τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₂)
    (hF : ∀ t ∈ uIcc t₀ (t₀ + τ₂), 0 ≤ F (γ t) t)
    (hint : IntervalIntegrable (fun t ↦ F (γ t) t) volume t₀ (t₀ + τ₂)) :
    forwardLD F γ t₀ τ₁ ≤ forwardLD F γ t₀ τ₂ := by
  have hle₁ : t₀ ≤ t₀ + τ₁ := le_add_of_nonneg_right hτ₁
  have hle₂ : t₀ + τ₁ ≤ t₀ + τ₂ := add_le_add_right hτ t₀
  refine intervalIntegral.integral_mono_interval le_rfl hle₁ hle₂ ?_ hint
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht ↦ hF t ?_)
  rw [uIcc_of_le (hle₁.trans hle₂)]; exact Ioc_subset_Icc_self ht

/-- Monotonicity of `PaperLib.Dynamics.backwardLD` in $0 \le \tau_1 \le \tau_2$ for a nonnegative
interval-integrable observable. -/
theorem backwardLD_mono {F : E → ℝ → ℝ} {γ : ℝ → E} {t₀ τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₂)
    (hF : ∀ t ∈ uIcc (t₀ - τ₂) t₀, 0 ≤ F (γ t) t)
    (hint : IntervalIntegrable (fun t ↦ F (γ t) t) volume (t₀ - τ₂) t₀) :
    backwardLD F γ t₀ τ₁ ≤ backwardLD F γ t₀ τ₂ := by
  have hle₁ : t₀ - τ₂ ≤ t₀ - τ₁ := sub_le_sub_left hτ t₀
  have hle₂ : t₀ - τ₁ ≤ t₀ := sub_le_self t₀ hτ₁
  refine intervalIntegral.integral_mono_interval hle₁ hle₂ le_rfl ?_ hint
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht ↦ hF t ?_)
  rw [uIcc_of_le (hle₁.trans hle₂)]; exact Ioc_subset_Icc_self ht

/-- Monotonicity of `PaperLib.Dynamics.lagrangianDescriptor` in $0 \le \tau_1 \le \tau_2$ for a
nonnegative observable interval-integrable on $(t_0 - \tau_2)..(t_0 + \tau_2)$. -/
theorem lagrangianDescriptor_mono {F : E → ℝ → ℝ} {γ : ℝ → E} {t₀ τ₁ τ₂ : ℝ}
    (hτ₁ : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₂) (hF : ∀ t ∈ uIcc (t₀ - τ₂) (t₀ + τ₂), 0 ≤ F (γ t) t)
    (hint : IntervalIntegrable (fun t ↦ F (γ t) t) volume (t₀ - τ₂) (t₀ + τ₂)) :
    lagrangianDescriptor F γ t₀ τ₁ ≤ lagrangianDescriptor F γ t₀ τ₂ := by
  have hb : t₀ - τ₂ ≤ t₀ := sub_le_self t₀ (hτ₁.trans hτ)
  have hf : t₀ ≤ t₀ + τ₂ := le_add_of_nonneg_right (hτ₁.trans hτ)
  have hsub_f : uIcc t₀ (t₀ + τ₂) ⊆ uIcc (t₀ - τ₂) (t₀ + τ₂) := by
    rw [uIcc_of_le hf, uIcc_of_le (hb.trans hf)]; exact fun _ ht ↦ ⟨hb.trans ht.1, ht.2⟩
  have hsub_b : uIcc (t₀ - τ₂) t₀ ⊆ uIcc (t₀ - τ₂) (t₀ + τ₂) := by
    rw [uIcc_of_le hb, uIcc_of_le (hb.trans hf)]; exact fun _ ht ↦ ⟨ht.1, ht.2.trans hf⟩
  exact add_le_add (forwardLD_mono hτ₁ hτ (fun t ht ↦ hF t (hsub_f ht)) (hint.mono_set hsub_f))
    (backwardLD_mono hτ₁ hτ (fun t ht ↦ hF t (hsub_b ht)) (hint.mono_set hsub_b))

/-- Derivative of `PaperLib.Dynamics.forwardLD` with respect to $\tau$ when $t \mapsto
F(\gamma(t), t)$ is continuous. -/
theorem hasDerivAt_forwardLD {F : E → ℝ → ℝ} {γ : ℝ → E} (t₀ τ : ℝ)
    (hcont : Continuous fun t ↦ F (γ t) t) :
    HasDerivAt (fun s ↦ forwardLD F γ t₀ s) (F (γ (t₀ + τ)) (t₀ + τ)) τ := by
  have hftc : HasDerivAt (fun u ↦ ∫ t in t₀..u, F (γ t) t) (F (γ (t₀ + τ)) (t₀ + τ)) (t₀ + τ) :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
      hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  have hc := hftc.comp τ ((hasDerivAt_id τ).const_add t₀)
  rwa [Function.comp_def, mul_one] at hc

end ContinuousCurve

section ContinuousFlow

variable {E : Type*} [TopologicalSpace E]

/-- The forward Lagrangian descriptor along the orbit $t \mapsto \varphi_{t - t_0}(x_0)$ of a
continuous flow $\varphi$ on $E$. -/
@[expose]
noncomputable def flowForwardLD (F : E → ℝ → ℝ) (φ : Flow ℝ E) (x₀ : E) (t₀ τ : ℝ) : ℝ :=
  forwardLD F (fun t ↦ φ (t - t₀) x₀) t₀ τ

theorem flowForwardLD_def (F : E → ℝ → ℝ) (φ : Flow ℝ E) (x₀ : E) (t₀ τ : ℝ) :
    flowForwardLD F φ x₀ t₀ τ = forwardLD F (fun t ↦ φ (t - t₀) x₀) t₀ τ := rfl

@[simp, grind =]
theorem flowForwardLD_zero (F : E → ℝ → ℝ) (φ : Flow ℝ E) (x₀ : E) (t₀ : ℝ) :
    flowForwardLD F φ x₀ t₀ 0 = 0 := by simp [flowForwardLD]

@[simp, grind =]
theorem flowForwardLD_zero_integrand (φ : Flow ℝ E) (x₀ : E) (t₀ τ : ℝ) :
    flowForwardLD (fun _ _ ↦ (0 : ℝ)) φ x₀ t₀ τ = 0 := by simp [flowForwardLD]

/-- The backward Lagrangian descriptor along the orbit $t \mapsto \varphi_{t - t_0}(x_0)$ of a
continuous flow $\varphi$ on $E$. -/
@[expose]
noncomputable def flowBackwardLD (F : E → ℝ → ℝ) (φ : Flow ℝ E) (x₀ : E) (t₀ τ : ℝ) : ℝ :=
  backwardLD F (fun t ↦ φ (t - t₀) x₀) t₀ τ

theorem flowBackwardLD_def (F : E → ℝ → ℝ) (φ : Flow ℝ E) (x₀ : E) (t₀ τ : ℝ) :
    flowBackwardLD F φ x₀ t₀ τ = backwardLD F (fun t ↦ φ (t - t₀) x₀) t₀ τ := rfl

@[simp, grind =]
theorem flowBackwardLD_zero (F : E → ℝ → ℝ) (φ : Flow ℝ E) (x₀ : E) (t₀ : ℝ) :
    flowBackwardLD F φ x₀ t₀ 0 = 0 := by simp [flowBackwardLD]

@[simp, grind =]
theorem flowBackwardLD_zero_integrand (φ : Flow ℝ E) (x₀ : E) (t₀ τ : ℝ) :
    flowBackwardLD (fun _ _ ↦ (0 : ℝ)) φ x₀ t₀ τ = 0 := by simp [flowBackwardLD]

/-- The bilateral Lagrangian descriptor along the orbit $t \mapsto \varphi_{t - t_0}(x_0)$ of a
continuous flow $\varphi$ on $E$. -/
@[expose]
noncomputable def flowLD (F : E → ℝ → ℝ) (φ : Flow ℝ E) (x₀ : E) (t₀ τ : ℝ) : ℝ :=
  lagrangianDescriptor F (fun t ↦ φ (t - t₀) x₀) t₀ τ

theorem flowLD_def (F : E → ℝ → ℝ) (φ : Flow ℝ E) (x₀ : E) (t₀ τ : ℝ) :
    flowLD F φ x₀ t₀ τ = lagrangianDescriptor F (fun t ↦ φ (t - t₀) x₀) t₀ τ := rfl

/-- Decomposition of `PaperLib.Dynamics.flowLD` into forward plus backward flow descriptors. -/
theorem flowLD_eq_add (F : E → ℝ → ℝ) (φ : Flow ℝ E) (x₀ : E) (t₀ τ : ℝ) :
    flowLD F φ x₀ t₀ τ = flowForwardLD F φ x₀ t₀ τ + flowBackwardLD F φ x₀ t₀ τ := rfl

@[simp, grind =]
theorem flowLD_zero (F : E → ℝ → ℝ) (φ : Flow ℝ E) (x₀ : E) (t₀ : ℝ) :
    flowLD F φ x₀ t₀ 0 = 0 := by simp [flowLD]

@[simp, grind =]
theorem flowLD_zero_integrand (φ : Flow ℝ E) (x₀ : E) (t₀ τ : ℝ) :
    flowLD (fun _ _ ↦ (0 : ℝ)) φ x₀ t₀ τ = 0 := by simp [flowLD]

/-- Single-integral representation of `PaperLib.Dynamics.flowLD` under interval integrability. -/
theorem flowLD_eq_integral {F : E → ℝ → ℝ} {φ : Flow ℝ E} {x₀ : E} {t₀ τ : ℝ}
    (hb : IntervalIntegrable (fun t ↦ F (φ (t - t₀) x₀) t) volume (t₀ - τ) t₀)
    (hf : IntervalIntegrable (fun t ↦ F (φ (t - t₀) x₀) t) volume t₀ (t₀ + τ)) :
    flowLD F φ x₀ t₀ τ = ∫ t in (t₀ - τ)..(t₀ + τ), F (φ (t - t₀) x₀) t :=
  lagrangianDescriptor_eq_integral hb hf

/-- Semigroup concatenation identity for `PaperLib.Dynamics.flowForwardLD` over horizon $\tau_1 +
\tau_2$. -/
theorem flowForwardLD_add {F : E → ℝ → ℝ} {φ : Flow ℝ E} {x₀ : E} {t₀ τ₁ τ₂ : ℝ}
    (hint₁ : IntervalIntegrable (fun t ↦ F (φ (t - t₀) x₀) t) volume t₀ (t₀ + τ₁))
    (hint₂ : IntervalIntegrable (fun t ↦ F (φ (t - t₀) x₀) t) volume (t₀ + τ₁) (t₀ + τ₁ + τ₂)) :
    flowForwardLD F φ x₀ t₀ (τ₁ + τ₂) =
      flowForwardLD F φ x₀ t₀ τ₁ + flowForwardLD F φ (φ τ₁ x₀) (t₀ + τ₁) τ₂ := by
  have hseg : flowForwardLD F φ (φ τ₁ x₀) (t₀ + τ₁) τ₂ =
      ∫ t in (t₀ + τ₁)..(t₀ + τ₁ + τ₂), F (φ (t - t₀) x₀) t := by
    rw [flowForwardLD_def, forwardLD_def]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have ht : t - (t₀ + τ₁) + τ₁ = t - t₀ := by ring
    rw [← φ.map_add, ht]
  rw [hseg, flowForwardLD_def, flowForwardLD_def, forwardLD_def, forwardLD_def, ← add_assoc]
  exact (intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂).symm

/-- ODE augmentation for `PaperLib.Dynamics.flowForwardLD`: if $t \mapsto F(\varphi_{t -
t_0}(x_0), t)$ is continuous, then $\tau \mapsto \mathcal{L}_f(F, \varphi; x_0, t_0, \tau)$ has
derivative $F(\varphi_\tau(x_0), t_0 + \tau)$ at $\tau$. -/
theorem hasDerivAt_flowForwardLD {F : E → ℝ → ℝ} {φ : Flow ℝ E} {x₀ : E} (t₀ τ : ℝ)
    (hcont : Continuous fun t ↦ F (φ (t - t₀) x₀) t) :
    HasDerivAt (fun s ↦ flowForwardLD F φ x₀ t₀ s) (F (φ τ x₀) (t₀ + τ)) τ := by
  simpa [flowForwardLD_def, add_sub_cancel_left] using hasDerivAt_forwardLD t₀ τ hcont

/-- Time-reversal symmetry at $t_0 = 0$: if $\varphi_{-t}(x) = R(\varphi_t(R(x)))$ and
$F(R(x), -t) = F(x, t)$, then $\mathcal{L}_b$ at $x_0$ equals $\mathcal{L}_f$ at $R(x_0)$. -/
theorem flowBackwardLD_eq_flowForwardLD_of_symm {F : E → ℝ → ℝ} {φ : Flow ℝ E} {R : E → E}
    (hφ : ∀ t x, φ (-t) x = R (φ t (R x))) (hF : ∀ x t, F (R x) (-t) = F x t)
    (x₀ : E) (τ : ℝ) :
    flowBackwardLD F φ x₀ 0 τ = flowForwardLD F φ (R x₀) 0 τ := by
  rw [flowBackwardLD_def, backwardLD_def, flowForwardLD_def, forwardLD_def, zero_sub, zero_add]
  have hneg := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := τ)
    (fun s ↦ F (φ (s - 0) x₀) s)
  rw [neg_zero] at hneg
  rw [← hneg]
  exact intervalIntegral.integral_congr fun s _ ↦ by
    simp only [sub_zero, hφ s x₀, hF (φ s (R x₀)) s]

/-- Bilateral time-reversal invariance at $t_0 = 0$ for an involution $R : E \to E$. -/
theorem flowLD_symm {F : E → ℝ → ℝ} {φ : Flow ℝ E} {R : E → E} (hR : Involutive R)
    (hφ : ∀ t x, φ (-t) x = R (φ t (R x))) (hF : ∀ x t, F (R x) (-t) = F x t) (x₀ : E) (τ : ℝ) :
    flowLD F φ (R x₀) 0 τ = flowLD F φ x₀ 0 τ := by
  rw [flowLD_eq_add, flowLD_eq_add, ← flowBackwardLD_eq_flowForwardLD_of_symm hφ hF x₀ τ,
    flowBackwardLD_eq_flowForwardLD_of_symm hφ hF (R x₀) τ, hR x₀, add_comm]

end ContinuousFlow

section PIntegrand

variable {d : ℕ}

/-- The $p$-norm Lagrangian descriptor integrand $\sum_{i=1}^d |f_i(x, t)|^p$ on
`EuclideanSpace ℝ (Fin d)`. -/
@[expose]
noncomputable def ldPIntegrand (p : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  ∑ i : Fin d, |f x t i| ^ p

theorem ldPIntegrand_def (p : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ldPIntegrand p f x t = ∑ i : Fin d, |f x t i| ^ p := rfl

@[simp, grind =]
theorem ldPIntegrand_zero_dim (p : ℝ)
    (f : EuclideanSpace ℝ (Fin 0) → ℝ → EuclideanSpace ℝ (Fin 0))
    (x : EuclideanSpace ℝ (Fin 0)) (t : ℝ) : ldPIntegrand p f x t = 0 := by simp [ldPIntegrand]

/-- Nonnegativity of `PaperLib.Dynamics.ldPIntegrand` for arbitrary $p \in \mathbb{R}$. -/
theorem ldPIntegrand_nonneg (p : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : 0 ≤ ldPIntegrand p f x t :=
  Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (f x t i)) p

/-- Vanishing of `PaperLib.Dynamics.ldPIntegrand` at $f(x, t) = 0$ for $p > 0$. -/
theorem ldPIntegrand_eq_zero_of_zero {p : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ} (hp : 0 < p) (hf : f x t = 0) :
    ldPIntegrand p f x t = 0 := by
  simp [ldPIntegrand, hf, Real.zero_rpow hp.ne']

/-- For $p > 0$, `PaperLib.Dynamics.ldPIntegrand` vanishes at $(x, t)$ if and only if $f(x, t) =
0$. -/
theorem ldPIntegrand_eq_zero_iff {p : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ} (hp : 0 < p) :
    ldPIntegrand p f x t = 0 ↔ f x t = 0 := by
  refine ⟨fun h ↦ ?_, ldPIntegrand_eq_zero_of_zero hp⟩
  rw [ldPIntegrand_def,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p] at h
  ext i
  simpa using abs_eq_zero.mp
    ((Real.rpow_eq_zero (abs_nonneg (f x t i)) hp.ne').mp (h i (Finset.mem_univ i)))

/-- Square-root representation of `PaperLib.Dynamics.ldPIntegrand` at $p = 1/2$. -/
theorem ldPIntegrand_half (f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ldPIntegrand (1 / 2 : ℝ) f x t = ∑ i : Fin d, Real.sqrt |f x t i| := by
  simp_rw [ldPIntegrand_def, Real.sqrt_eq_rpow]

/-- Subadditivity of `PaperLib.Dynamics.ldPIntegrand` in the vector field for $0 \le p \le 1$. -/
theorem ldPIntegrand_add_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ldPIntegrand p (f + g) x t ≤ ldPIntegrand p f x t + ldPIntegrand p g x t := by
  rw [ldPIntegrand_def, ldPIntegrand_def, ldPIntegrand_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le (f x t i) (g x t i)) hp0).trans
    (Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hp0 hp1)

end PIntegrand

/-! ### 2. Discrete Lagrangian Descriptors -/

section DiscreteLD

variable {d : ℕ}

/-- The forward discrete Lagrangian descriptor
$\sum_{n=0}^{N-1} \sum_{j=1}^d |(f^{n+1}(x_0))_j - (f^n(x_0))_j|^p$ of
$f \in \mathrm{Perm}(\mathbb{R}^d)$. -/
@[expose]
noncomputable def discreteForwardLD (p : ℝ) (f : Equiv.Perm (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, ∑ j : Fin d, |((f ^ (n + 1)) x₀) j - ((f ^ n) x₀) j| ^ p

theorem discreteForwardLD_def (p : ℝ) (f : Equiv.Perm (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (N : ℕ) :
    discreteForwardLD p f x₀ N =
      ∑ n ∈ Finset.range N, ∑ j : Fin d, |((f ^ (n + 1)) x₀) j - ((f ^ n) x₀) j| ^ p := rfl

@[simp, grind =]
theorem discreteForwardLD_zero (p : ℝ) (f : Equiv.Perm (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) : discreteForwardLD p f x₀ 0 = 0 := by simp [discreteForwardLD]

/-- The backward discrete Lagrangian descriptor
$\sum_{n=-N}^{-1} \sum_{j=1}^d |(f^{n+1}(x_0))_j - (f^n(x_0))_j|^p$ of
$f \in \mathrm{Perm}(\mathbb{R}^d)$. -/
@[expose]
noncomputable def discreteBackwardLD (p : ℝ) (f : Equiv.Perm (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ico (-(N : ℤ)) 0, ∑ j : Fin d, |((f ^ (n + 1)) x₀) j - ((f ^ n) x₀) j| ^ p

theorem discreteBackwardLD_def (p : ℝ) (f : Equiv.Perm (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (N : ℕ) :
    discreteBackwardLD p f x₀ N =
      ∑ n ∈ Finset.Ico (-(N : ℤ)) 0, ∑ j : Fin d, |((f ^ (n + 1)) x₀) j - ((f ^ n) x₀) j| ^ p := rfl

@[simp, grind =]
theorem discreteBackwardLD_zero (p : ℝ) (f : Equiv.Perm (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) : discreteBackwardLD p f x₀ 0 = 0 := by
  simp [discreteBackwardLD]

/-- The bilateral discrete Lagrangian descriptor
$\sum_{n=-N}^{N-1} \sum_{j=1}^d |(f^{n+1}(x_0))_j - (f^n(x_0))_j|^p$ of
$f \in \mathrm{Perm}(\mathbb{R}^d)$. -/
@[expose]
noncomputable def discreteLD (p : ℝ) (f : Equiv.Perm (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), ∑ j : Fin d, |((f ^ (n + 1)) x₀) j - ((f ^ n) x₀) j| ^ p

theorem discreteLD_def (p : ℝ) (f : Equiv.Perm (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (N : ℕ) :
    discreteLD p f x₀ N =
      ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
        ∑ j : Fin d, |((f ^ (n + 1)) x₀) j - ((f ^ n) x₀) j| ^ p := rfl

@[simp, grind =]
theorem discreteLD_zero (p : ℝ) (f : Equiv.Perm (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) : discreteLD p f x₀ 0 = 0 := by simp [discreteLD]

/-- Splitting of `PaperLib.Dynamics.discreteLD` into forward plus backward discrete descriptors. -/
theorem discreteLD_eq_add (p : ℝ) (f : Equiv.Perm (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (N : ℕ) :
    discreteLD p f x₀ N = discreteForwardLD p f x₀ N + discreteBackwardLD p f x₀ N := by
  have hsplit : Finset.Ico (-(N : ℤ)) (N : ℤ) =
      Finset.Ico (-(N : ℤ)) 0 ∪ Finset.Ico (0 : ℤ) (N : ℤ) := by
    ext n; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ico (-(N : ℤ)) 0) (Finset.Ico (0 : ℤ) (N : ℤ)) := by
    rw [Finset.disjoint_left]; intro n hn1 hn2; rw [Finset.mem_Ico] at hn1 hn2; omega
  rw [discreteLD_def, hsplit, Finset.sum_union hdisj, add_comm, discreteBackwardLD_def]
  congr 1
  rw [discreteForwardLD_def]
  symm
  refine Finset.sum_nbij (fun k : ℕ ↦ (k : ℤ)) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega
  · intro k₁ _ k₂ _ h; exact Int.ofNat.inj h
  · intro n hn
    rw [Finset.mem_coe, Finset.mem_Ico] at hn
    exact ⟨n.toNat, by rw [Finset.mem_coe, Finset.mem_range]; omega, by dsimp; omega⟩
  · intro k _
    have hk1 : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [hk1, zpow_natCast, zpow_natCast]

/-- Inverse-map duality: `discreteBackwardLD` of $f$ equals `discreteForwardLD` of $f^{-1}$. -/
theorem discreteBackwardLD_eq_discreteForwardLD_symm (p : ℝ)
    (f : Equiv.Perm (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d)) (N : ℕ) :
    discreteBackwardLD p f x₀ N = discreteForwardLD p f⁻¹ x₀ N := by
  rw [discreteBackwardLD_def, discreteForwardLD_def]
  symm
  refine Finset.sum_nbij (fun m : ℕ ↦ -((m : ℤ) + 1)) ?_ ?_ ?_ ?_
  · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Ico]; omega
  · intro m₁ _ m₂ _ h; dsimp at h; omega
  · intro n hn
    rw [Finset.mem_coe, Finset.mem_Ico] at hn
    exact ⟨(-n - 1).toNat, by rw [Finset.mem_coe, Finset.mem_range]; omega, by dsimp; omega⟩
  · intro m _
    have hm0 : -((m : ℤ) + 1) + 1 = -(m : ℤ) := by ring
    have hm1 : -((m : ℤ) + 1) = -((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hm0, hm1, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [abs_sub_comm]

/-- Nonnegativity of `PaperLib.Dynamics.discreteForwardLD`. -/
theorem discreteForwardLD_nonneg (p : ℝ) (f : Equiv.Perm (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (N : ℕ) : 0 ≤ discreteForwardLD p f x₀ N :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p

/-- Nonnegativity of `PaperLib.Dynamics.discreteBackwardLD`. -/
theorem discreteBackwardLD_nonneg (p : ℝ) (f : Equiv.Perm (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (N : ℕ) : 0 ≤ discreteBackwardLD p f x₀ N := by
  rw [discreteBackwardLD_eq_discreteForwardLD_symm]; exact discreteForwardLD_nonneg p f⁻¹ x₀ N

/-- Nonnegativity of `PaperLib.Dynamics.discreteLD`. -/
theorem discreteLD_nonneg (p : ℝ) (f : Equiv.Perm (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (N : ℕ) : 0 ≤ discreteLD p f x₀ N := by
  rw [discreteLD_eq_add]
  exact add_nonneg (discreteForwardLD_nonneg p f x₀ N) (discreteBackwardLD_nonneg p f x₀ N)

/-- Monotonicity of `PaperLib.Dynamics.discreteForwardLD` in $M \le N$. -/
theorem discreteForwardLD_mono (p : ℝ) (f : Equiv.Perm (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) {M N : ℕ} (hMN : M ≤ N) :
    discreteForwardLD p f x₀ M ≤ discreteForwardLD p f x₀ N :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN) fun _ _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p

/-- Monotonicity of `PaperLib.Dynamics.discreteBackwardLD` in $M \le N$. -/
theorem discreteBackwardLD_mono (p : ℝ) (f : Equiv.Perm (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) {M N : ℕ} (hMN : M ≤ N) :
    discreteBackwardLD p f x₀ M ≤ discreteBackwardLD p f x₀ N := by
  rw [discreteBackwardLD_eq_discreteForwardLD_symm, discreteBackwardLD_eq_discreteForwardLD_symm]
  exact discreteForwardLD_mono p f⁻¹ x₀ hMN

/-- Monotonicity of `PaperLib.Dynamics.discreteLD` in $M \le N$. -/
theorem discreteLD_mono (p : ℝ) (f : Equiv.Perm (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) {M N : ℕ} (hMN : M ≤ N) :
    discreteLD p f x₀ M ≤ discreteLD p f x₀ N := by
  rw [discreteLD_eq_add, discreteLD_eq_add]
  exact add_le_add (discreteForwardLD_mono p f x₀ hMN) (discreteBackwardLD_mono p f x₀ hMN)

private lemma perm_pow_fixed {α : Type*} {f : Equiv.Perm α} {x₀ : α} (hfix : f x₀ = x₀) :
    ∀ k : ℕ, (f ^ k) x₀ = x₀
  | 0 => rfl
  | k + 1 => by rw [pow_succ', Equiv.Perm.mul_apply, perm_pow_fixed hfix k, hfix]

/-- At a fixed point $f(x_0) = x_0$, `PaperLib.Dynamics.discreteForwardLD` vanishes for $p > 0$. -/
theorem discreteForwardLD_eq_zero_of_fixed {p : ℝ} {f : Equiv.Perm (EuclideanSpace ℝ (Fin d))}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hp : 0 < p) (hfix : f x₀ = x₀) (N : ℕ) :
    discreteForwardLD p f x₀ N = 0 := by
  rw [discreteForwardLD_def]
  refine Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rw [perm_pow_fixed hfix (n + 1), perm_pow_fixed hfix n, sub_self, abs_zero,
    Real.zero_rpow hp.ne']

/-- At a fixed point $f(x_0) = x_0$, `PaperLib.Dynamics.discreteLD` vanishes for $p > 0$. -/
theorem discreteLD_eq_zero_of_fixed {p : ℝ} {f : Equiv.Perm (EuclideanSpace ℝ (Fin d))}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hp : 0 < p) (hfix : f x₀ = x₀) (N : ℕ) :
    discreteLD p f x₀ N = 0 := by
  have hfix_inv : f⁻¹ x₀ = x₀ := by simpa [Equiv.Perm.inv_def] using congrArg f.symm hfix.symm
  rw [discreteLD_eq_add, discreteBackwardLD_eq_discreteForwardLD_symm,
    discreteForwardLD_eq_zero_of_fixed hp hfix N,
    discreteForwardLD_eq_zero_of_fixed hp hfix_inv N, add_zero]

/-- Square-root representation of `PaperLib.Dynamics.discreteForwardLD` at $p = 1/2$. -/
theorem discreteForwardLD_half (f : Equiv.Perm (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (N : ℕ) :
    discreteForwardLD (1 / 2 : ℝ) f x₀ N =
      ∑ n ∈ Finset.range N, ∑ j : Fin d, Real.sqrt |((f ^ (n + 1)) x₀) j - ((f ^ n) x₀) j| := by
  simp_rw [discreteForwardLD_def, Real.sqrt_eq_rpow]

/-- Square-root representation of `PaperLib.Dynamics.discreteLD` at $p = 1/2$. -/
theorem discreteLD_half (f : Equiv.Perm (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (N : ℕ) :
    discreteLD (1 / 2 : ℝ) f x₀ N =
      ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
        ∑ j : Fin d, Real.sqrt |((f ^ (n + 1)) x₀) j - ((f ^ n) x₀) j| := by
  simp_rw [discreteLD_def, Real.sqrt_eq_rpow]

/-- Continuity of $x_0 \mapsto \mathrm{discreteForwardLD}(p, f, x_0, N)$ for $p \ge 0$ when $f$ is
continuous. -/
theorem continuous_discreteForwardLD {p : ℝ} (hp : 0 ≤ p)
    {f : Equiv.Perm (EuclideanSpace ℝ (Fin d))} (hf : Continuous f) (N : ℕ) :
    Continuous fun x₀ ↦ discreteForwardLD p f x₀ N := by
  simp_rw [discreteForwardLD_def]
  refine continuous_finsetSum _ fun n _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
  have hpow : ∀ k : ℕ, Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ ((f ^ k) x) j := fun k ↦ by
    have hproj : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦ y j :=
      (EuclideanSpace.proj j : StrongDual ℝ (EuclideanSpace ℝ (Fin d))).continuous
    simp_rw [Equiv.Perm.coe_pow]
    exact hproj.comp (hf.iterate k)
  exact (Real.continuous_rpow_const hp).comp (((hpow (n + 1)).sub (hpow n)).abs)

/-- Continuity of $x_0 \mapsto \mathrm{discreteLD}(p, f, x_0, N)$ for $p \ge 0$ when both $f$ and
$f^{-1}$ are continuous. -/
theorem continuous_discreteLD {p : ℝ} (hp : 0 ≤ p) {f : Equiv.Perm (EuclideanSpace ℝ (Fin d))}
    (hf : Continuous f) (hfinv : Continuous ⇑f⁻¹) (N : ℕ) :
    Continuous fun x₀ ↦ discreteLD p f x₀ N := by
  have heq : (fun x₀ ↦ discreteLD p f x₀ N) =
      fun x₀ ↦ discreteForwardLD p f x₀ N + discreteForwardLD p f⁻¹ x₀ N := by
    ext x₀; rw [discreteLD_eq_add, discreteBackwardLD_eq_discreteForwardLD_symm]
  rw [heq]
  exact (continuous_discreteForwardLD hp hf N).add (continuous_discreteForwardLD hp hfinv N)

/-- Continuity of `PaperLib.Dynamics.discreteLD` for any homeomorphism $g$ of `EuclideanSpace ℝ
(Fin d)` and $p \ge 0$. -/
theorem continuous_discreteLD_homeomorph {p : ℝ} (hp : 0 ≤ p)
    (g : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d)) (N : ℕ) :
    Continuous fun x₀ ↦ discreteLD p g.toEquiv x₀ N :=
  PaperLib.Dynamics.continuous_discreteLD hp g.continuous g.symm.continuous N

end DiscreteLD

/-! ### 3. LD-Based Finite-Difference Chaos Indicators -/

section LDChaosIndicators

variable {n : ℕ}

/-- The positive axial neighbor $y_i^+(x_0, \sigma) = x_0 + \sigma_i e_i$ in
`EuclideanSpace ℝ (Fin n)`. -/
@[expose]
noncomputable def ldGridPos (x₀ : EuclideanSpace ℝ (Fin n)) (σ : Fin n → ℝ) (i : Fin n) :
    EuclideanSpace ℝ (Fin n) :=
  x₀ + σ i • EuclideanSpace.single i 1

theorem ldGridPos_def (x₀ : EuclideanSpace ℝ (Fin n)) (σ : Fin n → ℝ) (i : Fin n) :
    ldGridPos x₀ σ i = x₀ + σ i • EuclideanSpace.single i 1 := rfl

@[simp, grind =]
theorem ldGridPos_zero (x₀ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ldGridPos x₀ (fun _ ↦ 0) i = x₀ := by simp [ldGridPos]

theorem ldGridPos_apply (x₀ : EuclideanSpace ℝ (Fin n)) (σ : Fin n → ℝ) (i j : Fin n) :
    ldGridPos x₀ σ i j = x₀ j + if j = i then σ i else 0 := by simp [ldGridPos, PiLp.single_apply]

/-- The negative axial neighbor $y_i^-(x_0, \sigma) = x_0 - \sigma_i e_i$ in
`EuclideanSpace ℝ (Fin n)`. -/
@[expose]
noncomputable def ldGridNeg (x₀ : EuclideanSpace ℝ (Fin n)) (σ : Fin n → ℝ) (i : Fin n) :
    EuclideanSpace ℝ (Fin n) :=
  x₀ - σ i • EuclideanSpace.single i 1

theorem ldGridNeg_def (x₀ : EuclideanSpace ℝ (Fin n)) (σ : Fin n → ℝ) (i : Fin n) :
    ldGridNeg x₀ σ i = x₀ - σ i • EuclideanSpace.single i 1 := rfl

@[simp, grind =]
theorem ldGridNeg_zero (x₀ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ldGridNeg x₀ (fun _ ↦ 0) i = x₀ := by simp [ldGridNeg]

theorem ldGridNeg_apply (x₀ : EuclideanSpace ℝ (Fin n)) (σ : Fin n → ℝ) (i j : Fin n) :
    ldGridNeg x₀ σ i j = x₀ j - if j = i then σ i else 0 := by simp [ldGridNeg, PiLp.single_apply]

@[simp, grind =]
theorem ldGridPos_add_ldGridNeg (x₀ : EuclideanSpace ℝ (Fin n)) (σ : Fin n → ℝ) (i : Fin n) :
    ldGridPos x₀ σ i + ldGridNeg x₀ σ i = x₀ + x₀ := by simp [ldGridPos, ldGridNeg]

/-- The normalized first-difference chaos indicator $D_L^n(M; x_0, \sigma)$. -/
@[expose]
noncomputable def ldDiffIndicator (M : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (σ : Fin n → ℝ) : ℝ :=
  (2 * (n : ℝ) * M x₀)⁻¹ *
    ∑ i : Fin n, (|M x₀ - M (ldGridPos x₀ σ i)| + |M x₀ - M (ldGridNeg x₀ σ i)|)

theorem ldDiffIndicator_def (M : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (σ : Fin n → ℝ) :
    ldDiffIndicator M x₀ σ =
      (2 * (n : ℝ) * M x₀)⁻¹ *
        ∑ i : Fin n, (|M x₀ - M (ldGridPos x₀ σ i)| + |M x₀ - M (ldGridNeg x₀ σ i)|) := rfl

@[simp, grind =]
theorem ldDiffIndicator_zero (M : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ldDiffIndicator M x₀ (fun _ ↦ 0) = 0 := by simp [ldDiffIndicator]

/-- The neighbor-average ratio chaos indicator $R_L^n(M; x_0, \sigma)$. -/
@[expose]
noncomputable def ldRatioIndicator (M : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (σ : Fin n → ℝ) : ℝ :=
  |1 - (2 * (n : ℝ) * M x₀)⁻¹ * ∑ i : Fin n, (M (ldGridPos x₀ σ i) + M (ldGridNeg x₀ σ i))|

theorem ldRatioIndicator_def (M : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (σ : Fin n → ℝ) :
    ldRatioIndicator M x₀ σ =
      |1 - (2 * (n : ℝ) * M x₀)⁻¹ * ∑ i : Fin n, (M (ldGridPos x₀ σ i) + M (ldGridNeg x₀ σ i))| :=
  rfl

/-- The centered finite-difference chaos indicator $C_L^n(M; x_0, \sigma)$. -/
@[expose]
noncomputable def ldCentDiffIndicator (M : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (σ : Fin n → ℝ) : ℝ :=
  (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, |M (ldGridPos x₀ σ i) - M (ldGridNeg x₀ σ i)| / σ i

theorem ldCentDiffIndicator_def (M : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (σ : Fin n → ℝ) :
    ldCentDiffIndicator M x₀ σ =
      (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, |M (ldGridPos x₀ σ i) - M (ldGridNeg x₀ σ i)| / σ i := rfl

@[simp, grind =]
theorem ldCentDiffIndicator_zero (M : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : ldCentDiffIndicator M x₀ (fun _ ↦ 0) = 0 := by
  simp [ldCentDiffIndicator]

/-- The second finite-difference chaos indicator $S_L^n(M; x_0, \sigma)$. -/
@[expose]
noncomputable def ldSecDiffIndicator (M : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (σ : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ *
    ∑ i : Fin n, |M (ldGridPos x₀ σ i) - 2 * M x₀ + M (ldGridNeg x₀ σ i)| / (σ i) ^ 2

theorem ldSecDiffIndicator_def (M : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (σ : Fin n → ℝ) :
    ldSecDiffIndicator M x₀ σ =
      (n : ℝ)⁻¹ *
        ∑ i : Fin n, |M (ldGridPos x₀ σ i) - 2 * M x₀ + M (ldGridNeg x₀ σ i)| / (σ i) ^ 2 := rfl

@[simp, grind =]
theorem ldSecDiffIndicator_zero (M : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : ldSecDiffIndicator M x₀ (fun _ ↦ 0) = 0 := by
  simp [ldSecDiffIndicator]

/-- Nonnegativity of `PaperLib.Dynamics.ldDiffIndicator` when $M(x_0) \ge 0$. -/
theorem ldDiffIndicator_nonneg {M : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hM : 0 ≤ M x₀) (σ : Fin n → ℝ) : 0 ≤ ldDiffIndicator M x₀ σ := by
  rw [ldDiffIndicator_def]
  exact mul_nonneg (inv_nonneg.mpr (by positivity)) (Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- Nonnegativity of `PaperLib.Dynamics.ldRatioIndicator`. -/
theorem ldRatioIndicator_nonneg (M : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (σ : Fin n → ℝ) : 0 ≤ ldRatioIndicator M x₀ σ := abs_nonneg _

/-- Nonnegativity of `PaperLib.Dynamics.ldCentDiffIndicator` when $\sigma_i \ge 0$ for all $i$. -/
theorem ldCentDiffIndicator_nonneg (M : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {σ : Fin n → ℝ} (hσ : ∀ i, 0 ≤ σ i) :
    0 ≤ ldCentDiffIndicator M x₀ σ := by
  rw [ldCentDiffIndicator_def]
  exact mul_nonneg (inv_nonneg.mpr (by positivity))
    (Finset.sum_nonneg fun i _ ↦ div_nonneg (abs_nonneg _) (hσ i))

/-- Nonnegativity of `PaperLib.Dynamics.ldSecDiffIndicator`. -/
theorem ldSecDiffIndicator_nonneg (M : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (σ : Fin n → ℝ) : 0 ≤ ldSecDiffIndicator M x₀ σ := by
  rw [ldSecDiffIndicator_def]
  exact mul_nonneg (inv_nonneg.mpr (by positivity))
    (Finset.sum_nonneg fun i _ ↦ div_nonneg (abs_nonneg _) (sq_nonneg (σ i)))

/-- Guarded rescaling identity for `PaperLib.Dynamics.ldDiffIndicator` when $M(x_0) \ne 0$. -/
theorem mul_ldDiffIndicator_eq {M : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hM0 : M x₀ ≠ 0) (σ : Fin n → ℝ) :
    M x₀ * ldDiffIndicator M x₀ σ =
      (2 * (n : ℝ))⁻¹ *
        ∑ i : Fin n, (|M x₀ - M (ldGridPos x₀ σ i)| + |M x₀ - M (ldGridNeg x₀ σ i)|) := by
  rw [ldDiffIndicator_def, ← mul_assoc, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hM0, one_mul,
    mul_inv_rev]

private lemma ldRatioIndicator_eq_inv_mul_abs [NeZero n] {M : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hM : 0 < M x₀) (σ : Fin n → ℝ) :
    ldRatioIndicator M x₀ σ =
      (2 * (n : ℝ) * M x₀)⁻¹ *
        |∑ i : Fin n, (M (ldGridPos x₀ σ i) - 2 * M x₀ + M (ldGridNeg x₀ σ i))| := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_neZero n)
  have hden : 0 < 2 * (n : ℝ) * M x₀ := by positivity
  have hsum_const : ∑ _i : Fin n, (2 * M x₀) = 2 * (n : ℝ) * M x₀ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [ldRatioIndicator_def]
  have h1 : (1 : ℝ) = (2 * (n : ℝ) * M x₀)⁻¹ * ∑ _i : Fin n, (2 * M x₀) := by
    rw [hsum_const, inv_mul_cancel₀ hden.ne']
  nth_rw 1 [h1]
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hden), ← abs_neg,
    ← Finset.sum_neg_distrib]
  congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Pointwise domination $R_L^n(M; x_0, \sigma) \le D_L^n(M; x_0, \sigma)$ for $n \ge 1$ and
$M(x_0) > 0$. -/
theorem ldRatioIndicator_le_ldDiffIndicator [NeZero n] {M : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hM : 0 < M x₀) (σ : Fin n → ℝ) :
    ldRatioIndicator M x₀ σ ≤ ldDiffIndicator M x₀ σ := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_neZero n)
  rw [ldRatioIndicator_eq_inv_mul_abs hM σ, ldDiffIndicator_def]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity))
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hsplit : M (ldGridPos x₀ σ i) - 2 * M x₀ + M (ldGridNeg x₀ σ i) =
      -((M x₀ - M (ldGridPos x₀ σ i)) + (M x₀ - M (ldGridNeg x₀ σ i))) := by ring
  rw [hsplit, abs_neg]; exact abs_add_le _ _

/-- Uniform-step comparison $2 M(x_0) R_L^n(M; x_0, \sigma) \le \sigma^2 S_L^n(M; x_0, \sigma)$
for $n \ge 1$, $\sigma > 0$, and $M(x_0) > 0$. -/
theorem two_mul_mul_ldRatioIndicator_le_sq_mul_ldSecDiffIndicator [NeZero n]
    {M : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    (hσ : 0 < σ) (hM : 0 < M x₀) :
    2 * M x₀ * ldRatioIndicator M x₀ (fun _ ↦ σ) ≤
      σ ^ 2 * ldSecDiffIndicator M x₀ (fun _ ↦ σ) := by
  have h2M : 2 * M x₀ ≠ 0 := by positivity
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  rw [ldRatioIndicator_eq_inv_mul_abs hM]
  have hlhs :
      2 * M x₀ * ((2 * (n : ℝ) * M x₀)⁻¹ *
        |∑ i : Fin n,
          (M (ldGridPos x₀ (fun _ ↦ σ) i) - 2 * M x₀ + M (ldGridNeg x₀ (fun _ ↦ σ) i))|) =
        (n : ℝ)⁻¹ *
          |∑ i : Fin n,
            (M (ldGridPos x₀ (fun _ ↦ σ) i) - 2 * M x₀ + M (ldGridNeg x₀ (fun _ ↦ σ) i))| := by
    have hden : 2 * (n : ℝ) * M x₀ = 2 * M x₀ * (n : ℝ) := by ring
    rw [hden, mul_inv_rev, ← mul_assoc, ← mul_assoc, mul_comm (2 * M x₀) (n : ℝ)⁻¹,
      mul_assoc (n : ℝ)⁻¹, mul_inv_cancel₀ h2M, mul_one]
  have hrhs :
      σ ^ 2 * ldSecDiffIndicator M x₀ (fun _ ↦ σ) =
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          |M (ldGridPos x₀ (fun _ ↦ σ) i) - 2 * M x₀ + M (ldGridNeg x₀ (fun _ ↦ σ) i)| := by
    rw [ldSecDiffIndicator_def, ← mul_assoc, mul_comm (σ ^ 2) (n : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_div_cancel₀ _ hσ2
  rw [hlhs, hrhs]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr (by positivity))

/-- Uniform-step comparison $\sigma C_L^n(M; x_0, \sigma) \le M(x_0) D_L^n(M; x_0, \sigma)$ for
$\sigma > 0$ and $M(x_0) > 0$. -/
theorem mul_ldCentDiffIndicator_le_mul_ldDiffIndicator {M : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 < σ) (hM : 0 < M x₀) :
    σ * ldCentDiffIndicator M x₀ (fun _ ↦ σ) ≤ M x₀ * ldDiffIndicator M x₀ (fun _ ↦ σ) := by
  rw [mul_ldDiffIndicator_eq hM.ne' (fun _ ↦ σ), ldCentDiffIndicator_def, ← mul_assoc,
    mul_comm σ (2 * (n : ℝ))⁻¹, mul_assoc, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (inv_nonneg.mpr (by positivity))
  rw [mul_div_cancel₀ _ hσ.ne']
  have hsub : M (ldGridPos x₀ (fun _ ↦ σ) i) - M (ldGridNeg x₀ (fun _ ↦ σ) i) =
      (M x₀ - M (ldGridNeg x₀ (fun _ ↦ σ) i)) - (M x₀ - M (ldGridPos x₀ (fun _ ↦ σ) i)) := by ring
  rw [hsub]; exact (abs_sub _ _).trans (by rw [add_comm])

/-- Exact vanishing of `PaperLib.Dynamics.ldSecDiffIndicator` on any affine field $M(x) = c +
\ell(x)$. -/
theorem ldSecDiffIndicator_eq_zero_of_affine (c : ℝ) (ℓ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (σ : Fin n → ℝ) :
    ldSecDiffIndicator (fun x ↦ c + ℓ x) x₀ σ = 0 := by
  rw [ldSecDiffIndicator_def]
  suffices ∑ i : Fin n,
      |(c + ℓ (ldGridPos x₀ σ i)) - 2 * (c + ℓ x₀) + (c + ℓ (ldGridNeg x₀ σ i))| / (σ i) ^ 2 = 0 by
    rw [this, mul_zero]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hlin : ℓ (ldGridPos x₀ σ i) + ℓ (ldGridNeg x₀ σ i) = 2 * ℓ x₀ := by
    rw [← map_add, ldGridPos_add_ldGridNeg, map_add, two_mul]
  have hnum : (c + ℓ (ldGridPos x₀ σ i)) - 2 * (c + ℓ x₀) + (c + ℓ (ldGridNeg x₀ σ i)) = 0 := by
    linarith
  rw [hnum, abs_zero, zero_div]

/-- Exact vanishing of `PaperLib.Dynamics.ldRatioIndicator` on an affine field $M(x) = c +
\ell(x)$ when $n \ge 1$ and $c + \ell(x_0) \ne 0$. -/
theorem ldRatioIndicator_eq_zero_of_affine [NeZero n] (c : ℝ)
    (ℓ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hM0 : c + ℓ x₀ ≠ 0) (σ : Fin n → ℝ) :
    ldRatioIndicator (fun x ↦ c + ℓ x) x₀ σ = 0 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hden : 2 * (n : ℝ) * (c + ℓ x₀) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hn) hM0
  rw [ldRatioIndicator_def]
  have hterm : ∀ i : Fin n,
      (c + ℓ (ldGridPos x₀ σ i)) + (c + ℓ (ldGridNeg x₀ σ i)) = 2 * (c + ℓ x₀) := fun i ↦ by
    have hlin : ℓ (ldGridPos x₀ σ i) + ℓ (ldGridNeg x₀ σ i) = 2 * ℓ x₀ := by
      rw [← map_add, ldGridPos_add_ldGridNeg, map_add, two_mul]
    linarith
  have hsum : ∑ i : Fin n, ((c + ℓ (ldGridPos x₀ σ i)) + (c + ℓ (ldGridNeg x₀ σ i))) =
      2 * (n : ℝ) * (c + ℓ x₀) := by
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [hsum, inv_mul_cancel₀ hden, sub_self, abs_zero]

private lemma hasDerivAt_translate_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → ℝ} {M' : E →L[ℝ] ℝ} {x₀ : E} (hM : HasFDerivAt M M' x₀) (v : E) :
    HasDerivAt (fun σ : ℝ ↦ M (x₀ + σ • v)) (M' v) 0 := by
  have hline : HasDerivAt (fun σ : ℝ ↦ x₀ + σ • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₀
  have hM0 : HasFDerivAt M M' (x₀ + (0 : ℝ) • v) := by simpa using hM
  exact hM0.comp_hasDerivAt 0 hline

private lemma hasDerivAt_translate_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → ℝ} {M' : E →L[ℝ] ℝ} {x₀ : E} (hM : HasFDerivAt M M' x₀) (v : E) :
    HasDerivAt (fun σ : ℝ ↦ M (x₀ - σ • v)) (-M' v) 0 := by
  have hline : HasDerivAt (fun σ : ℝ ↦ x₀ - σ • v) (-v) 0 := by
    simpa [sub_eq_add_neg] using (((hasDerivAt_id (0 : ℝ)).smul_const v).neg).const_add x₀
  have hM0 : HasFDerivAt M M' (x₀ - (0 : ℝ) • v) := by simpa using hM
  have hc := hM0.comp_hasDerivAt 0 hline
  rwa [ContinuousLinearMap.map_neg] at hc

private lemma tendsto_abs_div_pos_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → ℝ} {M' : E →L[ℝ] ℝ} {x₀ : E} (hM : HasFDerivAt M M' x₀) (v : E) :
    Tendsto (fun σ : ℝ ↦ |M (x₀ + σ • v) - M x₀| / σ) (𝓝[>] 0) (𝓝 |M' v|) := by
  have h_abs := continuous_abs.continuousAt.tendsto.comp
    (hasDerivAt_translate_pos hM v).tendsto_slope_zero_right
  refine h_abs.congr' (eventually_nhdsWithin_of_forall fun σ (hσ : 0 < σ) ↦ ?_)
  simp [Function.comp_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hσ), div_eq_inv_mul]

private lemma tendsto_abs_div_neg_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → ℝ} {M' : E →L[ℝ] ℝ} {x₀ : E} (hM : HasFDerivAt M M' x₀) (v : E) :
    Tendsto (fun σ : ℝ ↦ |M (x₀ - σ • v) - M x₀| / σ) (𝓝[>] 0) (𝓝 |M' v|) := by
  have h_abs := continuous_abs.continuousAt.tendsto.comp
    (hasDerivAt_translate_neg hM v).tendsto_slope_zero_right
  rw [abs_neg] at h_abs
  refine h_abs.congr' (eventually_nhdsWithin_of_forall fun σ (hσ : 0 < σ) ↦ ?_)
  simp [Function.comp_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hσ), div_eq_inv_mul]

/-- Continuum limit of `PaperLib.Dynamics.ldCentDiffIndicator` as uniform $\sigma \to 0^+$:
$C_L^n(M; x_0, \sigma) \to n^{-1} \sum_{i=1}^n |M'(e_i)|$. -/
theorem tendsto_ldCentDiffIndicator {M : EuclideanSpace ℝ (Fin n) → ℝ}
    {M' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hM : HasFDerivAt M M' x₀) :
    Tendsto (fun σ : ℝ ↦ ldCentDiffIndicator M x₀ (fun _ ↦ σ)) (𝓝[>] 0)
      (𝓝 ((n : ℝ)⁻¹ * ∑ i : Fin n, |M' (EuclideanSpace.single i 1)|)) := by
  have hterm : ∀ i : Fin n, Tendsto
      (fun σ : ℝ ↦ |M (ldGridPos x₀ (fun _ ↦ σ) i) - M (ldGridNeg x₀ (fun _ ↦ σ) i)| / σ)
      (𝓝[>] 0) (𝓝 (2 * |M' (EuclideanSpace.single i 1)|)) := fun i ↦ by
    let v := EuclideanSpace.single i (1 : ℝ)
    have hdiff := (hasDerivAt_translate_pos hM v).tendsto_slope_zero_right.sub
      (hasDerivAt_translate_neg hM v).tendsto_slope_zero_right
    have hlim : M' v - -M' v = 2 * M' v := by ring
    rw [hlim] at hdiff
    have habs := continuous_abs.continuousAt.tendsto.comp hdiff
    have habs_eq : |2 * M' v| = 2 * |M' v| := by rw [abs_mul, abs_of_pos two_pos]
    rw [habs_eq] at habs
    refine habs.congr' (eventually_nhdsWithin_of_forall fun σ (hσ : 0 < σ) ↦ ?_)
    simp only [Function.comp_apply, ldGridPos_def, ldGridNeg_def, zero_add, zero_smul, add_zero,
      sub_zero, smul_eq_mul, v]
    have hsub : σ⁻¹ * (M (x₀ + σ • EuclideanSpace.single i 1) - M x₀) -
        σ⁻¹ * (M (x₀ - σ • EuclideanSpace.single i 1) - M x₀) =
        σ⁻¹ * (M (x₀ + σ • EuclideanSpace.single i 1) -
          M (x₀ - σ • EuclideanSpace.single i 1)) := by ring
    rw [hsub, abs_mul, abs_of_pos (inv_pos.mpr hσ), div_eq_inv_mul]
  have hsum := (tendsto_finsetSum Finset.univ fun i _ ↦ hterm i).const_mul (2 * (n : ℝ))⁻¹
  have htarget : (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, 2 * |M' (EuclideanSpace.single i 1)| =
      (n : ℝ)⁻¹ * ∑ i : Fin n, |M' (EuclideanSpace.single i 1)| := by
    rw [← Finset.mul_sum, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ two_ne_zero]
  rw [htarget] at hsum
  exact hsum.congr fun σ ↦ (ldCentDiffIndicator_def M x₀ (fun _ ↦ σ)).symm

/-- First-order small-grid asymptotic of `PaperLib.Dynamics.ldDiffIndicator` as uniform $\sigma
\to 0^+$: for $M(x_0) \ne 0$, $\sigma^{-1} D_L^n(M; x_0, \sigma) \to (n M(x_0))^{-1} \sum_i
|M'(e_i)|$. -/
theorem tendsto_ldDiffIndicator {M : EuclideanSpace ℝ (Fin n) → ℝ}
    {M' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hM : HasFDerivAt M M' x₀) (hM0 : M x₀ ≠ 0) :
    Tendsto (fun σ : ℝ ↦ ldDiffIndicator M x₀ (fun _ ↦ σ) / σ) (𝓝[>] 0)
      (𝓝 (((n : ℝ) * M x₀)⁻¹ * ∑ i : Fin n, |M' (EuclideanSpace.single i 1)|)) := by
  have hterm : ∀ i : Fin n, Tendsto
      (fun σ : ℝ ↦ (|M x₀ - M (ldGridPos x₀ (fun _ ↦ σ) i)| +
        |M x₀ - M (ldGridNeg x₀ (fun _ ↦ σ) i)|) / σ)
      (𝓝[>] 0) (𝓝 (2 * |M' (EuclideanSpace.single i 1)|)) := fun i ↦ by
    let v := EuclideanSpace.single i (1 : ℝ)
    have hadd := (tendsto_abs_div_pos_step hM v).add (tendsto_abs_div_neg_step hM v)
    rw [← two_mul] at hadd
    exact hadd.congr fun σ ↦ by
      simp only [ldGridPos_def, ldGridNeg_def, v, abs_sub_comm (M x₀), add_div]
  have hnum := (tendsto_finsetSum Finset.univ fun i _ ↦ hterm i).const_mul
    ((M x₀)⁻¹ * (2 * (n : ℝ))⁻¹)
  have htarget : (M x₀)⁻¹ * (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, 2 * |M' (EuclideanSpace.single i 1)| =
      ((n : ℝ) * M x₀)⁻¹ * ∑ i : Fin n, |M' (EuclideanSpace.single i 1)| := by
    rw [← Finset.mul_sum, mul_inv_rev (2 : ℝ) (n : ℝ), mul_inv_rev (n : ℝ) (M x₀)]; ring
  rw [htarget] at hnum
  refine hnum.congr fun σ ↦ ?_
  have hmul := (eq_inv_mul_iff_mul_eq₀ hM0).mpr (mul_ldDiffIndicator_eq hM0 (fun _ ↦ σ))
  rw [hmul, ← mul_assoc, mul_div_assoc, Finset.sum_div]

private lemma tendsto_second_diff_quotient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → ℝ} {x₀ : E} (hM : ContDiffAt ℝ 2 M x₀) (v : E) :
    Tendsto (fun σ : ℝ ↦ (M (x₀ + σ • v) - 2 * M x₀ + M (x₀ - σ • v)) / σ ^ 2)
      (𝓝[>] 0) (𝓝 (fderiv ℝ (fderiv ℝ M) x₀ v v)) := by
  have hM' : ContDiffAt ℝ ((1 + 1 : ℕ) : ℕ∞ω) M x₀ := hM
  obtain ⟨f', ⟨u, hu, hf'⟩, hcont1⟩ := contDiffAt_succ_iff_hasFDerivAt.mp hM'
  have hfeq : f' =ᶠ[𝓝 x₀] fderiv ℝ M := eventually_of_mem hu fun y hy ↦ ((hf' y hy).fderiv).symm
  have hf'_diff : HasFDerivAt f' (fderiv ℝ (fderiv ℝ M) x₀) x₀ := by
    have hd := (hcont1.differentiableAt (by simp)).hasFDerivAt
    rwa [hfeq.fderiv_eq] at hd
  let D₂ := fderiv ℝ (fderiv ℝ M) x₀
  let evalV : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hf'v : HasFDerivAt (fun y ↦ f' y v) (evalV.comp D₂) x₀ :=
    evalV.hasFDerivAt.comp x₀ hf'_diff
  have hpos_d : HasDerivAt (fun t : ℝ ↦ f' (x₀ + t • v) v) (D₂ v v) 0 := by
    simpa [evalV] using hasDerivAt_translate_pos hf'v v
  have hneg_d : HasDerivAt (fun t : ℝ ↦ f' (x₀ - t • v) v) (-D₂ v v) 0 := by
    simpa [evalV] using hasDerivAt_translate_neg hf'v v
  have hsub_d : HasDerivAt (fun t : ℝ ↦ f' (x₀ + t • v) v - f' (x₀ - t • v) v) (2 * D₂ v v) 0 := by
    convert hpos_d.sub hneg_d using 1; ring
  have hu_pos : ∀ᶠ t : ℝ in 𝓝 0, x₀ + t • v ∈ u := by
    refine ContinuousAt.preimage_mem_nhds ?_ (by simpa using hu)
    exact (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hu_neg : ∀ᶠ t : ℝ in 𝓝 0, x₀ - t • v ∈ u := by
    refine ContinuousAt.preimage_mem_nhds ?_ (by simpa using hu)
    exact (continuous_const.sub (continuous_id.smul continuous_const)).continuousAt
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.mem_nhds_iff.mp (hu_pos.and (hu_neg.and (hsub_d.isLittleO.bound hε2)))
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Metric.ball 0 δ, Metric.ball_mem_nhds 0 hδ, fun σ hσ_mem ↦ ?_⟩
  have hσ_pos : 0 < σ := hσ_mem.2
  have hσ_lt : |σ| < δ := by simpa [Real.dist_eq] using hσ_mem.1
  let ψ : ℝ → ℝ := fun t ↦ (M (x₀ + t • v) - 2 * M x₀) + M (x₀ - t • v) - t ^ 2 * D₂ v v
  let ψ' : ℝ → ℝ := fun t ↦ f' (x₀ + t • v) v - f' (x₀ - t • v) v - 2 * t * D₂ v v
  have hψ0 : ψ 0 = 0 := by simp [ψ]; ring
  have hψ_deriv : ∀ t ∈ Icc (0 : ℝ) σ, HasDerivAt ψ (ψ' t) t ∧ |ψ' t| ≤ (ε / 2) * σ := by
    intro t ht
    have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans_lt (by simpa [abs_of_pos hσ_pos] using hσ_lt)
    obtain ⟨ht_pos, ht_neg, ht_est⟩ := hball ht_ball
    have hd_pos : HasDerivAt (fun s : ℝ ↦ M (x₀ + s • v)) (f' (x₀ + t • v) v) t := by
      have hline : HasDerivAt (fun s : ℝ ↦ x₀ + s • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add x₀
      exact (hf' _ ht_pos).comp_hasDerivAt t hline
    have hd_neg : HasDerivAt (fun s : ℝ ↦ M (x₀ - s • v)) (-f' (x₀ - t • v) v) t := by
      have hline : HasDerivAt (fun s : ℝ ↦ x₀ - s • v) (-v) t := by
        simpa [sub_eq_add_neg] using (((hasDerivAt_id t).smul_const v).neg).const_add x₀
      have hc := (hf' _ ht_neg).comp_hasDerivAt t hline
      rwa [ContinuousLinearMap.map_neg] at hc
    have hd_sq : HasDerivAt (fun s : ℝ ↦ s ^ 2 * D₂ v v) (2 * t * D₂ v v) t := by
      simpa [pow_one] using ((hasDerivAt_pow 2 t).mul_const (D₂ v v))
    have hd_ψ : HasDerivAt ψ (ψ' t) t := by
      have h1 := ((hd_pos.sub_const (2 * M x₀)).add hd_neg).sub hd_sq
      rwa [← sub_eq_add_neg] at h1
    have hnorm_eq :
        ‖(f' (x₀ + t • v) v - f' (x₀ - t • v) v) - (f' (x₀ + (0 : ℝ) • v) v -
            f' (x₀ - (0 : ℝ) • v) v) - (t - 0) • (2 * D₂ v v)‖ = |ψ' t| := by
      rw [Real.norm_eq_abs]; congr 1
      simp only [ψ', zero_smul, add_zero, sub_zero, smul_eq_mul]; ring
    rw [hnorm_eq, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1] at ht_est
    exact ⟨hd_ψ, ht_est.trans (mul_le_mul_of_nonneg_left ht.2 hε2.le)⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ ψ' hσ_pos
    (fun t ht ↦ (hψ_deriv t ht).1.continuousAt.continuousWithinAt)
    (fun t ht ↦ (hψ_deriv t (Ioo_subset_Icc_self ht)).1)
  have hψσ : |ψ σ| ≤ (ε / 2) * σ ^ 2 := by
    have hmul : ψ σ = ψ' c * σ := by
      rw [hψ0, sub_zero, sub_zero] at hslope
      exact ((eq_div_iff hσ_pos.ne').mp hslope).symm
    rw [hmul, abs_mul, abs_of_pos hσ_pos, sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hψ_deriv c (Ioo_subset_Icc_self hc)).2 hσ_pos.le
  rw [mem_ofPred_eq, Real.dist_eq]
  have hquot : (M (x₀ + σ • v) - 2 * M x₀ + M (x₀ - σ • v)) / σ ^ 2 - D₂ v v = ψ σ / σ ^ 2 := by
    have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ_pos.ne'
    dsimp [ψ]; field_simp [hσ2]
  rw [hquot, abs_div, abs_of_pos (sq_pos_of_pos hσ_pos)]
  exact ((div_le_iff₀ (sq_pos_of_pos hσ_pos)).mpr hψσ).trans_lt (half_lt_self hε)

/-- Continuum limit of `PaperLib.Dynamics.ldSecDiffIndicator` as uniform $\sigma \to 0^+$: for $M$
of class $C^2$ at $x_0$, $S_L^n(M; x_0, \sigma) \to n^{-1} \sum_{i=1}^n |\mathrm{D}^2 M(x_0)(e_i,
e_i)|$. -/
theorem tendsto_ldSecDiffIndicator {M : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hM : ContDiffAt ℝ 2 M x₀) :
    Tendsto (fun σ : ℝ ↦ ldSecDiffIndicator M x₀ (fun _ ↦ σ)) (𝓝[>] 0)
      (𝓝 ((n : ℝ)⁻¹ *
        ∑ i : Fin n,
          |fderiv ℝ (fderiv ℝ M) x₀ (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)|)) := by
  have hterm : ∀ i : Fin n, Tendsto
      (fun σ : ℝ ↦
        |M (ldGridPos x₀ (fun _ ↦ σ) i) - 2 * M x₀ + M (ldGridNeg x₀ (fun _ ↦ σ) i)| / σ ^ 2)
      (𝓝[>] 0)
      (𝓝 |fderiv ℝ (fderiv ℝ M) x₀ (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1)|) := fun i ↦ by
    let v := EuclideanSpace.single i (1 : ℝ)
    have hq := continuous_abs.continuousAt.tendsto.comp (tendsto_second_diff_quotient hM v)
    refine hq.congr' (eventually_nhdsWithin_of_forall fun σ (hσ : 0 < σ) ↦ ?_)
    simp only [ldGridPos_def, ldGridNeg_def, v]
    rw [Function.comp_apply, abs_div, abs_of_pos (sq_pos_of_pos hσ)]
  have hsum := (tendsto_finsetSum Finset.univ fun i _ ↦ hterm i).const_mul (n : ℝ)⁻¹
  exact hsum.congr fun σ ↦ (ldSecDiffIndicator_def M x₀ (fun _ ↦ σ)).symm

end LDChaosIndicators

/-! ### 4. Planar Euclidean Witnesses -/

section PlanarWitnesses

private lemma ldGridPos_fin2_00 (σ : Fin 2 → ℝ) : ldGridPos 0 σ 0 0 = σ 0 := by
  simp [ldGridPos_apply]

private lemma ldGridPos_fin2_01 (σ : Fin 2 → ℝ) : ldGridPos 0 σ 0 1 = 0 := by
  simp [ldGridPos_apply]

private lemma ldGridPos_fin2_10 (σ : Fin 2 → ℝ) : ldGridPos 0 σ 1 0 = 0 := by
  simp [ldGridPos_apply]

private lemma ldGridPos_fin2_11 (σ : Fin 2 → ℝ) : ldGridPos 0 σ 1 1 = σ 1 := by
  simp [ldGridPos_apply]

private lemma ldGridNeg_fin2_00 (σ : Fin 2 → ℝ) : ldGridNeg 0 σ 0 0 = -σ 0 := by
  simp [ldGridNeg_apply]

private lemma ldGridNeg_fin2_01 (σ : Fin 2 → ℝ) : ldGridNeg 0 σ 0 1 = 0 := by
  simp [ldGridNeg_apply]

private lemma ldGridNeg_fin2_10 (σ : Fin 2 → ℝ) : ldGridNeg 0 σ 1 0 = 0 := by
  simp [ldGridNeg_apply]

private lemma ldGridNeg_fin2_11 (σ : Fin 2 → ℝ) : ldGridNeg 0 σ 1 1 = -σ 1 := by
  simp [ldGridNeg_apply]

/-- Smooth isotropic quadratic benchmark $M_{\mathrm{quad}}(x, y) = 1 + x^2 + y^2$ on
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
noncomputable def ldWitnessQuad (x : EuclideanSpace ℝ (Fin 2)) : ℝ := 1 + (x 0) ^ 2 + (x 1) ^ 2

theorem ldWitnessQuad_def (x : EuclideanSpace ℝ (Fin 2)) :
    ldWitnessQuad x = 1 + (x 0) ^ 2 + (x 1) ^ 2 := rfl

@[simp, grind =]
theorem ldWitnessQuad_zero : ldWitnessQuad 0 = 1 := by simp [ldWitnessQuad]

/-- Positivity of `PaperLib.Dynamics.ldWitnessQuad` at the origin. -/
theorem ldWitnessQuad_zero_pos : 0 < ldWitnessQuad 0 := by simp

@[simp]
theorem ldCentDiffIndicator_ldWitnessQuad (σ : Fin 2 → ℝ) :
    ldCentDiffIndicator ldWitnessQuad 0 σ = 0 := by
  rw [ldCentDiffIndicator_def, Fin.sum_univ_two]
  simp [ldWitnessQuad_def, ldGridPos_fin2_00, ldGridPos_fin2_01, ldGridPos_fin2_10,
    ldGridPos_fin2_11, ldGridNeg_fin2_00, ldGridNeg_fin2_01, ldGridNeg_fin2_10, ldGridNeg_fin2_11]

/-- Evaluation $D_L^2(M_{\mathrm{quad}}; 0, \sigma) = \sigma^2$. -/
theorem ldDiffIndicator_ldWitnessQuad (σ : ℝ) :
    ldDiffIndicator ldWitnessQuad 0 (fun _ ↦ σ) = σ ^ 2 := by
  rw [ldDiffIndicator_def, ldWitnessQuad_zero, Fin.sum_univ_two]
  simp only [ldWitnessQuad_def, ldGridPos_fin2_00, ldGridPos_fin2_01, ldGridPos_fin2_10,
    ldGridPos_fin2_11, ldGridNeg_fin2_00, ldGridNeg_fin2_01, ldGridNeg_fin2_10, ldGridNeg_fin2_11]
  have habs : |1 - (1 + σ ^ 2 + 0 ^ 2)| = σ ^ 2 := by
    have h1 : 1 - (1 + σ ^ 2 + 0 ^ 2) = -(σ ^ 2) := by ring
    rw [h1, abs_neg, abs_of_nonneg (sq_nonneg σ)]
  have habs' : |1 - (1 + 0 ^ 2 + σ ^ 2)| = σ ^ 2 := by
    have h1 : 1 - (1 + 0 ^ 2 + σ ^ 2) = -(σ ^ 2) := by ring
    rw [h1, abs_neg, abs_of_nonneg (sq_nonneg σ)]
  rw [neg_sq, habs, habs']
  norm_num; ring

/-- Evaluation $R_L^2(M_{\mathrm{quad}}; 0, \sigma) = \sigma^2$, attaining equality in
`PaperLib.Dynamics.ldRatioIndicator_le_ldDiffIndicator`. -/
theorem ldRatioIndicator_ldWitnessQuad (σ : ℝ) :
    ldRatioIndicator ldWitnessQuad 0 (fun _ ↦ σ) = σ ^ 2 := by
  rw [ldRatioIndicator_def, ldWitnessQuad_zero, Fin.sum_univ_two]
  simp only [ldWitnessQuad_def, ldGridPos_fin2_00, ldGridPos_fin2_01, ldGridPos_fin2_10,
    ldGridPos_fin2_11, ldGridNeg_fin2_00, ldGridNeg_fin2_01, ldGridNeg_fin2_10, ldGridNeg_fin2_11]
  have hinner :
      1 - ((2 : ℝ) * (2 : ℕ) * 1)⁻¹ *
        ((1 + σ ^ 2 + 0 ^ 2 + (1 + (-σ) ^ 2 + 0 ^ 2)) +
          (1 + 0 ^ 2 + σ ^ 2 + (1 + 0 ^ 2 + (-σ) ^ 2))) = -σ ^ 2 := by norm_num; ring
  rw [hinner, abs_neg, abs_of_nonneg (sq_nonneg σ)]

/-- Evaluation $S_L^2(M_{\mathrm{quad}}; 0, \sigma) = 2$ for $\sigma > 0$, attaining equality in
`PaperLib.Dynamics.two_mul_mul_ldRatioIndicator_le_sq_mul_ldSecDiffIndicator`. -/
theorem ldSecDiffIndicator_ldWitnessQuad {σ : ℝ} (hσ : 0 < σ) :
    ldSecDiffIndicator ldWitnessQuad 0 (fun _ ↦ σ) = 2 := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  rw [ldSecDiffIndicator_def, ldWitnessQuad_zero, Fin.sum_univ_two]
  simp only [ldWitnessQuad_def, ldGridPos_fin2_00, ldGridPos_fin2_01, ldGridPos_fin2_10,
    ldGridPos_fin2_11, ldGridNeg_fin2_00, ldGridNeg_fin2_01, ldGridNeg_fin2_10, ldGridNeg_fin2_11]
  have h1 : |1 + σ ^ 2 + 0 ^ 2 - 2 * 1 + (1 + (-σ) ^ 2 + 0 ^ 2)| = 2 * σ ^ 2 := by
    have heq : 1 + σ ^ 2 + 0 ^ 2 - 2 * 1 + (1 + (-σ) ^ 2 + 0 ^ 2) = 2 * σ ^ 2 := by ring
    rw [heq, abs_of_nonneg (by positivity)]
  have h2 : |1 + 0 ^ 2 + σ ^ 2 - 2 * 1 + (1 + 0 ^ 2 + (-σ) ^ 2)| = 2 * σ ^ 2 := by
    have heq : 1 + 0 ^ 2 + σ ^ 2 - 2 * 1 + (1 + 0 ^ 2 + (-σ) ^ 2) = 2 * σ ^ 2 := by ring
    rw [heq, abs_of_nonneg (by positivity)]
  rw [h1, h2]; field_simp [hσ2]; ring

/-- Limit $S_L^2(M_{\mathrm{quad}}; 0, \sigma) \to 2$ as $\sigma \to 0^+$. -/
theorem tendsto_ldSecDiffIndicator_ldWitnessQuad :
    Tendsto (fun σ : ℝ ↦ ldSecDiffIndicator ldWitnessQuad 0 (fun _ ↦ σ)) (𝓝[>] 0) (𝓝 2) :=
  tendsto_const_nhds.congr'
    (eventually_nhdsWithin_of_forall fun _ hσ ↦ (ldSecDiffIndicator_ldWitnessQuad hσ).symm)

/-- Planar affine benchmark $M_{\mathrm{aff}}(x, y) = 1 + x + y$ on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
noncomputable def ldWitnessAffine (x : EuclideanSpace ℝ (Fin 2)) : ℝ := 1 + x 0 + x 1

theorem ldWitnessAffine_def (x : EuclideanSpace ℝ (Fin 2)) :
    ldWitnessAffine x = 1 + x 0 + x 1 := rfl

@[simp, grind =]
theorem ldWitnessAffine_zero : ldWitnessAffine 0 = 1 := by simp [ldWitnessAffine]

/-- Vanishing of `PaperLib.Dynamics.ldRatioIndicator` on `PaperLib.Dynamics.ldWitnessAffine` at
the origin. -/
theorem ldRatioIndicator_ldWitnessAffine (σ : Fin 2 → ℝ) :
    ldRatioIndicator ldWitnessAffine 0 σ = 0 := by
  let ℓ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 0 + EuclideanSpace.projₗ 1
  have heq : ldWitnessAffine = fun x ↦ (1 : ℝ) + ℓ x := by
    ext x; simp [ldWitnessAffine_def, ℓ, add_assoc]
  rw [heq]; exact ldRatioIndicator_eq_zero_of_affine 1 ℓ (by simp [ℓ]) σ

/-- Vanishing of `PaperLib.Dynamics.ldSecDiffIndicator` on `PaperLib.Dynamics.ldWitnessAffine` at
the origin. -/
theorem ldSecDiffIndicator_ldWitnessAffine (σ : Fin 2 → ℝ) :
    ldSecDiffIndicator ldWitnessAffine 0 σ = 0 := by
  let ℓ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 0 + EuclideanSpace.projₗ 1
  have heq : ldWitnessAffine = fun x ↦ (1 : ℝ) + ℓ x := by
    ext x; simp [ldWitnessAffine_def, ℓ, add_assoc]
  rw [heq]; exact ldSecDiffIndicator_eq_zero_of_affine 1 ℓ 0 σ

/-- Evaluation $C_L^2(M_{\mathrm{aff}}; 0, \sigma) = 1$ for $\sigma > 0$. -/
theorem ldCentDiffIndicator_ldWitnessAffine {σ : ℝ} (hσ : 0 < σ) :
    ldCentDiffIndicator ldWitnessAffine 0 (fun _ ↦ σ) = 1 := by
  rw [ldCentDiffIndicator_def, Fin.sum_univ_two]
  simp only [ldWitnessAffine_def, ldGridPos_fin2_00, ldGridPos_fin2_01, ldGridPos_fin2_10,
    ldGridPos_fin2_11, ldGridNeg_fin2_00, ldGridNeg_fin2_01, ldGridNeg_fin2_10, ldGridNeg_fin2_11]
  have h1 : |1 + σ + 0 - (1 + -σ + 0)| = 2 * σ := by
    have heq : 1 + σ + 0 - (1 + -σ + 0) = 2 * σ := by ring
    rw [heq, abs_of_pos (by positivity)]
  have h2 : |1 + 0 + σ - (1 + 0 + -σ)| = 2 * σ := by
    have heq : 1 + 0 + σ - (1 + 0 + -σ) = 2 * σ := by ring
    rw [heq, abs_of_pos (by positivity)]
  rw [h1, h2]; field_simp [hσ.ne']; ring

/-- Evaluation $D_L^2(M_{\mathrm{aff}}; 0, \sigma) = \sigma$ for $\sigma \ge 0$, attaining equality
in `PaperLib.Dynamics.mul_ldCentDiffIndicator_le_mul_ldDiffIndicator`. -/
theorem ldDiffIndicator_ldWitnessAffine {σ : ℝ} (hσ : 0 ≤ σ) :
    ldDiffIndicator ldWitnessAffine 0 (fun _ ↦ σ) = σ := by
  rw [ldDiffIndicator_def, ldWitnessAffine_zero, Fin.sum_univ_two]
  simp only [ldWitnessAffine_def, ldGridPos_fin2_00, ldGridPos_fin2_01, ldGridPos_fin2_10,
    ldGridPos_fin2_11, ldGridNeg_fin2_00, ldGridNeg_fin2_01, ldGridNeg_fin2_10, ldGridNeg_fin2_11]
  have h1 : |1 - (1 + σ + 0)| = σ := by
    have heq : 1 - (1 + σ + 0) = -σ := by ring
    rw [heq, abs_neg, abs_of_nonneg hσ]
  have h2 : |1 - (1 + -σ + 0)| = σ := by
    have heq : 1 - (1 + -σ + 0) = σ := by ring
    rw [heq, abs_of_nonneg hσ]
  have h3 : |1 - (1 + 0 + σ)| = σ := by
    have heq : 1 - (1 + 0 + σ) = -σ := by ring
    rw [heq, abs_neg, abs_of_nonneg hσ]
  have h4 : |1 - (1 + 0 + -σ)| = σ := by
    have heq : 1 - (1 + 0 + -σ) = σ := by ring
    rw [heq, abs_of_nonneg hσ]
  rw [h1, h2, h3, h4]; norm_num; ring

/-- Planar V-ridge cusp benchmark $M_{\mathrm{cusp}}(x, y) = 1 + |x|$ on `EuclideanSpace ℝ (Fin 2)`.
-/
@[expose]
noncomputable def ldWitnessCusp (x : EuclideanSpace ℝ (Fin 2)) : ℝ := 1 + |x 0|

theorem ldWitnessCusp_def (x : EuclideanSpace ℝ (Fin 2)) : ldWitnessCusp x = 1 + |x 0| := rfl

@[simp, grind =]
theorem ldWitnessCusp_zero : ldWitnessCusp 0 = 1 := by simp [ldWitnessCusp]

/-- Exact $O(\sigma^{-1})$ ridge amplification $S_L^2(M_{\mathrm{cusp}}; 0, \sigma) = \sigma^{-1}$
for $\sigma > 0$. -/
theorem ldSecDiffIndicator_ldWitnessCusp {σ : ℝ} (hσ : 0 < σ) :
    ldSecDiffIndicator ldWitnessCusp 0 (fun _ ↦ σ) = σ⁻¹ := by
  rw [ldSecDiffIndicator_def, ldWitnessCusp_zero, Fin.sum_univ_two]
  simp only [ldWitnessCusp_def, ldGridPos_fin2_00, ldGridPos_fin2_10, ldGridNeg_fin2_00,
    ldGridNeg_fin2_10, abs_neg, abs_of_pos hσ, abs_zero]
  have h1 : |1 + σ - 2 * 1 + (1 + σ)| = 2 * σ := by
    have heq : 1 + σ - 2 * 1 + (1 + σ) = 2 * σ := by ring
    rw [heq, abs_of_pos (by positivity)]
  have h2 : |(1 : ℝ) + 0 - 2 * 1 + (1 + 0)| = 0 := by norm_num
  rw [h1, h2, zero_div, add_zero]; field_simp [hσ.ne']; norm_num

/-- Unbounded blow-up $S_L^2(M_{\mathrm{cusp}}; 0, \sigma) \to +\infty$ as $\sigma \to 0^+$. -/
theorem tendsto_ldSecDiffIndicator_ldWitnessCusp_atTop :
    Tendsto (fun σ : ℝ ↦ ldSecDiffIndicator ldWitnessCusp 0 (fun _ ↦ σ)) (𝓝[>] 0) atTop :=
  tendsto_inv_nhdsGT_zero.congr'
    (eventually_nhdsWithin_of_forall fun _ hσ ↦ (ldSecDiffIndicator_ldWitnessCusp hσ).symm)

/-- Nonexistence of a finite real limit of `PaperLib.Dynamics.ldSecDiffIndicator` on
`PaperLib.Dynamics.ldWitnessCusp` as $\sigma \to 0^+$. -/
theorem not_exists_tendsto_ldSecDiffIndicator_ldWitnessCusp :
    ¬ ∃ L : ℝ,
      Tendsto (fun σ : ℝ ↦ ldSecDiffIndicator ldWitnessCusp 0 (fun _ ↦ σ)) (𝓝[>] 0) (𝓝 L) := by
  rintro ⟨L, hL⟩
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_ldSecDiffIndicator_ldWitnessCusp_atTop L hL

end PlanarWitnesses

end PaperLib.Dynamics
