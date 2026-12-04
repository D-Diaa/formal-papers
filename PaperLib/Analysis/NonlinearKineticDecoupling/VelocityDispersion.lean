module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv

/-!
# Nonlinear Kinetic Streaming and Relativistic Velocity Dispersion

This module develops the free-streaming transport group and velocity dispersion theory for
nonlinear and relativistic kinetic equations on phase space $E \times V$:

1. **Nonlinear kinetic free-streaming flow and transport pullback**: the characteristic flow
   $\Xi_{\Phi, t}(x, v) = (x + t \Phi(v), v)$ and transport pullback
   $(S_{\Phi, t} f_0)(x, v) = f_0(x - t \Phi(v), v)$ for $\Phi : V \to E$, with bundled
   bijections, homeomorphisms, and measurable equivalences.
2. **Exact nonlinear kinetic transport equation and Liouville invariance**: Fréchet spatial and
   time derivatives of $S_{\Phi, t} f_0$, the transport PDE $\partial_t g + D_x g[\Phi(v)] = 0$,
   skew-product invariance of $\mu_E \otimes \mu_V$, and unconditional $L^p$, lower Lebesgue, and
   Bochner Casimir conservation.
3. **Jacobian-dispersive nonlinear velocity maps**: $\kappa$-Jacobian dispersiveness on measurable
   subsets $U \subseteq E$, monotonicity in $(U, \kappa)$, drift-shift invariance, nonzero scalar
   homogeneity, and the identity velocity witness.
4. **Strong-monotonicity and symmetric Hessian determinant criterion**: Lipschitz coercivity and
   injectivity from $\lambda$-strong monotonicity, automatic derivative coercivity on open sets,
   spectral eigenvalue and determinant lower bounds $\det T \ge \lambda^{\dim_{\mathbb{R}} E}$ for
   symmetric coercive endomorphisms, and the resulting $\lambda^d$-Jacobian dispersiveness.
5. **Relativistic Lorentz velocity dispersion and high-momentum saturation**: the Lorentz factor
   $\gamma(v) = \sqrt{1 + \|v\|^2}$ and $\Phi_{\mathrm{rel}}(v) = (1 + \|v\|^2)^{-1/2} v$,
   its explicit bijection onto $B(0, 1)$, self-adjoint Fréchet derivative and two-sided quadratic
   bounds, uniform $(1 + R^2)^{-3d/2}$-Jacobian dispersiveness on closed balls $\overline{B}(0, R)$,
   high-momentum determinant decay $\det D\Phi_{\mathrm{rel}}(v) \le (1 + \|v\|^2)^{-d/2}$ ruling
   out global dispersiveness on nontrivial spaces, and constant-velocity non-dispersiveness.

## Main declarations

- `MeasureTheory.kineticFlow`, `MeasureTheory.kineticPullback`
- `MeasureTheory.kineticFlowEquiv`, `MeasureTheory.kineticFlowHomeomorph`,
  `MeasureTheory.kineticFlowMeasurableEquiv`
- `MeasureTheory.hasFDerivAt_kineticPullback_spatial`,
  `MeasureTheory.hasDerivAt_kineticPullback_time`,
  `MeasureTheory.deriv_time_add_fderiv_spatial_kineticPullback_eq_zero`
- `MeasureTheory.measurePreserving_kineticFlow`, `MeasureTheory.eLpNorm_kineticPullback`,
  `MeasureTheory.lintegral_comp_kineticPullback`,
  `MeasureTheory.integrable_comp_kineticPullback_iff`,
  `MeasureTheory.integral_comp_kineticPullback`
- `MeasureTheory.IsJacobianDispersiveOn`, `MeasureTheory.isJacobianDispersiveOn_id`
- `MeasureTheory.norm_sub_ge_of_inner_sub_ge`, `MeasureTheory.inner_fderiv_self_ge_of_isOpen`,
  `MeasureTheory.eigenvalues_ge_of_isSymmetric_inner_ge`,
  `MeasureTheory.det_ge_pow_of_isSymmetric_inner_ge`,
  `MeasureTheory.isJacobianDispersiveOn_of_strongMonotone_isSymmetric`
- `MeasureTheory.lorentzFactor`, `MeasureTheory.relativisticVelocity`,
  `MeasureTheory.leftInverse_relativisticVelocity`, `MeasureTheory.relativisticVelocityEquivBall`
- `MeasureTheory.hasFDerivAt_relativisticVelocity`,
  `MeasureTheory.isJacobianDispersiveOn_relativisticVelocity_closedBall`,
  `MeasureTheory.det_fderiv_relativisticVelocity_le`,
  `MeasureTheory.not_isJacobianDispersiveOn_relativisticVelocity_univ`,
  `MeasureTheory.not_isJacobianDispersiveOn_const_closedBall`,
  `MeasureTheory.exists_isJacobianDispersiveOn`, `MeasureTheory.exists_not_isJacobianDispersiveOn`
-/

@[expose] public section

open Filter Set
open scoped ENNReal RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### Section 1: Nonlinear Kinetic Free-Streaming Flow and Transport Pullback -/

section KineticStreaming

variable {E V F : Type*} [AddCommGroup E] [Module ℝ E]

/-- Nonlinear kinetic free-streaming map $\Xi_{\Phi, t}(x, v) = (x + t \Phi(v), v)$ on phase space
$E \times V$ associated with a velocity map $\Phi : V \to E$ at time $t \in \mathbb{R}$. -/
def kineticFlow (Φ : V → E) (t : ℝ) (z : E × V) : E × V :=
  (z.1 + t • Φ z.2, z.2)

/-- Definitional equality for `kineticFlow`. -/
theorem kineticFlow_def (Φ : V → E) (t : ℝ) (z : E × V) :
    kineticFlow Φ t z = (z.1 + t • Φ z.2, z.2) := rfl

/-- Pointwise evaluation formula $\Xi_{\Phi, t}(x, v) = (x + t \Phi(v), v)$ for `kineticFlow`. -/
@[simp, grind =]
theorem kineticFlow_apply (Φ : V → E) (t : ℝ) (x : E) (v : V) :
    kineticFlow Φ t (x, v) = (x + t • Φ v, v) := rfl

/-- Spatial coordinate of the kinetic free-streaming map `kineticFlow`. -/
@[simp, grind =]
theorem kineticFlow_fst (Φ : V → E) (t : ℝ) (z : E × V) :
    (kineticFlow Φ t z).1 = z.1 + t • Φ z.2 := rfl

/-- Velocity coordinate of the kinetic free-streaming map `kineticFlow`, which is preserved. -/
@[simp, grind =]
theorem kineticFlow_snd (Φ : V → E) (t : ℝ) (z : E × V) :
    (kineticFlow Φ t z).2 = z.2 := rfl

/-- At $t = 0$, the kinetic free-streaming map reduces to the identity on $E \times V$. -/
@[simp, grind =]
theorem kineticFlow_zero (Φ : V → E) (z : E × V) : kineticFlow Φ 0 z = z := by
  cases z; simp

/-- Unapplied zero-time identity $\Xi_{\Phi, 0} = \mathrm{id}_{E \times V}$. -/
@[simp]
theorem kineticFlow_zero_eq_id (Φ : V → E) : kineticFlow Φ 0 = id := by
  ext ⟨x, v⟩ <;> simp

/-- One-parameter additive group law $\Xi_{\Phi, s}(\Xi_{\Phi, t}(z)) = \Xi_{\Phi, s + t}(z)$ for
nonlinear kinetic free streaming. -/
@[simp, grind =]
theorem kineticFlow_kineticFlow (Φ : V → E) (s t : ℝ) (z : E × V) :
    kineticFlow Φ s (kineticFlow Φ t z) = kineticFlow Φ (s + t) z := by
  rcases z with ⟨x, v⟩
  simp [add_smul, add_assoc, add_comm (s • Φ v)]

/-- Composition form $\Xi_{\Phi, s} \circ \Xi_{\Phi, t} = \Xi_{\Phi, s + t}$ of the kinetic
free-streaming group law. -/
@[simp, grind =]
theorem kineticFlow_comp_kineticFlow (Φ : V → E) (s t : ℝ) :
    kineticFlow Φ s ∘ kineticFlow Φ t = kineticFlow Φ (s + t) := by
  ext z : 1; exact kineticFlow_kineticFlow Φ s t z

/-- Nonlinear kinetic transport pullback $(S_{\Phi, t} f_0)(x, v) = f_0(x - t \Phi(v), v)$ evolving
an initial phase-space profile $f_0 : E \times V \to F$ backward along characteristics. -/
def kineticPullback (Φ : V → E) (t : ℝ) (f₀ : E × V → F) (z : E × V) : F :=
  f₀ (z.1 - t • Φ z.2, z.2)

/-- Definitional equality for `kineticPullback`. -/
theorem kineticPullback_def (Φ : V → E) (t : ℝ) (f₀ : E × V → F) (z : E × V) :
    kineticPullback Φ t f₀ z = f₀ (z.1 - t • Φ z.2, z.2) := rfl

/-- Pointwise evaluation formula $(S_{\Phi, t} f_0)(x, v) = f_0(x - t \Phi(v), v)$ for
`kineticPullback`. -/
@[simp, grind =]
theorem kineticPullback_apply (Φ : V → E) (t : ℝ) (f₀ : E × V → F) (x : E) (v : V) :
    kineticPullback Φ t f₀ (x, v) = f₀ (x - t • Φ v, v) := rfl

/-- Representation $S_{\Phi, t} f_0 = f_0 \circ \Xi_{\Phi, -t}$ of the kinetic transport pullback as
precomposition with the backward free-streaming flow. -/
theorem kineticPullback_eq_comp_kineticFlow_neg (Φ : V → E) (t : ℝ) (f₀ : E × V → F) :
    kineticPullback Φ t f₀ = f₀ ∘ kineticFlow Φ (-t) := by
  ext ⟨x, v⟩; simp [sub_eq_add_neg]

/-- At $t = 0$, the kinetic transport pullback fixes every initial profile $f_0$. -/
@[simp, grind =]
theorem kineticPullback_zero (Φ : V → E) (f₀ : E × V → F) : kineticPullback Φ 0 f₀ = f₀ := by
  ext ⟨x, v⟩; simp

/-- Dual additive group law $S_{\Phi, s}(S_{\Phi, t} f_0) = S_{\Phi, s + t} f_0$ for the kinetic
transport pullback. -/
@[simp, grind =]
theorem kineticPullback_kineticPullback (Φ : V → E) (s t : ℝ) (f₀ : E × V → F) :
    kineticPullback Φ s (kineticPullback Φ t f₀) = kineticPullback Φ (s + t) f₀ := by
  ext ⟨x, v⟩
  simp [add_smul, sub_eq_add_neg, add_assoc, add_comm (-(s • Φ v))]

/-- Bundled phase-space bijection $\Xi_{\Phi, t} : E \times V \simeq E \times V$ with explicit
inverse $\Xi_{\Phi, -t}$. -/
def kineticFlowEquiv (Φ : V → E) (t : ℝ) : (E × V) ≃ (E × V) where
  toFun := kineticFlow Φ t
  invFun := kineticFlow Φ (-t)
  left_inv z := by simp
  right_inv z := by simp

/-- Evaluation formula for the bundled phase-space bijection `kineticFlowEquiv`. -/
@[simp, grind =]
theorem kineticFlowEquiv_apply (Φ : V → E) (t : ℝ) (z : E × V) :
    kineticFlowEquiv Φ t z = kineticFlow Φ t z := rfl

/-- Evaluation formula for the inverse of `kineticFlowEquiv`, given by the time-`-t` flow. -/
@[simp, grind =]
theorem kineticFlowEquiv_symm_apply (Φ : V → E) (t : ℝ) (z : E × V) :
    (kineticFlowEquiv Φ t).symm z = kineticFlow Φ (-t) z := rfl

/-- The inverse bijection of `kineticFlowEquiv Φ t` is `kineticFlowEquiv Φ (-t)`. -/
@[simp]
theorem kineticFlowEquiv_symm (Φ : V → E) (t : ℝ) :
    (kineticFlowEquiv Φ t).symm = kineticFlowEquiv Φ (-t) := by
  ext ⟨x, v⟩ <;> simp

/-- At time $t = 0$, the bundled bijection `kineticFlowEquiv` is the identity equivalence. -/
@[simp]
theorem kineticFlowEquiv_zero (Φ : V → E) :
    kineticFlowEquiv Φ 0 = Equiv.refl (E × V) := by
  ext ⟨x, v⟩ <;> simp

end KineticStreaming

section KineticStreamingTopology

variable {E V : Type*} [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace E] [TopologicalSpace V] [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E]

/-- Bundled phase-space homeomorphism $\Xi_{\Phi, t} : E \times V \simeq_{\mathrm{t}} E \times V$
associated with a continuous velocity map $\Phi : V \to E$. -/
def kineticFlowHomeomorph {Φ : V → E} (hΦ : Continuous Φ) (t : ℝ) : (E × V) ≃ₜ (E × V) where
  toEquiv := kineticFlowEquiv Φ t
  continuous_toFun :=
    (continuous_fst.add ((continuous_const_smul t).comp (hΦ.comp continuous_snd))).prodMk
      continuous_snd
  continuous_invFun :=
    (continuous_fst.add ((continuous_const_smul (-t)).comp (hΦ.comp continuous_snd))).prodMk
      continuous_snd

/-- Evaluation formula for the bundled phase-space homeomorphism `kineticFlowHomeomorph`. -/
@[simp, grind =]
theorem kineticFlowHomeomorph_apply {Φ : V → E} (hΦ : Continuous Φ) (t : ℝ) (z : E × V) :
    kineticFlowHomeomorph hΦ t z = kineticFlow Φ t z := rfl

/-- Evaluation formula for the inverse of `kineticFlowHomeomorph`, given by the time-`-t`
flow. -/
@[simp, grind =]
theorem kineticFlowHomeomorph_symm_apply {Φ : V → E} (hΦ : Continuous Φ) (t : ℝ) (z : E × V) :
    (kineticFlowHomeomorph hΦ t).symm z = kineticFlow Φ (-t) z := rfl

end KineticStreamingTopology

section KineticStreamingMeasure

variable {E V : Type*} [AddCommGroup E] [Module ℝ E]
  [MeasurableSpace E] [MeasurableSpace V] [MeasurableAdd₂ E] [MeasurableSMul ℝ E]

/-- Joint measurability of $\Xi_{\Phi, t} : E \times V \to E \times V$ whenever $\Phi : V \to E$ is
measurable. -/
theorem measurable_kineticFlow {Φ : V → E} (hΦ : Measurable Φ) (t : ℝ) :
    Measurable (kineticFlow Φ t) :=
  (measurable_fst.add ((measurable_const_smul t).comp (hΦ.comp measurable_snd))).prodMk
    measurable_snd

/-- Bundled phase-space measurable equivalence
$\Xi_{\Phi, t} : E \times V \simeq_{\mathrm{m}} E \times V$ associated with a measurable velocity
map $\Phi : V \to E$. -/
def kineticFlowMeasurableEquiv {Φ : V → E} (hΦ : Measurable Φ) (t : ℝ) : (E × V) ≃ᵐ (E × V) where
  toEquiv := kineticFlowEquiv Φ t
  measurable_toFun := measurable_kineticFlow hΦ t
  measurable_invFun := measurable_kineticFlow hΦ (-t)

/-- Evaluation formula for the bundled measurable equivalence
`kineticFlowMeasurableEquiv`. -/
@[simp, grind =]
theorem kineticFlowMeasurableEquiv_apply {Φ : V → E} (hΦ : Measurable Φ) (t : ℝ) (z : E × V) :
    kineticFlowMeasurableEquiv hΦ t z = kineticFlow Φ t z := rfl

/-- Evaluation formula for the inverse of `kineticFlowMeasurableEquiv`, given by the
time-`-t` flow. -/
@[simp, grind =]
theorem kineticFlowMeasurableEquiv_symm_apply {Φ : V → E} (hΦ : Measurable Φ) (t : ℝ)
    (z : E × V) : (kineticFlowMeasurableEquiv hΦ t).symm z = kineticFlow Φ (-t) z := rfl

/-- Function coercion of `kineticFlowMeasurableEquiv hΦ t` equals `kineticFlow Φ t`. -/
@[simp]
theorem coe_kineticFlowMeasurableEquiv {Φ : V → E} (hΦ : Measurable Φ) (t : ℝ) :
    (kineticFlowMeasurableEquiv hΦ t : E × V → E × V) = kineticFlow Φ t := rfl

end KineticStreamingMeasure

/-! ### Section 2: Nonlinear Kinetic Transport PDE and Phase-Space Liouville Isometry -/

section TransportPDE

variable {E V F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Spatial Fréchet derivative of the kinetic transport pullback: if $y \mapsto f_0(y, v)$ has
Fréchet derivative $L$ at $x - t \Phi(v)$, then $y \mapsto (S_{\Phi, t} f_0)(y, v)$ has Fréchet
derivative $L$ at $x$. -/
theorem hasFDerivAt_kineticPullback_spatial {Φ : V → E} {t : ℝ} {f₀ : E × V → F} {z : E × V}
    {L : E →L[ℝ] F} (hf₀ : HasFDerivAt (fun y ↦ f₀ (y, z.2)) L (z.1 - t • Φ z.2)) :
    HasFDerivAt (fun y ↦ kineticPullback Φ t f₀ (y, z.2)) L z.1 := by
  have hshift : HasFDerivAt (fun y : E ↦ y - t • Φ z.2) (ContinuousLinearMap.id ℝ E) z.1 := by
    simpa [Pi.sub_def] using (hasFDerivAt_id z.1).sub_const (t • Φ z.2)
  simpa [kineticPullback_def, Function.comp_def] using hf₀.comp z.1 hshift

/-- Pointwise spatial `fderiv` identity $D_x(S_{\Phi, t} f_0)(x, v) = L$ when $y \mapsto f_0(y, v)$
has Fréchet derivative $L$ at $x - t \Phi(v)$. -/
theorem fderiv_kineticPullback_spatial {Φ : V → E} {t : ℝ} {f₀ : E × V → F} {z : E × V}
    {L : E →L[ℝ] F} (hf₀ : HasFDerivAt (fun y ↦ f₀ (y, z.2)) L (z.1 - t • Φ z.2)) :
    fderiv ℝ (fun y ↦ kineticPullback Φ t f₀ (y, z.2)) z.1 = L :=
  (hasFDerivAt_kineticPullback_spatial hf₀).fderiv

/-- Time derivative of the kinetic transport pullback along characteristics: if
$y \mapsto f_0(y, v)$ has Fréchet derivative $L$ at $x - t \Phi(v)$, then
$\tau \mapsto (S_{\Phi, \tau} f_0)(x, v)$ has derivative $-L(\Phi(v))$ at $\tau = t$. -/
theorem hasDerivAt_kineticPullback_time {Φ : V → E} {t : ℝ} {f₀ : E × V → F} {z : E × V}
    {L : E →L[ℝ] F} (hf₀ : HasFDerivAt (fun y ↦ f₀ (y, z.2)) L (z.1 - t • Φ z.2)) :
    HasDerivAt (fun τ ↦ kineticPullback Φ τ f₀ z) (-(L (Φ z.2))) t := by
  have hchar : HasDerivAt (fun τ : ℝ ↦ z.1 - τ • Φ z.2) (-Φ z.2) t := by
    simpa [Pi.sub_def] using (hasDerivAt_const t z.1).sub ((hasDerivAt_id t).smul_const (Φ z.2))
  simpa [kineticPullback_def, Function.comp_def, map_neg] using hf₀.comp_hasDerivAt t hchar

/-- Pointwise time `deriv` identity $\partial_t (S_{\Phi, t} f_0)(x, v) = -L(\Phi(v))$ when
$y \mapsto f_0(y, v)$ has Fréchet derivative $L$ at $x - t \Phi(v)$. -/
theorem deriv_kineticPullback_time {Φ : V → E} {t : ℝ} {f₀ : E × V → F} {z : E × V}
    {L : E →L[ℝ] F} (hf₀ : HasFDerivAt (fun y ↦ f₀ (y, z.2)) L (z.1 - t • Φ z.2)) :
    deriv (fun τ ↦ kineticPullback Φ τ f₀ z) t = -(L (Φ z.2)) :=
  (hasDerivAt_kineticPullback_time hf₀).deriv

/-- Exact nonlinear kinetic transport PDE: whenever $y \mapsto f_0(y, v)$ has Fréchet derivative $L$
at $x - t \Phi(v)$, the pulled-back profile $g(t, x, v) = (S_{\Phi, t} f_0)(x, v)$ satisfies
$\partial_t g(t, x, v) + D_x g(t, x, v)[\Phi(v)] = 0$. -/
theorem deriv_time_add_fderiv_spatial_kineticPullback_eq_zero {Φ : V → E} {t : ℝ}
    {f₀ : E × V → F} {z : E × V} {L : E →L[ℝ] F}
    (hf₀ : HasFDerivAt (fun y ↦ f₀ (y, z.2)) L (z.1 - t • Φ z.2)) :
    deriv (fun τ ↦ kineticPullback Φ τ f₀ z) t +
      fderiv ℝ (fun y ↦ kineticPullback Φ t f₀ (y, z.2)) z.1 (Φ z.2) = 0 := by
  rw [deriv_kineticPullback_time hf₀, fderiv_kineticPullback_spatial hf₀, neg_add_cancel]

end TransportPDE

section LiouvilleInvariance

variable {E V : Type*} [AddCommGroup E] [Module ℝ E]
  [MeasurableSpace E] [MeasurableSpace V] [MeasurableAdd₂ E] [MeasurableSMul ℝ E]
  {μE : Measure E} {μV : Measure V} [SFinite μE] [SFinite μV] [μE.IsAddLeftInvariant]

/-- Phase-space Liouville theorem: for any $s$-finite translation-invariant spatial measure $\mu_E$,
any $s$-finite velocity measure $\mu_V$, and any measurable velocity map $\Phi : V \to E$, the
nonlinear free-streaming map $\Xi_{\Phi, t}$ preserves the product measure $\mu_E \otimes \mu_V$. -/
theorem measurePreserving_kineticFlow {Φ : V → E} (hΦ : Measurable Φ) (t : ℝ) :
    MeasurePreserving (kineticFlow Φ t) (μE.prod μV) (μE.prod μV) := by
  have hskew : MeasurePreserving (fun p : V × E ↦ (p.1, p.2 + t • Φ p.1))
      (μV.prod μE) (μV.prod μE) :=
    MeasurePreserving.skew_product (MeasurePreserving.id μV)
      (measurable_snd.add ((measurable_const_smul t).comp (hΦ.comp measurable_fst)))
      (Eventually.of_forall fun v ↦ map_add_right_eq_self μE (t • Φ v))
  have hcomp := (Measure.measurePreserving_swap (μ := μV) (ν := μE)).comp
    (hskew.comp (Measure.measurePreserving_swap (μ := μE) (ν := μV)))
  have heq : Prod.swap ∘ (fun p : V × E ↦ (p.1, p.2 + t • Φ p.1)) ∘ Prod.swap =
      kineticFlow Φ t := by ext ⟨x, v⟩ <;> simp
  rwa [heq] at hcomp

/-- Unconditional phase-space $L^p$ isometry $\|S_{\Phi, t} f_0\|_{L^p(\mu_E \otimes \mu_V)} =
\|f_0\|_{L^p(\mu_E \otimes \mu_V)}$ for all $p \in [0, \infty]$ and arbitrary (not necessarily
measurable) phase-space profiles $f_0 : E \times V \to F$. -/
theorem eLpNorm_kineticPullback {F : Type*} [TopologicalSpace F] [ContinuousENorm F]
    {Φ : V → E} (hΦ : Measurable Φ) (t : ℝ) (f₀ : E × V → F) (p : ℝ≥0∞) :
    eLpNorm (kineticPullback Φ t f₀) p (μE.prod μV) = eLpNorm f₀ p (μE.prod μV) := by
  rw [kineticPullback_eq_comp_kineticFlow_neg, ← coe_kineticFlowMeasurableEquiv hΦ (-t),
    ← (kineticFlowMeasurableEquiv hΦ (-t)).measurableEmbedding.eLpNorm_map_measure,
    coe_kineticFlowMeasurableEquiv, (measurePreserving_kineticFlow hΦ (-t)).map_eq]

/-- Phase-space Casimir conservation: for every profile $f_0 : E \times V \to F$ and nonnegative
functional $\eta : F \to [0, \infty]$, the lower Lebesgue integral of $\eta \circ (S_{\Phi, t} f_0)$
against $\mu_E \otimes \mu_V$ equals that of $\eta \circ f_0$. -/
theorem lintegral_comp_kineticPullback {F : Type*} {Φ : V → E} (hΦ : Measurable Φ) (t : ℝ)
    (f₀ : E × V → F) (η : F → ℝ≥0∞) :
    ∫⁻ z, η (kineticPullback Φ t f₀ z) ∂(μE.prod μV) = ∫⁻ z, η (f₀ z) ∂(μE.prod μV) := by
  have heq : (fun z ↦ η (kineticPullback Φ t f₀ z)) =
      fun z ↦ η (f₀ (kineticFlowMeasurableEquiv hΦ (-t) z)) :=
    congrArg (η ∘ ·) (kineticPullback_eq_comp_kineticFlow_neg Φ t f₀)
  have hmap := (kineticFlowMeasurableEquiv hΦ (-t)).measurableEmbedding.lintegral_map
    (μ := μE.prod μV) (f := fun w ↦ η (f₀ w))
  rw [coe_kineticFlowMeasurableEquiv, (measurePreserving_kineticFlow hΦ (-t)).map_eq] at hmap
  exact heq ▸ hmap.symm

/-- Phase-space Casimir integrability invariance: $\eta \circ (S_{\Phi, t} f_0)$ is integrable with
respect to $\mu_E \otimes \mu_V$ if and only if $\eta \circ f_0$ is. -/
@[simp]
theorem integrable_comp_kineticPullback_iff {F G : Type*} [TopologicalSpace G] [ContinuousENorm G]
    {Φ : V → E} (hΦ : Measurable Φ) (t : ℝ) (f₀ : E × V → F) (η : F → G) :
    Integrable (fun z ↦ η (kineticPullback Φ t f₀ z)) (μE.prod μV) ↔
      Integrable (fun z ↦ η (f₀ z)) (μE.prod μV) := by
  have heq : (fun z ↦ η (kineticPullback Φ t f₀ z)) = (η ∘ f₀) ∘ kineticFlow Φ (-t) :=
    congrArg (η ∘ ·) (kineticPullback_eq_comp_kineticFlow_neg Φ t f₀)
  rw [heq]
  exact (measurePreserving_kineticFlow hΦ (-t)).integrable_comp_emb
    (kineticFlowMeasurableEquiv hΦ (-t)).measurableEmbedding

/-- Phase-space Bochner Casimir conservation: for every profile $f_0 : E \times V \to F$ and
functional $\eta : F \to G$ valued in a real normed space $G$, the Bochner integral of
$\eta \circ (S_{\Phi, t} f_0)$ against $\mu_E \otimes \mu_V$ equals that of $\eta \circ f_0$. -/
theorem integral_comp_kineticPullback {F G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Φ : V → E} (hΦ : Measurable Φ) (t : ℝ) (f₀ : E × V → F) (η : F → G) :
    ∫ z, η (kineticPullback Φ t f₀ z) ∂(μE.prod μV) = ∫ z, η (f₀ z) ∂(μE.prod μV) := by
  have heq : (fun z ↦ η (kineticPullback Φ t f₀ z)) =
      fun z ↦ η (f₀ (kineticFlow Φ (-t) z)) :=
    congrArg (η ∘ ·) (kineticPullback_eq_comp_kineticFlow_neg Φ t f₀)
  exact heq ▸ (measurePreserving_kineticFlow hΦ (-t)).integral_comp
    (kineticFlowMeasurableEquiv hΦ (-t)).measurableEmbedding (η ∘ f₀)

end LiouvilleInvariance

/-! ### Section 3: Jacobian-Dispersive Nonlinear Velocity Maps -/

section JacobianDispersive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- A nonlinear velocity map $\Phi : E \to E$ on a real normed space is $\kappa$-Jacobian dispersive
on $U \subseteq E$ if $E$ is finite-dimensional over $\mathbb{R}$, $\kappa > 0$, $U$ is measurable,
$\Phi$ is injective on $U$, and at every $v \in U$, $\Phi$ is Fréchet differentiable at $v$ with
Jacobian determinant satisfying $|\det D\Phi(v)| \ge \kappa$. -/
def IsJacobianDispersiveOn (Φ : E → E) (U : Set E) (κ : ℝ) : Prop :=
  FiniteDimensional ℝ E ∧ 0 < κ ∧ MeasurableSet U ∧ Set.InjOn Φ U ∧
    (∀ v ∈ U, DifferentiableAt ℝ Φ v) ∧ ∀ v ∈ U, κ ≤ |(fderiv ℝ Φ v : E →ₗ[ℝ] E).det|

/-- Definitional equality for `IsJacobianDispersiveOn`. -/
theorem isJacobianDispersiveOn_def (Φ : E → E) (U : Set E) (κ : ℝ) :
    IsJacobianDispersiveOn Φ U κ =
      (FiniteDimensional ℝ E ∧ 0 < κ ∧ MeasurableSet U ∧ Set.InjOn Φ U ∧
        (∀ v ∈ U, DifferentiableAt ℝ Φ v) ∧ ∀ v ∈ U, κ ≤ |(fderiv ℝ Φ v : E →ₗ[ℝ] E).det|) := rfl

/-- Characterization of `IsJacobianDispersiveOn` in terms of finite-dimensionality of $E$,
positivity of $\kappa$, measurability of $U$, injectivity on $U$, Fréchet differentiability on $U$,
and the uniform Jacobian determinant lower bound $|\det D\Phi(v)| \ge \kappa$. -/
@[grind =]
theorem isJacobianDispersiveOn_iff {Φ : E → E} {U : Set E} {κ : ℝ} :
    IsJacobianDispersiveOn Φ U κ ↔
      FiniteDimensional ℝ E ∧ 0 < κ ∧ MeasurableSet U ∧ Set.InjOn Φ U ∧
        (∀ v ∈ U, DifferentiableAt ℝ Φ v) ∧ ∀ v ∈ U, κ ≤ |(fderiv ℝ Φ v : E →ₗ[ℝ] E).det| :=
  Iff.rfl

/-- Jacobian dispersiveness entails finite-dimensionality of the ambient real normed space $E$. -/
theorem IsJacobianDispersiveOn.finiteDimensional {Φ : E → E} {U : Set E} {κ : ℝ}
    (h : IsJacobianDispersiveOn Φ U κ) : FiniteDimensional ℝ E := h.1

/-- Jacobian dispersiveness entails a strictly positive dispersion constant $0 < \kappa$. -/
theorem IsJacobianDispersiveOn.kappa_pos {Φ : E → E} {U : Set E} {κ : ℝ}
    (h : IsJacobianDispersiveOn Φ U κ) : 0 < κ := h.2.1

/-- The domain $U$ of a Jacobian-dispersive velocity map is measurable. -/
theorem IsJacobianDispersiveOn.measurableSet {Φ : E → E} {U : Set E} {κ : ℝ}
    (h : IsJacobianDispersiveOn Φ U κ) : MeasurableSet U := h.2.2.1

/-- A Jacobian-dispersive velocity map is injective on its domain $U$. -/
theorem IsJacobianDispersiveOn.injOn {Φ : E → E} {U : Set E} {κ : ℝ}
    (h : IsJacobianDispersiveOn Φ U κ) : Set.InjOn Φ U := h.2.2.2.1

/-- A Jacobian-dispersive velocity map is Fréchet differentiable at every point $v \in U$. -/
theorem IsJacobianDispersiveOn.differentiableAt {Φ : E → E} {U : Set E} {κ : ℝ}
    (h : IsJacobianDispersiveOn Φ U κ) {v : E} (hv : v ∈ U) : DifferentiableAt ℝ Φ v :=
  h.2.2.2.2.1 v hv

/-- A Jacobian-dispersive velocity map has Fréchet derivative `fderiv ℝ Φ v` within $U$ at
every $v \in U$. -/
theorem IsJacobianDispersiveOn.hasFDerivWithinAt {Φ : E → E} {U : Set E} {κ : ℝ}
    (h : IsJacobianDispersiveOn Φ U κ) {v : E} (hv : v ∈ U) :
    HasFDerivWithinAt Φ (fderiv ℝ Φ v) U v :=
  (h.differentiableAt hv).hasFDerivAt.hasFDerivWithinAt

/-- Uniform Jacobian determinant lower bound $\kappa \le |\det D\Phi(v)|$ at every
$v \in U$. -/
theorem IsJacobianDispersiveOn.le_abs_det {Φ : E → E} {U : Set E} {κ : ℝ}
    (h : IsJacobianDispersiveOn Φ U κ) {v : E} (hv : v ∈ U) :
    κ ≤ |(fderiv ℝ Φ v : E →ₗ[ℝ] E).det| := h.2.2.2.2.2 v hv

/-- Restriction and constant-lowering monotonicity: if $\Phi$ is $\kappa$-Jacobian dispersive on
$U$, then $\Phi$ is $\kappa'$-Jacobian dispersive on every measurable subset $U' \subseteq U$ for
every $\kappa' \in (0, \kappa]$. -/
theorem IsJacobianDispersiveOn.mono {Φ : E → E} {U U' : Set E} {κ κ' : ℝ}
    (h : IsJacobianDispersiveOn Φ U κ) (hU' : MeasurableSet U') (hsub : U' ⊆ U)
    (hκ' : 0 < κ') (hle : κ' ≤ κ) : IsJacobianDispersiveOn Φ U' κ' :=
  ⟨h.finiteDimensional, hκ', hU', h.injOn.mono hsub, fun _ hv ↦ h.differentiableAt (hsub hv),
    fun _ hv ↦ hle.trans (h.le_abs_det (hsub hv))⟩

/-- Velocity-shift invariance: adding a constant drift $v_0 \in E$ preserves $\kappa$-Jacobian
dispersiveness on $U$. -/
theorem IsJacobianDispersiveOn.add_const {Φ : E → E} {U : Set E} {κ : ℝ}
    (h : IsJacobianDispersiveOn Φ U κ) (v₀ : E) :
    IsJacobianDispersiveOn (fun v ↦ Φ v + v₀) U κ := by
  refine ⟨h.finiteDimensional, h.kappa_pos, h.measurableSet, fun v₁ hv₁ v₂ hv₂ heq ↦
    h.injOn hv₁ hv₂ (add_right_cancel heq), fun _ hv ↦ (h.differentiableAt hv).add_const v₀,
    fun v hv ↦ ?_⟩
  have hfderiv : fderiv ℝ (fun u ↦ Φ u + v₀) v = fderiv ℝ Φ v := by simp
  rw [hfderiv]; exact h.le_abs_det hv

/-- Nonzero scalar homogeneity: if $\Phi$ is $\kappa$-Jacobian dispersive on $U$ and $c \neq 0$,
then $v \mapsto c \Phi(v)$ is $(|c|^{\dim_{\mathbb{R}} E} \kappa)$-Jacobian dispersive on $U$. -/
theorem IsJacobianDispersiveOn.const_smul {Φ : E → E} {U : Set E} {κ : ℝ}
    (h : IsJacobianDispersiveOn Φ U κ) {c : ℝ} (hc : c ≠ 0) :
    IsJacobianDispersiveOn (fun v ↦ c • Φ v) U (|c| ^ Module.finrank ℝ E * κ) := by
  have hc_pos : 0 < |c| ^ Module.finrank ℝ E := pow_pos (abs_pos.mpr hc) _
  refine ⟨h.finiteDimensional, mul_pos hc_pos h.kappa_pos, h.measurableSet,
    fun v₁ hv₁ v₂ hv₂ heq ↦ h.injOn hv₁ hv₂ (smul_right_injective E hc heq),
    fun _ hv ↦ (h.differentiableAt hv).const_smul c, fun v hv ↦ ?_⟩
  have hfderiv : fderiv ℝ (fun u ↦ c • Φ u) v = c • fderiv ℝ Φ v :=
    ((h.differentiableAt hv).hasFDerivAt.const_smul c).fderiv
  rw [hfderiv, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (h.le_abs_det hv) hc_pos.le

/-- Classical Newtonian velocity dispersion: on a finite-dimensional real normed space $E$, the
identity map $v \mapsto v$ is $1$-Jacobian dispersive on every measurable set $U \subseteq E$. -/
theorem isJacobianDispersiveOn_id [FiniteDimensional ℝ E] {U : Set E} (hU : MeasurableSet U) :
    IsJacobianDispersiveOn (fun v : E ↦ v) U 1 := by
  refine ⟨inferInstance, zero_lt_one, hU, Function.injective_id.injOn,
    fun _ _ ↦ differentiableAt_id, fun _ _ ↦ ?_⟩
  simp

end JacobianDispersive

/-! ### Section 4: Strong Monotonicity and Symmetric Hessian Criterion for Jacobian Dispersion -/

section StrongMonotonicityCriterion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cauchy--Schwarz Lipschitz lower bound from strong monotonicity: if
$\langle \Phi(v_1) - \Phi(v_2), v_1 - v_2 \rangle \ge \lambda \|v_1 - v_2\|^2$ on $U$, then
$\|\Phi(v_1) - \Phi(v_2)\| \ge \lambda \|v_1 - v_2\|$ for all $v_1, v_2 \in U$. -/
theorem norm_sub_ge_of_inner_sub_ge {U : Set E} {Φ : E → E} {lam : ℝ}
    (hmon : ∀ v₁ ∈ U, ∀ v₂ ∈ U, lam * ‖v₁ - v₂‖ ^ 2 ≤ ⟪Φ v₁ - Φ v₂, v₁ - v₂⟫)
    {v₁ v₂ : E} (hv₁ : v₁ ∈ U) (hv₂ : v₂ ∈ U) :
    lam * ‖v₁ - v₂‖ ≤ ‖Φ v₁ - Φ v₂‖ := by
  by_cases hne : v₁ = v₂
  · simp [hne]
  · have hpos : 0 < ‖v₁ - v₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hmul : (lam * ‖v₁ - v₂‖) * ‖v₁ - v₂‖ ≤ ‖Φ v₁ - Φ v₂‖ * ‖v₁ - v₂‖ := by
      calc (lam * ‖v₁ - v₂‖) * ‖v₁ - v₂‖ = lam * ‖v₁ - v₂‖ ^ 2 := by ring
        _ ≤ ⟪Φ v₁ - Φ v₂, v₁ - v₂⟫ := hmon v₁ hv₁ v₂ hv₂
        _ ≤ ‖Φ v₁ - Φ v₂‖ * ‖v₁ - v₂‖ := real_inner_le_norm (Φ v₁ - Φ v₂) (v₁ - v₂)
    exact le_of_mul_le_mul_right hmul hpos

/-- Any strictly monotone map ($\lambda > 0$) on $U \subseteq E$ is injective on $U$. -/
theorem injOn_of_inner_sub_ge {U : Set E} {Φ : E → E} {lam : ℝ} (hlam : 0 < lam)
    (hmon : ∀ v₁ ∈ U, ∀ v₂ ∈ U, lam * ‖v₁ - v₂‖ ^ 2 ≤ ⟪Φ v₁ - Φ v₂, v₁ - v₂⟫) :
    Set.InjOn Φ U := by
  intro v₁ hv₁ v₂ hv₂ heq
  have hle := norm_sub_ge_of_inner_sub_ge hmon hv₁ hv₂
  rw [heq, sub_self, norm_zero] at hle
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hle hlam) (norm_nonneg _)))

/-- Automatic quadratic-form coercivity of the Fréchet derivative on open sets: if $U \subseteq E$
is open and $\Phi$ satisfies $\langle \Phi(v_1) - \Phi(v_2), v_1 - v_2 \rangle \ge
\lambda \|v_1 - v_2\|^2$ on $U$, then at every $v \in U$ where $\Phi$ is differentiable,
$\langle D\Phi(v) w, w \rangle \ge \lambda \|w\|^2$ for all $w \in E$. -/
theorem inner_fderiv_self_ge_of_isOpen {U : Set E} (hU : IsOpen U) {Φ : E → E} {lam : ℝ}
    (hmon : ∀ v₁ ∈ U, ∀ v₂ ∈ U, lam * ‖v₁ - v₂‖ ^ 2 ≤ ⟪Φ v₁ - Φ v₂, v₁ - v₂⟫)
    {v : E} (hv : v ∈ U) (hdiff : DifferentiableAt ℝ Φ v) (w : E) :
    lam * ‖w‖ ^ 2 ≤ ⟪fderiv ℝ Φ v w, w⟫ := by
  have hlin : HasDerivAt (fun h : ℝ ↦ v + h • w) w 0 := by
    simpa [Pi.add_def] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
  have hcomp : HasDerivAt (fun h : ℝ ↦ Φ (v + h • w)) (fderiv ℝ Φ v w) 0 := by
    have hf : HasFDerivAt Φ (fderiv ℝ Φ v) (v + (0 : ℝ) • w) := by simpa using hdiff.hasFDerivAt
    simpa [Function.comp_def] using hf.comp_hasDerivAt 0 hlin
  have hinner : HasDerivAt (fun h : ℝ ↦ ⟪Φ (v + h • w), w⟫) ⟪fderiv ℝ Φ v w, w⟫ 0 := by
    simpa using hcomp.inner ℝ (hasDerivAt_const (0 : ℝ) w)
  have hslope : Tendsto (fun h : ℝ ↦ h⁻¹ * (⟪Φ (v + h • w), w⟫ - ⟪Φ v, w⟫))
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪fderiv ℝ Φ v w, w⟫) := by
    simpa [slope_def_field, div_eq_inv_mul] using hinner.tendsto_slope_zero_right
  have hmem : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), v + h • w ∈ U := by
    have hcont : Continuous (fun h : ℝ ↦ v + h • w) := by fun_prop
    exact nhdsWithin_le_nhds
      (hcont.continuousAt.preimage_mem_nhds (hU.mem_nhds (by simpa using hv)))
  refine ge_of_tendsto hslope ?_
  filter_upwards [self_mem_nhdsWithin, hmem] with h (hh : 0 < h) hvh
  have hm := hmon (v + h • w) hvh v hv
  rw [show v + h • w - v = h • w by abel, norm_smul, Real.norm_of_nonneg hh.le, mul_pow,
    real_inner_smul_right, inner_sub_left] at hm
  refine le_of_mul_le_mul_right ?_ (sq_pos_of_pos hh)
  calc (lam * ‖w‖ ^ 2) * h ^ 2 = lam * (h ^ 2 * ‖w‖ ^ 2) := by ring
    _ ≤ h * (⟪Φ (v + h • w), w⟫ - ⟪Φ v, w⟫) := hm
    _ = (h⁻¹ * (⟪Φ (v + h • w), w⟫ - ⟪Φ v, w⟫)) * h ^ 2 := by field_simp

/-- Spectral eigenvalue lower bound for self-adjoint coercive operators: if $T : E \to E$ is a
symmetric linear endomorphism on a finite-dimensional real inner product space satisfying
$\langle T w, w \rangle \ge \lambda \|w\|^2$ for all $w \in E$, then every spectral eigenvalue of
$T$ is at least $\lambda$. -/
theorem eigenvalues_ge_of_isSymmetric_inner_ge [FiniteDimensional ℝ E]
    {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) {lam : ℝ}
    (hcoerc : ∀ w : E, lam * ‖w‖ ^ 2 ≤ ⟪T w, w⟫)
    {n : ℕ} (hn : Module.finrank ℝ E = n) (i : Fin n) :
    lam ≤ hT.eigenvalues hn i := by
  have hc := hcoerc (hT.eigenvectorBasis hn i)
  rw [hT.apply_eigenvectorBasis hn i, real_inner_smul_left, real_inner_self_eq_norm_sq,
    (hT.eigenvectorBasis hn).orthonormal.1 i] at hc
  simpa using hc

/-- Spectral determinant lower bound for self-adjoint coercive operators: if $T : E \to E$ is a
symmetric linear endomorphism on a finite-dimensional real inner product space satisfying
$\langle T w, w \rangle \ge \lambda \|w\|^2$ for all $w \in E$ with $\lambda \ge 0$, then
$\det T \ge \lambda^{\dim_{\mathbb{R}} E}$. -/
theorem det_ge_pow_of_isSymmetric_inner_ge [FiniteDimensional ℝ E]
    {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) {lam : ℝ} (hlam : 0 ≤ lam)
    (hcoerc : ∀ w : E, lam * ‖w‖ ^ 2 ≤ ⟪T w, w⟫) :
    lam ^ Module.finrank ℝ E ≤ T.det := by
  rw [hT.det_eq_prod_eigenvalues rfl]
  calc lam ^ Module.finrank ℝ E
      = ∏ _i ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))), lam := by simp
    _ ≤ ∏ i ∈ Finset.univ, hT.eigenvalues rfl i :=
        Finset.prod_le_prod₀ (fun _ _ ↦ hlam)
          (fun i _ ↦ eigenvalues_ge_of_isSymmetric_inner_ge hT hcoerc rfl i)

private lemma det_le_pow_of_isSymmetric_inner_le [FiniteDimensional ℝ E]
    {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) {Lam : ℝ}
    (hnonneg : ∀ w : E, 0 ≤ ⟪T w, w⟫) (hupper : ∀ w : E, ⟪T w, w⟫ ≤ Lam * ‖w‖ ^ 2) :
    T.det ≤ Lam ^ Module.finrank ℝ E := by
  rw [hT.det_eq_prod_eigenvalues rfl]
  have heig_le : ∀ i : Fin (Module.finrank ℝ E), hT.eigenvalues rfl i ≤ Lam := fun i ↦ by
    have hu := hupper (hT.eigenvectorBasis rfl i)
    rw [hT.apply_eigenvectorBasis rfl i, real_inner_smul_left, real_inner_self_eq_norm_sq,
      (hT.eigenvectorBasis rfl).orthonormal.1 i] at hu
    simpa using hu
  calc ∏ i ∈ Finset.univ, hT.eigenvalues rfl i
      ≤ ∏ _i ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))), Lam :=
        Finset.prod_le_prod₀
          (fun i _ ↦ eigenvalues_ge_of_isSymmetric_inner_ge hT (lam := 0) (by simpa using hnonneg)
            rfl i)
          (fun i _ ↦ heig_le i)
    _ = Lam ^ Module.finrank ℝ E := by simp

/-- Strong-monotonicity and symmetric coercive derivative criterion for Jacobian dispersion: if
$\Phi : E \to E$ is $\lambda$-strongly monotone on a measurable set $U$ ($\lambda > 0$) and has
symmetric $\lambda$-coercive Fréchet derivatives throughout $U$, then $\Phi$ is
$\lambda^{\dim_{\mathbb{R}} E}$-Jacobian dispersive on $U$. -/
theorem isJacobianDispersiveOn_of_strongMonotone_isSymmetric [FiniteDimensional ℝ E]
    [MeasurableSpace E] {Φ : E → E} {U : Set E} {lam : ℝ} (hlam : 0 < lam)
    (hU : MeasurableSet U)
    (hmon : ∀ v₁ ∈ U, ∀ v₂ ∈ U, lam * ‖v₁ - v₂‖ ^ 2 ≤ ⟪Φ v₁ - Φ v₂, v₁ - v₂⟫)
    (hdiff : ∀ v ∈ U, DifferentiableAt ℝ Φ v)
    (hsym : ∀ v ∈ U, (fderiv ℝ Φ v : E →ₗ[ℝ] E).IsSymmetric)
    (hcoerc : ∀ v ∈ U, ∀ w : E, lam * ‖w‖ ^ 2 ≤ ⟪fderiv ℝ Φ v w, w⟫) :
    IsJacobianDispersiveOn Φ U (lam ^ Module.finrank ℝ E) :=
  ⟨inferInstance, pow_pos hlam _, hU, injOn_of_inner_sub_ge hlam hmon, hdiff, fun v hv ↦
    (det_ge_pow_of_isSymmetric_inner_ge (hsym v hv) hlam.le (hcoerc v hv)).trans (le_abs_self _)⟩

/-- Open-set specialization of the strong-monotonicity Jacobian dispersion criterion: on an open set
$U \subseteq E$ (with Borel measurable structure), derivative coercivity follows automatically from
$\lambda$-strong monotonicity. -/
theorem isJacobianDispersiveOn_of_strongMonotone_isOpen [FiniteDimensional ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {Φ : E → E} {U : Set E} {lam : ℝ}
    (hlam : 0 < lam) (hU : IsOpen U)
    (hmon : ∀ v₁ ∈ U, ∀ v₂ ∈ U, lam * ‖v₁ - v₂‖ ^ 2 ≤ ⟪Φ v₁ - Φ v₂, v₁ - v₂⟫)
    (hdiff : ∀ v ∈ U, DifferentiableAt ℝ Φ v)
    (hsym : ∀ v ∈ U, (fderiv ℝ Φ v : E →ₗ[ℝ] E).IsSymmetric) :
    IsJacobianDispersiveOn Φ U (lam ^ Module.finrank ℝ E) :=
  isJacobianDispersiveOn_of_strongMonotone_isSymmetric hlam hU.measurableSet hmon hdiff hsym
    fun _ hv ↦ inner_fderiv_self_ge_of_isOpen hU hmon hv (hdiff _ hv)

end StrongMonotonicityCriterion

/-! ### Section 5: Relativistic Lorentz Velocity Map and Momentum-Ball Dispersion -/

section LorentzFactor

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Relativistic Lorentz factor $\gamma(v) = \sqrt{1 + \|v\|^2}$ (dimensionless relativistic
kinetic energy with rest mass and speed of light normalized to $1$). -/
noncomputable def lorentzFactor (v : E) : ℝ := Real.sqrt (1 + ‖v‖ ^ 2)

/-- Definitional equality for `lorentzFactor`. -/
theorem lorentzFactor_def (v : E) : lorentzFactor v = Real.sqrt (1 + ‖v‖ ^ 2) := rfl

/-- At zero momentum, the relativistic Lorentz factor equals $1$. -/
@[simp, grind =]
theorem lorentzFactor_zero : lorentzFactor (0 : E) = 1 := by simp [lorentzFactor]

/-- Lower bound $\gamma(v) \ge 1$ for the relativistic Lorentz factor. -/
theorem one_le_lorentzFactor (v : E) : 1 ≤ lorentzFactor v := by
  rw [lorentzFactor, Real.le_sqrt zero_le_one (by positivity)]; linarith [sq_nonneg ‖v‖]

/-- Strict positivity $\gamma(v) > 0$ of the relativistic Lorentz factor. -/
theorem lorentzFactor_pos (v : E) : 0 < lorentzFactor v :=
  zero_lt_one.trans_le (one_le_lorentzFactor v)

/-- Squared Lorentz factor identity $\gamma(v)^2 = 1 + \|v\|^2$. -/
@[simp, grind =]
theorem sq_lorentzFactor (v : E) : lorentzFactor v ^ 2 = 1 + ‖v‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

end LorentzFactor

section RelativisticVelocitySeminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Relativistic kinetic velocity map $\Phi_{\mathrm{rel}}(v) = \gamma(v)^{-1} v =
(1 + \|v\|^2)^{-1/2} v$. -/
noncomputable def relativisticVelocity (v : E) : E := (lorentzFactor v)⁻¹ • v

/-- Definitional equality for `relativisticVelocity`. -/
theorem relativisticVelocity_def (v : E) : relativisticVelocity v = (lorentzFactor v)⁻¹ • v := rfl

/-- At zero momentum, the relativistic velocity vanishes. -/
@[simp, grind =]
theorem relativisticVelocity_zero : relativisticVelocity (0 : E) = 0 := by
  simp [relativisticVelocity]

/-- Real-power representation $\Phi_{\mathrm{rel}}(v) = (1 + \|v\|^2)^{-1/2} v$. -/
theorem relativisticVelocity_eq_rpow_smul (v : E) :
    relativisticVelocity v = (1 + ‖v‖ ^ 2) ^ (-(1 / 2 : ℝ)) • v := by
  have hv : 0 ≤ 1 + ‖v‖ ^ 2 := by positivity
  rw [relativisticVelocity, lorentzFactor, Real.sqrt_eq_rpow, ← Real.rpow_neg hv]

/-- Squared-norm identity $\|\Phi_{\mathrm{rel}}(v)\|^2 = \|v\|^2 / (1 + \|v\|^2)$. -/
theorem norm_relativisticVelocity_sq (v : E) :
    ‖relativisticVelocity v‖ ^ 2 = ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2) := by
  have hpos : 0 < lorentzFactor v := lorentzFactor_pos v
  rw [relativisticVelocity, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), mul_pow,
    inv_pow, sq_lorentzFactor, inv_mul_eq_div]

/-- Exact Lorentz contraction identity $1 - \|\Phi_{\mathrm{rel}}(v)\|^2 = (1 + \|v\|^2)^{-1}$. -/
theorem one_sub_norm_relativisticVelocity_sq (v : E) :
    1 - ‖relativisticVelocity v‖ ^ 2 = (1 + ‖v‖ ^ 2)⁻¹ := by
  have hpos : (1 + ‖v‖ ^ 2) ≠ 0 := by positivity
  rw [norm_relativisticVelocity_sq]; field_simp; ring

/-- Subluminal speed bound $\|\Phi_{\mathrm{rel}}(v)\| < 1$ for every momentum $v \in E$. -/
theorem norm_relativisticVelocity_lt_one (v : E) : ‖relativisticVelocity v‖ < 1 := by
  have hsq : ‖relativisticVelocity v‖ ^ 2 < 1 ^ 2 := by
    have hdiff := one_sub_norm_relativisticVelocity_sq v
    have hinv_pos : 0 < (1 + ‖v‖ ^ 2)⁻¹ := by positivity
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 zero_le_one hsq

end RelativisticVelocitySeminormed

section RelativisticVelocityEquiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Explicit left-inverse law $(1 - \|\Phi_{\mathrm{rel}}(v)\|^2)^{-1/2} \Phi_{\mathrm{rel}}(v) = v$
recovering momentum from relativistic velocity. -/
theorem leftInverse_relativisticVelocity :
    Function.LeftInverse (fun u : E ↦ (Real.sqrt (1 - ‖u‖ ^ 2))⁻¹ • u)
      (relativisticVelocity (E := E)) := fun v ↦ by
  have hpos : 0 < lorentzFactor v := lorentzFactor_pos v
  dsimp only
  rw [one_sub_norm_relativisticVelocity_sq, ← sq_lorentzFactor, Real.sqrt_inv,
    Real.sqrt_sq hpos.le, inv_inv, relativisticVelocity, smul_smul, mul_inv_cancel₀ hpos.ne',
    one_smul]

/-- Global injectivity of the relativistic velocity map $\Phi_{\mathrm{rel}} : E \to E$. -/
theorem injective_relativisticVelocity : Function.Injective (relativisticVelocity (E := E)) :=
  leftInverse_relativisticVelocity.injective

/-- Explicit bijection $\Phi_{\mathrm{rel}} : E \simeq B(0, 1)$ between momentum space $E$ and the
open unit velocity ball $B(0, 1) \subseteq E$, with inverse $u \mapsto (1 - \|u\|^2)^{-1/2} u$. -/
noncomputable def relativisticVelocityEquivBall : E ≃ Metric.ball (0 : E) 1 where
  toFun v := ⟨relativisticVelocity v, by simpa using norm_relativisticVelocity_lt_one v⟩
  invFun u := (Real.sqrt (1 - ‖(u : E)‖ ^ 2))⁻¹ • (u : E)
  left_inv v := leftInverse_relativisticVelocity v
  right_inv := fun ⟨u, hu⟩ ↦ by
    ext
    have hu_norm : ‖u‖ < 1 := by simpa using hu
    have hsub_pos : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
    have hsqrt_pos : 0 < Real.sqrt (1 - ‖u‖ ^ 2) := Real.sqrt_pos.mpr hsub_pos
    have hnorm_inv : 1 + ‖(Real.sqrt (1 - ‖u‖ ^ 2))⁻¹ • u‖ ^ 2 = (1 - ‖u‖ ^ 2)⁻¹ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le), mul_pow, inv_pow,
        Real.sq_sqrt hsub_pos.le]
      field_simp [hsub_pos.ne']; ring
    simp only [relativisticVelocity, lorentzFactor, hnorm_inv, Real.sqrt_inv, inv_inv, smul_smul]
    rw [mul_inv_cancel₀ hsqrt_pos.ne', one_smul]

/-- Underlying vector evaluation of the bundled bijection `relativisticVelocityEquivBall`. -/
@[simp, grind =]
theorem relativisticVelocityEquivBall_apply (v : E) :
    (relativisticVelocityEquivBall v : E) = relativisticVelocity v := rfl

/-- Explicit evaluation formula $u \mapsto (1 - \|u\|^2)^{-1/2} u$ for the inverse of
`relativisticVelocityEquivBall`. -/
@[simp, grind =]
theorem relativisticVelocityEquivBall_symm_apply (u : Metric.ball (0 : E) 1) :
    relativisticVelocityEquivBall.symm u = (Real.sqrt (1 - ‖(u : E)‖ ^ 2))⁻¹ • (u : E) := rfl

end RelativisticVelocityEquiv

section RelativisticDispersionAndSaturation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact Fréchet derivative of the relativistic velocity map $\Phi_{\mathrm{rel}}$ at $v \in E$:
$D\Phi_{\mathrm{rel}}(v)[w] = (1 + \|v\|^2)^{-1/2} w -
(1 + \|v\|^2)^{-3/2} \langle v, w \rangle v$. -/
theorem hasFDerivAt_relativisticVelocity (v : E) :
    HasFDerivAt relativisticVelocity
      ((1 + ‖v‖ ^ 2) ^ (-(1 / 2 : ℝ)) • ContinuousLinearMap.id ℝ E -
        (1 + ‖v‖ ^ 2) ^ (-(3 / 2 : ℝ)) • (innerSL ℝ v).smulRight v) v := by
  have hrpow := (TauCeti.hasStrictFDerivAt_one_add_norm_sq_rpow (-(1 / 2 : ℝ)) v).hasFDerivAt
  rw [show (relativisticVelocity : E → E) = fun u ↦ (1 + ‖u‖ ^ 2) ^ (-(1 / 2 : ℝ)) • u from
    funext relativisticVelocity_eq_rpow_smul]
  refine (hrpow.smul (hasFDerivAt_id v)).congr_fderiv ?_
  ext w
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, id_eq, smul_eq_mul, smul_smul]
  rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]
  have hcoeff : (1 + ‖v‖ ^ 2) ^ (-(3 / 2 : ℝ)) * (2 * -(1 / 2 : ℝ)) * ⟪v, w⟫ =
      -((1 + ‖v‖ ^ 2) ^ (-(3 / 2 : ℝ)) * ⟪v, w⟫) := by ring
  rw [hcoeff, neg_smul, sub_eq_add_neg]

/-- Global differentiability of the relativistic velocity map $\Phi_{\mathrm{rel}} : E \to E$. -/
theorem differentiable_relativisticVelocity : Differentiable ℝ (relativisticVelocity (E := E)) :=
  fun v ↦ (hasFDerivAt_relativisticVelocity v).differentiableAt

/-- Explicit pointwise formula for $D\Phi_{\mathrm{rel}}(v)[w]$. -/
theorem fderiv_relativisticVelocity_apply (v w : E) :
    fderiv ℝ relativisticVelocity v w =
      (1 + ‖v‖ ^ 2) ^ (-(1 / 2 : ℝ)) • w -
        ((1 + ‖v‖ ^ 2) ^ (-(3 / 2 : ℝ)) * ⟪v, w⟫) • v := by
  rw [(hasFDerivAt_relativisticVelocity v).fderiv]
  simp [ContinuousLinearMap.smulRight_apply, smul_smul]

/-- Self-adjointness of the Fréchet derivative $D\Phi_{\mathrm{rel}}(v)$ on $E$. -/
theorem isSymmetric_fderiv_relativisticVelocity (v : E) :
    (fderiv ℝ relativisticVelocity v : E →ₗ[ℝ] E).IsSymmetric := by
  intro w₁ w₂
  change ⟪fderiv ℝ relativisticVelocity v w₁, w₂⟫ = ⟪w₁, fderiv ℝ relativisticVelocity v w₂⟫
  rw [fderiv_relativisticVelocity_apply, fderiv_relativisticVelocity_apply,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_comm w₁ v]
  ring

private lemma inner_fderiv_relativisticVelocity_self_eq (v w : E) :
    ⟪fderiv ℝ relativisticVelocity v w, w⟫ =
      (1 + ‖v‖ ^ 2) ^ (-(3 / 2 : ℝ)) * ((1 + ‖v‖ ^ 2) * ‖w‖ ^ 2 - ⟪v, w⟫ ^ 2) := by
  have hpos : 0 < 1 + ‖v‖ ^ 2 := by positivity
  have hrpow : (1 + ‖v‖ ^ 2) ^ (-(1 / 2 : ℝ)) =
      (1 + ‖v‖ ^ 2) ^ (-(3 / 2 : ℝ)) * (1 + ‖v‖ ^ 2) := by
    rw [← Real.rpow_add_one hpos.ne']; norm_num
  rw [fderiv_relativisticVelocity_apply, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, hrpow]
  ring

/-- Sharp lower quadratic-form bound $(1 + \|v\|^2)^{-3/2} \|w\|^2 \le
\langle D\Phi_{\mathrm{rel}}(v)[w], w \rangle$ reflecting longitudinal Lorentz contraction. -/
theorem inner_fderiv_relativisticVelocity_self_ge (v w : E) :
    (1 + ‖v‖ ^ 2) ^ (-(3 / 2 : ℝ)) * ‖w‖ ^ 2 ≤ ⟪fderiv ℝ relativisticVelocity v w, w⟫ := by
  rw [inner_fderiv_relativisticVelocity_self_eq]
  have hcs : ⟪v, w⟫ ^ 2 ≤ ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
    simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v w) 2
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Sharp upper quadratic-form bound $\langle D\Phi_{\mathrm{rel}}(v)[w], w \rangle \le
(1 + \|v\|^2)^{-1/2} \|w\|^2$ reflecting transverse Lorentz dispersion. -/
theorem inner_fderiv_relativisticVelocity_self_le (v w : E) :
    ⟪fderiv ℝ relativisticVelocity v w, w⟫ ≤ (1 + ‖v‖ ^ 2) ^ (-(1 / 2 : ℝ)) * ‖w‖ ^ 2 := by
  have hpos : 0 < 1 + ‖v‖ ^ 2 := by positivity
  have hrpow : (1 + ‖v‖ ^ 2) ^ (-(1 / 2 : ℝ)) =
      (1 + ‖v‖ ^ 2) ^ (-(3 / 2 : ℝ)) * (1 + ‖v‖ ^ 2) := by
    rw [← Real.rpow_add_one hpos.ne']; norm_num
  rw [inner_fderiv_relativisticVelocity_self_eq, hrpow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (by positivity)

/-- Uniform Jacobian dispersiveness of $\Phi_{\mathrm{rel}}$ on bounded closed momentum balls: for
every $R \ge 0$, $\Phi_{\mathrm{rel}}$ is $((1 + R^2)^{-3/2})^{\dim_{\mathbb{R}} E}$-Jacobian
dispersive on $\overline{B}(0, R) \subseteq E$. -/
theorem isJacobianDispersiveOn_relativisticVelocity_closedBall [FiniteDimensional ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {R : ℝ} (hR : 0 ≤ R) :
    IsJacobianDispersiveOn (relativisticVelocity (E := E)) (Metric.closedBall 0 R)
      (((1 + R ^ 2) ^ (-(3 / 2 : ℝ))) ^ Module.finrank ℝ E) := by
  have hbase_pos : 0 < (1 + R ^ 2) ^ (-(3 / 2 : ℝ)) := by positivity
  refine ⟨inferInstance, pow_pos hbase_pos _, measurableSet_closedBall,
    injective_relativisticVelocity.injOn, fun v _ ↦ differentiable_relativisticVelocity v,
    fun v hv ↦ ?_⟩
  have hvR : ‖v‖ ≤ R := by simpa using hv
  have hv_le : 1 + ‖v‖ ^ 2 ≤ 1 + R ^ 2 := by nlinarith [norm_nonneg v, hR]
  have hrpow_le : (1 + R ^ 2) ^ (-(3 / 2 : ℝ)) ≤ (1 + ‖v‖ ^ 2) ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hv_le (by norm_num)
  have hcoerc : ∀ w : E, (1 + R ^ 2) ^ (-(3 / 2 : ℝ)) * ‖w‖ ^ 2 ≤
      ⟪fderiv ℝ relativisticVelocity v w, w⟫ := fun w ↦
    (mul_le_mul_of_nonneg_right hrpow_le (sq_nonneg ‖w‖)).trans
      (inner_fderiv_relativisticVelocity_self_ge v w)
  exact (det_ge_pow_of_isSymmetric_inner_ge (isSymmetric_fderiv_relativisticVelocity v)
    hbase_pos.le hcoerc).trans (le_abs_self _)

/-- Strict positivity of the relativistic velocity Jacobian determinant at every momentum
$v \in E$. -/
theorem det_fderiv_relativisticVelocity_pos [FiniteDimensional ℝ E] (v : E) :
    0 < (fderiv ℝ relativisticVelocity v : E →ₗ[ℝ] E).det := by
  have hpos : 0 < ((1 + ‖v‖ ^ 2) ^ (-(3 / 2 : ℝ))) ^ Module.finrank ℝ E := by positivity
  exact hpos.trans_le (det_ge_pow_of_isSymmetric_inner_ge
    (isSymmetric_fderiv_relativisticVelocity v) (by positivity)
    (inner_fderiv_relativisticVelocity_self_ge v))

/-- High-momentum Lorentz saturation upper bound: at every $v \in E$,
$\det D\Phi_{\mathrm{rel}}(v) \le ((1 + \|v\|^2)^{-1/2})^{\dim_{\mathbb{R}} E}$. -/
theorem det_fderiv_relativisticVelocity_le [FiniteDimensional ℝ E] (v : E) :
    (fderiv ℝ relativisticVelocity v : E →ₗ[ℝ] E).det ≤
      ((1 + ‖v‖ ^ 2) ^ (-(1 / 2 : ℝ))) ^ Module.finrank ℝ E := by
  refine det_le_pow_of_isSymmetric_inner_le (isSymmetric_fderiv_relativisticVelocity v)
    (fun w ↦ ?_) (inner_fderiv_relativisticVelocity_self_le v)
  exact (mul_nonneg (by positivity) (sq_nonneg ‖w‖)).trans
    (inner_fderiv_relativisticVelocity_self_ge v w)

/-- Global non-dispersiveness of $\Phi_{\mathrm{rel}}$ on nontrivial momentum spaces: when
$\dim_{\mathbb{R}} E \ge 1$, relativistic velocity saturation at high momentum rules out uniform
$\kappa$-Jacobian dispersiveness on $U = E$ for every $\kappa > 0$. -/
theorem not_isJacobianDispersiveOn_relativisticVelocity_univ [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] (κ : ℝ) :
    ¬ IsJacobianDispersiveOn (relativisticVelocity (E := E)) Set.univ κ := by
  intro hdisp
  have hκ : 0 < κ := hdisp.kappa_pos
  have hd_pos : 0 < Module.finrank ℝ E := Module.finrank_pos
  obtain ⟨e₀, he₀⟩ := exists_norm_eq (E := E) zero_le_one
  let r : ℝ := max 1 (κ⁻¹ + 1)
  have hr_one : 1 ≤ r := le_max_left _ _
  have hr_pos : 0 < r := zero_lt_one.trans_le hr_one
  have hr_gt : κ⁻¹ < r := by linarith [le_max_right 1 (κ⁻¹ + 1)]
  let v : E := r • e₀
  have hv_norm : ‖v‖ = r := by simp [v, norm_smul, Real.norm_of_nonneg hr_pos.le, he₀]
  have hle_abs : κ ≤ |(fderiv ℝ relativisticVelocity v : E →ₗ[ℝ] E).det| :=
    hdisp.le_abs_det (mem_univ v)
  rw [abs_of_pos (det_fderiv_relativisticVelocity_pos v)] at hle_abs
  have hbase_lt : (1 + ‖v‖ ^ 2) ^ (-(1 / 2 : ℝ)) < r⁻¹ := by
    have hlt_sq : r ^ 2 < 1 + ‖v‖ ^ 2 := by rw [hv_norm]; linarith
    have hrpow_r : (r ^ 2) ^ (-(1 / 2 : ℝ)) = r⁻¹ := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr_pos.le]; norm_num; exact Real.rpow_neg_one r
    exact hrpow_r ▸ Real.rpow_lt_rpow_of_neg (sq_pos_of_pos hr_pos) hlt_sq (by norm_num)
  have hpow_lt : ((1 + ‖v‖ ^ 2) ^ (-(1 / 2 : ℝ))) ^ Module.finrank ℝ E <
      (r⁻¹) ^ Module.finrank ℝ E := pow_lt_pow_left₀ hbase_lt (by positivity) hd_pos.ne'
  have hpow_le : (r⁻¹) ^ Module.finrank ℝ E ≤ r⁻¹ :=
    pow_le_of_le_one (inv_nonneg.mpr hr_pos.le) (inv_le_one_of_one_le₀ hr_one) hd_pos.ne'
  exact not_lt_of_ge hle_abs ((det_fderiv_relativisticVelocity_le v).trans_lt
    (hpow_lt.trans (hpow_le.trans_lt ((inv_lt_comm₀ hr_pos hκ).mpr hr_gt))))

/-- Degenerate-velocity obstruction: on any nontrivial normed space, a constant velocity map
$v \mapsto v_0$ is never $\kappa$-Jacobian dispersive on a positive-radius closed ball
$\overline{B}(0, R)$ ($R > 0$). -/
theorem not_isJacobianDispersiveOn_const_closedBall {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Nontrivial F] [MeasurableSpace F]
    (v₀ : F) {R : ℝ} (hR : 0 < R) (κ : ℝ) :
    ¬ IsJacobianDispersiveOn (fun _ : F ↦ v₀) (Metric.closedBall 0 R) κ := by
  intro hdisp
  obtain ⟨u, hu⟩ := exists_ne (0 : F)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let w : F := (R / ‖u‖) • u
  have hw_mem : w ∈ Metric.closedBall (0 : F) R := by
    simp [w, norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hu_pos.le),
      div_mul_cancel₀ _ hu_pos.ne']
  have hw_ne : w ≠ 0 := smul_ne_zero (div_ne_zero hR.ne' hu_pos.ne') hu
  exact hw_ne (hdisp.injOn hw_mem (Metric.mem_closedBall_self hR.le) rfl)

/-- Non-vacuity witness: on any finite-dimensional Borel real inner product space, there exists a
smooth bounded velocity map that is Jacobian dispersive on the unit ball $\overline{B}(0, 1)$. -/
theorem exists_isJacobianDispersiveOn [FiniteDimensional ℝ E] [MeasurableSpace E]
    [OpensMeasurableSpace E] :
    ∃ (Φ : E → E) (κ : ℝ), IsJacobianDispersiveOn Φ (Metric.closedBall 0 1) κ :=
  ⟨relativisticVelocity, ((1 + (1 : ℝ) ^ 2) ^ (-(3 / 2 : ℝ))) ^ Module.finrank ℝ E,
    isJacobianDispersiveOn_relativisticVelocity_closedBall zero_le_one⟩

/-- Non-tautology witness: on any nontrivial real normed space, there exists a smooth velocity map
that fails to be $\kappa$-Jacobian dispersive on $\overline{B}(0, 1)$ for every
$\kappa \in \mathbb{R}$. -/
theorem exists_not_isJacobianDispersiveOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Nontrivial F] [MeasurableSpace F] :
    ∃ Φ : F → F, ∀ κ : ℝ, ¬ IsJacobianDispersiveOn Φ (Metric.closedBall 0 1) κ :=
  ⟨fun _ ↦ 0, fun κ ↦ not_isJacobianDispersiveOn_const_closedBall 0 zero_lt_one κ⟩

end RelativisticDispersionAndSaturation

end MeasureTheory
