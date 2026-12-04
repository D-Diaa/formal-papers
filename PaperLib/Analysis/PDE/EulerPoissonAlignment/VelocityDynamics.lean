module

public import PaperLib.Analysis.PDE.EulerPoissonAlignment.Defs
public import TauCeti.Analysis.Sobolev.Circle.Rotation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Sobolev.Circle.Duality

/-!
# Velocity Dynamics, Poisson Potential Gradient Bounds, and Galilean Boosts for 1D Periodic EPA

Establishes properties of spatial translations on `TauCeti.CircleSobolev`, time derivatives along
moving spatial shifts, the sharp periodic Poisson electric-field bound $|\partial_x \Phi| \le c$,
Galilean boost covariance for `IsEPASolutionOn` (shifting initial velocity by any real constant),
Lagrangian velocity evolution along characteristics, uniform a priori $L^\infty$ velocity bounds,
and total momentum conservation for symmetric kernels, all under standard Lean axioms.

## Main declarations

- `EulerPoissonAlignment.circleSobolevTranslate`: isometric spatial translation
  $a \mapsto a(\cdot - \theta)$ on `TauCeti.CircleSobolev s E`.
- `EulerPoissonAlignment.hasDerivWithinAt_rotate_comp`,
  `EulerPoissonAlignment.hasDerivWithinAt_circleSobolevTranslate_comp`: chain rule in $H^r$ for
  time-dependent rotations and translations of $H^t$-valued curves ($r + 1 \le t$).
- `EulerPoissonAlignment.eq_add_steadyStateU_of_derivative_eq`: recovery of a real velocity profile
  from its derivative and mean value.
- `EulerPoissonAlignment.abs_deriv_poissonPotential_le`: sharp $L^\infty$ estimate
  $|\partial_x \Phi(\rho)(x)| \le \mathrm{mean}(\rho)$ for nonnegative $\rho \in H^s(\mathbb{T})$.
- `EulerPoissonAlignment.IsEPASolutionOn.galileanBoost`,
  `EulerPoissonAlignment.IsGlobalEPASolution.galileanBoost`,
  `EulerPoissonAlignment.IsMaximalEPASolution.galileanBoost`: constant-velocity Galilean boost
  invariance of 1D periodic EPA solutions.
- `EulerPoissonAlignment.IsEPASolutionOn.hasDerivWithinAt_u_comp`,
  `EulerPoissonAlignment.IsEPASolutionOn.velocity_abs_le`,
  `EulerPoissonAlignment.IsEPASolutionOn.integral_rho_mul_u_eq`: characteristic momentum ODE,
  uniform $L^\infty$ velocity growth bound for nonnegative kernels, and conservation of total
  momentum for symmetric kernels.
-/

public noncomputable section

open Asymptotics MeasureTheory Set Filter Topology TauCeti
open scoped ENNReal

namespace EulerPoissonAlignment

/-! ### Spatial Translation on `CircleSobolev` and Time-Dependent Shifts -/

section SobolevTranslation

/-- Isometric spatial translation $a \mapsto (x \mapsto a(x - \theta))$ on
`TauCeti.CircleSobolev s E`, defined as `CircleSobolev.rotate (-θ)`. -/
def circleSobolevTranslate {T s : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (θ : AddCircle T) :
    CircleSobolev s E ≃ₗᵢ[ℂ] CircleSobolev s E :=
  CircleSobolev.rotate (-θ)

/-- Fourier coefficients of `circleSobolevTranslate θ a`. -/
@[simp, grind =]
theorem coeff_circleSobolevTranslate {T s : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (θ : AddCircle T) (a : CircleSobolev s E) (n : ℤ) :
    (circleSobolevTranslate θ a).coeff n = fourier n (-θ) • a.coeff n :=
  CircleSobolev.coeff_rotate (-θ) a n

/-- Translation by `0` is the identity on `CircleSobolev s E`. -/
@[simp]
theorem circleSobolevTranslate_zero {T s : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (a : CircleSobolev s E) :
    circleSobolevTranslate (0 : AddCircle T) a = a := by
  simp [circleSobolevTranslate]

/-- Composition law for `circleSobolevTranslate`. -/
theorem circleSobolevTranslate_add {T s : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (θ φ : AddCircle T) (a : CircleSobolev s E) :
    circleSobolevTranslate (θ + φ) a =
      circleSobolevTranslate θ (circleSobolevTranslate φ a) := by
  simp only [circleSobolevTranslate, neg_add_rev, add_comm (-φ) (-θ), CircleSobolev.rotate_add]

/-- On continuous representatives ($s > 1/2$), `circleSobolevTranslate θ a` evaluates to
$x \mapsto a(x - \theta)$. -/
@[simp, grind =]
theorem toContinuousMap_circleSobolevTranslate (T : ℝ) [Fact (0 < T)] {s : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (hs : 1 / 2 < s) (θ : AddCircle T) (a : CircleSobolev s E) (x : AddCircle T) :
    (circleSobolevTranslate θ a).toContinuousMap T hs x = a.toContinuousMap T hs (x - θ) := by
  simp only [circleSobolevTranslate, CircleSobolev.toContinuousMap_rotate, sub_eq_add_neg]

/-- Spatial translation preserves `IsRealCircleSobolev`. -/
theorem isRealCircleSobolev_circleSobolevTranslate {T s : ℝ} (θ : AddCircle T)
    {a : CircleSobolev s ℂ} (ha : IsRealCircleSobolev s a) :
    IsRealCircleSobolev s (circleSobolevTranslate θ a) := fun n ↦ by
  simp only [coeff_circleSobolevTranslate, smul_eq_mul, ha n, star_mul',
    fourier_neg, Complex.star_def]

/-- For real-valued $a \in H^s(\mathbb{T}; \mathbb{C})$ ($s > 1/2$), the real representative of
`circleSobolevTranslate θ a` at $x$ is `circleSobolevRealFun hs a (x - θ)`. -/
@[grind =]
theorem circleSobolevRealFun_circleSobolevTranslate {s : ℝ} (hs : 1 / 2 < s)
    (θ : UnitAddCircle) (a : CircleSobolev s ℂ) (x : UnitAddCircle) :
    circleSobolevRealFun hs (circleSobolevTranslate θ a) x =
      circleSobolevRealFun hs a (x - θ) := by
  simp [circleSobolevRealFun_apply]

/-- Spatial translation preserves `circleSobolevMean`. -/
@[grind =]
theorem circleSobolevMean_circleSobolevTranslate {T s : ℝ} (θ : AddCircle T)
    (a : CircleSobolev s ℂ) :
    circleSobolevMean (circleSobolevTranslate θ a) = circleSobolevMean a := by
  simp [circleSobolevMean_apply, coeff_circleSobolevTranslate]

/-- Spatial translation commutes with Sobolev inclusions. -/
@[simp]
theorem inclusion_circleSobolevTranslate {T s t : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (h : t ≤ s) (θ : AddCircle T)
    (a : CircleSobolev s E) :
    CircleSobolev.inclusion h (circleSobolevTranslate θ a) =
      circleSobolevTranslate θ (CircleSobolev.inclusion h a) :=
  CircleSobolev.inclusion_rotate h (-θ) a

/-- Spatial translation commutes with spatial differentiation. -/
@[simp]
theorem derivative_circleSobolevTranslate (T : ℝ) [Fact (0 < T)] {s t : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (h : s + 1 ≤ t)
    (θ : AddCircle T) (a : CircleSobolev t E) :
    CircleSobolev.derivative T h (circleSobolevTranslate θ a) =
      circleSobolevTranslate θ (CircleSobolev.derivative T h a) :=
  CircleSobolev.derivative_rotate h (-θ) a

/-- Spatial translation commutes with `circleConvOp ψ`. -/
@[simp]
theorem circleSobolevTranslate_circleConvOp (ψ : UnitAddCircle → ℝ) {s : ℝ}
    (θ : UnitAddCircle) (ρ : CircleSobolev s ℂ) :
    circleConvOp ψ (circleSobolevTranslate θ ρ) =
      circleSobolevTranslate θ (circleConvOp ψ ρ) := by
  ext n
  simp only [coeff_circleConvOp, coeff_circleSobolevTranslate, smul_eq_mul]
  ring

/-- Spatial translation distributes over `circleSobolevMul` ($s > 1/2$). -/
@[simp]
theorem circleSobolevTranslate_circleSobolevMul {s : ℝ} (hs : 1 / 2 < s)
    (θ : UnitAddCircle) (a b : CircleSobolev s ℂ) :
    circleSobolevMul hs (circleSobolevTranslate θ a) (circleSobolevTranslate θ b) =
      circleSobolevTranslate θ (circleSobolevMul hs a b) :=
  CircleSobolev.toContinuousMap_injective 1 hs (ContinuousMap.ext fun x ↦ by simp)

/-- Spatial translation commutes with `poissonPotential`. -/
@[simp]
theorem circleSobolevTranslate_poissonPotential {s : ℝ} (θ : UnitAddCircle)
    (ρ : CircleSobolev s ℂ) :
    poissonPotential (circleSobolevTranslate θ ρ) =
      circleSobolevTranslate θ (poissonPotential ρ) := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [coeff_poissonPotential, hn, ↓reduceIte, coeff_circleSobolevTranslate, smul_eq_mul]
    ring

/-- Time-derivative chain rule in $H^r$ for $\tau \mapsto \mathrm{rotate}(\varphi(\tau))\,
(\mathrm{inclusion}\,f(\tau))$ when $r + 1 \le t$, `inclusion ∘ f` has derivative `f'` in $H^r$
within $I$, and $\varphi$ has derivative $\varphi'$ within $I$. -/
theorem hasDerivWithinAt_rotate_comp {T : ℝ} [Fact (0 < T)] {r t : ℝ} (h : r + 1 ≤ t)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℝ → CircleSobolev t E} {f' : CircleSobolev r E}
    {φ : ℝ → ℝ} {φ' : ℝ} {I : Set ℝ} {τ₀ : ℝ}
    (hf : HasDerivWithinAt (fun τ ↦ CircleSobolev.inclusion (by linarith : r ≤ t) (f τ)) f' I τ₀)
    (hφ : HasDerivWithinAt φ φ' I τ₀) :
    HasDerivWithinAt
      (fun τ ↦ CircleSobolev.rotate (φ τ : AddCircle T)
        (CircleSobolev.inclusion (by linarith : r ≤ t) (f τ)))
      (CircleSobolev.rotate (φ τ₀ : AddCircle T) f' +
        φ' • CircleSobolev.rotate (φ τ₀ : AddCircle T) (CircleSobolev.derivative T h (f τ₀)))
      I τ₀ := by
  have h1 : HasDerivWithinAt
      (fun τ ↦ CircleSobolev.rotate (φ τ : AddCircle T)
        (CircleSobolev.inclusion (by linarith : r ≤ t) (f τ₀)))
      (φ' • CircleSobolev.rotate (φ τ₀ : AddCircle T) (CircleSobolev.derivative T h (f τ₀)))
      I τ₀ :=
    (CircleSobolev.hasDerivAt_rotate h (f τ₀) (φ τ₀)).scomp_hasDerivWithinAt τ₀ hφ
  have h2 : HasDerivWithinAt
      (fun τ ↦ CircleSobolev.rotate (φ τ : AddCircle T)
        (CircleSobolev.inclusion (by linarith : r ≤ t) (f τ) -
          CircleSobolev.inclusion (by linarith : r ≤ t) (f τ₀)))
      (CircleSobolev.rotate (φ τ₀ : AddCircle T) f') I τ₀ := by
    rw [hasDerivWithinAt_iff_isLittleO]
    have hrem1 : (fun τ ↦ CircleSobolev.rotate (φ τ : AddCircle T)
        (CircleSobolev.inclusion (by linarith : r ≤ t) (f τ) -
          CircleSobolev.inclusion (by linarith : r ≤ t) (f τ₀) - (τ - τ₀) • f')) =o[𝓝[I] τ₀]
        fun τ ↦ τ - τ₀ := by
      have hhf := (hasDerivWithinAt_iff_isLittleO.mp hf).bound
      rw [isLittleO_iff]
      intro c hc
      filter_upwards [hhf hc] with τ hτ
      have hnorm : ‖CircleSobolev.rotate (φ τ : AddCircle T)
          (CircleSobolev.inclusion (by linarith : r ≤ t) (f τ) -
            CircleSobolev.inclusion (by linarith : r ≤ t) (f τ₀) - (τ - τ₀) • f')‖ =
          ‖CircleSobolev.inclusion (by linarith : r ≤ t) (f τ) -
            CircleSobolev.inclusion (by linarith : r ≤ t) (f τ₀) - (τ - τ₀) • f'‖ :=
        (CircleSobolev.rotate (φ τ : AddCircle T)).norm_map _
      rw [hnorm]
      exact hτ
    have hcont : ContinuousWithinAt
        (fun τ ↦ CircleSobolev.rotate (φ τ : AddCircle T) f' -
          CircleSobolev.rotate (φ τ₀ : AddCircle T) f') I τ₀ :=
      ((CircleSobolev.continuous_rotate_apply f').comp
        (AddCircle.continuous_mk' T)).continuousAt.comp_continuousWithinAt
          hφ.continuousWithinAt |>.sub continuousWithinAt_const
    have hrem2 : (fun τ ↦ (τ - τ₀) • (CircleSobolev.rotate (φ τ : AddCircle T) f' -
        CircleSobolev.rotate (φ τ₀ : AddCircle T) f')) =o[𝓝[I] τ₀] fun τ ↦ τ - τ₀ := by
      rw [isLittleO_iff]
      intro c hc
      have htend : Tendsto
          (fun τ ↦ ‖CircleSobolev.rotate (φ τ : AddCircle T) f' -
            CircleSobolev.rotate (φ τ₀ : AddCircle T) f'‖)
          (𝓝[I] τ₀) (𝓝 0) := by
        simpa [sub_self, norm_zero] using hcont.norm.tendsto
      filter_upwards [htend.eventually (Metric.ball_mem_nhds 0 hc)] with τ hτ
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hτ
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right hτ.le (norm_nonneg (τ - τ₀))
    have hsum := hrem1.add hrem2
    refine hsum.congr' (Eventually.of_forall fun τ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    have hR : CircleSobolev.rotate (φ τ : AddCircle T)
        (CircleSobolev.inclusion (by linarith : r ≤ t) (f τ) -
          CircleSobolev.inclusion (by linarith : r ≤ t) (f τ₀) - (τ - τ₀) • f') =
        CircleSobolev.rotate (φ τ : AddCircle T)
          (CircleSobolev.inclusion (by linarith : r ≤ t) (f τ) -
            CircleSobolev.inclusion (by linarith : r ≤ t) (f τ₀)) -
          (τ - τ₀) • CircleSobolev.rotate (φ τ : AddCircle T) f' := by
      rw [map_sub, LinearMapClass.map_smul_of_tower]
    simp only [sub_self, map_zero, sub_zero, hR, smul_sub]
    abel
  have hadd := h2.add h1
  refine hadd.congr (fun τ _ ↦ ?_) ?_
  · simp only [Pi.add_apply, map_sub, sub_add_cancel]
  · simp only [Pi.add_apply, sub_self, map_zero, zero_add]

/-- Time-derivative chain rule in $H^r$ for $\tau \mapsto \mathrm{circleSobolevTranslate}\,
(\varphi(\tau))\,(\mathrm{inclusion}\,f(\tau))$. -/
theorem hasDerivWithinAt_circleSobolevTranslate_comp {T : ℝ} [Fact (0 < T)] {r t : ℝ}
    (h : r + 1 ≤ t) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℝ → CircleSobolev t E} {f' : CircleSobolev r E}
    {φ : ℝ → ℝ} {φ' : ℝ} {I : Set ℝ} {τ₀ : ℝ}
    (hf : HasDerivWithinAt (fun τ ↦ CircleSobolev.inclusion (by linarith : r ≤ t) (f τ)) f' I τ₀)
    (hφ : HasDerivWithinAt φ φ' I τ₀) :
    HasDerivWithinAt
      (fun τ ↦ circleSobolevTranslate (φ τ : AddCircle T)
        (CircleSobolev.inclusion (by linarith : r ≤ t) (f τ)))
      (circleSobolevTranslate (φ τ₀ : AddCircle T) f' -
        φ' • circleSobolevTranslate (φ τ₀ : AddCircle T) (CircleSobolev.derivative T h (f τ₀)))
      I τ₀ := by
  have hrot := hasDerivWithinAt_rotate_comp (T := T) h hf hφ.neg
  simpa [circleSobolevTranslate, QuotientAddGroup.mk_neg, neg_smul, sub_eq_add_neg] using hrot

private lemma coeff_zero_eq_ofReal_mean {s : ℝ} {a : CircleSobolev s ℂ}
    (ha : IsRealCircleSobolev s a) : a.coeff 0 = (circleSobolevMean a : ℂ) := by
  have h0 := (isRealCircleSobolev_iff s a).mp ha 0
  rw [neg_zero, Complex.star_def] at h0
  have him : (a.coeff 0).im = 0 := by
    have h := congrArg Complex.im h0
    simp only [Complex.conj_im] at h
    linarith
  apply Complex.ext
  · simp [circleSobolevMean_apply]
  · simp [him]

/-- Two real-valued profiles $u_0, u_1 \in H^{s+1}(\mathbb{T}; \mathbb{C})$ with the same spatial
derivative differ by the constant mode `steadyStateU s (mean u₀ - mean u₁)`. -/
theorem eq_add_steadyStateU_of_derivative_eq {s : ℝ} {u₀ u₁ : CircleSobolev (s + 1) ℂ}
    (hu₀ : IsRealCircleSobolev (s + 1) u₀) (hu₁ : IsRealCircleSobolev (s + 1) u₁)
    (hderiv : CircleSobolev.derivative 1 le_rfl u₁ = CircleSobolev.derivative 1 le_rfl u₀) :
    u₁ + steadyStateU s (circleSobolevMean u₀ - circleSobolevMean u₁) = u₀ := by
  have hzero : CircleSobolev.derivative 1 le_rfl (u₀ - u₁) = 0 := by
    rw [map_sub, hderiv, sub_self]
  have hsub := (CircleSobolev.derivative_eq_zero_iff 1 le_rfl (u₀ - u₁)).mp hzero
  rw [CircleSobolev.coeff_sub, Pi.sub_apply, coeff_zero_eq_ofReal_mean hu₀,
    coeff_zero_eq_ofReal_mean hu₁, ← Complex.ofReal_sub, ← steadyStateU_def] at hsub
  exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp hsub).symm

end SobolevTranslation

/-! ### Periodic Poisson Electric-Field Bound -/

section PoissonGradientBound

/-- **Sharp periodic Poisson gradient bound**: for any nonnegative real-valued
$\rho \in H^s(\mathbb{T}; \mathbb{C})$ ($s > 1/2$), the spatial derivative of the zero-mean
periodic Poisson potential $\Phi(\rho)$ solving $-\partial_x^2 \Phi = \rho - c$ satisfies
$|\partial_x \Phi(\rho)(x)| \le c = \mathrm{mean}(\rho)$ for every $x \in \mathbb{T}$. -/
theorem abs_deriv_poissonPotential_le {s : ℝ} (hs : 1 / 2 < s)
    {ρ : CircleSobolev s ℂ} (hρ : IsNonnegCircleSobolev hs ρ) (x : UnitAddCircle) :
    |circleSobolevRealFun hs
      (CircleSobolev.derivative 1 (by linarith : s + 1 ≤ s + 2) (poissonPotential ρ)) x| ≤
    circleSobolevMean ρ := by
  set Φ := poissonPotential ρ
  have hs1 : 1 / 2 < s + 1 := by linarith
  set dΦ : CircleSobolev (s + 1) ℂ :=
    CircleSobolev.derivative 1 (by linarith : (s + 1) + 1 ≤ s + 2) Φ
  have hdΦ_eq : CircleSobolev.inclusion (by linarith : s ≤ s + 1) dΦ =
      CircleSobolev.derivative 1 (by linarith : s + 1 ≤ s + 2) Φ := by
    ext n
    simp [dΦ]
  have hreal_eq : circleSobolevRealFun hs
      (CircleSobolev.derivative 1 (by linarith : s + 1 ≤ s + 2) Φ) x =
      circleSobolevRealFun hs1 dΦ x := by
    rw [← hdΦ_eq, circleSobolevRealFun_apply, CircleSobolev.toContinuousMap_inclusion,
      circleSobolevRealFun_apply]
  rw [hreal_eq]
  set g : ℝ → ℝ := fun r ↦ circleSobolevRealFun hs1 dΦ (r : UnitAddCircle)
  have hg_cont : Continuous g :=
    (continuous_circleSobolevRealFun hs1 dΦ).comp (AddCircle.continuous_mk' 1)
  have hg_deriv : ∀ r : ℝ,
      HasDerivAt g (circleSobolevMean ρ - circleSobolevRealFun hs ρ (r : UnitAddCircle)) r := by
    intro r
    have hd_c : HasDerivAt (fun y : ℝ ↦ dΦ.toContinuousMap 1 hs1 (y : UnitAddCircle))
        ((CircleSobolev.derivative 1 le_rfl dΦ).toContinuousMap 1 hs (r : UnitAddCircle)) r :=
      CircleSobolev.hasDerivAt_toContinuousMap 1 hs le_rfl dΦ r
    have hd_re := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r hd_c
    have hdd : CircleSobolev.derivative 1 le_rfl dΦ =
        CircleSobolev.single 0 (circleSobolevMean ρ : ℂ) - ρ := by
      have hneg := neg_derivative_derivative_poissonPotential ρ
      rw [coeff_zero_eq_ofReal_mean hρ.1] at hneg
      ext n
      have hn := congrArg (fun a : CircleSobolev s ℂ ↦ a.coeff n) hneg
      simp only [CircleSobolev.coeff_neg, Pi.neg_apply, CircleSobolev.coeff_derivative,
        CircleSobolev.coeff_sub, Pi.sub_apply, CircleSobolev.coeff_single, smul_eq_mul] at hn
      simp only [dΦ, CircleSobolev.coeff_derivative, CircleSobolev.coeff_sub, Pi.sub_apply,
        CircleSobolev.coeff_single, smul_eq_mul]
      linear_combination -hn
    have hg_eq : g =
        Complex.reCLM ∘ fun y : ℝ ↦ dΦ.toContinuousMap 1 hs1 (y : UnitAddCircle) := by
      ext y
      simp [g, circleSobolevRealFun_apply]
    rw [← hg_eq] at hd_re
    refine hd_re.congr_deriv ?_
    rw [Complex.reCLM_apply, hdd, map_sub, ContinuousMap.sub_apply, Complex.sub_re,
      ← circleSobolevRealFun_apply, ← circleSobolevRealFun_apply,
      circleSobolevRealFun_single_zero, Complex.ofReal_re]
  have hint_zero : ∫ r in (0 : ℝ)..1, g r = 0 := by
    have hp := UnitAddCircle.intervalIntegral_preimage (0 : ℝ) (circleSobolevRealFun hs1 dΦ)
    rw [zero_add] at hp
    rw [hp, integral_circleSobolevRealFun_eq_mean, circleSobolevMean_derivative]
  have hex_zero : ∃ r₀ ∈ Icc (0 : ℝ) 1, g r₀ = 0 := by
    by_contra! hne
    have hsign : (∀ r ∈ Icc (0 : ℝ) 1, 0 < g r) ∨ (∀ r ∈ Icc (0 : ℝ) 1, g r < 0) := by
      rcases lt_or_gt_of_ne (hne 0 ⟨le_rfl, zero_le_one⟩) with hneg0 | hpos0
      · right
        intro r hr
        by_contra! hr_nn
        have hr_pos : 0 < g r := lt_of_le_of_ne hr_nn (hne r hr).symm
        obtain ⟨z, hz, hz0⟩ :=
          intermediate_value_Icc hr.1 hg_cont.continuousOn ⟨hneg0.le, hr_pos.le⟩
        exact hne z ⟨hz.1, hz.2.trans hr.2⟩ hz0
      · left
        intro r hr
        by_contra! hr_np
        have hr_neg : g r < 0 := lt_of_le_of_ne hr_np (hne r hr)
        obtain ⟨z, hz, hz0⟩ :=
          intermediate_value_Icc' hr.1 hg_cont.continuousOn ⟨hr_neg.le, hpos0.le⟩
        exact hne z ⟨hz.1, hz.2.trans hr.2⟩ hz0
    rcases hsign with hpos | hneg
    · have hint_pos := intervalIntegral.integral_pos zero_lt_one hg_cont.continuousOn
        (fun r hr ↦ (hpos r ⟨hr.1.le, hr.2⟩).le)
        ⟨0, ⟨le_rfl, zero_le_one⟩, hpos 0 ⟨le_rfl, zero_le_one⟩⟩
      linarith
    · have hint_pos := intervalIntegral.integral_pos zero_lt_one hg_cont.neg.continuousOn
        (fun r hr ↦ neg_nonneg.mpr (hneg r ⟨hr.1.le, hr.2⟩).le)
        ⟨0, ⟨le_rfl, zero_le_one⟩, neg_pos.mpr (hneg 0 ⟨le_rfl, zero_le_one⟩)⟩
      change 0 < ∫ x in (0 : ℝ)..1, -g x at hint_pos
      rw [intervalIntegral.integral_neg] at hint_pos
      linarith
  obtain ⟨r₀, _, hr₀⟩ := hex_zero
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  set r : ℝ := r₀ + Int.fract (y - r₀)
  have hr_ge : r₀ ≤ r := by
    dsimp [r]
    linarith [Int.fract_nonneg (y - r₀)]
  have hr_lt : r < r₀ + 1 := by
    dsimp [r]
    linarith [Int.fract_lt_one (y - r₀)]
  have hr_coe : (r : UnitAddCircle) = (y : UnitAddCircle) := by
    rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub]
    have hdiff : r - y = ((-Int.floor (y - r₀) : ℤ) : ℝ) * 1 := by
      dsimp [r]
      push_cast
      linarith [Int.fract_add_floor (y - r₀)]
    rw [← zsmul_eq_mul] at hdiff
    rw [hdiff, QuotientAddGroup.mk_zsmul, AddCircle.coe_period, smul_zero]
  change |g (y : ℝ)| ≤ circleSobolevMean ρ
  rw [show g y = g r from by dsimp [g]; rw [hr_coe]]
  have hderiv_cont : Continuous (fun τ : ℝ ↦
      circleSobolevMean ρ - circleSobolevRealFun hs ρ (τ : UnitAddCircle)) :=
    continuous_const.sub ((continuous_circleSobolevRealFun hs ρ).comp (AddCircle.continuous_mk' 1))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hg_deriv τ)
    (hderiv_cont.intervalIntegrable r₀ r)
  rw [hr₀, sub_zero] at hftc
  have hint_ρ_full : ∫ τ in r₀..r₀ + 1, circleSobolevRealFun hs ρ (τ : UnitAddCircle) =
      circleSobolevMean ρ := by
    rw [UnitAddCircle.intervalIntegral_preimage r₀ (circleSobolevRealFun hs ρ),
      integral_circleSobolevRealFun_eq_mean]
  have hc_nn : 0 ≤ circleSobolevMean ρ := by
    rw [← hint_ρ_full, intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_nonneg measurableSet_Ioc fun τ _ ↦ hρ.2 (τ : UnitAddCircle)
  have hconst_int : IntervalIntegrable (fun _ : ℝ ↦ circleSobolevMean ρ) volume r₀ r :=
    intervalIntegrable_const
  have hup : g r ≤ circleSobolevMean ρ := by
    have hle := intervalIntegral.integral_mono_on hr_ge (hderiv_cont.intervalIntegrable r₀ r)
      hconst_int (fun τ _ ↦ by linarith [hρ.2 (τ : UnitAddCircle)])
    rw [hftc, intervalIntegral.integral_const, smul_eq_mul] at hle
    nlinarith [sub_nonneg.mpr hr_ge, show r - r₀ ≤ 1 by linarith]
  have hlo : -circleSobolevMean ρ ≤ g r := by
    have hint_ρ_cont : Continuous (fun τ : ℝ ↦ circleSobolevRealFun hs ρ (τ : UnitAddCircle)) :=
      (continuous_circleSobolevRealFun hs ρ).comp (AddCircle.continuous_mk' 1)
    have h1 : -g r ≤ ∫ τ in r₀..r, circleSobolevRealFun hs ρ (τ : UnitAddCircle) := by
      have hsub := intervalIntegral.integral_sub
        hconst_int (hint_ρ_cont.intervalIntegrable r₀ r)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hsub
      have hcn : 0 ≤ (r - r₀) * circleSobolevMean ρ := mul_nonneg (sub_nonneg.mpr hr_ge) hc_nn
      linarith
    have h2 : ∫ τ in r₀..r, circleSobolevRealFun hs ρ (τ : UnitAddCircle) ≤
        ∫ τ in r₀..r₀ + 1, circleSobolevRealFun hs ρ (τ : UnitAddCircle) :=
      intervalIntegral.integral_mono_interval le_rfl hr_ge hr_lt.le
        (Eventually.of_forall fun τ ↦ hρ.2 (τ : UnitAddCircle))
        (hint_ρ_cont.intervalIntegrable r₀ (r₀ + 1))
    linarith [h1, h2, hint_ρ_full]
  exact abs_le.mpr ⟨hlo, hup⟩

end PoissonGradientBound

/-! ### Galilean Boost Invariance for `IsEPASolutionOn` -/

section GalileanBoost

private lemma circleConv_translate_fun (ψ : UnitAddCircle → ℝ) (f : UnitAddCircle → ℝ)
    (θ x : UnitAddCircle) :
    circleConv ψ (fun y ↦ f (y - θ)) x = circleConv ψ f (x - θ) := by
  rw [circleConv_apply, circleConv_apply]
  have hsub := integral_add_right_eq_self (μ := (volume : Measure UnitAddCircle))
    (fun y : UnitAddCircle ↦ ψ (x - y) * f (y - θ)) θ
  rw [← hsub]
  congr 1 with y
  rw [sub_add_eq_sub_sub, sub_right_comm, add_sub_cancel_right]

/-- **Galilean boost invariance**: shifting any EPA solution `(G, ρ, u)` on `I` by a constant
velocity $v_0 \in \mathbb{R}$, via
$(G_b(t, x), \rho_b(t, x), u_b(t, x)) =
  (G(t, x - v_0 t), \rho(t, x - v_0 t), u(t, x - v_0 t) + v_0)$,
preserves `IsEPASolutionOn` including the Eulerian $(G, \rho)$ PDEs, momentum PDE, and
characteristic flow. -/
theorem IsEPASolutionOn.galileanBoost {k : ℝ} {ψ : UnitAddCircle → ℝ} {s : ℝ} {hs : 1 / 2 < s}
    {I : Set ℝ} {G ρ : ℝ → CircleSobolev s ℂ} {u : ℝ → CircleSobolev (s + 1) ℂ}
    (hsol : IsEPASolutionOn k ψ hs I G ρ u) (v₀ : ℝ) :
    IsEPASolutionOn k ψ hs I
      (fun t : ℝ ↦ circleSobolevTranslate ((v₀ * t : ℝ) : UnitAddCircle) (G t))
      (fun t : ℝ ↦ circleSobolevTranslate ((v₀ * t : ℝ) : UnitAddCircle) (ρ t))
      (fun t : ℝ ↦ circleSobolevTranslate ((v₀ * t : ℝ) : UnitAddCircle) (u t) +
        steadyStateU s v₀) := by
  rcases (isEPASolutionOn_iff k ψ hs I G ρ u).mp hsol with
    ⟨h0, hGc, hρc, huc, hreg, hux, hpde, hex, hsurj⟩
  have hφ_cont : Continuous fun t : ℝ ↦ (-(v₀ * t : ℝ) : UnitAddCircle) :=
    (AddCircle.continuous_mk' 1).comp (continuous_const.mul continuous_id).neg
  have hGb_cont : ContinuousOn
      (fun t : ℝ ↦ circleSobolevTranslate ((v₀ * t : ℝ) : UnitAddCircle) (G t)) I := by
    have hcomp := CircleSobolev.continuous_rotate.comp_continuousOn
      (hφ_cont.continuousOn.prodMk hGc)
    simpa only [circleSobolevTranslate, Function.comp_def, QuotientAddGroup.mk_neg] using hcomp
  have hρb_cont : ContinuousOn
      (fun t : ℝ ↦ circleSobolevTranslate ((v₀ * t : ℝ) : UnitAddCircle) (ρ t)) I := by
    have hcomp := CircleSobolev.continuous_rotate.comp_continuousOn
      (hφ_cont.continuousOn.prodMk hρc)
    simpa only [circleSobolevTranslate, Function.comp_def, QuotientAddGroup.mk_neg] using hcomp
  have hub_cont : ContinuousOn
      (fun t : ℝ ↦ circleSobolevTranslate ((v₀ * t : ℝ) : UnitAddCircle) (u t) +
        steadyStateU s v₀) I := by
    have hcomp := CircleSobolev.continuous_rotate.comp_continuousOn
      (hφ_cont.continuousOn.prodMk huc)
    have hrot_u : ContinuousOn
        (fun t : ℝ ↦ circleSobolevTranslate ((v₀ * t : ℝ) : UnitAddCircle) (u t)) I := by
      simpa only [circleSobolevTranslate, Function.comp_def, QuotientAddGroup.mk_neg] using hcomp
    exact hrot_u.add continuousOn_const
  refine (isEPASolutionOn_iff k ψ hs I _ _ _).mpr
    ⟨h0, hGb_cont, hρb_cont, hub_cont, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨hGr, ⟨hρr, hρnn⟩, hur, hmass⟩ := hreg t ht
    refine ⟨isRealCircleSobolev_circleSobolevTranslate _ hGr,
      ⟨isRealCircleSobolev_circleSobolevTranslate _ hρr, fun x ↦ ?_⟩,
      isRealCircleSobolev_add (isRealCircleSobolev_circleSobolevTranslate _ hur)
        (by rw [steadyStateU_def]; exact isRealCircleSobolev_single_zero_ofReal (s + 1) v₀), ?_⟩
    · rw [circleSobolevRealFun_circleSobolevTranslate]
      exact hρnn _
    · simp only [mul_zero, AddCircle.coe_zero, circleSobolevTranslate_zero,
        circleSobolevMean_circleSobolevTranslate, hmass]
  · intro t ht x
    have hder_ss : CircleSobolev.derivative 1 le_rfl (steadyStateU s v₀) = 0 := by
      ext n
      simp [steadyStateU_def]
    rw [map_add, hder_ss, add_zero, derivative_circleSobolevTranslate,
      circleSobolevRealFun_circleSobolevTranslate, circleSobolevRealFun_circleSobolevTranslate,
      hux t ht, circleSobolevRealFun_apply]
    have heq_fn : circleSobolevRealFun hs
        (circleSobolevTranslate ((v₀ * t : ℝ) : UnitAddCircle) (ρ t)) =
        fun y : UnitAddCircle ↦
          circleSobolevRealFun hs (ρ t) (y - ((v₀ * t : ℝ) : UnitAddCircle)) :=
      funext
        (circleSobolevRealFun_circleSobolevTranslate hs ((v₀ * t : ℝ) : UnitAddCircle) (ρ t))
    rw [heq_fn, circleConv_translate_fun]
  · intro t ht
    have hlin : HasDerivWithinAt (fun τ : ℝ ↦ v₀ * τ) v₀ I t := by
      simpa using ((hasDerivWithinAt_id t I).const_mul v₀)
    have hT_G := hasDerivWithinAt_circleSobolevTranslate_comp (T := 1)
      (by linarith : (s - 1) + 1 ≤ s) (hpde t ht).1 hlin
    have hT_ρ := hasDerivWithinAt_circleSobolevTranslate_comp (T := 1)
      (by linarith : (s - 1) + 1 ≤ s) (hpde t ht).2.1 hlin
    have hT_u := hasDerivWithinAt_circleSobolevTranslate_comp (T := 1)
      (by linarith : s + 1 ≤ s + 1) (hpde t ht).2.2 hlin
    have hmul_add_left : ∀ a b c : CircleSobolev s ℂ,
        circleSobolevMul hs (a + b) c = circleSobolevMul hs a c + circleSobolevMul hs b c :=
      fun a b c ↦ CircleSobolev.toContinuousMap_injective 1 hs (ContinuousMap.ext fun x ↦ by
        simp [add_mul])
    have hmul_add_right : ∀ a b c : CircleSobolev s ℂ,
        circleSobolevMul hs a (b + c) = circleSobolevMul hs a b + circleSobolevMul hs a c :=
      fun a b c ↦ CircleSobolev.toContinuousMap_injective 1 hs (ContinuousMap.ext fun x ↦ by
        simp [mul_add])
    have hconv_add : ∀ a b : CircleSobolev s ℂ,
        circleConvOp ψ (a + b) = circleConvOp ψ a + circleConvOp ψ b := fun a b ↦ by
      ext n
      simp only [coeff_circleConvOp, CircleSobolev.coeff_add, Pi.add_apply]
      ring
    have hconv_smul : ∀ (z : ℂ) (a : CircleSobolev s ℂ),
        circleConvOp ψ (z • a) = z • circleConvOp ψ a := fun z a ↦ by
      ext n
      simp only [coeff_circleConvOp, CircleSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul]
      ring
    have hmul_ss : ∀ a : CircleSobolev s ℂ,
        circleSobolevMul hs a (CircleSobolev.inclusion (by linarith : s ≤ s + 1)
          (steadyStateU s v₀)) = (v₀ : ℂ) • a := fun a ↦
      CircleSobolev.toContinuousMap_injective 1 hs (ContinuousMap.ext fun x ↦ by
        simp [toContinuousMap_circleSobolevMul, steadyStateU_def,
          CircleSobolev.toContinuousMap_single, mul_comm])
    have hmul_ss_left : ∀ b : CircleSobolev s ℂ,
        circleSobolevMul hs (CircleSobolev.inclusion (by linarith : s ≤ s + 1)
          (steadyStateU s v₀)) b = (v₀ : ℂ) • b := fun b ↦
      CircleSobolev.toContinuousMap_injective 1 hs (ContinuousMap.ext fun x ↦ by
        simp [toContinuousMap_circleSobolevMul, steadyStateU_def,
          CircleSobolev.toContinuousMap_single])
    have hinc_mean : circleSobolevTranslate ((v₀ * t : ℝ) : UnitAddCircle)
        (CircleSobolev.inclusion (by linarith : s - 1 ≤ s)
          (ρ t - CircleSobolev.single 0 ((circleSobolevMean (ρ 0) : ℝ) : ℂ))) =
        CircleSobolev.inclusion (by linarith : s - 1 ≤ s)
          (circleSobolevTranslate ((v₀ * t : ℝ) : UnitAddCircle) (ρ t) -
            CircleSobolev.single 0 ((circleSobolevMean
              (circleSobolevTranslate ((v₀ * 0 : ℝ) : UnitAddCircle) (ρ 0)) : ℝ) : ℂ)) := by
      ext n
      rcases eq_or_ne n 0 with rfl | hne
      · simp
      · simp [hne]
    have hinc_u : CircleSobolev.inclusion (by linarith : s ≤ s + 1)
        (circleSobolevTranslate ((v₀ * t : ℝ) : UnitAddCircle) (u t) + steadyStateU s v₀) =
        circleSobolevTranslate ((v₀ * t : ℝ) : UnitAddCircle)
          (CircleSobolev.inclusion (by linarith : s ≤ s + 1) (u t)) +
          CircleSobolev.inclusion (by linarith : s ≤ s + 1) (steadyStateU s v₀) := by
      rw [map_add, inclusion_circleSobolevTranslate]
    refine ⟨?_, ?_, ?_⟩
    · refine hT_G.congr (fun τ _ ↦ ?_) ?_ |>.congr_deriv ?_
      · rw [inclusion_circleSobolevTranslate]
      · rw [inclusion_circleSobolevTranslate]
      · rw [LinearIsometryEquiv.map_add, map_neg,
          LinearIsometryEquiv.map_smul, hinc_mean]
        rw [hinc_u, hmul_add_right, circleSobolevTranslate_circleSobolevMul, hmul_ss, map_add,
          map_smul, derivative_circleSobolevTranslate 1 (by linarith),
          derivative_circleSobolevTranslate 1 (by linarith), Complex.coe_smul]
        abel
    · refine hT_ρ.congr (fun τ _ ↦ ?_) ?_ |>.congr_deriv ?_
      · rw [inclusion_circleSobolevTranslate]
      · rw [inclusion_circleSobolevTranslate]
      · rw [hinc_u, hmul_add_right, circleSobolevTranslate_circleSobolevMul, hmul_ss, map_add,
          map_neg, map_smul, derivative_circleSobolevTranslate 1 (by linarith),
          derivative_circleSobolevTranslate 1 (by linarith), Complex.coe_smul]
        abel
    · have hconst : HasDerivWithinAt (fun _ : ℝ ↦ CircleSobolev.inclusion (by linarith : s ≤ s + 1)
          (steadyStateU s v₀)) 0 I t := hasDerivWithinAt_const t I _
      have hadd_u := hT_u.add hconst
      refine hadd_u.congr (fun τ _ ↦ ?_) ?_ |>.congr_deriv ?_
      · dsimp only [Pi.add_apply]
        rw [map_add, inclusion_circleSobolevTranslate]
      · dsimp only [Pi.add_apply]
        rw [map_add, inclusion_circleSobolevTranslate]
      · have hder_ss : CircleSobolev.derivative 1 le_rfl (steadyStateU s v₀) = 0 := by
          ext n
          simp [steadyStateU_def]
        have hder_u : CircleSobolev.derivative 1 le_rfl
            (circleSobolevTranslate ((v₀ * t : ℝ) : UnitAddCircle) (u t) + steadyStateU s v₀) =
            circleSobolevTranslate ((v₀ * t : ℝ) : UnitAddCircle)
              (CircleSobolev.derivative 1 le_rfl (u t)) := by
          rw [map_add, hder_ss, add_zero, derivative_circleSobolevTranslate 1 le_rfl]
        rw [add_zero, hinc_u, hder_u]
        rw [hmul_add_left, hmul_ss_left, circleSobolevTranslate_circleSobolevMul,
          circleSobolevTranslate_poissonPotential,
          derivative_circleSobolevTranslate 1 (by linarith : s + 1 ≤ s + 2)]
        rw [hmul_add_right, circleSobolevTranslate_circleSobolevMul, hmul_ss,
          hconv_add, hconv_smul, circleSobolevTranslate_circleConvOp,
          circleSobolevTranslate_circleConvOp]
        rw [hmul_add_left, hmul_ss_left, circleSobolevTranslate_circleSobolevMul]
        simp only [map_add, map_sub, map_neg, LinearIsometryEquiv.map_smul]
        simp only [Complex.coe_smul]
        abel
  · intro x₀
    obtain ⟨X, hX0, hX⟩ := hex x₀
    refine ⟨fun τ ↦ X τ + v₀ * τ, by simp [hX0], ?_⟩
    refine ⟨hX.1.add (continuous_const.mul continuous_id).continuousOn, fun t ht ↦ ?_⟩
    obtain ⟨hdX, hdG, hdρ⟩ := hX.2 t ht
    have hpt_eq : ∀ τ : ℝ, ((X τ + v₀ * τ : ℝ) : UnitAddCircle) -
        ((v₀ * τ : ℝ) : UnitAddCircle) = (X τ : UnitAddCircle) := fun τ ↦ by
      rw [QuotientAddGroup.mk_add, add_sub_cancel_right]
    have heq_conv : ∀ τ : ℝ,
        circleConv ψ
          (circleSobolevRealFun hs (circleSobolevTranslate ((v₀ * τ : ℝ) : UnitAddCircle) (ρ τ)))
          ((X τ + v₀ * τ : ℝ) : UnitAddCircle) =
        circleConv ψ (circleSobolevRealFun hs (ρ τ)) (X τ : UnitAddCircle) := fun τ ↦ by
      have hfn : circleSobolevRealFun hs
          (circleSobolevTranslate ((v₀ * τ : ℝ) : UnitAddCircle) (ρ τ)) =
          fun y : UnitAddCircle ↦
            circleSobolevRealFun hs (ρ τ) (y - ((v₀ * τ : ℝ) : UnitAddCircle)) :=
        funext
          (circleSobolevRealFun_circleSobolevTranslate hs ((v₀ * τ : ℝ) : UnitAddCircle) (ρ τ))
      rw [hfn, circleConv_translate_fun, hpt_eq τ]
    refine ⟨?_, ?_, ?_⟩
    · have hlin : HasDerivWithinAt (fun τ : ℝ ↦ v₀ * τ) v₀ I t := by
        simpa using ((hasDerivWithinAt_id t I).const_mul v₀)
      refine (hdX.add hlin).congr_deriv ?_
      dsimp only
      rw [circleSobolevRealFun_apply (a := _ + _), map_add, ContinuousMap.add_apply, Complex.add_re,
        toContinuousMap_circleSobolevTranslate, hpt_eq t, steadyStateU_def,
        ← circleSobolevRealFun_apply, ← circleSobolevRealFun_apply,
        circleSobolevRealFun_single_zero, Complex.ofReal_re]
    · simp only [circleSobolevRealFun_circleSobolevTranslate, hpt_eq, heq_conv,
        mul_zero, AddCircle.coe_zero, circleSobolevTranslate_zero]
      exact hdG
    · simp only [circleSobolevRealFun_circleSobolevTranslate, hpt_eq, heq_conv]
      exact hdρ
  · intro t ht y
    obtain ⟨X, hX, hXt⟩ := hsurj t ht (y - ((v₀ * t : ℝ) : UnitAddCircle))
    refine ⟨fun τ ↦ X τ + v₀ * τ, ?_, ?_⟩
    · refine ⟨hX.1.add (continuous_const.mul continuous_id).continuousOn, fun τ hτ ↦ ?_⟩
      obtain ⟨hdX, hdG, hdρ⟩ := hX.2 τ hτ
      have hpt_eq : ∀ r : ℝ, ((X r + v₀ * r : ℝ) : UnitAddCircle) -
          ((v₀ * r : ℝ) : UnitAddCircle) = (X r : UnitAddCircle) := fun r ↦ by
        rw [QuotientAddGroup.mk_add, add_sub_cancel_right]
      have heq_conv : ∀ r : ℝ,
          circleConv ψ
            (circleSobolevRealFun hs
              (circleSobolevTranslate ((v₀ * r : ℝ) : UnitAddCircle) (ρ r)))
            ((X r + v₀ * r : ℝ) : UnitAddCircle) =
          circleConv ψ (circleSobolevRealFun hs (ρ r)) (X r : UnitAddCircle) := fun r ↦ by
        have hfn : circleSobolevRealFun hs
            (circleSobolevTranslate ((v₀ * r : ℝ) : UnitAddCircle) (ρ r)) =
            fun z : UnitAddCircle ↦
              circleSobolevRealFun hs (ρ r) (z - ((v₀ * r : ℝ) : UnitAddCircle)) :=
          funext
            (circleSobolevRealFun_circleSobolevTranslate hs ((v₀ * r : ℝ) : UnitAddCircle) (ρ r))
        rw [hfn, circleConv_translate_fun, hpt_eq r]
      refine ⟨?_, ?_, ?_⟩
      · have hlin : HasDerivWithinAt (fun r : ℝ ↦ v₀ * r) v₀ I τ := by
          simpa using ((hasDerivWithinAt_id τ I).const_mul v₀)
        refine (hdX.add hlin).congr_deriv ?_
        dsimp only
        rw [circleSobolevRealFun_apply (a := _ + _), map_add, ContinuousMap.add_apply,
          Complex.add_re, toContinuousMap_circleSobolevTranslate, hpt_eq τ, steadyStateU_def,
          ← circleSobolevRealFun_apply, ← circleSobolevRealFun_apply,
          circleSobolevRealFun_single_zero, Complex.ofReal_re]
      · simp only [circleSobolevRealFun_circleSobolevTranslate, hpt_eq, heq_conv,
          mul_zero, AddCircle.coe_zero, circleSobolevTranslate_zero]
        exact hdG
      · simp only [circleSobolevRealFun_circleSobolevTranslate, hpt_eq, heq_conv]
        exact hdρ
    · rw [QuotientAddGroup.mk_add, hXt, sub_add_cancel]

/-- Galilean boost invariance for `IsGlobalEPASolution`. -/
theorem IsGlobalEPASolution.galileanBoost {k : ℝ} {ψ : UnitAddCircle → ℝ} {s : ℝ} {hs : 1 / 2 < s}
    {G₀ ρ₀ : CircleSobolev s ℂ} {G ρ : ℝ → CircleSobolev s ℂ} {u : ℝ → CircleSobolev (s + 1) ℂ}
    (hglob : IsGlobalEPASolution k ψ hs G₀ ρ₀ G ρ u) (v₀ : ℝ) :
    IsGlobalEPASolution k ψ hs G₀ ρ₀
      (fun t ↦ circleSobolevTranslate ((v₀ * t : ℝ) : UnitAddCircle) (G t))
      (fun t ↦ circleSobolevTranslate ((v₀ * t : ℝ) : UnitAddCircle) (ρ t))
      (fun t ↦ circleSobolevTranslate ((v₀ * t : ℝ) : UnitAddCircle) (u t) +
        steadyStateU s v₀) :=
  ⟨hglob.1.galileanBoost v₀, by simp [hglob.2.1], by simp [hglob.2.2]⟩

/-- Galilean boost invariance for `IsMaximalEPASolution`, preserving lifespan $T_{\max}$ and the
Beale–Kato–Majda integral. -/
theorem IsMaximalEPASolution.galileanBoost {k : ℝ} {ψ : UnitAddCircle → ℝ} {s : ℝ} {hs : 1 / 2 < s}
    {G₀ ρ₀ : CircleSobolev s ℂ} {T_max : ℝ≥0∞}
    {G ρ : ℝ → CircleSobolev s ℂ} {u : ℝ → CircleSobolev (s + 1) ℂ}
    (hmax : IsMaximalEPASolution k ψ hs G₀ ρ₀ T_max G ρ u) (v₀ : ℝ) :
    IsMaximalEPASolution k ψ hs G₀ ρ₀ T_max
      (fun t ↦ circleSobolevTranslate ((v₀ * t : ℝ) : UnitAddCircle) (G t))
      (fun t ↦ circleSobolevTranslate ((v₀ * t : ℝ) : UnitAddCircle) (ρ t))
      (fun t ↦ circleSobolevTranslate ((v₀ * t : ℝ) : UnitAddCircle) (u t) +
        steadyStateU s v₀) := by
  have hnorm_eq : ∀ (θ : UnitAddCircle) (a : CircleSobolev s ℂ),
      ‖(circleSobolevTranslate θ a).toContinuousMap 1 hs‖ = ‖a.toContinuousMap 1 hs‖ := by
    intro θ a
    refine le_antisymm ?_ ?_
    · refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x ↦ ?_
      rw [toContinuousMap_circleSobolevTranslate]
      exact ContinuousMap.norm_coe_le_norm (a.toContinuousMap 1 hs) _
    · refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x ↦ ?_
      have hx : a.toContinuousMap 1 hs x =
          (circleSobolevTranslate θ a).toContinuousMap 1 hs (x + θ) := by
        rw [toContinuousMap_circleSobolevTranslate, add_sub_cancel_right]
      rw [hx]
      exact ContinuousMap.norm_coe_le_norm _ _
  refine ⟨hmax.1, hmax.2.1.galileanBoost v₀, by simp [hmax.2.2.1], by simp [hmax.2.2.2.1],
    fun hT ↦ ?_⟩
  have hbkm := hmax.2.2.2.2 hT
  simpa only [hnorm_eq] using hbkm

end GalileanBoost

/-! ### Characteristic Momentum Evolution, Uniform Velocity Bounds, and Momentum Conservation -/

section VelocityAndMomentum

/-- **Characteristic velocity evolution**: along any EPA characteristic $X$ on $I$ (with
$\psi \in L^1(\mathbb{T})$), the Lagrangian velocity $t \mapsto u(t, X(t))$ satisfies
$$
  \frac{d}{dt} u(t, X(t)) = -k\,\partial_x \Phi(\rho(t))(X(t)) +
    \int_{\mathbb{T}} \psi(X(t) - y)\,\bigl(u(t, y) - u(t, X(t))\bigr)\,\rho(t, y)\,dy.
$$ -/
theorem IsEPASolutionOn.hasDerivWithinAt_u_comp {k : ℝ} {ψ : UnitAddCircle → ℝ}
    {s : ℝ} {hs : 1 / 2 < s} {I : Set ℝ}
    {G ρ : ℝ → CircleSobolev s ℂ} {u : ℝ → CircleSobolev (s + 1) ℂ}
    (hsol : IsEPASolutionOn k ψ hs I G ρ u) (hψ : Integrable ψ volume)
    {X : ℝ → ℝ} (hX : IsEPACharacteristic k ψ hs I G ρ u X) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt
      (fun τ ↦ circleSobolevRealFun (by linarith : 1 / 2 < s + 1) (u τ) (X τ : UnitAddCircle))
      (-k * circleSobolevRealFun hs
        (CircleSobolev.derivative 1 (by linarith : s + 1 ≤ s + 2) (poissonPotential (ρ t)))
        (X t : UnitAddCircle) +
        ∫ y : UnitAddCircle, ψ ((X t : UnitAddCircle) - y) *
          (circleSobolevRealFun (by linarith : 1 / 2 < s + 1) (u t) y -
            circleSobolevRealFun (by linarith : 1 / 2 < s + 1) (u t) (X t : UnitAddCircle)) *
          circleSobolevRealFun hs (ρ t) y)
      I t := by
  have hs1 : 1 / 2 < s + 1 := by linarith
  have hrot := hasDerivWithinAt_rotate_comp (T := 1) (r := s) (t := s + 1) le_rfl
    (hsol.2.2.2.2.2.2.1 t ht).2.2 (hX.2 t ht).1
  let ev₀ : CircleSobolev s ℂ →L[ℝ] ℝ :=
    Complex.reCLM.comp (((ContinuousMap.evalCLM ℂ (0 : UnitAddCircle)).restrictScalars ℝ).comp
      ((CircleSobolev.toContinuousMap 1 hs).restrictScalars ℝ))
  have hev₀ : ∀ a : CircleSobolev s ℂ, ev₀ a = circleSobolevRealFun hs a 0 := fun a ↦ by
    simp [ev₀, circleSobolevRealFun_apply]
  have hder := ev₀.hasFDerivAt.comp_hasDerivWithinAt t hrot
  have hfun : (fun τ ↦ ev₀ (CircleSobolev.rotate (X τ : UnitAddCircle)
      (CircleSobolev.inclusion (by linarith : s ≤ s + 1) (u τ)))) =
      fun τ ↦ circleSobolevRealFun hs1 (u τ) (X τ : UnitAddCircle) := by
    ext τ
    rw [hev₀, circleSobolevRealFun_apply, CircleSobolev.toContinuousMap_rotate, zero_add,
      CircleSobolev.toContinuousMap_inclusion, circleSobolevRealFun_apply]
  change HasDerivWithinAt (fun τ ↦ ev₀ (CircleSobolev.rotate (X τ : UnitAddCircle)
    (CircleSobolev.inclusion (by linarith : s ≤ s + 1) (u τ)))) _ I t at hder
  rw [hfun] at hder
  refine hder.congr_deriv ?_
  rw [ContinuousLinearMap.coe_comp, Function.comp_apply]
  change ev₀ (CircleSobolev.rotate (X t : UnitAddCircle) _ +
      _ • CircleSobolev.rotate (X t : UnitAddCircle) _) = _
  rw [map_add, ContinuousLinearMap.map_smul_of_tower]
  have hr := hsol.2.2.2.2.1 t ht
  have hρr : IsRealCircleSobolev s (ρ t) := hr.2.1.1
  have hur : IsRealCircleSobolev (s + 1) (u t) := hr.2.2.1
  have hur_inc : IsRealCircleSobolev s (CircleSobolev.inclusion (by linarith : s ≤ s + 1) (u t)) :=
    fun n ↦ by simpa using hur n
  have hdu_r : IsRealCircleSobolev s (CircleSobolev.derivative 1 le_rfl (u t)) :=
    isRealCircleSobolev_derivative le_rfl hur
  have hpt_rot : ∀ a : CircleSobolev s ℂ,
      ev₀ (CircleSobolev.rotate (X t : UnitAddCircle) a) =
        circleSobolevRealFun hs a (X t : UnitAddCircle) := fun a ↦ by
    rw [hev₀, circleSobolevRealFun_apply, CircleSobolev.toContinuousMap_rotate, zero_add,
      circleSobolevRealFun_apply]
  have hpt_ux : ev₀ (CircleSobolev.rotate (X t : UnitAddCircle)
      (CircleSobolev.derivative 1 le_rfl (u t))) =
      circleSobolevRealFun hs (CircleSobolev.derivative 1 le_rfl (u t)) (X t : UnitAddCircle) :=
    hpt_rot _
  have hmul_ru_r : IsRealCircleSobolev s
      (circleSobolevMul hs (ρ t) (CircleSobolev.inclusion (by linarith : s ≤ s + 1) (u t))) :=
    isRealCircleSobolev_circleSobolevMul hs hρr hur_inc
  have hcs : ∀ a : CircleSobolev s ℂ, circleConvOp ψ a = circleConvSobolev hψ a := fun a ↦ by
    ext n; simp
  have hconv_ru : circleSobolevRealFun hs (circleConvOp ψ (circleSobolevMul hs (ρ t)
      (CircleSobolev.inclusion (by linarith : s ≤ s + 1) (u t)))) (X t : UnitAddCircle) =
      ∫ y : UnitAddCircle, ψ ((X t : UnitAddCircle) - y) *
        (circleSobolevRealFun hs (ρ t) y * circleSobolevRealFun hs1 (u t) y) := by
    rw [hcs, circleSobolevRealFun_circleConvSobolev hψ hs hmul_ru_r, circleConv_apply]
    congr 1 with y
    rw [circleSobolevRealFun_circleSobolevMul hs hρr hur_inc]
    congr 1
    simp [circleSobolevRealFun_apply, CircleSobolev.toContinuousMap_inclusion]
  have hconv_ρ : circleSobolevRealFun hs (circleConvOp ψ (ρ t)) (X t : UnitAddCircle) =
      ∫ y : UnitAddCircle, ψ ((X t : UnitAddCircle) - y) * circleSobolevRealFun hs (ρ t) y := by
    rw [hcs, circleSobolevRealFun_circleConvSobolev hψ hs hρr, circleConv_apply]
  have hsplit : ev₀ (CircleSobolev.rotate (X t : UnitAddCircle)
      (-circleSobolevMul hs (CircleSobolev.inclusion (by linarith : s ≤ s + 1) (u t))
        (CircleSobolev.derivative 1 le_rfl (u t)) -
        (k : ℂ) • CircleSobolev.derivative 1 (by linarith : s + 1 ≤ s + 2)
          (poissonPotential (ρ t)) +
        (circleConvOp ψ (circleSobolevMul hs (ρ t)
          (CircleSobolev.inclusion (by linarith : s ≤ s + 1) (u t))) -
        circleSobolevMul hs (CircleSobolev.inclusion (by linarith : s ≤ s + 1) (u t))
          (circleConvOp ψ (ρ t))))) =
      -(circleSobolevRealFun hs1 (u t) (X t : UnitAddCircle) *
          circleSobolevRealFun hs (CircleSobolev.derivative 1 le_rfl (u t)) (X t : UnitAddCircle)) -
        k * circleSobolevRealFun hs
          (CircleSobolev.derivative 1 (by linarith : s + 1 ≤ s + 2) (poissonPotential (ρ t)))
          (X t : UnitAddCircle) +
        (circleSobolevRealFun hs (circleConvOp ψ (circleSobolevMul hs (ρ t)
            (CircleSobolev.inclusion (by linarith : s ≤ s + 1) (u t)))) (X t : UnitAddCircle) -
          circleSobolevRealFun hs1 (u t) (X t : UnitAddCircle) *
            circleSobolevRealFun hs (circleConvOp ψ (ρ t)) (X t : UnitAddCircle)) := by
    simp only [map_add, map_sub, map_neg, LinearIsometryEquiv.map_smul]
    simp only [Complex.coe_smul, ContinuousLinearMap.map_smul, hpt_rot, smul_eq_mul]
    have hm1 : circleSobolevRealFun hs
        (circleSobolevMul hs (CircleSobolev.inclusion (by linarith : s ≤ s + 1) (u t))
          (CircleSobolev.derivative 1 le_rfl (u t))) (X t : UnitAddCircle) =
        circleSobolevRealFun hs1 (u t) (X t : UnitAddCircle) *
          circleSobolevRealFun hs (CircleSobolev.derivative 1 le_rfl (u t))
            (X t : UnitAddCircle) := by
      rw [circleSobolevRealFun_circleSobolevMul hs hur_inc hdu_r]
      simp [circleSobolevRealFun_apply, CircleSobolev.toContinuousMap_inclusion]
    have hm2 : circleSobolevRealFun hs
        (circleSobolevMul hs (CircleSobolev.inclusion (by linarith : s ≤ s + 1) (u t))
          (circleConvOp ψ (ρ t))) (X t : UnitAddCircle) =
        circleSobolevRealFun hs1 (u t) (X t : UnitAddCircle) *
          circleSobolevRealFun hs (circleConvOp ψ (ρ t)) (X t : UnitAddCircle) := by
      rw [hcs, circleSobolevRealFun_circleSobolevMul hs hur_inc
        (isRealCircleSobolev_circleConvSobolev hψ hρr), ← hcs]
      simp [circleSobolevRealFun_apply, CircleSobolev.toContinuousMap_inclusion]
    rw [hm1, hm2]
  rw [hsplit, hpt_ux, smul_eq_mul, hconv_ru, hconv_ρ]
  have hint1 : Integrable (fun y : UnitAddCircle ↦
      ψ ((X t : UnitAddCircle) - y) *
        (circleSobolevRealFun hs (ρ t) y * circleSobolevRealFun hs1 (u t) y)) volume := by
    have hψx := hψ.comp_sub_left (X t : UnitAddCircle)
    have hcont : Continuous (fun y : UnitAddCircle ↦
        circleSobolevRealFun hs (ρ t) y * circleSobolevRealFun hs1 (u t) y) :=
      (continuous_circleSobolevRealFun hs (ρ t)).mul (continuous_circleSobolevRealFun hs1 (u t))
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
    refine Integrable.mono' (hψx.norm.mul_const M)
      (hψx.aestronglyMeasurable.mul hcont.aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM y (mem_univ y)) (norm_nonneg _)
  have hint2 : Integrable (fun y : UnitAddCircle ↦
      circleSobolevRealFun hs1 (u t) (X t : UnitAddCircle) *
        (ψ ((X t : UnitAddCircle) - y) * circleSobolevRealFun hs (ρ t) y)) volume := by
    have hψx := hψ.comp_sub_left (X t : UnitAddCircle)
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
      (continuous_circleSobolevRealFun hs (ρ t)).continuousOn
    have hi : Integrable (fun y : UnitAddCircle ↦
        ψ ((X t : UnitAddCircle) - y) * circleSobolevRealFun hs (ρ t) y) volume := by
      refine Integrable.mono' (hψx.norm.mul_const M)
        (hψx.aestronglyMeasurable.mul
          (continuous_circleSobolevRealFun hs (ρ t)).aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hM y (mem_univ y)) (norm_nonneg _)
    exact hi.const_mul _
  rw [← integral_const_mul, ← integral_sub hint1 hint2]
  have heq_int : ∫ y : UnitAddCircle,
      (ψ ((X t : UnitAddCircle) - y) *
          (circleSobolevRealFun hs (ρ t) y * circleSobolevRealFun hs1 (u t) y) -
        circleSobolevRealFun hs1 (u t) (X t : UnitAddCircle) *
          (ψ ((X t : UnitAddCircle) - y) * circleSobolevRealFun hs (ρ t) y)) =
      ∫ y : UnitAddCircle, ψ ((X t : UnitAddCircle) - y) *
        (circleSobolevRealFun hs1 (u t) y - circleSobolevRealFun hs1 (u t) (X t : UnitAddCircle)) *
        circleSobolevRealFun hs (ρ t) y := by
    congr 1 with y
    ring
  rw [heq_int]
  ring

private lemma velocity_barrier_upper {k : ℝ} {ψ : UnitAddCircle → ℝ} {s : ℝ} {hs : 1 / 2 < s}
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) {G ρ : ℝ → CircleSobolev s ℂ} {u : ℝ → CircleSobolev (s + 1) ℂ}
    (hsol : IsEPASolutionOn k ψ hs (Icc 0 t₁) G ρ u)
    (hψ : Integrable ψ volume) (hψ_nn : ∀ x : UnitAddCircle, 0 ≤ ψ x)
    (sign : ℝ) (hsign : sign = 1 ∨ sign = -1) (x₁ : UnitAddCircle) :
    sign * circleSobolevRealFun (by linarith : 1 / 2 < s + 1) (u t₁) x₁ ≤
      ‖(u 0).toContinuousMap 1 (by linarith : 1 / 2 < s + 1)‖ +
        |k| * circleSobolevMean (ρ 0) * t₁ := by
  have hs1 : 1 / 2 < s + 1 := by linarith
  set U₀ : ℝ := ‖(u 0).toContinuousMap 1 hs1‖
  set K : ℝ := |k| * circleSobolevMean (ρ 0)
  suffices hε : ∀ ε > 0, sign * circleSobolevRealFun hs1 (u t₁) x₁ ≤
      U₀ + (K + ε) * t₁ + ε by
    by_contra! hgt
    set δ := (sign * circleSobolevRealFun hs1 (u t₁) x₁ - (U₀ + K * t₁)) / (t₁ + 2)
    have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hgt) (by linarith)
    have hle := hε δ hδ_pos
    have hlt1 : δ * (t₁ + 1) < δ * (t₁ + 2) := mul_lt_mul_of_pos_left (by linarith) hδ_pos
    have hmul : δ * (t₁ + 2) = sign * circleSobolevRealFun hs1 (u t₁) x₁ - (U₀ + K * t₁) := by
      dsimp [δ]
      field_simp [show t₁ + 2 ≠ 0 by linarith]
    linarith
  intro ε hε_pos
  set B : ℝ → ℝ := fun τ ↦ U₀ + (K + ε) * τ + ε
  by_contra! hgt
  set S : Set ℝ :=
    { τ ∈ Icc 0 t₁ | ∃ y : UnitAddCircle, B τ ≤ sign * circleSobolevRealFun hs1 (u τ) y }
  have ht₁_mem : t₁ ∈ S := ⟨⟨ht₁, le_rfl⟩, x₁, hgt.le⟩
  have hu_map : ContinuousOn (fun τ ↦ circleSobolevRealCMap hs1 (u τ)) (Icc 0 t₁) :=
    (continuous_circleSobolevRealCMap hs1).comp_continuousOn hsol.2.2.2.1
  have hB_cont : Continuous B :=
    (continuous_const.add (continuous_const.mul continuous_id)).add continuous_const
  have hu_ev : ContinuousOn (fun p : ℝ × UnitAddCircle ↦
      sign * circleSobolevRealFun hs1 (u p.1) p.2 - B p.1) (Icc 0 t₁ ×ˢ univ) := by
    have hev : ContinuousOn
        (fun p : ℝ × UnitAddCircle ↦ circleSobolevRealCMap hs1 (u p.1) p.2)
        (Icc 0 t₁ ×ˢ univ) :=
      continuous_eval.comp_continuousOn
        ((hu_map.comp continuousOn_fst fun _ h ↦ (mem_prod.mp h).1).prodMk continuousOn_snd)
    have hre : ContinuousOn
        (fun p : ℝ × UnitAddCircle ↦ circleSobolevRealFun hs1 (u p.1) p.2)
        (Icc 0 t₁ ×ˢ univ) := by
      simpa only [circleSobolevRealCMap_apply] using hev
    exact (continuousOn_const.mul hre).sub (hB_cont.comp continuous_fst).continuousOn
  let P : Set (ℝ × UnitAddCircle) :=
    (Icc 0 t₁ ×ˢ univ) ∩
      (fun p : ℝ × UnitAddCircle ↦ sign * circleSobolevRealFun hs1 (u p.1) p.2 - B p.1) ⁻¹' Ici 0
  have hP_closed : IsClosed P :=
    hu_ev.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_univ) isClosed_Ici
  have hP_compact : IsCompact P :=
    (isCompact_Icc.prod isCompact_univ).of_isClosed_subset hP_closed inter_subset_left
  have hS_eq : S = Prod.fst '' P := by
    ext τ
    constructor
    · rintro ⟨hτ, y, hy⟩
      exact ⟨(τ, y), ⟨⟨hτ, mem_univ y⟩, sub_nonneg.mpr hy⟩, rfl⟩
    · rintro ⟨⟨a, y⟩, ⟨⟨ha, _⟩, hy⟩, rfl⟩
      exact ⟨ha, y, sub_nonneg.mp hy⟩
  have hS_closed : IsClosed S := hS_eq ▸ (hP_compact.image continuous_fst).isClosed
  have hS_ne : S.Nonempty := ⟨t₁, ht₁_mem⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.1⟩
  set tStar : ℝ := sInf S
  have htStar_mem : tStar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hsign_abs : |sign| = 1 := by rcases hsign with rfl | rfl <;> simp
  have hnot_zero : (0 : ℝ) ∉ S := by
    rintro ⟨_, y, hy⟩
    have h0_le : sign * circleSobolevRealFun hs1 (u 0) y ≤ U₀ := by
      calc sign * circleSobolevRealFun hs1 (u 0) y
          ≤ |sign * circleSobolevRealFun hs1 (u 0) y| := le_abs_self _
        _ = |circleSobolevRealFun hs1 (u 0) y| := by rw [abs_mul, hsign_abs, one_mul]
        _ ≤ U₀ := abs_circleSobolevRealFun_le_norm hs1 (u 0) y
    have hB0 : B 0 = U₀ + ε := by dsimp [B]; ring
    linarith
  have htStar_pos : 0 < tStar := lt_of_le_of_ne htStar_mem.1.1 fun h ↦ hnot_zero (h ▸ htStar_mem)
  obtain ⟨xStar, hxStar⟩ := htStar_mem.2
  obtain ⟨X, hX, hXtStar⟩ := hsol.2.2.2.2.2.2.2.2 tStar htStar_mem.1 xStar
  set f : ℝ → ℝ := fun τ ↦ sign * circleSobolevRealFun hs1 (u τ) (X τ : UnitAddCircle) - B τ
  have hf_neg : ∀ τ ∈ Ico 0 tStar, f τ < 0 := by
    intro τ hτ
    by_contra! hle
    have hτ_mem : τ ∈ S :=
      ⟨⟨hτ.1, hτ.2.le.trans htStar_mem.1.2⟩, (X τ : UnitAddCircle), sub_nonneg.mp hle⟩
    exact (csInf_le hS_bdd hτ_mem).not_gt hτ.2
  have hf_tStar_nn : 0 ≤ f tStar := by
    dsimp [f]
    rw [hXtStar]
    exact sub_nonneg.mpr hxStar
  have hdu := hsol.hasDerivWithinAt_u_comp hψ hX htStar_mem.1
  have hB_deriv : HasDerivAt B (K + ε) tStar := by
    have h : HasDerivAt (fun τ ↦ U₀ + (K + ε) * τ + ε) (0 + (K + ε) * 1 + 0) tStar :=
      ((hasDerivAt_const tStar U₀).add ((hasDerivAt_id tStar).const_mul (K + ε))).add
        (hasDerivAt_const tStar ε)
    simpa [B] using h
  set u'_val := -k * circleSobolevRealFun hs
      (CircleSobolev.derivative 1 (by linarith : s + 1 ≤ s + 2) (poissonPotential (ρ tStar)))
      (X tStar : UnitAddCircle) +
    ∫ y : UnitAddCircle, ψ ((X tStar : UnitAddCircle) - y) *
      (circleSobolevRealFun hs1 (u tStar) y -
        circleSobolevRealFun hs1 (u tStar) (X tStar : UnitAddCircle)) *
      circleSobolevRealFun hs (ρ tStar) y
  have hf_deriv : HasDerivWithinAt f (sign * u'_val - (K + ε)) (Icc 0 t₁) tStar :=
    (hdu.const_mul sign).sub hB_deriv.hasDerivWithinAt
  have hf_slope : Tendsto (slope f tStar) (𝓝[<] tStar) (𝓝 (sign * u'_val - (K + ε))) := by
    have hIoo_sub : Ioo 0 tStar ⊆ Icc 0 t₁ := fun τ hτ ↦ ⟨hτ.1.le, hτ.2.le.trans htStar_mem.1.2⟩
    have hd_Ioo := hf_deriv.mono hIoo_sub
    have hts := hasDerivWithinAt_iff_tendsto_slope.mp hd_Ioo
    have hnhds : 𝓝[<] tStar ≤ 𝓝[Ioo 0 tStar \ {tStar}] tStar := by
      refine nhdsWithin_le_of_mem ?_
      filter_upwards [Ioo_mem_nhdsLT htStar_pos] with τ hτ
      exact ⟨hτ, hτ.2.ne⟩
    exact hts.mono_left hnhds
  have hf'_nn : 0 ≤ sign * u'_val - (K + ε) := by
    refine ge_of_tendsto hf_slope ?_
    filter_upwards [Ioo_mem_nhdsLT htStar_pos] with τ hτ
    have hnum : f τ - f tStar < 0 := by linarith [hf_neg τ ⟨hτ.1.le, hτ.2⟩]
    have hden : τ - tStar < 0 := sub_neg.mpr hτ.2
    rw [slope_def_field]
    exact (div_pos_of_neg_of_neg hnum hden).le
  have hle_B_tStar : ∀ y : UnitAddCircle,
      sign * circleSobolevRealFun hs1 (u tStar) y ≤ B tStar := by
    intro y
    have hcont_y : ContinuousWithinAt (fun τ ↦ sign * circleSobolevRealFun hs1 (u τ) y - B τ)
        (Icc 0 t₁) tStar := by
      have hu_y : ContinuousOn (fun τ ↦ circleSobolevRealFun hs1 (u τ) y) (Icc 0 t₁) :=
        ((ContinuousMap.evalCLM ℝ y).continuous.comp_continuousOn hu_map).congr fun τ _ ↦ by
          simp [circleSobolevRealCMap_apply]
      exact ((continuousOn_const.mul hu_y).sub hB_cont.continuousOn) tStar htStar_mem.1
    have hlim_y : Tendsto (fun τ ↦ sign * circleSobolevRealFun hs1 (u τ) y - B τ)
        (𝓝[<] tStar) (𝓝 (sign * circleSobolevRealFun hs1 (u tStar) y - B tStar)) :=
      hcont_y.tendsto.mono_left (nhdsWithin_le_of_mem
        (mem_of_superset (Ioo_mem_nhdsLT htStar_pos)
          fun τ hτ ↦ ⟨hτ.1.le, hτ.2.le.trans htStar_mem.1.2⟩))
    have hle0 : sign * circleSobolevRealFun hs1 (u tStar) y - B tStar ≤ 0 := by
      refine le_of_tendsto hlim_y ?_
      filter_upwards [Ioo_mem_nhdsLT htStar_pos] with τ hτ
      by_contra! hgt_y
      have hτ_mem : τ ∈ S :=
        ⟨⟨hτ.1.le, hτ.2.le.trans htStar_mem.1.2⟩, y, sub_nonneg.mp hgt_y.le⟩
      exact (csInf_le hS_bdd hτ_mem).not_gt hτ.2
    linarith
  have hreg_tStar := hsol.2.2.2.2.1 tStar htStar_mem.1
  have hpois_le : sign * (-k * circleSobolevRealFun hs
      (CircleSobolev.derivative 1 (by linarith : s + 1 ≤ s + 2) (poissonPotential (ρ tStar)))
      (X tStar : UnitAddCircle)) ≤ K := by
    calc sign * (-k * circleSobolevRealFun hs
          (CircleSobolev.derivative 1 (by linarith : s + 1 ≤ s + 2) (poissonPotential (ρ tStar)))
          (X tStar : UnitAddCircle))
        ≤ |sign * (-k * circleSobolevRealFun hs
            (CircleSobolev.derivative 1 (by linarith : s + 1 ≤ s + 2) (poissonPotential (ρ tStar)))
            (X tStar : UnitAddCircle))| := le_abs_self _
      _ = |k| * |circleSobolevRealFun hs
            (CircleSobolev.derivative 1 (by linarith : s + 1 ≤ s + 2) (poissonPotential (ρ tStar)))
            (X tStar : UnitAddCircle)| := by
          rw [abs_mul, hsign_abs, one_mul, abs_mul, abs_neg]
      _ ≤ |k| * circleSobolevMean (ρ tStar) :=
          mul_le_mul_of_nonneg_left (abs_deriv_poissonPotential_le hs hreg_tStar.2.1 _)
            (abs_nonneg k)
      _ = K := by rw [hreg_tStar.2.2.2]
  have hint_np : sign * ∫ y : UnitAddCircle, ψ ((X tStar : UnitAddCircle) - y) *
      (circleSobolevRealFun hs1 (u tStar) y -
        circleSobolevRealFun hs1 (u tStar) (X tStar : UnitAddCircle)) *
      circleSobolevRealFun hs (ρ tStar) y ≤ 0 := by
    rw [← integral_const_mul]
    refine integral_nonpos fun y ↦ ?_
    have hdiff_np : sign * circleSobolevRealFun hs1 (u tStar) y -
        sign * circleSobolevRealFun hs1 (u tStar) (X tStar : UnitAddCircle) ≤ 0 := by
      have h1 := hle_B_tStar y
      rw [← hXtStar] at hxStar
      linarith
    have hmul_np : sign * (ψ ((X tStar : UnitAddCircle) - y) *
        (circleSobolevRealFun hs1 (u tStar) y -
          circleSobolevRealFun hs1 (u tStar) (X tStar : UnitAddCircle)) *
        circleSobolevRealFun hs (ρ tStar) y) =
        ψ ((X tStar : UnitAddCircle) - y) *
          (sign * circleSobolevRealFun hs1 (u tStar) y -
            sign * circleSobolevRealFun hs1 (u tStar) (X tStar : UnitAddCircle)) *
          circleSobolevRealFun hs (ρ tStar) y := by ring
    rw [hmul_np]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (hψ_nn _) hdiff_np) (hreg_tStar.2.1.2 y)
  have hcomb : sign * u'_val ≤ K := by
    dsimp [u'_val]
    rw [mul_add]
    linarith
  linarith

/-- **Uniform $L^\infty$ velocity growth bound**: along any EPA solution on a set $I$ containing
$[0, t]$ ($t \ge 0$) with nonnegative integrable alignment kernel $\psi \ge 0$,
$$
  |u(t, x)| \le \|u(0)\|_{C(\mathbb{T})} + |k|\,\mathrm{mean}(\rho(0))\,t
  \qquad \forall x \in \mathbb{T}.
$$ -/
theorem IsEPASolutionOn.velocity_abs_le {k : ℝ} {ψ : UnitAddCircle → ℝ}
    {s : ℝ} {hs : 1 / 2 < s} {I : Set ℝ}
    {G ρ : ℝ → CircleSobolev s ℂ} {u : ℝ → CircleSobolev (s + 1) ℂ}
    (hsol : IsEPASolutionOn k ψ hs I G ρ u) (hψ : Integrable ψ volume)
    (hψ_nn : ∀ x : UnitAddCircle, 0 ≤ ψ x) {t : ℝ} (ht : 0 ≤ t) (hsub : Icc 0 t ⊆ I)
    (x : UnitAddCircle) :
    |circleSobolevRealFun (by linarith : 1 / 2 < s + 1) (u t) x| ≤
      ‖(u 0).toContinuousMap 1 (by linarith : 1 / 2 < s + 1)‖ +
        |k| * circleSobolevMean (ρ 0) * t := by
  have hsol_cc := hsol.mono (mem_Icc.mpr ⟨le_rfl, ht⟩) hsub
  have hup := velocity_barrier_upper ht hsol_cc hψ hψ_nn 1 (Or.inl rfl) x
  have hlo := velocity_barrier_upper ht hsol_cc hψ hψ_nn (-1) (Or.inr rfl) x
  rw [one_mul] at hup
  rw [neg_one_mul] at hlo
  exact abs_le.mpr ⟨by linarith, hup⟩

private noncomputable def sobolevPairing (s : ℝ) (hs : 1 / 2 < s) :
    CircleSobolev (s - 1) ℂ →L[ℝ] CircleSobolev s ℂ →L[ℝ] ℝ :=
  let toDual : CircleSobolev (s - 1) ℂ ≃ₗᵢ[ℂ] CircleSobolev (-(s - 1)) ℂ :=
    CircleSobolev.weightEquiv (s - 1) (-(s - 1)) ℂ
  let incl : CircleSobolev s ℂ →ₗ[ℂ] CircleSobolev (-(s - 1)) ℂ :=
    (CircleSobolev.inclusion (by linarith : -(s - 1) ≤ s)).toLinearMap
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ
      (fun a b ↦ (@inner ℂ _ _ (toDual a) (incl b)).re)
      (fun a₁ a₂ b ↦ by simp [map_add, inner_add_left])
      (fun r a b ↦ by
        rw [LinearMapClass.map_smul_of_tower, ← Complex.coe_smul, inner_smul_left,
          Complex.conj_ofReal, Complex.re_ofReal_mul, smul_eq_mul])
      (fun a b₁ b₂ ↦ by simp [map_add, inner_add_right])
      (fun r a b ↦ by
        rw [LinearMapClass.map_smul_of_tower, ← Complex.coe_smul, inner_smul_right,
          Complex.re_ofReal_mul, smul_eq_mul]))
    1
    (fun a b ↦ by
      have h1 : |(@inner ℂ _ _ (toDual a) (incl b)).re| ≤
          ‖@inner ℂ _ _ (toDual a) (incl b)‖ :=
        Complex.abs_re_le_norm _
      have h2 := norm_inner_le_norm (𝕜 := ℂ) (toDual a) (incl b)
      have h3 : ‖toDual a‖ = ‖a‖ :=
        (CircleSobolev.weightEquiv (s - 1) (-(s - 1)) ℂ).norm_map a
      have h4 : ‖incl b‖ ≤ ‖b‖ := CircleSobolev.norm_inclusion_le (by linarith) b
      calc ‖(@inner ℂ _ _ (toDual a) (incl b)).re‖
          = |(@inner ℂ _ _ (toDual a) (incl b)).re| := Real.norm_eq_abs _
        _ ≤ ‖@inner ℂ _ _ (toDual a) (incl b)‖ := h1
        _ ≤ ‖toDual a‖ * ‖incl b‖ := h2
        _ ≤ ‖a‖ * ‖b‖ := by rw [h3]; exact mul_le_mul_of_nonneg_left h4 (norm_nonneg a)
        _ = 1 * ‖a‖ * ‖b‖ := by ring)

private lemma sobolevPairing_summable {s : ℝ} (hs : 1 / 2 < s)
    (a : CircleSobolev (s - 1) ℂ) (b : CircleSobolev s ℂ) :
    Summable fun n : ℤ ↦ star (a.coeff n) * b.coeff n := by
  have ha := (CircleSobolev.hasSum_sq_weight_mul_norm_coeff a).summable
  have hb := (CircleSobolev.hasSum_sq_weight_mul_norm_coeff b).summable
  have hdom : Summable fun n : ℤ ↦
      ((CircleSobolev.weight (s - 1) n * ‖a.coeff n‖) ^ 2 +
        (CircleSobolev.weight s n * ‖b.coeff n‖) ^ 2) / 2 :=
    (ha.add hb).div_const 2
  refine Summable.of_norm_bounded hdom fun n ↦ ?_
  have hw1 : (1 : ℝ) ≤ CircleSobolev.weight (s - 1) n * CircleSobolev.weight s n := by
    rw [← CircleSobolev.weight_add, CircleSobolev.weight_def]
    exact Real.one_le_rpow (by linarith [abs_nonneg (n : ℝ)]) (by linarith)
  have hn : ‖star (a.coeff n) * b.coeff n‖ = ‖a.coeff n‖ * ‖b.coeff n‖ := by
    rw [norm_mul, norm_star]
  calc ‖star (a.coeff n) * b.coeff n‖
      = 1 * (‖a.coeff n‖ * ‖b.coeff n‖) := by rw [hn, one_mul]
    _ ≤ (CircleSobolev.weight (s - 1) n * CircleSobolev.weight s n) *
          (‖a.coeff n‖ * ‖b.coeff n‖) :=
        mul_le_mul_of_nonneg_right hw1 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (CircleSobolev.weight (s - 1) n * ‖a.coeff n‖) *
          (CircleSobolev.weight s n * ‖b.coeff n‖) := by ring
    _ ≤ ((CircleSobolev.weight (s - 1) n * ‖a.coeff n‖) ^ 2 +
          (CircleSobolev.weight s n * ‖b.coeff n‖) ^ 2) / 2 := by
        linarith [two_mul_le_add_sq (CircleSobolev.weight (s - 1) n * ‖a.coeff n‖)
          (CircleSobolev.weight s n * ‖b.coeff n‖)]

private lemma sobolevPairing_apply {s : ℝ} (hs : 1 / 2 < s)
    (a : CircleSobolev (s - 1) ℂ) (b : CircleSobolev s ℂ) :
    sobolevPairing s hs a b =
      ∑' n : ℤ, (star (a.coeff n) * b.coeff n).re := by
  have h0 : sobolevPairing s hs a b =
      (@inner ℂ _ _ (CircleSobolev.weightEquiv (s - 1) (-(s - 1)) ℂ a)
        (CircleSobolev.inclusion (by linarith : -(s - 1) ≤ s) b)).re := rfl
  rw [h0, CircleSobolev.inner_weightEquiv_neg]
  have heq : (fun n : ℤ ↦ @inner ℂ _ _ (a.coeff n)
      ((CircleSobolev.inclusion (by linarith : -(s - 1) ≤ s) b).coeff n)) =
      fun n : ℤ ↦ star (a.coeff n) * b.coeff n := by
    ext n
    simp [mul_comm]
  rw [heq, ← Complex.reCLM_apply, Complex.reCLM.map_tsum (sobolevPairing_summable hs a b)]
  rfl

private lemma sobolevPairing_inclusion_eq_integral {s : ℝ} (hs : 1 / 2 < s)
    {a b : CircleSobolev s ℂ} (ha : IsRealCircleSobolev s a) (hb : IsRealCircleSobolev s b) :
    sobolevPairing s hs (CircleSobolev.inclusion (by linarith : s - 1 ≤ s) a) b =
      ∫ x : UnitAddCircle, circleSobolevRealFun hs a x * circleSobolevRealFun hs b x := by
  rw [sobolevPairing_apply]
  have hsum : (∑' n : ℤ, star ((CircleSobolev.inclusion (by linarith : s - 1 ≤ s) a).coeff n) *
      b.coeff n) = (circleSobolevMul hs a b).coeff 0 := by
    rw [circleSobolevMul_def,
      CircleSobolev.coeff_convolution_apply hs (ContinuousLinearMap.mul ℂ ℂ) a b 0]
    refine tsum_congr fun n ↦ ?_
    simp [ha n, zero_sub]
  have hre : (∑' n : ℤ, (star ((CircleSobolev.inclusion (by linarith : s - 1 ≤ s) a).coeff n) *
      b.coeff n).re) = ((circleSobolevMul hs a b).coeff 0).re := by
    rw [← hsum]
    have hsumm :=
      sobolevPairing_summable hs (CircleSobolev.inclusion (by linarith : s - 1 ≤ s) a) b
    simpa [Complex.reCLM_apply] using (Complex.reCLM.map_tsum hsumm).symm
  rw [hre, ← circleSobolevMean_apply, ← integral_circleSobolevRealFun_eq_mean hs]
  congr 1 with x
  exact circleSobolevRealFun_circleSobolevMul hs ha hb x

private lemma sobolevPairing_neg_deriv_inclusion {s : ℝ} (hs : 1 / 2 < s)
    {m : CircleSobolev s ℂ} (hm : IsRealCircleSobolev s m)
    {v : CircleSobolev (s + 1) ℂ} (hv : IsRealCircleSobolev (s + 1) v) :
    sobolevPairing s hs (-CircleSobolev.derivative 1 (by linarith : (s - 1) + 1 ≤ s) m)
      (CircleSobolev.inclusion (by linarith : s ≤ s + 1) v) =
      ∫ x : UnitAddCircle, circleSobolevRealFun hs m x *
        circleSobolevRealFun hs (CircleSobolev.derivative 1 le_rfl v) x := by
  have hdv : IsRealCircleSobolev s (CircleSobolev.derivative 1 le_rfl v) :=
    isRealCircleSobolev_derivative le_rfl hv
  rw [← sobolevPairing_inclusion_eq_integral hs hm hdv, sobolevPairing_apply, sobolevPairing_apply]
  refine tsum_congr fun n ↦ ?_
  congr 1
  simp only [CircleSobolev.coeff_neg, Pi.neg_apply, CircleSobolev.coeff_derivative,
    CircleSobolev.coeff_inclusion, smul_eq_mul, star_neg, star_mul', Complex.star_def,
    Complex.ofReal_one, div_one, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
  ring

private lemma sobolevPairing_real_deriv_poisson {s : ℝ} (hs : 1 / 2 < s)
    (ρ : CircleSobolev s ℂ) :
    sobolevPairing s hs (CircleSobolev.inclusion (by linarith : s - 1 ≤ s) ρ)
      (CircleSobolev.derivative 1 (by linarith : s + 1 ≤ s + 2) (poissonPotential ρ)) = 0 := by
  rw [sobolevPairing_apply]
  calc ∑' n : ℤ, (star ((CircleSobolev.inclusion (by linarith : s - 1 ≤ s) ρ).coeff n) *
          (CircleSobolev.derivative 1 (by linarith : s + 1 ≤ s + 2)
            (poissonPotential ρ)).coeff n).re
      = ∑' _ : ℤ, (0 : ℝ) := tsum_congr fun n ↦ by
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · simp only [CircleSobolev.coeff_inclusion, CircleSobolev.coeff_derivative,
            coeff_poissonPotential, hn, ↓reduceIte, smul_eq_mul, Complex.ofReal_one, div_one]
          have hconj : star (ρ.coeff n) * ρ.coeff n = ((‖ρ.coeff n‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
          have hmul : star (ρ.coeff n) *
              (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
                (((2 * Real.pi * n : ℝ) ^ 2 : ℂ)⁻¹ * ρ.coeff n)) =
              (((2 * Real.pi * (n : ℝ) * ((2 * Real.pi * (n : ℝ)) ^ 2)⁻¹ *
                ‖ρ.coeff n‖ ^ 2 : ℝ) : ℂ) * Complex.I) := by
            calc star (ρ.coeff n) *
                  (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
                    (((2 * Real.pi * n : ℝ) ^ 2 : ℂ)⁻¹ * ρ.coeff n))
                = (2 * (Real.pi : ℂ) * (n : ℂ) * ((2 * Real.pi * n : ℝ) ^ 2 : ℂ)⁻¹ *
                    (star (ρ.coeff n) * ρ.coeff n)) * Complex.I := by ring
              _ = (2 * (Real.pi : ℂ) * (n : ℂ) * ((2 * Real.pi * n : ℝ) ^ 2 : ℂ)⁻¹ *
                    ((‖ρ.coeff n‖ ^ 2 : ℝ) : ℂ)) * Complex.I := by rw [hconj]
              _ = (((2 * Real.pi * (n : ℝ) * ((2 * Real.pi * (n : ℝ)) ^ 2)⁻¹ *
                    ‖ρ.coeff n‖ ^ 2 : ℝ) : ℂ) * Complex.I) := by push_cast; rfl
          rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
            Complex.I_im]
          ring
    _ = 0 := tsum_zero

/-- **Total momentum conservation**: for any symmetric integrable kernel $\psi(-z) = \psi(z)$ on
$\mathbb{T}$, the total momentum $\int_{\mathbb{T}} \rho(t, x)\,u(t, x)\,dx$ is conserved along any
EPA solution on a convex time set $I$. -/
theorem IsEPASolutionOn.integral_rho_mul_u_eq {k : ℝ} {ψ : UnitAddCircle → ℝ}
    {s : ℝ} {hs : 1 / 2 < s} {I : Set ℝ} (hI : Convex ℝ I)
    {G ρ : ℝ → CircleSobolev s ℂ} {u : ℝ → CircleSobolev (s + 1) ℂ}
    (hsol : IsEPASolutionOn k ψ hs I G ρ u) (hψ : Integrable ψ volume)
    (hψ_symm : ∀ z : UnitAddCircle, ψ (-z) = ψ z) {t : ℝ} (ht : t ∈ I) :
    ∫ x : UnitAddCircle,
      circleSobolevRealFun hs (ρ t) x *
        circleSobolevRealFun (by linarith : 1 / 2 < s + 1) (u t) x =
    ∫ x : UnitAddCircle,
      circleSobolevRealFun hs (ρ 0) x *
        circleSobolevRealFun (by linarith : 1 / 2 < s + 1) (u 0) x := by
  have hs1 : 1 / 2 < s + 1 := by linarith
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  let M : ℝ → ℝ := fun τ ↦
    sobolevPairing s hs (CircleSobolev.inclusion (by linarith : s - 1 ≤ s) (ρ τ))
      (CircleSobolev.inclusion (by linarith : s ≤ s + 1) (u τ))
  have hM_eq : ∀ τ ∈ I, M τ = ∫ x : UnitAddCircle,
      circleSobolevRealFun hs (ρ τ) x * circleSobolevRealFun hs1 (u τ) x := by
    intro τ hτ
    have hreg := hsol.2.2.2.2.1 τ hτ
    have hu_s : IsRealCircleSobolev s (CircleSobolev.inclusion (by linarith : s ≤ s + 1) (u τ)) :=
      fun n ↦ by simpa using hreg.2.2.1 n
    rw [show M τ = sobolevPairing s hs (CircleSobolev.inclusion (by linarith : s - 1 ≤ s) (ρ τ))
        (CircleSobolev.inclusion (by linarith : s ≤ s + 1) (u τ)) from rfl]
    rw [sobolevPairing_inclusion_eq_integral hs hreg.2.1.1 hu_s]
    congr 1 with x
    simp [circleSobolevRealFun_apply, CircleSobolev.toContinuousMap_inclusion]
  have hM_deriv : ∀ τ ∈ I, HasDerivWithinAt M 0 I τ := by
    intro τ hτ
    have hreg := hsol.2.2.2.2.1 τ hτ
    have hpde := hsol.2.2.2.2.2.2.1 τ hτ
    have hρr : IsRealCircleSobolev s (ρ τ) := hreg.2.1.1
    have hur : IsRealCircleSobolev (s + 1) (u τ) := hreg.2.2.1
    have hu_s : IsRealCircleSobolev s (CircleSobolev.inclusion (by linarith : s ≤ s + 1) (u τ)) :=
      fun n ↦ by simpa using hur n
    have hdu_r : IsRealCircleSobolev s (CircleSobolev.derivative 1 le_rfl (u τ)) :=
      isRealCircleSobolev_derivative le_rfl hur
    have hρ_pair : HasDerivWithinAt
        (fun r ↦ sobolevPairing s hs (CircleSobolev.inclusion (by linarith : s - 1 ≤ s) (ρ r)))
        (sobolevPairing s hs (-CircleSobolev.derivative 1 (by linarith : (s - 1) + 1 ≤ s)
          (circleSobolevMul hs (ρ τ) (CircleSobolev.inclusion (by linarith : s ≤ s + 1) (u τ)))))
        I τ :=
      (sobolevPairing s hs).hasFDerivAt.comp_hasDerivWithinAt τ hpde.2.1
    have hprod := hρ_pair.clm_apply hpde.2.2
    refine hprod.congr_deriv ?_
    set u_s := CircleSobolev.inclusion (by linarith : s ≤ s + 1) (u τ)
    set ux := CircleSobolev.derivative 1 le_rfl (u τ)
    set ru := circleSobolevMul hs (ρ τ) u_s
    set Φx := CircleSobolev.derivative 1 (by linarith : s + 1 ≤ s + 2) (poissonPotential (ρ τ))
    have hru_r : IsRealCircleSobolev s ru := isRealCircleSobolev_circleSobolevMul hs hρr hu_s
    have hcs : circleConvOp ψ (ρ τ) = circleConvSobolev hψ (ρ τ) := by
      ext n
      simp
    have hconv_r : IsRealCircleSobolev s (circleConvOp ψ (ρ τ)) :=
      hcs ▸ isRealCircleSobolev_circleConvSobolev hψ hρr
    have h1 : sobolevPairing s hs
        (-CircleSobolev.derivative 1 (by linarith : (s - 1) + 1 ≤ s) ru) u_s =
        ∫ x : UnitAddCircle, circleSobolevRealFun hs ru x * circleSobolevRealFun hs ux x :=
      sobolevPairing_neg_deriv_inclusion hs hru_r hur
    have h2 : sobolevPairing s hs (CircleSobolev.inclusion (by linarith : s - 1 ≤ s) (ρ τ))
        (circleSobolevMul hs u_s ux) =
        ∫ x : UnitAddCircle, circleSobolevRealFun hs ru x * circleSobolevRealFun hs ux x := by
      rw [sobolevPairing_inclusion_eq_integral hs hρr
        (isRealCircleSobolev_circleSobolevMul hs hu_s hdu_r)]
      congr 1 with x
      rw [circleSobolevRealFun_circleSobolevMul hs hu_s hdu_r,
        circleSobolevRealFun_circleSobolevMul hs hρr hu_s]
      ring
    have h3 : sobolevPairing s hs (CircleSobolev.inclusion (by linarith : s - 1 ≤ s) (ρ τ))
        ((k : ℂ) • Φx) = 0 := by
      rw [Complex.coe_smul, map_smul, sobolevPairing_real_deriv_poisson hs (ρ τ), smul_zero]
    have h4 : sobolevPairing s hs (CircleSobolev.inclusion (by linarith : s - 1 ≤ s) (ρ τ))
        (circleSobolevMul hs u_s (circleConvOp ψ (ρ τ))) =
        sobolevPairing s hs (CircleSobolev.inclusion (by linarith : s - 1 ≤ s) ru)
          (circleConvOp ψ (ρ τ)) := by
      rw [sobolevPairing_inclusion_eq_integral hs hρr
          (isRealCircleSobolev_circleSobolevMul hs hu_s hconv_r),
        sobolevPairing_inclusion_eq_integral hs hru_r hconv_r]
      congr 1 with x
      rw [circleSobolevRealFun_circleSobolevMul hs hu_s hconv_r,
        circleSobolevRealFun_circleSobolevMul hs hρr hu_s]
      ring
    have hψ_star : ∀ n : ℤ,
        star (∫ y : UnitAddCircle, fourier (-n) y • (ψ y : ℂ)) =
          ∫ y : UnitAddCircle, fourier (-n) y • (ψ y : ℂ) := fun n ↦ by
      simp only [smul_eq_mul, Complex.star_def, ← integral_conj]
      rw [← integral_neg_eq_self (fun y : UnitAddCircle ↦
        (starRingEnd ℂ) (fourier (-n) y * (ψ y : ℂ))) volume]
      congr 1 with y
      obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective y
      have hfour : (starRingEnd ℂ) ((fourier (T := 1) (-n) (-(z : UnitAddCircle)) : ℂ)) =
          (fourier (T := 1) (-n) (z : UnitAddCircle) : ℂ) := by
        rw [← QuotientAddGroup.mk_neg, fourier_coe_apply, fourier_coe_apply, ← Complex.exp_conj]
        congr 1
        simp only [map_div₀, map_mul, map_neg, map_ofNat, map_intCast, Complex.conj_ofReal,
          Complex.conj_I, Complex.ofReal_neg]
        ring
      rw [map_mul, Complex.conj_ofReal, hfour, hψ_symm (z : UnitAddCircle)]
    have h5 : sobolevPairing s hs (CircleSobolev.inclusion (by linarith : s - 1 ≤ s) (ρ τ))
        (circleConvOp ψ ru) =
        sobolevPairing s hs (CircleSobolev.inclusion (by linarith : s - 1 ≤ s) ru)
          (circleConvOp ψ (ρ τ)) := by
      rw [sobolevPairing_apply, sobolevPairing_apply]
      refine tsum_congr fun n ↦ ?_
      simp only [CircleSobolev.coeff_inclusion, coeff_circleConvOp]
      rw [← Complex.conj_re, ← Complex.star_def, star_mul', star_mul', star_star, hψ_star n]
      congr 1
      ring
    simp only [map_add, map_sub]
    rw [(sobolevPairing s hs (CircleSobolev.inclusion (by linarith : s - 1 ≤ s) (ρ τ))).map_neg]
    linarith [h1, h2, h3, h4, h5]
  have hM_cont : ContinuousOn M I := fun τ hτ ↦ (hM_deriv τ hτ).continuousWithinAt
  have hmono : MonotoneOn M I := monotoneOn_of_hasDerivWithinAt_nonneg hI hM_cont
    (fun τ hτ ↦ (hM_deriv τ (interior_subset hτ)).mono interior_subset) (fun _ _ ↦ le_rfl)
  have hanti : AntitoneOn M I := antitoneOn_of_hasDerivWithinAt_nonpos hI hM_cont
    (fun τ hτ ↦ (hM_deriv τ (interior_subset hτ)).mono interior_subset) (fun _ _ ↦ le_rfl)
  have hMt : M t = M 0 := by
    rcases le_total 0 t with h0t | ht0
    · exact le_antisymm (hanti hsol.1 ht h0t) (hmono hsol.1 ht h0t)
    · exact le_antisymm (hmono ht hsol.1 ht0) (hanti ht hsol.1 ht0)
  rw [← hM_eq t ht, ← hM_eq 0 hsol.1, hMt]

end VelocityAndMomentum

end EulerPoissonAlignment
