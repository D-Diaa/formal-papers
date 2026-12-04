module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Sobolev.Circle.Algebra
public import TauCeti.Analysis.Sobolev.Circle.Derivative

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Periodic Euler–Poisson–Alignment System: Definitions, Convolution, and Core API

Canonical definitions and foundational theory under standard Lean axioms for the one-dimensional
periodic Euler–Poisson–alignment (EPA) system on the unit circle
$\mathbb{T} = \mathbb{R}/\mathbb{Z}$ (`UnitAddCircle`) equipped with Lebesgue / normalized Haar
probability measure `volume`, using the Fourier-coefficient Sobolev spaces
`TauCeti.CircleSobolev s ℂ` ($s > 1/2$).

Working in both physical Eulerian variables $(\rho, u)$ and reformulated variables $(G, \rho, u)$
with $G = u_x + \psi * \rho$:
$$
  \rho_t + (\rho u)_x = 0, \qquad
  u_t + u u_x = -k \Phi_x + \psi * (\rho u) - u (\psi * \rho), \qquad
  -\Phi_{xx} = \rho - c,
$$
and equivalently
$$
  G_t + (Gu)_x = k(\rho - c), \qquad
  \rho_t + (\rho u)_x = 0, \qquad
  u_x = G - \psi * \rho,
$$
where $c = \int_{\mathbb{T}} \rho_0(x)\,dx$ is the conserved background mean density, this module
introduces periodic convolution, real-valued and nonnegative circle Sobolev elements, mean
compatibility, circle Sobolev products, zero-mean Poisson potentials, $L^1 * H^s$ convolution in
`CircleSobolev`, characteristic and Eulerian PDE solution predicates, maximal lifespans, the
Beale–Kato–Majda continuation criterion, and steady-state and nonnegativity witnesses.

## Main declarations

- `EulerPoissonAlignment.circleConv`: periodic convolution
  $(\psi * f)(x) = \int_{\mathbb{T}} \psi(x - y) f(y)\,dy$ on `UnitAddCircle`, with
  `circleConv_def`, `circleConv_zero_right`, `circleConv_const_right`, `circleConv_const_left`,
  `circleConv_mono`, `circleConv_bounds_of_bounded`, `continuous_circleConv`, and
  `continuousOn_circleConv_comp`.
- `EulerPoissonAlignment.IsRealCircleSobolev`, `EulerPoissonAlignment.circleSobolevRealFun`,
  `EulerPoissonAlignment.IsNonnegCircleSobolev`, `EulerPoissonAlignment.circleSobolevMean`,
  `EulerPoissonAlignment.IsMeanCompatible`:
  real-valued and nonnegative elements of `TauCeti.CircleSobolev s ℂ` ($s > 1/2$), their continuous
  representatives, mean values, and mean-value compatibility $\mathrm{mean}(G) = (\int \psi)\,
  \mathrm{mean}(\rho)$ for $u_x = G - \psi * \rho$.
- `EulerPoissonAlignment.circleSobolevMul`, `EulerPoissonAlignment.poissonPotential`,
  `EulerPoissonAlignment.circleConvOp`, `EulerPoissonAlignment.circleConvSobolev`,
  `EulerPoissonAlignment.initialGFromVelocity`:
  pointwise-compatible $H^s$ product, zero-mean periodic Poisson potential solving
  $-\partial_x^2 \Phi = \rho - \widehat{\rho}(0)$, $L^1 * H^s \to H^s$ Fourier-multiplier
  convolution, and canonical initial effective flux $G_0 = (u_0)_x + \psi * \rho_0$.
- `EulerPoissonAlignment.IsEPACharacteristic`, `EulerPoissonAlignment.IsEPASolutionOn`,
  `EulerPoissonAlignment.IsGlobalEPASolution`, `EulerPoissonAlignment.maximalLifespanInterval`,
  `EulerPoissonAlignment.IsMaximalEPASolution`: 1D periodic EPA solution predicates
  (coupling the Eulerian $(G, \rho)$ PDEs in $H^{s-1}$, the momentum PDE for $u$ in $H^s$,
  and characteristic ODEs) and maximal lifespan interval.
- `EulerPoissonAlignment.IsEPASolutionOn.mono`,
  `EulerPoissonAlignment.IsEPASolutionOn.isMeanCompatible`,
  `EulerPoissonAlignment.IsMaximalEPASolution.isGlobalEPASolution_of_eq_top`,
  `EulerPoissonAlignment.IsMaximalEPASolution.eq_top_of_bdd`: interval monotonicity, necessity of
  mean compatibility, and the Beale–Kato–Majda continuation criterion under standard Lean axioms.
- `EulerPoissonAlignment.steadyStateG`, `EulerPoissonAlignment.steadyStateRho`,
  `EulerPoissonAlignment.steadyStateU`, `EulerPoissonAlignment.isMeanCompatible_steadyState`,
  `EulerPoissonAlignment.isGlobalEPASolution_steadyState`,
  `EulerPoissonAlignment.isMaximalEPASolution_steadyState`,
  `EulerPoissonAlignment.not_isNonnegCircleSobolev_neg_const`,
  `EulerPoissonAlignment.not_isGlobalEPASolution_neg_const`: positive steady-state and negative
  nonnegativity witnesses under standard Lean axioms.
-/

public noncomputable section

open MeasureTheory Set Filter Topology TauCeti
open scoped ENNReal

namespace EulerPoissonAlignment

private lemma volume_unitAddCircle_eq_haar :
    (volume : Measure UnitAddCircle) = (AddCircle.haarAddCircle : Measure UnitAddCircle) := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

/-! ### Periodic Convolution on `UnitAddCircle` -/

section PeriodicConvolution

/-- Periodic convolution $(\psi * f)(x) = \int_{\mathbb{T}} \psi(x - y) f(y)\,dy$ on
`UnitAddCircle` with respect to normalized Lebesgue / Haar measure `volume`. -/
def circleConv (ψ f : UnitAddCircle → ℝ) (x : UnitAddCircle) : ℝ :=
  ∫ y : UnitAddCircle, ψ (x - y) * f y

/-- Functional definitional equality for `circleConv`. -/
lemma circleConv_def (ψ f : UnitAddCircle → ℝ) :
    circleConv ψ f = fun x : UnitAddCircle ↦ ∫ y : UnitAddCircle, ψ (x - y) * f y := (rfl)

/-- Pointwise evaluation formula for `circleConv`. -/
@[grind =]
lemma circleConv_apply (ψ f : UnitAddCircle → ℝ) (x : UnitAddCircle) :
    circleConv ψ f x = ∫ y : UnitAddCircle, ψ (x - y) * f y := (rfl)

/-- Convolution with the zero function on the right vanishes identically. -/
@[simp]
lemma circleConv_zero_right (ψ : UnitAddCircle → ℝ) (x : UnitAddCircle) :
    circleConv ψ 0 x = 0 := by
  simp [circleConv_apply]

/-- Convolution with a constant function on the right multiplies the integral of the kernel. -/
@[simp]
lemma circleConv_const_right (ψ : UnitAddCircle → ℝ) (c : ℝ) (x : UnitAddCircle) :
    circleConv ψ (fun _ ↦ c) x = c * ∫ y : UnitAddCircle, ψ y := by
  rw [circleConv_apply, integral_mul_const, mul_comm]
  congr 1
  exact integral_sub_left_eq_self ψ (volume : Measure UnitAddCircle) x

/-- Convolution with a constant kernel on the left multiplies the integral of the density. -/
@[simp]
lemma circleConv_const_left (m : ℝ) (ρ : UnitAddCircle → ℝ) (x : UnitAddCircle) :
    circleConv (fun _ ↦ m) ρ x = m * ∫ y : UnitAddCircle, ρ y := by
  rw [circleConv_apply, integral_const_mul]

private lemma integrable_psi_sub_mul {ψ ρ : UnitAddCircle → ℝ}
    (hψ : Integrable ψ volume) (hρ : Continuous ρ) (x : UnitAddCircle) :
    Integrable (fun y : UnitAddCircle ↦ ψ (x - y) * ρ y) volume := by
  have hψx : Integrable (fun y : UnitAddCircle ↦ ψ (x - y)) volume :=
    hψ.comp_sub_left x
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hρ.continuousOn
  refine Integrable.mono' (hψx.norm.mul_const M)
    (hψx.aestronglyMeasurable.mul hρ.aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hM y (mem_univ y)) (norm_nonneg _)

/-- Monotonicity of `circleConv` with respect to both the kernel and a nonnegative profile. -/
theorem circleConv_mono {ψ₁ ψ₂ ρ₁ ρ₂ : UnitAddCircle → ℝ} {x : UnitAddCircle}
    (hψ : ∀ y, ψ₁ y ≤ ψ₂ y) (hρ : ∀ y, ρ₁ y ≤ ρ₂ y)
    (hρ₁_nn : ∀ y, 0 ≤ ρ₁ y) (hψ₂_nn : ∀ y, 0 ≤ ψ₂ y)
    (h1 : Integrable (fun y ↦ ψ₁ (x - y) * ρ₁ y) volume)
    (h2 : Integrable (fun y ↦ ψ₂ (x - y) * ρ₂ y) volume) :
    circleConv ψ₁ ρ₁ x ≤ circleConv ψ₂ ρ₂ x := by
  refine integral_mono h1 h2 fun y ↦ ?_
  calc ψ₁ (x - y) * ρ₁ y ≤ ψ₂ (x - y) * ρ₁ y :=
        mul_le_mul_of_nonneg_right (hψ (x - y)) (hρ₁_nn y)
    _ ≤ ψ₂ (x - y) * ρ₂ y :=
        mul_le_mul_of_nonneg_left (hρ y) (hψ₂_nn (x - y))

/-- Pointwise lower and upper bounds on `circleConv ψ ρ` for a bounded integrable kernel
$\psi_{\min} \le \psi \le \psi_{\max}$ and a nonnegative integrable profile $\rho$ of total mass
$c = \int_{\mathbb{T}} \rho$. -/
theorem circleConv_bounds_of_bounded {ψ ρ : UnitAddCircle → ℝ} {ψMin ψMax c : ℝ}
    (hψ : Integrable ψ volume) (hρ : Integrable ρ volume)
    (hρ_nn : ∀ y, 0 ≤ ρ y) (hρ_int : ∫ y : UnitAddCircle, ρ y = c)
    (hψ_lo : ∀ y, ψMin ≤ ψ y) (hψ_hi : ∀ y, ψ y ≤ ψMax) (x : UnitAddCircle) :
    ψMin * c ≤ circleConv ψ ρ x ∧ circleConv ψ ρ x ≤ ψMax * c := by
  have hψ_bdd : ∀ y, |ψ (x - y)| ≤ max |ψMin| |ψMax| := fun y ↦ by
    rw [abs_le]
    constructor
    · exact (neg_le_neg (le_max_left |ψMin| |ψMax|)).trans
        ((neg_abs_le ψMin).trans (hψ_lo (x - y)))
    · exact (hψ_hi (x - y)).trans ((le_abs_self ψMax).trans (le_max_right |ψMin| |ψMax|))
  have hint : Integrable (fun y : UnitAddCircle ↦ ψ (x - y) * ρ y) volume := by
    have hψx : Integrable (fun y : UnitAddCircle ↦ ψ (x - y)) volume := hψ.comp_sub_left x
    refine Integrable.mono' (hρ.norm.const_mul (max |ψMin| |ψMax|))
      (hψx.aestronglyMeasurable.mul hρ.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hψ_bdd y) (norm_nonneg _)
  constructor
  · rw [← hρ_int, ← circleConv_const_left ψMin ρ x]
    exact integral_mono (hρ.const_mul ψMin) hint fun y ↦
      mul_le_mul_of_nonneg_right (hψ_lo (x - y)) (hρ_nn y)
  · rw [← hρ_int, ← circleConv_const_left ψMax ρ x]
    exact integral_mono hint (hρ.const_mul ψMax) fun y ↦
      mul_le_mul_of_nonneg_right (hψ_hi (x - y)) (hρ_nn y)

/-- Periodic convolution `circleConv ψ ρ` is continuous on `UnitAddCircle` whenever $\psi \in
L^1(\mathbb{T})$ and $\rho \in C(\mathbb{T})$. -/
theorem continuous_circleConv {ψ ρ : UnitAddCircle → ℝ}
    (hψ : Integrable ψ volume) (hρ : Continuous ρ) :
    Continuous (circleConv ψ ρ) := by
  have heq : circleConv ψ ρ = fun x : UnitAddCircle ↦ ∫ y : UnitAddCircle, ψ y * ρ (x - y) := by
    ext x
    rw [circleConv_apply, ← integral_sub_left_eq_self (fun y ↦ ψ (x - y) * ρ y) volume x]
    congr 1 with y
    rw [sub_sub_cancel]
  rw [heq]
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hρ.continuousOn
  refine continuous_of_dominated
    (bound := fun y : UnitAddCircle ↦ ‖ψ y‖ * M) ?_ ?_ (hψ.norm.mul_const M) ?_
  · intro x
    exact hψ.aestronglyMeasurable.mul
      (hρ.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · intro x
    refine Eventually.of_forall fun y ↦ ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM (x - y) (mem_univ _)) (norm_nonneg _)
  · refine Eventually.of_forall fun y ↦ ?_
    exact continuous_const.mul (hρ.comp (continuous_id.sub continuous_const))

/-- Continuity on `I` of the time-varying convolution $t \mapsto (\psi * \rho(t))(X(t))$ when
$\psi \in L^1(\mathbb{T})$, $t \mapsto \rho(t)$ is continuous from `I` into
$C(\mathbb{T}, \mathbb{R})$ (with the uniform norm), and $X : \mathbb{R} \to \mathbb{T}$ is
continuous on `I`. -/
theorem continuousOn_circleConv_comp {ψ : UnitAddCircle → ℝ} {I : Set ℝ}
    {ρ : ℝ → C(UnitAddCircle, ℝ)} {X : ℝ → UnitAddCircle}
    (hψ : Integrable ψ volume) (hρ : ContinuousOn ρ I) (hX : ContinuousOn X I) :
    ContinuousOn (fun t ↦ circleConv ψ (ρ t) (X t)) I := by
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hcont_conv : Continuous (circleConv ψ (ρ t₀)) :=
    continuous_circleConv hψ (ρ t₀).continuous
  have h1 : Tendsto (fun t ↦ circleConv ψ (ρ t₀) (X t)) (𝓝[I] t₀)
      (𝓝 (circleConv ψ (ρ t₀) (X t₀))) :=
    (hcont_conv.continuousAt.tendsto).comp (hX t₀ ht₀)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp h1 (ε / 2) (half_pos hε)
  set Cψ : ℝ := ∫ y : UnitAddCircle, ‖ψ y‖
  have hCψ_nn : 0 ≤ Cψ := integral_nonneg fun _ ↦ norm_nonneg _
  have hden_pos : 0 < Cψ + 1 := by linarith
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (hρ t₀ ht₀) (ε / (2 * (Cψ + 1))) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun t ht hdist ↦ ?_⟩
  have hdist1 : dist t t₀ < δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
  have hdist2 : dist t t₀ < δ₂ := lt_of_lt_of_le hdist (min_le_right _ _)
  have hpart1 : |circleConv ψ (ρ t₀) (X t) - circleConv ψ (ρ t₀) (X t₀)| < ε / 2 := by
    simpa [Real.dist_eq] using hδ₁ ht hdist1
  have hpart2 : |circleConv ψ (ρ t) (X t) - circleConv ψ (ρ t₀) (X t)| ≤
      ‖ρ t - ρ t₀‖ * Cψ := by
    have hi1 : Integrable (fun y : UnitAddCircle ↦ ψ (X t - y) * ρ t y) volume :=
      integrable_psi_sub_mul hψ (ρ t).continuous (X t)
    have hi2 : Integrable (fun y : UnitAddCircle ↦ ψ (X t - y) * ρ t₀ y) volume :=
      integrable_psi_sub_mul hψ (ρ t₀).continuous (X t)
    rw [circleConv_apply, circleConv_apply, ← integral_sub hi1 hi2]
    have hsub_eq : (fun y : UnitAddCircle ↦ ψ (X t - y) * ρ t y - ψ (X t - y) * ρ t₀ y) =
        fun y ↦ ψ (X t - y) * ((ρ t - ρ t₀) y) := by
      ext y; simp [mul_sub]
    rw [hsub_eq, ← Real.norm_eq_abs]
    calc ‖∫ y : UnitAddCircle, ψ (X t - y) * (ρ t - ρ t₀) y‖
        ≤ ∫ y : UnitAddCircle, ‖ψ (X t - y) * (ρ t - ρ t₀) y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y : UnitAddCircle, ‖ψ (X t - y)‖ * ‖ρ t - ρ t₀‖ := by
          refine integral_mono (hi1.sub hi2 |>.congr (Eventually.of_forall fun y ↦ by
            simp [mul_sub]) |>.norm) ((hψ.comp_sub_left (X t)).norm.mul_const _) fun y ↦ ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (ρ t - ρ t₀) y)
            (norm_nonneg _)
      _ = ‖ρ t - ρ t₀‖ * Cψ := by
          rw [integral_mul_const, mul_comm]
          congr 1
          exact integral_sub_left_eq_self (fun y ↦ ‖ψ y‖) volume (X t)
  have hρ_lt : ‖ρ t - ρ t₀‖ < ε / (2 * (Cψ + 1)) := by
    simpa [dist_eq_norm] using hδ₂ ht hdist2
  have hpart2_lt : |circleConv ψ (ρ t) (X t) - circleConv ψ (ρ t₀) (X t)| < ε / 2 := by
    calc |circleConv ψ (ρ t) (X t) - circleConv ψ (ρ t₀) (X t)|
        ≤ ‖ρ t - ρ t₀‖ * Cψ := hpart2
      _ ≤ ‖ρ t - ρ t₀‖ * (Cψ + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < ε / (2 * (Cψ + 1)) * (Cψ + 1) := mul_lt_mul_of_pos_right hρ_lt hden_pos
      _ = ε / 2 := by field_simp
  rw [Real.dist_eq]
  have htri : |circleConv ψ (ρ t) (X t) - circleConv ψ (ρ t₀) (X t₀)| ≤
      |circleConv ψ (ρ t) (X t) - circleConv ψ (ρ t₀) (X t)| +
        |circleConv ψ (ρ t₀) (X t) - circleConv ψ (ρ t₀) (X t₀)| := by
    simpa [sub_add_sub_cancel] using abs_add_le
      (circleConv ψ (ρ t) (X t) - circleConv ψ (ρ t₀) (X t))
      (circleConv ψ (ρ t₀) (X t) - circleConv ψ (ρ t₀) (X t₀))
  linarith

end PeriodicConvolution

/-! ### Real-Valued and Nonnegative Elements of `TauCeti.CircleSobolev` -/

section RealCircleSobolev

/-- Predicate characterizing real-valued elements of `TauCeti.CircleSobolev s ℂ` via Hermitian
conjugate symmetry of their Fourier coefficients: $\widehat{a}(-n) = \overline{\widehat{a}(n)}$
for all $n \in \mathbb{Z}$. -/
@[expose]
def IsRealCircleSobolev (s : ℝ) (a : CircleSobolev s ℂ) : Prop :=
  ∀ n : ℤ, a.coeff (-n) = star (a.coeff n)

/-- Definitional characterization of `IsRealCircleSobolev`. -/
@[simp, grind =]
lemma isRealCircleSobolev_iff (s : ℝ) (a : CircleSobolev s ℂ) :
    IsRealCircleSobolev s a ↔ ∀ n : ℤ, a.coeff (-n) = star (a.coeff n) := Iff.rfl

/-- Real part of the continuous representative of $a \in H^s(\mathbb{T}; \mathbb{C})$ ($s > 1/2$)
on `UnitAddCircle`. -/
def circleSobolevRealFun {s : ℝ} (hs : 1 / 2 < s) (a : CircleSobolev s ℂ) : UnitAddCircle → ℝ :=
  fun x ↦ (a.toContinuousMap 1 hs x).re

/-- Functional definitional equality for `circleSobolevRealFun`. -/
lemma circleSobolevRealFun_def {s : ℝ} (hs : 1 / 2 < s) (a : CircleSobolev s ℂ) :
    circleSobolevRealFun hs a = fun x : UnitAddCircle ↦ (a.toContinuousMap 1 hs x).re := (rfl)

/-- Pointwise evaluation formula for `circleSobolevRealFun`. -/
@[simp, grind =]
lemma circleSobolevRealFun_apply {s : ℝ} (hs : 1 / 2 < s) (a : CircleSobolev s ℂ)
    (x : UnitAddCircle) :
    circleSobolevRealFun hs a x = (a.toContinuousMap 1 hs x).re := (rfl)

/-- The real continuous representative `circleSobolevRealFun hs a` as a bundled continuous map in
$C(\mathbb{T}, \mathbb{R})$. -/
def circleSobolevRealCMap {s : ℝ} (hs : 1 / 2 < s) (a : CircleSobolev s ℂ) : C(UnitAddCircle, ℝ) :=
  ⟨circleSobolevRealFun hs a, Complex.continuous_re.comp (a.toContinuousMap 1 hs).continuous⟩

/-- Pointwise evaluation formula for `circleSobolevRealCMap`. -/
@[simp, grind =]
lemma circleSobolevRealCMap_apply {s : ℝ} (hs : 1 / 2 < s) (a : CircleSobolev s ℂ)
    (x : UnitAddCircle) :
    circleSobolevRealCMap hs a x = circleSobolevRealFun hs a x := (rfl)

/-- Continuity of `circleSobolevRealFun hs a` on `UnitAddCircle`. -/
theorem continuous_circleSobolevRealFun {s : ℝ} (hs : 1 / 2 < s) (a : CircleSobolev s ℂ) :
    Continuous (circleSobolevRealFun hs a) :=
  (circleSobolevRealCMap hs a).continuous

/-- Continuity of the map $H^s(\mathbb{T}; \mathbb{C}) \to C(\mathbb{T}, \mathbb{R})$ taking an
element to its real continuous representative. -/
theorem continuous_circleSobolevRealCMap {s : ℝ} (hs : 1 / 2 < s) :
    Continuous (circleSobolevRealCMap hs : CircleSobolev s ℂ → C(UnitAddCircle, ℝ)) := by
  rw [Metric.continuous_iff]
  intro a ε hε
  obtain ⟨δ, hδ, hcont⟩ :=
    Metric.continuous_iff.mp (CircleSobolev.toContinuousMap (E := ℂ) 1 hs).continuous a ε hε
  refine ⟨δ, hδ, fun b hb ↦ ?_⟩
  have hlt : ‖b.toContinuousMap 1 hs - a.toContinuousMap 1 hs‖ < ε := by
    simpa [dist_eq_norm] using hcont b hb
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x ↦ ?_) hlt
  have hre : |(b.toContinuousMap 1 hs x - a.toContinuousMap 1 hs x).re| ≤
      ‖b.toContinuousMap 1 hs x - a.toContinuousMap 1 hs x‖ :=
    Complex.abs_re_le_norm _
  simpa [Real.norm_eq_abs, circleSobolevRealCMap_apply, circleSobolevRealFun_apply] using
    hre.trans (ContinuousMap.norm_coe_le_norm (b.toContinuousMap 1 hs - a.toContinuousMap 1 hs) x)

/-- Continuity on `I` of $t \mapsto (\psi * \rho(t))(X(t))$ for a continuous $H^s$-valued curve
$\rho : \mathbb{R} \to H^s(\mathbb{T}; \mathbb{C})$ ($s > 1/2$) and a continuous path
$X : \mathbb{R} \to \mathbb{R}$. -/
theorem continuousOn_circleConv_sobolev {ψ : UnitAddCircle → ℝ} {s : ℝ} (hs : 1 / 2 < s)
    {I : Set ℝ} {ρ : ℝ → CircleSobolev s ℂ} {X : ℝ → ℝ}
    (hψ : Integrable ψ volume) (hρ : ContinuousOn ρ I) (hX : ContinuousOn X I) :
    ContinuousOn (fun t ↦ circleConv ψ (circleSobolevRealFun hs (ρ t)) (X t : UnitAddCircle)) I :=
  continuousOn_circleConv_comp hψ
    ((continuous_circleSobolevRealCMap hs).comp_continuousOn hρ)
    ((AddCircle.continuous_mk' 1).comp_continuousOn hX)

/-- For the zero-frequency Fourier monomial `single 0 z`, the real representative is the constant
function `z.re`. -/
@[grind =]
lemma circleSobolevRealFun_single_zero {s : ℝ} (hs : 1 / 2 < s) (z : ℂ) (x : UnitAddCircle) :
    circleSobolevRealFun hs (CircleSobolev.single (s := s) 0 z) x = z.re := by
  simp [circleSobolevRealFun_apply, CircleSobolev.toContinuousMap_single]

/-- An element of `CircleSobolev s ℂ` ($s > 1/2$) is real-valued in the Fourier-coefficient sense
if and only if its continuous representative has zero imaginary part everywhere on
`UnitAddCircle`. -/
theorem isRealCircleSobolev_iff_im_eq_zero {s : ℝ} (hs : 1 / 2 < s) (a : CircleSobolev s ℂ) :
    IsRealCircleSobolev s a ↔ ∀ x : UnitAddCircle, (a.toContinuousMap 1 hs x).im = 0 := by
  constructor
  · intro hreal x
    have hsum : HasSum (fun n : ℤ ↦ fourier (T := 1) n x • a.coeff n)
        (a.toContinuousMap 1 hs x) := by
      rw [CircleSobolev.toContinuousMap_apply]
      exact ((CircleSobolev.summable_norm_coeff hs a).of_norm_bounded fun n ↦ by
        rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]).hasSum
    have hconj : HasSum (fun n : ℤ ↦ fourier (T := 1) n x • a.coeff n)
        (star (a.toContinuousMap 1 hs x)) := by
      have hneg := (Equiv.neg ℤ).hasSum_iff.2 (hsum.mapL (Complex.conjCLE : ℂ →L[ℝ] ℂ))
      refine hneg.congr_fun fun n ↦ ?_
      simp only [Equiv.neg_apply, Function.comp_apply, smul_eq_mul,
        ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul, fourier_neg,
        ← Complex.star_def, hreal n, star_star]
    have heq : star (a.toContinuousMap 1 hs x) = a.toContinuousMap 1 hs x :=
      hconj.unique hsum
    have him := congrArg Complex.im heq
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  · intro him n
    have hreal_val : ∀ x : UnitAddCircle,
        star (a.toContinuousMap 1 hs x) = a.toContinuousMap 1 hs x := fun x ↦ by
      apply Complex.ext
      · simp
      · simp [him x]
    rw [← CircleSobolev.fourierCoeff_toContinuousMap (T := 1) hs a (-n),
      ← CircleSobolev.fourierCoeff_toContinuousMap (T := 1) hs a n]
    simp only [fourierCoeff, neg_neg, smul_eq_mul]
    rw [Complex.star_def, ← integral_conj]
    congr 1 with x
    rw [map_mul, ← Complex.star_def, hreal_val x, Complex.star_def, ← fourier_neg, neg_neg]

/-- For a real-valued $a \in H^s(\mathbb{T}; \mathbb{C})$ ($s > 1/2$), the complex continuous
representative agrees with the coercion of `circleSobolevRealFun hs a`. -/
lemma toContinuousMap_eq_ofReal_circleSobolevRealFun {s : ℝ} (hs : 1 / 2 < s)
    {a : CircleSobolev s ℂ} (ha : IsRealCircleSobolev s a) (x : UnitAddCircle) :
    a.toContinuousMap 1 hs x = (circleSobolevRealFun hs a x : ℂ) := by
  have him := (isRealCircleSobolev_iff_im_eq_zero hs a).mp ha x
  apply Complex.ext
  · simp [circleSobolevRealFun_apply]
  · simp [him]

/-- Pointwise bound $|a(x)| \le \|a\|_{C(\mathbb{T})}$ on `circleSobolevRealFun`. -/
theorem abs_circleSobolevRealFun_le_norm {s : ℝ} (hs : 1 / 2 < s) (a : CircleSobolev s ℂ)
    (x : UnitAddCircle) :
    |circleSobolevRealFun hs a x| ≤ ‖a.toContinuousMap 1 hs‖ :=
  (Complex.abs_re_le_norm (a.toContinuousMap 1 hs x)).trans
    (ContinuousMap.norm_coe_le_norm (a.toContinuousMap 1 hs) x)

/-- For a real-valued element $a \in H^s(\mathbb{T}; \mathbb{C})$ ($s > 1/2$), a uniform bound
$|a(x)| \le M$ ($M \ge 0$) bounds the $C(\mathbb{T}, \mathbb{C})$ norm of `toContinuousMap 1 hs a`
by $M$. -/
theorem norm_toContinuousMap_le_of_abs_le {s : ℝ} (hs : 1 / 2 < s) {a : CircleSobolev s ℂ}
    (ha : IsRealCircleSobolev s a) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ x : UnitAddCircle, |circleSobolevRealFun hs a x| ≤ M) :
    ‖a.toContinuousMap 1 hs‖ ≤ M := by
  refine (ContinuousMap.norm_le _ hM).mpr fun x ↦ ?_
  rw [toContinuousMap_eq_ofReal_circleSobolevRealFun hs ha x, Complex.norm_real, Real.norm_eq_abs]
  exact hbound x

/-- Predicate for real-valued, pointwise nonnegative elements of `TauCeti.CircleSobolev s ℂ`
($s > 1/2$). -/
@[expose]
def IsNonnegCircleSobolev {s : ℝ} (hs : 1 / 2 < s) (a : CircleSobolev s ℂ) : Prop :=
  IsRealCircleSobolev s a ∧ ∀ x : UnitAddCircle, 0 ≤ circleSobolevRealFun hs a x

/-- Definitional characterization of `IsNonnegCircleSobolev`. -/
@[simp, grind =]
lemma isNonnegCircleSobolev_iff {s : ℝ} (hs : 1 / 2 < s) (a : CircleSobolev s ℂ) :
    IsNonnegCircleSobolev hs a ↔
      IsRealCircleSobolev s a ∧ ∀ x : UnitAddCircle, 0 ≤ circleSobolevRealFun hs a x :=
  Iff.rfl

/-- Mean value (real part of the zeroth Fourier coefficient) of an element of
`TauCeti.CircleSobolev s ℂ`. -/
def circleSobolevMean {s : ℝ} (a : CircleSobolev s ℂ) : ℝ :=
  (a.coeff 0).re

/-- Definitional equality for `circleSobolevMean`. -/
lemma circleSobolevMean_def {s : ℝ} (a : CircleSobolev s ℂ) :
    circleSobolevMean a = (a.coeff 0).re := (rfl)

/-- Evaluation formula for `circleSobolevMean`. -/
@[simp, grind =]
lemma circleSobolevMean_apply {s : ℝ} (a : CircleSobolev s ℂ) :
    circleSobolevMean a = (a.coeff 0).re := (rfl)

/-- Mean-value compatibility for the periodic velocity recovery equation $u_x = G - \psi * \rho$
on `UnitAddCircle`: $\mathrm{mean}(G) = \bigl(\int_{\mathbb{T}} \psi\bigr)\,\mathrm{mean}(\rho)$. -/
@[expose]
def IsMeanCompatible (ψ : UnitAddCircle → ℝ) {s : ℝ} (G ρ : CircleSobolev s ℂ) : Prop :=
  circleSobolevMean G = (∫ y : UnitAddCircle, ψ y) * circleSobolevMean ρ

/-- Definitional characterization of `IsMeanCompatible`. -/
@[simp, grind =]
lemma isMeanCompatible_iff (ψ : UnitAddCircle → ℝ) {s : ℝ} (G ρ : CircleSobolev s ℂ) :
    IsMeanCompatible ψ G ρ ↔
      circleSobolevMean G = (∫ y : UnitAddCircle, ψ y) * circleSobolevMean ρ :=
  Iff.rfl

/-- The integral over `UnitAddCircle` of the real continuous representative `circleSobolevRealFun`
equals `circleSobolevMean`. -/
theorem integral_circleSobolevRealFun_eq_mean {s : ℝ} (hs : 1 / 2 < s) (a : CircleSobolev s ℂ) :
    ∫ x : UnitAddCircle, circleSobolevRealFun hs a x = circleSobolevMean a := by
  have hf : Integrable (a.toContinuousMap 1 hs) volume :=
    (a.toContinuousMap 1 hs).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hfc := CircleSobolev.fourierCoeff_toContinuousMap (T := 1) hs a 0
  rw [fourierCoeff] at hfc
  simp only [neg_zero, fourier_zero, one_smul] at hfc
  rw [← volume_unitAddCircle_eq_haar] at hfc
  have hre : ∫ x : UnitAddCircle, (a.toContinuousMap 1 hs x).re =
      (∫ x : UnitAddCircle, a.toContinuousMap 1 hs x).re :=
    Complex.reCLM.integral_comp_comm hf
  rw [circleSobolevMean_apply, ← hfc, ← hre]
  rfl

/-- A real constant zero-frequency Fourier monomial `single 0 (c : ℂ)` is real-valued. -/
lemma isRealCircleSobolev_single_zero_ofReal (s : ℝ) (c : ℝ) :
    IsRealCircleSobolev s (CircleSobolev.single (s := s) 0 (c : ℂ)) := by
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn, neg_ne_zero.mpr hn]

/-- A nonnegative real constant zero-frequency Fourier monomial `single 0 (c : ℂ)` ($c \ge 0$)
satisfies `IsNonnegCircleSobolev`. -/
lemma isNonnegCircleSobolev_single_zero_ofReal {s : ℝ} (hs : 1 / 2 < s) {c : ℝ} (hc : 0 ≤ c) :
    IsNonnegCircleSobolev hs (CircleSobolev.single (s := s) 0 (c : ℂ)) := by
  refine ⟨isRealCircleSobolev_single_zero_ofReal s c, fun x ↦ ?_⟩
  simpa using hc

/-- The sum of two real-valued elements of `CircleSobolev s ℂ` is real-valued. -/
theorem isRealCircleSobolev_add {s : ℝ} {a b : CircleSobolev s ℂ}
    (ha : IsRealCircleSobolev s a) (hb : IsRealCircleSobolev s b) :
    IsRealCircleSobolev s (a + b) := fun n ↦ by
  simp only [CircleSobolev.coeff_add, Pi.add_apply, ha n, hb n, star_add]

/-- Differentiation on `UnitAddCircle` preserves real-valuedness in `CircleSobolev`. -/
theorem isRealCircleSobolev_derivative {s t : ℝ} (h : s + 1 ≤ t) {u : CircleSobolev t ℂ}
    (hu : IsRealCircleSobolev t u) :
    IsRealCircleSobolev s (CircleSobolev.derivative 1 h u) := fun n ↦ by
  simp only [CircleSobolev.coeff_derivative, smul_eq_mul, hu n, star_mul',
    Complex.star_def, map_div₀, map_mul, map_ofNat, map_intCast, Complex.conj_ofReal,
    Complex.conj_I, Int.cast_neg]
  ring

/-- Every spatial derivative `CircleSobolev.derivative 1 h u` has zero mean on `UnitAddCircle`. -/
@[grind =]
theorem circleSobolevMean_derivative {s t : ℝ} (h : s + 1 ≤ t) (u : CircleSobolev t ℂ) :
    circleSobolevMean (CircleSobolev.derivative 1 h u) = 0 := by
  simp [circleSobolevMean_apply]

end RealCircleSobolev

/-! ### Sobolev Products, Periodic Poisson Potential, and $L^1 * H^s$ Convolution -/

section SobolevOperators

/-- Bilinear pointwise-compatible product on `TauCeti.CircleSobolev s ℂ` for $s > 1/2$, induced by
discrete convolution of Fourier coefficients. -/
def circleSobolevMul {s : ℝ} (hs : 1 / 2 < s) (a b : CircleSobolev s ℂ) : CircleSobolev s ℂ :=
  CircleSobolev.convolution hs (ContinuousLinearMap.mul ℂ ℂ) a b

/-- Definitional equality for `circleSobolevMul`. -/
lemma circleSobolevMul_def {s : ℝ} (hs : 1 / 2 < s) (a b : CircleSobolev s ℂ) :
    circleSobolevMul hs a b =
      CircleSobolev.convolution hs (ContinuousLinearMap.mul ℂ ℂ) a b :=
  (rfl)

/-- On continuous representatives, `circleSobolevMul` evaluates as the pointwise complex product. -/
@[simp, grind =]
theorem toContinuousMap_circleSobolevMul {s : ℝ} (hs : 1 / 2 < s) (a b : CircleSobolev s ℂ)
    (x : UnitAddCircle) :
    (circleSobolevMul hs a b).toContinuousMap 1 hs x =
      a.toContinuousMap 1 hs x * b.toContinuousMap 1 hs x := by
  simp [circleSobolevMul_def]

/-- `circleSobolevMul` preserves `IsRealCircleSobolev` for $s > 1/2$. -/
theorem isRealCircleSobolev_circleSobolevMul {s : ℝ} (hs : 1 / 2 < s)
    {a b : CircleSobolev s ℂ} (ha : IsRealCircleSobolev s a) (hb : IsRealCircleSobolev s b) :
    IsRealCircleSobolev s (circleSobolevMul hs a b) := by
  rw [isRealCircleSobolev_iff_im_eq_zero hs]
  intro x
  rw [toContinuousMap_circleSobolevMul,
    toContinuousMap_eq_ofReal_circleSobolevRealFun hs ha x,
    toContinuousMap_eq_ofReal_circleSobolevRealFun hs hb x,
    ← Complex.ofReal_mul, Complex.ofReal_im]

/-- For real-valued $a, b \in H^s(\mathbb{T}; \mathbb{C})$ ($s > 1/2$), the real representative of
`circleSobolevMul hs a b` is the pointwise product of their real representatives. -/
@[grind =]
theorem circleSobolevRealFun_circleSobolevMul {s : ℝ} (hs : 1 / 2 < s)
    {a b : CircleSobolev s ℂ} (ha : IsRealCircleSobolev s a) (hb : IsRealCircleSobolev s b)
    (x : UnitAddCircle) :
    circleSobolevRealFun hs (circleSobolevMul hs a b) x =
      circleSobolevRealFun hs a x * circleSobolevRealFun hs b x := by
  rw [circleSobolevRealFun_apply, toContinuousMap_circleSobolevMul,
    toContinuousMap_eq_ofReal_circleSobolevRealFun hs ha x,
    toContinuousMap_eq_ofReal_circleSobolevRealFun hs hb x,
    ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem weight_add_two_mul_norm_poissonCoeff_le {s : ℝ} (ρ : CircleSobolev s ℂ) (n : ℤ) :
    CircleSobolev.weight (s + 2) n *
        ‖if n = 0 then (0 : ℂ) else ((2 * Real.pi * n : ℝ) ^ 2 : ℂ)⁻¹ * ρ.coeff n‖ ≤
      (Real.pi ^ 2)⁻¹ * (CircleSobolev.weight s n * ‖ρ.coeff n‖) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [↓reduceIte, norm_zero, mul_zero]
    exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
      (mul_nonneg (CircleSobolev.weight_nonneg s 0) (norm_nonneg _))
  · simp only [hn, ↓reduceIte]
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      CircleSobolev.weight_add s 2 n, CircleSobolev.weight_def 2 n, Real.rpow_two]
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have h2 : (1 + |(n : ℝ)|) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by
      have hle : 1 + |(n : ℝ)| ≤ 2 * |(n : ℝ)| := by linarith
      calc (1 + |(n : ℝ)|) ^ 2 ≤ (2 * |(n : ℝ)|) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hle 2
        _ = 4 * |(n : ℝ)| ^ 2 := by ring
        _ = 4 * (n : ℝ) ^ 2 := by rw [sq_abs]
    have hfac : (1 + |(n : ℝ)|) ^ 2 * ((2 * Real.pi * n : ℝ) ^ 2)⁻¹ ≤ (Real.pi ^ 2)⁻¹ := by
      calc (1 + |(n : ℝ)|) ^ 2 * ((2 * Real.pi * n : ℝ) ^ 2)⁻¹
          ≤ 4 * (n : ℝ) ^ 2 * ((2 * Real.pi * n : ℝ) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr (sq_nonneg _))
        _ = (Real.pi ^ 2)⁻¹ := by
            have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
            have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
            field_simp
            ring
    calc CircleSobolev.weight s n * (1 + |(n : ℝ)|) ^ 2 *
          (((2 * Real.pi * n : ℝ) ^ 2)⁻¹ * ‖ρ.coeff n‖)
        = (1 + |(n : ℝ)|) ^ 2 * ((2 * Real.pi * n : ℝ) ^ 2)⁻¹ *
            (CircleSobolev.weight s n * ‖ρ.coeff n‖) := by ring
      _ ≤ (Real.pi ^ 2)⁻¹ * (CircleSobolev.weight s n * ‖ρ.coeff n‖) :=
          mul_le_mul_of_nonneg_right hfac
            (mul_nonneg (CircleSobolev.weight_nonneg s n) (norm_nonneg _))

/-- Zero-mean periodic Poisson potential $\Phi \in H^{s+2}(\mathbb{T}; \mathbb{C})$ associated to
$\rho \in H^s(\mathbb{T}; \mathbb{C})$, defined on Fourier modes by $\widehat{\Phi}(0) = 0$ and
$\widehat{\Phi}(n) = (2\pi n)^{-2} \widehat{\rho}(n)$ for $n \ne 0$, solving
$-\partial_x^2 \Phi = \rho - \widehat{\rho}(0)$. -/
def poissonPotential {s : ℝ} (ρ : CircleSobolev s ℂ) : CircleSobolev (s + 2) ℂ where
  coeff n := if n = 0 then 0 else ((2 * Real.pi * n : ℝ) ^ 2 : ℂ)⁻¹ * ρ.coeff n
  memℓp_weight_smul_coeff :=
    CircleSobolev.memℓp_of_forall_le (weight_add_two_mul_norm_poissonCoeff_le ρ)

/-- Fourier coefficients of `poissonPotential ρ`. -/
@[simp, grind =]
theorem coeff_poissonPotential {s : ℝ} (ρ : CircleSobolev s ℂ) (n : ℤ) :
    (poissonPotential ρ).coeff n =
      if n = 0 then 0 else ((2 * Real.pi * n : ℝ) ^ 2 : ℂ)⁻¹ * ρ.coeff n :=
  (rfl)

/-- Periodic Poisson equation in `CircleSobolev s ℂ`:
$-\partial_x^2 (\mathrm{poissonPotential}\,\rho) = \rho - \widehat{\rho}(0)$. -/
theorem neg_derivative_derivative_poissonPotential {s : ℝ} (ρ : CircleSobolev s ℂ) :
    -CircleSobolev.derivative 1 le_rfl
      (CircleSobolev.derivative 1 (by linarith) (poissonPotential ρ)) =
      ρ - CircleSobolev.single 0 (ρ.coeff 0) := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [CircleSobolev.coeff_neg, Pi.neg_apply, CircleSobolev.coeff_derivative,
      coeff_poissonPotential, hn, ↓reduceIte, CircleSobolev.coeff_sub, Pi.sub_apply,
      CircleSobolev.coeff_single, Pi.single_eq_of_ne hn, sub_zero, smul_eq_mul,
      Complex.ofReal_one, div_one]
    have hne : ((2 * Real.pi * n : ℝ) ^ 2 : ℂ) ≠ 0 := by
      exact_mod_cast pow_ne_zero 2
        (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hn))
    have hsq : -(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) *
        (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) = ((2 * Real.pi * n : ℝ) ^ 2 : ℂ) := by
      push_cast
      linear_combination -4 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 * Complex.I_sq
    calc -((2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) *
          ((2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) *
            (((2 * Real.pi * n : ℝ) ^ 2 : ℂ)⁻¹ * ρ.coeff n)))
        = (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) *
            (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ))) *
            ((2 * Real.pi * n : ℝ) ^ 2 : ℂ)⁻¹ * ρ.coeff n := by ring
      _ = ((2 * Real.pi * n : ℝ) ^ 2 : ℂ) *
            ((2 * Real.pi * n : ℝ) ^ 2 : ℂ)⁻¹ * ρ.coeff n := by rw [hsq]
      _ = ρ.coeff n := by rw [mul_inv_cancel₀ hne, one_mul]

/-- `poissonPotential` preserves `IsRealCircleSobolev`. -/
theorem isRealCircleSobolev_poissonPotential {s : ℝ} {ρ : CircleSobolev s ℂ}
    (hρ : IsRealCircleSobolev s ρ) :
    IsRealCircleSobolev (s + 2) (poissonPotential ρ) := fun n ↦ by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hneg : -n ≠ 0 := neg_ne_zero.mpr hn
    simp only [coeff_poissonPotential, hn, hneg, ↓reduceIte, hρ n, star_mul',
      Complex.star_def, map_inv₀, map_pow, Complex.conj_ofReal, Int.cast_neg]
    congr 2
    push_cast
    ring

private theorem weight_mul_norm_convCoeff_le (ψ : UnitAddCircle → ℝ) {s : ℝ}
    (ρ : CircleSobolev s ℂ) (n : ℤ) :
    CircleSobolev.weight s n *
        ‖(∫ y : UnitAddCircle, fourier (-n) y • (ψ y : ℂ)) * ρ.coeff n‖ ≤
      (∫ y : UnitAddCircle, ‖ψ y‖) * (CircleSobolev.weight s n * ‖ρ.coeff n‖) := by
  have hfour : ‖∫ y : UnitAddCircle, fourier (-n) y • (ψ y : ℂ)‖ ≤
      ∫ y : UnitAddCircle, ‖ψ y‖ := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    congr 1 with y
    rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul, Complex.norm_real]
  rw [norm_mul]
  calc CircleSobolev.weight s n *
        (‖∫ y : UnitAddCircle, fourier (-n) y • (ψ y : ℂ)‖ * ‖ρ.coeff n‖)
      = ‖∫ y : UnitAddCircle, fourier (-n) y • (ψ y : ℂ)‖ *
          (CircleSobolev.weight s n * ‖ρ.coeff n‖) := by ring
    _ ≤ (∫ y : UnitAddCircle, ‖ψ y‖) * (CircleSobolev.weight s n * ‖ρ.coeff n‖) :=
        mul_le_mul_of_nonneg_right hfour
          (mul_nonneg (CircleSobolev.weight_nonneg s n) (norm_nonneg _))

/-- Periodic Fourier-multiplier convolution operator $\psi * \rho \in H^s(\mathbb{T}; \mathbb{C})$
for a real kernel $\psi : \mathbb{T} \to \mathbb{R}$, multiplying each Fourier mode by
$\widehat{\psi}(n) = \int_{\mathbb{T}} e^{-2\pi i n y} \psi(y)\,dy$. -/
def circleConvOp (ψ : UnitAddCircle → ℝ) {s : ℝ} (ρ : CircleSobolev s ℂ) :
    CircleSobolev s ℂ where
  coeff n := (∫ y : UnitAddCircle, fourier (-n) y • (ψ y : ℂ)) * ρ.coeff n
  memℓp_weight_smul_coeff :=
    CircleSobolev.memℓp_of_forall_le (weight_mul_norm_convCoeff_le ψ ρ)

/-- Fourier coefficients of `circleConvOp ψ ρ`. -/
@[simp, grind =]
theorem coeff_circleConvOp (ψ : UnitAddCircle → ℝ) {s : ℝ} (ρ : CircleSobolev s ℂ) (n : ℤ) :
    (circleConvOp ψ ρ).coeff n =
      (∫ y : UnitAddCircle, fourier (-n) y • (ψ y : ℂ)) * ρ.coeff n :=
  (rfl)

/-- Periodic convolution $\psi * \rho \in H^s(\mathbb{T}; \mathbb{C})$ of an integrable real kernel
$\psi \in L^1(\mathbb{T})$ with $\rho \in H^s(\mathbb{T}; \mathbb{C})$, defined on Fourier modes by
$\widehat{\psi * \rho}(n) = \widehat{\psi}(n)\,\widehat{\rho}(n)$. -/
def circleConvSobolev {ψ : UnitAddCircle → ℝ} (_hψ : Integrable ψ volume) {s : ℝ}
    (ρ : CircleSobolev s ℂ) : CircleSobolev s ℂ :=
  circleConvOp ψ ρ

/-- Fourier coefficients of `circleConvSobolev hψ ρ`. -/
@[simp, grind =]
theorem coeff_circleConvSobolev {ψ : UnitAddCircle → ℝ} (hψ : Integrable ψ volume) {s : ℝ}
    (ρ : CircleSobolev s ℂ) (n : ℤ) :
    (circleConvSobolev hψ ρ).coeff n =
      (∫ y : UnitAddCircle, fourier (-n) y • (ψ y : ℂ)) * ρ.coeff n :=
  (rfl)

/-- `circleConvSobolev` preserves `IsRealCircleSobolev` for real-valued integrable kernels
$\psi$. -/
theorem isRealCircleSobolev_circleConvSobolev {ψ : UnitAddCircle → ℝ} (hψ : Integrable ψ volume)
    {s : ℝ} {ρ : CircleSobolev s ℂ} (hρ : IsRealCircleSobolev s ρ) :
    IsRealCircleSobolev s (circleConvSobolev hψ ρ) := fun n ↦ by
  simp only [coeff_circleConvSobolev, neg_neg, hρ n, star_mul']
  congr 1
  simp only [smul_eq_mul, Complex.star_def, ← integral_conj]
  congr 1 with y
  rw [map_mul, Complex.conj_ofReal, fourier_neg, Complex.conj_conj]

/-- Mean value of `circleConvSobolev hψ ρ`:
$\mathrm{mean}(\psi * \rho) = \bigl(\int_{\mathbb{T}} \psi\bigr)\,\mathrm{mean}(\rho)$. -/
@[grind =]
theorem circleSobolevMean_circleConvSobolev {ψ : UnitAddCircle → ℝ} (hψ : Integrable ψ volume)
    {s : ℝ} (ρ : CircleSobolev s ℂ) :
    circleSobolevMean (circleConvSobolev hψ ρ) =
      (∫ y : UnitAddCircle, ψ y) * circleSobolevMean ρ := by
  simp only [circleSobolevMean_apply, coeff_circleConvSobolev, neg_zero, fourier_zero, one_smul]
  rw [integral_complex_ofReal, Complex.re_ofReal_mul]

private lemma fourier_unitAddCircle_sub (n : ℤ) (x y : UnitAddCircle) :
    (fourier (T := 1) n (x - y) : ℂ) = fourier (T := 1) n x * fourier (T := 1) (-n) y := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective y
  change (fourier (T := 1) n ((u - v : ℝ) : UnitAddCircle) : ℂ) =
    fourier (T := 1) n (u : UnitAddCircle) * fourier (T := 1) (-n) (v : UnitAddCircle)
  rw [fourier_coe_apply, fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- For $s > 1/2$, $\psi \in L^1(\mathbb{T})$, and real-valued $\rho \in H^s(\mathbb{T};
\mathbb{C})$, the continuous real representative of `circleConvSobolev hψ ρ` agrees pointwise with
`circleConv ψ (circleSobolevRealFun hs ρ)`. -/
@[grind =]
theorem circleSobolevRealFun_circleConvSobolev {ψ : UnitAddCircle → ℝ}
    (hψ : Integrable ψ volume) {s : ℝ} (hs : 1 / 2 < s) {ρ : CircleSobolev s ℂ}
    (hρ : IsRealCircleSobolev s ρ) (x : UnitAddCircle) :
    circleSobolevRealFun hs (circleConvSobolev hψ ρ) x =
      circleConv ψ (circleSobolevRealFun hs ρ) x := by
  have hcomplex : (circleConvSobolev hψ ρ).toContinuousMap 1 hs x =
      ∫ y : UnitAddCircle, (ψ y : ℂ) * ρ.toContinuousMap 1 hs (x - y) := by
    have hψC : Integrable (fun y : UnitAddCircle ↦ (ψ y : ℂ)) volume :=
      Complex.ofRealCLM.integrable_comp hψ
    have hint (n : ℤ) : Integrable
        (fun y : UnitAddCircle ↦ (ψ y : ℂ) * (fourier (T := 1) n (x - y) • ρ.coeff n))
        volume := by
      refine Integrable.mono' (hψ.norm.mul_const ‖ρ.coeff n‖)
        (hψC.aestronglyMeasurable.mul
          (((fourier (T := 1) n).continuous.comp
            (continuous_const.sub continuous_id)).smul continuous_const).aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ ?_)
      rw [norm_mul, Complex.norm_real, norm_smul, fourier_apply, Circle.norm_coe, one_mul]
    have hsum_norm : Summable (fun n : ℤ ↦
        ∫ y : UnitAddCircle,
          ‖(ψ y : ℂ) * (fourier (T := 1) n (x - y) • ρ.coeff n)‖) := by
      have heq : (fun n : ℤ ↦ ∫ y : UnitAddCircle,
          ‖(ψ y : ℂ) * (fourier (T := 1) n (x - y) • ρ.coeff n)‖) =
          fun n : ℤ ↦ (∫ y : UnitAddCircle, ‖ψ y‖) * ‖ρ.coeff n‖ := by
        ext n
        simp_rw [norm_mul, Complex.norm_real, norm_smul, fourier_apply, Circle.norm_coe, one_mul,
          integral_mul_const]
      rw [heq]
      exact (CircleSobolev.summable_norm_coeff hs ρ).mul_left _
    have hpt (y : UnitAddCircle) :
        (ψ y : ℂ) * ρ.toContinuousMap 1 hs (x - y) =
          ∑' n : ℤ, (ψ y : ℂ) * (fourier (T := 1) n (x - y) • ρ.coeff n) := by
      rw [CircleSobolev.toContinuousMap_apply, ← tsum_mul_left]
    have hterm (n : ℤ) :
        ∫ y : UnitAddCircle, (ψ y : ℂ) * (fourier (T := 1) n (x - y) • ρ.coeff n) =
          fourier (T := 1) n x • (circleConvSobolev hψ ρ).coeff n := by
      have hfn : (fun y : UnitAddCircle ↦
          (ψ y : ℂ) * (fourier (T := 1) n (x - y) • ρ.coeff n)) =
          fun y : UnitAddCircle ↦
            (fourier (T := 1) n x : ℂ) * ((fourier (T := 1) (-n) y • (ψ y : ℂ)) * ρ.coeff n) := by
        ext y
        simp only [smul_eq_mul]
        rw [fourier_unitAddCircle_sub]
        ring
      rw [hfn, integral_const_mul, integral_mul_const, coeff_circleConvSobolev, smul_eq_mul]
    rw [funext hpt, ← integral_tsum_of_summable_integral_norm hint hsum_norm,
      CircleSobolev.toContinuousMap_apply, tsum_congr hterm]
  have hshift : ∫ y : UnitAddCircle, (ψ y : ℂ) * ρ.toContinuousMap 1 hs (x - y) =
      ((circleConv ψ (circleSobolevRealFun hs ρ) x : ℝ) : ℂ) := by
    have hsub := integral_sub_left_eq_self
      (fun y : UnitAddCircle ↦ (ψ (x - y) : ℂ) * ρ.toContinuousMap 1 hs y) volume x
    simp only [sub_sub_cancel] at hsub
    rw [hsub, circleConv_apply, ← integral_complex_ofReal]
    congr 1 with y
    rw [toContinuousMap_eq_ofReal_circleSobolevRealFun hs hρ y, Complex.ofReal_mul]
  rw [circleSobolevRealFun_apply, hcomplex, hshift, Complex.ofReal_re]

/-- Canonical initial effective flux $G_0 = \partial_x u_0 + \psi * \rho_0 \in H^s(\mathbb{T};
\mathbb{C})$ constructed from an initial velocity $u_0 \in H^{s+1}(\mathbb{T}; \mathbb{C})$ and
initial density $\rho_0 \in H^s(\mathbb{T}; \mathbb{C})$. -/
def initialGFromVelocity {ψ : UnitAddCircle → ℝ} (hψ : Integrable ψ volume) {s : ℝ}
    (u₀ : CircleSobolev (s + 1) ℂ) (ρ₀ : CircleSobolev s ℂ) : CircleSobolev s ℂ :=
  CircleSobolev.derivative 1 le_rfl u₀ + circleConvSobolev hψ ρ₀

/-- Definitional equality for `initialGFromVelocity`. -/
lemma initialGFromVelocity_def {ψ : UnitAddCircle → ℝ} (hψ : Integrable ψ volume) {s : ℝ}
    (u₀ : CircleSobolev (s + 1) ℂ) (ρ₀ : CircleSobolev s ℂ) :
    initialGFromVelocity hψ u₀ ρ₀ =
      CircleSobolev.derivative 1 le_rfl u₀ + circleConvSobolev hψ ρ₀ :=
  (rfl)

/-- `initialGFromVelocity` is real-valued whenever $u_0$ and $\rho_0$ are real-valued. -/
theorem isRealCircleSobolev_initialGFromVelocity {ψ : UnitAddCircle → ℝ}
    (hψ : Integrable ψ volume) {s : ℝ} {u₀ : CircleSobolev (s + 1) ℂ} {ρ₀ : CircleSobolev s ℂ}
    (hu₀ : IsRealCircleSobolev (s + 1) u₀) (hρ₀ : IsRealCircleSobolev s ρ₀) :
    IsRealCircleSobolev s (initialGFromVelocity hψ u₀ ρ₀) :=
  isRealCircleSobolev_add (isRealCircleSobolev_derivative le_rfl hu₀)
    (isRealCircleSobolev_circleConvSobolev hψ hρ₀)

/-- `initialGFromVelocity hψ u₀ ρ₀` automatically satisfies `IsMeanCompatible ψ _ ρ₀` because
$\partial_x u_0$ has zero mean on `UnitAddCircle`. -/
theorem isMeanCompatible_initialGFromVelocity {ψ : UnitAddCircle → ℝ}
    (hψ : Integrable ψ volume) {s : ℝ} (u₀ : CircleSobolev (s + 1) ℂ) (ρ₀ : CircleSobolev s ℂ) :
    IsMeanCompatible ψ (initialGFromVelocity hψ u₀ ρ₀) ρ₀ := by
  rw [isMeanCompatible_iff, initialGFromVelocity_def, circleSobolevMean_apply,
    CircleSobolev.coeff_add, Pi.add_apply, Complex.add_re, ← circleSobolevMean_apply,
    ← circleSobolevMean_apply, circleSobolevMean_derivative, zero_add,
    circleSobolevMean_circleConvSobolev]

/-- Pointwise evaluation of `initialGFromVelocity`: for $s > 1/2$ and real-valued $\rho_0$,
$(G_0)_{\mathrm{Re}}(x) = (\partial_x u_0)_{\mathrm{Re}}(x) + (\psi * (\rho_0)_{\mathrm{Re}})(x)$.
-/
@[grind =]
theorem circleSobolevRealFun_initialGFromVelocity {ψ : UnitAddCircle → ℝ}
    (hψ : Integrable ψ volume) {s : ℝ} (hs : 1 / 2 < s)
    (u₀ : CircleSobolev (s + 1) ℂ) {ρ₀ : CircleSobolev s ℂ}
    (hρ₀ : IsRealCircleSobolev s ρ₀) (x : UnitAddCircle) :
    circleSobolevRealFun hs (initialGFromVelocity hψ u₀ ρ₀) x =
      circleSobolevRealFun hs (CircleSobolev.derivative 1 le_rfl u₀) x +
        circleConv ψ (circleSobolevRealFun hs ρ₀) x := by
  rw [initialGFromVelocity_def, circleSobolevRealFun_apply, map_add, ContinuousMap.add_apply,
    Complex.add_re, ← circleSobolevRealFun_apply, ← circleSobolevRealFun_apply,
    circleSobolevRealFun_circleConvSobolev hψ hs hρ₀ x]

end SobolevOperators

/-! ### Reformulated 1D Periodic EPA System, Characteristics, and Maximal Solutions -/

section EPASystem

/-- Characteristic trajectory $X : \mathbb{R} \to \mathbb{R}$ for the reformulated 1D periodic
Euler–Poisson–alignment system $(G, \rho, u)$ on a time set $I \subseteq \mathbb{R}$, satisfying
$$
  \dot{X}(t) = u(t, X(t)), \qquad
  \frac{d}{dt} G(t, X(t)) = -G(t, X(t))\bigl(G(t, X(t)) - (\psi * \rho(t))(X(t))\bigr)
    + k(\rho(t, X(t)) - c),
$$
and
$$
  \frac{d}{dt} \rho(t, X(t)) = -\rho(t, X(t))\bigl(G(t, X(t)) - (\psi * \rho(t))(X(t))\bigr),
$$
with background charge $c = \mathrm{mean}(\rho(0))$. -/
@[expose]
def IsEPACharacteristic (k : ℝ) (ψ : UnitAddCircle → ℝ) {s : ℝ} (hs : 1 / 2 < s)
    (I : Set ℝ) (G ρ : ℝ → CircleSobolev s ℂ) (u : ℝ → CircleSobolev (s + 1) ℂ)
    (X : ℝ → ℝ) : Prop :=
  ContinuousOn X I ∧ ∀ t ∈ I,
    HasDerivWithinAt X (circleSobolevRealFun (by linarith) (u t) (X t : UnitAddCircle)) I t ∧
    HasDerivWithinAt (fun τ ↦ circleSobolevRealFun hs (G τ) (X τ : UnitAddCircle))
      (-(circleSobolevRealFun hs (G t) (X t : UnitAddCircle)) *
        (circleSobolevRealFun hs (G t) (X t : UnitAddCircle) -
          circleConv ψ (circleSobolevRealFun hs (ρ t)) (X t : UnitAddCircle)) +
        k * (circleSobolevRealFun hs (ρ t) (X t : UnitAddCircle) -
          circleSobolevMean (ρ 0))) I t ∧
    HasDerivWithinAt (fun τ ↦ circleSobolevRealFun hs (ρ τ) (X τ : UnitAddCircle))
      (-(circleSobolevRealFun hs (ρ t) (X t : UnitAddCircle)) *
        (circleSobolevRealFun hs (G t) (X t : UnitAddCircle) -
          circleConv ψ (circleSobolevRealFun hs (ρ t)) (X t : UnitAddCircle))) I t

/-- Definitional characterization of `IsEPACharacteristic`. -/
lemma isEPACharacteristic_iff (k : ℝ) (ψ : UnitAddCircle → ℝ) {s : ℝ} (hs : 1 / 2 < s)
    (I : Set ℝ) (G ρ : ℝ → CircleSobolev s ℂ) (u : ℝ → CircleSobolev (s + 1) ℂ)
    (X : ℝ → ℝ) :
    IsEPACharacteristic k ψ hs I G ρ u X ↔
      ContinuousOn X I ∧ ∀ t ∈ I,
        HasDerivWithinAt X (circleSobolevRealFun (by linarith) (u t) (X t : UnitAddCircle)) I t ∧
        HasDerivWithinAt (fun τ ↦ circleSobolevRealFun hs (G τ) (X τ : UnitAddCircle))
          (-(circleSobolevRealFun hs (G t) (X t : UnitAddCircle)) *
            (circleSobolevRealFun hs (G t) (X t : UnitAddCircle) -
              circleConv ψ (circleSobolevRealFun hs (ρ t)) (X t : UnitAddCircle)) +
            k * (circleSobolevRealFun hs (ρ t) (X t : UnitAddCircle) -
              circleSobolevMean (ρ 0))) I t ∧
        HasDerivWithinAt (fun τ ↦ circleSobolevRealFun hs (ρ τ) (X τ : UnitAddCircle))
          (-(circleSobolevRealFun hs (ρ t) (X t : UnitAddCircle)) *
            (circleSobolevRealFun hs (G t) (X t : UnitAddCircle) -
              circleConv ψ (circleSobolevRealFun hs (ρ t)) (X t : UnitAddCircle))) I t :=
  Iff.rfl

/-- Restriction of an EPA characteristic trajectory to a subset $J \subseteq I$. -/
theorem IsEPACharacteristic.mono {k : ℝ} {ψ : UnitAddCircle → ℝ} {s : ℝ} {hs : 1 / 2 < s}
    {I J : Set ℝ} {G ρ : ℝ → CircleSobolev s ℂ} {u : ℝ → CircleSobolev (s + 1) ℂ}
    {X : ℝ → ℝ} (hX : IsEPACharacteristic k ψ hs I G ρ u X) (hJI : J ⊆ I) :
    IsEPACharacteristic k ψ hs J G ρ u X := by
  refine ⟨hX.1.mono hJI, fun t ht ↦ ?_⟩
  obtain ⟨hdX, hdG, hdρ⟩ := hX.2 t (hJI ht)
  exact ⟨hdX.mono hJI, hdG.mono hJI, hdρ.mono hJI⟩

/-- Solution predicate for the 1D periodic Euler–Poisson–alignment system on a time set
$I \subseteq \mathbb{R}$ containing $0$: continuity in $H^s \times H^s \times H^{s+1}$,
real-valuedness, nonnegativity and mass conservation of $\rho$, the velocity relation
$u_x = G - \psi * \rho$, the Eulerian PDEs $G_t = -(Gu)_x + k(\rho - c)$ and
$\rho_t = -(\rho u)_x$ in $H^{s-1}(\mathbb{T})$, the momentum PDE
$u_t = -u u_x - k \Phi_x + \psi * (\rho u) - u(\psi * \rho)$ in $H^s(\mathbb{T})$, and existence
and surjectivity of characteristic trajectories. -/
@[expose]
def IsEPASolutionOn (k : ℝ) (ψ : UnitAddCircle → ℝ) {s : ℝ} (hs : 1 / 2 < s)
    (I : Set ℝ) (G ρ : ℝ → CircleSobolev s ℂ) (u : ℝ → CircleSobolev (s + 1) ℂ) : Prop :=
  0 ∈ I ∧ ContinuousOn G I ∧ ContinuousOn ρ I ∧ ContinuousOn u I ∧
  (∀ t ∈ I, IsRealCircleSobolev s (G t) ∧ IsNonnegCircleSobolev hs (ρ t) ∧
    IsRealCircleSobolev (s + 1) (u t) ∧ circleSobolevMean (ρ t) = circleSobolevMean (ρ 0)) ∧
  (∀ t ∈ I, ∀ x : UnitAddCircle,
    circleSobolevRealFun hs (CircleSobolev.derivative 1 le_rfl (u t)) x =
      circleSobolevRealFun hs (G t) x - circleConv ψ (circleSobolevRealFun hs (ρ t)) x) ∧
  (∀ t ∈ I,
    HasDerivWithinAt (fun τ ↦ CircleSobolev.inclusion (by linarith : s - 1 ≤ s) (G τ))
      (-CircleSobolev.derivative 1 (by linarith)
        (circleSobolevMul hs (G t) (CircleSobolev.inclusion (by linarith : s ≤ s + 1) (u t))) +
        (k : ℂ) • CircleSobolev.inclusion (by linarith : s - 1 ≤ s)
          (ρ t - CircleSobolev.single 0 ((circleSobolevMean (ρ 0) : ℝ) : ℂ))) I t ∧
    HasDerivWithinAt (fun τ ↦ CircleSobolev.inclusion (by linarith : s - 1 ≤ s) (ρ τ))
      (-CircleSobolev.derivative 1 (by linarith)
        (circleSobolevMul hs (ρ t) (CircleSobolev.inclusion (by linarith : s ≤ s + 1) (u t))))
      I t ∧
    HasDerivWithinAt (fun τ ↦ CircleSobolev.inclusion (by linarith : s ≤ s + 1) (u τ))
      (-circleSobolevMul hs
        (CircleSobolev.inclusion (by linarith : s ≤ s + 1) (u t))
        (CircleSobolev.derivative 1 le_rfl (u t)) -
        (k : ℂ) • CircleSobolev.derivative 1 (by linarith : s + 1 ≤ s + 2)
          (poissonPotential (ρ t)) +
        (circleConvOp ψ
          (circleSobolevMul hs (ρ t)
            (CircleSobolev.inclusion (by linarith : s ≤ s + 1) (u t))) -
        circleSobolevMul hs (CircleSobolev.inclusion (by linarith : s ≤ s + 1) (u t))
          (circleConvOp ψ (ρ t))))
      I t) ∧
  (∀ x₀ : ℝ, ∃ X : ℝ → ℝ, X 0 = x₀ ∧ IsEPACharacteristic k ψ hs I G ρ u X) ∧
  (∀ t ∈ I, ∀ y : UnitAddCircle, ∃ X : ℝ → ℝ,
    IsEPACharacteristic k ψ hs I G ρ u X ∧ (X t : UnitAddCircle) = y)

/-- Definitional characterization of `IsEPASolutionOn`. -/
lemma isEPASolutionOn_iff (k : ℝ) (ψ : UnitAddCircle → ℝ) {s : ℝ} (hs : 1 / 2 < s)
    (I : Set ℝ) (G ρ : ℝ → CircleSobolev s ℂ) (u : ℝ → CircleSobolev (s + 1) ℂ) :
    IsEPASolutionOn k ψ hs I G ρ u ↔
      0 ∈ I ∧ ContinuousOn G I ∧ ContinuousOn ρ I ∧ ContinuousOn u I ∧
      (∀ t ∈ I, IsRealCircleSobolev s (G t) ∧ IsNonnegCircleSobolev hs (ρ t) ∧
        IsRealCircleSobolev (s + 1) (u t) ∧ circleSobolevMean (ρ t) = circleSobolevMean (ρ 0)) ∧
      (∀ t ∈ I, ∀ x : UnitAddCircle,
        circleSobolevRealFun hs (CircleSobolev.derivative 1 le_rfl (u t)) x =
          circleSobolevRealFun hs (G t) x - circleConv ψ (circleSobolevRealFun hs (ρ t)) x) ∧
      (∀ t ∈ I,
        HasDerivWithinAt (fun τ ↦ CircleSobolev.inclusion (by linarith : s - 1 ≤ s) (G τ))
          (-CircleSobolev.derivative 1 (by linarith)
            (circleSobolevMul hs (G t)
              (CircleSobolev.inclusion (by linarith : s ≤ s + 1) (u t))) +
            (k : ℂ) • CircleSobolev.inclusion (by linarith : s - 1 ≤ s)
              (ρ t - CircleSobolev.single 0 ((circleSobolevMean (ρ 0) : ℝ) : ℂ))) I t ∧
        HasDerivWithinAt (fun τ ↦ CircleSobolev.inclusion (by linarith : s - 1 ≤ s) (ρ τ))
          (-CircleSobolev.derivative 1 (by linarith)
            (circleSobolevMul hs (ρ t)
              (CircleSobolev.inclusion (by linarith : s ≤ s + 1) (u t))))
          I t ∧
        HasDerivWithinAt (fun τ ↦ CircleSobolev.inclusion (by linarith : s ≤ s + 1) (u τ))
          (-circleSobolevMul hs
            (CircleSobolev.inclusion (by linarith : s ≤ s + 1) (u t))
            (CircleSobolev.derivative 1 le_rfl (u t)) -
            (k : ℂ) • CircleSobolev.derivative 1 (by linarith : s + 1 ≤ s + 2)
              (poissonPotential (ρ t)) +
            (circleConvOp ψ
              (circleSobolevMul hs (ρ t)
                (CircleSobolev.inclusion (by linarith : s ≤ s + 1) (u t))) -
            circleSobolevMul hs (CircleSobolev.inclusion (by linarith : s ≤ s + 1) (u t))
              (circleConvOp ψ (ρ t))))
          I t) ∧
      (∀ x₀ : ℝ, ∃ X : ℝ → ℝ, X 0 = x₀ ∧ IsEPACharacteristic k ψ hs I G ρ u X) ∧
      (∀ t ∈ I, ∀ y : UnitAddCircle, ∃ X : ℝ → ℝ,
        IsEPACharacteristic k ψ hs I G ρ u X ∧ (X t : UnitAddCircle) = y) :=
  Iff.rfl

/-- Restriction of an EPA solution on `I` to any subset $J \subseteq I$ containing $0$. -/
theorem IsEPASolutionOn.mono {k : ℝ} {ψ : UnitAddCircle → ℝ} {s : ℝ} {hs : 1 / 2 < s}
    {I J : Set ℝ} {G ρ : ℝ → CircleSobolev s ℂ} {u : ℝ → CircleSobolev (s + 1) ℂ}
    (hsol : IsEPASolutionOn k ψ hs I G ρ u) (h0 : (0 : ℝ) ∈ J) (hJI : J ⊆ I) :
    IsEPASolutionOn k ψ hs J G ρ u := by
  rcases hsol with ⟨_, hG, hρ, hu, hreg, hux, hpde, hex, hsurj⟩
  refine ⟨h0, hG.mono hJI, hρ.mono hJI, hu.mono hJI,
    fun t ht ↦ hreg t (hJI ht),
    fun t ht x ↦ hux t (hJI ht) x,
    fun t ht ↦ ⟨(hpde t (hJI ht)).1.mono hJI, (hpde t (hJI ht)).2.1.mono hJI,
      (hpde t (hJI ht)).2.2.mono hJI⟩,
    fun x₀ ↦ ?_, fun t ht y ↦ ?_⟩
  · obtain ⟨X, hX0, hXchar⟩ := hex x₀
    exact ⟨X, hX0, hXchar.mono hJI⟩
  · obtain ⟨X, hXchar, hXt⟩ := hsurj t (hJI ht) y
    exact ⟨X, hXchar.mono hJI, hXt⟩

/-- **Necessity of mean compatibility**: along any EPA solution on `I` with integrable influence
kernel $\psi \in L^1(\mathbb{T})$, integrating $u_x = G - \psi * \rho$ over `UnitAddCircle` yields
`IsMeanCompatible ψ (G t) (ρ t)` for every $t \in I$. -/
theorem IsEPASolutionOn.isMeanCompatible {k : ℝ} {ψ : UnitAddCircle → ℝ} {s : ℝ} {hs : 1 / 2 < s}
    {I : Set ℝ} {G ρ : ℝ → CircleSobolev s ℂ} {u : ℝ → CircleSobolev (s + 1) ℂ}
    (hsol : IsEPASolutionOn k ψ hs I G ρ u) (hψ : Integrable ψ volume) :
    ∀ t ∈ I, IsMeanCompatible ψ (G t) (ρ t) := by
  intro t ht
  have hρ_real : IsRealCircleSobolev s (ρ t) := (hsol.2.2.2.2.1 t ht).2.1.1
  have hux := hsol.2.2.2.2.2.1 t ht
  have hint_G : Integrable (circleSobolevRealFun hs (G t)) volume :=
    (continuous_circleSobolevRealFun hs (G t)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_conv : Integrable (circleConv ψ (circleSobolevRealFun hs (ρ t))) volume :=
    (continuous_circleConv hψ (continuous_circleSobolevRealFun hs (ρ t)))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlhs : ∫ x : UnitAddCircle,
      circleSobolevRealFun hs (CircleSobolev.derivative 1 le_rfl (u t)) x = 0 := by
    rw [integral_circleSobolevRealFun_eq_mean, circleSobolevMean_derivative]
  have hconv_int : ∫ x : UnitAddCircle, circleConv ψ (circleSobolevRealFun hs (ρ t)) x =
      (∫ y : UnitAddCircle, ψ y) * circleSobolevMean (ρ t) := by
    have hfn : circleConv ψ (circleSobolevRealFun hs (ρ t)) =
        circleSobolevRealFun hs (circleConvSobolev hψ (ρ t)) :=
      funext fun x ↦ (circleSobolevRealFun_circleConvSobolev hψ hs hρ_real x).symm
    rw [hfn, integral_circleSobolevRealFun_eq_mean, circleSobolevMean_circleConvSobolev]
  have heq : (0 : ℝ) =
      circleSobolevMean (G t) - (∫ y : UnitAddCircle, ψ y) * circleSobolevMean (ρ t) := by
    rw [← hlhs, funext hux, integral_sub hint_G hint_conv,
      integral_circleSobolevRealFun_eq_mean, hconv_int]
  rw [isMeanCompatible_iff]
  linarith

/-- Global-in-time solution to the 1D periodic EPA system on $[0, \infty)$ with initial data
$(G_0, \rho_0)$. -/
@[expose]
def IsGlobalEPASolution (k : ℝ) (ψ : UnitAddCircle → ℝ) {s : ℝ} (hs : 1 / 2 < s)
    (G₀ ρ₀ : CircleSobolev s ℂ) (G ρ : ℝ → CircleSobolev s ℂ)
    (u : ℝ → CircleSobolev (s + 1) ℂ) : Prop :=
  IsEPASolutionOn k ψ hs (Ici 0) G ρ u ∧ G 0 = G₀ ∧ ρ 0 = ρ₀

/-- Definitional characterization of `IsGlobalEPASolution`. -/
@[simp, grind =]
lemma isGlobalEPASolution_iff (k : ℝ) (ψ : UnitAddCircle → ℝ) {s : ℝ} (hs : 1 / 2 < s)
    (G₀ ρ₀ : CircleSobolev s ℂ) (G ρ : ℝ → CircleSobolev s ℂ)
    (u : ℝ → CircleSobolev (s + 1) ℂ) :
    IsGlobalEPASolution k ψ hs G₀ ρ₀ G ρ u ↔
      IsEPASolutionOn k ψ hs (Ici 0) G ρ u ∧ G 0 = G₀ ∧ ρ 0 = ρ₀ :=
  Iff.rfl

/-- Maximal lifespan interval $\{t \in \mathbb{R} \mid 0 \le t \text{ and } t < T_{\max}\}$ for
$T_{\max} \in [0, \infty]$. -/
def maximalLifespanInterval (T_max : ℝ≥0∞) : Set ℝ :=
  {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T_max}

/-- Definitional equality for `maximalLifespanInterval`. -/
lemma maximalLifespanInterval_def (T_max : ℝ≥0∞) :
    maximalLifespanInterval T_max = {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T_max} := (rfl)

/-- Membership characterization for `maximalLifespanInterval`. -/
@[simp, grind =]
lemma mem_maximalLifespanInterval {T_max : ℝ≥0∞} {t : ℝ} :
    t ∈ maximalLifespanInterval T_max ↔ 0 ≤ t ∧ ENNReal.ofReal t < T_max := (Iff.rfl)

/-- When $T_{\max} = \infty$, `maximalLifespanInterval ⊤` is the half-line $[0, \infty)$. -/
@[simp]
theorem maximalLifespanInterval_top : maximalLifespanInterval ⊤ = Ici 0 := by
  ext t
  simp [maximalLifespanInterval_def, ENNReal.ofReal_lt_top]

/-- When $T_{\max} < \infty$, `maximalLifespanInterval T_max` is the half-open interval
$[0, T_{\max})$. -/
theorem maximalLifespanInterval_of_ne_top {T_max : ℝ≥0∞} (hT : T_max ≠ ⊤) :
    maximalLifespanInterval T_max = Ico 0 T_max.toReal := by
  ext t
  simp only [mem_maximalLifespanInterval, mem_Ico]
  constructor
  · rintro ⟨ht0, ht⟩
    exact ⟨ht0, (ENNReal.ofReal_lt_iff_lt_toReal ht0 hT).mp ht⟩
  · rintro ⟨ht0, ht⟩
    exact ⟨ht0, (ENNReal.ofReal_lt_iff_lt_toReal ht0 hT).mpr ht⟩

/-- Maximal solution to the 1D periodic EPA system with lifespan $T_{\max} \in (0, \infty]$ and
Beale–Kato–Majda blowup criterion at finite $T_{\max} < \infty$:
$$
  \int_0^{T_{\max}} \bigl(\|G(t)\|_{C(\mathbb{T})} + \|\rho(t)\|_{C(\mathbb{T})}\bigr)\,dt = \infty.
$$ -/
@[expose]
def IsMaximalEPASolution (k : ℝ) (ψ : UnitAddCircle → ℝ) {s : ℝ} (hs : 1 / 2 < s)
    (G₀ ρ₀ : CircleSobolev s ℂ) (T_max : ℝ≥0∞)
    (G ρ : ℝ → CircleSobolev s ℂ) (u : ℝ → CircleSobolev (s + 1) ℂ) : Prop :=
  0 < T_max ∧ IsEPASolutionOn k ψ hs (maximalLifespanInterval T_max) G ρ u ∧
  G 0 = G₀ ∧ ρ 0 = ρ₀ ∧
  (T_max < ⊤ →
    ∫⁻ t in Ioo 0 T_max.toReal,
      ENNReal.ofReal (‖(G t).toContinuousMap 1 hs‖ + ‖(ρ t).toContinuousMap 1 hs‖) = ⊤)

/-- Definitional characterization of `IsMaximalEPASolution`. -/
lemma isMaximalEPASolution_iff (k : ℝ) (ψ : UnitAddCircle → ℝ) {s : ℝ} (hs : 1 / 2 < s)
    (G₀ ρ₀ : CircleSobolev s ℂ) (T_max : ℝ≥0∞)
    (G ρ : ℝ → CircleSobolev s ℂ) (u : ℝ → CircleSobolev (s + 1) ℂ) :
    IsMaximalEPASolution k ψ hs G₀ ρ₀ T_max G ρ u ↔
      0 < T_max ∧ IsEPASolutionOn k ψ hs (maximalLifespanInterval T_max) G ρ u ∧
      G 0 = G₀ ∧ ρ 0 = ρ₀ ∧
      (T_max < ⊤ →
        ∫⁻ t in Ioo 0 T_max.toReal,
          ENNReal.ofReal (‖(G t).toContinuousMap 1 hs‖ + ‖(ρ t).toContinuousMap 1 hs‖) = ⊤) :=
  Iff.rfl

/-- A maximal EPA solution with infinite lifespan $T_{\max} = \infty$ is a global EPA solution. -/
theorem IsMaximalEPASolution.isGlobalEPASolution_of_eq_top
    {k : ℝ} {ψ : UnitAddCircle → ℝ} {s : ℝ} {hs : 1 / 2 < s}
    {G₀ ρ₀ : CircleSobolev s ℂ} {T_max : ℝ≥0∞}
    {G ρ : ℝ → CircleSobolev s ℂ} {u : ℝ → CircleSobolev (s + 1) ℂ}
    (hmax : IsMaximalEPASolution k ψ hs G₀ ρ₀ T_max G ρ u) (hT : T_max = ⊤) :
    IsGlobalEPASolution k ψ hs G₀ ρ₀ G ρ u := by
  subst hT
  rcases hmax with ⟨_, hsol, hG0, hρ0, _⟩
  rw [maximalLifespanInterval_top] at hsol
  exact ⟨hsol, hG0, hρ0⟩

/-- **BKM continuation from uniform pointwise bounds**: if a maximal EPA solution satisfies
$|G(t, x)| \le M$ and $\rho(t, x) \le M$ uniformly on its lifespan interval (with $M \ge 0$),
then $T_{\max} = \infty$. -/
theorem IsMaximalEPASolution.eq_top_of_bdd
    {k : ℝ} {ψ : UnitAddCircle → ℝ} {s : ℝ} {hs : 1 / 2 < s}
    {G₀ ρ₀ : CircleSobolev s ℂ} {T_max : ℝ≥0∞}
    {G ρ : ℝ → CircleSobolev s ℂ} {u : ℝ → CircleSobolev (s + 1) ℂ}
    (hmax : IsMaximalEPASolution k ψ hs G₀ ρ₀ T_max G ρ u)
    {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ t ∈ maximalLifespanInterval T_max, ∀ x : UnitAddCircle,
      |circleSobolevRealFun hs (G t) x| ≤ M ∧ circleSobolevRealFun hs (ρ t) x ≤ M) :
    T_max = ⊤ := by
  by_contra hne
  have hlt : T_max < ⊤ := lt_top_iff_ne_top.mpr hne
  rcases hmax with ⟨_, hsol, _, _, hbkm⟩
  have hinf := hbkm hlt
  have hIoo_sub : Ioo 0 T_max.toReal ⊆ maximalLifespanInterval T_max := by
    rw [maximalLifespanInterval_of_ne_top hne]
    exact Ioo_subset_Ico_self
  have hle_const : ∀ t ∈ Ioo 0 T_max.toReal,
      ENNReal.ofReal (‖(G t).toContinuousMap 1 hs‖ + ‖(ρ t).toContinuousMap 1 hs‖) ≤
        ENNReal.ofReal (2 * M) := by
    intro t ht
    have ht_mem : t ∈ maximalLifespanInterval T_max := hIoo_sub ht
    have hreg := hsol.2.2.2.2.1 t ht_mem
    have hG_norm : ‖(G t).toContinuousMap 1 hs‖ ≤ M :=
      norm_toContinuousMap_le_of_abs_le hs hreg.1 hM fun x ↦ (hbdd t ht_mem x).1
    have hρ_norm : ‖(ρ t).toContinuousMap 1 hs‖ ≤ M :=
      norm_toContinuousMap_le_of_abs_le hs hreg.2.1.1 hM fun x ↦ by
        rw [abs_of_nonneg (hreg.2.1.2 x)]
        exact (hbdd t ht_mem x).2
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hbound : ∫⁻ t in Ioo 0 T_max.toReal,
      ENNReal.ofReal (‖(G t).toContinuousMap 1 hs‖ + ‖(ρ t).toContinuousMap 1 hs‖) ≤
      ENNReal.ofReal (2 * M) * volume (Ioo 0 T_max.toReal) := by
    calc ∫⁻ t in Ioo 0 T_max.toReal,
          ENNReal.ofReal (‖(G t).toContinuousMap 1 hs‖ + ‖(ρ t).toContinuousMap 1 hs‖)
        ≤ ∫⁻ _ in Ioo 0 T_max.toReal, ENNReal.ofReal (2 * M) :=
          setLIntegral_mono_ae aemeasurable_const
            (Eventually.of_forall fun t ht ↦ hle_const t ht)
      _ = ENNReal.ofReal (2 * M) * volume (Ioo 0 T_max.toReal) := by
          rw [setLIntegral_const]
  have hfin : ENNReal.ofReal (2 * M) * volume (Ioo 0 T_max.toReal) < ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  rw [hinf] at hbound
  exact (lt_of_le_of_lt hbound hfin).ne rfl

end EPASystem

/-! ### Steady-State and Negative Witnesses Under Standard Lean Axioms -/

section Witnesses

/-- Constant steady-state field $G_{\mathrm{st}} \equiv c \int_{\mathbb{T}} \psi$ in
`CircleSobolev s ℂ`. -/
def steadyStateG (ψ : UnitAddCircle → ℝ) (s : ℝ) (c : ℝ) : CircleSobolev s ℂ :=
  CircleSobolev.single 0 (((c * ∫ y : UnitAddCircle, ψ y : ℝ) : ℂ))

/-- Constant steady-state density $\rho_{\mathrm{st}} \equiv c$ in `CircleSobolev s ℂ`. -/
def steadyStateRho (s : ℝ) (c : ℝ) : CircleSobolev s ℂ :=
  CircleSobolev.single 0 (c : ℂ)

/-- Constant steady-state velocity $u_{\mathrm{st}} \equiv v_0$ in `CircleSobolev (s + 1) ℂ`. -/
def steadyStateU (s : ℝ) (v₀ : ℝ) : CircleSobolev (s + 1) ℂ :=
  CircleSobolev.single 0 (v₀ : ℂ)

/-- Definitional equality for `steadyStateG`. -/
lemma steadyStateG_def (ψ : UnitAddCircle → ℝ) (s : ℝ) (c : ℝ) :
    steadyStateG ψ s c =
      CircleSobolev.single 0 (((c * ∫ y : UnitAddCircle, ψ y : ℝ) : ℂ)) := (rfl)

/-- Definitional equality for `steadyStateRho`. -/
lemma steadyStateRho_def (s : ℝ) (c : ℝ) :
    steadyStateRho s c = CircleSobolev.single 0 (c : ℂ) := (rfl)

/-- Definitional equality for `steadyStateU`. -/
lemma steadyStateU_def (s : ℝ) (v₀ : ℝ) :
    steadyStateU s v₀ = CircleSobolev.single 0 (v₀ : ℂ) := (rfl)

/-- Real representative of `steadyStateG` is the constant $c \int_{\mathbb{T}} \psi$. -/
@[grind =]
lemma circleSobolevRealFun_steadyStateG {s : ℝ} (hs : 1 / 2 < s) (ψ : UnitAddCircle → ℝ) (c : ℝ)
    (x : UnitAddCircle) :
    circleSobolevRealFun hs (steadyStateG ψ s c) x = c * ∫ y : UnitAddCircle, ψ y := by
  simp [steadyStateG_def]

/-- Real representative of `steadyStateRho` is the constant $c$. -/
@[grind =]
lemma circleSobolevRealFun_steadyStateRho {s : ℝ} (hs : 1 / 2 < s) (c : ℝ) (x : UnitAddCircle) :
    circleSobolevRealFun hs (steadyStateRho s c) x = c := by
  simp [steadyStateRho_def]

/-- Real representative of `steadyStateU` is the constant $v_0$. -/
@[grind =]
lemma circleSobolevRealFun_steadyStateU {s : ℝ} (hs : 1 / 2 < s + 1) (v₀ : ℝ)
    (x : UnitAddCircle) :
    circleSobolevRealFun hs (steadyStateU s v₀) x = v₀ := by
  simp [steadyStateU_def]

/-- Mean value of `steadyStateRho s c` equals $c$. -/
@[grind =]
lemma circleSobolevMean_steadyStateRho (s : ℝ) (c : ℝ) :
    circleSobolevMean (steadyStateRho s c) = c := by
  simp [steadyStateRho_def, circleSobolevMean_apply]

/-- The steady-state pair `(steadyStateG ψ s c, steadyStateRho s c)` satisfies
`IsMeanCompatible ψ`. -/
theorem isMeanCompatible_steadyState (ψ : UnitAddCircle → ℝ) (s : ℝ) (c : ℝ) :
    IsMeanCompatible ψ (steadyStateG ψ s c) (steadyStateRho s c) := by
  simp [IsMeanCompatible, steadyStateG_def, steadyStateRho_def, mul_comm]

/-- **Steady-state global solution witness**: for every $k, v_0 \in \mathbb{R}$, $c \ge 0$,
$\psi : \mathbb{T} \to \mathbb{R}$, and $s > 1/2$, the spatially constant triple
$(c \int \psi, c, v_0)$ is a global solution to the 1D periodic EPA system. -/
theorem isGlobalEPASolution_steadyState (k : ℝ) (ψ : UnitAddCircle → ℝ) {s : ℝ} (hs : 1 / 2 < s)
    {c : ℝ} (hc : 0 ≤ c) (v₀ : ℝ) :
    IsGlobalEPASolution k ψ hs (steadyStateG ψ s c) (steadyStateRho s c)
      (fun _ ↦ steadyStateG ψ s c) (fun _ ↦ steadyStateRho s c) (fun _ ↦ steadyStateU s v₀) := by
  refine ⟨⟨mem_Ici.mpr le_rfl, continuousOn_const, continuousOn_const, continuousOn_const,
      ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
  · intro t _
    exact ⟨isRealCircleSobolev_single_zero_ofReal s _,
      isNonnegCircleSobolev_single_zero_ofReal hs hc,
      isRealCircleSobolev_single_zero_ofReal (s + 1) v₀, rfl⟩
  · intro t _ x
    have hderiv : CircleSobolev.derivative 1 le_rfl (steadyStateU s v₀) = 0 := by
      simp [steadyStateU_def, CircleSobolev.derivative_single]
    rw [hderiv]
    have hzero : circleSobolevRealFun hs (0 : CircleSobolev s ℂ) x = 0 := by
      simp [circleSobolevRealFun_apply]
    have hconv : circleConv ψ (circleSobolevRealFun hs (steadyStateRho s c)) x =
        c * ∫ y : UnitAddCircle, ψ y := by
      have hfn : circleSobolevRealFun hs (steadyStateRho s c) = fun _ ↦ c :=
        funext (circleSobolevRealFun_steadyStateRho hs c)
      rw [hfn, circleConv_const_right]
    rw [hzero, circleSobolevRealFun_steadyStateG, hconv, sub_self]
  · intro t _
    have hmul_sz : ∀ z₁ z₂ : ℂ,
        circleSobolevMul hs (CircleSobolev.single (s := s) 0 z₁)
          (CircleSobolev.single (s := s) 0 z₂) = CircleSobolev.single 0 (z₁ * z₂) :=
      fun z₁ z₂ ↦ CircleSobolev.toContinuousMap_injective 1 hs (ContinuousMap.ext fun x ↦ by
        simp [toContinuousMap_circleSobolevMul, CircleSobolev.toContinuousMap_single])
    have hconv_sz : ∀ z : ℂ,
        circleConvOp ψ (CircleSobolev.single (s := s) 0 z) =
          CircleSobolev.single 0 ((∫ y : UnitAddCircle, (ψ y : ℂ)) * z) := fun z ↦ by
      ext n
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · simp [hn]
    have hdG_rhs : -CircleSobolev.derivative 1 (by linarith : (s - 1) + 1 ≤ s)
        (circleSobolevMul hs (steadyStateG ψ s c)
          (CircleSobolev.inclusion (by linarith : s ≤ s + 1) (steadyStateU s v₀))) +
        (k : ℂ) • CircleSobolev.inclusion (by linarith : s - 1 ≤ s)
          (steadyStateRho s c -
            CircleSobolev.single 0 ((circleSobolevMean (steadyStateRho s c) : ℝ) : ℂ)) = 0 := by
      simp [circleSobolevMul_def, steadyStateG_def, steadyStateRho_def, steadyStateU_def]
    have hdρ_rhs : -CircleSobolev.derivative 1 (by linarith : (s - 1) + 1 ≤ s)
        (circleSobolevMul hs (steadyStateRho s c)
          (CircleSobolev.inclusion (by linarith : s ≤ s + 1) (steadyStateU s v₀))) = 0 := by
      simp [circleSobolevMul_def, steadyStateRho_def, steadyStateU_def]
    have hpois : poissonPotential (steadyStateRho s c) = 0 := by
      ext n
      rcases eq_or_ne n 0 with rfl | hn <;> simp [steadyStateRho_def, *]
    have hdu_rhs : -circleSobolevMul hs
          (CircleSobolev.inclusion (by linarith : s ≤ s + 1) (steadyStateU s v₀))
          (CircleSobolev.derivative 1 le_rfl (steadyStateU s v₀)) -
          (k : ℂ) • CircleSobolev.derivative 1 (by linarith : s + 1 ≤ s + 2)
            (poissonPotential (steadyStateRho s c)) +
          (circleConvOp ψ (circleSobolevMul hs (steadyStateRho s c)
              (CircleSobolev.inclusion (by linarith : s ≤ s + 1) (steadyStateU s v₀))) -
          circleSobolevMul hs
            (CircleSobolev.inclusion (by linarith : s ≤ s + 1) (steadyStateU s v₀))
            (circleConvOp ψ (steadyStateRho s c))) = 0 := by
      have hdu_zero : CircleSobolev.derivative 1 le_rfl (steadyStateU s v₀) = 0 := by
        ext n
        simp [steadyStateU_def]
      rw [hdu_zero, hpois, map_zero, smul_zero, sub_zero, steadyStateU_def, steadyStateRho_def]
      have hz : circleSobolevMul hs (CircleSobolev.single (s := s) 0 (v₀ : ℂ)) 0 = 0 :=
        CircleSobolev.toContinuousMap_injective 1 hs (ContinuousMap.ext fun x ↦ by simp)
      simp only [CircleSobolev.inclusion_single, hz, neg_zero, zero_add, hmul_sz, hconv_sz,
        sub_eq_zero]
      congr 1
      ring
    rw [hdG_rhs, hdρ_rhs, hdu_rhs]
    exact ⟨hasDerivWithinAt_const t (Ici 0) _, hasDerivWithinAt_const t (Ici 0) _,
      hasDerivWithinAt_const t (Ici 0) _⟩
  · intro x₀
    refine ⟨fun t ↦ x₀ + v₀ * t, by simp, ?_⟩
    refine ⟨(continuous_const.add (continuous_const.mul continuous_id)).continuousOn,
      fun t _ ↦ ?_⟩
    have hconv : circleConv ψ (circleSobolevRealFun hs (steadyStateRho s c))
        ((x₀ + v₀ * t : ℝ) : UnitAddCircle) = c * ∫ y : UnitAddCircle, ψ y := by
      have hfn : circleSobolevRealFun hs (steadyStateRho s c) = fun _ ↦ c :=
        funext (circleSobolevRealFun_steadyStateRho hs c)
      rw [hfn, circleConv_const_right]
    refine ⟨?_, ?_, ?_⟩
    · simp only [circleSobolevRealFun_steadyStateU]
      have hd : HasDerivAt (fun τ : ℝ ↦ x₀ + v₀ * τ) v₀ t := by
        simpa using (hasDerivAt_id t |>.const_mul v₀).const_add x₀
      exact hd.hasDerivWithinAt
    · simp only [circleSobolevRealFun_steadyStateG, circleSobolevRealFun_steadyStateRho,
        circleSobolevMean_steadyStateRho, hconv, sub_self, mul_zero, add_zero]
      exact hasDerivWithinAt_const t (Ici 0) _
    · simp only [circleSobolevRealFun_steadyStateG, circleSobolevRealFun_steadyStateRho,
        hconv, sub_self, mul_zero]
      exact hasDerivWithinAt_const t (Ici 0) _
  · intro t _ y
    obtain ⟨x_y, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine ⟨fun τ ↦ (x_y - v₀ * t) + v₀ * τ, ?_, ?_⟩
    · refine ⟨(continuous_const.add (continuous_const.mul continuous_id)).continuousOn,
        fun τ _ ↦ ?_⟩
      have hconv : circleConv ψ (circleSobolevRealFun hs (steadyStateRho s c))
           (((x_y - v₀ * t) + v₀ * τ : ℝ) : UnitAddCircle) = c * ∫ z : UnitAddCircle, ψ z := by
        have hfn : circleSobolevRealFun hs (steadyStateRho s c) = fun _ ↦ c :=
          funext (circleSobolevRealFun_steadyStateRho hs c)
        rw [hfn, circleConv_const_right]
      refine ⟨?_, ?_, ?_⟩
      · simp only [circleSobolevRealFun_steadyStateU]
        have hd : HasDerivAt (fun r : ℝ ↦ (x_y - v₀ * t) + v₀ * r) v₀ τ := by
          simpa using (hasDerivAt_id τ |>.const_mul v₀).const_add (x_y - v₀ * t)
        exact hd.hasDerivWithinAt
      · simp only [circleSobolevRealFun_steadyStateG, circleSobolevRealFun_steadyStateRho,
          circleSobolevMean_steadyStateRho, hconv, sub_self, mul_zero, add_zero]
        exact hasDerivWithinAt_const τ (Ici 0) _
      · simp only [circleSobolevRealFun_steadyStateG, circleSobolevRealFun_steadyStateRho,
          hconv, sub_self, mul_zero]
        exact hasDerivWithinAt_const τ (Ici 0) _
    · simp [sub_add_cancel]

/-- **Steady-state maximal solution witness**: the spatially constant triple
$(c \int \psi, c, v_0)$ ($c \ge 0$) is a maximal EPA solution with $T_{\max} = \infty$. -/
theorem isMaximalEPASolution_steadyState (k : ℝ) (ψ : UnitAddCircle → ℝ) {s : ℝ} (hs : 1 / 2 < s)
    {c : ℝ} (hc : 0 ≤ c) (v₀ : ℝ) :
    IsMaximalEPASolution k ψ hs (steadyStateG ψ s c) (steadyStateRho s c) ⊤
      (fun _ ↦ steadyStateG ψ s c) (fun _ ↦ steadyStateRho s c) (fun _ ↦ steadyStateU s v₀) := by
  have hglob := isGlobalEPASolution_steadyState k ψ hs hc v₀
  refine ⟨ENNReal.zero_lt_top, ?_, hglob.2.1, hglob.2.2, fun h ↦ (lt_irrefl ⊤ h).elim⟩
  rw [maximalLifespanInterval_top]
  exact hglob.1

/-- Negative witness: a strictly negative constant density `single 0 (c : ℂ)` ($c < 0$) fails
`IsNonnegCircleSobolev`. -/
theorem not_isNonnegCircleSobolev_neg_const {s : ℝ} (hs : 1 / 2 < s) {c : ℝ} (hc : c < 0) :
    ¬ IsNonnegCircleSobolev hs (CircleSobolev.single (s := s) 0 (c : ℂ)) := by
  intro hnn
  have h0 := hnn.2 (0 : UnitAddCircle)
  simp only [circleSobolevRealFun_single_zero, Complex.ofReal_re] at h0
  linarith

/-- Negative witness: no global EPA solution exists for initial density `single 0 (c : ℂ)` with
$c < 0$. -/
theorem not_isGlobalEPASolution_neg_const (k : ℝ) (ψ : UnitAddCircle → ℝ) {s : ℝ} (hs : 1 / 2 < s)
    (G₀ : CircleSobolev s ℂ) {c : ℝ} (hc : c < 0)
    (G ρ : ℝ → CircleSobolev s ℂ) (u : ℝ → CircleSobolev (s + 1) ℂ) :
    ¬ IsGlobalEPASolution k ψ hs G₀ (CircleSobolev.single (s := s) 0 (c : ℂ)) G ρ u := by
  intro hglob
  have hρ0_nn : IsNonnegCircleSobolev hs (ρ 0) :=
    (hglob.1.2.2.2.2.1 0 (mem_Ici.mpr le_rfl)).2.1
  rw [hglob.2.2] at hρ0_nn
  exact not_isNonnegCircleSobolev_neg_const hs hc hρ0_nn

end Witnesses

end EulerPoissonAlignment
