module

public import PaperLib.Probability.StochasticDifferentialEquation.CaratheodorySolution
public import PaperLib.Probability.StochasticDifferentialEquation.MultidimLipschitz
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Probability.StochasticDifferentialEquation.MonotoneCoercive
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth Concave Steklov Primitives for Lyapunov and Osgood SDE Potentials

This module constructs $C^2$ concave Steklov-regularized primitives for coercive Lyapunov growth
moduli and Osgood local weak-monotonicity moduli in multidimensional stochastic differential
equations under standard Lean axioms:

1. **Lyapunov Steklov primitive** (`lyapunovSteklovAvg`, `lyapunovSteklovPrimitive`,
   `lyapunovComposite`): for a continuous, nondecreasing, nonnegative modulus
   $\gamma : [0, \infty) \to [0, \infty)$, $\bar{\gamma}(r) = \int_r^{r+1} \gamma(u \vee 0)\,
   \mathrm{d}u$ is $C^1$ and nondecreasing, $\Phi(r) = \int_0^r (\bar{\gamma}(u) + 1)^{-1}\,
   \mathrm{d}u$ is $C^2$, concave, satisfies $\Phi'(r)(1 + \gamma(r)) \le 1$, diverges as
   $r \to \infty$ under $\int_0^\infty (\gamma(r) + 1)^{-1}\,\mathrm{d}r = \infty$, and yields
   a $C^2$ coercive composite potential $W = \Phi \circ V$ with Itô drift bound $\le f(s)$ under
   `HasCoerciveLyapunovBound`.
2. **Osgood Steklov primitive** (`osgoodSteklovAvg`, `osgoodSteklovPrimitive`,
   `osgoodNormSqPotential`): for a continuous, nondecreasing, nonnegative modulus
   $\eta : [0, 1) \to [0, \infty)$ and $0 < c < 1$, $\delta, \varepsilon > 0$,
   $\Psi_{c,\delta,\varepsilon}(r) = \int_0^r (\bar{\eta}_{c,\varepsilon}(u) + \delta)^{-1}\,
   \mathrm{d}u$ is $C^2$, nondecreasing, concave, satisfies $\Psi' \le \delta^{-1}$,
   $\Psi'(r)\,\eta(r) \le 1$ on $[0, c]$, grows arbitrarily large at any $a \in (0, 1)$ under the
   Osgood divergence condition, and gives the radial Itô drift bound for
   $z \mapsto \Psi_{c,\delta,\varepsilon}(\|z\|^2)$.

## Main declarations

* `PaperLib.ProbabilityTheory.lyapunovSteklovAvg`,
  `PaperLib.ProbabilityTheory.lyapunovSteklovPrimitive`,
  `PaperLib.ProbabilityTheory.lyapunovComposite`,
  `PaperLib.ProbabilityTheory.contDiff_lyapunovSteklovAvg`,
  `PaperLib.ProbabilityTheory.contDiff_lyapunovSteklovPrimitive`,
  `PaperLib.ProbabilityTheory.deriv_lyapunovSteklovPrimitive`,
  `PaperLib.ProbabilityTheory.deriv_lyapunovSteklovPrimitive_mul_one_add_le_one`,
  `PaperLib.ProbabilityTheory.deriv_deriv_lyapunovSteklovPrimitive_nonpos`,
  `PaperLib.ProbabilityTheory.tendsto_lyapunovSteklovPrimitive_atTop`,
  `PaperLib.ProbabilityTheory.contDiff_lyapunovComposite`,
  `PaperLib.ProbabilityTheory.lyapunovComposite_nonneg`,
  `PaperLib.ProbabilityTheory.tendsto_lyapunovComposite_cobounded`,
  `PaperLib.ProbabilityTheory.lyapunovComposite_ito_drift_le`.
* `PaperLib.ProbabilityTheory.osgoodSteklovAvg`,
  `PaperLib.ProbabilityTheory.osgoodSteklovPrimitive`,
  `PaperLib.ProbabilityTheory.osgoodNormSqPotential`,
  `PaperLib.ProbabilityTheory.contDiff_osgoodSteklovPrimitive`,
  `PaperLib.ProbabilityTheory.deriv_osgoodSteklovPrimitive`,
  `PaperLib.ProbabilityTheory.deriv_osgoodSteklovPrimitive_le_inv_delta`,
  `PaperLib.ProbabilityTheory.deriv_osgoodSteklovPrimitive_mul_le_one`,
  `PaperLib.ProbabilityTheory.deriv_deriv_osgoodSteklovPrimitive_nonpos`,
  `PaperLib.ProbabilityTheory.exists_osgoodSteklovPrimitive_ge`,
  `PaperLib.ProbabilityTheory.contDiff_osgoodNormSqPotential`,
  `PaperLib.ProbabilityTheory.osgoodNormSqPotential_ito_drift_le`.
-/

public section

open Filter MeasureTheory Set Topology ProbabilityTheory
open scoped ENNReal Matrix NNReal RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### 1. Private Chain-Rule and Steklov-Primitive Calculus Helpers -/

private lemma hasDerivAt_intervalIntegral_shift {g : ℝ → ℝ} (hg : Continuous g) (ε r : ℝ) :
    HasDerivAt (fun x ↦ ∫ u in x..(x + ε), g u) (g (r + ε) - g r) r := by
  have heq : (fun x ↦ ∫ u in x..(x + ε), g u) =
      fun x ↦ (∫ u in (0 : ℝ)..(x + ε), g u) - (∫ u in (0 : ℝ)..x, g u) := by
    funext x
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (μ := volume) 0 x)
      (hg.intervalIntegrable (μ := volume) x (x + ε))]
  rw [heq]
  have hF : ∀ y : ℝ, HasDerivAt (fun t ↦ ∫ u in (0 : ℝ)..t, g u) (g y) y := fun y ↦
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 y)
      (hg.stronglyMeasurableAtFilter volume (𝓝 y)) hg.continuousAt
  have h1 : HasDerivAt (fun x ↦ ∫ u in (0 : ℝ)..(x + ε), g u) (g (r + ε)) r := by
    have hcomp := (hF (r + ε)).comp r ((hasDerivAt_id r).add_const ε)
    simpa only [Function.comp_def, id_eq, mul_one] using hcomp
  exact h1.sub (hF r)

private lemma deriv_integral_inv_add {h : ℝ → ℝ} {δ : ℝ} (hh : Continuous h)
    (hne : ∀ u : ℝ, h u + δ ≠ 0) (r : ℝ) :
    deriv (fun x ↦ ∫ u in (0 : ℝ)..x, (h u + δ)⁻¹) r = (h r + δ)⁻¹ := by
  have hψ : Continuous (fun u ↦ (h u + δ)⁻¹) := (hh.add continuous_const).inv₀ hne
  exact (intervalIntegral.integral_hasDerivAt_right (hψ.intervalIntegrable 0 r)
    (hψ.stronglyMeasurableAtFilter volume (𝓝 r)) hψ.continuousAt).deriv

private lemma contDiff_integral_inv_add {h : ℝ → ℝ} {δ : ℝ} (hh : ContDiff ℝ 1 h)
    (hne : ∀ u : ℝ, h u + δ ≠ 0) :
    ContDiff ℝ 2 (fun x ↦ ∫ u in (0 : ℝ)..x, (h u + δ)⁻¹) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiff_succ_iff_deriv]
  have hψ_c1 : ContDiff ℝ 1 (fun u ↦ (h u + δ)⁻¹) := (hh.add contDiff_const).inv hne
  have hψ_cont : Continuous (fun u ↦ (h u + δ)⁻¹) := hψ_c1.continuous
  refine ⟨fun r ↦ (intervalIntegral.integral_hasDerivAt_right (hψ_cont.intervalIntegrable 0 r)
    (hψ_cont.stronglyMeasurableAtFilter volume (𝓝 r)) hψ_cont.continuousAt).differentiableAt,
    fun h1 ↦ by simp at h1, ?_⟩
  rw [show deriv (fun x ↦ ∫ u in (0 : ℝ)..x, (h u + δ)⁻¹) = fun u ↦ (h u + δ)⁻¹ from
    funext fun u ↦ deriv_integral_inv_add hh.continuous hne u]
  exact hψ_c1

private lemma deriv_deriv_integral_inv_add_nonpos {h : ℝ → ℝ} {δ : ℝ} (hh : ContDiff ℝ 1 h)
    (hne : ∀ u : ℝ, h u + δ ≠ 0) (hderiv_nonneg : ∀ r : ℝ, 0 ≤ deriv h r) (r : ℝ) :
    deriv (deriv (fun x ↦ ∫ u in (0 : ℝ)..x, (h u + δ)⁻¹)) r ≤ 0 := by
  rw [show deriv (fun x ↦ ∫ u in (0 : ℝ)..x, (h u + δ)⁻¹) = fun u ↦ (h u + δ)⁻¹ from
    funext fun u ↦ deriv_integral_inv_add hh.continuous hne u]
  have hhd : HasDerivAt (fun u ↦ h u + δ) (deriv h r) r := by
    simpa using (hh.differentiable (by decide) r).hasDerivAt.add_const δ
  have hinv : HasDerivAt (fun u ↦ (h u + δ)⁻¹) (-(deriv h r) / (h r + δ) ^ 2) r :=
    hhd.inv (hne r)
  rw [hinv.deriv]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hderiv_nonneg r)) (sq_nonneg _)

private lemma fderiv_comp_real_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ → ℝ} {V : E → ℝ} (hΦ : Differentiable ℝ Φ) (hV : Differentiable ℝ V) (x : E) :
    fderiv ℝ (fun y ↦ Φ (V y)) x = deriv Φ (V x) • fderiv ℝ V x := by
  have h1 : HasFDerivAt Φ (deriv Φ (V x) • ContinuousLinearMap.id ℝ ℝ) (V x) := by
    have hd := (hΦ (V x)).hasDerivAt.hasFDerivAt
    convert hd using 1
    ext; simp
  change fderiv ℝ (Φ ∘ V) x = _
  rw [(h1.comp x (hV x).hasFDerivAt).fderiv]
  ext v; simp

private lemma fderiv_fderiv_comp_real_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ → ℝ} {V : E → ℝ} (hΦ : ContDiff ℝ 2 Φ) (hV : ContDiff ℝ 2 V) (x v : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ Φ (V y))) x v v =
      deriv (deriv Φ) (V x) * (fderiv ℝ V x v) ^ 2 +
        deriv Φ (V x) * fderiv ℝ (fderiv ℝ V) x v v := by
  have hΦ_diff : Differentiable ℝ Φ := hΦ.differentiable (by decide)
  have hV_diff : Differentiable ℝ V := hV.differentiable (by decide)
  have hΦ2 : ContDiff ℝ (1 + 1) Φ := hΦ
  have hV2 : ContDiff ℝ (1 + 1) V := hV
  have hΦ'_diff : Differentiable ℝ (deriv Φ) :=
    (contDiff_succ_iff_deriv.mp hΦ2).2.2.differentiable (by decide)
  have hV'_diff : Differentiable ℝ (fderiv ℝ V) :=
    (contDiff_succ_iff_fderiv.mp hV2).2.2.differentiable (by decide)
  rw [show fderiv ℝ (fun y ↦ Φ (V y)) = fun y ↦ deriv Φ (V y) • fderiv ℝ V y from
    funext fun y ↦ fderiv_comp_real_eq hΦ_diff hV_diff y]
  have hscalar : HasFDerivAt (fun y ↦ deriv Φ (V y))
      (deriv (deriv Φ) (V x) • fderiv ℝ V x) x := by
    rw [← fderiv_comp_real_eq hΦ'_diff hV_diff x]
    exact ((hΦ'_diff.comp hV_diff) x).hasFDerivAt
  have hprod : HasFDerivAt (fun y ↦ deriv Φ (V y) • fderiv ℝ V y) _ x :=
    hscalar.smul (hV'_diff x).hasFDerivAt
  rw [hprod.fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul]
  ring

private lemma fderiv_norm_sq_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z v : E) :
    fderiv ℝ (fun y : E ↦ ‖y‖ ^ 2) z v = 2 * inner ℝ z v := by
  rw [fderiv_norm_sq]
  simp [innerSL_apply_apply]

private lemma fderiv_fderiv_norm_sq_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (z v : E) :
    fderiv ℝ (fderiv ℝ (fun y : E ↦ ‖y‖ ^ 2)) z v v = 2 * ‖v‖ ^ 2 := by
  rw [fderiv_norm_sq]
  have hlin : HasFDerivAt (2 • ⇑(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ))
      ((2 : ℝ) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)) z := by
    convert ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt).const_smul (2 : ℝ) using 1
    funext y; simp [two_smul]
  rw [hlin.fderiv, smul_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
    real_inner_self_eq_norm_sq]

/-! ### 2. Smooth Concave Lyapunov Steklov Primitive -/

/-- Unit Steklov average $\bar{\gamma}(r) = \int_r^{r+1} \gamma(u \vee 0)\,\mathrm{d}u$ of a
nonnegative Lyapunov growth modulus $\gamma : [0, \infty) \to \mathbb{R}$. -/
noncomputable def lyapunovSteklovAvg (γ : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ u in r..(r + 1), γ (max u 0)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.lyapunovSteklovAvg`. -/
theorem lyapunovSteklovAvg_def (γ : ℝ → ℝ) :
    lyapunovSteklovAvg γ = fun r ↦ ∫ u in r..(r + 1), γ (max u 0) := by rfl

/-- Evaluation formula for `PaperLib.ProbabilityTheory.lyapunovSteklovAvg`. -/
theorem lyapunovSteklovAvg_apply (γ : ℝ → ℝ) (r : ℝ) :
    lyapunovSteklovAvg γ r = ∫ u in r..(r + 1), γ (max u 0) := by rfl

/-- Smooth concave Steklov primitive $\Phi(r) = \int_0^r (\bar{\gamma}(u) + 1)^{-1}\,\mathrm{d}u$
associated with a Lyapunov growth modulus $\gamma$. -/
noncomputable def lyapunovSteklovPrimitive (γ : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..r, (lyapunovSteklovAvg γ u + 1)⁻¹

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.lyapunovSteklovPrimitive`. -/
theorem lyapunovSteklovPrimitive_def (γ : ℝ → ℝ) :
    lyapunovSteklovPrimitive γ =
      fun r ↦ ∫ u in (0 : ℝ)..r, (lyapunovSteklovAvg γ u + 1)⁻¹ := by rfl

/-- Evaluation formula for `PaperLib.ProbabilityTheory.lyapunovSteklovPrimitive`. -/
theorem lyapunovSteklovPrimitive_apply (γ : ℝ → ℝ) (r : ℝ) :
    lyapunovSteklovPrimitive γ r = ∫ u in (0 : ℝ)..r, (lyapunovSteklovAvg γ u + 1)⁻¹ := by rfl

private lemma continuous_gamma_max_zero {γ : ℝ → ℝ} (hγ_cont : ContinuousOn γ (Set.Ici 0)) :
    Continuous (fun u : ℝ ↦ γ (max u 0)) :=
  hγ_cont.comp_continuous (continuous_id.max continuous_const) (fun _ ↦ le_max_right _ _)

/-- Lower bound $\gamma(r) \le \bar{\gamma}(r)$ for $r \ge 0$. -/
theorem lyapunovSteklovAvg_ge {γ : ℝ → ℝ} (hγ_cont : ContinuousOn γ (Set.Ici 0))
    (hγ_mono : MonotoneOn γ (Set.Ici 0)) {r : ℝ} (hr : 0 ≤ r) :
    γ r ≤ lyapunovSteklovAvg γ r := by
  rw [lyapunovSteklovAvg_apply,
    show γ r = ∫ _u in r..(r + 1), γ r by simp [intervalIntegral.integral_const]]
  refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
    ((continuous_gamma_max_zero hγ_cont).intervalIntegrable r (r + 1)) fun u hu ↦ ?_
  have hu0 : 0 ≤ u := hr.trans hu.1
  rw [max_eq_left hu0]; exact hγ_mono hr hu0 hu.1

/-- Upper bound $\bar{\gamma}(r) \le \gamma(r + 1)$ for $r \ge 0$. -/
theorem lyapunovSteklovAvg_le {γ : ℝ → ℝ} (hγ_cont : ContinuousOn γ (Set.Ici 0))
    (hγ_mono : MonotoneOn γ (Set.Ici 0)) {r : ℝ} (hr : 0 ≤ r) :
    lyapunovSteklovAvg γ r ≤ γ (r + 1) := by
  rw [lyapunovSteklovAvg_apply,
    show γ (r + 1) = ∫ _u in r..(r + 1), γ (r + 1) by simp [intervalIntegral.integral_const]]
  refine intervalIntegral.integral_mono_on (by linarith)
    ((continuous_gamma_max_zero hγ_cont).intervalIntegrable r (r + 1))
    intervalIntegrable_const fun u hu ↦ ?_
  have hu0 : 0 ≤ u := hr.trans hu.1
  rw [max_eq_left hu0]; exact hγ_mono hu0 (show (0 : ℝ) ≤ r + 1 by linarith) hu.2

/-- Nonnegativity of `lyapunovSteklovAvg` on all of $\mathbb{R}$. -/
theorem lyapunovSteklovAvg_nonneg {γ : ℝ → ℝ} (hγ_nonneg : ∀ r ≥ 0, 0 ≤ γ r) (r : ℝ) :
    0 ≤ lyapunovSteklovAvg γ r := by
  rw [lyapunovSteklovAvg_apply]
  exact intervalIntegral.integral_nonneg (by linarith) fun u _ ↦ hγ_nonneg _ (le_max_right u 0)

/-- Derivative identity $\bar{\gamma}'(r) = \gamma((r+1) \vee 0) - \gamma(r \vee 0)$. -/
theorem deriv_lyapunovSteklovAvg {γ : ℝ → ℝ} (hγ_cont : ContinuousOn γ (Set.Ici 0)) (r : ℝ) :
    deriv (lyapunovSteklovAvg γ) r = γ (max (r + 1) 0) - γ (max r 0) :=
  (hasDerivAt_intervalIntegral_shift (continuous_gamma_max_zero hγ_cont) 1 r).deriv

/-- Nonnegativity of $\bar{\gamma}'(r)$ when $\gamma$ is continuous and nondecreasing on
$[0, \infty)$. -/
theorem deriv_lyapunovSteklovAvg_nonneg {γ : ℝ → ℝ} (hγ_cont : ContinuousOn γ (Set.Ici 0))
    (hγ_mono : MonotoneOn γ (Set.Ici 0)) (r : ℝ) :
    0 ≤ deriv (lyapunovSteklovAvg γ) r := by
  rw [deriv_lyapunovSteklovAvg hγ_cont r, sub_nonneg]
  exact hγ_mono (le_max_right r 0) (le_max_right (r + 1) 0) (max_le_max_right 0 (by linarith))

/-- $C^1$ regularity of the unit Steklov average `lyapunovSteklovAvg`. -/
theorem contDiff_lyapunovSteklovAvg {γ : ℝ → ℝ} (hγ_cont : ContinuousOn γ (Set.Ici 0)) :
    ContDiff ℝ 1 (lyapunovSteklovAvg γ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun r ↦ (hasDerivAt_intervalIntegral_shift
    (continuous_gamma_max_zero hγ_cont) 1 r).differentiableAt, ?_⟩
  rw [show deriv (lyapunovSteklovAvg γ) = fun r ↦ γ (max (r + 1) 0) - γ (max r 0) from
    funext fun r ↦ deriv_lyapunovSteklovAvg hγ_cont r]
  have hg := continuous_gamma_max_zero hγ_cont
  exact (hg.comp (continuous_id.add continuous_const)).sub hg

/-- Derivative identity $\Phi'(r) = (\bar{\gamma}(r) + 1)^{-1}$. -/
theorem deriv_lyapunovSteklovPrimitive {γ : ℝ → ℝ} (hγ_cont : ContinuousOn γ (Set.Ici 0))
    (hγ_nonneg : ∀ r ≥ 0, 0 ≤ γ r) (r : ℝ) :
    deriv (lyapunovSteklovPrimitive γ) r = (lyapunovSteklovAvg γ r + 1)⁻¹ :=
  deriv_integral_inv_add (contDiff_lyapunovSteklovAvg hγ_cont).continuous
    (fun u ↦ by linarith [lyapunovSteklovAvg_nonneg hγ_nonneg u]) r

/-- $C^2$ regularity of the Lyapunov Steklov primitive `lyapunovSteklovPrimitive`. -/
theorem contDiff_lyapunovSteklovPrimitive {γ : ℝ → ℝ} (hγ_cont : ContinuousOn γ (Set.Ici 0))
    (hγ_nonneg : ∀ r ≥ 0, 0 ≤ γ r) :
    ContDiff ℝ 2 (lyapunovSteklovPrimitive γ) :=
  contDiff_integral_inv_add (contDiff_lyapunovSteklovAvg hγ_cont)
    (fun u ↦ by linarith [lyapunovSteklovAvg_nonneg hγ_nonneg u])

/-- Normalization $\Phi(0) = 0$. -/
@[simp]
theorem lyapunovSteklovPrimitive_zero (γ : ℝ → ℝ) :
    lyapunovSteklovPrimitive γ 0 = 0 := by
  simp [lyapunovSteklovPrimitive_apply]

/-- Nonnegativity $\Phi(r) \ge 0$ for $r \ge 0$. -/
theorem lyapunovSteklovPrimitive_nonneg {γ : ℝ → ℝ} (hγ_nonneg : ∀ r ≥ 0, 0 ≤ γ r)
    {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ lyapunovSteklovPrimitive γ r := by
  rw [lyapunovSteklovPrimitive_apply]
  exact intervalIntegral.integral_nonneg hr fun u _ ↦
    inv_nonneg.mpr (by linarith [lyapunovSteklovAvg_nonneg hγ_nonneg u])

/-- Strict positivity $\Phi'(r) > 0$ on all of $\mathbb{R}$. -/
theorem deriv_lyapunovSteklovPrimitive_pos {γ : ℝ → ℝ} (hγ_cont : ContinuousOn γ (Set.Ici 0))
    (hγ_nonneg : ∀ r ≥ 0, 0 ≤ γ r) (r : ℝ) :
    0 < deriv (lyapunovSteklovPrimitive γ) r := by
  rw [deriv_lyapunovSteklovPrimitive hγ_cont hγ_nonneg r]
  exact inv_pos.mpr (by linarith [lyapunovSteklovAvg_nonneg hγ_nonneg r])

/-- Key Lyapunov absorption bound $\Phi'(r)(1 + \gamma(r)) \le 1$ for $r \ge 0$. -/
theorem deriv_lyapunovSteklovPrimitive_mul_one_add_le_one {γ : ℝ → ℝ}
    (hγ_cont : ContinuousOn γ (Set.Ici 0)) (hγ_mono : MonotoneOn γ (Set.Ici 0))
    (hγ_nonneg : ∀ r ≥ 0, 0 ≤ γ r) {r : ℝ} (hr : 0 ≤ r) :
    deriv (lyapunovSteklovPrimitive γ) r * (1 + γ r) ≤ 1 := by
  rw [deriv_lyapunovSteklovPrimitive hγ_cont hγ_nonneg r]
  have hpos : 0 < lyapunovSteklovAvg γ r + 1 := by
    linarith [lyapunovSteklovAvg_nonneg hγ_nonneg r]
  calc
    (lyapunovSteklovAvg γ r + 1)⁻¹ * (1 + γ r)
      ≤ (lyapunovSteklovAvg γ r + 1)⁻¹ * (lyapunovSteklovAvg γ r + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [lyapunovSteklovAvg_ge hγ_cont hγ_mono hr])
          (inv_nonneg.mpr hpos.le)
    _ = 1 := inv_mul_cancel₀ hpos.ne'

/-- Concavity $\Phi''(r) \le 0$ of the Lyapunov Steklov primitive on all of $\mathbb{R}$. -/
theorem deriv_deriv_lyapunovSteklovPrimitive_nonpos {γ : ℝ → ℝ}
    (hγ_cont : ContinuousOn γ (Set.Ici 0)) (hγ_mono : MonotoneOn γ (Set.Ici 0))
    (hγ_nonneg : ∀ r ≥ 0, 0 ≤ γ r) (r : ℝ) :
    deriv (deriv (lyapunovSteklovPrimitive γ)) r ≤ 0 :=
  deriv_deriv_integral_inv_add_nonpos (contDiff_lyapunovSteklovAvg hγ_cont)
    (fun u ↦ by linarith [lyapunovSteklovAvg_nonneg hγ_nonneg u])
    (deriv_lyapunovSteklovAvg_nonneg hγ_cont hγ_mono) r

/-- Divergence $\lim_{r \to \infty} \Phi(r) = +\infty$ inherited from
$\int_0^\infty (\gamma(r) + 1)^{-1}\,\mathrm{d}r = +\infty$. -/
theorem tendsto_lyapunovSteklovPrimitive_atTop {γ : ℝ → ℝ}
    (hγ_cont : ContinuousOn γ (Set.Ici 0)) (hγ_mono : MonotoneOn γ (Set.Ici 0))
    (hγ_nonneg : ∀ r ≥ 0, 0 ≤ γ r)
    (hdiv : Tendsto (fun y : ℝ ↦ ∫ r in (0 : ℝ)..y, (γ r + 1)⁻¹) atTop atTop) :
    Tendsto (lyapunovSteklovPrimitive γ) atTop atTop := by
  have hshift : Tendsto (fun y : ℝ ↦
      (∫ r in (0 : ℝ)..(y + 1), (γ r + 1)⁻¹) - (∫ r in (0 : ℝ)..1, (γ r + 1)⁻¹)) atTop atTop :=
    (hdiv.comp (tendsto_id.atTop_add tendsto_const_nhds)).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' atTop ?_ hshift
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
  have hinv_cont : ContinuousOn (fun r ↦ (γ r + 1)⁻¹) (Set.Ici 0) :=
    (hγ_cont.add continuousOn_const).inv₀ fun r hr ↦
      show γ r + 1 ≠ 0 by linarith [hγ_nonneg r hr]
  have h01 : IntervalIntegrable (fun r ↦ (γ r + 1)⁻¹) volume 0 1 :=
    (hinv_cont.mono fun r hr ↦ by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hr; exact hr.1).intervalIntegrable
  have h1y : IntervalIntegrable (fun r ↦ (γ r + 1)⁻¹) volume 1 (y + 1) :=
    (hinv_cont.mono fun r hr ↦ by
      rw [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ y + 1)] at hr
      exact le_trans (by norm_num) hr.1).intervalIntegrable
  have hsub : (∫ r in (0 : ℝ)..(y + 1), (γ r + 1)⁻¹) - (∫ r in (0 : ℝ)..1, (γ r + 1)⁻¹) =
      ∫ r in (1 : ℝ)..(y + 1), (γ r + 1)⁻¹ := by
    linarith [intervalIntegral.integral_add_adjacent_intervals h01 h1y]
  have hcomp : ∫ r in (1 : ℝ)..(y + 1), (γ r + 1)⁻¹ = ∫ u in (0 : ℝ)..y, (γ (u + 1) + 1)⁻¹ := by
    simpa [zero_add] using (intervalIntegral.integral_comp_add_right
      (fun r ↦ (γ r + 1)⁻¹) (1 : ℝ) (a := 0) (b := y)).symm
  rw [hsub, hcomp, lyapunovSteklovPrimitive_apply]
  have hlhs_int : IntervalIntegrable (fun u ↦ (γ (u + 1) + 1)⁻¹) volume 0 y := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hy]
    exact hinv_cont.comp (continuousOn_id.add continuousOn_const) fun u hu ↦
      show (0 : ℝ) ≤ u + 1 by linarith [hu.1]
  have hrhs_int : IntervalIntegrable (fun u ↦ (lyapunovSteklovAvg γ u + 1)⁻¹) volume 0 y :=
    (((contDiff_lyapunovSteklovAvg hγ_cont).continuous.add continuous_const).inv₀ fun u ↦
      show lyapunovSteklovAvg γ u + 1 ≠ 0 by
        linarith [lyapunovSteklovAvg_nonneg hγ_nonneg u]).intervalIntegrable 0 y
  refine intervalIntegral.integral_mono_on hy hlhs_int hrhs_int fun u hu ↦ ?_
  have hpos : 0 < lyapunovSteklovAvg γ u + 1 := by
    linarith [lyapunovSteklovAvg_nonneg hγ_nonneg u]
  exact inv_anti₀ hpos (by linarith [lyapunovSteklovAvg_le hγ_cont hγ_mono hu.1])

/-! ### 3. Composite Coercive Lyapunov Potential and Itô Generator Bound -/

/-- Composite smooth Lyapunov potential $W(x) = \Phi(V(x))$ formed from a $C^2$ Lyapunov function
$V : \mathbb{R}^d \to \mathbb{R}$ and the Steklov primitive $\Phi$ of $\gamma$. -/
noncomputable def lyapunovComposite {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  lyapunovSteklovPrimitive γ (V x)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.lyapunovComposite`. -/
theorem lyapunovComposite_def {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ → ℝ) :
    lyapunovComposite V γ = fun x ↦ lyapunovSteklovPrimitive γ (V x) := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.lyapunovComposite`. -/
@[simp]
theorem lyapunovComposite_apply {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    lyapunovComposite V γ x = lyapunovSteklovPrimitive γ (V x) := by rfl

section LyapunovComposite

variable {d m : ℕ} {T : ℝ≥0}
  {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
  {f : ℝ≥0 → ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ} {γ : ℝ → ℝ}

/-- $C^2$ regularity of the composite Lyapunov potential `lyapunovComposite V γ`. -/
theorem contDiff_lyapunovComposite (hlyap : HasCoerciveLyapunovBound T b σ f V γ) :
    ContDiff ℝ 2 (lyapunovComposite V γ) :=
  (contDiff_lyapunovSteklovPrimitive hlyap.continuousOn_gamma hlyap.gamma_nonneg).comp
    hlyap.contDiff_V

/-- Nonnegativity of `lyapunovComposite V γ`. -/
theorem lyapunovComposite_nonneg (hlyap : HasCoerciveLyapunovBound T b σ f V γ)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ lyapunovComposite V γ x :=
  lyapunovSteklovPrimitive_nonneg hlyap.gamma_nonneg (hlyap.V_nonneg x)

/-- Coercivity $\lim_{\|x\| \to \infty} (\Phi \circ V)(x) = +\infty$ of
`lyapunovComposite V γ`. -/
theorem tendsto_lyapunovComposite_cobounded (hlyap : HasCoerciveLyapunovBound T b σ f V γ) :
    Tendsto (lyapunovComposite V γ) (Bornology.cobounded (EuclideanSpace ℝ (Fin d))) atTop :=
  (tendsto_lyapunovSteklovPrimitive_atTop hlyap.continuousOn_gamma hlyap.monotoneOn_gamma
    hlyap.gamma_nonneg hlyap.tendsto_integral_inv_gamma).comp hlyap.tendsto_V_cobounded

/-- Itô generator bound for `lyapunovComposite V γ` matching
`VectorIto.ito_formula_contDiff_vector_predictable`:
$DW(x)(b(s, x)) + \frac{1}{2} \sum_k D^2 W(x)(\sigma_{\cdot k}(s, x), \sigma_{\cdot k}(s, x))
\le f(s)$. -/
theorem lyapunovComposite_ito_drift_le (hlyap : HasCoerciveLyapunovBound T b σ f V γ)
    {s : ℝ≥0} (hs : s ∈ Set.Icc (0 : ℝ≥0) T) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (lyapunovComposite V γ) x (b s x) +
      (1 / 2 : ℝ) * ∑ k : Fin m,
        fderiv ℝ (fderiv ℝ (lyapunovComposite V γ)) x
          (matrixColVec (σ s x) k) (matrixColVec (σ s x) k) ≤ f s := by
  set Φ := lyapunovSteklovPrimitive γ
  have hΦ : ContDiff ℝ 2 Φ :=
    contDiff_lyapunovSteklovPrimitive hlyap.continuousOn_gamma hlyap.gamma_nonneg
  have hV : ContDiff ℝ 2 V := hlyap.contDiff_V
  have hΦ'_pos : 0 < deriv Φ (V x) :=
    deriv_lyapunovSteklovPrimitive_pos hlyap.continuousOn_gamma hlyap.gamma_nonneg (V x)
  have hΦ''_nonpos : deriv (deriv Φ) (V x) ≤ 0 :=
    deriv_deriv_lyapunovSteklovPrimitive_nonpos hlyap.continuousOn_gamma hlyap.monotoneOn_gamma
      hlyap.gamma_nonneg (V x)
  have hdrift : fderiv ℝ (lyapunovComposite V γ) x (b s x) =
      deriv Φ (V x) * inner ℝ (b s x) (gradient V x) := by
    rw [lyapunovComposite_def,
      fderiv_comp_real_eq (hΦ.differentiable (by decide)) (hV.differentiable (by decide)) x]
    simp only [smul_apply, smul_eq_mul]
    rw [← inner_gradient_left, real_inner_comm]
  have hdiff : ∑ k : Fin m,
      fderiv ℝ (fderiv ℝ (lyapunovComposite V γ)) x
        (matrixColVec (σ s x) k) (matrixColVec (σ s x) k) ≤
      deriv Φ (V x) * Matrix.trace (hessianMatrix V x * σ s x * (σ s x).transpose) := by
    have hsum_le : ∑ k : Fin m,
        fderiv ℝ (fderiv ℝ (lyapunovComposite V γ)) x
          (matrixColVec (σ s x) k) (matrixColVec (σ s x) k) ≤
        ∑ k : Fin m, deriv Φ (V x) *
          fderiv ℝ (fderiv ℝ V) x (matrixColVec (σ s x) k) (matrixColVec (σ s x) k) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [lyapunovComposite_def, fderiv_fderiv_comp_real_apply hΦ hV x (matrixColVec (σ s x) k)]
      have hterm : deriv (deriv Φ) (V x) * (fderiv ℝ V x (matrixColVec (σ s x) k)) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hΦ''_nonpos (sq_nonneg _)
      linarith
    have htrace : ∑ k : Fin m,
        fderiv ℝ (fderiv ℝ V) x (matrixColVec (σ s x) k) (matrixColVec (σ s x) k) =
        Matrix.trace (hessianMatrix V x * σ s x * (σ s x).transpose) := by
      rw [← trace_mul_itoHessianMatrix_eq_sum_fderiv V x (σ s x)]
      have hH : itoHessianMatrix V x = hessianMatrix V x := by
        ext i j; simp [itoHessianMatrix_apply, hessianMatrix_apply]
      rw [hH, ← Matrix.trace_mul_cycle]
    rw [← Finset.mul_sum, htrace] at hsum_le
    exact hsum_le
  have hmul : deriv Φ (V x) * (1 + γ (V x)) ≤ 1 :=
    deriv_lyapunovSteklovPrimitive_mul_one_add_le_one hlyap.continuousOn_gamma
      hlyap.monotoneOn_gamma hlyap.gamma_nonneg (hlyap.V_nonneg x)
  calc
    fderiv ℝ (lyapunovComposite V γ) x (b s x) +
        (1 / 2 : ℝ) * ∑ k : Fin m,
          fderiv ℝ (fderiv ℝ (lyapunovComposite V γ)) x
            (matrixColVec (σ s x) k) (matrixColVec (σ s x) k)
      ≤ deriv Φ (V x) * inner ℝ (b s x) (gradient V x) +
          (1 / 2 : ℝ) * (deriv Φ (V x) *
            Matrix.trace (hessianMatrix V x * σ s x * (σ s x).transpose)) := by
        rw [hdrift]; linarith
    _ = deriv Φ (V x) * (inner ℝ (b s x) (gradient V x) +
          (1 / 2 : ℝ) * Matrix.trace (hessianMatrix V x * σ s x * (σ s x).transpose)) := by ring
    _ ≤ deriv Φ (V x) * (f s * (1 + γ (V x))) :=
        mul_le_mul_of_nonneg_left (hlyap.generator_le s hs x) hΦ'_pos.le
    _ = f s * (deriv Φ (V x) * (1 + γ (V x))) := by ring
    _ ≤ f s * 1 := mul_le_mul_of_nonneg_left hmul (hlyap.f_nonneg s hs)
    _ = f s := mul_one _

end LyapunovComposite

/-! ### 4. Smooth Concave Osgood Steklov Primitive -/

/-- Clamped Steklov average
$\bar{\eta}_{c,\varepsilon}(r) = \varepsilon^{-1} \int_r^{r+\varepsilon}
\eta((u \vee 0) \wedge c)\,\mathrm{d}u$ of an Osgood modulus $\eta : [0, 1) \to \mathbb{R}$. -/
noncomputable def osgoodSteklovAvg (η : ℝ → ℝ) (c ε r : ℝ) : ℝ :=
  ε⁻¹ * ∫ u in r..(r + ε), η (min (max u 0) c)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.osgoodSteklovAvg`. -/
theorem osgoodSteklovAvg_def (η : ℝ → ℝ) (c ε : ℝ) :
    osgoodSteklovAvg η c ε =
      fun r ↦ ε⁻¹ * ∫ u in r..(r + ε), η (min (max u 0) c) := by rfl

/-- Evaluation formula for `PaperLib.ProbabilityTheory.osgoodSteklovAvg`. -/
theorem osgoodSteklovAvg_apply (η : ℝ → ℝ) (c ε r : ℝ) :
    osgoodSteklovAvg η c ε r = ε⁻¹ * ∫ u in r..(r + ε), η (min (max u 0) c) := by rfl

/-- Smooth concave Osgood Steklov primitive
$\Psi_{c,\delta,\varepsilon}(r) = \int_0^r (\bar{\eta}_{c,\varepsilon}(u) + \delta)^{-1}\,
\mathrm{d}u$. -/
noncomputable def osgoodSteklovPrimitive (η : ℝ → ℝ) (c δ ε r : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..r, (osgoodSteklovAvg η c ε u + δ)⁻¹

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.osgoodSteklovPrimitive`. -/
theorem osgoodSteklovPrimitive_def (η : ℝ → ℝ) (c δ ε : ℝ) :
    osgoodSteklovPrimitive η c δ ε =
      fun r ↦ ∫ u in (0 : ℝ)..r, (osgoodSteklovAvg η c ε u + δ)⁻¹ := by rfl

/-- Evaluation formula for `PaperLib.ProbabilityTheory.osgoodSteklovPrimitive`. -/
theorem osgoodSteklovPrimitive_apply (η : ℝ → ℝ) (c δ ε r : ℝ) :
    osgoodSteklovPrimitive η c δ ε r =
      ∫ u in (0 : ℝ)..r, (osgoodSteklovAvg η c ε u + δ)⁻¹ := by rfl

private lemma clamp_mem_Ico {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (u : ℝ) :
    min (max u 0) c ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨le_min (le_max_right u 0) hc0.le, (min_le_right _ _).trans_lt hc1⟩

private lemma continuous_eta_clamp {η : ℝ → ℝ} {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hη_cont : ContinuousOn η (Set.Ico 0 1)) :
    Continuous (fun u : ℝ ↦ η (min (max u 0) c)) :=
  hη_cont.comp_continuous ((continuous_id.max continuous_const).min continuous_const)
    (clamp_mem_Ico hc0 hc1)

private lemma osgoodSteklovAvg_nonneg {η : ℝ → ℝ} {c ε : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hε : 0 < ε) (hη_nonneg : ∀ u ∈ Set.Ico (0 : ℝ) 1, 0 ≤ η u) (r : ℝ) :
    0 ≤ osgoodSteklovAvg η c ε r := by
  rw [osgoodSteklovAvg_apply]
  exact mul_nonneg (inv_nonneg.mpr hε.le)
    (intervalIntegral.integral_nonneg (by linarith) fun u _ ↦
      hη_nonneg _ (clamp_mem_Ico hc0 hc1 u))

private lemma hasDerivAt_osgoodSteklovAvg {η : ℝ → ℝ} {c ε : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hη_cont : ContinuousOn η (Set.Ico 0 1)) (r : ℝ) :
    HasDerivAt (osgoodSteklovAvg η c ε)
      (ε⁻¹ * (η (min (max (r + ε) 0) c) - η (min (max r 0) c))) r := by
  simpa [osgoodSteklovAvg_def] using
    (hasDerivAt_intervalIntegral_shift (continuous_eta_clamp hc0 hc1 hη_cont) ε r).const_mul ε⁻¹

private lemma contDiff_osgoodSteklovAvg {η : ℝ → ℝ} {c ε : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hη_cont : ContinuousOn η (Set.Ico 0 1)) :
    ContDiff ℝ 1 (osgoodSteklovAvg η c ε) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun r ↦ (hasDerivAt_osgoodSteklovAvg hc0 hc1 hη_cont r).differentiableAt, ?_⟩
  rw [show deriv (osgoodSteklovAvg η c ε) =
      fun r ↦ ε⁻¹ * (η (min (max (r + ε) 0) c) - η (min (max r 0) c)) from
    funext fun r ↦ (hasDerivAt_osgoodSteklovAvg hc0 hc1 hη_cont r).deriv]
  have hg := continuous_eta_clamp hc0 hc1 hη_cont
  exact continuous_const.mul ((hg.comp (continuous_id.add continuous_const)).sub hg)

private lemma deriv_osgoodSteklovAvg_nonneg {η : ℝ → ℝ} {c ε : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hε : 0 < ε) (hη_cont : ContinuousOn η (Set.Ico 0 1)) (hη_mono : MonotoneOn η (Set.Ico 0 1))
    (r : ℝ) :
    0 ≤ deriv (osgoodSteklovAvg η c ε) r := by
  rw [(hasDerivAt_osgoodSteklovAvg hc0 hc1 hη_cont r).deriv]
  refine mul_nonneg (inv_nonneg.mpr hε.le) (sub_nonneg.mpr ?_)
  exact hη_mono (clamp_mem_Ico hc0 hc1 r) (clamp_mem_Ico hc0 hc1 (r + ε))
    (min_le_min_right c (max_le_max_right 0 (by linarith)))

private lemma osgoodSteklovAvg_ge {η : ℝ → ℝ} {c ε : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hε : 0 < ε) (hη_cont : ContinuousOn η (Set.Ico 0 1)) (hη_mono : MonotoneOn η (Set.Ico 0 1))
    {r : ℝ} (hr : r ∈ Set.Icc 0 c) :
    η r ≤ osgoodSteklovAvg η c ε r := by
  rw [osgoodSteklovAvg_apply,
    show η r = ε⁻¹ * ∫ _u in r..(r + ε), η r by simp [intervalIntegral.integral_const, hε.ne']]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hε.le)
  refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
    ((continuous_eta_clamp hc0 hc1 hη_cont).intervalIntegrable r (r + ε)) fun u hu ↦ ?_
  exact hη_mono ⟨hr.1, hr.2.trans_lt hc1⟩ (clamp_mem_Ico hc0 hc1 u)
    (le_min (le_max_of_le_left hu.1) hr.2)

private lemma osgoodSteklovAvg_le_of_add_le {η : ℝ → ℝ} {c ε : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hε : 0 < ε) (hη_cont : ContinuousOn η (Set.Ico 0 1)) (hη_mono : MonotoneOn η (Set.Ico 0 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hrc : r + ε ≤ c) :
    osgoodSteklovAvg η c ε r ≤ η (r + ε) := by
  rw [osgoodSteklovAvg_apply, show η (r + ε) = ε⁻¹ * ∫ _u in r..(r + ε), η (r + ε) by
    simp [intervalIntegral.integral_const, hε.ne']]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hε.le)
  refine intervalIntegral.integral_mono_on (by linarith)
    ((continuous_eta_clamp hc0 hc1 hη_cont).intervalIntegrable r (r + ε))
    intervalIntegrable_const fun u hu ↦ ?_
  refine hη_mono (clamp_mem_Ico hc0 hc1 u) ⟨by linarith, hrc.trans_lt hc1⟩ ?_
  rw [max_eq_left (hr0.trans hu.1)]
  exact (min_le_left u c).trans hu.2

section OsgoodPrimitive

variable {η : ℝ → ℝ} {c δ ε : ℝ}

/-- Derivative identity
$\Psi'_{c,\delta,\varepsilon}(r) = (\bar{\eta}_{c,\varepsilon}(r) + \delta)^{-1}$. -/
theorem deriv_osgoodSteklovPrimitive (hc0 : 0 < c) (hc1 : c < 1) (hδ : 0 < δ) (hε : 0 < ε)
    (hη_cont : ContinuousOn η (Set.Ico 0 1)) (hη_nonneg : ∀ u ∈ Set.Ico (0 : ℝ) 1, 0 ≤ η u)
    (r : ℝ) :
    deriv (osgoodSteklovPrimitive η c δ ε) r = (osgoodSteklovAvg η c ε r + δ)⁻¹ :=
  deriv_integral_inv_add (contDiff_osgoodSteklovAvg hc0 hc1 hη_cont).continuous
    (fun u ↦ by linarith [osgoodSteklovAvg_nonneg hc0 hc1 hε hη_nonneg u]) r

/-- $C^2$ regularity of `osgoodSteklovPrimitive η c δ ε`. -/
theorem contDiff_osgoodSteklovPrimitive (hc0 : 0 < c) (hc1 : c < 1) (hδ : 0 < δ) (hε : 0 < ε)
    (hη_cont : ContinuousOn η (Set.Ico 0 1)) (hη_nonneg : ∀ u ∈ Set.Ico (0 : ℝ) 1, 0 ≤ η u) :
    ContDiff ℝ 2 (osgoodSteklovPrimitive η c δ ε) :=
  contDiff_integral_inv_add (contDiff_osgoodSteklovAvg hc0 hc1 hη_cont)
    (fun u ↦ by linarith [osgoodSteklovAvg_nonneg hc0 hc1 hε hη_nonneg u])

/-- Normalization $\Psi_{c,\delta,\varepsilon}(0) = 0$. -/
@[simp]
theorem osgoodSteklovPrimitive_zero (η : ℝ → ℝ) (c δ ε : ℝ) :
    osgoodSteklovPrimitive η c δ ε 0 = 0 := by
  simp [osgoodSteklovPrimitive_apply]

/-- Nonnegativity $\Psi_{c,\delta,\varepsilon}(r) \ge 0$ for $r \ge 0$. -/
theorem osgoodSteklovPrimitive_nonneg (hc0 : 0 < c) (hc1 : c < 1) (hδ : 0 < δ) (hε : 0 < ε)
    (hη_nonneg : ∀ u ∈ Set.Ico (0 : ℝ) 1, 0 ≤ η u) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ osgoodSteklovPrimitive η c δ ε r := by
  rw [osgoodSteklovPrimitive_apply]
  exact intervalIntegral.integral_nonneg hr fun u _ ↦
    inv_nonneg.mpr (by linarith [osgoodSteklovAvg_nonneg hc0 hc1 hε hη_nonneg u])

/-- Strict positivity $\Psi'_{c,\delta,\varepsilon}(r) > 0$. -/
theorem deriv_osgoodSteklovPrimitive_pos (hc0 : 0 < c) (hc1 : c < 1) (hδ : 0 < δ) (hε : 0 < ε)
    (hη_cont : ContinuousOn η (Set.Ico 0 1)) (hη_nonneg : ∀ u ∈ Set.Ico (0 : ℝ) 1, 0 ≤ η u)
    (r : ℝ) :
    0 < deriv (osgoodSteklovPrimitive η c δ ε) r := by
  rw [deriv_osgoodSteklovPrimitive hc0 hc1 hδ hε hη_cont hη_nonneg r]
  exact inv_pos.mpr (by linarith [osgoodSteklovAvg_nonneg hc0 hc1 hε hη_nonneg r])

/-- Monotonicity of `osgoodSteklovPrimitive η c δ ε` on $\mathbb{R}$. -/
theorem osgoodSteklovPrimitive_mono (hc0 : 0 < c) (hc1 : c < 1) (hδ : 0 < δ) (hε : 0 < ε)
    (hη_cont : ContinuousOn η (Set.Ico 0 1)) (hη_nonneg : ∀ u ∈ Set.Ico (0 : ℝ) 1, 0 ≤ η u) :
    Monotone (osgoodSteklovPrimitive η c δ ε) :=
  monotone_of_deriv_nonneg
    ((contDiff_osgoodSteklovPrimitive hc0 hc1 hδ hε hη_cont hη_nonneg).differentiable (by decide))
    fun r ↦ (deriv_osgoodSteklovPrimitive_pos hc0 hc1 hδ hε hη_cont hη_nonneg r).le

/-- Uniform derivative bound $\Psi'_{c,\delta,\varepsilon}(r) \le \delta^{-1}$. -/
theorem deriv_osgoodSteklovPrimitive_le_inv_delta (hc0 : 0 < c) (hc1 : c < 1) (hδ : 0 < δ)
    (hε : 0 < ε) (hη_cont : ContinuousOn η (Set.Ico 0 1))
    (hη_nonneg : ∀ u ∈ Set.Ico (0 : ℝ) 1, 0 ≤ η u) (r : ℝ) :
    deriv (osgoodSteklovPrimitive η c δ ε) r ≤ δ⁻¹ := by
  rw [deriv_osgoodSteklovPrimitive hc0 hc1 hδ hε hη_cont hη_nonneg r]
  exact inv_anti₀ hδ (by linarith [osgoodSteklovAvg_nonneg hc0 hc1 hε hη_nonneg r])

/-- Key Osgood absorption bound $\Psi'_{c,\delta,\varepsilon}(r)\,\eta(r) \le 1$ on $[0, c]$. -/
theorem deriv_osgoodSteklovPrimitive_mul_le_one (hc0 : 0 < c) (hc1 : c < 1) (hδ : 0 < δ)
    (hε : 0 < ε) (hη_cont : ContinuousOn η (Set.Ico 0 1)) (hη_mono : MonotoneOn η (Set.Ico 0 1))
    (hη_nonneg : ∀ u ∈ Set.Ico (0 : ℝ) 1, 0 ≤ η u) {r : ℝ} (hr : r ∈ Set.Icc 0 c) :
    deriv (osgoodSteklovPrimitive η c δ ε) r * η r ≤ 1 := by
  rw [deriv_osgoodSteklovPrimitive hc0 hc1 hδ hε hη_cont hη_nonneg r]
  have hpos : 0 < osgoodSteklovAvg η c ε r + δ := by
    linarith [osgoodSteklovAvg_nonneg hc0 hc1 hε hη_nonneg r]
  calc
    (osgoodSteklovAvg η c ε r + δ)⁻¹ * η r
      ≤ (osgoodSteklovAvg η c ε r + δ)⁻¹ * (osgoodSteklovAvg η c ε r + δ) :=
        mul_le_mul_of_nonneg_left
          (by linarith [osgoodSteklovAvg_ge hc0 hc1 hε hη_cont hη_mono hr])
          (inv_nonneg.mpr hpos.le)
    _ = 1 := inv_mul_cancel₀ hpos.ne'

/-- Concavity $\Psi''_{c,\delta,\varepsilon}(r) \le 0$ on all of $\mathbb{R}$. -/
theorem deriv_deriv_osgoodSteklovPrimitive_nonpos (hc0 : 0 < c) (hc1 : c < 1) (hδ : 0 < δ)
    (hε : 0 < ε) (hη_cont : ContinuousOn η (Set.Ico 0 1)) (hη_mono : MonotoneOn η (Set.Ico 0 1))
    (hη_nonneg : ∀ u ∈ Set.Ico (0 : ℝ) 1, 0 ≤ η u) (r : ℝ) :
    deriv (deriv (osgoodSteklovPrimitive η c δ ε)) r ≤ 0 :=
  deriv_deriv_integral_inv_add_nonpos (contDiff_osgoodSteklovAvg hc0 hc1 hη_cont)
    (fun u ↦ by linarith [osgoodSteklovAvg_nonneg hc0 hc1 hε hη_nonneg u])
    (deriv_osgoodSteklovAvg_nonneg hc0 hc1 hε hη_cont hη_mono) r

/-- Divergence of the Osgood Steklov primitives at any $a \in (0, 1)$: under the Osgood
non-integrability condition $\int_0^a \eta(u)^{-1}\,\mathrm{d}u = \infty$, for every threshold
$M \in \mathbb{R}$ there exist $\delta, \varepsilon > 0$ with $a + \varepsilon < 1$ such that
$\Psi_{a+\varepsilon, \delta, \varepsilon}(a) \ge M$. -/
theorem exists_osgoodSteklovPrimitive_ge (hη_cont : ContinuousOn η (Set.Ico 0 1))
    (hη_mono : MonotoneOn η (Set.Ico 0 1)) (hη_nonneg : ∀ u ∈ Set.Ico (0 : ℝ) 1, 0 ≤ η u)
    (hdiv : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∫⁻ u in Set.Ioo 0 a, (ENNReal.ofReal (η u))⁻¹ = ⊤)
    {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (M : ℝ) :
    ∃ δ > 0, ∃ ε > 0, a + ε < 1 ∧ M ≤ osgoodSteklovPrimitive η (a + ε) δ ε a := by
  let ε₀ : ℝ := min (a / 2) ((1 - a) / 2)
  have hε₀_pos : 0 < ε₀ := lt_min (by linarith [ha.1]) (by linarith [ha.2])
  have hε₀_lt_a : ε₀ < a := (min_le_left _ _).trans_lt (by linarith [ha.1])
  have hε₀_add_lt : a + ε₀ < 1 := by
    have : ε₀ ≤ (1 - a) / 2 := min_le_right _ _
    linarith [ha.2]
  let εSeq : ℕ → ℝ := fun n ↦ ε₀ / ((n : ℝ) + 1)
  have hεSeq_pos : ∀ n : ℕ, 0 < εSeq n := fun n ↦ div_pos hε₀_pos (by positivity)
  have hεSeq_le : ∀ n : ℕ, εSeq n ≤ ε₀ := fun n ↦
    div_le_self hε₀_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hεSeq_anti : Antitone εSeq := fun m n hmn ↦
    div_le_div_of_nonneg_left hε₀_pos.le (by positivity) (by gcongr)
  have hεSeq_lim : Tendsto εSeq atTop (𝓝 0) := by
    simpa [εSeq, div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ε₀
  let F : ℕ → ℝ → ℝ≥0∞ := fun n ↦
    Set.indicator (Set.Ioo (εSeq n) a) (fun v ↦ (ENNReal.ofReal (η v + εSeq n))⁻¹)
  have hF_aem : ∀ n : ℕ, AEMeasurable (F n) (volume.restrict (Set.Ioo 0 a)) := fun n ↦ by
    have hsub : Set.Ioo (εSeq n) a ⊆ Set.Ico 0 1 := fun v hv ↦
      ⟨(hεSeq_pos n).le.trans hv.1.le, hv.2.trans ha.2⟩
    have hcont : ContinuousOn (fun v ↦ (ENNReal.ofReal (η v + εSeq n))⁻¹) (Set.Ioo (εSeq n) a) :=
      continuous_inv.comp_continuousOn
        (ENNReal.continuous_ofReal.comp_continuousOn
          ((hη_cont.mono hsub).add continuousOn_const))
    exact ((aemeasurable_indicator_iff measurableSet_Ioo).mpr
      (hcont.aemeasurable measurableSet_Ioo)).mono_measure Measure.restrict_le_self
  have hF_mono : ∀ᵐ v ∂(volume.restrict (Set.Ioo 0 a)), Monotone (fun n ↦ F n v) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv m n hmn
    by_cases hvm : v ∈ Set.Ioo (εSeq m) a
    · have hvn : v ∈ Set.Ioo (εSeq n) a := ⟨(hεSeq_anti hmn).trans_lt hvm.1, hvm.2⟩
      simp only [F, Set.indicator_of_mem hvm, Set.indicator_of_mem hvn]
      exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (by linarith [hεSeq_anti hmn]))
    · simp only [F, Set.indicator_of_notMem hvm]; exact bot_le
  have hF_iSup : ∀ᵐ v ∂(volume.restrict (Set.Ioo 0 a)),
      (⨆ n : ℕ, F n v) = (ENNReal.ofReal (η v))⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    apply le_antisymm
    · refine iSup_le fun n ↦ ?_
      by_cases hvn : v ∈ Set.Ioo (εSeq n) a
      · simp only [F, Set.indicator_of_mem hvn]
        exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (by linarith [hεSeq_pos n]))
      · simp only [F, Set.indicator_of_notMem hvn]; exact bot_le
    · have htend : Tendsto (fun n ↦ (ENNReal.ofReal (η v + εSeq n))⁻¹) atTop
          (𝓝 (ENNReal.ofReal (η v))⁻¹) := by
        have h1 : Tendsto (fun n ↦ η v + εSeq n) atTop (𝓝 (η v)) := by
          simpa using tendsto_const_nhds.add hεSeq_lim
        exact (continuous_inv.tendsto _).comp
          ((ENNReal.continuous_ofReal.tendsto _).comp h1)
      have hev : ∀ᶠ n in atTop, F n v = (ENNReal.ofReal (η v + εSeq n))⁻¹ := by
        filter_upwards [hεSeq_lim.eventually (gt_mem_nhds hv.1)] with n hn
        exact Set.indicator_of_mem (show v ∈ Set.Ioo (εSeq n) a from ⟨hn, hv.2⟩) _
      exact le_of_tendsto (htend.congr' (hev.mono fun _ h ↦ h.symm))
        (Eventually.of_forall fun n ↦ le_iSup (fun k ↦ F k v) n)
  have hiSup_top : (⨆ n : ℕ, ∫⁻ v in Set.Ioo 0 a, F n v) = ⊤ := by
    rw [← MeasureTheory.lintegral_iSup' hF_aem hF_mono,
      MeasureTheory.lintegral_congr_ae hF_iSup]
    exact hdiv a ha
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp (hiSup_top.symm ▸ ENNReal.ofReal_lt_top (r := M))
  refine ⟨εSeq n, hεSeq_pos n, εSeq n, hεSeq_pos n,
    (by linarith [hεSeq_le n, hε₀_add_lt]), ?_⟩
  set ε := εSeq n
  have hε_pos : 0 < ε := hεSeq_pos n
  have hε_lt_a : ε < a := (hεSeq_le n).trans_lt hε₀_lt_a
  have haε_lt_one : a + ε < 1 := by linarith [hεSeq_le n, hε₀_add_lt]
  have hcont_full : ContinuousOn (fun v ↦ (η v + ε)⁻¹) (Set.Icc ε (a + ε)) := by
    have hsub : Set.Icc ε (a + ε) ⊆ Set.Ico 0 1 := fun v hv ↦
      ⟨hε_pos.le.trans hv.1, hv.2.trans_lt haε_lt_one⟩
    exact ((hη_cont.mono hsub).add continuousOn_const).inv₀ fun v hv ↦
      show η v + ε ≠ 0 by linarith [hη_nonneg v (hsub hv)]
  have hlint_eq : ∫⁻ v in Set.Ioo 0 a, F n v = ENNReal.ofReal (∫ v in ε..a, (η v + ε)⁻¹) := by
    have hIoo_sub : Set.Ioo ε a ⊆ Set.Ioo 0 a := fun v hv ↦ ⟨hε_pos.trans hv.1, hv.2⟩
    rw [MeasureTheory.lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr hIoo_sub]
    have hcongr : ∀ v ∈ Set.Ioo ε a,
        (ENNReal.ofReal (η v + ε))⁻¹ = ENNReal.ofReal ((η v + ε)⁻¹) := fun v hv ↦
      (ENNReal.ofReal_inv_of_pos (by
        linarith [hη_nonneg v ⟨(hε_pos.trans hv.1).le, hv.2.trans ha.2⟩])).symm
    rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo hcongr]
    have hint : IntegrableOn (fun v ↦ (η v + ε)⁻¹) (Set.Ioo ε a) volume :=
      ((hcont_full.mono (Set.Icc_subset_Icc_right (by linarith))).integrableOn_Icc).mono_set
        Set.Ioo_subset_Icc_self
    have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioo ε a)] fun v ↦ (η v + ε)⁻¹ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      exact inv_nonneg.mpr (by
        linarith [hη_nonneg v ⟨(hε_pos.trans hv.1).le, hv.2.trans ha.2⟩])
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnonneg]
    congr 1
    rw [intervalIntegral.integral_of_le hε_lt_a.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [hlint_eq] at hn
  have hM_le : M ≤ ∫ v in ε..a, (η v + ε)⁻¹ := by
    by_contra hlt'; push Not at hlt'
    exact hn.not_ge (ENNReal.ofReal_le_ofReal hlt'.le)
  have hint_ea : IntervalIntegrable (fun v ↦ (η v + ε)⁻¹) volume ε a :=
    ContinuousOn.intervalIntegrable <| hcont_full.mono <| by
      rw [Set.uIcc_of_le hε_lt_a.le]
      exact Set.Icc_subset_Icc_right (by linarith)
  have hint_aaε : IntervalIntegrable (fun v ↦ (η v + ε)⁻¹) volume a (a + ε) :=
    ContinuousOn.intervalIntegrable <| hcont_full.mono <| by
      rw [Set.uIcc_of_le (by linarith : a ≤ a + ε)]
      exact Set.Icc_subset_Icc_left hε_lt_a.le
  have htail_nonneg : 0 ≤ ∫ v in a..(a + ε), (η v + ε)⁻¹ :=
    intervalIntegral.integral_nonneg (by linarith) fun v hv ↦ inv_nonneg.mpr (by
      linarith [hη_nonneg v ⟨ha.1.le.trans hv.1, hv.2.trans_lt haε_lt_one⟩])
  have hstep_ext : ∫ v in ε..a, (η v + ε)⁻¹ ≤ ∫ v in ε..(a + ε), (η v + ε)⁻¹ := by
    linarith [intervalIntegral.integral_add_adjacent_intervals hint_ea hint_aaε]
  have hstep_shift : ∫ v in ε..(a + ε), (η v + ε)⁻¹ = ∫ u in (0 : ℝ)..a, (η (u + ε) + ε)⁻¹ := by
    simpa [zero_add] using
      (intervalIntegral.integral_comp_add_right (fun v ↦ (η v + ε)⁻¹) ε (a := 0) (b := a)).symm
  have hc0 : 0 < a + ε := by linarith [ha.1]
  have hstep_cmp : ∫ u in (0 : ℝ)..a, (η (u + ε) + ε)⁻¹ ≤
      osgoodSteklovPrimitive η (a + ε) ε ε a := by
    rw [osgoodSteklovPrimitive_apply]
    have hlhs_int : IntervalIntegrable (fun u ↦ (η (u + ε) + ε)⁻¹) volume 0 a := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le ha.1.le]
      exact hcont_full.comp (continuousOn_id.add continuousOn_const) fun u hu ↦
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hrhs_cont : Continuous (fun u ↦ (osgoodSteklovAvg η (a + ε) ε u + ε)⁻¹) :=
      ((contDiff_osgoodSteklovAvg hc0 haε_lt_one hη_cont).continuous.add
        continuous_const).inv₀ fun u ↦
          show osgoodSteklovAvg η (a + ε) ε u + ε ≠ 0 by
            linarith [osgoodSteklovAvg_nonneg hc0 haε_lt_one hε_pos hη_nonneg u]
    refine intervalIntegral.integral_mono_on ha.1.le hlhs_int
      (hrhs_cont.intervalIntegrable 0 a) fun u hu ↦ ?_
    have hpos : 0 < osgoodSteklovAvg η (a + ε) ε u + ε := by
      linarith [osgoodSteklovAvg_nonneg hc0 haε_lt_one hε_pos hη_nonneg u]
    exact inv_anti₀ hpos (by
      linarith [osgoodSteklovAvg_le_of_add_le hc0 haε_lt_one hε_pos hη_cont hη_mono
        hu.1 (by linarith [hu.2])])
  linarith

end OsgoodPrimitive

/-! ### 5. Radial Osgood Norm-Squared Potential and Itô Drift Bound -/

/-- Radial smooth Osgood potential $z \mapsto \Psi_{c,\delta,\varepsilon}(\|z\|^2)$ on
$\mathbb{R}^d$. -/
noncomputable def osgoodNormSqPotential {d : ℕ} (η : ℝ → ℝ) (c δ ε : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  osgoodSteklovPrimitive η c δ ε (‖z‖ ^ 2)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.osgoodNormSqPotential`. -/
theorem osgoodNormSqPotential_def {d : ℕ} (η : ℝ → ℝ) (c δ ε : ℝ) :
    osgoodNormSqPotential (d := d) η c δ ε =
      fun z ↦ osgoodSteklovPrimitive η c δ ε (‖z‖ ^ 2) := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.osgoodNormSqPotential`. -/
theorem osgoodNormSqPotential_apply {d : ℕ} (η : ℝ → ℝ) (c δ ε : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    osgoodNormSqPotential η c δ ε z = osgoodSteklovPrimitive η c δ ε (‖z‖ ^ 2) := by rfl

section OsgoodNormSq

variable {d m : ℕ} {η : ℝ → ℝ} {c δ ε : ℝ}

/-- $C^2$ regularity of `osgoodNormSqPotential η c δ ε`. -/
theorem contDiff_osgoodNormSqPotential (hc0 : 0 < c) (hc1 : c < 1) (hδ : 0 < δ) (hε : 0 < ε)
    (hη_cont : ContinuousOn η (Set.Ico 0 1)) (hη_nonneg : ∀ u ∈ Set.Ico (0 : ℝ) 1, 0 ≤ η u) :
    ContDiff ℝ 2 (osgoodNormSqPotential (d := d) η c δ ε) := by
  have hnorm : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) := by
    rw [show (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) = fun z ↦ inner ℝ z z from
      funext fun z ↦ (real_inner_self_eq_norm_sq z).symm]
    exact contDiff_id.inner ℝ contDiff_id
  exact (contDiff_osgoodSteklovPrimitive hc0 hc1 hδ hε hη_cont hη_nonneg).comp hnorm

/-- Normalization of `osgoodNormSqPotential` at the origin. -/
@[simp]
theorem osgoodNormSqPotential_zero (η : ℝ → ℝ) (c δ ε : ℝ) :
    osgoodNormSqPotential (d := d) η c δ ε 0 = 0 := by
  simp [osgoodNormSqPotential_apply]

/-- Nonnegativity of `osgoodNormSqPotential` on $\mathbb{R}^d$. -/
theorem osgoodNormSqPotential_nonneg (hc0 : 0 < c) (hc1 : c < 1) (hδ : 0 < δ) (hε : 0 < ε)
    (hη_nonneg : ∀ u ∈ Set.Ico (0 : ℝ) 1, 0 ≤ η u) (z : EuclideanSpace ℝ (Fin d)) :
    0 ≤ osgoodNormSqPotential η c δ ε z :=
  osgoodSteklovPrimitive_nonneg hc0 hc1 hδ hε hη_nonneg (sq_nonneg _)

/-- Radial Itô drift bound for `osgoodNormSqPotential η c δ ε`:
$D\Phi(z)(v) + \frac{1}{2} \sum_k D^2\Phi(z)(A_{\cdot k}, A_{\cdot k}) \le
\Psi'_{c,\delta,\varepsilon}(\|z\|^2) \bigl(2 \langle z, v \rangle +
\|A\|_{\mathrm{HS}}^2\bigr)$. -/
theorem osgoodNormSqPotential_ito_drift_le (hc0 : 0 < c) (hc1 : c < 1) (hδ : 0 < δ) (hε : 0 < ε)
    (hη_cont : ContinuousOn η (Set.Ico 0 1)) (hη_mono : MonotoneOn η (Set.Ico 0 1))
    (hη_nonneg : ∀ u ∈ Set.Ico (0 : ℝ) 1, 0 ≤ η u) (z v : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin m) ℝ) :
    fderiv ℝ (osgoodNormSqPotential η c δ ε) z v +
      (1 / 2 : ℝ) * ∑ k : Fin m,
        fderiv ℝ (fderiv ℝ (osgoodNormSqPotential η c δ ε)) z
          (matrixColVec A k) (matrixColVec A k) ≤
      deriv (osgoodSteklovPrimitive η c δ ε) (‖z‖ ^ 2) *
        (2 * inner ℝ z v + sdeFrobeniusSq A) := by
  set Ψ := osgoodSteklovPrimitive η c δ ε
  set N : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ‖y‖ ^ 2
  have hΨ : ContDiff ℝ 2 Ψ :=
    contDiff_osgoodSteklovPrimitive hc0 hc1 hδ hε hη_cont hη_nonneg
  have hN : ContDiff ℝ 2 N := by
    rw [show N = fun y ↦ inner ℝ y y from funext fun y ↦ (real_inner_self_eq_norm_sq y).symm]
    exact contDiff_id.inner ℝ contDiff_id
  have hΨ''_nonpos : deriv (deriv Ψ) (N z) ≤ 0 :=
    deriv_deriv_osgoodSteklovPrimitive_nonpos hc0 hc1 hδ hε hη_cont hη_mono hη_nonneg (N z)
  have hdrift : fderiv ℝ (osgoodNormSqPotential η c δ ε) z v =
      deriv Ψ (N z) * (2 * inner ℝ z v) := by
    rw [osgoodNormSqPotential_def,
      fderiv_comp_real_eq (hΨ.differentiable (by decide)) (hN.differentiable (by decide)) z]
    simp only [smul_apply, smul_eq_mul, N, fderiv_norm_sq_apply]
  have hdiff : ∑ k : Fin m,
      fderiv ℝ (fderiv ℝ (osgoodNormSqPotential η c δ ε)) z
        (matrixColVec A k) (matrixColVec A k) ≤
      deriv Ψ (N z) * (2 * sdeFrobeniusSq A) := by
    have hsum_le : ∑ k : Fin m,
        fderiv ℝ (fderiv ℝ (osgoodNormSqPotential η c δ ε)) z
          (matrixColVec A k) (matrixColVec A k) ≤
        ∑ k : Fin m, deriv Ψ (N z) * (2 * ‖matrixColVec A k‖ ^ 2) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [osgoodNormSqPotential_def, fderiv_fderiv_comp_real_apply hΨ hN z (matrixColVec A k)]
      have hterm : deriv (deriv Ψ) (N z) * (fderiv ℝ N z (matrixColVec A k)) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hΨ''_nonpos (sq_nonneg _)
      rw [show fderiv ℝ (fderiv ℝ N) z (matrixColVec A k) (matrixColVec A k) =
        2 * ‖matrixColVec A k‖ ^ 2 from fderiv_fderiv_norm_sq_apply z (matrixColVec A k)]
      linarith
    have hfrob : ∑ k : Fin m, ‖matrixColVec A k‖ ^ 2 = sdeFrobeniusSq A := by
      rw [sum_norm_matrixColVec_sq, sdeFrobeniusSq_def]
    calc
      ∑ k : Fin m,
          fderiv ℝ (fderiv ℝ (osgoodNormSqPotential η c δ ε)) z
            (matrixColVec A k) (matrixColVec A k)
        ≤ ∑ k : Fin m, deriv Ψ (N z) * (2 * ‖matrixColVec A k‖ ^ 2) := hsum_le
      _ = deriv Ψ (N z) * (2 * ∑ k : Fin m, ‖matrixColVec A k‖ ^ 2) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = deriv Ψ (N z) * (2 * sdeFrobeniusSq A) := by rw [hfrob]
  rw [hdrift]
  linarith

end OsgoodNormSq

end PaperLib.ProbabilityTheory
